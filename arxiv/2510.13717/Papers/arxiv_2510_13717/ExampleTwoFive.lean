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
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Explicit Example $G_2(2, 5)$ and Dual-Universal Cycles for $(2, 5)$

Formalizes Section 5 ($G_2(2, 5)$) and the $(q, n) = (2, 5)$ part of the Additional Remark of
`arXiv:2510.13717` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.13717».f25`, `Papers.«arxiv-2510.13717».irreducible_f25`,
  `Papers.«arxiv-2510.13717».E25`, `Papers.«arxiv-2510.13717».α25`: canonical field
  $\mathbb{F}_{2^5}$.
* `Papers.«arxiv-2510.13717».orbitExps`, `Papers.«arxiv-2510.13717».ratioOrbit_fiber_eq_orbitExps`,
  `Papers.«arxiv-2510.13717».frobeniusRatioOrbit_orbitReps`: explicit $\mathrm{PGL}_2(\mathbb{F}_2)$
  orbits and cyclic Frobenius permutation.
* `Papers.«arxiv-2510.13717».cSection5`, `Papers.«arxiv-2510.13717».universalCycle_section5`,
  `Papers.«arxiv-2510.13717».exampleTwoFive_universalCycle`: explicit $155$-cycle on $G_2(2, 5)$.
* `Papers.«arxiv-2510.13717».dualUniversal_2_5_A`, `Papers.«arxiv-2510.13717».dualUniversal_2_5_B`,
  `Papers.«arxiv-2510.13717».dualUniversal_2_5_iff`: dual-universal $(2, 5)$ cycles and
  uniqueness up to cyclic rotation.

## Source correspondence

* Section 5 ("Example: $G_2(2,5)$") and Additional Remark ($(q, n) = (2, 5)$) of `arXiv:2510.13717`.
-/

public section
namespace Papers.arxiv_2510_13717
open scoped Polynomial MatrixGroups

section IrreducibleAndField
/-- The binary quintic polynomial $f_{25}(x) = x^5 + x^2 + 1 \in \mathbb{F}_2[x]$. -/
noncomputable def f25 : (ZMod 2)[X] := Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1
/-- Unfolding characterization of `f25`. -/
theorem f25_def : f25 = Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 := by rfl
private lemma natDeg_x2_add_1_lt : (Polynomial.X ^ 2 + (1 : (ZMod 2)[X])).natDegree <
    (Polynomial.X ^ 5 : (ZMod 2)[X]).natDegree := by
  rw [Polynomial.natDegree_X_pow]
  exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by simp) (by simp))
/-- Degree of `f25` is $5$. -/
@[simp] theorem natDegree_f25 : f25.natDegree = 5 := by
  rw [f25_def, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt natDeg_x2_add_1_lt,
    Polynomial.natDegree_X_pow]
/-- `f25` is monic. -/
theorem monic_f25 : f25.Monic := by
  rw [f25_def, add_assoc]
  exact (Polynomial.monic_X_pow 5).add_of_left (Polynomial.degree_lt_degree natDeg_x2_add_1_lt)
/-- `f25` is nonzero. -/
theorem f25_ne_zero : f25 ≠ 0 := monic_f25.ne_zero
private lemma not_dvd_f25_of_natDegree {g : (ZMod 2)[X]}
    (hd1 : 1 ≤ g.natDegree) (hd2 : g.natDegree ≤ 2) : ¬ g ∣ f25 := by
  rintro ⟨h, hmul⟩
  have hne : ∀ x : ZMod 2, x ^ 5 + x ^ 2 + 1 ≠ 0 := by decide
  have hev (r : ZMod 2) : g.eval r ≠ 0 := fun hr ↦ hne r (by
    simpa [f25_def] using (show f25.eval r = 0 by rw [hmul, Polynomial.eval_mul, hr, zero_mul]))
  have hg_eq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X +
      Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 := by
    simpa [Finset.sum_range_succ, add_assoc] using
      g.as_sum_range_C_mul_X_pow' (by omega : g.natDegree < 3)
  rw [hg_eq] at hev
  have hd : ∀ a b c : ZMod 2,
      a ≠ 0 → a + b + c ≠ 0 → a = 1 ∧ ((b = 0 ∧ c = 0) ∨ (b = 1 ∧ c = 1)) := by decide
  obtain ⟨hc0, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩ :=
    hd (g.coeff 0) (g.coeff 1) (g.coeff 2) (by simpa using hev 0) (by simpa using hev 1)
  · exact absurd (by rw [hg_eq, hc1, hc2]; simp : g.natDegree = 0) (by omega)
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hdecomp : f25 = g * (Polynomial.X ^ 3 + Polynomial.X ^ 2) + 1 := by
    rw [hg_eq, hc0, hc1, hc2, Polynomial.C_1, one_mul, one_mul, f25_def]
    linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 3) * h2
  have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one
    ((dvd_add_right (dvd_mul_right g _)).mp (hdecomp ▸ (⟨h, hmul⟩ : g ∣ f25)))); omega
/-- The polynomial $f_{25}(x) = x^5 + x^2 + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_f25 : Irreducible f25 := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ by_contra fun hnot ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_f25] at this; omega
  rw [not_or] at hnot
  have ha0 := left_ne_zero_of_mul (hab ▸ f25_ne_zero)
  have hb0 := right_ne_zero_of_mul (hab ▸ f25_ne_zero)
  have hunit (p : (ZMod 2)[X]) (hp : p ≠ 0) (hnu : ¬ IsUnit p) : 1 ≤ p.natDegree :=
    Nat.pos_of_ne_zero fun hd ↦ hnu (Polynomial.eq_C_of_natDegree_eq_zero hd ▸
      Polynomial.isUnit_C.mpr (Ne.isUnit fun h ↦
        hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h, map_zero])))
  have hsum : a.natDegree + b.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_f25]
  rcases le_or_gt a.natDegree 2 with ha2 | ha2
  · exact not_dvd_f25_of_natDegree (hunit a ha0 hnot.1) ha2 ⟨b, hab⟩
  · exact not_dvd_f25_of_natDegree (hunit b hb0 hnot.2) (by omega) ⟨a, mul_comm a b ▸ hab⟩
/-- Canonical finite field $\mathbb{F}_{2^5} = \mathbb{F}_2[x]/(x^5 + x^2 + 1)$. -/
def E25 : Type := AdjoinRoot f25
/-- Field instance on `E25` from irreducibility of `f25`. -/
noncomputable instance instFieldE25 : Field E25 :=
  let _ : Fact (Irreducible f25) := ⟨irreducible_f25⟩; inferInstanceAs (Field (AdjoinRoot f25))
/-- $\mathbb{F}_2$-algebra instance on `E25`. -/
noncomputable instance instAlgebraE25 : Algebra (ZMod 2) E25 :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot f25))
/-- Finiteness of `E25`. -/
instance instFiniteE25 : Finite E25 :=
  let _ : Module.Finite (ZMod 2) E25 := monic_f25.finite_adjoinRoot
  Module.finite_of_finite (ZMod 2)
/-- Degree $[\mathbb{F}_{2^5} : \mathbb{F}_2] = 5$. -/
theorem finrank_E25 : Module.finrank (ZMod 2) E25 = 5 := by
  change Module.finrank (ZMod 2) (AdjoinRoot f25) = 5
  rw [(AdjoinRoot.powerBasis f25_ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_f25]
/-- Distinguished primitive root $\alpha_{25} = x \bmod (x^5 + x^2 + 1) \in \mathbb{F}_{2^5}$. -/
noncomputable def α25 : E25 := AdjoinRoot.root f25
/-- The root identity $\alpha_{25}^5 + \alpha_{25}^2 + 1 = 0$ in `E25`. -/
theorem α25_root : α25 ^ 5 + α25 ^ 2 + 1 = 0 :=
  (by simpa [f25_def] using (AdjoinRoot.aeval_eq (f := f25) f25).trans AdjoinRoot.mk_self :
    (AdjoinRoot.root f25 : AdjoinRoot f25) ^ 5 +
      (AdjoinRoot.root f25 : AdjoinRoot f25) ^ 2 + 1 = 0)
end IrreducibleAndField

section FastBVec5
private structure BVec5 where (b0 b1 b2 b3 b4 : Bool) deriving DecidableEq
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0
private def z2b (x : ZMod 2) : Bool := decide (x = 1)
private lemma b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by revert x; decide
private lemma z2b_b2z (b : Bool) : z2b (b2z b) = b := by revert b; decide
private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by revert a b; decide
private def BVec5.toFun (v : BVec5) : Fin 5 → ZMod 2
  | 0 => b2z v.b0 | 1 => b2z v.b1 | 2 => b2z v.b2 | 3 => b2z v.b3 | 4 => b2z v.b4
private def BVec5.ofFun (v : Fin 5 → ZMod 2) : BVec5 :=
  ⟨z2b (v 0), z2b (v 1), z2b (v 2), z2b (v 3), z2b (v 4)⟩
private lemma BVec5.toFun_ofFun (v : Fin 5 → ZMod 2) : (BVec5.ofFun v).toFun = v := by
  ext i; fin_cases i <;> simp [BVec5.toFun, BVec5.ofFun, b2z_z2b]
private lemma BVec5.toFun_inj {a b : BVec5} (h : a.toFun = b.toFun) : a = b := by
  have hof (v : BVec5) : BVec5.ofFun v.toFun = v := by
    rcases v with ⟨_, _, _, _, _⟩; simp [BVec5.ofFun, BVec5.toFun, z2b_b2z]
  rw [← hof a, ← hof b, h]
private def BVec5.zero : BVec5 := ⟨false, false, false, false, false⟩
private def BVec5.one : BVec5 := ⟨true, false, false, false, false⟩
private def BVec5.add (u v : BVec5) : BVec5 :=
  ⟨xor u.b0 v.b0, xor u.b1 v.b1, xor u.b2 v.b2, xor u.b3 v.b3, xor u.b4 v.b4⟩
private def BVec5.shift (v : BVec5) : BVec5 := ⟨v.b4, v.b0, xor v.b1 v.b4, v.b2, v.b3⟩
private def BVec5.sc (c : Bool) (v : BVec5) : BVec5 := if c then v else .zero
private def BVec5.mul (u v : BVec5) : BVec5 :=
  let s1 := v.shift; let s2 := s1.shift; let s3 := s2.shift
  (v.sc u.b0).add ((s1.sc u.b1).add ((s2.sc u.b2).add ((s3.sc u.b3).add (s3.shift.sc u.b4))))
private def BVec5.pow : ℕ → BVec5 | 0 => .one | k + 1 => (BVec5.pow k).shift
private def BVec5.inv (v : BVec5) : BVec5 :=
  let v2 := v.mul v; let v4 := v2.mul v2; let v8 := v4.mul v4
  v2.mul (v4.mul (v8.mul (v8.mul v8)))
private def BVec5.tr (v : BVec5) : Bool := xor v.b0 v.b3
private def BVec5.ofFin32 (n : Fin 32) : BVec5 :=
  ⟨n.1 % 2 == 1, n.1 / 2 % 2 == 1, n.1 / 4 % 2 == 1, n.1 / 8 % 2 == 1, n.1 / 16 % 2 == 1⟩
private lemma bvec_zero_toFun : BVec5.zero.toFun = 0 := by ext m; fin_cases m <;> rfl
private lemma bvec_add_toFun (u v : BVec5) : (u.add v).toFun = u.toFun + v.toFun := by
  ext i; fin_cases i <;> simp [BVec5.add, BVec5.toFun, b2z_xor]
end FastBVec5

section CoordinateModel
/-- Cardinality $|\Gamma| = 31$ for $[E : \mathbb{F}_2] = 5$. -/
theorem card_gammaGroup_twoFive (E : Type*) [Field E] [Algebra (ZMod 2) E] [Finite E]
    (hfin : Module.finrank (ZMod 2) E = 5) : Nat.card (GammaGroup (ZMod 2) E) = 31 := by
  rw [card_gammaGroup, Nat.card_zmod, hfin]; decide
/-- Cardinality $|\mathcal{C}| = 5$ for $[E : \mathbb{F}_2] = 5$. -/
theorem card_ratioOrbit_twoFive (E : Type*) [Field E] [Algebra (ZMod 2) E] [Finite E]
    (hfin : Module.finrank (ZMod 2) E = 5) : Nat.card (RatioOrbit (ZMod 2) E) = 5 := by
  rw [card_ratioOrbit_of_odd_finrank (ZMod 2) E ⟨2, by omega⟩, Nat.card_zmod, hfin]; decide
/-- Cardinality $|\mathrm{Gr}_{\mathbb{F}_2}(2, E)| = 155$ for $[E : \mathbb{F}_2] = 5$. -/
theorem card_grassmannian_twoFive (E : Type*) [Field E] [Algebra (ZMod 2) E] [Finite E]
    (hfin : Module.finrank (ZMod 2) E = 5) : Nat.card (Grassmannian (ZMod 2) 2 E) = 155 := by
  rw [card_grassmannian_two_eq_card_gammaGroup_mul_ratioOrbit (ZMod 2) E ⟨2, by omega⟩,
    card_gammaGroup_twoFive E hfin, card_ratioOrbit_twoFive E hfin]
/-- Cardinality $|\mathrm{Gr}_{\mathbb{F}_2}(3, E)| = 155$ for $[E : \mathbb{F}_2] = 5$. -/
theorem card_grassmannian_three_twoFive (E : Type*) [Field E] [Algebra (ZMod 2) E] [Finite E]
    (hfin : Module.finrank (ZMod 2) E = 5) : Nat.card (Grassmannian (ZMod 2) 3 E) = 155 := by
  rw [card_grassmannian_dual (ZMod 2) E (by omega : 3 ≤ Module.finrank (ZMod 2) E),
    show Module.finrank (ZMod 2) E - 3 = 2 by omega, card_grassmannian_twoFive E hfin]

variable {E : Type*} [Field E]
/-- Any root $\alpha$ of $x^5 + x^2 + 1$ in a field $E$ is nonzero. -/
theorem alpha_ne_zero_twoFive {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : α ≠ 0 :=
  fun h0 ↦ by rw [h0] at hα; norm_num at hα
/-- Canonical unit $\alpha \in E^\times$ associated to a root of $x^5 + x^2 + 1$. -/
def alphaUnit {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Eˣ := Units.mk0 α (alpha_ne_zero_twoFive hα)
/-- Underlying field element of `alphaUnit`. -/
@[simp] theorem coe_alphaUnit {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    (alphaUnit hα : E) = α := by rfl

variable [Algebra (ZMod 2) E]
/-- Coordinate map $\mathbb{F}_2^5 \to E$ along $1, \alpha, \dots, \alpha^4$. -/
def vecToField (α : E) (v : Fin 5 → ZMod 2) : E :=
  ∑ i : Fin 5, algebraMap (ZMod 2) E (v i) * α ^ i.1
/-- Unfolding characterization of `vecToField`. -/
theorem vecToField_def (α : E) (v : Fin 5 → ZMod 2) :
    vecToField α v = ∑ i : Fin 5, algebraMap (ZMod 2) E (v i) * α ^ i.1 := by rfl
@[simp] private lemma vecToField_add (α : E) (u v : Fin 5 → ZMod 2) :
    vecToField α (u + v) = vecToField α u + vecToField α v := by
  simp only [vecToField, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
@[simp] private lemma vecToField_bvec_one (α : E) : vecToField α BVec5.one.toFun = 1 := by
  simp [vecToField, BVec5.one, BVec5.toFun, b2z, Fin.sum_univ_five]
/-- Multiplication in $\mathbb{F}_2[x]/(x^5 + x^2 + 1)$ on $\mathbb{F}_2^5$. -/
def vecMul2 (u v : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 := (BVec5.ofFun u |>.mul (.ofFun v)).toFun
/-- Trace functional $\mathrm{Tr}(v) = v_0 + v_3$ on $\mathbb{F}_2^5$. -/
def vecTr2 (v : Fin 5 → ZMod 2) : ZMod 2 := v 0 + v 3
private lemma vecToField_bvec_toFun (α : E) (v : BVec5) : vecToField α v.toFun =
    algebraMap (ZMod 2) E (b2z v.b0) + algebraMap (ZMod 2) E (b2z v.b1) * α +
    algebraMap (ZMod 2) E (b2z v.b2) * α ^ 2 + algebraMap (ZMod 2) E (b2z v.b3) * α ^ 3 +
    algebraMap (ZMod 2) E (b2z v.b4) * α ^ 4 := by
  simp [vecToField, Fin.sum_univ_five, BVec5.toFun]
private lemma bvec_sc_toFun (α : E) (c : Bool) (v : BVec5) :
    vecToField α (v.sc c).toFun = algebraMap (ZMod 2) E (b2z c) * vecToField α v.toFun := by
  cases c <;> simp [BVec5.sc, BVec5.zero, BVec5.toFun, b2z, vecToField, Fin.sum_univ_five]
private lemma vecToField_bvec_shift {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (v : BVec5) :
    vecToField α v.shift.toFun = α * vecToField α v.toFun := by
  have h2 : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have h5 : α ^ 5 = α ^ 2 + 1 := by linear_combination hα - (α ^ 2 + 1) * h2
  rw [vecToField_bvec_toFun, vecToField_bvec_toFun]; simp only [BVec5.shift, b2z_xor, map_add]
  linear_combination -algebraMap (ZMod 2) E (b2z v.b4) * h5
private lemma vecToField_bvec_mul {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (u v : BVec5) :
    vecToField α (u.mul v).toFun = vecToField α u.toFun * vecToField α v.toFun := by
  rw [BVec5.mul]; simp only [bvec_add_toFun, vecToField_add, bvec_sc_toFun,
    vecToField_bvec_shift hα]; rw [vecToField_bvec_toFun, vecToField_bvec_toFun]; ring
/-- `vecToField` turns `vecMul2` into field multiplication in $E$. -/
theorem vecToField_vecMul2 {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (u v : Fin 5 → ZMod 2) :
    vecToField α (vecMul2 u v) = vecToField α u * vecToField α v := by
  rw [vecMul2, vecToField_bvec_mul hα, BVec5.toFun_ofFun, BVec5.toFun_ofFun]
private lemma vecToField_bvec_pow {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    ∀ k : ℕ, vecToField α (BVec5.pow k).toFun = α ^ k
  | 0 => by rw [BVec5.pow, vecToField_bvec_one, pow_zero]
  | k + 1 => by rw [BVec5.pow, vecToField_bvec_shift hα, vecToField_bvec_pow hα k, pow_succ']
/-- Minimal polynomial of any root $\alpha$ of $x^5 + x^2 + 1$ over $\mathbb{F}_2$ is $f_{25}$. -/
theorem minpoly_eq_f25 {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    minpoly (ZMod 2) α = f25 :=
  (minpoly.eq_of_irreducible_of_monic irreducible_f25
    (by simpa [f25_def] using hα) monic_f25).symm
/-- Powers $1, \alpha, \alpha^2, \alpha^3, \alpha^4$ are $\mathbb{F}_2$-linearly independent. -/
theorem linearIndependent_pows_twoFive {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    LinearIndependent (ZMod 2) (fun i : Fin 5 ↦ α ^ i.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hsum i
  let p : (ZMod 2)[X] := ∑ j : Fin 5, Polynomial.C (c j) * Polynomial.X ^ j.1
  have hdvd : f25 ∣ p := minpoly_eq_f25 hα ▸ minpoly.dvd (ZMod 2) α
    (by simpa [p, map_sum, Polynomial.aeval_X_pow, Algebra.smul_def] using hsum)
  have hp0 : p = 0 := by_contra fun hn ↦ by
    have h1 : p.natDegree ≤ 4 := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2))
    have h2 := natDegree_f25 ▸ Polynomial.natDegree_le_of_dvd hdvd hn; omega
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using
    congr_arg (·.coeff i.1) hp0
/-- Injectivity of `vecToField α`. -/
theorem vecToField_injective {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    Function.Injective (vecToField α) := fun u v huv ↦ by
  have hli := linearIndependent_pows_twoFive hα; rw [Fintype.linearIndependent_iff] at hli
  have h0 := hli (fun i ↦ u i - v i) (by simp only [Algebra.smul_def, map_sub, sub_mul,
    Finset.sum_sub_distrib, ← vecToField_def]; exact sub_eq_zero.mpr huv)
  ext i; exact sub_eq_zero.mp (h0 i)
/-- Bijectivity of `vecToField α` onto $E$. -/
theorem vecToField_bijective [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Function.Bijective (vecToField α) := by
  have := Fintype.ofFinite E
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨vecToField_injective hα, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, hfin]
/-- $\mathbb{F}_2$-linear equivalence $\mathbb{F}_2^5 \simeq_{\mathbb{F}_2} E$. -/
noncomputable def vecToFieldEquiv [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] E :=
  LinearEquiv.ofBijective
    { toFun := vecToField α, map_add' := vecToField_add α, map_smul' := fun c v ↦ by
        simp [vecToField, Algebra.smul_def, Finset.mul_sum, mul_assoc] }
    (vecToField_bijective hfin hα)
/-- Evaluation of `vecToFieldEquiv`. -/
@[simp] theorem vecToFieldEquiv_apply [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (v : Fin 5 → ZMod 2) :
    vecToFieldEquiv hfin hα v = vecToField α v := by rfl
/-- Linear independence in $E$ is equivalent to linear independence in $\mathbb{F}_2^5$. -/
theorem linearIndependent_vecToField_iff [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) {ι : Type*} (v : ι → Fin 5 → ZMod 2) :
    LinearIndependent (ZMod 2) (fun i ↦ vecToField α (v i)) ↔ LinearIndependent (ZMod 2) v :=
  let e := vecToFieldEquiv hfin hα
  ⟨fun h ↦ (show (⇑e.symm ∘ fun i ↦ vecToField α (v i)) = v from funext fun i ↦
    e.symm_apply_apply (v i)) ▸ h.map' e.symm.toLinearMap (LinearEquiv.ker _),
    fun h ↦ h.map' e.toLinearMap (LinearEquiv.ker _)⟩
private def bvecTraceSum (v : BVec5) : BVec5 :=
  let v2 := v.mul v; let v4 := v2.mul v2; let v8 := v4.mul v4
  v.add (v2.add (v4.add (v8.add (v8.mul v8))))
/-- Explicit trace formula $\mathrm{Tr}_{E/\mathbb{F}_2}(\sum v_i \alpha^i) = v_0 + v_3$. -/
theorem trace_vecToField [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (v : Fin 5 → ZMod 2) :
    Algebra.trace (ZMod 2) E (vecToField α v) = vecTr2 v := by
  have htr (w : BVec5) : vecToField α (bvecTraceSum w).toFun =
      ∑ k ∈ Finset.range 5, (vecToField α w.toFun) ^ (2 ^ k) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bvecTraceSum,
      bvec_add_toFun, vecToField_add, vecToField_bvec_mul hα, pow_zero, pow_one]; ring
  have hdec : ∀ j : Fin 5,
      bvecTraceSum (.pow j.1) = if j = 0 ∨ j = 3 then .one else .zero := by decide
  have hbasis (i : Fin 5) :
      Algebra.trace (ZMod 2) E (α ^ i.1) = if i = 0 ∨ i = 3 then 1 else 0 :=
    (algebraMap (ZMod 2) E).injective (by
      rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, hfin,
        ← vecToField_bvec_pow hα i.1, ← htr, hdec i]
      split_ifs <;> simp [BVec5.zero, BVec5.one, BVec5.toFun, b2z, vecToField, Fin.sum_univ_five])
  rw [vecToField, map_sum]; simp_rw [← Algebra.smul_def, map_smul, hbasis, smul_eq_mul]
  simp [Fin.sum_univ_five, vecTr2]
/-- Exact multiplicative order $\mathrm{ord}(\alpha) = 31$ in $E^\times$. -/
theorem orderOf_alpha_twoFive {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    orderOf (alphaUnit hα) = 31 := by
  have hpow31 : (alphaUnit hα) ^ 31 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, coe_alphaUnit, Units.val_one, ← vecToField_bvec_pow hα 31,
      (by decide : BVec5.pow 31 = BVec5.one), vecToField_bvec_one])
  have hne1 : alphaUnit hα ≠ 1 := fun h1 ↦ (by decide : BVec5.one.shift ≠ .one) (BVec5.toFun_inj
    (vecToField_injective hα (by
      rw [vecToField_bvec_shift hα, vecToField_bvec_one, mul_one]
      simpa using congr_arg Units.val h1)))
  have : Fact (Nat.Prime 31) := ⟨by decide⟩; exact orderOf_eq_prime hpow31 hne1
private lemma vecToField_bvec_inv [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) {v : BVec5} (hv : v ≠ .zero) :
    vecToField α v.inv.toFun = (vecToField α v.toFun)⁻¹ := by
  classical
  have hx0 : vecToField α v.toFun ≠ 0 := fun h0 ↦ hv (BVec5.toFun_inj (vecToField_injective hα
    (h0.trans (by simp [vecToField_def, bvec_zero_toFun] : (0 : E) = _))))
  let _ := Fintype.ofFinite E
  have h31 : (vecToField α v.toFun) ^ 31 = 1 := by
    have hu := pow_card_eq_one (x := Units.mk0 (vecToField α v.toFun) hx0)
    rw [Fintype.card_units, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfin] at hu
    exact congr_arg Units.val hu
  have hinv : (vecToField α v.toFun) ^ 30 = (vecToField α v.toFun)⁻¹ :=
    mul_left_cancel₀ hx0 (by rw [← pow_succ', h31, mul_inv_cancel₀ hx0])
  rw [← hinv, BVec5.inv]; simp only [vecToField_bvec_mul hα]; ring
/-- `alphaUnit` generates $E^\times$. -/
theorem zpowers_alphaUnit_eq_top [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Subgroup.zpowers (alphaUnit hα) = ⊤ :=
  Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, orderOf_alpha_twoFive hα, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin]; decide)
/-- Image of `alphaUnit` generates $\Gamma = E^\times / \mathbb{F}_2^\times$. -/
theorem zpowers_gammaMk_alphaUnit_eq_top [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    Subgroup.zpowers (gammaMk (ZMod 2) E (alphaUnit hα)) = ⊤ := by
  rw [eq_top_iff]; intro g _; induction g using gammaGroup_induction_on with | h u =>
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (zpowers_alphaUnit_eq_top hfin hα ▸ trivial : u ∈ Subgroup.zpowers (alphaUnit hα))
  exact ⟨m, by rw [map_zpow]⟩
/-- Every power $\alpha^k$ with $31 \nmid k$ lies outside $\mathbb{F}_2$. -/
theorem alpha_pow_notMem_base {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0)
    {k : ℕ} (hk : k % 31 ≠ 0) : α ^ k ∉ Set.range (algebraMap (ZMod 2) E) := by
  rintro ⟨c, hc⟩; rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
  · exact pow_ne_zero k (alpha_ne_zero_twoFive hα) (by simpa using hc.symm)
  · exact hk (Nat.mod_eq_zero_of_dvd (orderOf_alpha_twoFive hα ▸
      orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hc.symm))))
/-- Power $\alpha^k \in E^\times \setminus \mathbb{F}_2^\times$ in `NonBaseField`. -/
def αPowNonBase {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0)
    (k : ℕ) (hk : k % 31 ≠ 0 := by decide) : NonBaseField (ZMod 2) E :=
  ⟨α ^ k, alpha_pow_notMem_base hα hk⟩
/-- Underlying field element of `αPowNonBase`. -/
@[simp] theorem coe_αPowNonBase {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0)
    (k : ℕ) (hk : k % 31 ≠ 0) : (αPowNonBase hα k hk : E) = α ^ k := by rfl
/-- Unit coercion of `αPowNonBase`. -/
@[simp] theorem nonBaseFieldToUnit_αPowNonBase {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0)
    (k : ℕ) (hk : k % 31 ≠ 0) : nonBaseFieldToUnit (ZMod 2) E (αPowNonBase hα k hk) =
      (alphaUnit hα) ^ k := Units.ext (by simp)
end CoordinateModel

section OrbitsAndFrobenius
variable {E : Type*} [Field E] [Algebra (ZMod 2) E]
private def matSix : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => Matrix.of ![![1, 0], ![0, 1]]
  | 1 => Matrix.of ![![0, 1], ![1, 0]]
  | 2 => Matrix.of ![![1, 1], ![0, 1]]
  | 3 => Matrix.of ![![1, 1], ![1, 0]]
  | 4 => Matrix.of ![![0, 1], ![1, 1]]
  | 5 => Matrix.of ![![1, 0], ![1, 1]]
private lemma matSix_det_ne_zero (i : Fin 6) : (matSix i).det ≠ 0 := by
  fin_cases i <;> rw [Matrix.det_fin_two] <;> decide
/-- Explicit enumeration of the $6$ elements of $\mathrm{PGL}_2(\mathbb{F}_2)$. -/
def pglSix (i : Fin 6) : PGL(2, ZMod 2) :=
  Matrix.ProjGenLinGroup.mk (.mkOfDetNeZero (matSix i) (matSix_det_ne_zero i))
/-- `pglSix` surjects onto $\mathrm{PGL}_2(\mathbb{F}_2)$. -/
theorem pglSix_surjective : Function.Surjective pglSix := by
  intro γ; induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  have hd : ∀ a b c d : ZMod 2, a * d - b * c ≠ 0 → ∃ i : Fin 6,
      a = matSix i 0 0 ∧ b = matSix i 0 1 ∧ c = matSix i 1 0 ∧ d = matSix i 1 1 := by decide
  obtain ⟨i, h00, h01, h10, h11⟩ :=
    hd (A 0 0) (A 0 1) (A 1 0) (A 1 1) (Matrix.det_fin_two A.1 ▸ A.det_ne_zero)
  exact ⟨i, congrArg Matrix.ProjGenLinGroup.mk (Units.ext (by
    ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h10, h11]))⟩
private def BVec5.mobius : Fin 6 → BVec5 → BVec5
  | 0, v => v | 1, v => v.inv | 2, v => v.add .one
  | 3, v => (v.add .one).mul v.inv | 4, v => (v.add .one).inv | 5, v => v.mul (v.add .one).inv
private lemma vecToField_bvec_mobius [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) {v : BVec5} (hv0 : v ≠ .zero) (hv1 : v ≠ .one)
    (z : NonBaseField (ZMod 2) E) (hz : z.1 = vecToField α v.toFun) (i : Fin 6) :
    vecToField α (BVec5.mobius i v).toFun = (pglMobius (ZMod 2) E (pglSix i) z).1 := by
  have hxy : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hadd0 : v.add .one ≠ .zero := fun h ↦ by
    have h0 : v.toFun + BVec5.one.toFun = 0 := by
      simpa [bvec_add_toFun, bvec_zero_toFun] using congr_arg BVec5.toFun h
    exact hv1 (BVec5.toFun_inj (by ext m; exact hxy _ _ (congr_fun h0 m)))
  fin_cases i <;> simp [BVec5.mobius, pglSix, matSix, mobiusEval_def, hz, bvec_add_toFun,
    vecToField_add, vecToField_bvec_one, vecToField_bvec_inv hfin hα hv0,
    vecToField_bvec_inv hfin hα hadd0, vecToField_bvec_mul hα, div_eq_mul_inv]
/-- The $5$ explicit $\mathrm{PGL}_2(\mathbb{F}_2)$-orbit exponent sets for $(2, 5)$. -/
def orbitExps : Fin 5 → Finset ℕ :=
  ![{1, 13, 14, 17, 18, 30}, {2, 3, 5, 26, 28, 29}, {4, 6, 10, 21, 25, 27},
    {7, 9, 15, 16, 22, 24}, {8, 11, 12, 19, 20, 23}]
/-- Canonical orbit representatives $\alpha^1, \alpha^2, \alpha^4, \alpha^7, \alpha^8$. -/
def orbitReps : Fin 5 → ℕ := ![1, 2, 4, 7, 8]
private def orbitLists : Fin 5 → List ℕ :=
  ![[1, 13, 14, 17, 18, 30], [2, 3, 5, 26, 28, 29], [4, 6, 10, 21, 25, 27],
    [7, 9, 15, 16, 22, 24], [8, 11, 12, 19, 20, 23]]
/-- Every canonical orbit representative exponent is not divisible by $31$. -/
theorem orbitReps_mod_31 (k : Fin 5) : orbitReps k % 31 ≠ 0 := by fin_cases k <;> decide
private def bvecInSameOrbit (u v : BVec5) : Bool :=
  (List.finRange 6).any fun i ↦ u == BVec5.mobius i v
private lemma bvecPow_ne_zero_one (m : Fin 31) (hm : m.1 ≠ 0) :
    BVec5.pow m.1 ≠ .zero ∧ BVec5.pow m.1 ≠ .one :=
  (by decide : ∀ n : Fin 31, n.1 ≠ 0 → BVec5.pow n.1 ≠ .zero ∧ BVec5.pow n.1 ≠ .one) m hm
private lemma ratioOrbitMk_bvec_iff [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) {u v : BVec5} (hv0 : v ≠ .zero) (hv1 : v ≠ .one)
    (zu zv : NonBaseField (ZMod 2) E) (hzu : zu.1 = vecToField α u.toFun)
    (hzv : zv.1 = vecToField α v.toFun) :
    ratioOrbitMk (ZMod 2) E zu = ratioOrbitMk (ZMod 2) E zv ↔ bvecInSameOrbit u v = true := by
  rw [eq_comm, ratioOrbitMk_eq_iff]
  simp only [bvecInSameOrbit, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨γ, hγ⟩; obtain ⟨i, rfl⟩ := pglSix_surjective γ; have hv := congr_arg Subtype.val hγ
    rw [← vecToField_bvec_mobius hfin hα hv0 hv1 zv hzv i, hzu] at hv
    exact ⟨i, BVec5.toFun_inj (vecToField_injective hα hv.symm)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨pglSix i, Subtype.ext (by rw [← vecToField_bvec_mobius hfin hα hv0 hv1 zv hzv i, hzu])⟩
private lemma exists_fin31_of_nonBase [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (z : NonBaseField (ZMod 2) E) :
    ∃ m : Fin 31, m.1 ≠ 0 ∧ (z : E) = α ^ m.1 := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (show Units.mk0 (z : E)
    (nonBaseField_ne_zero _ _ z) ∈ Subgroup.zpowers (alphaUnit hα) from
      zpowers_alphaUnit_eq_top hfin hα ▸ trivial)
  have h31 : (alphaUnit hα) ^ (31 : ℤ) = 1 := by
    simpa using orderOf_alpha_twoFive hα ▸ pow_orderOf_eq_one (alphaUnit hα)
  have hdiv : n = 31 * (n / 31) + ↑(n.natMod 31) := by
    have := Int.mul_ediv_add_emod n 31
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg n (by decide))]; omega
  have hval : (z : E) = α ^ (n.natMod 31) := by
    have h := congr_arg Units.val hn
    rw [hdiv, zpow_add, zpow_mul, h31, one_zpow, one_mul, zpow_natCast] at h; simpa using h.symm
  exact ⟨⟨n.natMod 31, Int.natMod_lt (by decide)⟩,
    fun h0 ↦ z.2 ⟨1, by simpa [show n.natMod 31 = 0 from h0] using hval.symm⟩, hval⟩
/-- $m \in \mathrm{orbitExps}\, k$ iff $[\alpha^m] = [\alpha^{\mathrm{rep}_k}]$. -/
theorem mem_orbitExps_iff_ratioOrbitMk_eq [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (k : Fin 5) {m : ℕ} (hm0 : 0 < m) (hm31 : m < 31) :
    m ∈ orbitExps k ↔ ratioOrbitMk (ZMod 2) E (αPowNonBase hα m (by omega)) =
      ratioOrbitMk (ZMod 2) E (αPowNonBase hα (orbitReps k) (orbitReps_mod_31 k)) := by
  have hb : ∀ x : Fin 5, orbitReps x < 31 ∧ orbitReps x ≠ 0 := by decide
  have hne := bvecPow_ne_zero_one ⟨orbitReps k, (hb k).1⟩ (hb k).2
  have h1 : m ∈ orbitExps k ↔ m ∈ orbitLists k := by fin_cases k <;> simp [orbitExps, orbitLists]
  have h2 : ∀ (k : Fin 5) (n : Fin 31), n.1 ≠ 0 →
      (n.1 ∈ orbitLists k ↔ bvecInSameOrbit (.pow n.1) (.pow (orbitReps k)) = true) := by decide
  exact (h1.trans (h2 k ⟨m, hm31⟩ hm0.ne')).trans (ratioOrbitMk_bvec_iff hfin hα hne.1 hne.2 _ _
    (by simp [vecToField_bvec_pow hα]) (by simp [vecToField_bvec_pow hα])).symm
/-- Each of the $5$ projective-ratio classes is realized precisely by `orbitExps k`. -/
theorem ratioOrbit_fiber_eq_orbitExps [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (k : Fin 5) :
    {z : NonBaseField (ZMod 2) E | ratioOrbitMk (ZMod 2) E z =
        ratioOrbitMk (ZMod 2) E (αPowNonBase hα (orbitReps k) (orbitReps_mod_31 k))} =
      {z : NonBaseField (ZMod 2) E | ∃ m ∈ orbitExps k, (z : E) = α ^ m} := by
  ext z; constructor
  · intro hz; obtain ⟨m, hm0, hzm⟩ := exists_fin31_of_nonBase hfin hα z
    exact ⟨m.1, (mem_orbitExps_iff_ratioOrbitMk_eq hfin hα k (Nat.pos_of_ne_zero hm0) m.2).mpr
      ((Subtype.ext hzm : z = αPowNonBase hα m.1 _) ▸ hz), hzm⟩
  · rintro ⟨m, hm, hzm⟩
    have hb : 0 < m ∧ m < 31 := by fin_cases k <;> simp [orbitExps] at hm <;> omega
    exact (show z = αPowNonBase hα m (by omega) from Subtype.ext hzm) ▸
      (mem_orbitExps_iff_ratioOrbitMk_eq hfin hα k hb.1 hb.2).mp hm
/-- The $5$ canonical ratio classes `orbitReps` are pairwise distinct. -/
theorem ratioOrbitMk_orbitReps_injective [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Function.Injective (fun k : Fin 5 ↦
      ratioOrbitMk (ZMod 2) E (αPowNonBase hα (orbitReps k) (orbitReps_mod_31 k))) := by
  intro k₁ k₂ h
  have hd : ∀ a b : Fin 5, orbitReps a ∈ orbitExps b → a = b := by decide
  have hb : ∀ x : Fin 5, 0 < orbitReps x ∧ orbitReps x < 31 := by decide
  exact hd k₁ k₂ ((mem_orbitExps_iff_ratioOrbitMk_eq hfin hα k₂ (hb k₁).1 (hb k₁).2).mpr h)
/-- The $5$ canonical ratio classes form a bijection `Fin 5 ≃ RatioOrbit (ZMod 2) E`. -/
theorem ratioOrbitMk_orbitReps_bijective [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Function.Bijective (fun k : Fin 5 ↦
      ratioOrbitMk (ZMod 2) E (αPowNonBase hα (orbitReps k) (orbitReps_mod_31 k))) := by
  have : Finite (RatioOrbit (ZMod 2) E) := Finite.of_surjective _ (ratioOrbitMk_surjective _ _)
  let _ := Fintype.ofFinite (RatioOrbit (ZMod 2) E)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨ratioOrbitMk_orbitReps_injective
    hfin hα, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_ratioOrbit_twoFive E hfin]⟩
/-- Cyclic Frobenius permutation of the $5$ projective-ratio classes. -/
theorem frobeniusRatioOrbit_orbitReps [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    let rep (k : Fin 5) :=
      ratioOrbitMk (ZMod 2) E (αPowNonBase hα (orbitReps k) (orbitReps_mod_31 k))
    frobeniusRatioOrbit (ZMod 2) E (rep 0) = rep 1 ∧ frobeniusRatioOrbit (ZMod 2) E (rep 1) =
      rep 2 ∧ frobeniusRatioOrbit (ZMod 2) E (rep 2) = rep 4 ∧ frobeniusRatioOrbit (ZMod 2) E
      (rep 4) = rep 3 ∧ frobeniusRatioOrbit (ZMod 2) E (rep 3) = rep 0 := by
  intro rep
  have hb : ∀ x : Fin 5,
      0 < 2 * orbitReps x ∧ 2 * orbitReps x < 31 ∧ 2 * orbitReps x % 31 ≠ 0 := by decide
  have hs (k b : Fin 5) (hm : 2 * orbitReps k ∈ orbitExps b) :
      frobeniusRatioOrbit (ZMod 2) E (rep k) = rep b := by
    have hfr : frobeniusRatioOrbit (ZMod 2) E (rep k) =
        ratioOrbitMk (ZMod 2) E (αPowNonBase hα (2 * orbitReps k) (hb k).2.2) := by
      rw [frobeniusRatioOrbit_mk]; congr 1; apply Subtype.ext; simp [← pow_mul, mul_comm _ 2]
    rw [hfr]; exact (mem_orbitExps_iff_ratioOrbitMk_eq hfin hα b (hb k).1 (hb k).2.1).mp hm
  exact ⟨hs 0 1 (by decide), hs 1 2 (by decide), hs 2 4 (by decide),
    hs 4 3 (by decide), hs 3 0 (by decide)⟩
end OrbitsAndFrobenius

section Section5Example
variable {E : Type*} [Field E] [Algebra (ZMod 2) E]
/-- Explicit exponent tuple `(3, 4, 8, 16, 1)` for $G_2(2, 5)$. -/
def expsSection5 : Fin 5 → ℕ := ![3, 4, 8, 16, 1]
/-- Explicit representative tuple $(\alpha^3, \alpha^4, \alpha^8, \alpha^{16}, \alpha)$ for
$G_2(2, 5)$. -/
def cSection5 {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Fin 5 → NonBaseField (ZMod 2) E :=
  fun i ↦ αPowNonBase hα (expsSection5 i) (by fin_cases i <;> decide)
/-- Möbius witness $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \cdot \alpha^2 = \alpha^3$. -/
theorem g1_mobius_twoFive [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    pglMobius (ZMod 2) E (pglSix 3) (αPowNonBase hα 2) = αPowNonBase hα 3 ∧
      (pglMobius (ZMod 2) E (pglSix 3) (αPowNonBase hα 2) : E) = α * (αPowNonBase hα 2).1 := by
  have h1 : pglMobius (ZMod 2) E (pglSix 3) (αPowNonBase hα 2) = αPowNonBase hα 3 := by
    apply Subtype.ext; have hne := bvecPow_ne_zero_one ⟨2, by decide⟩ (by decide)
    have hm : BVec5.mobius 3 (BVec5.pow 2) = BVec5.pow 3 := by decide
    rw [← vecToField_bvec_mobius hfin hα hne.1 hne.2 (αPowNonBase hα 2)
      (by simp [vecToField_bvec_pow hα]) 3, hm, vecToField_bvec_pow hα, coe_αPowNonBase]
  exact ⟨h1, by rw [h1]; simp [pow_succ']⟩
/-- The representative tuple `cSection5` satisfies $\prod c_i = \alpha^{32} = \alpha$. -/
theorem prodUnits_cSection5 {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    prodUnits (ZMod 2) E (cSection5 hα) = alphaUnit hα := by
  rw [prodUnits_def, Fin.prod_univ_five]
  simp only [cSection5, nonBaseFieldToUnit_αPowNonBase, ← pow_add]
  have h31 := orderOf_alpha_twoFive hα ▸ pow_orderOf_eq_one (alphaUnit hα)
  rw [show expsSection5 0 + expsSection5 1 + expsSection5 2 + expsSection5 3 +
    expsSection5 4 = 31 + 1 by decide, pow_add, h31, one_mul, pow_one]
private lemma bijective_ratioOrbitMk_cSection5 [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    Function.Bijective (fun i : Fin 5 ↦ ratioOrbitMk (ZMod 2) E (cSection5 hα i)) := by
  have hmap : (fun i : Fin 5 ↦ ratioOrbitMk (ZMod 2) E (cSection5 hα i)) = (fun k : Fin 5 ↦
      ratioOrbitMk (ZMod 2) E (αPowNonBase hα (orbitReps k) (orbitReps_mod_31 k))) ∘
      ![1, 2, 4, 3, 0] := by
    ext i; fin_cases i <;>
      exact (mem_orbitExps_iff_ratioOrbitMk_eq hfin hα _ (by decide) (by decide)).mp (by decide)
  rw [hmap]; exact (ratioOrbitMk_orbitReps_bijective hfin hα).comp
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by simp⟩)
/-- Explicit universal cycle of period $155$ on $G_2(2, 5)$ with shift
$W_{i + 5} = \alpha \cdot W_i$. -/
theorem universalCycle_section5 [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : IsUniversalCycle (ZMod 2) E 155
      (cyclePlane (ZMod 2) E (by decide : 0 < 5) (cSection5 hα)) ∧ ∀ i : ℕ,
      cyclePlane (ZMod 2) E (by decide : 0 < 5) (cSection5 hα) (i + 5) = scaleGrassmannian
        (ZMod 2) E (alphaUnit hα)
        (cyclePlane (ZMod 2) E (by decide : 0 < 5) (cSection5 hα) i) := by
  have hgen := prodUnits_cSection5 hα ▸ zpowers_gammaMk_alphaUnit_eq_top hfin hα
  have huniv := universalCycle_of_ratioCover (ZMod 2) E (by decide : 0 < 5) (cSection5 hα)
    ⟨2, by omega⟩ (card_ratioOrbit_twoFive E hfin).symm (bijective_ratioOrbitMk_cSection5 hfin hα)
    hgen
  rw [card_grassmannian_twoFive E hfin] at huniv
  exact ⟨huniv, fun i ↦ cyclePlane_add_r_of_gammaMk_eq (ZMod 2) E (by decide : 0 < 5)
    (cSection5 hα) (congrArg (gammaMk (ZMod 2) E) (prodUnits_cSection5 hα)) i⟩
end Section5Example

section DualUniversal25
variable {E : Type*} [Field E] [Algebra (ZMod 2) E]
private def next5 (j : Fin 5) : Fin 5 := ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
private lemma nextIdx_eq_next5 (hr : 0 < 5) (j : Fin 5) : nextIdx hr j = next5 j :=
  Fin.ext (val_nextIdx hr j)
private def nextEquiv5 : Equiv.Perm (Fin 5) :=
  ⟨next5, fun j ↦ ⟨(j.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩, by decide, by decide⟩
private lemma nextEquiv5_pow : ∀ (n : ℕ) (j : Fin 5),
    (nextEquiv5 ^ n) j = (nextIdx (by decide : 0 < 5))^[n] j
  | 0, _ => rfl | n + 1, j => by
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', nextEquiv5_pow n,
      nextIdx_eq_next5]; rfl
/-- First dual-universal exponent ordering `(1, 4, 8, 16, 3)` for $(2, 5)$. -/
def expsDual25A : Fin 5 → ℕ := ![1, 4, 8, 16, 3]
/-- Second dual-universal exponent ordering `(1, 16, 8, 4, 3)` for $(2, 5)$. -/
def expsDual25B : Fin 5 → ℕ := ![1, 16, 8, 4, 3]
/-- Representative tuple $c_\sigma$ obtained by permuting `(1, 4, 8, 16, 3)` by `σ`. -/
def cPerm {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5)) :
    Fin 5 → NonBaseField (ZMod 2) E := fun i ↦
  αPowNonBase hα (expsDual25A (σ i)) ((by decide : ∀ x : Fin 5, expsDual25A x % 31 ≠ 0) (σ i))
/-- Explicit dual-universal representative tuple `cDual25A` for `(1, 4, 8, 16, 3)`. -/
def cDual25A {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Fin 5 → NonBaseField (ZMod 2) E :=
  fun i ↦ αPowNonBase hα (expsDual25A i) (by fin_cases i <;> decide)
/-- Explicit dual-universal representative tuple `cDual25B` for `(1, 16, 8, 4, 3)`. -/
def cDual25B {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) : Fin 5 → NonBaseField (ZMod 2) E :=
  fun i ↦ αPowNonBase hα (expsDual25B i) (by fin_cases i <;> decide)
private lemma cPerm_swap13 {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    cPerm hα (Equiv.swap 1 3) = cDual25B hα := by ext i; fin_cases i <;> rfl
private lemma ratioCover_cPerm [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5)) :
    Function.Bijective (fun i : Fin 5 ↦ ratioOrbitMk (ZMod 2) E (cPerm hα σ i)) ∧
      prodUnits (ZMod 2) E (cPerm hα σ) = alphaUnit hα := by
  have hswap : ∀ x : Fin 5, expsDual25A x = expsSection5 (Equiv.swap 0 4 x) := by decide
  rw [show cPerm hα σ = cSection5 hα ∘ (σ.trans (Equiv.swap 0 4)) from
    funext fun i ↦ Subtype.ext (by simp [cPerm, cSection5, hswap])]
  exact ⟨(bijective_ratioOrbitMk_cSection5 hfin hα).comp (σ.trans (Equiv.swap 0 4)).bijective,
    (prodUnits_comp_perm _ _ _ _).trans (prodUnits_cSection5 hα)⟩
private def bvecIsLinIndep3 (u v w : BVec5) : Bool :=
  u != .zero && v != .zero && w != .zero && u.add v != .zero && u.add w != .zero &&
    v.add w != .zero && (u.add v).add w != .zero
private lemma linearIndependent_pair_bvec {u w : BVec5} (hu : u ≠ .zero) (hw : w ≠ .zero)
    (huw : u.add w ≠ .zero) : LinearIndependent (ZMod 2) ![u.toFun, w.toFun] := by
  rw [Fintype.linearIndependent_iff]; intro c hs i
  have h2 : c 0 • u.toFun + c 1 • w.toFun = 0 := by simpa [Fin.sum_univ_two] using hs
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c 0) with h0 | h0 <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c 1) with h1 | h1
  · fin_cases i <;> assumption
  all_goals simp only [h0, h1, zero_smul, one_smul, zero_add, add_zero, ← bvec_add_toFun] at h2
  all_goals exact absurd (BVec5.toFun_inj (h2.trans bvec_zero_toFun.symm)) (by assumption)
private lemma linearIndependent_triple_bvec {u v w : BVec5} (h : bvecIsLinIndep3 u v w = true) :
    LinearIndependent (ZMod 2) ![u.toFun, v.toFun, w.toFun] := by
  simp only [bvecIsLinIndep3, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, huv⟩, huw⟩, hvw⟩, huvw⟩ := h
  rw [Fintype.linearIndependent_iff]; intro c hs i
  have hs' : c 0 • u.toFun + c 1 • v.toFun + c 2 • w.toFun = 0 := by
    simpa [Fin.sum_univ_three] using hs
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz (c 0) with h0 | h0 <;> rcases hz (c 1) with h1 | h1 <;> rcases hz (c 2) with h2 | h2
  · fin_cases i <;> assumption
  all_goals simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero,
    ← bvec_add_toFun] at hs'
  all_goals exact absurd (BVec5.toFun_inj (hs'.trans bvec_zero_toFun.symm)) (by assumption)
private def bvecDualCheck (i₁ i₂ : Fin 5) (v : BVec5) : Bool :=
  !((BVec5.pow 0).mul v).tr && !((BVec5.pow (expsDual25A i₁)).mul v).tr &&
    !((BVec5.pow (expsDual25A i₁ + expsDual25A i₂)).mul v).tr
private def dualCands (i₁ i₂ : Fin 5) : List BVec5 :=
  ((List.finRange 32).map BVec5.ofFin32).filter fun v ↦ v != .zero && bvecDualCheck i₁ i₂ v
private def dualU (i₁ i₂ : Fin 5) : BVec5 := (dualCands i₁ i₂).headD .zero
private def dualW (i₁ i₂ : Fin 5) : BVec5 := ((dualCands i₁ i₂).drop 1).headD .zero
private def dualOrbitTable : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 0, 3, 0, 0], ![1, 0, 4, 2, 1], ![4, 4, 0, 3, 4], ![0, 4, 3, 0, 1], ![2, 3, 4, 4, 0]]
private lemma dual_pair_props : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ →
    bvecIsLinIndep3 .one (.pow (expsDual25A i₁)) (.pow (expsDual25A i₁ + expsDual25A i₂)) = true ∧
    dualU i₁ i₂ ≠ .zero ∧ dualW i₁ i₂ ≠ .zero ∧ (dualU i₁ i₂).add (dualW i₁ i₂) ≠ .zero ∧
    bvecDualCheck i₁ i₂ (dualU i₁ i₂) = true ∧ bvecDualCheck i₁ i₂ (dualW i₁ i₂) = true ∧
    bvecInSameOrbit ((dualU i₁ i₂).mul (dualW i₁ i₂).inv)
      (.pow (orbitReps (dualOrbitTable i₁ i₂))) = true := by decide
/-- Every permutation `σ` of `(1, 4, 8, 16, 3)` satisfies triple linear independence. -/
theorem triple_linearIndependent_cPerm [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5)) (j : Fin 5) :
    LinearIndependent (ZMod 2) ![(1 : E), (cPerm hα σ j).1,
      (cPerm hα σ j).1 * (cPerm hα σ (nextIdx (by decide) j)).1] := by
  simp only [nextIdx_eq_next5]
  rw [show ![(1 : E), (cPerm hα σ j).1, (cPerm hα σ j).1 * (cPerm hα σ (next5 j)).1] = fun i ↦
    vecToField α (![BVec5.one.toFun, (BVec5.pow (expsDual25A (σ j))).toFun,
      (BVec5.pow (expsDual25A (σ j) + expsDual25A (σ (next5 j)))).toFun] i) from by
    ext i; fin_cases i <;> simp [cPerm, vecToField_bvec_pow hα, pow_add]]
  exact (linearIndependent_vecToField_iff hfin hα _).mpr <| linearIndependent_triple_bvec
    (dual_pair_props (σ j) (σ (next5 j))
      (σ.injective.ne ((by decide : ∀ x : Fin 5, x ≠ next5 x) j))).1
/-- First dual-universal tuple `(1, 4, 8, 16, 3)` satisfies triple linear independence. -/
theorem triple_linearIndependent_cDual25A [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (j : Fin 5) :
    LinearIndependent (ZMod 2) ![(1 : E), (cDual25A hα j).1,
      (cDual25A hα j).1 * (cDual25A hα (nextIdx (by decide) j)).1] :=
  triple_linearIndependent_cPerm hfin hα 1 j
/-- Second dual-universal tuple `(1, 16, 8, 4, 3)` satisfies triple linear independence. -/
theorem triple_linearIndependent_cDual25B [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (j : Fin 5) :
    LinearIndependent (ZMod 2) ![(1 : E), (cDual25B hα j).1,
      (cDual25B hα j).1 * (cDual25B hα (nextIdx (by decide) j)).1] :=
  cPerm_swap13 hα ▸ triple_linearIndependent_cPerm hfin hα (Equiv.swap 1 3) j
private lemma trace_bvec_pow_mul [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (k : ℕ) (v : BVec5)
    (hx : ((BVec5.pow k).mul v).tr = false) :
    Algebra.trace (ZMod 2) E (α ^ k * vecToField α v.toFun) = 0 := by
  rw [← vecToField_bvec_pow hα, ← vecToField_bvec_mul hα, trace_vecToField hfin hα, vecTr2,
    BVec5.toFun, BVec5.toFun]
  exact (by decide : ∀ a b : Bool, xor a b = false → b2z a + b2z b = 0) _ _ hx
private lemma ratioProj_traceDual_cPerm [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5)) (j : Fin 5) :
    ratioProj (ZMod 2) E (traceDualThreeToTwo (ZMod 2) E hfin (localTriplePlane (ZMod 2) E
      (by decide : 0 < 5) (cPerm hα σ) (triple_linearIndependent_cPerm hfin hα σ) j)) =
      ratioOrbitMk (ZMod 2) E (αPowNonBase hα
        (orbitReps (dualOrbitTable (σ j) (σ (next5 j)))) (orbitReps_mod_31 _)) := by
  set P := localTriplePlane (ZMod 2) E (by decide) (cPerm hα σ)
    (triple_linearIndependent_cPerm hfin hα σ) j
  obtain ⟨_, hu0, hw0, huw, hdu, hdw, horb⟩ := dual_pair_props (σ j) (σ (next5 j))
    (σ.injective.ne ((by decide : ∀ x : Fin 5, x ≠ next5 x) j))
  let u := dualU (σ j) (σ (next5 j)); let w := dualW (σ j) (σ (next5 j))
  have hli : LinearIndependent (ZMod 2) ![vecToField α u.toFun, vecToField α w.toFun] :=
    (by ext i; fin_cases i <;> rfl : ![vecToField α u.toFun, vecToField α w.toFun] =
      fun i ↦ vecToField α (![u.toFun, w.toFun] i)) ▸ (linearIndependent_vecToField_iff hfin
        hα _).mpr (linearIndependent_pair_bvec hu0 hw0 huw)
  have hmem (v : BVec5) (hv : bvecDualCheck (σ j) (σ (next5 j)) v = true) :
      vecToField α v.toFun ∈ traceOrthogonal (ZMod 2) E P.submodule := by
    rw [submodule_localTriplePlane, mem_traceOrthogonal_span_iff]
    simp only [bvecDualCheck, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rintro y (rfl | rfl | rfl)
    · simpa [pow_zero] using trace_bvec_pow_mul hfin hα 0 v hv.1.1
    · exact trace_bvec_pow_mul hfin hα _ v hv.1.2
    · rw [nextIdx_eq_next5]; simpa [cPerm, ← pow_add] using trace_bvec_pow_mul hfin hα _ v hv.2
  rw [show traceDualThreeToTwo (ZMod 2) E hfin P = spanPairGrassmannian (ZMod 2) E hli from
    Grassmannian.ext (submodule_spanPairGrassmannian (ZMod 2) E hli ▸
      traceDualThreeToTwo_eq_spanPair (ZMod 2) E hfin _ hli (hmem u hdu) (hmem w hdw)),
    ratioProj_spanPairGrassmannian, pairRatioOrbit_def]
  have hr := (by decide : ∀ k : Fin 5,
    BVec5.pow (orbitReps k) ≠ .zero ∧ BVec5.pow (orbitReps k) ≠ .one)
    (dualOrbitTable (σ j) (σ (next5 j)))
  refine (ratioOrbitMk_bvec_iff hfin hα hr.1 hr.2 ⟨_, div_notMem_range_of_linearIndependent _ _
    hli⟩ (αPowNonBase hα _ (orbitReps_mod_31 _)) (by dsimp only; rw [vecToField_bvec_mul hα,
      vecToField_bvec_inv hfin hα hw0, div_eq_mul_inv])
    (by simp [vecToField_bvec_pow hα])).mpr horb
private lemma inj_traceDual_cPerm_iff [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5)) : Function.Injective
      (fun j : Fin 5 ↦ ratioProj (ZMod 2) E (traceDualThreeToTwo (ZMod 2) E hfin
        (localTriplePlane (ZMod 2) E (by decide : 0 < 5) (cPerm hα σ)
          (triple_linearIndependent_cPerm hfin hα σ) j))) ↔
      Function.Injective (fun j : Fin 5 ↦ dualOrbitTable (σ j) (σ (next5 j))) := by
  simp_rw [ratioProj_traceDual_cPerm hfin hα σ]
  exact ⟨fun hi _ _ h ↦ hi (congrArg (fun x ↦ ratioOrbitMk (ZMod 2) E (αPowNonBase hα
    (orbitReps x) (orbitReps_mod_31 x))) h), fun hi _ _ h ↦ hi (ratioOrbitMk_orbitReps_injective
      hfin hα h)⟩
private def tuple4 (a b c : Fin 5) : Fin 5 → Fin 5 :=
  ![0, a, b, c, ⟨(10 - (a.1 + b.1 + c.1)) % 5, Nat.mod_lt _ (by decide)⟩]
private def isPermAndDualUniv (f : Fin 5 → Fin 5) : Bool :=
  ((List.finRange 5).all fun i ↦ (List.finRange 5).any fun j ↦ f j == i) &&
  ((List.finRange 5).all fun j₁ ↦ (List.finRange 5).all fun j₂ ↦
    j₁ == j₂ || dualOrbitTable (f j₁) (f (next5 j₁)) != dualOrbitTable (f j₂) (f (next5 j₂)))
private lemma tuple4_unique : ∀ a b c : Fin 5, isPermAndDualUniv (tuple4 a b c) = true →
    tuple4 a b c = ![0, 1, 2, 3, 4] ∨ tuple4 a b c = ![0, 3, 2, 1, 4] := by decide
private lemma perm_fix_zero_unique (τ : Equiv.Perm (Fin 5)) (h0 : τ 0 = 0)
    (hinj : Function.Injective fun j : Fin 5 ↦ dualOrbitTable (τ j) (τ (next5 j))) :
    τ = 1 ∨ τ = Equiv.swap 1 3 := by
  have hs := Fintype.sum_equiv τ _ (fun j : Fin 5 ↦ j.1) (fun _ ↦ rfl)
  rw [Fin.sum_univ_five, Fin.sum_univ_five, h0, Fin.val_zero, zero_add] at hs
  have htup : (fun j : Fin 5 ↦ τ j) = tuple4 (τ 1) (τ 2) (τ 3) := by
    have h4 : τ 4 = tuple4 (τ 1) (τ 2) (τ 3) 4 := Fin.ext <| by
      change (τ 4).1 = (10 - ((τ 1).1 + (τ 2).1 + (τ 3).1)) % 5
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    funext j; fin_cases j <;> first | rfl | exact h0 | exact h4
  have hok : isPermAndDualUniv (tuple4 (τ 1) (τ 2) (τ 3)) = true := by
    simp only [isPermAndDualUniv, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.mem_finRange, true_and, beq_iff_eq, bne_iff_ne, ne_eq,
      ← congr_fun htup]
    exact ⟨fun i _ ↦ τ.surjective i, fun j₁ _ j₂ _ ↦ by
      by_cases heq : j₁ = j₂ <;> [exact Or.inl heq; exact Or.inr fun hc ↦ heq (hinj hc)]⟩
  rcases tuple4_unique (τ 1) (τ 2) (τ 3) hok with heq | heq <;> [left; right] <;>
    exact Equiv.ext fun j ↦ (congr_fun (htup.trans heq) j).trans (by revert j; decide)
private lemma dualUniversal_of_perm [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5))
    (hinj : Function.Injective fun j : Fin 5 ↦ dualOrbitTable (σ j) (σ (next5 j)))
    {c : Fin 5 → NonBaseField (ZMod 2) E} (hc : cPerm hα σ = c)
    (htriple : ∀ j : Fin 5, LinearIndependent (ZMod 2)
      ![(1 : E), (c j).1, (c j).1 * (c (nextIdx (by decide : 0 < 5) j)).1]) :
    IsUniversalCycle (ZMod 2) E (Nat.card (Grassmannian (ZMod 2) 2 E))
      (cyclePlane (ZMod 2) E (by decide : 0 < 5) c) ∧
    IsUniversalCycle (ZMod 2) E (Nat.card (Grassmannian (ZMod 2) 3 E))
      (cycleThreePlane (ZMod 2) E (by decide) c htriple) := by
  obtain ⟨hcov, hprod⟩ := ratioCover_cPerm hfin hα σ; subst hc
  have hgen := hprod ▸ zpowers_gammaMk_alphaUnit_eq_top hfin hα
  exact ⟨universalCycle_of_ratioCover (ZMod 2) E (by decide) _ ⟨2, by omega⟩
    (card_ratioOrbit_twoFive E hfin).symm hcov hgen, (isUniversalCycle_cycleThreePlane_iff
      (ZMod 2) E hfin (by decide) _ (card_ratioOrbit_twoFive E hfin).symm hgen _).mpr
      ((inj_traceDual_cPerm_iff hfin hα σ).mpr hinj)⟩
/-- Dual universality of `(1, 4, 8, 16, 3)` on $G_2(2, 5)$ and $G_2(3, 5)$. -/
theorem dualUniversal_2_5_A [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    IsUniversalCycle (ZMod 2) E (Nat.card (Grassmannian (ZMod 2) 2 E))
      (cyclePlane (ZMod 2) E (by decide : 0 < 5) (cDual25A hα)) ∧
    IsUniversalCycle (ZMod 2) E (Nat.card (Grassmannian (ZMod 2) 3 E)) (cycleThreePlane (ZMod 2)
      E (by decide : 0 < 5) (cDual25A hα) (triple_linearIndependent_cDual25A hfin hα)) :=
  dualUniversal_of_perm hfin hα 1 (by decide) (by ext i; rfl)
    (triple_linearIndependent_cDual25A hfin hα)
/-- Dual universality of `(1, 16, 8, 4, 3)` on $G_2(2, 5)$ and $G_2(3, 5)$. -/
theorem dualUniversal_2_5_B [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) :
    IsUniversalCycle (ZMod 2) E (Nat.card (Grassmannian (ZMod 2) 2 E))
      (cyclePlane (ZMod 2) E (by decide : 0 < 5) (cDual25B hα)) ∧
    IsUniversalCycle (ZMod 2) E (Nat.card (Grassmannian (ZMod 2) 3 E)) (cycleThreePlane (ZMod 2)
      E (by decide : 0 < 5) (cDual25B hα) (triple_linearIndependent_cDual25B hfin hα)) :=
  dualUniversal_of_perm hfin hα (Equiv.swap 1 3) (by decide) (cPerm_swap13 hα)
    (triple_linearIndependent_cDual25B hfin hα)
/-- Exact uniqueness for $(2, 5)$: among all $120$ permutations of `{1, 4, 8, 16, 3}`,
`cycleThreePlane` is universal on $G_2(3, 5)$ iff it shifts `(1, 4, 8, 16, 3)` or
`(1, 16, 8, 4, 3)`. -/
theorem dualUniversal_2_5_iff [Finite E] (hfin : Module.finrank (ZMod 2) E = 5)
    {α : E} (hα : α ^ 5 + α ^ 2 + 1 = 0) (σ : Equiv.Perm (Fin 5)) :
    (∃ htriple, IsUniversalCycle (ZMod 2) E 155
      (cycleThreePlane (ZMod 2) E (by decide : 0 < 5) (cPerm hα σ) htriple)) ↔
      (∃ k : Fin 5, (∀ j : Fin 5, expsDual25A (σ j) =
          expsDual25A ((nextIdx (by decide : 0 < 5))^[k.1] j)) ∨
        (∀ j : Fin 5, expsDual25A (σ j) =
          expsDual25B ((nextIdx (by decide : 0 < 5))^[k.1] j))) := by
  have hgen := (ratioCover_cPerm hfin hα σ).2 ▸ zpowers_gammaMk_alphaUnit_eq_top hfin hα
  have hiff := fun ht ↦ isUniversalCycle_cycleThreePlane_iff (ZMod 2) E hfin (by decide)
    (cPerm hα σ) (card_ratioOrbit_twoFive E hfin).symm hgen ht
  have h3 := card_grassmannian_three_twoFive E hfin
  rw [show (∃ ht, IsUniversalCycle (ZMod 2) E 155 (cycleThreePlane (ZMod 2) E (by decide)
      (cPerm hα σ) ht)) ↔
      Function.Injective fun j : Fin 5 ↦ dualOrbitTable (σ j) (σ (next5 j)) from
    ⟨fun ⟨ht, hu⟩ ↦ (inj_traceDual_cPerm_iff hfin hα σ).mp ((hiff ht).mp (h3.symm ▸ hu)),
      fun hi ↦ ⟨triple_linearIndependent_cPerm hfin hα σ,
        h3 ▸ (hiff _).mpr ((inj_traceDual_cPerm_iff hfin hα σ).mpr hi)⟩⟩]
  have hexps : Function.Injective expsDual25A := by decide
  have hB : ∀ x : Fin 5, expsDual25A (Equiv.swap (1 : Fin 5) 3 x) = expsDual25B x := by decide
  have hcyc : (∀ a : Fin 5, (nextEquiv5 ^ a.1) 0 = a) ∧
      (∀ a j : Fin 5, next5 ((nextEquiv5 ^ a.1) j) = (nextEquiv5 ^ a.1) (next5 j)) ∧
      (∀ a j : Fin 5, (nextEquiv5 ^ a.1) ((nextEquiv5 ^ ((5 - a.1) % 5)) j) = j) := by decide
  constructor
  · intro huniv'
    let k₀ : Fin 5 := σ.symm 0; let τ := (nextEquiv5 ^ k₀.1).trans σ
    let m : Fin 5 := ⟨(5 - k₀.1) % 5, Nat.mod_lt _ (by decide)⟩
    have hσ (j : Fin 5) : σ j = τ ((nextIdx (by decide : 0 < 5))^[m.1] j) := by
      rw [← nextEquiv5_pow]; exact congrArg σ (hcyc.2.2 k₀ j).symm
    rcases perm_fix_zero_unique τ (by simp [τ, k₀, hcyc.1 k₀]) (fun j₁ j₂ hj ↦
        (nextEquiv5 ^ k₀.1).injective (huniv' (by simpa [τ, hcyc.2.1 k₀] using hj))) with
        hτ | hτ
    · exact ⟨m, Or.inl fun j ↦ by rw [hσ j, hτ]; rfl⟩
    · exact ⟨m, Or.inr fun j ↦ by rw [hσ j, hτ]; exact hB _⟩
  · have hdec : ∀ (b : Bool) (k : Fin 5), Function.Injective fun j : Fin 5 ↦
        let g : Equiv.Perm (Fin 5) :=
          if b then (nextEquiv5 ^ k.1) else Equiv.swap (1 : Fin 5) 3 * (nextEquiv5 ^ k.1)
        dualOrbitTable (g j) (g (next5 j)) := by decide
    rintro ⟨k, hk | hk⟩
    · simp_rw [show ∀ j, σ j = (nextEquiv5 ^ k.1) j from fun j ↦
        hexps (by rw [hk j, nextEquiv5_pow])]; exact hdec true k
    · have hσ' : ∀ j, σ j = (Equiv.swap (1 : Fin 5) 3 * (nextEquiv5 ^ k.1)) j := fun j ↦
        hexps (by rw [hk j, Equiv.Perm.mul_apply, nextEquiv5_pow, hB])
      simp_rw [hσ']; exact hdec false k
end DualUniversal25

section ConcreteE25
/-- Specialization of the explicit universal cycle on $G_2(2, 5)$ to `(E25, α25)`. -/
theorem exampleTwoFive_universalCycle : IsUniversalCycle (ZMod 2) E25 155
    (cyclePlane (ZMod 2) E25 (by decide) (cSection5 α25_root)) ∧ ∀ i : ℕ,
    cyclePlane (ZMod 2) E25 (by decide) (cSection5 α25_root) (i + 5) = scaleGrassmannian (ZMod 2)
      E25 (alphaUnit α25_root) (cyclePlane (ZMod 2) E25 (by decide) (cSection5 α25_root) i) :=
  universalCycle_section5 finrank_E25 α25_root
/-- Specialization of `(1, 4, 8, 16, 3)` dual-universal cycle to `(E25, α25)`. -/
theorem exampleTwoFive_dualUniversal_A :
    IsUniversalCycle (ZMod 2) E25 (Nat.card (Grassmannian (ZMod 2) 2 E25))
      (cyclePlane (ZMod 2) E25 (by decide) (cDual25A α25_root)) ∧
    IsUniversalCycle (ZMod 2) E25 (Nat.card (Grassmannian (ZMod 2) 3 E25)) (cycleThreePlane
      (ZMod 2) E25 (by decide) (cDual25A α25_root)
      (triple_linearIndependent_cDual25A finrank_E25 α25_root)) :=
  dualUniversal_2_5_A finrank_E25 α25_root
/-- Specialization of `(1, 16, 8, 4, 3)` dual-universal cycle to `(E25, α25)`. -/
theorem exampleTwoFive_dualUniversal_B :
    IsUniversalCycle (ZMod 2) E25 (Nat.card (Grassmannian (ZMod 2) 2 E25))
      (cyclePlane (ZMod 2) E25 (by decide) (cDual25B α25_root)) ∧
    IsUniversalCycle (ZMod 2) E25 (Nat.card (Grassmannian (ZMod 2) 3 E25)) (cycleThreePlane
      (ZMod 2) E25 (by decide) (cDual25B α25_root)
      (triple_linearIndependent_cDual25B finrank_E25 α25_root)) :=
  dualUniversal_2_5_B finrank_E25 α25_root
/-- Specialization of the $(2, 5)$ exact uniqueness theorem to `(E25, α25)`. -/
theorem exampleTwoFive_dualUniversal_unique (σ : Equiv.Perm (Fin 5)) :
    (∃ htriple, IsUniversalCycle (ZMod 2) E25 155
      (cycleThreePlane (ZMod 2) E25 (by decide : 0 < 5) (cPerm α25_root σ) htriple)) ↔
      (∃ k : Fin 5, (∀ j : Fin 5, expsDual25A (σ j) =
          expsDual25A ((nextIdx (by decide : 0 < 5))^[k.1] j)) ∨
        (∀ j : Fin 5, expsDual25A (σ j) =
          expsDual25B ((nextIdx (by decide : 0 < 5))^[k.1] j))) :=
  dualUniversal_2_5_iff finrank_E25 α25_root σ
end ConcreteE25

end Papers.arxiv_2510_13717
