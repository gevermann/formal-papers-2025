module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squarefree Ring Isomorphism and Fast Subset Convolution (`prop:convolution`)

This module formalizes the algebraic equivalence between the squarefree polynomial quotient ring
`R = F[Y] / ⟨(y²)_{y ∈ Y}⟩` (`SquarefreeRing`) and subset convolution (`SubsetConvRing`,
`main.tex:481-505`), together with the pure streaming-butterfly fast subset convolution algorithms
`sqAdd` and `sqMul` over `ZMod q` and their exact correctness proofs (the multi-tape Turing
machine `O*(2^p)` running-time certification for **Proposition 2.3** `prop:convolution` lives in
`SquarefreeRingTime.lean`).

## Main definitions
- `SubsetConvRing S F`: functions `Finset S → F` equipped with pointwise addition and
  `Cslib.BitString.subsetConvolution` multiplication.
- `SquarefreeRing S F`: the quotient ring `MvPolynomial S F ⧸ Ideal.span (Set.range (X · ^ 2))`.
- `squarefreeRingEquiv`: explicit ring isomorphism `SquarefreeRing S F ≃+* SubsetConvRing S F`.
- `tabulateLSB`, `setOfBits`, `unshuffle`, `passStep`, `sqAdd`, `sqMul`: LSB-indexed `2^p`
  table representation and cyclic bit-rotation butterfly fast subset convolution over `ZMod q`.

## Main results
- `squarefreeRing_mul_eq_subsetConvolution`: exact multiplicative identity (`main.tex:502`).
- `sqAdd_tabulateLSB`, `sqMul_tabulateLSB`: exact algebraic correctness of `sqAdd` and `sqMul`
  against addition and subset convolution over `ZMod q`.
-/

public section

namespace Papers.arxiv_2509_12347

open Finset Cslib.BitString

/-! ### Subset Convolution Ring `SubsetConvRing` -/

/-- The subset convolution ring on finite subsets of `S` with coefficients in `F`: addition is
pointwise and multiplication is `Cslib.BitString.subsetConvolution`. -/
@[ext] structure SubsetConvRing (S : Type*) (F : Type*) where
  /-- Coefficient attached to each finite subset of `S`. -/
  toFun : Finset S → F

namespace SubsetConvRing

section Basic

variable {S F : Type*} [CommRing F]

instance : Zero (SubsetConvRing S F) := ⟨⟨fun _ => 0⟩⟩
instance : Add (SubsetConvRing S F) := ⟨fun a b => ⟨fun T => a.toFun T + b.toFun T⟩⟩
instance : Neg (SubsetConvRing S F) := ⟨fun a => ⟨fun T => -a.toFun T⟩⟩
instance : Sub (SubsetConvRing S F) := ⟨fun a b => ⟨fun T => a.toFun T - b.toFun T⟩⟩

@[simp] lemma zero_toFun (T : Finset S) : (0 : SubsetConvRing S F).toFun T = 0 := by rfl
@[simp] lemma add_toFun (a b : SubsetConvRing S F) (T : Finset S) :
    (a + b).toFun T = a.toFun T + b.toFun T := by rfl
@[simp] lemma neg_toFun (a : SubsetConvRing S F) (T : Finset S) :
    (-a).toFun T = -a.toFun T := by rfl
@[simp] lemma sub_toFun (a b : SubsetConvRing S F) (T : Finset S) :
    (a - b).toFun T = a.toFun T - b.toFun T := by rfl

end Basic

section CommRing

variable {S F : Type*} [DecidableEq S] [CommRing F]

instance : One (SubsetConvRing S F) := ⟨⟨fun T => if T = ∅ then 1 else 0⟩⟩
instance : Mul (SubsetConvRing S F) := ⟨fun a b => ⟨subsetConvolution a.toFun b.toFun⟩⟩

@[simp] lemma one_toFun (T : Finset S) :
    (1 : SubsetConvRing S F).toFun T = if T = ∅ then 1 else 0 := by rfl
@[simp] lemma mul_toFun (a b : SubsetConvRing S F) (T : Finset S) :
    (a * b).toFun T = subsetConvolution a.toFun b.toFun T := by rfl

private lemma subsetConvolution_comm (f g : Finset S → F) (T : Finset S) :
    subsetConvolution f g T = subsetConvolution g f T := by
  simp only [subsetConvolution]
  refine Finset.sum_nbij' (T \ ·) (T \ ·)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun A hA => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA))
    (fun A hA => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)) fun A hA => ?_
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA), mul_comm]

private lemma subsetConvolution_assoc (f g h : Finset S → F) (T : Finset S) :
    subsetConvolution (subsetConvolution f g) h T =
      subsetConvolution f (subsetConvolution g h) T := by
  simp only [subsetConvolution, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x : Σ _ : Finset S, Finset S => (⟨x.2, x.1 \ x.2⟩ : Σ _ : Finset S, Finset S))
    (fun y : Σ _ : Finset S, Finset S => (⟨y.1 ∪ y.2, y.1⟩ : Σ _ : Finset S, Finset S))
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · simp only [Finset.mem_sigma, mem_powerset] at hx ⊢
    exact ⟨hx.2.trans hx.1, Finset.sdiff_subset_sdiff hx.1 Subset.rfl⟩
  · simp only [Finset.mem_sigma, mem_powerset] at hy ⊢
    have h2 : y.2 ⊆ T := hy.2.trans sdiff_subset
    exact ⟨Finset.union_subset hy.1 h2, Finset.subset_union_left⟩
  · simp only [Finset.mem_sigma, mem_powerset] at hx
    ext1
    · exact Finset.union_sdiff_of_subset hx.2
    · exact heq_of_eq rfl
  · simp only [Finset.mem_sigma, mem_powerset] at hy
    have hdisj : Disjoint y.1 y.2 :=
      Finset.disjoint_of_subset_right hy.2 disjoint_sdiff_self_right
    ext1
    · rfl
    · exact heq_of_eq (Finset.union_sdiff_cancel_left hdisj)
  · simp only [Finset.mem_sigma, mem_powerset] at hx
    have hEq : (T \ x.2) \ (x.1 \ x.2) = T \ x.1 := by
      ext z
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hzT, hzx2⟩, hnot⟩
        exact ⟨hzT, fun hzx1 => hnot ⟨hzx1, hzx2⟩⟩
      · rintro ⟨hzT, hzx1⟩
        exact ⟨⟨hzT, fun hzx2 => hzx1 (hx.2 hzx2)⟩, fun h => hzx1 h.1⟩
    rw [hEq, mul_assoc]

private lemma subsetConvolution_one_left (f : Finset S → F) (T : Finset S) :
    subsetConvolution (fun A => if A = ∅ then 1 else 0) f T = f T := by
  rw [subsetConvolution, Finset.sum_eq_single ∅]
  · simp
  · intro A _ hA; simp [hA]
  · intro h; exact absurd (mem_powerset.mpr (empty_subset T)) h

instance : CommRing (SubsetConvRing S F) where
  add_assoc a b c := by ext T; exact add_assoc _ _ _
  zero_add a := by ext T; exact zero_add _
  add_zero a := by ext T; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext T; exact neg_add_cancel _
  add_comm a b := by ext T; exact add_comm _ _
  sub_eq_add_neg a b := by ext T; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext T
    simp only [mul_toFun, add_toFun, subsetConvolution, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext T
    simp only [mul_toFun, add_toFun, subsetConvolution, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext T; simp [subsetConvolution]
  mul_zero a := by ext T; simp [subsetConvolution]
  mul_assoc a b c := by ext T; exact subsetConvolution_assoc _ _ _ T
  one_mul a := by ext T; exact subsetConvolution_one_left _ T
  mul_one a := by
    ext T
    rw [mul_toFun, subsetConvolution_comm]
    exact subsetConvolution_one_left _ T
  mul_comm a b := by ext T; exact subsetConvolution_comm _ _ T

/-- Scalar inclusion `F →+* SubsetConvRing S F` supported on `∅`. -/
def C (c : F) : SubsetConvRing S F := ⟨fun T => if T = ∅ then c else 0⟩

@[simp] lemma C_toFun (c : F) (T : Finset S) :
    (C (S := S) c).toFun T = if T = ∅ then c else 0 := by rfl

/-- Ring homomorphism embedding `F` into `SubsetConvRing S F`. -/
def C_ringHom : F →+* SubsetConvRing S F where
  toFun := C
  map_one' := by rfl
  map_mul' a b := by
    ext T
    simp only [C_toFun, mul_toFun, subsetConvolution]
    rw [Finset.sum_eq_single ∅]
    · by_cases hT : T = ∅ <;> simp [hT]
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (mem_powerset.mpr (empty_subset T)) h
  map_zero' := by ext T; simp [C_toFun]
  map_add' a b := by
    ext T
    by_cases hT : T = ∅ <;> simp [C_toFun, hT]

lemma C_ringHom_apply (c : F) : C_ringHom (S := S) c = C c := by rfl

instance : Algebra F (SubsetConvRing S F) where
  algebraMap := C_ringHom
  smul c a := C c * a
  commutes' _ _ := mul_comm _ _
  smul_def' c a := by change C c * a = C_ringHom c * a; rw [C_ringHom_apply]

lemma algebraMap_apply (c : F) :
    algebraMap F (SubsetConvRing S F) c = C c := C_ringHom_apply c

/-- Monomial basis element `∏_{v ∈ A} y_v` in `SubsetConvRing S F`. -/
def indicator (A : Finset S) : SubsetConvRing S F := ⟨fun T => if T = A then 1 else 0⟩

@[simp] lemma indicator_toFun (A T : Finset S) :
    (indicator (F := F) A).toFun T = if T = A then 1 else 0 := by rfl

/-- Single variable `y_v` in `SubsetConvRing S F`. -/
def var (v : S) : SubsetConvRing S F := indicator {v}

lemma var_mul_var (v : S) : var (F := F) v * var v = 0 := by
  ext T
  simp only [mul_toFun, zero_toFun, subsetConvolution, var, indicator_toFun]
  refine Finset.sum_eq_zero fun A _ => ?_
  by_cases hA : A = {v}
  · subst hA
    have hne : T \ {v} ≠ {v} := fun h => by
      have hv : v ∈ T \ {v} := by rw [h]; simp
      exact (mem_sdiff.mp hv).2 (mem_singleton_self v)
    simp [hne]
  · simp [hA]

lemma indicator_mul_indicator (A B : Finset S) :
    indicator (F := F) A * indicator B = if Disjoint A B then indicator (A ∪ B) else 0 := by
  ext T
  simp only [mul_toFun, subsetConvolution, indicator_toFun]
  by_cases hAB : Disjoint A B
  · simp only [hAB, ↓reduceIte, indicator_toFun]
    by_cases hT : T = A ∪ B
    · subst hT
      rw [Finset.sum_eq_single A]
      · simp [Finset.union_sdiff_cancel_left hAB]
      · intro X _ hX; simp [hX]
      · intro h; exact absurd (mem_powerset.mpr subset_union_left) h
    · simp only [hT, ↓reduceIte]
      refine Finset.sum_eq_zero fun X hX => ?_
      by_cases hXA : X = A
      · subst hXA
        have hne : T \ X ≠ B := fun h => hT <| by
          rw [← h, Finset.union_sdiff_of_subset (mem_powerset.mp hX)]
        simp [hne]
      · simp [hXA]
  · simp only [hAB, ↓reduceIte, zero_toFun]
    refine Finset.sum_eq_zero fun X _ => ?_
    by_cases hXA : X = A
    · subst hXA
      have hne : T \ X ≠ B := fun h => hAB <| h ▸ disjoint_sdiff_self_right
      simp [hne]
    · simp [hXA]

lemma prod_var (A : Finset S) : ∏ v ∈ A, var (F := F) v = indicator A := by
  induction A using Finset.induction_on with
  | empty => ext T; simp [indicator]
  | insert v A hv ih =>
    rw [Finset.prod_insert hv, ih, var, indicator_mul_indicator,
      ite_eq_left (Finset.disjoint_singleton_left.mpr hv), Finset.singleton_union]

lemma sum_toFun (ι : Type*) (s : Finset ι) (f : ι → SubsetConvRing S F) (T : Finset S) :
    (∑ i ∈ s, f i).toFun T = ∑ i ∈ s, (f i).toFun T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma C_mul_toFun (c : F) (a : SubsetConvRing S F) (T : Finset S) :
    (C c * a).toFun T = c * a.toFun T := by
  simp only [mul_toFun, subsetConvolution, C_toFun]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro A _ hA; simp [hA]
  · intro h; exact absurd (mem_powerset.mpr (empty_subset T)) h

lemma eq_sum_prod_var [Fintype S] (a : SubsetConvRing S F) :
    a = ∑ A : Finset S, C (a.toFun A) * ∏ v ∈ A, var (F := F) v := by
  ext T
  rw [sum_toFun, Finset.sum_eq_single T]
  · rw [prod_var, C_mul_toFun, indicator_toFun, ite_eq_left rfl, mul_one]
  · intro A _ hA
    rw [prod_var, C_mul_toFun, indicator_toFun, ite_eq_right (Ne.symm hA), mul_zero]
  · intro h; exact absurd (Finset.mem_univ T) h

/-- Map a ring homomorphism `f : F →+* G` entrywise to `SubsetConvRing S F →+* SubsetConvRing S G`.
-/
def mapRingHom {G : Type*} [CommRing G] (f : F →+* G) :
    SubsetConvRing S F →+* SubsetConvRing S G where
  toFun a := ⟨fun T => f (a.toFun T)⟩
  map_one' := by ext T; by_cases hT : T = ∅ <;> simp [hT]
  map_mul' a b := by ext T; simp [subsetConvolution]
  map_zero' := by ext T; simp
  map_add' a b := by ext T; simp

@[simp] lemma mapRingHom_toFun {G : Type*} [CommRing G] (f : F →+* G)
    (a : SubsetConvRing S F) (T : Finset S) :
    (mapRingHom f a).toFun T = f (a.toFun T) := by rfl

end CommRing

end SubsetConvRing

/-! ### Squarefree Quotient Ring `SquarefreeRing` and Isomorphism (`main.tex:496-504`) -/

/-- The ideal `⟨(y_v²)_{v ∈ S}⟩` of `MvPolynomial S F`. -/
noncomputable def squarefreeIdeal (S : Type*) (F : Type*) [CommRing F] :
    Ideal (MvPolynomial S F) :=
  Ideal.span (Set.range fun v : S => (MvPolynomial.X v : MvPolynomial S F) ^ 2)

/-- The squarefree ring `F[Y] / ⟨(y²)_{y ∈ Y}⟩` on variables indexed by `S` (`main.tex:496`). -/
abbrev SquarefreeRing (S : Type*) (F : Type*) [CommRing F] :=
  MvPolynomial S F ⧸ squarefreeIdeal S F

/-- The image of `y_v` in `SquarefreeRing S F`. -/
noncomputable def squarefreeVar {S F : Type*} [CommRing F] (v : S) : SquarefreeRing S F :=
  Ideal.Quotient.mk (squarefreeIdeal S F) (MvPolynomial.X v)

/-- The image of a scalar `c : F` in `SquarefreeRing S F`. -/
noncomputable def squarefreeC {S F : Type*} [CommRing F] (c : F) : SquarefreeRing S F :=
  Ideal.Quotient.mk (squarefreeIdeal S F) (MvPolynomial.C c)

/-- Polynomial representation `∑_{A ⊆ S} α(A) ∏_{a ∈ A} y_a` in `SquarefreeRing S F`
(`main.tex:493`). -/
noncomputable def squarefreePoly {S F : Type*} [Fintype S] [CommRing F] (α : Finset S → F) :
    SquarefreeRing S F :=
  ∑ A : Finset S, squarefreeC (α A) * ∏ a ∈ A, squarefreeVar a

/-- **Ring isomorphism `F[Y] / ⟨(y²)_{y ∈ Y}⟩ ≃+* SubsetConvRing S F`** (`main.tex:500-504`). -/
noncomputable def squarefreeRingEquiv (S F : Type*) [Fintype S] [DecidableEq S] [CommRing F] :
    SquarefreeRing S F ≃+* SubsetConvRing S F := by
  let fwdPoly : MvPolynomial S F →+* SubsetConvRing S F :=
    (MvPolynomial.aeval (SubsetConvRing.var (S := S) (F := F))).toRingHom
  have hker : ∀ p ∈ squarefreeIdeal S F, fwdPoly p = 0 := by
    intro p hp
    refine Submodule.span_induction (fun q hq => ?_) (map_zero fwdPoly)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by
        change fwdPoly (a * b) = 0
        rw [map_mul, hb, mul_zero]) hp
    rcases hq with ⟨v, rfl⟩
    simp [fwdPoly, sq, SubsetConvRing.var_mul_var]
  let fwd : SquarefreeRing S F →+* SubsetConvRing S F :=
    Ideal.Quotient.lift (squarefreeIdeal S F) fwdPoly hker
  let inv : SubsetConvRing S F → SquarefreeRing S F := fun a => squarefreePoly a.toFun
  have hinv_add : ∀ u v : SubsetConvRing S F, inv (u + v) = inv u + inv v := by
    intro u v
    simp only [inv, squarefreePoly, SubsetConvRing.add_toFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← add_mul]
    congr 1
    exact map_add ((Ideal.Quotient.mk (squarefreeIdeal S F)).comp MvPolynomial.C)
      (u.toFun A) (v.toFun A)
  have hinv_fwd : ∀ x : SquarefreeRing S F, inv (fwd x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      by_cases hsq : ∃ v : S, 2 ≤ d v
      · obtain ⟨v, hv⟩ := hsq
        have hmem : MvPolynomial.monomial d c ∈ squarefreeIdeal S F := by
          have hd_exp : d = d - Finsupp.single v 2 + Finsupp.single v 2 := by
            ext w
            by_cases hw : w = v
            · subst hw; simp; omega
            · simp [hw]
          have hd : MvPolynomial.monomial d c =
              MvPolynomial.monomial (d - Finsupp.single v 2) c * (MvPolynomial.X v ^ 2) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
              ← hd_exp]
          rw [hd]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
        have hq0 : Ideal.Quotient.mk (squarefreeIdeal S F) (MvPolynomial.monomial d c) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [hq0, map_zero]
        simp [inv, squarefreePoly, squarefreeC]
      · push Not at hsq
        have hd_eq : MvPolynomial.monomial d c =
            MvPolynomial.C c * ∏ v ∈ d.support, MvPolynomial.X v := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
          congr 1
          refine Finset.prod_congr rfl fun v hv => ?_
          have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have h1 : d v = 1 := by have := hsq v; omega
          rw [h1, pow_one]
        rw [hd_eq]
        have hfwd_val : fwd (Ideal.Quotient.mk (squarefreeIdeal S F)
            (MvPolynomial.C c * ∏ v ∈ d.support, MvPolynomial.X v)) =
            SubsetConvRing.C c * SubsetConvRing.indicator d.support := by
          change fwdPoly (MvPolynomial.C c * ∏ v ∈ d.support, MvPolynomial.X v) = _
          simp only [fwdPoly, map_mul, map_prod, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, SubsetConvRing.algebraMap_apply,
            SubsetConvRing.prod_var]
        rw [hfwd_val]
        simp only [inv, squarefreePoly]
        rw [Finset.sum_eq_single d.support]
        · rw [SubsetConvRing.C_mul_toFun, SubsetConvRing.indicator_toFun, ite_eq_left rfl,
            mul_one, map_mul, map_prod]
          rfl
        · intro A _ hA
          rw [SubsetConvRing.C_mul_toFun, SubsetConvRing.indicator_toFun,
            ite_eq_right hA, mul_zero]
          simp [squarefreeC]
        · intro h; exact absurd (Finset.mem_univ _) h
    | add p q ihp ihq =>
      rw [map_add, map_add, hinv_add, ihp, ihq]
  have hfwd_inv : ∀ u : SubsetConvRing S F, fwd (inv u) = u := by
    intro u
    simp only [inv, squarefreePoly, map_sum, map_mul, map_prod]
    have hterm : ∀ A : Finset S,
        fwd (squarefreeC (u.toFun A)) * ∏ v ∈ A, fwd (squarefreeVar v) =
          SubsetConvRing.C (u.toFun A) * ∏ v ∈ A, SubsetConvRing.var v := fun A => by
      congr 1
      · change fwdPoly (MvPolynomial.C (u.toFun A)) = _
        simp [fwdPoly, SubsetConvRing.algebraMap_apply]
      · refine Finset.prod_congr rfl fun v _ => ?_
        change fwdPoly (MvPolynomial.X v) = _
        simp [fwdPoly]
    simp_rw [hterm]
    exact (SubsetConvRing.eq_sum_prod_var u).symm
  exact
    { toFun := fwd
      invFun := inv
      left_inv := hinv_fwd
      right_inv := hfwd_inv
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

lemma squarefreeRingEquiv_symm_apply {S F : Type*} [Fintype S] [DecidableEq S] [CommRing F]
    (a : SubsetConvRing S F) :
    (squarefreeRingEquiv S F).symm a = squarefreePoly a.toFun := by
  rfl

/-- **Squarefree ring multiplication identity** (`main.tex:502`): multiplying two squarefree
polynomials in `SquarefreeRing S F` computes the subset convolution of their coefficient tables. -/
theorem squarefreeRing_mul_eq_subsetConvolution {S F : Type*} [Fintype S] [DecidableEq S]
    [CommRing F] (α β : Finset S → F) :
    squarefreePoly α * squarefreePoly β = squarefreePoly (subsetConvolution α β) := by
  have h := (squarefreeRingEquiv S F).symm.map_mul ⟨α⟩ ⟨β⟩
  have hmul : (({ toFun := α } : SubsetConvRing S F) * { toFun := β }).toFun =
      subsetConvolution α β := funext (SubsetConvRing.mul_toFun _ _)
  simpa [squarefreeRingEquiv_symm_apply, hmul] using h.symm

/-! ### LSB table layout, cyclic bit-rotation butterfly, and fast subset convolution -/

/-- Even-indexed entries of a list (`0, 2, 4, ...`). -/
@[expose] def evens {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

/-- Odd-indexed entries of a list (`1, 3, 5, ...`). -/
@[expose] def odds {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: odds rest

/-- Combine consecutive pairs `(a, b)` of a list via `f`. -/
@[expose] def passOddsList {α β : Type*} (f : α → α → β) : List α → List β
  | a :: b :: rest => f a b :: passOddsList f rest
  | _ => []

/-- One cyclic bit-rotation butterfly pass: even entries followed by combined pairs. -/
@[expose] def passStep {α : Type*} (f : α → α → α) (L : List α) : List α :=
  evens L ++ passOddsList f L

/-- One unshuffle pass: even-indexed entries followed by odd-indexed entries. -/
@[expose] def unshuffle {α : Type*} (L : List α) : List α :=
  evens L ++ odds L

/-- Interleave two lists alternately. -/
@[expose] def interleave {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by
  simp_wf; omega

/-- Tabulate a function on bitstrings of length `m` in LSB-first order. -/
@[expose] def tabulateLSB {α : Type*} : ℕ → (List Bool → α) → List α
  | 0, f => [f []]
  | m + 1, f =>
    interleave (tabulateLSB m (fun bs => f (false :: bs)))
      (tabulateLSB m (fun bs => f (true :: bs)))

/-- Subset of `Fin n` corresponding to an LSB-first bit list `bs`. -/
@[expose] def setOfBits (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => bs.getD j.val false = true

lemma length_interleave {α : Type*} (xs ys : List α) :
    (interleave xs ys).length = xs.length + ys.length := by
  fun_induction interleave xs ys <;> simp [*]
  omega

lemma evens_interleave {α : Type*} (xs ys : List α) (h : xs.length = ys.length) :
    evens (interleave xs ys) = xs := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, evens]

lemma odds_interleave {α : Type*} (xs ys : List α) (h : xs.length = ys.length) :
    odds (interleave xs ys) = ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, odds]

lemma passOddsList_interleave {α β : Type*} (f : α → α → β) (xs ys : List α)
    (h : xs.length = ys.length) :
    passOddsList f (interleave xs ys) = List.zipWith f xs ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, passOddsList]

lemma interleave_append {α : Type*} (xs₁ ys₁ xs₂ ys₂ : List α) (h : xs₁.length = ys₁.length) :
    interleave xs₁ ys₁ ++ interleave xs₂ ys₂ = interleave (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction xs₁ generalizing ys₁ <;> cases ys₁ <;> simp_all [interleave]

lemma map_interleave {α β : Type*} (g : α → β) (xs ys : List α) :
    (interleave xs ys).map g = interleave (xs.map g) (ys.map g) := by
  fun_induction interleave xs ys <;> simp [interleave, *]

lemma length_tabulateLSB {α : Type*} (m : ℕ) (f : List Bool → α) :
    (tabulateLSB m f).length = 2 ^ m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [tabulateLSB, length_interleave, ih, pow_succ]; omega

lemma tabulateLSB_congr {α : Type*} {m : ℕ} {f g : List Bool → α}
    (h : ∀ bs, bs.length = m → f bs = g bs) :
    tabulateLSB m f = tabulateLSB m g := by
  induction m generalizing f g with
  | zero => simp [tabulateLSB, h [] rfl]
  | succ m ih =>
    simp only [tabulateLSB]
    congr 1
    · exact ih fun bs hbs => h (false :: bs) (by simp [hbs])
    · exact ih fun bs hbs => h (true :: bs) (by simp [hbs])

lemma map_tabulateLSB {α β : Type*} (m : ℕ) (g : α → β) (f : List Bool → α) :
    (tabulateLSB m f).map g = tabulateLSB m (fun bs => g (f bs)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [tabulateLSB, map_interleave, ih]

lemma zipWith_tabulateLSB {α β : Type*} (m : ℕ) (f : α → α → β) (g₁ g₂ : List Bool → α) :
    List.zipWith f (tabulateLSB m g₁) (tabulateLSB m g₂) =
      tabulateLSB m fun bs => f (g₁ bs) (g₂ bs) := by
  induction m generalizing g₁ g₂ with
  | zero => rfl
  | succ m ih =>
    have key : ∀ (a₁ b₁ a₂ b₂ : List α), a₁.length = b₁.length → a₂.length = b₂.length →
        a₁.length = a₂.length →
        List.zipWith f (interleave a₁ b₁) (interleave a₂ b₂) =
          interleave (List.zipWith f a₁ a₂) (List.zipWith f b₁ b₂) := by
      intro a₁ b₁ a₂ b₂ h1 h2 h12
      induction a₁ generalizing b₁ a₂ b₂ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [List.length_cons, List.length_nil] at h1 h2 h12 <;> try omega
      · simp [interleave]
      · simp only [interleave, List.zipWith_cons_cons, List.cons.injEq, true_and]
        apply_assumption <;> omega
    rw [tabulateLSB, tabulateLSB, tabulateLSB,
      key _ _ _ _ (by simp [length_tabulateLSB]) (by simp [length_tabulateLSB])
        (by simp [length_tabulateLSB]), ih, ih]

lemma tabulateLSB_append_eq {α : Type*} (m : ℕ) (g : List Bool → α) :
    tabulateLSB m (fun bs => g (bs ++ [false])) ++
        tabulateLSB m (fun bs => g (bs ++ [true])) =
      tabulateLSB (m + 1) g := by
  induction m generalizing g with
  | zero => simp [tabulateLSB, interleave]
  | succ m ih =>
    rw [tabulateLSB, tabulateLSB, interleave_append _ _ _ _ (by simp [length_tabulateLSB])]
    simp only [List.cons_append]
    rw [ih (fun bs => g (false :: bs)), ih (fun bs => g (true :: bs))]
    rfl

lemma getLast?_interleave {α : Type*} (xs ys : List α)
    (h : xs.length = ys.length) (hne : ys ≠ []) :
    (interleave xs ys).getLast? = ys.getLast? := by
  match xs, ys with
  | _, [] => exact absurd rfl hne
  | [], _ :: _ | [_], _ :: _ :: _ | _ :: _ :: _, [_] => simp at h
  | [_], [_] => simp [interleave]
  | _ :: x' :: xs', _ :: y' :: ys' =>
    have hlen : (x' :: xs').length = (y' :: ys').length := by
      simp only [List.length_cons] at h ⊢; omega
    simpa [interleave] using getLast?_interleave (x' :: xs') (y' :: ys') hlen (List.cons_ne_nil _ _)

lemma getLast?_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) :
    (tabulateLSB m g).getLast? = some (g (List.replicate m true)) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [tabulateLSB, getLast?_interleave _ _ (by simp [length_tabulateLSB])
      (by intro he; have := congrArg List.length he; simp [length_tabulateLSB] at this),
      ih fun bs => g (true :: bs), List.replicate_succ]

lemma foldl_last_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) (d : α) :
    (tabulateLSB m g).foldl (fun _ x => x) d = g (List.replicate m true) := by
  have hfl (l : List α) : ∀ d, l ≠ [] → some (l.foldl (fun _ x => x) d) = l.getLast? := by
    induction l with
    | nil => exact fun _ hne => absurd rfl hne
    | cons a t ih =>
      cases t with
      | nil => exact fun _ _ => rfl
      | cons b t => exact fun _ _ => ih a (List.cons_ne_nil _ _)
  refine Option.some.inj ((hfl (tabulateLSB m g) d ?_).trans (getLast?_tabulateLSB m g))
  intro he
  simpa [length_tabulateLSB] using congrArg List.length he

lemma setOfBits_replicate_true (n : ℕ) :
    setOfBits n (List.replicate n true) = Finset.univ := by
  ext j; simp [setOfBits]

lemma setOfBits_replicate_false (n : ℕ) :
    setOfBits n (List.replicate n false) = ∅ := by
  ext j
  simp [setOfBits, List.getD_eq_getElem?_getD]

private lemma rotate_cons_rotate_sub {α : Type*} {n i : ℕ} (hi : i < n) (b : α)
    (r : List α) (hr : r.length + 1 = n) :
    (r ++ [b]).rotate (n - (i + 1)) = (b :: r).rotate (n - i) := by
  have h1 : r ++ [b] = (b :: r).rotate 1 := by simp [List.rotate_cons_succ]
  rw [h1, List.rotate_rotate]
  congr 1; omega

private lemma getD_rotate_cons {n i : ℕ} (hi : i < n) (b : Bool)
    (r : List Bool) (hr : r.length + 1 = n) (d : Bool) (j : Fin n) :
    ((b :: r).rotate (n - i)).getD j.val d =
      if j.val = i then b else ((false :: r).rotate (n - i)).getD j.val d := by
  have hlen : (b :: r).length = n := by simp [hr]
  have hlenf : (false :: r).length = n := by simp [hr]
  have hj : j.val < ((b :: r).rotate (n - i)).length := by
    rw [List.length_rotate, hlen]; exact j.isLt
  have hjf : j.val < ((false :: r).rotate (n - i)).length := by
    rw [List.length_rotate, hlenf]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getElem_rotate]
  by_cases hji : j.val = i
  · subst hji
    simp only [hlen, Nat.add_sub_of_le j.isLt.le, Nat.mod_self, List.getElem_cons_zero, ↓reduceIte]
  · rw [ite_eq_right hji, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf,
      Option.getD_some, List.getElem_rotate]
    have hnz : (j.val + (n - i)) % n ≠ 0 := by
      intro h0
      rcases Nat.lt_or_ge j.val i with hlt | hgt
      · have hsum : j.val + (n - i) < n := by omega
        rw [Nat.mod_eq_of_lt hsum] at h0; omega
      · have hlt' : i < j.val := Nat.lt_of_le_of_ne hgt (Ne.symm hji)
        have hsum : j.val + (n - i) = (j.val - i) + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    simp only [hlen, hlenf, hk, List.getElem_cons_succ]

private lemma setOfBits_rotate_true {n i : ℕ} (hi : i < n) (r : List Bool)
    (hr : r.length + 1 = n) :
    setOfBits n ((true :: r).rotate (n - i)) =
      insert ⟨i, hi⟩ (setOfBits n ((false :: r).rotate (n - i))) := by
  ext j
  simp only [setOfBits, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, getD_rotate_cons hi true r hr false j]
  by_cases hji : j.val = i <;> simp [hji]

private lemma setOfBits_rotate_true_erase {n i : ℕ} (hi : i < n) (r : List Bool)
    (hr : r.length + 1 = n) :
    (setOfBits n ((true :: r).rotate (n - i))).erase ⟨i, hi⟩ =
      setOfBits n ((false :: r).rotate (n - i)) := by
  rw [setOfBits_rotate_true hi r hr, Finset.erase_insert]
  simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
    getD_rotate_cons hi false r hr false ⟨i, hi⟩, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]

/-- **Cyclic bit-rotation butterfly step**: one `passStep f` processes coordinate `i` and advances
the cyclic rotation by `1`. -/
lemma passStep_tabulateLSB_rotate {α : Type*} {n i : ℕ} (hn : 0 < n) (hi : i < n)
    (f : α → α → α) (G : Finset (Fin n) → α) :
    passStep f (tabulateLSB n fun bs => G (setOfBits n (bs.rotate (n - i)))) =
      tabulateLSB n fun bs =>
        let S := setOfBits n (bs.rotate (n - (i + 1)))
        if ⟨i, hi⟩ ∈ S then f (G (S.erase ⟨i, hi⟩)) (G S) else G S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [passStep, tabulateLSB,
    evens_interleave _ _ (by simp [length_tabulateLSB]),
    passOddsList_interleave _ _ _ (by simp [length_tabulateLSB]),
    zipWith_tabulateLSB, ← tabulateLSB_append_eq]
  refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun r hr => ?_) (tabulateLSB_congr fun r hr => ?_)
  · rw [rotate_cons_rotate_sub hi false r (by omega)]
    have hnot : (⟨i, hi⟩ : Fin (m + 1)) ∉ setOfBits (m + 1) ((false :: r).rotate (m + 1 - i)) := by
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        getD_rotate_cons hi false r (by omega) false ⟨i, hi⟩, ↓reduceIte, Bool.false_eq_true,
        not_false_eq_true]
    simp [hnot]
  · rw [rotate_cons_rotate_sub hi true r (by omega)]
    have hmem : (⟨i, hi⟩ : Fin (m + 1)) ∈ setOfBits (m + 1) ((true :: r).rotate (m + 1 - i)) := by
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        getD_rotate_cons hi true r (by omega) false ⟨i, hi⟩, ↓reduceIte]
    simp [hmem, setOfBits_rotate_true_erase hi r (by omega)]

/-- One `unshuffle` on a `(m + 1)`-bit table rotates the argument bitstring left by `m`
(equivalently, moves the last bit to the front). -/
lemma unshuffle_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) :
    unshuffle (tabulateLSB (m + 1) g) = tabulateLSB (m + 1) (fun bs => g (bs.rotate m)) := by
  rw [unshuffle, tabulateLSB,
    evens_interleave _ _ (by simp [length_tabulateLSB]),
    odds_interleave _ _ (by simp [length_tabulateLSB]),
    ← tabulateLSB_append_eq]
  refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun r hr => ?_) (tabulateLSB_congr fun r hr => ?_)
  · have hrot : (r ++ [false]).rotate m = false :: r := by
      rw [show (r ++ [false]) = (false :: r).rotate 1 by simp [List.rotate_cons_succ],
        List.rotate_rotate, show 1 + m = (false :: r).length by simp [hr]; omega,
        List.rotate_length]
    rw [hrot]
  · have hrot : (r ++ [true]).rotate m = true :: r := by
      rw [show (r ++ [true]) = (true :: r).rotate 1 by simp [List.rotate_cons_succ],
        List.rotate_rotate, show 1 + m = (true :: r).length by simp [hr]; omega,
        List.rotate_length]
    rw [hrot]

/-- Iterating `unshuffle` `k` times rotates the bitstring by `k * m`. -/
lemma iterate_unshuffle_tabulateLSB {α : Type*} (m k : ℕ) (g : List Bool → α) :
    unshuffle^[k] (tabulateLSB (m + 1) g) =
      tabulateLSB (m + 1) (fun bs => g (bs.rotate (k * m))) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, unshuffle_tabulateLSB, ih]
    refine tabulateLSB_congr fun bs _ => ?_
    rw [List.rotate_rotate, Nat.succ_mul]

private lemma rotate_mul_length {α : Type*} (l : List α) (k : ℕ) :
    l.rotate (k * l.length) = l := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← List.rotate_rotate, ih, List.rotate_length]

/-- **`p` unshuffle passes interleave two `2^p`-element tables in `O(p · 2^p)` streaming steps.**
-/
lemma iterate_unshuffle_append_tabulateLSB {α : Type*} (p : ℕ) (fA fB : List Bool → α) :
    unshuffle^[p] (tabulateLSB p fA ++ tabulateLSB p fB) =
      interleave (tabulateLSB p fA) (tabulateLSB p fB) := by
  let g : List Bool → α := fun bs => if bs.getD p false then fB (bs.take p) else fA (bs.take p)
  have happ : tabulateLSB p fA ++ tabulateLSB p fB = tabulateLSB (p + 1) g := by
    rw [← tabulateLSB_append_eq p g]
    refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun r hr => ?_) (tabulateLSB_congr fun r hr => ?_)
    · simp only [g, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_of_eq hr), hr, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
        List.take_left' hr]
    · simp only [g, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_of_eq hr), hr, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, List.take_left' hr]
  rw [happ, iterate_unshuffle_tabulateLSB]
  change _ = tabulateLSB (p + 1) (fun bs => match bs with
    | [] => fA []
    | false :: r => fA r
    | true :: r => fB r)
  refine tabulateLSB_congr fun bs hbs => ?_
  cases bs with
  | nil => simp at hbs
  | cons b r =>
    have hr : r.length = p := by simp at hbs; omega
    have hrot : (b :: r).rotate (p * p) = r ++ [b] := by
      cases p with
      | zero =>
        cases r with
        | nil => simp
        | cons _ _ => simp at hr
      | succ q =>
        have hlen : (b :: r).length = q + 2 := by simp [hr]
        have hsq : (q + 1) * (q + 1) = q * (b :: r).length + 1 := by rw [hlen]; ring
        rw [hsq, ← List.rotate_rotate, rotate_mul_length, List.rotate_cons_succ, List.rotate_zero]
    rw [hrot]
    simp only [g, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_of_eq hr), hr, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some, List.take_left' hr]
    cases b <;> simp

/-- Streaming pointwise combination of two `2^p` tables via `p` unshuffles + `passOddsList`. -/
@[expose] def zipTab {α β : Type*} (f : α → α → β) (p : ℕ) (a b : List α) : List β :=
  passOddsList f (unshuffle^[p] (a ++ b))

lemma zipTab_tabulateLSB {α β : Type*} (f : α → α → β) (p : ℕ) (fA fB : List Bool → α) :
    zipTab f p (tabulateLSB p fA) (tabulateLSB p fB) =
      tabulateLSB p (fun bs => f (fA bs) (fB bs)) := by
  rw [zipTab, iterate_unshuffle_append_tabulateLSB,
    passOddsList_interleave _ _ _ (by simp [length_tabulateLSB]), zipWith_tabulateLSB]

/-! ### Popcount table and ranked fast subset convolution over `ZMod q` -/

/-- One doubling step for the LSB-indexed subset cardinality table. -/
@[expose] def popcountStep (L : List ℕ) : List ℕ :=
  L ++ L.map (· + 1)

/-- Table of length `2^p` holding `(setOfBits p bs).card` at every bitstring `bs`. -/
@[expose] def popcountTable (p : ℕ) : List ℕ :=
  popcountStep^[p] [0]

lemma popcountTable_eq_tabulateLSB (p : ℕ) :
    popcountTable p = tabulateLSB p (fun bs => (setOfBits p bs).card) := by
  induction p with
  | zero =>
    simp [popcountTable, tabulateLSB, setOfBits]
  | succ p ih =>
    rw [popcountTable, Function.iterate_succ_apply', ← popcountTable, ih, popcountStep,
      map_tabulateLSB, ← tabulateLSB_append_eq]
    refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun bs hbs => ?_)
      (tabulateLSB_congr fun bs hbs => ?_)
    · have hcard : (setOfBits (p + 1) (bs ++ [false])).card = (setOfBits p bs).card := by
        refine Finset.card_bij (fun (j : Fin (p + 1)) hj =>
            (⟨j.val, by
              have hjne : j.val ≠ p := by
                intro hEq
                have hmem := (Finset.mem_filter.mp hj).2
                simp [hEq, List.getD_eq_getElem?_getD, hbs] at hmem
              omega⟩ : Fin p))
          (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ?_)
        · simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hlt : j.val < bs.length := by
            have hjne : j.val ≠ p := by
              intro hEq
              simp [hEq, List.getD_eq_getElem?_getD, hbs] at hj
            omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hj
        · refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hlt : i.val < bs.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hi
      exact hcard.symm
    · have hmem_last :
          (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ∈ setOfBits (p + 1) (bs ++ [true]) := by
        simp [setOfBits, List.getD_eq_getElem?_getD, hbs]
      have herase : ((setOfBits (p + 1) (bs ++ [true])).erase ⟨p, Nat.lt_succ_self p⟩).card =
          (setOfBits p bs).card := by
        refine Finset.card_bij (fun (j : Fin (p + 1)) hj =>
            (⟨j.val, by
              have hne : j ≠ ⟨p, Nat.lt_succ_self p⟩ := (Finset.mem_erase.mp hj).1
              have : j.val ≠ p := fun h => hne (Fin.ext h)
              omega⟩ : Fin p))
          (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ?_)
        · have hj' := (Finset.mem_erase.mp hj).2
          have hne : j ≠ ⟨p, Nat.lt_succ_self p⟩ := (Finset.mem_erase.mp hj).1
          have hlt : j.val < bs.length := by have : j.val ≠ p := fun h => hne (Fin.ext h); omega
          simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hj'
        · refine ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩, Fin.ext rfl⟩
          simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hlt : i.val < bs.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hi
      have hsucc := Finset.card_erase_add_one hmem_last
      omega

/-- Pointwise addition of two length-`(p + 1)` rows modulo `q`. -/
@[expose] def rowAddMod (q : ℕ) (r₁ r₂ : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (x + y) % q) r₁ r₂

/-- Pointwise subtraction `r₂ - r₁` of two length-`(p + 1)` rows modulo `q`. -/
@[expose] def rowSubMod (q : ℕ) (r₁ r₂ : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (y + q - x % q) % q) r₁ r₂

/-- Ranked Cauchy product of two length-`(p + 1)` rows modulo `q`. -/
@[expose] def rowConvMod (q : ℕ) (rA rB : List ℕ) : List ℕ :=
  (List.range rA.length).map fun r =>
    (((List.range (r + 1)).map fun j => rA.getD j 0 * rB.getD (r - j) 0).sum) % q

/-- Expand a single entry `(val, c)` into its length-`(p + 1)` ranked row modulo `q`. -/
@[expose] def rankRow (q p val c : ℕ) : List ℕ :=
  (List.range (p + 1)).map fun r => if r == c then val % q else 0

/-- Addition in the squarefree ring over `ZMod q` on LSB-indexed `2^p` tables. -/
@[expose] def sqAdd (q p : ℕ) (a b : List ℕ) : List ℕ :=
  zipTab (fun x y => (x + y) % q) p a b

/-- Multiplication (fast subset convolution) in the squarefree ring over `ZMod q` on LSB-indexed
`2^p` tables. -/
@[expose] def sqMul (q p : ℕ) (a b : List ℕ) : List ℕ :=
  let pc := popcountTable p
  let A₀ := zipTab (rankRow q p) p a pc
  let B₀ := zipTab (rankRow q p) p b pc
  let A₁ := (passStep (rowAddMod q))^[p] A₀
  let B₁ := (passStep (rowAddMod q))^[p] B₀
  let C₀ := zipTab (rowConvMod q) p A₁ B₁
  let C₁ := (passStep (rowSubMod q))^[p] C₀
  zipTab (fun row cRow => row.getD (cRow.headD 0) 0 % q) p C₁ (pc.map fun c => [c])

/-- Negation in the squarefree ring over `ZMod q` on LSB-indexed `2^p` tables. -/
@[expose] def sqNeg (q : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => (q - x % q) % q

/-- Scalar table of `0` of length `2^p`. -/
@[expose] def sqZero (p : ℕ) : List ℕ :=
  (fun L : List ℕ => L ++ L)^[p] [0]

/-- Scalar table of `1 % q` (supported on `∅`) of length `2^p`. -/
@[expose] def sqOne (q p : ℕ) : List ℕ :=
  ((fun x : List ℕ × List ℕ => (x.1 ++ x.2, x.2 ++ x.2))^[p] ([1 % q], [0])).1

/-! ### Exact algebraic correctness of `sqAdd`, `sqNeg`, `sqZero`, `sqOne`, and `sqMul` -/

/-- Canonical embedding of a `SubsetConvRing (Fin p) (ZMod q)` element as an LSB `2^p` table. -/
@[expose] def toTable (q p : ℕ) (a : SubsetConvRing (Fin p) (ZMod q)) : List ℕ :=
  tabulateLSB p fun bs => (a.toFun (setOfBits p bs)).val

private lemma val_cast_sub_mod {q : ℕ} [NeZero q] (x y : ZMod q) :
    (y.val + q - x.val % q) % q = (y - x).val := by
  have hx : x.val < q := ZMod.val_lt x
  rw [Nat.mod_eq_of_lt hx]
  have hcast : (((y.val + q - x.val) % q : ℕ) : ZMod q) = y - x := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast, Nat.mod_mod]

lemma sqZero_eq_toTable (q p : ℕ) :
    sqZero p = toTable q p 0 := by
  rw [toTable]
  induction p with
  | zero => simp [sqZero, tabulateLSB]
  | succ p ih =>
    rw [sqZero, Function.iterate_succ_apply', ← sqZero, ih, ← tabulateLSB_append_eq]
    simp

lemma sqOne_eq_toTable (q p : ℕ) :
    sqOne q p = toTable q p 1 := by
  have hone : 1 % q = (1 : ZMod q).val := by
    have h := ZMod.val_natCast (n := q) 1
    simpa using h.symm
  have hiter : ∀ k : ℕ,
      ((fun x : List ℕ × List ℕ => (x.1 ++ x.2, x.2 ++ x.2))^[k] ([1 % q], [0])) =
        (tabulateLSB k (fun bs => if setOfBits k bs = ∅ then (1 : ZMod q).val else 0),
          tabulateLSB k (fun _ => 0)) := by
    intro k
    induction k with
    | zero =>
      have h0 : setOfBits 0 [] = ∅ := by ext i; exact Fin.elim0 i
      simp [tabulateLSB, h0, hone]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ ?_
      · rw [← tabulateLSB_append_eq]
        refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun bs hbs => ?_)
          (tabulateLSB_congr fun bs hbs => ?_)
        · have heq : (setOfBits (k + 1) (bs ++ [false]) = ∅) ↔ (setOfBits k bs = ∅) := by
            simp only [Finset.eq_empty_iff_forall_notMem, setOfBits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro h i
              have hi := h ⟨i.val, by omega⟩
              have hlt : i.val < bs.length := by omega
              simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hi
            · intro h j
              by_cases hjp : j.val < k
              · have := h ⟨j.val, hjp⟩
                have hlt : j.val < bs.length := by omega
                simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using this
              · have hjeq : j.val = k := by omega
                simp [hjeq, List.getD_eq_getElem?_getD, hbs]
          by_cases h0 : setOfBits k bs = ∅ <;> simp [heq, h0]
        · have hne : setOfBits (k + 1) (bs ++ [true]) ≠ ∅ := by
            intro h
            have hmem :
                (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ setOfBits (k + 1) (bs ++ [true]) := by
              simp [setOfBits, List.getD_eq_getElem?_getD, hbs]
            rw [h] at hmem
            exact Finset.notMem_empty _ hmem
          simp [hne]
      · dsimp only
        rw [← tabulateLSB_append_eq]
  rw [sqOne, toTable, congrArg Prod.fst (hiter p)]
  refine tabulateLSB_congr fun bs _ => ?_
  by_cases h0 : setOfBits p bs = ∅ <;> simp [h0]

lemma sqAdd_eq_toTable (q p : ℕ) [NeZero q] (a b : SubsetConvRing (Fin p) (ZMod q)) :
    sqAdd q p (toTable q p a) (toTable q p b) = toTable q p (a + b) := by
  rw [sqAdd, toTable, toTable, toTable, zipTab_tabulateLSB]
  refine tabulateLSB_congr fun bs _ => ?_
  rw [SubsetConvRing.add_toFun, ZMod.val_add]

lemma sqNeg_eq_toTable (q p : ℕ) [NeZero q] (a : SubsetConvRing (Fin p) (ZMod q)) :
    sqNeg q (toTable q p a) = toTable q p (-a) := by
  rw [sqNeg, toTable, toTable, map_tabulateLSB]
  refine tabulateLSB_congr fun bs _ => ?_
  rw [SubsetConvRing.neg_toFun]
  simpa using val_cast_sub_mod (a.toFun (setOfBits p bs)) (0 : ZMod q)

private lemma yates_row_zeta_correct {q p : ℕ} [NeZero q]
    (G : Finset (Fin p) → Fin (p + 1) → ZMod q) :
    (passStep (rowAddMod q))^[p]
        (tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (G (setOfBits p bs) r).val) =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) =>
        (subsetZeta (fun S => G S r) (setOfBits p bs)).val := by
  cases p with
  | zero =>
    simp only [Function.iterate_zero, id_eq, tabulateLSB, List.cons.injEq, and_true]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_ofFn, subsetZeta]
    have h0 : setOfBits 0 [] = ∅ := by ext i; exact Fin.elim0 i
    simp [h0]
  | succ m =>
    have hstep : ∀ k ≤ m + 1,
        (passStep (rowAddMod q))^[k]
          (tabulateLSB (m + 1) fun bs =>
            List.ofFn fun r : Fin (m + 2) => (G (setOfBits (m + 1) bs) r).val) =
        tabulateLSB (m + 1) fun bs =>
          List.ofFn fun r : Fin (m + 2) =>
            (yatesTransform (1 : ℕ) ((List.finRange (m + 1)).take k) (fun S => G S r)
              (setOfBits (m + 1) (bs.rotate (m + 1 - k)))).val := by
      intro k hk
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, List.take_zero, yatesTransform_nil, Nat.sub_zero]
        refine tabulateLSB_congr fun bs hbs => ?_
        have hrot : bs.rotate (m + 1) = bs := by rw [← hbs, List.rotate_length]
        rw [hrot]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        rw [passStep_tabulateLSB_rotate (Nat.succ_pos m) (show k < m + 1 by omega)
          (rowAddMod q) (fun S => List.ofFn fun r : Fin (m + 2) =>
            (yatesTransform (1 : ℕ) ((List.finRange (m + 1)).take k) (fun T => G T r) S).val)]
        refine tabulateLSB_congr fun bs _ => ?_
        have htake : (List.finRange (m + 1)).take (k + 1) =
            (List.finRange (m + 1)).take k ++ [⟨k, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        simp_rw [htake, yatesTransform_append, yatesTransform_cons, yatesTransform_nil]
        refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
        · split_ifs <;> simp [rowAddMod]
        · have hjlt : j < m + 2 := by simp only [List.length_ofFn] at hj₂; exact hj₂
          split_ifs with hmem
          · simp only [rowAddMod, List.getElem_zipWith, List.getElem_ofFn, yatesPass, hmem,
              ↓reduceIte, one_smul]
            rw [add_comm (yatesTransform _ _ _ _), ZMod.val_add]
          · simp only [List.getElem_ofFn, yatesPass, hmem, ↓reduceIte]
    have hfull := hstep (m + 1) le_rfl
    rw [Nat.sub_self, List.take_of_length_le (by simp)] at hfull
    rw [hfull]
    refine tabulateLSB_congr fun bs _ => ?_
    simp only [List.rotate_zero]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_ofFn]
    rw [yatesTransform_one_eq_subsetZeta (List.nodup_finRange (m + 1))
      (fun i => List.mem_finRange i)]

private lemma yates_row_mobius_correct {q p : ℕ} [NeZero q]
    (G : Finset (Fin p) → Fin (p + 1) → ZMod q) :
    (passStep (rowSubMod q))^[p]
        (tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (G (setOfBits p bs) r).val) =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) =>
        (subsetMobius (fun S => G S r) (setOfBits p bs)).val := by
  cases p with
  | zero =>
    simp only [Function.iterate_zero, id_eq, tabulateLSB, List.cons.injEq, and_true]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_ofFn, subsetMobius]
    have h0 : setOfBits 0 [] = ∅ := by ext i; exact Fin.elim0 i
    simp [h0]
  | succ m =>
    have hstep : ∀ k ≤ m + 1,
        (passStep (rowSubMod q))^[k]
          (tabulateLSB (m + 1) fun bs =>
            List.ofFn fun r : Fin (m + 2) => (G (setOfBits (m + 1) bs) r).val) =
        tabulateLSB (m + 1) fun bs =>
          List.ofFn fun r : Fin (m + 2) =>
            (yatesTransform (-1 : ℤ) ((List.finRange (m + 1)).take k) (fun S => G S r)
              (setOfBits (m + 1) (bs.rotate (m + 1 - k)))).val := by
      intro k hk
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, List.take_zero, yatesTransform_nil, Nat.sub_zero]
        refine tabulateLSB_congr fun bs hbs => ?_
        have hrot : bs.rotate (m + 1) = bs := by rw [← hbs, List.rotate_length]
        rw [hrot]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        rw [passStep_tabulateLSB_rotate (Nat.succ_pos m) (show k < m + 1 by omega)
          (rowSubMod q) (fun S => List.ofFn fun r : Fin (m + 2) =>
            (yatesTransform (-1 : ℤ) ((List.finRange (m + 1)).take k) (fun T => G T r) S).val)]
        refine tabulateLSB_congr fun bs _ => ?_
        have htake : (List.finRange (m + 1)).take (k + 1) =
            (List.finRange (m + 1)).take k ++ [⟨k, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        simp_rw [htake, yatesTransform_append, yatesTransform_cons, yatesTransform_nil]
        refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
        · split_ifs <;> simp [rowSubMod]
        · have hjlt : j < m + 2 := by simp only [List.length_ofFn] at hj₂; exact hj₂
          split_ifs with hmem
          · simp only [rowSubMod, List.getElem_zipWith, List.getElem_ofFn, yatesPass, hmem,
              ↓reduceIte, neg_smul, one_zsmul, ← sub_eq_add_neg]
            exact val_cast_sub_mod _ _
          · simp only [List.getElem_ofFn, yatesPass, hmem, ↓reduceIte]
    have hfull := hstep (m + 1) le_rfl
    rw [Nat.sub_self, List.take_of_length_le (by simp)] at hfull
    rw [hfull]
    refine tabulateLSB_congr fun bs _ => ?_
    simp only [List.rotate_zero]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_ofFn]
    rw [yatesTransform_neg_one_apply (List.nodup_finRange (m + 1)) _
      (fun i _ => List.mem_toFinset.mpr (List.mem_finRange i))]

private lemma rankRow_eq_ofFn {q p : ℕ} [NeZero q] (a : SubsetConvRing (Fin p) (ZMod q))
    (S : Finset (Fin p)) :
    rankRow q p (a.toFun S).val S.card =
      List.ofFn fun r : Fin (p + 1) =>
        ((if S.card = r.val then a.toFun S else 0 : ZMod q)).val := by
  refine List.ext_getElem (by simp [rankRow]) fun j hj₁ hj₂ => ?_
  have hjlt : j < p + 1 := by simpa using hj₂
  simp only [rankRow, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hEq : S.card = j
  · simp [hEq, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · have hbf : (j == S.card) = false := beq_false_of_ne (Ne.symm hEq)
    simp [hbf, hEq]

private lemma list_sum_range_eq_fin_sum (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ j : Fin m, g j.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Fin.sum_univ_castSucc, ih]
    rfl

private lemma rowConvMod_eq_ofFn {q p : ℕ} [NeZero q] (fA fB : Fin (p + 1) → ZMod q) :
    rowConvMod q (List.ofFn fun r => (fA r).val) (List.ofFn fun r => (fB r).val) =
      List.ofFn fun r : Fin (p + 1) =>
        (∑ j : Fin (r.val + 1),
          fA ⟨j.val, by omega⟩ * fB ⟨r.val - j.val, by omega⟩).val := by
  refine List.ext_getElem (by simp [rowConvMod]) fun r hr₁ hr₂ => ?_
  have hrlt : r < p + 1 := by simpa using hr₂
  simp only [rowConvMod, List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hsum :
      (((List.range (r + 1)).map fun j =>
          (List.ofFn fun i : Fin (p + 1) => (fA i).val).getD j 0 *
          (List.ofFn fun i : Fin (p + 1) => (fB i).val).getD (r - j) 0).sum : ZMod q) =
      ∑ j : Fin (r + 1), fA ⟨j.val, by omega⟩ * fB ⟨r - j.val, by omega⟩ := by
    rw [list_sum_range_eq_fin_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : j.val < p + 1 := by omega
    have hj2 : r - j.val < p + 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj1, hj2, ↓reduceDIte,
      Option.getD_some, ZMod.natCast_zmod_val]
  rw [← hsum, ZMod.val_natCast]

/-- **Exact algebraic correctness of `sqMul`**: fast subset convolution on LSB-indexed `2^p` tables
computes exact multiplication in `SubsetConvRing (Fin p) (ZMod q)` (`main.tex:505-510`). -/
theorem sqMul_eq_toTable (q p : ℕ) [NeZero q] (a b : SubsetConvRing (Fin p) (ZMod q)) :
    sqMul q p (toTable q p a) (toTable q p b) = toTable q p (a * b) := by
  let rA : Finset (Fin p) → Fin (p + 1) → ZMod q := fun S r =>
    if S.card = r.val then a.toFun S else 0
  let rB : Finset (Fin p) → Fin (p + 1) → ZMod q := fun S r =>
    if S.card = r.val then b.toFun S else 0
  let zA : Finset (Fin p) → Fin (p + 1) → ZMod q := fun S r => subsetZeta (fun T => rA T r) S
  let zB : Finset (Fin p) → Fin (p + 1) → ZMod q := fun S r => subsetZeta (fun T => rB T r) S
  let cAB : Finset (Fin p) → Fin (p + 1) → ZMod q := fun S r =>
    ∑ j : Fin (r.val + 1), zA S ⟨j.val, by omega⟩ * zB S ⟨r.val - j.val, by omega⟩
  have hA0 : zipTab (rankRow q p) p (toTable q p a) (popcountTable p) =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (rA (setOfBits p bs) r).val := by
    rw [toTable, popcountTable_eq_tabulateLSB, zipTab_tabulateLSB]
    exact tabulateLSB_congr fun bs _ => rankRow_eq_ofFn a (setOfBits p bs)
  have hB0 : zipTab (rankRow q p) p (toTable q p b) (popcountTable p) =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (rB (setOfBits p bs) r).val := by
    rw [toTable, popcountTable_eq_tabulateLSB, zipTab_tabulateLSB]
    exact tabulateLSB_congr fun bs _ => rankRow_eq_ofFn b (setOfBits p bs)
  have hA1 : (passStep (rowAddMod q))^[p]
        (zipTab (rankRow q p) p (toTable q p a) (popcountTable p)) =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (zA (setOfBits p bs) r).val := by
    rw [hA0]; exact yates_row_zeta_correct rA
  have hB1 : (passStep (rowAddMod q))^[p]
        (zipTab (rankRow q p) p (toTable q p b) (popcountTable p)) =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (zB (setOfBits p bs) r).val := by
    rw [hB0]; exact yates_row_zeta_correct rB
  set C₀ := zipTab (rowConvMod q) p
    ((passStep (rowAddMod q))^[p] (zipTab (rankRow q p) p (toTable q p a) (popcountTable p)))
    ((passStep (rowAddMod q))^[p] (zipTab (rankRow q p) p (toTable q p b) (popcountTable p)))
  have hC0 : C₀ =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) => (cAB (setOfBits p bs) r).val := by
    dsimp only [C₀]
    rw [hA1, hB1, zipTab_tabulateLSB]
    exact tabulateLSB_congr fun bs _ =>
      rowConvMod_eq_ofFn (zA (setOfBits p bs)) (zB (setOfBits p bs))
  have hC1 : (passStep (rowSubMod q))^[p] C₀ =
      tabulateLSB p fun bs => List.ofFn fun r : Fin (p + 1) =>
        (subsetMobius (fun T => cAB T r) (setOfBits p bs)).val := by
    rw [hC0]; exact yates_row_mobius_correct cAB
  dsimp only [sqMul]
  change zipTab (fun row cRow => row.getD (cRow.headD 0) 0 % q) p
    ((passStep (rowSubMod q))^[p] C₀) ((popcountTable p).map fun c => [c]) = _
  rw [hC1, popcountTable_eq_tabulateLSB, map_tabulateLSB, zipTab_tabulateLSB, toTable]
  refine tabulateLSB_congr fun bs _ => ?_
  set S := setOfBits p bs
  have hSlt : S.card < p + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
  simp only [List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hSlt, ↓reduceDIte,
    Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _), SubsetConvRing.mul_toFun]
  congr 1
  have hmob_sum : subsetMobius (fun T => cAB T ⟨S.card, hSlt⟩) S =
      ∑ j : Fin (S.card + 1),
        coveringProduct (fun T => rA T ⟨j.val, by omega⟩)
          (fun T => rB T ⟨S.card - j.val, by omega⟩) S := by
    simp only [cAB, subsetMobius, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcov := congrFun (coveringProduct_eq_subsetMobius
      (fun T => rA T ⟨j.val, by omega⟩) (fun T => rB T ⟨S.card - j.val, by omega⟩)) S
    rw [hcov, subsetMobius]
  rw [hmob_sum]
  have hterm : ∀ j : Fin (S.card + 1),
      coveringProduct (fun T => rA T ⟨j.val, by omega⟩)
        (fun T => rB T ⟨S.card - j.val, by omega⟩) S =
      subsetConvolution (fun T => rA T ⟨j.val, by omega⟩)
        (fun T => rB T ⟨S.card - j.val, by omega⟩) S := fun j =>
    coveringProduct_eq_subsetConvolution (t₁ := j.val) (t₂ := S.card - j.val)
      (fun A hA => by by_contra hne; exact hA (by simp [rA, hne]))
      (fun B hB => by by_contra hne; exact hB (by simp [rB, hne])) (by omega)
  simp_rw [hterm]
  simp only [subsetConvolution]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAsub : A ⊆ S := mem_powerset.mp hA
  have hAle : A.card ≤ S.card := Finset.card_le_card hAsub
  rw [Finset.sum_eq_single (⟨A.card, by omega⟩ : Fin (S.card + 1))]
  · simp [rA, rB, Finset.card_sdiff_of_subset hAsub]
  · intro j _ hne
    have hvalne : A.card ≠ j.val := fun h => hne (Fin.ext h.symm)
    simp [rA, hvalne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Semantic API lemmas for bit-indexed tables and squarefree-ring operations -/

lemma evens_nil {α : Type*} : evens ([] : List α) = [] := rfl

lemma evens_singleton {α : Type*} (a : α) : evens [a] = [a] := rfl

lemma evens_cons_cons {α : Type*} (a b : α) (rest : List α) :
    evens (a :: b :: rest) = a :: evens rest := rfl

lemma odds_nil {α : Type*} : odds ([] : List α) = [] := rfl

lemma odds_singleton {α : Type*} (a : α) : odds [a] = [] := rfl

lemma odds_cons_cons {α : Type*} (a b : α) (rest : List α) :
    odds (a :: b :: rest) = b :: odds rest := rfl

lemma passOddsList_nil {α β : Type*} (f : α → α → β) : passOddsList f [] = [] := rfl

lemma passOddsList_singleton {α β : Type*} (f : α → α → β) (a : α) :
    passOddsList f [a] = [] := rfl

lemma passOddsList_cons_cons {α β : Type*} (f : α → α → β) (a b : α) (rest : List α) :
    passOddsList f (a :: b :: rest) = f a b :: passOddsList f rest := rfl

lemma passStep_eq_append {α : Type*} (f : α → α → α) (L : List α) :
    passStep f L = evens L ++ passOddsList f L := rfl

lemma unshuffle_eq_append {α : Type*} (L : List α) : unshuffle L = evens L ++ odds L := rfl

lemma zipTab_eq_passOddsList {α β : Type*} (f : α → α → β) (p : ℕ) (a b : List α) :
    zipTab f p a b = passOddsList f (unshuffle^[p] (a ++ b)) := rfl

lemma length_evens {α : Type*} (L : List α) : (evens L).length = (L.length + 1) / 2 := by
  match L with
  | [] => simp [evens]
  | [_] => simp [evens]
  | _ :: _ :: rest => simp only [evens, List.length_cons, length_evens rest]; omega

lemma length_odds {α : Type*} (L : List α) : (odds L).length = L.length / 2 := by
  match L with
  | [] => simp [odds]
  | [_] => simp [odds]
  | _ :: _ :: rest => simp only [odds, List.length_cons, length_odds rest]; omega

lemma length_unshuffle {α : Type*} (L : List α) : (unshuffle L).length = L.length := by
  rw [unshuffle, List.length_append, length_evens, length_odds]; omega

lemma mem_evens_imp {α : Type*} {L : List α} {x : α} (h : x ∈ evens L) : x ∈ L := by
  match L with
  | [] => simp [evens] at h
  | [a] => simpa [evens] using h
  | a :: b :: rest =>
    simp only [evens, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_evens_imp h))

lemma mem_odds_imp {α : Type*} {L : List α} {x : α} (h : x ∈ odds L) : x ∈ L := by
  match L with
  | [] => simp [odds] at h
  | [_] => simp [odds] at h
  | a :: b :: rest =>
    simp only [odds, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_odds_imp h))

lemma mem_unshuffle_imp {α : Type*} {L : List α} {x : α} (h : x ∈ unshuffle L) : x ∈ L := by
  rcases List.mem_append.mp h with h | h
  · exact mem_evens_imp h
  · exact mem_odds_imp h

lemma length_passOddsList {α β : Type*} (f : α → α → β) (L : List α) :
    (passOddsList f L).length = L.length / 2 := by
  match L with
  | [] => simp [passOddsList]
  | [_] => simp [passOddsList]
  | _ :: _ :: rest =>
    simp only [passOddsList, List.length_cons, length_passOddsList f rest]; omega

lemma mem_passOddsList_imp {α β : Type*} {f : α → α → β} {L : List α} {y : β}
    (h : y ∈ passOddsList f L) : ∃ a ∈ L, ∃ b ∈ L, y = f a b := by
  match L with
  | [] => simp [passOddsList] at h
  | [_] => simp [passOddsList] at h
  | a :: b :: rest =>
    simp only [passOddsList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_passOddsList_imp h
      exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),
        v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), rfl⟩

lemma length_passStep {α : Type*} (f : α → α → α) (L : List α) :
    (passStep f L).length = L.length := by
  rw [passStep, List.length_append, length_evens, length_passOddsList]; omega

lemma length_passStep_le {α : Type*} (f : α → α → α) (L : List α) :
    (passStep f L).length ≤ L.length :=
  (length_passStep f L).le

lemma mem_passStep_imp {α : Type*} {f : α → α → α} {L : List α} {y : α}
    (h : y ∈ passStep f L) : y ∈ L ∨ ∃ a ∈ L, ∃ b ∈ L, y = f a b := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (mem_evens_imp h)
  · exact Or.inr (mem_passOddsList_imp h)

lemma mem_iterate_unshuffle_imp {α : Type*} {L : List α} {k : ℕ} {x : α}
    (h : x ∈ unshuffle^[k] L) : x ∈ L := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (mem_unshuffle_imp h)

lemma length_iterate_unshuffle {α : Type*} (L : List α) (k : ℕ) :
    (unshuffle^[k] L).length = L.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', length_unshuffle, ih]

lemma length_zipTab {α β : Type*} (f : α → α → β) (p : ℕ) (a b : List α) :
    (zipTab f p a b).length = (a.length + b.length) / 2 := by
  rw [zipTab, length_passOddsList, length_iterate_unshuffle, List.length_append]

lemma mem_zipTab_imp {α β : Type*} {f : α → α → β} {p : ℕ} {a b : List α} {y : β}
    (h : y ∈ zipTab f p a b) : ∃ u ∈ a ++ b, ∃ v ∈ a ++ b, y = f u v := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_passOddsList_imp h
  exact ⟨u, mem_iterate_unshuffle_imp hu, v, mem_iterate_unshuffle_imp hv, rfl⟩

lemma mem_setOfBits_iff {n : ℕ} {bs : List Bool} {j : Fin n} :
    j ∈ setOfBits n bs ↔ bs.getD j.val false = true := by
  simp [setOfBits]

lemma tabulateLSB_zero {α : Type*} (f : List Bool → α) : tabulateLSB 0 f = [f []] := rfl

lemma tabulateLSB_succ {α : Type*} (m : ℕ) (f : List Bool → α) :
    tabulateLSB (m + 1) f =
      interleave (tabulateLSB m fun bs => f (false :: bs))
        (tabulateLSB m fun bs => f (true :: bs)) := rfl

lemma mem_tabulateLSB_imp {α : Type*} {m : ℕ} {f : List Bool → α} {y : α}
    (hy : y ∈ tabulateLSB m f) : ∃ bs : List Bool, bs.length = m ∧ y = f bs := by
  induction m generalizing f with
  | zero =>
    simp only [tabulateLSB, List.mem_singleton] at hy
    exact ⟨[], rfl, hy⟩
  | succ m ih =>
    have hmi : ∀ (xs ys : List α) (z : α), z ∈ interleave xs ys → z ∈ xs ∨ z ∈ ys := by
      intro xs ys z hz
      fun_induction interleave xs ys with
      | case1 ys => exact Or.inr hz
      | case2 x xs ys ih' =>
        rcases List.mem_cons.mp hz with rfl | h
        · exact Or.inl List.mem_cons_self
        · rcases ih' h with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (List.mem_cons_of_mem _ h2)
    rw [tabulateLSB] at hy
    rcases hmi _ _ y hy with h1 | h2
    · obtain ⟨bs, hbs, rfl⟩ := ih h1
      exact ⟨false :: bs, by simp [hbs], rfl⟩
    · obtain ⟨bs, hbs, rfl⟩ := ih h2
      exact ⟨true :: bs, by simp [hbs], rfl⟩

lemma popcountStep_eq_append (L : List ℕ) : popcountStep L = L ++ L.map (· + 1) := rfl

lemma rankRow_eq_map (q p val c : ℕ) :
    rankRow q p val c = (List.range (p + 1)).map fun r => if r == c then val % q else 0 := rfl

lemma rowAddMod_eq_zipWith (q : ℕ) (r₁ r₂ : List ℕ) :
    rowAddMod q r₁ r₂ = List.zipWith (fun x y => (x + y) % q) r₁ r₂ := rfl

lemma rowSubMod_eq_zipWith (q : ℕ) (r₁ r₂ : List ℕ) :
    rowSubMod q r₁ r₂ = List.zipWith (fun x y => (y + q - x % q) % q) r₁ r₂ := rfl

lemma rowConvMod_eq_map (q : ℕ) (rA rB : List ℕ) :
    rowConvMod q rA rB = (List.range rA.length).map fun r =>
      (((List.range (r + 1)).map fun j => rA.getD j 0 * rB.getD (r - j) 0).sum) % q := rfl

lemma toTable_eq_tabulateLSB (q p : ℕ) (a : SubsetConvRing (Fin p) (ZMod q)) :
    toTable q p a = tabulateLSB p fun bs => (a.toFun (setOfBits p bs)).val := rfl

lemma length_toTable (q p : ℕ) (a : SubsetConvRing (Fin p) (ZMod q)) :
    (toTable q p a).length = 2 ^ p :=
  length_tabulateLSB p _

lemma sqAdd_eq_zipTab (q p : ℕ) (a b : List ℕ) :
    sqAdd q p a b = zipTab (fun x y => (x + y) % q) p a b := rfl

lemma length_sqAdd (q p : ℕ) (a b : List ℕ) :
    (sqAdd q p a b).length = (a.length + b.length) / 2 :=
  length_zipTab _ p a b

lemma sqNeg_eq_map (q : ℕ) (a : List ℕ) :
    sqNeg q a = a.map fun x => (q - x % q) % q := rfl

lemma length_sqNeg (q : ℕ) (a : List ℕ) : (sqNeg q a).length = a.length :=
  List.length_map _

lemma length_sqMul_le_max (q p : ℕ) (a b : List ℕ) :
    (sqMul q p a b).length ≤ max (max a.length b.length) (2 ^ p) := by
  have hpc : (popcountTable p).length = 2 ^ p := by
    rw [popcountTable_eq_tabulateLSB, length_tabulateLSB]
  have hpass : ∀ {α : Type} (f : α → α → α) (k : ℕ) (L : List α),
      ((passStep f)^[k] L).length = L.length := by
    intro α f k L
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', length_passStep, ih]
  dsimp only [sqMul]
  rw [length_zipTab, hpass, length_zipTab, hpass, hpass, length_zipTab, length_zipTab,
    List.length_map, hpc]
  omega

lemma length_sqMul_le_of_le (q p : ℕ) (a b : List ℕ)
    (ha : a.length ≤ 2 ^ p) (hb : b.length ≤ 2 ^ p) :
    (sqMul q p a b).length ≤ 2 ^ p :=
  (length_sqMul_le_max q p a b).trans (max_le (max_le ha hb) le_rfl)

end Papers.arxiv_2509_12347
