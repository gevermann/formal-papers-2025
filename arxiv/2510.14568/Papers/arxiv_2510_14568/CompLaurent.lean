module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2510_14568.InvariantlySimple
public import Papers.arxiv_2510_14568.LinearCAChar

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Computable Laurent Polynomials and Abelian Invariantly Simple Decidability

Provides a fully computable sparse Laurent polynomial ring `CompLaurent R` (zero `noncomputable` /
zero `Classical.choice` in executable definitions) bridged via an injective ring homomorphism to
`LaurentPolynomial R`, together with computable characteristic polynomial coefficients, computable
`X`-order / `X`-degree bounds, and computable injectivity, positive expansivity, and expansivity
decision procedures on `(ℤ/pℤ)^m` and on all finite abelian invariantly simple groups.

## Main definitions

- `CompLaurent`: computable sparse Laurent polynomials over any `[CommRing R] [DecidableEq R]`.
- `compOrdX`, `compDegX`, `compCharpoly`: computable order, degree, and characteristic polynomial
  coefficients via `Matrix.det` over `CompLaurent (CompLaurent R)`.
- `LocalGCA.mapEquiv`, `LocalGCA.toCompMatrix`, `decideInjectiveMatrix`,
  `decidePositivelyExpansiveMatrix`, `decideExpansiveMatrix`: computable matrix decision procedures
  over `(ℤ/pℤ)^m`.
- `decideInjectiveAbelianIS`, `decideExpansiveAbelianIS`: computable decision procedures on any
  finite abelian invariantly simple group `G`.

## Main results

- `decideInjectiveMatrix_eq_true_iff`, `decidePositivelyExpansiveMatrix_eq_true_iff`,
  `decideExpansiveMatrix_eq_true_iff`: exact soundness and completeness on `(ℤ/pℤ)^m`.
- `decideInjectiveAbelianIS_eq_true_iff`, `decideExpansiveAbelianIS_eq_true_iff`: exact soundness
  and completeness on any nontrivial finite abelian invariantly simple group.
-/

public section

namespace Papers.arxiv_2510_14568

open LaurentPolynomial Matrix

/-! ### Conjugation of `LocalGCA` along a group isomorphism -/

/-- Conjugate a `LocalGCA G ρ` along a group isomorphism `e : G ≃* H`. -/
def LocalGCA.mapEquiv {G H : Type*} [Group G] [Group H] {ρ : ℕ}
    (L : LocalGCA G ρ) (e : G ≃* H) : LocalGCA H ρ where
  localRule :=
    { toFun := fun w ↦ e (L.localRule (fun k ↦ e.symm (w k)))
      map_one' := by
        have h1 : (fun _ : Fin (2 * ρ + 1) ↦ e.symm (1 : H)) = 1 := funext fun _ ↦ map_one e.symm
        change e (L.localRule (fun _ ↦ e.symm 1)) = 1
        rw [h1, map_one, map_one]
      map_mul' := fun w₁ w₂ ↦ by
        have hm : (fun k ↦ e.symm ((w₁ * w₂) k)) =
            (fun k ↦ e.symm (w₁ k)) * (fun k ↦ e.symm (w₂ k)) :=
          funext fun k ↦ map_mul e.symm (w₁ k) (w₂ k)
        change e (L.localRule (fun k ↦ e.symm ((w₁ * w₂) k))) = _
        rw [hm, map_mul, map_mul] }

theorem LocalGCA.mapEquiv_toGCA {G H : Type*} [Group G] [Group H] {ρ : ℕ}
    (L : LocalGCA G ρ) (e : G ≃* H) :
    (L.mapEquiv e).toGCA = L.toGCA.mapEquiv e := by
  apply GCA.ext
  apply MonoidHom.ext
  intro c
  funext i
  change (L.mapEquiv e).toGCA c i = L.toGCA.mapEquiv e c i
  rw [GCA.mapEquiv_apply, LocalGCA.toGCA_apply, LocalGCA.toGCA_apply]
  rfl

private theorem localGCA_eval_single {A : Type*} [Group A] {ρ : ℕ}
    (M : LocalGCA A ρ) (k : Fin (2 * ρ + 1)) (a : A) :
    M.toGCA (fun z ↦ if z = (k : ℤ) - (ρ : ℤ) then a else 1) 0 = M.compHom k a := by
  rw [LocalGCA.toGCA_apply, M.localRule_eq_prod_compHom]
  have hprod : ∀ l : List (Fin (2 * ρ + 1)), l.Nodup →
      (l.map fun j ↦ M.compHom j (LocalGCA.window ρ
        (fun z ↦ if z = (k : ℤ) - (ρ : ℤ) then a else 1) 0 j)).prod =
      if k ∈ l then M.compHom k a else 1 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, ih hnd.2]
      by_cases hjk : j = k
      · subst hjk
        have hw : LocalGCA.window ρ (fun z ↦ if z = (j : ℤ) - (ρ : ℤ) then a else 1) 0 j = a := by
          rw [LocalGCA.window_apply]; simp
        rw [hw]; simp [hnd.1]
      · have hw : LocalGCA.window ρ (fun z ↦ if z = (k : ℤ) - (ρ : ℤ) then a else 1) 0 j = 1 := by
          rw [LocalGCA.window_apply]
          have hne : (j : ℤ) - (ρ : ℤ) ≠ (k : ℤ) - (ρ : ℤ) := by
            intro hEq
            apply hjk; ext; omega
          simp [hne]
        rw [hw, map_one, one_mul]; simp [Ne.symm hjk]
  rw [hprod (List.finRange (2 * ρ + 1)) (List.nodup_finRange _)]
  simp [List.mem_finRange]

theorem LocalGCA.mapEquiv_compHom {G H : Type*} [Group G] [Group H] {ρ : ℕ}
    (L : LocalGCA G ρ) (e : G ≃* H) (k : Fin (2 * ρ + 1)) (h : H) :
    (L.mapEquiv e).compHom k h = e (L.compHom k (e.symm h)) := by
  rw [← localGCA_eval_single (L.mapEquiv e) k h, L.mapEquiv_toGCA e, GCA.mapEquiv_apply,
    ← localGCA_eval_single L k (e.symm h)]
  refine congrArg (fun c ↦ e (L.toGCA c 0)) (funext fun z ↦ ?_)
  split_ifs
  · rfl
  · exact map_one e.symm

/-! ### Computable sparse Laurent polynomials `CompLaurent R` -/

/-- Computable sparse Laurent polynomials over `R` represented by a canonical finite support
`supp : Finset ℤ` and coefficient function `fn : ℤ → R`. -/
structure CompLaurent (R : Type*) [Zero R] [DecidableEq R] where
  /-- Exact set of exponents with nonzero coefficient. -/
  supp : Finset ℤ
  /-- Coefficient function `ℤ → R`. -/
  fn : ℤ → R
  /-- Exact support invariant. -/
  mem_supp : ∀ z : ℤ, z ∈ supp ↔ fn z ≠ 0

theorem CompLaurent.ext {R : Type*} [Zero R] [DecidableEq R] {f g : CompLaurent R}
    (h : ∀ z : ℤ, f.fn z = g.fn z) : f = g := by
  have hfn : f.fn = g.fn := funext h
  have hsupp : f.supp = g.supp := by
    ext z; rw [f.mem_supp, g.mem_supp, h z]
  cases f; cases g
  dsimp only at hfn hsupp
  subst hfn; subst hsupp; rfl

theorem CompLaurent.ext_iff {R : Type*} [Zero R] [DecidableEq R] {f g : CompLaurent R} :
    f = g ↔ ∀ z ∈ f.supp ∪ g.supp, f.fn z = g.fn z := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    apply CompLaurent.ext
    intro z
    by_cases hz : z ∈ f.supp ∪ g.supp
    · exact h z hz
    · rw [Finset.mem_union, not_or] at hz
      have hf0 : f.fn z = 0 := not_not.mp fun hne ↦ hz.1 ((f.mem_supp z).mpr hne)
      have hg0 : g.fn z = 0 := not_not.mp fun hne ↦ hz.2 ((g.mem_supp z).mpr hne)
      rw [hf0, hg0]

instance instDecidableEqCompLaurent {R : Type*} [Zero R] [DecidableEq R] :
    DecidableEq (CompLaurent R) := fun f g ↦
  decidable_of_iff (∀ z ∈ f.supp ∪ g.supp, f.fn z = g.fn z) CompLaurent.ext_iff.symm

section CompLaurentRing

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Embedding of `CompLaurent R` into Mathlib's `LaurentPolynomial R` (used in proofs only). -/
noncomputable def CompLaurent.toLaurentFun (f : CompLaurent R) : LaurentPolynomial R :=
  ∑ a ∈ f.supp, C (f.fn a) * T a

theorem CompLaurent.toLaurentFun_coeff (f : CompLaurent R) (z : ℤ) :
    (f.toLaurentFun).coeff z = f.fn z := by
  unfold CompLaurent.toLaurentFun
  rw [coeff_sum_laurent]
  by_cases hz : z ∈ f.supp
  · rw [Finset.sum_eq_single z]
    · simp [LaurentPolynomial.coeff_C_mul]
    · intro a _ haz
      rw [LaurentPolynomial.coeff_C_mul, coeff_T]
      simp [haz]
    · intro h; exact absurd hz h
  · have h0 : f.fn z = 0 := not_not.mp fun hne ↦ hz ((f.mem_supp z).mpr hne)
    rw [h0]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haz : a ≠ z := fun h ↦ hz (h ▸ ha)
    rw [LaurentPolynomial.coeff_C_mul, coeff_T]
    simp [haz]

theorem CompLaurent.toLaurentFun_injective :
    Function.Injective (CompLaurent.toLaurentFun (R := R)) := fun f g h ↦
  CompLaurent.ext fun z ↦ by
    rw [← f.toLaurentFun_coeff z, ← g.toLaurentFun_coeff z, h]

/-- Computable zero in `CompLaurent R`. -/
def CompLaurent.zero : CompLaurent R :=
  ⟨∅, fun _ ↦ 0, by simp⟩

/-- Computable one in `CompLaurent R`. -/
def CompLaurent.one : CompLaurent R :=
  ⟨if (1 : R) = 0 then ∅ else {0}, fun z ↦ if z = 0 then 1 else 0, fun z ↦ by
    by_cases h1 : (1 : R) = 0
    · simp [h1]
    · by_cases hz : z = 0 <;> simp [h1, hz]⟩

/-- Computable addition in `CompLaurent R`. -/
def CompLaurent.add (f g : CompLaurent R) : CompLaurent R :=
  ⟨(f.supp ∪ g.supp).filter fun z ↦ f.fn z + g.fn z ≠ 0, fun z ↦ f.fn z + g.fn z, fun z ↦ by
    rw [Finset.mem_filter, Finset.mem_union]
    constructor
    · exact fun h ↦ h.2
    · intro hne
      refine ⟨?_, hne⟩
      by_contra hnot
      rw [not_or] at hnot
      have hf0 : f.fn z = 0 := not_not.mp fun h ↦ hnot.1 ((f.mem_supp z).mpr h)
      have hg0 : g.fn z = 0 := not_not.mp fun h ↦ hnot.2 ((g.mem_supp z).mpr h)
      exact hne (by simp [hf0, hg0])⟩

/-- Computable negation in `CompLaurent R`. -/
def CompLaurent.neg (f : CompLaurent R) : CompLaurent R :=
  ⟨f.supp, fun z ↦ -f.fn z, fun z ↦ by rw [f.mem_supp, neg_ne_zero]⟩

/-- Computable multiplication in `CompLaurent R`. -/
def CompLaurent.mul (f g : CompLaurent R) : CompLaurent R :=
  let cand : Finset ℤ := f.supp.biUnion fun a ↦ g.supp.image (a + ·)
  let h : ℤ → R := fun z ↦ ∑ a ∈ f.supp, f.fn a * g.fn (z - a)
  ⟨cand.filter fun z ↦ h z ≠ 0, h, fun z ↦ by
    rw [Finset.mem_filter]
    constructor
    · exact fun hz ↦ hz.2
    · intro hne
      refine ⟨?_, hne⟩
      by_contra hnot
      apply hne
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hb0 : g.fn (z - a) = 0 := by
        by_contra hbne
        have hbmem : z - a ∈ g.supp := (g.mem_supp (z - a)).mpr hbne
        apply hnot
        rw [Finset.mem_biUnion]
        exact ⟨a, ha, Finset.mem_image.mpr ⟨z - a, hbmem, by omega⟩⟩
      rw [hb0, mul_zero]⟩

private theorem toLaurentFun_zero : (CompLaurent.zero (R := R)).toLaurentFun = 0 := by
  ext z
  rw [CompLaurent.toLaurentFun_coeff]
  simp [CompLaurent.zero]

private theorem toLaurentFun_one : (CompLaurent.one (R := R)).toLaurentFun = 1 := by
  ext z
  rw [CompLaurent.toLaurentFun_coeff, LaurentPolynomial.coeff_one]
  rfl

private theorem toLaurentFun_add (f g : CompLaurent R) :
    (CompLaurent.add f g).toLaurentFun = f.toLaurentFun + g.toLaurentFun := by
  ext z
  rw [CompLaurent.toLaurentFun_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    CompLaurent.toLaurentFun_coeff, CompLaurent.toLaurentFun_coeff]
  rfl

private theorem toLaurentFun_neg (f : CompLaurent R) :
    (CompLaurent.neg f).toLaurentFun = -f.toLaurentFun := by
  ext z
  rw [CompLaurent.toLaurentFun_coeff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    CompLaurent.toLaurentFun_coeff]
  rfl

private theorem toLaurentFun_mul (f g : CompLaurent R) :
    (CompLaurent.mul f g).toLaurentFun = f.toLaurentFun * g.toLaurentFun := by
  classical
  ext z
  rw [CompLaurent.toLaurentFun_coeff, coeff_mul_eq_sum]
  have hsupp : (f.toLaurentFun).coeff.support = f.supp := by
    ext a
    rw [Finsupp.mem_support_iff, CompLaurent.toLaurentFun_coeff, f.mem_supp]
  rw [hsupp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [CompLaurent.toLaurentFun_coeff, CompLaurent.toLaurentFun_coeff]

instance instZeroCompLaurent : Zero (CompLaurent R) := ⟨CompLaurent.zero⟩
instance instOneCompLaurent : One (CompLaurent R) := ⟨CompLaurent.one⟩
instance instAddCompLaurent : Add (CompLaurent R) := ⟨CompLaurent.add⟩
instance instNegCompLaurent : Neg (CompLaurent R) := ⟨CompLaurent.neg⟩
instance instMulCompLaurent : Mul (CompLaurent R) := ⟨CompLaurent.mul⟩

instance instCommRingCompLaurent : CommRing (CompLaurent R) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.add (CompLaurent.add a b) c).toLaurentFun =
      (CompLaurent.add a (CompLaurent.add b c)).toLaurentFun
    simp only [toLaurentFun_add, add_assoc])
  zero_add a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.add CompLaurent.zero a).toLaurentFun = a.toLaurentFun
    simp only [toLaurentFun_add, toLaurentFun_zero, zero_add])
  add_zero a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.add a CompLaurent.zero).toLaurentFun = a.toLaurentFun
    simp only [toLaurentFun_add, toLaurentFun_zero, add_zero])
  add_comm a b := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.add a b).toLaurentFun = (CompLaurent.add b a).toLaurentFun
    simp only [toLaurentFun_add, add_comm])
  neg_add_cancel a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.add (CompLaurent.neg a) a).toLaurentFun = CompLaurent.zero.toLaurentFun
    simp only [toLaurentFun_add, toLaurentFun_neg, toLaurentFun_zero, neg_add_cancel])
  mul_assoc a b c := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul (CompLaurent.mul a b) c).toLaurentFun =
      (CompLaurent.mul a (CompLaurent.mul b c)).toLaurentFun
    simp only [toLaurentFun_mul, mul_assoc])
  one_mul a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul CompLaurent.one a).toLaurentFun = a.toLaurentFun
    simp only [toLaurentFun_mul, toLaurentFun_one, one_mul])
  mul_one a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul a CompLaurent.one).toLaurentFun = a.toLaurentFun
    simp only [toLaurentFun_mul, toLaurentFun_one, mul_one])
  zero_mul a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul CompLaurent.zero a).toLaurentFun = CompLaurent.zero.toLaurentFun
    simp only [toLaurentFun_mul, toLaurentFun_zero, zero_mul])
  mul_zero a := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul a CompLaurent.zero).toLaurentFun = CompLaurent.zero.toLaurentFun
    simp only [toLaurentFun_mul, toLaurentFun_zero, mul_zero])
  left_distrib a b c := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul a (CompLaurent.add b c)).toLaurentFun =
      (CompLaurent.add (CompLaurent.mul a b) (CompLaurent.mul a c)).toLaurentFun
    simp only [toLaurentFun_mul, toLaurentFun_add, left_distrib])
  right_distrib a b c := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul (CompLaurent.add a b) c).toLaurentFun =
      (CompLaurent.add (CompLaurent.mul a c) (CompLaurent.mul b c)).toLaurentFun
    simp only [toLaurentFun_mul, toLaurentFun_add, right_distrib])
  mul_comm a b := CompLaurent.toLaurentFun_injective (by
    change (CompLaurent.mul a b).toLaurentFun = (CompLaurent.mul b a).toLaurentFun
    simp only [toLaurentFun_mul, mul_comm])

/-- Injective ring homomorphism `CompLaurent R →+* LaurentPolynomial R`. -/
noncomputable def CompLaurent.toLaurentHom : CompLaurent R →+* LaurentPolynomial R where
  toFun := CompLaurent.toLaurentFun
  map_one' := toLaurentFun_one
  map_mul' := toLaurentFun_mul
  map_zero' := toLaurentFun_zero
  map_add' := toLaurentFun_add

theorem CompLaurent.toLaurentHom_coeff (f : CompLaurent R) (z : ℤ) :
    (CompLaurent.toLaurentHom f).coeff z = f.fn z :=
  f.toLaurentFun_coeff z

theorem CompLaurent.toLaurentHom_injective :
    Function.Injective (CompLaurent.toLaurentHom (R := R)) :=
  CompLaurent.toLaurentFun_injective

/-- Computable monomial `r * X^d` in `CompLaurent R`. -/
def compMonomial (r : R) (d : ℤ) : CompLaurent R :=
  ⟨if r = 0 then ∅ else {d}, fun z ↦ if z = d then r else 0, fun z ↦ by
    by_cases hr : r = 0
    · simp [hr]
    · by_cases hz : z = d <;> simp [hr, hz]⟩

/-- Computable constant `r` in `CompLaurent R`. -/
def compC (r : R) : CompLaurent R := compMonomial r 0

/-- Computable indeterminate `X^d` in `CompLaurent R`. -/
def compT (d : ℤ) : CompLaurent R := compMonomial (1 : R) d

theorem toLaurentHom_compMonomial (r : R) (d : ℤ) :
    CompLaurent.toLaurentHom (compMonomial r d) = C r * T d := by
  ext z
  rw [CompLaurent.toLaurentHom_coeff, LaurentPolynomial.coeff_C_mul, coeff_T]
  dsimp only [compMonomial]
  by_cases hzd : d = z
  · subst hzd; simp
  · have hne : z ≠ d := Ne.symm hzd
    simp [hzd, hne]

theorem toLaurentHom_compC (r : R) : CompLaurent.toLaurentHom (compC r) = C r := by
  rw [compC, toLaurentHom_compMonomial, T_zero, mul_one]

theorem toLaurentHom_compT (d : ℤ) :
    CompLaurent.toLaurentHom (compT (R := R) d) = (T d : LaurentPolynomial R) := by
  rw [compT, toLaurentHom_compMonomial, map_one, one_mul]

/-- Computable `X`-order of a `CompLaurent R` element. -/
def compOrdX (f : CompLaurent R) : WithTop ℤ :=
  if h : f.supp.Nonempty then (f.supp.min' h : ℤ) else ⊤

/-- Computable `X`-degree of a `CompLaurent R` element. -/
def compDegX (f : CompLaurent R) : WithBot ℤ :=
  if h : f.supp.Nonempty then (f.supp.max' h : ℤ) else ⊥

theorem compOrdX_eq (f : CompLaurent R) :
    compOrdX f = ordX (CompLaurent.toLaurentHom f) := by
  unfold compOrdX
  split_ifs with h
  · symm
    rw [ordX_eq_coe_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [CompLaurent.toLaurentHom_coeff]
      exact (f.mem_supp _).mp (Finset.min'_mem _ h)
    · rw [CompLaurent.toLaurentHom_coeff]
      by_contra hne
      have hle := Finset.min'_le _ k ((f.mem_supp k).mpr hne)
      omega
  · have hf0 : CompLaurent.toLaurentHom f = 0 := by
      ext z
      rw [CompLaurent.toLaurentHom_coeff]
      change f.fn z = 0
      by_contra hne
      exact h ⟨z, (f.mem_supp z).mpr hne⟩
    rw [hf0, ordX_zero]

theorem compDegX_lt_iff (f g : CompLaurent R) :
    compDegX f < compDegX g ↔
      degX (CompLaurent.toLaurentHom f) < degX (CompLaurent.toLaurentHom g) := by
  let ref : CompLaurent R → CompLaurent R := fun p ↦
    ⟨p.supp.image (fun z : ℤ ↦ -z), fun z ↦ p.fn (-z), fun z ↦ by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using (p.mem_supp w).mp hw
      · intro hne; exact ⟨-z, (p.mem_supp (-z)).mpr hne, neg_neg z⟩⟩
  have href_hom : ∀ p : CompLaurent R,
      CompLaurent.toLaurentHom (ref p) = reflectPoly (CompLaurent.toLaurentHom p) := fun p ↦ by
    ext z
    rw [CompLaurent.toLaurentHom_coeff, reflectPoly_coeff, CompLaurent.toLaurentHom_coeff]
  have hord_ref : ∀ p q : CompLaurent R,
      compOrdX (ref q) < compOrdX (ref p) ↔ compDegX p < compDegX q := by
    intro p q
    have hmin_neg : ∀ (u : CompLaurent R) (hu : u.supp.Nonempty) (hru : (ref u).supp.Nonempty),
        (ref u).supp.min' hru = -(u.supp.max' hu) := fun u hu hru ↦ by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem _ hu))
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact neg_le_neg (Finset.le_max' _ w hw)
    have hne_iff : ∀ u : CompLaurent R, (ref u).supp.Nonempty ↔ u.supp.Nonempty := fun u ↦ by
      change (u.supp.image _).Nonempty ↔ u.supp.Nonempty
      exact Finset.image_nonempty
    unfold compOrdX compDegX
    by_cases hp : p.supp.Nonempty <;> by_cases hq : q.supp.Nonempty
    · have hrp := (hne_iff p).mpr hp
      have hrq := (hne_iff q).mpr hq
      simp only [hp, hq, hrp, hrq, ↓reduceDIte, hmin_neg p hp hrp, hmin_neg q hq hrq,
        WithTop.coe_lt_coe, WithBot.coe_lt_coe, neg_lt_neg_iff]
    · have hrp := (hne_iff p).mpr hp
      have hrq : ¬ (ref q).supp.Nonempty := fun h ↦ hq ((hne_iff q).mp h)
      simp [hp, hq, hrp, hrq]
    · have hrp : ¬ (ref p).supp.Nonempty := fun h ↦ hp ((hne_iff p).mp h)
      have hrq := (hne_iff q).mpr hq
      simp [hp, hq, hrp, hrq]
    · have hrp : ¬ (ref p).supp.Nonempty := fun h ↦ hp ((hne_iff p).mp h)
      have hrq : ¬ (ref q).supp.Nonempty := fun h ↦ hq ((hne_iff q).mp h)
      simp [hp, hq, hrp, hrq]
  rw [← hord_ref f g, compOrdX_eq, compOrdX_eq, href_hom f, href_hom g, ordX_reflectPoly_lt_iff]

/-- Computable characteristic polynomial of a matrix `M` over `CompLaurent R`, represented as an
element of `CompLaurent (CompLaurent R)`. -/
def compCharpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) (CompLaurent R)) :
    CompLaurent (CompLaurent R) :=
  (Matrix.diagonal (fun _ : Fin n ↦ compT (R := CompLaurent R) 1) - M.map compC).det

private theorem toLaurent_coeff_nat {S : Type*} [CommRing S] (p : Polynomial S) (j : ℕ) :
    (Polynomial.toLaurent p).coeff (j : ℤ) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, ihp, ihq]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, LaurentPolynomial.coeff_C_mul, coeff_T,
      Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp
    · have hne : (n : ℤ) ≠ (j : ℤ) := by exact_mod_cast h
      simp [h, hne]

private noncomputable def mapCompLaurentFun (P : CompLaurent (CompLaurent R)) :
    LaurentPolynomial (LaurentPolynomial R) :=
  ∑ a ∈ P.supp, C (CompLaurent.toLaurentHom (P.fn a)) * T a

private theorem mapCompLaurentFun_coeff (P : CompLaurent (CompLaurent R)) (z : ℤ) :
    (mapCompLaurentFun P).coeff z = CompLaurent.toLaurentHom (P.fn z) := by
  unfold mapCompLaurentFun
  rw [coeff_sum_laurent]
  by_cases hz : z ∈ P.supp
  · rw [Finset.sum_eq_single z]
    · simp [LaurentPolynomial.coeff_C_mul]
    · intro a _ haz
      rw [LaurentPolynomial.coeff_C_mul, coeff_T]
      simp [haz]
    · intro h; exact absurd hz h
  · have h0 : P.fn z = 0 := not_not.mp fun hne ↦ hz ((P.mem_supp z).mpr hne)
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haz : a ≠ z := fun h ↦ hz (h ▸ ha)
    rw [LaurentPolynomial.coeff_C_mul, coeff_T]
    simp [haz]

private noncomputable def mapCompLaurentHom :
    CompLaurent (CompLaurent R) →+* LaurentPolynomial (LaurentPolynomial R) where
  toFun := mapCompLaurentFun
  map_zero' := by
    ext1 z
    rw [mapCompLaurentFun_coeff]
    change CompLaurent.toLaurentHom ((CompLaurent.zero (R := CompLaurent R)).fn z) = 0
    simp [CompLaurent.zero]
  map_one' := by
    ext1 z
    rw [mapCompLaurentFun_coeff, LaurentPolynomial.coeff_one]
    change CompLaurent.toLaurentHom ((CompLaurent.one (R := CompLaurent R)).fn z) = _
    dsimp only [CompLaurent.one]
    by_cases hz : z = 0 <;> simp [hz]
  map_add' P Q := by
    ext1 z
    rw [mapCompLaurentFun_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      mapCompLaurentFun_coeff, mapCompLaurentFun_coeff, ← map_add]
    rfl
  map_mul' P Q := by
    classical
    ext1 z
    rw [mapCompLaurentFun_coeff, coeff_mul_eq_sum]
    change CompLaurent.toLaurentHom (∑ a ∈ P.supp, P.fn a * Q.fn (z - a)) = _
    rw [map_sum]
    have hsupp : (mapCompLaurentFun P).coeff.support = P.supp := by
      ext a
      rw [Finsupp.mem_support_iff, mapCompLaurentFun_coeff, P.mem_supp]
      constructor
      · intro hne h0; exact hne (by rw [h0, map_zero])
      · intro hne h0; exact hne (CompLaurent.toLaurentHom_injective (h0.trans (map_zero _).symm))
    rw [hsupp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, mapCompLaurentFun_coeff, mapCompLaurentFun_coeff]

theorem toLaurentHom_compCharpoly_coeff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (CompLaurent R)) (j : ℕ) :
    CompLaurent.toLaurentHom ((compCharpoly M).fn (j : ℤ)) =
      (M.map CompLaurent.toLaurentHom).charpoly.coeff j := by
  rw [← mapCompLaurentFun_coeff, ← toLaurent_coeff_nat]
  change (mapCompLaurentHom (compCharpoly M)).coeff (j : ℤ) =
    (Polynomial.toLaurent (M.map CompLaurent.toLaurentHom).charpoly).coeff (j : ℤ)
  refine congrArg (fun f : LaurentPolynomial (LaurentPolynomial R) ↦ f.coeff (j : ℤ)) ?_
  unfold compCharpoly Matrix.charpoly
  have hdet2 : Polynomial.toLaurent (M.map CompLaurent.toLaurentHom).charmatrix.det =
      ((Polynomial.toLaurent (R := LaurentPolynomial R)).mapMatrix
        (M.map CompLaurent.toLaurentHom).charmatrix).det :=
    RingHom.map_det (Polynomial.toLaurent (R := LaurentPolynomial R)) _
  rw [RingHom.map_det mapCompLaurentHom, hdet2]
  congr 1
  apply Matrix.ext; intro a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.charmatrix_apply,
    map_sub]
  congr 1
  · by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Polynomial.toLaurent_X]
      ext1 z
      change (mapCompLaurentFun (compT 1)).coeff z = (T (1 : ℤ)).coeff z
      rw [mapCompLaurentFun_coeff, coeff_T]
      dsimp only [compT, compMonomial]
      by_cases hz : z = 1
      · subst hz; simp
      · have hne : (1 : ℤ) ≠ z := Ne.symm hz
        simp [hz, hne]
    · simp only [Matrix.diagonal_apply_ne _ hab, map_zero]
  · rw [Polynomial.toLaurent_C]
    ext1 z
    change (mapCompLaurentFun (compC (M a b))).coeff z =
      (C (CompLaurent.toLaurentHom (M a b))).coeff z
    rw [mapCompLaurentFun_coeff, ← mul_one (C (CompLaurent.toLaurentHom (M a b))),
      ← T_zero, LaurentPolynomial.coeff_C_mul, coeff_T]
    dsimp only [compC, compMonomial]
    by_cases hz : z = 0
    · subst hz; simp
    · have hne : (0 : ℤ) ≠ z := Ne.symm hz
      simp [hz, hne]

end CompLaurentRing

/-! ### Computable decision procedures over `(ℤ/pℤ)^m` and abelian invariantly simple groups -/

section ZModDecision

/-- Computable inverse in `ZMod p` via Bézout's identity (`Nat.gcdA`). -/
def zmodInv {p : ℕ} (a : ZMod p) : ZMod p :=
  ((Nat.gcdA a.val p : ℤ) : ZMod p)

theorem mul_zmodInv {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a * zmodInv a = 1 := by
  have hp : p.Prime := Fact.out
  have hlt : a.val < p := ZMod.val_lt a
  have hpos : 0 < a.val := by
    by_contra h0
    have hv : a.val = 0 := by omega
    apply ha
    rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero]
  have hcop : Nat.Coprime a.val p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)
  have hbez := Nat.gcd_eq_gcd_ab a.val p
  rw [hcop.gcd_eq_one] at hbez
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod p)) hbez
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast.symm

/-- Computable matrix extraction for a `LocalGCA` on `Fin m → Multiplicative (ZMod p)`. -/
def LocalGCA.toCompMatrix {p : ℕ} [Fact p.Prime] {m ρ : ℕ}
    (L : LocalGCA (Fin m → Multiplicative (ZMod p)) ρ) :
    Matrix (Fin m) (Fin m) (CompLaurent (ZMod p)) :=
  Matrix.of fun i j ↦
    ∑ k : Fin (2 * ρ + 1),
      compMonomial
        ((L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd)
        ((ρ : ℤ) - (k : ℤ))

theorem evalMatrix_toCompMatrix {p : ℕ} [Fact p.Prime] {m ρ : ℕ}
    (L : LocalGCA (Fin m → Multiplicative (ZMod p)) ρ) :
    evalMatrix (L.toCompMatrix.map CompLaurent.toLaurentHom) = L.toGCA := by
  obtain ⟨M, hM⟩ := L.toGCA.exists_matrix
  suffices hEq : L.toCompMatrix.map CompLaurent.toLaurentHom = M by
    rw [hEq, hM]
  apply Matrix.ext; intro i j
  ext z
  rw [Matrix.map_apply, LocalGCA.toCompMatrix, Matrix.of_apply, map_sum, coeff_sum_laurent]
  let c : ℤ → Fin m → Multiplicative (ZMod p) := fun w r ↦
    if w = -z ∧ r = j then Multiplicative.ofAdd 1 else 1
  have hlhs : (evalMatrix M c 0 i).toAdd = (M i j).coeff z := by
    rw [evalMatrix_apply, toAdd_ofAdd, applyMatrix_eq, Finset.sum_eq_single j]
    · by_cases hz : z ∈ (M i j).coeff.support
      · rw [Finset.sum_eq_single z]
        · simp [c]
        · intro k _ hkz
          have hne : -k ≠ -z := by omega
          simp [c, hne]
        · intro h; exact absurd hz h
      · have h0 : (M i j).coeff z = 0 := by simpa [Finsupp.mem_support_iff] using hz
        rw [h0]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : -k ≠ -z := by
          intro heq
          have hkz : k = z := by omega
          subst hkz; exact hz hk
        simp [c, hne]
    · intro r _ hrj
      exact Finset.sum_eq_zero fun k _ ↦ by simp [c, hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hEq0 : (L.toGCA c 0 i).toAdd = (M i j).coeff z := by
    rw [← hM, hlhs]
  rw [← hEq0, LocalGCA.toGCA_apply, L.localRule_eq_prod_compHom]
  by_cases hbd : -(ρ : ℤ) ≤ z ∧ z ≤ (ρ : ℤ)
  · let k₀ : Fin (2 * ρ + 1) := ⟨((ρ : ℤ) - z).toNat, by omega⟩
    have hk₀ : (ρ : ℤ) - (k₀ : ℤ) = z := by dsimp only [k₀]; omega
    rw [Finset.sum_eq_single k₀]
    · rw [toLaurentHom_compMonomial, LaurentPolynomial.coeff_C_mul, coeff_T, hk₀]
      simp only [↓reduceIte, mul_one]
      have hlist : ∀ l : List (Fin (2 * ρ + 1)), l.Nodup →
          ((l.map fun k ↦ L.compHom k (LocalGCA.window ρ c 0 k)).prod i).toAdd =
          if k₀ ∈ l then
            (L.compHom k₀ (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd
          else 0 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons k l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, toAdd_mul, ih hnd.2]
          by_cases hk : k = k₀
          · subst hk
            have hw : LocalGCA.window ρ c 0 k₀ =
                fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1 := by
              ext r
              rw [LocalGCA.window_apply]
              have harg : (0 : ℤ) + ((k₀ : ℤ) - (ρ : ℤ)) = -z := by omega
              simp [c, harg]
            rw [hw]
            simp [hnd.1]
          · have hw : LocalGCA.window ρ c 0 k = 1 := by
              ext r
              rw [LocalGCA.window_apply]
              have hne : (k : ℤ) - (ρ : ℤ) ≠ -z := by
                intro h
                apply hk
                ext
                have : (k : ℤ) = (k₀ : ℤ) := by omega
                exact_mod_cast this
              simp [c, hne]
            rw [hw, map_one, Pi.one_apply, toAdd_one, zero_add]
            simp [Ne.symm hk]
      rw [hlist (List.finRange (2 * ρ + 1)) (List.nodup_finRange _)]
      simp [List.mem_finRange]
    · intro k _ hkk₀
      rw [toLaurentHom_compMonomial, LaurentPolynomial.coeff_C_mul, coeff_T]
      have hne : (ρ : ℤ) - (k : ℤ) ≠ z := by
        intro h
        apply hkk₀
        ext
        have : (k : ℤ) = (k₀ : ℤ) := by omega
        exact_mod_cast this
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · have hlhs0 :
        ∑ k : Fin (2 * ρ + 1),
          (CompLaurent.toLaurentHom (compMonomial
            ((L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd)
            ((ρ : ℤ) - (k : ℤ)))).coeff z = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [toLaurentHom_compMonomial, LaurentPolynomial.coeff_C_mul, coeff_T]
      have hk_lt : (k : ℤ) < 2 * (ρ : ℤ) + 1 := by exact_mod_cast k.isLt
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.val.zero_le
      have hne : (ρ : ℤ) - (k : ℤ) ≠ z := by omega
      simp [hne]
    have hrhs0 :
        (((List.finRange (2 * ρ + 1)).map fun k ↦
          L.compHom k (LocalGCA.window ρ c 0 k)).prod i).toAdd = 0 := by
      have hw1 : ∀ k : Fin (2 * ρ + 1), LocalGCA.window ρ c 0 k = 1 := fun k ↦ by
        ext r
        rw [LocalGCA.window_apply]
        have hk_lt : (k : ℤ) < 2 * (ρ : ℤ) + 1 := by exact_mod_cast k.isLt
        have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.val.zero_le
        have hne : (k : ℤ) - (ρ : ℤ) ≠ -z := by omega
        simp [c, hne]
      have hlist : ∀ l : List (Fin (2 * ρ + 1)),
          ((l.map fun k ↦ L.compHom k (LocalGCA.window ρ c 0 k)).prod i).toAdd = 0 := fun l ↦ by
        induction l with
        | nil => rfl
        | cons k l ih =>
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, toAdd_mul, hw1 k, map_one, Pi.one_apply,
            toAdd_one, zero_add, ih]
      exact hlist _
    rw [hlhs0, hrhs0]

/-- Computable test for `IsUnit (M.map toLaurentHom).det` over `ZMod p`. -/
def decideInjectiveMatrix {p : ℕ} [Fact p.Prime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p))) : Bool :=
  decide (M.det.supp.card = 1)

theorem decideInjectiveMatrix_eq_true_iff {p : ℕ} [Fact p.Prime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p))) :
    decideInjectiveMatrix M = true ↔ IsUnit (M.map CompLaurent.toLaurentHom).det := by
  have hdet : (M.map CompLaurent.toLaurentHom).det = CompLaurent.toLaurentHom M.det :=
    (RingHom.map_det CompLaurent.toLaurentHom M).symm
  rw [hdet, isUnit_laurent_iff]
  unfold decideInjectiveMatrix
  rw [decide_eq_true_iff]
  constructor
  · intro hcard
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    have hdmem : d ∈ M.det.supp := by rw [hd]; exact Finset.mem_singleton_self d
    have hne : M.det.fn d ≠ 0 := (M.det.mem_supp d).mp hdmem
    refine ⟨M.det.fn d, d, hne, ?_⟩
    ext z
    rw [CompLaurent.toLaurentHom_coeff, LaurentPolynomial.coeff_C_mul, coeff_T]
    by_cases hzd : z = d
    · subst hzd; simp
    · have hnot : z ∉ M.det.supp := by rw [hd, Finset.mem_singleton]; exact hzd
      have h0 : M.det.fn z = 0 := not_not.mp fun h ↦ hnot ((M.det.mem_supp z).mpr h)
      simp [h0, Ne.symm hzd]
  · rintro ⟨a, d, ha, hEq⟩
    have hsupp : M.det.supp = {d} := by
      ext z
      rw [M.det.mem_supp, ← CompLaurent.toLaurentHom_coeff, hEq, LaurentPolynomial.coeff_C_mul,
        coeff_T, Finset.mem_singleton]
      by_cases hzd : d = z
      · subst hzd; simp [ha]
      · simp [hzd, Ne.symm hzd]
    rw [hsupp, Finset.card_singleton]

/-- Computable test for positive expansivity of `evalMatrix (M.map toLaurentHom)` via
`HasStrictMinOrder` and `HasStrictMaxDeg`. -/
def decidePositivelyExpansiveMatrix {p : ℕ} [Fact p.Prime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p))) : Bool :=
  let χ := compCharpoly M
  decide
    ((∀ j : Fin m, compOrdX (χ.fn 0) < compOrdX (χ.fn ((j.1 + 1 : ℕ) : ℤ))) ∧
     (∀ j : Fin m, compDegX (χ.fn ((j.1 + 1 : ℕ) : ℤ)) < compDegX (χ.fn 0)))

theorem decidePositivelyExpansiveMatrix_eq_true_iff {p : ℕ} [Fact p.Prime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p))) :
    decidePositivelyExpansiveMatrix M = true ↔
      (evalMatrix (M.map CompLaurent.toLaurentHom)).IsPositivelyExpansive := by
  rw [isPositivelyExpansive_evalMatrix_iff, hasStrictMinOrder_iff, hasStrictMaxDeg_iff]
  unfold decidePositivelyExpansiveMatrix
  rw [decide_eq_true_iff]
  have hord : ∀ j : ℕ, compOrdX ((compCharpoly M).fn (j : ℤ)) =
      ordX ((M.map CompLaurent.toLaurentHom).charpoly.coeff j) := fun j ↦ by
    rw [compOrdX_eq, toLaurentHom_compCharpoly_coeff]
  have hord0 : compOrdX ((compCharpoly M).fn 0) =
      ordX ((M.map CompLaurent.toLaurentHom).charpoly.coeff 0) := by
    simpa using hord 0
  have hdeg : ∀ j : ℕ,
      (compDegX ((compCharpoly M).fn (j : ℤ)) < compDegX ((compCharpoly M).fn 0)) ↔
      (degX ((M.map CompLaurent.toLaurentHom).charpoly.coeff j) <
        degX ((M.map CompLaurent.toLaurentHom).charpoly.coeff 0)) := fun j ↦ by
    rw [compDegX_lt_iff, toLaurentHom_compCharpoly_coeff]
    have h0 := toLaurentHom_compCharpoly_coeff M 0
    simp only [Nat.cast_zero] at h0
    rw [h0]
  simp_rw [hord0, hord, hdeg]

/-- Computable test for expansivity of `evalMatrix (M.map toLaurentHom)` over `(ℤ/pℤ)^m`
(checks invertibility of `M`, computes `M_H = M - M⁻¹`, and tests `HasStrictMinOrder` and
`HasStrictMaxDeg` on `M_H.charpoly`). -/
def decideExpansiveMatrix {p : ℕ} [Fact p.Prime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p))) : Bool :=
  let detM := M.det
  if h : detM.supp.card = 1 then
    let d : ℤ := detM.supp.min' (Finset.card_pos.mp (by omega))
    let a : ZMod p := detM.fn d
    let detInv : CompLaurent (ZMod p) := compMonomial (zmodInv a) (-d)
    let MH : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p)) := M - detInv • M.adjugate
    decidePositivelyExpansiveMatrix MH
  else
    false

theorem decideExpansiveMatrix_eq_true_iff {p : ℕ} [Fact p.Prime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (CompLaurent (ZMod p))) :
    decideExpansiveMatrix M = true ↔
      (evalMatrix (M.map CompLaurent.toLaurentHom)).IsExpansive := by
  unfold decideExpansiveMatrix
  dsimp only
  split_ifs with hcard
  · have hu : IsUnit (M.map CompLaurent.toLaurentHom).det :=
      (decideInjectiveMatrix_eq_true_iff M).mp (by unfold decideInjectiveMatrix; simp [hcard])
    rw [isExpansive_evalMatrix_iff _ hu, ← isPositivelyExpansive_evalMatrix_iff,
      decidePositivelyExpansiveMatrix_eq_true_iff]
    let d : ℤ := M.det.supp.min' (Finset.card_pos.mp (by omega))
    let a : ZMod p := M.det.fn d
    let detInv : CompLaurent (ZMod p) := compMonomial (zmodInv a) (-d)
    have hdet_eq : CompLaurent.toLaurentHom M.det = C a * T d := by
      obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp hcard
      have hd_eq : d = d' := by
        have hmem : d ∈ M.det.supp := Finset.min'_mem _ _
        rwa [hd', Finset.mem_singleton] at hmem
      ext z
      rw [CompLaurent.toLaurentHom_coeff, LaurentPolynomial.coeff_C_mul, coeff_T]
      by_cases hzd : z = d
      · subst hzd; simp [a]
      · have hnot : z ∉ M.det.supp := by rw [hd', Finset.mem_singleton, ← hd_eq]; exact hzd
        have h0 : M.det.fn z = 0 := not_not.mp fun h ↦ hnot ((M.det.mem_supp z).mpr h)
        simp [h0, Ne.symm hzd]
    have ha_ne : a ≠ 0 := (M.det.mem_supp d).mp (Finset.min'_mem _ _)
    have hprod : CompLaurent.toLaurentHom detInv * (M.map CompLaurent.toLaurentHom).det = 1 := by
      have hdetM : (M.map CompLaurent.toLaurentHom).det = CompLaurent.toLaurentHom M.det :=
        (RingHom.map_det CompLaurent.toLaurentHom M).symm
      rw [hdetM, hdet_eq, toLaurentHom_compMonomial]
      calc
        C (zmodInv a) * T (-d) * (C a * T d) = C (a * zmodInv a) * (T (-d) * T d) := by
          rw [map_mul]; ring
        _ = 1 := by rw [mul_zmodInv ha_ne, map_one, ← T_add, neg_add_cancel, T_zero, mul_one]
    have hmul_unit :
        (M.map CompLaurent.toLaurentHom).det *
          ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) : LaurentPolynomial (ZMod p)) = 1 := by
      calc
        (M.map CompLaurent.toLaurentHom).det * (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) =
            (hu.unit : LaurentPolynomial (ZMod p)) * (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) :=
          congrArg (· * _) hu.unit_spec.symm
        _ = 1 := Units.mul_inv hu.unit
    have hinv_eq : CompLaurent.toLaurentHom detInv =
        ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) : LaurentPolynomial (ZMod p)) := by
      calc
        CompLaurent.toLaurentHom detInv =
            CompLaurent.toLaurentHom detInv *
              ((M.map CompLaurent.toLaurentHom).det *
                (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ)) := by
          rw [hmul_unit, mul_one]
        _ = (CompLaurent.toLaurentHom detInv * (M.map CompLaurent.toLaurentHom).det) *
              (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) := by ring
        _ = (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) := by rw [hprod, one_mul]
    have hMH : (M - detInv • M.adjugate).map CompLaurent.toLaurentHom =
        M.map CompLaurent.toLaurentHom -
          ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) : LaurentPolynomial (ZMod p)) •
            (M.map CompLaurent.toLaurentHom).adjugate := by
      have hadj : M.adjugate.map CompLaurent.toLaurentHom =
          (M.map CompLaurent.toLaurentHom).adjugate :=
        RingHom.map_adjugate CompLaurent.toLaurentHom M
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
        map_mul, hinv_eq]
      congr 2
      exact congrFun (congrFun hadj i) j
    rw [hMH]
  · simp only [false_iff]
    intro hexp
    have hinj : Function.Injective (evalMatrix (M.map CompLaurent.toLaurentHom)) :=
      ((evalMatrix _).isExpansive_iff.mp hexp).1.1
    have hu : IsUnit (M.map CompLaurent.toLaurentHom).det :=
      (injective_evalMatrix_iff _).mp hinj
    have htrue := (decideInjectiveMatrix_eq_true_iff M).mpr hu
    unfold decideInjectiveMatrix at htrue
    rw [decide_eq_true_iff] at htrue
    exact hcard htrue

/-- Decidable check that `(e, eInv)` is a group isomorphism
`G ≃* (Fin m → Multiplicative (ZMod p))`. -/
structure IsMulEquivZModPair {G : Type*} [Group G] (p m : ℕ)
    (e : G → (Fin m → Multiplicative (ZMod p)))
    (eInv : (Fin m → Multiplicative (ZMod p)) → G) : Prop where
  /-- Left inverse property. -/
  left_inv : ∀ g : G, eInv (e g) = g
  /-- Right inverse property. -/
  right_inv : ∀ v : Fin m → Multiplicative (ZMod p), e (eInv v) = v
  /-- Preserves multiplication. -/
  map_mul : ∀ a b : G, e (a * b) = e a * e b

theorem isMulEquivZModPair_iff {G : Type*} [Group G] (p m : ℕ)
    (e : G → (Fin m → Multiplicative (ZMod p)))
    (eInv : (Fin m → Multiplicative (ZMod p)) → G) :
    IsMulEquivZModPair p m e eInv ↔
      (∀ g : G, eInv (e g) = g) ∧
      (∀ v : Fin m → Multiplicative (ZMod p), e (eInv v) = v) ∧
      (∀ a b : G, e (a * b) = e a * e b) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

instance instDecidableIsMulEquivZModPair {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (p m : ℕ) [NeZero p]
    (e : G → (Fin m → Multiplicative (ZMod p)))
    (eInv : (Fin m → Multiplicative (ZMod p)) → G) :
    Decidable (IsMulEquivZModPair p m e eInv) :=
  decidable_of_iff' _ (isMulEquivZModPair_iff p m e eInv)

/-- Computable matrix extraction for `L : LocalGCA G ρ` conjugated along `(e, eInv)`. -/
def matrixViaEquiv {G : Type*} [Group G] {ρ p m : ℕ} [Fact p.Prime]
    (L : LocalGCA G ρ)
    (e : G → (Fin m → Multiplicative (ZMod p)))
    (eInv : (Fin m → Multiplicative (ZMod p)) → G) :
    Matrix (Fin m) (Fin m) (CompLaurent (ZMod p)) :=
  Matrix.of fun i j ↦
    ∑ k : Fin (2 * ρ + 1),
      compMonomial
        ((e (L.compHom k (eInv (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1))) i).toAdd)
        ((ρ : ℤ) - (k : ℤ))

private theorem matrixViaEquiv_eq_toCompMatrix {G : Type*} [Group G] {ρ p m : ℕ} [Fact p.Prime]
    (L : LocalGCA G ρ) (e : G ≃* (Fin m → Multiplicative (ZMod p))) :
    matrixViaEquiv L e e.symm = (L.mapEquiv e).toCompMatrix := by
  apply Matrix.ext; intro i j
  simp only [matrixViaEquiv, LocalGCA.toCompMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LocalGCA.mapEquiv_compHom]

private theorem minFac_prime_pow {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    (q ^ m).minFac = q := by
  have hne1 : q ^ m ≠ 1 := by
    have hge : 2 ≤ q := hq.two_le
    have hpow : 2 ≤ q ^ m := le_trans hge (Nat.le_self_pow (by omega) q)
    omega
  have hp : (q ^ m).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (q ^ m).minFac ∣ q ^ m := Nat.minFac_dvd (q ^ m)
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)

/-- Computable injectivity decision procedure on any nontrivial finite abelian invariantly simple
group `G`. -/
def decideInjectiveAbelianIS {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ρ : ℕ}
    (L : LocalGCA G ρ) : Bool :=
  let p := (Fintype.card G).minFac
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    let m := Nat.log p (Fintype.card G)
    decide (∃ (e : G → Fin m → Multiplicative (ZMod p))
        (eInv : (Fin m → Multiplicative (ZMod p)) → G),
      IsMulEquivZModPair p m e eInv ∧ decideInjectiveMatrix (matrixViaEquiv L e eInv) = true)
  else
    false

/-- Computable expansivity decision procedure on any nontrivial finite abelian invariantly simple
group `G`. -/
def decideExpansiveAbelianIS {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ρ : ℕ}
    (L : LocalGCA G ρ) : Bool :=
  let p := (Fintype.card G).minFac
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    let m := Nat.log p (Fintype.card G)
    decide (∃ (e : G → Fin m → Multiplicative (ZMod p))
        (eInv : (Fin m → Multiplicative (ZMod p)) → G),
      IsMulEquivZModPair p m e eInv ∧ decideExpansiveMatrix (matrixViaEquiv L e eInv) = true)
  else
    false

theorem decideInjectiveAbelianIS_eq_true_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Nontrivial G] (hIS : IsInvariantlySimple G) (hab : ∀ a b : G, a * b = b * a)
    {ρ : ℕ} (L : LocalGCA G ρ) :
    decideInjectiveAbelianIS L = true ↔ Function.Injective L.toGCA := by
  let _ : CommGroup G := { mul_comm := hab }
  obtain ⟨q, hq, m', hm', ⟨e₀⟩⟩ := invariantlySimple_commGroup_equiv_zmod_pi hIS
  have hcard : Fintype.card G = q ^ m' := by
    rw [Fintype.card_congr e₀.toEquiv, Fintype.card_pi]
    simp [Fintype.card_multiplicative, ZMod.card]
  have hp_eq : (Fintype.card G).minFac = q := by rw [hcard]; exact minFac_prime_pow hq.out hm'
  have hp : (Fintype.card G).minFac.Prime := hp_eq ▸ hq.out
  have hm_eq : Nat.log (Fintype.card G).minFac (Fintype.card G) = m' := by
    rw [hp_eq, hcard]; exact Nat.log_pow hq.out.one_lt m'
  let _ : Fact (Fintype.card G).minFac.Prime := ⟨hp⟩
  unfold decideInjectiveAbelianIS
  dsimp only
  simp only [hp, ↓reduceDIte, decide_eq_true_iff]
  constructor
  · rintro ⟨e, eInv, hpair, hmat⟩
    let eqv : G ≃* (Fin (Nat.log (Fintype.card G).minFac (Fintype.card G)) →
        Multiplicative (ZMod (Fintype.card G).minFac)) :=
      { toFun := e
        invFun := eInv
        left_inv := hpair.left_inv
        right_inv := hpair.right_inv
        map_mul' := hpair.map_mul }
    have hmat' : decideInjectiveMatrix (L.mapEquiv eqv).toCompMatrix = true := by
      rwa [← matrixViaEquiv_eq_toCompMatrix L eqv]
    have hu := (decideInjectiveMatrix_eq_true_iff _).mp hmat'
    have hinj' : Function.Injective (evalMatrix ((L.mapEquiv eqv).toCompMatrix.map
        CompLaurent.toLaurentHom)) :=
      (injective_evalMatrix_iff _).mpr hu
    rw [evalMatrix_toCompMatrix, LocalGCA.mapEquiv_toGCA, GCA.mapEquiv_injective_iff] at hinj'
    exact hinj'
  · intro hinj
    subst hp_eq; subst hm_eq
    refine ⟨e₀, e₀.symm, ⟨e₀.symm_apply_apply, e₀.apply_symm_apply, map_mul e₀⟩, ?_⟩
    rw [matrixViaEquiv_eq_toCompMatrix L e₀, decideInjectiveMatrix_eq_true_iff,
      ← injective_evalMatrix_iff, evalMatrix_toCompMatrix,
      LocalGCA.mapEquiv_toGCA, GCA.mapEquiv_injective_iff]
    exact hinj

theorem decideExpansiveAbelianIS_eq_true_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Nontrivial G] (hIS : IsInvariantlySimple G) (hab : ∀ a b : G, a * b = b * a)
    {ρ : ℕ} (L : LocalGCA G ρ) :
    decideExpansiveAbelianIS L = true ↔ L.toGCA.IsExpansive := by
  let _ : CommGroup G := { mul_comm := hab }
  obtain ⟨q, hq, m', hm', ⟨e₀⟩⟩ := invariantlySimple_commGroup_equiv_zmod_pi hIS
  have hcard : Fintype.card G = q ^ m' := by
    rw [Fintype.card_congr e₀.toEquiv, Fintype.card_pi]
    simp [Fintype.card_multiplicative, ZMod.card]
  have hp_eq : (Fintype.card G).minFac = q := by rw [hcard]; exact minFac_prime_pow hq.out hm'
  have hp : (Fintype.card G).minFac.Prime := hp_eq ▸ hq.out
  have hm_eq : Nat.log (Fintype.card G).minFac (Fintype.card G) = m' := by
    rw [hp_eq, hcard]; exact Nat.log_pow hq.out.one_lt m'
  let _ : Fact (Fintype.card G).minFac.Prime := ⟨hp⟩
  unfold decideExpansiveAbelianIS
  dsimp only
  simp only [hp, ↓reduceDIte, decide_eq_true_iff]
  constructor
  · rintro ⟨e, eInv, hpair, hmat⟩
    let eqv : G ≃* (Fin (Nat.log (Fintype.card G).minFac (Fintype.card G)) →
        Multiplicative (ZMod (Fintype.card G).minFac)) :=
      { toFun := e
        invFun := eInv
        left_inv := hpair.left_inv
        right_inv := hpair.right_inv
        map_mul' := hpair.map_mul }
    have hmat' : decideExpansiveMatrix (L.mapEquiv eqv).toCompMatrix = true := by
      rwa [← matrixViaEquiv_eq_toCompMatrix L eqv]
    have hexp' := (decideExpansiveMatrix_eq_true_iff _).mp hmat'
    rw [evalMatrix_toCompMatrix, LocalGCA.mapEquiv_toGCA, GCA.isExpansive_mapEquiv] at hexp'
    exact hexp'
  · intro hexp
    subst hp_eq; subst hm_eq
    refine ⟨e₀, e₀.symm, ⟨e₀.symm_apply_apply, e₀.apply_symm_apply, map_mul e₀⟩, ?_⟩
    rw [matrixViaEquiv_eq_toCompMatrix L e₀, decideExpansiveMatrix_eq_true_iff,
      evalMatrix_toCompMatrix, LocalGCA.mapEquiv_toGCA, GCA.isExpansive_mapEquiv]
    exact hexp

end ZModDecision

end Papers.arxiv_2510_14568
