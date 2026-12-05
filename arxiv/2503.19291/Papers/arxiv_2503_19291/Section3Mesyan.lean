module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huynh Thao Nhi, Huynh Viet Khanh,
   "Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras", arXiv:2503.19291,
   https://arxiv.org/abs/2503.19291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import PaperLib.Combinatorics.Quiver.Subpath
public import Mathlib.Data.List.Rotate
public import Papers.arxiv_2503_19291.Section2Skew

import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Mesyan's Commutator Subspace Characterization for Leavitt Path Algebras

This module formalizes the graph-theoretic definitions, cyclic equivalence of closed paths,
universal trace invariant, and Mesyan's commutator characterization in `LeavittPathAlgebra` from
Section 3 of *Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras*
(`arXiv:2503.19291`), proved under standard Lean axioms over arbitrary commutative rings and
fields:

1. **Vertex coordinate vectors and regular Cuntz–Krieger balance relations**:
   `epsilonVec`, `bVec`, their scalar-ring counterparts `epsilonVecR` and `bVecR`, and the
   submodule `bSpanSubmodule R E = span_R {B_v | v ∈ E⁰}` of `E →₀ R`.
2. **Closed paths and cyclic rotation equivalence**:
   `ClPath`, `PosClPath`, `ClPathEquiv` ($p \sim q \iff \exists x, y,\; p = xy \land q = yx$),
   equivalence with `List.IsRotated` on positive-length arrow lists, and the quotient
   `PosClPathClass E`.
3. **Universal trace map and commutator subspace characterization**:
   `leavittTraceMap R E : LeavittPathAlgebra R E →ₗ[R] TraceCodomain R E`, vanishing on
   `ckIdeal R E` and `commutatorSubmodule R (LeavittPathAlgebra R E)`, exact equality
   `LinearMap.ker (leavittTraceMap R E) = TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`,
   and Mesyan's criterion `mem_commutator_leavitt_iff` / `mem_lieBracket_top_leavitt_iff`.

## Main declarations

* `Papers.arxiv_2503_19291.epsilonVec`, `Papers.arxiv_2503_19291.bVec`,
  `Papers.arxiv_2503_19291.epsilonVecR`, `Papers.arxiv_2503_19291.bVecR`,
  `Papers.arxiv_2503_19291.bSpanSubmodule`.
* `Papers.arxiv_2503_19291.ClPath`, `Papers.arxiv_2503_19291.PosClPath`,
  `Papers.arxiv_2503_19291.ClPathEquiv`, `Papers.arxiv_2503_19291.clPathSetoid`,
  `Papers.arxiv_2503_19291.posClPathSetoid`, `Papers.arxiv_2503_19291.PosClPathClass`.
* `Papers.arxiv_2503_19291.TraceCodomain`, `Papers.arxiv_2503_19291.monomialTrace`,
  `Papers.arxiv_2503_19291.cohnTraceMap`, `Papers.arxiv_2503_19291.leavittTraceMap`,
  `Papers.arxiv_2503_19291.ker_leavittTraceMap_eq_commutatorSubmodule`.
* `Papers.arxiv_2503_19291.mem_commutator_leavitt_iff`,
  `Papers.arxiv_2503_19291.mem_lieBracket_top_leavitt_iff`.

## Source correspondence

* `\label{definition_3.1}`: `epsilonVec`, `bVec`, `epsilonVecR`, `bVecR`, `bSpanSubmodule`.
* Mesyan Definition 11 and Lemma 12 (unlabelled, `main.tex` lines 256–259): `ClPath`,
  `PosClPath`, `ClPathEquiv`, `clPathSetoid`, `posClPathSetoid`, `PosClPathClass`.
* `\label{theorem_3.3}`: `leavittTraceMap`, `ker_leavittTraceMap_eq_commutatorSubmodule`,
  `mem_commutator_leavitt_iff`, `mem_lieBracket_top_leavitt_iff`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver

universe u v w

/-! ### 1. Vertex unit vectors and regular Cuntz–Krieger balance vectors -/

section UnitVectors

variable {E : Type u}

/-- Integer unit basis vector $\varepsilon_v \in \mathbb{Z}^{(E^0)}$ supported at `v : E`. -/
noncomputable def epsilonVec (v : E) : E →₀ ℤ := Finsupp.single v 1

theorem epsilonVec_def (v : E) : epsilonVec v = Finsupp.single v 1 := rfl

@[simp, grind =] theorem epsilonVec_apply_self (v : E) : epsilonVec v v = 1 :=
  Finsupp.single_eq_same

theorem epsilonVec_apply_of_ne {v u : E} (h : v ≠ u) : epsilonVec v u = 0 :=
  Finsupp.single_eq_of_ne h.symm

/-- Scalar-ring unit vector $\varepsilon_v \in R^{(E^0)}$ supported at `v : E`. -/
noncomputable def epsilonVecR (R : Type w) [CommRing R] (v : E) : E →₀ R := Finsupp.single v 1

theorem epsilonVecR_def (R : Type w) [CommRing R] (v : E) :
    epsilonVecR R v = Finsupp.single v 1 := rfl

@[simp, grind =] theorem epsilonVecR_apply_self (R : Type w) [CommRing R] (v : E) :
    epsilonVecR R v v = 1 := Finsupp.single_eq_same

theorem epsilonVecR_apply_of_ne (R : Type w) [CommRing R] {v u : E} (h : v ≠ u) :
    epsilonVecR R v u = 0 := Finsupp.single_eq_of_ne h.symm

theorem epsilonVecR_eq_mapRange (R : Type w) [CommRing R] (v : E) :
    epsilonVecR R v = (epsilonVec v).mapRange Int.cast Int.cast_zero := by
  rw [epsilonVecR_def, epsilonVec_def, Finsupp.mapRange_single, Int.cast_one]

end UnitVectors

section VertexBalanceVectors

variable {E : Type u} [Quiver.{v} E]

/-- Integer balance vector $B_v \in \mathbb{Z}^{(E^0)}$ associated with a vertex `v : E`:
when `v` is regular, $B_v = (a_{v u})_{u \in E^0} - \varepsilon_v$ where $a_{v u}$ counts edges
$e : v \to u$; when `v` is not regular, $B_v = 0$. -/
noncomputable def bVec (v : E) : E →₀ ℤ := by
  classical
  exact if hv : IsRegularVertex v then
    (∑ s : @Finset.univ (Star v) (@Fintype.ofFinite _ hv.2), Finsupp.single s.1.1 (1 : ℤ)) -
      Finsupp.single v 1
  else 0

/-- Unfolding formula for `bVec v` at a regular vertex `v` with respect to any `Fintype (Star v)`
instance. -/
theorem bVec_of_isRegularVertex (v : E) (hv : IsRegularVertex v) [Fintype (Star v)] :
    bVec v = (∑ s : Star v, Finsupp.single s.1 (1 : ℤ)) - Finsupp.single v 1 := by
  classical
  rw [bVec]
  split_ifs
  congr 1
  let inst₁ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  rw [Finset.sum_coe_sort (@Finset.univ (Star v) inst₁) (fun s ↦ Finsupp.single s.1 (1 : ℤ))]
  exact Finset.sum_congr (congrArg (@Finset.univ (Star v)) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- When `v` is not a regular vertex, `bVec v = 0`. -/
@[grind =] theorem bVec_of_not_isRegularVertex (v : E) (hv : ¬ IsRegularVertex v) :
    bVec v = 0 := by
  classical
  rw [bVec]
  split_ifs
  rfl

private theorem finset_sum_finsupp_eval {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Coordinate evaluation of `bVec v` at `u : E` when `v` is regular:
`bVec v u = #{e ∈ s⁻¹(v) | r(e) = u} - δ_{v, u}`. -/
theorem bVec_apply_of_isRegularVertex (v u : E) (hv : IsRegularVertex v) [Fintype (Star v)]
    [DecidableEq E] :
    bVec v u = ((Finset.univ.filter (fun s : Star v ↦ s.1 = u)).card : ℤ) -
      if v = u then 1 else 0 := by
  rw [bVec_of_isRegularVertex v hv, Finsupp.sub_apply, finset_sum_finsupp_eval]
  congr 1
  · simp_rw [Finsupp.single_apply, Finset.sum_boole]
  · simp [Finsupp.single_apply]

/-- Scalar-ring balance vector $B_v \in R^{(E^0)}$ obtained by casting `bVec v` to `R`. -/
noncomputable def bVecR (R : Type w) [CommRing R] (v : E) : E →₀ R :=
  (bVec v).mapRange Int.cast Int.cast_zero

theorem bVecR_def (R : Type w) [CommRing R] (v : E) :
    bVecR R v = (bVec v).mapRange Int.cast Int.cast_zero := rfl

/-- Explicit expansion of `bVecR R v` at a regular vertex `v`. -/
theorem bVecR_of_isRegularVertex (R : Type w) [CommRing R] (v : E)
    (hv : IsRegularVertex v) [Fintype (Star v)] :
    bVecR R v = (∑ s : Star v, epsilonVecR R s.1) - epsilonVecR R v := by
  let f : (E →₀ ℤ) →+ (E →₀ R) := Finsupp.mapRange.addMonoidHom (Int.castAddHom R)
  have hf : ∀ z : E →₀ ℤ, z.mapRange Int.cast Int.cast_zero = f z := fun _ ↦ rfl
  rw [bVecR_def, hf, bVec_of_isRegularVertex v hv, map_sub, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (Finsupp.single s.1 (1 : ℤ)).mapRange Int.cast Int.cast_zero = epsilonVecR R s.1
    rw [Finsupp.mapRange_single, Int.cast_one, epsilonVecR_def]
  · change (Finsupp.single v (1 : ℤ)).mapRange Int.cast Int.cast_zero = epsilonVecR R v
    rw [Finsupp.mapRange_single, Int.cast_one, epsilonVecR_def]

/-- When `v` is not regular, `bVecR R v = 0`. -/
@[grind =] theorem bVecR_of_not_isRegularVertex (R : Type w) [CommRing R] (v : E)
    (hv : ¬ IsRegularVertex v) : bVecR R v = 0 := by
  rw [bVecR_def, bVec_of_not_isRegularVertex v hv, Finsupp.mapRange_zero]

/-- The `R`-submodule $\mathrm{span}_R \{B_v \mid v \in E^0\} \le R^{(E^0)}$ generated by the
balance vectors of `E`. -/
noncomputable def bSpanSubmodule (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] :
    Submodule R (E →₀ R) :=
  Submodule.span R (Set.range (bVecR R (E := E)))

theorem bSpanSubmodule_def (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] :
    bSpanSubmodule R E = Submodule.span R (Set.range (bVecR R (E := E))) := rfl

theorem bVecR_mem_bSpanSubmodule (R : Type w) [CommRing R] (v : E) :
    bVecR R v ∈ bSpanSubmodule R E := Submodule.subset_span ⟨v, rfl⟩

end VertexBalanceVectors

/-! ### 2. Closed paths and cyclic rotation equivalence -/

section ClosedPaths

/-- A closed path in a quiver `E`, consisting of a base vertex `v : E` and `p : Path v v`. -/
abbrev ClPath (E : Type u) [Quiver.{v} E] : Type (max u v) := Σ v : E, Path v v

/-- A closed path of positive length ($\mathrm{ClPath}(E) \setminus E^0$). -/
abbrev PosClPath (E : Type u) [Quiver.{v} E] : Type (max u v) :=
  {c : ClPath E // 0 < c.2.length}

section Equiv

variable {E : Type u} [Quiver.{v} E]

/-- Cyclic shift relation $p \sim q$ on closed paths: there exist paths $x : p.1 \to q.1$ and
$y : q.1 \to p.1$ such that $p.2 = x y$ and $q.2 = y x$. -/
def ClPathEquiv (p q : ClPath E) : Prop :=
  ∃ (x : Path p.1 q.1) (y : Path q.1 p.1), p.2 = x.comp y ∧ q.2 = y.comp x

theorem clPathEquiv_def (p q : ClPath E) :
    ClPathEquiv p q = ∃ (x : Path p.1 q.1) (y : Path q.1 p.1), p.2 = x.comp y ∧ q.2 = y.comp x :=
  rfl

@[simp, grind =] theorem clPathEquiv_iff {p q : ClPath E} :
    ClPathEquiv p q ↔ ∃ (x : Path p.1 q.1) (y : Path q.1 p.1), p.2 = x.comp y ∧ q.2 = y.comp x :=
  Iff.rfl

/-- Reflexivity of `ClPathEquiv`. -/
@[refl] theorem ClPathEquiv.refl (p : ClPath E) : ClPathEquiv p p :=
  ⟨Path.nil, p.2, (Path.nil_comp p.2).symm, (Path.comp_nil p.2).symm⟩

/-- Symmetry of `ClPathEquiv`. -/
@[symm] theorem ClPathEquiv.symm {p q : ClPath E} (h : ClPathEquiv p q) : ClPathEquiv q p := by
  obtain ⟨x, y, hp, hq⟩ := h; exact ⟨y, x, hq, hp⟩

/-- `ClPathEquiv` preserves closed-path length. -/
theorem ClPathEquiv.length_eq {p q : ClPath E} (h : ClPathEquiv p q) :
    p.2.length = q.2.length := by
  obtain ⟨x, y, hp, hq⟩ := h
  rw [hp, hq, Path.length_comp, Path.length_comp, Nat.add_comm]

/-- If `p` has length `0`, then `ClPathEquiv p q` holds iff `p = q`. -/
theorem clPathEquiv_of_length_eq_zero {p q : ClPath E} (hp0 : p.2.length = 0) :
    ClPathEquiv p q ↔ p = q := by
  constructor
  · rintro ⟨x, y, hp, hq⟩
    have hlen := congrArg Path.length hp
    rw [hp0, Path.length_comp] at hlen
    rcases p with ⟨vp, pp⟩; rcases q with ⟨vq, pq⟩
    dsimp only at x y hp hq hp0
    obtain rfl := x.eq_of_length_zero (by omega)
    obtain rfl := x.eq_nil_of_length_zero (by omega)
    obtain rfl := y.eq_nil_of_length_zero (by omega)
    obtain rfl := pp.eq_nil_of_length_zero hp0
    rw [Path.nil_comp] at hq; subst hq; rfl
  · rintro rfl; exact ClPathEquiv.refl p

/-- For a closed path `p` of positive length, `ClPathEquiv p q` holds iff `q` has positive length
and `p.2.toTotalList` is a cyclic rotation of `q.2.toTotalList`. -/
theorem clPathEquiv_iff_isRotated_of_length_pos {p q : ClPath E} (hp : 0 < p.2.length) :
    ClPathEquiv p q ↔ 0 < q.2.length ∧ List.IsRotated p.2.toTotalList q.2.toTotalList := by
  constructor
  · intro h
    obtain ⟨x, y, hpx, hqy⟩ := h
    refine ⟨by rw [← ClPathEquiv.length_eq ⟨x, y, hpx, hqy⟩]; exact hp, ?_⟩
    rw [hpx, hqy, Path.toTotalList_comp, Path.toTotalList_comp]
    exact List.isRotated_append
  · rintro ⟨hq, n, hn⟩
    have hmod : p.2.toTotalList.rotate (n % p.2.toTotalList.length) = q.2.toTotalList := by
      rwa [List.rotate_mod]
    let m := n % p.2.toTotalList.length
    have hm_le : m ≤ p.2.length := by
      rw [← Path.length_toTotalList]
      exact Nat.le_of_lt (Nat.mod_lt n (by rwa [Path.length_toTotalList]))
    have hrot : p.2.toTotalList.drop m ++ p.2.toTotalList.take m = q.2.toTotalList := by
      rwa [← List.rotate_eq_drop_append_take (by rwa [Path.length_toTotalList])]
    obtain ⟨c, p₁, p₂, hp_eq, hp₁_len⟩ := p.2.exists_eq_comp_of_le_length hm_le
    have hp_list : p.2.toTotalList = p₁.toTotalList ++ p₂.toTotalList := by
      rw [hp_eq, Path.toTotalList_comp]
    have hp₁_take : p₁.toTotalList = p.2.toTotalList.take m := by
      rw [hp_list, List.take_left' (by rw [Path.length_toTotalList]; exact hp₁_len)]
    have hp₂_drop : p₂.toTotalList = p.2.toTotalList.drop m := by
      rw [hp_list, List.drop_left' (by rw [Path.length_toTotalList]; exact hp₁_len)]
    rw [← hp₂_drop, ← hp₁_take] at hrot
    have hp₂_le : p₂.length ≤ q.2.length := by
      have hlen := congrArg List.length hrot
      simp only [List.length_append, Path.length_toTotalList] at hlen; omega
    obtain ⟨d, q₁, q₂, hq_eq, hq₁_len⟩ := q.2.exists_eq_comp_of_le_length hp₂_le
    have hq_split : p₂.toTotalList ++ p₁.toTotalList = q₁.toTotalList ++ q₂.toTotalList := by
      rwa [hq_eq, Path.toTotalList_comp] at hrot
    obtain ⟨hl₁, hl₂⟩ := List.append_inj hq_split (by simp [hq₁_len])
    by_cases hm0 : m = 0
    · have hpq_list : p.2.toTotalList = q.2.toTotalList := by
        change p.2.toTotalList.rotate m = q.2.toTotalList at hmod
        rw [hm0, List.rotate_zero] at hmod
        exact hmod
      rcases p with ⟨vp, pp⟩; rcases q with ⟨vq, pq⟩
      obtain ⟨rfl, -, hpq⟩ := Path.eq_and_heq_of_length_pos_of_toTotalList_eq hp hpq_list
      obtain rfl := eq_of_heq hpq; exact ClPathEquiv.refl _
    · have hp₁_pos : 0 < p₁.length := by omega
      by_cases hp₂0 : p₂.length = 0
      · rcases p with ⟨vp, pp⟩; rcases q with ⟨vq, pq⟩
        dsimp only at c p₁ p₂ hp_eq hp₁_len hp₂0 hl₁ hl₂ q₁ q₂ hq_eq hq₁_len
        obtain rfl := p₂.eq_of_length_zero hp₂0
        obtain rfl := p₂.eq_nil_of_length_zero hp₂0
        have hq₁0 : q₁.length = 0 := by omega
        obtain rfl := q₁.eq_of_length_zero hq₁0
        obtain rfl := q₁.eq_nil_of_length_zero hq₁0
        rw [Path.comp_nil] at hp_eq; rw [Path.nil_comp] at hq_eq
        subst hp_eq; subst hq_eq
        obtain ⟨rfl, -, hpq⟩ := Path.eq_and_heq_of_length_pos_of_toTotalList_eq hp₁_pos hl₂
        obtain rfl := eq_of_heq hpq; exact ClPathEquiv.refl _
      · have hp₂_pos : 0 < p₂.length := Nat.pos_of_ne_zero hp₂0
        rcases p with ⟨vp, pp⟩; rcases q with ⟨vq, pq⟩
        dsimp only at c d p₁ p₂ q₁ q₂ hp_eq hq_eq hl₁ hl₂
        obtain ⟨rfl, rfl, heq₁⟩ := Path.eq_and_heq_of_length_pos_of_toTotalList_eq hp₂_pos hl₁
        obtain ⟨-, -, heq₂⟩ := Path.eq_and_heq_of_length_pos_of_toTotalList_eq hp₁_pos hl₂
        obtain rfl := eq_of_heq heq₁; obtain rfl := eq_of_heq heq₂
        exact ⟨p₁, p₂, hp_eq, hq_eq⟩

/-- Transitivity of `ClPathEquiv`. -/
@[trans] theorem ClPathEquiv.trans {p q r : ClPath E}
    (hpq : ClPathEquiv p q) (hqr : ClPathEquiv q r) : ClPathEquiv p r := by
  by_cases hp0 : p.2.length = 0
  · obtain rfl := (clPathEquiv_of_length_eq_zero hp0).mp hpq; exact hqr
  · have hp : 0 < p.2.length := Nat.pos_of_ne_zero hp0
    obtain ⟨hq, hrot₁⟩ := (clPathEquiv_iff_isRotated_of_length_pos hp).mp hpq
    obtain ⟨hr, hrot₂⟩ := (clPathEquiv_iff_isRotated_of_length_pos hq).mp hqr
    exact (clPathEquiv_iff_isRotated_of_length_pos hp).mpr ⟨hr, hrot₁.trans hrot₂⟩

end Equiv

/-- `Setoid` structure on `ClPath E` given by cyclic equivalence `ClPathEquiv`. -/
def clPathSetoid (E : Type u) [Quiver.{v} E] : Setoid (ClPath E) where
  r := ClPathEquiv
  iseqv := ⟨ClPathEquiv.refl, ClPathEquiv.symm, ClPathEquiv.trans⟩

/-- `Setoid` structure on positive-length closed paths `PosClPath E` given by `ClPathEquiv`. -/
def posClPathSetoid (E : Type u) [Quiver.{v} E] : Setoid (PosClPath E) where
  r p q := ClPathEquiv p.1 q.1
  iseqv := ⟨fun p ↦ ClPathEquiv.refl p.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Cyclic equivalence classes of positive-length closed paths in `E`. -/
abbrev PosClPathClass (E : Type u) [Quiver.{v} E] : Type (max u v) :=
  Quotient (posClPathSetoid E)

/-- Construct the cyclic equivalence class of a positive-length closed path `c : Path v v`. -/
def mkPosClPathClass {E : Type u} [Quiver.{v} E] (v : E) (c : Path v v) (hc : 0 < c.length) :
    PosClPathClass E :=
  Quotient.mk (posClPathSetoid E) ⟨⟨v, c⟩, hc⟩

@[simp] theorem mkPosClPathClass_eq_iff {E : Type u} [Quiver.{v} E]
    {v₁ v₂ : E} {c₁ : Path v₁ v₁} {c₂ : Path v₂ v₂} (h₁ : 0 < c₁.length) (h₂ : 0 < c₂.length) :
    mkPosClPathClass v₁ c₁ h₁ = mkPosClPathClass v₂ c₂ h₂ ↔ ClPathEquiv ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ :=
  Quotient.eq

theorem mkPosClPathClass_comp_comm {E : Type u} [Quiver.{v} E]
    {u w : E} (x : Path u w) (y : Path w u) (h₁ : 0 < (x.comp y).length)
    (h₂ : 0 < (y.comp x).length) :
    mkPosClPathClass u (x.comp y) h₁ = mkPosClPathClass w (y.comp x) h₂ :=
  (mkPosClPathClass_eq_iff h₁ h₂).mpr ⟨x, y, rfl, rfl⟩

end ClosedPaths

/-! ### 3. Universal trace invariant on `CohnPathAlgebra` and `LeavittPathAlgebra` -/

section UniversalTrace

/-- Unquotiented trace codomain `R^{(E^0)} × R^{(PosClPathClass E)} × R^{(PosClPathClass E)}`. -/
abbrev RawTraceCodomain (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] :
    Type (max u v w) :=
  (E →₀ R) × (PosClPathClass E →₀ R) × (PosClPathClass E →₀ R)

/-- Universal cyclic trace codomain
`(R^{(E^0)} ⧸ span_R {B_v}) × R^{(PosClPathClass E)} × R^{(PosClPathClass E)}` classifying
`L_R(E) / [L_R(E), L_R(E)]`. -/
abbrev TraceCodomain (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] :
    Type (max u v w) :=
  ((E →₀ R) ⧸ bSpanSubmodule R E) × (PosClPathClass E →₀ R) × (PosClPathClass E →₀ R)

section TraceDefs

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- Quotient map `RawTraceCodomain R E →ₗ[R] TraceCodomain R E` modding out `bSpanSubmodule R E`
in the first factor. -/
noncomputable def rawToTraceCodomain (E : Type u) [Quiver.{v} E] :
    RawTraceCodomain R E →ₗ[R] TraceCodomain R E where
  toFun z := (Submodule.Quotient.mk z.1, z.2.1, z.2.2)
  map_add' z₁ z₂ := by ext <;> simp
  map_smul' r z := by ext <;> simp

@[simp] theorem rawToTraceCodomain_apply (z : RawTraceCodomain R E) :
    rawToTraceCodomain R E z = (Submodule.Quotient.mk z.1, z.2.1, z.2.2) := rfl

/-- Raw trace value of a normal-form basis index `⟨w, α, β⟩ : GhostMonomialIndex E` prior to
quotienting `E →₀ R` by `bSpanSubmodule R E`. -/
noncomputable def monomialTraceRaw (idx : GhostMonomialIndex E) : RawTraceCodomain R E := by
  classical
  exact if h : idx.2.1.1 = idx.2.2.1 then
    if (h ▸ idx.2.1.2 : Path idx.2.2.1 idx.1) = idx.2.2.2 then
      (epsilonVecR R idx.1, 0, 0)
    else if hpos : ∃ y : Path idx.1 idx.1,
        0 < y.length ∧ (h ▸ idx.2.1.2 : Path idx.2.2.1 idx.1) = idx.2.2.2.comp y then
      (0, Finsupp.single (mkPosClPathClass idx.1 (Classical.choose hpos)
        (Classical.choose_spec hpos).1) 1, 0)
    else if hneg : ∃ z : Path idx.1 idx.1,
        0 < z.length ∧ idx.2.2.2 = (h ▸ idx.2.1.2 : Path idx.2.2.1 idx.1).comp z then
      (0, 0, Finsupp.single (mkPosClPathClass idx.1 (Classical.choose hneg)
        (Classical.choose_spec hneg).1) 1)
    else 0
  else 0

/-- Universal trace value of a normal-form basis index `idx : GhostMonomialIndex E` in
`TraceCodomain R E`. -/
noncomputable def monomialTrace (idx : GhostMonomialIndex E) : TraceCodomain R E :=
  rawToTraceCodomain R E (monomialTraceRaw R idx)

@[simp] theorem monomialTraceRaw_diag {u w : E} (p : Path u w) :
    monomialTraceRaw R (⟨w, ⟨u, p⟩, ⟨u, p⟩⟩ : GhostMonomialIndex E) =
      (epsilonVecR R w, 0, 0) := by
  classical
  dsimp only [monomialTraceRaw]
  simp

@[simp] theorem monomialTraceRaw_comp_pos {u w : E} (β : Path u w) (y : Path w w)
    (hy : 0 < y.length) :
    monomialTraceRaw R (⟨w, ⟨u, β.comp y⟩, ⟨u, β⟩⟩ : GhostMonomialIndex E) =
      (0, Finsupp.single (mkPosClPathClass w y hy) 1, 0) := by
  classical
  have hne : β.comp y ≠ β := fun heq ↦ by
    have hlen := congrArg Path.length heq; rw [Path.length_comp] at hlen; omega
  have hex : ∃ y' : Path w w, 0 < y'.length ∧ β.comp y = β.comp y' := ⟨y, hy, rfl⟩
  dsimp only [monomialTraceRaw]
  split_ifs <;> try contradiction
  have hy_eq : Classical.choose hex = y :=
    (Path.comp_injective_right β (Classical.choose_spec hex).2).symm
  have hcls : mkPosClPathClass w (Classical.choose hex) (Classical.choose_spec hex).1 =
      mkPosClPathClass w y hy :=
    (mkPosClPathClass_eq_iff _ hy).mpr (by rw [hy_eq])
  rw [hcls]

@[simp] theorem monomialTraceRaw_comp_neg {u w : E} (α : Path u w) (z : Path w w)
    (hz : 0 < z.length) :
    monomialTraceRaw R (⟨w, ⟨u, α⟩, ⟨u, α.comp z⟩⟩ : GhostMonomialIndex E) =
      (0, 0, Finsupp.single (mkPosClPathClass w z hz) 1) := by
  classical
  have hne : α ≠ α.comp z := fun heq ↦ by
    have hlen := congrArg Path.length heq; rw [Path.length_comp] at hlen; omega
  have hno_pos : ¬ ∃ y : Path w w, 0 < y.length ∧ α = (α.comp z).comp y := by
    rintro ⟨y, -, heq⟩
    have hlen := congrArg Path.length heq; simp only [Path.length_comp] at hlen; omega
  have hex : ∃ z' : Path w w, 0 < z'.length ∧ α.comp z = α.comp z' := ⟨z, hz, rfl⟩
  dsimp only [monomialTraceRaw]
  split_ifs <;> try contradiction
  have hz_eq : Classical.choose hex = z :=
    (Path.comp_injective_right α (Classical.choose_spec hex).2).symm
  have hcls : mkPosClPathClass w (Classical.choose hex) (Classical.choose_spec hex).1 =
      mkPosClPathClass w z hz :=
    (mkPosClPathClass_eq_iff _ hz).mpr (by rw [hz_eq])
  rw [hcls]

theorem monomialTraceRaw_of_source_ne {w u₁ u₂ : E} (α : Path u₁ w) (β : Path u₂ w)
    (hu : u₁ ≠ u₂) :
    monomialTraceRaw R (⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩ : GhostMonomialIndex E) = 0 := by
  classical
  dsimp only [monomialTraceRaw]
  split_ifs <;> first | contradiction | rfl

theorem monomialTraceRaw_of_incomparable {w : E} (α β : TotalPathTo w)
    (h₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨α.1, w, α.2⟩ ⟨β.1, w, β.2⟩)
    (h₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨β.1, w, β.2⟩ ⟨α.1, w, α.2⟩) :
    monomialTraceRaw R ⟨w, α, β⟩ = 0 := by
  classical
  rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
  dsimp only at h₁ h₂
  by_cases hu : u₁ = u₂
  · subst hu
    have hne : α ≠ β := fun heq ↦ by subst heq; exact h₁ (.refl _)
    have hno_pos : ¬ ∃ y : Path w w, 0 < y.length ∧ α = β.comp y := by
      rintro ⟨y, -, rfl⟩
      exact h₂ (TauCeti.Quiver.TotalPath.isPrefix_iff.mpr
        ⟨⟨w, w, y⟩, by rw [TauCeti.Quiver.TotalPath.mul?_mk]⟩)
    have hno_neg : ¬ ∃ z : Path w w, 0 < z.length ∧ β = α.comp z := by
      rintro ⟨z, -, rfl⟩
      exact h₁ (TauCeti.Quiver.TotalPath.isPrefix_iff.mpr
        ⟨⟨w, w, z⟩, by rw [TauCeti.Quiver.TotalPath.mul?_mk]⟩)
    dsimp only [monomialTraceRaw]
    split_ifs <;> first | contradiction | rfl
  · exact monomialTraceRaw_of_source_ne R α β hu

/-- Exhaustive four-case prefix trichotomy for two paths `α, β : TotalPathTo w` sharing target
vertex `w`. -/
theorem totalPathTo_trichotomy {w : E} (α β : TotalPathTo w) :
    (α = β) ∨
    (∃ (h : α.1 = β.1) (y : Path w w), 0 < y.length ∧ h ▸ α.2 = β.2.comp y) ∨
    (∃ (h : β.1 = α.1) (z : Path w w), 0 < z.length ∧ h ▸ β.2 = α.2.comp z) ∨
    (¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨α.1, w, α.2⟩ ⟨β.1, w, β.2⟩ ∧
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨β.1, w, β.2⟩ ⟨α.1, w, α.2⟩) := by
  by_cases hp₁ : TauCeti.Quiver.TotalPath.IsPrefix ⟨β.1, w, β.2⟩ ⟨α.1, w, α.2⟩
  · obtain ⟨h, y, hy, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ) β.2 α.2 hp₁
    rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
    dsimp only at h hy; subst h
    by_cases hy0 : y.length = 0
    · obtain rfl := y.eq_nil_of_length_zero hy0; rw [Path.comp_nil] at hy
      exact Or.inl (by subst hy; rfl)
    · exact Or.inr (Or.inl ⟨rfl, y, Nat.pos_of_ne_zero hy0, hy⟩)
  · by_cases hp₂ : TauCeti.Quiver.TotalPath.IsPrefix ⟨α.1, w, α.2⟩ ⟨β.1, w, β.2⟩
    · obtain ⟨h, z, hz, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ) α.2 β.2 hp₂
      rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
      dsimp only at h hz; subst h
      by_cases hz0 : z.length = 0
      · obtain rfl := z.eq_nil_of_length_zero hz0; rw [Path.comp_nil] at hz
        exact Or.inl (by subst hz; rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, z, Nat.pos_of_ne_zero hz0, hz⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp₂, hp₁⟩))

@[simp, grind =] theorem GhostMonomialIndex.swap_mk {w : E} (α β : TotalPathTo w) :
    GhostMonomialIndex.swap (⟨w, α, β⟩ : GhostMonomialIndex E) = ⟨w, β, α⟩ := rfl

/-- Swapping `idx` swaps the positive and negative closed-path components of `monomialTraceRaw`. -/
theorem monomialTraceRaw_swap (idx : GhostMonomialIndex E) :
    monomialTraceRaw R idx.swap =
      ((monomialTraceRaw R idx).1, (monomialTraceRaw R idx).2.2, (monomialTraceRaw R idx).2.1) := by
  rcases idx with ⟨w, α, β⟩
  rw [GhostMonomialIndex.swap_mk]
  rcases totalPathTo_trichotomy α β with rfl | ⟨h, y, hy, hα⟩ | ⟨h, z, hz, hβ⟩ | ⟨h₁, h₂⟩
  · rcases α with ⟨u, p⟩; simp
  · rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
    dsimp only at h hα; subst h; subst hα; simp [hy]
  · rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
    dsimp only at h hβ; subst h; subst hβ; simp [hz]
  · rw [monomialTraceRaw_of_incomparable R α β h₁ h₂,
      monomialTraceRaw_of_incomparable R β α h₂ h₁]; rfl

/-- Prepending a common initial edge `e : a ⟶ u` to both paths in `⟨w, ⟨u, α⟩, ⟨u, β⟩⟩`
leaves `monomialTraceRaw` invariant. -/
theorem monomialTraceRaw_toPath_comp {a u w : E} (e : a ⟶ u) (α β : Path u w) :
    monomialTraceRaw R (⟨w, ⟨a, e.toPath.comp α⟩, ⟨a, e.toPath.comp β⟩⟩ : GhostMonomialIndex E) =
      monomialTraceRaw R (⟨w, ⟨u, α⟩, ⟨u, β⟩⟩ : GhostMonomialIndex E) := by
  rcases totalPathTo_trichotomy ⟨u, α⟩ ⟨u, β⟩ with
    hdiag | ⟨h0, y, hy, hα⟩ | ⟨h0, z, hz, hβ⟩ | ⟨h₁, h₂⟩
  · obtain rfl : α = β := eq_of_heq (Sigma.mk.inj hdiag).2
    simp
  · cases h0; dsimp only at hα; subst hα
    rw [← Path.comp_assoc, monomialTraceRaw_comp_pos _ _ _ hy, monomialTraceRaw_comp_pos _ _ _ hy]
  · cases h0; dsimp only at hβ; subst hβ
    rw [← Path.comp_assoc, monomialTraceRaw_comp_neg _ _ _ hz, monomialTraceRaw_comp_neg _ _ _ hz]
  · dsimp only at h₁ h₂
    have hlift : ∀ {p q : Path u w},
        ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w, p⟩ ⟨u, w, q⟩ →
        ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨a, w, e.toPath.comp p⟩ ⟨a, w, e.toPath.comp q⟩ := by
      intro p q hpq hpref
      obtain ⟨h0, r, heq, -⟩ :=
        cohnGhostPath_mul_cohnPath_prefix (R := ℤ) (e.toPath.comp p) (e.toPath.comp q) hpref
      cases h0
      rw [Path.comp_assoc] at heq
      have hpqr := Path.comp_injective_right e.toPath heq
      exact hpq (TauCeti.Quiver.TotalPath.isPrefix_iff.mpr
        ⟨⟨w, w, r⟩, by rw [TauCeti.Quiver.TotalPath.mul?_mk, hpqr]⟩)
    rw [monomialTraceRaw_of_incomparable R _ _ (hlift h₁) (hlift h₂),
      monomialTraceRaw_of_incomparable R _ _ h₁ h₂]

/-- Linear lift of `monomialTraceRaw R` along `cohnBasis R` to `CohnPathAlgebra R E`. -/
noncomputable def cohnTraceRaw (E : Type u) [Quiver.{v} E] :
    CohnPathAlgebra R E →ₗ[R] RawTraceCodomain R E :=
  (cohnBasis R (E := E)).constr R (monomialTraceRaw R (E := E))

@[simp] theorem cohnTraceRaw_cohnMonomial (idx : GhostMonomialIndex E) :
    cohnTraceRaw R E (cohnMonomial R idx) = monomialTraceRaw R idx := by
  rw [cohnTraceRaw, ← cohnBasis_apply, Module.Basis.constr_basis]

/-- Universal cyclic trace map on `CohnPathAlgebra R E`. -/
noncomputable def cohnTraceMap (E : Type u) [Quiver.{v} E] :
    CohnPathAlgebra R E →ₗ[R] TraceCodomain R E :=
  (rawToTraceCodomain R E).comp (cohnTraceRaw R E)

@[simp] theorem cohnTraceMap_cohnMonomial (idx : GhostMonomialIndex E) :
    cohnTraceMap R E (cohnMonomial R idx) =
      rawToTraceCodomain R E (monomialTraceRaw R idx) := by
  rw [cohnTraceMap, LinearMap.comp_apply, cohnTraceRaw_cohnMonomial]

/-- Compatibility of `cohnTraceRaw` with the involution `star` on `CohnPathAlgebra R E`. -/
theorem cohnTraceRaw_star (a : CohnPathAlgebra R E) :
    cohnTraceRaw R E (star a) =
      ((cohnTraceRaw R E a).1, (cohnTraceRaw R E a).2.2, (cohnTraceRaw R E a).2.1) := by
  let swapRaw : RawTraceCodomain R E →ₗ[R] RawTraceCodomain R E :=
    { toFun := fun z ↦ (z.1, z.2.2, z.2.1)
      map_add' := fun z₁ z₂ ↦ by ext <;> simp
      map_smul' := fun r z ↦ by ext <;> simp }
  change cohnTraceRaw R E (star a) = swapRaw (cohnTraceRaw R E a)
  have ha : a ∈ Submodule.span R (Set.range (cohnMonomial R (E := E))) := by
    rw [span_cohnMonomial_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨idx, rfl⟩
    rw [← cohnMonomial_swap, cohnTraceRaw_cohnMonomial, cohnTraceRaw_cohnMonomial]
    exact monomialTraceRaw_swap R idx
  · simp
  · intro x y _ _ hx hy; rw [star_add, map_add, map_add, map_add, hx, hy]
  · intro r x _ hx; rw [CohnPathAlgebra.star_smul_ring, map_smul, map_smul, map_smul, hx]

/-- Compatibility of `cohnTraceMap` with `star`: `star` fixes the vertex component and swaps the
positive and negative closed-path components. -/
theorem cohnTraceMap_star (a : CohnPathAlgebra R E) :
    cohnTraceMap R E (star a) =
      ((cohnTraceMap R E a).1, (cohnTraceMap R E a).2.2, (cohnTraceMap R E a).2.1) := by
  rw [cohnTraceMap, LinearMap.comp_apply, cohnTraceRaw_star]; rfl

private theorem cohnTraceMap_ckDouble_comp_pos_eq_zero (v : E) (hv : IsRegularVertex v)
    {u : E} (ρ : Path u v) (y : Path v v) (hy : 0 < y.length) :
    cohnTraceMap R E (ckDouble R v hv ⟨u, ρ.comp y⟩ ⟨u, ρ⟩) = 0 := by
  classical
  let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  obtain ⟨ssplit, hs⟩ : ∃ s, y = (TauCeti.pathFirstArrowEquiv v v).symm s :=
    ⟨TauCeti.pathFirstArrowEquiv v v y, (Equiv.symm_apply_apply _ _).symm⟩
  rcases ssplit with ⟨⟨_⟩⟩ | ⟨c, e₀, y'⟩
  · simp [hs] at hy
  · rw [hs, TauCeti.pathFirstArrowEquiv_symm_inr] at hy ⊢
    rw [ckDouble_eq_sub_sum, map_sub, map_sum, cohnTraceMap_cohnMonomial,
      monomialTraceRaw_comp_pos R ρ (e₀.toPath.comp y') hy, rawToTraceCodomain_apply]
    let s₀ : Star v := ⟨c, e₀⟩
    have hterm : ∀ s : Star v,
        cohnTraceMap R E
          (cohnMonomial R ⟨s.1, ⟨u, (ρ.comp (e₀.toPath.comp y')).cons s.2⟩,
            ⟨u, ρ.cons s.2⟩⟩) =
          if s = s₀ then
            ((0 : (E →₀ R) ⧸ bSpanSubmodule R E),
              Finsupp.single (mkPosClPathClass v (e₀.toPath.comp y') hy) 1, 0)
          else 0 := by
      intro s
      by_cases hss : s = s₀
      · subst hss
        have hpath : (ρ.comp (e₀.toPath.comp y')).cons e₀ =
            (ρ.cons e₀).comp (y'.cons e₀) := by
          rw [← Path.comp_toPath_eq_cons, ← Path.comp_toPath_eq_cons,
            ← Path.comp_toPath_eq_cons, Path.comp_assoc, Path.comp_assoc, Path.comp_assoc]
        have hy'_pos : 0 < (y'.cons e₀).length := by simp
        rw [hpath, cohnTraceMap_cohnMonomial,
          monomialTraceRaw_comp_pos R (ρ.cons e₀) (y'.cons e₀) hy'_pos,
          rawToTraceCodomain_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        have hcl : mkPosClPathClass c (y'.cons e₀) hy'_pos =
            mkPosClPathClass v (e₀.toPath.comp y') hy := by
          refine (mkPosClPathClass_eq_iff hy'_pos hy).mpr ⟨y', e₀.toPath, ?_, rfl⟩
          rw [Path.comp_toPath_eq_cons]
        simp [hcl]
      · have hinc₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix
            ⟨u, s.1, (ρ.comp (e₀.toPath.comp y')).cons s.2⟩ ⟨u, s.1, ρ.cons s.2⟩ := by
          intro hpref
          obtain ⟨⟨a, b, r⟩, hr⟩ := TauCeti.Quiver.TotalPath.isPrefix_iff.mp hpref
          have hlen := TauCeti.Quiver.TotalPath.length_eq_add_of_mul?_eq_some hr
          dsimp only at hlen
          simp only [Path.length_cons, Path.length_comp, Path.length_toPath] at hlen; omega
        have hinc₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix
            ⟨u, s.1, ρ.cons s.2⟩ ⟨u, s.1, (ρ.comp (e₀.toPath.comp y')).cons s.2⟩ := by
          intro hpref
          obtain ⟨h0, r, heq, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ)
            (ρ.cons s.2) ((ρ.comp (e₀.toPath.comp y')).cons s.2) hpref
          cases h0
          have heq' : ρ.comp (s.2.toPath.comp r) =
              ρ.comp (e₀.toPath.comp (y'.cons s.2)) := by
            have hL : (ρ.cons s.2).comp r = ρ.comp (s.2.toPath.comp r) := by
              rw [← Path.comp_toPath_eq_cons, Path.comp_assoc]
            have hR : (ρ.comp (e₀.toPath.comp y')).cons s.2 =
                ρ.comp (e₀.toPath.comp (y'.cons s.2)) := by
              rw [← Path.comp_toPath_eq_cons, ← Path.comp_toPath_eq_cons (p := y'),
                Path.comp_assoc, Path.comp_assoc]
            rw [← hL, ← hR, heq]
          exact hss (Path.star_mk_eq_of_toPath_comp_eq (Path.comp_injective_right ρ heq'))
        rw [cohnTraceMap_cohnMonomial, monomialTraceRaw_of_incomparable R _ _ hinc₁ hinc₂,
          map_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hss)]
    rw [Finset.sum_congr rfl (fun s _ ↦ hterm s), Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ _) hn)]
    simp

/-- `cohnTraceMap` vanishes on every generator `ckDouble R v hv γ ρ` of `ckIdeal R E`. -/
theorem cohnTraceMap_ckDouble_eq_zero (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v) :
    cohnTraceMap R E (ckDouble R v hv γ ρ) = 0 := by
  classical
  let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  rcases totalPathTo_trichotomy γ ρ with rfl | ⟨h, y, hy, hγ⟩ | ⟨h, z, hz, hρ⟩ | ⟨h₁, h₂⟩
  · rcases γ with ⟨u, p⟩
    rw [ckDouble_eq_sub_sum, map_sub, map_sum, cohnTraceMap_cohnMonomial, monomialTraceRaw_diag]
    have hterm : ∀ s : Star v,
        cohnTraceMap R E (cohnMonomial R ⟨s.1, ⟨u, p.cons s.2⟩, ⟨u, p.cons s.2⟩⟩) =
          (Submodule.Quotient.mk (epsilonVecR R s.1), 0, 0) := fun s ↦ by
      rw [cohnTraceMap_cohnMonomial, monomialTraceRaw_diag, rawToTraceCodomain_apply]
    simp_rw [hterm, rawToTraceCodomain_apply]
    ext
    · simp only [Prod.fst_sub, Prod.fst_zero, Prod.fst_sum]
      change (bSpanSubmodule R E).mkQ (epsilonVecR R v) -
        ∑ s : Star v, (bSpanSubmodule R E).mkQ (epsilonVecR R s.1) = 0
      rw [← map_sum, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hb : epsilonVecR R v - ∑ s : Star v, epsilonVecR R s.1 = -bVecR R v := by
        rw [bVecR_of_isRegularVertex R v hv, neg_sub]
      rw [hb]; exact Submodule.neg_mem _ (bVecR_mem_bSpanSubmodule R v)
    · simp [Prod.snd_sum]
    · simp [Prod.snd_sum]
  · rcases γ with ⟨u₁, γ⟩; rcases ρ with ⟨u₂, ρ⟩
    dsimp only at h hγ; subst h; subst hγ
    exact cohnTraceMap_ckDouble_comp_pos_eq_zero R v hv ρ y hy
  · rcases γ with ⟨u₁, γ⟩; rcases ρ with ⟨u₂, ρ⟩
    dsimp only at h hρ; subst h; subst hρ
    have hdual := cohnTraceMap_ckDouble_comp_pos_eq_zero R v hv γ z hz
    have hst := cohnTraceMap_star R (ckDouble R v hv ⟨u₂, γ.comp z⟩ ⟨u₂, γ⟩)
    rw [star_ckDouble, hdual] at hst; exact hst
  · rw [ckDouble_eq_sub_sum, map_sub, map_sum, cohnTraceMap_cohnMonomial,
      monomialTraceRaw_of_incomparable R γ ρ h₁ h₂, map_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hinc_ext : ∀ {a₁ a₂ : E} (p : Path a₁ v) (q : Path a₂ v),
        ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨a₁, v, p⟩ ⟨a₂, v, q⟩ →
        ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨a₂, v, q⟩ ⟨a₁, v, p⟩ →
        ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨a₁, s.1, p.cons s.2⟩ ⟨a₂, s.1, q.cons s.2⟩ := by
      intro a₁ a₂ p q hpq hqp hpref
      obtain ⟨h, r, heq, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ)
        (p.cons s.2) (q.cons s.2) hpref
      subst h
      have heq' : q.comp s.2.toPath = p.comp (s.2.toPath.comp r) := by
        rw [Path.comp_toPath_eq_cons, ← Path.comp_assoc, Path.comp_toPath_eq_cons]; exact heq
      by_cases hle : q.length ≤ p.length
      · obtain ⟨u, ⟨hu₁, -⟩, -⟩ := Path.levi heq' hle
        exact hqp (TauCeti.Quiver.TotalPath.isPrefix_iff.mpr
          ⟨⟨v, v, u⟩, by rw [TauCeti.Quiver.TotalPath.mul?_mk, hu₁]⟩)
      · obtain ⟨u, ⟨hu₁, -⟩, -⟩ := Path.levi heq'.symm (by omega)
        exact hpq (TauCeti.Quiver.TotalPath.isPrefix_iff.mpr
          ⟨⟨v, v, u⟩, by rw [TauCeti.Quiver.TotalPath.mul?_mk, hu₁]⟩)
    rw [cohnTraceMap_cohnMonomial,
      monomialTraceRaw_of_incomparable R _ _ (hinc_ext γ.2 ρ.2 h₁ h₂) (hinc_ext ρ.2 γ.2 h₂ h₁),
      map_zero]

/-- `cohnTraceMap` vanishes identically on `ckIdeal R E`. -/
theorem cohnTraceMap_eq_zero_of_mem_ckIdeal {x : CohnPathAlgebra R E} (hx : x ∈ ckIdeal R E) :
    cohnTraceMap R E x = 0 := by
  rw [mem_ckIdeal_iff_mem_span_ckDouble] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, hv, γ, ρ, rfl⟩; exact cohnTraceMap_ckDouble_eq_zero R v hv γ ρ
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro r a _ ha; rw [map_smul, ha, smul_zero]

private theorem cohnTraceMap_surjInv_cohnToLeavitt (a : CohnPathAlgebra R E) :
    cohnTraceMap R E (Function.surjInv (cohnToLeavitt_surjective R E) (cohnToLeavitt R E a)) =
      cohnTraceMap R E a := by
  have heq := Function.surjInv_eq (cohnToLeavitt_surjective R E) (cohnToLeavitt R E a)
  have hsub : cohnToLeavitt R E
      (Function.surjInv (cohnToLeavitt_surjective R E) (cohnToLeavitt R E a) - a) = 0 := by
    rw [map_sub, heq, sub_self]
  have h0 := cohnTraceMap_eq_zero_of_mem_ckIdeal R ((cohnToLeavitt_eq_zero_iff R E).mp hsub)
  rwa [map_sub, sub_eq_zero] at h0

/-- Universal cyclic trace map `LeavittPathAlgebra R E →ₗ[R] TraceCodomain R E` descended from
`cohnTraceMap R E` across `cohnToLeavitt R E`. -/
noncomputable def leavittTraceMap (E : Type u) [Quiver.{v} E] :
    LeavittPathAlgebra R E →ₗ[R] TraceCodomain R E where
  toFun z := cohnTraceMap R E (Function.surjInv (cohnToLeavitt_surjective R E) z)
  map_add' z₁ z₂ := by
    obtain ⟨a₁, rfl⟩ := cohnToLeavitt_surjective R E z₁
    obtain ⟨a₂, rfl⟩ := cohnToLeavitt_surjective R E z₂
    rw [← map_add, cohnTraceMap_surjInv_cohnToLeavitt, cohnTraceMap_surjInv_cohnToLeavitt,
      cohnTraceMap_surjInv_cohnToLeavitt, map_add]
  map_smul' r z := by
    obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective R E z
    dsimp only [RingHom.id_apply]
    rw [← map_smul, cohnTraceMap_surjInv_cohnToLeavitt, cohnTraceMap_surjInv_cohnToLeavitt,
      map_smul]

@[simp, grind =] theorem leavittTraceMap_cohnToLeavitt (a : CohnPathAlgebra R E) :
    leavittTraceMap R E (cohnToLeavitt R E a) = cohnTraceMap R E a :=
  cohnTraceMap_surjInv_cohnToLeavitt R a

/-- Compatibility of `leavittTraceMap` with `star` on `LeavittPathAlgebra R E`. -/
theorem leavittTraceMap_star (z : LeavittPathAlgebra R E) :
    leavittTraceMap R E (star z) =
      ((leavittTraceMap R E z).1, (leavittTraceMap R E z).2.2, (leavittTraceMap R E z).2.1) := by
  obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective R E z
  rw [← map_star, leavittTraceMap_cohnToLeavitt, leavittTraceMap_cohnToLeavitt]
  exact cohnTraceMap_star R a

/-! ### 4. Cyclic invariance of `cohnTraceMap` and `leavittTraceMap` -/

private theorem cohnTraceMap_cohnVertex_mul_comm (v : E) (m : GhostMonomialIndex E) :
    cohnTraceMap R E (cohnVertex R v * cohnMonomial R m) =
      cohnTraceMap R E (cohnMonomial R m * cohnVertex R v) := by
  rcases m with ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩
  by_cases hu : u₁ = u₂
  · subst hu
    by_cases hv : v = u₁
    · subst hv
      rw [cohnMonomial_def, ← mul_assoc, cohnVertex_mul_cohnPath, mul_assoc,
        cohnGhostPath_mul_cohnVertex]
    · rw [cohnMonomial_def, ← mul_assoc, cohnVertex_mul_cohnPath_of_ne R α hv, zero_mul,
        mul_assoc, cohnGhostPath_mul_cohnVertex_of_ne R β (Ne.symm hv), mul_zero]
  · have hL : cohnTraceMap R E (cohnVertex R v * cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩) = 0 := by
      by_cases hv : v = u₁
      · subst hv
        rw [cohnMonomial_def, ← mul_assoc, cohnVertex_mul_cohnPath,
          show cohnPath R α * cohnGhostPath R β = cohnMonomial R ⟨w, ⟨v, α⟩, ⟨u₂, β⟩⟩ from rfl,
          cohnTraceMap_cohnMonomial, monomialTraceRaw_of_source_ne R α β hu, map_zero]
      · rw [cohnMonomial_def, ← mul_assoc, cohnVertex_mul_cohnPath_of_ne R α hv, zero_mul,
          map_zero]
    have hR : cohnTraceMap R E (cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩ * cohnVertex R v) = 0 := by
      by_cases hv : u₂ = v
      · subst hv
        rw [cohnMonomial_def, mul_assoc, cohnGhostPath_mul_cohnVertex,
          show cohnPath R α * cohnGhostPath R β = cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩ from rfl,
          cohnTraceMap_cohnMonomial, monomialTraceRaw_of_source_ne R α β hu, map_zero]
      · rw [cohnMonomial_def, mul_assoc, cohnGhostPath_mul_cohnVertex_of_ne R β hv, mul_zero,
          map_zero]
    rw [hL, hR]

private theorem cohnTraceMap_cohnEdge_mul_comm {a b : E} (e : a ⟶ b) (m : GhostMonomialIndex E) :
    cohnTraceMap R E (cohnEdge R e * cohnMonomial R m) =
      cohnTraceMap R E (cohnMonomial R m * cohnEdge R e) := by
  rcases m with ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩
  obtain ⟨bsplit, hb_eq⟩ : ∃ s, β = (TauCeti.pathFirstArrowEquiv u₂ w).symm s :=
    ⟨TauCeti.pathFirstArrowEquiv u₂ w β, (Equiv.symm_apply_apply _ _).symm⟩
  rcases bsplit with ⟨⟨rfl⟩⟩ | ⟨c, f, β'⟩
  · rw [hb_eq, TauCeti.pathFirstArrowEquiv_symm_inl]
    by_cases hbu : b = u₁
    · subst hbu
      have hL_prod : cohnEdge R e * cohnMonomial R ⟨u₂, ⟨b, α⟩, ⟨u₂, Path.nil⟩⟩ =
          cohnMonomial R ⟨u₂, ⟨a, e.toPath.comp α⟩, ⟨u₂, Path.nil⟩⟩ := by
        simp only [cohnMonomial_def, ← mul_assoc, ← cohnPath_toPath, ← cohnPath_comp]
      rw [hL_prod]
      by_cases hau : a = u₂
      · subst hau
        have hR_prod : cohnMonomial R ⟨a, ⟨b, α⟩, ⟨a, Path.nil⟩⟩ * cohnEdge R e =
            cohnMonomial R ⟨b, ⟨b, α.cons e⟩, ⟨b, Path.nil⟩⟩ := by
          rw [cohnMonomial_def, cohnGhostPath_nil, mul_assoc, cohnVertex_mul_cohnEdge,
            ← cohnPath_cons, cohnMonomial_def, cohnGhostPath_nil, cohnPath_mul_cohnVertex]
        have hpos₁ : 0 < (e.toPath.comp α).length := by simp
        have hpos₂ : 0 < (α.cons e).length := by simp
        have hα₁ : e.toPath.comp α = (Path.nil : Path a a).comp (e.toPath.comp α) :=
          (Path.nil_comp _).symm
        have hα₂ : α.cons e = (Path.nil : Path b b).comp (α.cons e) :=
          (Path.nil_comp _).symm
        rw [hR_prod, cohnTraceMap_cohnMonomial, cohnTraceMap_cohnMonomial]
        conv_lhs => rw [hα₁]
        conv_rhs => rw [hα₂]
        rw [monomialTraceRaw_comp_pos R Path.nil (e.toPath.comp α) hpos₁,
          monomialTraceRaw_comp_pos R Path.nil (α.cons e) hpos₂]
        have hcl : mkPosClPathClass a (e.toPath.comp α) hpos₁ =
            mkPosClPathClass b (α.cons e) hpos₂ := by
          refine (mkPosClPathClass_eq_iff hpos₁ hpos₂).mpr ⟨e.toPath, α, rfl, ?_⟩
          rw [Path.comp_toPath_eq_cons]
        rw [hcl]
      · have hR_zero : cohnMonomial R ⟨u₂, ⟨b, α⟩, ⟨u₂, Path.nil⟩⟩ * cohnEdge R e = 0 := by
          rw [cohnMonomial_def, cohnGhostPath_nil, mul_assoc, ← cohnPath_toPath,
            cohnVertex_mul_cohnPath_of_ne R e.toPath (Ne.symm hau), mul_zero]
        rw [hR_zero, map_zero, cohnTraceMap_cohnMonomial,
          monomialTraceRaw_of_source_ne R (e.toPath.comp α) Path.nil hau, map_zero]
    · have hL_zero : cohnEdge R e * cohnMonomial R ⟨u₂, ⟨u₁, α⟩, ⟨u₂, Path.nil⟩⟩ = 0 := by
        rw [cohnMonomial_def, ← mul_assoc, ← cohnVertex_mul_cohnPath R α,
          ← mul_assoc (cohnEdge R e), cohnEdge_mul_cohnVertex_of_ne R e hbu, zero_mul, zero_mul]
      rw [hL_zero, map_zero]
      by_cases hau : u₂ = a
      · subst hau
        have hR_prod : cohnMonomial R ⟨u₂, ⟨u₁, α⟩, ⟨u₂, Path.nil⟩⟩ * cohnEdge R e =
            cohnMonomial R ⟨b, ⟨u₁, α.cons e⟩, ⟨b, Path.nil⟩⟩ := by
          rw [cohnMonomial_def, cohnGhostPath_nil, mul_assoc, cohnVertex_mul_cohnEdge,
            ← cohnPath_cons, cohnMonomial_def, cohnGhostPath_nil, cohnPath_mul_cohnVertex]
        rw [hR_prod, cohnTraceMap_cohnMonomial,
          monomialTraceRaw_of_source_ne R (α.cons e) Path.nil (Ne.symm hbu), map_zero]
      · have hR_zero : cohnMonomial R ⟨u₂, ⟨u₁, α⟩, ⟨u₂, Path.nil⟩⟩ * cohnEdge R e = 0 := by
          rw [cohnMonomial_def, cohnGhostPath_nil, mul_assoc, ← cohnPath_toPath,
            cohnVertex_mul_cohnPath_of_ne R e.toPath hau, mul_zero]
        rw [hR_zero, map_zero]
  · rw [hb_eq, TauCeti.pathFirstArrowEquiv_symm_inr]
    by_cases hau : u₂ = a
    · subst hau
      by_cases hstar : (⟨c, f⟩ : Star u₂) = ⟨b, e⟩
      · obtain ⟨rfl, hfe⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq hfe
        have hR_prod :
            cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ * cohnEdge R f =
              cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨c, β'⟩⟩ := by
          simp only [cohnMonomial_def, cohnGhostPath_comp, cohnGhostPath_toPath, mul_assoc,
            cohnGhostEdge_mul_cohnEdge_self, cohnGhostPath_mul_cohnVertex]
        rw [hR_prod]
        by_cases hcu : c = u₁
        · subst hcu
          have hL_prod :
              cohnEdge R f * cohnMonomial R ⟨w, ⟨c, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ =
                cohnMonomial R ⟨w, ⟨u₂, f.toPath.comp α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ := by
            simp only [cohnMonomial_def, ← mul_assoc, ← cohnPath_toPath, ← cohnPath_comp]
          rw [hL_prod, cohnTraceMap_cohnMonomial, cohnTraceMap_cohnMonomial,
            monomialTraceRaw_toPath_comp R f α β']
        · have hL_zero :
              cohnEdge R f * cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ = 0 := by
            rw [cohnMonomial_def, ← mul_assoc, ← cohnVertex_mul_cohnPath R α,
              ← mul_assoc (cohnEdge R f), cohnEdge_mul_cohnVertex_of_ne R f hcu, zero_mul, zero_mul]
          rw [hL_zero, map_zero, cohnTraceMap_cohnMonomial,
            monomialTraceRaw_of_source_ne R α β' (Ne.symm hcu), map_zero]
      · have hR_zero :
            cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ * cohnEdge R e = 0 := by
          rw [cohnMonomial_def, cohnGhostPath_comp, cohnGhostPath_toPath, mul_assoc,
            mul_assoc (cohnGhostPath R β'), cohnGhostEdge_mul_cohnEdge_of_ne R f e hstar,
            mul_zero, mul_zero]
        rw [hR_zero, map_zero]
        by_cases hbu : b = u₁
        · subst hbu
          have hL_prod :
              cohnEdge R e * cohnMonomial R ⟨w, ⟨b, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ =
                cohnMonomial R ⟨w, ⟨u₂, e.toPath.comp α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ := by
            simp only [cohnMonomial_def, ← mul_assoc, ← cohnPath_toPath, ← cohnPath_comp]
          have hinc₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix
              ⟨u₂, w, e.toPath.comp α⟩ ⟨u₂, w, f.toPath.comp β'⟩ := by
            intro hpref
            obtain ⟨h0, r, heq, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ)
              (e.toPath.comp α) (f.toPath.comp β') hpref
            cases h0; rw [Path.comp_assoc] at heq
            exact hstar (Path.star_mk_eq_of_toPath_comp_eq heq)
          have hinc₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix
              ⟨u₂, w, f.toPath.comp β'⟩ ⟨u₂, w, e.toPath.comp α⟩ := by
            intro hpref
            obtain ⟨h0, r, heq, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ)
              (f.toPath.comp β') (e.toPath.comp α) hpref
            cases h0; rw [Path.comp_assoc] at heq
            exact hstar (Path.star_mk_eq_of_toPath_comp_eq heq).symm
          rw [hL_prod, cohnTraceMap_cohnMonomial,
            monomialTraceRaw_of_incomparable R _ _ hinc₁ hinc₂, map_zero]
        · have hL_zero :
              cohnEdge R e * cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ = 0 := by
            rw [cohnMonomial_def, ← mul_assoc, ← cohnVertex_mul_cohnPath R α,
              ← mul_assoc (cohnEdge R e), cohnEdge_mul_cohnVertex_of_ne R e hbu, zero_mul, zero_mul]
          rw [hL_zero, map_zero]
    · have hR_zero :
          cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ * cohnEdge R e = 0 := by
        rw [cohnMonomial_def, cohnGhostPath_comp, cohnGhostPath_toPath, mul_assoc,
          mul_assoc (cohnGhostPath R β'), cohnGhostEdge_mul_cohnEdge_of_source_ne R f e hau,
          mul_zero, mul_zero]
      rw [hR_zero, map_zero]
      by_cases hbu : b = u₁
      · subst hbu
        have hL_prod :
            cohnEdge R e * cohnMonomial R ⟨w, ⟨b, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ =
              cohnMonomial R ⟨w, ⟨a, e.toPath.comp α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ := by
          simp only [cohnMonomial_def, ← mul_assoc, ← cohnPath_toPath, ← cohnPath_comp]
        rw [hL_prod, cohnTraceMap_cohnMonomial,
          monomialTraceRaw_of_source_ne R (e.toPath.comp α) (f.toPath.comp β') (Ne.symm hau),
          map_zero]
      · have hL_zero :
            cohnEdge R e * cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, f.toPath.comp β'⟩⟩ = 0 := by
          rw [cohnMonomial_def, ← mul_assoc, ← cohnVertex_mul_cohnPath R α,
            ← mul_assoc (cohnEdge R e), cohnEdge_mul_cohnVertex_of_ne R e hbu, zero_mul, zero_mul]
        rw [hL_zero, map_zero]

private theorem cohnTraceMap_cohnGhostEdge_mul_comm {a b : E} (e : a ⟶ b)
    (m : GhostMonomialIndex E) :
    cohnTraceMap R E (cohnGhostEdge R e * cohnMonomial R m) =
      cohnTraceMap R E (cohnMonomial R m * cohnGhostEdge R e) := by
  have heq : cohnTraceMap R E (star (cohnGhostEdge R e * cohnMonomial R m)) =
      cohnTraceMap R E (star (cohnMonomial R m * cohnGhostEdge R e)) := by
    rw [star_mul, star_mul, star_cohnGhostEdge, ← cohnMonomial_swap,
      cohnTraceMap_cohnEdge_mul_comm R e m.swap]
  rw [cohnTraceMap_star, cohnTraceMap_star] at heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  obtain ⟨h21, h22⟩ := Prod.mk.inj h2
  exact Prod.ext h1 (Prod.ext h22 h21)

/-- Cyclic invariance of `cohnTraceMap R E`: `cohnTraceMap R E (a * b) = cohnTraceMap R E (b * a)`
for all `a, b : CohnPathAlgebra R E`. -/
theorem cohnTraceMap_mul_comm (a b : CohnPathAlgebra R E) :
    cohnTraceMap R E (a * b) = cohnTraceMap R E (b * a) := by
  have hlift : ∀ {g : CohnPathAlgebra R E},
      (∀ m : GhostMonomialIndex E,
        cohnTraceMap R E (g * cohnMonomial R m) = cohnTraceMap R E (cohnMonomial R m * g)) →
      ∀ x : CohnPathAlgebra R E, cohnTraceMap R E (g * x) = cohnTraceMap R E (x * g) := by
    intro g hg x
    have hx : x ∈ Submodule.span R (Set.range (cohnMonomial R (E := E))) := by
      rw [span_cohnMonomial_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩; exact hg m
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂; rw [mul_add, add_mul, map_add, map_add, hx₁, hx₂]
    · intro r x₁ _ hx₁; rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx₁]
  suffices ∀ m : GhostMonomialIndex E,
      cohnTraceMap R E (a * cohnMonomial R m) = cohnTraceMap R E (cohnMonomial R m * a) from
    hlift this b
  obtain ⟨d, rfl⟩ := CohnPathAlgebra.mk_surjective R E a
  obtain ⟨f, rfl⟩ : ∃ f, MulOpposite.op f = d := ⟨MulOpposite.unop d, rfl⟩
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => intro m; simp
  | add f₁ f₂ hf₁ hf₂ =>
    intro m
    rw [MulOpposite.op_add, map_add, add_mul, mul_add, map_add, map_add, hf₁ m, hf₂ m]
  | single y c =>
    intro m
    rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, MulOpposite.op_smul, map_smul,
      smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    congr 1
    obtain ⟨u, w, p⟩ := y
    induction p generalizing m with
    | nil =>
      rw [← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]
      let u' : E := u
      have hu : CohnPathAlgebra.mk R E (MulOpposite.op (TauCeti.PathAlgebra.vertexIdempotent R u)) =
          cohnVertex R u' := by
        change _ = CohnPathAlgebra.mk R E (DoubledPathAlgebra.vertex R u')
        rw [DoubledPathAlgebra.vertex_def, TauCeti.doubledVertexIdempotent_def]; rfl
      rw [hu]; exact cohnTraceMap_cohnVertex_mul_comm R u' m
    | @cons b' c' p' arr ih =>
      rw [← TauCeti.PathAlgebra.ofArrow_mul_ofPath, MulOpposite.op_mul,
        map_mul (CohnPathAlgebra.mk R E)]
      have hmul_comm : ∀ {g₁ g₂ : CohnPathAlgebra R E},
          (∀ k, cohnTraceMap R E (g₁ * cohnMonomial R k) =
            cohnTraceMap R E (cohnMonomial R k * g₁)) →
          (∀ k, cohnTraceMap R E (g₂ * cohnMonomial R k) =
            cohnTraceMap R E (cohnMonomial R k * g₂)) →
          cohnTraceMap R E ((g₁ * g₂) * cohnMonomial R m) =
            cohnTraceMap R E (cohnMonomial R m * (g₁ * g₂)) := by
        intro g₁ g₂ hg₁ hg₂
        rw [mul_assoc, hlift hg₁ (g₂ * cohnMonomial R m), mul_assoc,
          hlift hg₂ (cohnMonomial R m * g₁), ← mul_assoc]
      rcases arr with e | e
      · let x₀ : E := b'; let y₀ : E := c'; let e' : x₀ ⟶ y₀ := e
        have he' :
            CohnPathAlgebra.mk R E
                (MulOpposite.op (TauCeti.PathAlgebra.ofArrow (Sum.inl e : b' ⟶ c'))) =
              cohnEdge R e' := by
          change _ = CohnPathAlgebra.mk R E (DoubledPathAlgebra.edge R e')
          rw [DoubledPathAlgebra.edge_def, TauCeti.doubledRealArrow_def]; rfl
        rw [he']; exact hmul_comm ih (cohnTraceMap_cohnEdge_mul_comm R e')
      · let x₀ : E := c'; let y₀ : E := b'; let e' : x₀ ⟶ y₀ := e
        have hg' :
            CohnPathAlgebra.mk R E
                (MulOpposite.op (TauCeti.PathAlgebra.ofArrow (Sum.inr e : b' ⟶ c'))) =
              cohnGhostEdge R e' := by
          change _ = CohnPathAlgebra.mk R E (DoubledPathAlgebra.ghostEdge R e')
          rw [DoubledPathAlgebra.ghostEdge_def, TauCeti.doubledGhostArrow_def]; rfl
        rw [hg']; exact hmul_comm ih (cohnTraceMap_cohnGhostEdge_mul_comm R e')

/-- Cyclic invariance of `leavittTraceMap R E` on `LeavittPathAlgebra R E`. -/
theorem leavittTraceMap_mul_comm (x y : LeavittPathAlgebra R E) :
    leavittTraceMap R E (x * y) = leavittTraceMap R E (y * x) := by
  obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective R E x
  obtain ⟨b, rfl⟩ := cohnToLeavitt_surjective R E y
  rw [← map_mul, ← map_mul, leavittTraceMap_cohnToLeavitt, leavittTraceMap_cohnToLeavitt]
  exact cohnTraceMap_mul_comm R a b

/-- Every commutator in `LeavittPathAlgebra R E` lies in the kernel of `leavittTraceMap R E`. -/
theorem commutatorSubmodule_le_ker_leavittTraceMap :
    TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) ≤
      LinearMap.ker (leavittTraceMap R E) :=
  (TauCeti.commutatorSubmodule_le_ker_iff (leavittTraceMap R E)).mpr (leavittTraceMap_mul_comm R)

/-! ### 5. Basic commutator congruences and kernel equality -/

/-- For any path `p : Path u w`, `p p^* - w = [p, p^*]` belongs to the commutator submodule of
`LeavittPathAlgebra R E`. -/
theorem leavittPath_mul_leavittGhostPath_sub_leavittVertex_mem_commutator
    {u w : E} (p : Path u w) :
    leavittPath R p * leavittGhostPath R p - leavittVertex R w ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  have hself : leavittGhostPath R p * leavittPath R p = leavittVertex R w := by
    rw [← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnPath, ← map_mul,
      cohnGhostPath_mul_cohnPath_self, cohnToLeavitt_cohnVertex]
  rw [← hself]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R _ _ _

/-- Linear combination of vertex idempotents associated with a finitely supported vector in
`E →₀ R`. -/
noncomputable def vertexLinComb (E : Type u) [Quiver.{v} E] :
    (E →₀ R) →ₗ[R] LeavittPathAlgebra R E :=
  Finsupp.lsum R fun v : E ↦
    LinearMap.toSpanSingleton R (LeavittPathAlgebra R E) (leavittVertex R v)

@[simp] theorem vertexLinComb_epsilonVecR (v : E) :
    vertexLinComb R E (epsilonVecR R v) = leavittVertex R v := by
  rw [vertexLinComb, epsilonVecR_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    one_smul]

/-- For every `b ∈ bSpanSubmodule R E`, the corresponding linear combination of vertex idempotents
lies in `TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`. -/
theorem vertexLinComb_mem_commutator_of_mem_bSpanSubmodule {b : E →₀ R}
    (hb : b ∈ bSpanSubmodule R E) :
    vertexLinComb R E b ∈ TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨v, rfl⟩
    by_cases hv : IsRegularVertex v
    · let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
      rw [bVecR_of_isRegularVertex R v hv, map_sub, map_sum, vertexLinComb_epsilonVecR]
      simp_rw [vertexLinComb_epsilonVecR]
      rw [leavittVertex_eq_sum_leavittEdge_mul_leavittGhostEdge R v hv, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [← leavittGhostEdge_mul_leavittEdge_self R s.2]
      exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R _ _ _
    · rw [bVecR_of_not_isRegularVertex R v hv, map_zero]; exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- If `q, t : TotalPathTo w` are prefix-incomparable, then `q t^* = [q, t^*]` belongs to
`TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`. -/
theorem leavittPath_mul_leavittGhostPath_mem_commutator_of_incomparable {w : E}
    (q t : TotalPathTo w)
    (h₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨q.1, w, q.2⟩ ⟨t.1, w, t.2⟩)
    (h₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨t.1, w, t.2⟩ ⟨q.1, w, q.2⟩) :
    leavittPath R q.2 * leavittGhostPath R t.2 ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  have hzero : leavittGhostPath R t.2 * leavittPath R q.2 = 0 := by
    rw [← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnPath, ← map_mul,
      cohnGhostPath_mul_cohnPath_incomparable R t.2 q.2 h₂ h₁, map_zero]
  have hcomm :=
    TauCeti.mul_sub_mul_mem_commutatorSubmodule R (LeavittPathAlgebra R E)
      (leavittPath R q.2) (leavittGhostPath R t.2)
  rwa [hzero, sub_zero] at hcomm

/-- Conjugating a closed path `y : Path w w` by `x : Path u w` (`(x y) x^*`) is congruent to `y`
modulo `TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`. -/
theorem leavittPath_conj_sub_mem_commutator {u w : E} (x : Path u w) (y : Path w w) :
    leavittPath R (x.comp y) * leavittGhostPath R x - leavittPath R y ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  have hcancel : leavittGhostPath R x * leavittPath R (x.comp y) = leavittPath R y := by
    have hself : leavittGhostPath R x * leavittPath R x = leavittVertex R w := by
      rw [← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnPath, ← map_mul,
        cohnGhostPath_mul_cohnPath_self, cohnToLeavitt_cohnVertex]
    have hvy : leavittVertex R w * leavittPath R y = leavittPath R y := by
      rw [← cohnToLeavitt_cohnVertex, ← cohnToLeavitt_cohnPath, ← map_mul, cohnVertex_mul_cohnPath]
    rw [leavittPath_comp, ← mul_assoc, hself, hvy]
  rw [← hcancel]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R _ _ _

/-- Cyclically equivalent closed paths define congruent elements in `LeavittPathAlgebra R E`
modulo `TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`. -/
theorem leavittPath_sub_mem_commutator_of_clPathEquiv {v₁ v₂ : E} {y₁ : Path v₁ v₁}
    {y₂ : Path v₂ v₂} (h : ClPathEquiv ⟨v₁, y₁⟩ ⟨v₂, y₂⟩) :
    leavittPath R y₁ - leavittPath R y₂ ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  obtain ⟨x, y, hy₁, hy₂⟩ := h
  dsimp only at x y hy₁ hy₂
  rw [hy₁, hy₂, leavittPath_comp, leavittPath_comp]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R _ _ _

/-- Conjugating a ghost closed path `z^*` (`z : Path w w`) by `x : Path u w` (`x z^* x^*`) is
congruent to `z^*` modulo `TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`. -/
theorem leavittGhostPath_conj_sub_mem_commutator {u w : E} (x : Path u w) (z : Path w w) :
    leavittPath R x * leavittGhostPath R (x.comp z) - leavittGhostPath R z ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  have hcancel : leavittGhostPath R (x.comp z) * leavittPath R x = leavittGhostPath R z := by
    have hself : leavittGhostPath R x * leavittPath R x = leavittVertex R w := by
      rw [← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnPath, ← map_mul,
        cohnGhostPath_mul_cohnPath_self, cohnToLeavitt_cohnVertex]
    have hzv : leavittGhostPath R z * leavittVertex R w = leavittGhostPath R z := by
      rw [← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnVertex, ← map_mul,
        cohnGhostPath_mul_cohnVertex]
    rw [leavittGhostPath_comp, mul_assoc, hself, hzv]
  rw [← hcancel]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R _ _ _

/-- Cyclically equivalent closed paths have congruent ghost evaluations in `LeavittPathAlgebra R E`
modulo `TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)`. -/
theorem leavittGhostPath_sub_mem_commutator_of_clPathEquiv {v₁ v₂ : E} {z₁ : Path v₁ v₁}
    {z₂ : Path v₂ v₂} (h : ClPathEquiv ⟨v₁, z₁⟩ ⟨v₂, z₂⟩) :
    leavittGhostPath R z₁ - leavittGhostPath R z₂ ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  obtain ⟨x, y, hz₁, hz₂⟩ := h
  dsimp only at x y hz₁ hz₂
  rw [hz₁, hz₂, leavittGhostPath_comp, leavittGhostPath_comp]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R _ _ _

private noncomputable def rawTraceSection (E : Type u) [Quiver.{v} E] :
    RawTraceCodomain R E →ₗ[R] LeavittPathAlgebra R E where
  toFun z :=
    vertexLinComb R E z.1 +
      Finsupp.lsum R
        (fun c : PosClPathClass E ↦
          LinearMap.toSpanSingleton R (LeavittPathAlgebra R E) (leavittPath R c.out.1.2))
        z.2.1 +
      Finsupp.lsum R
        (fun c : PosClPathClass E ↦
          LinearMap.toSpanSingleton R (LeavittPathAlgebra R E) (leavittGhostPath R c.out.1.2))
        z.2.2
  map_add' z₁ z₂ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]

private theorem cohnToLeavitt_sub_rawTraceSection_mem_commutator (a : CohnPathAlgebra R E) :
    cohnToLeavitt R E a - rawTraceSection R E (cohnTraceRaw R E a) ∈
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  have ha : a ∈ Submodule.span R (Set.range (cohnMonomial R (E := E))) := by
    rw [span_cohnMonomial_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨w, α, β⟩, rfl⟩
    rw [cohnTraceRaw_cohnMonomial]
    rcases totalPathTo_trichotomy α β with rfl | ⟨h, y, hy, hα⟩ | ⟨h, z, hz, hβ⟩ | ⟨h₁, h₂⟩
    · rcases α with ⟨u, p⟩
      rw [monomialTraceRaw_diag, cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath,
        cohnToLeavitt_cohnGhostPath]
      simpa only [rawTraceSection, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero,
        vertexLinComb_epsilonVecR] using
        leavittPath_mul_leavittGhostPath_sub_leavittVertex_mem_commutator R p
    · rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
      dsimp only at h hα; subst h; subst hα
      let cls := mkPosClPathClass w y hy
      rw [monomialTraceRaw_comp_pos R β y hy, cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath,
        cohnToLeavitt_cohnGhostPath]
      have hout : ClPathEquiv ⟨w, y⟩ cls.out.1 :=
        Quotient.exact (Quotient.out_eq cls).symm
      have hsum := Submodule.add_mem _ (leavittPath_conj_sub_mem_commutator R β y)
        (leavittPath_sub_mem_commutator_of_clPathEquiv R hout)
      simpa only [rawTraceSection, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, add_zero,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, sub_add_sub_cancel]
        using hsum
    · rcases α with ⟨u₁, α⟩; rcases β with ⟨u₂, β⟩
      dsimp only at h hβ; subst h; subst hβ
      let cls := mkPosClPathClass w z hz
      rw [monomialTraceRaw_comp_neg R α z hz, cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath,
        cohnToLeavitt_cohnGhostPath]
      have hout : ClPathEquiv ⟨w, z⟩ cls.out.1 :=
        Quotient.exact (Quotient.out_eq cls).symm
      have hsum := Submodule.add_mem _ (leavittGhostPath_conj_sub_mem_commutator R α z)
        (leavittGhostPath_sub_mem_commutator_of_clPathEquiv R hout)
      simpa only [rawTraceSection, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, add_zero,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, sub_add_sub_cancel]
        using hsum
    · rw [monomialTraceRaw_of_incomparable R α β h₁ h₂, map_zero, sub_zero, cohnMonomial_def,
        map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]
      exact leavittPath_mul_leavittGhostPath_mem_commutator_of_incomparable R α β h₁ h₂
  · simp
  · intro x y _ _ hx hy
    have h := Submodule.add_mem _ hx hy
    have heq : (cohnToLeavitt R E x - rawTraceSection R E (cohnTraceRaw R E x)) +
        (cohnToLeavitt R E y - rawTraceSection R E (cohnTraceRaw R E y)) =
        cohnToLeavitt R E (x + y) - rawTraceSection R E (cohnTraceRaw R E (x + y)) := by
      rw [map_add, map_add, map_add]; abel
    rwa [heq] at h
  · intro r x _ hx
    have h := Submodule.smul_mem _ r hx
    rwa [smul_sub, ← map_smul, ← map_smul, ← map_smul] at h

/-- The kernel of `leavittTraceMap R E` is equal to the commutator submodule
`TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)` over any commutative ring `R` and
directed graph `E`. -/
theorem ker_leavittTraceMap_eq_commutatorSubmodule (E : Type u) [Quiver.{v} E] :
    LinearMap.ker (leavittTraceMap R E) =
      TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective R E z
    rw [LinearMap.mem_ker, leavittTraceMap_cohnToLeavitt, cohnTraceMap, LinearMap.comp_apply,
      rawToTraceCodomain_apply] at hz
    have h1 : (cohnTraceRaw R E a).1 ∈ bSpanSubmodule R E :=
      Submodule.Quotient.mk_eq_zero _ |>.mp (congrArg Prod.fst hz)
    have h2 : (cohnTraceRaw R E a).2.1 = 0 := congrArg (fun p ↦ p.2.1) hz
    have h3 : (cohnTraceRaw R E a).2.2 = 0 := congrArg (fun p ↦ p.2.2) hz
    have hsec : rawTraceSection R E (cohnTraceRaw R E a) ∈
        TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) := by
      simp only [rawTraceSection, LinearMap.coe_mk, AddHom.coe_mk, h2, h3, map_zero, add_zero]
      exact vertexLinComb_mem_commutator_of_mem_bSpanSubmodule R h1
    simpa only [sub_add_cancel] using
      Submodule.add_mem _ (cohnToLeavitt_sub_rawTraceSection_mem_commutator R a) hsec
  · exact commutatorSubmodule_le_ker_leavittTraceMap R

/-! ### 6. Mesyan's characterization of `[L, L]` -/

theorem not_isPrefix_of_forall_ne_comp {w : E} {q t : TotalPathTo w}
    (h : ∀ u : Path w w,
      (⟨q.1, w, q.2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨t.1, w, t.2.comp u⟩) :
    ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨t.1, w, t.2⟩ ⟨q.1, w, q.2⟩ := by
  intro hpref
  obtain ⟨hsrc, u, hu, -⟩ := cohnGhostPath_mul_cohnPath_prefix (R := ℤ) t.2 q.2 hpref
  rcases q with ⟨uq, q⟩; rcases t with ⟨ut, t⟩
  dsimp only at hsrc hu h; subst hsrc; exact h u (by rw [hu])

theorem leavittTraceMap_conj_pos :
    ∀ (y : PosClPath E) (x : TotalPathTo y.1.1),
      leavittTraceMap R E (leavittPath R x.2 * leavittPath R y.1.2 * leavittGhostPath R x.2) =
        (0, Finsupp.single (Quotient.mk (posClPathSetoid E) y) (1 : R), 0)
  | ⟨⟨vy, py⟩, hpy⟩, ⟨ux, px⟩ => by
    rw [← leavittPath_comp, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
      ← cohnMonomial_def R vy ⟨ux, px.comp py⟩ ⟨ux, px⟩, leavittTraceMap_cohnToLeavitt,
      cohnTraceMap_cohnMonomial, monomialTraceRaw_comp_pos R px py hpy, rawToTraceCodomain_apply]
    ext <;> simp [mkPosClPathClass]

theorem leavittTraceMap_conj_neg :
    ∀ (w : PosClPath E) (z : TotalPathTo w.1.1),
      leavittTraceMap R E
          (leavittPath R z.2 * leavittGhostPath R w.1.2 * leavittGhostPath R z.2) =
        (0, 0, Finsupp.single (Quotient.mk (posClPathSetoid E) w) (1 : R))
  | ⟨⟨vw, pw⟩, hpw⟩, ⟨uz, pz⟩ => by
    rw [mul_assoc, ← leavittGhostPath_comp, ← cohnToLeavitt_cohnPath,
      ← cohnToLeavitt_cohnGhostPath, ← map_mul,
      ← cohnMonomial_def R vw ⟨uz, pz⟩ ⟨uz, pz.comp pw⟩, leavittTraceMap_cohnToLeavitt,
      cohnTraceMap_cohnMonomial, monomialTraceRaw_comp_neg R pz pw hpw, rawToTraceCodomain_apply]
    ext <;> simp [mkPosClPathClass]

theorem fin_block_sum_single_eq_zero_iff {m : ℕ} {mLen : Fin m → ℕ}
    (coeff : ∀ i : Fin m, Fin (mLen i) → R)
    (cls : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
    (hgrp : ∀ (i : Fin m) (j : Fin (mLen i)) (i' : Fin m) (j' : Fin (mLen i')),
      ClPathEquiv (cls i j).1 (cls i' j').1 ↔ i = i') :
    (∑ i : Fin m, ∑ j : Fin (mLen i),
      coeff i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (cls i j)) (1 : R)) = 0 ↔
      ∀ i : Fin m, ∑ j : Fin (mLen i), coeff i j = 0 := by
  constructor
  · intro hsum i₀
    by_cases h0 : mLen i₀ = 0
    · have hempty : IsEmpty (Fin (mLen i₀)) := h0 ▸ inferInstance
      exact Finset.sum_eq_zero fun j _ ↦ hempty.elim j
    · let j₀ : Fin (mLen i₀) := ⟨0, Nat.pos_of_ne_zero h0⟩
      let q₀ : PosClPathClass E := Quotient.mk (posClPathSetoid E) (cls i₀ j₀)
      have heval : (∑ i : Fin m, ∑ j : Fin (mLen i),
          coeff i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (cls i j)) (1 : R)) q₀ = 0 :=
        by rw [hsum, Finsupp.coe_zero, Pi.zero_apply]
      rw [finset_sum_finsupp_eval] at heval
      have houter : ∀ i : Fin m,
          (∑ j : Fin (mLen i),
            coeff i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (cls i j)) (1 : R)) q₀ =
            if i = i₀ then ∑ j : Fin (mLen i), coeff i j else 0 := by
        intro i
        rw [finset_sum_finsupp_eval]
        by_cases hi : i = i₀
        · subst hi
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hq : Quotient.mk (posClPathSetoid E) (cls i j) = q₀ :=
            Quotient.sound ((hgrp i j i j₀).mpr rfl)
          rw [Finsupp.smul_apply, smul_eq_mul, hq, Finsupp.single_eq_same, mul_one]
        · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hi)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hq : Quotient.mk (posClPathSetoid E) (cls i j) ≠ q₀ := fun heq ↦
            hi ((hgrp i j i₀ j₀).mp (Quotient.exact heq))
          rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hq.symm, mul_zero]
      have hcongr : ∑ i : Fin m,
          (if i = i₀ then ∑ j : Fin (mLen i), coeff i j else 0) =
          ∑ j : Fin (mLen i₀), coeff i₀ j := by
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        · intro i _ hi; exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq hi)
        · intro hn; exact absurd (Finset.mem_univ i₀) hn
      rw [Finset.sum_congr rfl (fun i _ ↦ houter i), hcongr] at heval
      exact heval
  · intro hzero
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h0 : mLen i = 0
    · have hempty : IsEmpty (Fin (mLen i)) := h0 ▸ inferInstance
      exact Finset.sum_eq_zero fun j _ ↦ hempty.elim j
    · let j₀ : Fin (mLen i) := ⟨0, Nat.pos_of_ne_zero h0⟩
      let q₀ : PosClPathClass E := Quotient.mk (posClPathSetoid E) (cls i j₀)
      have hsame : ∀ j : Fin (mLen i),
          Quotient.mk (posClPathSetoid E) (cls i j) = q₀ :=
        fun j ↦ Quotient.sound ((hgrp i j i j₀).mpr rfl)
      simp_rw [hsame, ← Finset.sum_smul, hzero i, zero_smul]

/-- **Mesyan's commutator subspace theorem** over any commutative ring `R`:
for an element `x : LeavittPathAlgebra R E` written as a sum of diagonal terms `p_i p_i^*`,
prefix-incomparable pairs `q_i t_i^*`, conjugated positive closed paths `x_{ij} y_{ij} x_{ij}^*`
grouped by cyclic equivalence, and conjugated ghost closed paths `z_{ij} w_{ij}^* z_{ij}^*`
grouped by cyclic equivalence, `x ∈ TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E)` holds
if and only if:
1. `∑ i, a_i ε_{r(p_i)} ∈ bSpanSubmodule R E`,
2. `∑ j, c_{ij} = 0` for every `i`, and
3. `∑ j, d_{ij} = 0` for every `i`. -/
theorem mem_commutator_leavitt_iff
    {k l m n : ℕ} {mLen : Fin m → ℕ} {nLen : Fin n → ℕ}
    (a : Fin k → R) (b : Fin l → R)
    (c : ∀ i : Fin m, Fin (mLen i) → R) (d : ∀ i : Fin n, Fin (nLen i) → R)
    (p : Fin k → TauCeti.Quiver.TotalPath E)
    (wt : Fin l → E) (q t : ∀ i : Fin l, TotalPathTo (wt i))
    (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
    (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1)
    (wP : ∀ i : Fin n, Fin (nLen i) → PosClPath E)
    (zP : ∀ (i : Fin n) (j : Fin (nLen i)), TotalPathTo (wP i j).1.1)
    (hinc : ∀ (i : Fin l) (u : Path (wt i) (wt i)),
      (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
      (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨(q i).1, wt i, (q i).2.comp u⟩)
    (hy : ∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i')
    (hw : ∀ i j i' j', ClPathEquiv (wP i j).1 (wP i' j').1 ↔ i = i')
    {x : LeavittPathAlgebra R E}
    (hx : x =
      (∑ i : Fin k, a i • (leavittPath R (p i).2.2 * leavittGhostPath R (p i).2.2)) +
      (∑ i : Fin l, b i • (leavittPath R (q i).2 * leavittGhostPath R (t i).2)) +
      (∑ i : Fin m, ∑ j : Fin (mLen i),
        c i j • (leavittPath R (xP i j).2 * leavittPath R (yP i j).1.2 *
          leavittGhostPath R (xP i j).2)) +
      (∑ i : Fin n, ∑ j : Fin (nLen i),
        d i j • (leavittPath R (zP i j).2 * leavittGhostPath R (wP i j).1.2 *
          leavittGhostPath R (zP i j).2))) :
    x ∈ TauCeti.commutatorSubmodule R (LeavittPathAlgebra R E) ↔
      (∑ i : Fin k, a i • epsilonVecR R (p i).2.1 ∈ bSpanSubmodule R E) ∧
      (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) ∧
      (∀ i : Fin n, ∑ j : Fin (nLen i), d i j = 0) := by
  rw [← ker_leavittTraceMap_eq_commutatorSubmodule R E, LinearMap.mem_ker, hx,
    map_add, map_add, map_add]
  have hS1 : leavittTraceMap R E
      (∑ i : Fin k, a i • (leavittPath R (p i).2.2 * leavittGhostPath R (p i).2.2)) =
      (Submodule.Quotient.mk (∑ i : Fin k, a i • epsilonVecR R (p i).2.1), 0, 0) := by
    rw [map_sum]
    have hterm : ∀ i : Fin k,
        leavittTraceMap R E (a i • (leavittPath R (p i).2.2 * leavittGhostPath R (p i).2.2)) =
          ((bSpanSubmodule R E).mkQ (a i • epsilonVecR R (p i).2.1), 0, 0) := fun i ↦ by
      rcases p i with ⟨u, v, pi⟩
      rw [map_smul, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
        ← cohnMonomial_def R v ⟨u, pi⟩ ⟨u, pi⟩, leavittTraceMap_cohnToLeavitt,
        cohnTraceMap_cohnMonomial, monomialTraceRaw_diag, rawToTraceCodomain_apply]
      ext <;> simp
    simp_rw [hterm]
    ext
    · simp only [Prod.fst_sum]; rw [← map_sum, Submodule.mkQ_apply]
    · simp [Prod.snd_sum]
    · simp [Prod.snd_sum]
  have hS2 : leavittTraceMap R E
      (∑ i : Fin l, b i • (leavittPath R (q i).2 * leavittGhostPath R (t i).2)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
      ← cohnMonomial_def, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
      monomialTraceRaw_of_incomparable R (q i) (t i)
        (not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).2))
        (not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).1)),
      map_zero, smul_zero]
  have hS3 : leavittTraceMap R E
      (∑ i : Fin m, ∑ j : Fin (mLen i),
        c i j • (leavittPath R (xP i j).2 * leavittPath R (yP i j).1.2 *
          leavittGhostPath R (xP i j).2)) =
      (0, ∑ i : Fin m, ∑ j : Fin (mLen i),
        c i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (yP i j)) (1 : R), 0) := by
    simp_rw [map_sum, map_smul, leavittTraceMap_conj_pos]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hS4 : leavittTraceMap R E
      (∑ i : Fin n, ∑ j : Fin (nLen i),
        d i j • (leavittPath R (zP i j).2 * leavittGhostPath R (wP i j).1.2 *
          leavittGhostPath R (zP i j).2)) =
      (0, 0, ∑ i : Fin n, ∑ j : Fin (nLen i),
        d i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (wP i j)) (1 : R)) := by
    simp_rw [map_sum, map_smul, leavittTraceMap_conj_neg]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hS1, hS2, hS3, hS4, add_zero, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero,
    Submodule.Quotient.mk_eq_zero, fin_block_sum_single_eq_zero_iff R c yP hy,
    fin_block_sum_single_eq_zero_iff R d wP hw]

/-- Field-level formulation of Mesyan's commutator subspace characterization in terms of
`lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E))` ($[\mathcal{L}, \mathcal{L}]$).
-/
theorem mem_lieBracket_top_leavitt_iff (K : Type w) [Field K]
    {k l m n : ℕ} {mLen : Fin m → ℕ} {nLen : Fin n → ℕ}
    (a : Fin k → K) (b : Fin l → K)
    (c : ∀ i : Fin m, Fin (mLen i) → K) (d : ∀ i : Fin n, Fin (nLen i) → K)
    (p : Fin k → TauCeti.Quiver.TotalPath E)
    (wt : Fin l → E) (q t : ∀ i : Fin l, TotalPathTo (wt i))
    (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
    (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1)
    (wP : ∀ i : Fin n, Fin (nLen i) → PosClPath E)
    (zP : ∀ (i : Fin n) (j : Fin (nLen i)), TotalPathTo (wP i j).1.1)
    (hinc : ∀ (i : Fin l) (u : Path (wt i) (wt i)),
      (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
      (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨(q i).1, wt i, (q i).2.comp u⟩)
    (hy : ∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i')
    (hw : ∀ i j i' j', ClPathEquiv (wP i j).1 (wP i' j').1 ↔ i = i')
    {x : LeavittPathAlgebra K E}
    (hx : x =
      (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
      (∑ i : Fin l, b i • (leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
      (∑ i : Fin m, ∑ j : Fin (mLen i),
        c i j • (leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
          leavittGhostPath K (xP i j).2)) +
      (∑ i : Fin n, ∑ j : Fin (nLen i),
        d i j • (leavittPath K (zP i j).2 * leavittGhostPath K (wP i j).1.2 *
          leavittGhostPath K (zP i j).2))) :
    x ∈ lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
      (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) ∧
      (∀ i : Fin n, ∑ j : Fin (nLen i), d i j = 0) := by
  rw [lieBracketSubmodule_top_eq_commutatorSubmodule]
  exact mem_commutator_leavitt_iff K a b c d p wt q t yP xP wP zP hinc hy hw hx

end TraceDefs

end UniversalTrace

end Papers.arxiv_2503_19291
