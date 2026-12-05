module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.ZeroDimPoints
public import PaperLib.RingTheory.Ideal.Waldschmidt
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2510_17029.ElliptifiedBoroczky

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incidence Geometry, $S_3$-Orbits, and Conjecture for the Elliptified Böröczky Configuration

This module formalizes the line arrangement $\mathcal{L}$, exact incidence classification,
$S_3$-orbit decomposition, non-equivalence with planar Böröczky configurations, and open
conjecture for the Elliptified Böröczky configuration $\mathcal{B}_{E6} \subset \mathbb{P}^2_K$
from Section 5 of `arXiv:2510.17029`:

* The $36$ lines $L(i, j) = \ell(i, j, 3 - 2i, 3 - 2j)$ and their $18$ unique projective lines
  `e6UniqueLine` (`e6UniqueLine_pairwise_distinct`, `card_e6Lines_eq_18`), with the $9$ odd pairs
  yielding tangent lines (`e6Line_tangent_pairs_iff`).
* The coordinate-permutation action `s3ProjAction` of $S_3$ on $\mathbb{P}^2_K$, preserving $E[6]$
  (`s3ProjAction_mem_e6Range`), the $18$ unique lines (`s3ProjAction_uniqueLine`), and
  $\mathcal{B}_{E6}$ (`s3ProjAction_mem_e6TriplePoints`).
* Exact incidence and double counting of all pairwise intersections: $57$ distinct intersection
  points of multiplicity $\ge 2$ (`card_e6InterPoints`), comprising $48$ triple points
  $\mathcal{B}_{E6}$ (`card_e6TriplePoints`), $9$ double points (`card_e6DoublePoints`), and zero
  points of multiplicity $\ge 4$ (`e6_no_quadruple_points`).
* Disjointness of $\mathcal{B}_{E6}$ from $V(x^3 + y^3 + z^3)$
  (`e6TriplePoints_disjoint_fermatCubic`), exact decomposition into the $13$ $S_3$-orbits of sizes
  $1, 2, 7 \times 3, 4 \times 6$ (`e6TriplePoints_eq_biUnion_orbits`,
  `e6Orbit_pairwiseDisjoint`, `card_e6Orbit`), non-equivalence with any planar Böröczky
  configuration (`no_planar_boroczky_48`, `no_planar_boroczky_48_int`), and the open conjecture
  `ElliptifiedBoroczkyConjecture`.

All results are proved under standard Lean axioms.

## Main declarations

* `e6LineRaw`, `e6UniqueLineRaw`, `e6UniqueLine`, `e6LineProj`, `e6UniqueLineProj`,
  `e6UniqueLine_pairwise_distinct`, `card_e6Lines_eq_18`, `e6Line_tangent_pairs_iff`.
* `s3VecAction`, `s3ProjAction`, `cycPerm`, `swap02Perm`, `s3ProjAction_mem_e6Range`,
  `s3ProjAction_uniqueLine`.
* `e6LineMultiplicity`, `e6OrbitRepRaw`, `e6TripleRaw`, `e6DoubleRaw`, `e6InterRaw`,
  `e6InterProj`, `e6TripleProj`, `e6OrbitRep`, `e6InterPoints`, `e6TriplePoints`,
  `e6DoublePoints`, `e6InterPoints_eq_range`, `e6TriplePoints_eq_range`, `card_e6InterPoints`,
  `card_e6TriplePoints`, `card_e6DoublePoints`, `e6_no_quadruple_points`,
  `e6TriplePoints_disjoint_fermatCubic`.
* `s3ProjAction_mem_e6TriplePoints`, `e6Orbit`, `e6TriplePoints_eq_biUnion_orbits`,
  `e6Orbit_pairwiseDisjoint`, `e6OrbitExpectedSize`, `card_e6Orbit`.
* `no_planar_boroczky_48`, `no_planar_boroczky_48_int`, `ElliptifiedBoroczkyConjecture`.

## Source correspondence

Corresponds to Section 5 (`\label{sec: elliptified Boroczky}`, `\label{tab:my_label}`,
`main.tex:727–769`) and Appendix A (`main.tex:797–837`) of
`main.tex` (`arXiv:2510.17029`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. The 36 lines $\mathcal{L}$, 18 unique lines, and the $S_3$ action -/

/-- Dual vector in `Fin 3 → E6Int` of the Böröczky line $L(i, j) = \ell(i, j, 3 - 2i, 3 - 2j)$:
tangent line at the $9$ odd pairs and secant line otherwise. -/
@[expose] def e6LineRaw (i j : ZMod 6) : Fin 3 → E6Int :=
  if (i, j) = (3 - 2 * i, 3 - 2 * j) then fun k ↦ (e6PointRaw i j k) ^ 2
  else e6Cross (e6PointRaw i j) (e6PointRaw (3 - 2 * i) (3 - 2 * j))

/-- The $18$ simplified coefficient vectors in `Fin 3 → E6Int` of the unique lines of $\mathcal{L}$:
the $9$ Fermat lines $x - t^k y$, $y - t^k z$, $z - t^k x$ and the $9$ tangent lines at the odd
points of $E[6]$. -/
@[expose] def e6UniqueLineRaw (k : Fin 18) : Fin 3 → E6Int :=
  match k.val with
  | 0 => ![1, -1, 0]          | 1 => ![1, -tInt, 0]        | 2 => ![1, -t2Int, 0]
  | 3 => ![0, 1, -1]          | 4 => ![0, 1, -tInt]        | 5 => ![0, 1, -t2Int]
  | 6 => ![-1, 0, 1]          | 7 => ![-tInt, 0, 1]        | 8 => ![-t2Int, 0, 1]
  | 9 => ![1, tInt, s2Int]    | 10 => ![1, s2Int, tInt]    | 11 => ![tInt, 1, s2Int]
  | 12 => ![tInt, s2Int, 1]   | 13 => ![s2Int, 1, tInt]    | 14 => ![s2Int, tInt, 1]
  | 15 => ![t2Int, t2Int, s2Int] | 16 => ![t2Int, s2Int, t2Int] | 17 => ![s2Int, t2Int, t2Int]
  | _ => ![1, -1, 0]

private lemma e6LineRaw_mod31Nat_ne_zero :
    ∀ p : ZMod 6 × ZMod 6,
      e6Mod31Nat (e6LineRaw p.1 p.2 0) ≠ 0 ∨
      e6Mod31Nat (e6LineRaw p.1 p.2 1) ≠ 0 ∨
      e6Mod31Nat (e6LineRaw p.1 p.2 2) ≠ 0 := by decide

/-- Every raw line vector `e6LineRaw i j` is nonzero modulo $31$. -/
lemma e6LineRaw_mod31_ne_zero (p : ZMod 6 × ZMod 6) :
    (fun k ↦ e6Mod31 (e6LineRaw p.1 p.2 k)) ≠ 0 :=
  mod31_vec_ne_zero_of_nat (e6LineRaw_mod31Nat_ne_zero p)

private lemma e6UniqueLineRaw_mod31Nat_ne_zero :
    ∀ k : Fin 18,
      e6Mod31Nat (e6UniqueLineRaw k 0) ≠ 0 ∨
      e6Mod31Nat (e6UniqueLineRaw k 1) ≠ 0 ∨
      e6Mod31Nat (e6UniqueLineRaw k 2) ≠ 0 := by decide

/-- Every unique line coefficient vector `e6UniqueLineRaw k` is nonzero modulo $31$. -/
lemma e6UniqueLineRaw_mod31_ne_zero (k : Fin 18) :
    (fun r ↦ e6Mod31 (e6UniqueLineRaw k r)) ≠ 0 :=
  mod31_vec_ne_zero_of_nat (e6UniqueLineRaw_mod31Nat_ne_zero k)

/-- The $k$-th unique linear form $L_k \in K[x, y, z]$ of $\mathcal{L}$. -/
noncomputable def e6UniqueLine {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 18) : MvPolynomial (Fin 3) K :=
  e6LinearForm hs ht (e6UniqueLineRaw k)

lemma e6UniqueLine_def {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 18) :
    e6UniqueLine hs ht k = e6LinearForm hs ht (e6UniqueLineRaw k) := by unfold e6UniqueLine; rfl

lemma isHomogeneous_e6UniqueLine {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 18) :
    (e6UniqueLine hs ht k).IsHomogeneous 1 := by
  rw [e6UniqueLine_def]; exact isHomogeneous_e6LinearForm hs ht _

/-- Dual projective point representing the line $L(i, j)$. -/
def e6LineProj {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i j : ZMod 6) :
    Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (liftVec hs ht (e6LineRaw i j))
    (liftVec_ne_zero_of_mod31 hs ht (e6LineRaw_mod31_ne_zero (i, j)))

lemma e6LineProj_eq_mk {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i j : ZMod 6) :
    e6LineProj hs ht i j =
      Projectivization.mk K (liftVec hs ht (e6LineRaw i j))
        (liftVec_ne_zero_of_mod31 hs ht (e6LineRaw_mod31_ne_zero (i, j))) := by
  unfold e6LineProj; rfl

/-- Dual projective point representing the $k$-th unique line of $\mathcal{L}$. -/
def e6UniqueLineProj {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 18) :
    Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (liftVec hs ht (e6UniqueLineRaw k))
    (liftVec_ne_zero_of_mod31 hs ht (e6UniqueLineRaw_mod31_ne_zero k))

lemma e6UniqueLineProj_eq_mk {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 18) :
    e6UniqueLineProj hs ht k =
      Projectivization.mk K (liftVec hs ht (e6UniqueLineRaw k))
        (liftVec_ne_zero_of_mod31 hs ht (e6UniqueLineRaw_mod31_ne_zero k)) := by
  unfold e6UniqueLineProj; rfl

private def p18List : List ℕ :=
  [5, 4, 3, 7, 8, 6, 15, 13, 9, 2, 14, 10, 16, 17, 11, 1, 12, 0]

private def q18List : List ℕ :=
  [17, 15, 9, 2, 1, 0, 5, 3, 4, 8, 11, 14, 16, 7, 10, 6, 12, 13]

/-- The $18$ unique lines of $\mathcal{L}$ are pairwise distinct in $\mathbb{P}^2_K$. -/
theorem e6UniqueLine_pairwise_distinct {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (e6UniqueLineProj hs ht) :=
  proj_injective_of_sorted_code31 hs ht e6UniqueLineRaw
    (finOfList (by decide : 0 < 18) p18List) (finOfList (by decide : 0 < 18) q18List)
    (by decide) e6UniqueLineRaw_mod31_ne_zero (by decide)

private def e6LineIndexList : List ℕ :=
  [15, 5, 12, 0, 14, 7, 6, 11, 4, 16, 2, 13, 17, 8, 9, 3, 10, 1,
   0, 14, 7, 15, 5, 12, 16, 2, 13, 6, 11, 4, 3, 10, 1, 17, 8, 9]

private def e6LineIndex (p : ZMod 6 × ZMod 6) : Fin 18 :=
  ⟨(e6LineIndexList.getD (p.1.val * 6 + p.2.val) 0) % 18, Nat.mod_lt _ (by decide)⟩

private lemma e6LineRaw_matches_unique :
    ∀ p : ZMod 6 × ZMod 6, e6Cross (e6LineRaw p.1 p.2)
      (e6UniqueLineRaw (e6LineIndex p)) = 0 := by decide

private lemma e6LineIndex_surj :
    ∀ k : Fin 18, ∃ p : ZMod 6 × ZMod 6, e6LineIndex p = k := by decide

/-- Up to constant multiples, the $36$ lines $\{L(i, j)\}$ form exactly $18$ unique projective
lines. -/
theorem card_e6Lines_eq_18 {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    (Set.range fun p : ZMod 6 × ZMod 6 ↦ e6LineProj hs ht p.1 p.2).ncard = 18 := by
  have heq : (Set.range fun p : ZMod 6 × ZMod 6 ↦ e6LineProj hs ht p.1 p.2) =
      Set.range (e6UniqueLineProj hs ht) := by
    ext L
    simp only [Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨e6LineIndex p, by
        rw [e6UniqueLineProj_eq_mk, e6LineProj_eq_mk]
        exact ((mk_liftVec_eq_iff_e6Cross hs ht _ _).mpr (e6LineRaw_matches_unique p)).symm⟩
    · rintro ⟨k, rfl⟩
      rcases e6LineIndex_surj k with ⟨p, rfl⟩
      exact ⟨p, by
        rw [e6LineProj_eq_mk, e6UniqueLineProj_eq_mk]
        exact (mk_liftVec_eq_iff_e6Cross hs ht _ _).mpr (e6LineRaw_matches_unique p)⟩
  rw [heq, Set.ncard_range_of_injective (e6UniqueLine_pairwise_distinct hs ht),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The $9$ pairs $(i, j)$ where $L(i, j)$ is a tangent line are precisely the $9$ odd pairs. -/
theorem e6Line_tangent_pairs_iff (i j : ZMod 6) :
    (i, j) = (3 - 2 * i, 3 - 2 * j) ↔
      (i = 1 ∨ i = 3 ∨ i = 5) ∧ (j = 1 ∨ j = 3 ∨ j = 5) := by revert i j; decide

/-! #### Coordinate-permutation action of $S_3$ on $\mathbb{P}^2_K$ -/

/-- Coordinate-permutation action $\sigma \cdot v = (v_{\sigma(0)}, v_{\sigma(1)}, v_{\sigma(2)})$
of $S_3$ on vectors. -/
@[expose] def s3VecAction {R : Type*} (π : Equiv.Perm (Fin 3)) (v : Fin 3 → R) : Fin 3 → R :=
  fun i ↦ v (π i)

lemma s3VecAction_ne_zero {R : Type*} [Zero R] (π : Equiv.Perm (Fin 3)) {v : Fin 3 → R}
    (hv : v ≠ 0) : s3VecAction π v ≠ 0 :=
  fun h0 ↦ hv (funext fun i ↦ by simpa [s3VecAction] using congr_fun h0 (π.symm i))

/-- Coordinate-permutation action of $S_3$ on $\mathbb{P}^2_K$:
$\sigma \cdot [p_0 : p_1 : p_2] = [p_{\sigma(0)} : p_{\sigma(1)} : p_{\sigma(2)}]$. -/
def s3ProjAction {K : Type*} [Field K] (π : Equiv.Perm (Fin 3))
    (P : Projectivization K (Fin 3 → K)) : Projectivization K (Fin 3 → K) :=
  Projectivization.lift
    (fun v ↦ Projectivization.mk K (s3VecAction π v.1) (s3VecAction_ne_zero π v.2))
    (fun v w a ha ↦ (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨(a : K), funext fun i ↦ by simpa [s3VecAction] using (congr_fun ha (π i)).symm⟩)
    P

lemma s3ProjAction_mk {K : Type*} [Field K] (π : Equiv.Perm (Fin 3))
    (v : Fin 3 → K) (hv : v ≠ 0) :
    s3ProjAction π (Projectivization.mk K v hv) =
      Projectivization.mk K (s3VecAction π v) (s3VecAction_ne_zero π hv) := by
  unfold s3ProjAction; rfl

lemma s3ProjAction_one {K : Type*} [Field K] (P : Projectivization K (Fin 3 → K)) :
    s3ProjAction 1 P = P := by
  induction P using Projectivization.ind with | h v hv => rw [s3ProjAction_mk]; congr 1

lemma s3ProjAction_mul {K : Type*} [Field K] (π₁ π₂ : Equiv.Perm (Fin 3))
    (P : Projectivization K (Fin 3 → K)) :
    s3ProjAction (π₁ * π₂) P = s3ProjAction π₂ (s3ProjAction π₁ P) := by
  induction P using Projectivization.ind with | h v hv =>
  rw [s3ProjAction_mk, s3ProjAction_mk, s3ProjAction_mk]; congr 1

private lemma liftVec_s3VecAction {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0)
    (π : Equiv.Perm (Fin 3)) (v : Fin 3 → E6Int) :
    s3VecAction π (liftVec hs ht v) = liftVec hs ht (s3VecAction π v) :=
  funext fun _ ↦ by simp only [s3VecAction, liftVec_apply]

private lemma s3ProjAction_mk_liftVec {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3))
    {u v : Fin 3 → E6Int} (hu : liftVec hs ht u ≠ 0) (hv : liftVec hs ht v ≠ 0)
    (hcr : e6Cross (s3VecAction π u) v = 0) :
    s3ProjAction π (Projectivization.mk K (liftVec hs ht u) hu) =
      Projectivization.mk K (liftVec hs ht v) hv := by
  rw [s3ProjAction_mk]
  have hsu : liftVec hs ht (s3VecAction π u) ≠ 0 := by
    rw [← liftVec_s3VecAction]; exact s3VecAction_ne_zero π hu
  have h1 : Projectivization.mk K (s3VecAction π (liftVec hs ht u)) (s3VecAction_ne_zero π hu) =
      Projectivization.mk K (liftVec hs ht (s3VecAction π u)) hsu := by
    congr 1; exact liftVec_s3VecAction hs ht π u
  exact h1.trans ((mk_liftVec_eq_iff_e6Cross hs ht hsu hv).mpr hcr)

/-- The $3$-cycle $(0\;1\;2) \in S_3$. -/
@[expose] def cycPerm : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2

/-- The transposition $(0\;2) \in S_3$. -/
@[expose] def swap02Perm : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 2

private lemma s3_cases (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨ π = cycPerm ∨ π = cycPerm * cycPerm ∨
      π = swap02Perm ∨ π = cycPerm * swap02Perm ∨ π = cycPerm * cycPerm * swap02Perm := by
  revert π; decide

private lemma s3_action_closed {K : Type*} [Field K] {S : Set (Projectivization K (Fin 3 → K))}
    (hcyc : ∀ P ∈ S, s3ProjAction cycPerm P ∈ S)
    (hswp : ∀ P ∈ S, s3ProjAction swap02Perm P ∈ S)
    (π : Equiv.Perm (Fin 3)) {P : Projectivization K (Fin 3 → K)} (hP : P ∈ S) :
    s3ProjAction π P ∈ S := by
  rcases s3_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · rwa [s3ProjAction_one]
  · exact hcyc P hP
  · rw [s3ProjAction_mul]; exact hcyc _ (hcyc P hP)
  · exact hswp P hP
  · rw [s3ProjAction_mul]; exact hswp _ (hcyc P hP)
  · rw [s3ProjAction_mul, s3ProjAction_mul]; exact hswp _ (hcyc _ (hcyc P hP))

private lemma e6PointRaw_cyc :
    ∀ p : ZMod 6 × ZMod 6, e6Cross (s3VecAction cycPerm (e6PointRaw p.1 p.2))
      (e6PointRaw (p.1 + 4) p.2) = 0 := by decide

private lemma e6PointRaw_swap02 :
    ∀ p : ZMod 6 × ZMod 6, e6Cross (s3VecAction swap02Perm (e6PointRaw p.1 p.2))
      (e6PointRaw (-p.1 + 2) (-p.2)) = 0 := by decide

/-- The $S_3$-action on $\mathbb{P}^2_K$ maps $E[6]$ onto itself. -/
theorem s3ProjAction_mem_e6Range {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3)) (i j : ZMod 6) :
    ∃ i' j' : ZMod 6, s3ProjAction π (e6Point hs ht i j) = e6Point hs ht i' j' := by
  have hmem := s3_action_closed (S := Set.range fun p : ZMod 6 × ZMod 6 ↦ e6Point hs ht p.1 p.2)
    (by
      rintro _ ⟨p, rfl⟩
      refine ⟨(p.1 + 4, p.2), ?_⟩
      dsimp only
      rw [e6Point_eq_mk, e6Point_eq_mk]
      exact (s3ProjAction_mk_liftVec hs ht cycPerm _ _ (e6PointRaw_cyc p)).symm)
    (by
      rintro _ ⟨p, rfl⟩
      refine ⟨(-p.1 + 2, -p.2), ?_⟩
      dsimp only
      rw [e6Point_eq_mk, e6Point_eq_mk]
      exact (s3ProjAction_mk_liftVec hs ht swap02Perm _ _ (e6PointRaw_swap02 p)).symm)
    π ⟨(i, j), rfl⟩
  rcases hmem with ⟨⟨i', j'⟩, h⟩; exact ⟨i', j', h.symm⟩

private def lineCyc : Fin 18 → Fin 18 :=
  finOfList (by decide : 0 < 18) [6, 7, 8, 0, 1, 2, 3, 4, 5, 12, 14, 10, 13, 9, 11, 16, 17, 15]

private def lineSwp : Fin 18 → Fin 18 :=
  finOfList (by decide : 0 < 18) [3, 5, 4, 0, 2, 1, 6, 8, 7, 14, 12, 13, 10, 11, 9, 17, 16, 15]

private lemma lineCyc_action :
    ∀ k : Fin 18, e6Cross (s3VecAction cycPerm (e6UniqueLineRaw k))
      (e6UniqueLineRaw (lineCyc k)) = 0 := by decide

private lemma lineSwp_action :
    ∀ k : Fin 18, e6Cross (s3VecAction swap02Perm (e6UniqueLineRaw k))
      (e6UniqueLineRaw (lineSwp k)) = 0 := by decide

/-- The $S_3$-action preserves the set of $18$ unique lines of $\mathcal{L}$. -/
theorem s3ProjAction_uniqueLine {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3)) (k : Fin 18) :
    ∃ k' : Fin 18, s3ProjAction π (e6UniqueLineProj hs ht k) = e6UniqueLineProj hs ht k' := by
  have hmem := s3_action_closed (S := Set.range (e6UniqueLineProj hs ht))
    (by
      rintro _ ⟨j, rfl⟩
      refine ⟨lineCyc j, ?_⟩
      rw [e6UniqueLineProj_eq_mk, e6UniqueLineProj_eq_mk]
      exact (s3ProjAction_mk_liftVec hs ht cycPerm _ _ (lineCyc_action j)).symm)
    (by
      rintro _ ⟨j, rfl⟩
      refine ⟨lineSwp j, ?_⟩
      rw [e6UniqueLineProj_eq_mk, e6UniqueLineProj_eq_mk]
      exact (s3ProjAction_mk_liftVec hs ht swap02Perm _ _ (lineSwp_action j)).symm)
    π ⟨k, rfl⟩
  rcases hmem with ⟨k', h⟩; exact ⟨k', h.symm⟩

/-! ### 2. Exact incidence, double counting (57 / 48 / 9 / 0), and the 13 $S_3$-orbits -/

/-- Number of lines among the $18$ unique lines of $\mathcal{L}$ passing through $P$. -/
noncomputable def e6LineMultiplicity {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (P : Projectivization K (Fin 3 → K)) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin 18 ↦ eval P.rep (e6UniqueLine hs ht k) = 0).card

lemma eval_e6UniqueLine_rep_eq_zero_iff {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {v : Fin 3 → K} (hv : v ≠ 0) (k : Fin 18) :
    eval (Projectivization.mk K v hv).rep (e6UniqueLine hs ht k) = 0 ↔
      eval v (e6UniqueLine hs ht k) = 0 := by
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk K v hv)) with ⟨a, ha⟩
  rw [← ha, Units.smul_def, (isHomogeneous_e6UniqueLine hs ht k).eval_smul]
  simp [Units.ne_zero]

lemma e6LineMultiplicity_mk_liftVec {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {v : Fin 3 → E6Int}
    (hv : liftVec hs ht v ≠ 0) :
    e6LineMultiplicity hs ht (Projectivization.mk K (liftVec hs ht v) hv) =
      (Finset.univ.filter fun k : Fin 18 ↦ e6Dot (e6UniqueLineRaw k) v = 0).card := by
  classical
  unfold e6LineMultiplicity; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eval_e6UniqueLine_rep_eq_zero_iff, e6UniqueLine_def, eval_e6LinearForm_liftVec]
  exact ⟨fun h ↦ e6Lift_injective hs ht (by simpa using h), fun h ↦ by simp [h]⟩

lemma e6LineMultiplicity_s3ProjAction {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3))
    (P : Projectivization K (Fin 3 → K)) :
    e6LineMultiplicity hs ht (s3ProjAction π P) = e6LineMultiplicity hs ht P := by
  classical
  induction P using Projectivization.ind with | h v hv =>
  choose f hf using s3ProjAction_uniqueLine hs ht π
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h1 : s3ProjAction π (e6UniqueLineProj hs ht a) =
        s3ProjAction π (e6UniqueLineProj hs ht b) := by rw [hf a, hf b, hab]
    have h2 := congr_arg (s3ProjAction π⁻¹) h1
    rw [← s3ProjAction_mul, ← s3ProjAction_mul, mul_inv_cancel, s3ProjAction_one,
      s3ProjAction_one] at h2
    exact e6UniqueLine_pairwise_distinct hs ht h2
  let σ : Equiv.Perm (Fin 18) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hiff (k : Fin 18) :
      eval (s3VecAction π v) (e6UniqueLine hs ht (σ k)) = 0 ↔
        eval v (e6UniqueLine hs ht k) = 0 := by
    have hmk : s3ProjAction π (e6UniqueLineProj hs ht k) = e6UniqueLineProj hs ht (σ k) := hf k
    rw [e6UniqueLineProj_eq_mk, e6UniqueLineProj_eq_mk, s3ProjAction_mk,
      Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨a, ha⟩
    have hdot := Equiv.sum_comp π (fun i ↦ e6Lift hs ht (e6UniqueLineRaw k i) * v i)
    simp only [Fin.sum_univ_three] at hdot
    have ha_i (i : Fin 3) : e6Lift hs ht (e6UniqueLineRaw k (π i)) =
        (a : K) * e6Lift hs ht (e6UniqueLineRaw (σ k) i) := by
      simpa [Units.smul_def, s3VecAction, liftVec_apply] using (congr_fun ha i).symm
    have hrel : eval v (e6UniqueLine hs ht k) =
        (a : K) * eval (s3VecAction π v) (e6UniqueLine hs ht (σ k)) := by
      simp only [e6UniqueLine_def, eval_e6LinearForm, s3VecAction]
      rw [← hdot, ha_i 0, ha_i 1, ha_i 2]; ring
    rw [hrel, mul_eq_zero, or_iff_right a.ne_zero]
  unfold e6LineMultiplicity
  symm
  refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun k' hk' ↦ ⟨σ.symm k', ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [s3ProjAction_mk, eval_e6UniqueLine_rep_eq_zero_iff, hiff]
    exact (eval_e6UniqueLine_rep_eq_zero_iff hs ht hv k).mp hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    rw [eval_e6UniqueLine_rep_eq_zero_iff, ← hiff (σ.symm k'), Equiv.apply_symm_apply]
    rwa [s3ProjAction_mk, eval_e6UniqueLine_rep_eq_zero_iff] at hk'

/-- The $13$ explicit $S_3$-orbit representatives of $\mathcal{B}_{E6}$. -/
@[expose] def e6OrbitRepRaw (r : Fin 13) : Fin 3 → E6Int :=
  match r.val with
  | 0 => ![1, 1, 1]
  | 1 => ![1, tInt, t2Int]
  | 2 => ![1, 0, 0]
  | 3 => ![1, 1, tInt]
  | 4 => ![1, tInt, tInt]
  | 5 => ![1, 1, -s2Int - tInt]
  | 6 => ![1, 1, -(s2Int * tInt) - 1]
  | 7 => ![1, 1, -(s2Int * t2Int) - t2Int]
  | 8 => ![1, s2Int * tInt, s2Int * tInt]
  | 9 => ![1, tInt, -s2Int + tInt + 1]
  | 10 => ![1, tInt, -(s2Int * tInt) - tInt]
  | 11 => ![1, tInt, s2Int * tInt + s2Int - 1]
  | 12 => ![2, 2 * tInt, -(sInt * tInt)]
  | _ => ![1, 1, 1]

/-- Indexing of the $6$ elements of $S_3$ used to order the $48$ triple points by orbits. -/
@[expose] def permOfIdx (idx : Fin 6) : Equiv.Perm (Fin 3) :=
  match idx.val with
  | 0 => 1 | 1 => cycPerm | 2 => cycPerm * cycPerm
  | 3 => swap02Perm | 4 => cycPerm * swap02Perm | 5 => cycPerm * cycPerm * swap02Perm
  | _ => 1

/-- Assignment of each of the $48$ triple points to its orbit index and $S_3$-permutation index. -/
@[expose] def tripleOrbitInfo (r : Fin 48) : Fin 13 × Fin 6 :=
  if h0 : r.val = 0 then (⟨0, by decide⟩, ⟨0, by decide⟩)
  else if h1 : r.val < 3 then
    (⟨1, by decide⟩, if r.val = 1 then ⟨0, by decide⟩ else ⟨3, by decide⟩)
  else if h2 : r.val < 24 then
    (⟨2 + (r.val - 3) / 3, by omega⟩, ⟨(r.val - 3) % 3, by omega⟩)
  else
    (⟨9 + (r.val - 24) / 6, by omega⟩, ⟨(r.val - 24) % 6, by omega⟩)

/-- The $48$ triple intersection points $\mathcal{B}_{E6}$ in `Fin 3 → E6Int`, arranged by their
$13$ $S_3$-orbits. -/
@[expose] def e6TripleRaw (r : Fin 48) : Fin 3 → E6Int :=
  let info := tripleOrbitInfo r
  s3VecAction (permOfIdx info.2) (e6OrbitRepRaw info.1)

/-- The $9$ double intersection points of $\mathcal{L}$ (the $9$ odd torsion points of $E[6]$). -/
@[expose] def e6DoubleRaw (r : Fin 9) : Fin 3 → E6Int :=
  e6PointRaw ((2 * (r.val / 3) + 1 : ℕ) : ZMod 6) ((2 * (r.val % 3) + 1 : ℕ) : ZMod 6)

/-- All $57$ intersection points of $\mathcal{L}$ of multiplicity $\ge 2$ (`48` triples followed by
`9` doubles). -/
@[expose] def e6InterRaw (r : Fin 57) : Fin 3 → E6Int :=
  if h : r.val < 48 then e6TripleRaw ⟨r.val, h⟩ else e6DoubleRaw ⟨r.val - 48, by omega⟩

private lemma e6InterRaw_mod31Nat_ne_zero :
    ∀ r : Fin 57,
      e6Mod31Nat (e6InterRaw r 0) ≠ 0 ∨
      e6Mod31Nat (e6InterRaw r 1) ≠ 0 ∨
      e6Mod31Nat (e6InterRaw r 2) ≠ 0 := by decide

/-- Every raw intersection coordinate vector `e6InterRaw r` is nonzero modulo $31$. -/
lemma e6InterRaw_mod31_ne_zero (r : Fin 57) :
    (fun k ↦ e6Mod31 (e6InterRaw r k)) ≠ 0 :=
  mod31_vec_ne_zero_of_nat (e6InterRaw_mod31Nat_ne_zero r)

/-- Every raw triple-point coordinate vector `e6TripleRaw r` is nonzero modulo $31$. -/
lemma e6TripleRaw_mod31_ne_zero (r : Fin 48) :
    (fun k ↦ e6Mod31 (e6TripleRaw r k)) ≠ 0 := by
  simpa [e6InterRaw, r.isLt] using e6InterRaw_mod31_ne_zero ⟨r.val, by omega⟩

private lemma e6OrbitRepRaw_mod31Nat_ne_zero :
    ∀ r : Fin 13,
      e6Mod31Nat (e6OrbitRepRaw r 0) ≠ 0 ∨
      e6Mod31Nat (e6OrbitRepRaw r 1) ≠ 0 ∨
      e6Mod31Nat (e6OrbitRepRaw r 2) ≠ 0 := by decide

/-- Every raw orbit-representative coordinate vector `e6OrbitRepRaw r` is nonzero modulo $31$. -/
lemma e6OrbitRepRaw_mod31_ne_zero (r : Fin 13) :
    (fun k ↦ e6Mod31 (e6OrbitRepRaw r k)) ≠ 0 :=
  mod31_vec_ne_zero_of_nat (e6OrbitRepRaw_mod31Nat_ne_zero r)

section Intersections

variable {K : Type*} [Field K] {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0)

/-- Projective point of the $r$-th intersection point (`Fin 57`). -/
def e6InterProj [CharZero K] (r : Fin 57) : Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (liftVec hs ht (e6InterRaw r))
    (liftVec_ne_zero_of_mod31 hs ht (e6InterRaw_mod31_ne_zero r))

lemma e6InterProj_eq_mk [CharZero K] (r : Fin 57) :
    e6InterProj hs ht r =
      Projectivization.mk K (liftVec hs ht (e6InterRaw r))
        (liftVec_ne_zero_of_mod31 hs ht (e6InterRaw_mod31_ne_zero r)) := by
  unfold e6InterProj; rfl

/-- Projective point of the $r$-th triple point (`Fin 48`). -/
def e6TripleProj [CharZero K] (r : Fin 48) : Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (liftVec hs ht (e6TripleRaw r))
    (liftVec_ne_zero_of_mod31 hs ht (e6TripleRaw_mod31_ne_zero r))

lemma e6TripleProj_eq_mk [CharZero K] (r : Fin 48) :
    e6TripleProj hs ht r =
      Projectivization.mk K (liftVec hs ht (e6TripleRaw r))
        (liftVec_ne_zero_of_mod31 hs ht (e6TripleRaw_mod31_ne_zero r)) := by
  unfold e6TripleProj; rfl

/-- Projective point of the $r$-th $S_3$-orbit representative (`Fin 13`). -/
def e6OrbitRep [CharZero K] (r : Fin 13) : Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (liftVec hs ht (e6OrbitRepRaw r))
    (liftVec_ne_zero_of_mod31 hs ht (e6OrbitRepRaw_mod31_ne_zero r))

lemma e6OrbitRep_eq_mk [CharZero K] (r : Fin 13) :
    e6OrbitRep hs ht r =
      Projectivization.mk K (liftVec hs ht (e6OrbitRepRaw r))
        (liftVec_ne_zero_of_mod31 hs ht (e6OrbitRepRaw_mod31_ne_zero r)) := by
  unfold e6OrbitRep; rfl

private def p57List : List ℕ :=
  [4, 5, 3, 0, 6, 18, 12, 15, 22, 52, 10, 40, 43, 26, 32, 7, 36, 9, 30, 42, 48, 24, 1, 20, 34,
   19, 13, 46, 53, 16, 17, 31, 27, 38, 45, 51, 39, 21, 23, 37, 33, 28, 55, 50, 49, 11, 47, 2,
   35, 41, 8, 56, 29, 54, 44, 14, 25]

private def q57List : List ℕ :=
  [3, 22, 47, 2, 0, 1, 4, 15, 50, 17, 10, 45, 6, 26, 55, 7, 29, 30, 5, 25, 23, 37, 8, 38, 21,
   56, 13, 32, 41, 52, 18, 31, 14, 40, 24, 48, 16, 39, 33, 36, 11, 49, 19, 12, 54, 34, 27, 46,
   20, 44, 43, 35, 9, 28, 53, 42, 51]

/-- All $57$ intersection points (48 triples and 9 doubles) are pairwise distinct in
$\mathbb{P}^2_K$. -/
theorem e6InterProj_injective [CharZero K] : Function.Injective (e6InterProj hs ht) :=
  proj_injective_of_sorted_code31 hs ht e6InterRaw
    (finOfList (by decide : 0 < 57) p57List) (finOfList (by decide : 0 < 57) q57List)
    (by decide) e6InterRaw_mod31_ne_zero (by decide)

/-- All $48$ triple intersection points are pairwise distinct in $\mathbb{P}^2_K$. -/
theorem e6TripleProj_injective [CharZero K] : Function.Injective (e6TripleProj hs ht) := by
  intro a b hab
  have h57 : e6InterProj hs ht ⟨a.val, by omega⟩ = e6InterProj hs ht ⟨b.val, by omega⟩ := by
    simpa [e6InterProj_eq_mk, e6TripleProj_eq_mk, e6InterRaw, a.isLt, b.isLt] using hab
  exact Fin.ext (by simpa using congr_arg Fin.val (e6InterProj_injective hs ht h57))

private lemma e6OrbitRepRaw_mult_eq_three :
    ∀ r : Fin 13,
      (Finset.univ.filter fun k : Fin 18 ↦ e6Dot (e6UniqueLineRaw k) (e6OrbitRepRaw r) = 0).card =
        3 := by decide

private lemma e6DoubleRaw_mult_eq_two :
    ∀ r : Fin 9,
      (Finset.univ.filter fun k : Fin 18 ↦ e6Dot (e6UniqueLineRaw k) (e6DoubleRaw r) = 0).card =
        2 := by decide

/-- Each of the $48$ points `e6TripleProj hs ht r` has line multiplicity exactly $3$. -/
lemma e6LineMultiplicity_tripleProj [CharZero K] (r : Fin 48) :
    e6LineMultiplicity hs ht (e6TripleProj hs ht r) = 3 := by
  have hact : e6TripleProj hs ht r =
      s3ProjAction (permOfIdx (tripleOrbitInfo r).2) (e6OrbitRep hs ht (tripleOrbitInfo r).1) := by
    rw [e6OrbitRep_eq_mk, e6TripleProj_eq_mk]
    refine (s3ProjAction_mk_liftVec hs ht _ _ _ ?_).symm
    change e6Cross (e6TripleRaw r) (e6TripleRaw r) = 0
    exact e6Cross_self _
  rw [hact, e6LineMultiplicity_s3ProjAction, e6OrbitRep_eq_mk, e6LineMultiplicity_mk_liftVec]
  exact e6OrbitRepRaw_mult_eq_three (tripleOrbitInfo r).1

/-- Each raw triple point `e6TripleRaw r` is orthogonal to exactly $3$ of the $18$ unique lines. -/
lemma e6TripleRaw_inc_card (r : Fin 48) :
    (Finset.univ.filter fun k : Fin 18 ↦
      e6Dot (e6UniqueLineRaw k) (e6TripleRaw r) = 0).card = 3 := by
  have h := e6LineMultiplicity_tripleProj sComplex_rel tComplex_rel r
  rw [e6TripleProj_eq_mk, e6LineMultiplicity_mk_liftVec] at h
  exact h

private lemma e6LineMultiplicity_interProj [CharZero K] (r : Fin 57) :
    e6LineMultiplicity hs ht (e6InterProj hs ht r) = if r.val < 48 then 3 else 2 := by
  split_ifs with hr
  · have hEq : e6InterProj hs ht r = e6TripleProj hs ht ⟨r.val, hr⟩ := by
      simp [e6InterProj_eq_mk, e6TripleProj_eq_mk, e6InterRaw, hr]
    rw [hEq]; exact e6LineMultiplicity_tripleProj hs ht ⟨r.val, hr⟩
  · rw [e6InterProj_eq_mk, e6LineMultiplicity_mk_liftVec]
    simp only [e6InterRaw, hr, ↓reduceDIte]
    exact e6DoubleRaw_mult_eq_two ⟨r.val - 48, by omega⟩

/-- The set of all pairwise intersection points of the $18$ lines of $\mathcal{L}$ (multiplicity
$\ge 2$). -/
def e6InterPoints : Set (Projectivization K (Fin 3 → K)) :=
  {P | 2 ≤ e6LineMultiplicity hs ht P}

@[simp]
lemma mem_e6InterPoints_iff (P : Projectivization K (Fin 3 → K)) :
    P ∈ e6InterPoints hs ht ↔ 2 ≤ e6LineMultiplicity hs ht P := Iff.rfl

/-- The set $\mathcal{B}_{E6}$ of triple intersection points of $\mathcal{L}$ (multiplicity
$\ge 3$, equal to multiplicity $= 3$). -/
def e6TriplePoints : Set (Projectivization K (Fin 3 → K)) :=
  {P | 3 ≤ e6LineMultiplicity hs ht P}

@[simp]
lemma mem_e6TriplePoints_iff (P : Projectivization K (Fin 3 → K)) :
    P ∈ e6TriplePoints hs ht ↔ 3 ≤ e6LineMultiplicity hs ht P := Iff.rfl

/-- The set of double intersection points of $\mathcal{L}$ (multiplicity $= 2$). -/
def e6DoublePoints : Set (Projectivization K (Fin 3 → K)) :=
  {P | e6LineMultiplicity hs ht P = 2}

@[simp]
lemma mem_e6DoublePoints_iff (P : Projectivization K (Fin 3 → K)) :
    P ∈ e6DoublePoints hs ht ↔ e6LineMultiplicity hs ht P = 2 := Iff.rfl

private lemma proj_eq_of_two_distinct_lines [CharZero K] {a b : Fin 18} (hab : a ≠ b)
    {P Q : Projectivization K (Fin 3 → K)}
    (hPa : eval P.rep (e6UniqueLine hs ht a) = 0)
    (hPb : eval P.rep (e6UniqueLine hs ht b) = 0)
    (hQa : eval Q.rep (e6UniqueLine hs ht a) = 0)
    (hQb : eval Q.rep (e6UniqueLine hs ht b) = 0) : P = Q := by
  have hcr_ne : crossProduct (liftVec hs ht (e6UniqueLineRaw a))
      (liftVec hs ht (e6UniqueLineRaw b)) ≠ 0 := fun h0 ↦ hab (e6UniqueLine_pairwise_distinct hs ht
    (by
      rw [e6UniqueLineProj_eq_mk, e6UniqueLineProj_eq_mk]
      exact (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero _ _).mpr h0))
  have hPQ_cr : crossProduct P.rep Q.rep = 0 :=
    dot_eq_zero_of_cross_eq_zero hcr_ne (by simpa [e6UniqueLine_def] using hPa)
      (by simpa [e6UniqueLine_def] using hPb)
      (by simpa [e6UniqueLine_def] using hQa)
      (by simpa [e6UniqueLine_def] using hQb)
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero P.rep_ne_zero Q.rep_ne_zero).mpr hPQ_cr

private lemma sum_fin57_mult :
    (∑ r : Fin 57, if r.val < 48 then (6 : ℕ) else 2) = 306 := by
  change (∑ r : Fin (48 + 9), if r.val < 48 then (6 : ℕ) else 2) = 306
  rw [Fin.sum_univ_add]
  have h1 : (∑ r : Fin 48, if (Fin.castAdd 9 r).val < 48 then (6 : ℕ) else 2) = 288 := by
    simp
  have h2 : (∑ r : Fin 9, if (Fin.natAdd 48 r).val < 48 then (6 : ℕ) else 2) = 18 := by
    simp
  rw [h1, h2]

private noncomputable def e6InterInc [CharZero K] (r : Fin 57) : Finset (Fin 18) := by
  classical
  exact Finset.univ.filter fun k : Fin 18 ↦
    eval (e6InterProj hs ht r).rep (e6UniqueLine hs ht k) = 0

private noncomputable def e6InterPairs [CharZero K] (r : Fin 57) : Finset (Fin 18 × Fin 18) :=
  (e6InterInc hs ht r).offDiag

private lemma finset_biUnion_eq_of_card {α β : Type*}
    (S : Finset α) (T : Finset β) (f : α → Finset β)
    (hdisj : Set.PairwiseDisjoint (S : Set α) f)
    (hsub : ∀ x ∈ S, f x ⊆ T)
    (hcard : ∑ x ∈ S, (f x).card = T.card) :
    ∀ y ∈ T, ∃ x ∈ S, y ∈ f x := by
  classical
  have hU : S.biUnion f = T :=
    Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr hsub)
      (by rw [Finset.card_biUnion hdisj, hcard])
  intro y hy
  rw [← hU, Finset.mem_biUnion] at hy
  exact hy

private lemma e6Inter_pair_exists [CharZero K] (a b : Fin 18) (hab : a ≠ b) :
    ∃ r : Fin 57, a ∈ e6InterInc hs ht r ∧ b ∈ e6InterInc hs ht r := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 57)) (e6InterPairs hs ht) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro ab hab₁ hab₂
    simp only [e6InterPairs, e6InterInc, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ,
      true_and] at hab₁ hab₂
    exact hne (e6InterProj_injective hs ht
      (proj_eq_of_two_distinct_lines hs ht hab₁.2.2 hab₁.1 hab₁.2.1 hab₂.1 hab₂.2.1))
  have hsub : ∀ r ∈ (Finset.univ : Finset (Fin 57)),
      e6InterPairs hs ht r ⊆ (Finset.univ : Finset (Fin 18)).offDiag := by
    intro r _ ab h
    simp only [e6InterPairs, Finset.mem_offDiag, Finset.mem_univ, true_and] at h ⊢
    exact h.2.2
  have hcard_r (r : Fin 57) : (e6InterPairs hs ht r).card = if r.val < 48 then 6 else 2 := by
    have hm : (e6InterInc hs ht r).card = if r.val < 48 then 3 else 2 :=
      e6LineMultiplicity_interProj hs ht r
    simp only [e6InterPairs, Finset.offDiag_card, hm]; split_ifs <;> norm_num
  have hcard : ∑ r : Fin 57, (e6InterPairs hs ht r).card =
      ((Finset.univ : Finset (Fin 18)).offDiag).card := by
    simp_rw [hcard_r]
    rw [Finset.offDiag_card, Finset.card_fin, sum_fin57_mult]
  rcases finset_biUnion_eq_of_card Finset.univ (Finset.univ : Finset (Fin 18)).offDiag
      (e6InterPairs hs ht) hdisj hsub hcard (a, b) (by simp [hab]) with ⟨r, _, hr⟩
  simp only [e6InterPairs, Finset.mem_offDiag] at hr
  exact ⟨r, hr.1, hr.2.1⟩

/-- Double-counting classification: every point of multiplicity $\ge 2$ among the $18$ lines is
one of the $57$ explicit points `e6InterProj` (since $48 \cdot 6 + 9 \cdot 2 = 306 =
18 \cdot 17$). -/
theorem e6InterPoints_eq_range [CharZero K] :
    e6InterPoints hs ht = Set.range (e6InterProj hs ht) := by
  classical
  ext P
  constructor
  · intro hP
    have hlt : 1 < (Finset.univ.filter fun k : Fin 18 ↦
        eval P.rep (e6UniqueLine hs ht k) = 0).card := by
      have h2 : 2 ≤ e6LineMultiplicity hs ht P := hP
      unfold e6LineMultiplicity at h2
      omega
    rcases Finset.one_lt_card.mp hlt with ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases e6Inter_pair_exists hs ht a b hab with ⟨r, hra, hrb⟩
    simp only [e6InterInc, Finset.mem_filter, Finset.mem_univ, true_and] at hra hrb
    exact ⟨r, (proj_eq_of_two_distinct_lines hs ht hab ha hb hra hrb).symm⟩
  · rintro ⟨r, rfl⟩
    rw [mem_e6InterPoints_iff, e6LineMultiplicity_interProj]
    split_ifs <;> omega

/-- The triple points $\mathcal{B}_{E6}$ are precisely the range of `e6TripleProj`. -/
theorem e6TriplePoints_eq_range [CharZero K] :
    e6TriplePoints hs ht = Set.range (e6TripleProj hs ht) := by
  ext P
  constructor
  · intro hP
    have hP2 : P ∈ e6InterPoints hs ht := Nat.le_trans (by decide) hP
    rw [e6InterPoints_eq_range] at hP2; rcases hP2 with ⟨r, rfl⟩
    have hm := e6LineMultiplicity_interProj hs ht r
    have hr : r.val < 48 := by
      by_contra hge; simp only [hge, ↓reduceIte] at hm
      rw [mem_e6TriplePoints_iff] at hP; omega
    exact ⟨⟨r.val, hr⟩, by simp [e6InterProj_eq_mk, e6TripleProj_eq_mk, e6InterRaw, hr]⟩
  · rintro ⟨r, rfl⟩
    rw [mem_e6TriplePoints_iff, e6LineMultiplicity_tripleProj]

/-- There are exactly $57$ distinct intersection points of multiplicity $\ge 2$. -/
theorem card_e6InterPoints [CharZero K] : (e6InterPoints hs ht).ncard = 57 := by
  rw [e6InterPoints_eq_range, Set.ncard_range_of_injective (e6InterProj_injective hs ht),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- There are exactly $48$ triple intersection points in $\mathcal{B}_{E6}$. -/
theorem card_e6TriplePoints [CharZero K] : (e6TriplePoints hs ht).ncard = 48 := by
  rw [e6TriplePoints_eq_range, Set.ncard_range_of_injective (e6TripleProj_injective hs ht),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- There are exactly $9$ double intersection points of $\mathcal{L}$. -/
theorem card_e6DoublePoints [CharZero K] : (e6DoublePoints hs ht).ncard = 9 := by
  let f : Fin 9 → Projectivization K (Fin 3 → K) :=
    fun r ↦ e6InterProj hs ht ⟨r.val + 48, by omega⟩
  have heq : e6DoublePoints hs ht = Set.range f := by
    ext P
    constructor
    · intro hP
      have hPeq : e6LineMultiplicity hs ht P = 2 := hP
      have hP2 : P ∈ e6InterPoints hs ht := by rw [mem_e6InterPoints_iff]; omega
      rw [e6InterPoints_eq_range] at hP2; rcases hP2 with ⟨r, rfl⟩
      have hm := e6LineMultiplicity_interProj hs ht r
      have hr : ¬ r.val < 48 := fun hlt ↦ by simp only [hlt, ↓reduceIte] at hm; omega
      exact ⟨⟨r.val - 48, by omega⟩, congr_arg (e6InterProj hs ht) (Fin.ext (by dsimp; omega))⟩
    · rintro ⟨r, rfl⟩
      rw [mem_e6DoublePoints_iff]
      have hge : ¬ (r.val + 48 < 48) := by omega
      simpa only [f, hge, ↓reduceIte] using
        e6LineMultiplicity_interProj hs ht ⟨r.val + 48, by omega⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have := congr_arg Fin.val (e6InterProj_injective hs ht hab); dsimp at this; omega)
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- No point of $\mathbb{P}^2_K$ has multiplicity $\ge 4$ in $\mathcal{L}$. -/
theorem e6_no_quadruple_points [CharZero K] (P : Projectivization K (Fin 3 → K)) :
    e6LineMultiplicity hs ht P ≤ 3 := by
  by_cases h2 : 2 ≤ e6LineMultiplicity hs ht P
  · have hmem : P ∈ e6InterPoints hs ht := h2
    rw [e6InterPoints_eq_range] at hmem; rcases hmem with ⟨r, rfl⟩
    rw [e6LineMultiplicity_interProj]; split_ifs <;> omega
  · omega

private lemma e6OrbitRepRaw_not_on_fermatCubic_mod31Nat :
    ∀ r : Fin 13,
      ((e6Mod31Nat (e6OrbitRepRaw r 0)) ^ 3 + (e6Mod31Nat (e6OrbitRepRaw r 1)) ^ 3 +
        (e6Mod31Nat (e6OrbitRepRaw r 2)) ^ 3) % 31 ≠ 0 := by decide

private lemma e6OrbitRepRaw_not_on_fermatCubic_mod31 (r : Fin 13) :
    (e6Mod31 (e6OrbitRepRaw r 0)) ^ 3 + (e6Mod31 (e6OrbitRepRaw r 1)) ^ 3 +
      (e6Mod31 (e6OrbitRepRaw r 2)) ^ 3 ≠ 0 := by
  intro h0
  have hnat : ((((e6Mod31Nat (e6OrbitRepRaw r 0)) ^ 3 + (e6Mod31Nat (e6OrbitRepRaw r 1)) ^ 3 +
      (e6Mod31Nat (e6OrbitRepRaw r 2)) ^ 3 : ℕ)) : ZMod 31) = 0 := by
    push_cast
    simpa only [← e6Mod31_val_eq_nat, ZMod.natCast_zmod_val] using h0
  have hmod : ((e6Mod31Nat (e6OrbitRepRaw r 0)) ^ 3 + (e6Mod31Nat (e6OrbitRepRaw r 1)) ^ 3 +
      (e6Mod31Nat (e6OrbitRepRaw r 2)) ^ 3) % 31 = 0 := by
    have := congr_arg ZMod.val hnat
    rwa [ZMod.val_natCast, ZMod.val_zero] at this
  exact e6OrbitRepRaw_not_on_fermatCubic_mod31Nat r hmod

/-- No point of $\mathcal{B}_{E6}$ lies on the Fermat elliptic curve $V(x^3 + y^3 + z^3)$. -/
theorem e6TriplePoints_disjoint_fermatCubic [CharZero K]
    {P : Projectivization K (Fin 3 → K)} (hP : P ∈ e6TriplePoints hs ht) :
    P.rep 0 ^ 3 + P.rep 1 ^ 3 + P.rep 2 ^ 3 ≠ 0 := by
  rw [e6TriplePoints_eq_range] at hP; rcases hP with ⟨r, rfl⟩
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp
    (Projectivization.mk_rep (e6TripleProj hs ht r)) with ⟨a, ha⟩
  intro hzero
  have h0 := congr_fun ha 0; have h1 := congr_fun ha 1; have h2 := congr_fun ha 2
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  have hrawK : (liftVec hs ht (e6TripleRaw r) 0) ^ 3 + (liftVec hs ht (e6TripleRaw r) 1) ^ 3 +
      (liftVec hs ht (e6TripleRaw r) 2) ^ 3 = 0 :=
    (mul_eq_zero.mp (by rw [← h0, ← h1, ← h2] at hzero; linear_combination hzero)).resolve_left
      (pow_ne_zero 3 a.ne_zero)
  have hraw : (e6TripleRaw r 0) ^ 3 + (e6TripleRaw r 1) ^ 3 + (e6TripleRaw r 2) ^ 3 = 0 :=
    e6Lift_injective hs ht (by simpa using hrawK)
  have hsum := Equiv.sum_comp (permOfIdx (tripleOrbitInfo r).2)
    (fun i : Fin 3 ↦ (e6OrbitRepRaw (tripleOrbitInfo r).1 i) ^ 3)
  simp only [Fin.sum_univ_three] at hsum
  have hmod := congr_arg e6Mod31 (show (e6OrbitRepRaw (tripleOrbitInfo r).1 0) ^ 3 +
      (e6OrbitRepRaw (tripleOrbitInfo r).1 1) ^ 3 +
      (e6OrbitRepRaw (tripleOrbitInfo r).1 2) ^ 3 = 0 by
    simpa only [e6TripleRaw, s3VecAction, hsum] using hraw)
  simp only [map_add, map_pow, map_zero] at hmod
  exact e6OrbitRepRaw_not_on_fermatCubic_mod31 (tripleOrbitInfo r).1 hmod

/-- The set $\mathcal{B}_{E6}$ of $48$ triple points is closed under the $S_3$
coordinate-permutation action. -/
theorem s3ProjAction_mem_e6TriplePoints [CharZero K] (π : Equiv.Perm (Fin 3))
    {P : Projectivization K (Fin 3 → K)} (hP : P ∈ e6TriplePoints hs ht) :
    s3ProjAction π P ∈ e6TriplePoints hs ht := by
  rw [mem_e6TriplePoints_iff, e6LineMultiplicity_s3ProjAction]
  exact hP

/-- The $S_3$-orbit of the $r$-th representative in $\mathbb{P}^2_K$. -/
noncomputable def e6Orbit [CharZero K] (r : Fin 13) : Finset (Projectivization K (Fin 3 → K)) := by
  classical
  exact Finset.univ.image fun π : Equiv.Perm (Fin 3) ↦ s3ProjAction π (e6OrbitRep hs ht r)

private def e6OrbitSlice (r : Fin 13) : Finset (Fin 48) :=
  Finset.univ.filter fun k : Fin 48 ↦ (tripleOrbitInfo k).1 = r

private lemma e6Orbit_perm_hits_slice :
    ∀ r : Fin 13, ∀ idx : Fin 6, ∃ k : Fin 48,
      (tripleOrbitInfo k).1 = r ∧
      e6Cross (s3VecAction (permOfIdx idx) (e6OrbitRepRaw r)) (e6TripleRaw k) = 0 := by decide

private lemma e6Orbit_eq_map_slice [CharZero K] (r : Fin 13) :
    e6Orbit hs ht r =
      (e6OrbitSlice r).map ⟨e6TripleProj hs ht, e6TripleProj_injective hs ht⟩ := by
  classical
  ext P
  simp only [e6Orbit, e6OrbitSlice, Finset.mem_image, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨π, rfl⟩
    have hex : ∃ idx : Fin 6, permOfIdx idx = π := by
      rcases s3_cases π with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
      · exact ⟨⟨4, by decide⟩, rfl⟩
      · exact ⟨⟨5, by decide⟩, rfl⟩
    rcases hex with ⟨idx, rfl⟩
    rcases e6Orbit_perm_hits_slice r idx with ⟨k, hkr, hcr⟩
    refine ⟨k, hkr, ?_⟩
    rw [e6OrbitRep_eq_mk, e6TripleProj_eq_mk]
    exact (s3ProjAction_mk_liftVec hs ht (permOfIdx idx) _ _ hcr).symm
  · rintro ⟨k, hkr, rfl⟩
    refine ⟨permOfIdx (tripleOrbitInfo k).2, ?_⟩
    rw [e6OrbitRep_eq_mk, e6TripleProj_eq_mk]
    refine s3ProjAction_mk_liftVec hs ht _ _ _ ?_
    change e6Cross (s3VecAction (permOfIdx (tripleOrbitInfo k).2) (e6OrbitRepRaw r))
      (s3VecAction (permOfIdx (tripleOrbitInfo k).2) (e6OrbitRepRaw (tripleOrbitInfo k).1)) = 0
    rw [hkr]
    exact e6Cross_self _

/-- $\mathcal{B}_{E6}$ is the union of its $13$ $S_3$-orbits. -/
theorem e6TriplePoints_eq_biUnion_orbits [CharZero K] :
    e6TriplePoints hs ht =
      ⋃ r : Fin 13, (e6Orbit hs ht r : Set (Projectivization K (Fin 3 → K))) := by
  rw [e6TriplePoints_eq_range]
  ext P
  simp only [Set.mem_range, Set.mem_iUnion, Finset.mem_coe, e6Orbit_eq_map_slice,
    Finset.mem_map, e6OrbitSlice, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨(tripleOrbitInfo k).1, k, rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩

/-- The $13$ $S_3$-orbits of $\mathcal{B}_{E6}$ are pairwise disjoint. -/
theorem e6Orbit_pairwiseDisjoint [CharZero K] :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 13)) (e6Orbit hs ht) := by
  intro r₁ _ r₂ _ hne
  dsimp only [Function.onFun]
  rw [e6Orbit_eq_map_slice, e6Orbit_eq_map_slice, Finset.disjoint_left]
  intro P h1 h2
  simp only [Finset.mem_map, e6OrbitSlice, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at h1 h2
  rcases h1 with ⟨k₁, hk₁, rfl⟩; rcases h2 with ⟨k₂, hk₂, heq⟩
  exact hne (by rw [← hk₁, ← hk₂, e6TripleProj_injective hs ht heq])

/-- Exact sizes of the $13$ $S_3$-orbits of $\mathcal{B}_{E6}$: $1, 2, 7 \times 3, 4 \times 6$. -/
@[expose] def e6OrbitExpectedSize (r : Fin 13) : ℕ :=
  match r.val with
  | 0 => 1 | 1 => 2 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => 3 | _ => 6

/-- The $13$ $S_3$-orbits of $\mathcal{B}_{E6}$ have exact cardinalities
$1, 2, 7 \times 3, 4 \times 6$. -/
theorem card_e6Orbit [CharZero K] (r : Fin 13) :
    (e6Orbit hs ht r).card = e6OrbitExpectedSize r := by
  rw [e6Orbit_eq_map_slice, Finset.card_map]
  revert r; decide

end Intersections

/-! ### 3. Non-equivalence with planar Böröczky and the open conjecture -/

/-- No planar Böröczky configuration $B_n$ has $48$ triple intersection points:
$\lfloor n(n - 3)/6 \rfloor + 1 \neq 48$ for every $n \in \mathbb{N}$. -/
theorem no_planar_boroczky_48 : ∀ n : ℕ, n * (n - 3) / 6 + 1 ≠ 48 := by
  intro n
  by_cases h : n ≤ 20
  · interval_cases n <;> decide
  · have h2 : 21 * 18 ≤ n * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Equivalently over $\mathbb{Z}$, $n(n - 3) \neq 6 \cdot 47$ has no integer solution. -/
theorem no_planar_boroczky_48_int : ∀ n : ℤ, n * (n - 3) ≠ 6 * 47 := by
  intro n h
  have hsq : (2 * n - 3) ^ 2 = 1137 := by linear_combination 4 * h
  rcases (by omega : 2 * n - 3 ≤ -34 ∨ (-33 ≤ 2 * n - 3 ∧ 2 * n - 3 ≤ 33) ∨ 34 ≤ 2 * n - 3)
    with h1 | ⟨h1, h2⟩ | h1 <;> nlinarith

/-- Conjecture for higher Elliptified Böröczky configurations: for every $n > 0$ divisible by $6$,
every smooth plane cubic $V(F) \subset \mathbb{P}^2_{\mathbb{C}}$, and every chord-tangent
$n$-torsion embedding $\varphi : (\mathbb{Z}/n\mathbb{Z})^2 \hookrightarrow V(F)$, the
homogeneous defining ideal $I_{En}$ of the triple intersection points $\mathcal{B}_{En}$ of the
resulting Elliptified Böröczky line arrangement fails the containment
$I_{En}^{(3)} \subseteq I_{En}^2$. -/
def ElliptifiedBoroczkyConjecture : Prop :=
  ∀ (n : ℕ), 0 < n → 6 ∣ n →
  ∀ (F : MvPolynomial (Fin 3) ℂ), F.IsHomogeneous 3 →
    (∀ v : Fin 3 → ℂ, v ≠ 0 → eval v F = 0 → ∃ k : Fin 3, eval v (pderiv k F) ≠ 0) →
  ∀ (φ : ZMod n × ZMod n → Projectivization ℂ (Fin 3 → ℂ)),
    Function.Injective φ →
    (∀ p, eval (φ p).rep F = 0) →
    (∀ p q : ZMod n × ZMod n,
      let r := -(p + q)
      (p ≠ q → Matrix.det (Matrix.of ![(φ p).rep, (φ q).rep, (φ r).rep]) = 0) ∧
      (p = q → ∑ k : Fin 3, eval (φ p).rep (pderiv k F) * (φ r).rep k = 0)) →
  let h : ZMod n := ((n / 2 : ℕ) : ZMod n)
  let lineVec : ZMod n × ZMod n → (Fin 3 → ℂ) := fun p ↦
    let q : ZMod n × ZMod n := (h - 2 * p.1, h - 2 * p.2)
    if p = q then fun k ↦ eval (φ p).rep (pderiv k F)
    else crossProduct (φ p).rep (φ q).rep
  let lineSet : Set (Projectivization ℂ (Fin 3 → ℂ)) :=
    {L | ∃ p : ZMod n × ZMod n, ∃ hnz : lineVec p ≠ 0, L = Projectivization.mk ℂ (lineVec p) hnz}
  let B_En : Set (Projectivization ℂ (Fin 3 → ℂ)) :=
    {P | ∃ L₁ ∈ lineSet, ∃ L₂ ∈ lineSet, ∃ L₃ ∈ lineSet,
      L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧
      (∑ k : Fin 3, L₁.rep k * P.rep k = 0) ∧
      (∑ k : Fin 3, L₂.rep k * P.rep k = 0) ∧
      (∑ k : Fin 3, L₃.rep k * P.rep k = 0)}
  let I_En : Ideal (MvPolynomial (Fin 3) ℂ) :=
    ⨅ P ∈ B_En, (MvPolynomial.homogEvalIdeal P.rep).toIdeal
  ¬ I_En.minimalSymbolicPow 3 ≤ I_En ^ 2

end Papers.arxiv_2510_17029
