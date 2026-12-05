module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import PaperLib.GroupTheory.SpecificGroups.UpperUnitriangularCommutator
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# The Two-Diagonal Group, its Lie Algebra, Coadjoint Representation, and Block Projections

For `n : ℕ` and a ring `K`, let `N_n(K)` be the upper-unitriangular group of `(n + 1) × (n + 1)`
matrices over `K`. This module defines `TD_n(K) = G_n` as the quotient of `N_n(K)` by its second
commutator subgroup `⁅⁅N_n(K), N_n(K)⁆, N_n(K)⁆`, characterizes that subgroup over any ring via
vanishing of the first two superdiagonals, and establishes the coordinates `g(α; β)`, group laws,
conjugation, center, and finite cardinality `|K|^{2n - 1}` (for `1 ≤ n`).

Over a commutative ring `K`, this module constructs the Lie algebra `𝔤_n` as the quotient of the
strictly upper-triangular matrix Lie algebra by its third lower central ideal, identifies the dual
`𝔤_n^* = \mathrm{Hom}_K(𝔤_n, K)` via the matrix trace pairing with lower two-diagonal matrices,
constructs the genuine adjoint and coadjoint representations of `TD_n(K)` induced from matrix
conjugation `g X g⁻¹` with their coordinate and matrix `S`, `T` formulas, and defines the
surjective block projection homomorphism `TD_n(K) → ∏_r TD_{j_r}(K)` for `P : Composition n` along
with the exact description and centrality of its kernel.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `UpperUnitriangularN`, `secondCommutatorSubgroup`, `mem_secondCommutatorSubgroup_iff`
- `TwoDiagonalGroup`, `elem`, `alphaCoord`, `betaCoord`, `elemEquiv`, `elem_mul_elem`, `elem_inv`,
  `elem_conj_elem_ring`, `elem_conj_elem`, `elem_mem_center_iff`, `card_twoDiagonalGroup`
- `StrictlyUpperLieAlgebra`, `thirdLowerCentralIdeal`, `TwoDiagonalLieAlgebra`, `lieElem`,
  `lieElemEquiv`, `lie_lieElem`, `finrank_twoDiagonalLieAlgebra`
- `TwoDiagonalDual`, `lowerTwoDiagMatrix`, `dualElem`, `dualElem_apply_lieElem`, `dualElemEquiv`,
  `finrank_twoDiagonalDual`
- `adjointRep`, `adjointRep_elem_lieElem`, `adjointMatrixS`, `coadjointRep`,
  `coadjointRep_inv_elem_dualElem`, `coadjointMatrixT`, `blockProjHom`, `blockProjHom_surjective`,
  `mem_ker_blockProjHom_iff`, `ker_blockProjHom_le_center`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 1, lines 54–62: `UpperUnitriangularN`, `secondCommutatorSubgroup`,
    `mem_secondCommutatorSubgroup_iff`, `TwoDiagonalGroup`, `elem`, `elem_mul_elem`, `elem_inv`,
    `card_twoDiagonalGroup`, `TwoDiagonalLieAlgebra`, `TwoDiagonalDual`.
  - Section 1, lines 63–74, equation (1): `adjointRep`, `adjointMatrixS`,
    `adjointRep_elem_lieElem`, `bCoord_adjointRep_elem_eq_vecMul`, `coadjointRep`,
    `coadjointMatrixT`, `yCoord_coadjointRep`, `coadjointRep_inv_elem_dualElem`,
    `xCoord_coadjointRep_inv_elem_eq_vecMul`, `xCoord_coadjointRep_inv_elem_zero`,
    `xCoord_coadjointRep_inv_elem_interior`, `xCoord_coadjointRep_inv_elem_last`.
  - Section 3.3.2, line 621 & Section 5.2, line 1182: `elem_conj_elem_ring`, `elem_conj_elem`.
  - Section 2.4, lines 363–428, equation (3): `blockProjHom`, `blockProjHom_surjective`,
    `mem_ker_blockProjHom_iff`, `ker_blockProjHom_le_center`.

## Formalization Notes

None in the material formalized in this module. (In Section 1, line 66, the matrix `S` displayed
with `n` rows and `n - 1` columns so `α · S` has length `n - 1` is casually called `(n - 1) × n` in
prose; `adjointMatrixS` types `S` as `Matrix (Fin n) (Fin (n - 1)) K` matching the displayed matrix
and row product.)
-/

public section

open Matrix
open scoped commutatorElement

namespace Papers.arxiv_2507_03769

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. The Upper-Unitriangular Group `N_n(K)` and its Second Commutator Subgroup -/

/-- The group `N_n(K)` of `(n + 1) × (n + 1)` upper-unitriangular matrices over `K`. -/
abbrev UpperUnitriangularN (n : ℕ) (K : Type*) [Ring K] : Subgroup (GL (Fin (n + 1)) K) :=
  TauCeti.upperUnitriangularGroup (Fin (n + 1)) K
/-- The second commutator subgroup `⁅⁅N_n(K), N_n(K)⁆, N_n(K)⁆` inside `N_n(K)`. -/
def secondCommutatorSubgroup (n : ℕ) (K : Type*) [Ring K] : Subgroup (UpperUnitriangularN n K) :=
  ⁅⁅(⊤ : Subgroup (UpperUnitriangularN n K)), (⊤ : Subgroup (UpperUnitriangularN n K))⁆,
    (⊤ : Subgroup (UpperUnitriangularN n K))⁆
/-- Unfolding identity for `secondCommutatorSubgroup`. -/
theorem secondCommutatorSubgroup_def (n : ℕ) (K : Type*) [Ring K] : secondCommutatorSubgroup n K =
      ⁅⁅(⊤ : Subgroup (UpperUnitriangularN n K)), (⊤ : Subgroup (UpperUnitriangularN n K))⁆,
        (⊤ : Subgroup (UpperUnitriangularN n K))⁆ := by rfl
/-- The second commutator subgroup of `N_n(K)` is normal. -/
instance instNormalSecondCommutatorSubgroup (n : ℕ) (K : Type*) [Ring K] :
    (secondCommutatorSubgroup n K).Normal := by
  dsimp only [secondCommutatorSubgroup]; infer_instance
private structure TwoDiagCoord (n : ℕ) (K : Type*) where
  alpha : Fin n → K
  beta : Fin (n - 1) → K
private theorem TwoDiagCoord.ext {n : ℕ} {K : Type*} {x y : TwoDiagCoord n K}
    (h1 : x.alpha = y.alpha) (h2 : x.beta = y.beta) : x = y := by cases x; cases y; congr

section SecondCommutator

variable {n : ℕ} {K : Type*} [Ring K]

private def uMat (g : UpperUnitriangularN n K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (g : GL (Fin (n + 1)) K)
private lemma uMat_diag (g : UpperUnitriangularN n K) (p : Fin (n + 1)) : uMat g p p = 1 :=
  TauCeti.UpperUnitriangularGroup.apply_diag g p
private lemma uMat_lt (g : UpperUnitriangularN n K) {p q : Fin (n + 1)} (h : q < p) :
    uMat g p q = 0 := TauCeti.UpperUnitriangularGroup.isUpperTriangular g h
private lemma uMat_mul (g h : UpperUnitriangularN n K) : uMat (g * h) = uMat g * uMat h := rfl
private instance instGroupTwoDiagCoord : Group (TwoDiagCoord n K) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.alpha + y.alpha,
    fun j ↦ x.beta j + y.beta j + x.alpha ⟨j.1, by omega⟩ * y.alpha ⟨j.1 + 1, by omega⟩⟩
  inv x := ⟨-x.alpha, fun j ↦ -x.beta j + x.alpha ⟨j.1, by omega⟩ * x.alpha ⟨j.1 + 1, by omega⟩⟩
  mul_assoc x y z := TwoDiagCoord.ext (add_assoc _ _ _) (funext fun j ↦ by
    change (x.beta j + y.beta j + x.alpha _ * y.alpha _) + z.beta j + (x.alpha + y.alpha) _ *
      z.alpha _ = x.beta j + (y.beta j + z.beta j + y.alpha _ * z.alpha _) +
      x.alpha _ * (y.alpha + z.alpha) _
    simp only [Pi.add_apply, add_mul, mul_add]; abel)
  one_mul x := TwoDiagCoord.ext (zero_add _) (funext fun j ↦ by
    change (0 : K) + x.beta j + (0 : K) * _ = x.beta j; simp)
  mul_one x := TwoDiagCoord.ext (add_zero _) (funext fun j ↦ by
    change x.beta j + (0 : K) + _ * (0 : K) = x.beta j; simp)
  inv_mul_cancel x := TwoDiagCoord.ext (neg_add_cancel _) (funext fun j ↦ by
    change (-x.beta j + x.alpha _ * x.alpha _) + x.beta j + (-x.alpha) _ * x.alpha _ = 0
    simp only [Pi.neg_apply, neg_mul]; abel)
private lemma unitriangular_mul_superdiag_one (g h : UpperUnitriangularN n K) (i : Fin n) :
    uMat (g * h) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ =
      uMat g ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ + uMat h ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  let p : Fin (n + 1) := ⟨i.1, by omega⟩; let q : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
  rw [uMat_mul, Matrix.mul_apply, ← Finset.sum_subset (s₁ := {p, q}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by simp [p, q, Fin.ext_iff]), uMat_diag g p, uMat_diag h q,
      one_mul, mul_one, add_comm]
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hkp : k < p
    · rw [uMat_lt g hkp, zero_mul]
    · have hk1 : k.1 ≠ i.1 := fun he ↦ hk.1 (Fin.ext he)
      have hk2 : k.1 ≠ i.1 + 1 := fun he ↦ hk.2 (Fin.ext he)
      rw [uMat_lt h (by simp only [Fin.lt_def, p] at hkp ⊢; omega), mul_zero]
private lemma unitriangular_mul_superdiag_two (g h : UpperUnitriangularN n K) (j : Fin (n - 1)) :
    uMat (g * h) ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ =
      uMat g ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ + uMat h ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ +
        uMat g ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ *
          uMat h ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ := by
  let p : Fin (n + 1) := ⟨j.1, by omega⟩
  let m : Fin (n + 1) := ⟨j.1 + 1, by omega⟩; let q : Fin (n + 1) := ⟨j.1 + 2, by omega⟩
  rw [uMat_mul, Matrix.mul_apply, ← Finset.sum_subset (s₁ := {p, m, q}) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [p, m, q, Fin.ext_iff]),
      Finset.sum_pair (by simp [m, q, Fin.ext_iff]), uMat_diag g p, uMat_diag h q, one_mul, mul_one]
    abel
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hkp : k < p
    · rw [uMat_lt g hkp, zero_mul]
    · have hk0 : k.1 ≠ j.1 := fun he ↦ hk.1 (Fin.ext he)
      have hk1 : k.1 ≠ j.1 + 1 := fun he ↦ hk.2.1 (Fin.ext he)
      have hk2 : k.1 ≠ j.1 + 2 := fun he ↦ hk.2.2 (Fin.ext he)
      rw [uMat_lt h (by simp only [Fin.lt_def, p] at hkp ⊢; omega), mul_zero]
private def coordHom : UpperUnitriangularN n K →* TwoDiagCoord n K where
  toFun g := ⟨fun i ↦ uMat g ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩,
    fun j ↦ uMat g ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩⟩
  map_one' := TwoDiagCoord.ext (funext fun _ ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff]))
    (funext fun _ ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff]))
  map_mul' g h := TwoDiagCoord.ext (funext (unitriangular_mul_superdiag_one g h))
    (funext (unitriangular_mul_superdiag_two g h))
private lemma secondCommutator_le_ker_coordHom :
    secondCommutatorSubgroup n K ≤ (coordHom (n := n) (K := K)).ker := by
  have hsub : ⁅(⊤ : Subgroup (TwoDiagCoord n K)), ⊤⁆ ≤ Subgroup.center (TwoDiagCoord n K) := by
    rw [Subgroup.commutator_le]; intro x _ y _
    have hxy : (⁅x, y⁆).alpha = 0 := by
      rw [commutatorElement_def]; ext i
      change x.alpha i + y.alpha i + -x.alpha i + -y.alpha i = 0; abel
    rw [Subgroup.mem_center_iff]; intro z
    refine TwoDiagCoord.ext ?_ (funext fun j ↦ ?_)
    · ext i; change z.alpha i + (⁅x, y⁆).alpha i = (⁅x, y⁆).alpha i + z.alpha i; rw [hxy]; simp
    · change z.beta j + (⁅x, y⁆).beta j + z.alpha _ * (⁅x, y⁆).alpha _ =
        (⁅x, y⁆).beta j + z.beta j + (⁅x, y⁆).alpha _ * z.alpha _; rw [hxy]; simp [add_comm]
  have h1 : ⁅(⊤ : Subgroup (UpperUnitriangularN n K)), ⊤⁆ ≤
      (Subgroup.center (TwoDiagCoord n K)).comap coordHom :=
    Subgroup.commutator_le.mpr fun x _ y _ ↦ by
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact hsub (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [secondCommutatorSubgroup_def, Subgroup.commutator_le]
  intro u hu v _; rw [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr ((Subgroup.mem_center_iff.mp (h1 hu) _).symm)
private lemma upperTransvection_mem_secondCommutator_of_dist_three
    {p q : Fin (n + 1)} (hpq : p < q) (hdist : p.1 + 3 ≤ q.1) (c : K) :
    TauCeti.UpperUnitriangularGroup.upperTransvection hpq c ∈ secondCommutatorSubgroup n K := by
  let m1 : Fin (n + 1) := ⟨p.1 + 1, by omega⟩; let m2 : Fin (n + 1) := ⟨p.1 + 2, by omega⟩
  have hm1 : p < m1 := by simp [Fin.lt_def, m1]
  have hm2 : m1 < m2 := by simp [Fin.lt_def, m1, m2]
  have hq : m2 < q := by simp only [Fin.lt_def, m2]; omega
  have hc1 :=
    TauCeti.UpperUnitriangularGroup.commutator_upperTransvection_eq hm1 hm2 (1 : K) (1 : K)
  have hc2 :=
    TauCeti.UpperUnitriangularGroup.commutator_upperTransvection_eq (hm1.trans hm2) hq (1 : K) c
  rw [mul_one] at hc1; rw [one_mul] at hc2
  have heq : TauCeti.UpperUnitriangularGroup.upperTransvection ((hm1.trans hm2).trans hq) c =
      TauCeti.UpperUnitriangularGroup.upperTransvection hpq c := rfl
  rw [← heq, ← hc2, ← hc1, secondCommutatorSubgroup_def]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    (Subgroup.mem_top _)
private def HasZeroUpTo (d : ℕ) (g : UpperUnitriangularN n K) : Prop :=
  ∀ p q : Fin (n + 1), p < q → q.1 < p.1 + d → uMat g p q = 0
private lemma mul_upperTransvection_apply_of_le_dist (g : UpperUnitriangularN n K)
    {p₀ q₀ : Fin (n + 1)} (hp₀q₀ : p₀ < q₀) (a : K) {p q : Fin (n + 1)}
    (hpq : p₀.1 + q.1 ≤ p.1 + q₀.1) :
    uMat (g * TauCeti.UpperUnitriangularGroup.upperTransvection hp₀q₀ a) p q =
      uMat g p q + if p = p₀ ∧ q = q₀ then a else 0 := by
  rw [uMat_mul]
  change (uMat g * ((TauCeti.UpperUnitriangularGroup.upperTransvection hp₀q₀ a :
    GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) p q = _
  rw [TauCeti.UpperUnitriangularGroup.coe_upperTransvection,
    TauCeti.UpperUnitriangularGroup.upperTransvectionMatrix_def, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_apply]; congr 1
  by_cases hq : q = q₀
  · subst hq; rw [Matrix.mul_single_apply_same]
    by_cases hp : p = p₀
    · subst hp; simp [uMat_diag]
    · have hne : p.1 ≠ p₀.1 := fun he ↦ hp (Fin.ext he)
      rw [uMat_lt g (by simp only [Fin.lt_def]; omega), zero_mul]; simp [hp]
  · rw [Matrix.mul_single_apply_of_ne (hbj := hq)]; simp [hq]
private lemma mem_secondCommutator_of_clearedPrefix {d : ℕ} (hd : 3 ≤ d)
    (hnext : ∀ h : UpperUnitriangularN n K, HasZeroUpTo (d + 1) h →
      h ∈ secondCommutatorSubgroup n K) (r : ℕ) : ∀ g : UpperUnitriangularN n K, HasZeroUpTo d g →
      (∀ p q : Fin (n + 1), p < q → q.1 = p.1 + d → r ≤ p.1 → uMat g p q = 0) →
      g ∈ secondCommutatorSubgroup n K := by
  induction r with
  | zero =>
      exact fun g hzg hpref ↦ hnext g fun p q hpq hlt ↦
        (Nat.lt_succ_iff_lt_or_eq.mp (show q.1 < (p.1 + d) + 1 by omega)).elim
          (hzg p q hpq) (fun heq ↦ hpref p q hpq heq (Nat.zero_le _))
  | succ r ih =>
      intro g hzg hpref
      by_cases hr : r + d < n + 1
      · let p₀ : Fin (n + 1) := ⟨r, by omega⟩; let q₀ : Fin (n + 1) := ⟨r + d, hr⟩
        have hp₀q₀ : p₀ < q₀ := by simp only [Fin.lt_def, p₀, q₀]; omega
        let c : K := uMat g p₀ q₀
        let u := TauCeti.UpperUnitriangularGroup.upperTransvection hp₀q₀ (-c)
        let g' := g * u
        have hg'z : HasZeroUpTo d g' := fun p q hpq hlt ↦ by
          rw [mul_upperTransvection_apply_of_le_dist g hp₀q₀ (-c) (by simp [p₀, q₀]; omega),
            hzg p q hpq hlt]
          have hne : ¬ (p = p₀ ∧ q = q₀) := by rintro ⟨rfl, rfl⟩; simp [p₀, q₀] at hlt
          simp [hne]
        have hg'pref : ∀ p q : Fin (n + 1), p < q → q.1 = p.1 + d → r ≤ p.1 → uMat g' p q = 0 := by
          intro p q hpq heq hle_r
          rw [mul_upperTransvection_apply_of_le_dist g hp₀q₀ (-c) (by simp [p₀, q₀]; omega)]
          by_cases hp : p.1 = r
          · have hp_eq : p = p₀ := Fin.ext hp
            have hq_eq : q = q₀ := Fin.ext (by simp [q₀, heq, hp])
            subst hp_eq hq_eq; simp [c]
          · have hne : ¬ (p = p₀ ∧ q = q₀) := by rintro ⟨rfl, _⟩; exact hp rfl
            rw [hpref p q hpq heq (by omega)]; simp [hne]
        have hu_inv : u⁻¹ ∈ secondCommutatorSubgroup n K := by
          dsimp only [u]; rw [TauCeti.UpperUnitriangularGroup.upperTransvection_inv, neg_neg]
          exact upperTransvection_mem_secondCommutator_of_dist_three hp₀q₀
            (by simp [p₀, q₀]; omega) c
        simpa [g'] using (secondCommutatorSubgroup n K).mul_mem (ih g' hg'z hg'pref) hu_inv
      · exact ih g hzg fun p q hpq heq _ ↦ hpref p q hpq heq (by have := q.2; omega)
private lemma mem_secondCommutator_of_hasZeroUpTo (k : ℕ) : ∀ g : UpperUnitriangularN n K,
      HasZeroUpTo (n + 1 - k) g → 3 ≤ n + 1 - k → g ∈ secondCommutatorSubgroup n K := by
  induction k with
  | zero =>
      intro g hzg _
      have hg1 : g = 1 := by
        ext p q hpq; have h0 := hzg p q hpq (by omega); simpa [uMat, hpq.ne] using h0
      exact hg1 ▸ (secondCommutatorSubgroup n K).one_mem
  | succ k ih =>
      exact fun g hzg hd ↦ mem_secondCommutator_of_clearedPrefix hd
        (fun h hh ↦ ih h (by rwa [show n + 1 - (k + 1) + 1 = n + 1 - k by omega] at hh) (by omega))
        (n + 1) g hzg (fun p _ _ _ hp ↦ absurd hp (not_le_of_gt p.2))
private lemma mem_ker_coordHom_iff (g : UpperUnitriangularN n K) :
    g ∈ (coordHom (n := n) (K := K)).ker ↔
      ∀ p q : Fin (n + 1), p < q → q.1 ≤ p.1 + 2 →
        ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p q = 0 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hg p q hpq hqp ↦ ?_, fun hv ↦ TwoDiagCoord.ext (funext fun i ↦
      hv ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp [Fin.lt_def]) (by dsimp; omega))
    (funext fun j ↦
      hv ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ (by simp [Fin.lt_def]) (by dsimp; omega))⟩
  have hlt : p.1 < q.1 := hpq
  rcases (show q.1 = p.1 + 1 ∨ q.1 = p.1 + 2 by omega) with h1 | h2
  · have hp_lt : p.1 < n := by omega
    let i : Fin n := ⟨p.1, hp_lt⟩
    rw [show p = ⟨i.1, by omega⟩ from Fin.ext rfl, show q = ⟨i.1 + 1, by omega⟩ from Fin.ext h1]
    exact congrFun (congrArg TwoDiagCoord.alpha hg) i
  · have hp_lt : p.1 < n - 1 := by omega
    let j : Fin (n - 1) := ⟨p.1, hp_lt⟩
    rw [show p = ⟨j.1, by omega⟩ from Fin.ext rfl, show q = ⟨j.1 + 2, by omega⟩ from Fin.ext h2]
    exact congrFun (congrArg TwoDiagCoord.beta hg) j
/-- An upper-unitriangular matrix `g ∈ N_n(K)` over an arbitrary ring `K` belongs to the second
  commutator subgroup `⁅⁅N_n(K), N_n(K)⁆, N_n(K)⁆` if and only if all entries on its first and
  second superdiagonals vanish. -/
theorem mem_secondCommutatorSubgroup_iff (g : UpperUnitriangularN n K) :
    g ∈ secondCommutatorSubgroup n K ↔ ∀ p q : Fin (n + 1), p < q → q.1 ≤ p.1 + 2 →
        ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p q = 0 := by
  refine ⟨fun hg ↦ (mem_ker_coordHom_iff g).mp (secondCommutator_le_ker_coordHom hg), fun hv ↦ ?_⟩
  by_cases hn : 2 ≤ n
  · refine mem_secondCommutator_of_hasZeroUpTo (n - 2) g ?_ (by omega)
    rw [show n + 1 - (n - 2) = 3 by omega]; exact fun p q hpq hlt ↦ hv p q hpq (by omega)
  · have hg1 : g = 1 := by ext p q hpq; simpa [hpq.ne] using hv p q hpq (by omega)
    exact hg1 ▸ (secondCommutatorSubgroup n K).one_mem
private lemma ker_coordHom_eq :
    (coordHom (n := n) (K := K)).ker = secondCommutatorSubgroup n K := by
  ext g; exact (mem_ker_coordHom_iff g).trans (mem_secondCommutatorSubgroup_iff g).symm

end SecondCommutator

/-! ### 2. The Two-Diagonal Group `TD_n(K)` and its Coordinate Group Laws -/

/-- The two-diagonal group `TD_n(K) = G_n`, defined as the quotient of `N_n(K)` by its second
  commutator subgroup `⁅⁅N_n(K), N_n(K)⁆, N_n(K)⁆`. -/
@[expose] def TwoDiagonalGroup (n : ℕ) (K : Type*) [Ring K] : Type _ :=
  UpperUnitriangularN n K ⧸ secondCommutatorSubgroup n K
/-- Group structure on `TwoDiagonalGroup n K` inherited from the normal quotient. -/
instance instGroupTwoDiagonalGroup (n : ℕ) (K : Type*) [Ring K] : Group (TwoDiagonalGroup n K) :=
  QuotientGroup.Quotient.group (secondCommutatorSubgroup n K)
/-- Inhabited instance on `TwoDiagonalGroup n K` with default element `1`. -/
instance instInhabitedTwoDiagonalGroup (n : ℕ) (K : Type*) [Ring K] :
    Inhabited (TwoDiagonalGroup n K) := ⟨1⟩
/-- The canonical quotient projection `N_n(K) →* TD_n(K)`. -/
def mkTwoDiagonal (n : ℕ) (K : Type*) [Ring K] : UpperUnitriangularN n K →* TwoDiagonalGroup n K :=
  QuotientGroup.mk' (secondCommutatorSubgroup n K)
/-- The canonical projection `mkTwoDiagonal n K` is surjective. -/
theorem mkTwoDiagonal_surjective (n : ℕ) (K : Type*) [Ring K] :
    Function.Surjective (mkTwoDiagonal n K) :=
  QuotientGroup.mk'_surjective (secondCommutatorSubgroup n K)
/-- The kernel of `mkTwoDiagonal n K` is `secondCommutatorSubgroup n K`. -/
@[simp] theorem ker_mkTwoDiagonal (n : ℕ) (K : Type*) [Ring K] :
    (mkTwoDiagonal n K).ker = secondCommutatorSubgroup n K :=
  QuotientGroup.ker_mk' (secondCommutatorSubgroup n K)

section TwoDiagonalGroupRing

variable {n : ℕ} {K : Type*} [Ring K]

private def coordDescend : TwoDiagonalGroup n K →* TwoDiagCoord n K :=
  QuotientGroup.lift (secondCommutatorSubgroup n K) coordHom
    fun _ hg ↦ secondCommutator_le_ker_coordHom hg
private lemma coordDescend_injective : Function.Injective (coordDescend (n := n) (K := K)) := by
  intro g h hgh
  induction g using QuotientGroup.induction_on with | _ x =>
  induction h using QuotientGroup.induction_on with | _ y =>
  apply QuotientGroup.eq.mpr
  rw [← ker_coordHom_eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  exact hgh
/-- First-superdiagonal coordinate `α : Fin n → K` of an element of `TwoDiagonalGroup n K`. -/
def alphaCoord (g : TwoDiagonalGroup n K) : Fin n → K := (coordDescend g).alpha
/-- Second-superdiagonal coordinate `β : Fin (n - 1) → K` of `g : TwoDiagonalGroup n K`. -/
def betaCoord (g : TwoDiagonalGroup n K) : Fin (n - 1) → K := (coordDescend g).beta
/-- Two elements of `TwoDiagonalGroup n K` are equal when their `α` and `β` coordinates agree. -/
@[ext] theorem TwoDiagonalGroup.ext {g h : TwoDiagonalGroup n K}
    (hα : alphaCoord g = alphaCoord h) (hβ : betaCoord g = betaCoord h) : g = h :=
  coordDescend_injective (TwoDiagCoord.ext hα hβ)
/-- Decidable equality on `TwoDiagonalGroup n K` induced from decidable equality on `K`. -/
instance instDecidableEqTwoDiagonalGroup [DecidableEq K] : DecidableEq (TwoDiagonalGroup n K) :=
  fun g h ↦ decidable_of_iff (alphaCoord g = alphaCoord h ∧ betaCoord g = betaCoord h)
    ⟨fun ⟨h1, h2⟩ ↦ TwoDiagonalGroup.ext h1 h2, fun heq ↦ ⟨heq ▸ rfl, heq ▸ rfl⟩⟩
@[simp] theorem alphaCoord_mkTwoDiagonal (g : UpperUnitriangularN n K) (i : Fin n) :
    alphaCoord (mkTwoDiagonal n K g) i =
      ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by rfl
@[simp] theorem betaCoord_mkTwoDiagonal (g : UpperUnitriangularN n K) (j : Fin (n - 1)) :
    betaCoord (mkTwoDiagonal n K g) j =
      ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ := by rfl
@[simp] theorem alphaCoord_one : alphaCoord (1 : TwoDiagonalGroup n K) = 0 :=
  congrArg TwoDiagCoord.alpha (map_one coordDescend)
@[simp] theorem betaCoord_one : betaCoord (1 : TwoDiagonalGroup n K) = 0 :=
  congrArg TwoDiagCoord.beta (map_one coordDescend)
@[simp] theorem alphaCoord_mul (g h : TwoDiagonalGroup n K) :
    alphaCoord (g * h) = alphaCoord g + alphaCoord h :=
  congrArg TwoDiagCoord.alpha (map_mul coordDescend g h)
theorem betaCoord_mul (g h : TwoDiagonalGroup n K) (j : Fin (n - 1)) :
    betaCoord (g * h) j = betaCoord g j + betaCoord h j +
      alphaCoord g ⟨j.1, by omega⟩ * alphaCoord h ⟨j.1 + 1, by omega⟩ :=
  congrFun (congrArg TwoDiagCoord.beta (map_mul coordDescend g h)) j
@[simp] theorem alphaCoord_inv (g : TwoDiagonalGroup n K) : alphaCoord g⁻¹ = -alphaCoord g :=
  congrArg TwoDiagCoord.alpha (map_inv coordDescend g)
theorem betaCoord_inv (g : TwoDiagonalGroup n K) (j : Fin (n - 1)) :
    betaCoord g⁻¹ j = -betaCoord g j +
      alphaCoord g ⟨j.1, by omega⟩ * alphaCoord g ⟨j.1 + 1, by omega⟩ :=
  congrFun (congrArg TwoDiagCoord.beta (map_inv coordDescend g)) j
/-- The canonical two-diagonal upper-unitriangular `(n + 1) × (n + 1)` matrix with `1` on the
  diagonal, `α` on the first superdiagonal, `β` on the second superdiagonal, and `0` elsewhere. -/
def twoDiagUnitriangularMatrix (α : Fin n → K) (β : Fin (n - 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun p q ↦
    if p = q then 1
    else if h1 : q.1 = p.1 + 1 then α ⟨p.1, by omega⟩
    else if h2 : q.1 = p.1 + 2 then β ⟨p.1, by omega⟩ else 0
/-- Unfolding identity for `twoDiagUnitriangularMatrix`. -/
theorem twoDiagUnitriangularMatrix_def (α : Fin n → K) (β : Fin (n - 1) → K) :
    twoDiagUnitriangularMatrix α β = Matrix.of fun p q ↦ if p = q then 1
      else if h1 : q.1 = p.1 + 1 then α ⟨p.1, by omega⟩
      else if h2 : q.1 = p.1 + 2 then β ⟨p.1, by omega⟩ else 0 := by rfl
@[simp] theorem twoDiagUnitriangularMatrix_apply_diag (α : Fin n → K) (β : Fin (n - 1) → K)
    (p : Fin (n + 1)) : twoDiagUnitriangularMatrix α β p p = 1 := by
  simp [twoDiagUnitriangularMatrix]
@[simp] theorem twoDiagUnitriangularMatrix_apply_superdiag_one (α : Fin n → K) (β : Fin (n - 1) → K)
    (i : Fin n) : twoDiagUnitriangularMatrix α β ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = α i := by
  have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
  simp [twoDiagUnitriangularMatrix, hne]
@[simp] theorem twoDiagUnitriangularMatrix_apply_superdiag_two (α : Fin n → K) (β : Fin (n - 1) → K)
    (j : Fin (n - 1)) :
    twoDiagUnitriangularMatrix α β ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ = β j := by
  have hne : (⟨j.1, by omega⟩ : Fin (n + 1)) ≠ ⟨j.1 + 2, by omega⟩ := by simp [Fin.ext_iff]
  simp [twoDiagUnitriangularMatrix, hne]
/-- Every `twoDiagUnitriangularMatrix α β` is upper unitriangular. -/
theorem isUpperUnitriangular_twoDiagUnitriangularMatrix (α : Fin n → K) (β : Fin (n - 1) → K) :
    (twoDiagUnitriangularMatrix α β).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun p q hqp ↦ ?_, twoDiagUnitriangularMatrix_apply_diag α β⟩
  have hlt : q.1 < p.1 := hqp; have hne : p ≠ q := hqp.ne'
  simp [twoDiagUnitriangularMatrix, hne, show q.1 ≠ p.1 + 1 by omega, show q.1 ≠ p.1 + 2 by omega]
/-- The element of `UpperUnitriangularN n K` represented by `twoDiagUnitriangularMatrix α β`. -/
noncomputable def twoDiagUnitriangular (α : Fin n → K) (β : Fin (n - 1) → K) :
    UpperUnitriangularN n K :=
  ⟨(isUpperUnitriangular_twoDiagUnitriangularMatrix α β).toGL,
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩
@[simp] theorem coe_twoDiagUnitriangular (α : Fin n → K) (β : Fin (n - 1) → K) :
    ((twoDiagUnitriangular α β : GL (Fin (n + 1)) K) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) K) = twoDiagUnitriangularMatrix α β := by
  simp [twoDiagUnitriangular]
/-- The element `g(α; β)` of `TwoDiagonalGroup n K` with superdiagonal coordinates `(α, β)`. -/
noncomputable def elem (α : Fin n → K) (β : Fin (n - 1) → K) : TwoDiagonalGroup n K :=
  mkTwoDiagonal n K (twoDiagUnitriangular α β)
/-- Unfolding identity for `elem`. -/
theorem elem_def (α : Fin n → K) (β : Fin (n - 1) → K) :
    elem α β = mkTwoDiagonal n K (twoDiagUnitriangular α β) := by rfl
@[simp]
theorem alphaCoord_elem (α : Fin n → K) (β : Fin (n - 1) → K) : alphaCoord (elem α β) = α := by
  ext i; simp [elem]
@[simp]
theorem betaCoord_elem (α : Fin n → K) (β : Fin (n - 1) → K) : betaCoord (elem α β) = β := by
  ext j; simp [elem]
@[simp] theorem elem_alphaCoord_betaCoord (g : TwoDiagonalGroup n K) :
    elem (alphaCoord g) (betaCoord g) = g :=
  TwoDiagonalGroup.ext (alphaCoord_elem _ _) (betaCoord_elem _ _)
/-- The element `g(0; 0)` is the identity of `TwoDiagonalGroup n K`. -/
@[simp] theorem elem_zero_zero : elem (0 : Fin n → K) (0 : Fin (n - 1) → K) = 1 :=
  TwoDiagonalGroup.ext (by simp) (by simp)
/-- Multiplication law in `TwoDiagonalGroup n K`: `g(α; β) * g(α'; β') = g(α + α'; j ↦ β_j + β'_j
  + α_j α'_{j+1})`. -/
theorem elem_mul_elem (α α' : Fin n → K) (β β' : Fin (n - 1) → K) : elem α β * elem α' β' =
      elem (α + α') (fun j ↦ β j + β' j + α ⟨j.1, by omega⟩ * α' ⟨j.1 + 1, by omega⟩) :=
  TwoDiagonalGroup.ext (by simp) (funext fun j ↦ by rw [betaCoord_mul]; simp)
/-- Inversion law in `TwoDiagonalGroup n K`: `g(α; β)⁻¹ = g(-α; j ↦ -β_j + α_j α_{j+1})`. -/
theorem elem_inv (α : Fin n → K) (β : Fin (n - 1) → K) :
    (elem α β)⁻¹ = elem (-α) (fun j ↦ -β j + α ⟨j.1, by omega⟩ * α ⟨j.1 + 1, by omega⟩) :=
  TwoDiagonalGroup.ext (by simp) (funext fun j ↦ by rw [betaCoord_inv]; simp)
/-- Conjugation formula in `TwoDiagonalGroup n K` over an arbitrary ring `K`. -/
theorem elem_conj_elem_ring (α α' : Fin n → K) (β β' : Fin (n - 1) → K) :
    (elem α' β')⁻¹ * elem α β * elem α' β' = elem α (fun j ↦
        β j + α ⟨j.1, by omega⟩ * α' ⟨j.1 + 1, by omega⟩ -
          α' ⟨j.1, by omega⟩ * α ⟨j.1 + 1, by omega⟩) := by
  rw [elem_inv, elem_mul_elem, elem_mul_elem]
  refine TwoDiagonalGroup.ext
    (by ext; simp only [alphaCoord_elem, Pi.add_apply, Pi.neg_apply]; abel)
    (funext fun _ ↦ by
      simp only [betaCoord_elem, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul]; abel)
/-- Any element `g(0; β)` with vanishing `α`-coordinates lies in the center of `TD_n(K)`. -/
theorem elem_zero_mem_center (β : Fin (n - 1) → K) :
    elem (0 : Fin n → K) β ∈ Subgroup.center (TwoDiagonalGroup n K) := by
  rw [Subgroup.mem_center_iff]; intro g
  rw [← elem_alphaCoord_betaCoord g, elem_mul_elem, elem_mul_elem]
  exact TwoDiagonalGroup.ext (by simp) (funext fun _ ↦ by simp [add_comm])
/-- For `2 ≤ n` over any ring `K`, `g ∈ TD_n(K)` is central if and only if `alphaCoord g = 0`. -/
theorem mem_center_iff_alphaCoord_eq_zero (hn : 2 ≤ n) (g : TwoDiagonalGroup n K) :
    g ∈ Subgroup.center (TwoDiagonalGroup n K) ↔ alphaCoord g = 0 := by
  refine ⟨fun hg ↦ ?_, fun hα ↦ ?_⟩
  · rw [Subgroup.mem_center_iff] at hg; ext i; simp only [Pi.zero_apply]
    by_cases hi : i.1 = 0
    · let α' : Fin n → K := Pi.single ⟨1, by omega⟩ 1
      have hcomm := congrFun (congrArg betaCoord (hg (elem α' 0))) ⟨0, by omega⟩
      rw [betaCoord_mul, betaCoord_mul] at hcomm
      simp only [alphaCoord_elem, betaCoord_elem, Pi.zero_apply, zero_add, add_zero] at hcomm
      have hα'0 : α' ⟨0, by omega⟩ = 0 := Pi.single_eq_of_ne (by simp [Fin.ext_iff]) 1
      have hα'1 : α' ⟨1, by omega⟩ = 1 := Pi.single_eq_same _ 1
      rw [hα'0, hα'1, zero_mul, mul_one, add_zero,
        show (⟨0, by omega⟩ : Fin n) = i from Fin.ext hi.symm] at hcomm
      simpa using hcomm.symm
    · have hi1 : i.1 - 1 + 1 = i.1 := by omega
      let α' : Fin n → K := Pi.single ⟨i.1 - 1, by omega⟩ 1
      have hcomm := congrFun (congrArg betaCoord (hg (elem α' 0))) ⟨i.1 - 1, by omega⟩
      rw [betaCoord_mul, betaCoord_mul] at hcomm
      simp only [alphaCoord_elem, betaCoord_elem, Pi.zero_apply, zero_add, add_zero] at hcomm
      have hα'0 : α' ⟨i.1 - 1, by omega⟩ = 1 := Pi.single_eq_same _ 1
      have hα'1 : α' ⟨i.1 - 1 + 1, by omega⟩ = 0 := Pi.single_eq_of_ne (by simp [Fin.ext_iff]) 1
      rw [hα'0, hα'1, one_mul, mul_zero, add_zero,
        show (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext hi1] at hcomm
      simpa using hcomm
  · rw [← elem_alphaCoord_betaCoord g, hα]; exact elem_zero_mem_center (betaCoord g)
/-- Center characterization for `2 ≤ n`: `elem α β` is central if and only if `α = 0`. -/
theorem elem_mem_center_iff (hn : 2 ≤ n) (α : Fin n → K) (β : Fin (n - 1) → K) :
    elem α β ∈ Subgroup.center (TwoDiagonalGroup n K) ↔ α = 0 := by
  rw [mem_center_iff_alphaCoord_eq_zero hn, alphaCoord_elem]

end TwoDiagonalGroupRing

/-- Coordinate bijection `((Fin n → K) × (Fin (n - 1) → K)) ≃ TwoDiagonalGroup n K`. -/
noncomputable def elemEquiv (n : ℕ) (K : Type*) [Ring K] :
    ((Fin n → K) × (Fin (n - 1) → K)) ≃ TwoDiagonalGroup n K where
  toFun p := elem p.1 p.2
  invFun g := (alphaCoord g, betaCoord g)
  left_inv p := Prod.ext (alphaCoord_elem p.1 p.2) (betaCoord_elem p.1 p.2)
  right_inv g := elem_alphaCoord_betaCoord g
@[simp] theorem elemEquiv_apply {n : ℕ} {K : Type*} [Ring K] (p : (Fin n → K) × (Fin (n - 1) → K)) :
    elemEquiv n K p = elem p.1 p.2 := by rfl
@[simp] theorem elemEquiv_symm_apply {n : ℕ} {K : Type*} [Ring K] (g : TwoDiagonalGroup n K) :
    (elemEquiv n K).symm g = (alphaCoord g, betaCoord g) := by rfl
/-- Finite type instance on `TwoDiagonalGroup n K` when `K` is finite. -/
noncomputable instance instFintypeTwoDiagonalGroup (n : ℕ) (K : Type*) [Ring K] [Fintype K] :
    Fintype (TwoDiagonalGroup n K) := Fintype.ofEquiv _ (elemEquiv n K)
/-- For `1 ≤ n` and a finite ring `K`, `Fintype.card (TwoDiagonalGroup n K) = |K|^{2n - 1}`. -/
theorem card_twoDiagonalGroup {n : ℕ} (K : Type*) [Ring K] [Fintype K] (hn : 1 ≤ n) :
    Fintype.card (TwoDiagonalGroup n K) = Fintype.card K ^ (2 * n - 1) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
      rw [Fintype.card_congr (elemEquiv (m + 1) K).symm, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add]
      congr 1; omega
/-- Conjugation formula in `TwoDiagonalGroup n K` over a commutative ring `K`: `g(α'; β')⁻¹ g(α;
  β) g(α'; β') = g(α; j ↦ β_j + α_j α'_{j+1} - α_{j+1} α'_j)`. -/
theorem elem_conj_elem {n : ℕ} {K : Type*} [CommRing K]
    (α α' : Fin n → K) (β β' : Fin (n - 1) → K) : (elem α' β')⁻¹ * elem α β * elem α' β' =
      elem α (fun j ↦ β j + α ⟨j.1, by omega⟩ * α' ⟨j.1 + 1, by omega⟩ -
          α ⟨j.1 + 1, by omega⟩ * α' ⟨j.1, by omega⟩) := by
  rw [elem_conj_elem_ring]
  exact TwoDiagonalGroup.ext (by simp) (funext fun _ ↦ by simp only [betaCoord_elem]; ring)

/-! ### 3. The Lie Algebra `𝔤_n` and its Dual Space `𝔤_n^*` -/

/-- The Lie algebra of strictly upper-triangular `(n + 1) × (n + 1)` matrices over `K`. -/
abbrev StrictlyUpperLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  TauCeti.strictUpperTriangular K (Fin (n + 1))
/-- The third lower central ideal `⁅𝔤, ⁅𝔤, 𝔤⁆⁆` of `StrictlyUpperLieAlgebra n K`. -/
def thirdLowerCentralIdeal (n : ℕ) (K : Type*) [CommRing K] :
    LieIdeal K (StrictlyUpperLieAlgebra n K) :=
  LieModule.lowerCentralSeries K (StrictlyUpperLieAlgebra n K) (StrictlyUpperLieAlgebra n K) 2
/-- Unfolding identity for `thirdLowerCentralIdeal`. -/
theorem thirdLowerCentralIdeal_def (n : ℕ) (K : Type*) [CommRing K] : thirdLowerCentralIdeal n K =
      LieModule.lowerCentralSeries K (StrictlyUpperLieAlgebra n K)
        (StrictlyUpperLieAlgebra n K) 2 := by rfl
/-- The Lie algebra `𝔤_n` of `TwoDiagonalGroup n K`, as the quotient of `StrictlyUpperLieAlgebra
  n K` by `thirdLowerCentralIdeal n K`. -/
@[expose] def TwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  StrictlyUpperLieAlgebra n K ⧸ thirdLowerCentralIdeal n K
/-- Additive group structure on `TwoDiagonalLieAlgebra n K`. -/
instance instAddCommGroupTwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    AddCommGroup (TwoDiagonalLieAlgebra n K) := LieSubmodule.Quotient.addCommGroup
/-- `K`-module structure on `TwoDiagonalLieAlgebra n K`. -/
instance instModuleTwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    Module K (TwoDiagonalLieAlgebra n K) := LieSubmodule.Quotient.module
/-- Lie ring structure on `TwoDiagonalLieAlgebra n K`. -/
instance instLieRingTwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    LieRing (TwoDiagonalLieAlgebra n K) :=
  LieSubmodule.Quotient.lieQuotientLieRing (thirdLowerCentralIdeal n K)
/-- `K`-Lie algebra structure on `TwoDiagonalLieAlgebra n K`. -/
instance instLieAlgebraTwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    LieAlgebra K (TwoDiagonalLieAlgebra n K) :=
  LieSubmodule.Quotient.lieQuotientLieAlgebra (thirdLowerCentralIdeal n K)
/-- The canonical Lie algebra quotient projection `StrictlyUpperLieAlgebra n K →ₗ⁅K⁆ 𝔤_n`. -/
def mkTwoDiagonalLie (n : ℕ) (K : Type*) [CommRing K] :
    StrictlyUpperLieAlgebra n K →ₗ⁅K⁆ TwoDiagonalLieAlgebra n K :=
  (thirdLowerCentralIdeal n K).mkQ
/-- The dual space `𝔤_n^* = \mathrm{Hom}_K(𝔤_n, K)` of `TwoDiagonalLieAlgebra n K`. -/
abbrev TwoDiagonalDual (n : ℕ) (K : Type*) [CommRing K] :=
  Module.Dual K (TwoDiagonalLieAlgebra n K)

section LieAlgebraAndDual

variable {n : ℕ} {K : Type*} [CommRing K]

private lemma lowerCentralSeries_strictlyUpper_le_filtration (k : ℕ) :
    ∀ {X : StrictlyUpperLieAlgebra n K},
      X ∈ LieModule.lowerCentralSeries K (StrictlyUpperLieAlgebra n K)
        (StrictlyUpperLieAlgebra n K) k → ∀ p q : Fin (n + 1), q.1 < p.1 + k + 1 →
        (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p q = 0 := by
  induction k with
  | zero =>
      exact fun {X} _ p q hpq ↦ TauCeti.mem_strictUpperTriangular_iff.mp X.2 p q
        (Fin.le_iff_val_le_val.mpr (by omega))
  | succ k ih =>
      intro X hX p q hpq
      let F : Submodule K (StrictlyUpperLieAlgebra n K) :=
        { carrier := {A | ∀ i j : Fin (n + 1), j.1 < i.1 + (k + 1) + 1 →
            (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j = 0}
          zero_mem' := fun _ _ _ ↦ rfl
          add_mem' := fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
          smul_mem' := fun _ _ hA i j hij ↦ by simp [hA i j hij] }
      suffices hmem : X ∈ F from hmem p q hpq
      change X ∈ (LieModule.lowerCentralSeries K (StrictlyUpperLieAlgebra n K)
        (StrictlyUpperLieAlgebra n K) (k + 1)).toSubmodule at hX
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span] at hX
      refine (Submodule.span_le.mpr ?_) hX
      rintro _ ⟨A, B, rfl⟩ i j hij
      let mA : Matrix (Fin (n + 1)) (Fin (n + 1)) K := A.1.1
      let mB : Matrix (Fin (n + 1)) (Fin (n + 1)) K := B.1.1
      change (mA * mB - mB * mA) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hB : ∀ p q : Fin (n + 1), q.1 < p.1 + k + 1 → mB p q = 0 := ih B.2
      have hA : ∀ p q : Fin (n + 1), q ≤ p → mA p q = 0 :=
        TauCeti.mem_strictUpperTriangular_iff.mp A.1.2
      have hAB : ∑ l : Fin (n + 1), mA i l * mB l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
        by_cases hil : i < l
        · have hil' : i.1 < l.1 := hil; rw [hB l j (by omega), mul_zero]
        · rw [hA i l (not_lt.mp hil), zero_mul]
      have hBA : ∑ l : Fin (n + 1), mB i l * mA l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
        by_cases hlj : l < j
        · have hlj' : l.1 < j.1 := hlj; rw [hB i l (by omega), zero_mul]
        · rw [hA l j (not_lt.mp hlj), mul_zero]
      rw [hAB, hBA, sub_zero]
private lemma single_mem_thirdLowerCentralIdeal {p q : Fin (n + 1)} (hpq : p < q)
    (hdist : p.1 + 3 ≤ q.1) (c : K) :
    (⟨Matrix.single p q c, TauCeti.single_mem_strictUpperTriangular hpq c⟩ :
      StrictlyUpperLieAlgebra n K) ∈ thirdLowerCentralIdeal n K := by
  let m1 : Fin (n + 1) := ⟨p.1 + 1, by omega⟩; let m2 : Fin (n + 1) := ⟨p.1 + 2, by omega⟩
  have hm1 : p < m1 := by simp [Fin.lt_def, m1]
  have hm2 : m1 < m2 := by simp [Fin.lt_def, m1, m2]
  have hq : m2 < q := by simp only [Fin.lt_def, m2]; omega
  let e1 : StrictlyUpperLieAlgebra n K :=
    ⟨Matrix.single p m1 1, TauCeti.single_mem_strictUpperTriangular hm1 1⟩
  let e2 : StrictlyUpperLieAlgebra n K :=
    ⟨Matrix.single m1 m2 1, TauCeti.single_mem_strictUpperTriangular hm2 1⟩
  let e3 : StrictlyUpperLieAlgebra n K :=
    ⟨Matrix.single m2 q c, TauCeti.single_mem_strictUpperTriangular hq c⟩
  have hbr : ⁅e1, ⁅e2, e3⁆⁆ =
      ⟨Matrix.single p q c, TauCeti.single_mem_strictUpperTriangular hpq c⟩ := by
    apply Subtype.ext
    change ⁅Matrix.single p m1 (1 : K), ⁅Matrix.single m1 m2 (1 : K), Matrix.single m2 q c⁆⁆ =
      Matrix.single p q c
    rw [Matrix.lie_single_single]; simp only [↓reduceIte, (hm2.trans hq).ne', sub_zero, one_mul]
    rw [Matrix.lie_single_single]; simp [hpq.ne']
  rw [← hbr, thirdLowerCentralIdeal_def, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e1)
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e2) (LieSubmodule.mem_top e3))
/-- An element `X` of `StrictlyUpperLieAlgebra n K` belongs to `thirdLowerCentralIdeal n K` if
  and only if its entries on the first and second superdiagonals vanish. -/
theorem mem_thirdLowerCentralIdeal_iff (X : StrictlyUpperLieAlgebra n K) :
    X ∈ thirdLowerCentralIdeal n K ↔ ∀ p q : Fin (n + 1), p < q → q.1 ≤ p.1 + 2 →
        (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p q = 0 := by
  refine ⟨fun hX p q _ hqp ↦ lowerCentralSeries_strictlyUpper_le_filtration 2 hX p q (by omega),
    fun hvanish ↦ ?_⟩
  let f (p q : Fin (n + 1)) : StrictlyUpperLieAlgebra n K :=
    if h : p.1 + 3 ≤ q.1 then
      ⟨Matrix.single p q ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p q),
        TauCeti.single_mem_strictUpperTriangular (by simp only [Fin.lt_def]; omega) _⟩
    else 0
  have hsum : X = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q := by
    apply Subtype.ext; ext i j
    let φ := (StrictlyUpperLieAlgebra n K).toSubmodule.subtype
    change φ X i j = φ (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q) i j
    simp_rw [map_sum φ, Matrix.sum_apply]
    by_cases hij : i.1 + 3 ≤ j.1
    · rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [φ, f, hij]
      · intro q _ hqj; simp only [φ, Submodule.coe_subtype, f]; split_ifs <;> simp [hqj]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
      · intro p _ hpi; refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp only [φ, Submodule.coe_subtype, f]; split_ifs <;> simp [hpi]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · have hX0 : φ X i j = 0 := (lt_or_ge i j).elim (fun hlt ↦ hvanish i j hlt (by omega))
        (TauCeti.mem_strictUpperTriangular_iff.mp X.2 i j)
      rw [hX0]; symm
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp only [φ, Submodule.coe_subtype, f]
      split_ifs with h
      · have hne : ¬ (p = i ∧ q = j) := by rintro ⟨rfl, rfl⟩; exact hij h
        change Matrix.single p q _ i j = 0; rw [Matrix.single_apply]; simp [hne]
      · rfl
  rw [hsum]
  refine Submodule.sum_mem (thirdLowerCentralIdeal n K).toSubmodule fun p _ ↦
    Submodule.sum_mem (thirdLowerCentralIdeal n K).toSubmodule fun q _ ↦ ?_
  dsimp only [f]; split_ifs with h
  · exact single_mem_thirdLowerCentralIdeal (by simp only [Fin.lt_def]; omega) h _
  · exact (thirdLowerCentralIdeal n K).zero_mem
/-- Strictly upper two-diagonal `(n + 1) × (n + 1)` matrix `A` with superdiagonals `(a, b)`. -/
def upperTwoDiagMatrix (a : Fin n → K) (b : Fin (n - 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun p q ↦
    if h1 : q.1 = p.1 + 1 then a ⟨p.1, by omega⟩
    else if h2 : q.1 = p.1 + 2 then b ⟨p.1, by omega⟩ else 0
/-- Unfolding identity for `upperTwoDiagMatrix`. -/
theorem upperTwoDiagMatrix_def (a : Fin n → K) (b : Fin (n - 1) → K) :
    upperTwoDiagMatrix a b = Matrix.of fun p q ↦ if h1 : q.1 = p.1 + 1 then a ⟨p.1, by omega⟩
      else if h2 : q.1 = p.1 + 2 then b ⟨p.1, by omega⟩ else 0 := by rfl
@[simp]
theorem upperTwoDiagMatrix_apply_superdiag_one (a : Fin n → K) (b : Fin (n - 1) → K) (i : Fin n) :
    upperTwoDiagMatrix a b ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = a i := by simp [upperTwoDiagMatrix]
@[simp] theorem upperTwoDiagMatrix_apply_superdiag_two (a : Fin n → K) (b : Fin (n - 1) → K)
    (j : Fin (n - 1)) :
    upperTwoDiagMatrix a b ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ = b j := by simp [upperTwoDiagMatrix]
/-- `twoDiagUnitriangularMatrix α β = 1 + upperTwoDiagMatrix α β`. -/
theorem twoDiagUnitriangularMatrix_eq_one_add (α : Fin n → K) (β : Fin (n - 1) → K) :
    twoDiagUnitriangularMatrix α β = 1 + upperTwoDiagMatrix α β := by
  ext p q; by_cases hpq : p = q
  · subst hpq; simp [twoDiagUnitriangularMatrix, upperTwoDiagMatrix]
  · simp [twoDiagUnitriangularMatrix, upperTwoDiagMatrix, hpq, Matrix.one_apply_ne hpq]
/-- Every `upperTwoDiagMatrix a b` belongs to `StrictlyUpperLieAlgebra n K`. -/
theorem upperTwoDiagMatrix_mem_strictlyUpper (a : Fin n → K) (b : Fin (n - 1) → K) :
    upperTwoDiagMatrix a b ∈ StrictlyUpperLieAlgebra n K := by
  rw [TauCeti.mem_strictUpperTriangular_iff]; intro p q hqp; have hle : q.1 ≤ p.1 := hqp
  simp [upperTwoDiagMatrix, show q.1 ≠ p.1 + 1 by omega, show q.1 ≠ p.1 + 2 by omega]
/-- The Lie algebra element `lieElem a b ∈ TwoDiagonalLieAlgebra n K` represented by
  `upperTwoDiagMatrix a b`. -/
def lieElem (a : Fin n → K) (b : Fin (n - 1) → K) : TwoDiagonalLieAlgebra n K :=
  mkTwoDiagonalLie n K ⟨upperTwoDiagMatrix a b, upperTwoDiagMatrix_mem_strictlyUpper a b⟩
/-- Unfolding identity for `lieElem`. -/
theorem lieElem_def (a : Fin n → K) (b : Fin (n - 1) → K) : lieElem a b =
      mkTwoDiagonalLie n K ⟨upperTwoDiagMatrix a b, upperTwoDiagMatrix_mem_strictlyUpper a b⟩ := by
  rfl
private def lieCoordRaw : StrictlyUpperLieAlgebra n K →ₗ[K] (Fin n → K) × (Fin (n - 1) → K) where
  toFun X :=
    (fun i ↦ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩,
      fun j ↦ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def lieCoordDescend : TwoDiagonalLieAlgebra n K →ₗ[K] (Fin n → K) × (Fin (n - 1) → K) :=
  Submodule.liftQ (thirdLowerCentralIdeal n K).toSubmodule lieCoordRaw fun X hX ↦ by
    rw [LinearMap.mem_ker]; have hv := (mem_thirdLowerCentralIdeal_iff X).mp hX
    exact Prod.ext (funext fun i ↦ hv ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp [Fin.lt_def])
        (by dsimp; omega))
      (funext fun j ↦ hv ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ (by simp [Fin.lt_def])
        (by dsimp; omega))
/-- Linear coordinate map extracting `a : Fin n → K` from `TwoDiagonalLieAlgebra n K`. -/
def aCoord : TwoDiagonalLieAlgebra n K →ₗ[K] (Fin n → K) :=
  (LinearMap.fst K (Fin n → K) (Fin (n - 1) → K)).comp lieCoordDescend
/-- Linear coordinate map extracting `b : Fin (n - 1) → K` from `TwoDiagonalLieAlgebra n K`. -/
def bCoord : TwoDiagonalLieAlgebra n K →ₗ[K] (Fin (n - 1) → K) :=
  (LinearMap.snd K (Fin n → K) (Fin (n - 1) → K)).comp lieCoordDescend
@[simp] theorem aCoord_mkTwoDiagonalLie (X : StrictlyUpperLieAlgebra n K) (i : Fin n) :
    aCoord (mkTwoDiagonalLie n K X) i =
      (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by rfl
@[simp] theorem bCoord_mkTwoDiagonalLie (X : StrictlyUpperLieAlgebra n K) (j : Fin (n - 1)) :
    bCoord (mkTwoDiagonalLie n K X) j =
      (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ := by rfl
@[simp]
theorem aCoord_lieElem (a : Fin n → K) (b : Fin (n - 1) → K) : aCoord (lieElem a b) = a := by
  ext i; simp [lieElem]
@[simp]
theorem bCoord_lieElem (a : Fin n → K) (b : Fin (n - 1) → K) : bCoord (lieElem a b) = b := by
  ext j; simp [lieElem]
/-- Two elements of `TwoDiagonalLieAlgebra n K` are equal when their `aCoord` and `bCoord` agree. -/
@[ext] theorem TwoDiagonalLieAlgebra.ext {A B : TwoDiagonalLieAlgebra n K}
    (ha : aCoord A = aCoord B) (hb : bCoord A = bCoord B) : A = B := by
  induction A using Quotient.inductionOn' with | _ X =>
  induction B using Quotient.inductionOn' with | _ Y =>
  apply (Submodule.Quotient.eq (thirdLowerCentralIdeal n K).toSubmodule).mpr
  rw [LieSubmodule.mem_toSubmodule, mem_thirdLowerCentralIdeal_iff]
  intro p q hpq hqp; have hlt : p.1 < q.1 := hpq
  rcases (show q.1 = p.1 + 1 ∨ q.1 = p.1 + 2 by omega) with h1 | h2
  · have hp_lt : p.1 < n := (by omega); let i : Fin n := ⟨p.1, hp_lt⟩
    rw [show p = ⟨i.1, by omega⟩ from Fin.ext rfl, show q = ⟨i.1 + 1, by omega⟩ from Fin.ext h1]
    exact sub_eq_zero.mpr (congrFun ha i)
  · have hp_lt : p.1 < n - 1 := (by omega); let j : Fin (n - 1) := ⟨p.1, hp_lt⟩
    rw [show p = ⟨j.1, by omega⟩ from Fin.ext rfl, show q = ⟨j.1 + 2, by omega⟩ from Fin.ext h2]
    exact sub_eq_zero.mpr (congrFun hb j)
@[simp] theorem lieElem_aCoord_bCoord (A : TwoDiagonalLieAlgebra n K) :
    lieElem (aCoord A) (bCoord A) = A :=
  TwoDiagonalLieAlgebra.ext (aCoord_lieElem _ _) (bCoord_lieElem _ _)
@[simp] theorem lieElem_zero_zero : lieElem (0 : Fin n → K) (0 : Fin (n - 1) → K) = 0 :=
  TwoDiagonalLieAlgebra.ext (by simp) (by simp)
theorem lieElem_add (a a' : Fin n → K) (b b' : Fin (n - 1) → K) :
    lieElem (a + a') (b + b') = lieElem a b + lieElem a' b' :=
  TwoDiagonalLieAlgebra.ext (by simp) (by simp)
theorem lieElem_smul (c : K) (a : Fin n → K) (b : Fin (n - 1) → K) :
    lieElem (c • a) (c • b) = c • lieElem a b :=
  TwoDiagonalLieAlgebra.ext (by simp) (by simp)
private lemma strictUpper_mul_apply_superdiag_one (X Y : StrictlyUpperLieAlgebra n K) (i : Fin n) :
    ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K))
      ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : k.1 ≤ i.1
  · rw [TauCeti.mem_strictUpperTriangular_iff.mp X.2 _ k
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega)), zero_mul]
  · rw [TauCeti.mem_strictUpperTriangular_iff.mp Y.2 k _
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega)), mul_zero]
private lemma strictUpper_mul_apply_superdiag_two (X Y : StrictlyUpperLieAlgebra n K)
    (j : Fin (n - 1)) :
    ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K))
      ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ =
      (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ *
        (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.1 + 1, by omega⟩ : Fin (n + 1))]
  · intro k _ hk
    by_cases hjk : k.1 ≤ j.1
    · rw [TauCeti.mem_strictUpperTriangular_iff.mp X.2 _ k
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega)), zero_mul]
    · have hne : k.1 ≠ j.1 + 1 := fun he ↦ hk (Fin.ext he)
      rw [TauCeti.mem_strictUpperTriangular_iff.mp Y.2 k _
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega)), mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Lie bracket formula in `TwoDiagonalLieAlgebra n K`: `⁅lieElem a b, lieElem a' b'⁆ = lieElem 0
  (j ↦ a_j a'_{j+1} - a_{j+1} a'_j)`. -/
theorem lie_lieElem (a a' : Fin n → K) (b b' : Fin (n - 1) → K) : ⁅lieElem a b, lieElem a' b'⁆ =
      lieElem 0 (fun j ↦ a ⟨j.1, by omega⟩ * a' ⟨j.1 + 1, by omega⟩ -
          a ⟨j.1 + 1, by omega⟩ * a' ⟨j.1, by omega⟩) := by
  rw [lieElem_def, lieElem_def, ← LieHom.map_lie]
  refine TwoDiagonalLieAlgebra.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · rw [aCoord_mkTwoDiagonalLie, aCoord_lieElem, Pi.zero_apply]
    change (upperTwoDiagMatrix a b * upperTwoDiagMatrix a' b' -
      upperTwoDiagMatrix a' b' * upperTwoDiagMatrix a b) _ _ = 0
    rw [Matrix.sub_apply,
      strictUpper_mul_apply_superdiag_one ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a b⟩
        ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a' b'⟩ i,
      strictUpper_mul_apply_superdiag_one ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a' b'⟩
        ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a b⟩ i, sub_zero]
  · rw [bCoord_mkTwoDiagonalLie, bCoord_lieElem]
    change (upperTwoDiagMatrix a b * upperTwoDiagMatrix a' b' -
      upperTwoDiagMatrix a' b' * upperTwoDiagMatrix a b) _ _ = _
    rw [Matrix.sub_apply,
      strictUpper_mul_apply_superdiag_two ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a b⟩
        ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a' b'⟩ j,
      strictUpper_mul_apply_superdiag_two ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a' b'⟩
        ⟨_, upperTwoDiagMatrix_mem_strictlyUpper a b⟩ j]
    simp only [upperTwoDiagMatrix, Matrix.of_apply, ↓reduceDIte]; ring
/-- Strictly lower two-diagonal `(n + 1) × (n + 1)` matrix `F` with subdiagonals `(x, y)`. -/
def lowerTwoDiagMatrix (x : Fin n → K) (y : Fin (n - 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun p q ↦
    if h1 : p.1 = q.1 + 1 then x ⟨q.1, by omega⟩
    else if h2 : p.1 = q.1 + 2 then y ⟨q.1, by omega⟩ else 0
/-- Unfolding identity for `lowerTwoDiagMatrix`. -/
theorem lowerTwoDiagMatrix_def (x : Fin n → K) (y : Fin (n - 1) → K) :
    lowerTwoDiagMatrix x y = Matrix.of fun p q ↦ if h1 : p.1 = q.1 + 1 then x ⟨q.1, by omega⟩
      else if h2 : p.1 = q.1 + 2 then y ⟨q.1, by omega⟩ else 0 := by rfl
/-- `lowerTwoDiagMatrix x y` is the transpose of `upperTwoDiagMatrix x y`. -/
theorem lowerTwoDiagMatrix_eq_transpose (x : Fin n → K) (y : Fin (n - 1) → K) :
    lowerTwoDiagMatrix x y = (upperTwoDiagMatrix x y)ᵀ := by
  ext p q; simp [lowerTwoDiagMatrix, upperTwoDiagMatrix]
private lemma trace_subdiag_shift_mul (s : ℕ) (v : Fin (n + 1 - s) → K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix.trace (Matrix.of (fun p q : Fin (n + 1) ↦
        if h : p.1 = q.1 + s then v ⟨q.1, by omega⟩ else 0) * M) =
      ∑ k : Fin (n + 1 - s), v k * M ⟨k.1, by omega⟩ ⟨k.1 + s, by omega⟩ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hcol : ∀ q : Fin (n + 1),
      (∑ p : Fin (n + 1), (if h : p.1 = q.1 + s then v ⟨q.1, by omega⟩ else 0) * M q p) =
        if hq : q.1 < n + 1 - s then v ⟨q.1, hq⟩ * M q ⟨q.1 + s, by omega⟩ else 0 := fun q ↦ by
    by_cases hq : q.1 < n + 1 - s
    · simp only [hq, ↓reduceDIte]; rw [Finset.sum_eq_single (⟨q.1 + s, by omega⟩ : Fin (n + 1))]
      · simp
      · intro p _ hp; simp [show p.1 ≠ q.1 + s from fun he ↦ hp (Fin.ext he)]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [hq, ↓reduceDIte]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [show p.1 ≠ q.1 + s by omega]
  simp_rw [hcol]; symm
  refine Finset.sum_bij_ne_zero (fun (k : Fin (n + 1 - s)) _ _ ↦ (⟨k.1, by omega⟩ : Fin (n + 1)))
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun q _ hq ↦ ?_) (fun k _ _ ↦ by simp [k.2])
  have hlt : q.1 < n + 1 - s := by by_contra hnot; simp [hnot] at hq
  exact ⟨⟨q.1, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hq, rfl⟩
/-- Trace formula for `lowerTwoDiagMatrix x y` paired against an `(n + 1) × (n + 1)` matrix `M`. -/
theorem trace_lowerTwoDiagMatrix_mul (x : Fin n → K) (y : Fin (n - 1) → K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix.trace (lowerTwoDiagMatrix x y * M) =
      (∑ i : Fin n, x i * M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
        ∑ j : Fin (n - 1), y j * M ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ := by
  have hsplit : lowerTwoDiagMatrix x y =
      Matrix.of (fun p q : Fin (n + 1) ↦ if h : p.1 = q.1 + 1 then x ⟨q.1, by omega⟩ else 0) +
      Matrix.of (fun p q : Fin (n + 1) ↦ if h : p.1 = q.1 + 2 then y ⟨q.1, by omega⟩ else 0) := by
    ext p q; simp only [lowerTwoDiagMatrix, Matrix.add_apply, Matrix.of_apply]
    by_cases h1 : p.1 = q.1 + 1 <;> simp [h1]
  rw [hsplit, Matrix.add_mul, Matrix.trace_add,
    trace_subdiag_shift_mul 1 (fun i : Fin (n + 1 - 1) ↦ x ⟨i.1, by omega⟩) M,
    trace_subdiag_shift_mul 2 (fun j : Fin (n + 1 - 2) ↦ y ⟨j.1, by omega⟩) M]
  congr 1
/-- Trace pairing of `lowerTwoDiagMatrix x y` with `upperTwoDiagMatrix a b`. -/
@[simp]
theorem trace_lowerTwoDiagMatrix_mul_upperTwoDiagMatrix (x a : Fin n → K) (y b : Fin (n - 1) → K) :
    Matrix.trace (lowerTwoDiagMatrix x y * upperTwoDiagMatrix a b) =
      (∑ i : Fin n, x i * a i) + ∑ j : Fin (n - 1), y j * b j := by
  rw [trace_lowerTwoDiagMatrix_mul]; simp
/-- Trace pairing of `lowerTwoDiagMatrix x y` with `twoDiagUnitriangularMatrix α β`. -/
@[simp] theorem trace_lowerTwoDiagMatrix_mul_twoDiagUnitriangularMatrix
    (x α : Fin n → K) (y β : Fin (n - 1) → K) :
    Matrix.trace (lowerTwoDiagMatrix x y * twoDiagUnitriangularMatrix α β) =
      (∑ i : Fin n, x i * α i) + ∑ j : Fin (n - 1), y j * β j := by
  rw [trace_lowerTwoDiagMatrix_mul]; simp
private def tracePairingRaw (x : Fin n → K) (y : Fin (n - 1) → K) :
    StrictlyUpperLieAlgebra n K →ₗ[K] K where
  toFun X := Matrix.trace (lowerTwoDiagMatrix x y * (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K))
  map_add' X Y := by
    change Matrix.trace (lowerTwoDiagMatrix x y * ((X : Matrix _ _ K) + (Y : Matrix _ _ K))) = _
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    change Matrix.trace (lowerTwoDiagMatrix x y * (c • (X : Matrix _ _ K))) = _
    rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
/-- The element `dualElem x y ∈ TwoDiagonalDual n K` induced via the matrix trace pairing `A ↦
  \mathrm{tr}(lowerTwoDiagMatrix x y · A)` on `StrictlyUpperLieAlgebra n K`. -/
def dualElem (x : Fin n → K) (y : Fin (n - 1) → K) : TwoDiagonalDual n K :=
  Submodule.liftQ (thirdLowerCentralIdeal n K).toSubmodule (tracePairingRaw x y) fun X hX ↦ by
    rw [LinearMap.mem_ker]
    change Matrix.trace (lowerTwoDiagMatrix x y * (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) = 0
    rw [trace_lowerTwoDiagMatrix_mul]; have hv := (mem_thirdLowerCentralIdeal_iff X).mp hX
    rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [hv ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp [Fin.lt_def])
            (by dsimp; omega), mul_zero],
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hv ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ (by simp [Fin.lt_def])
          (by dsimp; omega), mul_zero], add_zero]
/-- Evaluation of `dualElem x y` on `lieElem a b` via the trace pairing formula. -/
@[simp] theorem dualElem_apply_lieElem (x a : Fin n → K) (y b : Fin (n - 1) → K) :
    dualElem x y (lieElem a b) = (∑ i : Fin n, x i * a i) + ∑ j : Fin (n - 1), y j * b j :=
  trace_lowerTwoDiagMatrix_mul_upperTwoDiagMatrix x a y b
/-- Linear coordinate map extracting `x : Fin n → K` from `TwoDiagonalDual n K`. -/
def xCoord : TwoDiagonalDual n K →ₗ[K] (Fin n → K) where
  toFun F i := F (lieElem (Pi.single i 1) 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Linear coordinate map extracting `y : Fin (n - 1) → K` from `TwoDiagonalDual n K`. -/
def yCoord : TwoDiagonalDual n K →ₗ[K] (Fin (n - 1) → K) where
  toFun F j := F (lieElem 0 (Pi.single j 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp]
theorem xCoord_dualElem (x : Fin n → K) (y : Fin (n - 1) → K) : xCoord (dualElem x y) = x := by
  ext i; change dualElem x y (lieElem (Pi.single i 1) 0) = x i
  rw [dualElem_apply_lieElem, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
@[simp]
theorem yCoord_dualElem (x : Fin n → K) (y : Fin (n - 1) → K) : yCoord (dualElem x y) = y := by
  ext j; change dualElem x y (lieElem 0 (Pi.single j 1)) = y j
  rw [dualElem_apply_lieElem]; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
private lemma lieElem_eq_sum_single (a : Fin n → K) (b : Fin (n - 1) → K) :
    lieElem a b = (∑ i : Fin n, a i • lieElem (Pi.single i 1) 0) +
      ∑ j : Fin (n - 1), b j • lieElem 0 (Pi.single j 1) := by
  refine TwoDiagonalLieAlgebra.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [map_add, map_sum, map_smul, aCoord_lieElem, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · simp only [map_add, map_sum, map_smul, bCoord_lieElem, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
@[simp]
theorem dualElem_xCoord_yCoord (F : TwoDiagonalDual n K) : dualElem (xCoord F) (yCoord F) = F := by
  ext A; rw [← lieElem_aCoord_bCoord A, dualElem_apply_lieElem]
  conv_rhs => rw [lieElem_eq_sum_single (aCoord A) (bCoord A)]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
/-- Two functionals in `TwoDiagonalDual n K` are equal when their `xCoord` and `yCoord` agree. -/
theorem TwoDiagonalDual.ext_coord {F G : TwoDiagonalDual n K}
    (hx : xCoord F = xCoord G) (hy : yCoord F = yCoord G) : F = G := by
  rw [← dualElem_xCoord_yCoord F, ← dualElem_xCoord_yCoord G, hx, hy]
@[simp] theorem dualElem_zero_zero : dualElem (0 : Fin n → K) (0 : Fin (n - 1) → K) = 0 := by
  ext A; rw [← lieElem_aCoord_bCoord A, dualElem_apply_lieElem]; simp

end LieAlgebraAndDual

/-- `K`-linear coordinate equivalence `((Fin n → K) × (Fin (n - 1) → K)) ≃ₗ[K] 𝔤_n`. -/
def lieElemEquiv (n : ℕ) (K : Type*) [CommRing K] :
    ((Fin n → K) × (Fin (n - 1) → K)) ≃ₗ[K] TwoDiagonalLieAlgebra n K where
  toFun p := lieElem p.1 p.2
  invFun A := (aCoord A, bCoord A)
  map_add' p q := lieElem_add p.1 q.1 p.2 q.2
  map_smul' c p := lieElem_smul c p.1 p.2
  left_inv p := Prod.ext (aCoord_lieElem p.1 p.2) (bCoord_lieElem p.1 p.2)
  right_inv A := lieElem_aCoord_bCoord A
@[simp] theorem lieElemEquiv_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : (Fin n → K) × (Fin (n - 1) → K)) : lieElemEquiv n K p = lieElem p.1 p.2 := by rfl
@[simp] theorem lieElemEquiv_symm_apply {n : ℕ} {K : Type*} [CommRing K]
    (A : TwoDiagonalLieAlgebra n K) : (lieElemEquiv n K).symm A = (aCoord A, bCoord A) := by rfl
/-- `TwoDiagonalLieAlgebra n K` is a free `K`-module. -/
instance instModuleFreeTwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    Module.Free K (TwoDiagonalLieAlgebra n K) := Module.Free.of_equiv (lieElemEquiv n K)
/-- `TwoDiagonalLieAlgebra n K` is a finite `K`-module. -/
instance instModuleFiniteTwoDiagonalLieAlgebra (n : ℕ) (K : Type*) [CommRing K] :
    Module.Finite K (TwoDiagonalLieAlgebra n K) := Module.Finite.equiv (lieElemEquiv n K)
/-- For `1 ≤ n` over a nontrivial commutative ring `K`, `finrank K 𝔤_n = 2 * n - 1`. -/
theorem finrank_twoDiagonalLieAlgebra {n : ℕ} (K : Type*) [CommRing K] [Nontrivial K]
    (hn : 1 ≤ n) : Module.finrank K (TwoDiagonalLieAlgebra n K) = 2 * n - 1 := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
      rw [(lieElemEquiv (m + 1) K).symm.finrank_eq, Module.finrank_prod,
        Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
      omega
/-- `K`-linear coordinate equivalence `((Fin n → K) × (Fin (n - 1) → K)) ≃ₗ[K] 𝔤_n^*`. -/
def dualElemEquiv (n : ℕ) (K : Type*) [CommRing K] :
    ((Fin n → K) × (Fin (n - 1) → K)) ≃ₗ[K] TwoDiagonalDual n K where
  toFun p := dualElem p.1 p.2
  invFun F := (xCoord F, yCoord F)
  map_add' _ _ := TwoDiagonalDual.ext_coord (by simp) (by simp)
  map_smul' _ _ := TwoDiagonalDual.ext_coord (by simp) (by simp)
  left_inv p := Prod.ext (xCoord_dualElem p.1 p.2) (yCoord_dualElem p.1 p.2)
  right_inv F := dualElem_xCoord_yCoord F
@[simp] theorem dualElemEquiv_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : (Fin n → K) × (Fin (n - 1) → K)) : dualElemEquiv n K p = dualElem p.1 p.2 := by rfl
@[simp] theorem dualElemEquiv_symm_apply {n : ℕ} {K : Type*} [CommRing K]
    (F : TwoDiagonalDual n K) : (dualElemEquiv n K).symm F = (xCoord F, yCoord F) := by rfl
/-- For `1 ≤ n` over a nontrivial commutative ring `K`, `finrank K 𝔤_n^* = 2 * n - 1`. -/
theorem finrank_twoDiagonalDual {n : ℕ} (K : Type*) [CommRing K] [Nontrivial K] (hn : 1 ≤ n) :
    Module.finrank K (TwoDiagonalDual n K) = 2 * n - 1 := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
      rw [(dualElemEquiv (m + 1) K).symm.finrank_eq, Module.finrank_prod,
        Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
      omega

/-! ### 4. Adjoint and Coadjoint Representations -/

section AdjointHelpers

variable {n : ℕ} {K : Type*} [CommRing K]

private lemma upper_mul_strict_vanish {d : ℕ} {U X V : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular)
    (hX : ∀ p q : Fin (n + 1), q.1 ≤ p.1 + d → X p q = 0) :
    ∀ p q : Fin (n + 1), q.1 ≤ p.1 + d → (U * X * V) p q = 0 := by
  have hUX : ∀ p k : Fin (n + 1), k.1 ≤ p.1 + d → (U * X) p k = 0 := fun p k hpk ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlp : l < p
    · rw [hU hlp, zero_mul]
    · have hpl : p.1 ≤ l.1 := not_lt.mp hlp; rw [hX l k (by omega), mul_zero]
  intro p q hpq; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hqk : q < k
  · rw [hV hqk, mul_zero]
  · have hkq : k.1 ≤ q.1 := not_lt.mp hqk; rw [hUX p k (by omega), zero_mul]
/-- Matrix conjugation `g X g⁻¹` by `g ∈ UpperUnitriangularN n K` preserves
  `StrictlyUpperLieAlgebra n K`. -/
theorem conj_mem_strictlyUpper (g : UpperUnitriangularN n K) (X : StrictlyUpperLieAlgebra n K) :
    ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      ((g⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ∈
      StrictlyUpperLieAlgebra n K := by
  rw [TauCeti.mem_strictUpperTriangular_iff]; intro p q hqp
  exact upper_mul_strict_vanish (d := 0) (TauCeti.UpperUnitriangularGroup.isUpperTriangular g)
    (TauCeti.UpperUnitriangularGroup.isUpperTriangular g⁻¹)
    (fun a b hab ↦ TauCeti.mem_strictUpperTriangular_iff.mp X.2 a b
      (Fin.le_iff_val_le_val.mpr (by omega)))
    p q (by have : q.1 ≤ p.1 := hqp; omega)
private def strictUpperConjLinear (g : UpperUnitriangularN n K) :
    StrictlyUpperLieAlgebra n K →ₗ[K] StrictlyUpperLieAlgebra n K where
  toFun X := ⟨uMat g * (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * uMat g⁻¹,
    conj_mem_strictlyUpper g X⟩
  map_add' X Y := Subtype.ext <| by
    change uMat g * ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) +
      (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) * uMat g⁻¹ = _
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := Subtype.ext <| by
    change uMat g * (c • (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) * uMat g⁻¹ = _; simp
private def upperAdjointRep :
    Representation K (UpperUnitriangularN n K) (TwoDiagonalLieAlgebra n K) where
  toFun g := Submodule.mapQ (thirdLowerCentralIdeal n K).toSubmodule
      (thirdLowerCentralIdeal n K).toSubmodule (strictUpperConjLinear g) fun X hX ↦ by
    rw [Submodule.mem_comap, LieSubmodule.mem_toSubmodule, mem_thirdLowerCentralIdeal_iff]
    have hv := (mem_thirdLowerCentralIdeal_iff X).mp hX; intro p q _ hqp
    exact upper_mul_strict_vanish (d := 2) (TauCeti.UpperUnitriangularGroup.isUpperTriangular g)
      (TauCeti.UpperUnitriangularGroup.isUpperTriangular g⁻¹)
      (fun a b hab ↦ (lt_or_ge a b).elim (fun hlt ↦ hv a b hlt hab)
        (TauCeti.mem_strictUpperTriangular_iff.mp X.2 a b)) p q hqp
  map_one' := by
    apply Submodule.linearMap_qext; ext X : 1
    change mkTwoDiagonalLie n K (strictUpperConjLinear 1 X) = mkTwoDiagonalLie n K X
    congr 1; apply Subtype.ext
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = _; simp
  map_mul' g h := by
    apply Submodule.linearMap_qext; ext X : 1
    change mkTwoDiagonalLie n K (strictUpperConjLinear (g * h) X) =
      mkTwoDiagonalLie n K (strictUpperConjLinear g (strictUpperConjLinear h X))
    congr 1; apply Subtype.ext
    change uMat (g * h) * (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * uMat (g * h)⁻¹ =
      uMat g * (uMat h * (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * uMat h⁻¹) * uMat g⁻¹
    rw [uMat_mul, _root_.mul_inv_rev, uMat_mul]; simp only [Matrix.mul_assoc]
private lemma upperAdjoint_apply_superdiag (g : UpperUnitriangularN n K)
    (X : StrictlyUpperLieAlgebra n K) : upperAdjointRep g (mkTwoDiagonalLie n K X) = lieElem
        (fun i ↦ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
        (fun j ↦ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1, by omega⟩ ⟨j.1 + 2, by omega⟩ +
            uMat g ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ *
              (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ -
            uMat g ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ *
              (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩) := by
  have hsub1 : ∀ h : UpperUnitriangularN n K, uMat h - 1 ∈ StrictlyUpperLieAlgebra n K := by
    intro h; rw [TauCeti.mem_strictUpperTriangular_iff]; intro p q hqp
    rcases hqp.lt_or_eq with hlt | rfl
    · simp [uMat_lt h hlt, Matrix.one_apply_ne hlt.ne']
    · simp [uMat_diag]
  let U : StrictlyUpperLieAlgebra n K := ⟨uMat g - 1, hsub1 g⟩
  let V : StrictlyUpperLieAlgebra n K := ⟨uMat g⁻¹ - 1, hsub1 g⁻¹⟩
  have hV_super : ∀ i : Fin n,
      V.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = -uMat g ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
    intro i; have h0 := unitriangular_mul_superdiag_one g⁻¹ g i; rw [inv_mul_cancel] at h0
    have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [show uMat (1 : UpperUnitriangularN n K) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = 0 from
      Matrix.one_apply_ne hne] at h0
    change uMat g⁻¹ _ _ - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) _ _ = _
    rw [Matrix.one_apply_ne hne, sub_zero]; exact eq_neg_of_add_eq_zero_left h0.symm
  have hexpand : uMat g * X.1 * uMat g⁻¹ = X.1 + U.1 * X.1 + X.1 * V.1 + (U.1 * X.1) * V.1 := by
    rw [show uMat g = 1 + U.1 by simp [U], show uMat g⁻¹ = 1 + V.1 by simp [V]]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
  let UX : StrictlyUpperLieAlgebra n K := ⟨U.1 * X.1, TauCeti.mul_mem_strictUpperTriangular U.2 X.2⟩
  change mkTwoDiagonalLie n K (strictUpperConjLinear g X) = _
  refine TwoDiagonalLieAlgebra.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · rw [aCoord_mkTwoDiagonalLie, aCoord_lieElem]
    change (uMat g * X.1 * uMat g⁻¹) _ _ = _; rw [hexpand]; simp only [Matrix.add_apply]
    rw [strictUpper_mul_apply_superdiag_one U X i, strictUpper_mul_apply_superdiag_one X V i,
      strictUpper_mul_apply_superdiag_one UX V i]; simp
  · rw [bCoord_mkTwoDiagonalLie, bCoord_lieElem]
    change (uMat g * X.1 * uMat g⁻¹) _ _ = _; rw [hexpand]; simp only [Matrix.add_apply]
    have hUX0 : (UX : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
        0 := strictUpper_mul_apply_superdiag_one U X ⟨j.1, by omega⟩
    rw [strictUpper_mul_apply_superdiag_two U X j, strictUpper_mul_apply_superdiag_two X V j,
      strictUpper_mul_apply_superdiag_two UX V j, hUX0, zero_mul, add_zero]
    have hv_j : V.1 ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ =
        -uMat g ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ := hV_super ⟨j.1 + 1, by omega⟩
    have hne : (⟨j.1, by omega⟩ : Fin (n + 1)) ≠ ⟨j.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hU1 : U.1 ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
        uMat g ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by simp [U, Matrix.one_apply_ne hne]
    rw [hv_j, hU1]; ring

end AdjointHelpers

/-- The genuine adjoint representation of `TwoDiagonalGroup n K` on `TwoDiagonalLieAlgebra n K`,
  induced from matrix conjugation `X ↦ g X g⁻¹` on `UpperUnitriangularN n K`. -/
def adjointRep (n : ℕ) (K : Type*) [CommRing K] :
    Representation K (TwoDiagonalGroup n K) (TwoDiagonalLieAlgebra n K) :=
  QuotientGroup.lift (secondCommutatorSubgroup n K) (upperAdjointRep (n := n) (K := K))
    fun g hg ↦ by
      rw [MonoidHom.mem_ker]; apply LinearMap.ext; intro A
      induction A using Quotient.inductionOn' with | _ X =>
      change upperAdjointRep g (mkTwoDiagonalLie n K X) = mkTwoDiagonalLie n K X
      rw [upperAdjoint_apply_superdiag]; have hv := (mem_secondCommutatorSubgroup_iff g).mp hg
      refine TwoDiagonalLieAlgebra.ext (by ext; simp) (funext fun j ↦ ?_)
      rw [bCoord_lieElem, bCoord_mkTwoDiagonalLie]; dsimp only [uMat]
      rw [hv ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp [Fin.lt_def]) (by dsimp; omega),
        hv ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ (by simp [Fin.lt_def]) (by dsimp; omega)]; ring
/-- The genuine coadjoint representation of `TwoDiagonalGroup n K` on `TwoDiagonalDual n K`,
  defined as the contragredient `(coadjointRep g F) A = F (adjointRep g⁻¹ A)`. -/
def coadjointRep (n : ℕ) (K : Type*) [CommRing K] :
    Representation K (TwoDiagonalGroup n K) (TwoDiagonalDual n K) := (adjointRep n K).dual

section AdjointAndCoadjointLemmas

variable {n : ℕ} {K : Type*} [CommRing K]

/-- On quotient classes from `UpperUnitriangularN n K`, `adjointRep` acts by `g X g⁻¹`. -/
theorem adjointRep_mkTwoDiagonal_mkTwoDiagonalLie (g : UpperUnitriangularN n K)
    (X : StrictlyUpperLieAlgebra n K) :
    adjointRep n K (mkTwoDiagonal n K g) (mkTwoDiagonalLie n K X) =
      mkTwoDiagonalLie n K ⟨((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
        X * ((g⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
        conj_mem_strictlyUpper g X⟩ := by rfl
/-- Explicit formula for the adjoint action of `elem α β` on `lieElem a b`. -/
@[simp] theorem adjointRep_elem_lieElem (α a : Fin n → K) (β b : Fin (n - 1) → K) :
    adjointRep n K (elem α β) (lieElem a b) = lieElem a (fun j ↦
        b j + α ⟨j.1, by omega⟩ * a ⟨j.1 + 1, by omega⟩ -
          α ⟨j.1 + 1, by omega⟩ * a ⟨j.1, by omega⟩) := by
  change upperAdjointRep (twoDiagUnitriangular α β)
    (mkTwoDiagonalLie n K ⟨upperTwoDiagMatrix a b, upperTwoDiagMatrix_mem_strictlyUpper a b⟩) = _
  rw [upperAdjoint_apply_superdiag]
  refine TwoDiagonalLieAlgebra.ext (by ext i; simp) (funext fun j ↦ ?_)
  simp [uMat, twoDiagUnitriangularMatrix, upperTwoDiagMatrix, Fin.ext_iff]
/-- The first-superdiagonal coordinate `aCoord` is invariant under `adjointRep`. -/
@[simp] theorem aCoord_adjointRep (g : TwoDiagonalGroup n K) (A : TwoDiagonalLieAlgebra n K) :
    aCoord (adjointRep n K g A) = aCoord A := by
  rw [← elem_alphaCoord_betaCoord g, ← lieElem_aCoord_bCoord A, adjointRep_elem_lieElem]; simp
/-- The adjoint action of `elem α β` does not depend on `β`. -/
theorem adjointRep_elem_eq_zero_beta (α : Fin n → K) (β : Fin (n - 1) → K) :
    adjointRep n K (elem α β) = adjointRep n K (elem α 0) := by
  apply LinearMap.ext; intro A
  rw [← lieElem_aCoord_bCoord A, adjointRep_elem_lieElem, adjointRep_elem_lieElem]
/-- The `n × (n - 1)` matrix `S(a)` governing the adjoint shift `b' = b + α ᵥ* S(a)`. -/
def adjointMatrixS (a : Fin n → K) : Matrix (Fin n) (Fin (n - 1)) K :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then a ⟨j.1 + 1, by omega⟩ else if i.1 = j.1 + 1 then -a ⟨j.1, by omega⟩ else 0
/-- Unfolding identity for `adjointMatrixS`. -/
theorem adjointMatrixS_def (a : Fin n → K) : adjointMatrixS a = Matrix.of fun i j ↦
      if i.1 = j.1 then a ⟨j.1 + 1, by omega⟩
      else if i.1 = j.1 + 1 then -a ⟨j.1, by omega⟩ else 0 := by rfl
/-- Matrix `S` formulation: `bCoord (adjointRep (elem α β) (lieElem a b)) = b + α ᵥ* S(a)`. -/
theorem bCoord_adjointRep_elem_eq_vecMul (α a : Fin n → K) (β b : Fin (n - 1) → K) :
    bCoord (adjointRep n K (elem α β) (lieElem a b)) = b + α ᵥ* adjointMatrixS a := by
  ext j; rw [adjointRep_elem_lieElem, bCoord_lieElem, Pi.add_apply, Matrix.vecMul, dotProduct]
  let i₀ : Fin n := ⟨j.1, by omega⟩; let i₁ : Fin n := ⟨j.1 + 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by simp [i₀, i₁, Fin.ext_iff])]
    simp only [adjointMatrixS, i₀, i₁, Matrix.of_apply, ↓reduceIte,
      show j.1 + 1 ≠ j.1 by omega, mul_neg]; ring
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [adjointMatrixS, show i.1 ≠ j.1 from fun he ↦ hi.1 (Fin.ext he),
      show i.1 ≠ j.1 + 1 from fun he ↦ hi.2 (Fin.ext he)]
/-- Defining evaluation identity: `(coadjointRep g F) A = F (adjointRep g⁻¹ A)`. -/
@[simp] theorem coadjointRep_apply (g : TwoDiagonalGroup n K) (F : TwoDiagonalDual n K)
    (A : TwoDiagonalLieAlgebra n K) : coadjointRep n K g F A = F (adjointRep n K g⁻¹ A) := by rfl
/-- The coadjoint action of `elem α β` does not depend on `β`. -/
theorem coadjointRep_elem_eq_zero_beta (α : Fin n → K) (β : Fin (n - 1) → K) :
    coadjointRep n K (elem α β) = coadjointRep n K (elem α 0) := by
  ext F A; simp only [coadjointRep_apply, elem_inv]
  rw [DFunLike.congr_fun (adjointRep_elem_eq_zero_beta (-α)
      (fun j ↦ -β j + α ⟨j.1, by omega⟩ * α ⟨j.1 + 1, by omega⟩)) A,
    DFunLike.congr_fun (adjointRep_elem_eq_zero_beta (-α)
      (fun j ↦ -(0 : Fin (n - 1) → K) j + α ⟨j.1, by omega⟩ * α ⟨j.1 + 1, by omega⟩)) A]
/-- Coordinate shift in the coadjoint action on `x`-coordinates. -/
def coadjointXShift (α : Fin n → K) (y : Fin (n - 1) → K) (i : Fin n) : K :=
  (if h1 : 0 < i.1 then α ⟨i.1 - 1, by omega⟩ * y ⟨i.1 - 1, by omega⟩ else 0) -
    (if h2 : i.1 + 1 < n then α ⟨i.1 + 1, by omega⟩ * y ⟨i.1, by omega⟩ else 0)
/-- Unfolding identity for `coadjointXShift`. -/
theorem coadjointXShift_def (α : Fin n → K) (y : Fin (n - 1) → K) (i : Fin n) :
    coadjointXShift α y i =
      (if h1 : 0 < i.1 then α ⟨i.1 - 1, by omega⟩ * y ⟨i.1 - 1, by omega⟩ else 0) -
        (if h2 : i.1 + 1 < n then α ⟨i.1 + 1, by omega⟩ * y ⟨i.1, by omega⟩ else 0) := by rfl
/-- Explicit coadjoint action of `(elem α β)⁻¹` on `dualElem x y`. -/
@[simp] theorem coadjointRep_inv_elem_dualElem (α x : Fin n → K) (β y : Fin (n - 1) → K) :
    coadjointRep n K (elem α β)⁻¹ (dualElem x y) =
      dualElem (fun i ↦ x i + coadjointXShift α y i) y := by
  refine TwoDiagonalDual.ext_coord (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · rw [xCoord_dualElem]; let e_i : Fin n → K := Pi.single i 1
    change dualElem x y (adjointRep n K (elem α β)⁻¹⁻¹ (lieElem e_i 0)) = _
    rw [inv_inv, adjointRep_elem_lieElem, dualElem_apply_lieElem,
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [e_i, Pi.single_eq_of_ne hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    have hei : e_i i = 1 := Pi.single_eq_same i 1; rw [hei, mul_one]
    have hy_sum : (∑ j : Fin (n - 1), y j *
        ((0 : Fin (n - 1) → K) j + α ⟨j.1, by omega⟩ * e_i ⟨j.1 + 1, by omega⟩ -
          α ⟨j.1 + 1, by omega⟩ * e_i ⟨j.1, by omega⟩)) =
        (∑ j : Fin (n - 1), y j * (α ⟨j.1, by omega⟩ * e_i ⟨j.1 + 1, by omega⟩)) -
        ∑ j : Fin (n - 1), y j * (α ⟨j.1 + 1, by omega⟩ * e_i ⟨j.1, by omega⟩) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
    rw [hy_sum, coadjointXShift_def]; congr 1; congr 1
    · by_cases h1 : 0 < i.1
      · simp only [h1, ↓reduceDIte]; rw [Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin (n - 1))]
        · rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]
          simp only [e_i, Pi.single_eq_same]; ring
        · intro j _ hj; have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i := fun he ↦
            hj (Fin.ext (by have := congrArg Fin.val he; dsimp at this ⊢; omega))
          simp only [e_i, Pi.single_eq_of_ne hne]; ring
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [h1, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i := fun he ↦ by
          have := congrArg Fin.val he; dsimp at this; omega
        simp only [e_i, Pi.single_eq_of_ne hne]; ring
    · by_cases h2 : i.1 + 1 < n
      · simp only [h2, ↓reduceDIte]; rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (n - 1))]
        · rw [show (⟨i.1, by omega⟩ : Fin n) = i from rfl]; simp only [e_i, Pi.single_eq_same]; ring
        · intro j _ hj; have hne : (⟨j.1, by omega⟩ : Fin n) ≠ i := fun he ↦
            hj (Fin.ext (by have := congrArg Fin.val he; dsimp at this ⊢; omega))
          simp only [e_i, Pi.single_eq_of_ne hne]; ring
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [h2, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (⟨j.1, by omega⟩ : Fin n) ≠ i := fun he ↦ by
          have := congrArg Fin.val he; dsimp at this; omega
        simp only [e_i, Pi.single_eq_of_ne hne]; ring
  · rw [yCoord_dualElem]
    change dualElem x y (adjointRep n K (elem α β)⁻¹⁻¹ (lieElem 0 (Pi.single j 1))) = y j
    rw [inv_inv, adjointRep_elem_lieElem]; simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero]
    exact congrFun (yCoord_dualElem x y) j
/-- Explicit coadjoint action of `elem α β` on `dualElem x y`. -/
@[simp] theorem coadjointRep_elem_dualElem (α x : Fin n → K) (β y : Fin (n - 1) → K) :
    coadjointRep n K (elem α β) (dualElem x y) =
      dualElem (fun i ↦ x i - coadjointXShift α y i) y := by
  have h : elem α β = (elem (-α) (fun j ↦ -β j + α ⟨j.1, by omega⟩ * α ⟨j.1 + 1, by omega⟩))⁻¹ := by
    rw [← elem_inv, inv_inv]
  rw [h, coadjointRep_inv_elem_dualElem]; congr 1; ext i
  simp only [coadjointXShift_def, Pi.neg_apply, neg_mul]; split_ifs <;> ring
/-- The second-subdiagonal coordinate `yCoord` is invariant under `coadjointRep`. -/
@[simp] theorem yCoord_coadjointRep (g : TwoDiagonalGroup n K) (F : TwoDiagonalDual n K) :
    yCoord (coadjointRep n K g F) = yCoord F := by
  conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← dualElem_xCoord_yCoord F]
  rw [coadjointRep_elem_dualElem, yCoord_dualElem]
/-- First equation of the coadjoint action system (for `2 ≤ n`): `x'_0 = x_0 - α_1 y_0`. -/
theorem xCoord_coadjointRep_inv_elem_zero (hn : 2 ≤ n) (α x : Fin n → K) (β y : Fin (n - 1) → K) :
    xCoord (coadjointRep n K (elem α β)⁻¹ (dualElem x y)) ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ - α ⟨1, by omega⟩ * y ⟨0, by omega⟩ := by
  rw [coadjointRep_inv_elem_dualElem, xCoord_dualElem]
  simp only [coadjointXShift_def, Nat.lt_irrefl, show 0 + 1 < n by omega, ↓reduceDIte]; ring
/-- Interior coadjoint equations: `x'_i = x_i + α_{i-1} y_{i-1} - α_{i+1} y_i`. -/
theorem xCoord_coadjointRep_inv_elem_interior (α x : Fin n → K) (β y : Fin (n - 1) → K)
    {i : Fin n} (hi0 : 0 < i.1) (hin : i.1 + 1 < n) :
    xCoord (coadjointRep n K (elem α β)⁻¹ (dualElem x y)) i =
      x i + α ⟨i.1 - 1, by omega⟩ * y ⟨i.1 - 1, by omega⟩ -
        α ⟨i.1 + 1, by omega⟩ * y ⟨i.1, by omega⟩ := by
  rw [coadjointRep_inv_elem_dualElem, xCoord_dualElem]
  simp only [coadjointXShift_def, hi0, hin, ↓reduceDIte]; ring
/-- Last equation (for `2 ≤ n`): `x'_{n-1} = x_{n-1} + α_{n-2} y_{n-2}`. -/
theorem xCoord_coadjointRep_inv_elem_last (hn : 2 ≤ n) (α x : Fin n → K) (β y : Fin (n - 1) → K) :
    xCoord (coadjointRep n K (elem α β)⁻¹ (dualElem x y)) ⟨n - 1, by omega⟩ =
      x ⟨n - 1, by omega⟩ + α ⟨n - 2, by omega⟩ * y ⟨n - 2, by omega⟩ := by
  rw [coadjointRep_inv_elem_dualElem, xCoord_dualElem]
  have h1_lt : 0 < (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp; omega
  have h2_lt : ¬ (⟨n - 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
  simp only [coadjointXShift_def, h1_lt, h2_lt, ↓reduceDIte, sub_zero]
  rw [show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
    show (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
/-- The skew-symmetric tridiagonal `n × n` matrix `T(y)` governing `x' = x + α ᵥ* T(y)`. -/
def coadjointMatrixT (y : Fin (n - 1) → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k i ↦
    if h1 : i.1 = k.1 + 1 then y ⟨k.1, by omega⟩
    else if h2 : k.1 = i.1 + 1 then -y ⟨i.1, by omega⟩ else 0
/-- Unfolding identity for `coadjointMatrixT`. -/
theorem coadjointMatrixT_def (y : Fin (n - 1) → K) : coadjointMatrixT y = Matrix.of fun k i ↦
      if h1 : i.1 = k.1 + 1 then y ⟨k.1, by omega⟩
      else if h2 : k.1 = i.1 + 1 then -y ⟨i.1, by omega⟩ else 0 := by rfl
/-- `coadjointMatrixT y` is skew-symmetric: `(coadjointMatrixT y)ᵀ = -coadjointMatrixT y`. -/
theorem transpose_coadjointMatrixT (y : Fin (n - 1) → K) :
    (coadjointMatrixT y)ᵀ = -coadjointMatrixT y := by
  ext i k; simp only [Matrix.transpose_apply, Matrix.neg_apply, coadjointMatrixT, Matrix.of_apply]
  split_ifs <;> first | omega | simp
/-- Matrix `T` formulation of the coadjoint action on `xCoord`. -/
theorem xCoord_coadjointRep_inv_elem_eq_vecMul (α x : Fin n → K) (β y : Fin (n - 1) → K) :
    xCoord (coadjointRep n K (elem α β)⁻¹ (dualElem x y)) = x + α ᵥ* coadjointMatrixT y := by
  ext i; rw [coadjointRep_inv_elem_dualElem, xCoord_dualElem, Pi.add_apply, Matrix.vecMul,
    dotProduct, coadjointXShift_def]; congr 1
  have hterm : ∀ k : Fin n, α k * coadjointMatrixT y k i =
      (if h1 : i.1 = k.1 + 1 then α k * y ⟨k.1, by omega⟩ else 0) -
        (if h2 : k.1 = i.1 + 1 then α k * y ⟨i.1, by omega⟩ else 0) := fun k ↦ by
    simp only [coadjointMatrixT, Matrix.of_apply]; split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
  · by_cases h1 : 0 < i.1
    · simp only [h1, ↓reduceDIte]; let k₀ : Fin n := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk₀ : i.1 = k₀.1 + 1 := by dsimp [k₀]; omega
        split_ifs; rfl
      · intro k _ hk; have hne : i.1 ≠ k.1 + 1 := fun he ↦ hk (Fin.ext (by dsimp [k₀]; omega))
        simp only [hne, ↓reduceDIte]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [h1, ↓reduceDIte]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [show i.1 ≠ k.1 + 1 by omega]
  · by_cases h2 : i.1 + 1 < n
    · simp only [h2, ↓reduceDIte]; let k₁ : Fin n := ⟨i.1 + 1, h2⟩
      rw [Finset.sum_eq_single k₁]
      · have hk₁ : k₁.1 = i.1 + 1 := rfl; simp only [hk₁, ↓reduceDIte]; rfl
      · intro k _ hk; simp only [show k.1 ≠ i.1 + 1 from fun he ↦ hk (Fin.ext he), ↓reduceDIte]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [h2, ↓reduceDIte]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ i.1 + 1 by omega]

end AdjointAndCoadjointLemmas

/-! ### 5. Block Projection Homomorphism Attached to an Ordered Partition -/

section BlockProjection

variable {n : ℕ} {K : Type*} [Ring K]

/-- Embedding the `j`-th second-superdiagonal index of block `r` of `P : Composition n`. -/
def blockBetaIndex (P : Composition n) (r : Fin P.length) (j : Fin (P.blocksFun r - 1)) :
    Fin (n - 1) :=
  ⟨P.sizeUpTo r + j.1, by
    have hbound : P.sizeUpTo (r.1 + 1) ≤ n :=
      (P.monotone_sizeUpTo (Nat.succ_le_of_lt r.2)).trans_eq P.sizeUpTo_length
    have := P.sizeUpTo_succ' r; have := j.2; omega⟩
@[simp] theorem coe_blockBetaIndex (P : Composition n) (r : Fin P.length)
    (j : Fin (P.blocksFun r - 1)) : (blockBetaIndex P r j : ℕ) = P.sizeUpTo r + j.1 := by rfl
/-- Block projection homomorphism `TD_n(K) →* ∀ r : Fin P.length, TD_{P.blocksFun r}(K)`. -/
noncomputable def blockProjHom (P : Composition n) :
    TwoDiagonalGroup n K →* ∀ r : Fin P.length, TwoDiagonalGroup (P.blocksFun r) K where
  toFun g r :=
    elem (fun i ↦ alphaCoord g (P.embedding r i)) (fun j ↦ betaCoord g (blockBetaIndex P r j))
  map_one' := funext fun _ ↦ by simp only [alphaCoord_one, betaCoord_one]; exact elem_zero_zero
  map_mul' g h := funext fun r ↦ by
    simp only [Pi.mul_apply]; rw [elem_mul_elem]
    refine TwoDiagonalGroup.ext (by ext; simp) (funext fun j ↦ ?_)
    simp only [betaCoord_elem, betaCoord_mul]
    rw [show (⟨(blockBetaIndex P r j).1, by omega⟩ : Fin n) = P.embedding r ⟨j.1, by omega⟩
          from Fin.ext (by simp),
        show (⟨(blockBetaIndex P r j).1 + 1, by omega⟩ : Fin n) = P.embedding r ⟨j.1 + 1, by omega⟩
          from Fin.ext (by simp [Nat.add_assoc])]
@[simp]
theorem blockProjHom_apply (P : Composition n) (g : TwoDiagonalGroup n K) (r : Fin P.length) :
    blockProjHom P g r = elem (fun i ↦ alphaCoord g (P.embedding r i))
      (fun j ↦ betaCoord g (blockBetaIndex P r j)) := by rfl
/-- Evaluating `alphaCoord` on `blockProjHom P g r` extracts the block slice `P.embedding r`. -/
theorem alphaCoord_blockProjHom (P : Composition n) (g : TwoDiagonalGroup n K) (r : Fin P.length)
    (i : Fin (P.blocksFun r)) :
    alphaCoord (blockProjHom P g r) i = alphaCoord g (P.embedding r i) := by simp
/-- Evaluating `betaCoord` on `blockProjHom P g r` extracts the block slice `blockBetaIndex`. -/
theorem betaCoord_blockProjHom (P : Composition n) (g : TwoDiagonalGroup n K) (r : Fin P.length)
    (j : Fin (P.blocksFun r - 1)) :
    betaCoord (blockProjHom P g r) j = betaCoord g (blockBetaIndex P r j) := by simp
private def liftBetaAux (P : Composition n)
    (w : ∀ r : Fin P.length, TwoDiagonalGroup (P.blocksFun r) K)
    (p : Σ r : Fin P.length, Fin (P.blocksFun r)) : K :=
  if h : p.2.1 + 1 < P.blocksFun p.1 then betaCoord (w p.1) ⟨p.2.1, by omega⟩ else 0
/-- For any `P : Composition n` and any ring `K`, `blockProjHom P` is surjective. -/
theorem blockProjHom_surjective (P : Composition n) :
    Function.Surjective (blockProjHom (K := K) P) := by
  intro w
  let α : Fin n → K := fun k ↦ alphaCoord (w (P.blocksFinEquiv.symm k).1)
    (P.blocksFinEquiv.symm k).2
  let β : Fin (n - 1) → K := fun j ↦ liftBetaAux P w (P.blocksFinEquiv.symm ⟨j.1, by omega⟩)
  refine ⟨elem α β, funext fun r ↦ TwoDiagonalGroup.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
  · rw [alphaCoord_blockProjHom, alphaCoord_elem]; dsimp only [α]
    rw [show P.blocksFinEquiv.symm (P.embedding r i) = ⟨r, i⟩
      from P.blocksFinEquiv.symm_apply_apply ⟨r, i⟩]
  · rw [betaCoord_blockProjHom, betaCoord_elem]; dsimp only [β]
    have hp : P.blocksFinEquiv.symm ⟨(blockBetaIndex P r j).1, by omega⟩ =
        ⟨r, ⟨j.1, by omega⟩⟩ := by
      rw [show (⟨(blockBetaIndex P r j).1, by omega⟩ : Fin n) =
            P.blocksFinEquiv ⟨r, ⟨j.1, by omega⟩⟩
          from Fin.ext (by simp [Composition.blocksFinEquiv]), P.blocksFinEquiv.symm_apply_apply]
    rw [hp]; simp [liftBetaAux, show j.1 + 1 < P.blocksFun r by omega]
private lemma not_mem_boundaries_iff_exists_blockBetaIndex (P : Composition n) (j : Fin (n - 1)) :
    (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ (compositionEquiv n P).boundaries ↔
      ∃ (r : Fin P.length) (j' : Fin (P.blocksFun r - 1)), blockBetaIndex P r j' = j := by
  have hmem_iff : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries ↔
      ∃ s : Fin (P.length + 1), P.sizeUpTo s.1 = j.1 + 1 := by
    simp [compositionEquiv, Composition.boundaries, Composition.boundary, Fin.ext_iff]
  rw [hmem_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · let k₀ : Fin n := ⟨j.1, by omega⟩
    let r : Fin P.length := P.index k₀
    have hle : P.sizeUpTo r.1 ≤ j.1 := P.sizeUpTo_index_le k₀
    have hlt_raw : k₀.1 < P.sizeUpTo r.succ := P.lt_sizeUpTo_index_succ k₀
    rw [Fin.val_succ] at hlt_raw
    have hlt : j.1 < P.sizeUpTo (r.1 + 1) := hlt_raw
    have hne : P.sizeUpTo (r.1 + 1) ≠ j.1 + 1 := fun he ↦ hnot ⟨⟨r.1 + 1, by omega⟩, he⟩
    have hsucc : P.sizeUpTo (r.1 + 1) = P.sizeUpTo r.1 + P.blocksFun r := P.sizeUpTo_succ' r
    exact ⟨r, ⟨j.1 - P.sizeUpTo r.1, by omega⟩, Fin.ext (by dsimp [blockBetaIndex]; omega)⟩
  · rintro ⟨r, j', rfl⟩ ⟨s, hs⟩
    have hsucc : P.sizeUpTo (r.1 + 1) = P.sizeUpTo r.1 + P.blocksFun r := P.sizeUpTo_succ' r
    have hj' : j'.1 < P.blocksFun r - 1 := j'.2
    have hidx : (blockBetaIndex P r j').1 = P.sizeUpTo r.1 + j'.1 := rfl
    rw [hidx] at hs
    rcases le_or_gt s.1 r.1 with hsr | hrs
    · have hmono : P.sizeUpTo s.1 ≤ P.sizeUpTo r.1 := P.monotone_sizeUpTo hsr
      omega
    · have hmono : P.sizeUpTo (r.1 + 1) ≤ P.sizeUpTo s.1 := P.monotone_sizeUpTo (by omega)
      omega
/-- Exact characterization of `(blockProjHom P).ker`: `g ∈ ker` iff `alphaCoord g = 0` and every
  `j` with `betaCoord g j ≠ 0` satisfies `j + 1 ∈ P.boundaries`. -/
theorem mem_ker_blockProjHom_iff (P : Composition n) (g : TwoDiagonalGroup n K) :
    g ∈ (blockProjHom (K := K) P).ker ↔
      alphaCoord g = 0 ∧
        ∀ j : Fin (n - 1), betaCoord g j ≠ 0 →
          (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hg ↦ ⟨?_, fun j hβ ↦ ?_⟩, fun ⟨hα, hβ⟩ ↦ funext fun r ↦ ?_⟩
  · ext k
    rw [← P.embedding_comp_inv k, ← alphaCoord_blockProjHom P g (P.index k) (P.invEmbedding k),
      congrFun hg]; simp
  · by_contra hnot
    obtain ⟨r, j', rfl⟩ := (not_mem_boundaries_iff_exists_blockBetaIndex P j).mp hnot
    apply hβ; rw [← betaCoord_blockProjHom P g r j', congrFun hg]; simp
  · simp only [Pi.one_apply]
    refine TwoDiagonalGroup.ext (funext fun i ↦ by rw [alphaCoord_blockProjHom, hα]; simp)
      (funext fun j' ↦ ?_)
    rw [betaCoord_blockProjHom, betaCoord_one, Pi.zero_apply]
    by_contra hne
    exact (not_mem_boundaries_iff_exists_blockBetaIndex P (blockBetaIndex P r j')).mpr
      ⟨r, j', rfl⟩ (hβ _ hne)
/-- Subgroup set formulation of `(blockProjHom P).ker`. -/
theorem ker_blockProjHom_eq (P : Composition n) :
    ((blockProjHom (K := K) P).ker : Set (TwoDiagonalGroup n K)) =
      {g | alphaCoord g = 0 ∧
        ∀ j : Fin (n - 1), betaCoord g j ≠ 0 →
          (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries} := by
  ext g; exact mem_ker_blockProjHom_iff P g
/-- The kernel of `blockProjHom P` is a central subgroup of `TwoDiagonalGroup n K`. -/
theorem ker_blockProjHom_le_center (P : Composition n) :
    (blockProjHom (K := K) P).ker ≤ Subgroup.center (TwoDiagonalGroup n K) := fun g hg ↦ by
  rw [← elem_alphaCoord_betaCoord g, ((mem_ker_blockProjHom_iff P g).mp hg).1]
  exact elem_zero_mem_center (betaCoord g)

end BlockProjection

end Papers.arxiv_2507_03769
