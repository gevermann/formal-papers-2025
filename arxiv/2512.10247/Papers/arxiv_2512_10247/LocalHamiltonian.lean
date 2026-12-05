module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometrically Local Hamiltonians and Counterexamples (`arXiv:2512.10247`, Section 2 & App. B)

This module defines `D`-dimensional cubic lattice geometry, geometrically local `q`-body
Hamiltonians of interaction diameter `< R` (eq. `eq:localHam`, Section 2), their spatial
truncations `H_r`, and explicit counterexamples documenting the `r = 0` and `R ≥ 3` boundary
conditions of Lemma `lem:LRbounds` (`main.tex:626–632`) in Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`).

## Main definitions

* `Lattice`, `manhattanDist`, `setDiam`, `withinRadius`: `D`-dimensional lattice `[L]^D` with
  Manhattan geometry.
* `siteDegreeBound`, `lrBranching`, `lrConstant`: explicit geometric constants
  `Z₀(R, D) = 2^{(2R - 1)^D}`, `ζ(R, q, D) = q Z₀`, and `c(R, q, D) = 8 ζ`.
* `LocalHamiltonian`, `LocalHamiltonian.ham`, `LocalHamiltonian.truncatedHam`,
  `LocalHamiltonian.IsSupportedOn`: `q`-body, diameter-`< R` geometrically local Hamiltonian
  (eq. `eq:localHam`) and its radius-`r` spatial truncation `H_r`.

## Main results

* `card_manhattanBall_le`, `card_subsets_containing_le`, `card_subsets_intersecting_le`:
  combinatorial neighborhood bounds on `[L]^D`.
* `counterexample_literal_LRbounds_zero`, `counterexample_literal_LRbounds_diam3`: explicit
  counterexamples documenting the `r = 0` and `R ≥ 3` discrepancies in `main.tex:629`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator
open Matrix MeasureTheory

section LatticeGeometry

/-- The `D`-dimensional finite cubic lattice `Λ = [L]^D` (`main.tex:307`). -/
abbrev Lattice (D L : ℕ) : Type := Fin D → Fin L

/-- Manhattan (`ℓ¹`) distance on `Lattice D L`. -/
def manhattanDist {D L : ℕ} (x y : Lattice D L) : ℕ :=
  ∑ d : Fin D, Int.natAbs ((x d : ℤ) - (y d : ℤ))

/-- Manhattan distance is reflexive (`d(x, x) = 0`). -/
@[simp]
theorem manhattanDist_self {D L : ℕ} (x : Lattice D L) : manhattanDist x x = 0 := by
  simp [manhattanDist]

/-- Manhattan distance is symmetric. -/
theorem manhattanDist_comm {D L : ℕ} (x y : Lattice D L) :
    manhattanDist x y = manhattanDist y x := by
  unfold manhattanDist
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for Manhattan distance. -/
theorem manhattanDist_triangle {D L : ℕ} (x y z : Lattice D L) :
    manhattanDist x z ≤ manhattanDist x y + manhattanDist y z := by
  unfold manhattanDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have h : (x d : ℤ) - (z d : ℤ) = ((x d : ℤ) - (y d : ℤ)) + ((y d : ℤ) - (z d : ℤ)) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

/-- Manhattan diameter `diam(S) = max_{x, y ∈ S} d(x, y)` of a finite lattice subset. -/
def setDiam {D L : ℕ} (S : Finset (Lattice D L)) : ℕ :=
  (S ×ˢ S).sup fun p ↦ manhattanDist p.1 p.2

/-- Any two points in `S` lie within `setDiam S` of each other. -/
theorem manhattanDist_le_setDiam {D L : ℕ} {S : Finset (Lattice D L)}
    {x y : Lattice D L} (hx : x ∈ S) (hy : y ∈ S) :
    manhattanDist x y ≤ setDiam S := by
  unfold setDiam
  exact Finset.le_sup (f := fun p : Lattice D L × Lattice D L ↦ manhattanDist p.1 p.2)
    (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)

/-- `setDiam S ≤ k` iff every pair of sites in `S` lies at Manhattan distance at most `k`. -/
theorem setDiam_le_iff {D L : ℕ} {S : Finset (Lattice D L)} {k : ℕ} :
    setDiam S ≤ k ↔ ∀ x ∈ S, ∀ y ∈ S, manhattanDist x y ≤ k := by
  simp only [setDiam, Finset.sup_le_iff, Finset.mem_product, Prod.forall]
  exact ⟨fun h x hx y hy ↦ h x y ⟨hx, hy⟩, fun h x y ⟨hx, hy⟩ ↦ h x hx y hy⟩

/-- Predicate expressing that every site of `S` lies within Manhattan distance `r` of `A_supp`. -/
def withinRadius {D L : ℕ} (r : ℕ) (A_supp S : Finset (Lattice D L)) : Prop :=
  ∀ x ∈ S, ∃ y ∈ A_supp, manhattanDist x y ≤ r

/-- Characterization of `withinRadius r A_supp S`. -/
theorem withinRadius_iff {D L : ℕ} (r : ℕ) (A_supp S : Finset (Lattice D L)) :
    withinRadius r A_supp S ↔ ∀ x ∈ S, ∃ y ∈ A_supp, manhattanDist x y ≤ r := by
  rfl

/-- Decidability of `withinRadius`. -/
instance instDecidableWithinRadius {D L : ℕ} (r : ℕ) (A_supp S : Finset (Lattice D L)) :
    Decidable (withinRadius r A_supp S) :=
  decidable_of_iff (∀ x ∈ S, ∃ y ∈ A_supp, manhattanDist x y ≤ r) (withinRadius_iff r A_supp S).symm

/-- Upper bound on the cardinality of an open Manhattan ball of radius `R ≥ 1`:
`|{y ∈ Λ | d(x, y) < R}| ≤ (2 R - 1)^D`. -/
theorem card_manhattanBall_le {D L R : ℕ} (hR : 1 ≤ R) (x : Lattice D L) :
    (Finset.univ.filter fun y : Lattice D L ↦ manhattanDist x y < R).card ≤ (2 * R - 1) ^ D := by
  set B := Finset.univ.filter fun y : Lattice D L ↦ manhattanDist x y < R
  have hpos : 0 < 2 * R - 1 := by omega
  let encode : B → (Fin D → Fin (2 * R - 1)) := fun y d ↦
    ⟨((y.1 d : ℤ) - (x d : ℤ) + ((R - 1 : ℕ) : ℤ)).toNat, by
      have hy : manhattanDist x y.1 < R := (Finset.mem_filter.mp y.2).2
      have hd : Int.natAbs ((x d : ℤ) - (y.1 d : ℤ)) ≤ manhattanDist x y.1 :=
        Finset.single_le_sum (f := fun i : Fin D ↦ Int.natAbs ((x i : ℤ) - (y.1 i : ℤ)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
      omega⟩
  have hinj : Function.Injective encode := by
    intro y₁ y₂ h
    apply Subtype.ext
    funext d
    have hval := congrArg Fin.val (congrFun h d)
    simp only [encode] at hval
    have hy₁ : manhattanDist x y₁.1 < R := (Finset.mem_filter.mp y₁.2).2
    have hy₂ : manhattanDist x y₂.1 < R := (Finset.mem_filter.mp y₂.2).2
    have hd₁ : Int.natAbs ((x d : ℤ) - (y₁.1 d : ℤ)) ≤ manhattanDist x y₁.1 :=
      Finset.single_le_sum (f := fun i : Fin D ↦ Int.natAbs ((x i : ℤ) - (y₁.1 i : ℤ)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
    have hd₂ : Int.natAbs ((x d : ℤ) - (y₂.1 d : ℤ)) ≤ manhattanDist x y₂.1 :=
      Finset.single_le_sum (f := fun i : Fin D ↦ Int.natAbs ((x i : ℤ) - (y₂.1 i : ℤ)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
    exact Fin.ext (by omega)
  have hcard : Fintype.card B ≤ Fintype.card (Fin D → Fin (2 * R - 1)) :=
    Fintype.card_le_of_injective encode hinj
  simpa [Fintype.card_coe] using hcard

/-- Geometric site-degree bound `Z₀(R, D) = 2 ^ ((2 R - 1) ^ D)`. -/
def siteDegreeBound (R D : ℕ) : ℕ :=
  2 ^ ((2 * R - 1) ^ D)

/-- Geometric interaction neighborhood bound `ζ(R, q, D) = q * Z₀(R, D)`. -/
def lrBranching (R q D : ℕ) : ℕ :=
  q * siteDegreeBound R D

/-- Defining formula for `lrBranching`. -/
theorem lrBranching_eq (R q D : ℕ) : lrBranching R q D = q * siteDegreeBound R D := by
  rfl

/-- Explicit Lieb–Robinson constant `c(R, q, D) = 8 q · 2^{(2R - 1)^D}` depending only on
`R, q, D`. -/
def lrConstant (R q D : ℕ) : ℝ :=
  8 * (lrBranching R q D : ℝ)

/-- Defining formula for `lrConstant`. -/
theorem lrConstant_eq (R q D : ℕ) : lrConstant R q D = 8 * (lrBranching R q D : ℝ) := by
  rfl

/-- `siteDegreeBound R D` is always strictly positive. -/
theorem siteDegreeBound_pos (R D : ℕ) : 0 < siteDegreeBound R D :=
  Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))

/-- `lrBranching R q D` is positive whenever `1 ≤ q`. -/
theorem lrBranching_pos {R q D : ℕ} (hq : 1 ≤ q) : 0 < lrBranching R q D :=
  Nat.mul_pos (by omega) (siteDegreeBound_pos R D)

/-- `lrConstant R q D` is strictly positive whenever `1 ≤ q`. -/
theorem lrConstant_pos {R q D : ℕ} (hq : 1 ≤ q) : 0 < lrConstant R q D := by
  rw [lrConstant_eq]
  have := lrBranching_pos (R := R) (D := D) hq
  positivity

/-- The number of subsets `S ⊆ Λ` containing `x` with `setDiam S < R` is at most
`siteDegreeBound R D`. -/
theorem card_subsets_containing_le {D L R : ℕ} (hR : 1 ≤ R) (x : Lattice D L) :
    (Finset.univ.filter fun S : Finset (Lattice D L) ↦ x ∈ S ∧ setDiam S < R).card ≤
      siteDegreeBound R D := by
  set ball := Finset.univ.filter fun y : Lattice D L ↦ manhattanDist x y < R
  have hsub : (Finset.univ.filter fun S : Finset (Lattice D L) ↦ x ∈ S ∧ setDiam S < R) ⊆
      ball.powerset := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_powerset]
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      lt_of_le_of_lt (manhattanDist_le_setDiam hS.2.1 hy) hS.2.2⟩
  calc
    (Finset.univ.filter fun S : Finset (Lattice D L) ↦ x ∈ S ∧ setDiam S < R).card
      ≤ ball.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ ball.card := Finset.card_powerset ball
    _ ≤ 2 ^ ((2 * R - 1) ^ D) := Nat.pow_le_pow_right (by norm_num) (card_manhattanBall_le hR x)

/-- The number of subsets `Z ⊆ Λ` intersecting `S` with `setDiam Z < R` is at most
`S.card * siteDegreeBound R D`. -/
theorem card_subsets_intersecting_le {D L R : ℕ} (hR : 1 ≤ R) (S : Finset (Lattice D L)) :
    (Finset.univ.filter fun Z : Finset (Lattice D L) ↦ ¬Disjoint Z S ∧ setDiam Z < R).card ≤
      S.card * siteDegreeBound R D := by
  have hsub : (Finset.univ.filter fun Z : Finset (Lattice D L) ↦ ¬Disjoint Z S ∧ setDiam Z < R) ⊆
      S.biUnion (fun x ↦ Finset.univ.filter fun Z : Finset (Lattice D L) ↦
        x ∈ Z ∧ setDiam Z < R) := by
    intro Z hZ
    rw [Finset.mem_filter] at hZ
    rw [Finset.not_disjoint_iff] at hZ
    obtain ⟨⟨x, hxZ, hxS⟩, hdiam⟩ := hZ.2
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hxZ, hdiam⟩⟩
  calc
    (Finset.univ.filter fun Z : Finset (Lattice D L) ↦ ¬Disjoint Z S ∧ setDiam Z < R).card
      ≤ (S.biUnion fun x ↦ Finset.univ.filter fun Z ↦ x ∈ Z ∧ setDiam Z < R).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (Finset.univ.filter fun Z : Finset (Lattice D L) ↦
          x ∈ Z ∧ setDiam Z < R).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, siteDegreeBound R D :=
        Finset.sum_le_sum fun x _ ↦ card_subsets_containing_le hR x
    _ = S.card * siteDegreeBound R D := by simp

end LatticeGeometry

section LocalHamiltonianDef

/-- A geometrically local `q`-body Hamiltonian of interaction diameter `< R` on the `D`-dimensional
lattice `Λ = [L]^D` (eq. `eq:localHam`, `main.tex:308–311`). -/
structure LocalHamiltonian (D L R q : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Local interaction term `h_S` supported on subset `S ⊆ Λ`. -/
  term : Finset (Lattice D L) → Matrix ι ι ℂ
  /-- Every local term is Hermitian. -/
  isHermitian : ∀ S, (term S).IsHermitian
  /-- Every local term has `ℓ²` operator norm at most `1`. -/
  norm_le_one : ∀ S, ‖term S‖ ≤ 1
  /-- Terms supported on disjoint subsets commute: `[h_S, h_{S'}] = 0`. -/
  comm_disjoint : ∀ S S', Disjoint S S' → term S * term S' = term S' * term S
  /-- Interaction body bound: `h_S = 0` whenever `|S| > q`. -/
  eq_zero_of_card_gt : ∀ S, q < S.card → term S = 0
  /-- Interaction range bound: `h_S = 0` whenever `diam(S) ≥ R`. -/
  eq_zero_of_diam_ge : ∀ S, R ≤ setDiam S → term S = 0

variable {D L R q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Full local Hamiltonian `H = ∑_{S ⊆ Λ} h_S` (eq. `eq:localHam`). -/
def LocalHamiltonian.ham (H : LocalHamiltonian D L R q ι) : Matrix ι ι ℂ :=
  ∑ S : Finset (Lattice D L), H.term S

/-- Defining sum formula for `LocalHamiltonian.ham`. -/
theorem LocalHamiltonian.ham_eq (H : LocalHamiltonian D L R q ι) :
    H.ham = ∑ S : Finset (Lattice D L), H.term S := by
  rfl

/-- Spatially truncated Hamiltonian `H_r = ∑_{S ⊆ B_r(A)} h_S` (Appendix B, `main.tex:625`). -/
def LocalHamiltonian.truncatedHam (H : LocalHamiltonian D L R q ι) (r : ℕ)
    (A_supp : Finset (Lattice D L)) : Matrix ι ι ℂ :=
  ∑ S with withinRadius r A_supp S, H.term S

/-- Defining sum formula for `LocalHamiltonian.truncatedHam`. -/
theorem LocalHamiltonian.truncatedHam_eq (H : LocalHamiltonian D L R q ι) (r : ℕ)
    (A_supp : Finset (Lattice D L)) :
    H.truncatedHam r A_supp = ∑ S with withinRadius r A_supp S, H.term S := by
  rfl

/-- Support predicate: an observable `A` is supported on `A_supp ⊆ Λ` relative to `H` if it
commutes with every local term `h_S` supported disjointly from `A_supp`. -/
def LocalHamiltonian.IsSupportedOn (H : LocalHamiltonian D L R q ι)
    (A : Matrix ι ι ℂ) (A_supp : Finset (Lattice D L)) : Prop :=
  ∀ S : Finset (Lattice D L), Disjoint S A_supp → A * H.term S = H.term S * A

/-- Characterization of `LocalHamiltonian.IsSupportedOn`. -/
theorem LocalHamiltonian.isSupportedOn_iff (H : LocalHamiltonian D L R q ι)
    (A : Matrix ι ι ℂ) (A_supp : Finset (Lattice D L)) :
    H.IsSupportedOn A A_supp ↔
      ∀ S : Finset (Lattice D L), Disjoint S A_supp → A * H.term S = H.term S * A := by
  rfl

/-- The full local Hamiltonian `H.ham` is Hermitian. -/
theorem LocalHamiltonian.isHermitian_ham (H : LocalHamiltonian D L R q ι) : H.ham.IsHermitian := by
  rw [Matrix.IsHermitian, LocalHamiltonian.ham_eq, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun S _ ↦ (H.isHermitian S).eq

/-- Any spatially truncated Hamiltonian `H.truncatedHam r A_supp` is Hermitian. -/
theorem LocalHamiltonian.isHermitian_truncatedHam (H : LocalHamiltonian D L R q ι) (r : ℕ)
    (A_supp : Finset (Lattice D L)) : (H.truncatedHam r A_supp).IsHermitian := by
  rw [Matrix.IsHermitian, LocalHamiltonian.truncatedHam_eq, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun S _ ↦ (H.isHermitian S).eq

end LocalHamiltonianDef

section LiteralCounterexamples

/-- 3-qubit `Z` operator on qubit `0` (`ι = Fin 3 → Bool`). -/
private def q3Z0 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 then (-1 : ℂ) else 1

/-- 3-qubit `X_0 X_1` operator (`ι = Fin 3 → Bool`). -/
private def q3X01 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.of fun x y ↦ if x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 2 = y 2 then (1 : ℂ) else 0

/-- 3-qubit `Z_1 Z_2` operator (`ι = Fin 3 → Bool`). -/
private def q3Z12 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 1 = x 2 then (1 : ℂ) else -1

private theorem isHermitian_q3Z0 : q3Z0.IsHermitian := by
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.conjTranspose_apply, q3Z0, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [q3Z0, h, Ne.symm h]

private theorem isHermitian_q3X01 : q3X01.IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, q3X01, Matrix.of_apply]
  have heq : (y 0 ≠ x 0 ∧ y 1 ≠ x 1 ∧ y 2 = x 2) ↔ (x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 2 = y 2) := by
    tauto
  by_cases h1 : y 0 ≠ x 0 ∧ y 1 ≠ x 1 ∧ y 2 = x 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (heq.mp h1) hn), star_one]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
      ite_eq_right_iff.mpr (fun hp ↦ absurd (heq.mpr hp) h1), star_zero]

private theorem isHermitian_q3Z12 : q3Z12.IsHermitian := by
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.conjTranspose_apply, q3Z12, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [q3Z12, h, Ne.symm h]

private theorem q3Z0_mul_self : q3Z0 * q3Z0 = 1 := by
  ext x y
  simp only [q3Z0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem q3Z12_mul_self : q3Z12 * q3Z12 = 1 := by
  ext x y
  simp only [q3Z12, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem q3X01_mul_self : q3X01 * q3X01 = 1 := by
  ext x y
  simp only [Matrix.mul_apply, q3X01, Matrix.of_apply, Matrix.one_apply]
  let x' : Fin 3 → Bool := fun i ↦ match i with | ⟨0, _⟩ => !x 0 | ⟨1, _⟩ => !x 1 | ⟨2, _⟩ => x 2
  rw [Finset.sum_eq_single x']
  · have h1 : x 0 ≠ x' 0 ∧ x 1 ≠ x' 1 ∧ x 2 = x' 2 := by
      simp [x']
    have h2 : (x' 0 ≠ y 0 ∧ x' 1 ≠ y 1 ∧ x' 2 = y 2) ↔ x = y := by
      constructor
      · intro ⟨h0, h1', h2'⟩
        funext i
        fin_cases i
        · simp [x'] at h0; cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all
        · simp [x'] at h1'; cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp_all
        · simpa [x'] using h2'
      · rintro rfl; simp [x']
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (h2.mpr rfl) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), mul_one]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd (h2.mp hp) hxy),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hxy), mul_zero]
  · intro z _ hzx
    have hnot : ¬(x 0 ≠ z 0 ∧ x 1 ≠ z 1 ∧ x 2 = z 2) := by
      intro ⟨h0, h1', h2'⟩
      apply hzx
      funext i
      fin_cases i
      · simp [x']; cases hx0 : x 0 <;> cases hz0 : z 0 <;> simp_all
      · simp [x']; cases hx1 : x 1 <;> cases hz1 : z 1 <;> simp_all
      · simpa [x'] using h2'.symm
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ x') h

private theorem q3Z0_comm_q3Z12 : q3Z0 * q3Z12 = q3Z12 * q3Z0 := by
  ext x y
  simp only [q3Z0, q3Z12, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

private theorem q3X01_anticomm_q3Z12 : q3X01 * q3Z12 + q3Z12 * q3X01 = 0 := by
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, q3X01, q3Z12,
    Matrix.of_apply, Matrix.zero_apply]
  by_cases h : x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 2 = y 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    have hneq : (x 1 = x 2) ↔ ¬(y 1 = y 2) := by
      cases hx1 : x 1 <;> cases hy1 : y 1 <;> cases hx2 : x 2 <;> cases hy2 : y 2 <;> simp_all
    by_cases hy12 : y 1 = y 2
    · have hx12 : ¬(x 1 = x 2) := by tauto
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy12 hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx12)]
      ring
    · have hx12 : x 1 = x 2 := by tauto
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy12),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hx12 hn)]
      ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    ring

/-- Exact matrix exponential `e^{i t M} = cos(a t) I + (i / a) sin(a t) M` whenever `M^2 = a^2 I`
(`a > 0`). -/
private theorem timeEvolution_of_sq_eq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a) (hsq : M * M = ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (t : ℝ) :
    timeEvolution M t =
      (Real.cos (a * t) : ℂ) • (1 : Matrix ι ι ℂ) +
        (Complex.I * ((Real.sin (a * t) / a : ℝ) : ℂ)) • M := by
  let F : ℝ → Matrix ι ι ℂ := fun s ↦
    (Real.cos (a * s) : ℂ) • (1 : Matrix ι ι ℂ) +
      (Complex.I * ((Real.sin (a * s) / a : ℝ) : ℂ)) • M
  let G : ℝ → Matrix ι ι ℂ := fun s ↦ timeEvolution M (-s) * F s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F ((Complex.I • M) * F s) s := by
    intro s
    have hcos : HasDerivAt (fun x : ℝ ↦ (Real.cos (a * x) : ℂ))
        ((-(a * Real.sin (a * s)) : ℝ) : ℂ) s := by
      have h1 := ((hasDerivAt_id s).const_mul a).cos
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (a * x)) (-(a * Real.sin (a * s))) s := by
        simpa [mul_comm, mul_one] using h1
      exact h2.ofReal_comp
    have hsin : HasDerivAt (fun x : ℝ ↦ Complex.I * ((Real.sin (a * x) / a : ℝ) : ℂ))
        (Complex.I * (Real.cos (a * s) : ℂ)) s := by
      have h1 := (((hasDerivAt_id s).const_mul a).sin.div_const a)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (a * x) / a) (Real.cos (a * s)) s := by
        refine (by simpa using h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (a * x) / a)
          (Real.cos (a * s) * a / a) s).congr_deriv ?_
        field_simp [ha.ne']
      exact (h2.ofReal_comp).const_mul Complex.I
    have hsum := (hcos.smul_const (1 : Matrix ι ι ℂ)).add (hsin.smul_const M)
    refine hsum.congr_deriv ?_
    simp only [F, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hsq, smul_smul]
    have hc1 : Complex.I * ((Real.sin (a * s) / a : ℝ) : ℂ) * (Complex.I * ((a ^ 2 : ℝ) : ℂ)) =
        ((-(a * Real.sin (a * s)) : ℝ) : ℂ) := by
      have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hdiv : ((Real.sin (a * s) / a : ℝ) : ℂ) * ((a ^ 2 : ℝ) : ℂ) =
          (a : ℂ) * (Real.sin (a * s) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_pow]
        field_simp [ha_c]
      calc
        Complex.I * ((Real.sin (a * s) / a : ℝ) : ℂ) * (Complex.I * ((a ^ 2 : ℝ) : ℂ))
          = (Complex.I * Complex.I) * (((Real.sin (a * s) / a : ℝ) : ℂ) * ((a ^ 2 : ℝ) : ℂ)) := by
              ring
        _ = (-1 : ℂ) * ((a : ℂ) * (Real.sin (a * s) : ℂ)) := by rw [Complex.I_mul_I, hdiv]
        _ = ((-(a * Real.sin (a * s)) : ℝ) : ℂ) := by
              rw [Complex.ofReal_neg, Complex.ofReal_mul]; ring
    have hc2 : (Real.cos (a * s) : ℂ) * Complex.I = Complex.I * (Real.cos (a * s) : ℂ) := by ring
    rw [hc1, hc2]
    abel
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have h1 := (hasDerivAt_timeEvolution M (-s)).scomp s (hasDerivAt_neg s)
    have h2 := hF_deriv s
    refine (h1.mul h2).congr_deriv ?_
    have hcomm : (Complex.I • M) * timeEvolution M (-s) =
      timeEvolution M (-s) * (Complex.I • M) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, commute_timeEvolution_of_commute (rfl : M * M = M * M)]
    change (-1 : ℝ) • ((Complex.I • M) * timeEvolution M (-s)) * F s +
        timeEvolution M (-s) * ((Complex.I • M) * F s) = 0
    rw [hcomm, neg_smul, one_smul, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hG_const : G t = G 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hG_deriv s) (continuous_const.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hG0 : G 0 = 1 := by simp [G, F]
  rw [hG0] at hG_const
  calc
    timeEvolution M t = timeEvolution M t * 1 := (Matrix.mul_one _).symm
    _ = timeEvolution M t * (timeEvolution M (-t) * F t) := by rw [← hG_const]
    _ = (timeEvolution M t * timeEvolution M (-t)) * F t := (Matrix.mul_assoc _ _ _).symm
    _ = F t := by rw [timeEvolution_mul_neg, Matrix.one_mul]

/-- **Counterexample 1 to literal `lem:LRbounds` (`main.tex:629`)**: at radius `r = 0`, for
`D = 1, L = 2, R = 2, q = 2`, `‖A_{H_0}(π/2) - A_H(π/2)‖ = 2 > 1 = |A| (c t)^0 / 0!` for every
constant `c : ℝ`. -/
theorem counterexample_literal_LRbounds_zero :
    ∃ (H : LocalHamiltonian 1 2 2 2 (Fin 3 → Bool)) (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (A_supp : Finset (Lattice 1 2)),
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ H.IsSupportedOn A A_supp ∧
      ∀ c : ℝ,
        (A_supp.card : ℝ) * (c * (Real.pi / 2)) ^ 0 / (Nat.factorial 0 : ℝ) <
          ‖heisenbergEvol (H.truncatedHam 0 A_supp) A (Real.pi / 2) -
            heisenbergEvol H.ham A (Real.pi / 2)‖ := by
  let x0 : Lattice 1 2 := fun _ ↦ ⟨0, by norm_num⟩
  let x1 : Lattice 1 2 := fun _ ↦ ⟨1, by norm_num⟩
  have hx01 : x0 ≠ x1 := fun h ↦ by have := congrFun h 0; simp [x0, x1] at this
  let S01 : Finset (Lattice 1 2) := {x0, x1}
  have hS01_card : S01.card = 2 := Finset.card_pair hx01
  have hS01_diam : setDiam S01 = 1 := by
    unfold setDiam
    have hd01 : manhattanDist x0 x1 = 1 := by simp [manhattanDist, x0, x1]
    have hd10 : manhattanDist x1 x0 = 1 := by rw [manhattanDist_comm, hd01]
    apply le_antisymm
    · refine Finset.sup_le fun p hp ↦ ?_
      rcases p with ⟨p1, p2⟩
      rw [Finset.mem_product] at hp
      rcases Finset.mem_insert.mp hp.1 with h1 | h1 <;>
        rcases Finset.mem_insert.mp hp.2 with h2 | h2
      · rw [h1, h2]; simp
      · rw [h1, Finset.mem_singleton.mp h2, hd01]
      · rw [Finset.mem_singleton.mp h1, h2, hd10]
      · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]; simp
    · exact le_trans (le_of_eq hd01.symm)
        (manhattanDist_le_setDiam (S := S01) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hX01_u : q3X01 ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_q3X01.eq,
      q3X01_mul_self]
  have hZ0_u : q3Z0 ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_q3Z0.eq,
      q3Z0_mul_self]
  let H : LocalHamiltonian 1 2 2 2 (Fin 3 → Bool) := {
    term := fun S ↦ if S = S01 then q3X01 else 0
    isHermitian := fun S ↦ by
      split_ifs
      · exact isHermitian_q3X01
      · exact Matrix.isHermitian_zero
    norm_le_one := fun S ↦ by
      split_ifs
      · exact l2_opNorm_unitary_le_one hX01_u
      · simp
    comm_disjoint := fun S S' hdisj ↦ by
      split_ifs with h1 h2
      · subst h1; subst h2
        exact absurd (Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x0 _))
          (not_not.mpr (Finset.mem_insert_self x0 _))
      · simp
      · simp
      · simp
    eq_zero_of_card_gt := fun S hgt ↦ by
      split_ifs with h
      · subst h; omega
      · rfl
    eq_zero_of_diam_ge := fun S hge ↦ by
      split_ifs with h
      · subst h; omega
      · rfl
  }
  refine ⟨H, q3Z0, {x0}, isHermitian_q3Z0, l2_opNorm_unitary_le_one hZ0_u, ?_, ?_⟩
  · intro S hdisj
    have hne : S ≠ S01 := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x0 _)
        (Finset.mem_singleton_self x0)
    simp [H, hne]
  · intro c
    have hH_eq : H.ham = q3X01 := by
      rw [LocalHamiltonian.ham_eq, Finset.sum_eq_single S01]
      · simp [H]
      · intro S _ hne; simp [H, hne]
      · intro h; exact absurd (Finset.mem_univ S01) h
    have hHr_eq : H.truncatedHam 0 {x0} = 0 := by
      rw [LocalHamiltonian.truncatedHam_eq]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ S01 := fun h ↦ by
        subst h
        have hw := (Finset.mem_filter.mp hS).2
        obtain ⟨y, hy, hdist⟩ := hw x1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x1))
        rw [Finset.mem_singleton.mp hy] at hdist
        have : manhattanDist x1 x0 = 1 := by simp [manhattanDist, x0, x1]
        omega
      simp [H, hne]
    rw [hHr_eq, hH_eq]
    have h0 : heisenbergEvol (0 : Matrix (Fin 3 → Bool) (Fin 3 →
      Bool) ℂ) q3Z0 (Real.pi / 2) = q3Z0 :=
      heisenbergEvol_eq_of_commute (by simp) _
    have hX_sq : q3X01 * q3X01 =
        (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
      simpa using q3X01_mul_self
    have hev_p := timeEvolution_of_sq_eq_smul_one zero_lt_one hX_sq (Real.pi / 2)
    have hev_m := timeEvolution_of_sq_eq_smul_one zero_lt_one hX_sq (-(Real.pi / 2))
    simp only [one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, div_one, Complex.ofReal_zero,
      zero_smul, zero_add, Complex.ofReal_one, mul_one, mul_neg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg] at hev_p hev_m
    have hH_ev : heisenbergEvol q3X01 q3Z0 (Real.pi / 2) = -q3Z0 := by
      rw [heisenbergEvol_eq_mul, hev_p, hev_m]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hI : -Complex.I * Complex.I = (1 : ℂ) := by simp
      rw [hI, one_smul]
      ext x y
      simp only [Matrix.mul_apply, q3X01, q3Z0, Matrix.of_apply, Matrix.diagonal_apply,
        Matrix.neg_apply]
      let x' : Fin 3 → Bool :=
        fun i ↦ match i with | ⟨0, _⟩ => !x 0 | ⟨1, _⟩ => !x 1 | ⟨2, _⟩ => x 2
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single x']
        · have h1 : x 0 ≠ x' 0 ∧ x 1 ≠ x' 1 ∧ x 2 = x' 2 := by simp [x']
          have h2 : (x' 0 ≠ y 0 ∧ x' 1 ≠ y 1 ∧ x' 2 = y 2) ↔ x = y := by
            constructor
            · intro ⟨h0, h1', h2'⟩; funext i; fin_cases i
              · simp [x'] at h0; cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all
              · simp [x'] at h1'; cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp_all
              · simpa [x'] using h2'
            · rintro rfl; simp [x']
          by_cases hxy : x = y
          · subst hxy
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd (h2.mpr rfl) hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
            simp only [one_mul, mul_one, x']
            have hb : ∀ b : Bool,
                (if (!b) = true then (-1 : ℂ) else 1) = -(if b = true then (-1 : ℂ) else 1) :=
              fun b ↦ by cases b <;> norm_num
            exact hb (x 0)
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
              ite_eq_right_iff.mpr (fun hp ↦ absurd (h2.mp hp) hxy),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp hxy), mul_zero, neg_zero]
        · intro z _ hzx; simp [hzx]
        · intro h; exact absurd (Finset.mem_univ x') h
      · intro z _ hzx
        have hnot : ¬(x 0 ≠ z 0 ∧ x 1 ≠ z 1 ∧ x 2 = z 2) := by
          intro ⟨h0, h1', h2'⟩; apply hzx; funext i; fin_cases i
          · simp [x']; cases hx0 : x 0 <;> cases hz0 : z 0 <;> simp_all
          · simp [x']; cases hx1 : x 1 <;> cases hz1 : z 1 <;> simp_all
          · simpa [x'] using h2'.symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ x') h
    rw [h0, hH_ev, sub_neg_eq_add]
    have hnorm2 : ‖q3Z0 + q3Z0‖ = 2 := by
      have h2 : q3Z0 + q3Z0 = (2 : ℂ) • q3Z0 := by rw [two_smul]
      rw [h2, norm_smul, Complex.norm_ofNat]
      have hZ1 : ‖q3Z0‖ = 1 := by
        apply le_antisymm (l2_opNorm_unitary_le_one hZ0_u)
        let b0 : Fin 3 → Bool := fun _ ↦ false
        have hact : q3Z0.toEuclideanLin (Cslib.Quantum.ket b0) = Cslib.Quantum.ket b0 := by
          ext x
          simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, q3Z0, Matrix.mulVec_diagonal,
            Cslib.Quantum.ket_apply]
          by_cases hx : x = b0
          · subst hx; simp [b0]
          · simp [hx]
        have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) q3Z0).le_opNorm (Cslib.Quantum.ket b0)
        rw [toEuclideanCLM_apply_eq, hact, Matrix.l2_opNorm_toEuclideanCLM,
          Cslib.Quantum.norm_ket, mul_one] at hle
        exact hle
      rw [hZ1, mul_one]
    rw [hnorm2]
    norm_num

/-- **Counterexample 2 to literal `lem:LRbounds` (`main.tex:629`)**: for interaction diameter
`R = 3` (`q = 2, D = 1, L = 5`) and radius `r = 3`, the 3-qubit Hamiltonian `H = X_0 X_2 + Z_2 Z_4`
with `A = Z_0` supported on `{0}` has `‖A_{H_3}(t) - A_H(t)‖ ≥ sin^2(√2 t) = Θ(t^2)` as
`t → 0^+`, violating `|A| (c t)^3 / 3!` for every constant `c : ℝ`. -/
theorem counterexample_literal_LRbounds_diam3 :
    ∃ (H : LocalHamiltonian 1 5 3 2 (Fin 3 → Bool)) (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (A_supp : Finset (Lattice 1 5)),
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ H.IsSupportedOn A A_supp ∧
      ∀ c : ℝ, ∃ t : ℝ, 0 < t ∧
        (A_supp.card : ℝ) * (c * t) ^ 3 / (Nat.factorial 3 : ℝ) <
          ‖heisenbergEvol (H.truncatedHam 3 A_supp) A t - heisenbergEvol H.ham A t‖ := by
  let x0 : Lattice 1 5 := fun _ ↦ ⟨0, by norm_num⟩
  let x2 : Lattice 1 5 := fun _ ↦ ⟨2, by norm_num⟩
  let x4 : Lattice 1 5 := fun _ ↦ ⟨4, by norm_num⟩
  have hx02 : x0 ≠ x2 := fun h ↦ by have := congrFun h 0; simp [x0, x2] at this
  have hx24 : x2 ≠ x4 := fun h ↦ by have := congrFun h 0; simp [x2, x4] at this
  have hx04 : x0 ≠ x4 := fun h ↦ by have := congrFun h 0; simp [x0, x4] at this
  let S02 : Finset (Lattice 1 5) := {x0, x2}
  let S24 : Finset (Lattice 1 5) := {x2, x4}
  have hS_ne : S02 ≠ S24 := fun h ↦ by
    have : x0 ∈ S24 := h ▸ Finset.mem_insert_self x0 _
    simp [S24, hx02, hx04] at this
  have hS02_card : S02.card = 2 := Finset.card_pair hx02
  have hS24_card : S24.card = 2 := Finset.card_pair hx24
  have hS02_diam : setDiam S02 ≤ 2 := by
    refine Finset.sup_le fun p hp ↦ ?_
    rcases p with ⟨p1, p2⟩
    rw [Finset.mem_product] at hp
    rcases Finset.mem_insert.mp hp.1 with h1 | h1 <;>
      rcases Finset.mem_insert.mp hp.2 with h2 | h2
    · rw [h1, h2]; simp
    · rw [h1, Finset.mem_singleton.mp h2]; simp [manhattanDist, x0, x2]
    · rw [Finset.mem_singleton.mp h1, h2]; simp [manhattanDist, x0, x2]
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]; simp
  have hS24_diam : setDiam S24 ≤ 2 := by
    refine Finset.sup_le fun p hp ↦ ?_
    rcases p with ⟨p1, p2⟩
    rw [Finset.mem_product] at hp
    rcases Finset.mem_insert.mp hp.1 with h1 | h1 <;>
      rcases Finset.mem_insert.mp hp.2 with h2 | h2
    · rw [h1, h2]; simp
    · rw [h1, Finset.mem_singleton.mp h2]; simp [manhattanDist, x2, x4]
    · rw [Finset.mem_singleton.mp h1, h2]; simp [manhattanDist, x2, x4]
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]; simp
  have hX01_u : q3X01 ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_q3X01.eq,
      q3X01_mul_self]
  have hZ12_u : q3Z12 ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_q3Z12.eq,
      q3Z12_mul_self]
  have hZ0_u : q3Z0 ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_q3Z0.eq,
      q3Z0_mul_self]
  let H : LocalHamiltonian 1 5 3 2 (Fin 3 → Bool) := {
    term := fun S ↦ if S = S02 then q3X01 else if S = S24 then q3Z12 else 0
    isHermitian := fun S ↦ by
      split_ifs
      · exact isHermitian_q3X01
      · exact isHermitian_q3Z12
      · exact Matrix.isHermitian_zero
    norm_le_one := fun S ↦ by
      split_ifs
      · exact l2_opNorm_unitary_le_one hX01_u
      · exact l2_opNorm_unitary_le_one hZ12_u
      · simp
    comm_disjoint := fun S S' hdisj ↦ by
      have hnot_disj02 : ¬Disjoint S02 S24 := by
        rw [Finset.not_disjoint_iff]
        exact ⟨x2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_self _ _⟩
      by_cases hS1 : S = S02
      · subst hS1
        by_cases hS'1 : S' = S02
        · subst hS'1; rfl
        · by_cases hS'2 : S' = S24
          · subst hS'2; exact absurd hdisj hnot_disj02
          · simp [hS'1, hS'2]
      · by_cases hS2 : S = S24
        · subst hS2
          by_cases hS'1 : S' = S02
          · subst hS'1; exact absurd hdisj.symm hnot_disj02
          · by_cases hS'2 : S' = S24
            · subst hS'2; rfl
            · simp [hS'1, hS'2]
        · simp [hS1, hS2]
    eq_zero_of_card_gt := fun S hgt ↦ by
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · rfl
    eq_zero_of_diam_ge := fun S hge ↦ by
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · rfl
  }
  refine ⟨H, q3Z0, {x0}, isHermitian_q3Z0, l2_opNorm_unitary_le_one hZ0_u, ?_, ?_⟩
  · intro S hdisj
    have hne02 : S ≠ S02 := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x0 _)
        (Finset.mem_singleton_self x0)
    simp only [H, hne02, ↓reduceIte]
    split_ifs
    · exact q3Z0_comm_q3Z12
    · simp
  · have hH_eq : H.ham = q3X01 + q3Z12 := by
      rw [LocalHamiltonian.ham_eq]
      have hsub : ∀ S : Finset (Lattice 1 5), S ∉ ({S02, S24} : Finset _) → H.term S = 0 := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        simp [H, hS.1, hS.2]
      rw [← Finset.sum_subset (Finset.subset_univ {S02, S24}) (fun S _ hS ↦ hsub S hS),
        Finset.sum_pair hS_ne]
      simp [H, hS_ne.symm]
    have hHr_eq : H.truncatedHam 3 {x0} = q3X01 := by
      rw [LocalHamiltonian.truncatedHam_eq]
      have hS02_in : S02 ∈ Finset.univ.filter (withinRadius 3 {x0}) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
        refine ⟨x0, Finset.mem_singleton_self _, ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | h2
        · simp
        · rw [Finset.mem_singleton.mp h2]; simp [manhattanDist, x0, x2]
      rw [Finset.sum_eq_single S02]
      · simp [H]
      · intro S hS hne
        have hw := (Finset.mem_filter.mp hS).2
        have hne24 : S ≠ S24 := fun h ↦ by
          subst h
          obtain ⟨y, hy, hdist⟩ := hw x4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x4))
          rw [Finset.mem_singleton.mp hy] at hdist
          have : manhattanDist x4 x0 = 4 := by simp [manhattanDist, x0, x4]
          omega
        simp [H, hne, hne24]
      · intro h; exact absurd hS02_in h
    have hH_sq : (q3X01 + q3Z12) * (q3X01 + q3Z12) =
        (((Real.sqrt 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
      rw [Real.sq_sqrt (by norm_num)]
      have hexp : (q3X01 + q3Z12) * (q3X01 + q3Z12) =
          q3X01 * q3X01 + q3Z12 * q3Z12 + (q3X01 * q3Z12 + q3Z12 * q3X01) := by
        simp only [Matrix.add_mul, Matrix.mul_add]; abel
      rw [hexp, q3X01_mul_self, q3Z12_mul_self, q3X01_anticomm_q3Z12, add_zero]
      ext x y; simp; ring
    have hX_sq : q3X01 * q3X01 =
        (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
      simpa using q3X01_mul_self
    let b0 : Fin 3 → Bool := fun _ ↦ false
    let b1 : Fin 3 → Bool :=
      fun i ↦ match i with | ⟨0, _⟩ => true | ⟨1, _⟩ => true | ⟨2, _⟩ => false
    have hX_b0 : q3X01.toEuclideanLin (Cslib.Quantum.ket b0) = Cslib.Quantum.ket b1 := by
      ext x
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, q3X01,
        Matrix.of_apply, Cslib.Quantum.ket_apply]
      rw [Finset.sum_eq_single b0]
      · have hiff : (x 0 ≠ b0 0 ∧ x 1 ≠ b0 1 ∧ x 2 = b0 2) ↔ x = b1 := by
          constructor
          · intro ⟨h0, h1', h2'⟩; funext i; fin_cases i
            · simpa [b0, b1] using h0
            · simpa [b0, b1] using h1'
            · simpa [b0, b1] using h2'
          · rintro rfl; simp [b0, b1]
        by_cases hx : x = b1
        · subst hx; simp [hiff.mpr rfl]
        · simp [hx, mt hiff.mp hx]
      · intro z _ hzb; simp [hzb]
      · intro h; exact absurd (Finset.mem_univ b0) h
    have hX_b1 : q3X01.toEuclideanLin (Cslib.Quantum.ket b1) = Cslib.Quantum.ket b0 := by
      rw [← hX_b0, ← toEuclideanLin_mul_apply, q3X01_mul_self, toEuclideanLin_one_apply]
    have hZ12_b0 : q3Z12.toEuclideanLin (Cslib.Quantum.ket b0) = Cslib.Quantum.ket b0 := by
      ext x
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, q3Z12, Matrix.mulVec_diagonal,
        Cslib.Quantum.ket_apply]
      by_cases hx : x = b0
      · subst hx; simp [b0]
      · simp [hx]
    have hZ12_b1 : q3Z12.toEuclideanLin (Cslib.Quantum.ket b1) = -(Cslib.Quantum.ket b1) := by
      ext x
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, q3Z12, Matrix.mulVec_diagonal,
        Cslib.Quantum.ket_apply, PiLp.neg_apply]
      by_cases hx : x = b1
      · subst hx; simp [b1]
      · simp [hx]
    have hZ0_b0 : q3Z0.toEuclideanLin (Cslib.Quantum.ket b0) = Cslib.Quantum.ket b0 := by
      ext x
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, q3Z0, Matrix.mulVec_diagonal,
        Cslib.Quantum.ket_apply]
      by_cases hx : x = b0
      · subst hx; simp [b0]
      · simp [hx]
    have hZ0_b1 : q3Z0.toEuclideanLin (Cslib.Quantum.ket b1) = -(Cslib.Quantum.ket b1) := by
      ext x
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, q3Z0, Matrix.mulVec_diagonal,
        Cslib.Quantum.ket_apply, PiLp.neg_apply]
      by_cases hx : x = b1
      · subst hx; simp [b1]
      · simp [hx]
    have hb01 : b0 ≠ b1 := fun h ↦ by have := congrFun h 0; simp [b0, b1] at this
    have hinner_00 : inner ℂ (Cslib.Quantum.ket b0) (Cslib.Quantum.ket b0) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]; simp
    have hinner_11 : inner ℂ (Cslib.Quantum.ket b1) (Cslib.Quantum.ket b1) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]; simp
    have hinner_01 : inner ℂ (Cslib.Quantum.ket b0) (Cslib.Quantum.ket b1) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply, hb01]
    have hinner_10 : inner ℂ (Cslib.Quantum.ket b1) (Cslib.Quantum.ket b0) = 0 := by
      rw [← inner_conj_symm, hinner_01, map_zero]
    have hlb : ∀ t : ℝ, (Real.sin (Real.sqrt 2 * t)) ^ 2 ≤
        ‖heisenbergEvol (H.truncatedHam 3 {x0}) q3Z0 t - heisenbergEvol H.ham q3Z0 t‖ := by
      intro t
      rw [hHr_eq, hH_eq]
      have hmat_elem : ∀ M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ,
          ‖inner ℂ (Cslib.Quantum.ket b0) (M.toEuclideanLin (Cslib.Quantum.ket b1))‖ ≤ ‖M‖ := by
        intro M
        calc
          ‖inner ℂ (Cslib.Quantum.ket b0) (M.toEuclideanLin (Cslib.Quantum.ket b1))‖
            ≤ ‖Cslib.Quantum.ket b0‖ * ‖M.toEuclideanLin (Cslib.Quantum.ket b1)‖ :=
              norm_inner_le_norm _ _
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (Cslib.Quantum.ket b1)‖ := by
              rw [Cslib.Quantum.norm_ket, one_mul, toEuclideanCLM_apply_eq]
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖Cslib.Quantum.ket b1‖ :=
              (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm _
          _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, Cslib.Quantum.norm_ket, mul_one]
      have hsym_ev : ∀ {K : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ} (hK : K.IsHermitian),
          inner ℂ (Cslib.Quantum.ket b0)
            ((heisenbergEvol K q3Z0 t).toEuclideanLin (Cslib.Quantum.ket b1)) =
          inner ℂ ((timeEvolution K (-t)).toEuclideanLin (Cslib.Quantum.ket b0))
            (q3Z0.toEuclideanLin ((timeEvolution K (-t)).toEuclideanLin (Cslib.Quantum.ket b1)))
              := by
        intro K hK
        rw [heisenbergEvol_eq_mul, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
        have hadj : inner ℂ (Cslib.Quantum.ket b0)
            ((timeEvolution K t).toEuclideanLin (q3Z0.toEuclideanLin
              ((timeEvolution K (-t)).toEuclideanLin (Cslib.Quantum.ket b1)))) =
            inner ℂ ((timeEvolution K t)ᴴ.toEuclideanLin (Cslib.Quantum.ket b0))
              (q3Z0.toEuclideanLin ((timeEvolution K (-t)).toEuclideanLin (Cslib.Quantum.ket b1)))
                := by
          have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (timeEvolution K t)
          have h2 := LinearMap.adjoint_inner_left (timeEvolution K t).toEuclideanLin
            (q3Z0.toEuclideanLin ((timeEvolution K (-t)).toEuclideanLin (Cslib.Quantum.ket b1)))
            (Cslib.Quantum.ket b0)
          rw [← h] at h2
          exact h2.symm
        rw [hadj, timeEvolution_conjTranspose hK]
      have he1 : inner ℂ (Cslib.Quantum.ket b0)
          ((heisenbergEvol q3X01 q3Z0 t).toEuclideanLin (Cslib.Quantum.ket b1)) =
          -2 * Complex.I * ((Real.cos t * Real.sin t : ℝ) : ℂ) := by
        rw [hsym_ev isHermitian_q3X01, timeEvolution_of_sq_eq_smul_one zero_lt_one hX_sq (-t)]
        simp only [one_mul, Real.cos_neg, Real.sin_neg, div_one, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply, hX_b0, hX_b1,
          hZ0_b0, hZ0_b1, smul_neg, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, inner_neg_right, hinner_00, hinner_11, hinner_01, hinner_10,
          map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      have hH_herm : (q3X01 + q3Z12).IsHermitian := isHermitian_q3X01.add isHermitian_q3Z12
      have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have he2 : inner ℂ (Cslib.Quantum.ket b0)
          ((heisenbergEvol (q3X01 + q3Z12) q3Z0 t).toEuclideanLin (Cslib.Quantum.ket b1)) =
          ((Real.sin (Real.sqrt 2 * t) ^ 2 : ℝ) : ℂ) -
            Complex.I *
              ((Real.sqrt 2 * Real.cos (Real.sqrt 2 * t) * Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ)
                := by
        rw [hsym_ev hH_herm, timeEvolution_of_sq_eq_smul_one hrt2_pos hH_sq (-t)]
        have hstep0 :
            ((Real.cos (Real.sqrt 2 * -t) : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) +
              (Complex.I * ((Real.sin (Real.sqrt 2 * -t) / Real.sqrt 2 : ℝ) : ℂ)) •
                (q3X01 + q3Z12)).toEuclideanLin (Cslib.Quantum.ket b0) =
            (Real.cos (Real.sqrt 2 * t) : ℂ) • Cslib.Quantum.ket b0 +
              (-(Complex.I * ((Real.sin (Real.sqrt 2 * t) / Real.sqrt 2 : ℝ) : ℂ))) •
                (Cslib.Quantum.ket b1 + Cslib.Quantum.ket b0) := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            toEuclideanLin_one_apply, hX_b0, hZ12_b0, mul_neg, Real.cos_neg, Real.sin_neg, neg_div,
            Complex.ofReal_neg, mul_neg]
        have hstep1 :
            q3Z0.toEuclideanLin
              (((Real.cos (Real.sqrt 2 * -t) : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) +
                (Complex.I * ((Real.sin (Real.sqrt 2 * -t) / Real.sqrt 2 : ℝ) : ℂ)) •
                  (q3X01 + q3Z12)).toEuclideanLin (Cslib.Quantum.ket b1)) =
            (Real.cos (Real.sqrt 2 * t) : ℂ) • (-Cslib.Quantum.ket b1) +
              (-(Complex.I * ((Real.sin (Real.sqrt 2 * t) / Real.sqrt 2 : ℝ) : ℂ))) •
                (Cslib.Quantum.ket b0 + Cslib.Quantum.ket b1) := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            toEuclideanLin_one_apply, hX_b1, hZ12_b1, map_neg, hZ0_b0, hZ0_b1, neg_neg, mul_neg,
            Real.cos_neg, Real.sin_neg, neg_div, Complex.ofReal_neg, mul_neg]
        rw [hstep0, hstep1]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_neg_right, hinner_00, hinner_11, hinner_01, hinner_10, map_neg, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_mul]
        have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
        have hcb2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
          rw [pow_succ', hsq2]; ring
        have hrt2_c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrt2_pos.ne'
        field_simp [hrt2_c]
        ring_nf
        rw [Complex.I_sq, hcb2, hsq2]
        ring
      have hre_diff :
          (inner ℂ (Cslib.Quantum.ket b0)
            ((heisenbergEvol q3X01 q3Z0 t - heisenbergEvol (q3X01 + q3Z12) q3Z0 t).toEuclideanLin
              (Cslib.Quantum.ket b1))).re = -(Real.sin (Real.sqrt 2 * t)) ^ 2 := by
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, he1, he2]
        simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.im_ofNat,
          mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
      calc
        (Real.sin (Real.sqrt 2 * t)) ^ 2
          = |-(Real.sin (Real.sqrt 2 * t)) ^ 2| := by
            rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖inner ℂ (Cslib.Quantum.ket b0)
              ((heisenbergEvol q3X01 q3Z0 t - heisenbergEvol (q3X01 + q3Z12) q3Z0 t).toEuclideanLin
                (Cslib.Quantum.ket b1))‖ := by
            rw [← hre_diff]; exact Complex.abs_re_le_norm _
        _ ≤ ‖heisenbergEvol q3X01 q3Z0 t - heisenbergEvol (q3X01 + q3Z12) q3Z0 t‖ :=
            hmat_elem _
    intro c
    set t : ℝ := min 1 (1 / (|c| ^ 3 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_lec : t ≤ 1 / (|c| ^ 3 + 1) := min_le_right _ _
    refine ⟨t, ht_pos, ?_⟩
    have hrt2_t_le : Real.sqrt 2 * t ≤ Real.pi / 2 := by
      have hrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have hsin_lb : (2 / Real.pi) * (Real.sqrt 2 * t) ≤ Real.sin (Real.sqrt 2 * t) :=
      Real.mul_le_sin (by positivity) hrt2_t_le
    have hsin_sq_lb : (1 / 2 : ℝ) * t ^ 2 ≤ (Real.sin (Real.sqrt 2 * t)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsin_lb 2
      have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_four]
      have hcoef : (1 / 2 : ℝ) ≤ (2 / Real.pi * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 2)]
        nlinarith [Real.pi_pos]
      calc
        (1 / 2 : ℝ) * t ^ 2 ≤ (2 / Real.pi * Real.sqrt 2) ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
        _ = (2 / Real.pi * (Real.sqrt 2 * t)) ^ 2 := by ring
        _ ≤ (Real.sin (Real.sqrt 2 * t)) ^ 2 := h1
    have hlhs_lt : (({x0} : Finset (Lattice 1 5)).card : ℝ) * (c * t) ^ 3 / (Nat.factorial 3 : ℝ) <
        (1 / 2 : ℝ) * t ^ 2 := by
      simp only [Finset.card_singleton, Nat.cast_one, one_mul, Nat.factorial]
      have hc3 : (c * t) ^ 3 ≤ |c| ^ 3 * t ^ 3 := by
        rw [mul_pow]
        have : c ^ 3 ≤ |c| ^ 3 := by
          calc
            c ^ 3 ≤ |c ^ 3| := le_abs_self _
            _ = |c| ^ 3 := abs_pow c 3
        exact mul_le_mul_of_nonneg_right this (pow_nonneg ht_pos.le 3)
      have hct : |c| ^ 3 * t < 1 := by
        have h1 : (|c| ^ 3 + 1) * t ≤ 1 := by
          have := mul_le_mul_of_nonneg_left ht_lec (by positivity : 0 ≤ |c| ^ 3 + 1)
          rwa [mul_one_div_cancel (by positivity)] at this
        linarith
      have hnum : (c * t) ^ 3 < t ^ 2 := by
        calc
          (c * t) ^ 3 ≤ |c| ^ 3 * t ^ 3 := hc3
          _ = (|c| ^ 3 * t) * t ^ 2 := by ring
          _ < 1 * t ^ 2 := mul_lt_mul_of_pos_right hct (sq_pos_of_pos ht_pos)
          _ = t ^ 2 := one_mul _
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      norm_num
      linarith
    exact lt_of_lt_of_le hlhs_lt (hsin_sq_lb.trans (hlb t))

end LiteralCounterexamples

end Papers.arxiv_2512_10247
