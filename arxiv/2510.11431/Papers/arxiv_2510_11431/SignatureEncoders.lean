module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Fu, "A minimal and universal
   representation of fermionic wavefunctions (fermions = bosons + one)", arXiv:2510.11431 (v1),
   https://arxiv.org/abs/2510.11431. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SiegelShidlovsky.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2510_11431.SymmetryAndLifting

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Signature Encoders in One, Two, and All Dimensions

This module formalizes Section 2 of Liang Fu, *"A minimal and universal representation of
fermionic wavefunctions (fermions = bosons + one)"* (`arXiv:2510.11431v1`).

## Main declarations

* `Papers.arxiv_2510_11431.pairProductEncoder`: general pair-product antisymmetric ansatz
  $\prod_{i < j} \Delta(\mathbf{r}_i - \mathbf{r}_j)$ and its signature-encoder criterion
  (`isSignatureEncoder_pairProductEncoder`), as well as closure under multiplication by a
  nowhere-vanishing symmetric single-particle product factor
  (`IsSignatureEncoderOn.mul_symmetric_factor`).
* `Papers.arxiv_2510_11431.realVandermondeEncoder`,
  `Papers.arxiv_2510_11431.complexVandermondeEncoder`,
  `Papers.arxiv_2510_11431.planarVandermondeEncoder`: canonical Vandermonde signature encoders in
  spatial dimensions $d = 1$ and $d = 2$.
* `Papers.arxiv_2510_11431.quantumHallEncoder`, `Papers.arxiv_2510_11431.lllOrbital`,
  `Papers.arxiv_2510_11431.lllSlaterMatrix`, `Papers.arxiv_2510_11431.lllSlaterMatrix_det_eq`:
  lowest Landau level quantum Hall signature encoders in $d = 2$ for odd filling denominator $q$
  and identification of the $q = 1$ ($\nu = 1$) state with the Slater determinant of lowest Landau
  level orbitals.
* `Papers.arxiv_2510_11431.quaternionVandermonde`,
  `Papers.arxiv_2510_11431.quaternionVandermonde_eq_zero_iff_hasCollision`,
  `Papers.arxiv_2510_11431.not_isAntisymmetric_quaternionVandermonde`: proof that the quaternionic
  Vandermonde product in $d = 4$ detects collisions (Property 2) yet fails antisymmetry (Property 1)
  due to noncommutativity.
* `Papers.arxiv_2510_11431.ReciprocalBasis`, `Papers.arxiv_2510_11431.IsIncommensurate`,
  `Papers.arxiv_2510_11431.ReciprocalBasis.exists_incommensurate`,
  `Papers.arxiv_2510_11431.reciprocalSignatureEncoder`,
  `Papers.arxiv_2510_11431.isSignatureEncoder_reciprocalSignatureEncoder`: canonical scalar
  signature encoder in arbitrary spatial dimension $d$ under periodic boundary conditions via
  projection of reciprocal-lattice coordinates along an incommensurate direction.

## Source correspondence

* `main.tex` (`arXiv:2510.11431v1`), Section 2, Subsection 2.1
  Eqs. `\eqref{d=1}`–`\eqref{d=2}` and quantum Hall example (lines 177–206), and Subsection 2.2
  quaternionic counterexample and periodic boundary conditions (lines 219–259).
-/

public section

namespace Papers.arxiv_2510_11431

open Equiv Finset Set

section PairProduct

/-- Pair-product antisymmetric ansatz $\prod_{i < j} \Delta(\mathbf{r}_i - \mathbf{r}_j)$
(`main.tex` Section 2.1, lines 193–198). -/
@[expose] def pairProductEncoder {α R : Type*} [Sub α] [CommRing R] {N : ℕ}
    (Δ : α → R) (r : Fin N → α) : R :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Δ (r i - r j)

@[simp]
lemma pairProductEncoder_apply {α R : Type*} [Sub α] [CommRing R] {N : ℕ}
    (Δ : α → R) (r : Fin N → α) :
    pairProductEncoder Δ r = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Δ (r i - r j) :=
  rfl

private def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N ↦ p.1 < p.2

private lemma prod_upperPairs_eq {R : Type*} [CommMonoid R] {N : ℕ}
    (f : Fin N → Fin N → R) :
    (∏ p ∈ upperPairs N, f p.1 p.2) = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [upperPairs, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp [Finset.mem_Ioi]

private def swapPair {N : ℕ} (a b : Fin N) (p : Fin N × Fin N) : Fin N × Fin N :=
  let τ := Equiv.swap a b
  (min (τ p.1) (τ p.2), max (τ p.1) (τ p.2))

private lemma swapPair_mem {N : ℕ} {a b : Fin N} {p : Fin N × Fin N} (hp : p ∈ upperPairs N) :
    swapPair a b p ∈ upperPairs N := by
  simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
  dsimp only [swapPair]
  have hne : Equiv.swap a b p.1 ≠ Equiv.swap a b p.2 :=
    (Equiv.swap a b).injective.ne (ne_of_lt hp)
  exact lt_of_le_of_ne min_le_max (by
    intro h
    rcases le_total (Equiv.swap a b p.1) (Equiv.swap a b p.2) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h
      exact hne h
    · rw [min_eq_right hle, max_eq_left hle] at h
      exact hne h.symm)

private lemma swapPair_involutive {N : ℕ} {a b : Fin N} {p : Fin N × Fin N}
    (hp : p ∈ upperPairs N) :
    swapPair a b (swapPair a b p) = p := by
  simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
  dsimp only [swapPair]
  rcases le_total (Equiv.swap a b p.1) (Equiv.swap a b p.2) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, Equiv.swap_apply_self, Equiv.swap_apply_self,
      min_eq_left (le_of_lt hp), max_eq_right (le_of_lt hp)]
  · rw [min_eq_right hle, max_eq_left hle, Equiv.swap_apply_self, Equiv.swap_apply_self,
      min_eq_right (le_of_lt hp), max_eq_left (le_of_lt hp)]

private lemma swapPair_eq_self_iff {N : ℕ} {a b : Fin N} (hab : a < b) {p : Fin N × Fin N}
    (hp : p ∈ upperPairs N) :
    swapPair a b p = p ↔
      (Equiv.swap a b p.1 = p.1 ∧ Equiv.swap a b p.2 = p.2) ∨ p = (a, b) := by
  simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
  dsimp only [swapPair]
  rcases le_total (Equiv.swap a b p.1) (Equiv.swap a b p.2) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, Prod.mk.injEq]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | rfl)
      · exact h
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
        exact False.elim (not_le_of_gt hab hle)
  · rw [min_eq_right hle, max_eq_left hle, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      right
      have hp1 : p.1 = a ∨ p.1 = b := by
        by_contra hne
        push Not at hne
        rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at h2
        omega
      have hp2 : p.2 = a ∨ p.2 = b := by
        by_contra hne
        push Not at hne
        rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at h1
        omega
      rcases hp1 with rfl | rfl <;> rcases hp2 with hp2' | hp2'
      · rw [hp2'] at hp; exact False.elim (lt_irrefl _ hp)
      · exact Prod.ext rfl hp2'
      · rw [hp2'] at hp; exact False.elim (not_lt_of_gt hab hp)
      · rw [hp2'] at hp; exact False.elim (lt_irrefl _ hp)
    · rintro (⟨heq1, heq2⟩ | rfl)
      · rw [heq1, heq2] at hle
        exact False.elim (not_le_of_gt hp hle)
      · simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma pairProductEncoder_swap_of_lt {α R : Type*} [AddCommGroup α] [CommRing R] {N : ℕ}
    {Δ : α → R} (hΔ_odd : ∀ x : α, Δ (-x) = -Δ x) {a b : Fin N} (hab : a < b)
    (r : Fin N → α) :
    pairProductEncoder Δ (permAction (Equiv.swap a b) r) = -pairProductEncoder Δ r := by
  rw [pairProductEncoder_apply, pairProductEncoder_apply, ← prod_upperPairs_eq,
    ← prod_upperPairs_eq]
  let τ := Equiv.swap a b
  let g : Fin N × Fin N → R := fun p ↦ Δ (r (τ p.1) - r (τ p.2))
  let f : Fin N × Fin N → R := fun p ↦ Δ (r p.1 - r p.2)
  let sgn : Fin N × Fin N → R := fun p ↦ if τ p.1 ≤ τ p.2 then 1 else -1
  have hrel : ∀ p ∈ upperPairs N, g p = sgn p * f (swapPair a b p) := by
    intro p _
    dsimp only [g, sgn]
    split_ifs with hle
    · dsimp only [f, swapPair]
      rw [min_eq_left hle, max_eq_right hle, one_mul]
    · have hlt : τ p.2 < τ p.1 := lt_of_not_ge hle
      dsimp only [f, swapPair]
      rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt),
        ← neg_sub (r (τ p.2)) (r (τ p.1)), hΔ_odd, neg_one_mul]
  have hle_iff : ∀ p ∈ upperPairs N, (τ (swapPair a b p).1 ≤ τ (swapPair a b p).2) ↔
      (τ p.1 ≤ τ p.2) := by
    intro p hp
    simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    change τ (min (τ p.1) (τ p.2)) ≤ τ (max (τ p.1) (τ p.2)) ↔ τ p.1 ≤ τ p.2
    rcases le_total (τ p.1) (τ p.2) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, Equiv.swap_apply_self, Equiv.swap_apply_self]
      exact iff_of_true (le_of_lt hp) hle
    · rw [min_eq_right hle, max_eq_left hle, Equiv.swap_apply_self, Equiv.swap_apply_self]
      have hlt : τ p.2 < τ p.1 := lt_of_le_of_ne hle (τ.injective.ne (ne_of_gt hp))
      exact iff_of_false (not_le_of_gt hp) (not_le_of_gt hlt)
  have hprod_split : (∏ p ∈ upperPairs N, g p) =
      (∏ p ∈ upperPairs N, sgn p) * (∏ p ∈ upperPairs N, f (swapPair a b p)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hrel
  have hbij : (∏ p ∈ upperPairs N, f (swapPair a b p)) = ∏ p ∈ upperPairs N, f p := by
    refine Finset.prod_bij (fun p _ ↦ swapPair a b p) (fun _ hp ↦ swapPair_mem hp) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro p₁ hp₁ p₂ hp₂ heq
      have := congrArg (swapPair a b) heq
      rwa [swapPair_involutive hp₁, swapPair_involutive hp₂] at this
    · intro p hp
      exact ⟨swapPair a b p, swapPair_mem hp, swapPair_involutive hp⟩
  have hab_mem : (a, b) ∈ upperPairs N := by
    simp [upperPairs, hab]
  have hsgn_ab : sgn (a, b) = -1 := by
    dsimp only [sgn, τ]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hab h)]
  have herase_one : (∏ p ∈ (upperPairs N).erase (a, b), sgn p) = 1 := by
    refine Finset.prod_involution (fun p _ ↦ swapPair a b p) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_of_mem_erase hp
      dsimp only [sgn]
      by_cases h1 : τ p.1 ≤ τ p.2 <;> by_cases h2 : τ (swapPair a b p).1 ≤ τ (swapPair a b p).2
      · simp [h1, h2]
      · exact False.elim (h2 ((hle_iff p hp').mpr h1))
      · exact False.elim (h1 ((hle_iff p hp').mp h2))
      · simp [h1, h2]
    · intro p hp hsgn_ne
      have hp' := Finset.mem_of_mem_erase hp
      have hp_ne : p ≠ (a, b) := Finset.ne_of_mem_erase hp
      intro hfix
      rcases (swapPair_eq_self_iff hab hp').mp hfix with ⟨heq1, heq2⟩ | rfl
      · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp'
        dsimp only [sgn] at hsgn_ne
        rw [heq1, heq2, ite_eq_left_iff.mpr fun h ↦ False.elim (h (le_of_lt hp'))] at hsgn_ne
        exact hsgn_ne rfl
      · exact hp_ne rfl
    · intro p hp
      have hp' := Finset.mem_of_mem_erase hp
      have hp_ne : p ≠ (a, b) := Finset.ne_of_mem_erase hp
      refine Finset.mem_erase.mpr ⟨?_, swapPair_mem hp'⟩
      intro heq
      have := congrArg (swapPair a b) heq
      rw [swapPair_involutive hp'] at this
      exact hp_ne (this.trans ((swapPair_eq_self_iff hab hab_mem).mpr (Or.inr rfl)))
    · intro p hp
      exact swapPair_involutive (Finset.mem_of_mem_erase hp)
  have hsgn_prod : (∏ p ∈ upperPairs N, sgn p) = -1 := by
    rw [← Finset.mul_prod_erase (upperPairs N) sgn hab_mem, hsgn_ab, herase_one, mul_one]
  change (∏ p ∈ upperPairs N, g p) = -(∏ p ∈ upperPairs N, f p)
  rw [hprod_split, hsgn_prod, hbij, neg_one_mul]

private lemma pairProductEncoder_swap {α R : Type*} [AddCommGroup α] [CommRing R] {N : ℕ}
    {Δ : α → R} (hΔ_odd : ∀ x : α, Δ (-x) = -Δ x) {a b : Fin N} (hab : a ≠ b)
    (r : Fin N → α) :
    pairProductEncoder Δ (permAction (Equiv.swap a b) r) = -pairProductEncoder Δ r := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact pairProductEncoder_swap_of_lt hΔ_odd hlt r
  · rw [Equiv.swap_comm]
    exact pairProductEncoder_swap_of_lt hΔ_odd hgt r

/-- Any pair-product encoder $\prod_{i < j} \Delta(\mathbf{r}_i - \mathbf{r}_j)$ with odd kernel
$\Delta(-\mathbf{x}) = -\Delta(\mathbf{x})$ is antisymmetric under all particle permutations
(`main.tex` Section 2.1, line 198). -/
theorem pairProductEncoder_isAntisymmetric {α R : Type*} [AddCommGroup α] [CommRing R] {N : ℕ}
    {Δ : α → R} (hΔ_odd : ∀ x : α, Δ (-x) = -Δ x) :
    IsAntisymmetricOn (Set.univ : Set (Fin N → α)) (pairProductEncoder Δ) := by
  rw [isAntisymmetricOn_iff_permAction_eq]
  intro σ r _
  induction σ using Equiv.Perm.swap_induction_on generalizing r with
  | one =>
    simp
  | swap_mul τ x y hxy ih =>
    rw [permAction_mul, ih (mem_univ _), pairProductEncoder_swap hΔ_odd hxy, Perm.sign_mul,
      Perm.sign_swap hxy]
    simp only [Units.val_neg, neg_mul, one_mul, neg_smul, smul_neg]

private lemma continuous_prod_finset {X R : Type*} [TopologicalSpace X] [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {ι : Type*} (s : Finset ι)
    {f : ι → X → R} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : X ↦ ∏ i ∈ s, f i x := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using continuous_const
  · intro a s has ih hf
    simp only [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **General Pair-Product Signature Encoder Criterion** (`main.tex` Section 2.1, lines 193–198):
if $\Delta : \alpha \to V$ into a topological integral domain $V$ is continuous, odd, and vanishes
only at the origin, then $\prod_{i < j} \Delta(\mathbf{r}_i - \mathbf{r}_j)$ is a signature
encoder on every configuration domain $\Omega$. -/
theorem isSignatureEncoder_pairProductEncoder {α V : Type*}
    [AddCommGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α]
    [CommRing V] [IsDomain V] [TopologicalSpace V] [IsTopologicalRing V] {N : ℕ}
    {Δ : α → V} (hΔ_cont : Continuous Δ) (hΔ_odd : ∀ x : α, Δ (-x) = -Δ x)
    (hΔ_zero : ∀ x : α, Δ x = 0 ↔ x = 0) (Ω : Set (Fin N → α)) :
    IsSignatureEncoderOn Ω (pairProductEncoder Δ) where
  continuousOn := by
    refine (continuous_prod_finset Finset.univ fun i _ ↦ ?_).continuousOn
    refine continuous_prod_finset (Finset.Ioi i) fun j _ ↦ ?_
    exact hΔ_cont.comp ((continuous_apply i).sub (continuous_apply j))
  antisymmetricOn := fun σ {r} _ ↦ pairProductEncoder_isAntisymmetric hΔ_odd σ (mem_univ r)
  eq_zero_imp_collision := by
    intro r _ hzero
    rw [pairProductEncoder_apply, Finset.prod_eq_zero_iff] at hzero
    rcases hzero with ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨j, hj, hij⟩
    rw [Finset.mem_Ioi] at hj
    rw [hΔ_zero, sub_eq_zero] at hij
    exact (hasCollision_iff_exists_ne r).mpr ⟨i, j, ne_of_lt hj, hij⟩

/-- Multiplying a signature encoder $\bm\eta(\bm R)$ by a symmetric single-particle product factor
$\prod_{i=1}^N \rho(\mathbf{r}_i)$ with $\rho$ continuous and nowhere vanishing preserves the
signature-encoder properties (`main.tex` Section 2.1, line 198). -/
theorem IsSignatureEncoderOn.mul_symmetric_factor {α V : Type*}
    [TopologicalSpace α] [CommRing V] [IsDomain V] [TopologicalSpace V] [IsTopologicalRing V]
    {N : ℕ} {Ω : Set (Fin N → α)} {η : (Fin N → α) → V} (hη : IsSignatureEncoderOn Ω η)
    {ρ : α → V} (hρ_cont : Continuous ρ) (hρ_ne : ∀ x : α, ρ x ≠ 0) :
    IsSignatureEncoderOn Ω (fun r ↦ η r * ∏ i : Fin N, ρ (r i)) where
  continuousOn :=
    hη.continuousOn.mul
      (continuous_prod_finset Finset.univ fun i _ ↦
        hρ_cont.comp (continuous_apply i)).continuousOn
  antisymmetricOn := by
    intro σ r hr
    dsimp only
    have hsym : (∏ i : Fin N, ρ (permAction σ r i)) = ∏ i : Fin N, ρ (r i) :=
      Equiv.prod_comp σ fun i ↦ ρ (r i)
    rw [hsym, hη.antisymmetricOn σ hr,
      smul_mul_assoc (Perm.sign σ : ℤ) (η (permAction σ r)) (∏ i : Fin N, ρ (r i))]
  eq_zero_imp_collision := by
    intro r hr hzero
    rcases mul_eq_zero.mp hzero with hη0 | hρ0
    · exact hη.eq_zero_imp_collision hr hη0
    · exfalso
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hρ_ne (r i)) hρ0

end PairProduct

section OneAndTwoDimensions

/-- One-dimensional real Vandermonde signature encoder $\eta(x_1, \dots, x_N) =
\prod_{i < j} (x_i - x_j)$ (`main.tex` Subsection 2.1, Eq. `\eqref{d=1}`). -/
@[expose] def realVandermondeEncoder {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  pairProductEncoder id x

@[simp]
lemma realVandermondeEncoder_apply {N : ℕ} (x : Fin N → ℝ) :
    realVandermondeEncoder x = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j) :=
  rfl

/-- In $d = 1$, the real Vandermonde polynomial is a valid signature encoder on every domain
$\Omega \subseteq \mathbb{R}^N$ (`main.tex` lines 187–188). -/
theorem isSignatureEncoder_realVandermondeEncoder {N : ℕ} (Ω : Set (Fin N → ℝ)) :
    IsSignatureEncoderOn Ω realVandermondeEncoder :=
  isSignatureEncoder_pairProductEncoder continuous_id (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) Ω

/-- Two-dimensional complex Vandermonde signature encoder $\eta_1 + i\eta_2 =
\prod_{i < j} (z_i - z_j)$ (`main.tex` Subsection 2.1, Eq. `\eqref{d=2}`). -/
@[expose] def complexVandermondeEncoder {N : ℕ} (z : Fin N → ℂ) : ℂ :=
  pairProductEncoder id z

@[simp]
lemma complexVandermondeEncoder_apply {N : ℕ} (z : Fin N → ℂ) :
    complexVandermondeEncoder z = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) :=
  rfl

/-- In $d = 2$, the complex Vandermonde polynomial is a valid signature encoder on every domain
$\Omega \subseteq \mathbb{C}^N$ (`main.tex` lines 189–191). -/
theorem isSignatureEncoder_complexVandermondeEncoder {N : ℕ} (Ω : Set (Fin N → ℂ)) :
    IsSignatureEncoderOn Ω complexVandermondeEncoder :=
  isSignatureEncoder_pairProductEncoder continuous_id (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) Ω

private def planarToComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

private noncomputable def complexToPlanar (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]

private lemma complexToPlanar_planarToComplex (v : EuclideanSpace ℝ (Fin 2)) :
    complexToPlanar (planarToComplex v) = v := by
  dsimp only [complexToPlanar, planarToComplex]
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp

private lemma planarToComplex_complexToPlanar (z : ℂ) :
    planarToComplex (complexToPlanar z) = z := by
  dsimp only [planarToComplex, complexToPlanar]
  have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]) 0 = z.re := by
    change ((EuclideanSpace.equiv (Fin 2) ℝ)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im])) 0 = z.re
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]) 1 = z.im := by
    change ((EuclideanSpace.equiv (Fin 2) ℝ)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im])) 1 = z.im
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [h0, h1, Complex.re_add_im]

private lemma continuous_planarToComplex : Continuous planarToComplex := by
  have hev : Continuous (EuclideanSpace.equiv (Fin 2) ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact (Complex.continuous_ofReal.comp ((continuous_apply 0).comp hev)).add
    ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hev)).mul continuous_const)

private lemma continuous_complexToPlanar : Continuous complexToPlanar := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

private lemma complexToPlanar_zsmul (n : ℤ) (z : ℂ) :
    complexToPlanar (n • z) = n • complexToPlanar z := by
  dsimp only [complexToPlanar]
  rw [← map_zsmul]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Real two-component planar Vandermonde encoder $(\eta_1, \eta_2) \in \mathbb{R}^2$ obtained from
the real and imaginary parts of $\prod_{i < j} (z_i - z_j)$ where $z_i = x_i + i y_i$
(`main.tex` Subsection 2.1, Eq. `\eqref{d=2}`). -/
noncomputable def planarVandermondeEncoder {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  complexToPlanar (complexVandermondeEncoder fun i ↦ planarToComplex (r i))

/-- The two-component real planar Vandermonde map $(\eta_1, \eta_2)$ is a valid signature encoder on
every domain $\Omega \subseteq (\mathbb{R}^2)^N$ (`main.tex` lines 189–191). -/
theorem isSignatureEncoder_planarVandermondeEncoder {N : ℕ}
    (Ω : Set (Fin N → EuclideanSpace ℝ (Fin 2))) :
    IsSignatureEncoderOn Ω planarVandermondeEncoder := by
  have hℂ := isSignatureEncoder_complexVandermondeEncoder (Set.univ : Set (Fin N → ℂ))
  refine
    { continuousOn := ?_
      antisymmetricOn := ?_
      eq_zero_imp_collision := ?_ }
  · refine (continuous_complexToPlanar.comp (hℂ.continuousOn.comp_continuous ?_ fun _ ↦
      mem_univ _)).continuousOn
    exact continuous_pi fun i ↦ continuous_planarToComplex.comp (continuous_apply i)
  · intro σ r _
    dsimp only [planarVandermondeEncoder]
    have hperm : (fun i ↦ planarToComplex (permAction σ r i)) =
        permAction σ (fun i ↦ planarToComplex (r i)) := rfl
    rw [hperm, ← complexToPlanar_zsmul, ← hℂ.antisymmetricOn σ (mem_univ _)]
  · intro r _ hzero
    dsimp only [planarVandermondeEncoder] at hzero
    have hz0 : complexVandermondeEncoder (fun i ↦ planarToComplex (r i)) = 0 := by
      have := congrArg planarToComplex hzero
      rw [planarToComplex_complexToPlanar] at this
      simpa [planarToComplex] using this
    rcases (hasCollision_iff_exists_ne _).mp (hℂ.eq_zero_imp_collision (mem_univ _) hz0) with
      ⟨i, j, hij, heq⟩
    refine (hasCollision_iff_exists_ne r).mpr ⟨i, j, hij, ?_⟩
    have := congrArg complexToPlanar heq
    rwa [complexToPlanar_planarToComplex, complexToPlanar_planarToComplex] at this

end OneAndTwoDimensions

section QuantumHall

/-- Lowest Landau level quantum Hall signature encoder in $d = 2$,
$\eta_1 + i\eta_2 = \prod_{i < j} (z_i - z_j)^q \prod_i \exp(-|z_i|^2)$ (`main.tex` Eq. (6)). -/
@[expose] noncomputable def quantumHallEncoder (q : ℕ) {N : ℕ} (z : Fin N → ℂ) : ℂ :=
  (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ q) *
    ∏ i : Fin N, Complex.exp (-(Complex.normSq (z i) : ℂ))

@[simp]
lemma quantumHallEncoder_apply (q : ℕ) {N : ℕ} (z : Fin N → ℂ) :
    quantumHallEncoder q z =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ q) *
        ∏ i : Fin N, Complex.exp (-(Complex.normSq (z i) : ℂ)) :=
  rfl

/-- For every odd positive integer $q$, the lowest Landau level quantum Hall wavefunction
(including $\nu = 1$ at $q = 1$ and the $\nu = 1/3$ Laughlin state at $q = 3$) is a valid
signature encoder on any domain $\Omega \subseteq \mathbb{C}^N$ (`main.tex` lines 200–206). -/
theorem isSignatureEncoder_quantumHallEncoder {q : ℕ} (hq : Odd q) {N : ℕ}
    (Ω : Set (Fin N → ℂ)) :
    IsSignatureEncoderOn Ω (quantumHallEncoder q) := by
  have hbase : IsSignatureEncoderOn Ω (pairProductEncoder fun w : ℂ ↦ w ^ q) :=
    isSignatureEncoder_pairProductEncoder (continuous_pow q) (fun w ↦ hq.neg_pow w)
      (fun w ↦ pow_eq_zero_iff (Odd.pos hq).ne') Ω
  have hρ_cont : Continuous (fun w : ℂ ↦ Complex.exp (-(Complex.normSq w : ℂ))) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp Complex.continuous_normSq).neg
  have hρ_ne : ∀ w : ℂ, Complex.exp (-(Complex.normSq w : ℂ)) ≠ 0 :=
    fun w ↦ Complex.exp_ne_zero _
  exact hbase.mul_symmetric_factor hρ_cont hρ_ne

/-- Single-particle lowest Landau level orbital $\phi_i(z) = z^i \exp(-|z|^2)$
(`main.tex` line 205, $0$-indexed). -/
@[expose] noncomputable def lllOrbital (i : ℕ) (z : ℂ) : ℂ :=
  z ^ i * Complex.exp (-(Complex.normSq z : ℂ))

@[simp]
lemma lllOrbital_apply (i : ℕ) (z : ℂ) :
    lllOrbital i z = z ^ i * Complex.exp (-(Complex.normSq z : ℂ)) :=
  rfl

/-- Lowest Landau level Slater matrix $[\phi_i(z_j)]_{0 \le i, j < N}$ (`main.tex` line 205). -/
@[expose] noncomputable def lllSlaterMatrix {N : ℕ} (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ lllOrbital i.val (z j)

@[simp]
lemma lllSlaterMatrix_apply {N : ℕ} (z : Fin N → ℂ) (i j : Fin N) :
    lllSlaterMatrix z i j = lllOrbital i.val (z j) :=
  rfl

private lemma sum_card_Ioi_fin (N : ℕ) :
    (∑ i : Fin N, (Finset.Ioi i).card) = N * (N - 1) / 2 := by
  have hcard : ∀ i : Fin N, (Finset.Ioi i).card = (Fin.rev i).val := by
    intro i
    rw [Fin.card_Ioi, Fin.val_rev]
    omega
  simp_rw [hcard]
  have hrev : (∑ i : Fin N, (Fin.rev i).val) = ∑ i : Fin N, i.val :=
    Fintype.sum_equiv (Fin.revPerm (n := N)) (fun i : Fin N ↦ (Fin.rev i).val)
      (fun i : Fin N ↦ i.val) fun _ ↦ rfl
  rw [hrev, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i), Finset.sum_range_id]

/-- For $q = 1$ ($\nu = 1$ filled lowest Landau level), the Slater determinant
$\det[\phi_i(z_j)]$ equals $(-1)^{N(N-1)/2} \prod_{i < j} (z_i - z_j) \prod_j \exp(-|z_j|^2)$
(`main.tex` line 205). -/
theorem lllSlaterMatrix_det_eq {N : ℕ} (z : Fin N → ℂ) :
    (lllSlaterMatrix z).det = (-1 : ℂ) ^ (N * (N - 1) / 2) * quantumHallEncoder 1 z := by
  let ρ : ℂ → ℂ := fun w ↦ Complex.exp (-(Complex.normSq w : ℂ))
  have hmat : (lllSlaterMatrix z).transpose =
      Matrix.of fun i j ↦ ρ (z i) * Matrix.vandermonde z i j := by
    ext i j
    simp only [Matrix.transpose_apply, lllSlaterMatrix_apply, lllOrbital_apply,
      Matrix.vandermonde_apply, Matrix.of_apply, ρ]
    ring
  rw [← Matrix.det_transpose, hmat, Matrix.det_mul_column, Matrix.det_vandermonde,
    quantumHallEncoder_apply]
  have hsign : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i)) =
      (-1 : ℂ) ^ (N * (N - 1) / 2) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 1 := by
    have hterm : ∀ (i j : Fin N), z j - z i = (-1 : ℂ) * (z i - z j) ^ 1 := fun i j ↦ by ring
    have hcongr : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i)) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((-1 : ℂ) * (z i - z j) ^ 1) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hterm i j
    rw [hcongr]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hpow : ∀ s : Finset (Fin N),
        (∏ i ∈ s, (-1 : ℂ) ^ (Finset.Ioi i).card) = (-1 : ℂ) ^ (∑ i ∈ s, (Finset.Ioi i).card) := by
      intro s
      classical
      refine Finset.induction_on s (by simp) fun a s has ih ↦ ?_
      rw [Finset.prod_insert has, Finset.sum_insert has, pow_add, ih]
    rw [hpow, sum_card_Ioi_fin]
  rw [hsign]
  ring

end QuantumHall

section QuaternionCounterexample

/-- Quaternionic Vandermonde product $\prod_{i < j} (q_i - q_j)$ in $d = 4$, taken in the
canonical lexicographic order of pairs $i < j$ (`main.tex` Subsection 2.2, line 221). -/
def quaternionVandermonde {N : ℕ} (q : Fin N → Quaternion ℝ) : Quaternion ℝ :=
  ((List.finRange N).flatMap fun i ↦
    ((List.finRange N).filter fun j ↦ i < j).map fun j ↦ q i - q j).prod

private lemma quaternion_list_prod_eq_zero_iff (l : List (Quaternion ℝ)) :
    l.prod = 0 ↔ (0 : Quaternion ℝ) ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, mul_eq_zero, ih, List.mem_cons, eq_comm]

/-- Because the quaternion algebra $\mathbb{H}$ is a division ring (has no zero divisors), the
quaternionic Vandermonde product vanishes if and only if the configuration has a collision,
satisfying Property 2 (`main.tex` line 221). -/
theorem quaternionVandermonde_eq_zero_iff_hasCollision {N : ℕ} (q : Fin N → Quaternion ℝ) :
    quaternionVandermonde q = 0 ↔ HasCollision q := by
  rw [quaternionVandermonde, quaternion_list_prod_eq_zero_iff, List.mem_flatMap,
    hasCollision_iff_exists_ne]
  constructor
  · rintro ⟨i, _, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨j, hj, hsub⟩
    rw [List.mem_filter, decide_eq_true_eq] at hj
    exact ⟨i, j, ne_of_lt hj.2, sub_eq_zero.mp hsub⟩
  · rintro ⟨i, j, hij, heq⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, ?_, sub_eq_zero.mpr heq⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hlt⟩
    · refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, ?_, sub_eq_zero.mpr heq.symm⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hgt⟩

/-- Because quaternions do not commute, the quaternionic Vandermonde product in $d = 4$ is not
antisymmetric under particle permutations and thus fails Property 1 (`main.tex` line 221). -/
theorem not_isAntisymmetric_quaternionVandermonde :
    ¬ IsAntisymmetricOn (Set.univ : Set (Fin 3 → Quaternion ℝ)) quaternionVandermonde := by
  intro hanti
  let q : Fin 3 → Quaternion ℝ := ![0, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]
  let σ : Perm (Fin 3) := Equiv.swap 0 1
  have h1 := hanti σ (mem_univ q)
  rw [Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at h1
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
  have hq3 : ∀ f : Fin 3 → Quaternion ℝ,
      quaternionVandermonde f = (f 0 - f 1) * ((f 0 - f 2) * ((f 1 - f 2) * 1)) :=
    fun _ ↦ rfl
  have hlhs : quaternionVandermonde q = ⟨0, 1, 1, 0⟩ := by
    rw [hq3]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ext <;> simp
  have hrhs : quaternionVandermonde (permAction σ q) = ⟨0, -1, 1, 0⟩ := by
    rw [hq3]
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [permAction_apply, σ, q, Equiv.swap_apply_left, Equiv.swap_apply_right, h2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ext <;> simp
  rw [hlhs, hrhs] at h1
  have hj := congrArg QuaternionAlgebra.imJ h1
  simp at hj
  norm_num at hj

end QuaternionCounterexample

section PeriodicBoundaryConditions

/-- Direct and reciprocal supercell bases $\{\mathbf{L}_l\}_{l=1}^d$ and
$\{\mathbf{g}_k\}_{k=1}^d$ in $\mathbb{R}^d$ satisfying
$\mathbf{g}_k \cdot \mathbf{L}_l = 2\pi \delta_{kl}$ (`main.tex` Subsection 2.2, Eqs. (7)–(9)). -/
structure ReciprocalBasis (d : ℕ) where
  /-- Direct supercell lattice basis vectors $\mathbf{L}_1, \dots, \mathbf{L}_d$. -/
  L : Fin d → EuclideanSpace ℝ (Fin d)
  /-- Reciprocal supercell basis vectors $\mathbf{g}_1, \dots, \mathbf{g}_d$. -/
  g : Fin d → EuclideanSpace ℝ (Fin d)
  /-- Linear independence of the direct supercell basis vectors. -/
  linearIndependent_L : LinearIndependent ℝ L
  /-- Reciprocal duality relation
  $\langle \mathbf{g}_k, \mathbf{L}_l \rangle = 2\pi \delta_{kl}$. -/
  dual_rel : ∀ k l : Fin d, inner ℝ (g k) (L l) = if k = l then 2 * Real.pi else 0

/-- Existence of a standard cubic supercell and reciprocal basis in every dimension $d$. -/
theorem ReciprocalBasis.exists_standard (d : ℕ) : Nonempty (ReciprocalBasis d) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨
    { L := fun l ↦ b l
      g := fun k ↦ (2 * Real.pi) • b k
      linearIndependent_L := b.toBasis.linearIndependent
      dual_rel := fun k l ↦ by
        rw [real_inner_smul_left, b.inner_eq_ite]
        simp }⟩

/-- Reciprocal lattice vector $\mathbf{k}(\mathbf{m}) = \sum_{l=1}^d m_l \mathbf{g}_l$
associated to integer mode indices $\mathbf{m} \in \mathbb{Z}^d$ (`main.tex` Eq. (9)). -/
@[expose] noncomputable def ReciprocalBasis.reciprocalVector {d : ℕ} (B : ReciprocalBasis d)
    (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin d, (m l : ℝ) • B.g l

@[simp]
lemma ReciprocalBasis.reciprocalVector_apply {d : ℕ} (B : ReciprocalBasis d) (m : Fin d → ℤ) :
    B.reciprocalVector m = ∑ l : Fin d, (m l : ℝ) • B.g l :=
  rfl

lemma ReciprocalBasis.reciprocalVector_zero {d : ℕ} (B : ReciprocalBasis d) :
    B.reciprocalVector 0 = 0 := by
  simp [ReciprocalBasis.reciprocalVector]

lemma ReciprocalBasis.reciprocalVector_neg {d : ℕ} (B : ReciprocalBasis d) (m : Fin d → ℤ) :
    B.reciprocalVector (-m) = -B.reciprocalVector m := by
  simp [ReciprocalBasis.reciprocalVector, Finset.sum_neg_distrib]

/-- A vector $\mathbf{w} \in \mathbb{R}^d$ defines an incommensurate direction in reciprocal
space when $\langle \mathbf{w}, \mathbf{k}(\mathbf{m}) \rangle = 0$ implies $\mathbf{m} = 0$
(`main.tex` line 252). -/
def IsIncommensurate {d : ℕ} (B : ReciprocalBasis d) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ m : Fin d → ℤ, inner ℝ w (B.reciprocalVector m) = 0 → m = 0

lemma IsIncommensurate.eq_zero_of_inner_eq_zero {d : ℕ} {B : ReciprocalBasis d}
    {w : EuclideanSpace ℝ (Fin d)} (hw : IsIncommensurate B w) {m : Fin d → ℤ}
    (hm : inner ℝ w (B.reciprocalVector m) = 0) : m = 0 :=
  hw m hm

/-- Existence of an incommensurate direction $\mathbf{w} \in \mathbb{R}^d$ in every spatial
dimension $d$, constructed explicitly as $\mathbf{w} = \sum_{l=0}^{d-1} \pi^l \mathbf{L}_l$
using the transcendence of $\pi$ over $\mathbb{Q}$ (`main.tex` line 253). -/
theorem ReciprocalBasis.exists_incommensurate {d : ℕ} (B : ReciprocalBasis d) :
    ∃ w : EuclideanSpace ℝ (Fin d), IsIncommensurate B w := by
  refine ⟨∑ l : Fin d, (Real.pi ^ l.val) • B.L l, ?_⟩
  intro m hm
  have hinner : inner ℝ (∑ l : Fin d, (Real.pi ^ l.val) • B.L l) (B.reciprocalVector m) =
      (2 * Real.pi) * ∑ l : Fin d, (m l : ℝ) * Real.pi ^ l.val := by
    rw [ReciprocalBasis.reciprocalVector_apply, sum_inner]
    have hterm : ∀ l : Fin d,
        inner ℝ ((Real.pi ^ l.val) • B.L l) (∑ k : Fin d, (m k : ℝ) • B.g k) =
          (2 * Real.pi) * ((m l : ℝ) * Real.pi ^ l.val) := by
      intro l
      rw [inner_sum]
      have hsummand : ∀ k : Fin d,
          inner ℝ ((Real.pi ^ l.val) • B.L l) ((m k : ℝ) • B.g k) =
            if k = l then (2 * Real.pi) * ((m l : ℝ) * Real.pi ^ l.val) else 0 := by
        intro k
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (B.g k) (B.L l),
          B.dual_rel]
        split_ifs with hkl
        · subst hkl; ring
        · simp
      rw [Finset.sum_congr rfl fun k _ ↦ hsummand k, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hinner, mul_eq_zero] at hm
  have hsum0 : ∑ l : Fin d, (m l : ℝ) * Real.pi ^ l.val = 0 := by
    rcases hm with hpi | hsum0
    · exact False.elim (mul_ne_zero two_ne_zero Real.pi_ne_zero hpi)
    · exact hsum0
  let p : Polynomial ℚ := ∑ l : Fin d, Polynomial.monomial l.val (m l : ℚ)
  have haeval : Polynomial.aeval Real.pi p = 0 := by
    dsimp only [p]
    rw [map_sum]
    simp only [Polynomial.aeval_monomial, eq_ratCast, Rat.cast_intCast]
    exact hsum0
  have hp0 : p = 0 := transcendental_iff.mp Real.transcendental_rat_pi p haeval
  ext l
  have hcoeff_sum : ∀ s : Finset (Fin d),
      (∑ k ∈ s, Polynomial.monomial k.val (m k : ℚ)).coeff l.val =
        ∑ k ∈ s, (Polynomial.monomial k.val (m k : ℚ)).coeff l.val := by
    intro s
    classical
    refine Finset.induction_on s (by simp) fun a s has ih ↦ ?_
    rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ih]
  have hcoeff := congrArg (fun q : Polynomial ℚ ↦ q.coeff l.val) hp0
  dsimp only [p] at hcoeff
  rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
  have hterm : (∑ k : Fin d, (Polynomial.monomial k.val (m k : ℚ)).coeff l.val) = (m l : ℚ) := by
    rw [Finset.sum_eq_single l]
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
    · intro k _ hkl
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · exact False.elim (hkl (Fin.ext (by omega)))
      · rfl
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  rw [hterm] at hcoeff
  exact Int.cast_eq_zero.mp hcoeff

/-- Scalar signature encoder on reciprocal-lattice configurations $\mathbf{K} = (\mathbf{m}_1,
\dots, \mathbf{m}_N) \in (\mathbb{Z}^d)^N$ in arbitrary dimension $d$ under periodic boundary
conditions, $\eta(\mathbf{K}) = \prod_{i < j} \langle \mathbf{w}, \mathbf{k}_i - \mathbf{k}_j
\rangle$ (`main.tex` Subsection 2.2, Eqs. (10)–(11)). -/
noncomputable def reciprocalSignatureEncoder {d : ℕ} (B : ReciprocalBasis d)
    (w : EuclideanSpace ℝ (Fin d)) {N : ℕ} (K : Fin N → Fin d → ℤ) : ℝ :=
  pairProductEncoder (fun m : Fin d → ℤ ↦ inner ℝ w (B.reciprocalVector m)) K

@[simp]
lemma reciprocalSignatureEncoder_apply {d : ℕ} (B : ReciprocalBasis d)
    (w : EuclideanSpace ℝ (Fin d)) {N : ℕ} (K : Fin N → Fin d → ℤ) :
    reciprocalSignatureEncoder B w K =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        inner ℝ w (B.reciprocalVector (K i) - B.reciprocalVector (K j)) := by
  dsimp only [reciprocalSignatureEncoder, pairProductEncoder]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  simp [ReciprocalBasis.reciprocalVector, sub_smul, Finset.sum_sub_distrib]

/-- For every spatial dimension $d$, particle number $N$, reciprocal supercell basis $B$, and
incommensurate direction $\mathbf{w}$, `reciprocalSignatureEncoder B w` is a valid signature
encoder on any domain $\Omega \subseteq (\mathbb{Z}^d)^N$ (`main.tex` lines 253–254). -/
theorem isSignatureEncoder_reciprocalSignatureEncoder {d : ℕ} (B : ReciprocalBasis d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : IsIncommensurate B w) {N : ℕ}
    (Ω : Set (Fin N → Fin d → ℤ)) :
    IsSignatureEncoderOn Ω (reciprocalSignatureEncoder B w) := by
  have hcont : Continuous fun m : Fin d → ℤ ↦ inner ℝ w (B.reciprocalVector m) :=
    continuous_of_discreteTopology
  refine isSignatureEncoder_pairProductEncoder hcont ?_ ?_ Ω
  · intro m
    rw [B.reciprocalVector_neg, inner_neg_right]
  · intro m
    refine ⟨hw m, ?_⟩
    rintro rfl
    rw [B.reciprocalVector_zero, inner_zero_right]

end PeriodicBoundaryConditions

end Papers.arxiv_2510_11431
