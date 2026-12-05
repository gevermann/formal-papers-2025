module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Moosbauer, Michael Poole, "Flip
   Graphs with Symmetry and New Matrix Multiplication Schemes", arXiv:2502.04514,
   https://arxiv.org/abs/2502.04514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_04514.Algorithm

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Brent Equations, Hensel Lifting, `6 × 6` Replacement Identity, Exponents, and Witnesses

This module formalizes Sections 5, 6, 7, and 9 (`main.tex:668-772, 814-826`) of Jakob Moosbauer
and Michael Poole, *Flip Graphs with Symmetry and New Matrix Multiplication Schemes*
(`arXiv:2502.04514`), together with Case 1 set-collision counterexamples and non-vacuity witnesses:

* Section 6 (`\label{sec:lifting}`, `main.tex:694-737`):
  - Cyclic Brent equations (`CyclicBrentEquations`), their unconditional equivalence with the
    indexed cyclic-orbit sum (`cyclicBrent_iff_indexed_sum`), their repaired set-union equivalence
    under disjoint full `C₃`-orbits (`cyclicBrent_iff_isMatMulScheme`), a Case 1 counterexample
    over `ℚ` (`cyclicBrent_set_literal_counterexample`) showing why full-orbit disjointness is
    required, and reduction of integer solutions to arbitrary commutative rings
    (`cyclicBrent_int_to_commRing`).
  - Hensel lifting (`main.tex:718-726`): exact Taylor expansion (`cyclicBrentPoly_add_scale`),
    divisibility by `2 ^ m` (`hensel_ansatz_divisible`), equivalence of order-`(m + 1)`
    refinements with the `ZMod 2`-linear system (`hensel_lift_mod_pow_succ_iff`), and the
    unsolvability obstruction (`hensel_no_refinement_of_inconsistent_linear_system`).
* Section 7 (`\label{sec:starting-points}`, `main.tex:747-771`): the `6 × 6` diagonal-orbit
  replacement identity (`diag6x6_replacement_identity`, `diag6x6_replacement_identity_zmod2`, and
  `diag6x6_rank_reduction_zmod2`) replacing `7` tensors by `3` (`157 → 153`).
* Section 5 & Section 9 (`main.tex:670-686, 822-825`): explicit diagonal partitions for `n = 5`
  and `n = 6`, asymptotic exponent inequalities `log 91 / log 5 < log 7 / log 2` and
  `log 152 / log 6 < log 7 / log 2`, and bridges to
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`.
* Case 1 counterexample to the literal unguarded set-union form of Theorem 4
  (`orbit_flip_literal_counterexample`) and joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2502_04514

section CyclicBrentAndHensel

/-- The cyclic Brent trilinear polynomial evaluated at coordinate `(i₁, i₂, j₁, j₂, k₁, k₂)`
(`main.tex:709-711`). -/
def cyclicBrentPoly {n k : ℕ} {R : Type*} [CommRing R]
    (α β γ : Fin k → Matrix (Fin n) (Fin n) R) (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) : R :=
  ∑ l : Fin k,
    (α l i₁ i₂ * β l j₁ j₂ * γ l k₁ k₂ +
      α l j₁ j₂ * β l k₁ k₂ * γ l i₁ i₂ +
      α l k₁ k₂ * β l i₁ i₂ * γ l j₁ j₂)

/-- First-order directional derivative (Jacobian linear map) of `cyclicBrentPoly` at `(α, β, γ)`
in direction `(δα, δβ, δγ)` (`main.tex:720-724`). -/
def cyclicBrentDeriv {n k : ℕ} {R : Type*} [CommRing R]
    (α β γ δα δβ δγ : Fin k → Matrix (Fin n) (Fin n) R) (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) : R :=
  ∑ l : Fin k,
    ((δα l i₁ i₂ * β l j₁ j₂ * γ l k₁ k₂ +
        α l i₁ i₂ * δβ l j₁ j₂ * γ l k₁ k₂ +
        α l i₁ i₂ * β l j₁ j₂ * δγ l k₁ k₂) +
      (δα l j₁ j₂ * β l k₁ k₂ * γ l i₁ i₂ +
        α l j₁ j₂ * δβ l k₁ k₂ * γ l i₁ i₂ +
        α l j₁ j₂ * β l k₁ k₂ * δγ l i₁ i₂) +
      (δα l k₁ k₂ * β l i₁ i₂ * γ l j₁ j₂ +
        α l k₁ k₂ * δβ l i₁ i₂ * γ l j₁ j₂ +
        α l k₁ k₂ * β l i₁ i₂ * δγ l j₁ j₂))

/-- The cyclic Brent equations (`main.tex:708-714`) for `k` orbit representatives
`α_l ⊗ β_l ⊗ γ_l` with constant diagonal-partition terms `T`. -/
def CyclicBrentEquations {n k : ℕ} {K : Type*} [CommRing K]
    (α β γ : Fin k → Matrix (Fin n) (Fin n) K) (T : Finset (MatTensor n K)) : Prop :=
  ∀ i₁ i₂ j₁ j₂ k₁ k₂ : Fin n,
    cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ =
      toCslibTensor n K (matMulTensor n K - ∑ t ∈ T, t) (i₁, i₂) (j₁, j₂) (k₁, k₂)

/-- Explicit bijection `Fin 3 ≃ symC3 n K` enumerating `{1, c, c²}`. -/
private noncomputable def fin3EquivSymC3 (n : ℕ) (K : Type*) [CommRing K] : Fin 3 ≃ symC3 n K :=
  Equiv.ofBijective
    (fun i : Fin 3 ↦ match i with
      | 0 => ⟨1, (symC3 n K).one_mem⟩
      | 1 => ⟨symC3Gen n K, symC3Gen_mem_symC3 n K⟩
      | 2 => ⟨(symC3Gen n K) ^ 2, (symC3 n K).pow_mem (symC3Gen_mem_symC3 n K) 2⟩)
    (by
      let _ : Fintype (symC3 n K) := Fintype.ofFinite (symC3 n K)
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
      · rintro ⟨g, hg⟩
        rcases (mem_symC3_iff g).mp hg with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_symC3])

/-- Summing a `symC3 n K`-action over all `g : symC3 n K` equals `t + c • t + c² • t`. -/
theorem sum_symC3_smul_eq {n : ℕ} {K : Type*} [CommRing K] (t : MatTensor n K)
    [Fintype (symC3 n K)] :
    (∑ g : symC3 n K, (g : SymmetryGroup n K) • t) =
      t + symC3Gen n K • t + (symC3Gen n K) ^ 2 • t := by
  rw [← Equiv.sum_comp (fin3EquivSymC3 n K)]
  simp only [Fin.sum_univ_three, fin3EquivSymC3, Equiv.ofBijective_apply, one_smul]

/-- **Unconditional indexed-sum characterization of the cyclic Brent equations
(`main.tex:706-714`)**: `CyclicBrentEquations α β γ T` holds if and only if the indexed cyclic
sums of `α_l ⊗ β_l ⊗ γ_l` plus `∑ t ∈ T, t` equal `matMulTensor n K`. -/
theorem cyclicBrent_iff_indexed_sum {n k : ℕ} {K : Type*} [CommRing K]
    (α β γ : Fin k → Matrix (Fin n) (Fin n) K) (T : Finset (MatTensor n K)) :
    CyclicBrentEquations α β γ T ↔
      (∑ l : Fin k,
        (pureTensor (α l) (β l) (γ l) +
          symC3Gen n K • pureTensor (α l) (β l) (γ l) +
          (symC3Gen n K) ^ 2 • pureTensor (α l) (β l) (γ l))) +
        ∑ t ∈ T, t = matMulTensor n K := by
  rw [← eq_sub_iff_add_eq]
  constructor
  · intro h
    apply ext_toCslibTensor
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₁, k₂⟩
    rw [← h i₁ i₂ j₁ j₂ k₁ k₂, cyclicBrentPoly]
    simp only [map_sum, map_add, Finset.sum_apply, Pi.add_apply, sq, mul_smul,
      symC3Gen_smul_pureTensor, toCslibTensor_pureTensor]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · intro h i₁ i₂ j₁ j₂ k₁ k₂
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) h)
      (i₁, i₂)) (j₁, j₂)) (k₁, k₂)
    rw [← hc, cyclicBrentPoly]
    simp only [map_sum, map_add, Finset.sum_apply, Pi.add_apply, sq, mul_smul,
      symC3Gen_smul_pureTensor, toCslibTensor_pureTensor]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- **Set-theoretic cyclic Brent theorem (`main.tex:706-714`)**: When the `k` cyclic orbits
`C₃ · (α_l ⊗ β_l ⊗ γ_l)` are pairwise disjoint full orbits of size `3` and disjoint from `T`
(where `T` consists of `C₃`-invariant rank-one tensors), `CyclicBrentEquations α β γ T` is
equivalent to `(⋃ l, C₃ · s_l) ∪ T` being a matrix multiplication scheme (which is automatically
`C₃`-invariant). -/
theorem cyclicBrent_iff_isMatMulScheme {n k : ℕ} {K : Type*} [CommRing K]
    [DecidableEq (MatTensor n K)]
    (α β γ : Fin k → Matrix (Fin n) (Fin n) K) (T : Finset (MatTensor n K))
    (hT_r1 : ∀ t ∈ T, IsRankOne t)
    (hT_inv : IsGInvariant (symC3 n K) T)
    (hfull : ∀ l : Fin k,
      (orbitFinset (symC3 n K) (pureTensor (α l) (β l) (γ l))).card = 3)
    (hdisj_orbits : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun l ↦ orbitFinset (symC3 n K) (pureTensor (α l) (β l) (γ l)))
    (hdisj_T : ∀ l : Fin k,
      Disjoint (orbitFinset (symC3 n K) (pureTensor (α l) (β l) (γ l))) T) :
    let U : Finset (MatTensor n K) :=
      ((Finset.univ : Finset (Fin k)).biUnion
        fun l ↦ orbitFinset (symC3 n K) (pureTensor (α l) (β l) (γ l))) ∪ T
    IsGInvariant (symC3 n K) U ∧ (CyclicBrentEquations α β γ T ↔ IsMatMulScheme U) := by
  classical
  let _ : Fintype (symC3 n K) := Fintype.ofFinite (symC3 n K)
  dsimp only
  set S_orbs := (Finset.univ : Finset (Fin k)).biUnion
    fun l ↦ orbitFinset (symC3 n K) (pureTensor (α l) (β l) (γ l))
  have hS_inv : IsGInvariant (symC3 n K) S_orbs := by
    rw [isGInvariant_iff]
    intro g hg x hx
    rcases Finset.mem_biUnion.mp hx with ⟨l, hl, hxl⟩
    exact Finset.mem_biUnion.mpr
      ⟨l, hl, (isGInvariant_iff _ _).mp (isGInvariant_orbitFinset (symC3 n K) _) g hg x hxl⟩
  have hU_r1 : ∀ x ∈ S_orbs ∪ T, IsRankOne x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_biUnion.mp hx with ⟨l, _, hxl⟩
      rcases mem_orbitFinset_iff.mp hxl with ⟨g, _, rfl⟩
      exact smul_isRankOne g (isRankOne_pureTensor _ _ _)
    · exact hT_r1 x hx
  have hdisj_ST : Disjoint S_orbs T :=
    Finset.disjoint_left.mpr fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨l, _, hxl⟩
      exact Finset.disjoint_left.mp (hdisj_T l) hxl
  have hsum_U : ∑ x ∈ S_orbs ∪ T, x =
      (∑ l : Fin k,
        (pureTensor (α l) (β l) (γ l) +
          symC3Gen n K • pureTensor (α l) (β l) (γ l) +
          (symC3Gen n K) ^ 2 • pureTensor (α l) (β l) (γ l))) +
        ∑ t ∈ T, t := by
    rw [Finset.sum_union hdisj_ST, Finset.sum_biUnion hdisj_orbits]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul := sum_smul_eq_stabilizer_smul_sum_orbitFinset (symC3 n K)
      (pureTensor (α l) (β l) (γ l))
    rw [sum_symC3_smul_eq, natCard_symC3, hfull l, Nat.div_self (by decide), one_smul] at hmul
    exact hmul.symm
  refine ⟨isGInvariant_union hS_inv hT_inv, ?_⟩
  rw [cyclicBrent_iff_indexed_sum, isMatMulScheme_iff, ← hsum_U]
  exact ⟨fun h ↦ ⟨hU_r1, h⟩, fun h ↦ h.2⟩

/-- **Case 1 Counterexample to the literal unguarded set-union equivalence in Section 6
(`main.tex:706-713`)**: Over `ℚ` with `n = 1`, `k = 1`, `T = ∅`, and `s₁ = E₀₀ ⊗ E₀₀ ⊗ E₀₀`
(which is `C₃`-fixed, having orbit size `1` instead of `3`), the union `(C₃ · s₁) ∪ T = {s₁}`
IS a `C₃`-invariant matrix multiplication scheme, yet the cyclic Brent equations fail (`3 ≠ 1`). -/
theorem cyclicBrent_set_literal_counterexample :
    ∃ (α β γ : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ) (T : Finset (MatTensor 1 ℚ)),
      IsMatMulScheme (n := 1) (K := ℚ)
        (by classical exact
          ((Finset.univ : Finset (Fin 1)).biUnion
            fun l ↦ orbitFinset (symC3 1 ℚ) (pureTensor (α l) (β l) (γ l))) ∪ T) ∧
      IsGInvariant (n := 1) (K := ℚ) (symC3 1 ℚ)
        (by classical exact
          ((Finset.univ : Finset (Fin 1)).biUnion
            fun l ↦ orbitFinset (symC3 1 ℚ) (pureTensor (α l) (β l) (γ l))) ∪ T) ∧
      ¬ CyclicBrentEquations α β γ T := by
  classical
  let E : Matrix (Fin 1) (Fin 1) ℚ := matUnit 0 0
  let α : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ := fun _ ↦ E
  let s : MatTensor 1 ℚ := pureTensor E E E
  have hs_fix : ∀ g ∈ symC3 1 ℚ, g • s = s := by
    intro g hg
    rcases (mem_symC3_iff g).mp hg with rfl | rfl | rfl
    · exact one_smul _ _
    · exact symC3Gen_smul_pureTensor E E E
    · rw [sq, mul_smul, symC3Gen_smul_pureTensor, symC3Gen_smul_pureTensor]
  have horb : orbitFinset (symC3 1 ℚ) s = {s} := by
    ext x
    simp only [mem_orbitFinset_iff, Finset.mem_singleton]
    exact ⟨fun ⟨g, hg, h⟩ ↦ h ▸ hs_fix g hg, fun h ↦ ⟨1, (symC3 1 ℚ).one_mem, by rw [one_smul, h]⟩⟩
  have hU_eq : ((Finset.univ : Finset (Fin 1)).biUnion
      fun l ↦ orbitFinset (symC3 1 ℚ) (pureTensor (α l) (α l) (α l))) ∪ ∅ = {s} := by
    simp [α, s, horb]
  refine ⟨α, α, α, ∅, ?_, ?_, ?_⟩
  · rw [hU_eq, isMatMulScheme_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hx]
      exact isRankOne_pureTensor E E E
    · rw [Finset.sum_singleton]
      apply ext_toCslibTensor
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₁, k₂⟩
      fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂; fin_cases k₁; fin_cases k₂
      simp [s, E]
  · rw [hU_eq, ← horb]
    exact isGInvariant_orbitFinset (symC3 1 ℚ) s
  · intro hcb
    have h0 := hcb 0 0 0 0 0 0
    simp [cyclicBrentPoly, α, E] at h0

private lemma toCslibTensor_sum_diagPartitionTensors {n : ℕ} (R : Type*) [CommRing R]
    [Nontrivial R] [DecidableEq (MatTensor n R)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) :
    toCslibTensor n R (∑ t ∈ diagPartitionTensors R P, t) (i₁, i₂) (j₁, j₂) (k₁, k₂) =
      if i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ (∃ p ∈ P.parts, i₁ ∈ p ∧ j₁ ∈ p ∧ k₁ ∈ p)
      then 1 else 0 := by
  have hinj : Set.InjOn (diagTensor R) (P.parts : Set (Finset (Fin n))) := by
    intro p hp q hq hEq
    rcases P.nonempty_of_mem_parts hp with ⟨m, hm⟩
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n R) hEq)
      (m, m)) (m, m)) (m, m)
    simp only [toCslibTensor_diagTensor, true_and, and_self, hm, ↓reduceIte] at hc
    by_cases hmq : m ∈ q
    · exact P.eq_of_mem_parts hp hq hm hmq
    · simp only [hmq, ↓reduceIte] at hc
      exact absurd hc one_ne_zero
  have hT_eq : diagPartitionTensors R P = P.parts.image (diagTensor R) := by
    ext x; simp [mem_diagPartitionTensors_iff]
  rw [hT_eq, Finset.sum_image hinj, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [toCslibTensor_diagTensor]
  by_cases hcond : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ (∃ p ∈ P.parts, i₁ ∈ p ∧ j₁ ∈ p ∧ k₁ ∈ p)
  · rcases hcond with ⟨hi, hj, hk, p₀, hp₀, hi₀, hj₀, hk₀⟩
    subst hi; subst hj; subst hk
    have hex : ∃ p ∈ P.parts, i₁ ∈ p ∧ j₁ ∈ p ∧ k₁ ∈ p := ⟨p₀, hp₀, hi₀, hj₀, hk₀⟩
    simp only [true_and, hex, ↓reduceIte]
    rw [Finset.sum_eq_single p₀]
    · simp [hi₀, hj₀, hk₀]
    · intro p hp hne
      have hnot : i₁ ∉ p := fun hip ↦ hne (P.eq_of_mem_parts hp hp₀ hip hi₀)
      simp [hnot]
    · intro hnot; exact absurd hp₀ hnot
  · simp only [hcond, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro p hp
    by_cases h1 : i₁ = i₂ ∧ i₁ ∈ p ∧ j₁ = j₂ ∧ j₁ ∈ p ∧ k₁ = k₂ ∧ k₁ ∈ p
    · exact absurd ⟨h1.1, h1.2.2.1, h1.2.2.2.2.1, ⟨p, hp, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩⟩ hcond
    · simp [h1]

/-- Any integer solution to the cyclic Brent equations for a diagonal partition `P` reduces to a
valid solution over every commutative ring `K` (`main.tex:687-688, 695-696`). -/
theorem cyclicBrent_int_to_commRing {n k : ℕ}
    (α β γ : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hZ : CyclicBrentEquations α β γ (by classical exact diagPartitionTensors ℤ P))
    (K : Type*) [CommRing K] :
    CyclicBrentEquations
      (fun l ↦ (α l).map (Int.cast : ℤ → K))
      (fun l ↦ (β l).map (Int.cast : ℤ → K))
      (fun l ↦ (γ l).map (Int.cast : ℤ → K))
      (by classical exact diagPartitionTensors K P) := by
  classical
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have hcast_lhs :
      cyclicBrentPoly
        (fun l ↦ (α l).map (Int.cast : ℤ → K))
        (fun l ↦ (β l).map (Int.cast : ℤ → K))
        (fun l ↦ (γ l).map (Int.cast : ℤ → K)) i₁ i₂ j₁ j₂ k₁ k₂ =
      ((cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ : ℤ) : K) := by
    simp [cyclicBrentPoly]
  by_cases htriv : Subsingleton K
  · exact Subsingleton.elim _ _
  · have _ : Nontrivial K := not_subsingleton_iff_nontrivial.mp htriv
    rw [hcast_lhs, hZ i₁ i₂ j₁ j₂ k₁ k₂]
    simp only [map_sub, Pi.sub_apply, toCslibTensor_matMulTensor_apply,
      toCslibTensor_sum_diagPartitionTensors]
    push_cast
    split_ifs <;> simp

/-- `cyclicBrentDeriv` is additive in the perturbation `(δα, δβ, δγ)`. -/
theorem cyclicBrentDeriv_add {n k : ℕ} {R : Type*} [CommRing R]
    (α β γ δα₁ δβ₁ δγ₁ δα₂ δβ₂ δγ₂ : Fin k → Matrix (Fin n) (Fin n) R)
    (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) :
    cyclicBrentDeriv α β γ (δα₁ + δα₂) (δβ₁ + δβ₂) (δγ₁ + δγ₂) i₁ i₂ j₁ j₂ k₁ k₂ =
      cyclicBrentDeriv α β γ δα₁ δβ₁ δγ₁ i₁ i₂ j₁ j₂ k₁ k₂ +
      cyclicBrentDeriv α β γ δα₂ δβ₂ δγ₂ i₁ i₂ j₁ j₂ k₁ k₂ := by
  simp only [cyclicBrentDeriv, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- `cyclicBrentDeriv` is homogeneous in the perturbation `(δα, δβ, δγ)`. -/
theorem cyclicBrentDeriv_smul {n k : ℕ} {R : Type*} [CommRing R]
    (α β γ δα δβ δγ : Fin k → Matrix (Fin n) (Fin n) R) (s : R)
    (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) :
    cyclicBrentDeriv α β γ (s • δα) (s • δβ) (s • δγ) i₁ i₂ j₁ j₂ k₁ k₂ =
      s * cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ := by
  simp only [cyclicBrentDeriv, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Exact first-order Taylor expansion of `cyclicBrentPoly` for an order-`t` perturbation:
`F(α + t δα, β + t δβ, γ + t δγ) = F(α, β, γ) + t · DF(α, β, γ)(δα, δβ, δγ) + t² · Q`. -/
theorem cyclicBrentPoly_add_scale {n k : ℕ} {R : Type*} [CommRing R]
    (α β γ δα δβ δγ : Fin k → Matrix (Fin n) (Fin n) R) (t : R)
    (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) :
    ∃ Q : R,
      cyclicBrentPoly (fun l ↦ α l + t • δα l) (fun l ↦ β l + t • δβ l)
        (fun l ↦ γ l + t • δγ l) i₁ i₂ j₁ j₂ k₁ k₂ =
      cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ +
        t * cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ + t ^ 2 * Q := by
  let qterm : R → R → R → R → R → R → R := fun a b c da db dc ↦
    da * db * c + da * b * dc + a * db * dc + t * (da * db * dc)
  refine ⟨∑ l : Fin k,
    (qterm (α l i₁ i₂) (β l j₁ j₂) (γ l k₁ k₂) (δα l i₁ i₂) (δβ l j₁ j₂) (δγ l k₁ k₂) +
      qterm (α l j₁ j₂) (β l k₁ k₂) (γ l i₁ i₂) (δα l j₁ j₂) (δβ l k₁ k₂) (δγ l i₁ i₂) +
      qterm (α l k₁ k₂) (β l i₁ i₂) (γ l j₁ j₂) (δα l k₁ k₂) (δβ l i₁ i₂) (δγ l j₁ j₂)), ?_⟩
  simp only [cyclicBrentPoly, cyclicBrentDeriv, qterm, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Hensel lifting divisibility (`main.tex:722`)**: plugging a `2 ^ m`-ansatz into the cyclic
Brent equations around an order-`m` solution always produces a residual divisible by `2 ^ m`. -/
theorem hensel_ansatz_divisible {n k : ℕ}
    (α β γ δα δβ δγ : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (target : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℤ)
    {m : ℕ}
    (hsol : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      ((2 : ℤ) ^ m) ∣ cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂)
    (i₁ i₂ j₁ j₂ k₁ k₂ : Fin n) :
    ((2 : ℤ) ^ m) ∣
      cyclicBrentPoly (fun l ↦ α l + ((2 : ℤ) ^ m) • δα l)
        (fun l ↦ β l + ((2 : ℤ) ^ m) • δβ l)
        (fun l ↦ γ l + ((2 : ℤ) ^ m) • δγ l) i₁ i₂ j₁ j₂ k₁ k₂ -
        target i₁ i₂ j₁ j₂ k₁ k₂ := by
  rcases cyclicBrentPoly_add_scale α β γ δα δβ δγ ((2 : ℤ) ^ m) i₁ i₂ j₁ j₂ k₁ k₂ with ⟨Q, hQ⟩
  rw [hQ]
  have h1 : cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ +
      (2 : ℤ) ^ m * cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ +
      ((2 : ℤ) ^ m) ^ 2 * Q - target i₁ i₂ j₁ j₂ k₁ k₂ =
      (cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂) +
      (2 : ℤ) ^ m * (cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ +
        (2 : ℤ) ^ m * Q) := by
    ring
  rw [h1]
  exact dvd_add (hsol i₁ i₂ j₁ j₂ k₁ k₂) (dvd_mul_right _ _)

/-- **Hensel lifting step (`main.tex:718-726`)**: for `1 ≤ m` and an order-`m` solution
`(α, β, γ)` modulo `2 ^ m`, the perturbed tuple `(α + 2 ^ m δα, β + 2 ^ m δβ, γ + 2 ^ m δγ)` is
an order-`(m + 1)` solution modulo `2 ^ (m + 1)` **if and only if** `(δα, δβ, δγ) mod 2` solves
the linear system over `ZMod 2` given by `cyclicBrentDeriv`. -/
theorem hensel_lift_mod_pow_succ_iff {n k : ℕ}
    (α β γ δα δβ δγ : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (target : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℤ)
    {m : ℕ} (hm : 1 ≤ m)
    (hsol : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      ((2 : ℤ) ^ m) ∣ cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂) :
    (∀ i₁ i₂ j₁ j₂ k₁ k₂,
      ((2 : ℤ) ^ (m + 1)) ∣
        cyclicBrentPoly (fun l ↦ α l + ((2 : ℤ) ^ m) • δα l)
          (fun l ↦ β l + ((2 : ℤ) ^ m) • δβ l)
          (fun l ↦ γ l + ((2 : ℤ) ^ m) • δγ l) i₁ i₂ j₁ j₂ k₁ k₂ -
          target i₁ i₂ j₁ j₂ k₁ k₂) ↔
    (∀ i₁ i₂ j₁ j₂ k₁ k₂,
      cyclicBrentDeriv
        (fun l ↦ (α l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (β l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (γ l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (δα l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (δβ l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (δγ l).map (Int.cast : ℤ → ZMod 2)) i₁ i₂ j₁ j₂ k₁ k₂ =
      -((((cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂) /
        ((2 : ℤ) ^ m) : ℤ) : ZMod 2))) := by
  have h2m_ne : ((2 : ℤ) ^ m) ≠ 0 := by positivity
  have h2_dvd_2m : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self 2 (by omega)
  have hcast_deriv : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      cyclicBrentDeriv
        (fun l ↦ (α l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (β l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (γ l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (δα l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (δβ l).map (Int.cast : ℤ → ZMod 2))
        (fun l ↦ (δγ l).map (Int.cast : ℤ → ZMod 2)) i₁ i₂ j₁ j₂ k₁ k₂ =
      ((cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ : ℤ) : ZMod 2) := by
    intro i₁ i₂ j₁ j₂ k₁ k₂
    simp [cyclicBrentDeriv]
  have hpoint : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      (((2 : ℤ) ^ (m + 1)) ∣
        cyclicBrentPoly (fun l ↦ α l + ((2 : ℤ) ^ m) • δα l)
          (fun l ↦ β l + ((2 : ℤ) ^ m) • δβ l)
          (fun l ↦ γ l + ((2 : ℤ) ^ m) • δγ l) i₁ i₂ j₁ j₂ k₁ k₂ -
          target i₁ i₂ j₁ j₂ k₁ k₂) ↔
      ((cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ : ℤ) : ZMod 2) =
        -((((cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂) /
          ((2 : ℤ) ^ m) : ℤ) : ZMod 2)) := by
    intro i₁ i₂ j₁ j₂ k₁ k₂
    rcases cyclicBrentPoly_add_scale α β γ δα δβ δγ ((2 : ℤ) ^ m) i₁ i₂ j₁ j₂ k₁ k₂ with ⟨Q, hQ⟩
    set r₀ := cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂
    set q := r₀ / ((2 : ℤ) ^ m)
    have hr₀ : r₀ = (2 : ℤ) ^ m * q := (Int.mul_ediv_cancel' (hsol i₁ i₂ j₁ j₂ k₁ k₂)).symm
    have hexpand :
        cyclicBrentPoly (fun l ↦ α l + ((2 : ℤ) ^ m) • δα l)
          (fun l ↦ β l + ((2 : ℤ) ^ m) • δβ l)
          (fun l ↦ γ l + ((2 : ℤ) ^ m) • δγ l) i₁ i₂ j₁ j₂ k₁ k₂ -
          target i₁ i₂ j₁ j₂ k₁ k₂ =
        (2 : ℤ) ^ m * (q + cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ +
          (2 : ℤ) ^ m * Q) := by
      rw [hQ]
      have : cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ +
          (2 : ℤ) ^ m * cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ +
          ((2 : ℤ) ^ m) ^ 2 * Q - target i₁ i₂ j₁ j₂ k₁ k₂ =
          r₀ + (2 : ℤ) ^ m * cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ +
          ((2 : ℤ) ^ m) ^ 2 * Q := by ring
      rw [this, hr₀]
      ring
    rw [hexpand, pow_succ, mul_dvd_mul_iff_left h2m_ne]
    have h2dvd_Q : (2 : ℤ) ∣ (2 : ℤ) ^ m * Q := dvd_mul_of_dvd_left h2_dvd_2m Q
    rw [dvd_add_left h2dvd_Q]
    have h2cast : ((2 : ℤ) ∣ q + cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂) ↔
        (((q + cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂ : ℤ) : ZMod 2) = 0) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd
        (q + cyclicBrentDeriv α β γ δα δβ δγ i₁ i₂ j₁ j₂ k₁ k₂) 2).symm
    rw [h2cast]
    push_cast
    exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h, fun h ↦ by rw [h, add_neg_cancel]⟩
  constructor
  · intro h i₁ i₂ j₁ j₂ k₁ k₂
    rw [hcast_deriv]
    exact (hpoint i₁ i₂ j₁ j₂ k₁ k₂).mp (h i₁ i₂ j₁ j₂ k₁ k₂)
  · intro h i₁ i₂ j₁ j₂ k₁ k₂
    have h' := h i₁ i₂ j₁ j₂ k₁ k₂
    rw [hcast_deriv] at h'
    exact (hpoint i₁ i₂ j₁ j₂ k₁ k₂).mpr h'

/-- **Hensel lifting obstruction (`main.tex:724-725`)**: if the `ZMod 2`-linear lifting system
has no solution over `ZMod 2`, then no refinement `(α', β', γ')` congruent to `(α, β, γ)` modulo
`2 ^ m` can satisfy the cyclic Brent equations modulo `2 ^ (m + 1)`. -/
theorem hensel_no_refinement_of_inconsistent_linear_system {n k : ℕ}
    (α β γ : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (target : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℤ)
    {m : ℕ} (hm : 1 ≤ m)
    (hsol : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      ((2 : ℤ) ^ m) ∣ cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂)
    (hincons : ¬ ∃ δα₀ δβ₀ δγ₀ : Fin k → Matrix (Fin n) (Fin n) (ZMod 2),
      ∀ i₁ i₂ j₁ j₂ k₁ k₂,
        cyclicBrentDeriv
          (fun l ↦ (α l).map (Int.cast : ℤ → ZMod 2))
          (fun l ↦ (β l).map (Int.cast : ℤ → ZMod 2))
          (fun l ↦ (γ l).map (Int.cast : ℤ → ZMod 2))
          δα₀ δβ₀ δγ₀ i₁ i₂ j₁ j₂ k₁ k₂ =
        -((((cyclicBrentPoly α β γ i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂) /
          ((2 : ℤ) ^ m) : ℤ) : ZMod 2))) :
    ¬ ∃ α' β' γ' : Fin k → Matrix (Fin n) (Fin n) ℤ,
      (∀ l r c, ((2 : ℤ) ^ m) ∣ α' l r c - α l r c) ∧
      (∀ l r c, ((2 : ℤ) ^ m) ∣ β' l r c - β l r c) ∧
      (∀ l r c, ((2 : ℤ) ^ m) ∣ γ' l r c - γ l r c) ∧
      (∀ i₁ i₂ j₁ j₂ k₁ k₂,
        ((2 : ℤ) ^ (m + 1)) ∣
          cyclicBrentPoly α' β' γ' i₁ i₂ j₁ j₂ k₁ k₂ - target i₁ i₂ j₁ j₂ k₁ k₂) := by
  rintro ⟨α', β', γ', hα, hβ, hγ, hnext⟩
  let δα : Fin k → Matrix (Fin n) (Fin n) ℤ :=
    fun l ↦ Matrix.of fun r c ↦ (α' l r c - α l r c) / ((2 : ℤ) ^ m)
  let δβ : Fin k → Matrix (Fin n) (Fin n) ℤ :=
    fun l ↦ Matrix.of fun r c ↦ (β' l r c - β l r c) / ((2 : ℤ) ^ m)
  let δγ : Fin k → Matrix (Fin n) (Fin n) ℤ :=
    fun l ↦ Matrix.of fun r c ↦ (γ' l r c - γ l r c) / ((2 : ℤ) ^ m)
  have hα_eq : α' = fun l ↦ α l + ((2 : ℤ) ^ m) • δα l := by
    funext l
    ext r c
    simp only [δα, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Int.mul_ediv_cancel' (hα l r c)]
    ring
  have hβ_eq : β' = fun l ↦ β l + ((2 : ℤ) ^ m) • δβ l := by
    funext l
    ext r c
    simp only [δβ, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Int.mul_ediv_cancel' (hβ l r c)]
    ring
  have hγ_eq : γ' = fun l ↦ γ l + ((2 : ℤ) ^ m) • δγ l := by
    funext l
    ext r c
    simp only [δγ, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Int.mul_ediv_cancel' (hγ l r c)]
    ring
  rw [hα_eq, hβ_eq, hγ_eq] at hnext
  have hlin := (hensel_lift_mod_pow_succ_iff α β γ δα δβ δγ target hm hsol).mp hnext
  exact hincons ⟨fun l ↦ (δα l).map Int.cast, fun l ↦ (δβ l).map Int.cast,
    fun l ↦ (δγ l).map Int.cast, hlin⟩

end CyclicBrentAndHensel

section SixBySixReplacementIdentity

/-- The three `2`-element diagonal block matrices `X = E₀₀ + E₁₁`, `Y = E₂₂ + E₃₃`,
`Z = E₄₄ + E₅₅` in `Matrix (Fin 6) (Fin 6) K` (`main.tex:751-769`). -/
def diag6BlockX (K : Type*) [CommRing K] : Matrix (Fin 6) (Fin 6) K :=
  matUnit 0 0 + matUnit 1 1

/-- Middle `2`-element diagonal block matrix `Y = E₂₂ + E₃₃` in `Matrix (Fin 6) (Fin 6) K`. -/
def diag6BlockY (K : Type*) [CommRing K] : Matrix (Fin 6) (Fin 6) K :=
  matUnit 2 2 + matUnit 3 3

/-- Lower `2`-element diagonal block matrix `Z = E₄₄ + E₅₅` in `Matrix (Fin 6) (Fin 6) K`. -/
def diag6BlockZ (K : Type*) [CommRing K] : Matrix (Fin 6) (Fin 6) K :=
  matUnit 4 4 + matUnit 5 5

/-- The single-part `6 × 6` diagonal tensor `(X + Y + Z)^{⊗ 3}` (`\ref{eq:start6x6-157}`,
`main.tex:751-757`). -/
def diag6x6Full (K : Type*) [CommRing K] : MatTensor 6 K :=
  let D := diag6BlockX K + diag6BlockY K + diag6BlockZ K
  pureTensor D D D

/-- Representative of the diagonal `C₃ × ℤ₂`-orbit `X ⊗ (X + Y) ⊗ (Y + Z)`
(`\ref{eq:diag6x6}`, `main.tex:760-762`). -/
def diag6x6OrbitRep (K : Type*) [CommRing K] : MatTensor 6 K :=
  pureTensor (diag6BlockX K) (diag6BlockX K + diag6BlockY K) (diag6BlockY K + diag6BlockZ K)

/-- The three replacement `6 × 6` diagonal-partition tensors `{X^{⊗ 3}, Y^{⊗ 3}, Z^{⊗ 3}}`
(`main.tex:765-769`). -/
def diag6x6ThreeParts (K : Type*) [CommRing K] [DecidableEq (MatTensor 6 K)] :
    Finset (MatTensor 6 K) :=
  {pureTensor (diag6BlockX K) (diag6BlockX K) (diag6BlockX K),
   pureTensor (diag6BlockY K) (diag6BlockY K) (diag6BlockY K),
   pureTensor (diag6BlockZ K) (diag6BlockZ K) (diag6BlockZ K)}

private lemma revMat_diag6BlockX (K : Type*) [CommRing K] :
    revMat (diag6BlockX K) = diag6BlockZ K := by
  ext r c
  simp only [diag6BlockX, diag6BlockZ, revMat_add, revMat_matUnit, Matrix.add_apply, matUnit_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma revMat_diag6BlockY (K : Type*) [CommRing K] :
    revMat (diag6BlockY K) = diag6BlockY K := by
  ext r c
  simp only [diag6BlockY, revMat_add, revMat_matUnit, Matrix.add_apply, matUnit_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma revMat_diag6BlockZ (K : Type*) [CommRing K] :
    revMat (diag6BlockZ K) = diag6BlockX K := by
  ext r c
  simp only [diag6BlockZ, diag6BlockX, revMat_add, revMat_matUnit, Matrix.add_apply, matUnit_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma diag6BlockX_apply (K : Type*) [CommRing K] (r c : Fin 6) :
    diag6BlockX K r c = if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) then 1 else 0 := by
  simp only [diag6BlockX, Matrix.add_apply, matUnit_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma diag6BlockY_apply (K : Type*) [CommRing K] (r c : Fin 6) :
    diag6BlockY K r c = if (r = 2 ∧ c = 2) ∨ (r = 3 ∧ c = 3) then 1 else 0 := by
  simp only [diag6BlockY, Matrix.add_apply, matUnit_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma diag6BlockZ_apply (K : Type*) [CommRing K] (r c : Fin 6) :
    diag6BlockZ K r c = if (r = 4 ∧ c = 4) ∨ (r = 5 ∧ c = 5) then 1 else 0 := by
  simp only [diag6BlockZ, Matrix.add_apply, matUnit_apply]
  fin_cases r <;> fin_cases c <;> simp

/-- The `C₃ × ℤ₂`-orbit of `diag6x6OrbitRep K` has full size `6` over every nontrivial
commutative ring `K`. -/
theorem orbitFinset_diag6x6OrbitRep_card (K : Type*) [CommRing K] [Nontrivial K] :
    (orbitFinset (symC3Z2 6 K) (diag6x6OrbitRep K)).card = 6 := by
  have hfull : (orbitFinset (symC3Z2 6 K) (diag6x6OrbitRep K)).card =
      Nat.card (symC3Z2 6 K) := by
    apply orbitFinset_card_eq_natCard_of_trivial_stab
    intro g hg hfix
    rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
    rw [mul_smul] at hfix
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
      rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
    · exact mul_one 1
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 K) hfix)
        (0, 0)) (0, 0)) (2, 2)
      simp [diag6x6OrbitRep, symC3Gen_smul_pureTensor, diag6BlockX_apply, diag6BlockY_apply,
        diag6BlockZ_apply] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 K) hfix)
        (0, 0)) (0, 0)) (2, 2)
      simp [diag6x6OrbitRep, sq, mul_smul, symC3Gen_smul_pureTensor, diag6BlockX_apply,
        diag6BlockY_apply, diag6BlockZ_apply] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 K) hfix)
        (0, 0)) (0, 0)) (2, 2)
      simp [diag6x6OrbitRep, symZ2Gen_smul_pureTensor, revMat_add, revMat_diag6BlockX,
        revMat_diag6BlockY, revMat_diag6BlockZ, diag6BlockX_apply, diag6BlockY_apply,
        diag6BlockZ_apply] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 K) hfix)
        (0, 0)) (0, 0)) (2, 2)
      simp [diag6x6OrbitRep, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_add,
        revMat_diag6BlockX, revMat_diag6BlockY, revMat_diag6BlockZ, diag6BlockX_apply,
        diag6BlockY_apply, diag6BlockZ_apply] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 K) hfix)
        (0, 0)) (0, 0)) (2, 2)
      simp [diag6x6OrbitRep, sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
        revMat_add, revMat_diag6BlockX, revMat_diag6BlockY, revMat_diag6BlockZ, diag6BlockX_apply,
        diag6BlockY_apply, diag6BlockZ_apply] at h
  rw [hfull, natCard_symC3Z2 6 K (by decide)]

/-- **Section 7 `6 × 6` diagonal replacement identity over any nontrivial commutative ring `K`
(`main.tex:751-770`)**: subtracting the `6`-element `C₃ × ℤ₂`-orbit of `X ⊗ (X + Y) ⊗ (Y + Z)`
from `(X + Y + Z)^{⊗ 3}` yields `X^{⊗ 3} + Y^{⊗ 3} + Z^{⊗ 3}` (every non-diagonal block monomial
in `{X, Y, Z}^{⊗ 3}` appears exactly once in the orbit sum). -/
theorem diag6x6_replacement_identity (K : Type*) [CommRing K] [Nontrivial K] :
    diag6x6Full K - ∑ t ∈ orbitFinset (symC3Z2 6 K) (diag6x6OrbitRep K), t =
      pureTensor (diag6BlockX K) (diag6BlockX K) (diag6BlockX K) +
      pureTensor (diag6BlockY K) (diag6BlockY K) (diag6BlockY K) +
      pureTensor (diag6BlockZ K) (diag6BlockZ K) (diag6BlockZ K) := by
  classical
  let _ : Fintype (symC3Z2 6 K) := Fintype.ofFinite (symC3Z2 6 K)
  let e : Fin 3 × Bool ≃ symC3Z2 6 K :=
    Equiv.ofBijective
      (fun p ↦
        match p.2 with
        | false => ⟨(fin3EquivSymC3 6 K p.1).1,
            symC3_le_symC3Z2 6 K (fin3EquivSymC3 6 K p.1).2⟩
        | true => ⟨(fin3EquivSymC3 6 K p.1).1 * symZ2Gen 6 K,
            (symC3Z2 6 K).mul_mem (symC3_le_symC3Z2 6 K (fin3EquivSymC3 6 K p.1).2)
              (symZ2_le_symC3Z2 6 K (symZ2Gen_mem_symZ2 6 K))⟩)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨by
        rintro ⟨g, hg⟩
        rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
        rcases (fin3EquivSymC3 6 K).surjective ⟨c, hc⟩ with ⟨i, hi⟩
        rcases (mem_symZ2_iff z).mp hz with rfl | rfl
        · exact ⟨(i, false), Subtype.ext (by simp [hi])⟩
        · exact ⟨(i, true), Subtype.ext (by simp [hi])⟩,
       by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          ← Nat.card_eq_fintype_card, natCard_symC3Z2 6 K (by decide)]⟩)
  have hsum_orb :
      ∑ t ∈ orbitFinset (symC3Z2 6 K) (diag6x6OrbitRep K), t =
        ∑ g : symC3Z2 6 K, (g : SymmetryGroup 6 K) • diag6x6OrbitRep K := by
    have hmul := sum_smul_eq_stabilizer_smul_sum_orbitFinset (symC3Z2 6 K) (diag6x6OrbitRep K)
    rw [natCard_symC3Z2 6 K (by decide), orbitFinset_diag6x6OrbitRep_card K,
      Nat.div_self (by decide), one_smul] at hmul
    exact hmul.symm
  rw [hsum_orb, ← Equiv.sum_comp e]
  apply ext_toCslibTensor
  intro a b c
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fintype.sum_bool, e, Equiv.ofBijective_apply, fin3EquivSymC3,
    diag6x6Full, diag6x6OrbitRep, one_smul, sq, mul_smul, symC3Gen_smul_pureTensor,
    symZ2Gen_smul_pureTensor, revMat_add, revMat_diag6BlockX, revMat_diag6BlockY,
    revMat_diag6BlockZ, toCslibTensor_pureTensor, Matrix.add_apply]
  ring

/-- **Section 7 `6 × 6` diagonal replacement identity over `ZMod 2` (`main.tex:751-770`)**:
over `ZMod 2`, `(X + Y + Z)^{⊗ 3} + ∑ (G · (X ⊗ (X + Y) ⊗ (Y + Z))) = X^{⊗ 3} + Y^{⊗ 3} + Z^{⊗ 3}`,
directly replacing `7` rank-one tensors by `3` (e.g. rank `157 → 153`). -/
theorem diag6x6_replacement_identity_zmod2 :
    diag6x6Full (ZMod 2) +
      ∑ t ∈ orbitFinset (symC3Z2 6 (ZMod 2)) (diag6x6OrbitRep (ZMod 2)), t =
      pureTensor (diag6BlockX (ZMod 2)) (diag6BlockX (ZMod 2)) (diag6BlockX (ZMod 2)) +
      pureTensor (diag6BlockY (ZMod 2)) (diag6BlockY (ZMod 2)) (diag6BlockY (ZMod 2)) +
      pureTensor (diag6BlockZ (ZMod 2)) (diag6BlockZ (ZMod 2)) (diag6BlockZ (ZMod 2)) := by
  classical
  have h := diag6x6_replacement_identity (ZMod 2)
  have hsub : ∀ x y : MatTensor 6 (ZMod 2), x - y = x + y := fun x y ↦ by
    have h2 : y + y = 0 := by
      have : (2 : ZMod 2) • y = 0 := by simp [show (2 : ZMod 2) = 0 by decide]
      rwa [two_smul] at this
    calc x - y = x - y + (y + y) := by rw [h2, add_zero]
      _ = x + y := by abel
  rwa [hsub] at h

/-- **Rank reduction by `4` (`157 → 153`, `main.tex:763-770`)**: given any `6 × 6` matrix
multiplication scheme `S` over `ZMod 2` containing `diag6x6Full (ZMod 2)` and the `6`-element
orbit of `diag6x6OrbitRep (ZMod 2)` (disjoint from `diag6x6ThreeParts (ZMod 2)` on the remaining
terms), replacing those `7` tensors by the `3` tensors of `diag6x6ThreeParts (ZMod 2)` yields a
valid matrix multiplication scheme of cardinality `S.card - 4`. -/
theorem diag6x6_rank_reduction_zmod2 (S : Finset (MatTensor 6 (ZMod 2)))
    [DecidableEq (MatTensor 6 (ZMod 2))] (hS : IsMatMulScheme S)
    (hfull_in : diag6x6Full (ZMod 2) ∈ S)
    (horb_sub : orbitFinset (symC3Z2 6 (ZMod 2)) (diag6x6OrbitRep (ZMod 2)) ⊆ S)
    (hdisj_new : Disjoint
      (S \ (insert (diag6x6Full (ZMod 2))
        (orbitFinset (symC3Z2 6 (ZMod 2)) (diag6x6OrbitRep (ZMod 2)))))
      (diag6x6ThreeParts (ZMod 2))) :
    let old7 := insert (diag6x6Full (ZMod 2))
      (orbitFinset (symC3Z2 6 (ZMod 2)) (diag6x6OrbitRep (ZMod 2)))
    let S' := (S \ old7) ∪ diag6x6ThreeParts (ZMod 2)
    IsMatMulScheme S' ∧ S'.card + 4 = S.card := by
  classical
  dsimp only
  set orb := orbitFinset (symC3Z2 6 (ZMod 2)) (diag6x6OrbitRep (ZMod 2))
  set old7 := insert (diag6x6Full (ZMod 2)) orb
  have hfull_not_orb : diag6x6Full (ZMod 2) ∉ orb := by
    intro hmem
    have hEq := orbitFinset_eq_of_mem hmem
    have hfix : ∀ g ∈ symC3Z2 6 (ZMod 2), g • diag6x6Full (ZMod 2) = diag6x6Full (ZMod 2) := by
      intro g hg
      rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
      rw [mul_smul]
      have hz0 : z • diag6x6Full (ZMod 2) = diag6x6Full (ZMod 2) := by
        rcases (mem_symZ2_iff z).mp hz with rfl | rfl
        · exact one_smul _ _
        · simp only [diag6x6Full, symZ2Gen_smul_pureTensor, revMat_add, revMat_diag6BlockX,
            revMat_diag6BlockY, revMat_diag6BlockZ]
          congr 1 <;> abel
      rw [hz0]
      rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
      · exact one_smul _ _
      · exact symC3Gen_smul_pureTensor _ _ _
      · rw [sq, mul_smul, diag6x6Full, symC3Gen_smul_pureTensor, symC3Gen_smul_pureTensor]
    have horb1 : orbitFinset (symC3Z2 6 (ZMod 2)) (diag6x6Full (ZMod 2)) =
        {diag6x6Full (ZMod 2)} := by
      ext x
      simp only [mem_orbitFinset_iff, Finset.mem_singleton]
      exact ⟨fun ⟨g, hg, h⟩ ↦ h ▸ hfix g hg,
        fun h ↦ ⟨1, (symC3Z2 6 (ZMod 2)).one_mem, by rw [one_smul, h]⟩⟩
    rw [horb1] at hEq
    have hc := congrArg Finset.card hEq
    rw [Finset.card_singleton, orbitFinset_diag6x6OrbitRep_card] at hc
    omega
  have hold7_sub : old7 ⊆ S := Finset.insert_subset hfull_in horb_sub
  have hold7_card : old7.card = 7 := by
    rw [Finset.card_insert_of_notMem hfull_not_orb, orbitFinset_diag6x6OrbitRep_card]
  let tX := pureTensor (diag6BlockX (ZMod 2)) (diag6BlockX (ZMod 2)) (diag6BlockX (ZMod 2))
  let tY := pureTensor (diag6BlockY (ZMod 2)) (diag6BlockY (ZMod 2)) (diag6BlockY (ZMod 2))
  let tZ := pureTensor (diag6BlockZ (ZMod 2)) (diag6BlockZ (ZMod 2)) (diag6BlockZ (ZMod 2))
  have hXY : tX ≠ tY := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 (ZMod 2)) h)
      (0, 0)) (0, 0)) (0, 0)
    simp [tX, tY, diag6BlockX_apply, diag6BlockY_apply] at hc
  have hXZ : tX ≠ tZ := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 (ZMod 2)) h)
      (0, 0)) (0, 0)) (0, 0)
    simp [tX, tZ, diag6BlockX_apply, diag6BlockZ_apply] at hc
  have hYZ : tY ≠ tZ := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 6 (ZMod 2)) h)
      (2, 2)) (2, 2)) (2, 2)
    simp [tY, tZ, diag6BlockY_apply, diag6BlockZ_apply] at hc
  have hthree_card : (diag6x6ThreeParts (ZMod 2)).card = 3 := by
    rw [diag6x6ThreeParts]
    rw [Finset.card_insert_of_notMem (by simp [tX, tY, tZ, hXY, hXZ]),
      Finset.card_insert_of_notMem (by simp [tY, tZ, hYZ]), Finset.card_singleton]
  have hthree_sum : ∑ x ∈ diag6x6ThreeParts (ZMod 2), x = tX + tY + tZ := by
    rw [diag6x6ThreeParts, Finset.sum_insert (by simp [tX, tY, tZ, hXY, hXZ]),
      Finset.sum_pair hYZ, add_assoc]
  have hold7_sum : ∑ x ∈ old7, x = tX + tY + tZ := by
    rw [Finset.sum_insert hfull_not_orb]
    simpa only [tX, tY, tZ, orb] using diag6x6_replacement_identity_zmod2
  refine ⟨(isMatMulScheme_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
    · simp only [diag6x6ThreeParts, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact isRankOne_pureTensor _ _ _
  · rw [Finset.sum_union hdisj_new, hthree_sum, ← hold7_sum,
      ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hold7_sub, hS.sum_eq]
  · have hle : 7 ≤ S.card := hold7_card ▸ Finset.card_le_card hold7_sub
    rw [Finset.card_union_of_disjoint hdisj_new, Finset.card_sdiff_of_subset hold7_sub,
      hold7_card, hthree_card]
    omega

end SixBySixReplacementIdentity

section Section5PartitionsAndSection9Exponents

/-- The `5 × 5` diagonal partition `{{0, 4}, {1, 3}, {2}}` (`{{1, 5}, {2, 4}, {3}}` in 1-based
indexing, Section 5, `main.tex:670-671`). -/
def partition5x5 : Finpartition (Finset.univ : Finset (Fin 5)) :=
  Finpartition.ofExistsUnique
    ({({0, 4} : Finset (Fin 5)), {1, 3}, {2}} : Finset (Finset (Fin 5)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      fin_cases a
      · exact ⟨{0, 4}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{1, 3}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{2}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{1, 3}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{0, 4}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩)
    (by decide)

/-- The `6 × 6` diagonal partition `{{0, 1}, {2, 3}, {4, 5}}` (`{{1, 2}, {3, 4}, {5, 6}}` in
1-based indexing, Section 5, `main.tex:675-676`). -/
def partition6x6 : Finpartition (Finset.univ : Finset (Fin 6)) :=
  Finpartition.ofExistsUnique
    ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      fin_cases a
      · exact ⟨{0, 1}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{0, 1}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{2, 3}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{2, 3}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{4, 5}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩
      · exact ⟨{4, 5}, ⟨by decide, by decide⟩, fun t ⟨ht, ha⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all⟩)
    (by decide)

/-- `partition5x5` is reversal-invariant (and hence admissible for both `C₃` and `C₃ × ℤ₂`). -/
theorem isRevInvariant_partition5x5 : IsRevInvariantPartition partition5x5 := by
  rw [isRevInvariantPartition_iff]
  intro p hp
  have hp' : p = {0, 4} ∨ p = {1, 3} ∨ p = {2} := by
    simpa [partition5x5, Finpartition.ofExistsUnique] using hp
  rcases hp' with rfl | rfl | rfl <;>
    exact by
      change _ ∈ ({({0, 4} : Finset (Fin 5)), {1, 3}, {2}} : Finset (Finset (Fin 5)))
      decide

/-- `partition6x6` is reversal-invariant (`main.tex:675-676`). -/
theorem isRevInvariant_partition6x6 : IsRevInvariantPartition partition6x6 := by
  rw [isRevInvariantPartition_iff]
  intro p hp
  have hp' : p = {0, 1} ∨ p = {2, 3} ∨ p = {4, 5} := by
    simpa [partition6x6, Finpartition.ofExistsUnique] using hp
  rcases hp' with rfl | rfl | rfl <;>
    exact by
      change _ ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6)))
      decide

/-- **Section 9 exponent inequality (`main.tex:822-825`)**: `log 91 / log 5 < log 7 / log 2`,
so a rank-`91` scheme for `5 × 5` matrices beats Strassen's asymptotic exponent. -/
theorem log_91_div_log_5_lt_strassen :
    Real.log 91 / Real.log 5 < Real.log 7 / Real.log 2 := by
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 91 / Real.log 5 < (101 : ℝ) / 36 := by
    rw [div_lt_div_iff₀ hlog5 (by norm_num : (0 : ℝ) < 36)]
    have hpow : ((91 : ℝ) ^ 36) < ((5 : ℝ) ^ 101) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have h2 : (101 : ℝ) / 36 < Real.log 7 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 36) hlog2]
    have hpow : ((2 : ℝ) ^ 101) < ((7 : ℝ) ^ 36) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  exact h1.trans h2

/-- **Section 9 exponent inequality (`main.tex:822-825`)**: `log 152 / log 6 < log 7 / log 2`,
so a rank-`152` scheme for `6 × 6` matrices beats Strassen's asymptotic exponent. -/
theorem log_152_div_log_6_lt_strassen :
    Real.log 152 / Real.log 6 < Real.log 7 / Real.log 2 := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 152 / Real.log 6 < (101 : ℝ) / 36 := by
    rw [div_lt_div_iff₀ hlog6 (by norm_num : (0 : ℝ) < 36)]
    have hpow : ((152 : ℝ) ^ 36) < ((6 : ℝ) ^ 101) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have h2 : (101 : ℝ) / 36 < Real.log 7 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 36) hlog2]
    have hpow : ((2 : ℝ) ^ 101) < ((7 : ℝ) ^ 36) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  exact h1.trans h2

/-- **Bridge to `CslibFrontier`'s matrix multiplication exponent `ω`**: any `n × n` matrix
multiplication scheme `S` (with `2 ≤ n` and `n ^ 2 < S.card`) over a field `K` yields the
asymptotic exponent bound `ω(K) ≤ log (S.card) / log n`. -/
theorem omega_le_of_isMatMulScheme {n : ℕ} {K : Type*} [Field K]
    (hn : 2 ≤ n) {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S) (hcard : n ^ 2 < S.card) :
    Cslib.Circuits.Arithmetic.MatrixMultiplication.omega K ≤
      Real.log (S.card : ℝ) / Real.log (n : ℝ) := by
  have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_real
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < S.card := by nlinarith
    exact_mod_cast this
  have hτ_eq : (n : ℝ) ^ (Real.log (S.card : ℝ) / Real.log (n : ℝ)) = (S.card : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogn.ne', Real.exp_log hcard_pos]
  have h2_lt : (2 : ℝ) < Real.log (S.card : ℝ) / Real.log (n : ℝ) := by
    rw [lt_div_iff₀ hlogn]
    have hsq : ((n : ℝ) ^ 2) < (S.card : ℝ) := by exact_mod_cast hcard
    have hlog := Real.log_lt_log (by positivity) hsq
    rw [Real.log_pow] at hlog
    simpa using hlog
  have hadm := Cslib.Circuits.Arithmetic.MatrixMultiplication.admissibleExponent_of_rank
    (K := K) hn hS.cslibTensorRank hτ_eq.ge h2_lt
  exact Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_of_admissibleExponent hadm

/-- Strassen's `2 × 2` scheme gives `ω(K) ≤ log 7 / log 2` over every field `K` via
`CslibFrontier`. -/
theorem omega_le_strassen (K : Type*) [Field K] :
    Cslib.Circuits.Arithmetic.MatrixMultiplication.omega K ≤ Real.log 7 / Real.log 2 := by
  classical
  have h := omega_le_of_isMatMulScheme (K := K) (by decide : 2 ≤ 2)
    (strassenScheme_isMatMulScheme K) (by rw [strassenScheme_card K]; decide)
  simpa [strassenScheme_card K] using h

end Section5PartitionsAndSection9Exponents

section CounterexampleAndNonVacuityWitnesses

/-- **Case 1 Counterexample to the literal unguarded set-union statement of Theorem 4
(`main.tex:358-372`)**: Over `K = ZMod 2`, `n = 2`, and the finite subgroup `G = ⊥` (order 1),
there exist a `G`-invariant `2 × 2` matrix multiplication scheme `S`, orbit representatives
`T = S`, and distinct full-orbit elements `A ⊗ B ⊗ C, A ⊗ B' ⊗ C' ∈ T` such that for **every**
`λ, λ' ∈ ℤ`, the literal set
`S' = (S \ (G · t₁ ∪ G · t₂)) ∪ G · (λ A ⊗ B ⊗ (C + C')) ∪ G · (λ' A ⊗ (B' - B) ⊗ C')`
fails to be a matrix multiplication scheme (because `A ⊗ B ⊗ (C + C')` already belongs to
`S \ (G · t₁ ∪ G · t₂)` and is absorbed by set union). -/
theorem orbit_flip_literal_counterexample :
    ∃ (G : Subgroup (SymmetryGroup 2 (ZMod 2))) (_ : Finite G)
      (S T : Finset (MatTensor 2 (ZMod 2)))
      (A B C B' C' : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsMatMulScheme S ∧ IsGInvariant G S ∧ IsOrbitRepresentatives G S T ∧
        pureTensor A B C ∈ T ∧ pureTensor A B' C' ∈ T ∧
        pureTensor A B C ≠ pureTensor A B' C' ∧
        (orbitFinset G (pureTensor A B C)).card = Nat.card G ∧
        (orbitFinset G (pureTensor A B' C')).card = Nat.card G ∧
        ∀ lam lam' : ℤ,
          ¬ IsMatMulScheme (n := 2) (K := ZMod 2)
              (by classical exact
                (S \ (orbitFinset G (pureTensor A B C) ∪
                    orbitFinset G (pureTensor A B' C'))) ∪
                  orbitFinset G (lam • pureTensor A B (C + C')) ∪
                  orbitFinset G (lam' • pureTensor A (B' - B) C')) := by
  classical
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 0 0
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 0 1
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 1 0
  let E11 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 1 1
  let t₁ : MatTensor 2 (ZMod 2) := pureTensor E00 E00 E00
  let t₂ : MatTensor 2 (ZMod 2) := pureTensor E00 E01 E10
  let u₁ : MatTensor 2 (ZMod 2) := pureTensor E00 E00 (E00 + E10)
  let u₂ : MatTensor 2 (ZMod 2) := pureTensor E00 (E01 - E00) E10
  let v₂ : MatTensor 2 (ZMod 2) := pureTensor E00 E00 (E00 + E10 + E11)
  let v₃ : MatTensor 2 (ZMod 2) := pureTensor E00 E00 E11
  let S₀ : Finset (MatTensor 2 (ZMod 2)) := standardScheme 2 (ZMod 2)
  let S : Finset (MatTensor 2 (ZMod 2)) := S₀ ∪ {u₁, v₂, v₃}
  have heval_std : ∀ x ∈ S₀,
      toCslibTensor 2 (ZMod 2) x (0, 0) (0, 0) (1, 1) = 0 := by
    intro x hx
    rcases (mem_standardScheme_iff).mp hx with ⟨i, j, k, rfl⟩
    simp only [toCslibTensor_pureTensor, matUnit_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have heval_std_000010 : ∀ x ∈ S₀,
      toCslibTensor 2 (ZMod 2) x (0, 0) (0, 0) (1, 0) = 0 := by
    intro x hx
    rcases (mem_standardScheme_iff).mp hx with ⟨i, j, k, rfl⟩
    simp only [toCslibTensor_pureTensor, matUnit_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hu₁_not_S₀ : u₁ ∉ S₀ := by
    intro h
    have h0 := heval_std_000010 u₁ h
    have h1 : toCslibTensor 2 (ZMod 2) u₁ (0, 0) (0, 0) (1, 0) = 1 := by
      simp [u₁, E00, E10]
    exact one_ne_zero (h1.symm.trans h0)
  have hv₂_not_S₀ : v₂ ∉ S₀ := by
    intro h
    have h0 := heval_std v₂ h
    have h1 : toCslibTensor 2 (ZMod 2) v₂ (0, 0) (0, 0) (1, 1) = 1 := by
      simp [v₂, E00, E10, E11]
    exact one_ne_zero (h1.symm.trans h0)
  have hv₃_not_S₀ : v₃ ∉ S₀ := by
    intro h
    have h0 := heval_std v₃ h
    have h1 : toCslibTensor 2 (ZMod 2) v₃ (0, 0) (0, 0) (1, 1) = 1 := by
      simp [v₃, E00, E11]
    exact one_ne_zero (h1.symm.trans h0)
  have hu₁_ne_v₂ : u₁ ≠ v₂ := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h)
      (0, 0)) (0, 0)) (1, 1)
    simp [u₁, v₂, E00, E10, E11] at hc
  have hu₁_ne_v₃ : u₁ ≠ v₃ := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h)
      (0, 0)) (0, 0)) (1, 1)
    simp [u₁, v₃, E00, E10, E11] at hc
  have hv₂_ne_v₃ : v₂ ≠ v₃ := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h)
      (0, 0)) (0, 0)) (0, 0)
    simp [v₂, v₃, E00, E10, E11] at hc
  have hsum_extra : u₁ + v₂ + v₃ = 0 := by
    apply ext_toCslibTensor
    intro a b c
    simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply, u₁, v₂, v₃,
      toCslibTensor_pureTensor, Matrix.add_apply]
    have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
    have hE : (E00 a.1 a.2 * E00 b.1 b.2 * (E00 c.1 c.2 + E10 c.1 c.2) +
        E00 a.1 a.2 * E00 b.1 b.2 * (E00 c.1 c.2 + E10 c.1 c.2 + E11 c.1 c.2)) +
        E00 a.1 a.2 * E00 b.1 b.2 * E11 c.1 c.2 =
        (E00 a.1 a.2 * E00 b.1 b.2 * (E00 c.1 c.2 + E10 c.1 c.2) +
          E00 a.1 a.2 * E00 b.1 b.2 * (E00 c.1 c.2 + E10 c.1 c.2)) +
        (E00 a.1 a.2 * E00 b.1 b.2 * E11 c.1 c.2 +
          E00 a.1 a.2 * E00 b.1 b.2 * E11 c.1 c.2) := by ring
    rw [hE, h2, h2, add_zero]
  have hdisj_extra : Disjoint S₀ {u₁, v₂, v₃} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu₁_not_S₀
    · exact hv₂_not_S₀
    · exact hv₃_not_S₀
  have hS_scheme : IsMatMulScheme S := by
    rw [isMatMulScheme_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (standardScheme_isMatMulScheme 2 (ZMod 2)).mem_isRankOne hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact isRankOne_pureTensor _ _ _
    · rw [Finset.sum_union hdisj_extra, (standardScheme_isMatMulScheme 2 (ZMod 2)).sum_eq,
        Finset.sum_insert (by simp [hu₁_ne_v₂, hu₁_ne_v₃]), Finset.sum_pair hv₂_ne_v₃,
        ← add_assoc u₁ v₂ v₃, hsum_extra, add_zero]
  have horb_bot : ∀ x : MatTensor 2 (ZMod 2),
      orbitFinset (⊥ : Subgroup (SymmetryGroup 2 (ZMod 2))) x = {x} := by
    intro x
    ext y
    simp [mem_orbitFinset_iff, eq_comm]
  have ht₁_mem : t₁ ∈ S :=
    Finset.mem_union_left _ (mem_standardScheme_iff.mpr ⟨0, 0, 0, rfl⟩)
  have ht₂_mem : t₂ ∈ S :=
    Finset.mem_union_left _ (mem_standardScheme_iff.mpr ⟨0, 0, 1, rfl⟩)
  have ht₁_ne_t₂ : t₁ ≠ t₂ := by
    intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h)
      (0, 0)) (0, 0)) (0, 0)
    simp [t₁, t₂, E00, E01, E10] at hc
  refine ⟨⊥, inferInstance, S, S, E00, E00, E00, E01, E10, hS_scheme, ?_, ?_, ht₁_mem, ht₂_mem,
    ht₁_ne_t₂, ?_, ?_, ?_⟩
  · rw [isGInvariant_iff]
    intro g hg t ht
    rw [Subgroup.mem_bot.mp hg, one_smul]
    exact ht
  · rw [isOrbitRepresentatives_iff]
    refine ⟨Finset.Subset.refl S, ?_, ?_⟩
    · intro x _ y _ hxy
      rw [horb_bot, horb_bot]
      exact Finset.disjoint_singleton.mpr hxy
    · intro x
      simp only [horb_bot, Finset.mem_singleton]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, ht, h⟩ ↦ h ▸ ht⟩
  · rw [horb_bot, Finset.card_singleton, Nat.card_unique]
  · rw [horb_bot, Finset.card_singleton, Nat.card_unique]
  · intro lam lam' hbad
    set S_rem := S \ ({t₁} ∪ {t₂})
    have hu₁_rem : u₁ ∈ S_rem := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
      intro hmem
      simp only [Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hu₁_not_S₀ (h1 ▸ mem_standardScheme_iff.mpr ⟨0, 0, 0, rfl⟩)
      · exact hu₁_not_S₀ (h2 ▸ mem_standardScheme_iff.mpr ⟨0, 0, 1, rfl⟩)
    have hu₂_not_rem : u₂ ∉ S_rem := by
      intro hmem
      have hSmem := (Finset.mem_sdiff.mp hmem).1
      rcases Finset.mem_union.mp hSmem with h0 | hex
      · rcases mem_standardScheme_iff.mp h0 with ⟨i, j, k, hEq⟩
        have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
          (0, 0)) (0, 0)) (1, 0)
        simp only [u₂, E00, E01, E10, toCslibTensor_pureTensor, Matrix.sub_apply,
          matUnit_apply] at hc
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hc
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hex
        rcases hex with h1 | h2 | h3
        · have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h1)
            (0, 0)) (0, 1)) (1, 0)
          simp [u₁, u₂, E00, E01, E10] at hc
        · have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h2)
            (0, 0)) (0, 1)) (1, 0)
          simp [v₂, u₂, E00, E01, E10, E11] at hc
        · have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h3)
            (0, 0)) (0, 1)) (1, 0)
          simp [v₃, u₂, E00, E01, E10, E11] at hc
    have hsum_rem : ∑ x ∈ S_rem, x = matMulTensor 2 (ZMod 2) - t₁ - t₂ := by
      have hsub : {t₁} ∪ {t₂} ⊆ S := Finset.union_subset (Finset.singleton_subset_iff.mpr ht₁_mem)
        (Finset.singleton_subset_iff.mpr ht₂_mem)
      have h1 := Finset.sum_sdiff hsub (f := id)
      dsimp only [id_eq] at h1
      rw [hS_scheme.sum_eq, Finset.sum_union (Finset.disjoint_singleton.mpr ht₁_ne_t₂),
        Finset.sum_singleton, Finset.sum_singleton] at h1
      rw [← h1]
      abel
    have hbad_sum :
        ∑ x ∈ (S_rem ∪ {lam • u₁}) ∪ {lam' • u₂}, x = matMulTensor 2 (ZMod 2) := by
      simpa only [horb_bot, S_rem, t₁, t₂, u₁, u₂] using hbad.sum_eq
    have hfirst_sum : ∑ x ∈ S_rem ∪ {lam • u₁}, x = ∑ x ∈ S_rem, x := by
      rcases Int.emod_two_eq_zero_or_one lam with h0 | h1
      · have hcast : (lam : ZMod 2) = 0 := by
          rw [← Int.emod_add_mul_ediv lam 2, h0]
          push_cast
          simp [show (2 : ZMod 2) = 0 by decide]
        have hz : lam • u₁ = 0 := by rw [← Int.cast_smul_eq_zsmul (ZMod 2), hcast, zero_smul]
        rw [hz]
        by_cases h0m : (0 : MatTensor 2 (ZMod 2)) ∈ S_rem
        · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h0m)]
        · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h0m),
            Finset.sum_singleton, add_zero]
      · have hcast : (lam : ZMod 2) = 1 := by
          rw [← Int.emod_add_mul_ediv lam 2, h1]
          push_cast
          simp [show (2 : ZMod 2) = 0 by decide]
        have ho : lam • u₁ = u₁ := by rw [← Int.cast_smul_eq_zsmul (ZMod 2), hcast, one_smul]
        rw [ho, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hu₁_rem)]
    have hfinal_cases :
        ∑ x ∈ (S_rem ∪ {lam • u₁}) ∪ {lam' • u₂}, x = ∑ x ∈ S_rem, x ∨
        ∑ x ∈ (S_rem ∪ {lam • u₁}) ∪ {lam' • u₂}, x = ∑ x ∈ S_rem, x + u₂ := by
      rcases Int.emod_two_eq_zero_or_one lam' with h0 | h1
      · left
        have hcast : (lam' : ZMod 2) = 0 := by
          rw [← Int.emod_add_mul_ediv lam' 2, h0]
          push_cast
          simp [show (2 : ZMod 2) = 0 by decide]
        have hz : lam' • u₂ = 0 := by rw [← Int.cast_smul_eq_zsmul (ZMod 2), hcast, zero_smul]
        rw [hz]
        by_cases h0m : (0 : MatTensor 2 (ZMod 2)) ∈ S_rem ∪ {lam • u₁}
        · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h0m), hfirst_sum]
        · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h0m),
            Finset.sum_singleton, add_zero, hfirst_sum]
      · right
        have hcast : (lam' : ZMod 2) = 1 := by
          rw [← Int.emod_add_mul_ediv lam' 2, h1]
          push_cast
          simp [show (2 : ZMod 2) = 0 by decide]
        have ho : lam' • u₂ = u₂ := by rw [← Int.cast_smul_eq_zsmul (ZMod 2), hcast, one_smul]
        have hu₂_not_u₁ : u₂ ≠ lam • u₁ := by
          intro hEq
          have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
            (0, 0)) (0, 1)) (1, 0)
          simp only [u₂, u₁, E00, E01, E10, map_zsmul, Pi.smul_apply, toCslibTensor_pureTensor,
            Matrix.sub_apply, Matrix.add_apply, matUnit_apply] at hc
          norm_num at hc
        have hu₂_not_in : u₂ ∉ S_rem ∪ {lam • u₁} := by
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨hu₂_not_rem, hu₂_not_u₁⟩
        rw [ho, Finset.sum_union (Finset.disjoint_singleton_right.mpr hu₂_not_in),
          Finset.sum_singleton, hfirst_sum]
    rcases hfinal_cases with hcase0 | hcase1
    · rw [hcase0, hsum_rem] at hbad_sum
      have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hbad_sum)
        (0, 0)) (0, 0)) (0, 0)
      simp [t₁, t₂, E00, E01, E10] at hc
    · rw [hcase1, hsum_rem] at hbad_sum
      have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hbad_sum)
        (0, 0)) (0, 0)) (0, 0)
      simp [t₁, t₂, u₂, E00, E01, E10] at hc

/-- **Joint non-vacuity witness for Section 6 (`CyclicBrentEquations` and
`cyclicBrent_int_to_commRing`)**: Strassen's `2 × 2` scheme over `ℤ` satisfies
`CyclicBrentEquations` with `k = 2` cyclic orbits and the `{{0, 1}}` diagonal partition
`partition2Indiscrete`. -/
theorem cyclicBrent_strassen_int_witness :
    ∃ (α β γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ),
      CyclicBrentEquations α β γ
        (by classical exact diagPartitionTensors ℤ partition2Indiscrete) := by
  classical
  let E00 : Matrix (Fin 2) (Fin 2) ℤ := matUnit 0 0
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := matUnit 0 1
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := matUnit 1 0
  let E11 : Matrix (Fin 2) (Fin 2) ℤ := matUnit 1 1
  let α : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
    | 0 => E00
    | 1 => E11
  let β : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
    | 0 => E01 - E11
    | 1 => E10 - E00
  let γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
    | 0 => E10 + E11
    | 1 => E00 + E01
  refine ⟨α, β, γ, fun i₁ i₂ j₁ j₂ k₁ k₂ ↦ ?_⟩
  simp only [map_sub, Pi.sub_apply, toCslibTensor_matMulTensor_apply,
    toCslibTensor_sum_diagPartitionTensors, partition2Indiscrete_parts, Finset.mem_singleton,
    exists_eq_left, Finset.mem_univ, and_self, and_true, cyclicBrentPoly, Fin.sum_univ_two,
    α, β, γ, E00, E01, E10, E11, Matrix.sub_apply, Matrix.add_apply, matUnit_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    fin_cases k₁ <;> fin_cases k₂ <;> decide

end CounterexampleAndNonVacuityWitnesses

end Papers.arxiv_2502_04514

end
