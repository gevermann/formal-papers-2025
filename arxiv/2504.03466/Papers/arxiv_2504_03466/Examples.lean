module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_03466.Applications

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Worked Paper Examples, Resilience Networks, and Errata Witnesses (`arXiv:2504.03466`)

This module formalizes the remaining worked `Example` environments across Sections 2–6 and the
source-errata witnesses of Bixuan Liu, *"Identifiability of VAR(1) model in a stationary setting"*
(`arXiv:2504.03466`):

1. **Example 1 two-decimal rounding check** (`\label{eg:glb_iden}`, `main.tex` lines 335–352):
   `approx_exampleGlobalLambda2_and_sigma`.
2. **Example 3 commutation-matrix block action** (`\label{eg:P}`, `main.tex` lines 516–546):
   `kronecker_one_mul_commP` and `kronecker_one_mul_commP_fin_three`.
3. **Example 4 explicit `3`-node extended Jacobian** (`main.tex` lines 581–659):
   `exampleExtJacFinThree`, `sigmaOf_mul_exampleExtJacFinThree`,
   `kronecker_self_exampleExtJacFinThree`, `psiProj_extBMatrix_exampleExtJacFinThree`, and
   `extJacobian_exampleExtJacFinThree`.
4. **Example 6 graph-reconstruction uniqueness** (`\label{fig:Eg_sig_mc}`, `main.tex` lines
   1018–1046): `eq_exampleVeeFinThree_iff_maximalClasses` and
   `setOf_maximalClasses_eq_vee_fin_three`.
5. **Example 9 unique reduced Schur matrix `B_G`** (`main.tex` lines 1363–1375):
   `examplePathFinThree`, `maximalClasses_examplePathFinThree`,
   `nonAdjacentSameMCPairs_examplePathFinThree`, and `bGMatrix_examplePathFinThree`.
6. **Examples 11 & 12 hierarchical trophic network** (`\label{fig:tro_net_c}`, `main.tex` lines
   1633–1654): `maximalClasses_exampleTrophicFinTen`, `exampleTrophicFinTenAlt`, and
   `unclassified_ambiguity_exampleTrophicFinTen`.
7. **Example 13 ecological resilience networks & `README.md#formalization-notes` witnesses**
   (`\label{fig:tro_net_a-b}`,
   `main.tex` lines 1662–1679 & `README.md#formalization-notes`): `exampleEcoNetA`,
   `exampleEcoNetB`,
   `maximalClasses_exampleEcoNetA`, `maximalClasses_exampleEcoNetB`,
   `sigmaOf_exampleEcoNetA_block_zero`, `exists_sigmaOf_exampleEcoNetB_ne_zero`,
   `exists_fin_five_disjoint_maximalClasses_sigmaOf_ne_zero`,
   `two_smul_one_notMem_interactionSpace`, and `half_smul_one_mem_interactionSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2504_03466

open Filter Matrix Relation
open scoped BigOperators Kronecker Matrix Topology

private lemma not_isSourceNode_of_adj {V : Type*} {G : Digraph V} {u v : V}
    (huv : G.Adj u v) (hnot : ¬ ReflTransGen G.Adj v u) : ¬ IsSourceNode G v :=
  fun hv ↦ hnot ((isSourceNode_iff_forall_reflTransGen.mp hv) u (.single huv))

/-! ### 1. Example 1 Two-Decimal Rounding Verification -/

section ExampleOneRounding

/-- Every entry of `exampleGlobalLambda2` and `exampleGlobalSigma` rounds to the two-decimal display
in Example 1 (`\label{eg:glb_iden}`, `main.tex` lines 335–352) within `< 0.005` (`1 / 200`). -/
theorem approx_exampleGlobalLambda2_and_sigma :
    (∀ i j : Fin 3,
      |exampleGlobalLambda2 i j -
        Matrix.of ![![1 / 2, 67 / 100, -1 / 100], ![0, 94 / 100, 2 / 100],
          ![0, 0, 38 / 100]] i j| < 1 / 200) ∧
    (∀ i j : Fin 3,
      |exampleGlobalSigma i j -
        Matrix.of ![![133 / 100, 85 / 100, 0], ![85 / 100, 2285 / 100, 60 / 100],
          ![0, 60 / 100, 119 / 100]] i j| < 1 / 200) := by
  let d : ℝ := Real.sqrt (950617 / 1077100)
  let f : ℝ := Real.sqrt (3489804 / 23765425)
  have hd_sq : d ^ 2 = 950617 / 1077100 := Real.sq_sqrt (by norm_num)
  have hf_sq : f ^ 2 = 3489804 / 23765425 := Real.sq_sqrt (by norm_num)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hf_nn : 0 ≤ f := Real.sqrt_nonneg _
  have hd_lo : 9394 / 10000 < d := by nlinarith
  have hd_hi : d < 9395 / 10000 := by nlinarith
  have hf_lo : 3832 / 10000 < f := by nlinarith
  have hf_hi : f < 3833 / 10000 := by nlinarith
  have hd_pos : 0 < d := by linarith
  have hd_inv_lo : 10000 / 9395 < d⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hd_pos]; linarith
  have hd_inv_hi : d⁻¹ < 10000 / 9394 := by
    rw [inv_lt_comm₀ hd_pos (by norm_num)]; linarith
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [exampleGlobalLambda2_def]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      try { norm_num }
    · change |(7 / 11) * (2 - d) - 67 / 100| < 1 / 200
      rw [abs_lt]; constructor <;> linarith
    · change |-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f)) - (-1 / 100)| < 1 / 200
      rw [abs_lt]; constructor <;> linarith
    · change |d - 94 / 100| < 1 / 200
      rw [abs_lt]; constructor <;> linarith
    · change |(2299 / 86168) * (d⁻¹ - f) - 2 / 100| < 1 / 200
      rw [abs_lt]; constructor <;> linarith
    · change |f - 38 / 100| < 1 / 200
      rw [abs_lt]; constructor <;> linarith
  · rw [exampleGlobalSigma_def]
    fin_cases i <;> fin_cases j <;>
      simp <;> norm_num

end ExampleOneRounding

/-! ### 2. Example 3 Commutation Matrix Action -/

section ExampleThreeCommP

/-- **Example 3 (`\label{eg:P}`, `main.tex` lines 516–546 — general dimension)**: right-multiplying
`A ⊗ₖ I` by the commutation matrix `commP` places `A i l` in entry `((i, j), (k, l))` when `j = k`
and `0` otherwise. -/
theorem kronecker_one_mul_commP {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    (A ⊗ₖ (1 : Matrix V V ℝ)) * (commP : Matrix (V × V) (V × V) ℝ) =
      Matrix.of fun ij kl ↦ if ij.2 = kl.1 then A ij.1 kl.2 else 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [commP_def, Matrix.mul_kroneckerComm, Matrix.submatrix_apply, Equiv.prodComm_apply, id_eq,
    Prod.swap_prod_mk, Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **Example 3 (`\label{eg:P}`, `main.tex` lines 517–545 — `n = 3`)**: on `Fin 3`, row `(r, s)` of
`(A ⊗ₖ I₃) * commP` places row `r` of `A` (`[A r 0, A r 1, A r 2]`) in block `s` (`p = s`) and `0`
in the other two `3`-column blocks (`p ≠ s`). -/
theorem kronecker_one_mul_commP_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (r s p q : Fin 3) :
    ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (commP : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)) (r, s) (p, q) =
      if s = p then A r q else 0 := by
  rw [kronecker_one_mul_commP, Matrix.of_apply]

end ExampleThreeCommP

/-! ### 3. Example 4 Explicit `3`-Node Extended Jacobian (`main.tex`, lines 581–659) -/

section ExampleFourExtJacobian

/-- `3`-node graph `G` from Example 4 (`main.tex` lines 581–596, `1..3` indexed as `0..2`):
`E_G = {(0, 0), (1, 1), (2, 2), (0, 2), (1, 0)}`. -/
def exampleExtJacFinThree : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 2), (1, 0)}

theorem exampleExtJacFinThree_def :
    exampleExtJacFinThree = Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 2), (1, 0)} := rfl

@[simp, grind =]
theorem exampleExtJacFinThree_adj (u v : Fin 3) :
    exampleExtJacFinThree.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) := by
  rw [exampleExtJacFinThree_def, Digraph.ofArcSet_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleExtJacFinThree : HasSelfLoops exampleExtJacFinThree :=
  fun v ↦ (exampleExtJacFinThree_adj v v).mpr (.inl rfl)

theorem noMultiEdges_exampleExtJacFinThree : NoMultiEdges exampleExtJacFinThree := by
  intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all

/-- **Example 4 (`main.tex` lines 600–605)**: explicit `3 × 3` matrix formula for `Σ Λ` when `Λ` is
supported on `exampleExtJacFinThree`. -/
theorem sigmaOf_mul_exampleExtJacFinThree {Λ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΛ : SupportedOn exampleExtJacFinThree Λ) (ω : ℝ) :
    sigmaOf Λ ω * Λ =
      let S := sigmaOf Λ ω
      Matrix.of ![![S 0 0 * Λ 0 0 + S 0 1 * Λ 1 0, S 0 1 * Λ 1 1,
          S 0 0 * Λ 0 2 + S 0 2 * Λ 2 2],
        ![S 1 0 * Λ 0 0 + S 1 1 * Λ 1 0, S 1 1 * Λ 1 1,
          S 1 0 * Λ 0 2 + S 1 2 * Λ 2 2],
        ![S 2 0 * Λ 0 0 + S 2 1 * Λ 1 0, S 2 1 * Λ 1 1,
          S 2 0 * Λ 0 2 + S 2 2 * Λ 2 2]] := by
  have h01 : Λ 0 1 = 0 := hΛ 0 1 (by simp)
  have h12 : Λ 1 2 = 0 := hΛ 1 2 (by simp)
  have h20 : Λ 2 0 = 0 := hΛ 2 0 (by simp)
  have h21 : Λ 2 1 = 0 := hΛ 2 1 (by simp)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [h01, h12, h20, h21]

/-- **Example 4 (`main.tex` lines 612–637)**: Kronecker-product entries `A = Λ ⊗ₖ Λ` on
`exampleExtJacFinThree`, vanishing on all zero blocks `(0, 1)`, `(1, 2)`, `(2, 0)`, `(2, 1)`. -/
theorem kronecker_self_exampleExtJacFinThree {Λ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΛ : SupportedOn exampleExtJacFinThree Λ) (i k j l : Fin 3) :
    ((exampleExtJacFinThree.Adj i j ∧ exampleExtJacFinThree.Adj k l) →
        (Λ ⊗ₖ Λ) (i, k) (j, l) = Λ i j * Λ k l) ∧
      (¬ (exampleExtJacFinThree.Adj i j ∧ exampleExtJacFinThree.Adj k l) →
        (Λ ⊗ₖ Λ) (i, k) (j, l) = 0) := by
  rw [Matrix.kroneckerMap_apply]
  refine ⟨fun _ ↦ rfl, fun h ↦ ?_⟩
  rcases not_and_or.mp h with hij | hkl
  · rw [hΛ i j hij, zero_mul]
  · rw [hΛ k l hkl, mul_zero]

/-- **Example 4 (`main.tex` lines 607–659)**: explicit entries of `ψ_G(B)` across all five edge rows
`(0, 0), (0, 2), (1, 0), (1, 1), (2, 2)` and the `ω` row, together with the fixed-point and
closed-form formulas for `extJacobian exampleExtJacFinThree Λ ω`. -/
theorem extJacobian_exampleExtJacFinThree (Λ : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ) :
    let SL := sigmaOf Λ ω * Λ
    let P := psiProj exampleExtJacFinThree (extBMatrix Λ ω)
    let e00 : EdgeIdx exampleExtJacFinThree := ⟨(0, 0), by simp⟩
    let e02 : EdgeIdx exampleExtJacFinThree := ⟨(0, 2), by simp⟩
    let e10 : EdgeIdx exampleExtJacFinThree := ⟨(1, 0), by simp⟩
    let e11 : EdgeIdx exampleExtJacFinThree := ⟨(1, 1), by simp⟩
    let e22 : EdgeIdx exampleExtJacFinThree := ⟨(2, 2), by simp⟩
    (P (Sum.inl e00) (0, 0) = 2 * SL 0 0 ∧ P (Sum.inl e00) (0, 1) = SL 0 1 ∧
      P (Sum.inl e00) (0, 2) = SL 0 2 ∧ P (Sum.inl e00) (1, 1) = 0 ∧
      P (Sum.inl e00) (2, 2) = 0) ∧
    (P (Sum.inl e02) (0, 2) = SL 0 0 ∧ P (Sum.inl e02) (1, 2) = SL 0 1 ∧
      P (Sum.inl e02) (2, 2) = 2 * SL 0 2 ∧ P (Sum.inl e02) (0, 0) = 0) ∧
    (P (Sum.inl e10) (0, 0) = 2 * SL 1 0 ∧ P (Sum.inl e10) (0, 1) = SL 1 1 ∧
      P (Sum.inl e10) (0, 2) = SL 1 2 ∧ P (Sum.inl e10) (1, 1) = 0) ∧
    (P (Sum.inl e11) (0, 1) = SL 1 0 ∧ P (Sum.inl e11) (1, 1) = 2 * SL 1 1 ∧
      P (Sum.inl e11) (1, 2) = SL 1 2 ∧ P (Sum.inl e11) (0, 0) = 0) ∧
    (P (Sum.inl e22) (0, 2) = SL 2 0 ∧ P (Sum.inl e22) (1, 2) = SL 2 1 ∧
      P (Sum.inl e22) (2, 2) = 2 * SL 2 2 ∧ P (Sum.inl e22) (0, 0) = 0) ∧
    (∀ i j : Fin 3, P (Sum.inr ()) (i, j) = if i = j then 1 else 0) ∧
    (IsUnit ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) - Λ ⊗ₖ Λ) →
      extJacobian exampleExtJacFinThree Λ ω =
        extJacobian exampleExtJacFinThree Λ ω * (Λ ⊗ₖ Λ) + P ∧
      extJacobian exampleExtJacFinThree Λ ω =
        P * ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) - Λ ⊗ₖ Λ)⁻¹) := by
  intro SL P e00 e02 e10 e11 e22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hu ↦
    ⟨extJacobian_eq exampleExtJacFinThree
        ((isUnit_one_sub_kronecker_transpose_iff Λ).mpr hu) ω,
      extJacobian_eq_psiProj_extBMatrix_mul_inv exampleExtJacFinThree hu ω⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [P, SL, e00, two_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, SL, e02, two_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, SL, e10, two_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, SL, e11, two_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, SL, e22, two_mul]
  · intro i j; simp [P]

end ExampleFourExtJacobian

/-! ### 4. Example 6 Graph-Reconstruction Uniqueness -/

section ExampleSixUniqueness

/-- **Example 6 Uniqueness (`\label{fig:Eg_sig_mc}`, `main.tex` line 1039)**: among directed graphs
on `Fin 3` with standing self-loops (`HasSelfLoops G`), `exampleVeeFinThree` (`0 → 1, 2 → 1` with
self-loops) is the **unique** graph whose maximal classes are `{{0, 1}, {1, 2}}`. -/
theorem eq_exampleVeeFinThree_iff_maximalClasses (G : Digraph (Fin 3)) :
    HasSelfLoops G ∧ maximalClasses G = {{0, 1}, {1, 2}} ↔ G = exampleVeeFinThree := by
  refine ⟨fun ⟨hloop, hmc⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have hmem01 : ({0, 1} : Set (Fin 3)) ∈ maximalClasses G := by rw [hmc]; simp
    have hmem12 : ({1, 2} : Set (Fin 3)) ∈ maximalClasses G := by rw [hmc]; simp
    obtain ⟨s₁, hs₁, hR₁⟩ := hmem01
    obtain ⟨s₂, hs₂, hR₂⟩ := hmem12
    have hclosed₁ : ∀ u ∈ ({0, 1} : Set (Fin 3)), ∀ v, G.Adj u v → v ∈ ({0, 1} : Set (Fin 3)) := by
      intro u hu v huv
      rw [hR₁] at hu ⊢
      exact Relation.ReflTransGen.tail hu huv
    have hclosed₂ : ∀ u ∈ ({1, 2} : Set (Fin 3)), ∀ v, G.Adj u v → v ∈ ({1, 2} : Set (Fin 3)) := by
      intro u hu v huv
      rw [hR₂] at hu ⊢
      exact Relation.ReflTransGen.tail hu huv
    have hn10 : ¬ G.Adj 1 0 := fun h ↦ by simpa using hclosed₂ 1 (by simp) 0 h
    have hn12 : ¬ G.Adj 1 2 := fun h ↦ by simpa using hclosed₁ 1 (by simp) 2 h
    have hn02 : ¬ G.Adj 0 2 := fun h ↦ by simpa using hclosed₁ 0 (by simp) 2 h
    have hn20 : ¬ G.Adj 2 0 := fun h ↦ by simpa using hclosed₂ 2 (by simp) 0 h
    have h1_only : ∀ z, ReflTransGen G.Adj 1 z → z = 1 := by
      intro z hz
      induction hz with
      | refl => rfl
      | @tail a b _ hab ih =>
        subst ih
        fin_cases b
        · exact (hn10 hab).elim
        · rfl
        · exact (hn12 hab).elim
    have hs₁_eq : s₁ = 0 := by
      have hs₁_in : s₁ ∈ ({0, 1} : Set (Fin 3)) := hR₁.symm ▸ mem_reachableSet_self G s₁
      rcases hs₁_in with rfl | h1
      · rfl
      · have h1' : s₁ = 1 := by simpa using h1
        subst h1'
        have h0_in : (0 : Fin 3) ∈ reachableSet G 1 := by rw [← hR₁]; simp
        exact absurd (h1_only 0 h0_in) (by decide)
    have hs₂_eq : s₂ = 2 := by
      have hs₂_in : s₂ ∈ ({1, 2} : Set (Fin 3)) := hR₂.symm ▸ mem_reachableSet_self G s₂
      rcases hs₂_in with rfl | h2
      · have h0_in : (2 : Fin 3) ∈ reachableSet G 1 := by rw [← hR₂]; simp
        exact absurd (h1_only 2 h0_in) (by decide)
      · simpa using h2
    have hadj01 : G.Adj 0 1 := by
      subst hs₁_eq
      have h01_reach : ReflTransGen G.Adj 0 1 := by
        change (1 : Fin 3) ∈ reachableSet G 0; rw [← hR₁]; simp
      by_contra hn01
      have h0_only : ∀ z, ReflTransGen G.Adj 0 z → z = 0 := by
        intro z hz
        induction hz with
        | refl => rfl
        | @tail a b _ hab ih =>
          subst ih
          fin_cases b
          · rfl
          · exact (hn01 hab).elim
          · exact (hn02 hab).elim
      exact absurd (h0_only 1 h01_reach) (by decide)
    have hadj21 : G.Adj 2 1 := by
      subst hs₂_eq
      have h21_reach : ReflTransGen G.Adj 2 1 := by
        change (1 : Fin 3) ∈ reachableSet G 2; rw [← hR₂]; simp
      by_contra hn21
      have h2_only : ∀ z, ReflTransGen G.Adj 2 z → z = 2 := by
        intro z hz
        induction hz with
        | refl => rfl
        | @tail a b _ hab ih =>
          subst ih
          fin_cases b
          · exact (hn20 hab).elim
          · exact (hn21 hab).elim
          · rfl
      exact absurd (h2_only 1 h21_reach) (by decide)
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [hloop.adj, hadj01, hadj21, hn02, hn10, hn12, hn20]
  · subst hG
    exact ⟨hasSelfLoops_exampleVeeFinThree, maximalClasses_exampleVeeFinThree⟩

/-- Set formulation of Example 6 uniqueness. -/
theorem setOf_maximalClasses_eq_vee_fin_three :
    {G : Digraph (Fin 3) | HasSelfLoops G ∧ maximalClasses G = {{0, 1}, {1, 2}}} =
      {exampleVeeFinThree} := by
  ext G
  exact eq_exampleVeeFinThree_iff_maximalClasses G

end ExampleSixUniqueness

/-! ### 5. Example 9 Unique Reduced Matrix `B_G` on a `3`-Node Path (`main.tex`, lines 1363–1375) -/

section ExampleNinePathBG

/-- `3`-node directed path `0 → 1 → 2` with standing self-loops (`main.tex` lines 1363–1375,
`1..3` indexed as `0..2`). -/
def examplePathFinThree : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)}

theorem examplePathFinThree_def :
    examplePathFinThree = Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)} := rfl

@[simp, grind =]
theorem examplePathFinThree_adj (u v : Fin 3) :
    examplePathFinThree.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  rw [examplePathFinThree_def, Digraph.ofArcSet_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_examplePathFinThree : HasSelfLoops examplePathFinThree :=
  fun v ↦ (examplePathFinThree_adj v v).mpr (.inl rfl)

theorem noMultiEdges_examplePathFinThree : NoMultiEdges examplePathFinThree := by
  intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all

/-- `examplePathFinThree` has the single maximal class `{0, 1, 2}` (from unique source `0`). -/
theorem maximalClasses_examplePathFinThree :
    maximalClasses examplePathFinThree = {{0, 1, 2}} := by
  have hsrc0 : IsSourceNode examplePathFinThree 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc1 : ¬ IsSourceNode examplePathFinThree 1 :=
    not_isSourceNode_of_adj (u := 0) (by simp) fun h10 ↦ by
      have hclosed : ∀ z, ReflTransGen examplePathFinThree.Adj 1 z → z = 1 ∨ z = 2 := by
        intro z hz
        induction hz with
        | refl => exact .inl rfl
        | @tail a b _ hab ih => rcases ih with rfl | rfl <;> fin_cases b <;> simp at hab ⊢
      simpa using hclosed 0 h10
  have hnsrc2 : ¬ IsSourceNode examplePathFinThree 2 :=
    not_isSourceNode_of_adj (u := 1) (by simp) fun h21 ↦ by
      have hclosed : ∀ z, ReflTransGen examplePathFinThree.Adj 2 z → z = 2 := by
        intro z hz
        induction hz with
        | refl => rfl
        | @tail a b _ hab ih => subst ih; fin_cases b <;> simp at hab ⊢
      simpa using hclosed 1 h21
  have hR0 : reachableSet examplePathFinThree 0 = {0, 1, 2} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨fun _ ↦ by fin_cases x <;> simp, fun _ ↦ ?_⟩
    fin_cases x
    · exact .refl
    · exact .single (by simp)
    · exact Relation.ReflTransGen.tail (.single (by simp : examplePathFinThree.Adj 0 1)) (by simp)
  ext M
  simp only [mem_maximalClasses_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hM ↦ ⟨0, hsrc0, hM.trans hR0.symm⟩⟩
  rintro ⟨s, hs, rfl⟩
  fin_cases s
  · exact hR0
  · exact (hnsrc1 hs).elim
  · exact (hnsrc2 hs).elim

/-- **Example 9 Uniqueness of Non-Adjacent Pair (`main.tex` line 1364)**: on `examplePathFinThree`,
`s(0, 2)` is the unique unordered pair of distinct non-adjacent vertices sharing a maximal class,
so there is only one choice of `B_G`. -/
theorem nonAdjacentSameMCPairs_examplePathFinThree :
    nonAdjacentSameMCPairs examplePathFinThree = {s(0, 2)} := by
  have hmem : ∀ x : Fin 3, x ∈ ({0, 1, 2} : Set (Fin 3)) := fun x ↦ by fin_cases x <;> simp
  have hsame : ∀ a b : Fin 3, SameMaximalClass examplePathFinThree a b := fun a b ↦
    sameMaximalClass_iff.mpr ⟨{0, 1, 2}, by rw [maximalClasses_examplePathFinThree]; rfl,
      hmem a, hmem b⟩
  ext p
  refine Sym2.ind (fun a b ↦ ?_) p
  rw [mem_nonAdjacentSameMCPairs_mk, Finset.mem_singleton, Sym2.eq_iff]
  fin_cases a <;> fin_cases b <;> simp [hsame]

/-- **Example 9 Explicit `3 × 3` Matrix `B_G` (`main.tex` lines 1366–1374)**: exact entry formulas
for `bGMatrix examplePathFinThree 0 2 Λ ω` across rows/columns `(0, 1)`, `(1, 2)`, and `ω`/`(0, 2)`.
-/
theorem bGMatrix_examplePathFinThree (Λ : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ) :
    let SL := sigmaOf Λ ω * Λ
    let e01 : NonLoopEdgeIdx examplePathFinThree := ⟨(0, 1), by decide, by simp⟩
    let e12 : NonLoopEdgeIdx examplePathFinThree := ⟨(1, 2), by decide, by simp⟩
    let B := bGMatrix examplePathFinThree 0 2 Λ ω
    (B (Sum.inl e01) (Sum.inl e01) = SL 0 0 * SL 1 1 - SL 0 1 * SL 1 0 ∧
      B (Sum.inl e01) (Sum.inl e12) = SL 0 2 * SL 1 1 - SL 0 1 * SL 1 2 ∧
      B (Sum.inl e01) (Sum.inr ()) = 0) ∧
    (B (Sum.inl e12) (Sum.inl e01) = 0 ∧
      B (Sum.inl e12) (Sum.inl e12) = SL 1 1 * SL 2 2 - SL 1 2 * SL 2 1 ∧
      B (Sum.inl e12) (Sum.inr ()) = SL 1 0 * SL 2 2 - SL 1 2 * SL 2 0) ∧
    (B (Sum.inr ()) (Sum.inl e01) = SL 0 1 * (SL 0 0)⁻¹ + SL 1 0 * (SL 1 1)⁻¹ ∧
      B (Sum.inr ()) (Sum.inl e12) = SL 1 2 * (SL 1 1)⁻¹ + SL 2 1 * (SL 2 2)⁻¹ ∧
      B (Sum.inr ()) (Sum.inr ()) = SL 0 2 * (SL 0 0)⁻¹ + SL 2 0 * (SL 2 2)⁻¹) := by
  intro SL e01 e12 B
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [B, bGMatrix_def, SL, e01, e12]

end ExampleNinePathBG

/-! ### 6. Examples 11 & 12 Hierarchical Trophic Network -/

section ExamplesElevenTwelveTrophic

@[simp, grind =]
theorem exampleTrophicFinTen_adj (u v : Fin 10) :
    exampleTrophicFinTen.Adj u v ↔
      u = v ∨
      (u = 0 ∧ (v = 5 ∨ v = 6)) ∨
      (u = 1 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 2 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9)) ∨
      (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) := Iff.rfl

private lemma isDirectedBipartite_source_iff {V : Type*} {R : Set V} {G : Digraph V}
    (hbip : IsDirectedBipartite R G) (hfed : ∀ c ∉ R, ∃ r ∈ R, G.Adj r c) (v : V) :
    IsSourceNode G v ↔ v ∈ R := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hvR
    obtain ⟨r, hrR, hrv⟩ := hfed v hvR
    have hback : ∀ {a b : V}, ReflTransGen G.Adj a b → b ∈ R → a ∈ R := by
      intro a b hab hbR
      induction hab with
      | refl => exact hbR
      | @tail x y _ hxy ih =>
        by_cases heq : x = y
        · exact ih (heq ▸ hbR)
        · exact False.elim ((hbip.2 x y heq hxy).2 hbR)
    exact not_isSourceNode_of_adj hrv (fun hvr ↦ hvR (hback hvr hrR)) hv
  · refine isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ ?_
    exact (hbip.2 u v hne huv).2 hv

private lemma isDirectedBipartite_reachableSet_eq {V : Type*} {R : Set V} {G : Digraph V}
    (hbip : IsDirectedBipartite R G) (r : V) :
    reachableSet G r = {v | G.Adj r v} := by
  ext v; rw [mem_reachableSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  induction h with
  | refl => exact hbip.1 r
  | @tail x y _ hxy ih =>
    by_cases heq : x = y
    · exact heq ▸ ih
    · by_cases hrx : r = x
      · exact hrx ▸ hxy
      · exact False.elim ((hbip.2 r x hrx ih).2 (hbip.2 x y heq hxy).1)

/-- **Example 11 (`\label{fig:tro_net_c}`, `main.tex` lines 1633–1646)**: the maximal classes of the
`10`-species trophic network `exampleTrophicFinTen` (`1..10` indexed as `0..9`) are
`{{0, 5, 6}, {1, 5, 6, 7, 8}, {2, 5, 6, 7, 8, 9}, {3, 5}, {4, 5}}`. -/
theorem maximalClasses_exampleTrophicFinTen :
    maximalClasses exampleTrophicFinTen =
      {{0, 5, 6}, {1, 5, 6, 7, 8}, {2, 5, 6, 7, 8, 9}, {3, 5}, {4, 5}} := by
  let R : Set (Fin 10) := {0, 1, 2, 3, 4}
  have hbip := isDirectedBipartite_exampleTrophicFinTen
  have hfed : ∀ c ∉ R, ∃ r ∈ R, exampleTrophicFinTen.Adj r c := by
    intro c hc; fin_cases c <;> simp [R] at hc ⊢
  have hsrc : ∀ v : Fin 10, IsSourceNode exampleTrophicFinTen v ↔ v ∈ R :=
    isDirectedBipartite_source_iff hbip hfed
  have hR0 : reachableSet exampleTrophicFinTen 0 = {0, 5, 6} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR1 : reachableSet exampleTrophicFinTen 1 = {1, 5, 6, 7, 8} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR2 : reachableSet exampleTrophicFinTen 2 = {2, 5, 6, 7, 8, 9} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR3 : reachableSet exampleTrophicFinTen 3 = {3, 5} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR4 : reachableSet exampleTrophicFinTen 4 = {4, 5} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  ext M
  simp only [mem_maximalClasses_iff, hsrc]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · simp [hR0]
    · simp [hR1]
    · simp [hR2]
    · simp [hR3]
    · simp [hR4]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [R], hR0.symm⟩
    · exact ⟨1, by simp [R], hR1.symm⟩
    · exact ⟨2, by simp [R], hR2.symm⟩
    · exact ⟨3, by simp [R], hR3.symm⟩
    · exact ⟨4, by simp [R], hR4.symm⟩

/-- Alternative directed bipartite `10`-species trophic network obtained by swapping the roles of
species `2` (`3` in `1..10`) and species `9` (`10` in `1..10`) inside maximal class
`{2, 5, 6, 7, 8, 9}` (Example 12, `main.tex` lines 1651–1653). -/
def exampleTrophicFinTenAlt : Digraph (Fin 10) :=
  { Adj := fun u v ↦
      u = v ∨
      (u = 0 ∧ (v = 5 ∨ v = 6)) ∨
      (u = 1 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 9 ∧ (v = 2 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) }

@[simp, grind =]
theorem exampleTrophicFinTenAlt_adj (u v : Fin 10) :
    exampleTrophicFinTenAlt.Adj u v ↔
      u = v ∨
      (u = 0 ∧ (v = 5 ∨ v = 6)) ∨
      (u = 1 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 9 ∧ (v = 2 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) := Iff.rfl

/-- **Example 12 (`\label{fig:tro_net_c}`, `main.tex` lines 1651–1653)**: without prior knowledge of
which species are resources and which are consumers, the distinct directed bipartite network
`exampleTrophicFinTenAlt` (with resources `{0, 1, 3, 4, 9}`) has the **exact same** maximal classes
as `exampleTrophicFinTen`, so the full graph cannot be uniquely recovered from its maximal classes
alone (even though `0, 1, 3, 4` are still uniquely determined in the other four maximal classes). -/
theorem unclassified_ambiguity_exampleTrophicFinTen :
    IsDirectedBipartite ({0, 1, 3, 4, 9} : Set (Fin 10)) exampleTrophicFinTenAlt ∧
      exampleTrophicFinTenAlt ≠ exampleTrophicFinTen ∧
      maximalClasses exampleTrophicFinTenAlt = maximalClasses exampleTrophicFinTen := by
  let R' : Set (Fin 10) := {0, 1, 3, 4, 9}
  have hbip : IsDirectedBipartite R' exampleTrophicFinTenAlt := by
    refine ⟨fun v ↦ .inl rfl, fun u v hne huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [R'] at hne huv ⊢
  have hne : exampleTrophicFinTenAlt ≠ exampleTrophicFinTen := by
    intro h
    have hadj : exampleTrophicFinTen.Adj 2 9 := by simp
    rw [← h] at hadj
    simp at hadj
  have hfed : ∀ c ∉ R', ∃ r ∈ R', exampleTrophicFinTenAlt.Adj r c := by
    intro c hc; fin_cases c <;> simp [R'] at hc ⊢
  have hsrc : ∀ v : Fin 10, IsSourceNode exampleTrophicFinTenAlt v ↔ v ∈ R' :=
    isDirectedBipartite_source_iff hbip hfed
  have hR0 : reachableSet exampleTrophicFinTenAlt 0 = {0, 5, 6} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR1 : reachableSet exampleTrophicFinTenAlt 1 = {1, 5, 6, 7, 8} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR9 : reachableSet exampleTrophicFinTenAlt 9 = {2, 5, 6, 7, 8, 9} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR3 : reachableSet exampleTrophicFinTenAlt 3 = {3, 5} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  have hR4 : reachableSet exampleTrophicFinTenAlt 4 = {4, 5} := by
    rw [isDirectedBipartite_reachableSet_eq hbip]; ext v; fin_cases v <;> simp
  refine ⟨hbip, hne, ?_⟩
  rw [maximalClasses_exampleTrophicFinTen]
  ext M
  simp only [mem_maximalClasses_iff, hsrc]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · simp [hR0]
    · simp [hR1]
    · simp [hR3]
    · simp [hR4]
    · simp [hR9]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [R'], hR0.symm⟩
    · exact ⟨1, by simp [R'], hR1.symm⟩
    · exact ⟨9, by simp [R'], hR9.symm⟩
    · exact ⟨3, by simp [R'], hR3.symm⟩
    · exact ⟨4, by simp [R'], hR4.symm⟩

end ExamplesElevenTwelveTrophic

/-! ### 7. Example 13 Ecological Resilience Networks &
`README.md#formalization-notes` -/

section ExampleThirteenAndErrata

/-- Ecological Network `A` from Example 13 (`\label{fig:tro_net_a-b}`, `main.tex` lines 1662–1679,
`1..6` indexed as `0..5`): two separate three-level food chains `0 → 1 → 2` and `3 → 4 → 5` (with
standing self-loops), whose maximal classes are `{{0, 1, 2}, {3, 4, 5}}`. -/
def exampleEcoNetA : Digraph (Fin 6) :=
  Digraph.ofArcSet
    {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (0, 1), (1, 2), (3, 4), (4, 5)}

/-- Ecological Network `B` from Example 13 (`\label{fig:tro_net_a-b}`, `main.tex` lines 1662–1679,
`1..6` indexed as `0..5`): cross-linked three-level network (`0 → 1 → 2`, `1 → 5`, `3 → 4 → 5`,
`4 → 2`, with standing self-loops), whose maximal classes are `{{0, 1, 2, 5}, {2, 3, 4, 5}}`. -/
def exampleEcoNetB : Digraph (Fin 6) :=
  Digraph.ofArcSet
    {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (0, 1), (1, 2), (1, 5), (3, 4), (4, 2),
      (4, 5)}

@[simp, grind =]
theorem exampleEcoNetA_adj (u v : Fin 6) :
    exampleEcoNetA.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by
  rw [exampleEcoNetA, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

@[simp, grind =]
theorem exampleEcoNetB_adj (u v : Fin 6) :
    exampleEcoNetB.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) := by
  rw [exampleEcoNetB, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleEcoNetA : HasSelfLoops exampleEcoNetA :=
  fun v ↦ (exampleEcoNetA_adj v v).mpr (.inl rfl)

theorem hasSelfLoops_exampleEcoNetB : HasSelfLoops exampleEcoNetB :=
  fun v ↦ (exampleEcoNetB_adj v v).mpr (.inl rfl)

/-- **Example 13 (`\label{fig:tro_net_a-b}`, `main.tex` lines 1670–1673)**: the maximal classes of
Network `A` are `{{0, 1, 2}, {3, 4, 5}}`. -/
theorem maximalClasses_exampleEcoNetA :
    maximalClasses exampleEcoNetA = {{0, 1, 2}, {3, 4, 5}} := by
  have hsrc0 : IsSourceNode exampleEcoNetA 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc3 : IsSourceNode exampleEcoNetA 3 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc1 : ¬ IsSourceNode exampleEcoNetA 1 :=
    not_isSourceNode_of_adj (u := 0) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetA.Adj 1 z → z = 1 ∨ z = 2 := by
        intro z hz; induction hz with
        | refl => exact .inl rfl
        | @tail a b _ hab ih => rcases ih with rfl | rfl <;> fin_cases b <;> simp at hab ⊢
      simpa using hc 0 h
  have hnsrc2 : ¬ IsSourceNode exampleEcoNetA 2 :=
    not_isSourceNode_of_adj (u := 1) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetA.Adj 2 z → z = 2 := by
        intro z hz; induction hz with
        | refl => rfl
        | @tail a b _ hab ih => subst ih; fin_cases b <;> simp at hab ⊢
      simpa using hc 1 h
  have hnsrc4 : ¬ IsSourceNode exampleEcoNetA 4 :=
    not_isSourceNode_of_adj (u := 3) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetA.Adj 4 z → z = 4 ∨ z = 5 := by
        intro z hz; induction hz with
        | refl => exact .inl rfl
        | @tail a b _ hab ih => rcases ih with rfl | rfl <;> fin_cases b <;> simp at hab ⊢
      simpa using hc 3 h
  have hnsrc5 : ¬ IsSourceNode exampleEcoNetA 5 :=
    not_isSourceNode_of_adj (u := 4) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetA.Adj 5 z → z = 5 := by
        intro z hz; induction hz with
        | refl => rfl
        | @tail a b _ hab ih => subst ih; fin_cases b <;> simp at hab ⊢
      simpa using hc 4 h
  have hR0 : reachableSet exampleEcoNetA 0 = {0, 1, 2} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => simp
      | @tail a b _ hab ih => rcases ih with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢
    · rcases h with rfl | rfl | rfl
      · exact .refl
      · exact .single (by simp)
      · exact Relation.ReflTransGen.tail (.single (by simp : exampleEcoNetA.Adj 0 1)) (by simp)
  have hR3 : reachableSet exampleEcoNetA 3 = {3, 4, 5} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => simp
      | @tail a b _ hab ih => rcases ih with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢
    · rcases h with rfl | rfl | rfl
      · exact .refl
      · exact .single (by simp)
      · exact Relation.ReflTransGen.tail (.single (by simp : exampleEcoNetA.Adj 3 4)) (by simp)
  ext M; simp only [mem_maximalClasses_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩; fin_cases s
    · simp [hR0]
    · exact (hnsrc1 hs).elim
    · exact (hnsrc2 hs).elim
    · simp [hR3]
    · exact (hnsrc4 hs).elim
    · exact (hnsrc5 hs).elim
  · rintro (rfl | rfl)
    · exact ⟨0, hsrc0, hR0.symm⟩
    · exact ⟨3, hsrc3, hR3.symm⟩

/-- **Example 13 (`\label{fig:tro_net_a-b}`, `main.tex` lines 1674–1677)**: the maximal classes of
Network `B` are `{{0, 1, 2, 5}, {2, 3, 4, 5}}`. -/
theorem maximalClasses_exampleEcoNetB :
    maximalClasses exampleEcoNetB = {{0, 1, 2, 5}, {2, 3, 4, 5}} := by
  have hsrc0 : IsSourceNode exampleEcoNetB 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc3 : IsSourceNode exampleEcoNetB 3 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc1 : ¬ IsSourceNode exampleEcoNetB 1 :=
    not_isSourceNode_of_adj (u := 0) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetB.Adj 1 z → z = 1 ∨ z = 2 ∨ z = 5 := by
        intro z hz; induction hz with
        | refl => exact .inl rfl
        | @tail a b _ hab ih =>
          rcases ih with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢
      simpa using hc 0 h
  have hnsrc2 : ¬ IsSourceNode exampleEcoNetB 2 :=
    not_isSourceNode_of_adj (u := 1) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetB.Adj 2 z → z = 2 := by
        intro z hz; induction hz with
        | refl => rfl
        | @tail a b _ hab ih => subst ih; fin_cases b <;> simp at hab ⊢
      simpa using hc 1 h
  have hnsrc4 : ¬ IsSourceNode exampleEcoNetB 4 :=
    not_isSourceNode_of_adj (u := 3) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetB.Adj 4 z → z = 2 ∨ z = 4 ∨ z = 5 := by
        intro z hz; induction hz with
        | refl => exact .inr (.inl rfl)
        | @tail a b _ hab ih =>
          rcases ih with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢
      simpa using hc 3 h
  have hnsrc5 : ¬ IsSourceNode exampleEcoNetB 5 :=
    not_isSourceNode_of_adj (u := 4) (by simp) fun h ↦ by
      have hc : ∀ z, ReflTransGen exampleEcoNetB.Adj 5 z → z = 5 := by
        intro z hz; induction hz with
        | refl => rfl
        | @tail a b _ hab ih => subst ih; fin_cases b <;> simp at hab ⊢
      simpa using hc 4 h
  have hR0 : reachableSet exampleEcoNetB 0 = {0, 1, 2, 5} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => simp
      | @tail a b _ hab ih =>
        rcases ih with rfl | rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢
    · rcases h with rfl | rfl | rfl | rfl
      · exact .refl
      · exact .single (by simp)
      · exact Relation.ReflTransGen.tail (.single (by simp : exampleEcoNetB.Adj 0 1)) (by simp)
      · exact Relation.ReflTransGen.tail (.single (by simp : exampleEcoNetB.Adj 0 1)) (by simp)
  have hR3 : reachableSet exampleEcoNetB 3 = {2, 3, 4, 5} := by
    ext x; rw [mem_reachableSet_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => simp
      | @tail a b _ hab ih =>
        rcases ih with rfl | rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢
    · rcases h with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.tail (.single (by simp : exampleEcoNetB.Adj 3 4)) (by simp)
      · exact .refl
      · exact .single (by simp)
      · exact Relation.ReflTransGen.tail (.single (by simp : exampleEcoNetB.Adj 3 4)) (by simp)
  ext M; simp only [mem_maximalClasses_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩; fin_cases s
    · simp [hR0]
    · exact (hnsrc1 hs).elim
    · exact (hnsrc2 hs).elim
    · simp [hR3]
    · exact (hnsrc4 hs).elim
    · exact (hnsrc5 hs).elim
  · rintro (rfl | rfl)
    · exact ⟨0, hsrc0, hR0.symm⟩
    · exact ⟨3, hsrc3, hR3.symm⟩

/-- **Example 13 Network `A` Resilience (`\label{fig:tro_net_a-b}`, `main.tex` lines 1678–1679)**:
because the only two maximal classes `{0, 1, 2}` and `{3, 4, 5}` of `exampleEcoNetA` are disjoint,
`sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses` implies that vertices `{0, 1, 2}` (`1–3`) have
zero stationary covariance with vertices `{3, 4, 5}` (`4–6`) for every
`Λ ∈ interactionSpace exampleEcoNetA` and `ω : ℝ`. -/
theorem sigmaOf_exampleEcoNetA_block_zero {Λ : Matrix (Fin 6) (Fin 6) ℝ}
    (hΛ : Λ ∈ interactionSpace exampleEcoNetA) (ω : ℝ) {u v : Fin 6}
    (hu : u ∈ ({0, 1, 2} : Set (Fin 6))) (hv : v ∈ ({3, 4, 5} : Set (Fin 6))) :
    sigmaOf Λ ω u v = 0 := by
  have hdisj : ∀ M' ∈ maximalClasses exampleEcoNetA,
      M' ≠ ({0, 1, 2} : Set (Fin 6)) → Disjoint ({0, 1, 2} : Set (Fin 6)) M' := by
    rw [maximalClasses_exampleEcoNetA]
    rintro M' (rfl | rfl) hne
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> simp at hx2
  have hv_not : v ∉ ({0, 1, 2} : Set (Fin 6)) := by
    rcases hv with rfl | rfl | rfl <;> simp
  exact (sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses hdisj hΛ ω hu hv_not).1

/-- **Example 13 Network `B` Coupling (`\label{fig:tro_net_a-b}`, `main.tex` line 1678)**: in
`exampleEcoNetB`, species `2` (`3` in `1..6`) belongs to both maximal classes `{0, 1, 2, 5}` and
`{2, 3, 4, 5}`, so generically `sigmaOf Λ 1 2 v ≠ 0` for **every** species `v : Fin 6` (in contrast
to Network `A`, where `sigmaOf Λ 1 2 v = 0` for all `v ∈ {3, 4, 5}`). -/
theorem exists_sigmaOf_exampleEcoNetB_ne_zero :
    ∃ Λ ∈ interactionSpace exampleEcoNetB,
      ∀ v : Fin 6, sigmaOf Λ 1 2 v ≠ 0 := by
  obtain ⟨x, _, hgen⟩ := exists_mem_genericInteractionSet hasSelfLoops_exampleEcoNetB
  refine ⟨matrixOfEdgeVec exampleEcoNetB x, (mem_genericInteractionSet_iff.mp hgen).1, fun v ↦ ?_⟩
  refine sigmaOf_ne_zero_of_sameMaximalClass hgen one_ne_zero ?_
  rw [sameMaximalClass_iff, maximalClasses_exampleEcoNetB]
  fin_cases v
  · exact ⟨{0, 1, 2, 5}, by simp, by simp, by simp⟩
  · exact ⟨{0, 1, 2, 5}, by simp, by simp, by simp⟩
  · exact ⟨{0, 1, 2, 5}, by simp, by simp, by simp⟩
  · exact ⟨{2, 3, 4, 5}, by simp, by simp, by simp⟩
  · exact ⟨{2, 3, 4, 5}, by simp, by simp, by simp⟩
  · exact ⟨{0, 1, 2, 5}, by simp, by simp, by simp⟩

/-- **`README.md#formalization-notes` Item 1 Counterexample**: on `exampleResilienceFinFive`
(`HasSelfLoops`,
`NoMultiEdges`), `{0, 1}` and `{3, 4}` are two disjoint maximal classes, yet because a third
maximal class `{1, 2, 3}` overlaps both, there exists `Λ` in
`interactionSpace exampleResilienceFinFive` such that `sigmaOf Λ 1 1 3 ≠ 0` (nodes `1 ∈ {0, 1}`
and `3 ∈ {3, 4}` have nonzero stationary covariance). -/
theorem exists_fin_five_disjoint_maximalClasses_sigmaOf_ne_zero :
    HasSelfLoops exampleResilienceFinFive ∧
      NoMultiEdges exampleResilienceFinFive ∧
      ({0, 1} : Set (Fin 5)) ∈ maximalClasses exampleResilienceFinFive ∧
      ({3, 4} : Set (Fin 5)) ∈ maximalClasses exampleResilienceFinFive ∧
      Disjoint ({0, 1} : Set (Fin 5)) {3, 4} ∧
      ∃ Λ ∈ interactionSpace exampleResilienceFinFive,
        ∃ u ∈ ({0, 1} : Set (Fin 5)), ∃ v ∈ ({3, 4} : Set (Fin 5)),
          sigmaOf Λ 1 u v ≠ 0 := by
  have hloop : HasSelfLoops exampleResilienceFinFive :=
    fun v ↦ (exampleResilienceFinFive_adj v v).mpr (.inl rfl)
  have hnme : NoMultiEdges exampleResilienceFinFive := by
    intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all
  have hsrc0 : IsSourceNode exampleResilienceFinFive 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc2 : IsSourceNode exampleResilienceFinFive 2 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc4 : IsSourceNode exampleResilienceFinFive 4 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hM0 : reachableSet exampleResilienceFinFive 0 = {0, 1} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => simp
      | @tail a b _ hab ih => rcases ih with rfl | rfl <;> fin_cases b <;> simp at hab ⊢
    · rcases h with rfl | rfl; exacts [.refl, .single (by simp)]
  have hM4 : reachableSet exampleResilienceFinFive 4 = {3, 4} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => simp
      | @tail a b _ hab ih => rcases ih with rfl | rfl <;> fin_cases b <;> simp at hab ⊢
    · rcases h with rfl | rfl; exacts [.single (by simp), .refl]
  have hdisj : Disjoint ({0, 1} : Set (Fin 5)) {3, 4} := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rcases hx1 with rfl | rfl <;> simp at hx2
  obtain ⟨x, _, hgen⟩ := exists_mem_genericInteractionSet hloop
  have hmc13 : SameMaximalClass exampleResilienceFinFive 1 3 :=
    ⟨reachableSet exampleResilienceFinFive 2, ⟨2, hsrc2, rfl⟩,
      .single (by simp), .single (by simp)⟩
  refine ⟨hloop, hnme, ⟨0, hsrc0, hM0.symm⟩, ⟨4, hsrc4, hM4.symm⟩, hdisj,
    matrixOfEdgeVec exampleResilienceFinFive x, (mem_genericInteractionSet_iff.mp hgen).1,
    1, by simp, 3, by simp, sigmaOf_ne_zero_of_sameMaximalClass hgen one_ne_zero hmc13⟩

/-- **`README.md#formalization-notes` Item 2 Witness (`main.tex` lines 676, 1511, 1514, 1528,
2108)**: on any nonempty
finite vertex type `V`, the scalar matrix `(2 : ℝ) • 1` has spectral radius at least `1` and
therefore does **not** belong to `interactionSpace G` (`ρ(Λ) < 1`). -/
theorem two_smul_one_notMem_interactionSpace {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) : (2 : ℝ) • (1 : Matrix V V ℝ) ∉ interactionSpace G := by
  rintro ⟨hρ, _⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum := hasSum_pow_of_realSpectralRadius_lt_one hρ
  let ev : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    (LinearMap.proj v₀ : (V → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.proj v₀ : Matrix V V ℝ →ₗ[ℝ] (V → ℝ))
  have hcont : Continuous ev := (continuous_apply v₀).comp (continuous_apply v₀)
  have hdiag : (fun k : ℕ ↦ ev (((2 : ℝ) • (1 : Matrix V V ℝ)) ^ k)) =
      fun k : ℕ ↦ (2 : ℝ) ^ k := by
    ext k; rw [smul_pow, one_pow, map_smul]
    change (2 : ℝ) ^ k • (1 : Matrix V V ℝ) v₀ v₀ = (2 : ℝ) ^ k
    simp
  have hsum_real : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ k)
      (ev (((1 : Matrix V V ℝ) - (2 : ℝ) • 1)⁻¹)) := by
    simpa [Function.comp_def, hdiag] using hsum.map ev hcont
  have htend := hsum_real.summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  exact (hN N le_rfl).not_ge (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Repair companion to `two_smul_one_notMem_interactionSpace`: under `HasSelfLoops G`, the scaled
identity `(1 / 2 : ℝ) • 1` belongs to `interactionSpace G` (`ρ((1/2) I) < 1` and `SupportedOn G`).
-/
theorem half_smul_one_mem_interactionSpace {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hloop : HasSelfLoops G) : (1 / 2 : ℝ) • (1 : Matrix V V ℝ) ∈ interactionSpace G := by
  refine ⟨realSpectralRadius_lt_one_of_row_sum_lt_one fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsum : ∑ j : V, |((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) i j| = (1 / 2 : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne' hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum]; norm_num
  · have hne : i ≠ j := fun h ↦ hij (h ▸ hloop i)
    simp [hne]

end ExampleThirteenAndErrata

end Papers.arxiv_2504_03466
