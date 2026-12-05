module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.VismaraAlgorithm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Minimum Cycle Basis, Change of Basis, and `pi`/`sli` Class Algorithms

This module formalizes Sections 4.2, 4.3, and 4.4 of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`):

* **Section 4.2 (`sub:MCB_comp`, Algorithm `alg:MCB`)**: the `GF(2)` fundamental-cycle-basis inner
  product `fcbInner`, Kavitha's dynamic witness-vector MCB construction (`mcbWitnessStep`,
  `mcbAlgWitness`, `mcbAlgBasis`), witness orthogonality (`eq:Wit_Orth`), global constrained
  minimum-length optimality (`eq:len_const_opt`), the inductive correctness proof (`L2541`), and
  instantiation on `r0Rep` (`mcbFromR0`, `mcbWitnessFromR0`, `isMCB_mcbFromR0`).
* **Section 4.3 (`sub:MCB_COB`, Algorithm `alg:COB`)**: backward-recursive modified witness vectors
  `modifiedWitness` (`eq:mod_wit`), biorthogonality `fcbInner_modifiedWitness`, the change-of-basis
  matrix `cobMatrix` (`W`), coordinate recovery `(fcbVector ι D).vecMul (cobMatrix ι B S)`
  (`eq:2692`, `eq:C_exp_MCB_0`), and the MCB-representation matrix `r1Matrix = r0Matrix * cobMatrix`
  (`eq:R1_comp`).
* **Section 4.4 (`sub:DICE_TICE_Comp`)**: column length-sorting `exists_perm_monotone_cycleLength`,
  MCB-expansion matrices `mcbExpansionMatrix` and block lower-triangularity (`L2732`), the
  equal-length relevance row filter `R₂` (`L2734`), diagonal-block computation of `pi` classes
  (`diagBlockEntry`, `L2739–2742`), right-to-left reverse-lexicographic ordering (`revLexLe`,
  `r3RowLe`) and `sli`-class contiguity in `R₃` (`L2748–2756`), `sli`-representative independence
  of diagonal blocks (`L2766`), and full column rank plus left-nullity polyhedron count
  `q - G.cyclomaticNumber` of the merged matrix `R` (`rFinalMatrix`, `L2768`).
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset Matrix

section FcbInnerProduct

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma zmod2_add_self_mcb {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h; exact h.symm

/-- Binary `GF(2)` inner product `\langle A, B \rangle_{\mathcal{F}} := \bigoplus_i a_i b_i` on
fundamental-cycle-basis coordinate vectors (`L2419–2421`). -/
@[expose] def fcbInner {ν : ℕ} (A B : Fin ν → ZMod 2) : ZMod 2 := ∑ i : Fin ν, A i * B i

@[simp] lemma fcbInner_zero_left {ν : ℕ} (B : Fin ν → ZMod 2) : fcbInner 0 B = 0 := by
  simp [fcbInner]
@[simp] lemma fcbInner_zero_right {ν : ℕ} (A : Fin ν → ZMod 2) : fcbInner A 0 = 0 := by
  simp [fcbInner]
lemma fcbInner_comm {ν : ℕ} (A B : Fin ν → ZMod 2) : fcbInner A B = fcbInner B A :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
lemma fcbInner_add_left {ν : ℕ} (A₁ A₂ B : Fin ν → ZMod 2) :
    fcbInner (A₁ + A₂) B = fcbInner A₁ B + fcbInner A₂ B := by
  simp only [fcbInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma fcbInner_add_right {ν : ℕ} (A B₁ B₂ : Fin ν → ZMod 2) :
    fcbInner A (B₁ + B₂) = fcbInner A B₁ + fcbInner A B₂ := by
  simp only [fcbInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma fcbInner_smul_left {ν : ℕ} (c : ZMod 2) (A B : Fin ν → ZMod 2) :
    fcbInner (c • A) B = c * fcbInner A B := by
  simp only [fcbInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
lemma fcbInner_smul_right {ν : ℕ} (c : ZMod 2) (A B : Fin ν → ZMod 2) :
    fcbInner A (c • B) = c * fcbInner A B := by
  rw [fcbInner_comm, fcbInner_smul_left, fcbInner_comm]
lemma fcbInner_sum_left {α : Type*} {ν : ℕ} (s : Finset α) (f : α → Fin ν → ZMod 2)
    (B : Fin ν → ZMod 2) : fcbInner (∑ x ∈ s, f x) B = ∑ x ∈ s, fcbInner (f x) B := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, fcbInner_add_left, ih, Finset.sum_insert hx]
lemma fcbInner_sum_right {α : Type*} {ν : ℕ} (A : Fin ν → ZMod 2) (s : Finset α)
    (f : α → Fin ν → ZMod 2) : fcbInner A (∑ x ∈ s, f x) = ∑ x ∈ s, fcbInner A (f x) := by
  rw [fcbInner_comm, fcbInner_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ fcbInner_comm _ _
@[simp] lemma fcbInner_single_right {ν : ℕ} (A : Fin ν → ZMod 2) (k : Fin ν) :
    fcbInner A (Pi.single k 1) = A k := by
  dsimp only [fcbInner]
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
@[simp] lemma fcbInner_single_left {ν : ℕ} (k : Fin ν) (B : Fin ν → ZMod 2) :
    fcbInner (Pi.single k 1) B = B k := by rw [fcbInner_comm, fcbInner_single_right]

/-- Nondegeneracy of `fcbInner` on `Fin ν → ZMod 2`. -/
theorem fcbInner_eq_zero_forall_iff {ν : ℕ} (A : Fin ν → ZMod 2) :
    (∀ B : Fin ν → ZMod 2, fcbInner A B = 0) ↔ A = 0 :=
  ⟨fun h ↦ funext fun k ↦ by simpa using h (Pi.single k 1), fun h ↦ by subst h; simp⟩

end FcbInnerProduct

section KavithaMCBAlgorithm

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {T : Finset (Sym2 V)}

/-- Matrix-vector product interpretation of inner products with `R₀` (`alg:MCB` line 4, `L2534`):
the `i`-th entry of `r0Matrix ι *ᵥ S` equals `fcbInner (fcbVector ι (r0Rep ι i)) S`. -/
lemma r0Matrix_mulVec_apply (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (S : Fin G.cyclomaticNumber → ZMod 2) (i : Fin (validNonemptyVpFamilies G ι).card) :
    (r0Matrix ι *ᵥ S) i = fcbInner (fcbVector ι (r0Rep ι i)) S := rfl

/-- Candidate row indices in `Fin m` having `GF(2)` inner product `1` with witness vector `S`
(`alg:MCB` line 4). -/
noncomputable def mcbCandIndices {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) (S : Fin G.cyclomaticNumber → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ fcbInner (fcbVector ι (C i)) S = 1

@[simp] lemma mem_mcbCandIndices_iff {m : ℕ} {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {C : Fin m → G.cycleSpace} {S : Fin G.cyclomaticNumber → ZMod 2} {i : Fin m} :
    i ∈ mcbCandIndices ι C S ↔ fcbInner (fcbVector ι (C i)) S = 1 :=
  Finset.mem_filter_univ i

/-- Step-by-step witness vector state `S^{(t)}_k` after `t` outer-loop iterations of Algorithm
`alg:MCB` (`L2516–2528`), initialized to `Pi.single k 1` at `t = 0`. -/
noncomputable def mcbWitnessStep {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) :
    ℕ → Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2
  | 0, k => Pi.single k 1
  | t + 1, k =>
    let S := mcbWitnessStep ι C t
    if ht : t < G.cyclomaticNumber then
      let j : Fin G.cyclomaticNumber := ⟨t, ht⟩
      let cand := mcbCandIndices ι C (S j)
      if hne : cand.Nonempty then
        let Bj := C (cand.min' hne)
        if j < k ∧ fcbInner (fcbVector ι Bj) (S k) = 1 then S k + S j else S k
      else S k
    else S k

private lemma mcbWitnessStep_stabilizes {m : ℕ}
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (C : Fin m → G.cycleSpace)
    {t : ℕ} {k : Fin G.cyclomaticNumber} (hk : k.1 ≤ t) :
    mcbWitnessStep ι C t k = mcbWitnessStep ι C k.1 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [mcbWitnessStep]
    split_ifs with ht hne hcond
    · exfalso; have := hcond.1; change k.1 + d < k.1 at this; omega
    · exact ih (Nat.le_add_right _ _)
    · exact ih (Nat.le_add_right _ _)
    · exact ih (Nat.le_add_right _ _)

/-- Upper-unitriangular support invariant of `mcbWitnessStep`: before step `k`, the `k`-th witness
vector has `1` at coordinate `k` and `0` at all coordinates `l > k`. -/
theorem mcbWitnessStep_unitriangular {m : ℕ}
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (C : Fin m → G.cycleSpace)
    (t : ℕ) (k : Fin G.cyclomaticNumber) (htk : t ≤ k.1) :
    mcbWitnessStep ι C t k k = 1 ∧
      ∀ l : Fin G.cyclomaticNumber, k < l → mcbWitnessStep ι C t k l = 0 := by
  induction t generalizing k with
  | zero => exact ⟨Pi.single_eq_same k 1, fun l hkl ↦ Pi.single_eq_of_ne hkl.ne' 1⟩
  | succ t ih =>
    have ht : t < G.cyclomaticNumber := lt_of_lt_of_le (Nat.lt_succ_self t) (htk.trans k.2.le)
    let j : Fin G.cyclomaticNumber := ⟨t, ht⟩
    have hjk : j < k := htk
    obtain ⟨hk_diag, hk_gt⟩ := ih k (Nat.le_of_succ_le htk)
    obtain ⟨_, hj_gt⟩ := ih j le_rfl
    simp only [mcbWitnessStep, ht, ↓reduceDIte]
    split_ifs with hne hcond
    · refine ⟨?_, fun l hkl ↦ ?_⟩
      · rw [Pi.add_apply, hk_diag, hj_gt k hjk, add_zero]
      · rw [Pi.add_apply, hk_gt l hkl, hj_gt l (hjk.trans hkl), add_zero]
    · exact ⟨hk_diag, hk_gt⟩
    · exact ⟨hk_diag, hk_gt⟩

/-- Output witness vector `S_j` of Algorithm `alg:MCB` (`L2515`), equal to `mcbWitnessStep` after
all `ν` iterations (and already fixed at step `j.1`). -/
noncomputable def mcbAlgWitness {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    Fin G.cyclomaticNumber → ZMod 2 :=
  mcbWitnessStep ι C G.cyclomaticNumber j

lemma mcbAlgWitness_eq_step {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    mcbAlgWitness ι C j = mcbWitnessStep ι C j.1 j :=
  mcbWitnessStep_stabilizes ι C j.2.le

lemma mcbAlgWitness_apply_self {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    mcbAlgWitness ι C j j = 1 := by
  rw [mcbAlgWitness_eq_step]; exact (mcbWitnessStep_unitriangular ι C j.1 j le_rfl).1

lemma mcbAlgWitness_apply_gt {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) {j l : Fin G.cyclomaticNumber} (hjl : j < l) :
    mcbAlgWitness ι C j l = 0 := by
  rw [mcbAlgWitness_eq_step]; exact (mcbWitnessStep_unitriangular ι C j.1 j le_rfl).2 l hjl

lemma mcbAlgWitness_ne_zero {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    mcbAlgWitness ι C j ≠ 0 := fun h0 ↦ by
  have h1 := mcbAlgWitness_apply_self ι C j; rw [h0, Pi.zero_apply] at h1; exact zero_ne_one h1

/-- Output cycle `B_j` selected at iteration `j` of Algorithm `alg:MCB` (`L2520`): the first cycle
in `C` whose `GF(2)` inner product with `S_j` equals `1`. -/
noncomputable def mcbAlgBasis {m : ℕ} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : Fin m → G.cycleSpace) (j : Fin G.cyclomaticNumber) : G.cycleSpace :=
  let cand := mcbCandIndices ι C (mcbAlgWitness ι C j)
  if hne : cand.Nonempty then C (cand.min' hne) else 0

/-- If `Set.range C` contains a cycle basis of `G`, then for every nonzero vector `S` there is at
least one candidate `C i` with `fcbInner (fcbVector ι (C i)) S = 1`. -/
lemma mcbCandIndices_nonempty_of_ne_zero {m : ℕ}
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hbasis : ∃ M : Finset G.cycleSpace, IsCycleBasis G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C)
    {S : Fin G.cyclomaticNumber → ZMod 2} (hS : S ≠ 0) :
    (mcbCandIndices ι C S).Nonempty := by
  obtain ⟨M, hM, hMC⟩ := hbasis; by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hM_zero : ∀ E ∈ M, fcbInner (fcbVector ι E) S = 0 := fun E hEM ↦ by
    obtain ⟨i, rfl⟩ := hMC hEM
    rcases zmod2_zero_or_one (fcbInner (fcbVector ι (C i)) S) with h0 | h1
    · exact h0
    · have hi : i ∈ mcbCandIndices ι C S := mem_mcbCandIndices_iff.mpr h1
      rw [hemp] at hi; exact absurd hi (Finset.notMem_empty i)
  have hall_zero : ∀ v : Fin G.cyclomaticNumber → ZMod 2, fcbInner v S = 0 := fun v ↦ by
    let D := (fcbVector_linearEquiv hT ι).symm v
    have hv : fcbVector ι D = v := (fcbVector_linearEquiv_apply hT ι D).symm.trans
      ((fcbVector_linearEquiv hT ι).apply_symm_apply v)
    rw [← hv, ← sum_expand hM D, fcbVector_sum, fcbInner_sum_left]
    exact Finset.sum_eq_zero fun E hE ↦ hM_zero E (expand_subset hM D hE)
  exact hS ((fcbInner_eq_zero_forall_iff S).mp fun v ↦ by rw [fcbInner_comm, hall_zero v])

lemma mcbCandIndices_mcbAlgWitness_nonempty {m : ℕ}
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C)
    (j : Fin G.cyclomaticNumber) :
    (mcbCandIndices ι C (mcbAlgWitness ι C j)).Nonempty := by
  obtain ⟨M, hM, hMC⟩ := hmcb
  exact mcbCandIndices_nonempty_of_ne_zero hT ι ⟨M, hM.1, hMC⟩ (mcbAlgWitness_ne_zero ι C j)

/-- Self-pairing condition `\langle B_j, S_j \rangle_{\mathcal{F}} = 1` (`eq:len_const_opt`). -/
theorem fcbInner_mcbAlgBasis_self {m : ℕ}
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C)
    (j : Fin G.cyclomaticNumber) :
    fcbInner (fcbVector ι (mcbAlgBasis ι C j)) (mcbAlgWitness ι C j) = 1 := by
  have hne := mcbCandIndices_mcbAlgWitness_nonempty hT ι hmcb j
  dsimp only [mcbAlgBasis]; simp only [hne, ↓reduceDIte]
  exact mem_mcbCandIndices_iff.mp (Finset.min'_mem _ hne)

/-- Dynamic witness orthogonality (`eq:Wit_Orth`, `L2434`, `L2476`): for `i < k`, the witness
vector `S_k` is orthogonal to `B_i`. -/
theorem fcbInner_mcbAlgBasis_lt {m : ℕ}
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C)
    {i k : Fin G.cyclomaticNumber} (hik : i < k) :
    fcbInner (fcbVector ι (mcbAlgBasis ι C i)) (mcbAlgWitness ι C k) = 0 := by
  have hstep : ∀ t : ℕ, i.1 < t → ∀ r : Fin G.cyclomaticNumber, t ≤ r.1 →
      fcbInner (fcbVector ι (mcbAlgBasis ι C i)) (mcbWitnessStep ι C t r) = 0 := by
    intro t hit
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hit)
    clear hit
    induction d with
    | zero =>
      intro r hr
      simp only [mcbWitnessStep, i.2, ↓reduceDIte]
      have hSi : mcbWitnessStep ι C i.1 i = mcbAlgWitness ι C i :=
        (mcbAlgWitness_eq_step ι C i).symm
      have hne : (mcbCandIndices ι C (mcbWitnessStep ι C i.1 i)).Nonempty := by
        rw [hSi]; exact mcbCandIndices_mcbAlgWitness_nonempty hT ι hmcb i
      simp only [hne, ↓reduceDIte]
      have hBi : C ((mcbCandIndices ι C (mcbWitnessStep ι C i.1 i)).min' hne) =
          mcbAlgBasis ι C i := by
        dsimp only [mcbAlgBasis]; simp only [← hSi, hne, ↓reduceDIte]
      have hir : (⟨i.1, i.2⟩ : Fin G.cyclomaticNumber) < r := hr
      simp only [hBi, hir, true_and]
      by_cases h1 : fcbInner (fcbVector ι (mcbAlgBasis ι C i)) (mcbWitnessStep ι C i.1 r) = 1
      · simp only [h1, ↓reduceIte, fcbInner_add_right, hSi, fcbInner_mcbAlgBasis_self hT ι hmcb i]
        exact zmod2_add_self_mcb 1
      · simp only [h1, ↓reduceIte]; exact (zmod2_zero_or_one _).resolve_right h1
    | succ d ih =>
      intro r hr; let t' := i.1.succ + d
      have ht' : t' < G.cyclomaticNumber := lt_of_lt_of_le (Nat.lt_succ_self t') (hr.trans r.2.le)
      have h_prev_r := ih r (Nat.le_of_succ_le hr)
      have h_prev_j := ih ⟨t', ht'⟩ le_rfl
      change fcbInner (fcbVector ι (mcbAlgBasis ι C i)) (mcbWitnessStep ι C (t' + 1) r) = 0
      simp only [mcbWitnessStep, ht', ↓reduceDIte]
      split_ifs
      · rw [fcbInner_add_right, h_prev_r, h_prev_j, add_zero]
      · exact h_prev_r
      · exact h_prev_r
  rw [mcbAlgWitness_eq_step]; exact hstep k.1 hik k le_rfl

/-- Global constrained length optimality (`eq:len_const_opt`, `L2440`): when `C` is sorted by
nondecreasing `cycleLength` and contains an MCB, `B_j` has minimum `cycleLength` over *all*
cycles `D ∈ G.cycleSpace` satisfying `\langle D, S_j \rangle_{\mathcal{F}} = 1`. -/
theorem cycleLength_mcbAlgBasis_le_of_fcbInner_eq_one {m : ℕ}
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmono : Monotone (fun i ↦ cycleLength (C i)))
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C)
    (j : Fin G.cyclomaticNumber) {D : G.cycleSpace}
    (hD : fcbInner (fcbVector ι D) (mcbAlgWitness ι C j) = 1) :
    cycleLength (mcbAlgBasis ι C j) ≤ cycleLength D := by
  obtain ⟨M₀, hM₀, hM₀C⟩ := hmcb
  have hsum : ∑ E ∈ expand M₀ D, fcbInner (fcbVector ι E) (mcbAlgWitness ι C j) = 1 := by
    rw [← fcbInner_sum_left, ← fcbVector_sum, sum_expand hM₀.1 D, hD]
  have hexE : ∃ E ∈ expand M₀ D, fcbInner (fcbVector ι E) (mcbAlgWitness ι C j) = 1 := by
    by_contra hnone; push Not at hnone
    have hz : ∑ E ∈ expand M₀ D, fcbInner (fcbVector ι E) (mcbAlgWitness ι C j) = 0 :=
      Finset.sum_eq_zero fun E hE ↦ (zmod2_zero_or_one _).resolve_right (hnone E hE)
    rw [hz] at hsum; exact zero_ne_one hsum
  obtain ⟨E, hE_exp, hE_in⟩ := hexE
  obtain ⟨i₀, hi₀⟩ := hM₀C (expand_subset hM₀.1 D hE_exp)
  have hi₀_mem : i₀ ∈ mcbCandIndices ι C (mcbAlgWitness ι C j) :=
    mem_mcbCandIndices_iff.mpr (hi₀ ▸ hE_in)
  have hne := mcbCandIndices_mcbAlgWitness_nonempty hT ι ⟨M₀, hM₀, hM₀C⟩ j
  have hBj_eq : mcbAlgBasis ι C j = C ((mcbCandIndices ι C (mcbAlgWitness ι C j)).min' hne) := by
    dsimp only [mcbAlgBasis]; simp only [hne, ↓reduceDIte]
  rw [hBj_eq]
  calc cycleLength (C ((mcbCandIndices ι C (mcbAlgWitness ι C j)).min' hne))
      ≤ cycleLength (C i₀) := hmono (Finset.min'_le _ i₀ hi₀_mem)
    _ = cycleLength E := by rw [hi₀]
    _ ≤ cycleLength D := (relevant_mcb_test hM₀ D).1 E hE_exp

/-- Injectivity of `mcbAlgBasis`: distinct iterations select distinct cycles. -/
theorem mcbAlgBasis_injective {m : ℕ} (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C) :
    Function.Injective (mcbAlgBasis ι C) := by
  intro i₁ i₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have h0 := fcbInner_mcbAlgBasis_lt hT ι hmcb hlt
    rw [heq, fcbInner_mcbAlgBasis_self hT ι hmcb i₂] at h0; exact absurd h0 one_ne_zero
  · rfl
  · have h0 := fcbInner_mcbAlgBasis_lt hT ι hmcb hgt
    rw [← heq, fcbInner_mcbAlgBasis_self hT ι hmcb i₁] at h0; exact absurd h0 one_ne_zero

/-- Inductive prefix invariant of Lemma `L2541` (`L2545–2551`): for every `r ≤ ν`, the prefix
`{B_0, ..., B_{r-1}}` is contained in a minimum cycle basis of `G`. -/
theorem exists_isMCB_containing_mcbAlgBasis_prefix {m : ℕ}
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmono : Monotone (fun i ↦ cycleLength (C i)))
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C)
    (r : ℕ) (hr : r ≤ G.cyclomaticNumber) :
    ∃ Mr : Finset G.cycleSpace, IsMCB G Mr ∧
      ∀ i : Fin G.cyclomaticNumber, i.1 < r → mcbAlgBasis ι C i ∈ Mr := by
  induction r with
  | zero =>
    obtain ⟨M₀, hM₀⟩ := exists_isMCB G
    exact ⟨M₀, hM₀, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨Mr, hMr, hpref⟩ := ih (Nat.le_of_succ_le hr)
    let j : Fin G.cyclomaticNumber := ⟨r, hr⟩
    have hsum : ∑ E ∈ expand Mr (mcbAlgBasis ι C j),
        fcbInner (fcbVector ι E) (mcbAlgWitness ι C j) = 1 := by
      rw [← fcbInner_sum_left, ← fcbVector_sum, sum_expand hMr.1 _,
        fcbInner_mcbAlgBasis_self hT ι hmcb j]
    have hexE : ∃ E ∈ expand Mr (mcbAlgBasis ι C j),
        fcbInner (fcbVector ι E) (mcbAlgWitness ι C j) = 1 := by
      by_contra hnone; push Not at hnone
      have hz : ∑ E ∈ expand Mr (mcbAlgBasis ι C j),
          fcbInner (fcbVector ι E) (mcbAlgWitness ι C j) = 0 :=
        Finset.sum_eq_zero fun E hE ↦ (zmod2_zero_or_one _).resolve_right (hnone E hE)
      rw [hz] at hsum; exact zero_ne_one hsum
    obtain ⟨E, hE_exp, hE_in⟩ := hexE
    have hlen_le := (relevant_mcb_test hMr (mcbAlgBasis ι C j)).1 E hE_exp
    have hlen_ge := cycleLength_mcbAlgBasis_le_of_fcbInner_eq_one hT ι hmono hmcb j hE_in
    have hMnext : IsMCB G (insert (mcbAlgBasis ι C j) (Mr.erase E)) :=
      (relevant_mcb_test hMr (mcbAlgBasis ι C j)).2.2 E hE_exp (le_antisymm hlen_le hlen_ge)
    refine ⟨insert (mcbAlgBasis ι C j) (Mr.erase E), hMnext, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hij : i < j := hlt
      have hneE : mcbAlgBasis ι C i ≠ E := fun hEq ↦ by
        have h0 := fcbInner_mcbAlgBasis_lt hT ι hmcb hij
        rw [hEq, hE_in] at h0; exact zero_ne_one h0.symm
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneE, hpref i hlt⟩)
    · subst heq; exact Finset.mem_insert_self _ _

/-- **Main Correctness Lemma (`L2541`)**: the cycles `B_0, ..., B_{ν-1}` computed by Algorithm
`alg:MCB` form a minimum cycle basis of `G`. -/
theorem isMCB_mcbAlgBasis {m : ℕ} (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) {C : Fin m → G.cycleSpace}
    (hmono : Monotone (fun i ↦ cycleLength (C i)))
    (hmcb : ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range C) :
    IsMCB G (Finset.univ.image (mcbAlgBasis ι C)) := by
  obtain ⟨Mν, hMν, hpref⟩ :=
    exists_isMCB_containing_mcbAlgBasis_prefix hT ι hmono hmcb G.cyclomaticNumber le_rfl
  have hsub : Finset.univ.image (mcbAlgBasis ι C) ⊆ Mν := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpref i i.2
  have hcard_img : (Finset.univ.image (mcbAlgBasis ι C)).card = G.cyclomaticNumber := by
    rw [Finset.card_image_of_injective _ (mcbAlgBasis_injective hT ι hmcb), Finset.card_fin]
  have hEq : Finset.univ.image (mcbAlgBasis ι C) = Mν :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hMν.1.card_eq_cyclomaticNumber, hcard_img])
  rwa [hEq]

/-- MCB cycles `B_1, ..., B_ν` computed directly from `r0Rep ι` (`alg:MCB`). -/
noncomputable def mcbFromR0 (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Fin G.cyclomaticNumber → G.cycleSpace := mcbAlgBasis ι (r0Rep ι)

/-- Witness vectors `S_1, ..., S_ν` computed directly from `r0Rep ι` (`alg:MCB`). -/
noncomputable def mcbWitnessFromR0 (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2 := mcbAlgWitness ι (r0Rep ι)

/-- **End-to-end correctness of `alg:MCB` on `R₀` (`L2541`)**: `mcbFromR0 ι` is injective and its
image is a minimum cycle basis of `G`, with witness vectors `mcbWitnessFromR0 ι` satisfying
`\langle B_i, S_k \rangle = 0` (`i < k`) and `\langle B_j, S_j \rangle = 1`. -/
theorem isMCB_mcbFromR0 (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Function.Injective (mcbFromR0 ι) ∧
      IsMCB G (Finset.univ.image (mcbFromR0 ι)) ∧
      (∀ j : Fin G.cyclomaticNumber,
        fcbInner (fcbVector ι (mcbFromR0 ι j)) (mcbWitnessFromR0 ι j) = 1) ∧
      (∀ i k : Fin G.cyclomaticNumber, i < k →
        fcbInner (fcbVector ι (mcbFromR0 ι i)) (mcbWitnessFromR0 ι k) = 0) := by
  have hmcb := exists_isMCB_subset_range_r0Rep hT ι
  exact ⟨mcbAlgBasis_injective hT ι hmcb,
    isMCB_mcbAlgBasis hT ι (r0Rep_mono_cycleLength ι) hmcb,
    fcbInner_mcbAlgBasis_self hT ι hmcb,
    fun _ _ hik ↦ fcbInner_mcbAlgBasis_lt hT ι hmcb hik⟩

end KavithaMCBAlgorithm

section ChangeOfBasis

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {T : Finset (Sym2 V)}

/-- Any `ν`-tuple `B : Fin G.cyclomaticNumber → G.cycleSpace` whose image is a cycle basis of `G`
is automatically injective. -/
lemma injective_of_isCycleBasis_image {B : Fin G.cyclomaticNumber → G.cycleSpace}
    (hB : IsCycleBasis G (Finset.univ.image B)) : Function.Injective B := by
  have hcard : (Finset.univ.image B).card = (Finset.univ : Finset (Fin G.cyclomaticNumber)).card :=
    by rw [hB.card_eq_cyclomaticNumber, Finset.card_fin]
  have hinjOn := Finset.injOn_of_card_image_eq hcard
  exact fun i₁ i₂ h ↦ hinjOn (Finset.mem_univ i₁) (Finset.mem_univ i₂) h

/-- Modified witness vectors `\tilde{S}_j` defined by backward recursion from `ν - 1` down to `0`
(`alg:COB` lines 1–8, `eq:mod_wit`). -/
noncomputable def modifiedWitness (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2)
    (j : Fin G.cyclomaticNumber) : Fin G.cyclomaticNumber → ZMod 2 :=
  S j + ∑ k : {k : Fin G.cyclomaticNumber // j < k},
    fcbInner (fcbVector ι (B k.1)) (S j) • modifiedWitness ι B S k.1
termination_by G.cyclomaticNumber - j.1
decreasing_by
  have := k.2; have := k.1.2
  change G.cyclomaticNumber - k.1.1 < G.cyclomaticNumber - j.1; omega

/-- Explicit backward-recurrence identity `eq:mod_wit` (`L2680`) for `modifiedWitness`. -/
theorem modifiedWitness_eq_mod_wit (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2)
    (j : Fin G.cyclomaticNumber) :
    modifiedWitness ι B S j =
      S j + ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        fcbInner (fcbVector ι (B k)) (S j) • modifiedWitness ι B S k := by
  conv_lhs => rw [modifiedWitness]
  congr 1
  exact (Finset.sum_subtype (Finset.univ.filter fun k ↦ j < k) (fun _ ↦ by simp)
    (fun k ↦ fcbInner (fcbVector ι (B k)) (S j) • modifiedWitness ι B S k)).symm

/-- Base case `eq:bnu` (`L2653`): for the last index `j` (`∀ k, ¬ j < k`), `\tilde{S}_j = S_j`. -/
lemma modifiedWitness_of_forall_not_lt (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2)
    {j : Fin G.cyclomaticNumber} (hmax : ∀ k : Fin G.cyclomaticNumber, ¬ j < k) :
    modifiedWitness ι B S j = S j := by
  rw [modifiedWitness_eq_mod_wit]
  have hemp : Finset.univ.filter (fun k ↦ j < k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ hmax k
  simp [hemp]

/-- **Biorthogonality of modified witnesses (`L2673–2681`)**: if `\langle B_i, S_j \rangle = 0` for
`i < j` and `\langle B_j, S_j \rangle = 1`, then `\langle B_i, \tilde{S}_j \rangle = \delta_{ij}`.
-/
theorem fcbInner_modifiedWitness (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0)
    (i j : Fin G.cyclomaticNumber) :
    fcbInner (fcbVector ι (B i)) (modifiedWitness ι B S j) = if i = j then 1 else 0 := by
  have haux : ∀ d : ℕ, ∀ j : Fin G.cyclomaticNumber, G.cyclomaticNumber - j.1 = d →
      fcbInner (fcbVector ι (B i)) (modifiedWitness ι B S j) = if i = j then 1 else 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hdj
      rw [modifiedWitness_eq_mod_wit, fcbInner_add_right, fcbInner_sum_right]
      have hterm : ∀ k ∈ Finset.univ.filter (fun k ↦ j < k),
          fcbInner (fcbVector ι (B i))
            (fcbInner (fcbVector ι (B k)) (S j) • modifiedWitness ι B S k) =
            fcbInner (fcbVector ι (B k)) (S j) * (if i = k then 1 else 0) := fun k hk ↦ by
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        rw [fcbInner_smul_right, ih (G.cyclomaticNumber - k.1)
          (by have := k.2; change G.cyclomaticNumber - k.1 < d; omega) k rfl]
      rw [Finset.sum_congr rfl hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij.ne, ↓reduceIte, hlt i j hij, zero_add]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [(hij.trans (Finset.mem_filter.mp hk).2).ne]
      · simp only [↓reduceIte, hdiag i]
        have hz : ∑ k ∈ Finset.univ.filter (fun k ↦ i < k),
            fcbInner (fcbVector ι (B k)) (S i) * (if i = k then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2.ne]
        rw [hz, add_zero]
      · simp only [hji.ne', ↓reduceIte]
        have himem : i ∈ Finset.univ.filter (fun k ↦ j < k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
          (fun hnot ↦ absurd himem hnot)]
        simp only [↓reduceIte, mul_one]; exact zmod2_add_self_mcb _
  exact haux _ j rfl

/-- Change-of-basis matrix `W = [\tilde{S}_1, ..., \tilde{S}_ν]` (`L2688`, `alg:COB` line 9), whose
`j`-th column is `modifiedWitness ι B S j`. -/
@[expose] noncomputable def cobMatrix (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2) :
    Matrix (Fin G.cyclomaticNumber) (Fin G.cyclomaticNumber) (ZMod 2) :=
  fun r j ↦ modifiedWitness ι B S j r

/-- Identity `eq:2692` (`L2692`): left-multiplying `cobMatrix` by `fcbVector ι D` computes the
vector of `GF(2)` inner products with the modified witnesses `\tilde{S}_j`. -/
theorem vecMul_cobMatrix_apply (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2)
    (D : G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    Matrix.vecMul (fcbVector ι D) (cobMatrix ι B S) j =
      fcbInner (fcbVector ι D) (modifiedWitness ι B S j) := rfl

private lemma sum_ite_mem_expand_smul {B : Fin G.cyclomaticNumber → G.cycleSpace}
    (hB : IsCycleBasis G (Finset.univ.image B)) (D : G.cycleSpace) :
    (∑ k : Fin G.cyclomaticNumber,
      (if B k ∈ expand (Finset.univ.image B) D then (1 : ZMod 2) else 0) • B k) = D := by
  classical
  have hinj := injective_of_isCycleBasis_image hB
  have hsub := expand_subset hB D
  have h1 : (∑ k : Fin G.cyclomaticNumber,
      (if B k ∈ expand (Finset.univ.image B) D then (1 : ZMod 2) else 0) • B k) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ B k ∈ expand (Finset.univ.image B) D), B k := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : B k ∈ expand (Finset.univ.image B) D <;> simp [hk]
  have h2 : (Finset.univ.filter (fun k ↦ B k ∈ expand (Finset.univ.image B) D)).image B =
      expand (Finset.univ.image B) D := by
    ext E; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hk, hEk⟩ ↦ hEk ▸ hk, fun hE ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub hE); exact ⟨k, hE, rfl⟩
  have hsum_img : ∑ E ∈ (Finset.univ.filter (fun k ↦ B k ∈ expand (Finset.univ.image B) D)).image B,
      E = ∑ k ∈ Finset.univ.filter (fun k ↦ B k ∈ expand (Finset.univ.image B) D), B k :=
    Finset.sum_image (fun a _ b _ h ↦ hinj h)
  rw [h1, ← hsum_img, h2, sum_expand hB D]

/-- Coordinate recovery theorem (`eq:2680`, `eq:2692`): for any cycle basis `B` and orthogonal
witness family `S`, `Matrix.vecMul (fcbVector ι D) (cobMatrix ι B S) j` is the `0`/`1` indicator of
`B j ∈ expand (Finset.univ.image B) D`. -/
theorem vecMul_cobMatrix_eq_ite_mem_expand (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hB : IsCycleBasis G (Finset.univ.image B))
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0)
    (D : G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    Matrix.vecMul (fcbVector ι D) (cobMatrix ι B S) j =
      if B j ∈ expand (Finset.univ.image B) D then 1 else 0 := by
  classical
  conv_lhs =>
    rw [vecMul_cobMatrix_apply, ← sum_ite_mem_expand_smul hB D, fcbVector_sum, fcbInner_sum_left]
  have hterm : ∀ k : Fin G.cyclomaticNumber,
      fcbInner (fcbVector ι
        ((if B k ∈ expand (Finset.univ.image B) D then (1 : ZMod 2) else 0) • B k))
        (modifiedWitness ι B S j) =
      (if B k ∈ expand (Finset.univ.image B) D then (1 : ZMod 2) else 0) *
        (if k = j then 1 else 0) := fun k ↦ by
    rw [fcbVector_smul, fcbInner_smul_left, fcbInner_modifiedWitness ι hdiag hlt k j]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]; simp

theorem vecMul_cobMatrix_eq_one_iff_mem_expand (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hB : IsCycleBasis G (Finset.univ.image B))
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0)
    (D : G.cycleSpace) (j : Fin G.cyclomaticNumber) :
    Matrix.vecMul (fcbVector ι D) (cobMatrix ι B S) j = 1 ↔
      B j ∈ expand (Finset.univ.image B) D := by
  classical
  rw [vecMul_cobMatrix_eq_ite_mem_expand ι hB hdiag hlt D j]
  by_cases h : B j ∈ expand (Finset.univ.image B) D <;> simp [h]

/-- Cycle expansion identity `eq:C_exp_MCB_0` (`L2623`): every cycle `D` equals
`\bigoplus_{j=1}^\nu (D \cdot W)_j B_j`. -/
theorem sum_vecMul_cobMatrix_smul_eq (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hB : IsCycleBasis G (Finset.univ.image B))
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0)
    (D : G.cycleSpace) :
    (∑ j : Fin G.cyclomaticNumber,
      Matrix.vecMul (fcbVector ι D) (cobMatrix ι B S) j • B j) = D := by
  classical
  simp_rw [vecMul_cobMatrix_eq_ite_mem_expand ι hB hdiag hlt D]
  exact sum_ite_mem_expand_smul hB D

/-- Matrix `R₁ = R₀ W` (`eq:R1_comp`, `alg:COB` line 10, `L2696`) expressing each V'-family
representative `r0Rep ι i` in terms of the MCB `B`. -/
@[expose] noncomputable def r1Matrix (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2) :
    Matrix (Fin (validNonemptyVpFamilies G ι).card) (Fin G.cyclomaticNumber) (ZMod 2) :=
  r0Matrix ι * cobMatrix ι B S

lemma r1Matrix_apply (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2)
    (i : Fin (validNonemptyVpFamilies G ι).card) (j : Fin G.cyclomaticNumber) :
    r1Matrix ι B S i j = fcbInner (fcbVector ι (r0Rep ι i)) (modifiedWitness ι B S j) := rfl

/-- Correctness of `R₁ = R₀ W` (`L2696–2699`): `(R₁)_{i, j} = 1` iff `B j` belongs to the MCB
expansion of `r0Rep ι i`. -/
theorem r1Matrix_apply_eq_one_iff_mem_expand (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hB : IsCycleBasis G (Finset.univ.image B))
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0)
    (i : Fin (validNonemptyVpFamilies G ι).card) (j : Fin G.cyclomaticNumber) :
    r1Matrix ι B S i j = 1 ↔ B j ∈ expand (Finset.univ.image B) (r0Rep ι i) :=
  vecMul_cobMatrix_eq_one_iff_mem_expand ι hB hdiag hlt (r0Rep ι i) j

/-- Concrete `R₁` matrix produced by piping `(mcbFromR0 ι, mcbWitnessFromR0 ι)` from `alg:MCB`
into `alg:COB`. -/
@[expose] noncomputable def r1MatrixFromR0 (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Matrix (Fin (validNonemptyVpFamilies G ι).card) (Fin G.cyclomaticNumber) (ZMod 2) :=
  r1Matrix ι (mcbFromR0 ι) (mcbWitnessFromR0 ι)

theorem r1MatrixFromR0_apply_eq_one_iff (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (i : Fin (validNonemptyVpFamilies G ι).card) (j : Fin G.cyclomaticNumber) :
    r1MatrixFromR0 ι i j = 1 ↔
      mcbFromR0 ι j ∈ expand (Finset.univ.image (mcbFromR0 ι)) (r0Rep ι i) := by
  obtain ⟨_, hM, hdiag, hlt⟩ := isMCB_mcbFromR0 hT ι
  exact r1Matrix_apply_eq_one_iff_mem_expand ι hM.1 hdiag hlt i j

end ChangeOfBasis

section PiAndSliClasses

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {T : Finset (Sym2 V)}

omit [Fintype V] in
/-- Existence of a column-sorting permutation ordering any cycle tuple by nondecreasing
`cycleLength` (`L2730`). -/
theorem exists_perm_monotone_cycleLength {n : ℕ} (B : Fin n → G.cycleSpace) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (fun j ↦ cycleLength (B (σ j))) :=
  ⟨Tuple.sort (fun j ↦ cycleLength (B j)),
    fun _ _ hij ↦ Tuple.monotone_sort (fun j ↦ cycleLength (B j)) hij⟩

/-- Binary MCB-expansion matrix (`R₁`, `R₂`, `R₃`, `R` in Section 4.4) whose `(i, j)`-entry
indicates whether `B j ∈ expand (Finset.univ.image B) (R_row i)`. -/
@[expose] noncomputable def mcbExpansionMatrix {r : ℕ}
    (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_row : Fin r → G.cycleSpace) :
    Matrix (Fin r) (Fin G.cyclomaticNumber) (ZMod 2) := by
  classical exact fun i j ↦ if B j ∈ expand (Finset.univ.image B) (R_row i) then 1 else 0

lemma mcbExpansionMatrix_eq_one_iff {r : ℕ}
    (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_row : Fin r → G.cycleSpace)
    (i : Fin r) (j : Fin G.cyclomaticNumber) :
    mcbExpansionMatrix B R_row i j = 1 ↔ B j ∈ expand (Finset.univ.image B) (R_row i) := by
  classical dsimp only [mcbExpansionMatrix]
  by_cases h : B j ∈ expand (Finset.univ.image B) (R_row i) <;> simp [h]

lemma mcbExpansionMatrix_eq_zero_iff {r : ℕ}
    (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_row : Fin r → G.cycleSpace)
    (i : Fin r) (j : Fin G.cyclomaticNumber) :
    mcbExpansionMatrix B R_row i j = 0 ↔ B j ∉ expand (Finset.univ.image B) (R_row i) := by
  classical dsimp only [mcbExpansionMatrix]
  by_cases h : B j ∈ expand (Finset.univ.image B) (R_row i) <;> simp [h]

/-- `r1Matrix` coincides with `mcbExpansionMatrix B (r0Rep ι)`. -/
theorem r1Matrix_eq_mcbExpansionMatrix (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hB : IsCycleBasis G (Finset.univ.image B))
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0) :
    r1Matrix ι B S = mcbExpansionMatrix B (r0Rep ι) := by
  ext i j
  exact vecMul_cobMatrix_eq_ite_mem_expand ι hB hdiag hlt (r0Rep ι i) j

/-- **Block lower-triangularity (`L2732`)**: any nonzero entry `(i, j)` of `mcbExpansionMatrix`
over an MCB `B` satisfies `cycleLength (B j) ≤ cycleLength (R_row i)`. -/
theorem mcbExpansionMatrix_eq_one_imp_cycleLength_le {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    (R_row : Fin r → G.cycleSpace) {i : Fin r} {j : Fin G.cyclomaticNumber}
    (h1 : mcbExpansionMatrix B R_row i j = 1) :
    cycleLength (B j) ≤ cycleLength (R_row i) :=
  (relevant_mcb_test hM (R_row i)).1 (B j) ((mcbExpansionMatrix_eq_one_iff B R_row i j).mp h1)

theorem mcbExpansionMatrix_eq_zero_of_lt {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    (R_row : Fin r → G.cycleSpace) {i : Fin r} {j : Fin G.cyclomaticNumber}
    (hlt : cycleLength (R_row i) < cycleLength (B j)) :
    mcbExpansionMatrix B R_row i j = 0 := by
  rcases zmod2_zero_or_one (mcbExpansionMatrix B R_row i j) with h0 | h1
  · exact h0
  · exact absurd (mcbExpansionMatrix_eq_one_imp_cycleLength_le hM R_row h1) (not_le_of_gt hlt)

/-- **Relevance row filter (`R₂`, `L2734`)**: a nonzero row cycle `R_row i` is relevant iff its
MCB expansion row contains a `1` in an equal-length column `j`. -/
theorem mem_relevantCycles_iff_mcbExpansionMatrix {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_row : Fin r → G.cycleSpace} {i : Fin r} (hne0 : R_row i ≠ 0) :
    R_row i ∈ RelevantCycles G ↔
      ∃ j : Fin G.cyclomaticNumber,
        mcbExpansionMatrix B R_row i j = 1 ∧ cycleLength (B j) = cycleLength (R_row i) := by
  rw [(relevant_mcb_test hM (R_row i)).2.1 hne0]
  constructor
  · rintro ⟨E, hE_exp, hE_len⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (expand_subset hM.1 (R_row i) hE_exp)
    exact ⟨j, (mcbExpansionMatrix_eq_one_iff B R_row i j).mpr hE_exp, hE_len⟩
  · rintro ⟨j, hj1, hjlen⟩
    exact ⟨B j, (mcbExpansionMatrix_eq_one_iff B R_row i j).mp hj1, hjlen⟩

/-- Relevance filter directly on `R₁` (`L2734`): `r0Rep ι i` (hence its entire V'-family) is
relevant iff row `i` of `r1Matrix` has a `1` in a column `j` with
`cycleLength (B j) = cycleLength (r0Rep ι i)`. -/
theorem r0Rep_mem_relevantCycles_iff_r1Matrix (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {B : Fin G.cyclomaticNumber → G.cycleSpace}
    {S : Fin G.cyclomaticNumber → Fin G.cyclomaticNumber → ZMod 2}
    (hM : IsMCB G (Finset.univ.image B))
    (hdiag : ∀ j : Fin G.cyclomaticNumber, fcbInner (fcbVector ι (B j)) (S j) = 1)
    (hlt : ∀ i j : Fin G.cyclomaticNumber, i < j → fcbInner (fcbVector ι (B i)) (S j) = 0)
    (i : Fin (validNonemptyVpFamilies G ι).card) :
    r0Rep ι i ∈ RelevantCycles G ↔
      ∃ j : Fin G.cyclomaticNumber,
        r1Matrix ι B S i j = 1 ∧ cycleLength (B j) = cycleLength (r0Rep ι i) := by
  rw [r1Matrix_eq_mcbExpansionMatrix ι hM.1 hdiag hlt]
  exact mem_relevantCycles_iff_mcbExpansionMatrix hM (r0Rep_ne_zero ι i)

/-- Every relevant cycle is `sli`-equivalent to a relevant V'-family representative `r0Rep ι i`
(`L2744`). -/
theorem exists_r0Rep_shortLoopInterchangeable (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) :
    ∃ i : Fin (validNonemptyVpFamilies G ι).card,
      r0Rep ι i ∈ RelevantCycles G ∧ ShortLoopInterchangeable G C (r0Rep ι i) := by
  obtain ⟨f, hfV, hCf⟩ := mem_relevantCycles_exists_validNonemptyVpFamily hT ι hC
  let i := (r0FamilyOrder ι).symm ⟨f, hfV⟩
  have hrep_f : r0Rep ι i ∈ vpFamilySet G ι f := by
    have hm := r0Rep_mem ι i
    have hf_eq : (r0FamilyOrder ι i).1 = f :=
      congrArg Subtype.val ((r0FamilyOrder ι).apply_symm_apply ⟨f, hfV⟩)
    rwa [hf_eq] at hm
  have hrep_rel : r0Rep ι i ∈ RelevantCycles G :=
    (vpFamilySet_mem_relevantCycles_iff hCf hrep_f).mp hC
  obtain ⟨Y, _, hYlt, hEq⟩ := vpFamilySet_diff_shorter hCf hrep_f
  exact ⟨i, hrep_rel, (shortLoopInterchangeable_def C (r0Rep ι i)).mpr
    ⟨hC, hrep_rel, vpFamilySet_eq_length hCf hrep_f, Y, hYlt, hEq⟩⟩

/-- Equal-length diagonal-block indicator of `mcbExpansionMatrix` (`L2739–2742`). -/
@[expose] noncomputable def diagBlockEntry {r : ℕ}
    (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_row : Fin r → G.cycleSpace)
    (i : Fin r) (j : Fin G.cyclomaticNumber) : ZMod 2 :=
  if cycleLength (B j) = cycleLength (R_row i) then mcbExpansionMatrix B R_row i j else 0

lemma diagBlockEntry_eq_one_iff {r : ℕ}
    (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_row : Fin r → G.cycleSpace)
    (i : Fin r) (j : Fin G.cyclomaticNumber) :
    diagBlockEntry B R_row i j = 1 ↔
      B j ∈ expand (Finset.univ.image B) (R_row i) ∧ cycleLength (B j) = cycleLength (R_row i) := by
  dsimp only [diagBlockEntry]
  by_cases hlen : cycleLength (B j) = cycleLength (R_row i)
  · simp [hlen, mcbExpansionMatrix_eq_one_iff]
  · simp [hlen]

/-- **Direct `pi`-interchangeability from diagonal blocks (`L2739`, `Lem:dir_intchg_2`)**: if
`R_row i` is relevant and `diagBlockEntry B R_row i j = 1`, then `R_row i` and `B j` are
polyhedron-interchangeable. -/
theorem polyhedronInterchangeable_of_diagBlockEntry_eq_one {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_row : Fin r → G.cycleSpace} {i : Fin r} {j : Fin G.cyclomaticNumber}
    (hrel : R_row i ∈ RelevantCycles G) (hd : diagBlockEntry B R_row i j = 1) :
    PolyhedronInterchangeable G (R_row i) (B j) := by
  obtain ⟨hmem, hlen⟩ := (diagBlockEntry_eq_one_iff B R_row i j).mp hd
  have hBjM : B j ∈ Finset.univ.image B := Finset.mem_image_of_mem B (Finset.mem_univ j)
  exact (polyhedronInterchangeable_def (R_row i) (B j)).mpr
    ⟨hrel, mem_relevantCycles_iff.mpr ⟨_, hM, hBjM⟩, _, hM, hBjM,
      (relevant_mcb_test hM (R_row i)).2.2 (B j) hmem hlen⟩

/-- Row-to-row step relation induced by sharing an equal-length MCB column `j` in the diagonal
blocks of `R₂` (traversing rows and columns as in Figure `fig:DICE_TICE_alg`(b), `L2741–2742`). -/
def DiagBlockStep {r : ℕ} (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (R_row : Fin r → G.cycleSpace) (a b : Fin r) : Prop :=
  ∃ j : Fin G.cyclomaticNumber, diagBlockEntry B R_row a j = 1 ∧ diagBlockEntry B R_row b j = 1

private lemma diagBlockStep_of_shortLoopInterchangeable {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_row : Fin r → G.cycleSpace} {a b : Fin r}
    (hsli : ShortLoopInterchangeable G (R_row a) (R_row b)) :
    DiagBlockStep B R_row a b := by
  have ha_rel := hsli.relevant_left; have hb_rel := hsli.relevant_right; have hlen := hsli.length_eq
  obtain ⟨j, hj1, hjlen⟩ :=
    (mem_relevantCycles_iff_mcbExpansionMatrix hM (RelevantCycles.ne_zero ha_rel)).mp ha_rel
  have hBj_exp_a := (mcbExpansionMatrix_eq_one_iff B R_row a j).mp hj1
  have hfilt := (shortLoopInterchangeable_iff_expand_filter_eq hM ha_rel hb_rel hlen).mp hsli
  have hBj_filt : B j ∈ (expand (Finset.univ.image B) (R_row b)).filter
      (fun C ↦ cycleLength C = cycleLength (R_row a)) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hBj_exp_a, hjlen⟩
  exact ⟨j, (diagBlockEntry_eq_one_iff B R_row a j).mpr ⟨hBj_exp_a, hjlen⟩,
    (diagBlockEntry_eq_one_iff B R_row b j).mpr
      ⟨(Finset.mem_filter.mp hBj_filt).1, hjlen.trans hlen⟩⟩

/-- **Transitive-closure computation of `pi` classes from diagonal blocks (`L2741–2742`)**:
for any relevant-cycle matrix `R₂` containing at least one `sli`-representative of every relevant
cycle (such as the relevant rows of `r0Rep`), two rows lie in the same `pi` class iff they lie in
the same equivalence component of `DiagBlockStep B R_row`. -/
theorem polyhedronInterchangeable_iff_eqvGen_diagBlockStep {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_row : Fin r → G.cycleSpace} (hrel : ∀ i : Fin r, R_row i ∈ RelevantCycles G)
    (hcover : ∀ C ∈ RelevantCycles G, ∃ i : Fin r, ShortLoopInterchangeable G C (R_row i))
    (i₁ i₂ : Fin r) :
    PolyhedronInterchangeable G (R_row i₁) (R_row i₂) ↔
      Relation.EqvGen (DiagBlockStep B R_row) i₁ i₂ := by
  constructor
  · intro hpi
    have heqv :=
      (polyhedronInterchangeable_iff_eqvGen_expand hM ⟨R_row i₁, hrel i₁⟩ ⟨R_row i₂, hrel i₂⟩).mp
        hpi
    choose idx hidx using fun x : RelevantCycles G ↦ hcover x.1 x.2
    have hchain : ∀ x y : RelevantCycles G,
        Relation.EqvGen (PiExpandRel G (Finset.univ.image B)) x y →
        Relation.EqvGen (DiagBlockStep B R_row) (idx x) (idx y) := by
      intro x y hxy; induction hxy with
      | @rel a b hab =>
        rcases (piExpandRel_def _ a b).mp hab with ⟨_, hbM, hb_exp, hlen_ab⟩
        obtain ⟨j, _, hBj⟩ := Finset.mem_image.mp hbM
        have hsli_a := hidx a
        have hfilt_a := (shortLoopInterchangeable_iff_expand_filter_eq hM a.2 (hrel (idx a))
          hsli_a.length_eq).mp hsli_a
        have hBj_in_a : B j ∈ (expand (Finset.univ.image B) (R_row (idx a))).filter
            (fun C ↦ cycleLength C = cycleLength a.1) := by
          rw [← hfilt_a]; exact Finset.mem_filter.mpr ⟨hBj ▸ hb_exp, (hBj ▸ hlen_ab).symm⟩
        have hsli_b := hidx b
        have hfilt_b := (shortLoopInterchangeable_iff_expand_filter_eq hM b.2 (hrel (idx b))
          hsli_b.length_eq).mp hsli_b
        have hBj_in_b : B j ∈ (expand (Finset.univ.image B) (R_row (idx b))).filter
            (fun C ↦ cycleLength C = cycleLength b.1) := by
          rw [← hfilt_b, expand_mem hM.1 hbM, ← hBj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, rfl⟩
        exact Relation.EqvGen.rel _ _ ⟨j,
          (diagBlockEntry_eq_one_iff B R_row (idx a) j).mpr
            ⟨(Finset.mem_filter.mp hBj_in_a).1,
              (Finset.mem_filter.mp hBj_in_a).2.trans hsli_a.length_eq⟩,
          (diagBlockEntry_eq_one_iff B R_row (idx b) j).mpr
            ⟨(Finset.mem_filter.mp hBj_in_b).1,
              (Finset.mem_filter.mp hBj_in_b).2.trans hsli_b.length_eq⟩⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hleft : Relation.EqvGen (DiagBlockStep B R_row) i₁ (idx ⟨R_row i₁, hrel i₁⟩) :=
      Relation.EqvGen.rel _ _ (diagBlockStep_of_shortLoopInterchangeable hM
        (hidx ⟨R_row i₁, hrel i₁⟩))
    have hright : Relation.EqvGen (DiagBlockStep B R_row) (idx ⟨R_row i₂, hrel i₂⟩) i₂ :=
      Relation.EqvGen.rel _ _ (diagBlockStep_of_shortLoopInterchangeable hM
        (shortLoopInterchangeable_symm (hidx ⟨R_row i₂, hrel i₂⟩)))
    exact Relation.EqvGen.trans _ _ _ hleft
      (Relation.EqvGen.trans _ _ _ (hchain _ _ heqv) hright)
  · intro heqv; induction heqv with
    | @rel a b hab =>
      obtain ⟨j, ha, hb⟩ := hab
      exact polyhedronInterchangeable_trans
        (polyhedronInterchangeable_of_diagBlockEntry_eq_one hM (hrel a) ha)
        (polyhedronInterchangeable_symm
          (polyhedronInterchangeable_of_diagBlockEntry_eq_one hM (hrel b) hb))
    | refl a => exact polyhedronInterchangeable_refl (hrel a)
    | symm _ _ _ ih => exact polyhedronInterchangeable_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact polyhedronInterchangeable_trans ih1 ih2

/-- **Characterization of `sli` via diagonal blocks (`L2756`, `Lem:TrEx_Alg`)**: two relevant rows
lie in the same `sli` class iff they have the same `cycleLength` and identical `diagBlockEntry`
vectors. -/
theorem shortLoopInterchangeable_iff_diagBlockEntry_eq {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_row : Fin r → G.cycleSpace} {i₁ i₂ : Fin r}
    (hrel₁ : R_row i₁ ∈ RelevantCycles G) (hrel₂ : R_row i₂ ∈ RelevantCycles G) :
    ShortLoopInterchangeable G (R_row i₁) (R_row i₂) ↔
      cycleLength (R_row i₁) = cycleLength (R_row i₂) ∧
        ∀ j : Fin G.cyclomaticNumber,
          diagBlockEntry B R_row i₁ j = diagBlockEntry B R_row i₂ j := by
  constructor
  · intro hsli; have hlen := hsli.length_eq
    have hfilt := (shortLoopInterchangeable_iff_expand_filter_eq hM hrel₁ hrel₂ hlen).mp hsli
    refine ⟨hlen, fun j ↦ ?_⟩
    rcases zmod2_zero_or_one (diagBlockEntry B R_row i₁ j) with h1 | h1 <;>
      rcases zmod2_zero_or_one (diagBlockEntry B R_row i₂ j) with h2 | h2
    · exact h1.trans h2.symm
    · obtain ⟨hmem2, hlen2⟩ := (diagBlockEntry_eq_one_iff B R_row i₂ j).mp h2
      have hmem_f : B j ∈ (expand (Finset.univ.image B) (R_row i₁)).filter
          (fun C ↦ cycleLength C = cycleLength (R_row i₁)) := by
        rw [hfilt]; exact Finset.mem_filter.mpr ⟨hmem2, hlen2.trans hlen.symm⟩
      have hc := (diagBlockEntry_eq_one_iff B R_row i₁ j).mpr
        ⟨(Finset.mem_filter.mp hmem_f).1, (Finset.mem_filter.mp hmem_f).2⟩
      rw [h1] at hc; exact absurd hc zero_ne_one
    · obtain ⟨hmem1, hlen1⟩ := (diagBlockEntry_eq_one_iff B R_row i₁ j).mp h1
      have hmem_f : B j ∈ (expand (Finset.univ.image B) (R_row i₂)).filter
          (fun C ↦ cycleLength C = cycleLength (R_row i₁)) := by
        rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hmem1, hlen1⟩
      have hc := (diagBlockEntry_eq_one_iff B R_row i₂ j).mpr
        ⟨(Finset.mem_filter.mp hmem_f).1, (Finset.mem_filter.mp hmem_f).2.trans hlen⟩
      rw [h2] at hc; exact absurd hc zero_ne_one
    · exact h1.trans h2.symm
  · rintro ⟨hlen, hdiag_eq⟩
    refine (shortLoopInterchangeable_iff_expand_filter_eq hM hrel₁ hrel₂ hlen).mpr ?_
    ext E; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hE1, hElen⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (expand_subset hM.1 (R_row i₁) hE1)
      have hd1 : diagBlockEntry B R_row i₁ j = 1 :=
        (diagBlockEntry_eq_one_iff B R_row i₁ j).mpr ⟨hE1, hElen⟩
      rw [hdiag_eq j] at hd1
      exact ⟨((diagBlockEntry_eq_one_iff B R_row i₂ j).mp hd1).1, hElen⟩
    · rintro ⟨hE2, hElen⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (expand_subset hM.1 (R_row i₂) hE2)
      have hd2 : diagBlockEntry B R_row i₂ j = 1 :=
        (diagBlockEntry_eq_one_iff B R_row i₂ j).mpr ⟨hE2, hElen.trans hlen⟩
      rw [← hdiag_eq j] at hd2
      exact ⟨((diagBlockEntry_eq_one_iff B R_row i₁ j).mp hd2).1, hElen⟩

/-- **Representative-independence of diagonal blocks (`L2766`)**: replacing a relevant cycle `C₁`
by any `sli`-equivalent representative `C₂` leaves all equal-length MCB coordinates unchanged and
only alters strictly shorter MCB coordinates. -/
theorem expand_mem_iff_of_shortLoopInterchangeable
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {C₁ C₂ : G.cycleSpace} (hsli : ShortLoopInterchangeable G C₁ C₂)
    {j : Fin G.cyclomaticNumber} (hlen_j : cycleLength C₁ ≤ cycleLength (B j)) :
    B j ∈ expand (Finset.univ.image B) C₁ ↔ B j ∈ expand (Finset.univ.image B) C₂ := by
  rcases lt_or_eq_of_le hlen_j with hlt | heq
  · exact ⟨fun h1 ↦ absurd ((relevant_mcb_test hM C₁).1 (B j) h1) (not_le_of_gt hlt),
      fun h2 ↦ absurd ((relevant_mcb_test hM C₂).1 (B j) h2) (not_le_of_gt (hsli.length_eq ▸ hlt))⟩
  · have hfilt := (shortLoopInterchangeable_iff_expand_filter_eq hM hsli.relevant_left
      hsli.relevant_right hsli.length_eq).mp hsli
    constructor
    · intro h1
      have hm : B j ∈ (expand (Finset.univ.image B) C₁).filter
          (fun C ↦ cycleLength C = cycleLength C₁) := Finset.mem_filter.mpr ⟨h1, heq.symm⟩
      rw [hfilt] at hm; exact (Finset.mem_filter.mp hm).1
    · intro h2
      have hm : B j ∈ (expand (Finset.univ.image B) C₂).filter
          (fun C ↦ cycleLength C = cycleLength C₁) := Finset.mem_filter.mpr ⟨h2, heq.symm⟩
      rw [← hfilt] at hm; exact (Finset.mem_filter.mp hm).1

/-- Right-to-left (reverse-lexicographic) total order on binary vectors `Fin ν → ZMod 2` (`L2750`),
comparing coordinates from `ν - 1` down to `0` with `0 < 1`. -/
def revLexLe {ν : ℕ} (u v : Fin ν → ZMod 2) : Prop :=
  u = v ∨ ∃ k : Fin ν, u k = 0 ∧ v k = 1 ∧ ∀ m : Fin ν, k < m → u m = v m

lemma revLexLe_refl {ν : ℕ} (u : Fin ν → ZMod 2) : revLexLe u u := Or.inl rfl

lemma revLexLe_antisymm {ν : ℕ} {u v : Fin ν → ZMod 2}
    (huv : revLexLe u v) (hvu : revLexLe v u) : u = v := by
  rcases huv with rfl | ⟨k₁, hu1, hv1, hm1⟩
  · rfl
  rcases hvu with heq | ⟨k₂, hv2, hu2, hm2⟩
  · exact heq.symm
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := hm1 k₂ hlt; rw [hu2, hv2] at this; exact absurd this one_ne_zero
  · rw [hu1] at hu2; exact absurd hu2 zero_ne_one
  · have := hm2 k₁ hgt; rw [hv1, hu1] at this; exact absurd this one_ne_zero

lemma revLexLe_trans {ν : ℕ} {u v w : Fin ν → ZMod 2}
    (huv : revLexLe u v) (hvw : revLexLe v w) : revLexLe u w := by
  rcases huv with rfl | ⟨k₁, hu1, hv1, hm1⟩
  · exact hvw
  rcases hvw with rfl | ⟨k₂, hv2, hw2, hm2⟩
  · exact Or.inr ⟨k₁, hu1, hv1, hm1⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact Or.inr ⟨k₂, (hm1 k₂ hlt).trans hv2, hw2,
      fun m hm ↦ (hm1 m (hlt.trans hm)).trans (hm2 m hm)⟩
  · rw [hv1] at hv2; exact absurd hv2 one_ne_zero
  · exact Or.inr ⟨k₁, hu1, (hm2 k₁ hgt).symm.trans hv1,
      fun m hm ↦ (hm1 m hm).trans (hm2 m (hgt.trans hm))⟩

lemma revLexLe_total {ν : ℕ} (u v : Fin ν → ZMod 2) : revLexLe u v ∨ revLexLe v u := by
  classical
  by_cases heq : u = v
  · exact Or.inl (Or.inl heq)
  · have hne_set : (Finset.univ.filter fun k : Fin ν ↦ u k ≠ v k).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine heq (funext fun k ↦ by_contra fun hne ↦ ?_)
      have hk : k ∈ Finset.univ.filter fun m : Fin ν ↦ u m ≠ v m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      rw [hemp] at hk; exact Finset.notMem_empty k hk
    let k := (Finset.univ.filter fun m : Fin ν ↦ u m ≠ v m).max' hne_set
    have hk_ne : u k ≠ v k := (Finset.mem_filter.mp (Finset.max'_mem _ hne_set)).2
    have hgt_eq : ∀ m : Fin ν, k < m → u m = v m := fun m hkm ↦ by_contra fun hne_m ↦
      not_le_of_gt hkm (Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne_m⟩))
    rcases zmod2_zero_or_one (u k) with hu0 | hu1 <;>
      rcases zmod2_zero_or_one (v k) with hv0 | hv1
    · exact absurd (hu0.trans hv0.symm) hk_ne
    · exact Or.inl (Or.inr ⟨k, hu0, hv1, hgt_eq⟩)
    · exact Or.inr (Or.inr ⟨k, hv0, hu1, fun m hm ↦ (hgt_eq m hm).symm⟩)
    · exact absurd (hu1.trans hv1.symm) hk_ne

/-- Number of equal-length MCB columns in the expansion of `C` (`L2749`). -/
noncomputable def equalLengthCount (B : Fin G.cyclomaticNumber → G.cycleSpace)
    (C : G.cycleSpace) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin G.cyclomaticNumber ↦
    B j ∈ expand (Finset.univ.image B) C ∧ cycleLength (B j) = cycleLength C).card

/-- Within-`pi`-class row order of `R₃` (`L2748–2752`): ordered first by `equalLengthCount`, then by
right-to-left reverse-lexicographic order `revLexLe` of MCB-expansion rows. -/
def r3RowLe {r : ℕ} (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_row : Fin r → G.cycleSpace)
    (i₁ i₂ : Fin r) : Prop :=
  equalLengthCount B (R_row i₁) < equalLengthCount B (R_row i₂) ∨
    (equalLengthCount B (R_row i₁) = equalLengthCount B (R_row i₂) ∧
      revLexLe (mcbExpansionMatrix B R_row i₁) (mcbExpansionMatrix B R_row i₂))

/-- **Contiguity of `sli` classes in `R₃` (`L2756`)**: when MCB columns `B` are sorted by
nondecreasing `cycleLength`, any relevant row `i_mid` of equal length (in particular any row in the
same `pi` class) sandwiched between two `sli`-equivalent rows `i₁, i₂` under `r3RowLe` belongs to
the same `sli` class. -/
theorem shortLoopInterchangeable_of_r3RowLe_between {r : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    (hmono : Monotone (fun j ↦ cycleLength (B j)))
    {R_row : Fin r → G.cycleSpace} {i₁ i_mid i₂ : Fin r}
    (hrel₁ : R_row i₁ ∈ RelevantCycles G) (hrel_mid : R_row i_mid ∈ RelevantCycles G)
    (hlen_mid : cycleLength (R_row i_mid) = cycleLength (R_row i₁))
    (hsli : ShortLoopInterchangeable G (R_row i₁) (R_row i₂))
    (hle₁ : r3RowLe B R_row i₁ i_mid) (hle₂ : r3RowLe B R_row i_mid i₂) :
    ShortLoopInterchangeable G (R_row i₁) (R_row i_mid) := by
  classical
  have hrel₂ := hsli.relevant_right
  obtain ⟨hlen₁₂, hdiag₁₂⟩ :=
    (shortLoopInterchangeable_iff_diagBlockEntry_eq hM hrel₁ hrel₂).mp hsli
  have heq_cnt : equalLengthCount B (R_row i₁) = equalLengthCount B (R_row i₂) := by
    unfold equalLengthCount
    refine congrArg Finset.card ?_
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← diagBlockEntry_eq_one_iff B R_row]
    rw [hdiag₁₂ j]
  have hrev₁ : revLexLe (mcbExpansionMatrix B R_row i₁) (mcbExpansionMatrix B R_row i_mid) := by
    rcases hle₁ with hlt1 | ⟨_, hr1⟩
    · rcases hle₂ with hlt2 | ⟨heq2, _⟩ <;> omega
    · exact hr1
  have hrev₂ : revLexLe (mcbExpansionMatrix B R_row i_mid) (mcbExpansionMatrix B R_row i₂) := by
    rcases hle₂ with hlt2 | ⟨_, hr2⟩
    · rcases hle₁ with hlt1 | ⟨heq1, _⟩ <;> omega
    · exact hr2
  have huw_ge : ∀ j : Fin G.cyclomaticNumber,
      cycleLength (R_row i₁) ≤ cycleLength (B j) →
      mcbExpansionMatrix B R_row i₁ j = mcbExpansionMatrix B R_row i₂ j := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | heq
    · rw [mcbExpansionMatrix_eq_zero_of_lt hM R_row hlt,
        mcbExpansionMatrix_eq_zero_of_lt hM R_row (hlen₁₂ ▸ hlt)]
    · have hd := hdiag₁₂ j
      dsimp only [diagBlockEntry] at hd
      simp only [heq.symm, hlen₁₂, ↓reduceIte] at hd
      exact hd
  have hvu_ge : ∀ j : Fin G.cyclomaticNumber,
      cycleLength (R_row i₁) ≤ cycleLength (B j) →
      mcbExpansionMatrix B R_row i_mid j = mcbExpansionMatrix B R_row i₁ j := by
    by_contra hnot; push Not at hnot
    let bad := Finset.univ.filter fun j : Fin G.cyclomaticNumber ↦
      cycleLength (R_row i₁) ≤ cycleLength (B j) ∧
        mcbExpansionMatrix B R_row i_mid j ≠ mcbExpansionMatrix B R_row i₁ j
    have hbad_ne : bad.Nonempty :=
      let ⟨j, hjL, hjne⟩ := hnot
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjL, hjne⟩⟩
    let j₀ := bad.max' hbad_ne
    obtain ⟨hj₀L, hj₀ne⟩ := (Finset.mem_filter.mp (Finset.max'_mem bad hbad_ne)).2
    have huv_ne : mcbExpansionMatrix B R_row i₁ ≠ mcbExpansionMatrix B R_row i_mid :=
      fun h ↦ hj₀ne (congrFun h.symm j₀)
    rcases hrev₁ with heq | ⟨k₁, huk₁, hvk₁, hmk₁⟩
    · exact absurd heq huv_ne
    have hk₁_eq_j₀ : k₁ = j₀ := by
      rcases lt_trichotomy k₁ j₀ with hlt | heq | hgt
      · exact absurd (hmk₁ j₀ hlt).symm hj₀ne
      · exact heq
      · have hk₁_bad : k₁ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ k₁,
          hj₀L.trans (hmono hgt.le), by rw [hvk₁, huk₁]; exact one_ne_zero⟩
        exact absurd (Finset.le_max' bad k₁ hk₁_bad) (not_le_of_gt hgt)
    have hk₁L : cycleLength (R_row i₁) ≤ cycleLength (B k₁) := by
      rw [hk₁_eq_j₀]; exact hj₀L
    have hw_k₁ : mcbExpansionMatrix B R_row i₂ k₁ = 0 := (huw_ge k₁ hk₁L).symm.trans huk₁
    have hvw_gt : ∀ m : Fin G.cyclomaticNumber, k₁ < m →
        mcbExpansionMatrix B R_row i₂ m = mcbExpansionMatrix B R_row i_mid m := fun m hm ↦ by
      have hmL : cycleLength (R_row i₁) ≤ cycleLength (B m) := hk₁L.trans (hmono hm.le)
      have hm_gt : j₀ < m := by rw [← hk₁_eq_j₀]; exact hm
      have hm_not_bad : m ∉ bad := fun hmb ↦ not_le_of_gt hm_gt (Finset.le_max' bad m hmb)
      have hvu_m : mcbExpansionMatrix B R_row i_mid m = mcbExpansionMatrix B R_row i₁ m := by
        by_contra hne_m
        exact hm_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmL, hne_m⟩)
      exact (huw_ge m hmL).symm.trans hvu_m.symm
    have hwv : revLexLe (mcbExpansionMatrix B R_row i₂) (mcbExpansionMatrix B R_row i_mid) :=
      Or.inr ⟨k₁, hw_k₁, hvk₁, hvw_gt⟩
    have hvw_eq := revLexLe_antisymm hrev₂ hwv
    have hcon := congrFun hvw_eq k₁
    rw [hvk₁, hw_k₁] at hcon
    exact one_ne_zero hcon
  refine (shortLoopInterchangeable_iff_diagBlockEntry_eq hM hrel₁ hrel_mid).mpr ⟨hlen_mid.symm, ?_⟩
  intro j
  dsimp only [diagBlockEntry]
  by_cases hj : cycleLength (B j) = cycleLength (R_row i₁)
  · simp only [hj, hlen_mid.symm, ↓reduceIte]
    exact (hvu_ge j hj.symm.le).symm
  · have hj' : cycleLength (B j) ≠ cycleLength (R_row i_mid) := fun h ↦ hj (h.trans hlen_mid)
    simp only [hj, hj', ↓reduceIte]

end PiAndSliClasses

section SliTransversalDefs

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Predicate for `R_rows : Fin q → G.cycleSpace` to be an exact `sli`-class transversal of
`RelevantCycles G` (the row cycles of the merged output matrix `R` in Section 4.4, `L2756–2767`). -/
def IsSliRowTransversal (G : SimpleGraph V) [Fintype G.edgeSet] {q : ℕ}
    (R_rows : Fin q → G.cycleSpace) : Prop :=
  (∀ i : Fin q, R_rows i ∈ RelevantCycles G) ∧
    (∀ i₁ i₂ : Fin q, ShortLoopInterchangeable G (R_rows i₁) (R_rows i₂) → i₁ = i₂) ∧
    (∀ C ∈ RelevantCycles G, ∃ i : Fin q, ShortLoopInterchangeable G C (R_rows i))

/-- Every finite graph `G` admits an exact row-indexed `sli`-class transversal of
`RelevantCycles G`. -/
theorem exists_isSliRowTransversal (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ (q : ℕ) (R_rows : Fin q → G.cycleSpace), IsSliRowTransversal G R_rows := by
  classical
  let classes : Finset (Finset G.cycleSpace) := (RelevantCycles G).image (sliClass G)
  have hne_cls : ∀ S ∈ classes, S.Nonempty := fun S hS ↦ by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨C, mem_sliClass_iff.mpr ⟨hC, shortLoopInterchangeable_refl hC⟩⟩
  let e := classes.equivFin.symm
  let R_rows : Fin classes.card → G.cycleSpace := fun i ↦ (hne_cls (e i).1 (e i).2).choose
  have hmem_cls : ∀ i : Fin classes.card, R_rows i ∈ (e i).1 :=
    fun i ↦ (hne_cls (e i).1 (e i).2).choose_spec
  have hcls_eq : ∀ i : Fin classes.card, sliClass G (R_rows i) = (e i).1 := fun i ↦ by
    obtain ⟨C₀, _, hS_eq⟩ := Finset.mem_image.mp (e i).2
    have hR_in : R_rows i ∈ sliClass G C₀ := hS_eq ▸ hmem_cls i
    rcases mem_sliClass_iff.mp hR_in with ⟨_, hsli0⟩
    rw [← hS_eq]
    ext D; simp only [mem_sliClass_iff]
    exact ⟨fun ⟨hD, h1⟩ ↦ ⟨hD, shortLoopInterchangeable_trans hsli0 h1⟩,
      fun ⟨hD, h2⟩ ↦ ⟨hD, shortLoopInterchangeable_trans (shortLoopInterchangeable_symm hsli0) h2⟩⟩
  refine ⟨classes.card, R_rows, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨C₀, _, hS_eq⟩ := Finset.mem_image.mp (e i).2
    exact (mem_sliClass_iff.mp (hS_eq ▸ hmem_cls i)).1
  · intro i₁ i₂ hsli
    have heq_set : sliClass G (R_rows i₁) = sliClass G (R_rows i₂) := by
      ext D; simp only [mem_sliClass_iff]
      exact ⟨fun ⟨hD, h1⟩ ↦
          ⟨hD, shortLoopInterchangeable_trans (shortLoopInterchangeable_symm hsli) h1⟩,
        fun ⟨hD, h2⟩ ↦ ⟨hD, shortLoopInterchangeable_trans hsli h2⟩⟩
    rw [hcls_eq i₁, hcls_eq i₂] at heq_set
    exact e.injective (Subtype.ext heq_set)
  · intro C hC
    have hS_mem : sliClass G C ∈ classes := Finset.mem_image_of_mem _ hC
    let i := e.symm ⟨sliClass G C, hS_mem⟩
    have hei : (e i).1 = sliClass G C := congrArg Subtype.val (e.apply_symm_apply _)
    have hR_in : R_rows i ∈ sliClass G C := hei ▸ hmem_cls i
    exact ⟨i, (mem_sliClass_iff.mp hR_in).2⟩

end SliTransversalDefs

section PolyhedronNullity

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Final output matrix `R` (`L2756`, `L2766–2768`) whose rows are `sli`-class representatives
expanded in the MCB `B`. -/
@[expose] noncomputable def rFinalMatrix {q : ℕ}
    (B : Fin G.cyclomaticNumber → G.cycleSpace) (R_rows : Fin q → G.cycleSpace) :
    Matrix (Fin q) (Fin G.cyclomaticNumber) (ZMod 2) :=
  mcbExpansionMatrix B R_rows

/-- An `sli` transversal has at least `G.cyclomaticNumber` rows (`ν ≤ q`). -/
theorem cyclomaticNumber_le_sliTransversal_card {q : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_rows : Fin q → G.cycleSpace} (hTrans : IsSliRowTransversal G R_rows) :
    G.cyclomaticNumber ≤ q := by
  have hinj_B := injective_of_isCycleBasis_image hM.1
  have hBj_rel : ∀ j : Fin G.cyclomaticNumber, B j ∈ RelevantCycles G := fun j ↦
    mem_relevantCycles_iff.mpr ⟨_, hM, Finset.mem_image_of_mem B (Finset.mem_univ j)⟩
  choose τ hτ using fun j : Fin G.cyclomaticNumber ↦ hTrans.2.2 (B j) (hBj_rel j)
  have hτ_inj : Function.Injective τ := by
    intro j₁ j₂ heq
    have hsli1 : B j₁ ∈ Finset.univ.image B ∩ sliClass G (R_rows (τ j₁)) :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ j₁),
        mem_sliClass_iff.mpr ⟨hBj_rel j₁, shortLoopInterchangeable_symm (hτ j₁)⟩⟩
    have hsli2 : B j₂ ∈ Finset.univ.image B ∩ sliClass G (R_rows (τ j₁)) :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ j₂),
        mem_sliClass_iff.mpr ⟨hBj_rel j₂, heq ▸ shortLoopInterchangeable_symm (hτ j₂)⟩⟩
    have hle1 := card_inter_sliClass_le_one hM (R_rows (τ j₁))
    exact hinj_B (Finset.card_le_one.mp hle1 (B j₁) hsli1 (B j₂) hsli2)
  simpa using Fintype.card_le_of_injective τ hτ_inj

/-- Vectors in the left null space of `rFinalMatrix B R_rows` correspond exactly to null-sum
combinations of the `sli`-representative relevant cycles (`L2768–2774`). -/
theorem mem_ker_vecMulLinear_rFinalMatrix_iff {q : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    (R_rows : Fin q → G.cycleSpace) (x : Fin q → ZMod 2) :
    x ∈ LinearMap.ker (Matrix.vecMulLinear (rFinalMatrix B R_rows)) ↔
      ∑ i : Fin q, x i • R_rows i = 0 := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinj_B := injective_of_isCycleBasis_image hM.1
  have hlinB : LinearIndependent (ZMod 2) B := by
    let f : Fin G.cyclomaticNumber → ↥(Finset.univ.image B) :=
      fun j ↦ ⟨B j, Finset.mem_image_of_mem B (Finset.mem_univ j)⟩
    have hf : Function.Injective f := fun _ _ h ↦ hinj_B (congrArg Subtype.val h)
    exact hM.1.1.comp f hf
  have hcomb : ∑ i : Fin q, x i • R_rows i =
      ∑ j : Fin G.cyclomaticNumber, Matrix.vecMul x (rFinalMatrix B R_rows) j • B j := by
    conv_lhs =>
      arg 2; ext i
      rw [← sum_ite_mem_expand_smul hM.1 (R_rows i), Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
  rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, hcomb]
  exact ⟨fun h0 ↦ by simp [h0], fun hsum ↦ funext fun j ↦
    Fintype.linearIndependent_iff.mp hlinB (Matrix.vecMul x (rFinalMatrix B R_rows)) hsum j⟩

/-- **Full column rank of `R` (`L2768`)**: the row space of `rFinalMatrix B R_rows` equals the
entire coordinate space `Fin G.cyclomaticNumber → ZMod 2`. -/
theorem range_vecMulLinear_rFinalMatrix {q : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_rows : Fin q → G.cycleSpace} (hTrans : IsSliRowTransversal G R_rows) :
    LinearMap.range (Matrix.vecMulLinear (rFinalMatrix B R_rows)) = ⊤ := by
  classical
  have hinj_B := injective_of_isCycleBasis_image hM.1
  let W := LinearMap.range (Matrix.vecMulLinear (rFinalMatrix B R_rows))
  have hunit : ∀ L : ℕ, ∀ j : Fin G.cyclomaticNumber, cycleLength (B j) = L →
      Pi.single j (1 : ZMod 2) ∈ W := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro j hjL
      have hBj_rel : B j ∈ RelevantCycles G :=
        mem_relevantCycles_iff.mpr ⟨_, hM, Finset.mem_image_of_mem B (Finset.mem_univ j)⟩
      obtain ⟨i, hsli⟩ := hTrans.2.2 (B j) hBj_rel
      let u := rFinalMatrix B R_rows i
      have hu_W : u ∈ W := ⟨Pi.single i 1, by
        ext k
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single i (fun m _ hmi ↦ by simp [Pi.single_eq_of_ne hmi])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [u]⟩
      have hu_ge : ∀ k : Fin G.cyclomaticNumber, L ≤ cycleLength (B k) →
          u k = if k = j then 1 else 0 := by
        intro k hkL
        have hiff := expand_mem_iff_of_shortLoopInterchangeable hM hsli (hjL.symm ▸ hkL)
        have hBj_mem : B j ∈ Finset.univ.image B := Finset.mem_image_of_mem B (Finset.mem_univ j)
        rw [expand_mem hM.1 hBj_mem, Finset.mem_singleton, hinj_B.eq_iff] at hiff
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          exact (mcbExpansionMatrix_eq_one_iff B R_rows i k).mpr (hiff.mp rfl)
        · simp only [hkj, ↓reduceIte]
          exact (mcbExpansionMatrix_eq_zero_iff B R_rows i k).mpr (mt hiff.mpr hkj)
      let rem := ∑ k ∈ Finset.univ.filter (fun k ↦ cycleLength (B k) < L),
        u k • Pi.single k (1 : ZMod 2)
      have hrem_W : rem ∈ W :=
        Submodule.sum_mem W fun k hk ↦
          Submodule.smul_mem W (u k) (ih _ (Finset.mem_filter.mp hk).2 k rfl)
      have hsingle_eq : Pi.single j (1 : ZMod 2) = u + rem := by
        ext k
        simp only [Pi.add_apply, rem, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hlt : cycleLength (B k) < L
        · have hkj : k ≠ j := fun h ↦ by subst h; omega
          have hkmem : k ∈ Finset.univ.filter (fun m ↦ cycleLength (B m) < L) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
          rw [Pi.single_eq_of_ne hkj, Finset.sum_eq_single k
            (fun m _ hmk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hmk)])
            (fun hnot ↦ absurd hkmem hnot),
            Pi.single_eq_same, mul_one, zmod2_add_self_mcb]
        · have hge : L ≤ cycleLength (B k) := le_of_not_gt hlt
          rw [Finset.sum_eq_zero fun m hm ↦ by
            have hkm : k ≠ m := fun h ↦ hlt (h ▸ (Finset.mem_filter.mp hm).2)
            rw [Pi.single_eq_of_ne hkm, mul_zero], add_zero, hu_ge k hge]
          by_cases hkj : k = j
          · subst hkj; simp [Pi.single_eq_same]
          · simp [hkj]
      rw [hsingle_eq]
      exact Submodule.add_mem W hu_W hrem_W
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ j : Fin G.cyclomaticNumber, w j • Pi.single j (1 : ZMod 2) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [Pi.single_eq_same]
  rw [hw]
  exact Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W (w j) (hunit _ j rfl)

/-- **Polyhedron Count / Left-Nullity Theorem (`L2768`)**: for any MCB `B` and any `sli`-class
transversal `R_rows : Fin q → G.cycleSpace` of `RelevantCycles G`, the dimension of the left null
space of `rFinalMatrix B R_rows` equals `rows(R) - cols(R) = q - G.cyclomaticNumber`. -/
theorem finrank_ker_vecMulLinear_rFinalMatrix {q : ℕ}
    {B : Fin G.cyclomaticNumber → G.cycleSpace} (hM : IsMCB G (Finset.univ.image B))
    {R_rows : Fin q → G.cycleSpace} (hTrans : IsSliRowTransversal G R_rows) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.vecMulLinear (rFinalMatrix B R_rows))) =
      q - G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : G.cyclomaticNumber ≤ q := cyclomaticNumber_le_sliTransversal_card hM hTrans
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.vecMulLinear (rFinalMatrix B R_rows))
  rw [range_vecMulLinear_rFinalMatrix hM hTrans, finrank_top,
    Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

end PolyhedronNullity

end Papers.arxiv_2511_09732
