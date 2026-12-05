module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2503_22784.EquilibriaStability

/-!
# Dual Effective Migration Graphs, Transitivity, and Block-Diagonal Stability Decomposition

This module formalizes the dual effective migration graph `M^{eq}` at a proximity equilibrium,
transitivity of positive genetic proximity, and the block-diagonal Hurwitz stability decomposition
across weakly connected species complexes:

1. **Dual effective migration graph and transitivity**:
   `dualMigrationGraph` with weights `M_{j i} * h (P_{i j})`, weak connectivity `WeaklyConnected`,
   a `Fin 3` directed counterexample (`erratum4_directed_intransitive_counterexample`) showing
   that weak connectivity does not force `P_{i j} > 0` for directed `M`, and positive transitivity
   theorems under directed reachability and under bidirectedness (`c = 0`).
2. **Block-diagonal stability decomposition across species complexes**:
   component restriction `restrictEquilibrium` (`P^{eq, S}`), invariance of
   `IsProximityEquilibrium` on weakly connected components, and the repaired block-diagonal
   Hurwitz stability equivalence `isHurwitzStable_pairJacobian_iff_forall_component`.

## Main declarations

* `Papers.«arxiv-2503.22784».dualMigrationGraph`, `Papers.«arxiv-2503.22784».WeaklyConnected`,
  `Papers.«arxiv-2503.22784».erratum4_directed_intransitive_counterexample`,
  `Papers.«arxiv-2503.22784».pos_of_reflTransGen_dualMigrationGraph`,
  `Papers.«arxiv-2503.22784».pos_of_weaklyConnected_of_bidirected`,
  `Papers.«arxiv-2503.22784».feedback_pos_of_weaklyConnected_of_bidirected`.
* `Papers.«arxiv-2503.22784».restrictEquilibrium`,
  `Papers.«arxiv-2503.22784».IsWeaklyConnectedComponent`,
  `Papers.«arxiv-2503.22784».isProximityEquilibrium_restrictEquilibrium`,
  `Papers.«arxiv-2503.22784».isHurwitzStable_pairJacobian_iff_forall_component`,
  `Papers.«arxiv-2503.22784».exists_ball_localExpDecay_of_forall_component`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Section `\label{chap:with_threshold}` (lines 718–723): threshold-free species transitivity
    `feedback_pos_of_weaklyConnected_of_bidirected`.
  - Section `\label{sec:eq_stab}` (Supporting Information), Definition `\ref{def:results}`,
    Remark `\ref{rem:transitivity}`, Remark `\ref{rem:glob_loc}`, and Proposition
    `\ref{prop:glob_loc}`: `dualMigrationGraph`, `WeaklyConnected`,
    `pos_of_reflTransGen_dualMigrationGraph`, `pos_of_weaklyConnected_of_bidirected`,
    `restrictEquilibrium`, `isProximityEquilibrium_restrictEquilibrium`,
    `isHurwitzStable_pairJacobian_iff_forall_component`,
    `exists_ball_localExpDecay_of_forall_component`.

## Formalization Notes

* **Remark B.3 (`rem:transitivity`) and proof of Proposition B.5 (`prop:glob_loc`,
  `arXiv:2503.22784v3`, lines 1866–1915)**:
  Remark `\ref{rem:transitivity}` asserts without qualification that any two populations in the
  same species (weakly connected component of `M^{eq}`) satisfy `P^{eq}_{i j} ≠ 0`, and the
  proof of Proposition `\ref{prop:glob_loc}` defines `i ~_S j` by `P^{eq, S}_{i j} ≠ 0` and
  invokes transitivity of `~_S`. For directed migration `M` on `N = 3` (`M_{1 0} = M_{2 0} = 1`,
  `h(x) = x ^ 2`, `μ = 1 / 16`), `P^{eq}_{0 1} = P^{eq}_{0 2} = 1 / 4` and `P^{eq}_{1 2} = 0`
  forms a single weakly connected species complex in `M^{eq}` (`M^{eq}_{0 1} = M^{eq}_{0 2} =
  1 / 16 > 0`), yet `P^{eq}_{1 2} = 0` (`erratum4_directed_intransitive_counterexample`). The
  positive transitivity statements hold under directed reachability
  (`pos_of_reflTransGen_dualMigrationGraph`) or bidirectedness
  (`pos_of_weaklyConnected_of_bidirected`), and Proposition `\ref{prop:glob_loc}` holds when
  blocks are indexed by weakly connected components of `M^{eq}`
  (`isHurwitzStable_pairJacobian_iff_forall_component`).
-/

@[expose] public section

namespace Papers.arxiv_2503_22784

/-! ### 3. Dual Effective Migration Graph and Transitivity -/

section DualGraphAndTransitivity

/-- Dual effective migration graph `M^{eq}_{i j} = M_{j i} * h (P_{i j})`, giving the jump rate
of an ancestral lineage from `i` to `j` at equilibrium `P`. -/
def dualMigrationGraph {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ M j i * h (P i j)

/-- Definitional expansion of `dualMigrationGraph`. -/
theorem dualMigrationGraph_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    dualMigrationGraph M h P i j = M j i * h (P i j) := rfl

/-- Entrywise evaluation of `dualMigrationGraph`. -/
@[simp, grind =]
theorem dualMigrationGraph_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    dualMigrationGraph M h P i j = M j i * h (P i j) := rfl

/-- Weak connectivity relation generated by positive edge weights `0 < W i j ∨ 0 < W j i`. -/
def WeaklyConnected {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Fin N → Fin N → Prop :=
  Relation.EqvGen (fun i j ↦ 0 < W i j ∨ 0 < W j i)

/-- Definitional expansion of `WeaklyConnected`. -/
theorem weaklyConnected_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    WeaklyConnected W = Relation.EqvGen (fun i j ↦ 0 < W i j ∨ 0 < W j i) := rfl

/-- Reflexivity of `WeaklyConnected`. -/
theorem weaklyConnected_refl {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    WeaklyConnected W i i :=
  Relation.EqvGen.refl i

/-- Symmetry of `WeaklyConnected`. -/
theorem weaklyConnected_symm {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (h : WeaklyConnected W i j) : WeaklyConnected W j i :=
  Relation.EqvGen.symm i j h

/-- Transitivity of `WeaklyConnected`. -/
theorem weaklyConnected_trans {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) {i j k : Fin N}
    (h₁ : WeaklyConnected W i j) (h₂ : WeaklyConnected W j k) : WeaklyConnected W i k :=
  Relation.EqvGen.trans i j k h₁ h₂

/-- `WeaklyConnected W` is an equivalence relation on `Fin N`. -/
theorem equivalence_weaklyConnected {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    Equivalence (WeaklyConnected W) :=
  Relation.EqvGen.is_equivalence _

/-- Directed migration matrix on `Fin 3` with `M_{1 0} = M_{2 0} = 1` and `0` elsewhere, used to
construct a weakly connected species complex with `P^{eq}_{1 2} = 0`. -/
def erratum4Migration : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![1, 0, 0], ![1, 0, 0]]

/-- Equilibrium genetic proximity matrix on `Fin 3` corresponding to `erratum4Migration` with
`h(x) = x ^ 2` and `μ = 1 / 16`: `P_{0 1} = P_{0 2} = 1 / 4` and `P_{1 2} = 0`. -/
noncomputable def erratum4Equilibrium : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1 / 4, 1 / 4], ![1 / 4, 1, 0], ![1 / 4, 0, 1]]

/-- **Counterexample to unqualified transitivity for directed migration**: on `Fin 3` with
`h(x) = x ^ 2`, `μ = 1 / 16`, and directed migration `M_{1 0} = M_{2 0} = 1`, `erratum4Equilibrium`
is a genuine proximity equilibrium whose dual effective migration graph is weakly connected on all
of `Fin 3` (`M^{eq}_{0 1} = M^{eq}_{0 2} = 1 / 16 > 0`), yet `erratum4Equilibrium 1 2 = 0`. -/
theorem erratum4_directed_intransitive_counterexample :
    (∀ i : Fin 3, erratum4Migration i i = 0) ∧
    (∀ i j : Fin 3, 0 ≤ erratum4Migration i j) ∧
    (∀ i j : Fin 3, erratum4Equilibrium i j ∈ Set.Icc (0 : ℝ) 1) ∧
    IsProximityEquilibrium (1 / 16) erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium ∧
    dualMigrationGraph erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium 0 1 = 1 / 16 ∧
    dualMigrationGraph erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium 0 2 = 1 / 16 ∧
    (∀ i j : Fin 3,
      WeaklyConnected (dualMigrationGraph erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium)
        i j) ∧
    erratum4Equilibrium 1 2 = 0 := by
  have hdiagM : ∀ i : Fin 3, erratum4Migration i i = 0 := by
    intro i; fin_cases i <;> simp [erratum4Migration]
  have hnonnegM : ∀ i j : Fin 3, 0 ≤ erratum4Migration i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [erratum4Migration]
  have hmemP : ∀ i j : Fin 3, erratum4Equilibrium i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [erratum4Equilibrium] <;> norm_num
  have hdiagP : ∀ i : Fin 3, erratum4Equilibrium i i = 1 := by
    intro i; fin_cases i <;> simp [erratum4Equilibrium]
  have hsymmP : ∀ i j : Fin 3, erratum4Equilibrium i j = erratum4Equilibrium j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [erratum4Equilibrium]
  have hdriftP : ∀ i j : Fin 3, i ≠ j →
      proximityDrift (1 / 16) erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium i j = 0 := by
    intro i j hij
    rw [proximityDrift_of_ne _ _ _ _ hij]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [Fin.sum_univ_three, erratum4Migration, erratum4Equilibrium]; norm_num
    · simp [Fin.sum_univ_three, erratum4Migration, erratum4Equilibrium]; norm_num
    · simp [Fin.sum_univ_three, erratum4Migration, erratum4Equilibrium]; norm_num
    · exact absurd rfl hij
    · simp [Fin.sum_univ_three, erratum4Migration, erratum4Equilibrium]
    · simp [Fin.sum_univ_three, erratum4Migration, erratum4Equilibrium]; norm_num
    · simp [Fin.sum_univ_three, erratum4Migration, erratum4Equilibrium]
    · exact absurd rfl hij
  have hMeq01 : dualMigrationGraph erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium 0 1 =
      1 / 16 := by
    simp [dualMigrationGraph, erratum4Migration, erratum4Equilibrium]; norm_num
  have hMeq02 : dualMigrationGraph erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium 0 2 =
      1 / 16 := by
    simp [dualMigrationGraph, erratum4Migration, erratum4Equilibrium]; norm_num
  let W := dualMigrationGraph erratum4Migration (fun x ↦ x ^ 2) erratum4Equilibrium
  have h01 : WeaklyConnected W 0 1 :=
    Relation.EqvGen.rel 0 1 (Or.inl (by dsimp only [W]; rw [hMeq01]; norm_num))
  have h02 : WeaklyConnected W 0 2 :=
    Relation.EqvGen.rel 0 2 (Or.inl (by dsimp only [W]; rw [hMeq02]; norm_num))
  have hwc : ∀ i j : Fin 3, WeaklyConnected W i j := by
    have h0 : ∀ j : Fin 3, WeaklyConnected W 0 j := by
      intro j; fin_cases j
      · exact weaklyConnected_refl W 0
      · exact h01
      · exact h02
    intro i j
    exact weaklyConnected_trans W (weaklyConnected_symm W (h0 i)) (h0 j)
  exact ⟨hdiagM, hnonnegM, hmemP, ⟨hdiagP, hsymmP, hdriftP⟩, hMeq01, hMeq02, hwc,
    by simp [erratum4Equilibrium]⟩

/-- The nonzero-proximity relation `P_{i j} ≠ 0` on `erratum4Equilibrium` is not transitive:
`erratum4Equilibrium 1 0 ≠ 0` and `erratum4Equilibrium 0 2 ≠ 0`, yet
`erratum4Equilibrium 1 2 = 0`. -/
theorem erratum4_nonzero_relation_not_transitive :
    erratum4Equilibrium 1 0 ≠ 0 ∧
    erratum4Equilibrium 0 2 ≠ 0 ∧
    erratum4Equilibrium 1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [erratum4Equilibrium]

/-- Single directed step for positive proximity: if `0 < M^{eq}_{i k}` and `0 < P_{k j}` at a
nonnegative proximity equilibrium, then `0 < P_{i j}`. -/
theorem pos_of_dualMigrationGraph_pos_of_pos {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {i j k : Fin N} (hik : 0 < dualMigrationGraph M h P i k) (hkj : 0 < P k j) :
    0 < P i j := by
  by_cases hij : i = j
  · subst hij; rw [hP.1 i]; exact zero_lt_one
  · by_contra hle
    have hPij0 : P i j = 0 := le_antisymm (not_lt.mp hle) (hP_mem i j).1
    have hdrift := hP.2.2 i j hij
    rw [proximityDrift_of_ne μ M h P hij, hPij0, zero_mul, sub_zero] at hdrift
    have hterm_nonneg : ∀ l : Fin N,
        0 ≤ M l i * h (P l i) * P l j + M l j * h (P l j) * P l i := fun l ↦
      add_nonneg
        (mul_nonneg (mul_nonneg (hM_nonneg l i) (hh_nonneg _ (hP_mem l i))) (hP_mem l j).1)
        (mul_nonneg (mul_nonneg (hM_nonneg l j) (hh_nonneg _ (hP_mem l j))) (hP_mem l i).1)
    have hk_pos : 0 < M k i * h (P k i) * P k j + M k j * h (P k j) * P k i := by
      have hk1 : 0 < M k i * h (P k i) * P k j := by
        have hMeq : M k i * h (P k i) = dualMigrationGraph M h P i k := by
          rw [dualMigrationGraph_apply, hP.2.1 i k]
        rw [hMeq]
        exact mul_pos hik hkj
      have hk2 : 0 ≤ M k j * h (P k j) * P k i :=
        mul_nonneg (mul_nonneg (hM_nonneg k j) (hh_nonneg _ (hP_mem k j))) (hP_mem k i).1
      linarith
    have hsum_pos : 0 < ∑ l : Fin N, (M l i * h (P l i) * P l j + M l j * h (P l j) * P l i) :=
      lt_of_lt_of_le hk_pos
        (Finset.single_le_sum (fun l _ ↦ hterm_nonneg l) (Finset.mem_univ k))
    linarith

/-- Positive proximity along directed paths (or common out-descendants) in the dual effective
migration graph `dualMigrationGraph M h P`. -/
theorem pos_of_reflTransGen_dualMigrationGraph {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {i j : Fin N}
    (hreach : Relation.ReflTransGen (fun a b ↦ 0 < dualMigrationGraph M h P a b) i j ∨
      Relation.ReflTransGen (fun a b ↦ 0 < dualMigrationGraph M h P a b) j i) :
    0 < P i j := by
  have hdir : ∀ {u v : Fin N},
      Relation.ReflTransGen (fun a b ↦ 0 < dualMigrationGraph M h P a b) u v → 0 < P u v := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => rw [hP.1]; exact zero_lt_one
    | @head a b hab _ ih =>
      exact pos_of_dualMigrationGraph_pos_of_pos hM_nonneg hh_nonneg hP_mem hP hab ih
  rcases hreach with hij | hji
  · exact hdir hij
  · rw [hP.2.1 i j]; exact hdir hji

/-- Bidirectedness of `dualMigrationGraph M h P` follows from bidirectedness of `M` and symmetry
of `P`. -/
theorem dualMigrationGraph_bidirected_of_bidirected {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hM_bidir : ∀ a b, 0 < M a b ↔ 0 < M b a) (hP_symm : ∀ a b, P a b = P b a)
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ a b, 0 ≤ h (P a b)) (a b : Fin N) :
    0 < dualMigrationGraph M h P a b ↔ 0 < dualMigrationGraph M h P b a := by
  simp only [dualMigrationGraph_apply, hP_symm b a]
  constructor <;> intro hpos
  · have h1 := pos_of_mul_pos_left hpos (hh_nonneg a b)
    have h2 := pos_of_mul_pos_right hpos (hM_nonneg b a)
    exact mul_pos ((hM_bidir b a).mp h1) h2
  · have h1 := pos_of_mul_pos_left hpos (hh_nonneg a b)
    have h2 := pos_of_mul_pos_right hpos (hM_nonneg a b)
    exact mul_pos ((hM_bidir a b).mp h1) h2

/-- **Positive transitivity for bidirected dual migration graphs**: if `dualMigrationGraph M h P`
is bidirected, then every pair `(i, j)` in the same weakly connected species complex has strictly
positive genetic proximity `0 < P i j`. -/
theorem pos_of_weaklyConnected_of_bidirected {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    (hbidir : ∀ a b, 0 < dualMigrationGraph M h P a b ↔ 0 < dualMigrationGraph M h P b a)
    {i j : Fin N} (hwc : WeaklyConnected (dualMigrationGraph M h P) i j) :
    0 < P i j := by
  have hreach : Relation.ReflTransGen (fun a b ↦ 0 < dualMigrationGraph M h P a b) i j := by
    induction hwc with
    | rel a b hab =>
      rcases hab with h1 | h2
      · exact Relation.ReflTransGen.single h1
      · exact Relation.ReflTransGen.single ((hbidir b a).mp h2)
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b h_eqv ih =>
      clear h_eqv
      induction ih using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head u v huv _ ih' =>
        exact Relation.ReflTransGen.trans ih' (Relation.ReflTransGen.single ((hbidir u v).mp huv))
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact pos_of_reflTransGen_dualMigrationGraph hM_nonneg hh_nonneg hP_mem hP (Or.inl hreach)

/-- When `h` is strictly positive on `(0, 1]` (`c = 0`) and `dualMigrationGraph M h P` is
bidirected, every edge `0 < M j i` inside a weakly connected component is active
(`0 < M^{eq}_{i j}`). -/
theorem dualMigrationGraph_pos_of_weaklyConnected_of_bidirected {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    (hbidir : ∀ a b, 0 < dualMigrationGraph M h P a b ↔ 0 < dualMigrationGraph M h P b a)
    {i j : Fin N} (hMji : 0 < M j i) (hwc : WeaklyConnected (dualMigrationGraph M h P) i j) :
    0 < dualMigrationGraph M h P i j := by
  have hPij : 0 < P i j :=
    pos_of_weaklyConnected_of_bidirected hM_nonneg hh_nonneg hP_mem hP hbidir hwc
  rw [dualMigrationGraph_apply]
  exact mul_pos hMji (hh_pos (P i j) ⟨hPij, (hP_mem i j).2⟩)

/-- **Threshold-free species transitivity**: when `h 0 = 0`, `0 < h x` on `(0, 1]`, and the
baseline migration network `M` is bidirected (`0 < M a b ↔ 0 < M b a`), any two populations
`i, j` in the same weakly connected species complex of `dualMigrationGraph M h P` enjoy positive
direct genetic compatibility `0 < h (P i j)`. -/
theorem feedback_pos_of_weaklyConnected_of_bidirected {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hM_bidir : ∀ a b, 0 < M a b ↔ 0 < M b a)
    (hh0 : h 0 = 0) (hh_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {i j : Fin N} (hwc : WeaklyConnected (dualMigrationGraph M h P) i j) :
    0 < h (P i j) := by
  have hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [hh0]
    · exact (hh_pos x ⟨hx_pos, hx.2⟩).le
  have hbidir := dualMigrationGraph_bidirected_of_bidirected hM_bidir hP.2.1 hM_nonneg
    fun a b ↦ hh_nonneg _ (hP_mem a b)
  have hPij := pos_of_weaklyConnected_of_bidirected hM_nonneg hh_nonneg hP_mem hP hbidir hwc
  exact hh_pos (P i j) ⟨hPij, (hP_mem i j).2⟩

end DualGraphAndTransitivity

/-! ### 4. Block-Diagonal Stability Decomposition Across Species Complexes -/

section BlockDecomposition

/-- Restricts an equilibrium proximity matrix `P` to a subset `S ⊆ Fin N` by setting entries
between vertices not both in `S` to `0` off the diagonal and `1` on the diagonal. -/
noncomputable def restrictEquilibrium {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (S : Set (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦
    if i = j then 1
    else @ite ℝ (i ∈ S ∧ j ∈ S) (Classical.propDecidable _) (P i j) 0

/-- Definitional expansion of `restrictEquilibrium`. -/
theorem restrictEquilibrium_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N))
    (i j : Fin N) :
    restrictEquilibrium P S i j =
      if i = j then 1
      else @ite ℝ (i ∈ S ∧ j ∈ S) (Classical.propDecidable _) (P i j) 0 := rfl

/-- Diagonal entries of `restrictEquilibrium P S` equal `1`. -/
@[simp, grind =]
theorem restrictEquilibrium_diag {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N))
    (i : Fin N) :
    restrictEquilibrium P S i i = 1 :=
  ite_eq_left rfl

/-- Entries of `restrictEquilibrium P S` inside `S × S` agree with `P`. -/
@[simp]
theorem restrictEquilibrium_of_mem {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N))
    {i j : Fin N} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    restrictEquilibrium P S i j = P i j := by
  rw [restrictEquilibrium_def, ite_eq_right hij]
  simp [hi, hj]

/-- Off-diagonal entries of `restrictEquilibrium P S` outside `S × S` vanish. -/
@[simp]
theorem restrictEquilibrium_of_not_mem {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N))
    {i j : Fin N} (hij : i ≠ j) (hnot : ¬ (i ∈ S ∧ j ∈ S)) :
    restrictEquilibrium P S i j = 0 := by
  rw [restrictEquilibrium_def, ite_eq_right hij]
  simp [hnot]

/-- Symmetry of `restrictEquilibrium P S` when `P` is symmetric. -/
theorem restrictEquilibrium_symm {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ i j, P i j = P j i) (S : Set (Fin N)) (i j : Fin N) :
    restrictEquilibrium P S i j = restrictEquilibrium P S j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hS : i ∈ S ∧ j ∈ S
    · rw [restrictEquilibrium_of_mem P S hij hS.1 hS.2,
        restrictEquilibrium_of_mem P S (Ne.symm hij) hS.2 hS.1, hsymm]
    · have hS' : ¬ (j ∈ S ∧ i ∈ S) := fun h ↦ hS ⟨h.2, h.1⟩
      rw [restrictEquilibrium_of_not_mem P S hij hS,
        restrictEquilibrium_of_not_mem P S (Ne.symm hij) hS']

/-- `restrictEquilibrium P S` preserves `[0, 1]` entry bounds. -/
theorem restrictEquilibrium_mem_Icc {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP_mem : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) (S : Set (Fin N))
    (i j : Fin N) :
    restrictEquilibrium P S i j ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hij : i = j
  · subst hij; rw [restrictEquilibrium_diag]; exact ⟨zero_le_one, le_rfl⟩
  · by_cases hS : i ∈ S ∧ j ∈ S
    · rw [restrictEquilibrium_of_mem P S hij hS.1 hS.2]; exact hP_mem i j
    · rw [restrictEquilibrium_of_not_mem P S hij hS]; exact ⟨le_rfl, zero_le_one⟩

/-- `S : Set (Fin N)` is a **weakly connected component** of `W` if it is the `WeaklyConnected W`
equivalence class of some vertex `i : Fin N`. -/
def IsWeaklyConnectedComponent {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N)) : Prop :=
  ∃ i : Fin N, S = { j : Fin N | WeaklyConnected W i j }

/-- Definitional expansion of `IsWeaklyConnectedComponent`. -/
theorem isWeaklyConnectedComponent_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N)) :
    IsWeaklyConnectedComponent W S = ∃ i : Fin N, S = { j : Fin N | WeaklyConnected W i j } :=
  rfl

/-- Characterization of `IsWeaklyConnectedComponent`. -/
@[grind =]
theorem isWeaklyConnectedComponent_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (S : Set (Fin N)) :
    IsWeaklyConnectedComponent W S ↔ ∃ i : Fin N, S = { j : Fin N | WeaklyConnected W i j } :=
  Iff.rfl

/-- Every weakly connected component is nonempty. -/
theorem IsWeaklyConnectedComponent.nonempty {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {S : Set (Fin N)} (hS : IsWeaklyConnectedComponent W S) : S.Nonempty := by
  obtain ⟨i, rfl⟩ := hS
  exact ⟨i, weaklyConnected_refl W i⟩

/-- Membership in a weakly connected component is closed under `WeaklyConnected W`. -/
theorem IsWeaklyConnectedComponent.mem_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {S : Set (Fin N)} (hS : IsWeaklyConnectedComponent W S) {u v : Fin N} (hu : u ∈ S) :
    v ∈ S ↔ WeaklyConnected W u v := by
  obtain ⟨i, rfl⟩ := hS
  change WeaklyConnected W i v ↔ WeaklyConnected W u v
  exact ⟨fun hiv ↦ weaklyConnected_trans W (weaklyConnected_symm W hu) hiv,
    fun huv ↦ weaklyConnected_trans W hu huv⟩

/-- **Maximum-principle vanishing across distinct species complexes**: at any proximity equilibrium
with `μ > 0` and nonnegative rates, pairs `(u, v)` in distinct weakly connected components of
`dualMigrationGraph M h P` satisfy `P u v = 0`. -/
theorem eq_zero_of_not_weaklyConnected {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ} (hμ : 0 < μ)
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {u v : Fin N} (hnot : ¬ WeaklyConnected (dualMigrationGraph M h P) u v) :
    P u v = 0 := by
  classical
  let W := dualMigrationGraph M h P
  by_contra hne
  have hpos : 0 < P u v := lt_of_le_of_ne (hP_mem u v).1 (Ne.symm hne)
  let S_bad : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ ¬ WeaklyConnected W p.1 p.2 ∧ 0 < P p.1 p.2
  have hS_ne : S_bad.Nonempty := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hpos⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := Finset.exists_max_image S_bad (fun p ↦ P p.1 p.2) hS_ne
  obtain ⟨hab_not, hab_pos⟩ := (Finset.mem_filter.mp hab_mem).2
  have hab_ne : a ≠ b := fun h_eq ↦ hab_not (h_eq ▸ weaklyConnected_refl W a)
  have hle_max : ∀ x y : Fin N, ¬ WeaklyConnected W x y → P x y ≤ P a b := by
    intro x y hxy
    by_cases hxy_pos : 0 < P x y
    · exact hab_max (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hxy_pos⟩)
    · exact (not_lt.mp hxy_pos).trans hab_pos.le
  have hdrift := hP.2.2 a b hab_ne
  rw [proximityDrift_eq_sum_sub μ M h P hab_ne] at hdrift
  have hsum_nonpos : ∑ k : Fin N,
      (M k a * h (P k a) * (P k b - P a b) + M k b * h (P k b) * (P k a - P a b)) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ add_nonpos ?_ ?_
    · by_cases hka_pos : 0 < M k a * h (P k a)
      · have hW_ak : 0 < W a k := by
          dsimp only [W]; rw [dualMigrationGraph_apply, hP.2.1 a k]; exact hka_pos
        have hnot_kb : ¬ WeaklyConnected W k b := fun hkb ↦
          hab_not (weaklyConnected_trans W (Relation.EqvGen.rel a k (Or.inl hW_ak)) hkb)
        exact mul_nonpos_of_nonneg_of_nonpos hka_pos.le (sub_nonpos.mpr (hle_max k b hnot_kb))
      · have hka0 : M k a * h (P k a) = 0 :=
          le_antisymm (not_lt.mp hka_pos) (mul_nonneg (hM_nonneg k a) (hh_nonneg _ (hP_mem k a)))
        rw [hka0, zero_mul]
    · by_cases hkb_pos : 0 < M k b * h (P k b)
      · have hW_bk : 0 < W b k := by
          dsimp only [W]; rw [dualMigrationGraph_apply, hP.2.1 b k]; exact hkb_pos
        have hnot_ka : ¬ WeaklyConnected W k a := fun hka ↦
          hab_not (weaklyConnected_symm W
            (weaklyConnected_trans W (Relation.EqvGen.rel b k (Or.inl hW_bk)) hka))
        exact mul_nonpos_of_nonneg_of_nonpos hkb_pos.le (sub_nonpos.mpr (hle_max k a hnot_ka))
      · have hkb0 : M k b * h (P k b) = 0 :=
          le_antisymm (not_lt.mp hkb_pos) (mul_nonneg (hM_nonneg k b) (hh_nonneg _ (hP_mem k b)))
        rw [hkb0, zero_mul]
  linarith [mul_pos (mul_pos two_pos hμ) hab_pos]

/-- Restricting a proximity equilibrium `P` to any weakly connected component `S` of
`dualMigrationGraph M h P` yields a proximity equilibrium `restrictEquilibrium P S` when
`h 0 = 0`. -/
theorem isProximityEquilibrium_restrictEquilibrium {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ} (hh0 : h 0 = 0)
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {S : Set (Fin N)}
    (hS : IsWeaklyConnectedComponent (dualMigrationGraph M h P) S) :
    IsProximityEquilibrium μ M h (restrictEquilibrium P S) := by
  refine ⟨restrictEquilibrium_diag P S, restrictEquilibrium_symm hP.2.1 S, fun i j hij ↦ ?_⟩
  let P_S := restrictEquilibrium P S
  by_cases hmem : i ∈ S ∧ j ∈ S
  · have hPij : P_S i j = P i j := restrictEquilibrium_of_mem P S hij hmem.1 hmem.2
    have hdrift := hP.2.2 i j hij
    rw [proximityDrift_eq_sum_sub μ M h P hij] at hdrift
    rw [proximityDrift_eq_sum_sub μ M h P_S hij, hPij, ← hdrift]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkS : k ∈ S
    · have hki : P_S k i = P k i := by
        dsimp only [P_S]
        by_cases h : k = i
        · subst h; rw [restrictEquilibrium_diag, hP.1]
        · exact restrictEquilibrium_of_mem P S h hkS hmem.1
      have hkj : P_S k j = P k j := by
        dsimp only [P_S]
        by_cases h : k = j
        · subst h; rw [restrictEquilibrium_diag, hP.1]
        · exact restrictEquilibrium_of_mem P S h hkS hmem.2
      rw [hki, hkj]
    · have hki_ne : k ≠ i := fun h ↦ hkS (h ▸ hmem.1)
      have hkj_ne : k ≠ j := fun h ↦ hkS (h ▸ hmem.2)
      have hPS_ki : P_S k i = 0 := restrictEquilibrium_of_not_mem P S hki_ne (fun h ↦ hkS h.1)
      have hPS_kj : P_S k j = 0 := restrictEquilibrium_of_not_mem P S hkj_ne (fun h ↦ hkS h.1)
      have hnot_ik : ¬ WeaklyConnected (dualMigrationGraph M h P) i k :=
        fun hwc ↦ hkS ((hS.mem_iff hmem.1).mpr hwc)
      have hnot_jk : ¬ WeaklyConnected (dualMigrationGraph M h P) j k :=
        fun hwc ↦ hkS ((hS.mem_iff hmem.2).mpr hwc)
      have hMki : M k i * h (P k i) = 0 := by
        have hle : ¬ (0 < dualMigrationGraph M h P i k) :=
          fun hpos ↦ hnot_ik (Relation.EqvGen.rel i k (Or.inl hpos))
        rw [dualMigrationGraph_apply, hP.2.1 i k] at hle
        exact le_antisymm (not_lt.mp hle) (mul_nonneg (hM_nonneg k i) (hh_nonneg _ (hP_mem k i)))
      have hMkj : M k j * h (P k j) = 0 := by
        have hle : ¬ (0 < dualMigrationGraph M h P j k) :=
          fun hpos ↦ hnot_jk (Relation.EqvGen.rel j k (Or.inl hpos))
        rw [dualMigrationGraph_apply, hP.2.1 j k] at hle
        exact le_antisymm (not_lt.mp hle) (mul_nonneg (hM_nonneg k j) (hh_nonneg _ (hP_mem k j)))
      rw [hPS_ki, hPS_kj, hh0, hMki, hMkj]
      ring
  · have hPij : P_S i j = 0 := restrictEquilibrium_of_not_mem P S hij hmem
    rw [proximityDrift_of_ne μ M h P_S hij, hPij, zero_mul, sub_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h1 : M k i * h (P_S k i) * P_S k j = 0 := by
      by_cases hki : k = i
      · subst hki; rw [hPij, mul_zero]
      · by_cases hkS : k ∈ S ∧ i ∈ S
        · have hjS : j ∉ S := fun hj ↦ hmem ⟨hkS.2, hj⟩
          have hkj : k ≠ j := fun h ↦ hjS (h ▸ hkS.1)
          dsimp only [P_S]
          rw [restrictEquilibrium_of_not_mem P S hkj (fun h ↦ hjS h.2), mul_zero]
        · dsimp only [P_S]
          rw [restrictEquilibrium_of_not_mem P S hki hkS, hh0, mul_zero, zero_mul]
    have h2 : M k j * h (P_S k j) * P_S k i = 0 := by
      by_cases hkj : k = j
      · dsimp only [P_S] at hPij ⊢
        rw [hkj, restrictEquilibrium_symm hP.2.1 S j i, hPij, mul_zero]
      · by_cases hkS : k ∈ S ∧ j ∈ S
        · have hiS : i ∉ S := fun hi ↦ hmem ⟨hi, hkS.2⟩
          have hki : k ≠ i := fun h ↦ hiS (h ▸ hkS.1)
          dsimp only [P_S]
          rw [restrictEquilibrium_of_not_mem P S hki (fun h ↦ hiS h.2), mul_zero]
        · dsimp only [P_S]
          rw [restrictEquilibrium_of_not_mem P S hkj hkS, hh0, mul_zero, zero_mul]
    rw [h1, h2, add_zero]

private lemma pairJacobian_eq_zero_of_same_to_diff {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h h' : ℝ → ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hμ : 0 < μ)
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {e₁ e₂ : SymPair N} (h₁ : WeaklyConnected (dualMigrationGraph M h P) e₁.1.1 e₁.1.2)
    (h₂ : ¬ WeaklyConnected (dualMigrationGraph M h P) e₂.1.1 e₂.1.2) :
    pairJacobian μ M h h' P e₁ e₂ = 0 := by
  let W := dualMigrationGraph M h P
  have hne : e₁ ≠ e₂ := fun heq ↦ h₂ (heq ▸ h₁)
  rw [pairJacobian_of_ne_eq_sum μ M h h' P hne]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hvanish : ∀ (u v : Fin N) (hku : k.1 ≠ u), WeaklyConnected W u v →
      (if mkSymPair k.1 u hku = e₂ then
        M k.1 u * h' (P k.1 u) * (P k.1 v - P e₁.1.1 e₁.1.2) + M k.1 v * h (P k.1 v)
      else 0) = 0 := by
    intro u v hku huv
    split_ifs with heq
    · have huk : ¬ WeaklyConnected W u k.1 := by
        intro huk
        rcases (mkSymPair_eq_iff k.1 u hku e₂).mp heq with ⟨hk1, hu1⟩ | ⟨hk2, hu2⟩
        · exact h₂ (weaklyConnected_symm W (hk1 ▸ hu1 ▸ huk))
        · exact h₂ (hk2 ▸ hu2 ▸ huk)
      have hvk : ¬ WeaklyConnected W v k.1 := fun hvk ↦ huk (weaklyConnected_trans W huv hvk)
      have hPku : P k.1 u = 0 := eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP
        (fun h_ku ↦ huk (weaklyConnected_symm W h_ku))
      have hPkv : P k.1 v = 0 := eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP
        (fun h_kv ↦ hvk (weaklyConnected_symm W h_kv))
      rw [hPku, hPkv, hh'0, hh0]; ring
    · rfl
  rw [hvanish e₁.1.1 e₁.1.2 _ h₁, hvanish e₁.1.2 e₁.1.1 _ (weaklyConnected_symm W h₁), add_zero]

private lemma pairJacobian_eq_zero_of_diff_to_same {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h h' : ℝ → ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hμ : 0 < μ)
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {e₁ e₂ : SymPair N} (h₁ : ¬ WeaklyConnected (dualMigrationGraph M h P) e₁.1.1 e₁.1.2)
    (h₂ : WeaklyConnected (dualMigrationGraph M h P) e₂.1.1 e₂.1.2) :
    pairJacobian μ M h h' P e₁ e₂ = 0 := by
  let W := dualMigrationGraph M h P
  have hne : e₁ ≠ e₂ := fun heq ↦ h₁ (heq ▸ h₂)
  rw [pairJacobian_of_ne_eq_sum μ M h h' P hne]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hPji : P e₁.1.2 e₁.1.1 = P e₁.1.1 e₁.1.2 := hP.2.1 e₁.1.2 e₁.1.1
  have hvanish : ∀ (u v : Fin N) (hku : k.1 ≠ u), ¬ WeaklyConnected W u v →
      (if mkSymPair k.1 u hku = e₂ then
        M k.1 u * h' (P k.1 u) * (P k.1 v - P u v) + M k.1 v * h (P k.1 v) else 0) = 0 := by
    intro u v hku huv
    split_ifs with heq
    · have huk : WeaklyConnected W u k.1 := by
        rcases (mkSymPair_eq_iff k.1 u hku e₂).mp heq with ⟨hk1, hu1⟩ | ⟨hk2, hu2⟩
        · exact weaklyConnected_symm W (hk1 ▸ hu1 ▸ h₂)
        · exact hk2 ▸ hu2 ▸ h₂
      have hkv : ¬ WeaklyConnected W k.1 v := fun hkv ↦ huv (weaklyConnected_trans W huk hkv)
      have hPkv : P k.1 v = 0 := eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP hkv
      have hPuv : P u v = 0 := eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP huv
      rw [hPkv, hPuv, hh0]; ring
    · rfl
  have h1 := hvanish e₁.1.1 e₁.1.2 (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 h₁
  have h2 := hvanish e₁.1.2 e₁.1.1 (Finset.mem_erase.mp k.2).1
    (fun h ↦ h₁ (weaklyConnected_symm W h))
  rw [hPji] at h2
  rw [h1, h2, add_zero]

private lemma pairJacobian_restrict_eq_zero_of_in_to_out {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ) (P : Matrix (Fin N) (Fin N) ℝ)
    (S : Set (Fin N)) (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    {e₁ e₂ : SymPair N} (h₁ : e₁.1.1 ∈ S ∧ e₁.1.2 ∈ S) (h₂ : ¬ (e₂.1.1 ∈ S ∧ e₂.1.2 ∈ S)) :
    pairJacobian μ M h h' (restrictEquilibrium P S) e₁ e₂ = 0 := by
  let P_S := restrictEquilibrium P S
  have hne : e₁ ≠ e₂ := fun heq ↦ h₂ (heq ▸ h₁)
  rw [pairJacobian_of_ne_eq_sum μ M h h' P_S hne]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hvanish : ∀ (u v : Fin N) (hku : k.1 ≠ u), u ∈ S → v ∈ S →
      (if mkSymPair k.1 u hku = e₂ then
        M k.1 u * h' (P_S k.1 u) * (P_S k.1 v - P_S e₁.1.1 e₁.1.2) +
          M k.1 v * h (P_S k.1 v) else 0) = 0 := by
    intro u v hku hu hv
    split_ifs with heq
    · have hkS : k.1 ∉ S := by
        intro hk
        rcases (mkSymPair_eq_iff k.1 u hku e₂).mp heq with ⟨hk1, hu1⟩ | ⟨hk2, hu2⟩
        · exact h₂ ⟨hk1 ▸ hk, hu1 ▸ hu⟩
        · exact h₂ ⟨hu2 ▸ hu, hk2 ▸ hk⟩
      have hkv : k.1 ≠ v := fun h_eq ↦ hkS (h_eq ▸ hv)
      dsimp only [P_S]
      rw [restrictEquilibrium_of_not_mem P S hku (fun h ↦ hkS h.1),
        restrictEquilibrium_of_not_mem P S hkv (fun h ↦ hkS h.1), hh'0, hh0]; ring
    · rfl
  rw [hvanish e₁.1.1 e₁.1.2 _ h₁.1 h₁.2, hvanish e₁.1.2 e₁.1.1 _ h₁.2 h₁.1, add_zero]

private lemma pairJacobian_restrict_eq_on_comp {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h h' : ℝ → ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hh0 : h 0 = 0)
    (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    {S : Set (Fin N)}
    (hS : IsWeaklyConnectedComponent (dualMigrationGraph M h P) S)
    {e₁ e₂ : SymPair N} (h₁ : e₁.1.1 ∈ S ∧ e₁.1.2 ∈ S) (h₂ : e₂.1.1 ∈ S ∧ e₂.1.2 ∈ S) :
    pairJacobian μ M h h' (restrictEquilibrium P S) e₁ e₂ = pairJacobian μ M h h' P e₁ e₂ := by
  let P_S := restrictEquilibrium P S
  have hagree : ∀ u v : Fin N, u ∈ S → v ∈ S →
      restrictEquilibrium P S u v = P u v := by
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; rw [restrictEquilibrium_diag, hP.1]
    · exact restrictEquilibrium_of_mem P S huv hu hv
  by_cases heq : e₁ = e₂
  · subst heq
    rw [pairJacobian_diag, pairJacobian_diag, hagree e₁.1.1 e₁.1.2 h₁.1 h₁.2]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkS : k ∈ S
    · rw [hagree k e₁.1.1 hkS h₁.1, hagree k e₁.1.2 hkS h₁.2]
    · have hki : k ≠ e₁.1.1 := fun h_eq ↦ hkS (h_eq ▸ h₁.1)
      have hkj : k ≠ e₁.1.2 := fun h_eq ↦ hkS (h_eq ▸ h₁.2)
      rw [restrictEquilibrium_of_not_mem P S hki (fun h ↦ hkS h.1),
        restrictEquilibrium_of_not_mem P S hkj (fun h ↦ hkS h.1), hh0]
      have hnot_ik : ¬ WeaklyConnected (dualMigrationGraph M h P) e₁.1.1 k :=
        fun hwc ↦ hkS ((hS.mem_iff h₁.1).mpr hwc)
      have hnot_jk : ¬ WeaklyConnected (dualMigrationGraph M h P) e₁.1.2 k :=
        fun hwc ↦ hkS ((hS.mem_iff h₁.2).mpr hwc)
      have hMki : M k e₁.1.1 * h (P k e₁.1.1) = 0 := by
        have hle : ¬ (0 < dualMigrationGraph M h P e₁.1.1 k) :=
          fun hpos ↦ hnot_ik (Relation.EqvGen.rel e₁.1.1 k (Or.inl hpos))
        rw [dualMigrationGraph_apply, hP.2.1 e₁.1.1 k] at hle
        exact le_antisymm (not_lt.mp hle)
          (mul_nonneg (hM_nonneg k e₁.1.1) (hh_nonneg _ (hP_mem k e₁.1.1)))
      have hMkj : M k e₁.1.2 * h (P k e₁.1.2) = 0 := by
        have hle : ¬ (0 < dualMigrationGraph M h P e₁.1.2 k) :=
          fun hpos ↦ hnot_jk (Relation.EqvGen.rel e₁.1.2 k (Or.inl hpos))
        rw [dualMigrationGraph_apply, hP.2.1 e₁.1.2 k] at hle
        exact le_antisymm (not_lt.mp hle)
          (mul_nonneg (hM_nonneg k e₁.1.2) (hh_nonneg _ (hP_mem k e₁.1.2)))
      rw [hMki, hMkj]; ring
  · rw [pairJacobian_of_ne_eq_sum μ M h h' P_S heq, pairJacobian_of_ne_eq_sum μ M h h' P heq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ (u v : Fin N) (hku : k.1 ≠ u), u ∈ S → v ∈ S →
        (if mkSymPair k.1 u hku = e₂ then
          M k.1 u * h' (P_S k.1 u) * (P_S k.1 v - P_S u v) + M k.1 v * h (P_S k.1 v) else 0) =
        (if mkSymPair k.1 u hku = e₂ then
          M k.1 u * h' (P k.1 u) * (P k.1 v - P u v) + M k.1 v * h (P k.1 v) else 0) := by
      intro u v hku hu hv
      split_ifs with heq₂
      · have hkS : k.1 ∈ S := by
          rcases (mkSymPair_eq_iff k.1 u hku e₂).mp heq₂ with ⟨hk1, _⟩ | ⟨hk2, _⟩
          · exact hk1 ▸ h₂.1
          · exact hk2 ▸ h₂.2
        dsimp only [P_S]
        rw [hagree k.1 u hkS hu, hagree k.1 v hkS hv, hagree u v hu hv]
      · rfl
    have ht1 := hterm e₁.1.1 e₁.1.2 (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 h₁.1 h₁.2
    have ht2 := hterm e₁.1.2 e₁.1.1 (Finset.mem_erase.mp k.2).1 h₁.2 h₁.1
    dsimp only [P_S] at ht2
    rw [restrictEquilibrium_symm hP.2.1 S e₁.1.2 e₁.1.1, hP.2.1 e₁.1.2 e₁.1.1] at ht2
    rw [ht1, ht2]

private lemma pairJacobian_row_margin_of_zero_endpoints {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ) (P : Matrix (Fin N) (Fin N) ℝ)
    (hμ : 0 < μ) (hM_nonneg : ∀ a b, 0 ≤ M a b) (hh'0 : h' 0 = 0)
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1)
    {s : Finset (SymPair N)} {e₁ : SymPair N}
    (hPij : P e₁.1.1 e₁.1.2 = 0)
    (hzero_i : ∀ (k : Fin N) (hki : k ≠ e₁.1.1), k ≠ e₁.1.2 →
      mkSymPair k e₁.1.1 hki ∈ s → P k e₁.1.1 = 0)
    (hzero_j : ∀ (k : Fin N) (hkj : k ≠ e₁.1.2), k ≠ e₁.1.1 →
      mkSymPair k e₁.1.2 hkj ∈ s → P k e₁.1.2 = 0) :
    pairJacobian μ M h h' P e₁ e₁ +
      ∑ e₂ ∈ s.erase e₁, |pairJacobian μ M h h' P e₁ e₂| < 0 := by
  classical
  set i := e₁.1.1
  set j := e₁.1.2
  set S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hdiag : pairJacobian μ M h h' P e₁ e₁ =
      - ((∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) + 2 * μ) := by
    rw [pairJacobian_diag, hPij, hh'0]; ring
  have hoff_le : ∑ e₂ ∈ s.erase e₁, |pairJacobian μ M h h' P e₁ e₂| ≤
      ∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j)) := by
    have hpt : ∀ e₂ ∈ s.erase e₁, |pairJacobian μ M h h' P e₁ e₂| ≤
        ∑ k ∈ S.attach,
          ((if mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
              M k.1 j * h (P k.1 j) else 0) +
           (if mkSymPair k.1 j (Finset.mem_erase.mp k.2).1 = e₂ then
              M k.1 i * h (P k.1 i) else 0)) := by
      intro e₂ he₂
      have hne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂).1.symm
      have he₂_s : e₂ ∈ s := Finset.mem_of_mem_erase he₂
      rw [pairJacobian_of_ne_eq_sum μ M h h' P hne]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hkj := (Finset.mem_erase.mp k.2).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs with h1
        · have h1' : mkSymPair k.1 i hki = e₂ := h1
          have hPki : P k.1 i = 0 := hzero_i k.1 hki hkj (h1' ▸ he₂_s)
          rw [hPki, hh'0, mul_zero, zero_mul, zero_add,
            abs_of_nonneg (mul_nonneg (hM_nonneg k.1 j) (hh_nonneg _ (hP_mem k.1 j)))]
        · rw [abs_zero]
      · split_ifs with h2
        · have h2' : mkSymPair k.1 j hkj = e₂ := h2
          have hPkj : P k.1 j = 0 := hzero_j k.1 hkj hki (h2' ▸ he₂_s)
          rw [hPkj, hh'0, mul_zero, zero_mul, zero_add,
            abs_of_nonneg (mul_nonneg (hM_nonneg k.1 i) (hh_nonneg _ (hP_mem k.1 i)))]
        · rw [abs_zero]
    calc ∑ e₂ ∈ s.erase e₁, |pairJacobian μ M h h' P e₁ e₂|
        ≤ ∑ e₂ ∈ s.erase e₁, ∑ k ∈ S.attach,
            ((if mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
                M k.1 j * h (P k.1 j) else 0) +
             (if mkSymPair k.1 j (Finset.mem_erase.mp k.2).1 = e₂ then
                M k.1 i * h (P k.1 i) else 0)) := Finset.sum_le_sum hpt
      _ = ∑ k ∈ S.attach, ∑ e₂ ∈ s.erase e₁,
            ((if mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
                M k.1 j * h (P k.1 j) else 0) +
             (if mkSymPair k.1 j (Finset.mem_erase.mp k.2).1 = e₂ then
                M k.1 i * h (P k.1 i) else 0)) := Finset.sum_comm
      _ ≤ ∑ k ∈ S.attach, (M k.1 j * h (P k.1 j) + M k.1 i * h (P k.1 i)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · by_cases hmem :
                mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 ∈ s.erase e₁
            · rw [Finset.sum_ite_eq (s.erase e₁) _, ite_eq_left hmem]
            · rw [Finset.sum_ite_eq (s.erase e₁) _, ite_eq_right hmem]
              exact mul_nonneg (hM_nonneg k.1 j) (hh_nonneg _ (hP_mem k.1 j))
          · by_cases hmem : mkSymPair k.1 j (Finset.mem_erase.mp k.2).1 ∈ s.erase e₁
            · rw [Finset.sum_ite_eq (s.erase e₁) _, ite_eq_left hmem]
            · rw [Finset.sum_ite_eq (s.erase e₁) _, ite_eq_right hmem]
              exact mul_nonneg (hM_nonneg k.1 i) (hh_nonneg _ (hP_mem k.1 i))
      _ = ∑ k ∈ S, (M k i * h (P k i) + M k j * h (P k j)) := by
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun k _ ↦ add_comm _ _
      _ ≤ ∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun k _ _ ↦ ?_)
          exact add_nonneg
            (mul_nonneg (hM_nonneg k i) (hh_nonneg _ (hP_mem k i)))
            (mul_nonneg (hM_nonneg k j) (hh_nonneg _ (hP_mem k j)))
  linarith

private lemma charpoly_eq_mul_toSquareBlockProp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    (h : ∀ i j, p i → ¬ p j → A i j = 0) :
    A.charpoly =
      (A.toSquareBlockProp p).charpoly * (A.toSquareBlockProp fun i ↦ ¬ p i).charpoly := by
  rw [← Matrix.charpoly_reindex (Equiv.sumCompl p).symm A]
  have hblocks : A.reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm =
      Matrix.fromBlocks (A.toSquareBlockProp p) 0
        (A.toBlock (fun i ↦ ¬ p i) p) (A.toSquareBlockProp fun i ↦ ¬ p i) := by
    ext (i | i) (j | j)
    · rfl
    · exact h i.1 j.1 i.2 j.2
    · rfl
    · rfl
  rw [hblocks, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma isHurwitzStable_iff_toSquareBlockProp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    (h : ∀ i j, p i → ¬ p j → A i j = 0) :
    A.IsHurwitzStable ↔
      (A.toSquareBlockProp p).IsHurwitzStable ∧
      (A.toSquareBlockProp fun i ↦ ¬ p i).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, charpoly_eq_mul_toSquareBlockProp A p h,
    map_mul, mul_eq_zero]
  exact ⟨fun hall ↦ ⟨fun z hz ↦ hall z (Or.inl hz), fun z hz ↦ hall z (Or.inr hz)⟩,
    fun ⟨h1, h2⟩ z hz ↦ hz.elim (h1 z) (h2 z)⟩

private lemma isHurwitzStable_iff_forall_toSquareBlock {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] (A : Matrix ι ι ℝ) (b : ι → α)
    (hbt : A.BlockTriangular b) :
    A.IsHurwitzStable ↔
      ∀ a ∈ Finset.univ.image b, (A.toSquareBlock b a).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, hbt.charpoly, map_prod, Finset.prod_eq_zero_iff]
  exact ⟨fun hall a ha z hz ↦ hall z ⟨a, ha, hz⟩,
    fun hall z ⟨a, ha, hz⟩ ↦ hall a ha z hz⟩

private lemma isHurwitzStable_toSquareBlockProp_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, p i ↔ q i) :
    (A.toSquareBlockProp p).IsHurwitzStable ↔ (A.toSquareBlockProp q).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff]
  have hchar : (A.toSquareBlockProp p).charpoly = (A.toSquareBlockProp q).charpoly := by
    rw [← Matrix.charpoly_reindex (Equiv.subtypeEquivRight hpq) (A.toSquareBlockProp p)]
    rfl
  rw [hchar]

private lemma offDiagRowSum_toSquareBlockProp_filter {N : ℕ} (A : Matrix (SymPair N) (SymPair N) ℝ)
    (p : SymPair N → Prop) [DecidablePred p] (e : { e' : SymPair N // p e' }) :
    (A.toSquareBlockProp p).offDiagRowSum e =
      ∑ e₂ ∈ (Finset.univ.filter p).erase e.1, |A e.1 e₂| := by
  rw [Matrix.offDiagRowSum_def]
  refine Finset.sum_bij (fun z _ ↦ z.1)
    (fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (Subtype.ext h),
       Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2⟩⟩)
    (fun a _ b _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩)
    (fun z _ ↦ Real.norm_eq_abs _)

/-- **Block-diagonal stability decomposition across species complexes**: under standing
nonnegativity, `0 < μ`, and `h 0 = h' 0 = 0`, the full Jacobian `pairJacobian μ M h h' P` at a
proximity equilibrium `P` is Hurwitz stable if and only if for every weakly connected component `S`
of `dualMigrationGraph M h P`, the component-restricted Jacobian
`pairJacobian μ M h h' (restrictEquilibrium P S)` is Hurwitz stable. -/
theorem isHurwitzStable_pairJacobian_iff_forall_component {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h h' : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hμ : 0 < μ) (hM_nonneg : ∀ a b, 0 ≤ M a b)
    (hh0 : h 0 = 0) (hh'0 : h' 0 = 0) (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P) :
    (pairJacobian μ M h h' P).IsHurwitzStable ↔
      ∀ S : Set (Fin N),
        IsWeaklyConnectedComponent (dualMigrationGraph M h P) S →
        (pairJacobian μ M h h' (restrictEquilibrium P S)).IsHurwitzStable := by
  classical
  let W := dualMigrationGraph M h P
  let J := pairJacobian μ M h h' P
  let compFinset : Fin N → Finset (Fin N) :=
    fun i ↦ Finset.univ.filter (fun j ↦ WeaklyConnected W i j)
  have hcomp_ne : ∀ i : Fin N, (compFinset i).Nonempty :=
    fun i ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, weaklyConnected_refl W i⟩⟩
  let rep : Fin N → Fin N := fun i ↦ (compFinset i).min' (hcomp_ne i)
  have hrep_wc : ∀ i : Fin N, WeaklyConnected W i (rep i) :=
    fun i ↦ (Finset.mem_filter.mp (Finset.min'_mem (compFinset i) (hcomp_ne i))).2
  have hrep_eq : ∀ i j : Fin N, WeaklyConnected W i j → rep i = rep j := by
    intro i j hij
    have hset : compFinset i = compFinset j := by
      ext k
      simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hik ↦ weaklyConnected_trans W (weaklyConnected_symm W hij) hik,
        fun hjk ↦ weaklyConnected_trans W hij hjk⟩
    simp only [rep, hset]
  let blockIdx : SymPair N → Fin (N + 1) :=
    fun e ↦ if WeaklyConnected W e.1.1 e.1.2 then Fin.succ (rep e.1.1) else 0
  have hbt : J.BlockTriangular blockIdx := by
    intro e₁ e₂ hlt
    by_cases h₁ : WeaklyConnected W e₁.1.1 e₁.1.2
    · by_cases h₂ : WeaklyConnected W e₂.1.1 e₂.1.2
      · have hne_rep : rep e₁.1.1 ≠ rep e₂.1.1 := by
          intro heq
          dsimp only [blockIdx] at hlt
          rw [ite_eq_left h₁, ite_eq_left h₂, heq] at hlt
          exact lt_irrefl _ hlt
        have hnot_11 : ¬ WeaklyConnected W e₁.1.1 e₂.1.1 :=
          fun hwc ↦ hne_rep (hrep_eq _ _ hwc)
        refine pairJacobian_of_disjoint μ M h h' P ?_ ?_ ?_ ?_
        · intro h_eq; exact hnot_11 (h_eq ▸ weaklyConnected_refl W _)
        · intro h_eq; exact hnot_11 (weaklyConnected_symm W (h_eq ▸ h₂))
        · intro h_eq; exact hnot_11 (h_eq ▸ h₁)
        · intro h_eq
          exact hnot_11 (weaklyConnected_trans W h₁ (weaklyConnected_symm W (h_eq ▸ h₂)))
      · exact pairJacobian_eq_zero_of_same_to_diff μ M h h' hμ hM_nonneg hh0 hh'0 hh_nonneg
          hP_mem hP h₁ h₂
    · dsimp only [blockIdx] at hlt
      rw [ite_eq_right h₁] at hlt
      exact absurd hlt (Fin.not_lt_zero _)
  have hdiff_stable : (J.toSquareBlock blockIdx 0).IsHurwitzStable := by
    change (J.toSquareBlockProp fun e ↦ blockIdx e = 0).IsHurwitzStable
    rw [isHurwitzStable_toSquareBlockProp_congr J (q := fun e ↦ ¬ WeaklyConnected W e.1.1 e.1.2)
      (fun e ↦ by
        dsimp only [blockIdx]
        split_ifs with hwc
        · exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero _), fun h ↦ absurd hwc h⟩
        · exact ⟨fun _ ↦ hwc, fun _ ↦ rfl⟩)]
    refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun e ↦ ?_
    rw [offDiagRowSum_toSquareBlockProp_filter]
    refine pairJacobian_row_margin_of_zero_endpoints μ M h h' P hμ hM_nonneg hh'0 hh_nonneg
      hP_mem
      (eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP e.2)
      (fun k hki _ hmem ↦ ?_) (fun k hkj _ hmem ↦ ?_)
    · have hnot := (Finset.mem_filter.mp hmem).2
      refine eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP ?_
      intro hwc
      rcases (mkSymPair_eq_iff k e.1.1.1 hki (mkSymPair k e.1.1.1 hki)).mp rfl with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2] at hnot; exact hnot hwc
      · rw [← h1, ← h2] at hnot; exact hnot (weaklyConnected_symm W hwc)
    · have hnot := (Finset.mem_filter.mp hmem).2
      refine eq_zero_of_not_weaklyConnected hμ hM_nonneg hh_nonneg hP_mem hP ?_
      intro hwc
      rcases (mkSymPair_eq_iff k e.1.1.2 hkj (mkSymPair k e.1.1.2 hkj)).mp rfl with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2] at hnot; exact hnot hwc
      · rw [← h1, ← h2] at hnot; exact hnot (weaklyConnected_symm W hwc)
  have hcomp_iff : ∀ S : Set (Fin N),
      IsWeaklyConnectedComponent W S →
      ((pairJacobian μ M h h' (restrictEquilibrium P S)).IsHurwitzStable ↔
        (J.toSquareBlockProp fun e ↦ e.1.1 ∈ S ∧ e.1.2 ∈ S).IsHurwitzStable) := by
    intro S hS
    let J_S := pairJacobian μ M h h' (restrictEquilibrium P S)
    let p_S : SymPair N → Prop := fun e ↦ e.1.1 ∈ S ∧ e.1.2 ∈ S
    rw [isHurwitzStable_iff_toSquareBlockProp J_S p_S
      (fun e₁ e₂ h₁ h₂ ↦ pairJacobian_restrict_eq_zero_of_in_to_out μ M h h' P S hh0 hh'0 h₁ h₂)]
    have h_in : J_S.toSquareBlockProp p_S = J.toSquareBlockProp p_S := by
      ext e₁ e₂
      exact pairJacobian_restrict_eq_on_comp μ M h h' hh0 hM_nonneg hh_nonneg hP_mem hP hS
        e₁.2 e₂.2
    have h_out : (J_S.toSquareBlockProp fun e ↦ ¬ p_S e).IsHurwitzStable := by
      refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun e ↦ ?_
      rw [offDiagRowSum_toSquareBlockProp_filter]
      refine pairJacobian_row_margin_of_zero_endpoints μ M h h' (restrictEquilibrium P S) hμ
        hM_nonneg hh'0 hh_nonneg (restrictEquilibrium_mem_Icc hP_mem S)
        (restrictEquilibrium_of_not_mem P S e.1.2.ne e.2)
        (fun k hki _ hmem ↦ ?_) (fun k hkj _ hmem ↦ ?_)
      · refine restrictEquilibrium_of_not_mem P S hki (fun ⟨hk, hi⟩ ↦ ?_)
        have hnot : ¬ p_S (mkSymPair k e.1.1.1 hki) := (Finset.mem_filter.mp hmem).2
        dsimp only [p_S] at hnot
        rcases (mkSymPair_eq_iff k e.1.1.1 hki (mkSymPair k e.1.1.1 hki)).mp rfl with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2] at hnot; exact hnot ⟨hk, hi⟩
        · rw [← h1, ← h2] at hnot; exact hnot ⟨hi, hk⟩
      · refine restrictEquilibrium_of_not_mem P S hkj (fun ⟨hk, hj⟩ ↦ ?_)
        have hnot : ¬ p_S (mkSymPair k e.1.1.2 hkj) := (Finset.mem_filter.mp hmem).2
        dsimp only [p_S] at hnot
        rcases (mkSymPair_eq_iff k e.1.1.2 hkj (mkSymPair k e.1.1.2 hkj)).mp rfl with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2] at hnot; exact hnot ⟨hk, hj⟩
        · rw [← h1, ← h2] at hnot; exact hnot ⟨hj, hk⟩
    rw [h_in]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, h_out⟩⟩
  rw [isHurwitzStable_iff_forall_toSquareBlock J blockIdx hbt]
  constructor
  · intro hall S hS
    rw [hcomp_iff S hS]
    by_cases h_nonempty : ∃ e : SymPair N, e.1.1 ∈ S ∧ e.1.2 ∈ S
    · obtain ⟨e₀, he₀⟩ := h_nonempty
      have hwc₀ : WeaklyConnected W e₀.1.1 e₀.1.2 :=
        weaklyConnected_trans W (weaklyConnected_symm W ((hS.mem_iff he₀.1).mp he₀.1))
          ((hS.mem_iff he₀.1).mp he₀.2)
      have ha_mem : Fin.succ (rep e₀.1.1) ∈ Finset.univ.image blockIdx := by
        refine Finset.mem_image.mpr ⟨e₀, Finset.mem_univ e₀, ?_⟩
        dsimp only [blockIdx]
        exact ite_eq_left hwc₀
      have hpq : ∀ e : SymPair N,
          blockIdx e = Fin.succ (rep e₀.1.1) ↔ e.1.1 ∈ S ∧ e.1.2 ∈ S := by
        intro e
        dsimp only [blockIdx]
        split_ifs with hwc
        · constructor
          · intro hsucc
            have hreq : rep e.1.1 = rep e₀.1.1 := Fin.succ_injective _ hsucc
            have hw1 : WeaklyConnected W e₀.1.1 e.1.1 :=
              weaklyConnected_symm W
                (weaklyConnected_trans W (hreq ▸ hrep_wc e.1.1)
                  (weaklyConnected_symm W (hrep_wc e₀.1.1)))
            exact ⟨(hS.mem_iff he₀.1).mpr hw1,
              (hS.mem_iff he₀.1).mpr (weaklyConnected_trans W hw1 hwc)⟩
          · rintro ⟨h1, _⟩
            exact congrArg Fin.succ (hrep_eq e₀.1.1 e.1.1 ((hS.mem_iff he₀.1).mp h1)).symm
        · exact ⟨fun h ↦ absurd h.symm (Fin.succ_ne_zero _), fun ⟨h1, h2⟩ ↦ absurd
            (weaklyConnected_trans W (weaklyConnected_symm W ((hS.mem_iff he₀.1).mp h1))
              ((hS.mem_iff he₀.1).mp h2)) hwc⟩
      exact (isHurwitzStable_toSquareBlockProp_congr J hpq).mp (hall _ ha_mem)
    · push Not at h_nonempty
      simp only [Matrix.isHurwitzStable_iff]
      intro z hz
      have hempty : IsEmpty { e : SymPair N // e.1.1 ∈ S ∧ e.1.2 ∈ S } :=
        ⟨fun e ↦ h_nonempty e.1 e.2.1 e.2.2⟩
      rw [@Matrix.charpoly_isEmpty _ _ _ _ _ hempty, map_one] at hz
      exact absurd hz one_ne_zero
  · intro hall a ha
    rcases Finset.mem_image.mp ha with ⟨e₀, _, rfl⟩
    by_cases hwc₀ : WeaklyConnected W e₀.1.1 e₀.1.2
    · have hb : blockIdx e₀ = Fin.succ (rep e₀.1.1) := ite_eq_left hwc₀
      rw [hb]
      let S : Set (Fin N) := { j : Fin N | WeaklyConnected W e₀.1.1 j }
      have hS : IsWeaklyConnectedComponent W S := ⟨e₀.1.1, rfl⟩
      have hpq : ∀ e : SymPair N,
          blockIdx e = Fin.succ (rep e₀.1.1) ↔ e.1.1 ∈ S ∧ e.1.2 ∈ S := by
        intro e
        dsimp only [blockIdx]
        split_ifs with hwc
        · constructor
          · intro hsucc
            have hreq : rep e.1.1 = rep e₀.1.1 := Fin.succ_injective _ hsucc
            have hw1 : WeaklyConnected W e₀.1.1 e.1.1 :=
              weaklyConnected_symm W
                (weaklyConnected_trans W (hreq ▸ hrep_wc e.1.1)
                  (weaklyConnected_symm W (hrep_wc e₀.1.1)))
            exact ⟨hw1, weaklyConnected_trans W hw1 hwc⟩
          · rintro ⟨h1, _⟩
            exact congrArg Fin.succ (hrep_eq e₀.1.1 e.1.1 h1).symm
        · exact ⟨fun h ↦ absurd h.symm (Fin.succ_ne_zero _), fun ⟨h1, h2⟩ ↦ absurd
            (weaklyConnected_trans W (weaklyConnected_symm W h1) h2) hwc⟩
      exact (isHurwitzStable_toSquareBlockProp_congr J hpq).mpr
        ((hcomp_iff S hS).mp (hall S hS))
    · have hb : blockIdx e₀ = 0 := ite_eq_right hwc₀
      rw [hb]
      exact hdiff_stable

/-- **Componentwise local exponential stability for the nonlinear proximity ODE**: if `h` is `C¹`
with `h 0 = 0` and `deriv h 0 = 0`, and for every weakly connected component `S` of
`dualMigrationGraph M h P` the restricted Jacobian
`pairJacobian μ M h (deriv h) (restrictEquilibrium P S)` is Hurwitz stable, then `matrixToPair P`
is locally exponentially stable for `pairDrift μ M h`. -/
theorem exists_ball_localExpDecay_of_forall_component {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hμ : 0 < μ) (hM_diag : ∀ i, M i i = 0) (hM_nonneg : ∀ a b, 0 ≤ M a b)
    (hh_c1 : ContDiff ℝ 1 h) (hh0 : h 0 = 0) (hderiv0 : deriv h 0 = 0)
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1) (hP : IsProximityEquilibrium μ M h P)
    (hcomp : ∀ S : Set (Fin N),
      IsWeaklyConnectedComponent (dualMigrationGraph M h P) S →
      (pairJacobian μ M h (deriv h) (restrictEquilibrium P S)).IsHurwitzStable) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ x : ℝ → SymPair N → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (pairDrift μ M h (x t)) (Set.Ici 0) t) →
        x 0 ∈ Metric.ball (matrixToPair P) r →
        ∀ t ≥ (0 : ℝ), ‖x t - matrixToPair P‖ ≤ C * Real.exp (-c * t) * ‖x 0 - matrixToPair P‖ := by
  have hJ : (pairJacobian μ M h (deriv h) P).IsHurwitzStable :=
    (isHurwitzStable_pairJacobian_iff_forall_component hμ hM_nonneg hh0 hderiv0 hh_nonneg
      hP_mem hP).mpr hcomp
  have hh_deriv : ∀ a b, a ≠ b → HasDerivAt h (deriv h (P a b)) (P a b) :=
    fun a b _ ↦ ((hh_c1.differentiable one_ne_zero) (P a b)).hasDerivAt
  obtain ⟨δ, hδ, K, hK, α, hα, hdecay⟩ :=
    exists_ball_localExpDecay_of_isProximityEquilibrium μ M hM_diag zero_lt_one hP hh_deriv hJ
  refine ⟨δ, hδ.1, K, zero_lt_one.trans_le hK, α, hα, fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  exact (hdecay x hx_cont hx_deriv hx0 t ht).2

end BlockDecomposition

end Papers.arxiv_2503_22784
