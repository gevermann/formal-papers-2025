module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alfredo Marín, Justo
   Puerto, "Exact Matrix Seriation through Mathematical Optimization: Stress and
   Effectiveness-Based Models", arXiv:2506.19821, https://arxiv.org/abs/2506.19821. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2506_19821.EffectivenessDefs
public import Papers.arxiv_2506_19821.HamiltonianPathModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Path Models for Stress and Effectiveness Seriation

Formalization of the Hamiltonian path optimization formulations for matrix seriation under
von Neumann stress, Moore stress (both quadratic and Fortet/McCormick linearized MILP), and
McCormick's Measure of Effectiveness (`heatmaps_arxiv.tex`,
`arXiv:2506.19821`, Sections 3.1–3.3, under standard Lean axioms).

## Main declarations

- **Weighted Hamiltonian walks**: `walkWeight`, `walkWeight_hamiltonianWalkOfPerm`,
  `IsMinHamiltonianWalk`, `IsMaxHamiltonianWalk`.
- **von Neumann stress HPM**: `vnRowWeight`, `vnColWeight`,
  `totalStress_vonNeumann_eq_hpmObjective`, `thm_1_vonNeumann_hpm_equiv`,
  `thm_1_vonNeumann_hamiltonianWalk_equiv`, `minStress_vonNeumann_eq`,
  `minStress_vonNeumann_eq_add_minWalkWeight`, and coordinated square equivalences.
- **Moore stress HPM and MILP linearization**: `mooreDiagWeight`, `totalStress_moore_eq`,
  `mooreHPMObjective`, `IsMooreHPMMinOptimal`, `IsMooreHPMLinFeasible`, `mooreHPMLinObjective`,
  `IsMooreHPMLinMinOptimal`, `isOptimalStressSeriation_moore_iff_mooreHPM`,
  `isOptimalStressSeriation_moore_iff_mooreHPMLin`, `minStress_moore_eq`,
  `minStress_moore_eq_lin`, coordinated square formulations, plus `literalMooreHPMObjective`
  and `altMooreHPMObjective`.
- **Measure of Effectiveness HPM**: `meRowWeight`, `meColWeight`,
  `measureOfEffectiveness_reorderMatrix_eq_hpmObjective`,
  `thm_2_measureOfEffectiveness_hpm_equiv`, `thm_2_measureOfEffectiveness_hamiltonianWalk_equiv`,
  `maxEffectiveness_eq`, `maxEffectiveness_eq_add_maxWalkWeight`, and coordinated square
  equivalences.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Weighted Hamiltonian walks on complete graphs -/

section WeightedHamiltonianWalks

/-- Directed dart-weight sum of a walk in `SimpleGraph.completeGraph (Fin n)` with respect to
arc-weight matrix `w`. -/
def walkWeight {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) : ℝ :=
  (p.darts.map fun d ↦ w d.fst d.snd).sum

lemma walkWeight_def {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) :
    walkWeight w p = (p.darts.map fun d ↦ w d.fst d.snd).sum := by rfl

@[simp]
lemma walkWeight_nil {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    walkWeight w (SimpleGraph.Walk.nil : (SimpleGraph.completeGraph (Fin n)).Walk u u) = 0 := by
  rw [walkWeight_def, SimpleGraph.Walk.darts_nil]; rfl

@[simp]
lemma walkWeight_cons {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v x : Fin n}
    (h : (SimpleGraph.completeGraph (Fin n)).Adj u v)
    (p : (SimpleGraph.completeGraph (Fin n)).Walk v x) :
    walkWeight w (SimpleGraph.Walk.cons h p) = w u v + walkWeight w p := by
  rw [walkWeight_def, walkWeight_def, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]

@[simp]
lemma walkWeight_copy {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v u' v' : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  rw [walkWeight_def, walkWeight_def, SimpleGraph.Walk.darts_copy]

/-- Expressing the dart-weight sum of any walk in terms of consecutive vertices `getVert`. -/
theorem walkWeight_eq_sum_getVert {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) :
    walkWeight w p = ∑ j : Fin p.length, w (p.getVert j.val) (p.getVert (j.val + 1)) := by
  induction p with
  | @nil u =>
    change walkWeight w SimpleGraph.Walk.nil = ∑ j : Fin 0,
      w ((SimpleGraph.Walk.nil : (SimpleGraph.completeGraph (Fin n)).Walk u u).getVert j.val)
        (SimpleGraph.Walk.nil.getVert (j.val + 1))
    simp
  | @cons u v x h q ih =>
    rw [walkWeight_cons, ih]
    change _ = ∑ j : Fin (q.length + 1), w ((SimpleGraph.Walk.cons h q).getVert j.val)
      ((SimpleGraph.Walk.cons h q).getVert (j.val + 1))
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_cons_succ, Fin.val_succ]

/-- Weight of `hamiltonianWalkOfPerm hn σ` equals the consecutive permutation arc sum. -/
theorem walkWeight_hamiltonianWalkOfPerm {n : ℕ} (hn : 0 < n) (w : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    walkWeight w (hamiltonianWalkOfPerm hn σ) =
      ∑ p : Fin (n - 1), w (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩) := by
  set P := hamiltonianWalkOfPerm hn σ
  have hlen : P.length = n - 1 := hamiltonianWalkOfPerm_length hn σ
  have hsup : P.support = List.ofFn σ.symm := hamiltonianWalkOfPerm_support hn σ
  have hvert : ∀ (k : ℕ) (hk : k < n), P.getVert k = σ.symm ⟨k, hk⟩ := fun k hk ↦ by
    have hk_sup : k < P.support.length := by rw [SimpleGraph.Walk.length_support, hlen]; omega
    rw [← SimpleGraph.Walk.support_getElem_eq_getVert P hk_sup]; simp [hsup]
  rw [walkWeight_eq_sum_getVert, ← Equiv.sum_comp (finCongr hlen).symm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp1 : ((finCongr hlen).symm p).val = p.val := rfl
  rw [hp1, hvert p.val (by omega), hvert (p.val + 1) (by omega)]

/-- Weight of any Hamiltonian walk expressed via its induced Gavish–Graves adjacency matrix. -/
theorem walkWeight_eq_sum_ggAdjOfPerm {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    walkWeight w p =
      ∑ i : Fin n, ∑ k : Fin n, w i k * ggAdjOfPerm (permOfHamiltonianWalk hp) i k := by
  have hcopy := hamiltonianWalkOfPerm_permOfHamiltonianWalk hp
  conv_lhs => rw [← hcopy]
  rw [walkWeight_copy, walkWeight_hamiltonianWalkOfPerm (Fin.pos u), sum_mul_ggAdjOfPerm_eq]

/-- Minimum-weight Hamiltonian walk predicate on `SimpleGraph.completeGraph (Fin n)`. -/
def IsMinHamiltonianWalk {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) : Prop :=
  p.IsHamiltonian ∧ ∀ (u' v' : Fin n) (q : (SimpleGraph.completeGraph (Fin n)).Walk u' v'),
    q.IsHamiltonian → walkWeight w p ≤ walkWeight w q

@[simp]
lemma isMinHamiltonianWalk_iff {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) :
    IsMinHamiltonianWalk w p ↔ p.IsHamiltonian ∧
      ∀ (u' v' : Fin n) (q : (SimpleGraph.completeGraph (Fin n)).Walk u' v'),
        q.IsHamiltonian → walkWeight w p ≤ walkWeight w q := Iff.rfl

/-- Maximum-weight Hamiltonian walk predicate on `SimpleGraph.completeGraph (Fin n)`. -/
def IsMaxHamiltonianWalk {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) : Prop :=
  p.IsHamiltonian ∧ ∀ (u' v' : Fin n) (q : (SimpleGraph.completeGraph (Fin n)).Walk u' v'),
    q.IsHamiltonian → walkWeight w q ≤ walkWeight w p

@[simp]
lemma isMaxHamiltonianWalk_iff {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n}
    (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) :
    IsMaxHamiltonianWalk w p ↔ p.IsHamiltonian ∧
      ∀ (u' v' : Fin n) (q : (SimpleGraph.completeGraph (Fin n)).Walk u' v'),
        q.IsHamiltonian → walkWeight w q ≤ walkWeight w p := Iff.rfl

/-- Permutation characterization of minimum-weight Hamiltonian walks. -/
theorem isMinHamiltonianWalk_hamiltonianWalkOfPerm_iff {n : ℕ} (hn : 0 < n)
    (w : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsMinHamiltonianWalk w (hamiltonianWalkOfPerm hn σ) ↔
      ∀ τ : Equiv.Perm (Fin n),
        (∑ p : Fin (n - 1), w (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩)) ≤
          ∑ p : Fin (n - 1), w (τ.symm ⟨p.val, by omega⟩) (τ.symm ⟨p.val + 1, by omega⟩) := by
  rw [isMinHamiltonianWalk_iff]
  refine ⟨fun ⟨_, hmin⟩ τ ↦ ?_, fun hmin ↦ ⟨hamiltonianWalkOfPerm_isHamiltonian hn σ, ?_⟩⟩
  · have hle := hmin _ _ (hamiltonianWalkOfPerm hn τ) (hamiltonianWalkOfPerm_isHamiltonian hn τ)
    rwa [walkWeight_hamiltonianWalkOfPerm, walkWeight_hamiltonianWalkOfPerm] at hle
  · intro u' v' q hq
    rw [walkWeight_hamiltonianWalkOfPerm, walkWeight_eq_sum_ggAdjOfPerm w hq,
      sum_mul_ggAdjOfPerm_eq]
    exact hmin (permOfHamiltonianWalk hq)

/-- Permutation characterization of maximum-weight Hamiltonian walks. -/
theorem isMaxHamiltonianWalk_hamiltonianWalkOfPerm_iff {n : ℕ} (hn : 0 < n)
    (w : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsMaxHamiltonianWalk w (hamiltonianWalkOfPerm hn σ) ↔
      ∀ τ : Equiv.Perm (Fin n),
        (∑ p : Fin (n - 1), w (τ.symm ⟨p.val, by omega⟩) (τ.symm ⟨p.val + 1, by omega⟩)) ≤
          ∑ p : Fin (n - 1), w (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩) := by
  rw [isMaxHamiltonianWalk_iff]
  refine ⟨fun ⟨_, hmax⟩ τ ↦ ?_, fun hmax ↦ ⟨hamiltonianWalkOfPerm_isHamiltonian hn σ, ?_⟩⟩
  · have hle := hmax _ _ (hamiltonianWalkOfPerm hn τ) (hamiltonianWalkOfPerm_isHamiltonian hn τ)
    rwa [walkWeight_hamiltonianWalkOfPerm, walkWeight_hamiltonianWalkOfPerm] at hle
  · intro u' v' q hq
    rw [walkWeight_hamiltonianWalkOfPerm, walkWeight_eq_sum_ggAdjOfPerm w hq,
      sum_mul_ggAdjOfPerm_eq]
    exact hmax (permOfHamiltonianWalk hq)

private lemma isMinHamiltonianWalk_iff_of_perm {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    {u v : Fin n} {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    IsMinHamiltonianWalk w p ↔
      IsMinHamiltonianWalk w (hamiltonianWalkOfPerm (Fin.pos u) (permOfHamiltonianWalk hp)) := by
  simp only [isMinHamiltonianWalk_iff, hp,
    hamiltonianWalkOfPerm_isHamiltonian (Fin.pos u) (permOfHamiltonianWalk hp), true_and]
  have hw : walkWeight w p =
      walkWeight w (hamiltonianWalkOfPerm (Fin.pos u) (permOfHamiltonianWalk hp)) := by
    conv_lhs => rw [← hamiltonianWalkOfPerm_permOfHamiltonianWalk hp, walkWeight_copy]
  simp_rw [hw]

private lemma isMaxHamiltonianWalk_iff_of_perm {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    {u v : Fin n} {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    IsMaxHamiltonianWalk w p ↔
      IsMaxHamiltonianWalk w (hamiltonianWalkOfPerm (Fin.pos u) (permOfHamiltonianWalk hp)) := by
  simp only [isMaxHamiltonianWalk_iff, hp,
    hamiltonianWalkOfPerm_isHamiltonian (Fin.pos u) (permOfHamiltonianWalk hp), true_and]
  have hw : walkWeight w p =
      walkWeight w (hamiltonianWalkOfPerm (Fin.pos u) (permOfHamiltonianWalk hp)) := by
    conv_lhs => rw [← hamiltonianWalkOfPerm_permOfHamiltonianWalk hp, walkWeight_copy]
  simp_rw [hw]

private lemma sInf_walkWeight_eq_of_isMin {n : ℕ} (hn : 0 < n) (w : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (hw : IsMinHamiltonianWalk w (hamiltonianWalkOfPerm hn σ)) :
    walkWeight w (hamiltonianWalkOfPerm hn σ) =
      sInf (Set.range fun q :
        Σ u v : Fin n, { p : (SimpleGraph.completeGraph (Fin n)).Walk u v // p.IsHamiltonian } ↦
        walkWeight w q.2.2.1) := by
  classical
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨_, ⟨_, _, ⟨hamiltonianWalkOfPerm hn 1,
      hamiltonianWalkOfPerm_isHamiltonian hn 1⟩⟩, rfl⟩
      fun _ ⟨⟨u, v, ⟨q, hq⟩⟩, hx⟩ ↦ hx ▸ ((isMinHamiltonianWalk_iff w _).mp hw).2 u v q hq
  · apply csInf_le
    · have hbdd : BddBelow (Set.range fun τ : Equiv.Perm (Fin n) ↦
          walkWeight w (hamiltonianWalkOfPerm hn τ)) :=
        (Finset.univ.image (fun τ : Equiv.Perm (Fin n) ↦
          walkWeight w (hamiltonianWalkOfPerm hn τ))).bddBelow.mono (by simp)
      refine hbdd.mono ?_
      rintro _ ⟨⟨u, v, ⟨q, hq⟩⟩, rfl⟩
      refine ⟨permOfHamiltonianWalk hq, ?_⟩
      dsimp
      conv_rhs => rw [← hamiltonianWalkOfPerm_permOfHamiltonianWalk hq, walkWeight_copy]
    · exact ⟨⟨_, _, ⟨hamiltonianWalkOfPerm hn σ, hamiltonianWalkOfPerm_isHamiltonian hn σ⟩⟩, rfl⟩

private lemma sSup_walkWeight_eq_of_isMax {n : ℕ} (hn : 0 < n) (w : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (hw : IsMaxHamiltonianWalk w (hamiltonianWalkOfPerm hn σ)) :
    walkWeight w (hamiltonianWalkOfPerm hn σ) =
      sSup (Set.range fun q :
        Σ u v : Fin n, { p : (SimpleGraph.completeGraph (Fin n)).Walk u v // p.IsHamiltonian } ↦
        walkWeight w q.2.2.1) := by
  classical
  refine le_antisymm ?_ ?_
  · apply le_csSup
    · have hbdd : BddAbove (Set.range fun τ : Equiv.Perm (Fin n) ↦
          walkWeight w (hamiltonianWalkOfPerm hn τ)) :=
        (Finset.univ.image (fun τ : Equiv.Perm (Fin n) ↦
          walkWeight w (hamiltonianWalkOfPerm hn τ))).bddAbove.mono (by simp)
      refine hbdd.mono ?_
      rintro _ ⟨⟨u, v, ⟨q, hq⟩⟩, rfl⟩
      refine ⟨permOfHamiltonianWalk hq, ?_⟩
      dsimp
      conv_rhs => rw [← hamiltonianWalkOfPerm_permOfHamiltonianWalk hq, walkWeight_copy]
    · exact ⟨⟨_, _, ⟨hamiltonianWalkOfPerm hn σ, hamiltonianWalkOfPerm_isHamiltonian hn σ⟩⟩, rfl⟩
  · exact csSup_le ⟨_, ⟨_, _, ⟨hamiltonianWalkOfPerm hn 1,
      hamiltonianWalkOfPerm_isHamiltonian hn 1⟩⟩, rfl⟩
      fun _ ⟨⟨u, v, ⟨q, hq⟩⟩, hx⟩ ↦ hx ▸ ((isMaxHamiltonianWalk_iff w _).mp hw).2 u v q hq

end WeightedHamiltonianWalks

/-! ### Section 3.1: von Neumann neighborhoods and Theorem 1 -/

section VonNeumannStressHPM

/-- Row-graph edge weights `2 * ∑ j, |A i j - A k j| ^ p` for von Neumann stress seriation. -/
noncomputable def vnRowWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ 2 * ∑ j : Fin m, |A i j - A k j| ^ p

lemma vnRowWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    vnRowWeight A p = Matrix.of fun i k ↦ 2 * ∑ j : Fin m, |A i j - A k j| ^ p := by rfl

@[simp]
lemma vnRowWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (i k : Fin n) :
    vnRowWeight A p i k = 2 * ∑ j : Fin m, |A i j - A k j| ^ p := by rfl

lemma vnRowWeight_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (i k : Fin n) :
    vnRowWeight A p i k = vnRowWeight A p k i := by simp_rw [vnRowWeight_apply, abs_sub_comm]

lemma vnRowWeight_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (i k : Fin n) :
    0 ≤ vnRowWeight A p i k :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Column-graph edge weights `2 * ∑ i, |A i j - A i l| ^ p` for von Neumann stress seriation. -/
noncomputable def vnColWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l ↦ 2 * ∑ i : Fin n, |A i j - A i l| ^ p

lemma vnColWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    vnColWeight A p = Matrix.of fun j l ↦ 2 * ∑ i : Fin n, |A i j - A i l| ^ p := by rfl

@[simp]
lemma vnColWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j l : Fin m) :
    vnColWeight A p j l = 2 * ∑ i : Fin n, |A i j - A i l| ^ p := by rfl

lemma vnColWeight_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j l : Fin m) :
    vnColWeight A p j l = vnColWeight A p l j := by simp_rw [vnColWeight_apply, abs_sub_comm]

lemma vnColWeight_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j l : Fin m) :
    0 ≤ vnColWeight A p j l :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

private lemma abs_sub_perm_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    |(σ k : ℤ) - (σ i : ℤ)| = 0 ↔ i = k := by
  rw [abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ σ.injective (Fin.ext (by omega)), fun h ↦ by subst h; rfl⟩

private lemma ite_abs_sub_perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    (if |(σ k : ℤ) - (σ i : ℤ)| = 1 then (1 : ℝ) else 0) =
      ggAdjOfPerm σ i k + ggAdjOfPerm σ k i := by
  rw [ggAdjOfPerm_apply, ggAdjOfPerm_apply]
  have habs : |(σ k : ℤ) - (σ i : ℤ)| = 1 ↔
      (σ k : ℤ) - (σ i : ℤ) = 1 ∨ (σ k : ℤ) - (σ i : ℤ) = -1 := abs_eq zero_le_one
  by_cases h2 : (σ i).val + 1 = (σ k).val
  · have h3 : (σ k).val + 1 ≠ (σ i).val := by omega
    simp [habs.mpr (Or.inl (by omega)), h2, h3]
  · by_cases h3 : (σ k).val + 1 = (σ i).val
    · simp [habs.mpr (Or.inr (by omega)), h2, h3]
    · have h1 : |(σ k : ℤ) - (σ i : ℤ)| ≠ 1 := fun hc ↦ by
        rcases habs.mp hc with h | h <;> omega
      simp [h1, h2, h3]

private lemma sum_symm_ggAdjOfPerm {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i k, f i k = f k i) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ∑ k : Fin n, f i k * (ggAdjOfPerm σ i k + ggAdjOfPerm σ k i) =
      ∑ i : Fin n, ∑ k : Fin n, (2 * f i k) * ggAdjOfPerm σ i k := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsymm : (∑ i : Fin n, ∑ k : Fin n, f i k * ggAdjOfPerm σ k i) =
      ∑ i : Fin n, ∑ k : Fin n, f i k * ggAdjOfPerm σ i k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hf k i]
  rw [hsymm]; simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma entryStress_eq_double_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    entryStress A N p σr σc i j =
      ∑ k : Fin n, ∑ l : Fin m,
        if (σr k, σc l) ∈ N (σr i, σc j) then |A i j - A k l| ^ p else 0 := by
  rw [entryStress_def, Finset.sum_filter, Fintype.sum_prod_type]

private lemma vn_term_pointwise {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i k : Fin n) (j l : Fin m) :
    (if (σr k, σc l) ∈ vonNeumannNeighborhood n m (σr i, σc j) then |A i j - A k l| ^ p else 0) =
      |A i j - A k l| ^ p *
        ((if j = l then ggAdjOfPerm σr i k + ggAdjOfPerm σr k i else 0) +
          (if i = k then ggAdjOfPerm σc j l + ggAdjOfPerm σc l j else 0)) := by
  simp only [mem_vonNeumannNeighborhood_iff]
  set dx : ℤ := |(σr k : ℤ) - (σr i : ℤ)|
  set dy : ℤ := |(σc l : ℤ) - (σc j : ℤ)|
  have hdx0 : dx ≥ 0 := abs_nonneg _; have hdy0 : dy ≥ 0 := abs_nonneg _
  have hx0 : dx = 0 ↔ i = k := abs_sub_perm_eq_zero_iff σr i k
  have hy0 : dy = 0 ↔ j = l := abs_sub_perm_eq_zero_iff σc j l
  have hx1 := ite_abs_sub_perm_eq_one σr i k; have hy1 := ite_abs_sub_perm_eq_one σc j l
  change (if dx + dy ≤ 1 then |A i j - A k l| ^ p else 0) = _
  by_cases hle : dx + dy ≤ 1
  · simp only [hle, ↓reduceIte]
    have hcases : (dx = 0 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 0) ∨ (dx = 0 ∧ dy = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hx0.mp h1 with rfl; rcases hy0.mp h2 with rfl; simp [Real.zero_rpow hp.ne']
    · have hik : i ≠ k := fun h ↦ by have := hx0.mpr h; omega
      rw [← hx1]; simp [dx, h1, hik, hy0.mp h2]
    · have hjl : j ≠ l := fun h ↦ by have := hy0.mpr h; omega
      rw [← hy1]; simp [dy, h2, hx0.mp h1, hjl]
  · simp only [hle, ↓reduceIte]; rw [← hx1, ← hy1]
    by_cases hjl : j = l
    · have hdx1 : dx ≠ 1 := fun h1 ↦ hle (by have := hy0.mpr hjl; omega)
      have hik : i ≠ k := fun hik ↦ hle (by have := hx0.mpr hik; have := hy0.mpr hjl; omega)
      simp [dx, hjl, hdx1, hik]
    · by_cases hik : i = k
      · have hdy1 : dy ≠ 1 := fun h2 ↦ hle (by have := hx0.mpr hik; omega)
        simp [dy, hjl, hik, hdy1]
      · simp [hjl, hik]

/-- Total von Neumann stress equals the two-graph Hamiltonian path model objective evaluated on
the permutation adjacency matrices `(ggAdjOfPerm σr, ggAdjOfPerm σc)` for `0 < p`. -/
theorem totalStress_vonNeumann_eq_hpmObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A (vonNeumannNeighborhood n m) p σr σc =
      hpmObjective (vnRowWeight A p) (vnColWeight A p) (ggAdjOfPerm σr) (ggAdjOfPerm σc) := by
  rw [totalStress_def]
  simp_rw [entryStress_eq_double_sum, vn_term_pointwise A hp σr σc, mul_add,
    Finset.sum_add_distrib]
  have hRow : (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
      |A i j - A k l| ^ p * (if j = l then ggAdjOfPerm σr i k + ggAdjOfPerm σr k i else 0)) =
      ∑ i : Fin n, ∑ k : Fin n, vnRowWeight A p i k * ggAdjOfPerm σr i k := by
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hswap : (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n,
        |A i j - A k j| ^ p * (ggAdjOfPerm σr i k + ggAdjOfPerm σr k i)) =
        ∑ i : Fin n, ∑ k : Fin n,
          (∑ j : Fin m, |A i j - A k j| ^ p) * (ggAdjOfPerm σr i k + ggAdjOfPerm σr k i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap, sum_symm_ggAdjOfPerm _ (fun _ _ ↦ by simp_rw [abs_sub_comm]) σr]; rfl
  have hCol : (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
      |A i j - A k l| ^ p * (if i = k then ggAdjOfPerm σc j l + ggAdjOfPerm σc l j else 0)) =
      ∑ j : Fin m, ∑ l : Fin m, vnColWeight A p j l * ggAdjOfPerm σc j l := by
    have hsumk : ∀ (i : Fin n) (j : Fin m),
        (∑ k : Fin n, ∑ l : Fin m, |A i j - A k l| ^ p *
          (if i = k then ggAdjOfPerm σc j l + ggAdjOfPerm σc l j else 0)) =
          ∑ l : Fin m, |A i j - A i l| ^ p * (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j) := by
      intro i j; rw [Finset.sum_comm]; simp [mul_ite]
    simp_rw [hsumk]
    have hswap : (∑ i : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        |A i j - A i l| ^ p * (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j)) =
        ∑ j : Fin m, ∑ l : Fin m,
          (∑ i : Fin n, |A i j - A i l| ^ p) * (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap, sum_symm_ggAdjOfPerm _ (fun _ _ ↦ by simp_rw [abs_sub_comm]) σc]; rfl
  rw [hRow, hCol, hpmObjective_def]

/-- Permutation-objective form of `totalStress_vonNeumann_eq_hpmObjective`. -/
theorem totalStress_vonNeumann_eq_permHpmObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A (vonNeumannNeighborhood n m) p σr σc =
      permHpmObjective (vnRowWeight A p) (vnColWeight A p) σr σc := by
  rw [totalStress_vonNeumann_eq_hpmObjective A hp, hpmObjective_of_perm]

/-- Equivalence between optimal von Neumann stress seriation and optimality in the two-graph
Gavish–Graves Hamiltonian path model (`IsHPMMinOptimal`). -/
theorem thm_1_vonNeumann_hpm_equiv {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A (vonNeumannNeighborhood n m) p σr σc ↔
      IsHPMMinOptimal (vnRowWeight A p) (vnColWeight A p)
        (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) := by
  rw [isOptimalStressSeriation_iff, isHPMMinOptimal_of_perm_iff hn hm]
  simp_rw [totalStress_vonNeumann_eq_permHpmObjective A hp, permHpmObjective_def]
  exact ⟨fun hopt ↦ ⟨fun τr ↦ by linarith [hopt τr σc], fun τc ↦ by linarith [hopt σr τc]⟩,
    fun ⟨hR, hC⟩ τr τc ↦ add_le_add (hR τr) (hC τc)⟩

/-- Equivalence between optimal von Neumann stress seriation and finding two minimum-weight
Hamiltonian walks on `completeGraph (Fin n)` and `completeGraph (Fin m)`. -/
theorem thm_1_vonNeumann_hamiltonianWalk_equiv {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A (vonNeumannNeighborhood n m) p σr σc ↔
      IsMinHamiltonianWalk (vnRowWeight A p) (hamiltonianWalkOfPerm hn σr) ∧
        IsMinHamiltonianWalk (vnColWeight A p) (hamiltonianWalkOfPerm hm σc) := by
  rw [thm_1_vonNeumann_hpm_equiv hn hm A hp, isHPMMinOptimal_of_perm_iff hn hm,
    isMinHamiltonianWalk_hamiltonianWalkOfPerm_iff hn,
    isMinHamiltonianWalk_hamiltonianWalkOfPerm_iff hm]

/-- Reverse Hamiltonian-walk formulation: two minimum-weight Hamiltonian walks induce an optimal
von Neumann stress seriation via `permOfHamiltonianWalk`. -/
theorem thm_1_vonNeumann_of_hamiltonianWalks {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    {uR vR : Fin n} {pR : (SimpleGraph.completeGraph (Fin n)).Walk uR vR} (hpR : pR.IsHamiltonian)
    {uC vC : Fin m} {pC : (SimpleGraph.completeGraph (Fin m)).Walk uC vC}
    (hpC : pC.IsHamiltonian) :
    IsMinHamiltonianWalk (vnRowWeight A p) pR ∧ IsMinHamiltonianWalk (vnColWeight A p) pC ↔
      IsOptimalStressSeriation A (vonNeumannNeighborhood n m) p
        (permOfHamiltonianWalk hpR) (permOfHamiltonianWalk hpC) := by
  rw [thm_1_vonNeumann_hamiltonianWalk_equiv (Fin.pos uR) (Fin.pos uC) A hp,
    isMinHamiltonianWalk_iff_of_perm _ hpR, isMinHamiltonianWalk_iff_of_perm _ hpC]

/-- Minimum von Neumann stress equals the infimum of `hpmObjective` over all `IsHPMFeasible`
solutions. -/
theorem minStress_vonNeumann_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p) :
    minStress A (vonNeumannNeighborhood n m) p =
      sInf { v : ℝ | ∃ zR tR gR zC tC gC, IsHPMFeasible zR tR gR zC tC gC ∧
        v = hpmObjective (vnRowWeight A p) (vnColWeight A p) zR zC } := by
  rw [minStress_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  refine ⟨fun ⟨σr, σc, h⟩ ↦ ⟨_, _, _, _, _, _, (isHPMFeasible_iff _ _ _ _ _ _).mpr
      ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩,
      h.symm.trans (totalStress_vonNeumann_eq_hpmObjective A hp σr σc)⟩, ?_⟩
  rintro ⟨zR, tR, gR, zC, tC, gC, hfeas, rfl⟩
  rw [isHPMFeasible_iff_exists_perm hn hm] at hfeas
  obtain ⟨⟨σr, rfl, rfl, rfl⟩, ⟨σc, rfl, rfl, rfl⟩⟩ := hfeas
  exact ⟨σr, σc, totalStress_vonNeumann_eq_hpmObjective A hp σr σc⟩

/-- Minimum von Neumann stress decomposes additively into the minimum row Hamiltonian walk weight
plus the minimum column Hamiltonian walk weight. -/
theorem minStress_vonNeumann_eq_add_minWalkWeight {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p) :
    minStress A (vonNeumannNeighborhood n m) p =
      sInf (Set.range fun w :
          Σ u v : Fin n, { q : (SimpleGraph.completeGraph (Fin n)).Walk u v // q.IsHamiltonian } ↦
          walkWeight (vnRowWeight A p) w.2.2.1) +
        sInf (Set.range fun w :
          Σ u v : Fin m, { q : (SimpleGraph.completeGraph (Fin m)).Walk u v // q.IsHamiltonian } ↦
          walkWeight (vnColWeight A p) w.2.2.1) := by
  classical
  obtain ⟨σr, _, hminR⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Equiv.Perm (Fin n) ↦ walkWeight (vnRowWeight A p) (hamiltonianWalkOfPerm hn τ))
    ⟨1, Finset.mem_univ _⟩
  obtain ⟨σc, _, hminC⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Equiv.Perm (Fin m) ↦ walkWeight (vnColWeight A p) (hamiltonianWalkOfPerm hm τ))
    ⟨1, Finset.mem_univ _⟩
  have hwR : IsMinHamiltonianWalk (vnRowWeight A p) (hamiltonianWalkOfPerm hn σr) :=
    (isMinHamiltonianWalk_hamiltonianWalkOfPerm_iff hn _ σr).mpr fun τ ↦ by
      simpa [walkWeight_hamiltonianWalkOfPerm] using hminR τ (Finset.mem_univ _)
  have hwC : IsMinHamiltonianWalk (vnColWeight A p) (hamiltonianWalkOfPerm hm σc) :=
    (isMinHamiltonianWalk_hamiltonianWalkOfPerm_iff hm _ σc).mpr fun τ ↦ by
      simpa [walkWeight_hamiltonianWalkOfPerm] using hminC τ (Finset.mem_univ _)
  have hopt := (thm_1_vonNeumann_hamiltonianWalk_equiv hn hm A hp σr σc).mpr ⟨hwR, hwC⟩
  rw [← (isOptimalStressSeriation_iff_eq_minStress A _ p σr σc).mp hopt,
    totalStress_vonNeumann_eq_permHpmObjective A hp, permHpmObjective_def,
    ← walkWeight_hamiltonianWalkOfPerm hn, ← walkWeight_hamiltonianWalkOfPerm hm,
    sInf_walkWeight_eq_of_isMin hn _ σr hwR, sInf_walkWeight_eq_of_isMin hm _ σc hwC]

/-- Coordinated von Neumann stress on a square matrix (`σr = σc`) equals `coordHpmObjective`. -/
theorem totalStress_vonNeumann_coord_eq_coordHpmObjective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) (σ : Equiv.Perm (Fin n)) :
    totalStress A (vonNeumannNeighborhood n n) p σ σ =
      coordHpmObjective (vnRowWeight A p) (vnColWeight A p) (ggAdjOfPerm σ) := by
  rw [totalStress_vonNeumann_eq_hpmObjective A hp, coordHpmObjective_eq_hpmObjective]

/-- Coordinated von Neumann stress optimality on a square matrix is equivalent to minimizing
`coordHpmObjective (vnRowWeight A p) (vnColWeight A p)` over `IsCoordHPMFeasible`. -/
theorem isOptimalCoordStressSeriation_vonNeumann_iff_coordHPM {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A (vonNeumannNeighborhood n n) p σ ↔
      IsCoordHPMFeasible n (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) ∧
        ∀ z' t' g', IsCoordHPMFeasible n z' t' g' →
          coordHpmObjective (vnRowWeight A p) (vnColWeight A p) (ggAdjOfPerm σ) ≤
            coordHpmObjective (vnRowWeight A p) (vnColWeight A p) z' := by
  rw [isOptimalCoordStressSeriation_iff]
  simp_rw [totalStress_vonNeumann_coord_eq_coordHpmObjective A hp]
  refine ⟨fun hopt ↦ ⟨(isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn σ),
    fun z' t' g' hfeas ↦ ?_⟩, fun ⟨_, hmin⟩ τ ↦ hmin _ _ _
      ((isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn τ))⟩
  rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at hfeas
  obtain ⟨τ, rfl, rfl, rfl⟩ := hfeas; exact hopt τ

/-- Coordinated von Neumann stress optimality is equivalent to finding a minimum-weight
Hamiltonian walk with combined edge weights `vnRowWeight A p + vnColWeight A p`. -/
theorem isOptimalCoordStressSeriation_vonNeumann_iff_hamiltonianWalk {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A (vonNeumannNeighborhood n n) p σ ↔
      IsMinHamiltonianWalk (vnRowWeight A p + vnColWeight A p) (hamiltonianWalkOfPerm hn σ) := by
  rw [isOptimalCoordStressSeriation_iff, isMinHamiltonianWalk_hamiltonianWalkOfPerm_iff hn]
  simp_rw [totalStress_vonNeumann_coord_eq_coordHpmObjective A hp, coordHpmObjective_of_perm,
    permCoordHpmObjective_def, Matrix.add_apply]

/-- Minimum coordinated von Neumann stress equals the infimum of `coordHpmObjective` over
`IsCoordHPMFeasible`. -/
theorem minCoordStress_vonNeumann_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℝ} (hp : 0 < p) :
    minCoordStress A (vonNeumannNeighborhood n n) p =
      sInf { v : ℝ | ∃ z t g, IsCoordHPMFeasible n z t g ∧
        v = coordHpmObjective (vnRowWeight A p) (vnColWeight A p) z } := by
  rw [minCoordStress_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, h⟩ ↦ ⟨_, _, _, (isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn σ),
    h.symm.trans (totalStress_vonNeumann_coord_eq_coordHpmObjective A hp σ)⟩, ?_⟩
  rintro ⟨z, t, g, hfeas, rfl⟩
  rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at hfeas
  obtain ⟨σ, rfl, rfl, rfl⟩ := hfeas
  exact ⟨σ, totalStress_vonNeumann_coord_eq_coordHpmObjective A hp σ⟩

end VonNeumannStressHPM

/-! ### Section 3.2: Moore neighborhoods, quadratic HPM, and Fortet/McCormick MILP -/

section MooreStressHPM

/-- Diagonal interaction weights `2 * (|A i j - A k l| ^ p + |A i l - A k j| ^ p)` between row arc
`(i, k)` and column arc `(j, l)` in Moore stress seriation. -/
noncomputable def mooreDiagWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (i k : Fin n) (j l : Fin m) : ℝ :=
  2 * (|A i j - A k l| ^ p + |A i l - A k j| ^ p)

lemma mooreDiagWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    mooreDiagWeight A p = fun i k j l ↦ 2 * (|A i j - A k l| ^ p + |A i l - A k j| ^ p) := by rfl

@[simp]
lemma mooreDiagWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (i k : Fin n) (j l : Fin m) :
    mooreDiagWeight A p i k j l = 2 * (|A i j - A k l| ^ p + |A i l - A k j| ^ p) := by rfl

lemma mooreDiagWeight_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (i k : Fin n) (j l : Fin m) : 0 ≤ mooreDiagWeight A p i k j l :=
  mul_nonneg zero_le_two
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma moore_term_pointwise {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (p : ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i k : Fin n) (j l : Fin m) :
    (if (σr k, σc l) ∈ mooreNeighborhood n m (σr i, σc j) then |A i j - A k l| ^ p else 0) =
      (if (σr k, σc l) ∈ vonNeumannNeighborhood n m (σr i, σc j) then |A i j - A k l| ^ p
        else 0) + |A i j - A k l| ^ p * (ggAdjOfPerm σr i k + ggAdjOfPerm σr k i) *
          (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j) := by
  simp only [mem_mooreNeighborhood_iff, mem_vonNeumannNeighborhood_iff]
  rw [← ite_abs_sub_perm_eq_one σr i k, ← ite_abs_sub_perm_eq_one σc j l]
  set dx : ℤ := |(σr k : ℤ) - (σr i : ℤ)|
  set dy : ℤ := |(σc l : ℤ) - (σc j : ℤ)|
  have hdx0 : dx ≥ 0 := abs_nonneg _; have hdy0 : dy ≥ 0 := abs_nonneg _
  change (if max dx dy ≤ 1 then |A i j - A k l| ^ p else 0) =
    (if dx + dy ≤ 1 then |A i j - A k l| ^ p else 0) +
      |A i j - A k l| ^ p * (if dx = 1 then 1 else 0) * (if dy = 1 then 1 else 0)
  by_cases hm : max dx dy ≤ 1
  · have hxy := max_le_iff.mp hm
    simp only [hm, ↓reduceIte]
    by_cases hv : dx + dy ≤ 1
    · simp only [hv, ↓reduceIte]
      by_cases hx1 : dx = 1
      · have hy1 : dy ≠ 1 := by omega
        simp only [hx1, hy1, ↓reduceIte]; ring
      · simp only [hx1, ↓reduceIte]; ring
    · simp only [hv, ↓reduceIte]
      have hx1 : dx = 1 := by omega
      have hy1 : dy = 1 := by omega
      simp only [hx1, hy1, ↓reduceIte]; ring
  · have hxy : ¬(dx ≤ 1 ∧ dy ≤ 1) := mt max_le_iff.mpr hm
    have hv : ¬(dx + dy ≤ 1) := by omega
    simp only [hm, hv, ↓reduceIte]
    by_cases hx1 : dx = 1
    · have hy1 : dy ≠ 1 := by omega
      simp only [hx1, hy1, ↓reduceIte]; ring
    · simp only [hx1, ↓reduceIte]; ring

private lemma sum_quad_diag_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
      |A i j - A k l| ^ p * (zR i k + zR k i) * (zC j l + zC l j)) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        mooreDiagWeight A p i k j l * zR i k * zC j l := by
  have hexpand : ∀ (i k : Fin n) (j l : Fin m),
      |A i j - A k l| ^ p * (zR i k + zR k i) * (zC j l + zC l j) =
        (|A i j - A k l| ^ p * zR i k * zC j l + |A i j - A k l| ^ p * zR i k * zC l j) +
        (|A i j - A k l| ^ p * zR k i * zC j l + |A i j - A k l| ^ p * zR k i * zC l j) :=
    fun _ _ _ _ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
      |A i j - A k l| ^ p * zR i k * zC l j) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        |A i l - A k j| ^ p * zR i k * zC j l :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h3 : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
      |A i j - A k l| ^ p * zR k i * zC j l) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        |A i l - A k j| ^ p * zR i k * zC j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]
  have h4 : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
      |A i j - A k l| ^ p * zR k i * zC l j) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        |A i j - A k l| ^ p * zR i k * zC j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]
  rw [h2, h3, h4]; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mooreDiagWeight_apply]; ring

/-- Exact decomposition of Moore neighborhood total stress into the von Neumann linear HPM
objective plus the quadratic diagonal interaction sum with `mooreDiagWeight` (`0 < p`). -/
theorem totalStress_moore_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A (mooreNeighborhood n m) p σr σc =
      hpmObjective (vnRowWeight A p) (vnColWeight A p) (ggAdjOfPerm σr) (ggAdjOfPerm σc) +
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
          mooreDiagWeight A p i k j l * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := by
  have hsplit : totalStress A (mooreNeighborhood n m) p σr σc =
      totalStress A (vonNeumannNeighborhood n m) p σr σc +
        ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
          |A i j - A k l| ^ p * (ggAdjOfPerm σr i k + ggAdjOfPerm σr k i) *
            (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j) := by
    rw [totalStress_def, totalStress_def]
    simp_rw [entryStress_eq_double_sum, moore_term_pointwise, Finset.sum_add_distrib]
  rw [hsplit, totalStress_vonNeumann_eq_hpmObjective A hp]; congr 1
  rw [show (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
      |A i j - A k l| ^ p * (ggAdjOfPerm σr i k + ggAdjOfPerm σr k i) *
        (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j)) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        |A i j - A k l| ^ p * (ggAdjOfPerm σr i k + ggAdjOfPerm σr k i) *
          (ggAdjOfPerm σc j l + ggAdjOfPerm σc l j) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, sum_quad_diag_symm]

/-- Repaired quadratic Moore Hamiltonian path model objective including the factor `2` in
`mooreDiagWeight`. -/
noncomputable def mooreHPMObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  hpmObjective (vnRowWeight A p) (vnColWeight A p) zR zC +
    ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
      mooreDiagWeight A p i k j l * zR i k * zC j l

lemma mooreHPMObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) :
    mooreHPMObjective A p zR zC =
      hpmObjective (vnRowWeight A p) (vnColWeight A p) zR zC +
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
          mooreDiagWeight A p i k j l * zR i k * zC j l := by rfl

/-- Total Moore stress equals `mooreHPMObjective` evaluated on `(ggAdjOfPerm σr, ggAdjOfPerm σc)`
for `0 < p`. -/
theorem totalStress_moore_eq_mooreHPMObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A (mooreNeighborhood n m) p σr σc =
      mooreHPMObjective A p (ggAdjOfPerm σr) (ggAdjOfPerm σc) := by
  rw [totalStress_moore_eq A hp, mooreHPMObjective_def]

/-- Minimization optimality predicate for the quadratic Moore Hamiltonian path model. -/
def IsMooreHPMMinOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsHPMFeasible zR tR gR zC tC gC ∧
    ∀ zR' tR' gR' zC' tC' gC', IsHPMFeasible zR' tR' gR' zC' tC' gC' →
      mooreHPMObjective A p zR zC ≤ mooreHPMObjective A p zR' zC'

@[simp]
lemma isMooreHPMMinOptimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ) :
    IsMooreHPMMinOptimal A p zR tR gR zC tC gC ↔
      IsHPMFeasible zR tR gR zC tC gC ∧
        ∀ zR' tR' gR' zC' tC' gC', IsHPMFeasible zR' tR' gR' zC' tC' gC' →
          mooreHPMObjective A p zR zC ≤ mooreHPMObjective A p zR' zC' := Iff.rfl

/-- Equivalence between optimal Moore stress seriation and optimality in the repaired quadratic
Moore Hamiltonian path model (`IsMooreHPMMinOptimal`). -/
theorem isOptimalStressSeriation_moore_iff_mooreHPM {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A (mooreNeighborhood n m) p σr σc ↔
      IsMooreHPMMinOptimal A p
        (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) := by
  rw [isOptimalStressSeriation_iff, isMooreHPMMinOptimal_iff]
  simp_rw [totalStress_moore_eq_mooreHPMObjective A hp]
  refine ⟨fun hopt ↦ ⟨(isHPMFeasible_iff _ _ _ _ _ _).mpr
    ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩,
    fun zR' tR' gR' zC' tC' gC' hf ↦ ?_⟩,
    fun ⟨_, hmin⟩ τr τc ↦ hmin _ _ _ _ _ _ ((isHPMFeasible_iff _ _ _ _ _ _).mpr
      ⟨isGGFeasible_of_perm hn τr, isGGFeasible_of_perm hm τc⟩)⟩
  rw [isHPMFeasible_iff_exists_perm hn hm] at hf
  obtain ⟨⟨τr, rfl, rfl, rfl⟩, ⟨τc, rfl, rfl, rfl⟩⟩ := hf; exact hopt τr τc

/-- Minimum Moore stress equals the infimum of `mooreHPMObjective` over `IsHPMFeasible`. -/
theorem minStress_moore_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p) :
    minStress A (mooreNeighborhood n m) p =
      sInf { v : ℝ | ∃ zR tR gR zC tC gC, IsHPMFeasible zR tR gR zC tC gC ∧
        v = mooreHPMObjective A p zR zC } := by
  rw [minStress_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  refine ⟨fun ⟨σr, σc, h⟩ ↦ ⟨_, _, _, _, _, _, (isHPMFeasible_iff _ _ _ _ _ _).mpr
    ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩,
    h.symm.trans (totalStress_moore_eq_mooreHPMObjective A hp σr σc)⟩, ?_⟩
  rintro ⟨zR, tR, gR, zC, tC, gC, hf, rfl⟩
  rw [isHPMFeasible_iff_exists_perm hn hm] at hf
  obtain ⟨⟨σr, rfl, rfl, rfl⟩, ⟨σc, rfl, rfl, rfl⟩⟩ := hf
  exact ⟨σr, σc, totalStress_moore_eq_mooreHPMObjective A hp σr σc⟩

private lemma fortet_nonneg_eq_mul {α β γ : ℝ} (hα : Optimization.IsBinary α)
    (hβ : Optimization.IsBinary β) (h1 : α + β - 1 ≤ γ) (h2 : γ ≤ α)
    (h3 : γ ≤ β) (h4 : 0 ≤ γ) :
    Optimization.IsConjLinearized α β γ ∧ Optimization.IsBinary γ ∧ γ = α * β := by
  have hconj := Optimization.isConjLinearized_of_fortet h1 h2 h3
  have hbin : Optimization.IsBinary γ := by
    rw [Optimization.isBinary_iff] at hα hβ ⊢
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
      first | (left; linarith) | (right; linarith)
  exact ⟨hconj, hbin, hconj.eq_mul hα hβ hbin⟩

private lemma fortet_nonneg_of_mul {α β : ℝ} (hα : Optimization.IsBinary α)
    (hβ : Optimization.IsBinary β) :
    α + β - 1 ≤ α * β ∧ α * β ≤ α ∧ α * β ≤ β ∧ 0 ≤ α * β := by
  rw [Optimization.isBinary_iff] at hα hβ
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> norm_num

private lemma isBinary_of_isGGFeasible {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ}
    {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g)
    (i k : Fin n) : Optimization.IsBinary (z i k) := by
  rw [isGGFeasible_iff] at h
  by_cases hik : i = k
  · subst hik; rw [h.1]; exact Optimization.isBinary_zero
  · exact h.2.1 i k hik

/-- Feasibility predicate for the Fortet/McCormick MILP linearization of the Moore Hamiltonian
path model, coupling `IsHPMFeasible` with linearized product variables `w i k j l`. -/
def IsMooreHPMLinFeasible {n m : ℕ}
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → Fin n → Fin m → Fin m → ℝ) : Prop :=
  IsHPMFeasible zR tR gR zC tC gC ∧ ∀ (i k : Fin n) (j l : Fin m),
    zR i k + zC j l - 1 ≤ w i k j l ∧ w i k j l ≤ zR i k ∧ w i k j l ≤ zC j l ∧ 0 ≤ w i k j l

@[simp]
lemma isMooreHPMLinFeasible_iff {n m : ℕ}
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → Fin n → Fin m → Fin m → ℝ) :
    IsMooreHPMLinFeasible zR tR gR zC tC gC w ↔
      IsHPMFeasible zR tR gR zC tC gC ∧ ∀ (i k : Fin n) (j l : Fin m),
        zR i k + zC j l - 1 ≤ w i k j l ∧ w i k j l ≤ zR i k ∧
        w i k j l ≤ zC j l ∧ 0 ≤ w i k j l := Iff.rfl

/-- Every feasible Fortet/McCormick variable `w i k j l` satisfies `Optimization.IsConjLinearized`
with `(zR i k, zC j l)`. -/
theorem IsMooreHPMLinFeasible.isConjLinearized {n m : ℕ}
    {zR : Matrix (Fin n) (Fin n) ℝ} {tR : Fin n → ℝ} {gR : Matrix (Fin n) (Fin n) ℝ}
    {zC : Matrix (Fin m) (Fin m) ℝ} {tC : Fin m → ℝ} {gC : Matrix (Fin m) (Fin m) ℝ}
    {w : Fin n → Fin n → Fin m → Fin m → ℝ}
    (h : IsMooreHPMLinFeasible zR tR gR zC tC gC w) (i k : Fin n) (j l : Fin m) :
    Optimization.IsConjLinearized (zR i k) (zC j l) (w i k j l) := by
  obtain ⟨h1, h2, h3, _⟩ := ((isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mp h).2 i k j l
  exact Optimization.isConjLinearized_of_fortet h1 h2 h3

/-- Every feasible Fortet/McCormick variable `w i k j l` equals `zR i k * zC j l`. -/
theorem IsMooreHPMLinFeasible.w_eq_mul {n m : ℕ}
    {zR : Matrix (Fin n) (Fin n) ℝ} {tR : Fin n → ℝ} {gR : Matrix (Fin n) (Fin n) ℝ}
    {zC : Matrix (Fin m) (Fin m) ℝ} {tC : Fin m → ℝ} {gC : Matrix (Fin m) (Fin m) ℝ}
    {w : Fin n → Fin n → Fin m → Fin m → ℝ}
    (h : IsMooreHPMLinFeasible zR tR gR zC tC gC w) (i k : Fin n) (j l : Fin m) :
    w i k j l = zR i k * zC j l := by
  obtain ⟨hfeas, hw⟩ := (isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mp h
  obtain ⟨hR, hC⟩ := (isHPMFeasible_iff _ _ _ _ _ _).mp hfeas
  obtain ⟨h1, h2, h3, h4⟩ := hw i k j l
  exact (fortet_nonneg_eq_mul (isBinary_of_isGGFeasible hR i k)
    (isBinary_of_isGGFeasible hC j l) h1 h2 h3 h4).2.2

/-- Product arc indicator `ggAdjOfPerm σr i k * ggAdjOfPerm σc j l` induced by `(σr, σc)`. -/
def mooreProdOfPerm {n m : ℕ} (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m))
    (i k : Fin n) (j l : Fin m) : ℝ :=
  ggAdjOfPerm σr i k * ggAdjOfPerm σc j l

lemma mooreProdOfPerm_def {n m : ℕ} (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    mooreProdOfPerm σr σc = fun i k j l ↦ ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := by rfl

@[simp]
lemma mooreProdOfPerm_apply {n m : ℕ} (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m))
    (i k : Fin n) (j l : Fin m) :
    mooreProdOfPerm σr σc i k j l = ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := by rfl

theorem isMooreHPMLinFeasible_of_perm {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsMooreHPMLinFeasible (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
      (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) (mooreProdOfPerm σr σc) :=
  (isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mpr
    ⟨(isHPMFeasible_iff _ _ _ _ _ _).mpr ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩,
      fun i k j l ↦ fortet_nonneg_of_mul (ggAdjOfPerm_isBinary σr i k)
        (ggAdjOfPerm_isBinary σc j l)⟩

/-- Linearized MILP objective for Moore stress seriation. -/
noncomputable def mooreHPMLinObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → Fin n → Fin m → Fin m → ℝ) : ℝ :=
  hpmObjective (vnRowWeight A p) (vnColWeight A p) zR zC +
    ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m, mooreDiagWeight A p i k j l * w i k j l

lemma mooreHPMLinObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → Fin n → Fin m → Fin m → ℝ) :
    mooreHPMLinObjective A p zR zC w = hpmObjective (vnRowWeight A p) (vnColWeight A p) zR zC +
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        mooreDiagWeight A p i k j l * w i k j l := by rfl

theorem IsMooreHPMLinFeasible.mooreHPMLinObjective_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    {zR : Matrix (Fin n) (Fin n) ℝ} {tR : Fin n → ℝ} {gR : Matrix (Fin n) (Fin n) ℝ}
    {zC : Matrix (Fin m) (Fin m) ℝ} {tC : Fin m → ℝ} {gC : Matrix (Fin m) (Fin m) ℝ}
    {w : Fin n → Fin n → Fin m → Fin m → ℝ} (h : IsMooreHPMLinFeasible zR tR gR zC tC gC w) :
    mooreHPMLinObjective A p zR zC w = mooreHPMObjective A p zR zC := by
  rw [mooreHPMLinObjective_def, mooreHPMObjective_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [h.w_eq_mul i k j l, mul_assoc]

/-- Optimality predicate for the Fortet/McCormick MILP linearization of Moore stress seriation. -/
def IsMooreHPMLinMinOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → Fin n → Fin m → Fin m → ℝ) : Prop :=
  IsMooreHPMLinFeasible zR tR gR zC tC gC w ∧
    ∀ zR' tR' gR' zC' tC' gC' w', IsMooreHPMLinFeasible zR' tR' gR' zC' tC' gC' w' →
      mooreHPMLinObjective A p zR zC w ≤ mooreHPMLinObjective A p zR' zC' w'

@[simp]
lemma isMooreHPMLinMinOptimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → Fin n → Fin m → Fin m → ℝ) :
    IsMooreHPMLinMinOptimal A p zR tR gR zC tC gC w ↔
      IsMooreHPMLinFeasible zR tR gR zC tC gC w ∧
        ∀ zR' tR' gR' zC' tC' gC' w', IsMooreHPMLinFeasible zR' tR' gR' zC' tC' gC' w' →
          mooreHPMLinObjective A p zR zC w ≤ mooreHPMLinObjective A p zR' zC' w' := Iff.rfl

/-- Exact equivalence between optimal Moore stress seriation and optimality in the
Fortet/McCormick linearized MILP formulation (`IsMooreHPMLinMinOptimal`). -/
theorem isOptimalStressSeriation_moore_iff_mooreHPMLin {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A (mooreNeighborhood n m) p σr σc ↔
      IsMooreHPMLinMinOptimal A p
        (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) (mooreProdOfPerm σr σc) := by
  rw [isOptimalStressSeriation_moore_iff_mooreHPM hn hm A hp, isMooreHPMMinOptimal_iff,
    isMooreHPMLinMinOptimal_iff]
  have hfeas := isMooreHPMLinFeasible_of_perm hn hm σr σc
  constructor
  · rintro ⟨_, hmin⟩; refine ⟨hfeas, fun zR' tR' gR' zC' tC' gC' w' h' ↦ ?_⟩
    rw [hfeas.mooreHPMLinObjective_eq, h'.mooreHPMLinObjective_eq]
    exact hmin zR' tR' gR' zC' tC' gC' ((isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mp h').1
  · rintro ⟨_, hmin⟩
    refine ⟨((isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mp hfeas).1,
      fun zR' tR' gR' zC' tC' gC' h' ↦ ?_⟩
    obtain ⟨hR', hC'⟩ := (isHPMFeasible_iff _ _ _ _ _ _).mp h'
    have hlin' : IsMooreHPMLinFeasible zR' tR' gR' zC' tC' gC'
        (fun i k j l ↦ zR' i k * zC' j l) :=
      (isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mpr ⟨h', fun i k j l ↦
        fortet_nonneg_of_mul (isBinary_of_isGGFeasible hR' i k)
          (isBinary_of_isGGFeasible hC' j l)⟩
    have hle := hmin zR' tR' gR' zC' tC' gC' _ hlin'
    rwa [hfeas.mooreHPMLinObjective_eq, hlin'.mooreHPMLinObjective_eq] at hle

/-- Minimum Moore stress equals the infimum of the Fortet/McCormick linearized MILP objective
over `IsMooreHPMLinFeasible`. -/
theorem minStress_moore_eq_lin {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p) :
    minStress A (mooreNeighborhood n m) p =
      sInf { v : ℝ | ∃ zR tR gR zC tC gC w,
        IsMooreHPMLinFeasible zR tR gR zC tC gC w ∧ v = mooreHPMLinObjective A p zR zC w } := by
  rw [minStress_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨σr, σc, rfl⟩
    have hf := isMooreHPMLinFeasible_of_perm hn hm σr σc
    exact ⟨_, _, _, _, _, _, _, hf,
      (totalStress_moore_eq_mooreHPMObjective A hp σr σc).trans
        (hf.mooreHPMLinObjective_eq A p).symm⟩
  · rintro ⟨zR, tR, gR, zC, tC, gC, w, hf, rfl⟩
    have hfeas := ((isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mp hf).1
    rw [isHPMFeasible_iff_exists_perm hn hm] at hfeas
    obtain ⟨⟨σr, rfl, rfl, rfl⟩, ⟨σc, rfl, rfl, rfl⟩⟩ := hfeas
    exact ⟨σr, σc, (totalStress_moore_eq_mooreHPMObjective A hp σr σc).trans
      (hf.mooreHPMLinObjective_eq A p).symm⟩

/-- Feasibility of the coordinated Fortet/McCormick MILP formulation (`σr = σc`) on square
matrices. -/
def IsCoordMooreHPMLinFeasible {n : ℕ}
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  IsCoordHPMFeasible n z t g ∧ ∀ i k j l : Fin n,
    z i k + z j l - 1 ≤ w i k j l ∧ w i k j l ≤ z i k ∧ w i k j l ≤ z j l ∧ 0 ≤ w i k j l

@[simp]
lemma isCoordMooreHPMLinFeasible_iff {n : ℕ}
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → Fin n → Fin n → Fin n → ℝ) :
    IsCoordMooreHPMLinFeasible z t g w ↔
      IsCoordHPMFeasible n z t g ∧ ∀ i k j l : Fin n,
        z i k + z j l - 1 ≤ w i k j l ∧ w i k j l ≤ z i k ∧
        w i k j l ≤ z j l ∧ 0 ≤ w i k j l := Iff.rfl

/-- Linearized MILP objective for coordinated Moore stress seriation (`σr = σc`). -/
noncomputable def coordMooreHPMLinObjective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  coordHpmObjective (vnRowWeight A p) (vnColWeight A p) z +
    ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, mooreDiagWeight A p i k j l * w i k j l

lemma coordMooreHPMLinObjective_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → Fin n → Fin n → Fin n → ℝ) :
    coordMooreHPMLinObjective A p z w = coordHpmObjective (vnRowWeight A p) (vnColWeight A p) z +
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        mooreDiagWeight A p i k j l * w i k j l := by rfl

/-- Optimality predicate for the coordinated Fortet/McCormick MILP Moore model (`σr = σc`). -/
def IsCoordMooreHPMLinMinOptimal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  IsCoordMooreHPMLinFeasible z t g w ∧ ∀ z' t' g' w', IsCoordMooreHPMLinFeasible z' t' g' w' →
    coordMooreHPMLinObjective A p z w ≤ coordMooreHPMLinObjective A p z' w'

@[simp]
lemma isCoordMooreHPMLinMinOptimal_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → Fin n → Fin n → Fin n → ℝ) :
    IsCoordMooreHPMLinMinOptimal A p z t g w ↔
      IsCoordMooreHPMLinFeasible z t g w ∧ ∀ z' t' g' w', IsCoordMooreHPMLinFeasible z' t' g' w' →
        coordMooreHPMLinObjective A p z w ≤ coordMooreHPMLinObjective A p z' w' := Iff.rfl

/-- Equivalence between coordinated optimal Moore stress seriation (`σr = σc`) and optimality in
the coordinated Fortet/McCormick MILP formulation. -/
theorem isOptimalCoordStressSeriation_moore_iff_coordMooreHPMLin {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A (mooreNeighborhood n n) p σ ↔
      IsCoordMooreHPMLinMinOptimal A p
        (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) (mooreProdOfPerm σ σ) := by
  have heq : ∀ (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
      (w : Fin n → Fin n → Fin n → Fin n → ℝ), IsCoordMooreHPMLinFeasible z t g w →
      coordMooreHPMLinObjective A p z w = mooreHPMObjective A p z z := fun z t g w hf ↦ by
    obtain ⟨hc, hw⟩ := (isCoordMooreHPMLinFeasible_iff _ _ _ _).mp hf
    rw [isCoordHPMFeasible_iff] at hc
    have hm : IsMooreHPMLinFeasible z t g z t g w := (isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mpr
      ⟨(isHPMFeasible_iff _ _ _ _ _ _).mpr ⟨hc, hc⟩, hw⟩
    rw [coordMooreHPMLinObjective_def, coordHpmObjective_eq_hpmObjective,
      ← mooreHPMLinObjective_def, hm.mooreHPMLinObjective_eq]
  have hfσ : IsCoordMooreHPMLinFeasible
      (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) (mooreProdOfPerm σ σ) :=
    (isCoordMooreHPMLinFeasible_iff _ _ _ _).mpr
      ⟨(isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn σ), fun i k j l ↦
        fortet_nonneg_of_mul (ggAdjOfPerm_isBinary σ i k) (ggAdjOfPerm_isBinary σ j l)⟩
  rw [isOptimalCoordStressSeriation_iff, isCoordMooreHPMLinMinOptimal_iff]
  simp_rw [totalStress_moore_eq_mooreHPMObjective A hp]
  constructor
  · intro hopt; refine ⟨hfσ, fun z' t' g' w' hf' ↦ ?_⟩
    rw [heq _ _ _ _ hfσ, heq _ _ _ _ hf']
    have hc := ((isCoordMooreHPMLinFeasible_iff _ _ _ _).mp hf').1
    rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at hc
    obtain ⟨τ, rfl, rfl, rfl⟩ := hc; exact hopt τ
  · rintro ⟨_, hmin⟩ τ
    have hfτ : IsCoordMooreHPMLinFeasible
        (ggAdjOfPerm τ) (ggLastOfPerm τ) (ggFlowOfPerm τ) (mooreProdOfPerm τ τ) :=
      (isCoordMooreHPMLinFeasible_iff _ _ _ _).mpr
        ⟨(isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn τ), fun i k j l ↦
          fortet_nonneg_of_mul (ggAdjOfPerm_isBinary τ i k) (ggAdjOfPerm_isBinary τ j l)⟩
    have hle := hmin _ _ _ _ hfτ; rwa [heq _ _ _ _ hfσ, heq _ _ _ _ hfτ] at hle

theorem IsCoordMooreHPMLinFeasible.isConjLinearized {n : ℕ}
    {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : IsCoordMooreHPMLinFeasible z t g w) (i k j l : Fin n) :
    Optimization.IsConjLinearized (z i k) (z j l) (w i k j l) := by
  obtain ⟨h1, h2, h3, _⟩ := ((isCoordMooreHPMLinFeasible_iff _ _ _ _).mp h).2 i k j l
  exact Optimization.isConjLinearized_of_fortet h1 h2 h3

/-- Minimum coordinated Moore stress equals the infimum of `coordMooreHPMLinObjective` over
`IsCoordMooreHPMLinFeasible`. -/
theorem minCoordStress_moore_eq_lin {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℝ} (hp : 0 < p) :
    minCoordStress A (mooreNeighborhood n n) p =
      sInf { v : ℝ | ∃ z t g w,
        IsCoordMooreHPMLinFeasible z t g w ∧ v = coordMooreHPMLinObjective A p z w } := by
  have heq : ∀ (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
      (w : Fin n → Fin n → Fin n → Fin n → ℝ), IsCoordMooreHPMLinFeasible z t g w →
      coordMooreHPMLinObjective A p z w = mooreHPMObjective A p z z := fun z t g w hf ↦ by
    obtain ⟨hc, hw⟩ := (isCoordMooreHPMLinFeasible_iff _ _ _ _).mp hf
    rw [isCoordHPMFeasible_iff] at hc
    have hm : IsMooreHPMLinFeasible z t g z t g w := (isMooreHPMLinFeasible_iff _ _ _ _ _ _ _).mpr
      ⟨(isHPMFeasible_iff _ _ _ _ _ _).mpr ⟨hc, hc⟩, hw⟩
    rw [coordMooreHPMLinObjective_def, coordHpmObjective_eq_hpmObjective,
      ← mooreHPMLinObjective_def, hm.mooreHPMLinObjective_eq]
  rw [minCoordStress_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    have hf : IsCoordMooreHPMLinFeasible
        (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) (mooreProdOfPerm σ σ) :=
      (isCoordMooreHPMLinFeasible_iff _ _ _ _).mpr
        ⟨(isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn σ), fun i k j l ↦
          fortet_nonneg_of_mul (ggAdjOfPerm_isBinary σ i k) (ggAdjOfPerm_isBinary σ j l)⟩
    exact ⟨_, _, _, _, hf,
      (totalStress_moore_eq_mooreHPMObjective A hp σ σ).trans (heq _ _ _ _ hf).symm⟩
  · rintro ⟨z, t, g, w, hf, rfl⟩
    have hc := ((isCoordMooreHPMLinFeasible_iff _ _ _ _).mp hf).1
    rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at hc
    obtain ⟨σ, rfl, rfl, rfl⟩ := hc
    exact ⟨σ, (totalStress_moore_eq_mooreHPMObjective A hp σ σ).trans (heq _ _ _ _ hf).symm⟩

/-- Literal Moore HPM objective as printed without the factor `2` in front of the quadratic
diagonal interaction sum. -/
noncomputable def literalMooreHPMObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, vnRowWeight A p i k * zR i k) +
  (∑ j : Fin m, ∑ l ∈ Finset.univ.erase j, vnColWeight A p j l * zC j l) +
  ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
    (|A i j - A k l| ^ p + |A i l - A k j| ^ p) * zR i k * zC j l

lemma literalMooreHPMObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) :
    literalMooreHPMObjective A p zR zC =
      (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, vnRowWeight A p i k * zR i k) +
      (∑ j : Fin m, ∑ l ∈ Finset.univ.erase j, vnColWeight A p j l * zC j l) +
      ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
        (|A i j - A k l| ^ p + |A i l - A k j| ^ p) * zR i k * zC j l := by rfl

/-- Exact discrepancy between true Moore stress and `literalMooreHPMObjective`: the literal
formula undercounts the quadratic diagonal sum by one copy (`0 < p`). -/
theorem totalStress_moore_eq_literal_add_diag {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A (mooreNeighborhood n m) p σr σc =
      literalMooreHPMObjective A p (ggAdjOfPerm σr) (ggAdjOfPerm σc) +
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
          (|A i j - A k l| ^ p + |A i l - A k j| ^ p) *
            ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := by
  rw [totalStress_moore_eq A hp, literalMooreHPMObjective_def, hpmObjective_def,
    sum_erase_mul_eq_sum_mul_of_diag_zero _ _ (ggAdjOfPerm_diag σr),
    sum_erase_mul_eq_sum_mul_of_diag_zero _ _ (ggAdjOfPerm_diag σc)]
  have hquad : (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
      (|A i j - A k l| ^ p + |A i l - A k j| ^ p) * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        (|A i j - A k l| ^ p + |A i l - A k j| ^ p) *
          ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := by
    have hin : ∀ (i k : Fin n), (∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
        (|A i j - A k l| ^ p + |A i l - A k j| ^ p) * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
        ∑ j : Fin m, ∑ l : Fin m,
          (|A i j - A k l| ^ p + |A i l - A k j| ^ p) *
            ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := fun i k ↦
      sum_erase_mul_eq_sum_mul_of_diag_zero
        (Matrix.of fun j l ↦ (|A i j - A k l| ^ p + |A i l - A k j| ^ p) * ggAdjOfPerm σr i k)
        (ggAdjOfPerm σc) (ggAdjOfPerm_diag σc)
    simp_rw [hin]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ ∑ j : Fin m, ∑ l : Fin m,
      (|A i j - A k l| ^ p + |A i l - A k j| ^ p) * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l)
      (Finset.mem_univ i)
    have hzero : (∑ j : Fin m, ∑ l : Fin m, (|A i j - A i l| ^ p + |A i l - A i j| ^ p) *
        ggAdjOfPerm σr i i * ggAdjOfPerm σc j l) = 0 := by
      rw [ggAdjOfPerm_diag]; simp
    rw [hzero, zero_add] at hadd; exact hadd
  have htwo : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
      mooreDiagWeight A p i k j l * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
      2 * ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m,
        (|A i j - A k l| ^ p + |A i l - A k j| ^ p) *
          ggAdjOfPerm σr i k * ggAdjOfPerm σc j l := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mooreDiagWeight_apply]; ring
  rw [hquad, htwo]; ring

/-- Alternative pure-quadratic Moore HPM objective printed in the source text. -/
noncomputable def altMooreHPMObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
    (|A i j - A k l| ^ p + |A i l - A k j| ^ p +
      |A i j - A i l| ^ p + |A i j - A k j| ^ p) * zR i k * zC j l

lemma altMooreHPMObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) :
    altMooreHPMObjective A p zR zC =
      ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
        (|A i j - A k l| ^ p + |A i l - A k j| ^ p +
          |A i j - A i l| ^ p + |A i j - A k j| ^ p) * zR i k * zC j l := by rfl

/-- Evaluation of `altMooreHPMObjective` along permutation adjacency matrices `(ggAdjOfPerm σr,
ggAdjOfPerm σc)` as a double path-arc sum. -/
theorem altMooreHPMObjective_of_perm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    altMooreHPMObjective A p (ggAdjOfPerm σr) (ggAdjOfPerm σc) =
      ∑ r : Fin (n - 1), ∑ c : Fin (m - 1),
        (|A (σr.symm ⟨r.val, by omega⟩) (σc.symm ⟨c.val, by omega⟩) -
            A (σr.symm ⟨r.val + 1, by omega⟩) (σc.symm ⟨c.val + 1, by omega⟩)| ^ p +
          |A (σr.symm ⟨r.val, by omega⟩) (σc.symm ⟨c.val + 1, by omega⟩) -
            A (σr.symm ⟨r.val + 1, by omega⟩) (σc.symm ⟨c.val, by omega⟩)| ^ p +
          |A (σr.symm ⟨r.val, by omega⟩) (σc.symm ⟨c.val, by omega⟩) -
            A (σr.symm ⟨r.val, by omega⟩) (σc.symm ⟨c.val + 1, by omega⟩)| ^ p +
          |A (σr.symm ⟨r.val, by omega⟩) (σc.symm ⟨c.val, by omega⟩) -
            A (σr.symm ⟨r.val + 1, by omega⟩) (σc.symm ⟨c.val, by omega⟩)| ^ p) := by
  rw [altMooreHPMObjective_def]
  have hin : ∀ i k : Fin n, (∑ j : Fin m, ∑ l ∈ Finset.univ.erase j,
      (|A i j - A k l| ^ p + |A i l - A k j| ^ p + |A i j - A i l| ^ p + |A i j - A k j| ^ p) *
        ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
      (∑ c : Fin (m - 1),
        (|A i (σc.symm ⟨c.val, by omega⟩) - A k (σc.symm ⟨c.val + 1, by omega⟩)| ^ p +
          |A i (σc.symm ⟨c.val + 1, by omega⟩) - A k (σc.symm ⟨c.val, by omega⟩)| ^ p +
          |A i (σc.symm ⟨c.val, by omega⟩) - A i (σc.symm ⟨c.val + 1, by omega⟩)| ^ p +
          |A i (σc.symm ⟨c.val, by omega⟩) - A k (σc.symm ⟨c.val, by omega⟩)| ^ p)) *
        ggAdjOfPerm σr i k := fun i k ↦ by
    have heq := sum_erase_mul_ggAdjOfPerm_eq (Matrix.of fun j l ↦
      (|A i j - A k l| ^ p + |A i l - A k j| ^ p + |A i j - A i l| ^ p + |A i j - A k j| ^ p) *
        ggAdjOfPerm σr i k) σc
    dsimp at heq; rw [heq, Finset.sum_mul]
  simp_rw [hin]
  exact sum_erase_mul_ggAdjOfPerm_eq (Matrix.of fun i k ↦ ∑ c : Fin (m - 1),
    (|A i (σc.symm ⟨c.val, by omega⟩) - A k (σc.symm ⟨c.val + 1, by omega⟩)| ^ p +
      |A i (σc.symm ⟨c.val + 1, by omega⟩) - A k (σc.symm ⟨c.val, by omega⟩)| ^ p +
      |A i (σc.symm ⟨c.val, by omega⟩) - A i (σc.symm ⟨c.val + 1, by omega⟩)| ^ p +
      |A i (σc.symm ⟨c.val, by omega⟩) - A k (σc.symm ⟨c.val, by omega⟩)| ^ p)) σr

end MooreStressHPM

/-! ### Section 3.3: Measure of Effectiveness and Theorem 2 -/

section MeasureOfEffectivenessHPM

/-- Row-graph inner-product weights `∑ j, A i j * A k j` for Measure of Effectiveness
seriation. -/
def meRowWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ ∑ j : Fin m, A i j * A k j

lemma meRowWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    meRowWeight A = Matrix.of fun i k ↦ ∑ j : Fin m, A i j * A k j := by rfl

@[simp]
lemma meRowWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i k : Fin n) :
    meRowWeight A i k = ∑ j : Fin m, A i j * A k j := by rfl

lemma meRowWeight_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i k : Fin n) :
    meRowWeight A i k = meRowWeight A k i := by simp_rw [meRowWeight_apply, mul_comm]

theorem meRowWeight_eq_mul_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    meRowWeight A = A * A.transpose := by ext; simp [Matrix.mul_apply]

/-- Column-graph inner-product weights `∑ i, A i j * A i l` for Measure of Effectiveness
seriation. -/
def meColWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l ↦ ∑ i : Fin n, A i j * A i l

lemma meColWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    meColWeight A = Matrix.of fun j l ↦ ∑ i : Fin n, A i j * A i l := by rfl

@[simp]
lemma meColWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j l : Fin m) :
    meColWeight A j l = ∑ i : Fin n, A i j * A i l := by rfl

lemma meColWeight_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j l : Fin m) :
    meColWeight A j l = meColWeight A l j := by simp_rw [meColWeight_apply, mul_comm]

theorem meColWeight_eq_transpose_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    meColWeight A = A.transpose * A := by ext; simp [Matrix.mul_apply]

private lemma sum_adjacent_rows_eq_ggAdj {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    (∑ k : Fin n, ∑ l : Fin m, if h : k.val + 1 < n then
      reorderMatrix A σr σc k l * reorderMatrix A σr σc ⟨k.val + 1, h⟩ l else 0) =
      ∑ i : Fin n, ∑ k : Fin n, meRowWeight A i k * ggAdjOfPerm σr i k := by
  rw [sum_mul_ggAdjOfPerm_eq]
  have hdite : ∀ k : Fin n, (∑ l : Fin m, if h : k.val + 1 < n then
      reorderMatrix A σr σc k l * reorderMatrix A σr σc ⟨k.val + 1, h⟩ l else 0) =
      if h : k.val + 1 < n then
        ∑ l : Fin m, reorderMatrix A σr σc k l * reorderMatrix A σr σc ⟨k.val + 1, h⟩ l
      else 0 := fun k ↦ by split_ifs <;> simp
  simp_rw [hdite]
  cases n with
  | zero => simp
  | succ r =>
    rw [Fin.sum_univ_castSucc]
    simp only [show ¬((Fin.last r : Fin (r + 1)).val + 1 < r + 1) by simp, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : p.castSucc.val + 1 < r + 1 := by simp [Fin.val_castSucc]
    simp only [hp, ↓reduceDIte, reorderMatrix_apply, meRowWeight_apply]
    conv_rhs => rw [← Equiv.sum_comp σc.symm]
    rfl

/-- McCormick's Measure of Effectiveness on `reorderMatrix A σr σc` equals the two-graph
Hamiltonian path model objective with weights `(meRowWeight A, meColWeight A)`. -/
theorem measureOfEffectiveness_reorderMatrix_eq_hpmObjective {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    measureOfEffectiveness (reorderMatrix A σr σc) =
      hpmObjective (meRowWeight A) (meColWeight A) (ggAdjOfPerm σr) (ggAdjOfPerm σc) := by
  rw [measureOfEffectiveness_eq_adjacent_sum, hpmObjective_def]
  have hcol : (∑ k : Fin n, ∑ l : Fin m, if h : l.val + 1 < m then
      reorderMatrix A σr σc k l * reorderMatrix A σr σc k ⟨l.val + 1, h⟩ else 0) =
      ∑ j : Fin m, ∑ l : Fin m, meColWeight A j l * ggAdjOfPerm σc j l := by
    rw [Finset.sum_comm]
    simpa [reorderMatrix_apply, meRowWeight_apply, meColWeight_apply] using
      sum_adjacent_rows_eq_ggAdj A.transpose σc σr
  rw [hcol, sum_adjacent_rows_eq_ggAdj, add_comm]

/-- Permutation-objective form of `measureOfEffectiveness_reorderMatrix_eq_hpmObjective`. -/
theorem measureOfEffectiveness_reorderMatrix_eq_permHpmObjective {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    measureOfEffectiveness (reorderMatrix A σr σc) =
      permHpmObjective (meRowWeight A) (meColWeight A) σr σc := by
  rw [measureOfEffectiveness_reorderMatrix_eq_hpmObjective, hpmObjective_of_perm]

/-- Equivalence between optimal Measure of Effectiveness seriation and maximization optimality in
the two-graph Gavish–Graves Hamiltonian path model (`IsHPMMaxOptimal`). -/
theorem thm_2_measureOfEffectiveness_hpm_equiv {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalEffectivenessSeriation A σr σc ↔
      IsHPMMaxOptimal (meRowWeight A) (meColWeight A)
        (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) := by
  rw [isOptimalEffectivenessSeriation_iff, isHPMMaxOptimal_of_perm_iff hn hm]
  simp_rw [measureOfEffectiveness_reorderMatrix_eq_permHpmObjective, permHpmObjective_def]
  exact ⟨fun hopt ↦ ⟨fun τr ↦ by linarith [hopt τr σc], fun τc ↦ by linarith [hopt σr τc]⟩,
    fun ⟨hR, hC⟩ τr τc ↦ add_le_add (hR τr) (hC τc)⟩

/-- Equivalence between optimal Measure of Effectiveness seriation and finding two maximum-weight
Hamiltonian walks with weights `meRowWeight A` and `meColWeight A`. -/
theorem thm_2_measureOfEffectiveness_hamiltonianWalk_equiv {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalEffectivenessSeriation A σr σc ↔
      IsMaxHamiltonianWalk (meRowWeight A) (hamiltonianWalkOfPerm hn σr) ∧
        IsMaxHamiltonianWalk (meColWeight A) (hamiltonianWalkOfPerm hm σc) := by
  rw [thm_2_measureOfEffectiveness_hpm_equiv hn hm A, isHPMMaxOptimal_of_perm_iff hn hm,
    isMaxHamiltonianWalk_hamiltonianWalkOfPerm_iff hn,
    isMaxHamiltonianWalk_hamiltonianWalkOfPerm_iff hm]

/-- Reverse Hamiltonian-walk formulation for Measure of Effectiveness maximization. -/
theorem thm_2_measureOfEffectiveness_of_hamiltonianWalks {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {uR vR : Fin n} {pR : (SimpleGraph.completeGraph (Fin n)).Walk uR vR} (hpR : pR.IsHamiltonian)
    {uC vC : Fin m} {pC : (SimpleGraph.completeGraph (Fin m)).Walk uC vC}
    (hpC : pC.IsHamiltonian) :
    IsMaxHamiltonianWalk (meRowWeight A) pR ∧ IsMaxHamiltonianWalk (meColWeight A) pC ↔
      IsOptimalEffectivenessSeriation A
        (permOfHamiltonianWalk hpR) (permOfHamiltonianWalk hpC) := by
  rw [thm_2_measureOfEffectiveness_hamiltonianWalk_equiv (Fin.pos uR) (Fin.pos uC) A,
    isMaxHamiltonianWalk_iff_of_perm _ hpR, isMaxHamiltonianWalk_iff_of_perm _ hpC]

/-- Maximum Measure of Effectiveness equals the supremum of `hpmObjective` over
`IsHPMFeasible`. -/
theorem maxEffectiveness_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    maxEffectiveness A =
      sSup { v : ℝ | ∃ zR tR gR zC tC gC, IsHPMFeasible zR tR gR zC tC gC ∧
        v = hpmObjective (meRowWeight A) (meColWeight A) zR zC } := by
  rw [maxEffectiveness_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  refine ⟨fun ⟨σr, σc, h⟩ ↦ ⟨_, _, _, _, _, _, (isHPMFeasible_iff _ _ _ _ _ _).mpr
    ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩,
    h.symm.trans (measureOfEffectiveness_reorderMatrix_eq_hpmObjective A σr σc)⟩, ?_⟩
  rintro ⟨zR, tR, gR, zC, tC, gC, hfeas, rfl⟩
  rw [isHPMFeasible_iff_exists_perm hn hm] at hfeas
  obtain ⟨⟨σr, rfl, rfl, rfl⟩, ⟨σc, rfl, rfl, rfl⟩⟩ := hfeas
  exact ⟨σr, σc, measureOfEffectiveness_reorderMatrix_eq_hpmObjective A σr σc⟩

/-- Maximum Measure of Effectiveness decomposes additively into the maximum row Hamiltonian walk
weight plus the maximum column Hamiltonian walk weight. -/
theorem maxEffectiveness_eq_add_maxWalkWeight {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    maxEffectiveness A =
      sSup (Set.range fun w :
          Σ u v : Fin n, { q : (SimpleGraph.completeGraph (Fin n)).Walk u v // q.IsHamiltonian } ↦
          walkWeight (meRowWeight A) w.2.2.1) +
        sSup (Set.range fun w :
          Σ u v : Fin m, { q : (SimpleGraph.completeGraph (Fin m)).Walk u v // q.IsHamiltonian } ↦
          walkWeight (meColWeight A) w.2.2.1) := by
  classical
  obtain ⟨σr, _, hmaxR⟩ := Finset.exists_max_image Finset.univ
    (fun τ : Equiv.Perm (Fin n) ↦ walkWeight (meRowWeight A) (hamiltonianWalkOfPerm hn τ))
    ⟨1, Finset.mem_univ _⟩
  obtain ⟨σc, _, hmaxC⟩ := Finset.exists_max_image Finset.univ
    (fun τ : Equiv.Perm (Fin m) ↦ walkWeight (meColWeight A) (hamiltonianWalkOfPerm hm τ))
    ⟨1, Finset.mem_univ _⟩
  have hwR : IsMaxHamiltonianWalk (meRowWeight A) (hamiltonianWalkOfPerm hn σr) :=
    (isMaxHamiltonianWalk_hamiltonianWalkOfPerm_iff hn _ σr).mpr fun τ ↦ by
      simpa [walkWeight_hamiltonianWalkOfPerm] using hmaxR τ (Finset.mem_univ _)
  have hwC : IsMaxHamiltonianWalk (meColWeight A) (hamiltonianWalkOfPerm hm σc) :=
    (isMaxHamiltonianWalk_hamiltonianWalkOfPerm_iff hm _ σc).mpr fun τ ↦ by
      simpa [walkWeight_hamiltonianWalkOfPerm] using hmaxC τ (Finset.mem_univ _)
  have hopt := (thm_2_measureOfEffectiveness_hamiltonianWalk_equiv hn hm A σr σc).mpr ⟨hwR, hwC⟩
  have heq_max : measureOfEffectiveness (reorderMatrix A σr σc) = maxEffectiveness A := by
    refine le_antisymm (le_maxEffectiveness A σr σc) ?_
    rw [maxEffectiveness_def]
    exact csSup_le ⟨measureOfEffectiveness (reorderMatrix A 1 1), (1, 1), rfl⟩
      fun _ ⟨⟨τr, τc⟩, hx⟩ ↦ hx ▸ (isOptimalEffectivenessSeriation_iff A σr σc).mp hopt τr τc
  rw [← heq_max, measureOfEffectiveness_reorderMatrix_eq_permHpmObjective, permHpmObjective_def,
    ← walkWeight_hamiltonianWalkOfPerm hn, ← walkWeight_hamiltonianWalkOfPerm hm,
    sSup_walkWeight_eq_of_isMax hn _ σr hwR, sSup_walkWeight_eq_of_isMax hm _ σc hwC]

/-- Coordinated Measure of Effectiveness (`σr = σc`) equals `coordHpmObjective`. -/
theorem measureOfEffectiveness_coord_eq_coordHpmObjective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    measureOfEffectiveness (reorderMatrix A σ σ) =
      coordHpmObjective (meRowWeight A) (meColWeight A) (ggAdjOfPerm σ) := by
  rw [measureOfEffectiveness_reorderMatrix_eq_hpmObjective, coordHpmObjective_eq_hpmObjective]

/-- Coordinated Measure of Effectiveness maximization (`σr = σc`) is equivalent to maximizing
`coordHpmObjective (meRowWeight A) (meColWeight A)` over `IsCoordHPMFeasible`. -/
theorem isOptimalCoordEffectivenessSeriation_iff_coordHPM {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordEffectivenessSeriation A σ ↔
      IsCoordHPMFeasible n (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) ∧
        ∀ z' t' g', IsCoordHPMFeasible n z' t' g' →
          coordHpmObjective (meRowWeight A) (meColWeight A) z' ≤
            coordHpmObjective (meRowWeight A) (meColWeight A) (ggAdjOfPerm σ) := by
  rw [isOptimalCoordEffectivenessSeriation_iff]
  simp_rw [measureOfEffectiveness_coord_eq_coordHpmObjective]
  refine ⟨fun hopt ↦ ⟨(isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn σ),
    fun z' t' g' hfeas ↦ ?_⟩, fun ⟨_, hmax⟩ τ ↦ hmax _ _ _
      ((isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn τ))⟩
  rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at hfeas
  obtain ⟨τ, rfl, rfl, rfl⟩ := hfeas; exact hopt τ

/-- Coordinated Measure of Effectiveness maximization is equivalent to finding a maximum-weight
Hamiltonian walk with combined edge weights `meRowWeight A + meColWeight A`. -/
theorem isOptimalCoordEffectivenessSeriation_iff_hamiltonianWalk {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordEffectivenessSeriation A σ ↔
      IsMaxHamiltonianWalk (meRowWeight A + meColWeight A) (hamiltonianWalkOfPerm hn σ) := by
  rw [isOptimalCoordEffectivenessSeriation_iff, isMaxHamiltonianWalk_hamiltonianWalkOfPerm_iff hn]
  simp_rw [measureOfEffectiveness_coord_eq_coordHpmObjective, coordHpmObjective_of_perm,
    permCoordHpmObjective_def, Matrix.add_apply]

/-- Maximum coordinated Measure of Effectiveness equals the supremum of `coordHpmObjective` over
`IsCoordHPMFeasible`. -/
theorem maxCoordEffectiveness_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    maxCoordEffectiveness A =
      sSup { v : ℝ | ∃ z t g, IsCoordHPMFeasible n z t g ∧
        v = coordHpmObjective (meRowWeight A) (meColWeight A) z } := by
  rw [maxCoordEffectiveness_def]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, h⟩ ↦ ⟨_, _, _, (isCoordHPMFeasible_iff _ _ _ _).mpr (isGGFeasible_of_perm hn σ),
    h.symm.trans (measureOfEffectiveness_coord_eq_coordHpmObjective A σ)⟩, ?_⟩
  rintro ⟨z, t, g, hfeas, rfl⟩
  rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at hfeas
  obtain ⟨σ, rfl, rfl, rfl⟩ := hfeas
  exact ⟨σ, measureOfEffectiveness_coord_eq_coordHpmObjective A σ⟩

end MeasureOfEffectivenessHPM

end Papers.arxiv_2506_19821
