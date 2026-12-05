module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilmos Totik, "The mean value property
   (corrected version)", arXiv:2502.17471 (v1), https://arxiv.org/abs/2502.17471. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.17471/README.md.
-/

public import «Papers».arxiv_2502_17471.DiscreteMeanValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Separation.Hausdorff

/-!
# Random Walks, Iterative Averaging, and the Discrete Dirichlet Problem

This module formalizes Sections 3 and 4 of Vilmos Totik's paper *The mean value property
(corrected version)* (`arXiv:2502.17471v1`), establishing:
- the discrete Dirichlet iterative averaging operator `T`, its fixed-point characterization,
  monotonicity, boundary-maximum stability, geometric contraction on finite lattice regions, and
  existence of solutions to the discrete Dirichlet problem;
- the finite-horizon simple symmetric random walk exit expectation on `ℤ × ℤ`, its identity with
  iterates of `T` applied to the boundary-extended zero fill, its convergence to the unique
  discrete Dirichlet solution, and the one-dimensional gambler's ruin problem (Problem 5).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17471

/-! ### Section 4: The Iterative Averaging Operator and Existence of Dirichlet Solutions -/

/-- One step of the discrete Dirichlet iterative averaging operator `T` on a region `G ⊆ ℤ × ℤ`:
at points of `G`, it replaces `g p` by the average of `g` at the four edge-adjacent lattice
neighbors; outside `G`, it leaves `g p` unchanged. -/
noncomputable def dirichletIterOp (G : Set (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ := by
  classical
  exact if p ∈ G then
    (1 / 4 : ℝ) * (g (p.1 - 1, p.2) + g (p.1 + 1, p.2) + g (p.1, p.2 - 1) + g (p.1, p.2 + 1))
  else g p

theorem dirichletIterOp_def (G : Set (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    dirichletIterOp G g p = by
      classical
      exact if p ∈ G then
        (1 / 4 : ℝ) *
          (g (p.1 - 1, p.2) + g (p.1 + 1, p.2) + g (p.1, p.2 - 1) + g (p.1, p.2 + 1))
      else g p := by
  simp only [dirichletIterOp]

@[simp]
theorem dirichletIterOp_of_mem {G : Set (ℤ × ℤ)} {g : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∈ G) :
    dirichletIterOp G g p =
      (1 / 4 : ℝ) *
        (g (p.1 - 1, p.2) + g (p.1 + 1, p.2) + g (p.1, p.2 - 1) + g (p.1, p.2 + 1)) := by
  rw [dirichletIterOp_def]
  split_ifs
  rfl

@[simp]
theorem dirichletIterOp_of_not_mem {G : Set (ℤ × ℤ)} {g : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∉ G) :
    dirichletIterOp G g p = g p := by
  rw [dirichletIterOp_def]
  split_ifs
  rfl

/-- The initial configuration `g₀` for the Dirichlet iteration: zero on `G` and equal to `f₀`
outside `G` (in particular on `gridBoundary G`). -/
noncomputable def initialFill (G : Set (ℤ × ℤ)) (f₀ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ := by
  classical
  exact if p ∈ G then 0 else f₀ p

theorem initialFill_def (G : Set (ℤ × ℤ)) (f₀ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    initialFill G f₀ p = by
      classical
      exact if p ∈ G then 0 else f₀ p := by
  simp only [initialFill]

@[simp]
theorem initialFill_of_mem {G : Set (ℤ × ℤ)} {f₀ : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∈ G) :
    initialFill G f₀ p = 0 := by
  rw [initialFill_def]
  split_ifs
  rfl

@[simp]
theorem initialFill_of_not_mem {G : Set (ℤ × ℤ)} {f₀ : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∉ G) :
    initialFill G f₀ p = f₀ p := by
  rw [initialFill_def]
  split_ifs
  rfl

/-! #### Fixed Points, Linearity, Monotonicity, and Sup-Norm Stability -/

/-- A function `f : ℤ × ℤ → ℝ` is a fixed point of `dirichletIterOp G` if and only if it satisfies
the discrete mean value property on `G`. -/
theorem dirichletIterOp_eq_self_iff (G : Set (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) :
    dirichletIterOp G f = f ↔ HasDiscreteMeanValueOn f G := by
  rw [hasDiscreteMeanValueOn_def]
  constructor
  · intro hfix p hp
    rw [hasDiscreteMeanValueAt_def]
    have hp_eq : dirichletIterOp G f p = f p := congrFun hfix p
    rw [dirichletIterOp_of_mem hp] at hp_eq
    exact hp_eq.symm
  · intro hmean
    ext p
    by_cases hp : p ∈ G
    · rw [dirichletIterOp_of_mem hp]
      exact ((hasDiscreteMeanValueAt_def f p).mp (hmean p hp)).symm
    · exact dirichletIterOp_of_not_mem hp

theorem dirichletIterOp_add (G : Set (ℤ × ℤ)) (g₁ g₂ : ℤ × ℤ → ℝ) :
    dirichletIterOp G (g₁ + g₂) = dirichletIterOp G g₁ + dirichletIterOp G g₂ := by
  ext p
  by_cases hp : p ∈ G
  · simp only [dirichletIterOp_of_mem hp, Pi.add_apply]
    ring
  · simp only [dirichletIterOp_of_not_mem hp, Pi.add_apply]

theorem dirichletIterOp_sub (G : Set (ℤ × ℤ)) (g₁ g₂ : ℤ × ℤ → ℝ) :
    dirichletIterOp G (g₁ - g₂) = dirichletIterOp G g₁ - dirichletIterOp G g₂ := by
  ext p
  by_cases hp : p ∈ G
  · simp only [dirichletIterOp_of_mem hp, Pi.sub_apply]
    ring
  · simp only [dirichletIterOp_of_not_mem hp, Pi.sub_apply]

theorem dirichletIterOp_smul (G : Set (ℤ × ℤ)) (c : ℝ) (g : ℤ × ℤ → ℝ) :
    dirichletIterOp G (c • g) = c • dirichletIterOp G g := by
  ext p
  by_cases hp : p ∈ G
  · simp only [dirichletIterOp_of_mem hp, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [dirichletIterOp_of_not_mem hp, Pi.smul_apply, smul_eq_mul]

theorem dirichletIterOp_zero (G : Set (ℤ × ℤ)) :
    dirichletIterOp G 0 = 0 := by
  ext p
  by_cases hp : p ∈ G
  · simp [dirichletIterOp_of_mem hp]
  · simp [dirichletIterOp_of_not_mem hp]

theorem dirichletIterOp_iterate_sub (G : Set (ℤ × ℤ)) (g₁ g₂ : ℤ × ℤ → ℝ) (n : ℕ) :
    ((dirichletIterOp G)^[n] (g₁ - g₂)) =
      ((dirichletIterOp G)^[n] g₁) - ((dirichletIterOp G)^[n] g₂) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, dirichletIterOp_sub]

theorem dirichletIterOp_iterate_of_not_mem {G : Set (ℤ × ℤ)} {g : ℤ × ℤ → ℝ} {p : ℤ × ℤ}
    (hp : p ∉ G) (n : ℕ) :
    ((dirichletIterOp G)^[n] g) p = g p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', dirichletIterOp_of_not_mem hp, ih]

/-- Order monotonicity of `dirichletIterOp G`: if `g₁ ≤ g₂` everywhere, then
`dirichletIterOp G g₁ ≤ dirichletIterOp G g₂`. -/
theorem dirichletIterOp_mono {G : Set (ℤ × ℤ)} {g₁ g₂ : ℤ × ℤ → ℝ} (hle : g₁ ≤ g₂) :
    dirichletIterOp G g₁ ≤ dirichletIterOp G g₂ := by
  intro p
  by_cases hp : p ∈ G
  · simp only [dirichletIterOp_of_mem hp]
    have h1 := hle (p.1 - 1, p.2)
    have h2 := hle (p.1 + 1, p.2)
    have h3 := hle (p.1, p.2 - 1)
    have h4 := hle (p.1, p.2 + 1)
    linarith
  · simp only [dirichletIterOp_of_not_mem hp]
    exact hle p

private lemma neighbor_mem_union_gridBoundary {G : Set (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hp : p ∈ G) (hadj : GridAdj p q) :
    q ∈ G ∪ gridBoundary G := by
  by_cases hq : q ∈ G
  · exact Or.inl hq
  · exact Or.inr ((mem_gridBoundary_iff G q).mpr ⟨hq, p, hp, hadj⟩)

/-- Uniform sup-norm stability on `G ∪ gridBoundary G`: if `|g p| ≤ M` on `G ∪ gridBoundary G`,
then `|dirichletIterOp G g p| ≤ M` on `G ∪ gridBoundary G`. -/
theorem abs_dirichletIterOp_le {G : Set (ℤ × ℤ)} {g : ℤ × ℤ → ℝ} {M : ℝ}
    (hb : ∀ p ∈ G ∪ gridBoundary G, |g p| ≤ M) :
    ∀ p ∈ G ∪ gridBoundary G, |dirichletIterOp G g p| ≤ M := by
  intro p hp
  by_cases hpG : p ∈ G
  · rw [dirichletIterOp_of_mem hpG]
    have h1 : |g (p.1 - 1, p.2)| ≤ M :=
      hb _ (neighbor_mem_union_gridBoundary hpG ((gridAdj_iff _ _).mpr (Or.inl rfl)))
    have h2 : |g (p.1 + 1, p.2)| ≤ M :=
      hb _ (neighbor_mem_union_gridBoundary hpG ((gridAdj_iff _ _).mpr (Or.inr (Or.inl rfl))))
    have h3 : |g (p.1, p.2 - 1)| ≤ M :=
      hb _ (neighbor_mem_union_gridBoundary hpG
        ((gridAdj_iff _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
    have h4 : |g (p.1, p.2 + 1)| ≤ M :=
      hb _ (neighbor_mem_union_gridBoundary hpG
        ((gridAdj_iff _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))))
    have htri : |g (p.1 - 1, p.2) + g (p.1 + 1, p.2) + g (p.1, p.2 - 1) + g (p.1, p.2 + 1)| ≤
        |g (p.1 - 1, p.2)| + |g (p.1 + 1, p.2)| + |g (p.1, p.2 - 1)| + |g (p.1, p.2 + 1)| := by
      have h12 := abs_add_le (g (p.1 - 1, p.2) + g (p.1 + 1, p.2) + g (p.1, p.2 - 1))
        (g (p.1, p.2 + 1))
      have h123 := abs_add_le (g (p.1 - 1, p.2) + g (p.1 + 1, p.2)) (g (p.1, p.2 - 1))
      have h12' := abs_add_le (g (p.1 - 1, p.2)) (g (p.1 + 1, p.2))
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  · rw [dirichletIterOp_of_not_mem hpG]
    exact hb p hp

/-! #### Geometric Contraction and Convergence on Finite Grid Regions -/

/-- `ReachesBoundaryIn G k p` holds when `p` can exit `G` in at most `k` four-neighbor lattice
steps. -/
private def ReachesBoundaryIn (G : Set (ℤ × ℤ)) : ℕ → ℤ × ℤ → Prop
  | 0, p => p ∉ G
  | k + 1, p => p ∉ G ∨ ∃ q, GridAdj p q ∧ ReachesBoundaryIn G k q

private lemma reachesBoundaryIn_mono {G : Set (ℤ × ℤ)} {k : ℕ} {p : ℤ × ℤ}
    (h : ReachesBoundaryIn G k p) :
    ReachesBoundaryIn G (k + 1) p := by
  induction k generalizing p with
  | zero => exact Or.inl h
  | succ m ih =>
    rcases h with hp | ⟨q, hadj, hq⟩
    · exact Or.inl hp
    · exact Or.inr ⟨q, hadj, ih hq⟩

private lemma abs_iterate_le_global {G : Set (ℤ × ℤ)} {h : ℤ × ℤ → ℝ} {M : ℝ}
    (h0 : ∀ p ∉ G, h p = 0) (hM : ∀ p, |h p| ≤ M) (k : ℕ) :
    ∀ p, |((dirichletIterOp G)^[k] h) p| ≤ M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (h (0, 0))) (hM (0, 0))
  induction k with
  | zero => exact hM
  | succ m ih =>
    intro p
    rw [Function.iterate_succ_apply']
    by_cases hp : p ∈ G
    · rw [dirichletIterOp_of_mem hp]
      have h1 := ih (p.1 - 1, p.2)
      have h2 := ih (p.1 + 1, p.2)
      have h3 := ih (p.1, p.2 - 1)
      have h4 := ih (p.1, p.2 + 1)
      have htri :
          |((dirichletIterOp G)^[m] h) (p.1 - 1, p.2) +
            ((dirichletIterOp G)^[m] h) (p.1 + 1, p.2) +
            ((dirichletIterOp G)^[m] h) (p.1, p.2 - 1) +
            ((dirichletIterOp G)^[m] h) (p.1, p.2 + 1)| ≤
          |((dirichletIterOp G)^[m] h) (p.1 - 1, p.2)| +
            |((dirichletIterOp G)^[m] h) (p.1 + 1, p.2)| +
            |((dirichletIterOp G)^[m] h) (p.1, p.2 - 1)| +
            |((dirichletIterOp G)^[m] h) (p.1, p.2 + 1)| := by
        have a1 := abs_add_le
          (((dirichletIterOp G)^[m] h) (p.1 - 1, p.2) +
            ((dirichletIterOp G)^[m] h) (p.1 + 1, p.2) +
            ((dirichletIterOp G)^[m] h) (p.1, p.2 - 1))
          (((dirichletIterOp G)^[m] h) (p.1, p.2 + 1))
        have a2 := abs_add_le
          (((dirichletIterOp G)^[m] h) (p.1 - 1, p.2) +
            ((dirichletIterOp G)^[m] h) (p.1 + 1, p.2))
          (((dirichletIterOp G)^[m] h) (p.1, p.2 - 1))
        have a3 := abs_add_le
          (((dirichletIterOp G)^[m] h) (p.1 - 1, p.2))
          (((dirichletIterOp G)^[m] h) (p.1 + 1, p.2))
        linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    · rw [dirichletIterOp_of_not_mem hp, dirichletIterOp_iterate_of_not_mem hp, h0 p hp, abs_zero]
      exact hM0

private lemma abs_iterate_le_of_reachesBoundaryIn {G : Set (ℤ × ℤ)} {h : ℤ × ℤ → ℝ} {M : ℝ}
    (h0 : ∀ p ∉ G, h p = 0) (hM : ∀ p, |h p| ≤ M) (k : ℕ) (p : ℤ × ℤ)
    (hreach : ReachesBoundaryIn G k p) :
    |((dirichletIterOp G)^[k] h) p| ≤ (1 - (1 / 4 : ℝ) ^ k) * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (h (0, 0))) (hM (0, 0))
  induction k generalizing p with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, sub_self, zero_mul, abs_nonpos_iff]
    exact h0 p hreach
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpow_le : (1 / 4 : ℝ) ^ (m + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hp : p ∈ G
    · rcases hreach with hp_not | ⟨q, hadj, hq_reach⟩
      · exact False.elim (hp_not hp)
      · rw [dirichletIterOp_of_mem hp]
        set u := (dirichletIterOp G)^[m] h
        have h1 : |u (p.1 - 1, p.2)| ≤ M := abs_iterate_le_global h0 hM m _
        have h2 : |u (p.1 + 1, p.2)| ≤ M := abs_iterate_le_global h0 hM m _
        have h3 : |u (p.1, p.2 - 1)| ≤ M := abs_iterate_le_global h0 hM m _
        have h4 : |u (p.1, p.2 + 1)| ≤ M := abs_iterate_le_global h0 hM m _
        have hq : |u q| ≤ (1 - (1 / 4 : ℝ) ^ m) * M := ih q hq_reach
        have hsum :
            |u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1) + u (p.1, p.2 + 1)| ≤
              (4 - (1 / 4 : ℝ) ^ m) * M := by
          have htri :
              |u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1) + u (p.1, p.2 + 1)| ≤
                |u (p.1 - 1, p.2)| + |u (p.1 + 1, p.2)| +
                  |u (p.1, p.2 - 1)| + |u (p.1, p.2 + 1)| := by
            have a1 := abs_add_le
              (u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1))
              (u (p.1, p.2 + 1))
            have a2 := abs_add_le
              (u (p.1 - 1, p.2) + u (p.1 + 1, p.2))
              (u (p.1, p.2 - 1))
            have a3 := abs_add_le (u (p.1 - 1, p.2)) (u (p.1 + 1, p.2))
            linarith
          rw [gridAdj_iff] at hadj
          rcases hadj with rfl | rfl | rfl | rfl <;> linarith
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have h_alg : (1 / 4 : ℝ) * ((4 - (1 / 4 : ℝ) ^ m) * M) =
            (1 - (1 / 4 : ℝ) ^ (m + 1)) * M := by
          rw [pow_succ]
          ring
        linarith
    · rw [dirichletIterOp_of_not_mem hp, dirichletIterOp_iterate_of_not_mem hp, h0 p hp, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr hpow_le) hM0

private lemma reachesBoundaryIn_card {G : Set (ℤ × ℤ)} (hG : G.Finite) (hreg : IsGridRegion G) :
    ∀ p ∈ G, ReachesBoundaryIn G hG.toFinset.card p := by
  classical
  rcases (isGridRegion_def G).mp hreg with ⟨hG_ne, hG_conn⟩
  let S : ℕ → Finset (ℤ × ℤ) := fun k ↦ hG.toFinset.filter (fun p ↦ ReachesBoundaryIn G k p)
  have hS_sub : ∀ k, S k ⊆ hG.toFinset := fun k ↦ Finset.filter_subset _ _
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := by
    intro k p hp
    simp only [S, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, reachesBoundaryIn_mono hp.2⟩
  have hS_le : ∀ a b, a ≤ b → S a ⊆ S b := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | @step m _ ih => exact Finset.Subset.trans ih (hS_mono m)
  have hS_eq_imp : ∀ k, S k = S (k + 1) → ∀ p ∈ G, ReachesBoundaryIn G k p := by
    intro k heq p hpG
    obtain ⟨b, hbB⟩ := gridBoundary_nonempty hG hG_ne
    rw [mem_gridBoundary_iff] at hbB
    rcases hbB with ⟨hb_notG, p₀, hp₀G, hadj₀⟩
    have hp₀_reach1 : ReachesBoundaryIn G 1 p₀ := Or.inr ⟨b, hadj₀, hb_notG⟩
    have hp₀_in_S1 : p₀ ∈ S 1 := by
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hp₀G, hp₀_reach1⟩
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      have hp₀_in_S0 : p₀ ∈ S 0 := by
        rw [hk0] at heq
        exact heq ▸ hp₀_in_S1
      have hmem := Finset.mem_filter.mp hp₀_in_S0
      exact hmem.2 (hG.mem_toFinset.mp hmem.1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
    have hp₀_in_Sm1 : p₀ ∈ S (m + 1) := hS_le 1 (m + 1) (by omega) hp₀_in_S1
    have hwalk : GridWalkIn G p₀ p := hG_conn p₀ hp₀G p hpG
    have hp_in_Sm1 : p ∈ S (m + 1) := by
      clear hp₀G hpG
      rw [gridWalkIn_iff] at hwalk
      induction hwalk with
      | refl => exact hp₀_in_Sm1
      | tail _ hstep ih =>
        rcases hstep with ⟨_, hbG, hadj_ab⟩
        rw [heq]
        simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset] at ih ⊢
        exact ⟨hbG, Or.inr ⟨_, GridAdj.symm hadj_ab, ih.2⟩⟩
    simp only [S, Finset.mem_filter] at hp_in_Sm1
    exact hp_in_Sm1.2
  have h_dichotomy : ∀ k : ℕ, (∀ p ∈ G, ReachesBoundaryIn G k p) ∨ k ≤ (S k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ih =>
      rcases ih with hall | hcard
      · exact Or.inl (fun p hp ↦ reachesBoundaryIn_mono (hall p hp))
      · by_cases heq : S m = S (m + 1)
        · exact Or.inl (fun p hp ↦ reachesBoundaryIn_mono (hS_eq_imp m heq p hp))
        · right
          have hlt : S m ⊂ S (m + 1) := lt_of_le_of_ne (hS_mono m) heq
          have hcard_lt : (S m).card < (S (m + 1)).card := Finset.card_lt_card hlt
          omega
  rcases h_dichotomy hG.toFinset.card with hall | hcard
  · exact hall
  · have heq_fin : S hG.toFinset.card = hG.toFinset :=
      Finset.eq_of_subset_of_card_le (hS_sub _) hcard
    intro p hpG
    have hp_in : p ∈ S hG.toFinset.card := by
      rw [heq_fin]
      exact hG.mem_toFinset.mpr hpG
    simp only [S, Finset.mem_filter] at hp_in
    exact hp_in.2

/-- Supremum of `|g p|` over a finite subset `G ⊆ ℤ × ℤ` (zero when `G` is empty). -/
noncomputable def regionSupNorm (G : Set (ℤ × ℤ)) (hG : G.Finite) (g : ℤ × ℤ → ℝ) : ℝ := by
  classical
  exact if hne : hG.toFinset.Nonempty then hG.toFinset.sup' hne (fun p ↦ |g p|) else 0

theorem regionSupNorm_def (G : Set (ℤ × ℤ)) (hG : G.Finite) (g : ℤ × ℤ → ℝ) :
    regionSupNorm G hG g = by
      classical
      exact if hne : hG.toFinset.Nonempty then hG.toFinset.sup' hne (fun p ↦ |g p|) else 0 := by
  simp only [regionSupNorm]

theorem regionSupNorm_nonneg (G : Set (ℤ × ℤ)) (hG : G.Finite) (g : ℤ × ℤ → ℝ) :
    0 ≤ regionSupNorm G hG g := by
  rw [regionSupNorm_def]
  split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact le_trans (abs_nonneg (g p)) (Finset.le_sup' (fun q ↦ |g q|) hp)
  · exact le_rfl

theorem abs_le_regionSupNorm {G : Set (ℤ × ℤ)} (hG : G.Finite) (g : ℤ × ℤ → ℝ)
    {p : ℤ × ℤ} (hp : p ∈ G) :
    |g p| ≤ regionSupNorm G hG g := by
  have hp_fin : p ∈ hG.toFinset := hG.mem_toFinset.mpr hp
  have hne : hG.toFinset.Nonempty := ⟨p, hp_fin⟩
  rw [regionSupNorm_def]
  split_ifs
  exact Finset.le_sup' (fun q ↦ |g q|) hp_fin

theorem regionSupNorm_le {G : Set (ℤ × ℤ)} (hG : G.Finite) (g : ℤ × ℤ → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hb : ∀ p ∈ G, |g p| ≤ M) :
    regionSupNorm G hG g ≤ M := by
  rw [regionSupNorm_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun p hp ↦ ?_
    exact hb p (hG.mem_toFinset.mp hp)
  · exact hM0

/-- `N`-step geometric contraction of `dirichletIterOp G` on functions vanishing off `G`, where
`N = hG.toFinset.card`. -/
theorem regionSupNorm_iterate_card_le {G : Set (ℤ × ℤ)} (hG : G.Finite) (hreg : IsGridRegion G)
    {h : ℤ × ℤ → ℝ} (h0 : ∀ p ∉ G, h p = 0) :
    regionSupNorm G hG ((dirichletIterOp G)^[hG.toFinset.card] h) ≤
      (1 - (1 / 4 : ℝ) ^ hG.toFinset.card) * regionSupNorm G hG h := by
  have hM0 : 0 ≤ regionSupNorm G hG h := regionSupNorm_nonneg G hG h
  have hpow_le : (1 / 4 : ℝ) ^ hG.toFinset.card ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine regionSupNorm_le hG _ (mul_nonneg (sub_nonneg.mpr hpow_le) hM0) fun p hpG ↦ ?_
  refine abs_iterate_le_of_reachesBoundaryIn h0 ?_ hG.toFinset.card p
    (reachesBoundaryIn_card hG hreg p hpG)
  intro q
  by_cases hqG : q ∈ G
  · exact abs_le_regionSupNorm hG h hqG
  · rw [h0 q hqG, abs_zero]
    exact hM0

private lemma regionSupNorm_iterate_le {G : Set (ℤ × ℤ)} (hG : G.Finite)
    {h : ℤ × ℤ → ℝ} (h0 : ∀ p ∉ G, h p = 0) (k : ℕ) :
    regionSupNorm G hG ((dirichletIterOp G)^[k] h) ≤ regionSupNorm G hG h := by
  have hM0 : 0 ≤ regionSupNorm G hG h := regionSupNorm_nonneg G hG h
  refine regionSupNorm_le hG _ hM0 fun p hpG ↦ ?_
  refine abs_iterate_le_global h0 ?_ k p
  intro q
  by_cases hqG : q ∈ G
  · exact abs_le_regionSupNorm hG h hqG
  · rw [h0 q hqG, abs_zero]
    exact hM0

private lemma regionSupNorm_iterate_mul_card_le {G : Set (ℤ × ℤ)} (hG : G.Finite)
    (hreg : IsGridRegion G) {h : ℤ × ℤ → ℝ} (h0 : ∀ p ∉ G, h p = 0) (m : ℕ) :
    regionSupNorm G hG ((dirichletIterOp G)^[m * hG.toFinset.card] h) ≤
      (1 - (1 / 4 : ℝ) ^ hG.toFinset.card) ^ m * regionSupNorm G hG h := by
  have hpow_le : (1 / 4 : ℝ) ^ hG.toFinset.card ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hq_nonneg : 0 ≤ 1 - (1 / 4 : ℝ) ^ hG.toFinset.card := sub_nonneg.mpr hpow_le
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    have h0_iter : ∀ p ∉ G, ((dirichletIterOp G)^[r * hG.toFinset.card] h) p = 0 := by
      intro p hp
      rw [dirichletIterOp_iterate_of_not_mem hp, h0 p hp]
    calc
      regionSupNorm G hG
          ((dirichletIterOp G)^[hG.toFinset.card]
            ((dirichletIterOp G)^[r * hG.toFinset.card] h))
        ≤ (1 - (1 / 4 : ℝ) ^ hG.toFinset.card) *
            regionSupNorm G hG ((dirichletIterOp G)^[r * hG.toFinset.card] h) :=
          regionSupNorm_iterate_card_le hG hreg h0_iter
      _ ≤ (1 - (1 / 4 : ℝ) ^ hG.toFinset.card) *
            ((1 - (1 / 4 : ℝ) ^ hG.toFinset.card) ^ r * regionSupNorm G hG h) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = (1 - (1 / 4 : ℝ) ^ hG.toFinset.card) ^ (r + 1) * regionSupNorm G hG h := by
          rw [pow_succ']
          ring

private lemma exponential_decay_of_vanishing_off {G : Set (ℤ × ℤ)} (hG : G.Finite)
    (hreg : IsGridRegion G) {h : ℤ × ℤ → ℝ} (h0 : ∀ p ∉ G, h p = 0) :
    ∃ (C r : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (k : ℕ) (p : ℤ × ℤ), |((dirichletIterOp G)^[k] h) p| ≤ C * r ^ k := by
  have hG_ne : G.Nonempty := ((isGridRegion_def G).mp hreg).1
  let N : ℕ := hG.toFinset.card
  have hN_pos : 0 < N := (hG.toFinset_nonempty.mpr hG_ne).card_pos
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let q₀ : ℝ := 1 - (1 / 4 : ℝ) ^ N
  have hpow_pos : 0 < (1 / 4 : ℝ) ^ N := by positivity
  have hpow_le : (1 / 4 : ℝ) ^ N ≤ 1 / 4 := by
    calc
      (1 / 4 : ℝ) ^ N ≤ (1 / 4 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hN_pos
      _ = 1 / 4 := pow_one _
  have hq₀_pos : 0 < q₀ := by dsimp [q₀]; linarith
  have hq₀_lt_one : q₀ < 1 := by dsimp [q₀]; linarith
  let r : ℝ := q₀ ^ ((1 : ℝ) / (N : ℝ))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (le_of_lt hq₀_pos) _
  have hr_lt_one : r < 1 := Real.rpow_lt_one (le_of_lt hq₀_pos) hq₀_lt_one (by positivity)
  let C : ℝ := q₀⁻¹ * regionSupNorm G hG h
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hq₀_pos)) (regionSupNorm_nonneg G hG h)
  refine ⟨C, r, hC_nonneg, hr_nonneg, hr_lt_one, fun k p ↦ ?_⟩
  by_cases hpG : p ∈ G
  · have hstep1 : |((dirichletIterOp G)^[k] h) p| ≤
        regionSupNorm G hG ((dirichletIterOp G)^[k] h) :=
      abs_le_regionSupNorm hG _ hpG
    have hk_decomp : k = (k % N) + (k / N) * N := by
      rw [Nat.add_comm, Nat.mul_comm]
      exact (Nat.div_add_mod k N).symm
    have h0_iter : ∀ x ∉ G, ((dirichletIterOp G)^[(k / N) * N] h) x = 0 := by
      intro x hx
      rw [dirichletIterOp_iterate_of_not_mem hx, h0 x hx]
    have hstep2 : regionSupNorm G hG ((dirichletIterOp G)^[k] h) ≤
        q₀ ^ (k / N) * regionSupNorm G hG h := by
      calc
        regionSupNorm G hG ((dirichletIterOp G)^[k] h)
          = regionSupNorm G hG
              ((dirichletIterOp G)^[k % N] ((dirichletIterOp G)^[(k / N) * N] h)) := by
            conv_lhs => rw [hk_decomp, Function.iterate_add_apply]
        _ ≤ regionSupNorm G hG ((dirichletIterOp G)^[(k / N) * N] h) :=
            regionSupNorm_iterate_le hG h0_iter (k % N)
        _ ≤ q₀ ^ (k / N) * regionSupNorm G hG h :=
            regionSupNorm_iterate_mul_card_le hG hreg h0 (k / N)
    have hexp_le : (k : ℝ) / (N : ℝ) ≤ ((k / N + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hN_real_pos]
      have hk_lt : k < (k / N + 1) * N := by
        rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ k hN_pos
      exact_mod_cast le_of_lt hk_lt
    have hrpow_le : q₀ ^ ((k / N + 1 : ℕ) : ℝ) ≤ q₀ ^ ((k : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hq₀_pos (le_of_lt hq₀_lt_one) hexp_le
    have hlhs_eq : q₀ ^ ((k / N + 1 : ℕ) : ℝ) = q₀ * q₀ ^ (k / N) := by
      rw [Real.rpow_natCast, pow_succ']
    have hrhs_eq : q₀ ^ ((k : ℝ) / (N : ℝ)) = r ^ k := by
      have hdiv : (k : ℝ) / (N : ℝ) = ((1 : ℝ) / (N : ℝ)) * (k : ℝ) := by ring
      rw [hdiv, Real.rpow_mul (le_of_lt hq₀_pos), Real.rpow_natCast]
    have hq_bound : q₀ ^ (k / N) ≤ q₀⁻¹ * r ^ k := by
      have hmul : q₀ * q₀ ^ (k / N) ≤ r ^ k := by linarith
      calc
        q₀ ^ (k / N) = q₀⁻¹ * (q₀ * q₀ ^ (k / N)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hq₀_pos), one_mul]
        _ ≤ q₀⁻¹ * r ^ k := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hq₀_pos))
    calc
      |((dirichletIterOp G)^[k] h) p|
        ≤ q₀ ^ (k / N) * regionSupNorm G hG h := le_trans hstep1 hstep2
      _ ≤ (q₀⁻¹ * r ^ k) * regionSupNorm G hG h :=
          mul_le_mul_of_nonneg_right hq_bound (regionSupNorm_nonneg G hG h)
      _ = C * r ^ k := by dsimp [C]; ring
  · rw [dirichletIterOp_iterate_of_not_mem hpG, h0 p hpG, abs_zero]
    exact mul_nonneg hC_nonneg (pow_nonneg hr_nonneg k)

/-- Geometric convergence of `((dirichletIterOp G)^[k] g)` on a finite lattice region `G` for any
initial function `g : ℤ × ℤ → ℝ`: the iterates converge exponentially fast to a function `f` that
agrees with `g` outside `G` and satisfies the discrete mean value property on `G`. -/
theorem tendsto_iterate_dirichletIterOp {G : Set (ℤ × ℤ)} (hG : G.Finite) (hreg : IsGridRegion G)
    (g : ℤ × ℤ → ℝ) :
    ∃ (f : ℤ × ℤ → ℝ) (C r : ℝ),
      0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ p ∉ G, f p = g p) ∧
      HasDiscreteMeanValueOn f G ∧
      (∀ (k : ℕ) (p : ℤ × ℤ), |((dirichletIterOp G)^[k] g) p - f p| ≤ C * r ^ k) ∧
      (∀ p : ℤ × ℤ,
        Filter.Tendsto (fun k ↦ ((dirichletIterOp G)^[k] g) p) Filter.atTop (nhds (f p))) := by
  have hdiff0 : ∀ p ∉ G, (dirichletIterOp G g - g) p = 0 := by
    intro p hp
    simp [dirichletIterOp_of_not_mem hp]
  obtain ⟨C₀, r, hC₀, hr0, hr1, hdecay⟩ := exponential_decay_of_vanishing_off hG hreg hdiff0
  have hstep_dist : ∀ (p : ℤ × ℤ) (k : ℕ),
      dist (((dirichletIterOp G)^[k] g) p) (((dirichletIterOp G)^[k + 1] g) p) ≤ C₀ * r ^ k := by
    intro p k
    rw [Real.dist_eq, abs_sub_comm, Function.iterate_succ_apply]
    have hlin : ((dirichletIterOp G)^[k] (dirichletIterOp G g)) p - ((dirichletIterOp G)^[k] g) p =
        ((dirichletIterOp G)^[k] (dirichletIterOp G g - g)) p := by
      rw [dirichletIterOp_iterate_sub, Pi.sub_apply]
    rw [hlin]
    exact hdecay k p
  have hlim_ex : ∀ p : ℤ × ℤ, ∃ y : ℝ,
      Filter.Tendsto (fun k ↦ ((dirichletIterOp G)^[k] g) p) Filter.atTop (nhds y) := by
    intro p
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C₀ hr1 (hstep_dist p))
  choose f hf_tendsto using hlim_ex
  let C : ℝ := C₀ / (1 - r)
  have hC_nonneg : 0 ≤ C := div_nonneg hC₀ (sub_nonneg.mpr (le_of_lt hr1))
  refine ⟨f, C, r, hC_nonneg, hr0, hr1, ?_, ?_, ?_, hf_tendsto⟩
  · intro p hpG
    have hconst :
        Filter.Tendsto (fun k ↦ ((dirichletIterOp G)^[k] g) p) Filter.atTop (nhds (g p)) := by
      have heq : (fun k ↦ ((dirichletIterOp G)^[k] g) p) = fun _ ↦ g p := by
        ext k
        exact dirichletIterOp_iterate_of_not_mem hpG k
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hf_tendsto p) hconst
  · rw [hasDiscreteMeanValueOn_def]
    intro p hpG
    rw [hasDiscreteMeanValueAt_def]
    have hshift :
        Filter.Tendsto (fun k ↦ ((dirichletIterOp G)^[k + 1] g) p) Filter.atTop (nhds (f p)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hf_tendsto p)
    have havg : Filter.Tendsto
        (fun k ↦ (1 / 4 : ℝ) *
          (((dirichletIterOp G)^[k] g) (p.1 - 1, p.2) +
           ((dirichletIterOp G)^[k] g) (p.1 + 1, p.2) +
           ((dirichletIterOp G)^[k] g) (p.1, p.2 - 1) +
           ((dirichletIterOp G)^[k] g) (p.1, p.2 + 1)))
        Filter.atTop
        (nhds ((1 / 4 : ℝ) *
          (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1)))) := by
      refine Filter.Tendsto.const_mul (1 / 4 : ℝ) ?_
      exact (((hf_tendsto _).add (hf_tendsto _)).add (hf_tendsto _)).add (hf_tendsto _)
    have heq_fn : (fun k ↦ ((dirichletIterOp G)^[k + 1] g) p) =
        (fun k ↦ (1 / 4 : ℝ) *
          (((dirichletIterOp G)^[k] g) (p.1 - 1, p.2) +
           ((dirichletIterOp G)^[k] g) (p.1 + 1, p.2) +
           ((dirichletIterOp G)^[k] g) (p.1, p.2 - 1) +
           ((dirichletIterOp G)^[k] g) (p.1, p.2 + 1))) := by
      ext k
      rw [Function.iterate_succ_apply', dirichletIterOp_of_mem hpG]
    rw [heq_fn] at hshift
    exact tendsto_nhds_unique hshift havg
  · intro k p
    have hdist := dist_le_of_le_geometric_of_tendsto r C₀ hr1 (hstep_dist p) (hf_tendsto p) k
    rw [Real.dist_eq] at hdist
    calc
      |((dirichletIterOp G)^[k] g) p - f p| ≤ C₀ * r ^ k / (1 - r) := hdist
      _ = C * r ^ k := by dsimp [C]; ring

/-- Existence and uniqueness of the discrete Dirichlet problem on a finite lattice region `G`:
for any prescribed function `f₀ : ℤ × ℤ → ℝ`, there exists a unique `f : ℤ × ℤ → ℝ` that has the
discrete mean value property on `G`, agrees with `f₀` on `gridBoundary G`, and equals `f₀` outside
`G`. -/
theorem exists_discrete_dirichlet_solution {G : Set (ℤ × ℤ)} (hG : G.Finite)
    (hreg : IsGridRegion G) (f₀ : ℤ × ℤ → ℝ) :
    ∃! f : ℤ × ℤ → ℝ,
      HasDiscreteMeanValueOn f G ∧ Set.EqOn f f₀ (gridBoundary G) ∧ (∀ p ∉ G, f p = f₀ p) := by
  have hG_ne : G.Nonempty := ((isGridRegion_def G).mp hreg).1
  obtain ⟨f, _, _, _, _, _, hout, hmean, _, _⟩ :=
    tendsto_iterate_dirichletIterOp hG hreg (initialFill G f₀)
  have hout_f₀ : ∀ p ∉ G, f p = f₀ p := by
    intro p hp
    rw [hout p hp, initialFill_of_not_mem hp]
  have hbdry : Set.EqOn f f₀ (gridBoundary G) := by
    intro p hp
    exact hout_f₀ p ((mem_gridBoundary_iff G p).mp hp).1
  refine ⟨f, ⟨hmean, hbdry, hout_f₀⟩, ?_⟩
  rintro f' ⟨hmean', hbdry', hout'⟩
  ext p
  by_cases hpG : p ∈ G
  · exact discrete_dirichlet_unique hG hreg (gridBoundary_nonempty hG hG_ne) hmean' hmean
      (hbdry'.trans hbdry.symm) (Or.inl hpG)
  · rw [hout' p hpG, hout_f₀ p hpG]

/-! ### Section 3: Random Walk Hitting Expectations and Gambler's Ruin (Problem 5) -/

/-- Finite-horizon simple symmetric random walk exit expectation on `ℤ × ℤ`: starting from `p`,
if the walk has already reached `gridBoundary G`, it stops and collects `f₀ p`; otherwise, for
`n + 1` remaining steps and `p ∈ G`, it averages the `n`-step exit expectations of the four
edge-adjacent neighbors with equal probability `1 / 4` (and gives `0` if the horizon expires inside
`G` or if `p ∉ G ∪ gridBoundary G`). -/
noncomputable def walkBoundaryExpectation (G : Set (ℤ × ℤ)) (f₀ : ℤ × ℤ → ℝ) :
    ℕ → ℤ × ℤ → ℝ
  | 0, p => by
    classical
    exact if p ∈ gridBoundary G then f₀ p else 0
  | n + 1, p => by
    classical
    exact if p ∈ gridBoundary G then f₀ p
    else if p ∈ G then
      (1 / 4 : ℝ) *
        (walkBoundaryExpectation G f₀ n (p.1 - 1, p.2) +
         walkBoundaryExpectation G f₀ n (p.1 + 1, p.2) +
         walkBoundaryExpectation G f₀ n (p.1, p.2 - 1) +
         walkBoundaryExpectation G f₀ n (p.1, p.2 + 1))
    else 0

theorem walkBoundaryExpectation_zero_def (G : Set (ℤ × ℤ)) (f₀ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    walkBoundaryExpectation G f₀ 0 p = by
      classical
      exact if p ∈ gridBoundary G then f₀ p else 0 := by
  simp only [walkBoundaryExpectation]

theorem walkBoundaryExpectation_succ_def (G : Set (ℤ × ℤ)) (f₀ : ℤ × ℤ → ℝ) (n : ℕ)
    (p : ℤ × ℤ) :
    walkBoundaryExpectation G f₀ (n + 1) p = by
      classical
      exact if p ∈ gridBoundary G then f₀ p
      else if p ∈ G then
        (1 / 4 : ℝ) *
          (walkBoundaryExpectation G f₀ n (p.1 - 1, p.2) +
           walkBoundaryExpectation G f₀ n (p.1 + 1, p.2) +
           walkBoundaryExpectation G f₀ n (p.1, p.2 - 1) +
           walkBoundaryExpectation G f₀ n (p.1, p.2 + 1))
      else 0 := by
  simp only [walkBoundaryExpectation]

@[simp]
theorem walkBoundaryExpectation_of_mem_gridBoundary {G : Set (ℤ × ℤ)} {f₀ : ℤ × ℤ → ℝ}
    {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ gridBoundary G) :
    walkBoundaryExpectation G f₀ n p = f₀ p := by
  cases n with
  | zero =>
    rw [walkBoundaryExpectation_zero_def]
    split_ifs
    rfl
  | succ m =>
    rw [walkBoundaryExpectation_succ_def]
    split_ifs
    rfl

@[simp]
theorem walkBoundaryExpectation_zero_of_not_mem_gridBoundary {G : Set (ℤ × ℤ)}
    {f₀ : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∉ gridBoundary G) :
    walkBoundaryExpectation G f₀ 0 p = 0 := by
  rw [walkBoundaryExpectation_zero_def]
  split_ifs
  rfl

@[simp]
theorem walkBoundaryExpectation_succ_of_mem {G : Set (ℤ × ℤ)} {f₀ : ℤ × ℤ → ℝ}
    {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ G) :
    walkBoundaryExpectation G f₀ (n + 1) p =
      (1 / 4 : ℝ) *
        (walkBoundaryExpectation G f₀ n (p.1 - 1, p.2) +
         walkBoundaryExpectation G f₀ n (p.1 + 1, p.2) +
         walkBoundaryExpectation G f₀ n (p.1, p.2 - 1) +
         walkBoundaryExpectation G f₀ n (p.1, p.2 + 1)) := by
  have hpB : p ∉ gridBoundary G := fun hB ↦ ((mem_gridBoundary_iff G p).mp hB).1 hp
  rw [walkBoundaryExpectation_succ_def]
  split_ifs
  rfl

@[simp]
theorem walkBoundaryExpectation_of_not_mem_union {G : Set (ℤ × ℤ)} {f₀ : ℤ × ℤ → ℝ}
    {n : ℕ} {p : ℤ × ℤ} (hp : p ∉ G ∪ gridBoundary G) :
    walkBoundaryExpectation G f₀ n p = 0 := by
  have hpG : p ∉ G := fun h ↦ hp (Or.inl h)
  have hpB : p ∉ gridBoundary G := fun h ↦ hp (Or.inr h)
  cases n with
  | zero =>
    rw [walkBoundaryExpectation_zero_def]
    split_ifs
    rfl
  | succ m =>
    rw [walkBoundaryExpectation_succ_def]
    split_ifs
    rfl

/-- On `G ∪ gridBoundary G`, the `n`-step random walk exit expectation coincides with the `n`-th
iterate of `dirichletIterOp G` applied to `initialFill G f₀`. -/
theorem walkBoundaryExpectation_eq_iterate (G : Set (ℤ × ℤ)) (f₀ : ℤ × ℤ → ℝ) (n : ℕ) :
    ∀ p ∈ G ∪ gridBoundary G,
      walkBoundaryExpectation G f₀ n p = ((dirichletIterOp G)^[n] (initialFill G f₀)) p := by
  induction n with
  | zero =>
    intro p hp
    rcases hp with hpG | hpB
    · have hpB : p ∉ gridBoundary G := fun hB ↦ ((mem_gridBoundary_iff G p).mp hB).1 hpG
      rw [walkBoundaryExpectation_zero_of_not_mem_gridBoundary hpB, Function.iterate_zero_apply,
        initialFill_of_mem hpG]
    · have hpG : p ∉ G := ((mem_gridBoundary_iff G p).mp hpB).1
      rw [walkBoundaryExpectation_of_mem_gridBoundary hpB, Function.iterate_zero_apply,
        initialFill_of_not_mem hpG]
  | succ m ih =>
    intro p hp
    rcases hp with hpG | hpB
    · rw [walkBoundaryExpectation_succ_of_mem hpG, Function.iterate_succ_apply',
        dirichletIterOp_of_mem hpG]
      have h1 := ih (p.1 - 1, p.2)
        (neighbor_mem_union_gridBoundary hpG ((gridAdj_iff _ _).mpr (Or.inl rfl)))
      have h2 := ih (p.1 + 1, p.2)
        (neighbor_mem_union_gridBoundary hpG ((gridAdj_iff _ _).mpr (Or.inr (Or.inl rfl))))
      have h3 := ih (p.1, p.2 - 1)
        (neighbor_mem_union_gridBoundary hpG
          ((gridAdj_iff _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
      have h4 := ih (p.1, p.2 + 1)
        (neighbor_mem_union_gridBoundary hpG
          ((gridAdj_iff _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [h1, h2, h3, h4]
    · have hpG : p ∉ G := ((mem_gridBoundary_iff G p).mp hpB).1
      rw [walkBoundaryExpectation_of_mem_gridBoundary hpB, dirichletIterOp_iterate_of_not_mem hpG,
        initialFill_of_not_mem hpG]

/-- As the step horizon `n → ∞`, the finite-horizon random walk exit expectation converges on
`G ∪ gridBoundary G` to the unique solution `f` of the discrete Dirichlet problem with boundary
data `f₀`, satisfying the one-step Markov conditioning equation at every point of `G`. -/
theorem tendsto_walkBoundaryExpectation {G : Set (ℤ × ℤ)} (hG : G.Finite)
    (hreg : IsGridRegion G) (f₀ : ℤ × ℤ → ℝ) :
    ∃ f : ℤ × ℤ → ℝ,
      HasDiscreteMeanValueOn f G ∧
      Set.EqOn f f₀ (gridBoundary G) ∧
      (∀ p ∈ G ∪ gridBoundary G,
        Filter.Tendsto (fun n ↦ walkBoundaryExpectation G f₀ n p) Filter.atTop (nhds (f p))) ∧
      (∀ p ∈ G, f p = (1 / 4 : ℝ) *
        (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1))) := by
  obtain ⟨f, _, _, _, _, _, hout, hmean, _, htendsto⟩ :=
    tendsto_iterate_dirichletIterOp hG hreg (initialFill G f₀)
  have hbdry : Set.EqOn f f₀ (gridBoundary G) := by
    intro p hpB
    have hpG : p ∉ G := ((mem_gridBoundary_iff G p).mp hpB).1
    rw [hout p hpG, initialFill_of_not_mem hpG]
  refine ⟨f, hmean, hbdry, ?_, ?_⟩
  · intro p hp
    have heq : (fun n ↦ walkBoundaryExpectation G f₀ n p) =
        (fun n ↦ ((dirichletIterOp G)^[n] (initialFill G f₀)) p) := by
      ext n
      exact walkBoundaryExpectation_eq_iterate G f₀ n p hp
    rw [heq]
    exact htendsto p
  · intro p hpG
    exact (hasDiscreteMeanValueAt_def f p).mp (((hasDiscreteMeanValueOn_def f G).mp hmean) p hpG)

/-! #### Problem 5: One-Dimensional Discrete Mean Value Property and Gambler's Ruin -/

/-- One-dimensional discrete mean value property on the open integer interval `(a, b)`: at every
integer `i` with `a < i < b`, `f i` is the average of `f (i - 1)` and `f (i + 1)`. -/
def HasDiscreteMeanValue1D (f : ℤ → ℝ) (a b : ℤ) : Prop :=
  ∀ i : ℤ, a < i → i < b → f i = (1 / 2 : ℝ) * (f (i - 1) + f (i + 1))

theorem hasDiscreteMeanValue1D_def (f : ℤ → ℝ) (a b : ℤ) :
    HasDiscreteMeanValue1D f a b ↔
      ∀ i : ℤ, a < i → i < b → f i = (1 / 2 : ℝ) * (f (i - 1) + f (i + 1)) :=
  Iff.rfl

@[simp]
theorem hasDiscreteMeanValue1D_iff (f : ℤ → ℝ) (a b : ℤ) :
    HasDiscreteMeanValue1D f a b ↔
      ∀ i : ℤ, a < i → i < b → f i = (2 : ℝ)⁻¹ * (f (i - 1) + f (i + 1)) := by
  simp only [hasDiscreteMeanValue1D_def, one_div]

private lemma hasDiscreteMeanValue1D_sub {f₁ f₂ : ℤ → ℝ} {a b : ℤ}
    (hf₁ : HasDiscreteMeanValue1D f₁ a b) (hf₂ : HasDiscreteMeanValue1D f₂ a b) :
    HasDiscreteMeanValue1D (f₁ - f₂) a b := by
  rw [hasDiscreteMeanValue1D_def] at hf₁ hf₂ ⊢
  intro i ha hb
  simp only [Pi.sub_apply]
  have h1 := hf₁ i ha hb
  have h2 := hf₂ i ha hb
  linarith

private lemma hasDiscreteMeanValue1D_neg {f : ℤ → ℝ} {a b : ℤ}
    (hf : HasDiscreteMeanValue1D f a b) :
    HasDiscreteMeanValue1D (-f) a b := by
  rw [hasDiscreteMeanValue1D_def] at hf ⊢
  intro i ha hb
  simp only [Pi.neg_apply]
  have h := hf i ha hb
  linarith

/-- One-dimensional interior maximum principle on `[a, b]`: if `f` has the 1D discrete mean value
property on `(a, b)` and attains its maximum over `[a, b]` at an interior point `i₀`, then `f` is
constant on `[a, b]`. -/
theorem discrete_dirichlet_1d_max_principle {f : ℤ → ℝ} {a b i₀ : ℤ}
    (hf : HasDiscreteMeanValue1D f a b) (hai₀ : a < i₀) (hi₀b : i₀ < b)
    (hi₀max : ∀ i : ℤ, a ≤ i → i ≤ b → f i ≤ f i₀) :
    ∀ i : ℤ, a ≤ i → i ≤ b → f i = f i₀ := by
  rw [hasDiscreteMeanValue1D_def] at hf
  have h0_mean := hf i₀ hai₀ hi₀b
  have h0_left_le : f (i₀ - 1) ≤ f i₀ := hi₀max (i₀ - 1) (by omega) (by omega)
  have h0_right_le : f (i₀ + 1) ≤ f i₀ := hi₀max (i₀ + 1) (by omega) (by omega)
  have h0_left : f (i₀ - 1) = f i₀ := by linarith
  have h0_right : f (i₀ + 1) = f i₀ := by linarith
  have hup : ∀ n : ℕ, i₀ + (n : ℤ) ≤ b →
      f (i₀ + (n : ℤ)) = f i₀ ∧ (i₀ + (n : ℤ) + 1 ≤ b → f (i₀ + (n : ℤ) + 1) = f i₀) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp, fun _ ↦ ?_⟩
      simpa using h0_right
    | succ k ih =>
      intro hk1
      have hk : i₀ + (k : ℤ) ≤ b := by push_cast at hk1; linarith
      obtain ⟨heq_k, hnext_k⟩ := ih hk
      have heq_k1 : f (i₀ + ((k + 1 : ℕ) : ℤ)) = f i₀ := by
        have h1 := hnext_k (by push_cast at hk1; linarith)
        have hidx : i₀ + ((k + 1 : ℕ) : ℤ) = i₀ + (k : ℤ) + 1 := by push_cast; ring
        rw [hidx]
        exact h1
      refine ⟨heq_k1, fun hk2 ↦ ?_⟩
      have hmean := hf (i₀ + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have hprev : i₀ + ((k + 1 : ℕ) : ℤ) - 1 = i₀ + (k : ℤ) := by push_cast; ring
      have hnext_le : f (i₀ + ((k + 1 : ℕ) : ℤ) + 1) ≤ f i₀ := hi₀max _ (by omega) hk2
      rw [hprev] at hmean
      linarith
  have hdown : ∀ n : ℕ, a ≤ i₀ - (n : ℤ) →
      f (i₀ - (n : ℤ)) = f i₀ ∧ (a ≤ i₀ - (n : ℤ) - 1 → f (i₀ - (n : ℤ) - 1) = f i₀) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp, fun _ ↦ ?_⟩
      simpa using h0_left
    | succ k ih =>
      intro hk1
      have hk : a ≤ i₀ - (k : ℤ) := by push_cast at hk1; linarith
      obtain ⟨heq_k, hprev_k⟩ := ih hk
      have heq_k1 : f (i₀ - ((k + 1 : ℕ) : ℤ)) = f i₀ := by
        have h1 := hprev_k (by push_cast at hk1; linarith)
        have hidx : i₀ - ((k + 1 : ℕ) : ℤ) = i₀ - (k : ℤ) - 1 := by push_cast; ring
        rw [hidx]
        exact h1
      refine ⟨heq_k1, fun hk2 ↦ ?_⟩
      have hmean := hf (i₀ - ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have hnext : i₀ - ((k + 1 : ℕ) : ℤ) + 1 = i₀ - (k : ℤ) := by push_cast; ring
      have hprev_le : f (i₀ - ((k + 1 : ℕ) : ℤ) - 1) ≤ f i₀ := hi₀max _ hk2 (by omega)
      rw [hnext] at hmean
      linarith
  intro i hai hib
  by_cases hi : i₀ ≤ i
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi)
    have hid : i = i₀ + (n : ℤ) := by linarith
    rw [hid]
    exact (hup n (by linarith)).1
  · push Not at hi
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_lt hi))
    have hid : i = i₀ - (n : ℤ) := by linarith
    rw [hid]
    exact (hdown n (by linarith)).1

private lemma discrete_dirichlet_1d_le_zero {f : ℤ → ℝ} {a b : ℤ} (hab : a < b)
    (hf : HasDiscreteMeanValue1D f a b) (hfa : f a ≤ 0) (hfb : f b ≤ 0) :
    ∀ i : ℤ, a ≤ i → i ≤ b → f i ≤ 0 := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr (le_of_lt hab)
  obtain ⟨m, hm_mem, hm_max⟩ := (Finset.Icc a b).exists_max_image f hne
  rw [Finset.mem_Icc] at hm_mem
  have hm_ub : ∀ i : ℤ, a ≤ i → i ≤ b → f i ≤ f m := fun i hai hib ↦
    hm_max i (Finset.mem_Icc.mpr ⟨hai, hib⟩)
  have hfm_le : f m ≤ 0 := by
    rcases eq_or_lt_of_le hm_mem.1 with rfl | ham
    · exact hfa
    · rcases eq_or_lt_of_le hm_mem.2 with rfl | hmb
      · exact hfb
      · have hconst := discrete_dirichlet_1d_max_principle hf ham hmb hm_ub a le_rfl
          (le_of_lt hab)
        linarith
  intro i hai hib
  exact le_trans (hm_ub i hai hib) hfm_le

/-- Uniqueness of the one-dimensional discrete Dirichlet problem on `[a, b]` (`a < b`). -/
theorem discrete_dirichlet_1d_unique {f₁ f₂ : ℤ → ℝ} {a b : ℤ} (hab : a < b)
    (hf₁ : HasDiscreteMeanValue1D f₁ a b) (hf₂ : HasDiscreteMeanValue1D f₂ a b)
    (ha : f₁ a = f₂ a) (hb : f₁ b = f₂ b) :
    ∀ i : ℤ, a ≤ i → i ≤ b → f₁ i = f₂ i := by
  have hdiff := hasDiscreteMeanValue1D_sub hf₁ hf₂
  have hdiff_a : (f₁ - f₂) a = 0 := sub_eq_zero.mpr ha
  have hdiff_b : (f₁ - f₂) b = 0 := sub_eq_zero.mpr hb
  intro i hai hib
  have hle :=
    discrete_dirichlet_1d_le_zero hab hdiff (le_of_eq hdiff_a) (le_of_eq hdiff_b) i hai hib
  have hge := discrete_dirichlet_1d_le_zero hab (hasDiscreteMeanValue1D_neg hdiff)
    (by simp [hdiff_a]) (by simp [hdiff_b]) i hai hib
  simp only [Pi.neg_apply, Pi.sub_apply, neg_sub, sub_nonpos] at hle hge
  exact le_antisymm hle hge

/-- Problem 5 (General Gambler's Ruin): if `f : ℤ → ℝ` satisfies the 1D discrete mean value
property on `(0, K)` (`0 < K`) with `f 0 = 0` and `f K = 1`, then `f k = k / K` for every
`0 ≤ k ≤ K`. -/
theorem gamblers_ruin_general {f : ℤ → ℝ} {K : ℕ} (hK : 0 < K)
    (hf : HasDiscreteMeanValue1D f 0 (K : ℤ))
    (hf0 : f 0 = 0) (hfK : f (K : ℤ) = 1) :
    ∀ k : ℕ, k ≤ K → f (k : ℤ) = (k : ℝ) / (K : ℝ) := by
  have hK_pos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℤ → ℝ := fun i ↦ (i : ℝ) / (K : ℝ)
  have hg : HasDiscreteMeanValue1D g 0 (K : ℤ) := by
    rw [hasDiscreteMeanValue1D_def]
    intro i _ _
    dsimp [g]
    push_cast
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hgK : g (K : ℤ) = 1 := by
    dsimp [g]
    push_cast
    exact div_self hK_ne
  intro k hk
  have heq := discrete_dirichlet_1d_unique hK_pos hf hg (hf0.trans hg0.symm) (hfK.trans hgK.symm)
    (k : ℤ) (Int.natCast_nonneg k) (Int.ofNat_le.mpr hk)
  simpa [g] using heq

/-- Problem 5 (`$30` vs `$100`): starting with `$30` and aiming for `$100` in a fair coin-flip
game, the winning probability is `3 / 10`. -/
theorem gamblers_ruin_30_100 {f : ℤ → ℝ}
    (hf : HasDiscreteMeanValue1D f 0 100)
    (hf0 : f 0 = 0) (hf100 : f 100 = 1) :
    f 30 = 3 / 10 := by
  have h := gamblers_ruin_general (K := 100) (by omega) hf hf0 hf100 30 (by omega)
  norm_num at h
  exact h

end Papers.arxiv_2502_17471
