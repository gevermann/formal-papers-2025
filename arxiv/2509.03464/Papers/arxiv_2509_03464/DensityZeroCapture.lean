module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.CoordinateMatching
public import Papers.arxiv_2509_03464.Density
public import Papers.arxiv_2509_03464.Defs

/-!
# Winning Sets of Positive and Zero Density in $\mathbb{Z}^n$

This module formalizes the density-$1/2$ positive and negative examples in $\mathbb{Z}^2$ and the
existence of density-zero winning sets of cops in $\mathbb{Z}^n$ ($n \ge 1$) from Fontenot,
Nguyen, and Olsen (`arXiv:2509.03464`).

## Main declarations

- **Density-$1/2$ configurations in $\mathbb{Z}^2$**:
  - `Papers.arxiv_2509_03464.not_isWinningCopSet_upperHalfPlane`: the upper half-plane in
    $\mathbb{Z}^2$ (density $1/2$) is not a winning cop set.
  - `Papers.arxiv_2509_03464.isWinningCopSet_evenLines`: the union of even horizontal lines in
    $\mathbb{Z}^2$ (density $1/2$) is a winning cop set.
- **Density-zero winning cop set in $\mathbb{Z}^n$**:
  - `Papers.arxiv_2509_03464.isWinningCopSet_expAxisCopSet`: for every `1 ≤ n`, the exponential
    axis cop set `expAxisCopSet n` is a winning cop set on `SimpleGraph.intLatticeGraph n`.
  - `Papers.arxiv_2509_03464.exists_copStrategy_expAxisCopSet`: existence of a winning causal cop
    strategy starting from `expAxisCopSet n` for `1 ≤ n`.
  - `Papers.arxiv_2509_03464.exists_density_zero_isWinningCopSet`: for every `1 ≤ n`, there
    exists a winning cop set in $\mathbb{Z}^n$ having asymptotic box density $0$.
  - `Papers.arxiv_2509_03464.expAxisCopSet_three_nonempty_and_density_zero`: unconditional witness
    in $\mathbb{Z}^3$ showing `expAxisCopSet 3` is nonempty, has density $0$, and is winning.

## Source correspondence

Corresponds to `main-12.tex` (`arXiv:2509.03464`):
- Lines 220, 296 (density-$1/2$ upper half-plane fails to capture, whereas density-$1/2$ even
  horizontal lines capture any robber): `not_isWinningCopSet_upperHalfPlane`,
  `isWinningCopSet_evenLines`.
- Theorem 1 (`lines 355–456`, density-zero winning set of cops in $\mathbb{Z}^n$):
  `isWinningCopSet_expAxisCopSet`, `exists_copStrategy_expAxisCopSet`,
  `exists_density_zero_isWinningCopSet`.
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid

/-! ### Density-1/2 Non-Winning and Winning Configurations in $\mathbb{Z}^2$ -/

section HalfPlaneAndEvenLines

/-- The upper half-plane `upperHalfPlane` in $\mathbb{Z}^2$ (which has density $1/2$ by
`hasDensity_upperHalfPlane`) is not a winning cop set: starting at $(0, -2)$ and moving one unit
downward at each step, the robber evades capture indefinitely. -/
theorem not_isWinningCopSet_upperHalfPlane :
    ¬ (SimpleGraph.intLatticeGraph 2).IsWinningCopSet upperHalfPlane := by
  rw [SimpleGraph.isWinningCopSet_iff]
  let I : ℕ → (upperHalfPlane → Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop :=
    fun t c r ↦ r = ![0, -2 - (t : ℤ)] ∧ ∀ u : upperHalfPlane, intL1Dist (c u) u.1 ≤ t
  refine SimpleGraph.not_isWinningCopConfig_of_invariant I
    (c₀ := Subtype.val) (r₀ := ![0, -2]) ?_ ?_ ?_
  · refine ⟨by simp, fun u ↦ ?_⟩
    rw [intL1Dist_self]
  · rintro t c r ⟨hr, hdist⟩ ⟨u, hcu⟩
    have hu1 : 0 ≤ u.1 1 := mem_upperHalfPlane.mp u.2
    have hinf : intLInfDist (c u) u.1 ≤ t := (intLInfDist_le_intL1Dist (c u) u.1).trans (hdist u)
    have hcoord : ((c u) 1 - u.1 1).natAbs ≤ t := (intLInfDist_le_iff.mp hinf) 1
    have hcu1 : (c u) 1 = -2 - (t : ℤ) := by
      have h1 := congr_fun hcu 1
      simpa [hr] using h1
    rw [hcu1] at hcoord
    omega
  · rintro t c r ⟨hr, hdist⟩
    let r' : Fin 2 → ℤ := ![0, -2 - ((t + 1 : ℕ) : ℤ)]
    refine ⟨r', .inr ?_, fun c' hc' ↦ ⟨rfl, fun u ↦ ?_⟩⟩
    · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def,
        show r - r' = intAxisPoint 2 1 1 by
          ext i; fin_cases i <;> simp [hr, r'],
        intL1Norm_intAxisPoint]
      rfl
    · have hstep := (SimpleGraph.isLegalCopStep_iff.mp hc') u
      rw [SimpleGraph.isStepOrStay_iff] at hstep
      rcases hstep with heq | hadj
      · exact heq ▸ (hdist u).trans (Nat.le_succ t)
      · have h1 : intL1Dist (c' u) (c u) = 1 := by
          rw [intL1Dist_comm]
          exact SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj
        calc
          intL1Dist (c' u) u.1
            ≤ intL1Dist (c' u) (c u) + intL1Dist (c u) u.1 := intL1Dist_triangle _ _ _
          _ ≤ 1 + t := Nat.add_le_add (le_of_eq h1) (hdist u)
          _ = t + 1 := Nat.add_comm 1 t

/-- The union of even horizontal lines `evenLines` in $\mathbb{Z}^2$ (which has density $1/2$ by
`hasDensity_evenLines`) is a winning cop set. -/
theorem isWinningCopSet_evenLines :
    (SimpleGraph.intLatticeGraph 2).IsWinningCopSet evenLines := by
  rw [SimpleGraph.isWinningCopSet_iff, SimpleGraph.isWinningCopConfig_iff]
  intro r₀
  by_cases hr₀ : Even (r₀ 1)
  · exact .caught ⟨⟨r₀, mem_evenLines.mpr hr₀⟩, rfl⟩
  · refine SimpleGraph.RobberFirstCaptures.of_forall_exists fun r' _ ↦ ?_
    by_cases hr'even : Even (r' 1)
    · exact ⟨Subtype.val, (SimpleGraph.intLatticeGraph 2).isLegalCopStep_refl _,
        .caught ⟨⟨r', mem_evenLines.mpr hr'even⟩, rfl⟩⟩
    · let c₀ : Fin 2 → ℤ := ![r' 0, r' 1 + 1]
      have hc₀ : c₀ ∈ evenLines := by
        rw [mem_evenLines]
        simpa [c₀] using Int.even_add_one.mpr hr'even
      let u₀ : evenLines := ⟨c₀, hc₀⟩
      let c' : evenLines → Fin 2 → ℤ := Function.update Subtype.val u₀ r'
      refine ⟨c', ?_, .caught ⟨u₀, Function.update_self u₀ r' Subtype.val⟩⟩
      rw [SimpleGraph.isLegalCopStep_iff]
      intro u
      by_cases hu : u = u₀
      · subst hu
        dsimp only [c']
        rw [Function.update_self]
        refine .inr ?_
        rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def,
          show u₀.1 - r' = intAxisPoint 2 1 1 by
            ext i; fin_cases i <;> simp [u₀, c₀],
          intL1Norm_intAxisPoint]
        rfl
      · dsimp only [c']
        rw [Function.update_of_ne hu]
        exact (SimpleGraph.intLatticeGraph 2).isStepOrStay_refl u.1

end HalfPlaneAndEvenLines

/-! ### Theorem 1: Density-Zero Winning Cop Set in $\mathbb{Z}^n$ -/

section DensityZeroCapture

/-- For every dimension `n ≥ 1`, the exponential axis cop configuration `expAxisCopSet n` is a
winning cop set on `SimpleGraph.intLatticeGraph n`. -/
theorem isWinningCopSet_expAxisCopSet {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.intLatticeGraph n).IsWinningCopSet (expAxisCopSet n) := by
  rw [SimpleGraph.isWinningCopSet_iff]
  refine isWinningCopConfig_of_forall_inL1Cone hn
    (Subtype.val : expAxisCopSet n → Fin n → ℤ) fun r₀ ↦ ?_
  let N : ℕ := intL1Norm r₀ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hlt_pow : intL1Norm r₀ < 2 ^ N :=
    (Nat.lt_succ_self (intL1Norm r₀)).trans Nat.lt_two_pow_self
  have hpow_ge2 : (2 : ℤ) ≤ (2 ^ N : ℤ) := by
    have h2 : 2 ≤ 2 ^ N := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN1
    exact_mod_cast h2
  let f : Fin n × Bool → expAxisCopSet n := fun p ↦
    if p.2 then
      ⟨intAxisPoint n p.1 (2 ^ N : ℤ), intAxisPoint_two_pow_mem_expAxisCopSet p.1 hN1⟩
    else
      ⟨-intAxisPoint n p.1 (2 ^ N : ℤ), neg_intAxisPoint_two_pow_mem_expAxisCopSet p.1 hN1⟩
  refine ⟨f, fun p₁ p₂ hp ↦ ?_, fun ⟨i, b⟩ ↦ ?_⟩
  · have hval : (f p₁).1 = (f p₂).1 := congrArg Subtype.val hp
    have hcoord : p₁.1 = p₂.1 := by
      by_contra hne
      have h1 := congr_fun hval p₁.1
      have hp₂_zero : (f p₂).1 p₁.1 = 0 := by
        cases hb₂ : p₂.2 <;> simp [f, hb₂, hne]
      rw [hp₂_zero] at h1
      cases hb₁ : p₁.2
      · simp only [f, hb₁, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply,
          intAxisPoint_apply_self] at h1
        omega
      · simp only [f, hb₁, ↓reduceIte, intAxisPoint_apply_self] at h1
        omega
    have hsign : p₁.2 = p₂.2 := by
      have h1 := congr_fun hval p₁.1
      cases hb₁ : p₁.2 <;> cases hb₂ : p₂.2
      · rfl
      · simp only [f, hb₁, hb₂, hcoord, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply,
          intAxisPoint_apply_self] at h1
        omega
      · simp only [f, hb₁, hb₂, hcoord, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply,
          intAxisPoint_apply_self] at h1
        omega
      · rfl
    exact Prod.ext hcoord hsign
  · dsimp only
    have hsum_erase :
        (∑ j ∈ Finset.univ.erase i, (((f (i, b)).1 j - r₀ j).natAbs : ℤ)) + |r₀ i| =
          (intL1Norm r₀ : ℤ) := by
      have hcongr : ∑ j ∈ Finset.univ.erase i, (((f (i, b)).1 j - r₀ j).natAbs : ℤ) =
          ∑ j ∈ Finset.univ.erase i, |r₀ j| := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hfz : (f (i, b)).1 j = 0 := by
          cases b <;> simp [f, hji]
        rw [hfz, zero_sub, Int.natAbs_neg, Int.natCast_natAbs]
      rw [hcongr, natCast_intL1Norm,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ |r₀ j|) (Finset.mem_univ i)]
      exact add_comm _ _
    have hlt_powZ : (intL1Norm r₀ : ℤ) < (2 ^ N : ℤ) := by
      have h : (intL1Norm r₀ : ℤ) < ((2 ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt_pow
      simpa using h
    cases b
    · rw [inL1Cone_false_iff]
      have hfi : (f (i, false)).1 i = -(2 ^ N : ℤ) := by simp [f]
      have hle_abs : -r₀ i ≤ |r₀ i| := neg_le_abs (r₀ i)
      rw [hfi]
      omega
    · rw [inL1Cone_true_iff]
      have hfi : (f (i, true)).1 i = (2 ^ N : ℤ) := by simp [f]
      have hle_abs : r₀ i ≤ |r₀ i| := le_abs_self (r₀ i)
      rw [hfi]
      omega

/-- For every dimension `n ≥ 1`, there exists a winning causal cop strategy starting from the
exponential axis configuration `expAxisCopSet n`. -/
theorem exists_copStrategy_expAxisCopSet {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : (SimpleGraph.intLatticeGraph n).CopStrategy
        (Subtype.val : expAxisCopSet n → Fin n → ℤ),
      σ.Wins :=
  (SimpleGraph.isWinningCopConfig_iff_exists_copStrategy).mp
    (SimpleGraph.isWinningCopSet_iff.mp (isWinningCopSet_expAxisCopSet hn))

/-- **Density-zero winning cop set in $\mathbb{Z}^n$**: for every `n ≥ 1`, there exists a subset
`C ⊆ ℤ^n` of asymptotic box density `0` that is a winning cop set on
`SimpleGraph.intLatticeGraph n`. -/
theorem exists_density_zero_isWinningCopSet {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Set (Fin n → ℤ), HasDensity C 0 ∧ (SimpleGraph.intLatticeGraph n).IsWinningCopSet C :=
  ⟨expAxisCopSet n, hasDensity_expAxisCopSet n, isWinningCopSet_expAxisCopSet hn⟩

/-- Unconditional witness in $\mathbb{Z}^3$: `expAxisCopSet 3` is nonempty, has asymptotic box
density `0`, and is a winning cop set on `SimpleGraph.intLatticeGraph 3`. -/
theorem expAxisCopSet_three_nonempty_and_density_zero :
    (expAxisCopSet 3).Nonempty ∧
      HasDensity (expAxisCopSet 3) 0 ∧
      (SimpleGraph.intLatticeGraph 3).IsWinningCopSet (expAxisCopSet 3) :=
  ⟨⟨intAxisPoint 3 0 (2 ^ 1 : ℤ), intAxisPoint_two_pow_mem_expAxisCopSet (0 : Fin 3) le_rfl⟩,
    hasDensity_expAxisCopSet 3,
    isWinningCopSet_expAxisCopSet (by decide)⟩

end DensityZeroCapture

end Papers.arxiv_2509_03464
