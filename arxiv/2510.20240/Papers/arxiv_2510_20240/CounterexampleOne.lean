module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20240.ChaosHierarchy
public import Papers.arxiv_2510_20240.ZadehMetrics

/-!
# Natural-Density Sets and Base/Hyperspace vs. Fuzzy Chaos Counterexample

This module formalizes the density sets (`denseGapSet`, `powTwoSqSet`), discrete fibered metric
space constructors, and Example 3.5 of Subsection 3.2 of
*Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez
(`arXiv:2510.20240v2`).

## Main declarations

- **Density sets and fibered metrics**: `denseGapSet`, `zero_notMem_denseGapSet`,
  `upperNaturalDensity_denseGapSet`, `lowerNaturalDensity_denseGapSet`, `powTwoSqSet`,
  `zero_notMem_powTwoSqSet`, `fiberDist`, `fiberMetricSpace`, `natFiberMetricSpace`,
  `discreteTopology_of_fiberDist`, `discreteTopology_of_natFiberDist`,
  `mem_levelSet_zero_iff_of_discrete`, `not_isLiYorkePair_and_not_isDC3Pair_of_const_pos_dist`.
- **Base/hyperspace vs. fuzzy pair example**: `ExaOnePoint`, `exaOneMap`,
  `isDC1ModulusPair_exaOneMap_zero_one`, `isDC1Pair_exaOneMap_zero_one`,
  `isDC2ModulusPair_exaOneMap_zero_one`, `isMeanLiYorkeModulusPair_exaOneMap_zero_one`,
  `dist_iterate_exaOneMap_zero_one_le_one`, `exaOne_scrambled_finite_and_ncard_le_two`,
  `exaOne_hyperScrambled_finite`, `exaOne_hyperScrambled_ncard_le_three_pow`,
  `exaOne_hausdorffDist_ne_sup_abs_fst`.

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`), Subsection 3.2:
- `\label{Exa_1:main}` (lines 773–853): `ExaOnePoint`, `exaOneMap`,
  `isDC1ModulusPair_exaOneMap_zero_one`, `isMeanLiYorkeModulusPair_exaOneMap_zero_one`,
  `exaOne_scrambled_finite_and_ncard_le_two` (part (1)), `exaOne_hyperScrambled_finite` (part (2)),
  `exaOne_hyperScrambled_ncard_le_three_pow`.

## Formalization Notes

- In `\label{Exa_1:main}` (line 844 of `arXiv:2510.20240v2`), the proof of part (2) writes
  $d_H(K, L) = \max\{|P_1(x) - P_1(y)| \mid (x, y) \in K \times L\}$ whenever $P_1(K) \neq P_1(L)$.
  That formula does not hold in general (for example, $K = \{(0, 0), (2, 0)\}$ and
  $L = \{(0, 0), (2, 0), (3, 0)\}$ satisfy $P_1(K) \neq P_1(L)$ and $d_H(K, L) \le 1 < 3$,
  formalized in `exaOne_hausdorffDist_ne_sup_abs_fst`). However, the constancy and lower bound
  $d_H(\overline{f}^j(K), \overline{f}^j(L)) = d_H(K, L) \ge 1$ for all $j \in \mathbb{N}$ remain
  true (`dist_iterate_hyperMap_exaOneMap_eq_of_fstImage_ne`) and yield
  `exaOne_hyperScrambled_finite`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Filter Set TopologicalSpace
open scoped Nat

section DensitySets

/-- Alternating factorial block set $A = \bigcup_{k \ge 1} [(2k)!, (2k+1)!)$ in $\mathbb{N}$,
having lower natural density `0` and upper natural density `1`. -/
def denseGapSet : Set ℕ :=
  {j : ℕ | ∃ k : ℕ, 1 ≤ k ∧ (2 * k)! ≤ j ∧ j < (2 * k + 1)!}

lemma denseGapSet_def :
    denseGapSet = {j : ℕ | ∃ k : ℕ, 1 ≤ k ∧ (2 * k)! ≤ j ∧ j < (2 * k + 1)!} := rfl

/-- `0` does not belong to `denseGapSet`. -/
theorem zero_notMem_denseGapSet : (0 : ℕ) ∉ denseGapSet := by
  rintro ⟨k, -, hk, -⟩; exact (Nat.factorial_pos (2 * k)).not_ge hk

private lemma denseGapSet_contains_intervals (k : ℕ) :
    Set.Ioc ((2 * (k + 1))! - 1) ((2 * (k + 1) + 1)! - 1) ⊆ denseGapSet := by
  intro j ⟨hlo, hhi⟩
  have h1 := Nat.factorial_pos (2 * (k + 1))
  have h2 := Nat.factorial_pos (2 * (k + 1) + 1)
  exact ⟨k + 1, Nat.le_add_left 1 k, by omega, by omega⟩

private lemma Ici_sdiff_denseGapSet_contains_intervals (k : ℕ) :
    Set.Ioc ((2 * (k + 1) + 1)! - 1) ((2 * (k + 1) + 2)! - 1) ⊆ Set.Ici 1 \ denseGapSet := by
  intro j ⟨hlo, hhi⟩
  have h1 := Nat.factorial_pos (2 * (k + 1) + 1)
  have h2 := Nat.factorial_pos (2 * (k + 1) + 2)
  refine ⟨show 1 ≤ j by omega, ?_⟩
  rintro ⟨r, -, hr_lo, hr_hi⟩
  rcases le_or_gt r (k + 1) with hrk | hrk
  · have hle := Nat.factorial_le (show 2 * r + 1 ≤ 2 * (k + 1) + 1 by omega); omega
  · have hle := Nat.factorial_le (show 2 * (k + 1) + 2 ≤ 2 * r by omega); omega

private lemma tendsto_factorial_pred_div_succ_pred (s : ℕ → ℕ) (hs : ∀ k, 1 ≤ s k)
    (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ (((s k)! - 1 : ℕ) : ℝ) / (((s k + 1)! - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat 1 |>.comp hs_top)
  have hpos := Nat.factorial_pos (s k)
  have hsucc := Nat.factorial_succ (s k)
  have hle_den : s k * (s k)! ≤ (s k + 1)! - 1 := by rw [hsucc, add_mul, one_mul]; omega
  have hdiv1 : (((s k)! - 1 : ℕ) : ℝ) / (((s k + 1)! - 1 : ℕ) : ℝ) ≤
      ((s k)! : ℝ) / ((s k * (s k)! : ℕ) : ℝ) :=
    div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (s k)! 1)
      (by exact_mod_cast Nat.mul_pos (hs k) hpos) (by exact_mod_cast hle_den)
  have hfac_ne : ((s k)! : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Nat.cast_mul, div_mul_cancel_right₀ hfac_ne, ← one_div] at hdiv1
  exact hdiv1

/-- `denseGapSet` has upper natural density `1`. -/
theorem upperNaturalDensity_denseGapSet : Dynamics.upperNaturalDensity denseGapSet = 1 := by
  refine Dynamics.upperNaturalDensity_of_contains_intervals (a := fun k ↦ (2 * (k + 1))! - 1)
    (b := fun k ↦ (2 * (k + 1) + 1)! - 1) ?_ ?_ ?_ denseGapSet_contains_intervals
  · intro k; have hle := Nat.self_le_factorial (2 * (k + 1) + 1); omega
  · refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ ?_⟩
    have h1 := Nat.self_le_factorial (2 * (k + 1) + 1); omega
  · exact tendsto_factorial_pred_div_succ_pred (fun k ↦ 2 * (k + 1)) (fun _ ↦ by omega)
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)

/-- `denseGapSet` has lower natural density `0`. -/
theorem lowerNaturalDensity_denseGapSet : lowerNaturalDensity denseGapSet = 0 := by
  have hupper : Dynamics.upperNaturalDensity (Set.Ici 1 \ denseGapSet) = 1 := by
    refine Dynamics.upperNaturalDensity_of_contains_intervals
      (a := fun k ↦ (2 * (k + 1) + 1)! - 1) (b := fun k ↦ (2 * (k + 1) + 2)! - 1)
      ?_ ?_ ?_ Ici_sdiff_denseGapSet_contains_intervals
    · intro k; have hle := Nat.self_le_factorial (2 * (k + 1) + 2); omega
    · refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ ?_⟩
      have h1 := Nat.self_le_factorial (2 * (k + 1) + 2); omega
    · exact tendsto_factorial_pred_div_succ_pred (fun k ↦ 2 * (k + 1) + 1) (fun _ ↦ by omega)
        (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  rw [upperNaturalDensity_Ici_one_diff] at hupper; linarith

/-- Sparse exponential-square set $A_2 = \{2^{k^2} \mid k \ge 1\}$ in $\mathbb{N}$. -/
def powTwoSqSet : Set ℕ := {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (k ^ 2)}

lemma powTwoSqSet_def : powTwoSqSet = {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (k ^ 2)} := rfl

/-- `0` does not belong to `powTwoSqSet`. -/
theorem zero_notMem_powTwoSqSet : (0 : ℕ) ∉ powTwoSqSet := by
  rintro ⟨k, -, hk⟩; exact absurd hk (by positivity)

end DensitySets

section FiberMetricHelpers

/-- Metric distance on a type `α` fibered over `ℕ` via `fst`: `0` on the diagonal, `phi (fst x)`
on distinct points with `fst x = fst y`, and `|ψ (fst x) - ψ (fst y)|` across distinct fibers. -/
noncomputable def fiberDist {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ) (x y : α) : ℝ :=
  by classical exact
    if x = y then 0 else if fst x = fst y then phi (fst x) else |ψ (fst x) - ψ (fst y)|

/-- `fiberDist` vanishes on the diagonal. -/
lemma fiberDist_self {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ) (x : α) :
    fiberDist fst ψ phi x x = 0 := by simp [fiberDist]

/-- `fiberDist` is non-negative when `phi` is strictly positive. -/
lemma fiberDist_nonneg {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ)
    (hphi : ∀ n, 0 < phi n) (x y : α) : 0 ≤ fiberDist fst ψ phi x y := by
  classical dsimp only [fiberDist]; split_ifs
  · exact le_rfl
  · exact (hphi _).le
  · exact abs_nonneg _

/-- `fiberDist` is symmetric. -/
lemma fiberDist_comm {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ) (x y : α) :
    fiberDist fst ψ phi x y = fiberDist fst ψ phi y x := by
  classical dsimp only [fiberDist]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    by_cases hfst : fst x = fst y
    · simp [hxy, hyx, hfst]
    · simp [hxy, hyx, hfst, Ne.symm hfst, abs_sub_comm]

/-- On distinct `fst`-fibers, `fiberDist` equals `|ψ (fst x) - ψ (fst y)|`. -/
lemma fiberDist_of_fst_ne {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ) {x y : α}
    (h : fst x ≠ fst y) : fiberDist fst ψ phi x y = |ψ (fst x) - ψ (fst y)| := by
  classical have hxy : x ≠ y := fun heq ↦ h (congrArg fst heq)
  dsimp only [fiberDist]; simp [hxy, h]

/-- On equal `fst`-fibers for distinct points, `fiberDist` equals `phi (fst x)`. -/
lemma fiberDist_of_fst_eq_of_ne {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ) {x y : α}
    (h1 : fst x = fst y) (h2 : x ≠ y) : fiberDist fst ψ phi x y = phi (fst x) := by
  classical dsimp only [fiberDist]; simp [h1, h2]

/-- Triangle inequality for `fiberDist`. -/
lemma fiberDist_triangle {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ)
    (hphi : ∀ n, 0 < phi n) (htri : ∀ n k, n ≠ k → phi n ≤ 2 * |ψ n - ψ k|) (x z y : α) :
    fiberDist fst ψ phi x y ≤ fiberDist fst ψ phi x z + fiberDist fst ψ phi z y := by
  classical
  by_cases hxy : x = y
  · subst hxy; rw [fiberDist_self]
    exact add_nonneg (fiberDist_nonneg fst ψ phi hphi x z) (fiberDist_nonneg fst ψ phi hphi z x)
  · by_cases hfst : fst x = fst y
    · have hlhs : fiberDist fst ψ phi x y = phi (fst x) := by
        dsimp only [fiberDist]; simp [hxy, hfst]
      rw [hlhs]
      by_cases hz : fst z = fst x
      · by_cases hxz : x = z
        · have hrhs : fiberDist fst ψ phi z y = phi (fst x) := by
            dsimp only [fiberDist]; simp [hxz ▸ hxy, hfst, hz]
          linarith [fiberDist_nonneg fst ψ phi hphi x z, hrhs]
        · have hxz_val : fiberDist fst ψ phi x z = phi (fst x) := by
            dsimp only [fiberDist]; simp [hxz, hz.symm]
          linarith [fiberDist_nonneg fst ψ phi hphi z y]
      · have hxz_ne : fst x ≠ fst z := Ne.symm hz
        rw [fiberDist_of_fst_ne fst ψ phi hxz_ne,
          fiberDist_of_fst_ne fst ψ phi (fun h ↦ hz (h.trans hfst.symm)), ← hfst,
          abs_sub_comm (ψ (fst z)) (ψ (fst x))]
        linarith [htri (fst x) (fst z) hxz_ne]
    · rw [fiberDist_of_fst_ne fst ψ phi hfst]
      by_cases hzx : fst z = fst x
      · rw [fiberDist_of_fst_ne fst ψ phi (fun h ↦ hfst (hzx.symm.trans h)), hzx]
        linarith [fiberDist_nonneg fst ψ phi hphi x z]
      · by_cases hzy : fst z = fst y
        · rw [fiberDist_of_fst_ne fst ψ phi (fun h ↦ hzx h.symm), hzy]
          linarith [fiberDist_nonneg fst ψ phi hphi z y]
        · rw [fiberDist_of_fst_ne fst ψ phi (fun h ↦ hzx h.symm), fiberDist_of_fst_ne fst ψ phi hzy]
          exact abs_sub_le _ _ _

/-- Separation of points for `fiberDist`. -/
lemma eq_of_fiberDist_eq_zero {α : Type*} (fst : α → ℕ) (ψ phi : ℕ → ℝ)
    (hphi : ∀ n, 0 < phi n) (hsep : ∀ n m, n ≠ m → 1 ≤ |ψ n - ψ m|) {x y : α}
    (h : fiberDist fst ψ phi x y = 0) : x = y := by
  classical by_contra hxy
  dsimp only [fiberDist] at h; simp only [hxy, ↓reduceIte] at h
  split_ifs at h with hfst
  · exact (hphi (fst x)).ne' h
  · linarith [hsep (fst x) (fst y) hfst]

/-- Metric space instance constructor on a type `α` fibered over `ℕ` via `fst`. -/
@[instance_reducible] noncomputable def fiberMetricSpace {α : Type*} (fst : α → ℕ)
    (ψ phi : ℕ → ℝ) (hphi : ∀ n, 0 < phi n)
    (htri : ∀ n k, n ≠ k → phi n ≤ 2 * |ψ n - ψ k|)
    (hsep : ∀ n m, n ≠ m → 1 ≤ |ψ n - ψ m|) : MetricSpace α where
  dist := fiberDist fst ψ phi
  dist_self := fiberDist_self fst ψ phi
  dist_comm := fiberDist_comm fst ψ phi
  dist_triangle := fiberDist_triangle fst ψ phi hphi htri
  eq_of_dist_eq_zero := eq_of_fiberDist_eq_zero fst ψ phi hphi hsep

/-- Metric space constructor on `α` fibered over `ℕ` with inter-fiber distance `|n - m|`. -/
@[instance_reducible] noncomputable def natFiberMetricSpace {α : Type*} (fst : α → ℕ)
    (phi : ℕ → ℝ) (hphi : ∀ n, 0 < phi n) (hle2 : ∀ n, phi n ≤ 2) : MetricSpace α :=
  fiberMetricSpace fst Nat.cast phi hphi
    (fun n k hnk ↦ (hle2 n).trans (by
      have h1 : (1 : ℤ) ≤ |(n : ℤ) - (k : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hnk))
      linarith [show (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)| by exact_mod_cast h1]))
    (fun n m hnm ↦ by
      have h1 : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hnm))
      exact_mod_cast h1)

/-- Discrete topology criterion for a metric space whose distance equals `fiberDist`. -/
lemma discreteTopology_of_fiberDist {α : Type*} [MetricSpace α] (fst : α → ℕ)
    (ψ phi : ℕ → ℝ) (hdist : ∀ x y : α, dist x y = fiberDist fst ψ phi x y)
    (hphi : ∀ n, 0 < phi n) (hsep : ∀ n m, n ≠ m → 1 ≤ |ψ n - ψ m|) : DiscreteTopology α := by
  classical rw [discreteTopology_iff_isOpen_singleton]; intro x
  have hr : 0 < min (phi (fst x)) 1 := lt_min (hphi (fst x)) zero_lt_one
  have hball : Metric.ball x (min (phi (fst x)) 1) = {x} := by
    ext y; simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; simpa using hr⟩
    rw [dist_comm, hdist x y] at hy; by_contra hyx
    have hxy : x ≠ y := Ne.symm hyx
    dsimp only [fiberDist] at hy; simp only [hxy, ↓reduceIte] at hy
    split_ifs at hy with hfst
    · exact absurd hy (not_lt_of_ge (min_le_left _ _))
    · exact absurd hy (not_lt_of_ge ((min_le_right _ _).trans (hsep (fst x) (fst y) hfst)))
  rw [← hball]; exact Metric.isOpen_ball

/-- Discrete topology criterion for `natFiberMetricSpace`. -/
lemma discreteTopology_of_natFiberDist {α : Type*} [MetricSpace α] (fst : α → ℕ)
    (phi : ℕ → ℝ) (hdist : ∀ x y : α, dist x y = fiberDist fst Nat.cast phi x y)
    (hphi : ∀ n, 0 < phi n) : DiscreteTopology α :=
  discreteTopology_of_fiberDist fst Nat.cast phi hdist hphi fun n m hnm ↦ by
    have h1 : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hnm))
    exact_mod_cast h1

private lemma coe_levelSet_zero_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (u : NormalFuzzySet X) : (u.levelSet 0 : Set X) = {x : X | 0 < u x} := by
  rw [u.coe_levelSet_zero, (isClosed_discrete _).closure_eq]

/-- On a discrete topological space, `x ∈ u.levelSet 0` holds iff `0 < u x`. -/
lemma mem_levelSet_zero_iff_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (u : NormalFuzzySet X) (x : X) : x ∈ u.levelSet 0 ↔ 0 < u x := by
  change x ∈ (u.levelSet 0 : Set X) ↔ 0 < u x
  rw [coe_levelSet_zero_of_discrete, Set.mem_ofPred_eq]

/-- Any pair whose forward iterate distances equal a positive constant `c > 0` is neither a
Li-Yorke pair nor a `D3` pair. -/
lemma not_isLiYorkePair_and_not_isDC3Pair_of_const_pos_dist {X : Type*} [MetricSpace X]
    {f : X → X} {x y : X} {c : ℝ} (hc : 0 < c)
    (hconst : ∀ j : ℕ, dist (f^[j] x) (f^[j] y) = c) :
    ¬ IsLiYorkePair f x y ∧ ¬ IsDC3Pair f x y := by
  refine ⟨fun hly ↦ ?_, fun hdc3 ↦ ?_⟩
  · obtain ⟨j, hj⟩ := (proximalLimInf_eq_zero_iff.mp (isLiYorkePair_iff.mp hly).1 c hc).exists
    rw [hconst j] at hj; exact lt_irrefl c hj
  · rcases hdc3 with ⟨a, b, -, hab, hlt⟩
    have hδ := hlt ((a + b) / 2) (by linarith) (by linarith)
    have hlow : ∀ δ : ℝ, lowerDistFun f x y δ = upperDistFun f x y δ := fun δ ↦ by
      rw [lowerDistFun_def, upperDistFun_def]
      by_cases hcδ : c < δ
      · have hset : {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} = Set.Ici 1 := by
          ext j; simp [hconst j, hcδ]
        rw [hset, lowerNaturalDensity_Ici_one, upperNaturalDensity_Ici_one]
      · have hset : {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} = ∅ := by
          ext j; simp [hconst j, hcδ]
        rw [hset, lowerNaturalDensity_empty, Dynamics.upperNaturalDensity_empty]
    rw [hlow ((a + b) / 2)] at hδ; exact lt_irrefl _ hδ

private lemma nat_abs_sub_ge_one {n m : ℕ} (hnm : n ≠ m) : 1 ≤ |(n : ℝ) - (m : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hnm))
  exact_mod_cast h1

end FiberMetricHelpers

section ExampleOne

/-- Point of the metric space $\mathbb{N}_0 \times \{0, 1\}$ in the base/hyperspace vs. fuzzy pair
counterexample. -/
@[ext] structure ExaOnePoint where
  /-- First coordinate in $\mathbb{N}_0$. -/
  fst : ℕ
  /-- Binary fiber coordinate in `Fin 2`. -/
  snd : Fin 2
  deriving DecidableEq

/-- Default inhabitant `(0, 0)` of `ExaOnePoint`. -/
instance instInhabitedExaOnePoint : Inhabited ExaOnePoint := ⟨⟨0, 0⟩⟩

/-- Fiber distance weight for `ExaOnePoint`: `1 / n` on `denseGapSet` and `1` elsewhere. -/
noncomputable def exaOnePhi (n : ℕ) : ℝ :=
  by classical exact if n ∈ denseGapSet then 1 / (n : ℝ) else 1

/-- Positivity of `exaOnePhi`. -/
lemma exaOnePhi_pos (n : ℕ) : 0 < exaOnePhi n := by
  classical dsimp only [exaOnePhi]; split_ifs with hn
  · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ zero_notMem_denseGapSet (h ▸ hn); positivity
  · exact zero_lt_one

/-- Upper bound `exaOnePhi n ≤ 1`. -/
lemma exaOnePhi_le_one (n : ℕ) : exaOnePhi n ≤ 1 := by
  classical dsimp only [exaOnePhi]; split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n :=
      by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ zero_notMem_denseGapSet (h ▸ hn)
    exact div_le_one_of_le₀ hn1 (Nat.cast_nonneg n)
  · exact le_rfl

/-- Metric space structure on `ExaOnePoint` using `denseGapSet` on equal first coordinates and
`|(x.fst : ℝ) - (y.fst : ℝ)|` across distinct first coordinates. -/
noncomputable instance instMetricSpaceExaOnePoint : MetricSpace ExaOnePoint :=
  natFiberMetricSpace ExaOnePoint.fst exaOnePhi exaOnePhi_pos
    (fun n ↦ (exaOnePhi_le_one n).trans one_le_two)

/-- `ExaOnePoint` carries the discrete topology. -/
instance instDiscreteTopologyExaOnePoint : DiscreteTopology ExaOnePoint :=
  discreteTopology_of_natFiberDist ExaOnePoint.fst exaOnePhi (fun _ _ ↦ rfl) exaOnePhi_pos

@[simp, grind =] lemma exaOneDist_of_fst_ne {x y : ExaOnePoint} (h : x.fst ≠ y.fst) :
    dist x y = |(x.fst : ℝ) - (y.fst : ℝ)| :=
  fiberDist_of_fst_ne ExaOnePoint.fst Nat.cast exaOnePhi h

@[simp, grind =] lemma exaOneDist_of_fst_eq_of_ne {x y : ExaOnePoint} (h1 : x.fst = y.fst)
    (h2 : x ≠ y) :
    dist x y = by classical exact if x.fst ∈ denseGapSet then 1 / (x.fst : ℝ) else 1 := by
  classical change fiberDist ExaOnePoint.fst Nat.cast exaOnePhi x y = _
  dsimp only [fiberDist, exaOnePhi]; simp [h1, h2]

/-- Points of `ExaOnePoint` sharing their first coordinate have distance at most `1`. -/
lemma exaOneDist_le_one_of_fst_eq {x y : ExaOnePoint} (h1 : x.fst = y.fst) : dist x y ≤ 1 := by
  by_cases h2 : x = y
  · subst h2; simp
  · rw [exaOneDist_of_fst_eq_of_ne h1 h2]; exact exaOnePhi_le_one x.fst

/-- One-step forward shift `exaOneMap (n₁, n₂) = (n₁ + 1, n₂)` on `ExaOnePoint`. -/
def exaOneMap : C(ExaOnePoint, ExaOnePoint) :=
  ⟨fun p ↦ ⟨p.fst + 1, p.snd⟩, continuous_of_discreteTopology⟩

@[simp, grind =] lemma exaOneMap_apply (p : ExaOnePoint) :
    exaOneMap p = ⟨p.fst + 1, p.snd⟩ := rfl

@[simp, grind =] lemma iterate_exaOneMap_apply (j : ℕ) (p : ExaOnePoint) :
    (⇑exaOneMap)^[j] p = ⟨p.fst + j, p.snd⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, exaOneMap_apply]; rfl

/-- `exaOneMap` is injective. -/
theorem exaOneMap_injective : Function.Injective exaOneMap := fun p q h ↦ by
  have h1 : p.fst + 1 = q.fst + 1 := by simpa [exaOneMap_apply] using congrArg ExaOnePoint.fst h
  exact ExaOnePoint.ext (Nat.add_right_cancel h1)
    (by simpa [exaOneMap_apply] using congrArg ExaOnePoint.snd h)

private lemma dist_iterate_exaOneMap_zero_one (j : ℕ) :
    dist ((⇑exaOneMap)^[j] ⟨0, 0⟩) ((⇑exaOneMap)^[j] ⟨0, 1⟩) =
      by classical exact if j ∈ denseGapSet then 1 / (j : ℝ) else 1 := by
  have hne : (⟨j, 0⟩ : ExaOnePoint) ≠ ⟨j, 1⟩ := fun h ↦ by
    have hs := congrArg ExaOnePoint.snd h; simp at hs
  rw [iterate_exaOneMap_apply, iterate_exaOneMap_apply]
  dsimp only
  simp only [Nat.zero_add]
  exact exaOneDist_of_fst_eq_of_ne (x := ⟨j, 0⟩) (y := ⟨j, 1⟩) rfl hne

/-- For every `j : ℕ`, the `j`-th iterate distance between `(0, 0)` and `(0, 1)` under
`exaOneMap` is at most `1`. -/
theorem dist_iterate_exaOneMap_zero_one_le_one (j : ℕ) :
    dist ((⇑exaOneMap)^[j] ⟨0, 0⟩) ((⇑exaOneMap)^[j] ⟨0, 1⟩) ≤ 1 := by
  rw [iterate_exaOneMap_apply, iterate_exaOneMap_apply]; exact exaOneDist_le_one_of_fst_eq rfl

/-- `((0, 0), (0, 1))` is a D1 `ε`-pair for `exaOneMap` for every `0 < ε < 1`. -/
theorem isDC1ModulusPair_exaOneMap_zero_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsDC1ModulusPair exaOneMap ε ⟨0, 0⟩ ⟨0, 1⟩ := by
  classical
  refine isDC1ModulusPair_iff.mpr ⟨hε0, ?_, fun δ hδ ↦ ?_⟩
  · have hsub : {j : ℕ | 1 ≤ j ∧ dist ((⇑exaOneMap)^[j] ⟨0, 0⟩) ((⇑exaOneMap)^[j] ⟨0, 1⟩) < ε} ⊆
        denseGapSet := fun j ⟨_, hj⟩ ↦ by
      rw [dist_iterate_exaOneMap_zero_one] at hj
      by_cases hmem : j ∈ denseGapSet
      · exact hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hmem h).elim)] at hj; linarith
    rw [lowerDistFun_def]
    exact le_antisymm ((lowerNaturalDensity_mono hsub).trans_eq lowerNaturalDensity_denseGapSet)
      (lowerNaturalDensity_nonneg _)
  · let N : ℕ := Nat.floor (1 / δ) + 1
    have hsub : denseGapSet \ (Finset.range N : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ dist ((⇑exaOneMap)^[j] ⟨0, 0⟩) ((⇑exaOneMap)^[j] ⟨0, 1⟩) < δ} := by
      intro j ⟨hj_mem, hj_not⟩
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ zero_notMem_denseGapSet (h0 ▸ hj_mem)
      refine ⟨hj1, ?_⟩
      rw [dist_iterate_exaOneMap_zero_one, ite_eq_left_iff.mpr (fun h ↦ (h hj_mem).elim)]
      have hjN : N ≤ j := by simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using hj_not
      have h1d : 1 / δ < (j : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one (1 / δ)) (by exact_mod_cast hjN)
      have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      rw [div_lt_iff₀ hjpos]; have hmul := (div_lt_iff₀ hδ).mp h1d; linarith
    rw [upperDistFun_def]
    refine le_antisymm (Dynamics.upperNaturalDensity_le_one _) ?_
    calc (1 : ℝ) = Dynamics.upperNaturalDensity denseGapSet := upperNaturalDensity_denseGapSet.symm
      _ = Dynamics.upperNaturalDensity (denseGapSet \ (Finset.range N : Set ℕ)) :=
          (Dynamics.upperNaturalDensity_diff_finite denseGapSet (Finset.finite_toSet _)).symm
      _ ≤ Dynamics.upperNaturalDensity
            {j : ℕ | 1 ≤ j ∧ dist ((⇑exaOneMap)^[j] ⟨0, 0⟩) ((⇑exaOneMap)^[j] ⟨0, 1⟩) < δ} :=
          Dynamics.upperNaturalDensity_mono hsub

/-- `((0, 0), (0, 1))` is a D1 pair for `exaOneMap`. -/
theorem isDC1Pair_exaOneMap_zero_one : IsDC1Pair exaOneMap ⟨0, 0⟩ ⟨0, 1⟩ :=
  ⟨1 / 2, isDC1ModulusPair_exaOneMap_zero_one (by norm_num) (by norm_num)⟩

/-- `((0, 0), (0, 1))` is a D2 `ε`-pair for `exaOneMap` for every `0 < ε < 1`. -/
theorem isDC2ModulusPair_exaOneMap_zero_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsDC2ModulusPair exaOneMap ε ⟨0, 0⟩ ⟨0, 1⟩ := by
  have hdc1 := isDC1ModulusPair_iff.mp (isDC1ModulusPair_exaOneMap_zero_one hε0 hε1)
  refine isDC2ModulusPair_iff.mpr ⟨hε0, hε1.le, ?_, hdc1.2.2⟩
  rw [hdc1.2.1]; linarith

/-- `((0, 0), (0, 1))` is an MLY `ε`-pair for `exaOneMap` for every `0 < ε < 1`. -/
theorem isMeanLiYorkeModulusPair_exaOneMap_zero_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsMeanLiYorkeModulusPair exaOneMap ε ⟨0, 0⟩ ⟨0, 1⟩ := by
  have hsq0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq1 : Real.sqrt ε < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hε1)
  have hmly := (isDC2ModulusPair_exaOneMap_zero_one hsq0 hsq1).isMeanLiYorkeModulusPair exaOneMap
    zero_lt_one (fun j _ ↦ dist_iterate_exaOneMap_zero_one_le_one j)
  rwa [Real.sq_sqrt hε0.le] at hmly

private lemma exaOne_fst_eq_of_pair {x y : ExaOnePoint}
    (hp : IsLiYorkePair exaOneMap x y ∨ IsDC3Pair exaOneMap x y) : x.fst = y.fst := by
  by_contra hfst
  have hconst : ∀ j : ℕ,
      dist ((⇑exaOneMap)^[j] x) ((⇑exaOneMap)^[j] y) = |(x.fst : ℝ) - (y.fst : ℝ)| := fun j ↦ by
    rw [iterate_exaOneMap_apply, iterate_exaOneMap_apply, exaOneDist_of_fst_ne (by simp [hfst])]
    simp only [Nat.cast_add]; ring_nf
  have hnot := not_isLiYorkePair_and_not_isDC3Pair_of_const_pos_dist
    (lt_of_lt_of_le zero_lt_one (nat_abs_sub_ge_one hfst)) hconst
  rcases hp with h | h <;> [exact hnot.1 h; exact hnot.2 h]

/-- Every `LY` or `D3` scrambled set `S` for `exaOneMap` is finite and has cardinality at most
`2`. -/
theorem exaOne_scrambled_finite_and_ncard_le_two {S : Set ExaOnePoint}
    (hS : IsLiYorkeScrambledSet exaOneMap S ∨ IsDC3ScrambledSet exaOneMap S) :
    S.Finite ∧ S.ncard ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · have hsub : S ⊆ ({⟨p.fst, 0⟩, ⟨p.fst, 1⟩} : Set ExaOnePoint) := fun q hq ↦ by
      have hfst : q.fst = p.fst := if hqp : q = p then congrArg ExaOnePoint.fst hqp else
        exaOne_fst_eq_of_pair (hS.elim (fun h ↦ Or.inl (h hq hp hqp))
          (fun h ↦ Or.inr (h hq hp hqp)))
      have hfin2 : q.snd = 0 ∨ q.snd = 1 := by omega
      rcases hfin2 with h0 | h1
      · exact Or.inl (ExaOnePoint.ext hfst h0)
      · exact Or.inr (ExaOnePoint.ext hfst h1)
    have hpair_fin : ({⟨p.fst, 0⟩, ⟨p.fst, 1⟩} : Set ExaOnePoint).Finite :=
      (Set.finite_singleton _).insert _
    exact ⟨hpair_fin.subset hsub, (Set.ncard_le_ncard hsub hpair_fin).trans
      ((Set.ncard_insert_le _ _).trans (by simp))⟩

/-- Finite projection onto the first coordinate of a nonempty compact subset of `ExaOnePoint`. -/
noncomputable def exaOneFstFinset (K : NonemptyCompacts ExaOnePoint) : Finset ℕ :=
  (K.isCompact.finite_of_discrete.toFinset).image ExaOnePoint.fst

lemma mem_exaOneFstFinset_iff {K : NonemptyCompacts ExaOnePoint} {n : ℕ} :
    n ∈ exaOneFstFinset K ↔ ∃ x ∈ K, x.fst = n := by simp [exaOneFstFinset]

/-- The first-coordinate projection `exaOneFstFinset K` is nonempty. -/
lemma exaOneFstFinset_nonempty (K : NonemptyCompacts ExaOnePoint) :
    (exaOneFstFinset K).Nonempty :=
  let ⟨x, hx⟩ := K.nonempty; ⟨x.fst, mem_exaOneFstFinset_iff.mpr ⟨x, hx, rfl⟩⟩

private noncomputable def gapToFinset (n : ℕ) (T : Finset ℕ) (hT : T.Nonempty) : ℝ :=
  T.inf' hT (fun m ↦ |(n : ℝ) - (m : ℝ)|)

private noncomputable def sdiffMaxGap (A B : Finset ℕ) (hB : B.Nonempty) : ℝ :=
  by classical exact if h : (A \ B).Nonempty then
    (A \ B).sup' h (fun n ↦ gapToFinset n B hB) else 0

private lemma one_le_sdiffMaxGap_of_nonempty {A B : Finset ℕ} (hB : B.Nonempty)
    (hAB : (A \ B).Nonempty) : 1 ≤ sdiffMaxGap A B hB := by
  classical dsimp only [sdiffMaxGap]; simp only [hAB, ↓reduceDIte]
  rcases hAB with ⟨n, hn⟩
  have h1 : 1 ≤ gapToFinset n B hB :=
    (Finset.le_inf'_iff hB _).mpr fun _ hm ↦ nat_abs_sub_ge_one fun heq ↦
      (Finset.mem_sdiff.mp hn).2 (heq ▸ hm)
  exact h1.trans (Finset.le_sup' (fun n ↦ gapToFinset n B hB) hn)

private lemma mem_closedThickening_exaOne_of_le_sdiffMaxGap (K L : NonemptyCompacts ExaOnePoint)
    {M : ℝ} (h1 : 1 ≤ M) (hs : sdiffMaxGap (exaOneFstFinset K) (exaOneFstFinset L)
      (exaOneFstFinset_nonempty L) ≤ M) (j : ℕ) :
    (((⇑(hyperMap exaOneMap))^[j] K : NonemptyCompacts ExaOnePoint) : Set ExaOnePoint) ⊆
      closedThickening (((⇑(hyperMap exaOneMap))^[j] L : NonemptyCompacts ExaOnePoint) :
        Set ExaOnePoint) M := by
  classical intro x' hx'; rw [coe_iterate_hyperMap_apply] at hx'; rcases hx' with ⟨x, hxK, rfl⟩
  by_cases hxL : x.fst ∈ exaOneFstFinset L
  · rcases mem_exaOneFstFinset_iff.mp hxL with ⟨y, hyL, hyfst⟩
    refine ⟨(⇑exaOneMap)^[j] y, by rw [coe_iterate_hyperMap_apply]; exact ⟨y, hyL, rfl⟩, ?_⟩
    rw [iterate_exaOneMap_apply, iterate_exaOneMap_apply]
    exact (exaOneDist_le_one_of_fst_eq (by simp [hyfst])).trans h1
  · have hx_sdiff : x.fst ∈ exaOneFstFinset K \ exaOneFstFinset L :=
      Finset.mem_sdiff.mpr ⟨mem_exaOneFstFinset_iff.mpr ⟨x, hxK, rfl⟩, hxL⟩
    have hAB : (exaOneFstFinset K \ exaOneFstFinset L).Nonempty := ⟨x.fst, hx_sdiff⟩
    have hgap_le : gapToFinset x.fst (exaOneFstFinset L) (exaOneFstFinset_nonempty L) ≤ M := by
      have hs' := hs; dsimp only [sdiffMaxGap] at hs'; simp only [hAB, ↓reduceDIte] at hs'
      exact (Finset.le_sup' (fun n ↦ gapToFinset n _ _) hx_sdiff).trans hs'
    obtain ⟨m, hmL, hmeq⟩ :=
      Finset.exists_mem_eq_inf' (exaOneFstFinset_nonempty L) (fun m ↦ |(x.fst : ℝ) - (m : ℝ)|)
    rcases mem_exaOneFstFinset_iff.mp hmL with ⟨y, hyL, rfl⟩
    have hne : x.fst ≠ y.fst := fun h ↦ hxL (h ▸ hmL)
    refine ⟨(⇑exaOneMap)^[j] y, by rw [coe_iterate_hyperMap_apply]; exact ⟨y, hyL, rfl⟩, ?_⟩
    rw [iterate_exaOneMap_apply, iterate_exaOneMap_apply, exaOneDist_of_fst_ne (by simp [hne])]
    have hcast : |((x.fst + j : ℕ) : ℝ) - ((y.fst + j : ℕ) : ℝ)| =
        |(x.fst : ℝ) - (y.fst : ℝ)| := by simp only [Nat.cast_add]; ring_nf
    rw [hcast, ← hmeq]; exact hgap_le

private lemma sdiffMaxGap_le_dist_iterate_exaOne (K L : NonemptyCompacts ExaOnePoint) (j : ℕ) :
    sdiffMaxGap (exaOneFstFinset K) (exaOneFstFinset L) (exaOneFstFinset_nonempty L) ≤
      dist ((⇑(hyperMap exaOneMap))^[j] K) ((⇑(hyperMap exaOneMap))^[j] L) := by
  classical dsimp only [sdiffMaxGap]; split_ifs with hAB
  · refine Finset.sup'_le hAB _ fun n hn ↦ ?_
    obtain ⟨hnK, hnL⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨x, hxK, rfl⟩ := mem_exaOneFstFinset_iff.mp hnK
    have hinc := ((dist_nonemptyCompacts_le_iff ((⇑(hyperMap exaOneMap))^[j] K)
      ((⇑(hyperMap exaOneMap))^[j] L) dist_nonneg).mp le_rfl).1
    have hx' : (⇑exaOneMap)^[j] x ∈
        (((⇑(hyperMap exaOneMap))^[j] K : NonemptyCompacts ExaOnePoint) : Set ExaOnePoint) := by
      rw [coe_iterate_hyperMap_apply]; exact ⟨x, hxK, rfl⟩
    rcases hinc hx' with ⟨y', hy', hdist⟩
    rw [coe_iterate_hyperMap_apply] at hy'; rcases hy' with ⟨y, hyL, rfl⟩
    have hxy_ne : x.fst ≠ y.fst := fun heq ↦ hnL (mem_exaOneFstFinset_iff.mpr ⟨y, hyL, heq.symm⟩)
    rw [iterate_exaOneMap_apply, iterate_exaOneMap_apply,
      exaOneDist_of_fst_ne (by simp [hxy_ne])] at hdist
    have hcast : |((x.fst + j : ℕ) : ℝ) - ((y.fst + j : ℕ) : ℝ)| =
        |(x.fst : ℝ) - (y.fst : ℝ)| := by simp only [Nat.cast_add]; ring_nf
    rw [hcast] at hdist
    exact (Finset.inf'_le (fun m : ℕ ↦ |(x.fst : ℝ) - (m : ℝ)|)
      (mem_exaOneFstFinset_iff.mpr ⟨y, hyL, rfl⟩)).trans hdist
  · exact dist_nonneg

/-- Whenever two nonempty compact subsets `K, L` of `ExaOnePoint` have different first-coordinate
projections, `dist ((⇑(hyperMap exaOneMap))^[j] K) ((⇑(hyperMap exaOneMap))^[j] L)` is constant in
`j` and at least `1`. -/
theorem dist_iterate_hyperMap_exaOneMap_eq_of_fstImage_ne {K L : NonemptyCompacts ExaOnePoint}
    (hKL : exaOneFstFinset K ≠ exaOneFstFinset L) :
    (∀ j : ℕ, dist ((⇑(hyperMap exaOneMap))^[j] K) ((⇑(hyperMap exaOneMap))^[j] L) = dist K L) ∧
      1 ≤ dist K L := by
  let M : ℝ := max
    (sdiffMaxGap (exaOneFstFinset K) (exaOneFstFinset L) (exaOneFstFinset_nonempty L))
    (sdiffMaxGap (exaOneFstFinset L) (exaOneFstFinset K) (exaOneFstFinset_nonempty K))
  have hM1 : 1 ≤ M := by
    by_cases h1 : (exaOneFstFinset K \ exaOneFstFinset L).Nonempty
    · exact (one_le_sdiffMaxGap_of_nonempty _ h1).trans (le_max_left _ _)
    · have h2 : (exaOneFstFinset L \ exaOneFstFinset K).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h1
        rw [Finset.nonempty_iff_ne_empty]; intro h2
        rw [Finset.sdiff_eq_empty_iff_subset] at h2; exact hKL (Finset.Subset.antisymm h1 h2)
      exact (one_le_sdiffMaxGap_of_nonempty _ h2).trans (le_max_right _ _)
  have hconst : ∀ j : ℕ,
      dist ((⇑(hyperMap exaOneMap))^[j] K) ((⇑(hyperMap exaOneMap))^[j] L) = M := fun j ↦
    le_antisymm ((dist_nonemptyCompacts_le_iff _ _ (zero_le_one.trans hM1)).mpr
        ⟨mem_closedThickening_exaOne_of_le_sdiffMaxGap K L hM1 (le_max_left _ _) j,
         mem_closedThickening_exaOne_of_le_sdiffMaxGap L K hM1 (le_max_right _ _) j⟩)
      (max_le (sdiffMaxGap_le_dist_iterate_exaOne K L j)
        (by rw [dist_comm]; exact sdiffMaxGap_le_dist_iterate_exaOne L K j))
  refine ⟨fun j ↦ (hconst j).trans (hconst 0).symm, ?_⟩
  simpa using (hconst 0).symm ▸ hM1

private lemma exaOneFstFinset_eq_of_hyperPair {K L : NonemptyCompacts ExaOnePoint}
    (hp : IsLiYorkePair (⇑(hyperMap exaOneMap)) K L ∨ IsDC3Pair (⇑(hyperMap exaOneMap)) K L) :
    exaOneFstFinset K = exaOneFstFinset L := by
  by_contra hne
  obtain ⟨hconst, h1⟩ := dist_iterate_hyperMap_exaOneMap_eq_of_fstImage_ne hne
  have hnot := not_isLiYorkePair_and_not_isDC3Pair_of_const_pos_dist
    (lt_of_lt_of_le zero_lt_one h1) hconst
  rcases hp with h | h <;> [exact hnot.1 h; exact hnot.2 h]

private lemma exaOne_hyperScrambled_fiber_card {S : Set (NonemptyCompacts ExaOnePoint)}
    (hS : IsLiYorkeScrambledSet (⇑(hyperMap exaOneMap)) S ∨
      IsDC3ScrambledSet (⇑(hyperMap exaOneMap)) S)
    {K : NonemptyCompacts ExaOnePoint} (hK : K ∈ S) :
    S.Finite ∧ S.ncard ≤ 3 ^ (exaOneFstFinset K).card := by
  classical
  have hfst_eq : ∀ {L : NonemptyCompacts ExaOnePoint},
      L ∈ S → exaOneFstFinset L = exaOneFstFinset K := fun {L} hL ↦ by
    by_cases hLK : L = K
    · rw [hLK]
    · exact exaOneFstFinset_eq_of_hyperPair
        (hS.elim (fun h ↦ Or.inl (h hL hK hLK)) (fun h ↦ Or.inr (h hL hK hLK)))
  let nonempFibers : Finset (Finset (Fin 2)) :=
    (Finset.univ : Finset (Fin 2)).powerset.filter Finset.Nonempty
  have hcard3 : nonempFibers.card = 3 := by decide
  let T := exaOneFstFinset K → {s : Finset (Fin 2) // s ∈ nonempFibers}
  let enc : S → T := fun L n ↦
    ⟨Finset.univ.filter fun b : Fin 2 ↦ (⟨n.1, b⟩ : ExaOnePoint) ∈ L.1, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hnL : n.1 ∈ exaOneFstFinset L.1 := by rw [hfst_eq L.2]; exact n.2
      obtain ⟨x, hxL, hxfst⟩ := mem_exaOneFstFinset_iff.mp hnL
      have hx' : (⟨n.1, x.snd⟩ : ExaOnePoint) ∈ L.1 := by
        convert hxL using 1; exact ExaOnePoint.ext hxfst.symm rfl
      exact ⟨x.snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩⟩⟩
  have henc_inj : Function.Injective enc := fun L₁ L₂ heq ↦ Subtype.ext (SetLike.ext fun p ↦ by
    constructor <;> intro hp
    · have hpf : p.fst ∈ exaOneFstFinset K :=
        hfst_eq L₁.2 ▸ mem_exaOneFstFinset_iff.mpr ⟨p, hp, rfl⟩
      have hfib := congrArg (fun f ↦ (f ⟨p.fst, hpf⟩).1) heq
      have hmem : p.snd ∈ (enc L₁ ⟨p.fst, hpf⟩).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [hfib] at hmem; exact (Finset.mem_filter.mp hmem).2
    · have hpf : p.fst ∈ exaOneFstFinset K :=
        hfst_eq L₂.2 ▸ mem_exaOneFstFinset_iff.mpr ⟨p, hp, rfl⟩
      have hfib := congrArg (fun f ↦ (f ⟨p.fst, hpf⟩).1) heq
      have hmem : p.snd ∈ (enc L₂ ⟨p.fst, hpf⟩).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [← hfib] at hmem; exact (Finset.mem_filter.mp hmem).2)
  have hfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)
  let _ft : Fintype S := hfin.fintype
  have hcard_le := Fintype.card_le_of_injective enc henc_inj
  have hcardT : Fintype.card T = 3 ^ (exaOneFstFinset K).card := by
    simp [T, Fintype.card_coe, hcard3]
  have hcardS : hfin.toFinset.card = Fintype.card S := by
    rw [← Fintype.card_coe hfin.toFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset)
  refine ⟨hfin, ?_⟩
  calc S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
    _ = Fintype.card S := hcardS
    _ ≤ Fintype.card T := hcard_le
    _ = 3 ^ (exaOneFstFinset K).card := hcardT

/-- Every `LY` or `D3` scrambled set `S` for `hyperMap exaOneMap` is finite. -/
theorem exaOne_hyperScrambled_finite {S : Set (NonemptyCompacts ExaOnePoint)}
    (hS : IsLiYorkeScrambledSet (⇑(hyperMap exaOneMap)) S ∨
      IsDC3ScrambledSet (⇑(hyperMap exaOneMap)) S) : S.Finite := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨K, hK⟩
  · exact Set.finite_empty
  · exact (exaOne_hyperScrambled_fiber_card hS hK).1

/-- Sharp cardinality bound on `LY` or `D3` scrambled sets for `hyperMap exaOneMap`: if `K ∈ S`,
then `S.ncard ≤ 3 ^ (exaOneFstFinset K).card`. -/
theorem exaOne_hyperScrambled_ncard_le_three_pow {S : Set (NonemptyCompacts ExaOnePoint)}
    (hS : IsLiYorkeScrambledSet (⇑(hyperMap exaOneMap)) S ∨
      IsDC3ScrambledSet (⇑(hyperMap exaOneMap)) S)
    {K : NonemptyCompacts ExaOnePoint} (hK : K ∈ S) :
    S.ncard ≤ 3 ^ (exaOneFstFinset K).card :=
  (exaOne_hyperScrambled_fiber_card hS hK).2

/-- Counterexample witness on `ExaOnePoint` showing that `dist K L` can be strictly smaller than
$\max_{(x, y) \in K \times L} |x_1 - y_1|$ even when `exaOneFstFinset K ≠ exaOneFstFinset L`:
`K = {(0, 0), (2, 0)}` and `L = {(0, 0), (2, 0), (3, 0)}` satisfy `dist K L ≤ 1 < 3 = |0 - 3|`. -/
theorem exaOne_hausdorffDist_ne_sup_abs_fst :
    ∃ K L : NonemptyCompacts ExaOnePoint,
      exaOneFstFinset K ≠ exaOneFstFinset L ∧
        ∃ x ∈ K, ∃ y ∈ L, dist K L < |(x.fst : ℝ) - (y.fst : ℝ)| := by
  classical
  let sK : Finset ExaOnePoint := {⟨0, 0⟩, ⟨2, 0⟩}
  let sL : Finset ExaOnePoint := {⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩}
  let K : NonemptyCompacts ExaOnePoint :=
    ⟨⟨(sK : Set ExaOnePoint), sK.finite_toSet.isCompact⟩, ⟨⟨0, 0⟩, by simp [sK]⟩⟩
  let L : NonemptyCompacts ExaOnePoint :=
    ⟨⟨(sL : Set ExaOnePoint), sL.finite_toSet.isCompact⟩, ⟨⟨0, 0⟩, by simp [sL]⟩⟩
  have hne : exaOneFstFinset K ≠ exaOneFstFinset L := fun heq ↦ by
    have h3 : 3 ∈ exaOneFstFinset K := heq ▸ mem_exaOneFstFinset_iff.mpr
      ⟨⟨3, 0⟩, show (⟨3, 0⟩ : ExaOnePoint) ∈ (sL : Set _) by simp [sL], rfl⟩
    rcases mem_exaOneFstFinset_iff.mp h3 with ⟨x, hx, hxfst⟩
    change x ∈ (sK : Set ExaOnePoint) at hx
    simp only [sK, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp at hxfst
  have hd_le : dist K L ≤ 1 := (dist_nonemptyCompacts_le_iff K L zero_le_one).mpr
    ⟨fun x hx ↦ ⟨x, by
        change x ∈ (sK : Set ExaOnePoint) at hx
        simp only [sK, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        change x ∈ (sL : Set ExaOnePoint); rcases hx with rfl | rfl <;> simp [sL], by simp⟩,
     fun y hy ↦ by
      change y ∈ (sL : Set ExaOnePoint) at hy
      simp only [sL, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨⟨0, 0⟩, show (⟨0, 0⟩ : ExaOnePoint) ∈ (sK : Set _) by simp [sK], by simp⟩
      · exact ⟨⟨2, 0⟩, show (⟨2, 0⟩ : ExaOnePoint) ∈ (sK : Set _) by simp [sK], by simp⟩
      · refine ⟨⟨2, 0⟩, show (⟨2, 0⟩ : ExaOnePoint) ∈ (sK : Set _) by simp [sK], ?_⟩
        rw [exaOneDist_of_fst_ne (by decide)]; norm_num⟩
  exact ⟨K, L, hne, ⟨0, 0⟩, show (⟨0, 0⟩ : ExaOnePoint) ∈ (sK : Set _) by simp [sK],
    ⟨3, 0⟩, show (⟨3, 0⟩ : ExaOnePoint) ∈ (sL : Set _) by simp [sL],
    lt_of_le_of_lt hd_le (by norm_num)⟩

end ExampleOne

end Papers.arxiv_2510_20240
