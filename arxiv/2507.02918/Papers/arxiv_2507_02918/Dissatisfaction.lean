module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02918.Preliminaries

import Mathlib.Topology.Algebra.Order.Field


/-!
# The Dissatisfaction Scalar Field, Outvoting Monotonicity, and Uniform Unboundedness

This module formalizes the dissatisfaction scalar field $\vartheta$ and its properties from
`arXiv:2507.02918v1` ("Attraction of the core and the cohesion flow" by Dylan Laplace Mermoud):

- **The dissatisfaction field $\vartheta$**: `dissatisfaction v x = (1 / 2) ∑ S ∈ N, (e_S(x)^+)^2`,
  its equivalence with summing over `aggrievedCoalitions v x`, nonnegativity, continuity, and the
  zero-level characterization `C(v) = {x ∈ X | ϑ(x) = 0}` (`coreSet_eq_dissatisfaction_zero`).
- **Outvoting monotonicity**: the domination relation `DominatesVia` and outvoting relation
  `Outvotes` ($x \succ y$), and monotonicity `dissatisfaction v x ≤ dissatisfaction v y` whenever
  `Outvotes v x y` (`dissatisfaction_le_of_outvotes`).
- **Worked 3-player game benchmark**: `exampleGame`, the preimputation `examplePreimputation`
  corresponding to `(-4, -3, 7)`, exact computation `ϑ(x) = 17 / 2`, exact core characterization,
  and balancedness witness.
- **Uniform unboundedness**: `IsUniformlyUnboundedOn` (with $K \subseteq X$ for all nonempty finite
  player sets $N$) and `IsUniformlyUnboundedStrictOn` (with $K \subsetneq X$ for $|N| \geq 2$),
  proved via the compactness of $\varepsilon$-cores (`isUniformlyUnboundedOn_dissatisfaction`,
  `isUniformlyUnboundedStrictOn_dissatisfaction`).

## Main declarations

- `dissatisfaction`, `dissatisfaction_def`, `dissatisfaction_eq_sum_aggrieved`,
  `dissatisfaction_nonneg`, `continuous_dissatisfaction`,
  `mem_coreSet_iff_dissatisfaction_eq_zero`, `coreSet_eq_dissatisfaction_zero`.
- `DominatesVia`, `OutvotesVia`, `Outvotes`, `dissatisfaction_le_of_outvotes`.
- `exampleGame`, `examplePreimputation`, `dissatisfaction_examplePreimputation`,
  `isBalancedGame_exampleGame`.
- `IsUniformlyUnboundedOn`, `IsUniformlyUnboundedStrictOn`,
  `isUniformlyUnboundedOn_dissatisfaction`, `isUniformlyUnboundedStrictOn_dissatisfaction`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`):
- Section 3: definition of $\vartheta$, Example 1, outvoting
  monotonicity (Proposition 1), and core characterization `\label{prop: alt-def-core}`
  (Proposition 2).
- Appendix C: uniform unboundedness (Definition 9) and
  `\label{lemma: uniformly-unbounded}` (Lemma 5).

## Formalization Notes

- In Appendix C (Definition 9 and `\label{lemma: uniformly-unbounded}`), uniform unboundedness of a
  function $V$ on $E \subseteq X$ is stated with a strict inclusion $K \subsetneq E$. Since
  Definition 1 permits $|N| = 1$ (for which $X = \{0\}$ has no nonempty proper subset
  $K \subsetneq X$), we formalize both the repaired $K \subseteq E$ condition for all nonempty
  finite $N$ (`isUniformlyUnboundedOn_dissatisfaction`) and the literal $K \subsetneq E$
  condition under `[Nontrivial N]` (`isUniformlyUnboundedStrictOn_dissatisfaction`), with the
  $|N| = 1$ counterexample in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Finset Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_02918

section DissatisfactionField

variable {N : Type*} [Fintype N]

/-- The dissatisfaction scalar field `ϑ(x) = (1 / 2) ∑ S ∈ N, (max 0 (e_S(x)))^2` measuring
total coalitional instability at a preimputation `x ∈ X`. -/
noncomputable def dissatisfaction (v : Coalition N → ℝ) (x : Preimputation N) : ℝ :=
  (1 / 2 : ℝ) * ∑ S : Coalition N, (max 0 (excess v x S)) ^ 2

/-- Definitional equality for `dissatisfaction`. -/
lemma dissatisfaction_def (v : Coalition N → ℝ) (x : Preimputation N) :
    dissatisfaction v x = (1 / 2 : ℝ) * ∑ S : Coalition N, (max 0 (excess v x S)) ^ 2 := rfl

/-- Equivalent expression `ϑ(x) = (1 / 2) ∑ S ∈ φ(x), e_S(x)^2` summed over aggrieved coalitions. -/
theorem dissatisfaction_eq_sum_aggrieved (v : Coalition N → ℝ) (x : Preimputation N) :
    dissatisfaction v x =
      (1 / 2 : ℝ) * ∑ S ∈ aggrievedCoalitions v x, (excess v x S) ^ 2 := by
  classical
  rw [dissatisfaction_def]
  congr 1
  have hterm : ∀ S : Coalition N,
      (max 0 (excess v x S)) ^ 2 =
        if S ∈ aggrievedCoalitions v x then (excess v x S) ^ 2 else 0 := fun S ↦ by
    split_ifs with hmem
    · rw [max_eq_right (mem_aggrievedCoalitions_iff.mp hmem).le]
    · have hle : excess v x S ≤ 0 := not_lt.mp (by simpa [mem_aggrievedCoalitions_iff] using hmem)
      rw [max_eq_left hle]
      norm_num
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl

/-- The dissatisfaction field `ϑ` is everywhere nonnegative. -/
theorem dissatisfaction_nonneg (v : Coalition N → ℝ) (x : Preimputation N) :
    0 ≤ dissatisfaction v x := by
  rw [dissatisfaction_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The dissatisfaction field `ϑ` is continuous on `Preimputation N`. -/
theorem continuous_dissatisfaction (v : Coalition N → ℝ) :
    Continuous (dissatisfaction v) := by
  unfold dissatisfaction
  refine continuous_const.mul (continuous_finsetSum (M := ℝ) Finset.univ fun S _ ↦ ?_)
  exact (continuous_const.max (continuous_excess v S)).pow 2

/-- Zero-level characterization of the core: a preimputation `x` belongs to the core `C(v)` if and
only if `ϑ(x) = 0`. -/
theorem mem_coreSet_iff_dissatisfaction_eq_zero (v : Coalition N → ℝ) (x : Preimputation N) :
    x ∈ coreSet v ↔ dissatisfaction v x = 0 := by
  rw [dissatisfaction_def]
  constructor
  · intro hx
    have hzero : ∀ S ∈ (Finset.univ : Finset (Coalition N)),
        (max 0 (excess v x S)) ^ 2 = 0 := fun S _ ↦ by
      rw [max_eq_left (hx S)]
      norm_num
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · intro h0 S
    have hsum0 : ∑ T : Coalition N, (max 0 (excess v x T)) ^ 2 = 0 := by linarith
    have hnonneg : ∀ T ∈ (Finset.univ : Finset (Coalition N)),
        0 ≤ (max 0 (excess v x T)) ^ 2 := fun T _ ↦ sq_nonneg _
    have hT := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 S (Finset.mem_univ S)
    rw [sq_eq_zero_iff] at hT
    exact (max_eq_left_iff.mp hT)

/-- Set-equality characterization of the core as the zero set of `ϑ`:
`C(v) = {x ∈ X | ϑ(x) = 0}` for any game `(N, v)`. -/
theorem coreSet_eq_dissatisfaction_zero (v : Coalition N → ℝ) :
    coreSet v = {x : Preimputation N | dissatisfaction v x = 0} := by
  ext x
  exact mem_coreSet_iff_dissatisfaction_eq_zero v x

end DissatisfactionField

section OutvotingMonotonicity

variable {N : Type*} [Fintype N]

/-- Domination of preimputation `y` by `x` via coalition `S`: `e_S(x) ≥ 0` (affordability) and
`x_i > y_i` for every `i ∈ S`. -/
def DominatesVia (v : Coalition N → ℝ) (x y : Preimputation N) (S : Coalition N) : Prop :=
  0 ≤ excess v x S ∧ ∀ i ∈ S.1, (y : EuclideanSpace ℝ N) i < (x : EuclideanSpace ℝ N) i

/-- Definitional equality for `DominatesVia`. -/
lemma dominatesVia_def (v : Coalition N → ℝ) (x y : Preimputation N) (S : Coalition N) :
    DominatesVia v x y S =
      (0 ≤ excess v x S ∧ ∀ i ∈ S.1, (y : EuclideanSpace ℝ N) i < (x : EuclideanSpace ℝ N) i) :=
  rfl

@[simp, grind =]
lemma dominatesVia_iff {v : Coalition N → ℝ} {x y : Preimputation N} {S : Coalition N} :
    DominatesVia v x y S ↔
      0 ≤ excess v x S ∧ ∀ i ∈ S.1, (y : EuclideanSpace ℝ N) i < (x : EuclideanSpace ℝ N) i :=
  Iff.rfl

/-- Outvoting of preimputation `y` by `x` via coalition `S` (`x ≻_S y`): `x` dominates `y` via
`S` and `x(T) ≥ v(T)` for all coalitions `T` not contained in `S`. -/
def OutvotesVia (v : Coalition N → ℝ) (x y : Preimputation N) (S : Coalition N) : Prop :=
  DominatesVia v x y S ∧ ∀ T : Coalition N, ¬ (T.1 ⊆ S.1) → v T ≤ coalitionPayoff x T.1

/-- Definitional equality for `OutvotesVia`. -/
lemma outvotesVia_def (v : Coalition N → ℝ) (x y : Preimputation N) (S : Coalition N) :
    OutvotesVia v x y S =
      (DominatesVia v x y S ∧
        ∀ T : Coalition N, ¬ (T.1 ⊆ S.1) → v T ≤ coalitionPayoff x T.1) := rfl

@[simp, grind =]
lemma outvotesVia_iff {v : Coalition N → ℝ} {x y : Preimputation N} {S : Coalition N} :
    OutvotesVia v x y S ↔
      DominatesVia v x y S ∧ ∀ T : Coalition N, ¬ (T.1 ⊆ S.1) → v T ≤ coalitionPayoff x T.1 :=
  Iff.rfl

/-- The outvoting relation `x ≻ y` on preimputations: there exists `S ∈ N` such that `x ≻_S y`. -/
def Outvotes (v : Coalition N → ℝ) (x y : Preimputation N) : Prop :=
  ∃ S : Coalition N, OutvotesVia v x y S

/-- Definitional equality for `Outvotes`. -/
lemma outvotes_def (v : Coalition N → ℝ) (x y : Preimputation N) :
    Outvotes v x y = ∃ S : Coalition N, OutvotesVia v x y S := rfl

@[simp, grind =]
lemma outvotes_iff {v : Coalition N → ℝ} {x y : Preimputation N} :
    Outvotes v x y ↔ ∃ S : Coalition N, OutvotesVia v x y S := Iff.rfl

/-- If `x` outvotes `y` via `S`, every aggrieved coalition at `x` is contained in `S`. -/
theorem subset_of_mem_aggrievedCoalitions_of_outvotesVia {v : Coalition N → ℝ}
    {x y : Preimputation N} {S : Coalition N} (hxy : OutvotesVia v x y S)
    {T : Coalition N} (hT : T ∈ aggrievedCoalitions v x) :
    T.1 ⊆ S.1 := by
  by_contra hnot
  have hpay : v T ≤ coalitionPayoff x T.1 := hxy.2 T hnot
  have hex : 0 < excess v x T := mem_aggrievedCoalitions_iff.mp hT
  rw [excess_def] at hex
  linarith

/-- If `x` outvotes `y`, then `φ(x) ⊆ φ(y)`. -/
theorem aggrievedCoalitions_subset_of_outvotes {v : Coalition N → ℝ}
    {x y : Preimputation N} (hxy : Outvotes v x y) :
    aggrievedCoalitions v x ⊆ aggrievedCoalitions v y := by
  obtain ⟨S, ⟨-, hgt⟩, hno⟩ := hxy
  intro T hT
  have hTS : T.1 ⊆ S.1 := by
    by_contra hnot
    have hpay : v T ≤ coalitionPayoff x T.1 := hno T hnot
    have hex : 0 < excess v x T := mem_aggrievedCoalitions_iff.mp hT
    rw [excess_def] at hex
    linarith
  have hpay_lt : coalitionPayoff y T.1 < coalitionPayoff x T.1 := by
    rw [coalitionPayoff_def, coalitionPayoff_def]
    exact Finset.sum_lt_sum_of_nonempty T.2 fun i hi ↦ hgt i (hTS hi)
  have hex_x : 0 < excess v x T := mem_aggrievedCoalitions_iff.mp hT
  rw [mem_aggrievedCoalitions_iff, excess_def]
  rw [excess_def] at hex_x
  linarith

/-- Outvoting monotonicity: if preimputation `x` outvotes `y` (`x ≻ y`), then
`ϑ(x) ≤ ϑ(y)`. -/
theorem dissatisfaction_le_of_outvotes {v : Coalition N → ℝ}
    {x y : Preimputation N} (hxy : Outvotes v x y) :
    dissatisfaction v x ≤ dissatisfaction v y := by
  obtain ⟨S, ⟨-, hgt⟩, hno⟩ := hxy
  rw [dissatisfaction_def, dissatisfaction_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ ?_) (by norm_num)
  by_cases hTS : T.1 ⊆ S.1
  · have hpay_lt : coalitionPayoff y T.1 < coalitionPayoff x T.1 := by
      rw [coalitionPayoff_def, coalitionPayoff_def]
      exact Finset.sum_lt_sum_of_nonempty T.2 fun i hi ↦ hgt i (hTS hi)
    have hex_le : excess v x T ≤ excess v y T := by
      rw [excess_def, excess_def]
      linarith
    have hmax_le : max 0 (excess v x T) ≤ max 0 (excess v y T) :=
      max_le_max_left 0 hex_le
    exact sq_le_sq' (by linarith [le_max_left 0 (excess v x T)]) hmax_le
  · have hpay : v T ≤ coalitionPayoff x T.1 := hno T hTS
    have hex_nonpos : excess v x T ≤ 0 := by
      rw [excess_def]
      linarith
    rw [max_eq_left hex_nonpos]
    norm_num

end OutvotingMonotonicity

section WorkedExample

/-- The 3-player symmetric TU game `v(S) = -(3 / 2) |S| |N \ S|` on `N = Fin 3`. -/
noncomputable def exampleGame (S : Coalition (Fin 3)) : ℝ :=
  -(3 / 2 : ℝ) * (S.1.card : ℝ) * ((Finset.univ \ S.1).card : ℝ)

/-- Definitional equality for `exampleGame`. -/
lemma exampleGame_def (S : Coalition (Fin 3)) :
    exampleGame S = -(3 / 2 : ℝ) * (S.1.card : ℝ) * ((Finset.univ \ S.1).card : ℝ) := rfl

@[simp]
lemma exampleGame_grandCoalition : exampleGame (grandCoalition (Fin 3)) = 0 := by
  simp [exampleGame_def]

/-- The preimputation `x = (-4, -3, 7)` in `Preimputation (Fin 3)`. -/
def examplePreimputation : Preimputation (Fin 3) :=
  ⟨WithLp.toLp 2 ![(-4 : ℝ), -3, 7], by
    rw [mem_preimputationSubspace_iff, Fin.sum_univ_three]
    norm_num⟩

@[simp]
lemma examplePreimputation_apply (i : Fin 3) :
    (examplePreimputation : EuclideanSpace ℝ (Fin 3)) i = ![(-4 : ℝ), -3, 7] i := rfl

private lemma sum_fin3_nonempty (f : Finset (Fin 3) → ℝ) :
    ∑ S : Coalition (Fin 3), f S.1 =
      f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  have hbij : ∑ S : Coalition (Fin 3), f S.1 =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty), f S := by
    refine Finset.sum_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), S.2⟩)
      (fun S₁ S₂ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdom : Finset.univ.powerset.filter Finset.Nonempty =
      ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
    decide
  rw [hbij, hdom]
  iterate 6 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- For the 3-player game `exampleGame`, `ϑ(x) = 17 / 2` (`8.5`) at `x = (-4, -3, 7)`. -/
theorem dissatisfaction_examplePreimputation :
    dissatisfaction exampleGame examplePreimputation = 17 / 2 := by
  rw [dissatisfaction_def]
  have hsub : ∀ S : Coalition (Fin 3),
      (Finset.univ \ S.1).card = 3 - S.1.card := fun S ↦ by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ S : Coalition (Fin 3),
      (max 0 (excess exampleGame examplePreimputation S)) ^ 2 = 17 := by
    let g : Finset (Fin 3) → ℝ := fun S ↦
      (max 0 (-(3 / 2 : ℝ) * (S.card : ℝ) * ((3 - S.card : ℕ) : ℝ) -
        ∑ i ∈ S, ![(-4 : ℝ), -3, 7] i)) ^ 2
    have hcoe : (∑ S : Coalition (Fin 3),
        (max 0 (excess exampleGame examplePreimputation S)) ^ 2) =
        ∑ S : Coalition (Fin 3), g S.1 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [g, excess_apply, exampleGame_def, hsub S, examplePreimputation_apply]
    rw [hcoe, sum_fin3_nonempty g]
    simp [g, Finset.sum_insert]
    norm_num
  rw [hsum]
  norm_num

/-- Explicit characterization of the core `C(v)` of `exampleGame` as the hexagon
`{x ∈ X | ∀ i, -3 ≤ x_i ∧ x_i ≤ 3}`. -/
theorem mem_coreSet_exampleGame_iff (x : Preimputation (Fin 3)) :
    x ∈ coreSet exampleGame ↔
      ∀ i : Fin 3, -3 ≤ (x : EuclideanSpace ℝ (Fin 3)) i ∧
        (x : EuclideanSpace ℝ (Fin 3)) i ≤ 3 := by
  have hsum : (x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    have h := sum_coe_preimputation x
    rwa [Fin.sum_univ_three] at h
  constructor
  · intro hx i
    have h1 := hx ⟨{i}, Finset.singleton_nonempty i⟩
    simp only [excess_apply, exampleGame_def, Finset.card_singleton, Finset.sum_singleton] at h1
    have hdiff1 : (Finset.univ \ ({i} : Finset (Fin 3))).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    rw [hdiff1] at h1
    have hlow : -3 ≤ (x : EuclideanSpace ℝ (Fin 3)) i := by linarith
    have h2 := hx ⟨Finset.univ.erase i, by
      fin_cases i <;> decide⟩
    simp only [excess_apply, exampleGame_def] at h2
    have hcard2 : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hdiff2 : (Finset.univ \ Finset.univ.erase i).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hcard2]
    have hsum_er : ∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ (Fin 3)) j =
        -(x : EuclideanSpace ℝ (Fin 3)) i := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j : Fin 3 ↦ (x : EuclideanSpace ℝ (Fin 3)) j) (Finset.mem_univ i)
      rw [sum_coe_preimputation] at hadd
      linarith
    rw [hcard2, hdiff2, hsum_er] at h2
    exact ⟨hlow, by linarith⟩
  · intro hbox S
    rw [excess_apply, exampleGame_def]
    have hsub : (Finset.univ \ S.1).card = 3 - S.1.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hsub]
    have hcard_pos : 0 < S.1.card := S.2.card_pos
    have hcard_le : S.1.card ≤ 3 := S.1.card_le_univ
    interval_cases hc : S.1.card
    · rw [Finset.card_eq_one] at hc
      obtain ⟨i, hi⟩ := hc
      rw [hi, Finset.sum_singleton]
      linarith [(hbox i).1]
    · have hcomp : (Finset.univ \ S.1).card = 1 := by omega
      rw [Finset.card_eq_one] at hcomp
      obtain ⟨k, hk⟩ := hcomp
      have hpart : ∑ i ∈ S.1, (x : EuclideanSpace ℝ (Fin 3)) i +
          ∑ i ∈ Finset.univ \ S.1, (x : EuclideanSpace ℝ (Fin 3)) i = 0 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S.1)]
        exact sum_coe_preimputation x
      rw [hk, Finset.sum_singleton] at hpart
      linarith [(hbox k).2]
    · have huniv : S.1 = Finset.univ :=
        Finset.eq_univ_of_card S.1 (by simpa [Fintype.card_fin] using hc)
      rw [huniv]
      simp [sum_coe_preimputation x]

/-- The zero preimputation belongs to the core of `exampleGame`, so `exampleGame` is balanced. -/
theorem isBalancedGame_exampleGame : IsBalancedGame exampleGame := by
  rw [isBalancedGame_iff_coreSet_nonempty exampleGame_grandCoalition]
  refine ⟨0, (mem_coreSet_exampleGame_iff 0).mpr fun i ↦ ?_⟩
  simp

end WorkedExample

section UniformUnboundedness

variable {N : Type*} [Fintype N]

/-- Uniform unboundedness of `V : Preimputation N → ℝ` on a set `E`: for every `α > 0`, there is
a compact subset `K ⊆ E` outside which `V(x) ≥ α`. -/
def IsUniformlyUnboundedOn (V : Preimputation N → ℝ) (E : Set (Preimputation N)) : Prop :=
  ∀ α > 0, ∃ K ⊆ E, IsCompact K ∧ ∀ x ∈ E \ K, α ≤ V x

/-- Definitional equality for `IsUniformlyUnboundedOn`. -/
lemma isUniformlyUnboundedOn_def (V : Preimputation N → ℝ) (E : Set (Preimputation N)) :
    IsUniformlyUnboundedOn V E =
      (∀ α > 0, ∃ K ⊆ E, IsCompact K ∧ ∀ x ∈ E \ K, α ≤ V x) := rfl

@[simp, grind =]
lemma isUniformlyUnboundedOn_iff {V : Preimputation N → ℝ} {E : Set (Preimputation N)} :
    IsUniformlyUnboundedOn V E ↔
      ∀ α > 0, ∃ K ⊆ E, IsCompact K ∧ ∀ x ∈ E \ K, α ≤ V x := Iff.rfl

/-- Strict-subset variant of uniform unboundedness (`K ⊂ E`, `K ≠ E`), valid when `|N| ≥ 2`. -/
def IsUniformlyUnboundedStrictOn (V : Preimputation N → ℝ) (E : Set (Preimputation N)) : Prop :=
  ∀ α > 0, ∃ K ⊂ E, IsCompact K ∧ ∀ x ∈ E \ K, α ≤ V x

/-- Definitional equality for `IsUniformlyUnboundedStrictOn`. -/
lemma isUniformlyUnboundedStrictOn_def (V : Preimputation N → ℝ) (E : Set (Preimputation N)) :
    IsUniformlyUnboundedStrictOn V E =
      (∀ α > 0, ∃ K ⊂ E, IsCompact K ∧ ∀ x ∈ E \ K, α ≤ V x) := rfl

@[simp, grind =]
lemma isUniformlyUnboundedStrictOn_iff {V : Preimputation N → ℝ} {E : Set (Preimputation N)} :
    IsUniformlyUnboundedStrictOn V E ↔
      ∀ α > 0, ∃ K ⊂ E, IsCompact K ∧ ∀ x ∈ E \ K, α ≤ V x := Iff.rfl

/-- Outside the `ε`-core `C_ε(v)` (for `ε ≥ 0`), the dissatisfaction satisfies
`ϑ(x) > (1 / 2) ε^2`. -/
theorem dissatisfaction_gt_half_sq_of_notMem_epsCoreSet {v : Coalition N → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {x : Preimputation N} (hx : x ∉ epsCoreSet v ε) :
    (1 / 2 : ℝ) * ε ^ 2 < dissatisfaction v x := by
  classical
  rw [mem_epsCoreSet_iff] at hx
  push Not at hx
  obtain ⟨S, -, hS⟩ := hx
  have hex : ε < excess v x S := by
    rw [excess_def]
    linarith
  have hex_pos : 0 < excess v x S := lt_of_le_of_lt hε hex
  have hterm : (1 / 2 : ℝ) * ε ^ 2 < (1 / 2 : ℝ) * (max 0 (excess v x S)) ^ 2 := by
    rw [max_eq_right hex_pos.le]
    nlinarith
  have hsingle : (max 0 (excess v x S)) ^ 2 ≤
      ∑ T : Coalition N, (max 0 (excess v x T)) ^ 2 :=
    Finset.single_le_sum (fun T _ ↦ sq_nonneg (max 0 (excess v x T))) (Finset.mem_univ S)
  rw [dissatisfaction_def]
  linarith

/-- For any game `(N, v)` on a nonempty finite player set `N`, the dissatisfaction field `ϑ` is
uniformly unbounded on `X`. -/
theorem isUniformlyUnboundedOn_dissatisfaction [Nonempty N] (v : Coalition N → ℝ) :
    IsUniformlyUnboundedOn (dissatisfaction v) Set.univ := by
  intro α hα
  let ε : ℝ := Real.sqrt (2 * α)
  refine ⟨epsCoreSet v ε, Set.subset_univ _, isCompact_epsCoreSet v ε, fun x hx ↦ ?_⟩
  have hnot : x ∉ epsCoreSet v ε := hx.2
  have hgt := dissatisfaction_gt_half_sq_of_notMem_epsCoreSet (Real.sqrt_nonneg (2 * α)) hnot
  have hsq : ε ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  rw [hsq] at hgt
  linarith

/-- When `|N| ≥ 2` (`[Nontrivial N]`), the `ε`-core `C_{√(2α)}(v)` is a strict compact subset
`K ⊂ Set.univ`, giving literal strict-inclusion uniform unboundedness of `ϑ`. -/
theorem isUniformlyUnboundedStrictOn_dissatisfaction [Nontrivial N] (v : Coalition N → ℝ) :
    IsUniformlyUnboundedStrictOn (dissatisfaction v) Set.univ := by
  classical
  intro α hα
  let ε : ℝ := Real.sqrt (2 * α)
  refine ⟨epsCoreSet v ε, ?_, isCompact_epsCoreSet v ε, fun x hx ↦ ?_⟩
  · refine ⟨Set.subset_univ _, fun huniv ↦ ?_⟩
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Preimputation N)).mp
      (isBounded_epsCoreSet v ε)
    obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne N
    let w : Preimputation N :=
      ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else if i = i₁ then -1 else 0), by
        rw [mem_preimputationSubspace_iff]
        have hsplit : ∑ i : N, (if i = i₀ then (1 : ℝ) else if i = i₁ then -1 else 0) =
            (1 : ℝ) + (-1 : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hi₁ : i₁ ∈ Finset.univ.erase i₀ :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
          rw [← Finset.add_sum_erase _ _ hi₁]
          simp only [hne.symm, ↓reduceIte]
          have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
              (if x = i₀ then (1 : ℝ) else if x = i₁ then -1 else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
              have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [hj0, hj1]
          rw [hrest, add_zero]
        linarith⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 := congrArg (fun u : Preimputation N ↦ (u : EuclideanSpace ℝ N) i₀) hw0
      simp [w] at h0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let z : Preimputation N := ((max B 0 + 1) / ‖w‖) • w
    have hz_mem : z ∈ epsCoreSet v ε := huniv (Set.mem_univ z)
    have hz_ball := hB hz_mem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw_pos.ne'] at hz_ball
    linarith [le_max_left B 0]
  · have hnot : x ∉ epsCoreSet v ε := hx.2
    have hgt := dissatisfaction_gt_half_sq_of_notMem_epsCoreSet (Real.sqrt_nonneg (2 * α)) hnot
    have hsq : ε ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
    rw [hsq] at hgt
    linarith

end UniformUnboundedness

end Papers.arxiv_2507_02918
