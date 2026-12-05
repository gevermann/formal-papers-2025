module

public import Papers.arxiv_2510_11061.UniformlySpread

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Roughly Shift-Invariant and Almost Periodic Discrete Multisets

Formalization under standard Lean axioms of Section 5, Part 1 (Definition 2, Theorems 4–5, the
multiset ball-asymptotic Corollary, Definition 3, and the implication from almost periodic to
roughly shift-invariant and uniformly spread) of A. Dudko and S. Favorov,
*A new description of uniformly spread discrete sets*
(`arXiv:2510.11061`, `PPF63.tex`, lines 545–600).

## Main declarations

- **Discrete multisets and multiplicity-counted cardinality**:
  `Papers.arxiv_2510_11061.IsDiscreteMultiset`,
  `Papers.arxiv_2510_11061.isDiscreteMultiset_def`,
  `Papers.arxiv_2510_11061.isDiscreteMultiset_iff`,
  `Papers.arxiv_2510_11061.isDiscreteMultiset_iff_tendsto_norm`,
  `Papers.arxiv_2510_11061.IsDiscreteMultiset.preimage_finite_of_isBounded`,
  `Papers.arxiv_2510_11061.multisetCard`, `Papers.arxiv_2510_11061.multisetCard_def`.
- **Uniformly spread multisets**:
  `Papers.arxiv_2510_11061.IsUniformlySpreadMultiset`,
  `Papers.arxiv_2510_11061.isUniformlySpreadMultiset_def`,
  `Papers.arxiv_2510_11061.isUniformlySpreadMultiset_iff`,
  `Papers.arxiv_2510_11061.isUniformlySpreadMultiset_ball_discrepancy`,
  `Papers.arxiv_2510_11061.IsUniformlySpreadMultiset.isRoughlyShiftInvariantMultiset`.
- **Roughly shift-invariant multisets (Definition 2)**:
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariantMultiset_def`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariantMultiset_iff`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset.isDiscreteMultiset`,
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariantMultiset_iff_relativelyDense`.
- **Injective perturbation and reduction to discrete sets**:
  `Papers.arxiv_2510_11061.exists_injective_perturbation`.
- **Multiset uniform density and uniformly spread structure (Theorems 4–5 and Corollary)**:
  `Papers.arxiv_2510_11061.theorem_4`, `Papers.arxiv_2510_11061.multisetDensity`,
  `Papers.arxiv_2510_11061.multisetDensity_pos`,
  `Papers.arxiv_2510_11061.tendstoUniformly_multiset_ball_density`,
  `Papers.arxiv_2510_11061.multisetDensity_eq_of_tendsto_ball`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset.isUniformlySpreadMultiset`,
  `Papers.arxiv_2510_11061.theorem_5`,
  `Papers.arxiv_2510_11061.corollary_multiset_ball_asymptotic`.
- **Almost periodic discrete multisets and sets (Definition 3)**:
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMultiset`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMultiset_def`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMultiset_iff`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMultiset.isRoughlyShiftInvariantMultiset`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMultiset.isUniformlySpreadMultiset`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMultiset.ball_asymptotic`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicSet`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_def`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_iff`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicSet.isRoughlyShiftInvariant`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicSet.isUniformlySpread`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicSet.ball_asymptotic`.

## Source correspondence

Corresponds to `PPF63.tex` (`arXiv:2510.11061`):
- Section 5 (`lines 548–556`): discrete multisets
  (`Papers.arxiv_2510_11061.IsDiscreteMultiset`), multiplicity-counted cardinality
  (`Papers.arxiv_2510_11061.multisetCard`), and uniformly spread multisets
  (`Papers.arxiv_2510_11061.IsUniformlySpreadMultiset`).
- Section 5, Definition 2 (`\label{D2}`, `lines 558–563`): roughly shift-invariant multisets
  (`Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset`).
- Section 5, Theorem 4 (`\label{T4}`, `lines 566–571`): `Papers.arxiv_2510_11061.theorem_4`,
  `Papers.arxiv_2510_11061.multisetDensity`, `Papers.arxiv_2510_11061.multisetDensity_pos`,
  `Papers.arxiv_2510_11061.tendstoUniformly_multiset_ball_density`.
- Section 5, Theorem 5 (`\label{T5}`, `lines 573–578`): `Papers.arxiv_2510_11061.theorem_5`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset.isUniformlySpreadMultiset`.
- Section 5, perturbation lemma and multiset Corollary (`lines 579–582`):
  `Papers.arxiv_2510_11061.exists_injective_perturbation`,
  `Papers.arxiv_2510_11061.corollary_multiset_ball_asymptotic`.
- Section 5, Definition 3 (`\label{D3}`, `lines 591–598`): almost periodic discrete multisets and
  sets (`Papers.arxiv_2510_11061.IsAlmostPeriodicMultiset`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicSet`) and their inclusion in roughly shift-invariant
  and uniformly spread (multi)sets.

## Formalization Notes

In `PPF63.tex` (`arXiv:2510.11061`), Definition 2 (`\label{D2}`,
lines 558–563) carries over the omission of the uniform bound `L < ∞` from Definition 1
(`\label{D1}`, lines 146–149), printing `sup_{n ∈ ℕ} |a_n + x - a_{σ_x(n)}| < ∞` rather than `< L`
uniformly in `x`. Here `Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset` formalizes the
uniform bound `< L`; see `README.md#formalization-notes`. In addition, line 581 refers to the
dimension as `n > 1` and `n = 1` instead of `d > 1` and `d = 1`; our direct proof of
`Papers.arxiv_2510_11061.corollary_multiset_ball_asymptotic` from
`Papers.arxiv_2510_11061.ball_discrepancy_of_equiv_scaledIntLattice` covers all `d ≥ 1`
uniformly.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open Filter MeasureTheory

/-! ### Discrete multisets and multiplicity-counted cardinality -/

/-- A discrete multiset in `ℝ^d` represented as a sequence `a : ℕ → ℝ^d` with no finite limit
points, meaning `{n : ℕ | a n ∈ B(x, r)}` is finite for every open ball `B(x, r)`. -/
def IsDiscreteMultiset {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {n : ℕ | a n ∈ Metric.ball x r}.Finite

/-- Definitional equality for `IsDiscreteMultiset`. -/
theorem isDiscreteMultiset_def {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsDiscreteMultiset a =
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {n : ℕ | a n ∈ Metric.ball x r}.Finite :=
  rfl

/-- Logical characterization of `IsDiscreteMultiset`. -/
@[grind =]
theorem isDiscreteMultiset_iff {d : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsDiscreteMultiset a ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {n : ℕ | a n ∈ Metric.ball x r}.Finite :=
  Iff.rfl

/-- A discrete multiset visits every bounded subset of `ℝ^d` only finitely many times. -/
theorem IsDiscreteMultiset.preimage_finite_of_isBounded {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsDiscreteMultiset a)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    (a ⁻¹' S).Finite := by
  obtain ⟨r, hr⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  exact (ha 0 r).subset fun n hn ↦ hr hn

/-- A sequence `a : ℕ → ℝ^d` is a discrete multiset if and only if `‖a n‖ → ∞` as `n → ∞`. -/
theorem isDiscreteMultiset_iff_tendsto_norm {d : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsDiscreteMultiset a ↔ Tendsto (fun n : ℕ ↦ ‖a n‖) atTop atTop := by
  constructor
  · intro ha
    rw [tendsto_atTop_atTop]
    intro R
    have hfin : {n : ℕ | a n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1)}.Finite :=
      ha 0 (max R 0 + 1)
    by_cases hempty : hfin.toFinset.Nonempty
    · refine ⟨hfin.toFinset.max' hempty + 1, fun n hn ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : n ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hlt (by linarith [le_max_left R 0])
      have hle := Finset.le_max' _ n hmem
      omega
    · refine ⟨0, fun n _ ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : n ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hlt (by linarith [le_max_left R 0])
      exact hempty ⟨n, hmem⟩
  · intro hlim x r
    rw [tendsto_atTop_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (‖x‖ + max r 0 + 1)
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm] at hn
    by_contra hge
    have hge' : N ≤ n := Nat.le_of_not_lt hge
    have hnorm := hN n hge'
    have htri : ‖a n‖ ≤ ‖a n - x‖ + ‖x‖ := by
      have := norm_add_le (a n - x) x
      rwa [sub_add_cancel] at this
    linarith [le_max_left r 0]

/-- Multiplicity-counted cardinality `#(A ∩ S)` of a multiset `a : ℕ → ℝ^d` in a set `S ⊆ ℝ^d`. -/
noncomputable def multisetCard {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (a ⁻¹' S).ncard

/-- Definitional equality for `multisetCard`. -/
theorem multisetCard_def {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    multisetCard a S = (a ⁻¹' S).ncard :=
  rfl

/-! ### Uniformly spread multisets -/

/-- A discrete multiset `a : ℕ → ℝ^d` is uniformly spread of density `α > 0` if there exist
`C : ℝ` and a bijection `σ : ℕ ≃ α ^ (-1 / d) · ℤ^d` with `‖σ n - a n‖ < C` for all `n : ℕ`. -/
def IsUniformlySpreadMultiset {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (α : ℝ) : Prop :=
  0 < α ∧ IsDiscreteMultiset a ∧
    ∃ C : ℝ, ∃ σ : ℕ ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
      ∀ n : ℕ, ‖(σ n : EuclideanSpace ℝ (Fin d)) - a n‖ < C

/-- Definitional equality for `IsUniformlySpreadMultiset`. -/
theorem isUniformlySpreadMultiset_def {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    IsUniformlySpreadMultiset a α =
      (0 < α ∧ IsDiscreteMultiset a ∧
        ∃ C : ℝ, ∃ σ : ℕ ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
          ∀ n : ℕ, ‖(σ n : EuclideanSpace ℝ (Fin d)) - a n‖ < C) :=
  rfl

/-- Logical characterization of `IsUniformlySpreadMultiset`. -/
@[grind =]
theorem isUniformlySpreadMultiset_iff {d : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} {α : ℝ} :
    IsUniformlySpreadMultiset a α ↔
      0 < α ∧ IsDiscreteMultiset a ∧
        ∃ C : ℝ, ∃ σ : ℕ ≃ scaledIntLattice (d := d) (α ^ (-(1 / (d : ℝ)))),
          ∀ n : ℕ, ‖(σ n : EuclideanSpace ℝ (Fin d)) - a n‖ < C :=
  Iff.rfl

/-- Direct uniform `O(R ^ (d - 1))` Euclidean ball discrepancy for any uniformly spread multiset
`a : ℕ → ℝ^d` (`d ≥ 1`) of density `D`. -/
theorem isUniformlySpreadMultiset_ball_discrepancy {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {D : ℝ} (ha : IsUniformlySpreadMultiset a D) :
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |(multisetCard a (Metric.ball x R) : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) := by
  obtain ⟨hD, _, C, σ, hσ⟩ := ha
  obtain ⟨K, hK⟩ := ball_discrepancy_of_equiv_scaledIntLattice (f := a) hD σ hσ
  exact ⟨K, 1, zero_lt_one, fun R hR x ↦ hK R hR x⟩

/-! ### Definition 2: Roughly shift-invariant multisets -/

/-- A discrete multiset `a : ℕ → ℝ^d` is roughly shift-invariant if there exists a uniform bound
`L : ℝ` such that for every shift `x ∈ ℝ^d` there is a bijection `σ : ℕ ≃ ℕ` with
`‖a n + x - a (σ n)‖ < L` for all `n : ℕ`. -/
def IsRoughlyShiftInvariantMultiset {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsDiscreteMultiset a ∧
    ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : ℕ ≃ ℕ,
      ∀ n : ℕ, ‖a n + x - a (σ n)‖ < L

/-- Definitional equality for `IsRoughlyShiftInvariantMultiset`. -/
theorem isRoughlyShiftInvariantMultiset_def {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsRoughlyShiftInvariantMultiset a =
      (IsDiscreteMultiset a ∧
        ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : ℕ ≃ ℕ,
          ∀ n : ℕ, ‖a n + x - a (σ n)‖ < L) :=
  rfl

/-- Logical characterization of `IsRoughlyShiftInvariantMultiset`. -/
@[grind =]
theorem isRoughlyShiftInvariantMultiset_iff {d : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsRoughlyShiftInvariantMultiset a ↔
      IsDiscreteMultiset a ∧
        ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : ℕ ≃ ℕ,
          ∀ n : ℕ, ‖a n + x - a (σ n)‖ < L :=
  Iff.rfl

/-- Every roughly shift-invariant multiset is discrete. -/
theorem IsRoughlyShiftInvariantMultiset.isDiscreteMultiset {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsRoughlyShiftInvariantMultiset a) :
    IsDiscreteMultiset a :=
  ha.1

/-- Every uniformly spread multiset is roughly shift-invariant. -/
theorem IsUniformlySpreadMultiset.isRoughlyShiftInvariantMultiset {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {α : ℝ} (ha : IsUniformlySpreadMultiset a α) :
    IsRoughlyShiftInvariantMultiset a := by
  obtain ⟨hα, hdisc, C, τ, hτ⟩ := ha
  have hc : α ^ (-(1 / (d : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  obtain ⟨_, L₀, hL₀⟩ := isRoughlyShiftInvariant_scaledIntLattice (d := d) hc
  refine ⟨hdisc, 2 * C + L₀, fun x ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := hL₀ x
  let σ : ℕ ≃ ℕ := τ.trans (ρ.trans τ.symm)
  refine ⟨σ, fun n ↦ ?_⟩
  have hτσ : τ (σ n) = ρ (τ n) := by simp [σ]
  have hsplit : a n + x - a (σ n) =
      (a n - (τ n : EuclideanSpace ℝ (Fin d))) +
      (((τ n : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ n) : EuclideanSpace ℝ (Fin d))) +
      ((τ (σ n) : EuclideanSpace ℝ (Fin d)) - a (σ n))) := by
    rw [hτσ]; abel
  rw [hsplit]
  have h1 : ‖a n - (τ n : EuclideanSpace ℝ (Fin d))‖ < C := by
    rw [norm_sub_rev]; exact hτ n
  have h2 : ‖(τ n : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ n) : EuclideanSpace ℝ (Fin d))‖ < L₀ :=
    hρ (τ n)
  have h3 : ‖(τ (σ n) : EuclideanSpace ℝ (Fin d)) - a (σ n)‖ < C := hτ (σ n)
  calc ‖(a n - (τ n : EuclideanSpace ℝ (Fin d))) +
        (((τ n : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ n) : EuclideanSpace ℝ (Fin d))) +
        ((τ (σ n) : EuclideanSpace ℝ (Fin d)) - a (σ n)))‖
      ≤ ‖a n - (τ n : EuclideanSpace ℝ (Fin d))‖ +
        ‖((τ n : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ n) : EuclideanSpace ℝ (Fin d))) +
        ((τ (σ n) : EuclideanSpace ℝ (Fin d)) - a (σ n))‖ := norm_add_le _ _
    _ ≤ ‖a n - (τ n : EuclideanSpace ℝ (Fin d))‖ +
        (‖(τ n : EuclideanSpace ℝ (Fin d)) + x - (ρ (τ n) : EuclideanSpace ℝ (Fin d))‖ +
        ‖(τ (σ n) : EuclideanSpace ℝ (Fin d)) - a (σ n)‖) :=
        add_le_add_right (norm_add_le _ _) _
    _ < C + (L₀ + C) := by linarith
    _ = 2 * C + L₀ := by ring

/-- To verify rough shift-invariance of a discrete multiset `a`, it suffices to check the uniform
shift-bijection condition on any relatively dense subset `E ⊆ ℝ^d`. -/
theorem isRoughlyShiftInvariantMultiset_iff_relativelyDense {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Fourier.IsRelativelyDense E) :
    IsRoughlyShiftInvariantMultiset a ↔
      IsDiscreteMultiset a ∧
        ∃ L : ℝ, ∀ x ∈ E, ∃ σ : ℕ ≃ ℕ, ∀ n : ℕ, ‖a n + x - a (σ n)‖ < L := by
  constructor
  · rintro ⟨hdisc, L, hL⟩
    exact ⟨hdisc, L, fun x _ ↦ hL x⟩
  · rintro ⟨hdisc, L, hL⟩
    obtain ⟨R, _, hR⟩ := hE.exists_pos
    refine ⟨hdisc, L + R, fun x ↦ ?_⟩
    obtain ⟨y, hyE, hyB⟩ := hR x
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyB
    obtain ⟨σ, hσ⟩ := hL y hyE
    refine ⟨σ, fun n ↦ ?_⟩
    have hsplit : a n + x - a (σ n) = (a n + y - a (σ n)) + (x - y) := by abel
    rw [hsplit]
    exact lt_of_le_of_lt (norm_add_le _ _) (add_lt_add (hσ n) hyB)

/-! ### Injective perturbation lemma -/

private lemma exists_vector_norm_lt_not_mem_finset {d : ℕ} [NeZero d]
    (S : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ < ε ∧ v ∉ S := by
  let e₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let f : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ EuclideanSpace.single e₀ (ε / ((k : ℝ) + 2))
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) h
    simp only [f, PiLp.single_apply, ite_true] at hcoord
    have hk₁ : (k₁ : ℝ) + 2 ≠ 0 := by positivity
    have hk₂ : (k₂ : ℝ) + 2 ≠ 0 := by positivity
    have hEq : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
      have := (div_eq_div_iff hk₁ hk₂).mp hcoord
      have hmul : ε * ((k₂ : ℝ) + 2) = ε * ((k₁ : ℝ) + 2) := by linarith
      exact (mul_left_cancel₀ hε.ne' hmul).symm
    have hnat : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact_mod_cast hnat
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  obtain ⟨v, ⟨k, rfl⟩, hvnot⟩ := (hinf.sdiff S.finite_toSet).nonempty
  refine ⟨f k, ?_, hvnot⟩
  simp only [f, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (div_pos hε (by positivity : (0 : ℝ) < (k : ℝ) + 2))]
  have hk_gt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_lt_self hε hk_gt

/-- Every sequence `a : ℕ → ℝ^d` (`d ≥ 1`) can be perturbed by vectors `r n` with `‖r n‖ < ε`
(`ε > 0`) so that `n ↦ a n + r n` is injective. -/
theorem exists_injective_perturbation {d : ℕ} [NeZero d]
    (a : ℕ → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ n : ℕ, ‖r n‖ < ε) ∧ Function.Injective (fun n ↦ a n + r n) := by
  classical
  have hstep : ∀ (n : ℕ) (prev : ∀ k : Fin n, EuclideanSpace ℝ (Fin d)),
      ∃ v : EuclideanSpace ℝ (Fin d),
        ‖v‖ < ε ∧ ∀ k : Fin n, a k.1 + prev k ≠ a n + v := by
    intro n prev
    let S : Finset (EuclideanSpace ℝ (Fin d)) :=
      Finset.univ.image fun k : Fin n ↦ a k.1 + prev k - a n
    obtain ⟨v, hv_lt, hv_not⟩ := exists_vector_norm_lt_not_mem_finset S hε
    refine ⟨v, hv_lt, fun k hEq ↦ hv_not ?_⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by rw [hEq, add_sub_cancel_left]⟩
  let r : ℕ → EuclideanSpace ℝ (Fin d) :=
    Nat.strongRec fun n rec ↦
      Classical.choose (hstep n (fun k : Fin n ↦ rec k.1 k.2))
  have hr_spec : ∀ n : ℕ,
      ‖r n‖ < ε ∧ ∀ k : Fin n, a k.1 + r k.1 ≠ a n + r n := by
    intro n
    have hrn : r n = Classical.choose (hstep n (fun k : Fin n ↦ r k.1)) := by
      simpa only [r] using Nat.strongRec_eq (fun n rec ↦
        Classical.choose (hstep n (fun k : Fin n ↦ rec k.1 k.2))) n
    rw [hrn]
    exact Classical.choose_spec (hstep n (fun k : Fin n ↦ r k.1))
  refine ⟨r, fun n ↦ (hr_spec n).1, fun k m hEq ↦ ?_⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · exact False.elim ((hr_spec m).2 ⟨k, hlt⟩ hEq)
  · rfl
  · exact False.elim ((hr_spec k).2 ⟨m, hgt⟩ hEq.symm)

/-! ### Private reduction from roughly shift-invariant multisets to sets -/

private lemma exists_perturbed_roughlyShiftInvariant_set {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsRoughlyShiftInvariantMultiset a) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin d))) (θ : ℕ ≃ A),
      IsRoughlyShiftInvariant A ∧
      A.Nonempty ∧
      ∀ n : ℕ, ‖(θ n : EuclideanSpace ℝ (Fin d)) - a n‖ < 1 := by
  obtain ⟨hdisc, L, hL⟩ := ha
  obtain ⟨r, hr_lt, hinj⟩ := exists_injective_perturbation a zero_lt_one
  let b : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ a n + r n
  let A : Set (EuclideanSpace ℝ (Fin d)) := Set.range b
  let θ : ℕ ≃ A := Equiv.ofInjective b hinj
  have hθ_dist : ∀ n : ℕ, ‖(θ n : EuclideanSpace ℝ (Fin d)) - a n‖ < 1 := fun n ↦ by
    have hval : (θ n : EuclideanSpace ℝ (Fin d)) = a n + r n := rfl
    rw [hval, add_sub_cancel_left]
    exact hr_lt n
  have hA_loc : ProbabilityTheory.IsLocallyFiniteSet A := by
    rw [isLocallyFiniteSet_iff_forall_ball_finite]
    intro x R
    have hsub : A ∩ Metric.ball x R ⊆ b '' {n : ℕ | a n ∈ Metric.ball x (R + 1)} := by
      rintro y ⟨⟨n, rfl⟩, hy⟩
      refine ⟨n, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, Metric.mem_ball] at hy ⊢
      have hdist : dist (a n) (b n) < 1 := by
        rw [dist_comm, dist_eq_norm]
        simpa only [b, add_sub_cancel_left] using hr_lt n
      exact lt_of_le_of_lt (dist_triangle (a n) (b n) x) (by linarith)
    exact ((hdisc x (R + 1)).image b).subset hsub
  have hA_rsi : IsRoughlyShiftInvariant A := by
    refine ⟨hA_loc, L + 2, fun x ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := hL x
    let σ' : A ≃ A := θ.symm.trans (σ.trans θ)
    refine ⟨σ', fun y ↦ ?_⟩
    let n : ℕ := θ.symm y
    have hy : (y : EuclideanSpace ℝ (Fin d)) = b n := by
      have := congrArg Subtype.val (θ.apply_symm_apply y)
      exact this.symm
    have hσy : (σ' y : EuclideanSpace ℝ (Fin d)) = b (σ n) := rfl
    rw [hy, hσy]
    have hsplit : b n + x - b (σ n) = (a n + x - a (σ n)) + (r n - r (σ n)) := by
      simp only [b]; abel
    rw [hsplit]
    calc ‖(a n + x - a (σ n)) + (r n - r (σ n))‖
        ≤ ‖a n + x - a (σ n)‖ + ‖r n - r (σ n)‖ := norm_add_le _ _
      _ ≤ ‖a n + x - a (σ n)‖ + (‖r n‖ + ‖r (σ n)‖) := add_le_add_right (norm_sub_le _ _) _
      _ < L + (1 + 1) := by linarith [hσ n, hr_lt n, hr_lt (σ n)]
      _ = L + 2 := by ring
  exact ⟨A, θ, hA_rsi, ⟨b 0, ⟨0, rfl⟩⟩, hθ_dist⟩

private lemma tendstoUniformly_ball_density_of_bounded_equiv {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {A : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hD_pos : 0 < D) (hA_loc : ProbabilityTheory.IsLocallyFiniteSet A)
    (hlimA : TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal)
      (fun _ ↦ D) atTop)
    (θ : ℕ ≃ A) (hθ : ∀ n : ℕ, ‖(θ n : EuclideanSpace ℝ (Fin d)) - a n‖ < 1) :
    TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal)
      (fun _ ↦ D) atTop := by
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hvol_ball : ∀ (x : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      (volume (Metric.ball x R)).toReal = R ^ d * ω := by
    intro x R hR
    have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hR
    rw [finrank_euclideanSpace_fin] at hhaar
    rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
  have hcard_sand : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ),
      (A ∩ Metric.ball x (T - 1)).ncard ≤ multisetCard a (Metric.ball x T) ∧
      multisetCard a (Metric.ball x T) ≤ (A ∩ Metric.ball x (T + 1)).ncard := by
    intro x T
    have hfin_up : (A ∩ Metric.ball x (T + 1)).Finite :=
      inter_ball_finite_of_isLocallyFiniteSet hA_loc x (T + 1)
    have hup : (a ⁻¹' Metric.ball x T).ncard ≤ (A ∩ Metric.ball x (T + 1)).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun n ↦ (θ n : EuclideanSpace ℝ (Fin d)))
        (fun n hn ↦ ⟨(θ n).2, ?_⟩)
        (fun n₁ _ n₂ _ h ↦ θ.injective (Subtype.ext h)) hfin_up
      rw [Set.mem_preimage, Metric.mem_ball] at hn
      rw [Metric.mem_ball]
      have hdist : dist (θ n : EuclideanSpace ℝ (Fin d)) (a n) < 1 := by
        rw [dist_eq_norm]; exact hθ n
      exact lt_of_le_of_lt (dist_triangle (θ n : EuclideanSpace ℝ (Fin d)) (a n) x) (by linarith)
    have hfin_a : (a ⁻¹' Metric.ball x T).Finite := by
      refine hfin_up.preimage (Subtype.val_injective.comp θ.injective).injOn |>.subset ?_
      intro n hn
      refine ⟨(θ n).2, ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball] at hn
      rw [Function.comp_apply, Metric.mem_ball]
      have hdist : dist (θ n : EuclideanSpace ℝ (Fin d)) (a n) < 1 := by
        rw [dist_eq_norm]; exact hθ n
      exact lt_of_le_of_lt (dist_triangle (θ n : EuclideanSpace ℝ (Fin d)) (a n) x) (by linarith)
    have hlo : (A ∩ Metric.ball x (T - 1)).ncard ≤ (a ⁻¹' Metric.ball x T).ncard := by
      classical
      let g : EuclideanSpace ℝ (Fin d) → ℕ := fun y ↦
        if hy : y ∈ A then θ.symm ⟨y, hy⟩ else 0
      refine Set.ncard_le_ncard_of_injOn g (fun y ⟨hyA, hyB⟩ ↦ ?_)
        (fun y₁ ⟨hy₁, _⟩ y₂ ⟨hy₂, _⟩ h ↦ ?_) hfin_a
      · simp only [Set.mem_preimage, g, dite_eq_left, hyA]
        rw [Metric.mem_ball] at hyB ⊢
        let n : ℕ := θ.symm ⟨y, hyA⟩
        have hθn : (θ n : EuclideanSpace ℝ (Fin d)) = y :=
          congrArg Subtype.val (θ.apply_symm_apply _)
        have hdist : dist (a n) y < 1 := by
          rw [dist_comm, dist_eq_norm, ← hθn]; exact hθ n
        exact lt_of_le_of_lt (dist_triangle (a n) y x) (by linarith)
      · simp only [g, dite_eq_left, hy₁, hy₂] at h
        exact congrArg Subtype.val (θ.symm.injective h)
    exact ⟨hlo, hup⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ : ℝ := min (ε / 4) (D / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_D : δ ≤ D / 2 := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hlimA) δ hδ_pos)
  have hratio_add : Tendsto (fun T : ℝ ↦ ((T + 1) / T) ^ d) atTop (nhds 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) + 1 / T) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    have h2 : Tendsto (fun T : ℝ ↦ (T + 1) / T) atTop (nhds 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    simpa only [one_pow] using h2.pow d
  have hratio_sub : Tendsto (fun T : ℝ ↦ ((T - 1) / T) ^ d) atTop (nhds 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) - 1 / T) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun T : ℝ ↦ (T - 1) / T) atTop (nhds 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    simpa only [one_pow] using h2.pow d
  have hev_up : ∀ᶠ T : ℝ in atTop, (D + δ) * ((T + 1) / T) ^ d < D + ε :=
    (by simpa using hratio_add.const_mul (D + δ) :
      Tendsto (fun T : ℝ ↦ (D + δ) * ((T + 1) / T) ^ d) atTop (nhds (D + δ))).eventually
      (gt_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ T : ℝ in atTop, D - ε < (D - δ) * ((T - 1) / T) ^ d :=
    (by simpa using hratio_sub.const_mul (D - δ) :
      Tendsto (fun T : ℝ ↦ (D - δ) * ((T - 1) / T) ^ d) atTop (nhds (D - δ))).eventually
      (lt_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (max (T₀ + 1) 2), hev_up, hev_lo]
    with T hT hup_eps hlo_eps x
  have hT_pos : 0 < T := by linarith [le_max_right (T₀ + 1) 2]
  have hTm1_pos : 0 < T - 1 := by linarith [le_max_right (T₀ + 1) 2]
  have hTp1_pos : 0 < T + 1 := by linarith
  have hTm1_ge : T₀ ≤ T - 1 := by linarith [le_max_left (T₀ + 1) 2]
  have hTp1_ge : T₀ ≤ T + 1 := by linarith [le_max_left (T₀ + 1) 2]
  obtain ⟨hlo_c, hup_c⟩ := hcard_sand x T
  have hA_up := hT₀ (T + 1) hTp1_ge x
  have hA_lo := hT₀ (T - 1) hTm1_ge x
  rw [Real.dist_eq, abs_lt] at hA_up hA_lo
  have hup_val : (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal <
      D + ε := by
    have h1 : (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal ≤
        ((A ∩ Metric.ball x (T + 1)).ncard : ℝ) / (volume (Metric.ball x (T + 1))).toReal *
          ((T + 1) / T) ^ d := by
      rw [hvol_ball x hT_pos, hvol_ball x hTp1_pos, div_pow]
      have hmul : ((A ∩ Metric.ball x (T + 1)).ncard : ℝ) / ((T + 1) ^ d * ω) *
            ((T + 1) ^ d / T ^ d) =
          ((A ∩ Metric.ball x (T + 1)).ncard : ℝ) / (T ^ d * ω) := by
        field_simp [hT_pos.ne', hTp1_pos.ne', hω_pos.ne']
      rw [hmul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hup_c) (by positivity)
    have h2 : ((A ∩ Metric.ball x (T + 1)).ncard : ℝ) / (volume (Metric.ball x (T + 1))).toReal *
          ((T + 1) / T) ^ d ≤ (D + δ) * ((T + 1) / T) ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo_val : D - ε <
      (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal := by
    have h1 : (D - δ) * ((T - 1) / T) ^ d ≤
        ((A ∩ Metric.ball x (T - 1)).ncard : ℝ) / (volume (Metric.ball x (T - 1))).toReal *
          ((T - 1) / T) ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : ((A ∩ Metric.ball x (T - 1)).ncard : ℝ) / (volume (Metric.ball x (T - 1))).toReal *
          ((T - 1) / T) ^ d ≤
        (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal := by
      rw [hvol_ball x hT_pos, hvol_ball x hTm1_pos, div_pow]
      have hmul : ((A ∩ Metric.ball x (T - 1)).ncard : ℝ) / ((T - 1) ^ d * ω) *
            ((T - 1) ^ d / T ^ d) =
          ((A ∩ Metric.ball x (T - 1)).ncard : ℝ) / (T ^ d * ω) := by
        field_simp [hT_pos.ne', hTm1_pos.ne', hω_pos.ne']
      rw [hmul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlo_c) (by positivity)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Theorems 4 and 5, and Multiset Corollary -/

/-- Uniform strictly positive asymptotic ball density for every roughly shift-invariant discrete
multiset `a : ℕ → ℝ^d` (`d ≥ 1`). -/
theorem theorem_4 {d : ℕ} [NeZero d] {a : ℕ → EuclideanSpace ℝ (Fin d)}
    (ha : IsRoughlyShiftInvariantMultiset a) :
    ∃ D : ℝ, 0 < D ∧
      TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal)
        (fun _ ↦ D) atTop := by
  obtain ⟨A, θ, hA_rsi, hA_ne, hθ⟩ := exists_perturbed_roughlyShiftInvariant_set ha
  exact ⟨density hA_rsi hA_ne, density_pos hA_rsi hA_ne,
    tendstoUniformly_ball_density_of_bounded_equiv (density_pos hA_rsi hA_ne)
      hA_rsi.isLocallyFiniteSet (tendstoUniformly_ball_density hA_rsi hA_ne) θ hθ⟩

/-- The unique positive asymptotic density `D > 0` of a roughly shift-invariant discrete multiset
`a : ℕ → ℝ^d` (`d ≥ 1`). -/
noncomputable def multisetDensity {d : ℕ} [NeZero d] {a : ℕ → EuclideanSpace ℝ (Fin d)}
    (ha : IsRoughlyShiftInvariantMultiset a) : ℝ :=
  Classical.choose (theorem_4 ha)

/-- The asymptotic density of any roughly shift-invariant discrete multiset is strictly positive. -/
theorem multisetDensity_pos {d : ℕ} [NeZero d] {a : ℕ → EuclideanSpace ℝ (Fin d)}
    (ha : IsRoughlyShiftInvariantMultiset a) :
    0 < multisetDensity ha :=
  (Classical.choose_spec (theorem_4 ha)).1

/-- Uniform convergence of multiset ball densities to `multisetDensity ha`. -/
theorem tendstoUniformly_multiset_ball_density {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsRoughlyShiftInvariantMultiset a) :
    TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal)
      (fun _ ↦ multisetDensity ha) atTop :=
  (Classical.choose_spec (theorem_4 ha)).2

/-- Uniqueness of `multisetDensity`: any limit `D` of the multiset ball density at the origin
equals `multisetDensity ha`. -/
theorem multisetDensity_eq_of_tendsto_ball {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsRoughlyShiftInvariantMultiset a) {D : ℝ}
    (hD : Tendsto
      (fun T : ℝ ↦ (multisetCard a (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T) : ℝ) /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T)).toReal)
      atTop (nhds D)) :
    multisetDensity ha = D :=
  tendsto_nhds_unique ((tendstoUniformly_multiset_ball_density ha).tendsto_at 0) hD

/-- Every roughly shift-invariant discrete multiset `a : ℕ → ℝ^d` (`d ≥ 1`) is uniformly spread of
density `multisetDensity ha`. -/
theorem IsRoughlyShiftInvariantMultiset.isUniformlySpreadMultiset {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsRoughlyShiftInvariantMultiset a) :
    IsUniformlySpreadMultiset a (multisetDensity ha) := by
  obtain ⟨A, θ, hA_rsi, hA_ne, hθ⟩ := exists_perturbed_roughlyShiftInvariant_set ha
  have hD_eq : multisetDensity ha = density hA_rsi hA_ne := by
    refine multisetDensity_eq_of_tendsto_ball ha ?_
    exact (tendstoUniformly_ball_density_of_bounded_equiv (density_pos hA_rsi hA_ne)
      hA_rsi.isLocallyFiniteSet (tendstoUniformly_ball_density hA_rsi hA_ne) θ hθ).tendsto_at 0
  rw [hD_eq]
  obtain ⟨hD_pos, _, C, τ, hτ⟩ := hA_rsi.isUniformlySpread hA_ne
  refine ⟨hD_pos, ha.isDiscreteMultiset, C + 1, θ.trans τ, fun n ↦ ?_⟩
  have hsplit : ((θ.trans τ) n : EuclideanSpace ℝ (Fin d)) - a n =
      ((τ (θ n) : EuclideanSpace ℝ (Fin d)) - (θ n : EuclideanSpace ℝ (Fin d))) +
      ((θ n : EuclideanSpace ℝ (Fin d)) - a n) := by
    simp only [Equiv.trans_apply]; abel
  rw [hsplit]
  exact lt_of_le_of_lt (norm_add_le _ _) (add_lt_add (hτ (θ n)) (hθ n))

/-- Every roughly shift-invariant discrete multiset `a : ℕ → ℝ^d` (`d ≥ 1`) is uniformly spread of
density `D = multisetDensity ha`, and admits `C : ℝ` and a bijection
`Θ : ℕ ≃ D ^ (-1 / d) · ℤ^d` with `‖a n - Θ n‖ < C` for all `n : ℕ`. -/
theorem theorem_5 {d : ℕ} [NeZero d] {a : ℕ → EuclideanSpace ℝ (Fin d)}
    (ha : IsRoughlyShiftInvariantMultiset a) :
    IsUniformlySpreadMultiset a (multisetDensity ha) ∧
      ∃ C : ℝ, ∃ Θ : ℕ ≃ scaledIntLattice (d := d) ((multisetDensity ha) ^ (-(1 / (d : ℝ)))),
        ∀ n : ℕ, ‖a n - (Θ n : EuclideanSpace ℝ (Fin d))‖ < C := by
  obtain ⟨_, _, C, Θ, hΘ⟩ := ha.isUniformlySpreadMultiset
  exact ⟨ha.isUniformlySpreadMultiset, C, Θ, fun n ↦ by rw [norm_sub_rev]; exact hΘ n⟩

/-- Multiset Euclidean ball-asymptotic Corollary (valid in every dimension `d ≥ 1`): for every
roughly shift-invariant discrete multiset `a : ℕ → ℝ^d` with density `D = multisetDensity ha`,
uniformly in `x ∈ ℝ^d`, `#(A ∩ B(x, R)) = D · m_d(B(x, R)) + O(R ^ (d - 1))` as `R → ∞`. -/
theorem corollary_multiset_ball_asymptotic {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsRoughlyShiftInvariantMultiset a) :
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |(multisetCard a (Metric.ball x R) : ℝ) -
        multisetDensity ha * (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1) :=
  isUniformlySpreadMultiset_ball_discrepancy ha.isUniformlySpreadMultiset

/-! ### Definition 3: Almost periodic discrete multisets and sets -/

/-- A discrete multiset `a : ℕ → ℝ^d` is almost periodic (Definition 3 of Dudko–Favorov) if for
every `ε > 0`, the set of `ε`-almost periods `{x | ∃ σ : ℕ ≃ ℕ, ∀ n, ‖a n + x - a (σ n)‖ < ε}` is
relatively dense in `ℝ^d`. -/
def IsAlmostPeriodicMultiset {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsDiscreteMultiset a ∧
    ∀ ε > 0, Fourier.IsRelativelyDense
      {x : EuclideanSpace ℝ (Fin d) | ∃ σ : ℕ ≃ ℕ, ∀ n : ℕ, ‖a n + x - a (σ n)‖ < ε}

/-- Definitional equality for `IsAlmostPeriodicMultiset`. -/
theorem isAlmostPeriodicMultiset_def {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsAlmostPeriodicMultiset a =
      (IsDiscreteMultiset a ∧
        ∀ ε > 0, Fourier.IsRelativelyDense
          {x : EuclideanSpace ℝ (Fin d) | ∃ σ : ℕ ≃ ℕ, ∀ n : ℕ, ‖a n + x - a (σ n)‖ < ε}) :=
  rfl

/-- Logical characterization of `IsAlmostPeriodicMultiset`. -/
@[grind =]
theorem isAlmostPeriodicMultiset_iff {d : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsAlmostPeriodicMultiset a ↔
      IsDiscreteMultiset a ∧
        ∀ ε > 0, Fourier.IsRelativelyDense
          {x : EuclideanSpace ℝ (Fin d) | ∃ σ : ℕ ≃ ℕ, ∀ n : ℕ, ‖a n + x - a (σ n)‖ < ε} :=
  Iff.rfl

/-- Every almost periodic discrete multiset in `ℝ^d` is roughly shift-invariant. -/
theorem IsAlmostPeriodicMultiset.isRoughlyShiftInvariantMultiset {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsAlmostPeriodicMultiset a) :
    IsRoughlyShiftInvariantMultiset a := by
  have hE : Fourier.IsRelativelyDense
      {x : EuclideanSpace ℝ (Fin d) | ∃ σ : ℕ ≃ ℕ, ∀ n : ℕ, ‖a n + x - a (σ n)‖ < 1} :=
    ha.2 1 zero_lt_one
  exact (isRoughlyShiftInvariantMultiset_iff_relativelyDense hE).mpr
    ⟨ha.1, 1, fun _ hx ↦ hx⟩

/-- Every almost periodic discrete multiset in `ℝ^d` (`d ≥ 1`) is uniformly spread. -/
theorem IsAlmostPeriodicMultiset.isUniformlySpreadMultiset {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsAlmostPeriodicMultiset a) :
    IsUniformlySpreadMultiset a (multisetDensity ha.isRoughlyShiftInvariantMultiset) :=
  ha.isRoughlyShiftInvariantMultiset.isUniformlySpreadMultiset

/-- Every almost periodic discrete multiset in `ℝ^d` (`d ≥ 1`) satisfies the uniform
`O(R ^ (d - 1))` Euclidean ball counting asymptotic. -/
theorem IsAlmostPeriodicMultiset.ball_asymptotic {d : ℕ} [NeZero d]
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsAlmostPeriodicMultiset a) :
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |(multisetCard a (Metric.ball x R) : ℝ) -
        multisetDensity ha.isRoughlyShiftInvariantMultiset * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) :=
  corollary_multiset_ball_asymptotic ha.isRoughlyShiftInvariantMultiset

/-- A locally finite subset `A ⊆ ℝ^d` is almost periodic if for every `ε > 0`, the set of
`ε`-almost periods `{x | ∃ σ : A ≃ A, ∀ a : A, ‖a + x - σ a‖ < ε}` is relatively dense in `ℝ^d`. -/
def IsAlmostPeriodicSet {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ProbabilityTheory.IsLocallyFiniteSet A ∧
    ∀ ε > 0, Fourier.IsRelativelyDense
      {x : EuclideanSpace ℝ (Fin d) | ∃ σ : A ≃ A,
        ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < ε}

/-- Definitional equality for `IsAlmostPeriodicSet`. -/
theorem isAlmostPeriodicSet_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsAlmostPeriodicSet A =
      (ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∀ ε > 0, Fourier.IsRelativelyDense
          {x : EuclideanSpace ℝ (Fin d) | ∃ σ : A ≃ A, ∀ a : A,
            ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < ε}) :=
  rfl

/-- Logical characterization of `IsAlmostPeriodicSet`. -/
@[grind =]
theorem isAlmostPeriodicSet_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsAlmostPeriodicSet A ↔
      ProbabilityTheory.IsLocallyFiniteSet A ∧
        ∀ ε > 0, Fourier.IsRelativelyDense
          {x : EuclideanSpace ℝ (Fin d) | ∃ σ : A ≃ A,
            ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < ε} :=
  Iff.rfl

/-- Every almost periodic discrete set in `ℝ^d` is roughly shift-invariant. -/
theorem IsAlmostPeriodicSet.isRoughlyShiftInvariant {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsAlmostPeriodicSet A) :
    IsRoughlyShiftInvariant A := by
  have hE : Fourier.IsRelativelyDense
      {x : EuclideanSpace ℝ (Fin d) | ∃ σ : A ≃ A,
        ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < 1} :=
    hA.2 1 zero_lt_one
  exact (isRoughlyShiftInvariant_iff_relativelyDense hE).mpr
    ⟨hA.1, 1, fun _ hx ↦ hx⟩

/-- Every nonempty almost periodic discrete set in `ℝ^d` (`d ≥ 1`) is uniformly spread. -/
theorem IsAlmostPeriodicSet.isUniformlySpread {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsAlmostPeriodicSet A) (hA_ne : A.Nonempty) :
    IsUniformlySpread A (density hA.isRoughlyShiftInvariant hA_ne) :=
  hA.isRoughlyShiftInvariant.isUniformlySpread hA_ne

/-- Every nonempty almost periodic discrete set in `ℝ^d` (`d ≥ 1`) satisfies the uniform
`O(R ^ (d - 1))` Euclidean ball counting asymptotic. -/
theorem IsAlmostPeriodicSet.ball_asymptotic {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsAlmostPeriodicSet A) (hA_ne : A.Nonempty) :
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((A ∩ Metric.ball x R).ncard : ℝ) -
        density hA.isRoughlyShiftInvariant hA_ne * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) :=
  corollary_ball_asymptotic hA.isRoughlyShiftInvariant hA_ne

end Papers.arxiv_2510_11061

end
