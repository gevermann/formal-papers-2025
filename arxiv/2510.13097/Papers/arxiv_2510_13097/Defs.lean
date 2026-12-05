module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.Order.IntermediateValue

/-!
# Cross-Section Geometries, Non-Degeneracy Conditions, Level Sets, and Cutoff Multipliers

This module formalizes the foundational geometric and analytic objects of `arXiv:2510.13097v1`
under standard Lean axioms:

1. One-dimensional unbounded cross-sections `IsUnboundedCrossSection1D` (`ℝ`, `(-∞, L₁)`,
   `(L₂, ∞)`), one-dimensional admissible product factors `IsCrossSectionFactor1D` (adding bounded
   intervals `(L₃, L₄)` with `L₃ < L₄`), product cross-sections `boxOpens`, and separable shear
   profiles `separableProfile`.
2. The `m`-th order non-simultaneous derivative vanishing condition `HasNonvanishingDerivUpTo` and
   the infinity non-degeneracy condition `IsNondegenerateAtInfinity` (formulated via `Filter.liminf`
   in `EReal` so unbounded derivatives such as `v(y) = y³` are handled faithfully without
   totalized-supremum artifacts).
3. The enhanced-dissipation / Taylor-dispersion rate `dissipationRate` (`λ_{ν,k}`).
4. The exact level set `levelSet`, sublevel set `sublevelSet` (`E^m_{λ,δ}`), `δ`-thickened level
   set `thickenedLevelSet` (`ℰ^m_{λ,δ}`), and the Coti Zelati–Gallay Lipschitz cutoff function
   `cgCutoff` (`χ`) together with its pointwise and `1 / δ`-Lipschitz properties.

## Main declarations

* `Papers.arxiv_2510_13097.IsUnboundedCrossSection1D`
* `Papers.arxiv_2510_13097.IsCrossSectionFactor1D`
* `Papers.arxiv_2510_13097.boxOpens`
* `Papers.arxiv_2510_13097.separableProfile`
* `Papers.arxiv_2510_13097.HasNonvanishingDerivUpTo`
* `Papers.arxiv_2510_13097.IsNondegenerateAtInfinity`
* `Papers.arxiv_2510_13097.dissipationRate`
* `Papers.arxiv_2510_13097.levelSet`, `sublevelSet`, `thickenedLevelSet`
* `Papers.arxiv_2510_13097.oddClamp`, `realSign`, `cgCutoff`

## Source correspondence

* `arXiv:2510.13097v1`, Section 1:
  - Cross-sections `Ω` (`lines 293–294`, `309`, `337–346`): `IsUnboundedCrossSection1D`,
    `IsCrossSectionFactor1D`, `boxOpens`, `separableProfile`.
  - `\eqref{eq:vder}` (`lines 301–303`, `349–354`): `HasNonvanishingDerivUpTo`.
  - `\eqref{non-degenerate at infinity}` (`lines 305–307`, `355–360`):
    `IsNondegenerateAtInfinity`, `isNondegenerateAtInfinity_iff_eventually_ge`.
  - `\eqref{lamnuk}` (`lines 319–325`, `369–374`): `dissipationRate`.
  - `\eqref{level set-1}`, `\eqref{eq:Edef}`, `\eqref{eq:Ndelta}` (`lines 468–483`):
    `levelSet`, `sublevelSet`, `thickenedLevelSet`.
  - Cutoff function `χ` and properties `(i)`–`(iii)` (`lines 502–516`):
    `oddClamp`, `realSign`, `cgCutoff`, `abs_cgCutoff_le_one`, `lipschitzOnWith_cgCutoff`,
    `cgCutoff_mul_sub_nonneg`, `cgCutoff_eq_realSign_of_not_mem_thickenedLevelSet`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13097

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 1: Cross-section geometries and separable profiles -/

/-- Predicate characterizing the three unbounded one-dimensional cross-sections considered in the
one-dimensional theory: `ℝ`, `(-∞, L₁)`, and `(L₂, ∞)`. -/
def IsUnboundedCrossSection1D (Ω : Opens ℝ) : Prop :=
  Ω = ⊤ ∨ (∃ L₁ : ℝ, Ω = ⟨Set.Iio L₁, isOpen_Iio⟩) ∨ (∃ L₂ : ℝ, Ω = ⟨Set.Ioi L₂, isOpen_Ioi⟩)

/-- Definitional unfolding of `IsUnboundedCrossSection1D`. -/
theorem isUnboundedCrossSection1D_def (Ω : Opens ℝ) :
    IsUnboundedCrossSection1D Ω =
      (Ω = ⊤ ∨ (∃ L₁ : ℝ, Ω = ⟨Set.Iio L₁, isOpen_Iio⟩) ∨
        (∃ L₂ : ℝ, Ω = ⟨Set.Ioi L₂, isOpen_Ioi⟩)) := by rfl

@[simp]
theorem isUnboundedCrossSection1D_iff (Ω : Opens ℝ) :
    IsUnboundedCrossSection1D Ω ↔
      Ω = ⊤ ∨ (∃ L₁ : ℝ, Ω = ⟨Set.Iio L₁, isOpen_Iio⟩) ∨
        (∃ L₂ : ℝ, Ω = ⟨Set.Ioi L₂, isOpen_Ioi⟩) := by rfl

/-- The whole real line `ℝ` is an unbounded one-dimensional cross-section. -/
theorem IsUnboundedCrossSection1D.top : IsUnboundedCrossSection1D ⊤ := Or.inl rfl

/-- Any open lower half-line `(-∞, L₁)` is an unbounded one-dimensional cross-section. -/
theorem IsUnboundedCrossSection1D.iio (L₁ : ℝ) :
    IsUnboundedCrossSection1D ⟨Set.Iio L₁, isOpen_Iio⟩ := Or.inr (Or.inl ⟨L₁, rfl⟩)

/-- Any open upper half-line `(L₂, ∞)` is an unbounded one-dimensional cross-section. -/
theorem IsUnboundedCrossSection1D.ioi (L₂ : ℝ) :
    IsUnboundedCrossSection1D ⟨Set.Ioi L₂, isOpen_Ioi⟩ := Or.inr (Or.inr ⟨L₂, rfl⟩)

/-- Every unbounded one-dimensional cross-section is nonempty. -/
theorem IsUnboundedCrossSection1D.nonempty {Ω : Opens ℝ} (hΩ : IsUnboundedCrossSection1D Ω) :
    (Ω : Set ℝ).Nonempty := by
  rcases hΩ with rfl | ⟨L₁, rfl⟩ | ⟨L₂, rfl⟩
  · exact ⟨0, trivial⟩
  · exact ⟨L₁ - 1, sub_one_lt L₁⟩
  · exact ⟨L₂ + 1, lt_add_one L₂⟩

/-- Every unbounded one-dimensional cross-section is convex. -/
theorem IsUnboundedCrossSection1D.convex {Ω : Opens ℝ} (hΩ : IsUnboundedCrossSection1D Ω) :
    Convex ℝ (Ω : Set ℝ) := by
  rcases hΩ with rfl | ⟨L₁, rfl⟩ | ⟨L₂, rfl⟩
  · exact convex_univ
  · exact convex_Iio L₁
  · exact convex_Ioi L₂

/-- The closure of an unbounded one-dimensional cross-section has unique differentials on `ℝ`. -/
theorem IsUnboundedCrossSection1D.uniqueDiffOn_closure {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) : UniqueDiffOn ℝ (closure (Ω : Set ℝ)) := by
  rcases hΩ with rfl | ⟨L₁, rfl⟩ | ⟨L₂, rfl⟩
  · simp [Opens.coe_top, uniqueDiffOn_univ]
  · change UniqueDiffOn ℝ (closure (Set.Iio L₁))
    rw [closure_Iio]
    exact uniqueDiffOn_Iic L₁
  · change UniqueDiffOn ℝ (closure (Set.Ioi L₂))
    rw [closure_Ioi]
    exact uniqueDiffOn_Ici L₂

/-- The infinity filter `cocompact ℝ ⊓ 𝓟 (closure Ω)` is nontrivial for every unbounded
one-dimensional cross-section. -/
theorem IsUnboundedCrossSection1D.cocompact_inf_principal_closure_neBot {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) :
    (Filter.cocompact ℝ ⊓ Filter.principal (closure (Ω : Set ℝ))).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max (|R| + 1) 1
  have hM_gt : R < M := lt_of_le_of_lt (le_abs_self R) (lt_of_lt_of_le (lt_add_one |R|)
    (le_max_left _ _))
  rcases hΩ with rfl | ⟨L₁, rfl⟩ | ⟨L₂, rfl⟩
  · refine ⟨M, hKs fun hM_in ↦ ?_, by simp⟩
    have h1 := mem_closedBall_zero_iff.mp (hR hM_in)
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))] at h1
    linarith
  · set y : ℝ := min (L₁ - 1) (-M)
    refine ⟨y, hKs fun hy_in ↦ ?_, ?_⟩
    · have h1 := mem_closedBall_zero_iff.mp (hR hy_in)
      rw [Real.norm_eq_abs] at h1
      have hy_le : y ≤ -M := min_le_right _ _
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have habs : M ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    · change y ∈ closure (Set.Iio L₁)
      rw [closure_Iio]
      exact (min_le_left _ _).trans (by linarith)
  · set y : ℝ := max (L₂ + 1) M
    refine ⟨y, hKs fun hy_in ↦ ?_, ?_⟩
    · have h1 := mem_closedBall_zero_iff.mp (hR hy_in)
      rw [Real.norm_eq_abs] at h1
      have hy_ge : M ≤ y := le_max_right _ _
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [abs_of_pos (hM_pos.trans_le hy_ge)] at h1
      linarith
    · change y ∈ closure (Set.Ioi L₂)
      rw [closure_Ioi]
      exact (by linarith : L₂ ≤ L₂ + 1).trans (le_max_left _ _)

/-- Predicate characterizing the four admissible one-dimensional factor domains in the
higher-dimensional product cross-section: `ℝ`, `(-∞, L₁)`, `(L₂, ∞)`, and `(L₃, L₄)` with
`L₃ < L₄`. -/
def IsCrossSectionFactor1D (Ω : Opens ℝ) : Prop :=
  IsUnboundedCrossSection1D Ω ∨ ∃ L₃ L₄ : ℝ, L₃ < L₄ ∧ Ω = ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩

/-- Definitional unfolding of `IsCrossSectionFactor1D`. -/
theorem isCrossSectionFactor1D_def (Ω : Opens ℝ) :
    IsCrossSectionFactor1D Ω =
      (IsUnboundedCrossSection1D Ω ∨
        ∃ L₃ L₄ : ℝ, L₃ < L₄ ∧ Ω = ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩) := by rfl

@[simp]
theorem isCrossSectionFactor1D_iff (Ω : Opens ℝ) :
    IsCrossSectionFactor1D Ω ↔
      IsUnboundedCrossSection1D Ω ∨
        ∃ L₃ L₄ : ℝ, L₃ < L₄ ∧ Ω = ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩ := by rfl

/-- Every unbounded one-dimensional cross-section is an admissible product factor. -/
theorem IsUnboundedCrossSection1D.toFactor {Ω : Opens ℝ} (hΩ : IsUnboundedCrossSection1D Ω) :
    IsCrossSectionFactor1D Ω := Or.inl hΩ

/-- Any bounded open interval `(L₃, L₄)` with `L₃ < L₄` is an admissible product factor. -/
theorem IsCrossSectionFactor1D.ioo {L₃ L₄ : ℝ} (hL : L₃ < L₄) :
    IsCrossSectionFactor1D ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩ := Or.inr ⟨L₃, L₄, hL, rfl⟩

/-- Every admissible one-dimensional factor cross-section is nonempty. -/
theorem IsCrossSectionFactor1D.nonempty {Ω : Opens ℝ} (hΩ : IsCrossSectionFactor1D Ω) :
    (Ω : Set ℝ).Nonempty := by
  rcases hΩ with h | ⟨L₃, L₄, hL, rfl⟩
  · exact h.nonempty
  · exact Set.nonempty_Ioo.mpr hL

/-- Every admissible one-dimensional factor cross-section is convex. -/
theorem IsCrossSectionFactor1D.convex {Ω : Opens ℝ} (hΩ : IsCrossSectionFactor1D Ω) :
    Convex ℝ (Ω : Set ℝ) := by
  rcases hΩ with h | ⟨L₃, L₄, _, rfl⟩
  · exact h.convex
  · exact convex_Ioo L₃ L₄

/-- The closure of an admissible one-dimensional factor cross-section has unique differentials. -/
theorem IsCrossSectionFactor1D.uniqueDiffOn_closure {Ω : Opens ℝ}
    (hΩ : IsCrossSectionFactor1D Ω) : UniqueDiffOn ℝ (closure (Ω : Set ℝ)) := by
  rcases hΩ with h | ⟨L₃, L₄, hL, rfl⟩
  · exact h.uniqueDiffOn_closure
  · change UniqueDiffOn ℝ (closure (Set.Ioo L₃ L₄))
    rw [closure_Ioo hL.ne]
    exact uniqueDiffOn_Icc hL

/-- Product open cross-section `Ω = ∏_{j=1}^d Ω_j` inside `EuclideanSpace ℝ (Fin d)`. -/
def boxOpens {d : ℕ} (Ω : Fin d → Opens ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{ y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, y j ∈ Ω j }, by
    have heq : { y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, y j ∈ Ω j } =
        ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' (Ω j : Set ℝ) := by
      ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      (Ω j).isOpen.preimage ((EuclideanSpace.proj j).continuous)⟩

/-- Definitional unfolding of `boxOpens`. -/
theorem boxOpens_def {d : ℕ} (Ω : Fin d → Opens ℝ) :
    (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))) =
      { y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, y j ∈ Ω j } := by rfl

@[simp]
theorem mem_boxOpens_iff {d : ℕ} {Ω : Fin d → Opens ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ boxOpens Ω ↔ ∀ j : Fin d, y j ∈ Ω j := by rfl

/-- Separable shear velocity profile `v(y) = ∑_{j=1}^d v_j(y_j)` on `EuclideanSpace ℝ (Fin d)`. -/
def separableProfile {d : ℕ} (v : Fin d → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, v j (y j)

/-- Unapplied definitional unfolding of `separableProfile`. -/
theorem separableProfile_def {d : ℕ} (v : Fin d → ℝ → ℝ) :
    separableProfile v = fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, v j (y j) := by rfl

@[simp]
theorem separableProfile_apply {d : ℕ} (v : Fin d → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    separableProfile v y = ∑ j : Fin d, v j (y j) := by rfl

/-! ### Section 2: `m`-th order non-degeneracy and non-degeneracy at infinity -/

/-- The `m`-th order non-degeneracy condition on a subset `s ⊆ ℝ`: `m ≥ 1`, `v ∈ C^m(s)`, and the
derivatives of `v` within `s` of orders `1, …, m` never vanish simultaneously on `s`. -/
def HasNonvanishingDerivUpTo (m : ℕ) (v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  1 ≤ m ∧ ContDiffOn ℝ m v s ∧
    ∀ y ∈ s, 0 < ∑ j ∈ Finset.Icc 1 m, |iteratedDerivWithin j v s y|

/-- Definitional unfolding of `HasNonvanishingDerivUpTo`. -/
theorem hasNonvanishingDerivUpTo_def (m : ℕ) (v : ℝ → ℝ) (s : Set ℝ) :
    HasNonvanishingDerivUpTo m v s =
      (1 ≤ m ∧ ContDiffOn ℝ m v s ∧
        ∀ y ∈ s, 0 < ∑ j ∈ Finset.Icc 1 m, |iteratedDerivWithin j v s y|) := by rfl

@[simp]
theorem hasNonvanishingDerivUpTo_iff (m : ℕ) (v : ℝ → ℝ) (s : Set ℝ) :
    HasNonvanishingDerivUpTo m v s ↔
      1 ≤ m ∧ ContDiffOn ℝ m v s ∧
        ∀ y ∈ s, 0 < ∑ j ∈ Finset.Icc 1 m, |iteratedDerivWithin j v s y| := by rfl

private lemma iteratedDerivWithin_subset_eq {j : ℕ} {v : ℝ → ℝ} {s t : Set ℝ}
    (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hv : ContDiffOn ℝ j v s) :
    Set.EqOn (iteratedDerivWithin j v t) (iteratedDerivWithin j v s) t := by
  induction j with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    have hle : (k : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    have hlt : (k : WithTop ℕ∞) < (k + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self k
    have heq_on : Set.EqOn (iteratedDerivWithin k v t) (iteratedDerivWithin k v s) t :=
      ih (hv.of_le hle)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr heq_on (heq_on hy)]
    exact derivWithin_subset hts (ht y hy)
      ((hv.differentiableOn_iteratedDerivWithin hlt hs) y (hts hy))

/-- Restriction of `HasNonvanishingDerivUpTo` to a subset `t ⊆ s` when both `t` and `s` have
unique differentials. -/
theorem HasNonvanishingDerivUpTo.mono {m : ℕ} {v : ℝ → ℝ} {s t : Set ℝ}
    (hv : HasNonvanishingDerivUpTo m v s) (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t)
    (hs : UniqueDiffOn ℝ s) :
    HasNonvanishingDerivUpTo m v t := by
  rw [hasNonvanishingDerivUpTo_iff] at hv ⊢
  refine ⟨hv.1, hv.2.1.mono hts, fun y hy ↦ ?_⟩
  have hpos := hv.2.2 y (hts hy)
  have heq : ∀ j ∈ Finset.Icc 1 m,
      iteratedDerivWithin j v t y = iteratedDerivWithin j v s y := fun j hj ↦ by
    have hjm : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    exact iteratedDerivWithin_subset_eq hts ht hs (hv.2.1.of_le hjm) hy
  simpa [Finset.sum_congr rfl fun j hj ↦ congrArg abs (heq j hj)] using hpos

/-- Non-degeneracy of the shear profile at infinity on `Ω`: there exists `c₀ > 0` such that
`liminf_{|y| → ∞, y ∈ closure Ω} |v'(y)| ≥ c₀` in `EReal`. -/
def IsNondegenerateAtInfinity (v : ℝ → ℝ) (Ω : Opens ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    (c₀ : EReal) ≤ Filter.liminf
      (fun y : ℝ ↦ ((|derivWithin v (closure (Ω : Set ℝ)) y| : ℝ) : EReal))
      (Filter.cocompact ℝ ⊓ Filter.principal (closure (Ω : Set ℝ)))

/-- Definitional unfolding of `IsNondegenerateAtInfinity`. -/
theorem isNondegenerateAtInfinity_def (v : ℝ → ℝ) (Ω : Opens ℝ) :
    IsNondegenerateAtInfinity v Ω =
      (∃ c₀ : ℝ, 0 < c₀ ∧
        (c₀ : EReal) ≤ Filter.liminf
          (fun y : ℝ ↦ ((|derivWithin v (closure (Ω : Set ℝ)) y| : ℝ) : EReal))
          (Filter.cocompact ℝ ⊓ Filter.principal (closure (Ω : Set ℝ)))) := by rfl

@[simp]
theorem isNondegenerateAtInfinity_iff (v : ℝ → ℝ) (Ω : Opens ℝ) :
    IsNondegenerateAtInfinity v Ω ↔
      ∃ c₀ : ℝ, 0 < c₀ ∧
        (c₀ : EReal) ≤ Filter.liminf
          (fun y : ℝ ↦ ((|derivWithin v (closure (Ω : Set ℝ)) y| : ℝ) : EReal))
          (Filter.cocompact ℝ ⊓ Filter.principal (closure (Ω : Set ℝ))) := by rfl

/-- Concrete exterior characterization of `IsNondegenerateAtInfinity` on unbounded one-dimensional
cross-sections: equivalent to a uniform strictly positive lower bound on `|v'(y)|` for all
`y ∈ closure Ω` with `|y| ≥ R`. -/
theorem isNondegenerateAtInfinity_iff_eventually_ge {v : ℝ → ℝ} {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) :
    IsNondegenerateAtInfinity v Ω ↔
      ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧
        ∀ y ∈ closure (Ω : Set ℝ), R ≤ |y| →
          c ≤ |derivWithin v (closure (Ω : Set ℝ)) y| := by
  rw [isNondegenerateAtInfinity_iff]
  set l := Filter.cocompact ℝ ⊓ Filter.principal (closure (Ω : Set ℝ))
  have hl : l.NeBot := hΩ.cocompact_inf_principal_closure_neBot
  refine ⟨fun ⟨c₀, hc₀, hlim⟩ ↦ ?_, fun ⟨c, hc, R, _, hR⟩ ↦ ?_⟩
  · have hlt : (((c₀ / 2 : ℝ) : EReal)) < Filter.liminf
        (fun y : ℝ ↦ ((|derivWithin v (closure (Ω : Set ℝ)) y| : ℝ) : EReal)) l :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (half_lt_self hc₀)) hlim
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    rw [Filter.Eventually, Filter.mem_inf_principal] at hev
    obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp hev
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max (|R₀| + 1) 1
    refine ⟨c₀ / 2, half_pos hc₀, R, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun y hy hRy ↦ ?_⟩
    have hyK : y ∈ Kᶜ := fun hy_mem ↦ by
      have h1 := mem_closedBall_zero_iff.mp (hR₀ hy_mem)
      rw [Real.norm_eq_abs] at h1
      have h2 : R₀ < R := lt_of_le_of_lt (le_abs_self R₀)
        (lt_of_lt_of_le (lt_add_one |R₀|) (le_max_left _ _))
      linarith
    exact (EReal.coe_lt_coe_iff.mp (hsub hyK hy)).le
  · have hev : ∀ᶠ y in l,
        (c : EReal) ≤ ((|derivWithin v (closure (Ω : Set ℝ)) y| : ℝ) : EReal) := by
      refine Filter.eventually_inf_principal.mpr
        (Filter.mem_cocompact.mpr ⟨Set.Icc (-R) R, isCompact_Icc, fun y hyK hycl ↦ ?_⟩)
      have hRy : R ≤ |y| := by
        by_contra hlt
        push Not at hlt
        exact hyK (abs_lt.mp hlt |>.imp le_of_lt le_of_lt)
      exact EReal.coe_le_coe_iff.mpr (hR y hycl hRy)
    exact ⟨c, hc, le_liminf_of_le (h := hev)⟩

/-! ### Section 3: Enhanced-dissipation and Taylor-dispersion rate `λ_{ν,k}` -/

/-- The frequency-dependent decay rate `λ_{ν,k}`: equal to `ν^{m/(m+2)} |k|^{2/(m+2)}` in the
enhanced-dissipation regime `ν ≤ |k|` and `k² / ν` in the Taylor-dispersion regime `|k| < ν`. -/
def dissipationRate (m : ℕ) (ν k : ℝ) : ℝ :=
  if ν ≤ |k| then
    ν ^ ((m : ℝ) / ((m : ℝ) + 2)) * |k| ^ ((2 : ℝ) / ((m : ℝ) + 2))
  else
    k ^ 2 / ν

/-- Unapplied definitional unfolding of `dissipationRate`. -/
theorem dissipationRate_def (m : ℕ) :
    dissipationRate m = fun ν k : ℝ ↦
      if ν ≤ |k| then
        ν ^ ((m : ℝ) / ((m : ℝ) + 2)) * |k| ^ ((2 : ℝ) / ((m : ℝ) + 2))
      else
        k ^ 2 / ν := by rfl

/-- Evaluation of `dissipationRate` in the high-frequency regime `ν ≤ |k|`. -/
@[simp]
theorem dissipationRate_of_le (m : ℕ) {ν k : ℝ} (h : ν ≤ |k|) :
    dissipationRate m ν k =
      ν ^ ((m : ℝ) / ((m : ℝ) + 2)) * |k| ^ ((2 : ℝ) / ((m : ℝ) + 2)) := by
  rw [dissipationRate_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Evaluation of `dissipationRate` in the low-frequency regime `|k| ≤ ν` (`ν > 0`). -/
theorem dissipationRate_of_ge (m : ℕ) {ν k : ℝ} (hν : 0 < ν) (h : |k| ≤ ν) :
    dissipationRate m ν k = k ^ 2 / ν := by
  rw [dissipationRate_def]
  dsimp only
  split_ifs with hle
  · have heq : |k| = ν := le_antisymm h hle
    have hden : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [heq, ← Real.rpow_add hν, show (m : ℝ) / ((m : ℝ) + 2) + 2 / ((m : ℝ) + 2) = 1 by
      field_simp [hden], Real.rpow_one, ← sq_abs, heq, sq, mul_div_cancel_right₀ ν hν.ne']
  · rfl

/-- Strict positivity of `dissipationRate m ν k` for `ν > 0` and `k ≠ 0`. -/
theorem dissipationRate_pos (m : ℕ) {ν k : ℝ} (hν : 0 < ν) (hk : k ≠ 0) :
    0 < dissipationRate m ν k := by
  rw [dissipationRate_def]
  dsimp only
  split_ifs
  · exact mul_pos (Real.rpow_pos_of_pos hν _) (Real.rpow_pos_of_pos (abs_pos.mpr hk) _)
  · exact div_pos (sq_pos_of_ne_zero hk) hν

@[simp]
theorem dissipationRate_neg_right (m : ℕ) (ν k : ℝ) :
    dissipationRate m ν (-k) = dissipationRate m ν k := by
  simp [dissipationRate_def]

/-! ### Section 4: Level sets and Coti Zelati–Gallay Lipschitz cutoff multiplier -/

/-- Exact level set `E_λ = { y ∈ s | v(y) = λ }`. -/
def levelSet {E : Type*} (s : Set E) (v : E → ℝ) (lam : ℝ) : Set E :=
  { y ∈ s | v y = lam }

theorem levelSet_def {E : Type*} (s : Set E) (v : E → ℝ) (lam : ℝ) :
    levelSet s v lam = { y ∈ s | v y = lam } := by rfl

@[simp]
theorem mem_levelSet_iff {E : Type*} {s : Set E} {v : E → ℝ} {lam : ℝ} {y : E} :
    y ∈ levelSet s v lam ↔ y ∈ s ∧ v y = lam := by rfl

/-- Sublevel set `E^m_{λ,δ} = { y ∈ s | |v(y) - λ| < δ^m }`. -/
def sublevelSet {E : Type*} (s : Set E) (v : E → ℝ) (m : ℕ) (lam δ : ℝ) : Set E :=
  { y ∈ s | |v y - lam| < δ ^ m }

theorem sublevelSet_def {E : Type*} (s : Set E) (v : E → ℝ) (m : ℕ) (lam δ : ℝ) :
    sublevelSet s v m lam δ = { y ∈ s | |v y - lam| < δ ^ m } := by rfl

@[simp]
theorem mem_sublevelSet_iff {E : Type*} {s : Set E} {v : E → ℝ} {m : ℕ} {lam δ : ℝ} {y : E} :
    y ∈ sublevelSet s v m lam δ ↔ y ∈ s ∧ |v y - lam| < δ ^ m := by rfl

theorem levelSet_subset_sublevelSet {E : Type*} {s : Set E} {v : E → ℝ} {m : ℕ} {lam δ : ℝ}
    (hδ : 0 < δ) : levelSet s v lam ⊆ sublevelSet s v m lam δ := fun _ hmem ↦ by
  rw [mem_levelSet_iff] at hmem
  rw [mem_sublevelSet_iff]
  exact ⟨hmem.1, by simp [hmem.2, pow_pos hδ m]⟩

/-- The `δ`-thickened level set `ℰ^m_{λ,δ} = { y ∈ s | dist(y, E^m_{λ,δ}) < δ }`, formulated via
`Metric.infEDist` so that `ℰ^m_{λ,δ} = ∅` whenever `E^m_{λ,δ} = ∅`. -/
def thickenedLevelSet {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ)
    (lam δ : ℝ) : Set E :=
  { y ∈ s | Metric.infEDist y (sublevelSet s v m lam δ) < ENNReal.ofReal δ }

theorem thickenedLevelSet_def {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ)
    (lam δ : ℝ) :
    thickenedLevelSet s v m lam δ =
      { y ∈ s | Metric.infEDist y (sublevelSet s v m lam δ) < ENNReal.ofReal δ } := by rfl

@[simp]
theorem mem_thickenedLevelSet_iff {E : Type*} [PseudoEMetricSpace E] {s : Set E} {v : E → ℝ}
    {m : ℕ} {lam δ : ℝ} {y : E} :
    y ∈ thickenedLevelSet s v m lam δ ↔
      y ∈ s ∧ Metric.infEDist y (sublevelSet s v m lam δ) < ENNReal.ofReal δ := by rfl

/-- Characterization of `thickenedLevelSet` as the intersection
`s ∩ Metric.thickening δ (sublevelSet s v m lam δ)`. -/
theorem thickenedLevelSet_eq_inter_thickening {E : Type*} [PseudoEMetricSpace E] (s : Set E)
    (v : E → ℝ) (m : ℕ) (lam δ : ℝ) :
    thickenedLevelSet s v m lam δ = s ∩ Metric.thickening δ (sublevelSet s v m lam δ) := by
  ext y
  rw [mem_thickenedLevelSet_iff]
  rfl

@[simp]
theorem thickenedLevelSet_eq_empty_of_sublevelSet_eq_empty {E : Type*} [PseudoEMetricSpace E]
    {s : Set E} {v : E → ℝ} {m : ℕ} {lam δ : ℝ} (hempty : sublevelSet s v m lam δ = ∅) :
    thickenedLevelSet s v m lam δ = ∅ := by
  rw [thickenedLevelSet_eq_inter_thickening, hempty, Metric.thickening_empty, Set.inter_empty]

theorem sublevelSet_subset_thickenedLevelSet {E : Type*} [PseudoEMetricSpace E] {s : Set E}
    {v : E → ℝ} {m : ℕ} {lam δ : ℝ} (hδ : 0 < δ) :
    sublevelSet s v m lam δ ⊆ thickenedLevelSet s v m lam δ := by
  rw [thickenedLevelSet_eq_inter_thickening]
  exact fun y hy ↦ ⟨hy.1, Metric.self_subset_thickening hδ _ hy⟩

/-- The unique odd clamping function `ϕ : ℝ → [-1, 1]` satisfying `ϕ(t) = min(t, 1)` for `t ≥ 0`. -/
def oddClamp (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem oddClamp_def : oddClamp = fun t : ℝ ↦ max (-1) (min 1 t) := by rfl

@[simp]
theorem oddClamp_apply (t : ℝ) : oddClamp t = max (-1) (min 1 t) := by rfl

theorem oddClamp_neg (t : ℝ) : oddClamp (-t) = -oddClamp t := by
  rw [oddClamp_apply, oddClamp_apply]
  rcases le_total t (-1) with h1 | h1
  · have hmin1 : min 1 (-t) = 1 := min_eq_left (by linarith)
    have hmin2 : min 1 t = t := min_eq_right (by linarith)
    rw [hmin1, hmin2, max_eq_right (by norm_num), max_eq_left h1]
    norm_num
  · rcases le_total t 1 with h2 | h2
    · have hmin1 : min 1 (-t) = -t := min_eq_right (by linarith)
      have hmin2 : min 1 t = t := min_eq_right h2
      rw [hmin1, hmin2, max_eq_right (by linarith), max_eq_right h1]
    · have hmin1 : min 1 (-t) = -t := min_eq_right (by linarith)
      have hmin2 : min 1 t = 1 := min_eq_left h2
      rw [hmin1, hmin2, max_eq_left (by linarith), max_eq_right (by norm_num)]

theorem oddClamp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : oddClamp t = min t 1 := by
  rw [oddClamp_apply, min_comm, max_eq_right (le_min (by linarith) (by norm_num))]

theorem abs_oddClamp_le_one (t : ℝ) : |oddClamp t| ≤ 1 := by
  rw [oddClamp_apply]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Real-valued sign function taking values in `{-1, 0, 1}`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_def :
    realSign = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by simp [realSign_def, hx]

theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, not_lt.mpr hx.le, hx]

theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rw [realSign_def]; dsimp only; split_ifs <;> norm_num

@[simp]
theorem realSign_mul_self_abs (x : ℝ) : realSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx, one_mul]

/-- The Coti Zelati–Gallay cutoff multiplier `χ(y) = ϕ(δ⁻¹ sign(v(y) - λ) dist(y, E^m_{λ,δ}))`,
handling empty `E^m_{λ,δ}` (`infEDist = ⊤`) seamlessly via `min (ofReal δ) (infEDist y E)`. -/
def cgCutoff {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ) (lam δ : ℝ)
    (y : E) : ℝ :=
  realSign (v y - lam) *
    ((min (ENNReal.ofReal δ) (Metric.infEDist y (sublevelSet s v m lam δ))).toReal / δ)

theorem cgCutoff_def {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ)
    (lam δ : ℝ) :
    cgCutoff s v m lam δ = fun y : E ↦
      realSign (v y - lam) *
        ((min (ENNReal.ofReal δ) (Metric.infEDist y (sublevelSet s v m lam δ))).toReal / δ) := by
  rfl

@[simp]
theorem cgCutoff_apply {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ)
    (lam δ : ℝ) (y : E) :
    cgCutoff s v m lam δ y =
      realSign (v y - lam) *
        ((min (ENNReal.ofReal δ) (Metric.infEDist y (sublevelSet s v m lam δ))).toReal / δ) := by
  rfl

/-- When `E^m_{λ,δ}` is nonempty and `δ > 0`, `cgCutoff` coincides with
`oddClamp ((1 / δ) * realSign (v y - λ) * Metric.infDist y E^m_{λ,δ})`. -/
theorem cgCutoff_eq_oddClamp_infDist {E : Type*} [PseudoMetricSpace E] {s : Set E} {v : E → ℝ}
    {m : ℕ} {lam δ : ℝ} (hδ : 0 < δ) (hne : (sublevelSet s v m lam δ).Nonempty) (y : E) :
    cgCutoff s v m lam δ y =
      oddClamp ((1 / δ) * realSign (v y - lam) *
        Metric.infDist y (sublevelSet s v m lam δ)) := by
  set S := sublevelSet s v m lam δ
  have hfin : Metric.infEDist y S ≠ ⊤ := Metric.infEDist_ne_top hne
  have hmin : (min (ENNReal.ofReal δ) (Metric.infEDist y S)).toReal / δ =
      min (Metric.infDist y S / δ) 1 := by
    rcases le_total (ENNReal.ofReal δ) (Metric.infEDist y S) with hle | hle
    · rw [min_eq_left hle, ENNReal.toReal_ofReal hδ.le, div_self hδ.ne']
      have hd : δ ≤ Metric.infDist y S :=
        (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
      rw [min_eq_right ((one_le_div hδ).mpr hd)]
    · rw [min_eq_right hle]
      change Metric.infDist y S / δ = _
      have hd : Metric.infDist y S ≤ δ := by
        change (Metric.infEDist y S).toReal ≤ δ
        rw [← ENNReal.toReal_ofReal hδ.le]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rw [min_eq_left ((div_le_one hδ).mpr hd)]
  rw [cgCutoff_apply, hmin]
  have hd_nn : 0 ≤ Metric.infDist y S / δ := div_nonneg Metric.infDist_nonneg hδ.le
  rcases lt_trichotomy (v y - lam) 0 with hlt | heq | hgt
  · rw [realSign_of_neg hlt]
    have harg : (1 / δ) * (-1) * Metric.infDist y S = -(Metric.infDist y S / δ) := by ring
    rw [harg, oddClamp_neg, oddClamp_of_nonneg hd_nn]; ring
  · rw [heq, realSign_zero]; simp
  · rw [realSign_of_pos hgt]
    have harg : (1 / δ) * 1 * Metric.infDist y S = Metric.infDist y S / δ := by ring
    rw [harg, oddClamp_of_nonneg hd_nn, one_mul]

/-- Property `(i)` (supremum bound): `|χ(y)| ≤ 1` for `δ > 0`. -/
theorem abs_cgCutoff_le_one {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ)
    (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : E) :
    |cgCutoff s v m lam δ y| ≤ 1 := by
  rw [cgCutoff_apply, abs_mul]
  set r : ℝ := (min (ENNReal.ofReal δ) (Metric.infEDist y (sublevelSet s v m lam δ))).toReal
  have hr_le : r ≤ δ := by
    calc r ≤ (ENNReal.ofReal δ).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hdiv_le : |r / δ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hδ.le)]
    exact (div_le_one hδ).mpr hr_le
  calc |realSign (v y - lam)| * |r / δ|
      ≤ 1 * 1 := mul_le_mul (abs_realSign_le_one _) hdiv_le (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Property `(ii)`: `χ(y) (v(y) - λ) ≥ 0` everywhere when `δ > 0`. -/
theorem cgCutoff_mul_sub_nonneg {E : Type*} [PseudoEMetricSpace E] (s : Set E) (v : E → ℝ) (m : ℕ)
    (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : E) :
    0 ≤ cgCutoff s v m lam δ y * (v y - lam) := by
  rw [cgCutoff_apply]
  set r : ℝ := (min (ENNReal.ofReal δ) (Metric.infEDist y (sublevelSet s v m lam δ))).toReal
  have hrew : realSign (v y - lam) * (r / δ) * (v y - lam) = |v y - lam| * (r / δ) := by
    calc realSign (v y - lam) * (r / δ) * (v y - lam)
        = (realSign (v y - lam) * (v y - lam)) * (r / δ) := by ring
      _ = |v y - lam| * (r / δ) := by rw [realSign_mul_self_abs]
  rw [hrew]
  exact mul_nonneg (abs_nonneg _) (div_nonneg ENNReal.toReal_nonneg hδ.le)

/-- Property `(iii)`: outside the thickened level set `ℰ^m_{λ,δ}`, `χ(y) = sign(v(y) - λ)` and
`χ(y) (v(y) - λ) = |v(y) - λ| ≥ δ^m`. -/
theorem cgCutoff_eq_realSign_of_not_mem_thickenedLevelSet {E : Type*} [PseudoEMetricSpace E]
    {s : Set E} {v : E → ℝ} {m : ℕ} {lam δ : ℝ} (hδ : 0 < δ) {y : E} (hys : y ∈ s)
    (hnot : y ∉ thickenedLevelSet s v m lam δ) :
    cgCutoff s v m lam δ y = realSign (v y - lam) ∧
      cgCutoff s v m lam δ y * (v y - lam) = |v y - lam| ∧
      δ ^ m ≤ |v y - lam| := by
  have hge : ENNReal.ofReal δ ≤ Metric.infEDist y (sublevelSet s v m lam δ) := by
    by_contra hlt
    exact hnot (mem_thickenedLevelSet_iff.mpr ⟨hys, not_le.mp hlt⟩)
  have hchi : cgCutoff s v m lam δ y = realSign (v y - lam) := by
    rw [cgCutoff_apply, min_eq_left hge, ENNReal.toReal_ofReal hδ.le, div_self hδ.ne', mul_one]
  have hnot_sub : y ∉ sublevelSet s v m lam δ :=
    fun hmem ↦ hnot (sublevelSet_subset_thickenedLevelSet hδ hmem)
  have hlow : δ ^ m ≤ |v y - lam| := by
    by_contra hlt
    exact hnot_sub (mem_sublevelSet_iff.mpr ⟨hys, not_le.mp hlt⟩)
  exact ⟨hchi, by rw [hchi, realSign_mul_self_abs], hlow⟩

/-- Property `(i)` (Lipschitz bound): on any convex set `s` in a real normed space `E` where `v`
is continuous, `cgCutoff s v m lam δ` is `(1 / δ)`-Lipschitz on `s`. -/
theorem lipschitzOnWith_cgCutoff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs_conv : Convex ℝ s) {v : E → ℝ} (hv : ContinuousOn v s) (m : ℕ) (lam : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith (Real.toNNReal (1 / δ)) (cgCutoff s v m lam δ) s := by
  set S := sublevelSet s v m lam δ
  let d : E → ℝ := fun y ↦ (min (ENNReal.ofReal δ) (Metric.infEDist y S)).toReal
  have hd_nonneg : ∀ y : E, 0 ≤ d y := fun _ ↦ ENNReal.toReal_nonneg
  have hd_zero : ∀ z ∈ S, d z = 0 := fun z hz ↦ by
    dsimp only [d]
    rw [Metric.infEDist_zero_of_mem hz, min_eq_right zero_le, ENNReal.toReal_zero]
  have hd_le_dist : ∀ (y z : E), z ∈ S → d y ≤ dist y z := fun y z hz ↦ by
    dsimp only [d]
    have h1 : min (ENNReal.ofReal δ) (Metric.infEDist y S) ≤ edist y z :=
      (min_le_right _ _).trans (Metric.infEDist_le_edist_of_mem hz)
    rw [dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top y z) h1
  have hd_lip : ∀ y₁ y₂ : E, |d y₁ - d y₂| ≤ dist y₁ y₂ := fun y₁ y₂ ↦ by
    have hle : ∀ a b : E, d a - d b ≤ dist a b := fun a b ↦ by
      rcases le_or_gt (ENNReal.ofReal δ) (Metric.infEDist b S) with hge | hlt
      · have hdb : d b = δ := by
          dsimp only [d]; rw [min_eq_left hge, ENNReal.toReal_ofReal hδ.le]
        have hda : d a ≤ δ := by
          dsimp only [d]
          calc (min (ENNReal.ofReal δ) (Metric.infEDist a S)).toReal
              ≤ (ENNReal.ofReal δ).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)
            _ = δ := ENNReal.toReal_ofReal hδ.le
        linarith [dist_nonneg (x := a) (y := b)]
      · have htri : min (ENNReal.ofReal δ) (Metric.infEDist a S) ≤
            edist a b + min (ENNReal.ofReal δ) (Metric.infEDist b S) := by
          rw [min_eq_right hlt.le]
          exact (min_le_right _ _).trans Metric.infEDist_le_edist_add_infEDist
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨edist_ne_top a b, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)⟩) htri
        rw [ENNReal.toReal_add (edist_ne_top a b)
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)), ← dist_edist] at hto
        dsimp only [d]; linarith
    exact abs_sub_le_iff.mpr ⟨hle y₁ y₂, by simpa [dist_comm] using hle y₂ y₁⟩
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have hchi_eq : ∀ y ∈ s, cgCutoff s v m lam δ y = realSign (v y - lam) * (d y / δ) :=
    fun y _ ↦ cgCutoff_apply s v m lam δ y
  rw [hchi_eq y₁ hy₁, hchi_eq y₂ hy₂]
  have hzero_val : ∀ y ∈ s, v y - lam = 0 → realSign (v y - lam) * (d y / δ) = 0 :=
    fun y _ h0 ↦ by rw [h0, realSign_zero, zero_mul]
  have hzero_d : ∀ y ∈ s, v y - lam = 0 → d y = 0 := fun y hy h0 ↦
    hd_zero y (mem_sublevelSet_iff.mpr ⟨hy, by rw [h0, abs_zero]; exact pow_pos hδ m⟩)
  rcases lt_trichotomy (v y₁ - lam) 0 with h1_neg | h1_zero | h1_pos
  · rcases lt_trichotomy (v y₂ - lam) 0 with h2_neg | h2_zero | h2_pos
    · rw [realSign_of_neg h1_neg, realSign_of_neg h2_neg]
      have halg : (-1) * (d y₁ / δ) - (-1) * (d y₂ / δ) = -(d y₁ - d y₂) / δ := by ring
      rw [halg, abs_div, abs_neg, abs_of_pos hδ]
      calc |d y₁ - d y₂| / δ ≤ dist y₁ y₂ / δ := div_le_div_of_nonneg_right (hd_lip y₁ y₂) hδ.le
        _ = 1 / δ * dist y₁ y₂ := by ring
    · rw [hzero_val y₂ hy₂ h2_zero, sub_zero, abs_mul,
        abs_of_nonneg (div_nonneg (hd_nonneg y₁) hδ.le)]
      have hd2 := hzero_d y₂ hy₂ h2_zero
      have h1 : d y₁ ≤ dist y₁ y₂ := by simpa [hd2] using (le_abs_self _).trans (hd_lip y₁ y₂)
      calc |realSign (v y₁ - lam)| * (d y₁ / δ)
          ≤ 1 * (dist y₁ y₂ / δ) := mul_le_mul (abs_realSign_le_one _)
            (div_le_div_of_nonneg_right h1 hδ.le) (div_nonneg (hd_nonneg y₁) hδ.le) zero_le_one
        _ = 1 / δ * dist y₁ y₂ := by ring
    · let γ : ℝ → E := fun t ↦ (1 - t) • y₁ + t • y₂
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
        hs_conv hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hγ_cont : ContinuousOn (fun t : ℝ ↦ v (γ t) - lam) (Set.Icc 0 1) :=
        (hv.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn hγ_mem).sub continuousOn_const
      have hγ0 : γ 0 = y₁ := by simp [γ]
      have hγ1 : γ 1 = y₂ := by simp [γ]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (v (γ 0) - lam) (v (γ 1) - lam) := by
        rw [hγ0, hγ1]; exact ⟨h1_neg.le, h2_pos.le⟩
      obtain ⟨t₀, ht₀, hvt₀⟩ := intermediate_value_Icc zero_le_one hγ_cont h0_mem
      have hzS : γ t₀ ∈ S := mem_sublevelSet_iff.mpr
        ⟨hγ_mem t₀ ht₀, by dsimp only at hvt₀; rw [hvt₀, abs_zero]; exact pow_pos hδ m⟩
      have hseg_sum : dist y₁ (γ t₀) + dist (γ t₀) y₂ = dist y₁ y₂ := by
        have h1 : y₁ - γ t₀ = t₀ • (y₁ - y₂) := by
          dsimp only [γ]; rw [sub_smul, one_smul]; module
        have h2 : γ t₀ - y₂ = (1 - t₀) • (y₁ - y₂) := by
          dsimp only [γ]; rw [sub_smul, one_smul]; module
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
          Real.norm_of_nonneg ht₀.1, Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2), ← add_mul,
          add_sub_cancel, one_mul]
      rw [realSign_of_neg h1_neg, realSign_of_pos h2_pos]
      have halg : |(-1) * (d y₁ / δ) - 1 * (d y₂ / δ)| = (d y₁ + d y₂) / δ := by
        have hsum_nn : 0 ≤ (d y₁ + d y₂) / δ :=
          div_nonneg (add_nonneg (hd_nonneg y₁) (hd_nonneg y₂)) hδ.le
        calc |(-1) * (d y₁ / δ) - 1 * (d y₂ / δ)|
            = |-((d y₁ + d y₂) / δ)| := by congr 1; ring
          _ = (d y₁ + d y₂) / δ := by rw [abs_neg, abs_of_nonneg hsum_nn]
      rw [halg]
      have hd_sum : d y₁ + d y₂ ≤ dist y₁ y₂ := by
        linarith [hd_le_dist y₁ (γ t₀) hzS, hd_le_dist y₂ (γ t₀) hzS, dist_comm y₂ (γ t₀)]
      calc (d y₁ + d y₂) / δ ≤ dist y₁ y₂ / δ := div_le_div_of_nonneg_right hd_sum hδ.le
        _ = 1 / δ * dist y₁ y₂ := by ring
  · rw [hzero_val y₁ hy₁ h1_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (div_nonneg (hd_nonneg y₂) hδ.le)]
    have hd1 := hzero_d y₁ hy₁ h1_zero
    have h2 : d y₂ ≤ dist y₁ y₂ := by
      have := (le_abs_self _).trans (hd_lip y₂ y₁)
      simpa [hd1, dist_comm] using this
    calc |realSign (v y₂ - lam)| * (d y₂ / δ)
        ≤ 1 * (dist y₁ y₂ / δ) := mul_le_mul (abs_realSign_le_one _)
          (div_le_div_of_nonneg_right h2 hδ.le) (div_nonneg (hd_nonneg y₂) hδ.le) zero_le_one
      _ = 1 / δ * dist y₁ y₂ := by ring
  · rcases lt_trichotomy (v y₂ - lam) 0 with h2_neg | h2_zero | h2_pos
    · let γ : ℝ → E := fun t ↦ (1 - t) • y₂ + t • y₁
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
        hs_conv hy₂ hy₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hγ_cont : ContinuousOn (fun t : ℝ ↦ v (γ t) - lam) (Set.Icc 0 1) :=
        (hv.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn hγ_mem).sub continuousOn_const
      have hγ0 : γ 0 = y₂ := by simp [γ]
      have hγ1 : γ 1 = y₁ := by simp [γ]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (v (γ 0) - lam) (v (γ 1) - lam) := by
        rw [hγ0, hγ1]; exact ⟨h2_neg.le, h1_pos.le⟩
      obtain ⟨t₀, ht₀, hvt₀⟩ := intermediate_value_Icc zero_le_one hγ_cont h0_mem
      have hzS : γ t₀ ∈ S := mem_sublevelSet_iff.mpr
        ⟨hγ_mem t₀ ht₀, by dsimp only at hvt₀; rw [hvt₀, abs_zero]; exact pow_pos hδ m⟩
      have hseg_sum : dist y₂ (γ t₀) + dist (γ t₀) y₁ = dist y₂ y₁ := by
        have h1 : y₂ - γ t₀ = t₀ • (y₂ - y₁) := by
          dsimp only [γ]; rw [sub_smul, one_smul]; module
        have h2 : γ t₀ - y₁ = (1 - t₀) • (y₂ - y₁) := by
          dsimp only [γ]; rw [sub_smul, one_smul]; module
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
          Real.norm_of_nonneg ht₀.1, Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2), ← add_mul,
          add_sub_cancel, one_mul]
      rw [realSign_of_pos h1_pos, realSign_of_neg h2_neg]
      have halg : |1 * (d y₁ / δ) - (-1) * (d y₂ / δ)| = (d y₁ + d y₂) / δ := by
        have hsum_nn : 0 ≤ (d y₁ + d y₂) / δ :=
          div_nonneg (add_nonneg (hd_nonneg y₁) (hd_nonneg y₂)) hδ.le
        calc |1 * (d y₁ / δ) - (-1) * (d y₂ / δ)|
            = |(d y₁ + d y₂) / δ| := by congr 1; ring
          _ = (d y₁ + d y₂) / δ := abs_of_nonneg hsum_nn
      rw [halg]
      have hd_sum : d y₁ + d y₂ ≤ dist y₁ y₂ := by
        linarith [hd_le_dist y₁ (γ t₀) hzS, hd_le_dist y₂ (γ t₀) hzS,
          dist_comm y₁ (γ t₀), dist_comm y₂ y₁]
      calc (d y₁ + d y₂) / δ ≤ dist y₁ y₂ / δ := div_le_div_of_nonneg_right hd_sum hδ.le
        _ = 1 / δ * dist y₁ y₂ := by ring
    · rw [hzero_val y₂ hy₂ h2_zero, sub_zero, abs_mul,
        abs_of_nonneg (div_nonneg (hd_nonneg y₁) hδ.le)]
      have hd2 := hzero_d y₂ hy₂ h2_zero
      have h1 : d y₁ ≤ dist y₁ y₂ := by simpa [hd2] using (le_abs_self _).trans (hd_lip y₁ y₂)
      calc |realSign (v y₁ - lam)| * (d y₁ / δ)
          ≤ 1 * (dist y₁ y₂ / δ) := mul_le_mul (abs_realSign_le_one _)
            (div_le_div_of_nonneg_right h1 hδ.le) (div_nonneg (hd_nonneg y₁) hδ.le) zero_le_one
        _ = 1 / δ * dist y₁ y₂ := by ring
    · rw [realSign_of_pos h1_pos, realSign_of_pos h2_pos]
      have halg : 1 * (d y₁ / δ) - 1 * (d y₂ / δ) = (d y₁ - d y₂) / δ := by ring
      rw [halg, abs_div, abs_of_pos hδ]
      calc |d y₁ - d y₂| / δ ≤ dist y₁ y₂ / δ := div_le_div_of_nonneg_right (hd_lip y₁ y₂) hδ.le
        _ = 1 / δ * dist y₁ y₂ := by ring

end Papers.arxiv_2510_13097

end
