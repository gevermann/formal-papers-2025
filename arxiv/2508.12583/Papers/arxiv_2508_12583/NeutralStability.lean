module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Faisal, "Feedback Linearization for
   Replicator Dynamics: A Control Framework for Evolutionary Game Convergence", arXiv:2508.12583
   (v1), https://arxiv.org/abs/2508.12583. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12583.Defs
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Neutral Stability of Zero-Sum Two-Population Replicator Dynamics

Formalization of Section 4 (Equation (8) and Proof 1) of `arXiv:2508.12583v1`: positive
definiteness of the Kullback–Leibler divergence Lyapunov candidate on the simplex interior,
vanishing of its time derivative along zero-sum two-population replicator trajectories,
conservation of the Kullback–Leibler Lyapunov function, non-convergence of non-equilibrium
interior trajectories, and forward invariance of the simplex sum constraints.

## Main declarations

- `Papers.arxiv_2508_12583.klLyapunov_self`,
  `Papers.arxiv_2508_12583.klLyapunov_eq_sum_mul_klFun`,
  `Papers.arxiv_2508_12583.klLyapunov_nonneg`,
  `Papers.arxiv_2508_12583.klLyapunov_eq_zero_iff`,
  `Papers.arxiv_2508_12583.klLyapunov_pos_of_ne`: positive definiteness and unique zero
  characterization of the Kullback–Leibler Lyapunov function on the simplex interior.
- `Papers.arxiv_2508_12583.hasDerivAt_klLyapunov_bimatrix_replicator`,
  `Papers.arxiv_2508_12583.hasDerivAt_klLyapunov_replicator_general`,
  `Papers.arxiv_2508_12583.hasDerivAt_klLyapunov_replicator`: Proof 1 time-derivative
  identities showing $\dot{V}(x(t), y(t)) = 0$ along zero-sum replicator dynamics around an
  interior mixed equilibrium.
- `Papers.arxiv_2508_12583.klLyapunov_const_along_replicator`,
  `Papers.arxiv_2508_12583.tendsto_klLyapunov_zero_of_tendsto`,
  `Papers.arxiv_2508_12583.not_tendsto_equilibrium_of_ne_along_replicator`,
  `Papers.arxiv_2508_12583.eq_equilibrium_of_tendsto_along_replicator`: conservation of
  `klLyapunov` along trajectories and non-convergence of non-equilibrium interior trajectories.
- `Papers.arxiv_2508_12583.replicator_sum₁_eq_one_of_initial`,
  `Papers.arxiv_2508_12583.replicator_sum₂_eq_one_of_initial`,
  `Papers.arxiv_2508_12583.replicator_sum_eq_one_of_initial`,
  `Papers.arxiv_2508_12583.replicator_mem_simplexSet_of_initial`,
  `Papers.arxiv_2508_12583.neutralStability_zeroSum_replicator`: forward invariance of unit
  probability mass and combined neutral stability theorem under standard Lean axioms.

## Source correspondence

- Equation (8) (`main.tex`, Section 4): positive definiteness of
  the Kullback–Leibler Lyapunov candidate
  $V(x, y) = \sum_i x_i^* \ln(x_i^* / x_i) + \sum_j y_j^* \ln(y_j^* / y_j)$.
- Proof 1 (`main.tex`, Section 4): time derivative $\dot{V} = 0$
  along zero-sum replicator dynamics, conservation of $V(x(t), y(t))$, and non-convergence of
  interior trajectories initialized away from $(x^*, y^*)$.

## Formalization Notes

None for Section 4; see `README.md#formalization-notes` for Section 6.
-/

namespace Papers.arxiv_2508_12583

public section

open Matrix GameTheory InformationTheory Filter Topology Set

section KLDivergenceLyapunov

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The Kullback–Leibler Lyapunov function vanishes when `(x, y) = (xStar, yStar)`. -/
theorem klLyapunov_self (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) :
    klLyapunov xStar yStar xStar yStar = 0 := by
  simp [klLyapunov_apply]

private lemma discreteKLDiv_eq_sum_mul_klFun {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp_sum : ∑ i : ι, p i = 1) (hq_sum : ∑ i : ι, q i = 1) (hq_pos : ∀ i : ι, 0 < q i) :
    InformationTheory.discreteKLDiv p q =
      ∑ i : ι, q i * InformationTheory.klFun (p i / q i) := by
  rw [InformationTheory.discreteKLDiv_eq_sum]
  have hterm : ∀ i : ι, p i * Real.log (p i / q i) =
      q i * InformationTheory.klFun (p i / q i) + (p i - q i) := fun i ↦ by
    rcases eq_or_ne (p i) 0 with hpi | hpi
    · simp [hpi, InformationTheory.klFun_zero]
    · have hv : q i ≠ 0 := (hq_pos i).ne'
      rw [InformationTheory.klFun_apply]
      field_simp [hv]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self,
    add_zero]

private lemma discreteKLDiv_eq_zero_iff_of_pos {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : p ∈ GameTheory.simplexSet ι) (hq : q ∈ GameTheory.simplexSet ι)
    (hq_pos : ∀ i : ι, 0 < q i) :
    InformationTheory.discreteKLDiv p q = 0 ↔ q = p := by
  rw [GameTheory.mem_simplexSet_iff] at hp hq
  rw [discreteKLDiv_eq_sum_mul_klFun hp.2 hq.2 hq_pos,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hq_pos i).le (InformationTheory.klFun_nonneg (div_nonneg (hp.1 i) (hq_pos i).le))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by
    subst h
    intro i _
    simp [div_self (hq_pos i).ne', InformationTheory.klFun_one]⟩
  have h0 := h i (Finset.mem_univ i)
  have hkl : InformationTheory.klFun (p i / q i) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (hq_pos i).ne'
  have hdiv : p i / q i = 1 :=
    (InformationTheory.klFun_eq_zero_iff (div_nonneg (hp.1 i) (hq_pos i).le)).mp hkl
  exact ((div_eq_one_iff_eq (hq_pos i).ne').mp hdiv).symm

/-- Representation of `klLyapunov` on the simplex interior in terms of the nonnegative
Csiszár–Kullback–Leibler generator `InformationTheory.klFun`. -/
theorem klLyapunov_eq_sum_mul_klFun {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hxStar_sum : ∑ i : ι₁, xStar i = 1) (hyStar_sum : ∑ j : ι₂, yStar j = 1)
    (hx_sum : ∑ i : ι₁, x i = 1) (hy_sum : ∑ j : ι₂, y j = 1)
    (hx_pos : ∀ i : ι₁, 0 < x i) (hy_pos : ∀ j : ι₂, 0 < y j) :
    klLyapunov xStar yStar x y =
      (∑ i : ι₁, x i * InformationTheory.klFun (xStar i / x i)) +
        (∑ j : ι₂, y j * InformationTheory.klFun (yStar j / y j)) := by
  rw [klLyapunov_apply, discreteKLDiv_eq_sum_mul_klFun hxStar_sum hx_sum hx_pos,
    discreteKLDiv_eq_sum_mul_klFun hyStar_sum hy_sum hy_pos]

/-- Nonnegativity of `klLyapunov xStar yStar x y` for `(xStar, yStar)` in the product simplex and
`(x, y)` in the strict interior of the product simplex (Section 4, Equation (8)). -/
theorem klLyapunov_nonneg {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hxStar : xStar ∈ GameTheory.simplexSet ι₁) (hyStar : yStar ∈ GameTheory.simplexSet ι₂)
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂)
    (hx_pos : ∀ i : ι₁, 0 < x i) (hy_pos : ∀ j : ι₂, 0 < y j) :
    0 ≤ klLyapunov xStar yStar x y := by
  rw [GameTheory.mem_simplexSet_iff] at hxStar hyStar hx hy
  rw [klLyapunov_apply]
  exact add_nonneg
    (InformationTheory.discreteKLDiv_nonneg hxStar.1 hx.1 hxStar.2 hx.2
      fun i hxi ↦ absurd hxi (hx_pos i).ne')
    (InformationTheory.discreteKLDiv_nonneg hyStar.1 hy.1 hyStar.2 hy.2
      fun j hyj ↦ absurd hyj (hy_pos j).ne')

/-- Unique-zero characterization of `klLyapunov`: for `(xStar, yStar)` in the product simplex and
`(x, y)` in its strict interior, `klLyapunov xStar yStar x y = 0` iff `(x, y) = (xStar, yStar)`. -/
theorem klLyapunov_eq_zero_iff {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hxStar : xStar ∈ GameTheory.simplexSet ι₁) (hyStar : yStar ∈ GameTheory.simplexSet ι₂)
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂)
    (hx_pos : ∀ i : ι₁, 0 < x i) (hy_pos : ∀ j : ι₂, 0 < y j) :
    klLyapunov xStar yStar x y = 0 ↔ x = xStar ∧ y = yStar := by
  have hx_mem := GameTheory.mem_simplexSet_iff.mp hx
  have hy_mem := GameTheory.mem_simplexSet_iff.mp hy
  have hxStar_mem := GameTheory.mem_simplexSet_iff.mp hxStar
  have hyStar_mem := GameTheory.mem_simplexSet_iff.mp hyStar
  have h1 : 0 ≤ InformationTheory.discreteKLDiv xStar x :=
    InformationTheory.discreteKLDiv_nonneg hxStar_mem.1 hx_mem.1 hxStar_mem.2 hx_mem.2
      fun i hxi ↦ absurd hxi (hx_pos i).ne'
  have h2 : 0 ≤ InformationTheory.discreteKLDiv yStar y :=
    InformationTheory.discreteKLDiv_nonneg hyStar_mem.1 hy_mem.1 hyStar_mem.2 hy_mem.2
      fun j hyj ↦ absurd hyj (hy_pos j).ne'
  rw [klLyapunov_apply, add_eq_zero_iff_of_nonneg h1 h2,
    discreteKLDiv_eq_zero_iff_of_pos hxStar hx hx_pos,
    discreteKLDiv_eq_zero_iff_of_pos hyStar hy hy_pos]

/-- Strict positivity of `klLyapunov xStar yStar x y` away from `(xStar, yStar)` on the simplex
interior (Section 4, Equation (8)). -/
theorem klLyapunov_pos_of_ne {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hxStar : xStar ∈ GameTheory.simplexSet ι₁) (hyStar : yStar ∈ GameTheory.simplexSet ι₂)
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂)
    (hx_pos : ∀ i : ι₁, 0 < x i) (hy_pos : ∀ j : ι₂, 0 < y j)
    (hne : (x, y) ≠ (xStar, yStar)) :
    0 < klLyapunov xStar yStar x y := by
  refine lt_of_le_of_ne (klLyapunov_nonneg hxStar hyStar hx hy hx_pos hy_pos) fun h0 ↦ hne ?_
  obtain ⟨hx_eq, hy_eq⟩ :=
    (klLyapunov_eq_zero_iff hxStar hyStar hx hy hx_pos hy_pos).mp h0.symm
  exact Prod.ext hx_eq hy_eq

end KLDivergenceLyapunov

section ZeroSumReplicatorLyapunovDerivative

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private lemma hasDerivAt_const_mul_log_const_div {c : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) (hft : f t ≠ 0) :
    HasDerivAt (fun s ↦ c * Real.log (c / f s)) (-c * (f' / f t)) t := by
  by_cases hc : c = 0
  · subst hc
    simpa using hasDerivAt_const t (0 : ℝ)
  · have hdiv : HasDerivAt (fun s ↦ c / f s) (c * (-f' / f t ^ 2)) t := by
      simpa only [div_eq_mul_inv, Pi.inv_apply] using (hf.inv hft).const_mul c
    have hlog := (hdiv.log (div_ne_zero hc hft)).const_mul c
    refine hlog.congr_deriv ?_
    field_simp [hc, hft]

private lemma hasDerivAt_discreteKLDiv_replicator₁ (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} (hxStar_sum : ∑ i : ι₁, xStar i = 1)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx_pos : ∀ i : ι₁, 0 < x t i)
    (hx_deriv : ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t) :
    HasDerivAt (fun s ↦ InformationTheory.discreteKLDiv xStar (x s))
      (-dotProduct xStar (A.mulVec (y t)) + dotProduct (x t) (A.mulVec (y t))) t := by
  have hfun : (fun s ↦ InformationTheory.discreteKLDiv xStar (x s)) =
      fun s ↦ ∑ i : ι₁, xStar i * Real.log (xStar i / x s i) :=
    funext fun s ↦ InformationTheory.discreteKLDiv_eq_sum xStar (x s)
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι₁, xStar i * Real.log (xStar i / x s i))
      (∑ i : ι₁, -xStar i * (bimatrixReplicatorVecField₁ A (x t) (y t) i / x t i)) t :=
    HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_const_mul_log_const_div (hx_deriv i) (hx_pos i).ne'
  refine hsum.congr_deriv ?_
  have hterm : ∀ i : ι₁,
      -xStar i * (bimatrixReplicatorVecField₁ A (x t) (y t) i / x t i) =
        -(xStar i * A.mulVec (y t) i) + xStar i * dotProduct (x t) (A.mulVec (y t)) :=
    fun i ↦ by
      have hxi : x t i ≠ 0 := (hx_pos i).ne'
      rw [bimatrixReplicatorVecField₁_apply]
      field_simp [hxi]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    hxStar_sum, one_mul, dotProduct]

private lemma hasDerivAt_discreteKLDiv_replicator₂ (B : Matrix ι₂ ι₁ ℝ)
    {yStar : ι₂ → ℝ} (hyStar_sum : ∑ j : ι₂, yStar j = 1)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hy_pos : ∀ j : ι₂, 0 < y t j)
    (hy_deriv : ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ B (x t) (y t) j) t) :
    HasDerivAt (fun s ↦ InformationTheory.discreteKLDiv yStar (y s))
      (-dotProduct yStar (B.mulVec (x t)) + dotProduct (y t) (B.mulVec (x t))) t := by
  have hfun : (fun s ↦ InformationTheory.discreteKLDiv yStar (y s)) =
      fun s ↦ ∑ j : ι₂, yStar j * Real.log (yStar j / y s j) :=
    funext fun s ↦ InformationTheory.discreteKLDiv_eq_sum yStar (y s)
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ j : ι₂, yStar j * Real.log (yStar j / y s j))
      (∑ j : ι₂, -yStar j * (bimatrixReplicatorVecField₂ B (x t) (y t) j / y t j)) t :=
    HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_const_mul_log_const_div (hy_deriv j) (hy_pos j).ne'
  refine hsum.congr_deriv ?_
  have hterm : ∀ j : ι₂,
      -yStar j * (bimatrixReplicatorVecField₂ B (x t) (y t) j / y t j) =
        -(yStar j * B.mulVec (x t) j) + yStar j * dotProduct (y t) (B.mulVec (x t)) :=
    fun j ↦ by
      have hyj : y t j ≠ 0 := (hy_pos j).ne'
      rw [bimatrixReplicatorVecField₂_apply]
      field_simp [hyj]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    hyStar_sum, one_mul, dotProduct]

/-- Time derivative of `klLyapunov` along general two-population bimatrix replicator dynamics
`(A, B)` when `∑ i, xStar i = 1` and `∑ j, yStar j = 1` (Section 4, Proof 1). -/
theorem hasDerivAt_klLyapunov_bimatrix_replicator (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hxStar_sum : ∑ i : ι₁, xStar i = 1) (hyStar_sum : ∑ j : ι₂, yStar j = 1)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx_pos : ∀ i : ι₁, 0 < x t i) (hy_pos : ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ B (x t) (y t) j) t) :
    HasDerivAt (fun s ↦ klLyapunov xStar yStar (x s) (y s))
      (-(dotProduct xStar (A.mulVec (y t)) + dotProduct yStar (B.mulVec (x t))) +
        (dotProduct (x t) (A.mulVec (y t)) + dotProduct (y t) (B.mulVec (x t)))) t := by
  have hfun : (fun s ↦ klLyapunov xStar yStar (x s) (y s)) =
      fun s ↦ InformationTheory.discreteKLDiv xStar (x s) +
        InformationTheory.discreteKLDiv yStar (y s) :=
    funext fun s ↦ klLyapunov_apply xStar yStar (x s) (y s)
  rw [hfun]
  refine ((hasDerivAt_discreteKLDiv_replicator₁ A hxStar_sum hx_pos hx_deriv).add
    (hasDerivAt_discreteKLDiv_replicator₂ B hyStar_sum hy_pos hy_deriv)).congr_deriv ?_
  ring

/-- Time derivative of `klLyapunov` along zero-sum replicator dynamics (`B = -Aᵀ`) for any
reference weights `(xStar, yStar)` with unit sum (Section 4, Proof 1). -/
theorem hasDerivAt_klLyapunov_replicator_general (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hxStar_sum : ∑ i : ι₁, xStar i = 1) (hyStar_sum : ∑ j : ι₂, yStar j = 1)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx_pos : ∀ i : ι₁, 0 < x t i) (hy_pos : ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t) :
    HasDerivAt (fun s ↦ klLyapunov xStar yStar (x s) (y s))
      (-(dotProduct xStar (A.mulVec (y t)) + dotProduct yStar ((-Aᵀ).mulVec (x t)))) t := by
  refine (hasDerivAt_klLyapunov_bimatrix_replicator A (-Aᵀ) hxStar_sum hyStar_sum
    hx_pos hy_pos hx_deriv hy_deriv).congr_deriv ?_
  rw [dotProduct_add_dotProduct_neg_transpose_eq_zero A (x t) (y t), add_zero]

/-- **Proof 1 (Neutral stability)**: along zero-sum two-population replicator dynamics on the
simplex interior, the time derivative of the Kullback–Leibler Lyapunov function around an
interior equilibrium `(xStar, yStar)` vanishes identically (`d/dt V(x(t), y(t)) = 0`). -/
theorem hasDerivAt_klLyapunov_replicator (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hEq : IsInteriorEquilibrium A (-Aᵀ) xStar yStar)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx_sum : ∑ i : ι₁, x t i = 1) (hy_sum : ∑ j : ι₂, y t j = 1)
    (hx_pos : ∀ i : ι₁, 0 < x t i) (hy_pos : ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t) :
    HasDerivAt (fun s ↦ klLyapunov xStar yStar (x s) (y s)) 0 t := by
  rcases hEq with ⟨hxStar, hyStar, _, _, hInd₁, hInd₂⟩
  rw [GameTheory.mem_simplexSet_iff] at hxStar hyStar
  refine (hasDerivAt_klLyapunov_replicator_general A hxStar.2 hyStar.2
    hx_pos hy_pos hx_deriv hy_deriv).congr_deriv ?_
  have h1 : dotProduct xStar (A.mulVec (y t)) = -dotProduct yStar ((-Aᵀ).mulVec xStar) := by
    have hzs := dotProduct_add_dotProduct_neg_transpose_eq_zero A xStar (y t)
    have hev : dotProduct (y t) ((-Aᵀ).mulVec xStar) = dotProduct yStar ((-Aᵀ).mulVec xStar) := by
      simp only [dotProduct]
      calc ∑ j : ι₂, y t j * (-Aᵀ).mulVec xStar j
          = ∑ j : ι₂, y t j * dotProduct yStar ((-Aᵀ).mulVec xStar) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hInd₂ j]
        _ = (∑ j : ι₂, y t j) * dotProduct yStar ((-Aᵀ).mulVec xStar) :=
            (Finset.sum_mul _ _ _).symm
        _ = dotProduct yStar ((-Aᵀ).mulVec xStar) := by rw [hy_sum, one_mul]
    linarith
  have h2 : dotProduct yStar ((-Aᵀ).mulVec (x t)) = -dotProduct xStar (A.mulVec yStar) := by
    have hzs := dotProduct_add_dotProduct_neg_transpose_eq_zero A (x t) yStar
    have hev : dotProduct (x t) (A.mulVec yStar) = dotProduct xStar (A.mulVec yStar) := by
      simp only [dotProduct]
      calc ∑ i : ι₁, x t i * A.mulVec yStar i
          = ∑ i : ι₁, x t i * dotProduct xStar (A.mulVec yStar) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hInd₁ i]
        _ = (∑ i : ι₁, x t i) * dotProduct xStar (A.mulVec yStar) :=
            (Finset.sum_mul _ _ _).symm
        _ = dotProduct xStar (A.mulVec yStar) := by rw [hx_sum, one_mul]
    linarith
  have hzsStar := dotProduct_add_dotProduct_neg_transpose_eq_zero A xStar yStar
  linarith

end ZeroSumReplicatorLyapunovDerivative

section NeutralStabilityAndNonConvergence

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- **Conservation of Kullback–Leibler divergence** along zero-sum replicator trajectories on
`[0, ∞)`: `V(x(t), y(t)) = V(x(0), y(0))` for all `t ≥ 0` (Section 4, Proof 1). -/
theorem klLyapunov_const_along_replicator (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hEq : IsInteriorEquilibrium A (-Aᵀ) xStar yStar)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : ι₁, x t i = 1)
    (hy_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ j : ι₂, y t j = 1)
    (hx_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁, 0 < x t i)
    (hy_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t)
    {t : ℝ} (ht : 0 ≤ t) :
    klLyapunov xStar yStar (x t) (y t) = klLyapunov xStar yStar (x 0) (y 0) := by
  let V : ℝ → ℝ := fun s ↦ klLyapunov xStar yStar (x s) (y s)
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V 0 s := fun s hs ↦
    hasDerivAt_klLyapunov_replicator A hEq (hx_sum s hs) (hy_sum s hs)
      (hx_pos s hs) (hy_pos s hs) (hx_deriv s hs) (hy_deriv s hs)
  have hV_cont : ContinuousOn V (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt
  have hV_le : V t ≤ V 0 := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := V) (V' := fun _ ↦ 0)
      (a := 0) (lam := 0) hV_cont (fun s hs ↦ (hVd s hs).hasDerivWithinAt)
      (fun s _ ↦ by simp) ht
  have hV_ge : -V t ≤ -V 0 := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -V s)
      (V' := fun _ ↦ 0) (a := 0) (lam := 0) hV_cont.neg
      (fun s hs ↦ by simpa using (hVd s hs).hasDerivWithinAt.fun_neg)
      (fun s _ ↦ by simp) ht
  linarith

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `klLyapunov xStar yStar` at an interior point `(xStar, yStar)`: if
`x t → xStar` and `y t → yStar` as `t → ∞`, then `klLyapunov xStar yStar (x t) (y t) → 0`. -/
theorem tendsto_klLyapunov_zero_of_tendsto {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hxStar_pos : ∀ i : ι₁, 0 < xStar i) (hyStar_pos : ∀ j : ι₂, 0 < yStar j)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar)) :
    Filter.Tendsto (fun t ↦ klLyapunov xStar yStar (x t) (y t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t ↦ InformationTheory.discreteKLDiv xStar (x t))
      Filter.atTop (nhds (InformationTheory.discreteKLDiv xStar xStar)) := by
    have hfun : (fun t ↦ InformationTheory.discreteKLDiv xStar (x t)) =
        fun t ↦ ∑ i : ι₁, xStar i * Real.log (xStar i / x t i) :=
      funext fun t ↦ InformationTheory.discreteKLDiv_eq_sum xStar (x t)
    rw [hfun, InformationTheory.discreteKLDiv_eq_sum]
    refine tendsto_finset_sum_atTop Finset.univ fun i _ ↦ ?_
    have hxi : Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds (xStar i)) :=
      ((continuous_apply i).continuousAt.tendsto).comp hx_lim
    have hdiv : Filter.Tendsto (fun t ↦ xStar i / x t i) Filter.atTop
        (nhds (xStar i / xStar i)) :=
      tendsto_const_nhds.div hxi (hxStar_pos i).ne'
    have hlog : Filter.Tendsto (fun t ↦ Real.log (xStar i / x t i)) Filter.atTop
        (nhds (Real.log (xStar i / xStar i))) :=
      (Real.continuousAt_log (div_ne_zero (hxStar_pos i).ne' (hxStar_pos i).ne')).tendsto.comp hdiv
    exact tendsto_const_nhds.mul hlog
  have h2 : Filter.Tendsto (fun t ↦ InformationTheory.discreteKLDiv yStar (y t))
      Filter.atTop (nhds (InformationTheory.discreteKLDiv yStar yStar)) := by
    have hfun : (fun t ↦ InformationTheory.discreteKLDiv yStar (y t)) =
        fun t ↦ ∑ j : ι₂, yStar j * Real.log (yStar j / y t j) :=
      funext fun t ↦ InformationTheory.discreteKLDiv_eq_sum yStar (y t)
    rw [hfun, InformationTheory.discreteKLDiv_eq_sum]
    refine tendsto_finset_sum_atTop Finset.univ fun j _ ↦ ?_
    have hyj : Filter.Tendsto (fun t ↦ y t j) Filter.atTop (nhds (yStar j)) :=
      ((continuous_apply j).continuousAt.tendsto).comp hy_lim
    have hdiv : Filter.Tendsto (fun t ↦ yStar j / y t j) Filter.atTop
        (nhds (yStar j / yStar j)) :=
      tendsto_const_nhds.div hyj (hyStar_pos j).ne'
    have hlog : Filter.Tendsto (fun t ↦ Real.log (yStar j / y t j)) Filter.atTop
        (nhds (Real.log (yStar j / yStar j))) :=
      (Real.continuousAt_log (div_ne_zero (hyStar_pos j).ne' (hyStar_pos j).ne')).tendsto.comp hdiv
    exact tendsto_const_nhds.mul hlog
  have hsum : Filter.Tendsto (fun t ↦ klLyapunov xStar yStar (x t) (y t)) Filter.atTop
      (nhds (klLyapunov xStar yStar xStar yStar)) := by
    simpa only [klLyapunov_apply] using h1.add h2
  rwa [klLyapunov_self] at hsum

/-- **Non-convergence of non-equilibrium interior trajectories** (Section 4, Proof 1): if an
interior zero-sum replicator trajectory starts at `(x 0, y 0) ≠ (xStar, yStar)`, it cannot
converge as `t → ∞` to the interior equilibrium `(xStar, yStar)`. -/
theorem not_tendsto_equilibrium_of_ne_along_replicator (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hEq : IsInteriorEquilibrium A (-Aᵀ) xStar yStar)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : ι₁, x t i = 1)
    (hy_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ j : ι₂, y t j = 1)
    (hx_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁, 0 < x t i)
    (hy_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t)
    (hne : (x 0, y 0) ≠ (xStar, yStar)) :
    ¬ (Filter.Tendsto x Filter.atTop (nhds xStar) ∧
      Filter.Tendsto y Filter.atTop (nhds yStar)) := by
  rintro ⟨hx_lim, hy_lim⟩
  have hx0 : x 0 ∈ GameTheory.simplexSet ι₁ :=
    GameTheory.mem_simplexSet_iff.mpr
      ⟨fun i ↦ (hx_pos 0 le_rfl i).le, hx_sum 0 le_rfl⟩
  have hy0 : y 0 ∈ GameTheory.simplexSet ι₂ :=
    GameTheory.mem_simplexSet_iff.mpr
      ⟨fun j ↦ (hy_pos 0 le_rfl j).le, hy_sum 0 le_rfl⟩
  have hV0_pos : 0 < klLyapunov xStar yStar (x 0) (y 0) :=
    klLyapunov_pos_of_ne hEq.1 hEq.2.1 hx0 hy0
      (hx_pos 0 le_rfl) (hy_pos 0 le_rfl) hne
  have hV_lim : Filter.Tendsto (fun t ↦ klLyapunov xStar yStar (x t) (y t))
      Filter.atTop (nhds 0) :=
    tendsto_klLyapunov_zero_of_tendsto hEq.2.2.1 hEq.2.2.2.1 hx_lim hy_lim
  have hV_const : Filter.Tendsto (fun t ↦ klLyapunov xStar yStar (x t) (y t))
      Filter.atTop (nhds (klLyapunov xStar yStar (x 0) (y 0))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (klLyapunov_const_along_replicator A hEq hx_sum hy_sum
      hx_pos hy_pos hx_deriv hy_deriv ht).symm
  have hV0_eq : klLyapunov xStar yStar (x 0) (y 0) = 0 :=
    tendsto_nhds_unique hV_const hV_lim
  linarith

/-- Contrapositive characterization: an interior zero-sum replicator trajectory converges to
`(xStar, yStar)` as `t → ∞` only if it starts at `(x 0, y 0) = (xStar, yStar)`. -/
theorem eq_equilibrium_of_tendsto_along_replicator (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hEq : IsInteriorEquilibrium A (-Aᵀ) xStar yStar)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : ι₁, x t i = 1)
    (hy_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ j : ι₂, y t j = 1)
    (hx_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁, 0 < x t i)
    (hy_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar)) :
    (x 0, y 0) = (xStar, yStar) := by
  by_contra hne
  exact not_tendsto_equilibrium_of_ne_along_replicator A hEq hx_sum hy_sum
    hx_pos hy_pos hx_deriv hy_deriv hne ⟨hx_lim, hy_lim⟩

end NeutralStabilityAndNonConvergence

section SimplexSumInvariance

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- **Forward simplex sum invariance for player 1**: if `x` solves the bimatrix replicator ODE on
`[0, ∞)` with `∑ i, x 0 i = 1` against a continuous opponent trajectory `y`, then
`∑ i, x t i = 1` for all `t ≥ 0`. -/
theorem replicator_sum₁_eq_one_of_initial (A : Matrix ι₁ ι₂ ℝ)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx0 : ∑ i : ι₁, x 0 i = 1)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : ι₁, x t i = 1 := by
  have hx_cont : ContinuousOn x (Set.Ici (0 : ℝ)) :=
    continuousOn_pi.mpr fun i s hs ↦ (hx_deriv s hs i).continuousAt.continuousWithinAt
  have hpay_cont : ContinuousOn (fun s ↦ |dotProduct (x s) (A.mulVec (y s))|)
      (Set.Icc (0 : ℝ) t) := by
    have hcont : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ |dotProduct p.1 (A.mulVec p.2)|) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hcont.comp_continuousOn ((hx_cont.prodMk hy_cont).mono Set.Icc_subset_Ici_self)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht⟩ hpay_cont
  let M : ℝ := |dotProduct (x s₀) (A.mulVec (y s₀))|
  let V : ℝ → ℝ := fun s ↦ ((∑ i : ι₁, x s i) - 1) ^ 2
  let V' : ℝ → ℝ := fun s ↦
    2 * ((∑ i : ι₁, x s i) - 1) *
      (∑ i : ι₁, bimatrixReplicatorVecField₁ A (x s) (y s) i)
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' s) s := fun s hs ↦ by
    have hg : HasDerivAt (fun r ↦ (∑ i : ι₁, x r i) - 1)
        (∑ i : ι₁, bimatrixReplicatorVecField₁ A (x s) (y s) i) s :=
      (HasDerivAt.fun_sum fun i _ ↦ hx_deriv s hs i).sub_const 1
    simp only [V, V', sq]
    exact (hg.fun_mul hg).congr_deriv (by ring)
  have hV_cont : ContinuousOn V (Set.Icc (0 : ℝ) t) := fun s hs ↦
    (hVd s (Set.Icc_subset_Ici_self hs)).continuousAt.continuousWithinAt
  have hV_le : ∀ s ∈ Set.Ico (0 : ℝ) t, V' s ≤ -(-(2 * M)) * V s := fun s hs ↦ by
    dsimp only [V', V]
    rw [sum_bimatrixReplicatorVecField₁]
    have hbd : |dotProduct (x s) (A.mulVec (y s))| ≤ M := hs₀ (Set.Ico_subset_Icc_self hs)
    have hlow : -M ≤ dotProduct (x s) (A.mulVec (y s)) := (abs_le.mp hbd).1
    have hsq : 0 ≤ ((∑ i : ι₁, x s i) - 1) ^ 2 := sq_nonneg _
    have hid : 2 * ((∑ i : ι₁, x s i) - 1) *
        ((1 - ∑ i : ι₁, x s i) * dotProduct (x s) (A.mulVec (y s))) =
        (-2 * dotProduct (x s) (A.mulVec (y s))) * ((∑ i : ι₁, x s i) - 1) ^ 2 := by ring
    rw [hid, neg_neg]
    nlinarith
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont
    (fun s hs ↦ (hVd s (Set.Ico_subset_Ici_self hs)).hasDerivWithinAt) hV_le
    (Set.right_mem_Icc.mpr ht)
  have hV0 : V 0 = 0 := by simp [V, hx0]
  rw [hV0, zero_mul] at hgron
  have hsq_zero : ((∑ i : ι₁, x t i) - 1) ^ 2 = 0 :=
    le_antisymm hgron (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- **Forward simplex sum invariance for player 2**: if `y` solves the bimatrix replicator ODE on
`[0, ∞)` with `∑ j, y 0 j = 1` against a continuous opponent trajectory `x`, then
`∑ j, y t j = 1` for all `t ≥ 0`. -/
theorem replicator_sum₂_eq_one_of_initial (B : Matrix ι₂ ι₁ ℝ)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hy0 : ∑ j : ι₂, y 0 j = 1)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ B (x t) (y t) j) t)
    (hx_cont : ContinuousOn x (Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : ι₂, y t j = 1 := by
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) :=
    continuousOn_pi.mpr fun j s hs ↦ (hy_deriv s hs j).continuousAt.continuousWithinAt
  have hpay_cont : ContinuousOn (fun s ↦ |dotProduct (y s) (B.mulVec (x s))|)
      (Set.Icc (0 : ℝ) t) := by
    have hcont : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ |dotProduct p.2 (B.mulVec p.1)|) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hcont.comp_continuousOn ((hx_cont.prodMk hy_cont).mono Set.Icc_subset_Ici_self)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht⟩ hpay_cont
  let M : ℝ := |dotProduct (y s₀) (B.mulVec (x s₀))|
  let V : ℝ → ℝ := fun s ↦ ((∑ j : ι₂, y s j) - 1) ^ 2
  let V' : ℝ → ℝ := fun s ↦
    2 * ((∑ j : ι₂, y s j) - 1) *
      (∑ j : ι₂, bimatrixReplicatorVecField₂ B (x s) (y s) j)
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' s) s := fun s hs ↦ by
    have hg : HasDerivAt (fun r ↦ (∑ j : ι₂, y r j) - 1)
        (∑ j : ι₂, bimatrixReplicatorVecField₂ B (x s) (y s) j) s :=
      (HasDerivAt.fun_sum fun j _ ↦ hy_deriv s hs j).sub_const 1
    simp only [V, V', sq]
    exact (hg.fun_mul hg).congr_deriv (by ring)
  have hV_cont : ContinuousOn V (Set.Icc (0 : ℝ) t) := fun s hs ↦
    (hVd s (Set.Icc_subset_Ici_self hs)).continuousAt.continuousWithinAt
  have hV_le : ∀ s ∈ Set.Ico (0 : ℝ) t, V' s ≤ -(-(2 * M)) * V s := fun s hs ↦ by
    dsimp only [V', V]
    rw [sum_bimatrixReplicatorVecField₂]
    have hbd : |dotProduct (y s) (B.mulVec (x s))| ≤ M := hs₀ (Set.Ico_subset_Icc_self hs)
    have hlow : -M ≤ dotProduct (y s) (B.mulVec (x s)) := (abs_le.mp hbd).1
    have hsq : 0 ≤ ((∑ j : ι₂, y s j) - 1) ^ 2 := sq_nonneg _
    have hid : 2 * ((∑ j : ι₂, y s j) - 1) *
        ((1 - ∑ j : ι₂, y s j) * dotProduct (y s) (B.mulVec (x s))) =
        (-2 * dotProduct (y s) (B.mulVec (x s))) * ((∑ j : ι₂, y s j) - 1) ^ 2 := by ring
    rw [hid, neg_neg]
    nlinarith
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont
    (fun s hs ↦ (hVd s (Set.Ico_subset_Ici_self hs)).hasDerivWithinAt) hV_le
    (Set.right_mem_Icc.mpr ht)
  have hV0 : V 0 = 0 := by simp [V, hy0]
  rw [hV0, zero_mul] at hgron
  have hsq_zero : ((∑ j : ι₂, y t j) - 1) ^ 2 = 0 :=
    le_antisymm hgron (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- **Combined simplex sum invariance** for zero-sum two-population replicator dynamics: unit
probability mass `∑ i, x t i = 1` and `∑ j, y t j = 1` is preserved for all `t ≥ 0`. -/
theorem replicator_sum_eq_one_of_initial (A : Matrix ι₁ ι₂ ℝ)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx0 : ∑ i : ι₁, x 0 i = 1) (hy0 : ∑ j : ι₂, y 0 j = 1)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : ι₁, x t i = 1) ∧ (∑ j : ι₂, y t j = 1) := by
  have hx_cont : ContinuousOn x (Set.Ici (0 : ℝ)) :=
    continuousOn_pi.mpr fun i s hs ↦ (hx_deriv s hs i).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) :=
    continuousOn_pi.mpr fun j s hs ↦ (hy_deriv s hs j).continuousAt.continuousWithinAt
  exact ⟨replicator_sum₁_eq_one_of_initial A hx0 hx_deriv hy_cont ht,
    replicator_sum₂_eq_one_of_initial (-Aᵀ) hy0 hy_deriv hx_cont ht⟩

/-- Forward simplex membership `x t ∈ simplexSet ι₁ ∧ y t ∈ simplexSet ι₂` along any strictly
positive zero-sum replicator trajectory initialized with unit probability mass. -/
theorem replicator_mem_simplexSet_of_initial (A : Matrix ι₁ ι₂ ℝ)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx0 : ∑ i : ι₁, x 0 i = 1) (hy0 : ∑ j : ι₂, y 0 j = 1)
    (hx_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁, 0 < x t i)
    (hy_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ GameTheory.simplexSet ι₁ ∧ y t ∈ GameTheory.simplexSet ι₂ := by
  obtain ⟨hxs, hys⟩ :=
    replicator_sum_eq_one_of_initial A hx0 hy0 hx_deriv hy_deriv ht
  exact ⟨GameTheory.mem_simplexSet_iff.mpr ⟨fun i ↦ (hx_pos t ht i).le, hxs⟩,
    GameTheory.mem_simplexSet_iff.mpr ⟨fun j ↦ (hy_pos t ht j).le, hys⟩⟩

/-- **Complete Section 4 neutral stability summary**: for any strictly positive zero-sum
replicator trajectory initialized with unit probability mass around an interior equilibrium
`(xStar, yStar)`, the trajectory remains in the product simplex for all `t ≥ 0`, conserves
`klLyapunov xStar yStar`, and never converges to `(xStar, yStar)` whenever
`(x 0, y 0) ≠ (xStar, yStar)`. -/
theorem neutralStability_zeroSum_replicator (A : Matrix ι₁ ι₂ ℝ)
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hEq : IsInteriorEquilibrium A (-Aᵀ) xStar yStar)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx0 : ∑ i : ι₁, x 0 i = 1) (hy0 : ∑ j : ι₂, y 0 j = 1)
    (hx_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁, 0 < x t i)
    (hy_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂, 0 < y t j)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : ι₁,
      HasDerivAt (fun s ↦ x s i) (bimatrixReplicatorVecField₁ A (x t) (y t) i) t)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : ι₂,
      HasDerivAt (fun s ↦ y s j) (bimatrixReplicatorVecField₂ (-Aᵀ) (x t) (y t) j) t) :
    (∀ t ≥ (0 : ℝ), x t ∈ GameTheory.simplexSet ι₁ ∧ y t ∈ GameTheory.simplexSet ι₂) ∧
    (∀ t ≥ (0 : ℝ), klLyapunov xStar yStar (x t) (y t) = klLyapunov xStar yStar (x 0) (y 0)) ∧
    ((x 0, y 0) ≠ (xStar, yStar) →
      ¬ (Filter.Tendsto x Filter.atTop (nhds xStar) ∧
        Filter.Tendsto y Filter.atTop (nhds yStar))) := by
  have hx_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : ι₁, x t i = 1 := fun t ht ↦
    (replicator_sum_eq_one_of_initial A hx0 hy0 hx_deriv hy_deriv ht).1
  have hy_sum : ∀ t ∈ Set.Ici (0 : ℝ), ∑ j : ι₂, y t j = 1 := fun t ht ↦
    (replicator_sum_eq_one_of_initial A hx0 hy0 hx_deriv hy_deriv ht).2
  refine ⟨fun t ht ↦ replicator_mem_simplexSet_of_initial A hx0 hy0 hx_pos hy_pos
      hx_deriv hy_deriv ht,
    fun t ht ↦ klLyapunov_const_along_replicator A hEq hx_sum hy_sum
      hx_pos hy_pos hx_deriv hy_deriv ht,
    fun hne ↦ not_tendsto_equilibrium_of_ne_along_replicator A hEq hx_sum hy_sum
      hx_pos hy_pos hx_deriv hy_deriv hne⟩

end SimplexSumInvariance

end

end Papers.arxiv_2508_12583
