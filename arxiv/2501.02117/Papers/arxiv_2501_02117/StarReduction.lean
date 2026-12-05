module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.SpectralSlem

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Star Graph Reduction and Lifting Map ($\Lambda P_S = P \Lambda$)

This module formalizes the star-graph reduction, balanced spoke-rate parameterization, rank-1
symmetrized star transition matrix $\widehat{P}_0$, and lifting lemma (Section 4.1
`\subsection{Interlacing}` equations `(eq:20181009332)`, `(eq:20181010391)`, `(eq:Eq201808108358)`,
and Appendix A `sec:Lemma-Star_Friendship-Eigenstructure`) of Saber Jafarizadeh, *"Fastest mixing
reversible Markov chain on friendship graph: Trade-off between transition probabilities among
friends and convergence rate"* (arXiv:2501.02117v1) in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_02117.starEquilibria`, `starSqrtRatio`, `HasBalancedSpokeRatios`,
  `spokeRate`, `starWeightMatrix`, `balancedFriendshipWeights`,
  `isFeasibleGivenFriends_balancedFriendshipWeights_iff`, `friendEigenvalue`, `vStar`,
  `symmTransition_star_eq_one_sub_sum`: star equilibrium weights $\widetilde{\pi}$, spoke rates
  $\mu_i$, symmetric weight parameterization, and rank-1 decomposition of $\widehat{P}_0$.
* `Papers.arxiv_2501_02117.liftMat`, `liftMat_mulVec_injective`,
  `liftMat_mul_starTransition_eq`, `starTransition_eigenvector_lift`,
  `starTransition_eigenvalue_mem_roots`: lifting matrix $\Lambda$, intertwining
  $\Lambda P_S = P \Lambda$, and eigenvector lifting (Appendix A).

## Source correspondence

* Section 4.1 (`\subsection{Interlacing}`), Eqs. `(eq:20181009332)`, `(eq:20181010391)`, and
  `(eq:Eq201808108358)`: `starEquilibria`, `starSqrtRatio`, `HasBalancedSpokeRatios`, `spokeRate`,
  `starWeightMatrix`, `balancedFriendshipWeights`, `symmTransition_star_eq_one_sub_sum`,
  `liftMat_mul_starTransition_eq`.
* Appendix A:
  `liftMat_mulVec_injective`, `starTransition_eigenvector_lift`,
  `starTransition_eigenvalue_mem_roots`.

## Formalization Notes

None for the star reduction, balanced spoke-rate formulas, and lifting lemma in this module.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace Papers.arxiv_2501_02117

/-! ### Star Equilibrium, Balanced Spoke Weights, and Rank-1 Star Transition -/

/-- Induced equilibrium distribution $\widetilde{\pi}$ on the star graph `Fin (m + 1)`:
$\widetilde{\pi}_0 = \pi_0$ and $\widetilde{\pi}_i = \pi_{2i-1} + \pi_{2i}$ for $i = 1, \dots, m$.
-/
def starEquilibria {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (π 0) fun i ↦ π (bladeLeft i) + π (bladeRight i)

/-- Definitional formula for `starEquilibria`. -/
theorem starEquilibria_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    starEquilibria π = Fin.cases (π 0) fun i ↦ π (bladeLeft i) + π (bladeRight i) := by rfl

@[simp, grind =]
theorem starEquilibria_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    starEquilibria π 0 = π 0 := by rfl

@[simp, grind =]
theorem starEquilibria_succ {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    starEquilibria π i.succ = π (bladeLeft i) + π (bladeRight i) := by rfl

/-- Total equilibrium weight is preserved under reduction to `starEquilibria`:
$\sum_{j=0}^m \widetilde{\pi}_j = \sum_{v=0}^{2m} \pi_v$. -/
theorem sum_starEquilibria {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    ∑ j : Fin (m + 1), starEquilibria π j = ∑ v : Fin (2 * m + 1), π v := by
  rw [Fin.sum_univ_succ, starEquilibria_zero, sum_fin_two_mul_add_one, centerVertex_eq_zero]
  simp only [starEquilibria_succ]

/-- Positivity of $\pi$ implies positivity of `starEquilibria π`. -/
theorem isPositiveDist_starEquilibria {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) : IsPositiveDist (starEquilibria π) :=
  (isPositiveDist_def _).mpr <| Fin.cases (hπ.pos 0) fun i ↦
    add_pos (hπ.pos (bladeLeft i)) (hπ.pos (bladeRight i))

/-- Square-root blade-to-center ratio $\vartheta_i = \sqrt{(\pi_{2i-1} + \pi_{2i}) / \pi_0}$. -/
noncomputable def starSqrtRatio {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) : ℝ :=
  Real.sqrt ((π (bladeLeft i) + π (bladeRight i)) / π 0)

/-- Definitional formula for `starSqrtRatio`. -/
theorem starSqrtRatio_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    starSqrtRatio π i = Real.sqrt ((π (bladeLeft i) + π (bladeRight i)) / π 0) := by rfl

/-- For a positive distribution $\pi$, `starSqrtRatio π i` is strictly positive. -/
theorem starSqrtRatio_pos {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) : 0 < starSqrtRatio π i := by
  rw [starSqrtRatio_def]
  exact Real.sqrt_pos.mpr (div_pos (add_pos (hπ.pos _) (hπ.pos _)) (hπ.pos 0))

/-- For a positive distribution $\pi$, `starSqrtRatio π i` is nonzero. -/
theorem starSqrtRatio_ne_zero {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) : starSqrtRatio π i ≠ 0 := (starSqrtRatio_pos hπ i).ne'

/-- Square of `starSqrtRatio`: $\vartheta_i^2 = (\pi_{2i-1} + \pi_{2i}) / \pi_0$. -/
theorem starSqrtRatio_sq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) : (starSqrtRatio π i) ^ 2 = (π (bladeLeft i) + π (bladeRight i)) / π 0 := by
  rw [starSqrtRatio_def]
  exact Real.sq_sqrt (div_nonneg (add_nonneg (hπ.nonneg _) (hπ.nonneg _)) (hπ.nonneg 0))

/-- Product identity $\vartheta_i \sqrt{\pi_0} = \sqrt{\pi_{2i-1} + \pi_{2i}}$. -/
theorem starSqrtRatio_mul_sqrt_center {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) :
    starSqrtRatio π i * Real.sqrt (π 0) = Real.sqrt (π (bladeLeft i) + π (bladeRight i)) := by
  rw [starSqrtRatio_def, ← Real.sqrt_mul (div_nonneg (add_nonneg (hπ.nonneg _) (hπ.nonneg _))
    (hπ.nonneg 0)), div_mul_cancel₀ _ (hπ.ne_zero 0)]

/-- Balanced spoke-rate condition (`eq:20181010391c`):
$q_{0, 2i-1} / \pi_{2i-1} = q_{0, 2i} / \pi_{2i}$ for all blades $i$. -/
def HasBalancedSpokeRatios {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  ∀ i : Fin m, q 0 (bladeLeft i) / π (bladeLeft i) = q 0 (bladeRight i) / π (bladeRight i)

/-- Unfolding lemma for `HasBalancedSpokeRatios`. -/
theorem hasBalancedSpokeRatios_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    HasBalancedSpokeRatios π q ↔
      ∀ i : Fin m, q 0 (bladeLeft i) / π (bladeLeft i) =
        q 0 (bladeRight i) / π (bladeRight i) := Iff.rfl

/-- Common spoke rate $\mu_i = q_{0, 2i-1} / \pi_{2i-1}$ on blade $i$. -/
noncomputable def spokeRate {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) : ℝ :=
  q 0 (bladeLeft i) / π (bladeLeft i)

/-- Definitional formula for `spokeRate`. -/
theorem spokeRate_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) :
    spokeRate π q i = q 0 (bladeLeft i) / π (bladeLeft i) := by rfl

/-- Left spoke weight recovery: $q_{0, 2i-1} = \mu_i \pi_{2i-1}$. -/
theorem q_zero_bladeLeft_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) :
    q 0 (bladeLeft i) = spokeRate π q i * π (bladeLeft i) := by
  rw [spokeRate_def, div_mul_cancel₀ _ (hπ.ne_zero _)]

/-- Right spoke weight recovery under `HasBalancedSpokeRatios`:
$q_{0, 2i} = \mu_i \pi_{2i}$. -/
theorem q_zero_bladeRight_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hbal : HasBalancedSpokeRatios π q)
    (i : Fin m) : q 0 (bladeRight i) = spokeRate π q i * π (bladeRight i) := by
  rw [spokeRate_def, (hasBalancedSpokeRatios_def π q).mp hbal i, div_mul_cancel₀ _ (hπ.ne_zero _)]

/-- Edge weight matrix $\widetilde{q}$ on `starGraph m` with $\widetilde{q}_{0,i} = \mu_i
\widetilde{\pi}_i$. -/
def starWeightMatrix {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun u v ↦
    Fin.cases (Fin.cases 0 (fun j ↦ μ j * πStar j.succ) v)
      (fun i ↦ Fin.cases (μ i * πStar i.succ) (fun _ ↦ 0) v) u

/-- Definitional formula for `starWeightMatrix`. -/
theorem starWeightMatrix_def {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ) :
    starWeightMatrix πStar μ = Matrix.of fun u v ↦
      Fin.cases (Fin.cases 0 (fun j ↦ μ j * πStar j.succ) v)
        (fun i ↦ Fin.cases (μ i * πStar i.succ) (fun _ ↦ 0) v) u := by rfl

@[simp, grind =]
theorem starWeightMatrix_zero_zero {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ) :
    starWeightMatrix πStar μ 0 0 = 0 := by rfl

@[simp, grind =]
theorem starWeightMatrix_zero_succ {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ)
    (j : Fin m) : starWeightMatrix πStar μ 0 j.succ = μ j * πStar j.succ := by rfl

@[simp, grind =]
theorem starWeightMatrix_succ_zero {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ)
    (i : Fin m) : starWeightMatrix πStar μ i.succ 0 = μ i * πStar i.succ := by rfl

@[simp, grind =]
theorem starWeightMatrix_succ_succ {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ)
    (i j : Fin m) : starWeightMatrix πStar μ i.succ j.succ = 0 := by rfl

/-- `starWeightMatrix πStar μ` is always symmetric. -/
theorem isSymm_starWeightMatrix {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ) :
    (starWeightMatrix πStar μ).IsSymm := by
  ext u v; refine Fin.cases ?_ (fun i ↦ ?_) u <;> refine Fin.cases ?_ (fun j ↦ ?_) v <;>
    simp [starWeightMatrix_def]

/-- `starWeightMatrix πStar μ` vanishes off the edges of `starGraph m`. -/
theorem starWeightMatrix_zero_of_not_adj {m : ℕ} (πStar : Fin (m + 1) → ℝ) (μ : Fin m → ℝ)
    {u v : Fin (m + 1)} (h : ¬ (starGraph m).Adj u v) :
    starWeightMatrix πStar μ u v = 0 := by
  rw [starGraph_adj_iff] at h
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
  · exact starWeightMatrix_zero_zero πStar μ
  · exact absurd (Or.inl ⟨rfl, Fin.succ_ne_zero j⟩) h
  · exact absurd (Or.inr ⟨rfl, Fin.succ_ne_zero i⟩) h
  · exact starWeightMatrix_succ_succ πStar μ i j

/-- Friendship graph weight matrix parameterized by blade friend weights $q_{\mathrm{friend}, i}$
and balanced spoke rates $\mu_i$: $q_{0, 2i-1} = \mu_i \pi_{2i-1}$, $q_{0, 2i} = \mu_i \pi_{2i}$,
and $q_{2i-1, 2i} = q_{\mathrm{friend}, i}$. -/
def balancedFriendshipWeights {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun u v ↦
    if hu : u = 0 then
      if hv : v = 0 then 0 else μ ⟨(v.val - 1) / 2, by
        have : 0 < v.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv)
        omega⟩ * π v
    else if v = 0 then μ ⟨(u.val - 1) / 2, by
      have : 0 < u.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu)
      omega⟩ * π u
    else if u ≠ v ∧ (u.val - 1) / 2 = (v.val - 1) / 2 then
      qFriend ⟨(u.val - 1) / 2, by
        have : 0 < u.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu)
        omega⟩
    else 0

/-- Definitional formula for `balancedFriendshipWeights`. -/
theorem balancedFriendshipWeights_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) :
    balancedFriendshipWeights π qFriend μ = Matrix.of fun u v ↦
      if hu : u = 0 then
        if hv : v = 0 then 0 else μ ⟨(v.val - 1) / 2, by
          have : 0 < v.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv)
          omega⟩ * π v
      else if v = 0 then μ ⟨(u.val - 1) / 2, by
        have : 0 < u.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu)
        omega⟩ * π u
      else if u ≠ v ∧ (u.val - 1) / 2 = (v.val - 1) / 2 then
        qFriend ⟨(u.val - 1) / 2, by
          have : 0 < u.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu)
          omega⟩
      else 0 := by rfl

/-- `balancedFriendshipWeights` is symmetric. -/
theorem isSymm_balancedFriendshipWeights {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) : (balancedFriendshipWeights π qFriend μ).IsSymm := by
  ext u v
  simp only [transpose_apply, balancedFriendshipWeights_def, of_apply]
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp only [hu, hv, ↓reduceIte, ↓reduceDIte]
    split_ifs with h1 h2 h2
    · exact congrArg qFriend (Fin.ext (by dsimp; omega))
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · rfl

@[simp, grind =]
theorem balancedFriendshipWeights_zero_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) : balancedFriendshipWeights π qFriend μ 0 0 = 0 := by
  simp [balancedFriendshipWeights_def]

@[simp, grind =]
theorem balancedFriendshipWeights_zero_bladeLeft {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    balancedFriendshipWeights π qFriend μ 0 (bladeLeft i) = μ i * π (bladeLeft i) := by
  simp only [balancedFriendshipWeights_def, of_apply, ↓reduceDIte, bladeLeft_ne_zero, bladeLeft_val]
  congr 2; exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem balancedFriendshipWeights_zero_bladeRight {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    balancedFriendshipWeights π qFriend μ 0 (bladeRight i) = μ i * π (bladeRight i) := by
  simp only [balancedFriendshipWeights_def, of_apply, ↓reduceDIte, bladeRight_ne_zero,
    bladeRight_val]
  congr 2; exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem balancedFriendshipWeights_bladeLeft_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    balancedFriendshipWeights π qFriend μ (bladeLeft i) 0 = μ i * π (bladeLeft i) := by
  rw [← transpose_apply (balancedFriendshipWeights π qFriend μ) 0 (bladeLeft i),
    (isSymm_balancedFriendshipWeights π qFriend μ).eq,
    balancedFriendshipWeights_zero_bladeLeft]

@[simp, grind =]
theorem balancedFriendshipWeights_bladeRight_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    balancedFriendshipWeights π qFriend μ (bladeRight i) 0 = μ i * π (bladeRight i) := by
  rw [← transpose_apply (balancedFriendshipWeights π qFriend μ) 0 (bladeRight i),
    (isSymm_balancedFriendshipWeights π qFriend μ).eq,
    balancedFriendshipWeights_zero_bladeRight]

@[simp, grind =]
theorem balancedFriendshipWeights_bladeLeft_bladeRight {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    balancedFriendshipWeights π qFriend μ (bladeLeft i) (bladeRight i) = qFriend i := by
  simp only [balancedFriendshipWeights_def, of_apply, bladeLeft_ne_zero, bladeRight_ne_zero,
    ↓reduceIte, ↓reduceDIte]
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨bladeLeft_ne_bladeRight i,
    by simp [bladeLeft_val, bladeRight_val]; omega⟩ hc)]
  exact congrArg qFriend (Fin.ext (by simp [bladeLeft_val]))

@[simp, grind =]
theorem balancedFriendshipWeights_bladeRight_bladeLeft {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    balancedFriendshipWeights π qFriend μ (bladeRight i) (bladeLeft i) = qFriend i := by
  rw [← transpose_apply (balancedFriendshipWeights π qFriend μ) (bladeLeft i) (bladeRight i),
    (isSymm_balancedFriendshipWeights π qFriend μ).eq,
    balancedFriendshipWeights_bladeLeft_bladeRight]

/-- `balancedFriendshipWeights` vanishes off the edges of `friendshipGraph m`. -/
theorem balancedFriendshipWeights_zero_of_not_adj {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) {u v : Fin (2 * m + 1)} (h : ¬ (friendshipGraph m).Adj u v) :
    balancedFriendshipWeights π qFriend μ u v = 0 := by
  rw [friendshipGraph_adj_iff] at h
  rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;>
    rcases eq_center_or_bladeLeft_or_bladeRight v with rfl | ⟨⟨j, rfl⟩ | ⟨j, rfl⟩⟩
  · exact balancedFriendshipWeights_zero_zero π qFriend μ
  · exact absurd (Or.inl (isSpokeEdge_center_bladeLeft j)) h
  · exact absurd (Or.inl (isSpokeEdge_center_bladeRight j)) h
  · exact absurd (Or.inl (isSpokeEdge_symm (isSpokeEdge_center_bladeLeft i))) h
  · simp only [balancedFriendshipWeights_def, of_apply, bladeLeft_ne_zero, ↓reduceIte,
      ↓reduceDIte, bladeLeft_val]
    exact ite_eq_right_iff.mpr fun hc ↦
      absurd (congrArg bladeLeft (Fin.ext (by have := hc.2; omega))) hc.1
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (isFriendEdge_bladeLeft_bladeRight i)) h
    · simp only [balancedFriendshipWeights_def, of_apply, bladeLeft_ne_zero, bladeRight_ne_zero,
        ↓reduceIte, ↓reduceDIte, bladeLeft_val, bladeRight_val]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd (Fin.ext (by have := hc.2; omega)) hij
  · exact absurd (Or.inl (isSpokeEdge_symm (isSpokeEdge_center_bladeRight i))) h
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (isFriendEdge_bladeRight_bladeLeft i)) h
    · simp only [balancedFriendshipWeights_def, of_apply, bladeRight_ne_zero, bladeLeft_ne_zero,
        ↓reduceIte, ↓reduceDIte, bladeRight_val, bladeLeft_val]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd (Fin.ext (by have := hc.2; omega)) hij
  · simp only [balancedFriendshipWeights_def, of_apply, bladeRight_ne_zero, ↓reduceIte,
      ↓reduceDIte, bladeRight_val]
    exact ite_eq_right_iff.mpr fun hc ↦
      absurd (congrArg bladeRight (Fin.ext (by have := hc.2; omega))) hc.1

/-- `balancedFriendshipWeights` satisfies `HasBalancedSpokeRatios`. -/
theorem hasBalancedSpokeRatios_balancedFriendshipWeights {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    HasBalancedSpokeRatios π (balancedFriendshipWeights π qFriend μ) :=
  (hasBalancedSpokeRatios_def _ _).mpr fun i ↦ by
    rw [balancedFriendshipWeights_zero_bladeLeft, balancedFriendshipWeights_zero_bladeRight,
      mul_div_cancel_right₀ _ (hπ.ne_zero _), mul_div_cancel_right₀ _ (hπ.ne_zero _)]

/-- The `spokeRate` of `balancedFriendshipWeights π qFriend μ` is `μ`. -/
theorem spokeRate_balancedFriendshipWeights {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) (i : Fin m) :
    spokeRate π (balancedFriendshipWeights π qFriend μ) i = μ i := by
  rw [spokeRate_def, balancedFriendshipWeights_zero_bladeLeft,
    mul_div_cancel_right₀ _ (hπ.ne_zero _)]

/-- Any balanced friendship weight matrix supported on `friendshipGraph m` with given friend
weights `qFriend` coincides with `balancedFriendshipWeights π qFriend (spokeRate π q)`. -/
theorem eq_balancedFriendshipWeights_of_hasBalancedSpokeRatios {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (qFriend : Fin m → ℝ)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm) (hq_supp : ∀ u v, ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (hq_fr : ∀ i : Fin m, q (bladeLeft i) (bladeRight i) = qFriend i)
    (hbal : HasBalancedSpokeRatios π q) :
    q = balancedFriendshipWeights π qFriend (spokeRate π q) := by
  ext u v
  rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;>
    rcases eq_center_or_bladeLeft_or_bladeRight v with rfl | ⟨⟨j, rfl⟩ | ⟨j, rfl⟩⟩
  · rw [centerVertex_eq_zero, balancedFriendshipWeights_zero_zero,
      hq_supp 0 0 ((friendshipGraph m).loopless.irrefl 0)]
  · rw [centerVertex_eq_zero, balancedFriendshipWeights_zero_bladeLeft,
      ← q_zero_bladeLeft_eq hπ q j]
  · rw [centerVertex_eq_zero, balancedFriendshipWeights_zero_bladeRight,
      ← q_zero_bladeRight_eq hπ hbal j]
  · rw [centerVertex_eq_zero, balancedFriendshipWeights_bladeLeft_zero,
      hq_symm.apply 0 (bladeLeft i), ← q_zero_bladeLeft_eq hπ q i]
  · have hnadj : ¬ (friendshipGraph m).Adj (bladeLeft i) (bladeLeft j) := by
      rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
      · exact bladeLeft_ne_zero j h
      · exact bladeLeft_ne_bladeRight_of_all j i h
    rw [balancedFriendshipWeights_zero_of_not_adj _ _ _ hnadj, hq_supp _ _ hnadj]
  · by_cases hij : i = j
    · subst hij; rw [balancedFriendshipWeights_bladeLeft_bladeRight, hq_fr i]
    · have hnadj : ¬ (friendshipGraph m).Adj (bladeLeft i) (bladeRight j) := by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
        · exact bladeRight_ne_zero j h
        · exact hij (bladeRight_injective m h.symm)
      rw [balancedFriendshipWeights_zero_of_not_adj _ _ _ hnadj, hq_supp _ _ hnadj]
  · rw [centerVertex_eq_zero, balancedFriendshipWeights_bladeRight_zero,
      hq_symm.apply 0 (bladeRight i), ← q_zero_bladeRight_eq hπ hbal i]
  · by_cases hij : i = j
    · subst hij
      rw [balancedFriendshipWeights_bladeRight_bladeLeft, ← hq_symm.apply, hq_fr i]
    · have hnadj : ¬ (friendshipGraph m).Adj (bladeRight i) (bladeLeft j) := by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
        · exact bladeLeft_ne_zero j h
        · exact hij (bladeLeft_injective m h.symm)
      rw [balancedFriendshipWeights_zero_of_not_adj _ _ _ hnadj, hq_supp _ _ hnadj]
  · have hnadj : ¬ (friendshipGraph m).Adj (bladeRight i) (bladeRight j) := by
      rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
      · exact bladeRight_ne_zero j h
      · exact bladeRight_ne_bladeLeft_of_all j i h
    rw [balancedFriendshipWeights_zero_of_not_adj _ _ _ hnadj, hq_supp _ _ hnadj]

private theorem sum_filter_ne_zero_balanced {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) :
    (∑ k with k ≠ (0 : Fin (2 * m + 1)), balancedFriendshipWeights π qFriend μ 0 k) =
      ∑ i : Fin m, μ i * (π (bladeLeft i) + π (bladeRight i)) := by
  rw [Finset.sum_filter, sum_fin_two_mul_add_one]
  simp only [centerVertex_eq_zero, ne_eq, not_true_eq_false, ↓reduceIte, bladeLeft_ne_zero,
    not_false_eq_true, balancedFriendshipWeights_zero_bladeLeft, bladeRight_ne_zero,
    balancedFriendshipWeights_zero_bladeRight, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem sum_filter_ne_bladeLeft_balanced {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    (∑ k with k ≠ bladeLeft i, balancedFriendshipWeights π qFriend μ (bladeLeft i) k) =
      μ i * π (bladeLeft i) + qFriend i := by
  rw [Finset.sum_filter, sum_fin_two_mul_add_one]
  change (if (0 : Fin (2 * m + 1)) ≠ bladeLeft i then
      balancedFriendshipWeights π qFriend μ (bladeLeft i) 0 else 0) + _ = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bladeLeft_ne_zero i).symm h),
    balancedFriendshipWeights_bladeLeft_zero, add_right_inj, Finset.sum_eq_single i]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (bladeRight_ne_bladeLeft_of_all i i) h),
      zero_add, balancedFriendshipWeights_bladeLeft_bladeRight]
  · intro j _ hji
    have h1 : ¬ (friendshipGraph m).Adj (bladeLeft i) (bladeLeft j) := by
      rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
      · exact bladeLeft_ne_zero j h
      · exact bladeLeft_ne_bladeRight_of_all j i h
    have h2 : ¬ (friendshipGraph m).Adj (bladeLeft i) (bladeRight j) := by
      rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
      · exact bladeRight_ne_zero j h
      · exact hji (bladeRight_injective m h)
    rw [balancedFriendshipWeights_zero_of_not_adj _ _ _ h1,
      balancedFriendshipWeights_zero_of_not_adj _ _ _ h2, ite_self, ite_self, add_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem sum_filter_ne_bladeRight_balanced {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend μ : Fin m → ℝ) (i : Fin m) :
    (∑ k with k ≠ bladeRight i, balancedFriendshipWeights π qFriend μ (bladeRight i) k) =
      μ i * π (bladeRight i) + qFriend i := by
  rw [Finset.sum_filter, sum_fin_two_mul_add_one]
  change (if (0 : Fin (2 * m + 1)) ≠ bladeRight i then
      balancedFriendshipWeights π qFriend μ (bladeRight i) 0 else 0) + _ = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bladeRight_ne_zero i).symm h),
    balancedFriendshipWeights_bladeRight_zero, add_right_inj, Finset.sum_eq_single i]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bladeLeft_ne_bladeRight_of_all i i) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), add_zero,
      balancedFriendshipWeights_bladeRight_bladeLeft]
  · intro j _ hji
    have h1 : ¬ (friendshipGraph m).Adj (bladeRight i) (bladeLeft j) := by
      rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
      · exact bladeLeft_ne_zero j h
      · exact hji (bladeLeft_injective m h)
    have h2 : ¬ (friendshipGraph m).Adj (bladeRight i) (bladeRight j) := by
      rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
      · exact bladeRight_ne_zero j h
      · exact bladeRight_ne_bladeLeft_of_all j i h
    rw [balancedFriendshipWeights_zero_of_not_adj _ _ _ h1,
      balancedFriendshipWeights_zero_of_not_adj _ _ _ h2, ite_self, ite_self, add_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Feasibility characterization for `balancedFriendshipWeights π qFriend μ` when $\pi > 0$:
`IsFeasibleGivenFriends` holds iff $0 \le q_{\mathrm{friend}, i}$, $0 \le \mu_i$,
$\mu_i + q_{\mathrm{friend}, i} / \pi_{2i-1} \le 1$,
$\mu_i + q_{\mathrm{friend}, i} / \pi_{2i} \le 1$, and
$\sum_i \mu_i \vartheta_i^2 \le 1$. -/
theorem isFeasibleGivenFriends_balancedFriendshipWeights_iff {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    IsFeasibleGivenFriends π qFriend (balancedFriendshipWeights π qFriend μ) ↔
      (∀ i : Fin m, 0 ≤ qFriend i) ∧ (∀ i : Fin m, 0 ≤ μ i) ∧
        (∀ i : Fin m, μ i + qFriend i / π (bladeLeft i) ≤ 1) ∧
        (∀ i : Fin m, μ i + qFriend i / π (bladeRight i) ≤ 1) ∧
        ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2 ≤ 1 := by
  let q := balancedFriendshipWeights π qFriend μ
  have hsum0 : (∑ k with k ≠ (0 : Fin (2 * m + 1)), q 0 k) ≤ π 0 ↔
      ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2 ≤ 1 := by
    dsimp [q]
    rw [sum_filter_ne_zero_balanced]
    have heq : (∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) =
        (∑ i : Fin m, μ i * (π (bladeLeft i) + π (bladeRight i))) / π 0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [starSqrtRatio_sq hπ i, mul_div_assoc']
    rw [heq, div_le_one (hπ.pos 0)]
  have hsumL : ∀ i : Fin m, (∑ k with k ≠ bladeLeft i, q (bladeLeft i) k) ≤ π (bladeLeft i) ↔
      μ i + qFriend i / π (bladeLeft i) ≤ 1 := fun i ↦ by
    dsimp [q]
    rw [sum_filter_ne_bladeLeft_balanced, ← div_le_one (hπ.pos (bladeLeft i)), add_div,
      mul_div_cancel_right₀ _ (hπ.ne_zero _)]
  have hsumR : ∀ i : Fin m, (∑ k with k ≠ bladeRight i, q (bladeRight i) k) ≤ π (bladeRight i) ↔
      μ i + qFriend i / π (bladeRight i) ≤ 1 := fun i ↦ by
    dsimp [q]
    rw [sum_filter_ne_bladeRight_balanced, ← div_le_one (hπ.pos (bladeRight i)), add_div,
      mul_div_cancel_right₀ _ (hπ.ne_zero _)]
  rw [isFeasibleGivenFriends_def]
  constructor
  · rintro ⟨hq, hfr⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ (hsumL i).mp (hq.sum_le_pi (bladeLeft i)),
      fun i ↦ (hsumR i).mp (hq.sum_le_pi (bladeRight i)), hsum0.mp (hq.sum_le_pi 0)⟩
    · simpa [q] using hq.nonneg (bladeLeft i) (bladeRight i)
    · have h0 := hq.nonneg 0 (bladeLeft i)
      rw [balancedFriendshipWeights_zero_bladeLeft] at h0
      exact nonneg_of_mul_nonneg_left h0 (hπ.pos _)
  · rintro ⟨hqf, hμ, hL, hR, h0⟩
    refine ⟨⟨isSymm_balancedFriendshipWeights π qFriend μ, ?_,
      fun u v ↦ balancedFriendshipWeights_zero_of_not_adj π qFriend μ, ?_⟩, fun i ↦
        balancedFriendshipWeights_bladeLeft_bladeRight π qFriend μ i⟩
    · intro u v
      by_cases hadj : (friendshipGraph m).Adj u v
      · rw [friendshipGraph_adj_iff, isSpokeEdge_def, isFriendEdge_def] at hadj
        rcases hadj with (⟨rfl, hv⟩ | ⟨rfl, hu⟩) | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rcases eq_center_or_bladeLeft_or_bladeRight v with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
          · exact (hv rfl).elim
          · rw [balancedFriendshipWeights_zero_bladeLeft]; exact mul_nonneg (hμ i) (hπ.nonneg _)
          · rw [balancedFriendshipWeights_zero_bladeRight]; exact mul_nonneg (hμ i) (hπ.nonneg _)
        · rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
          · exact (hu rfl).elim
          · rw [balancedFriendshipWeights_bladeLeft_zero]; exact mul_nonneg (hμ i) (hπ.nonneg _)
          · rw [balancedFriendshipWeights_bladeRight_zero]; exact mul_nonneg (hμ i) (hπ.nonneg _)
        · rw [balancedFriendshipWeights_bladeLeft_bladeRight]; exact hqf i
        · rw [balancedFriendshipWeights_bladeRight_bladeLeft]; exact hqf i
      · rw [balancedFriendshipWeights_zero_of_not_adj π qFriend μ hadj]
    · intro u
      rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
      · exact hsum0.mpr h0
      · exact (hsumL i).mpr (hL i)
      · exact (hsumR i).mpr (hR i)

/-- The single blade eigenvalue $\overline{s}_i = 1 - \mu_i - q_{2i-1, 2i}
(\pi_{2i-1} + \pi_{2i}) / (\pi_{2i-1} \pi_{2i})$ (`eq:20181013903`). -/
noncomputable def friendEigenvalue {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) : ℝ :=
  1 - spokeRate π q i -
    q (bladeLeft i) (bladeRight i) * (π (bladeLeft i) + π (bladeRight i)) /
      (π (bladeLeft i) * π (bladeRight i))

/-- Definitional formula for `friendEigenvalue`. -/
theorem friendEigenvalue_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) :
    friendEigenvalue π q i = 1 - spokeRate π q i -
      q (bladeLeft i) (bladeRight i) * (π (bladeLeft i) + π (bladeRight i)) /
        (π (bladeLeft i) * π (bladeRight i)) := by rfl

@[simp, grind =]
theorem friendEigenvalue_balancedFriendshipWeights {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) (i : Fin m) :
    friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i =
      1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
        (π (bladeLeft i) * π (bladeRight i)) := by
  rw [friendEigenvalue_def, spokeRate_balancedFriendshipWeights hπ,
    balancedFriendshipWeights_bladeLeft_bladeRight]

/-- Star difference basis vector $v_i^* = \vartheta_i e_0 - e_i \in \mathbb{R}^{m+1}$
(`eq:Eq201808108358`). -/
noncomputable def vStar {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) : Fin (m + 1) → ℝ :=
  starSqrtRatio π i • Pi.single (0 : Fin (m + 1)) 1 - Pi.single i.succ 1

/-- Definitional formula for `vStar`. -/
theorem vStar_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    vStar π i = starSqrtRatio π i • Pi.single (0 : Fin (m + 1)) 1 - Pi.single i.succ 1 := by rfl

@[simp, grind =]
theorem vStar_apply_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    vStar π i 0 = starSqrtRatio π i := by
  simp [vStar_def, (Fin.succ_ne_zero i).symm]

@[simp, grind =]
theorem vStar_apply_succ {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i j : Fin m) :
    vStar π i j.succ = if i = j then -1 else 0 := by
  rw [vStar_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
  simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_sub, Fin.succ_inj, eq_comm]
  split_ifs <;> simp

/-- The vectors `{vStar π i | i : Fin m}` are linearly independent in `Fin (m + 1) → ℝ`. -/
theorem vStar_linearIndependent {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    LinearIndependent ℝ (vStar π) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrFun hc j.succ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vStar_apply_succ,
    mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
  linarith

/-- Rank-one decomposition of the symmetrized star transition matrix $\widehat{P}_0$
(`eq:Eq201808108358`):
`symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ)` equals
$I - \sum_{i=1}^m \mu_i (\vartheta_i e_0 - e_i)(\vartheta_i e_0 - e_i)^T$. -/
theorem symmTransition_star_eq_one_sub_sum {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (μ : Fin m → ℝ) :
    symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) =
      1 - ∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i) := by
  let πS := starEquilibria π
  let qS := starWeightMatrix πS μ
  have hπS : IsPositiveDist πS := isPositiveDist_starEquilibria hπ
  rw [symmTransition_def]
  ext u v
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, diagInvSqrtPi_def,
    diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_zero, Finset.sum_ite_eq', Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i ↦ ?_) u <;> refine Fin.cases ?_ (fun j ↦ ?_) v
  · simp only [↓reduceIte, sub_right_inj, symmLaplacian_apply_self, starEquilibria_zero,
      vStar_apply_zero]
    have hsum : (∑ k with k ≠ (0 : Fin (m + 1)), qS 0 k) =
        ∑ i : Fin m, μ i * (π (bladeLeft i) + π (bladeRight i)) := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp [qS, πS]
    change ((Real.sqrt (π 0))⁻¹ * (∑ k with k ≠ (0 : Fin (m + 1)), qS 0 k)) *
        (Real.sqrt (π 0))⁻¹ = _
    rw [hsum, mul_assoc, mul_comm _ (Real.sqrt (π 0))⁻¹, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (hπ.nonneg 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq, starSqrtRatio_sq hπ i]
    have h0 := hπ.ne_zero 0
    field_simp
  · simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, sub_right_inj,
      symmLaplacian_apply_of_ne _ (Fin.succ_ne_zero j).symm,
      vStar_apply_zero, vStar_apply_succ]
    change (Real.sqrt (π 0))⁻¹ * (-(qS 0 j.succ)) * (Real.sqrt (πS j.succ))⁻¹ = _
    rw [Finset.sum_eq_single j]
    · simp only [qS, starWeightMatrix_zero_succ, πS, starEquilibria_succ, ↓reduceIte,
        mul_neg, mul_one]
      have hsq : Real.sqrt (π (bladeLeft j) + π (bladeRight j)) =
          starSqrtRatio π j * Real.sqrt (π 0) := (starSqrtRatio_mul_sqrt_center hπ j).symm
      have hs0 := hπ.sqrt_ne_zero 0
      have hratio := starSqrtRatio_ne_zero hπ j
      have h0 := hπ.ne_zero 0
      rw [hsq]
      field_simp
      rw [starSqrtRatio_sq hπ j, Real.sq_sqrt (hπ.nonneg 0)]
      field_simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp only [Fin.succ_ne_zero, ↓reduceIte, sub_right_inj,
      symmLaplacian_apply_of_ne _ (Fin.succ_ne_zero i), vStar_apply_zero, vStar_apply_succ]
    change (Real.sqrt (πS i.succ))⁻¹ * (-(qS i.succ 0)) * (Real.sqrt (π 0))⁻¹ = _
    rw [Finset.sum_eq_single i]
    · simp only [qS, starWeightMatrix_succ_zero, πS, starEquilibria_succ, ↓reduceIte, mul_neg]
      have hsq : Real.sqrt (π (bladeLeft i) + π (bladeRight i)) =
          starSqrtRatio π i * Real.sqrt (π 0) := (starSqrtRatio_mul_sqrt_center hπ i).symm
      have hs0 := hπ.sqrt_ne_zero 0
      have hratio := starSqrtRatio_ne_zero hπ i
      have h0 := hπ.ne_zero 0
      rw [hsq]
      field_simp
      rw [starSqrtRatio_sq hπ i, Real.sq_sqrt (hπ.nonneg 0)]
      field_simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_right_inj, symmLaplacian_apply_self, vStar_apply_succ]
      change (Real.sqrt (πS i.succ))⁻¹ * (∑ k with k ≠ i.succ, qS i.succ k) *
          (Real.sqrt (πS i.succ))⁻¹ = _
      have hsum : (∑ k with k ≠ i.succ, qS i.succ k) = μ i * πS i.succ := by
        rw [Finset.sum_filter, Fin.sum_univ_succ]
        simp [qS, (Fin.succ_ne_zero i).symm]
      rw [hsum, mul_assoc, mul_comm _ (Real.sqrt (πS i.succ))⁻¹, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hπS.nonneg i.succ)]
      have hne := hπS.ne_zero i.succ
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
        field_simp
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      simp only [hij', ↓reduceIte, symmLaplacian_apply_of_ne _ hij', starWeightMatrix_succ_succ,
        neg_zero, mul_zero, zero_mul, sub_zero, vStar_apply_succ]
      rw [zero_sub, eq_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-! ### Lifting Matrix $\Lambda$ and Eigenstructure Lemma (Appendix A) -/

/-- Lifting matrix $\Lambda \in \mathbb{R}^{(2m+1) \times (m+1)}$ with $\Lambda_{0,0} = 1$,
$\Lambda_{2i-1, i} = \Lambda_{2i, i} = 1$, and $0$ elsewhere. -/
def liftMat (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun u v ↦ if (u.val + 1) / 2 = v.val then 1 else 0

/-- Definitional formula for `liftMat`. -/
theorem liftMat_def (m : ℕ) :
    liftMat m = Matrix.of fun u v ↦ if (u.val + 1) / 2 = v.val then 1 else 0 := by rfl

@[simp, grind =]
theorem liftMat_apply (m : ℕ) (u : Fin (2 * m + 1)) (v : Fin (m + 1)) :
    liftMat m u v = if (u.val + 1) / 2 = v.val then 1 else 0 := by rfl

@[simp, grind =]
theorem liftMat_mulVec_zero {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (liftMat m *ᵥ v) 0 = v 0 := by
  simp only [mulVec, dotProduct, liftMat_apply, Fin.val_zero, zero_add]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro j _ hj
    have hj0 : (1 : ℕ) / 2 ≠ j.val := by
      intro h; apply hj; exact Fin.ext (by dsimp at h ⊢; omega)
    simp [hj0]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

@[simp, grind =]
theorem liftMat_mulVec_bladeLeft {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin m) :
    (liftMat m *ᵥ v) (bladeLeft i) = v i.succ := by
  simp only [mulVec, dotProduct, liftMat_apply, bladeLeft_val]
  rw [Finset.sum_eq_single i.succ]
  · have h : (2 * i.val + 1 + 1) / 2 = i.succ.val := by simp; omega
    simp [h]
  · intro j _ hj
    have hj' : (2 * i.val + 1 + 1) / 2 ≠ j.val := by
      intro h; apply hj; exact Fin.ext (by simp; omega)
    simp [hj']
  · intro hi; exact absurd (Finset.mem_univ i.succ) hi

@[simp, grind =]
theorem liftMat_mulVec_bladeRight {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin m) :
    (liftMat m *ᵥ v) (bladeRight i) = v i.succ := by
  simp only [mulVec, dotProduct, liftMat_apply, bladeRight_val]
  rw [Finset.sum_eq_single i.succ]
  · have h : (2 * i.val + 2 + 1) / 2 = i.succ.val := by simp; omega
    simp [h]
  · intro j _ hj
    have hj' : (2 * i.val + 2 + 1) / 2 ≠ j.val := by
      intro h; apply hj; exact Fin.ext (by simp; omega)
    simp [hj']
  · intro hi; exact absurd (Finset.mem_univ i.succ) hi

/-- `liftMat m *ᵥ ·` is injective (`rank(Λ) = m + 1`). -/
theorem liftMat_mulVec_injective (m : ℕ) : Function.Injective (fun v ↦ liftMat m *ᵥ v) := by
  intro v₁ v₂ h
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa using congrFun h 0
  · simpa using congrFun h (bladeLeft i)

/-- Matrix intertwining identity $\Lambda P_S = P \Lambda$ (`eq:20181009332`) for any balanced
symmetric friendship-supported weights `q`. -/
theorem liftMat_mul_starTransition_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm) (hq_supp : ∀ u v, ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (hbal : HasBalancedSpokeRatios π q) :
    liftMat m * transitionMatrix (starEquilibria π)
        (starWeightMatrix (starEquilibria π) (spokeRate π q)) =
      transitionMatrix π q * liftMat m := by
  let πS := starEquilibria π
  let qS := starWeightMatrix πS (spokeRate π q)
  have hPS_col : ∀ u : Fin (2 * m + 1), ∀ j : Fin (m + 1),
      (liftMat m * transitionMatrix πS qS) u j =
        transitionMatrix πS qS ⟨(u.val + 1) / 2, by omega⟩ j := fun u j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(u.val + 1) / 2, by omega⟩]
    · simp [liftMat_apply]
    · intro k _ hk
      have hne : (u.val + 1) / 2 ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
      simp [liftMat_apply, hne]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hPL_0 : ∀ u : Fin (2 * m + 1),
      (transitionMatrix π q * liftMat m) u 0 = transitionMatrix π q u 0 := fun u ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [liftMat_apply]
    · intro k _ hk
      rcases eq_center_or_bladeLeft_or_bladeRight k with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
      · exact (hk rfl).elim
      · have hne : (2 * i.val + 1 + 1) / 2 ≠ 0 := by omega
        simp [liftMat_apply, bladeLeft_val, hne]
      · have hne : (2 * i.val + 2 + 1) / 2 ≠ 0 := by omega
        simp [liftMat_apply, bladeRight_val, hne]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hPL_succ : ∀ u : Fin (2 * m + 1), ∀ j : Fin m,
      (transitionMatrix π q * liftMat m) u j.succ =
        transitionMatrix π q u (bladeLeft j) + transitionMatrix π q u (bladeRight j) :=
    fun u j ↦ by
    rw [Matrix.mul_apply, sum_fin_two_mul_add_one]
    have h0 : (liftMat m) (centerVertex m) j.succ = 0 := by
      simp [centerVertex_eq_zero, liftMat_apply]
    rw [h0, mul_zero, zero_add, Finset.sum_eq_single j]
    · have hL : liftMat m (bladeLeft j) j.succ = 1 := by
        rw [liftMat_apply, ite_eq_left_iff.mpr (fun h ↦ by
          exfalso; apply h; simp [bladeLeft_val]; omega)]
      have hR : liftMat m (bladeRight j) j.succ = 1 := by
        rw [liftMat_apply, ite_eq_left_iff.mpr (fun h ↦ by
          exfalso; apply h; simp [bladeRight_val]; omega)]
      rw [hL, hR, mul_one, mul_one]
    · intro k _ hkj
      have hL : liftMat m (bladeLeft k) j.succ = 0 := by
        rw [liftMat_apply, ite_eq_right_iff.mpr (fun h ↦ by
          exfalso; apply hkj; exact Fin.ext (by simp [bladeLeft_val] at h; omega))]
      have hR : liftMat m (bladeRight k) j.succ = 0 := by
        rw [liftMat_apply, ite_eq_right_iff.mpr (fun h ↦ by
          exfalso; apply hkj; exact Fin.ext (by simp [bladeRight_val] at h; omega))]
      rw [hL, hR, mul_zero, mul_zero, add_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hqS_sum : (∑ k with k ≠ (0 : Fin (m + 1)), qS 0 k) =
      ∑ k with k ≠ (0 : Fin (2 * m + 1)), q 0 k := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, sum_fin_two_mul_add_one]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.succ_ne_zero, not_false_eq_true,
      qS, starWeightMatrix_zero_succ, πS, starEquilibria_succ, zero_add, centerVertex_eq_zero,
      bladeLeft_ne_zero, bladeRight_ne_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [q_zero_bladeLeft_eq hπ q i, q_zero_bladeRight_eq hπ hbal i, mul_add]
  ext u v
  rw [hPS_col u v]
  rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;>
    refine Fin.cases ?_ (fun j ↦ ?_) v
  · rw [centerVertex_eq_zero, hPL_0]
    have hidx : (⟨((0 : Fin (2 * m + 1)).val + 1) / 2, by omega⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hidx]
    simp only [transitionMatrix_apply_self, πS, starEquilibria_zero, hqS_sum]
  · rw [centerVertex_eq_zero, hPL_succ]
    have hidx : (⟨((0 : Fin (2 * m + 1)).val + 1) / 2, by omega⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hidx]
    simp only [transitionMatrix_apply_of_ne _ _ (Fin.succ_ne_zero j).symm,
      transitionMatrix_apply_of_ne _ _ (bladeLeft_ne_zero j).symm,
      transitionMatrix_apply_of_ne _ _ (bladeRight_ne_zero j).symm, qS,
      starWeightMatrix_zero_succ, πS, starEquilibria_zero, starEquilibria_succ]
    rw [q_zero_bladeLeft_eq hπ q j, q_zero_bladeRight_eq hπ hbal j, ← add_div, mul_add]
  · rw [hPL_0]
    have hidx : (⟨((bladeLeft i).val + 1) / 2, by omega⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp [bladeLeft_val]; omega)
    rw [hidx]
    simp only [transitionMatrix_apply_of_ne _ _ (Fin.succ_ne_zero i),
      transitionMatrix_apply_of_ne _ _ (bladeLeft_ne_zero i), qS,
      starWeightMatrix_succ_zero, πS, starEquilibria_succ]
    rw [mul_div_cancel_right₀ _ ((add_pos (hπ.pos _) (hπ.pos _)).ne'), hq_symm.apply, spokeRate_def]
  · rw [hPL_succ]
    have hidx : (⟨((bladeLeft i).val + 1) / 2, by omega⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp [bladeLeft_val]; omega)
    rw [hidx]
    by_cases hij : i = j
    · subst hij
      simp only [transitionMatrix_apply_self,
        transitionMatrix_apply_of_ne _ _ (bladeLeft_ne_bladeRight i)]
      have hsumS : (∑ k with k ≠ i.succ, qS i.succ k) = spokeRate π q i * πS i.succ := by
        rw [Finset.sum_filter, Finset.sum_eq_single 0]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.succ_ne_zero i).symm h)]
          simp [qS]
        · intro k _ hk0
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
          · exact (hk0 rfl).elim
          · simp [qS]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hsumL : (∑ k with k ≠ bladeLeft i, q (bladeLeft i) k) =
          q (bladeLeft i) 0 + q (bladeLeft i) (bladeRight i) := by
        rw [Finset.sum_filter, sum_fin_two_mul_add_one]
        change (if (0 : Fin (2 * m + 1)) ≠ bladeLeft i then q (bladeLeft i) 0 else 0) + _ = _
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bladeLeft_ne_zero i).symm h),
          add_right_inj, Finset.sum_eq_single i]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (bladeRight_ne_bladeLeft_of_all i i) h), zero_add]
        · intro k _ hki
          have h1 : q (bladeLeft i) (bladeLeft k) = 0 := hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
            · exact bladeLeft_ne_zero k h
            · exact bladeLeft_ne_bladeRight_of_all k i h)
          have h2 : q (bladeLeft i) (bladeRight k) = 0 := hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
            · exact bladeRight_ne_zero k h
            · exact hki (bladeRight_injective m h))
          rw [h1, h2, ite_self, ite_self, add_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsumS, mul_div_cancel_right₀ _ ((isPositiveDist_starEquilibria hπ).ne_zero i.succ),
        hsumL, add_div, hq_symm.apply 0 (bladeLeft i), q_zero_bladeLeft_eq hπ q i,
        mul_div_cancel_right₀ _ (hπ.ne_zero _)]
      ring
    · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      have h1 : transitionMatrix π q (bladeLeft i) (bladeLeft j) = 0 := by
        rw [transitionMatrix_apply_of_ne _ _ (fun h ↦ hij (bladeLeft_injective m h)),
          hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
            · exact bladeLeft_ne_zero j h
            · exact bladeLeft_ne_bladeRight_of_all j i h), zero_div]
      have h2 : transitionMatrix π q (bladeLeft i) (bladeRight j) = 0 := by
        rw [transitionMatrix_apply_of_ne _ _ (bladeLeft_ne_bladeRight_of_all i j),
          hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
            · exact bladeRight_ne_zero j h
            · exact hij (bladeRight_injective m h.symm)), zero_div]
      rw [h1, h2, add_zero, transitionMatrix_apply_of_ne _ _ hij',
        show qS i.succ j.succ = 0 from starWeightMatrix_succ_succ _ _ i j, zero_div]
  · rw [hPL_0]
    have hidx : (⟨((bladeRight i).val + 1) / 2, by omega⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp [bladeRight_val]; omega)
    rw [hidx]
    simp only [transitionMatrix_apply_of_ne _ _ (Fin.succ_ne_zero i),
      transitionMatrix_apply_of_ne _ _ (bladeRight_ne_zero i), qS,
      starWeightMatrix_succ_zero, πS, starEquilibria_succ]
    rw [mul_div_cancel_right₀ _ ((add_pos (hπ.pos _) (hπ.pos _)).ne'), hq_symm.apply,
      q_zero_bladeRight_eq hπ hbal i, mul_div_cancel_right₀ _ (hπ.ne_zero _)]
  · rw [hPL_succ]
    have hidx : (⟨((bladeRight i).val + 1) / 2, by omega⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp [bladeRight_val]; omega)
    rw [hidx]
    by_cases hij : i = j
    · subst hij
      simp only [transitionMatrix_apply_self,
        transitionMatrix_apply_of_ne _ _ (bladeLeft_ne_bladeRight i).symm]
      have hsumS : (∑ k with k ≠ i.succ, qS i.succ k) = spokeRate π q i * πS i.succ := by
        rw [Finset.sum_filter, Finset.sum_eq_single 0]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.succ_ne_zero i).symm h)]
          simp [qS]
        · intro k _ hk0
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
          · exact (hk0 rfl).elim
          · simp [qS]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hsumR : (∑ k with k ≠ bladeRight i, q (bladeRight i) k) =
          q (bladeRight i) 0 + q (bladeRight i) (bladeLeft i) := by
        rw [Finset.sum_filter, sum_fin_two_mul_add_one]
        change (if (0 : Fin (2 * m + 1)) ≠ bladeRight i then q (bladeRight i) 0 else 0) + _ = _
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bladeRight_ne_zero i).symm h),
          add_right_inj, Finset.sum_eq_single i]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bladeLeft_ne_bladeRight_of_all i i) h),
            ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), add_zero]
        · intro k _ hki
          have h1 : q (bladeRight i) (bladeLeft k) = 0 := hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
            · exact bladeLeft_ne_zero k h
            · exact hki (bladeLeft_injective m h))
          have h2 : q (bladeRight i) (bladeRight k) = 0 := hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
            · exact bladeRight_ne_zero k h
            · exact bladeRight_ne_bladeLeft_of_all k i h)
          rw [h1, h2, ite_self, ite_self, add_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsumS, mul_div_cancel_right₀ _ ((isPositiveDist_starEquilibria hπ).ne_zero i.succ),
        hsumR, add_div, hq_symm.apply 0 (bladeRight i), q_zero_bladeRight_eq hπ hbal i,
        mul_div_cancel_right₀ _ (hπ.ne_zero _)]
      ring
    · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      have h1 : transitionMatrix π q (bladeRight i) (bladeLeft j) = 0 := by
        rw [transitionMatrix_apply_of_ne _ _ (bladeRight_ne_bladeLeft_of_all i j),
          hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
            · exact bladeLeft_ne_zero j h
            · exact hij (bladeLeft_injective m h.symm)), zero_div]
      have h2 : transitionMatrix π q (bladeRight i) (bladeRight j) = 0 := by
        rw [transitionMatrix_apply_of_ne _ _ (fun h ↦ hij (bladeRight_injective m h)),
          hq_supp _ _ (by
            rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
            · exact bladeRight_ne_zero j h
            · exact bladeRight_ne_bladeLeft_of_all j i h), zero_div]
      rw [h1, h2, add_zero, transitionMatrix_apply_of_ne _ _ hij',
        show qS i.succ j.succ = 0 from starWeightMatrix_succ_succ _ _ i j, zero_div]

/-- **Lemma (`sec:Lemma-Star_Friendship-Eigenstructure`, Appendix A)**:
Every eigenvector `v ≠ 0` of the star transition matrix `P_S` with eigenvalue `lam` lifts via
`liftMat m` to a nonzero eigenvector `liftMat m *ᵥ v` of the friendship transition matrix `P`
with the same eigenvalue `lam`. -/
theorem starTransition_eigenvector_lift {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm) (hq_supp : ∀ u v, ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (hbal : HasBalancedSpokeRatios π q) {lam : ℝ} {v : Fin (m + 1) → ℝ} (hv : v ≠ 0)
    (heig : transitionMatrix (starEquilibria π)
        (starWeightMatrix (starEquilibria π) (spokeRate π q)) *ᵥ v = lam • v) :
    liftMat m *ᵥ v ≠ 0 ∧ transitionMatrix π q *ᵥ (liftMat m *ᵥ v) = lam • (liftMat m *ᵥ v) := by
  refine ⟨fun h ↦ hv (liftMat_mulVec_injective m (by simpa [mulVec_zero] using h)), ?_⟩
  rw [mulVec_mulVec, ← liftMat_mul_starTransition_eq hπ hq_symm hq_supp hbal,
    ← mulVec_mulVec, heig, mulVec_smul]

/-- Corollary of `starTransition_eigenvector_lift`: every eigenvalue of $P_S$ (with an
eigenvector `v ≠ 0`) is a root of the characteristic polynomial of $P$. -/
theorem starTransition_eigenvalue_mem_roots {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm) (hq_supp : ∀ u v, ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (hbal : HasBalancedSpokeRatios π q) {lam : ℝ} {v : Fin (m + 1) → ℝ} (hv : v ≠ 0)
    (heig : transitionMatrix (starEquilibria π)
        (starWeightMatrix (starEquilibria π) (spokeRate π q)) *ᵥ v = lam • v) :
    lam ∈ (transitionMatrix π q).charpoly.roots := by
  obtain ⟨hlv, hlP⟩ := starTransition_eigenvector_lift hπ hq_symm hq_supp hbal hv heig
  have hdet : (Matrix.scalar (Fin (2 * m + 1)) lam - transitionMatrix π q).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨liftMat m *ᵥ v, hlv, ?_⟩
    rw [sub_mulVec, Matrix.scalar_apply,
      show Matrix.diagonal (fun _ : Fin (2 * m + 1) ↦ lam) *ᵥ (liftMat m *ᵥ v) =
        lam • (liftMat m *ᵥ v) by ext i; simp [mulVec_diagonal], hlP, sub_self]
  exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
    (by rw [Polynomial.IsRoot, Matrix.eval_charpoly]; exact hdet)

end Papers.arxiv_2501_02117
