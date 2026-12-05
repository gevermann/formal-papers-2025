module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Diego Laborda, Miguel
   Martínez-Antón, "On the Strength of Linear Relaxations in Ordered Optimization",
   arXiv:2510.09166 (v1), https://arxiv.org/abs/2510.09166. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09166.PrimalDual
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Special Cases of Integrality Recovery in Ordered Optimization

This module formalizes under standard Lean axioms Section 5 (`th:specialcases`) of V. Blanco,
D. Laborda, and M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*
(`arXiv:2510.09166v1`), analyzing integrality recovery of the Blanco–El-Haj Ben-Ali–Puerto (BEP)
LP relaxation across special ordered median weight families.

## Main declarations

- **Geometric input predicates**: `IsPointFreeOfEquidistance` (pairwise distinct distances
  between distinct point pairs) and `NoThreeCollinear` (no three indexed points collinear).
- **Trivial boundary regimes**: `not_isLpRecovered_zero` (`p = 0` infeasibility for `m ≥ 1`) and
  `isLpRecovered_self` (`p = m` exact recovery).
- **General non-recovery criteria**:
  - `not_isLpRecovered_of_sum_tail_lt`: when `\sum_{r > 0} \lambda_r < \lambda_0`, LP recovery
    fails for every `1 ≤ p < m` on injective free-of-equidistance metric configurations.
  - `not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq` and
    `not_isLpRecovered_euclidean_of_noThreeCollinear_of_sum_tail_eq`: when `m ≥ 3`,
    `\lambda_0 > 0`, and `\sum_{r > 0} \lambda_r = \lambda_0`, LP recovery also fails under
    `NoThreeCollinear` in strictly convex normed affine spaces (in particular Euclidean space).
- **Special DOMP families**:
  - `isLpRecovered_medianWeights_one` and `isLpRecovered_pointDistMatrix_medianWeights_one`:
    single-center median (`M_1`) always recovers integrality for `m ≥ 1` on arbitrary cost
    matrices, without assuming free-of-equidistance.
  - `not_isLpRecovered_twoSum` and `not_isLpRecovered_euclidean_twoSum`: `p`-`2`-sum (`S_p^2`)
    fails to recover for `m ≥ 3`, `1 ≤ p < m` under `IsPointFreeOfEquidistance` and
    `NoThreeCollinear`.
  - `not_isLpRecovered_centerWeights`: `p`-center (`C_p`) fails to recover for `1 ≤ p < m` under
    `IsPointFreeOfEquidistance`.
  - `not_isLpRecovered_centdianWeights` and `not_isLpRecovered_centdianWeights_of_le`:
    `p`-`\gamma`-centdian (`D_p^\gamma`) fails to recover for `1 ≤ p < m` when
    `\gamma (m - 1) < 1` (and also at `\gamma (m - 1) = 1` when `m ≥ 3` and `NoThreeCollinear`).
- **Intended-domain witnesses**:
  - `isLpRecovered_two_points_median_sum_tail_eq`: two-point Euclidean witness showing that
    `3 ≤ m` is sharp in the `\sum_{r > 0} \lambda_r = \lambda_0` and `S_p^2` non-recovery theorems.
  - `fourPointWitness` and `exists_intendedDomain_witness_fin4_euclidean`: explicit four-point
    Euclidean plane configuration jointly satisfying `Function.Injective`,
    `IsPointFreeOfEquidistance`, and `NoThreeCollinear`, separating `M_1` recovery from
    non-recovery for `S_p^2`, `C_p`, and `D_p^\gamma`.

## Source correspondence

- The non-recovery parts `(1)`–`(2)` and `(4)`–`(6)` and the positive `M_1` theorem `(3)`
  correspond to Section 5 (`th:specialcases`, `contents.tex` lines 453–487) and Table `tab:cases`
  (`contents.tex` lines 433–445).
- Rather than reducing `p > 1` to `p = 1` via `prop:decomposition` or `prop:equidistance`, the
  proofs of `not_isLpRecovered_of_sum_tail_lt` and
  `not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq` work directly from the primal–dual
  doubly-stochastic ordered-contribution characterization
  (`bepLpOptimal_imp_exists_doublyStochastic_ocf`) and Birkhoff rank extremality
  (`permWeight_eq_of_forall_perm_maximizer`), establishing all parts uniformly for every
  `1 ≤ p < m`. The tacit standing assumptions `1 ≤ p < m` (and `3 ≤ m`, `0 < \lambda_0` in the
  equality case) are stated explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-! ### Geometric input predicates -/

section GeometricPredicates

/-- Point-configuration free-of-equidistance condition: all strictly upper-triangular pairwise
distances `dist (P i) (P j)` (`i < j`) are pairwise distinct. -/
def IsPointFreeOfEquidistance {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X) : Prop :=
  ∀ ⦃i₁ j₁ i₂ j₂ : Fin m⦄, i₁ < j₁ → i₂ < j₂ →
    dist (P i₁) (P j₁) = dist (P i₂) (P j₂) → i₁ = i₂ ∧ j₁ = j₂

lemma isPointFreeOfEquidistance_def {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X) :
    IsPointFreeOfEquidistance P ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin m⦄, i₁ < j₁ → i₂ < j₂ →
        dist (P i₁) (P j₁) = dist (P i₂) (P j₂) → i₁ = i₂ ∧ j₁ = j₂ := Iff.rfl

@[simp, grind =]
lemma isPointFreeOfEquidistance_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X) :
    IsPointFreeOfEquidistance P ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin m⦄, i₁ < j₁ → i₂ < j₂ →
        dist (P i₁) (P j₁) = dist (P i₂) (P j₂) → i₁ = i₂ ∧ j₁ = j₂ := Iff.rfl

/-- Symmetry-normalized form of `IsPointFreeOfEquidistance`: two distinct index pairs with
equal distances must agree as unordered pairs. -/
lemma eq_or_eq_of_isPointFreeOfEquidistance {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {P : Fin m → X} (hP : IsPointFreeOfEquidistance P) {i₁ j₁ i₂ j₂ : Fin m}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (hdist : dist (P i₁) (P j₁) = dist (P i₂) (P j₂)) :
    (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  rcases h₁.lt_or_gt with hij₁ | hji₁ <;> rcases h₂.lt_or_gt with hij₂ | hji₂
  · exact Or.inl (hP hij₁ hij₂ hdist)
  · have h := hP hij₁ hji₂ (hdist.trans (dist_comm (P i₂) (P j₂)))
    exact Or.inr ⟨h.1, h.2⟩
  · have h := hP hji₁ hij₂ ((dist_comm (P i₁) (P j₁)).symm.trans hdist)
    exact Or.inr ⟨h.2, h.1⟩
  · have h := hP hji₁ hji₂ ((dist_comm (P i₁) (P j₁)).symm.trans
      (hdist.trans (dist_comm (P i₂) (P j₂))))
    exact Or.inl ⟨h.2, h.1⟩

/-- General-position predicate requiring that no three pairwise distinct indexed points are
collinear. -/
def NoThreeCollinear {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    {m : ℕ} (P : Fin m → X) : Prop :=
  ∀ ⦃i j k : Fin m⦄, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({P i, P j, P k} : Set X)

lemma noThreeCollinear_def {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    {m : ℕ} (P : Fin m → X) :
    NoThreeCollinear P ↔
      ∀ ⦃i j k : Fin m⦄, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({P i, P j, P k} : Set X) :=
  Iff.rfl

@[simp, grind =]
lemma noThreeCollinear_iff {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    {m : ℕ} (P : Fin m → X) :
    NoThreeCollinear P ↔
      ∀ ⦃i j k : Fin m⦄, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({P i, P j, P k} : Set X) :=
  Iff.rfl

end GeometricPredicates

/-! ### Boundary regimes (`p = 0` and `p = m`) -/

section BoundaryCases

/-- When `m ≥ 1`, choosing `p = 0` centers renders the BEP location–allocation polytope empty,
so LP recovery cannot hold. -/
theorem not_isLpRecovered_zero {m : ℕ} [NeZero m] (d : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) : ¬ IsLpRecovered d lam 0 := by
  rintro ⟨y, z, u, v, hIp, _⟩
  obtain ⟨_, _, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  obtain ⟨hrow, hzy, hysum, _⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon
  have hle : ∑ j : Fin m, z 0 j ≤ ∑ j : Fin m, y j :=
    Finset.sum_le_sum fun j _ ↦ hzy 0 j
  have h01 := hrow 0
  norm_num at hysum
  linarith

/-- When `p = m` on a nonnegative zero-diagonal cost matrix with nonnegative weights, opening all
`m` centers with `z = I` and `u = v = 0` yields an integral BEP LP-optimal solution. -/
theorem isLpRecovered_self {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (hdiag : ∀ i : Fin m, d i i = 0) (hd_nonneg : ∀ i j : Fin m, 0 ≤ d i j)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) : IsLpRecovered d lam m := by
  let y : Fin m → ℝ := fun _ ↦ 1
  let z : Matrix (Fin m) (Fin m) ℝ := 1
  have hz_row : ∀ i : Fin m, ∑ j : Fin m, z i j = 1 := fun i ↦ by
    simp [z, Matrix.one_apply]
  have hass0 : ∀ i : Fin m, assignedCost d z i = 0 := fun i ↦ by
    rw [assignedCost_def]
    simp [z, Matrix.one_apply, hdiag i]
  have hIp : IsBepIpFeasible d lam m y z 0 0 := by
    refine (isBepIpFeasible_iff _ _ _ _ _ _ _).2 ⟨fun _ ↦ Or.inr rfl, fun i j ↦ ?_, ?_⟩
    · by_cases hij : i = j <;> simp [z, hij]
    · refine ⟨⟨hz_row, fun i j ↦ ?_, ?_⟩, fun i r ↦ ?_⟩
      · by_cases hij : i = j <;> simp [z, y, hij]
      · simp [y]
      · rw [hass0 i, mul_zero]
        simp
  refine ⟨y, z, 0, 0, hIp, (isBepLpOptimal_iff _ _ _ _ _ _ _).2 ⟨hIp.isBepLpFeasible, ?_⟩⟩
  intro y' z' u' v' hLp'
  have h0_obj : bepObj (0 : Fin m → ℝ) 0 = 0 := by simp
  have hnonneg_cost : ∀ i : Fin m, 0 ≤ assignedCost d z' i := fun i ↦
    assignedCost_nonneg hd_nonneg (fun a b ↦ (hLp'.2.1 a b).1) i
  have h0_le_om : 0 ≤ orderedMedianVec lam (assignedCost d z') :=
    orderedMedianVec_nonneg hlam_nonneg hnonneg_cost
  exact h0_obj.le.trans (h0_le_om.trans (orderedMedianVec_le_bepObj hLp'.2.2.2))

end BoundaryCases

/-! ### Core primal–dual and Birkhoff dominance analysis -/

section DominanceAnalysis

private lemma permWeight_le_of_forall_perm_maximizer {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m))
    (heq : ∑ j : Fin m, permWeight lam M j * d j = orderedMedianVec lam d)
    {i k : Fin m}
    (hmax : ∀ π : Equiv.Perm (Fin m),
      ∑ r : Fin m, lam r * d (π r) = orderedMedianVec lam d → lam (π.symm i) ≤ lam (π.symm k)) :
    permWeight lam M i ≤ permWeight lam M k := by
  obtain ⟨w, hw0, _, hwM, hwmax⟩ := (sum_permWeight_mul_eq_orderedMedianVec_iff hlam d hM).1 heq
  have hperm_eq : ∀ j : Fin m, permWeight lam M j = ∑ π : Equiv.Perm (Fin m), w π * lam (π j) :=
    fun j ↦ by
      rw [← hwM, permWeight_def]
      simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      calc
        ∑ r : Fin m, lam r * (w π * π.permMatrix ℝ j r)
          = w π * ∑ r : Fin m, lam r * π.permMatrix ℝ j r := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = w π * permWeight lam (π.permMatrix ℝ) j := by rw [permWeight_def]
        _ = w π * lam (π j) := by rw [permWeight_permMatrix]
  rw [hperm_eq i, hperm_eq k]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  rcases eq_or_lt_of_le (hw0 π) with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (by simpa using hmax π.symm (hwmax π hpos)) (hw0 π)

private lemma sum_mul_comp_perm_swap_sub {m : ℕ} (lam δ : Fin m → ℝ)
    (π : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) :
    (∑ r : Fin m, lam r * δ ((π * Equiv.swap a b) r)) - ∑ r : Fin m, lam r * δ (π r) =
      (lam a - lam b) * (δ (π b) - δ (π a)) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin m,
      lam r * δ ((π * Equiv.swap a b) r) - lam r * δ (π r) =
        (if r = a then lam a * δ (π b) - lam a * δ (π a) else 0) +
          (if r = b then lam b * δ (π a) - lam b * δ (π b) else 0) := fun r ↦ by
    by_cases hra : r = a
    · subst hra; simp [hab]
    · by_cases hrb : r = b
      · subst hrb; simp [Ne.symm hab]
      · simp [hra, hrb, Equiv.swap_apply_of_ne_of_ne hra hrb]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma nonneg_mul_diff_of_perm_maximizer {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) {δ : Fin m → ℝ} {π : Equiv.Perm (Fin m)}
    (hπ : ∑ r : Fin m, lam r * δ (π r) = orderedMedianVec lam δ)
    {a b : Fin m} (hab : a ≠ b) :
    0 ≤ (lam a - lam b) * (δ (π a) - δ (π b)) := by
  have hswap : ∑ r : Fin m, lam r * δ ((π * Equiv.swap a b) r) ≤ ∑ r : Fin m, lam r * δ (π r) :=
    (sum_mul_comp_perm_le_orderedMedianVec hlam δ (π * Equiv.swap a b)).trans_eq hπ.symm
  have hdiff := sum_mul_comp_perm_swap_sub lam δ π hab
  linarith

private lemma permWeight_max_idx_eq_first {m : ℕ} [NeZero m] {lam : Fin m → ℝ}
    (hlam : Antitone lam) {δ : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m))
    (heq : ∑ j : Fin m, permWeight lam M j * δ j = orderedMedianVec lam δ)
    {i₁ : Fin m} (hmax_δ : ∀ t : Fin m, t ≠ i₁ → δ t < δ i₁) :
    permWeight lam M i₁ = lam 0 := by
  refine permWeight_eq_of_forall_perm_maximizer hlam δ hM heq fun π hπ ↦ ?_
  have hle : lam (π.symm i₁) ≤ lam 0 := hlam (Fin.zero_le (π.symm i₁))
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have hne : (0 : Fin m) ≠ π.symm i₁ := fun hEq ↦ by rw [← hEq] at hlt; exact lt_irrefl _ hlt
  have hpi0_ne : π 0 ≠ i₁ := fun hEq ↦ hne (by simpa using congrArg π.symm hEq)
  have hδ_lt : δ (π 0) < δ i₁ := hmax_δ (π 0) hpi0_ne
  have hmul_nonneg := nonneg_mul_diff_of_perm_maximizer hlam hπ hne
  have hpi_symm : π (π.symm i₁) = i₁ := π.apply_symm_apply i₁
  rw [hpi_symm] at hmul_nonneg
  have hneg : (lam 0 - lam (π.symm i₁)) * (δ (π 0) - δ i₁) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.2 hlt) (sub_neg.2 hδ_lt)
  linarith

private lemma ocf_dominance_setup {X : Type*} [MetricSpace X] {m p : ℕ} [NeZero m]
    {P : Fin m → X} {lam : Fin m → ℝ} (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hlam : Antitone lam) (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r)
    (hrec : IsLpRecovered (pointDistMatrix P) lam p) :
    ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ)
      (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) (i₁ j₁ : Fin m),
      let d := pointDistMatrix P
      let Q := openCenterSet y
      let w := permWeight lam σ
      let Γ₁ := Finset.univ.filter fun t : Fin m ↦ z t j₁ = 1
      IsBinaryVec y ∧ IsBinaryMat z ∧ IsLocAllocConstraints p y z ∧
      Q.card = p ∧ (∀ j ∈ Q, z j j = 1) ∧
      (∀ j ∈ Q, assignedCost d z j = 0) ∧
      (∀ i ∉ Q, 0 < assignedCost d z i) ∧
      (∀ t : Fin m, t ≠ i₁ → assignedCost d z t < assignedCost d z i₁) ∧
      i₁ ∉ Q ∧ j₁ ∈ Q ∧ z i₁ j₁ = 1 ∧ 0 < d i₁ j₁ ∧
      σ ∈ doublyStochastic ℝ (Fin m) ∧
      IsOcfCertificate d lam y z α σ ∧
      w i₁ = lam 0 ∧
      (∑ i : Fin m, w i * assignedCost d z i = orderedMedianVec lam (assignedCost d z)) ∧
      (lam 0 * d i₁ j₁ ≤ ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁)) := by
  classical
  let d := pointDistMatrix P
  obtain ⟨y₀, z₀, u₀, v₀, hIp₀, hLp₀⟩ := (isLpRecovered_iff _ _ _).1 hrec
  obtain ⟨hDompOpt, _⟩ :=
    isDompOptimal_openCenterSet_of_isBepIpFeasible_of_isBepLpOptimal hlam hlam_nonneg hp hIp₀ hLp₀
  obtain ⟨y, z, u, v, hIpOpt, hQeq, hass₀, _⟩ :=
    exists_isBepIpOptimal_of_isDompOptimal hlam hlam_nonneg hp hDompOpt
  have hLp : IsBepLpOptimal d lam p y z u v :=
    isBepLpOptimal_of_isLpRecovered_of_isBepIpOptimal hrec hIpOpt
  have hIp : IsBepIpFeasible d lam p y z u v := hIpOpt.1
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  obtain ⟨hloc, hepi⟩ := (isBepConstraints_def _ _ _ _ _ _ _).1 hcon
  let Q := openCenterSet y
  have hQcard : Q.card = p := card_openCenterSet_of_isBinaryVec hy hloc.2.2
  have hz_diag : ∀ j ∈ Q, z j j = 1 := fun j hj ↦ by
    obtain ⟨c, _, hzc1, _⟩ := exists_unique_assigned_center hy hz hloc j
    have hcost0 : assignedCost d z j = 0 := by
      have hj₀ : j ∈ openCenterSet y₀ := hQeq ▸ hj
      rw [hass₀]
      exact closestDist_eq_zero_of_mem hDompOpt.nonempty hj₀ (pointDistMatrix_diag P j)
        fun _ _ ↦ pointDistMatrix_nonneg P _ _
    have hdc0 : d j c = 0 :=
      (assignedCost_eq_of_isBinaryMat_eq_one hz hloc.1 hzc1).symm.trans hcost0
    have hjc : j = c := hP_inj (dist_eq_zero.1 (by simpa [d] using hdc0))
    simpa [hjc] using hzc1
  have hcost_Q : ∀ j ∈ Q, assignedCost d z j = 0 := fun j hj ↦ by
    rw [assignedCost_eq_of_isBinaryMat_eq_one hz hloc.1 (hz_diag j hj)]
    exact pointDistMatrix_diag P j
  have hcost_pos : ∀ i ∉ Q, 0 < assignedCost d z i := fun i hi ↦ by
    obtain ⟨c, hcQ, hzc1, _⟩ := exists_unique_assigned_center hy hz hloc i
    rw [assignedCost_eq_of_isBinaryMat_eq_one hz hloc.1 hzc1]
    have hic : i ≠ c := fun hEq ↦ hi (hEq ▸ hcQ)
    exact dist_pos.2 (hP_inj.ne hic)
  have hcost_inj : ∀ i₁ ∉ Q, ∀ i₂ ∉ Q, assignedCost d z i₁ = assignedCost d z i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ hEq
    obtain ⟨c₁, hc₁Q, hzc₁, _⟩ := exists_unique_assigned_center hy hz hloc i₁
    obtain ⟨c₂, hc₂Q, hzc₂, _⟩ := exists_unique_assigned_center hy hz hloc i₂
    rw [assignedCost_eq_of_isBinaryMat_eq_one hz hloc.1 hzc₁,
      assignedCost_eq_of_isBinaryMat_eq_one hz hloc.1 hzc₂] at hEq
    have hne₁ : i₁ ≠ c₁ := fun h ↦ hi₁ (h ▸ hc₁Q)
    have hne₂ : i₂ ≠ c₂ := fun h ↦ hi₂ (h ▸ hc₂Q)
    rcases eq_or_eq_of_isPointFreeOfEquidistance hP_free hne₁ hne₂ hEq with
      ⟨hii, _⟩ | ⟨hic, _⟩
    · exact hii
    · exact absurd (hic ▸ hc₂Q) hi₁
  have hcompl_ne : (Finset.univ \ Q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub : Q ⊆ Finset.univ := Finset.subset_univ Q
    rw [Finset.inter_eq_left.2 hsub, Finset.card_univ, Fintype.card_fin, hQcard]
    omega
  obtain ⟨i₁, hi₁_mem, hi₁_max⟩ :=
    Finset.exists_max_image (Finset.univ \ Q) (assignedCost d z) hcompl_ne
  have hi₁Q : i₁ ∉ Q := (Finset.mem_sdiff.1 hi₁_mem).2
  have hstrict_max : ∀ t : Fin m, t ≠ i₁ → assignedCost d z t < assignedCost d z i₁ := fun t ht ↦ by
    by_cases htQ : t ∈ Q
    · rw [hcost_Q t htQ]
      exact hcost_pos i₁ hi₁Q
    · have ht_mem : t ∈ Finset.univ \ Q := Finset.mem_sdiff.2 ⟨Finset.mem_univ t, htQ⟩
      refine lt_of_le_of_ne (hi₁_max t ht_mem) fun hEq ↦ ?_
      exact ht (hcost_inj t htQ i₁ hi₁Q hEq)
  obtain ⟨j₁, hj₁Q, hzi₁j₁, _⟩ := exists_unique_assigned_center hy hz hloc i₁
  have hdi₁j₁_pos : 0 < d i₁ j₁ := by
    rw [← assignedCost_eq_of_isBinaryMat_eq_one (d := d) hz hloc.1 hzi₁j₁]
    exact hcost_pos i₁ hi₁Q
  obtain ⟨α, σ, ω, hσ_ds, _, _, hocf, _, hcs4⟩ :=
    bepLpOptimal_imp_exists_doublyStochastic_ocf hIp hLp
  let δ : Fin m → ℝ := assignedCost d z
  have hbep_eq_om : bepObj u v = orderedMedianVec lam δ := by
    refine le_antisymm ?_ (orderedMedianVec_le_bepObj hepi)
    have hdual_feas : IsBepLpFeasible d lam p y z (bepDualU lam δ) (bepDualV lam δ) :=
      ⟨hy.isUnitIntervalVec, hz.isUnitIntervalMat, hloc, mul_le_bepDualU_add_bepDualV hlam δ⟩
    exact (((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp).2 y z (bepDualU lam δ) (bepDualV lam δ)
      hdual_feas).trans_eq (bepObj_bepDual_eq_orderedMedianVec lam δ)
  have hperm_eq_om : ∑ i : Fin m, permWeight lam σ i * δ i = orderedMedianVec lam δ := by
    have hsum_cs : ∑ i : Fin m, ∑ r : Fin m, σ i r * (u i + v r) =
        ∑ i : Fin m, ∑ r : Fin m, σ i r * (lam r * δ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      have h := hcs4 i r
      linarith
    have hlhs : ∑ i : Fin m, ∑ r : Fin m, σ i r * (u i + v r) = bepObj u v := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hu_sum : ∑ i : Fin m, ∑ r : Fin m, σ i r * u i = ∑ i : Fin m, u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hσ_ds i, one_mul]
      have hv_sum : ∑ i : Fin m, ∑ r : Fin m, σ i r * v r = ∑ r : Fin m, v r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hσ_ds r, one_mul]
      rw [hu_sum, hv_sum, bepObj_def]
    have hrhs : ∑ i : Fin m, ∑ r : Fin m, σ i r * (lam r * δ i) =
        ∑ i : Fin m, permWeight lam σ i * δ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [permWeight_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [← hrhs, ← hsum_cs, hlhs, hbep_eq_om]
  have hwi₁ : permWeight lam σ i₁ = lam 0 :=
    permWeight_max_idx_eq_first hlam hσ_ds hperm_eq_om hstrict_max
  let w : Fin m → ℝ := permWeight lam σ
  let Γ₁ : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ z t j₁ = 1
  have hCj₁ : orderedContribution d lam α σ j₁ = ∑ t ∈ Γ₁, (α t - w t * d t j₁) := by
    rw [orderedContribution_eq_sum_max_sub_permWeight]
    have hsplit : ∑ t : Fin m, max (α t - w t * d t j₁) 0 =
        (∑ t ∈ Γ₁, max (α t - w t * d t j₁) 0) +
          ∑ t ∈ Finset.univ \ Γ₁, max (α t - w t * d t j₁) 0 :=
      (Finset.sum_sdiff (Finset.subset_univ Γ₁)).symm.trans (add_comm _ _)
    have hzero : ∑ t ∈ Finset.univ \ Γ₁, max (α t - w t * d t j₁) 0 = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne : z t j₁ ≠ 1 := by
        intro h1
        exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ t, h1⟩)
      have hle := hocf.2.2.2 j₁ hj₁Q t hne
      rw [sum_lam_sigma_mul_eq_permWeight] at hle
      exact max_eq_right (sub_nonpos.2 hle)
    have hpos : ∑ t ∈ Γ₁, max (α t - w t * d t j₁) 0 = ∑ t ∈ Γ₁, (α t - w t * d t j₁) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have h1 : z t j₁ = 1 := (Finset.mem_filter.1 ht).2
      have hge := hocf.2.2.1 j₁ hj₁Q t h1
      rw [sum_lam_sigma_mul_eq_permWeight] at hge
      exact max_eq_left (sub_nonneg.2 hge)
    rw [hsplit, hzero, add_zero, hpos]
  have hCi₁ : ∑ t ∈ Γ₁, max (α t - w t * d t i₁) 0 ≤ orderedContribution d lam α σ i₁ := by
    rw [orderedContribution_eq_sum_max_sub_permWeight]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Γ₁) fun _ _ _ ↦
      le_max_right _ _
  have hocf_diff : 0 ≤ orderedContribution d lam α σ j₁ - orderedContribution d lam α σ i₁ :=
    sub_nonneg.2 (hocf.2.1 i₁ hi₁Q j₁ hj₁Q)
  have hsub_le : orderedContribution d lam α σ j₁ - orderedContribution d lam α σ i₁ ≤
      ∑ t ∈ Γ₁, (α t - w t * d t j₁ - max (α t - w t * d t i₁) 0) := by
    rw [Finset.sum_sub_distrib, ← hCj₁]
    exact sub_le_sub_left hCi₁ _
  have hi₁_mem_Γ₁ : i₁ ∈ Γ₁ := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hzi₁j₁⟩
  have hsplit_Γ₁ : ∑ t ∈ Γ₁, (α t - w t * d t j₁ - max (α t - w t * d t i₁) 0) =
      (α i₁ - w i₁ * d i₁ j₁ - max (α i₁ - w i₁ * d i₁ i₁) 0) +
        ∑ t ∈ Γ₁.erase i₁, (α t - w t * d t j₁ - max (α t - w t * d t i₁) 0) :=
    (Finset.add_sum_erase _ _ hi₁_mem_Γ₁).symm
  have hterm_i₁ : α i₁ - w i₁ * d i₁ j₁ - max (α i₁ - w i₁ * d i₁ i₁) 0 ≤ -(lam 0 * d i₁ j₁) := by
    have hdiag : d i₁ i₁ = 0 := pointDistMatrix_diag P i₁
    have hw_i₁ : w i₁ = lam 0 := hwi₁
    rw [hdiag, mul_zero, sub_zero, hw_i₁]
    linarith [le_max_left (α i₁) 0]
  have hterm_erase : ∑ t ∈ Γ₁.erase i₁, (α t - w t * d t j₁ - max (α t - w t * d t i₁) 0) ≤
      ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hmax := le_max_left (α t - w t * d t i₁) 0
    linarith
  have hdom : lam 0 * d i₁ j₁ ≤ ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁) := by
    linarith [hocf_diff, hsub_le, hsplit_Γ₁, hterm_i₁, hterm_erase]
  exact ⟨y, z, α, σ, i₁, j₁, hy, hz, hloc, hQcard, hz_diag, hcost_Q, hcost_pos, hstrict_max,
    hi₁Q, hj₁Q, hzi₁j₁, hdi₁j₁_pos, hσ_ds, hocf, hwi₁, hperm_eq_om, hdom⟩

end DominanceAnalysis

/-! ### General non-recovery criteria (`th:specialcases` parts 1 and 2) -/

section GeneralNonRecovery

/-- When `\sum_{r > 0} \lambda_r < \lambda_0`, the BEP LP relaxation does not recover integrality
for any `1 ≤ p < m` on an injective, free-of-equidistance metric configuration. -/
theorem not_isLpRecovered_of_sum_tail_lt {X : Type*} [MetricSpace X] {m p : ℕ} [NeZero m]
    {P : Fin m → X} {lam : Fin m → ℝ} (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hlam : Antitone lam) (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r)
    (hsum_lt : ∑ r ∈ Finset.univ.erase 0, lam r < lam 0) :
    ¬ IsLpRecovered (pointDistMatrix P) lam p := by
  intro hrec
  obtain ⟨y, z, α, σ, i₁, j₁, _, _, _, _, _, _, _, _, _, _, _, hdi₁j₁_pos,
    hσ_ds, _, hwi₁, _, hdom⟩ :=
    ocf_dominance_setup hp hpm hP_inj hP_free hlam hlam_nonneg hrec
  let d := pointDistMatrix P
  let w := permWeight lam σ
  let Γ₁ : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ z t j₁ = 1
  have hw_nonneg : ∀ t : Fin m, 0 ≤ w t := permWeight_nonneg hlam_nonneg hσ_ds
  have htri : ∀ t : Fin m, d t i₁ - d t j₁ ≤ d i₁ j₁ := fun t ↦ by
    have h := pointDistMatrix_triangle P t j₁ i₁
    have hsymm : d j₁ i₁ = d i₁ j₁ := pointDistMatrix_symm P j₁ i₁
    linarith
  have hsum_tri : ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁) ≤
      (∑ t ∈ Γ₁.erase i₁, w t) * d i₁ j₁ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (htri t) (hw_nonneg t)
  have hsum_w_sub : ∑ t ∈ Γ₁.erase i₁, w t ≤ ∑ t ∈ Finset.univ.erase i₁, w t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i₁ (Finset.subset_univ Γ₁))
      fun t _ _ ↦ hw_nonneg t
  have hsum_w_erase : ∑ t ∈ Finset.univ.erase i₁, w t = ∑ r ∈ Finset.univ.erase 0, lam r := by
    have htot := sum_permWeight_eq_sum lam hσ_ds
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁)
    have h2 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ (0 : Fin m))
    change w i₁ + ∑ t ∈ Finset.univ.erase i₁, w t = ∑ t : Fin m, w t at h1
    linarith [hwi₁]
  have hbound : ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁) ≤
      (∑ r ∈ Finset.univ.erase 0, lam r) * d i₁ j₁ :=
    hsum_tri.trans (mul_le_mul_of_nonneg_right (hsum_w_sub.trans_eq hsum_w_erase) hdi₁j₁_pos.le)
  have hlt : (∑ r ∈ Finset.univ.erase 0, lam r) * d i₁ j₁ < lam 0 * d i₁ j₁ :=
    mul_lt_mul_of_pos_right hsum_lt hdi₁j₁_pos
  linarith

/-- When `m ≥ 3`, `\lambda_0 > 0`, and `\sum_{r > 0} \lambda_r = \lambda_0`, the BEP LP
relaxation does not recover integrality for any `1 ≤ p < m` on an injective, free-of-equidistance,
no-three-collinear configuration in a strictly convex normed affine space. -/
theorem not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
    [MetricSpace X] [NormedAddTorsor V X]
    {m p : ℕ} [NeZero m] {P : Fin m → X} {lam : Fin m → ℝ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hP_ncol : NoThreeCollinear P)
    (hlam : Antitone lam) (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r)
    (hlam0 : 0 < lam 0) (hsum_eq : ∑ r ∈ Finset.univ.erase 0, lam r = lam 0) :
    ¬ IsLpRecovered (pointDistMatrix P) lam p := by
  classical
  intro hrec
  obtain ⟨y, z, α, σ, i₁, j₁, hy, hz, hloc, hQcard, hz_diag, hcost_Q, hcost_pos, _,
    hi₁Q, hj₁Q, hzi₁j₁, hdi₁j₁_pos, hσ_ds, hocf, hwi₁, hperm_eq_om, hdom⟩ :=
    ocf_dominance_setup hp hpm hP_inj hP_free hlam hlam_nonneg hrec
  let d := pointDistMatrix P
  let w := permWeight lam σ
  let Q := openCenterSet y
  let Γ₁ : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ z t j₁ = 1
  have hw_nonneg : ∀ t : Fin m, 0 ≤ w t := permWeight_nonneg hlam_nonneg hσ_ds
  have htri : ∀ t : Fin m, d t i₁ - d t j₁ ≤ d i₁ j₁ := fun t ↦ by
    have h := pointDistMatrix_triangle P t j₁ i₁
    have hsymm : d j₁ i₁ = d i₁ j₁ := pointDistMatrix_symm P j₁ i₁
    linarith
  have hsum_tri : ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁) ≤
      (∑ t ∈ Γ₁.erase i₁, w t) * d i₁ j₁ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (htri t) (hw_nonneg t)
  have hsum_w_sub : ∑ t ∈ Γ₁.erase i₁, w t ≤ ∑ t ∈ Finset.univ.erase i₁, w t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i₁ (Finset.subset_univ Γ₁))
      fun t _ _ ↦ hw_nonneg t
  have hsum_w_erase : ∑ t ∈ Finset.univ.erase i₁, w t = lam 0 := by
    have htot := sum_permWeight_eq_sum lam hσ_ds
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁)
    have h2 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ (0 : Fin m))
    change w i₁ + ∑ t ∈ Finset.univ.erase i₁, w t = ∑ t : Fin m, w t at h1
    linarith [hwi₁, hsum_eq]
  have hsum_w_Γ₁ : ∑ t ∈ Γ₁.erase i₁, w t = lam 0 := by
    have hle1 : lam 0 * d i₁ j₁ ≤ (∑ t ∈ Γ₁.erase i₁, w t) * d i₁ j₁ := hdom.trans hsum_tri
    have hle2 : (∑ t ∈ Γ₁.erase i₁, w t) * d i₁ j₁ ≤ lam 0 * d i₁ j₁ :=
      hsum_w_erase ▸ mul_le_mul_of_nonneg_right hsum_w_sub hdi₁j₁_pos.le
    exact le_antisymm (hsum_w_sub.trans_eq hsum_w_erase)
      (le_of_mul_le_mul_right hle1 hdi₁j₁_pos)
  have hw_not_mem : ∀ t : Fin m, t ∉ Γ₁ → w t = 0 := by
    have hi₁_mem : i₁ ∈ Γ₁ := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hzi₁j₁⟩
    have hsub : Γ₁.erase i₁ ⊆ Finset.univ.erase i₁ :=
      Finset.erase_subset_erase i₁ (Finset.subset_univ Γ₁)
    have hsdiff_sum : ∑ t ∈ (Finset.univ.erase i₁) \ (Γ₁.erase i₁), w t = 0 := by
      have hsplit := Finset.sum_sdiff hsub (f := w)
      linarith [hsum_w_Γ₁, hsum_w_erase]
    have hzero_on := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hw_nonneg t).1 hsdiff_sum
    intro t ht
    have hti₁ : t ≠ i₁ := fun hEq ↦ ht (hEq ▸ hi₁_mem)
    exact hzero_on t (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hti₁, Finset.mem_univ t⟩,
      fun hmem ↦ ht (Finset.mem_erase.1 hmem).2⟩)
  have hsum_tri_eq : ∑ t ∈ Γ₁.erase i₁, w t * (d t i₁ - d t j₁) =
      ∑ t ∈ Γ₁.erase i₁, w t * d i₁ j₁ := by
    have h1 : lam 0 * d i₁ j₁ = (∑ t ∈ Γ₁.erase i₁, w t) * d i₁ j₁ := by rw [hsum_w_Γ₁]
    rw [← Finset.sum_mul]
    linarith [hdom, hsum_tri, h1]
  have htri_eq_of_pos : ∀ t ∈ Γ₁.erase i₁, 0 < w t → d t i₁ - d t j₁ = d i₁ j₁ := fun t ht hwt ↦ by
    have hle_all : ∀ s ∈ Γ₁.erase i₁, w s * (d s i₁ - d s j₁) ≤ w s * d i₁ j₁ := fun s _ ↦
      mul_le_mul_of_nonneg_left (htri s) (hw_nonneg s)
    have hEq := (Finset.sum_eq_sum_iff_of_le hle_all).1 hsum_tri_eq t ht
    exact mul_left_cancel₀ hwt.ne' hEq
  by_cases hcase : ∃ t ∈ Γ₁.erase i₁, t ≠ j₁ ∧ 0 < w t
  · obtain ⟨t, ht_mem, htj₁, hwt⟩ := hcase
    have hti₁ : t ≠ i₁ := (Finset.mem_erase.1 ht_mem).1
    have hj₁i₁ : j₁ ≠ i₁ := fun hEq ↦ hi₁Q (hEq ▸ hj₁Q)
    have hdist_eq : dist (P t) (P j₁) + dist (P j₁) (P i₁) = dist (P t) (P i₁) := by
      have h := htri_eq_of_pos t ht_mem hwt
      have hsymm : dist (P j₁) (P i₁) = dist (P i₁) (P j₁) := dist_comm (P j₁) (P i₁)
      change dist (P t) (P i₁) - dist (P t) (P j₁) = dist (P i₁) (P j₁) at h
      linarith [hsymm]
    have hwbtw : Wbtw ℝ (P t) (P j₁) (P i₁) := dist_add_dist_eq_iff.1 hdist_eq
    exact hP_ncol htj₁ hti₁ hj₁i₁ hwbtw.collinear
  · push Not at hcase
    have hj₁_mem : j₁ ∈ Γ₁.erase i₁ :=
      Finset.mem_erase.2 ⟨fun hEq ↦ hi₁Q (hEq ▸ hj₁Q),
        Finset.mem_filter.2 ⟨Finset.mem_univ j₁, hz_diag j₁ hj₁Q⟩⟩
    have hw_other : ∀ t : Fin m, t ≠ i₁ → t ≠ j₁ → w t = 0 := fun t hti₁ htj₁ ↦ by
      by_cases htΓ : t ∈ Γ₁
      · exact le_antisymm (hcase t (Finset.mem_erase.2 ⟨hti₁, htΓ⟩) htj₁) (hw_nonneg t)
      · exact hw_not_mem t htΓ
    have hwj₁ : w j₁ = lam 0 := by
      rw [← hsum_w_Γ₁, Finset.sum_eq_single j₁]
      · intro t ht htj₁
        exact hw_other t (Finset.mem_erase.1 ht).1 htj₁
      · intro hnot
        exact (hnot hj₁_mem).elim
    rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
    · omega
    · have hrest_ne : (Finset.univ \ ({i₁, j₁} : Finset (Fin m))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have hpair : (({i₁, j₁} : Finset (Fin m)) ∩ Finset.univ).card ≤ 2 := by
          rw [Finset.inter_univ]
          exact Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨t₀, ht₀⟩ := hrest_ne
      have ht₀i₁ : t₀ ≠ i₁ := fun hEq ↦ (Finset.mem_sdiff.1 ht₀).2 (by simp [hEq])
      have ht₀j₁ : t₀ ≠ j₁ := fun hEq ↦ (Finset.mem_sdiff.1 ht₀).2 (by simp [hEq])
      have hwt₀ : w t₀ = 0 := hw_other t₀ ht₀i₁ ht₀j₁
      have hQ_eq : Q = {j₁} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hQcard
        have hj₁_eq : j₁ = a := Finset.mem_singleton.1 (ha ▸ hj₁Q)
        dsimp [Q]
        rw [ha, hj₁_eq]
      have ht₀Q : t₀ ∉ Q := by rw [hQ_eq, Finset.mem_singleton]; exact ht₀j₁
      have hδt₀_pos : 0 < assignedCost d z t₀ := hcost_pos t₀ ht₀Q
      have hδj₁_zero : assignedCost d z j₁ = 0 := hcost_Q j₁ hj₁Q
      have hwj₁_le : w j₁ ≤ w t₀ := by
        refine permWeight_le_of_forall_perm_maximizer hlam (assignedCost d z) hσ_ds hperm_eq_om
          fun π hπ ↦ ?_
        refine le_of_not_gt fun hlt ↦ ?_
        have hne : π.symm j₁ ≠ π.symm t₀ := fun hEq ↦
          ht₀j₁.symm (π.symm.injective hEq)
        have hmul := nonneg_mul_diff_of_perm_maximizer hlam hπ hne
        rw [π.apply_symm_apply, π.apply_symm_apply, hδj₁_zero] at hmul
        have hneg : (lam (π.symm j₁) - lam (π.symm t₀)) * (0 - assignedCost d z t₀) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.2 hlt) (by linarith)
        linarith
      linarith
    · have hj₂_ne : (Q.erase j₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hj₁Q, hQcard]
        omega
      obtain ⟨j₂, hj₂_mem⟩ := hj₂_ne
      have hj₂j₁ : j₂ ≠ j₁ := (Finset.mem_erase.1 hj₂_mem).1
      have hj₂Q : j₂ ∈ Q := (Finset.mem_erase.1 hj₂_mem).2
      have hz_zero_of_one : ∀ ⦃a b c : Fin m⦄, z a b = 1 → c ≠ b → z a c = 0 := by
        intro a b c hab hcb
        obtain ⟨b₀, _, _, hb₀0⟩ := exists_unique_assigned_center hy hz hloc a
        have hb : b = b₀ := by_contra fun hne ↦ by linarith [hb₀0 b hne]
        exact hb₀0 c (hb ▸ hcb)
      have hCj₂ : orderedContribution d lam α σ j₂ = 0 := by
        rw [orderedContribution_eq_sum_max_sub_permWeight]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases hzt2 : z t j₂ = 1
        · have hti₁ : t ≠ i₁ := fun hEq ↦ by
            rw [hEq] at hzt2
            linarith [hz_zero_of_one hzi₁j₁ hj₂j₁]
          have htj₁_ne : t ≠ j₁ := fun hEq ↦ by
            rw [hEq] at hzt2
            linarith [hz_zero_of_one (hz_diag j₁ hj₁Q) hj₂j₁]
          have hwt : permWeight lam σ t = 0 := hw_other t hti₁ htj₁_ne
          have hzt1 : z t j₁ ≠ 1 := fun h1 ↦ by
            linarith [hz_zero_of_one hzt2 hj₂j₁.symm]
          have hle := hocf.2.2.2 j₁ hj₁Q t hzt1
          rw [sum_lam_sigma_mul_eq_permWeight, hwt, zero_mul] at hle
          change max (α t - permWeight lam σ t * d t j₂) 0 = 0
          rw [hwt, zero_mul, sub_zero]
          exact max_eq_right hle
        · have hle := hocf.2.2.2 j₂ hj₂Q t hzt2
          rw [sum_lam_sigma_mul_eq_permWeight] at hle
          exact max_eq_right (sub_nonpos.2 hle)
      have hCj₁_zero : orderedContribution d lam α σ j₁ = 0 :=
        (hocf.1 j₁ hj₁Q j₂ hj₂Q).trans hCj₂
      have hαi₁_le : α i₁ ≤ lam 0 * d i₁ j₁ := by
        rw [orderedContribution_eq_sum_max_sub_permWeight] at hCj₁_zero
        have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _).1
          hCj₁_zero i₁ (Finset.mem_univ i₁)
        have hle0 : α i₁ - w i₁ * d i₁ j₁ ≤ 0 := (le_max_left _ _).trans_eq hsum0
        have hw_i₁ : w i₁ = lam 0 := hwi₁
        rw [hw_i₁] at hle0
        linarith
      have hαi₁_ge : lam 0 * d i₁ j₁ ≤ α i₁ := by
        have h := hocf.2.2.1 j₁ hj₁Q i₁ hzi₁j₁
        rw [sum_lam_sigma_mul_eq_permWeight, hwi₁] at h
        exact h
      have hαi₁ : α i₁ = lam 0 * d i₁ j₁ := le_antisymm hαi₁_le hαi₁_ge
      have hCi₁_ge : lam 0 * d i₁ j₁ ≤ orderedContribution d lam α σ i₁ := by
        rw [orderedContribution_eq_sum_max_sub_permWeight]
        have hdiag : d i₁ i₁ = 0 := pointDistMatrix_diag P i₁
        calc
          lam 0 * d i₁ j₁ = α i₁ - w i₁ * d i₁ i₁ := by
            rw [hdiag, mul_zero, sub_zero, hαi₁]
          _ ≤ max (α i₁ - w i₁ * d i₁ i₁) 0 := le_max_left _ _
          _ ≤ ∑ t : Fin m, max (α t - w t * d t i₁) 0 :=
            Finset.single_le_sum (f := fun t ↦ max (α t - w t * d t i₁) 0)
              (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i₁)
      have hCi₁_le : orderedContribution d lam α σ i₁ ≤ 0 :=
        (hocf.2.1 i₁ hi₁Q j₁ hj₁Q).trans_eq hCj₁_zero
      linarith [mul_pos hlam0 hdi₁j₁_pos]

/-- Euclidean-space specialization of `not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq`. -/
theorem not_isLpRecovered_euclidean_of_noThreeCollinear_of_sum_tail_eq
    {m p n : ℕ} [NeZero m] {P : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hP_ncol : NoThreeCollinear P)
    (hlam : Antitone lam) (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r)
    (hlam0 : 0 < lam 0) (hsum_eq : ∑ r ∈ Finset.univ.erase 0, lam r = lam 0) :
    ¬ IsLpRecovered (pointDistMatrix P) lam p :=
  not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq hm hp hpm hP_inj hP_free hP_ncol
    hlam hlam_nonneg hlam0 hsum_eq

end GeneralNonRecovery

/-! ### Special ordered median families (`th:specialcases` parts 3–6) -/

section SpecialFamilies

/-- Single-center `1`-median (`M_1`) always recovers integrality for `m ≥ 1` on any cost matrix
`d`, without requiring symmetry, triangle inequality, or free-of-equidistance. -/
theorem isLpRecovered_medianWeights_one {m : ℕ} (hm : 1 ≤ m) (d : Matrix (Fin m) (Fin m) ℝ) :
    IsLpRecovered d (medianWeights m) 1 := by
  classical
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m ↦ ∑ t : Fin m, d t j) hne_fin
  have hne_prod : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne_prod fun q : Fin m × Fin m ↦ d q.1 q.2
  have hd_le_M : ∀ t i : Fin m, d t i ≤ M := fun t i ↦
    Finset.le_sup' (fun q : Fin m × Fin m ↦ d q.1 q.2) (Finset.mem_univ (t, i))
  let y : Fin m → ℝ := centerIndicator {j₀}
  let z : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ j ↦ if j = j₀ then 1 else 0
  have hy_bin : IsBinaryVec y := isBinaryVec_centerIndicator {j₀}
  have hz_bin : IsBinaryMat z := fun _ j ↦ by by_cases hj : j = j₀ <;> simp [z, hj]
  have hloc : IsLocAllocConstraints 1 y z := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
    · simp [z]
    · by_cases hj : j = j₀ <;> simp [z, y, hj]
    · rw [sum_centerIndicator, Finset.card_singleton, Nat.cast_one]
  let δ : Fin m → ℝ := assignedCost d z
  let u : Fin m → ℝ := bepDualU (medianWeights m) δ
  let v : Fin m → ℝ := bepDualV (medianWeights m) δ
  have hIp : IsBepIpFeasible d (medianWeights m) 1 y z u v :=
    ⟨hy_bin, hz_bin, hloc, mul_le_bepDualU_add_bepDualV (antitone_medianWeights m) δ⟩
  let σ : Equiv.Perm (Fin m) := sortDescPerm fun i : Fin m ↦ d i j₀
  have hσ_sort : IsSortingPerm (fun i : Fin m ↦ d i j₀) σ := isSortingPerm_sortDescPerm _
  let α : Fin m → ℝ := fun _ ↦ M
  have hocf_val : ∀ i : Fin m,
      orderedContribution d (medianWeights m) α (sortingPermMatrix σ) i =
        (m : ℝ) * M - ∑ t : Fin m, d t i := fun i ↦ by
    rw [orderedContribution_sortingPermMatrix]
    have hterm : ∀ t : Fin m,
        max (α t - medianWeights m (σ.symm t) * d t i) 0 = M - d t i := fun t ↦ by
      rw [medianWeights_apply, one_mul]
      exact max_eq_left (sub_nonneg.2 (hd_le_M t i))
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsing : IsSingleCenterOcfCertificate d (medianWeights m) j₀ α (sortingPermMatrix σ) := by
    refine (isSingleCenterOcfCertificate_iff _ _ _ _ _).2 ⟨fun i _ ↦ ?_, fun i ↦ ?_⟩
    · rw [hocf_val i, hocf_val j₀]
      exact sub_le_sub_left (hj₀_min i (Finset.mem_univ i)) _
    · rw [sum_lam_sortingPermMatrix_mul, medianWeights_apply, one_mul]
      exact hd_le_M i j₀
  have hyj₀ : y j₀ = 1 := by simp [y]
  obtain ⟨u', v', hIpOpt', hLp'⟩ := singleCenter_isBepLpOptimal_of_isSingleCenterOcfCertificate
    (antitone_medianWeights m) hIp hyj₀ hσ_sort hsing
  exact ⟨y, z, u', v', hIpOpt'.1, hLp'⟩

/-- Point-configuration specialization of `isLpRecovered_medianWeights_one`: `1`-median (`M_1`)
recovers integrality for every nonempty finite metric configuration. -/
theorem isLpRecovered_pointDistMatrix_medianWeights_one {X : Type*} [PseudoMetricSpace X]
    {m : ℕ} (hm : 1 ≤ m) (P : Fin m → X) :
    IsLpRecovered (pointDistMatrix P) (medianWeights m) 1 :=
  isLpRecovered_medianWeights_one hm (pointDistMatrix P)

/-- Non-recovery for the `p`-`2`-sum problem (`S_p^2`): for `m ≥ 3` and `1 ≤ p < m`, the BEP LP
relaxation fails to recover integrality on any injective, free-of-equidistance,
no-three-collinear configuration in a strictly convex normed affine space. -/
theorem not_isLpRecovered_twoSum
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
    [MetricSpace X] [NormedAddTorsor V X]
    {m p : ℕ} {P : Fin m → X} (hm : 3 ≤ m) (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hP_ncol : NoThreeCollinear P) :
    ¬ IsLpRecovered (pointDistMatrix P) (kSumWeights m 2) p := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have h0 : kSumWeights m 2 0 = 1 := by simp [kSumWeights_apply]
  have hsum : ∑ r ∈ Finset.univ.erase 0, kSumWeights m 2 r = kSumWeights m 2 0 := by
    have htot := sum_kSumWeights m 2
    rw [min_eq_left (by omega : 2 ≤ m)] at htot
    have hsplit := Finset.add_sum_erase Finset.univ (kSumWeights m 2) (Finset.mem_univ (0 : Fin m))
    rw [h0] at hsplit ⊢
    push_cast at htot
    linarith
  exact not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq hm hp hpm hP_inj hP_free hP_ncol
    (antitone_kSumWeights m 2) (kSumWeights_nonneg m 2) (by linarith) hsum

/-- Euclidean-space specialization of `not_isLpRecovered_twoSum`. -/
theorem not_isLpRecovered_euclidean_twoSum
    {m p n : ℕ} {P : Fin m → EuclideanSpace ℝ (Fin n)} (hm : 3 ≤ m) (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hP_ncol : NoThreeCollinear P) :
    ¬ IsLpRecovered (pointDistMatrix P) (kSumWeights m 2) p :=
  not_isLpRecovered_twoSum hm hp hpm hP_inj hP_free hP_ncol

/-- Non-recovery for the `p`-center problem (`C_p`): for every `1 ≤ p < m`, the BEP LP relaxation
never recovers integrality on an injective, free-of-equidistance metric configuration. -/
theorem not_isLpRecovered_centerWeights {X : Type*} [MetricSpace X] {m p : ℕ} {P : Fin m → X}
    (hp : 1 ≤ p) (hpm : p < m) (hP_inj : Function.Injective P)
    (hP_free : IsPointFreeOfEquidistance P) :
    ¬ IsLpRecovered (pointDistMatrix P) (centerWeights m) p := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have h0 : centerWeights m 0 = 1 := by simp [centerWeights_apply]
  have hsum : ∑ r ∈ Finset.univ.erase 0, centerWeights m r < centerWeights m 0 := by
    have htot := sum_centerWeights m
    have hsplit := Finset.add_sum_erase Finset.univ (centerWeights m) (Finset.mem_univ (0 : Fin m))
    rw [h0] at hsplit ⊢
    linarith
  exact not_isLpRecovered_of_sum_tail_lt hp hpm hP_inj hP_free
    (antitone_centerWeights m) (centerWeights_nonneg m) hsum

/-- Non-recovery for the `p`-`\gamma`-centdian problem (`D_p^\gamma`): for `1 ≤ p < m` and
`0 ≤ \gamma ≤ 1`, if `\gamma (m - 1) < 1`, the BEP LP relaxation does not recover integrality on
an injective, free-of-equidistance metric configuration. -/
theorem not_isLpRecovered_centdianWeights {X : Type*} [MetricSpace X] {m p : ℕ} {P : Fin m → X}
    {γ : ℝ} (hp : 1 ≤ p) (hpm : p < m) (hP_inj : Function.Injective P)
    (hP_free : IsPointFreeOfEquidistance P) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hγm : γ * ((m : ℝ) - 1) < 1) :
    ¬ IsLpRecovered (pointDistMatrix P) (centdianWeights m γ) p := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have h0 : centdianWeights m γ 0 = 1 := by simp [centdianWeights_apply]
  have hsum : ∑ r ∈ Finset.univ.erase 0, centdianWeights m γ r < centdianWeights m γ 0 := by
    have htot := sum_centdianWeights m γ
    rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one] at htot
    have hsplit := Finset.add_sum_erase Finset.univ (centdianWeights m γ)
      (Finset.mem_univ (0 : Fin m))
    rw [h0] at hsplit ⊢
    linarith
  exact not_isLpRecovered_of_sum_tail_lt hp hpm hP_inj hP_free
    (antitone_centdianWeights m hγ1) (centdianWeights_nonneg m hγ0) hsum

/-- Sharp threshold extension for `D_p^\gamma` at equality `\gamma (m - 1) = 1`: when `m ≥ 3`
and `NoThreeCollinear P` holds on a strictly convex normed affine space, non-recovery extends to
`\gamma (m - 1) ≤ 1`. -/
theorem not_isLpRecovered_centdianWeights_of_le
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
    [MetricSpace X] [NormedAddTorsor V X]
    {m p : ℕ} {P : Fin m → X} {γ : ℝ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hpm : p < m)
    (hP_inj : Function.Injective P) (hP_free : IsPointFreeOfEquidistance P)
    (hP_ncol : NoThreeCollinear P) (hγ0 : 0 ≤ γ) (hγm : γ * ((m : ℝ) - 1) ≤ 1) :
    ¬ IsLpRecovered (pointDistMatrix P) (centdianWeights m γ) p := by
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  rcases lt_or_eq_of_le hγm with hlt | heq
  · exact not_isLpRecovered_centdianWeights hp hpm hP_inj hP_free hγ0 hγ1 hlt
  · have hm_nz : NeZero m := ⟨by omega⟩
    have h0 : centdianWeights m γ 0 = 1 := by simp [centdianWeights_apply]
    have hsum : ∑ r ∈ Finset.univ.erase 0, centdianWeights m γ r = centdianWeights m γ 0 := by
      have htot := sum_centdianWeights m γ
      rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one] at htot
      have hsplit := Finset.add_sum_erase Finset.univ (centdianWeights m γ)
        (Finset.mem_univ (0 : Fin m))
      rw [h0] at hsplit ⊢
      linarith
    exact not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq hm hp hpm hP_inj hP_free hP_ncol
      (antitone_centdianWeights m hγ1) (centdianWeights_nonneg m hγ0) (by linarith) hsum

end SpecialFamilies

/-! ### Non-vacuity and sharpness witnesses on Euclidean configurations -/

section Witnesses

private lemma not_collinear_of_det_ne_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert a {b, c})] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
  obtain ⟨r₂, hr₂⟩ := hv c (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
  have h0b : b 0 - a 0 = r₁ * v 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hr₁
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have h1b : b 1 - a 1 = r₁ * v 1 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hr₁
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have h0c : c 0 - a 0 = r₂ * v 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hr₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have h1c : c 1 - a 1 = r₂ * v 1 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hr₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  apply h
  rw [h0b, h1b, h0c, h1c]
  ring

/-- Sharpness witness for `m = 2`: on the two-point configuration `{(0, 0), (1, 0)}` in `ℝ^2`,
`Function.Injective`, `IsPointFreeOfEquidistance`, `NoThreeCollinear` (vacuously), and
`\sum_{r > 0} \lambda_r = \lambda_0` all hold for `\lambda = (1, 1)`, yet `1`-DOMP
(`M_1 = S_1^2`) recovers integrality, showing that `3 ≤ m` is necessary in the equality and
`2`-sum non-recovery theorems. -/
theorem isLpRecovered_two_points_median_sum_tail_eq :
    ∃ (P : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Function.Injective P ∧
      IsPointFreeOfEquidistance P ∧
      NoThreeCollinear P ∧
      0 < medianWeights 2 0 ∧
      ∑ r ∈ Finset.univ.erase 0, medianWeights 2 r = medianWeights 2 0 ∧
      IsLpRecovered (pointDistMatrix P) (medianWeights 2) 1 ∧
      IsLpRecovered (pointDistMatrix P) (kSumWeights 2 2) 1 := by
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0]]
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
      simp [P] at h
    · have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
      simp [P] at h
    · rfl
  have hP_free : IsPointFreeOfEquidistance P := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ _
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp at h₁ h₂ ; exact ⟨rfl, rfl⟩
  have hP_ncol : NoThreeCollinear P := by
    intro i j k hij hik hjk
    omega
  have hsum_eq : ∑ r ∈ Finset.univ.erase 0, medianWeights 2 r = medianWeights 2 0 := by
    simp [medianWeights_apply]
  have hrec : IsLpRecovered (pointDistMatrix P) (medianWeights 2) 1 :=
    isLpRecovered_pointDistMatrix_medianWeights_one (by decide) P
  refine ⟨P, hP_inj, hP_free, hP_ncol, by simp [medianWeights_apply], hsum_eq, hrec, ?_⟩
  simpa [kSumWeights_self_eq_medianWeights] using hrec

/-- Explicit four-point non-degenerate Euclidean plane configuration `{(0, 0), (3, 0), (0, 4),
(-5, 12)}` satisfying `Function.Injective`, `IsPointFreeOfEquidistance`, and
`NoThreeCollinear`. -/
noncomputable def fourPointWitness : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[3, 0], !₂[0, 4], !₂[-5, 12]]

lemma fourPointWitness_def :
    fourPointWitness = ![!₂[0, 0], !₂[3, 0], !₂[0, 4], !₂[-5, 12]] := rfl

private def fourPointCoordX : Fin 4 → ℤ := ![0, 3, 0, -5]

private def fourPointCoordY : Fin 4 → ℤ := ![0, 0, 4, 12]

private def fourPointSqDistNat : Fin 4 → Fin 4 → ℕ := fun i j ↦
  Int.natAbs ((fourPointCoordX i - fourPointCoordX j) ^ 2 +
    (fourPointCoordY i - fourPointCoordY j) ^ 2)

private lemma fourPointWitness_apply_zero (i : Fin 4) :
    fourPointWitness i 0 = (fourPointCoordX i : ℝ) := by
  fin_cases i <;> simp [fourPointWitness, fourPointCoordX]

private lemma fourPointWitness_apply_one (i : Fin 4) :
    fourPointWitness i 1 = (fourPointCoordY i : ℝ) := by
  fin_cases i <;> simp [fourPointWitness, fourPointCoordY]

private lemma fourPointWitness_dist_sq (i j : Fin 4) :
    dist (fourPointWitness i) (fourPointWitness j) ^ 2 = (fourPointSqDistNat i j : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    fourPointWitness_apply_zero, fourPointWitness_apply_zero,
    fourPointWitness_apply_one, fourPointWitness_apply_one]
  have hnonneg : 0 ≤ (fourPointCoordX i - fourPointCoordX j) ^ 2 +
      (fourPointCoordY i - fourPointCoordY j) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcast : ((fourPointSqDistNat i j : ℤ) : ℝ) =
      ((fourPointCoordX i - fourPointCoordX j : ℤ) : ℝ) ^ 2 +
        ((fourPointCoordY i - fourPointCoordY j : ℤ) : ℝ) ^ 2 := by
    rw [fourPointSqDistNat, Int.natAbs_of_nonneg hnonneg]
    push_cast
    ring
  simpa using hcast.symm

lemma injective_fourPointWitness : Function.Injective fourPointWitness := by
  intro i j hij
  by_contra hne
  have hsq : (fourPointSqDistNat i j : ℝ) = 0 := by
    rw [← fourPointWitness_dist_sq, hij, dist_self]
    norm_num
  have hnat : fourPointSqDistNat i j = 0 := by exact_mod_cast hsq
  have hpos : ∀ a b : Fin 4, a ≠ b → 0 < fourPointSqDistNat a b := by decide
  exact (hpos i j hne).ne' hnat

lemma isPointFreeOfEquidistance_fourPointWitness :
    IsPointFreeOfEquidistance fourPointWitness := by
  intro i₁ j₁ i₂ j₂ h₁ h₂ hdist
  have hsq_eq : (fourPointSqDistNat i₁ j₁ : ℝ) = (fourPointSqDistNat i₂ j₂ : ℝ) := by
    rw [← fourPointWitness_dist_sq, ← fourPointWitness_dist_sq, hdist]
  have hnat : fourPointSqDistNat i₁ j₁ = fourPointSqDistNat i₂ j₂ := Nat.cast_injective hsq_eq
  have hdec : ∀ a₁ b₁ a₂ b₂ : Fin 4, a₁ < b₁ → a₂ < b₂ →
      fourPointSqDistNat a₁ b₁ = fourPointSqDistNat a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁; fin_cases a₁ <;> (dsimp only; decide)
  exact hdec i₁ j₁ i₂ j₂ h₁ h₂ hnat

lemma noThreeCollinear_fourPointWitness : NoThreeCollinear fourPointWitness := by
  intro i j k hij hik hjk
  refine not_collinear_of_det_ne_zero ?_
  let detZ : Fin 4 → Fin 4 → Fin 4 → ℤ := fun a b c ↦
    (fourPointCoordX b - fourPointCoordX a) * (fourPointCoordY c - fourPointCoordY a) -
      (fourPointCoordY b - fourPointCoordY a) * (fourPointCoordX c - fourPointCoordX a)
  have hdet_ne : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → detZ a b c ≠ 0 := by decide
  have hreal_eq :
      (fourPointWitness j 0 - fourPointWitness i 0) *
          (fourPointWitness k 1 - fourPointWitness i 1) -
        (fourPointWitness j 1 - fourPointWitness i 1) *
          (fourPointWitness k 0 - fourPointWitness i 0) = (detZ i j k : ℝ) := by
    simp only [fourPointWitness_apply_zero, fourPointWitness_apply_one, detZ]
    push_cast
    ring
  rw [hreal_eq]
  exact Int.cast_ne_zero.mpr (hdet_ne i j k hij hik hjk)

/-- Joint intended-domain non-vacuity and separation theorem in the Euclidean plane:
`fourPointWitness` simultaneously satisfies injectivity, `IsPointFreeOfEquidistance`, and
`NoThreeCollinear`, recovers integrality for `M_1`, and fails to recover integrality for `S_1^2`,
`S_2^2`, `C_1`, `C_2`, and `D_2^{1/4}`. -/
theorem exists_intendedDomain_witness_fin4_euclidean :
    ∃ (P : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      Function.Injective P ∧
      IsPointFreeOfEquidistance P ∧
      NoThreeCollinear P ∧
      IsLpRecovered (pointDistMatrix P) (medianWeights 4) 1 ∧
      ¬ IsLpRecovered (pointDistMatrix P) (kSumWeights 4 2) 1 ∧
      ¬ IsLpRecovered (pointDistMatrix P) (kSumWeights 4 2) 2 ∧
      ¬ IsLpRecovered (pointDistMatrix P) (centerWeights 4) 1 ∧
      ¬ IsLpRecovered (pointDistMatrix P) (centerWeights 4) 2 ∧
      ¬ IsLpRecovered (pointDistMatrix P) (centdianWeights 4 (1 / 4)) 2 := by
  refine ⟨fourPointWitness, injective_fourPointWitness, isPointFreeOfEquidistance_fourPointWitness,
    noThreeCollinear_fourPointWitness, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isLpRecovered_pointDistMatrix_medianWeights_one (by decide) fourPointWitness
  · exact not_isLpRecovered_euclidean_twoSum (by decide) (by decide) (by decide)
      injective_fourPointWitness isPointFreeOfEquidistance_fourPointWitness
      noThreeCollinear_fourPointWitness
  · exact not_isLpRecovered_euclidean_twoSum (by decide) (by decide) (by decide)
      injective_fourPointWitness isPointFreeOfEquidistance_fourPointWitness
      noThreeCollinear_fourPointWitness
  · exact not_isLpRecovered_centerWeights (by decide) (by decide)
      injective_fourPointWitness isPointFreeOfEquidistance_fourPointWitness
  · exact not_isLpRecovered_centerWeights (by decide) (by decide)
      injective_fourPointWitness isPointFreeOfEquidistance_fourPointWitness
  · exact not_isLpRecovered_centdianWeights (by decide) (by decide)
      injective_fourPointWitness isPointFreeOfEquidistance_fourPointWitness
      (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2510_09166
