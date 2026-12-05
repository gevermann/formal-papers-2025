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

public import Papers.arxiv_2510_09166.Formulations

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Primal–Dual Certificates and the Ordered Contribution Function

This module formalizes under standard Lean axioms Section 4.1 of V. Blanco, D. Laborda, and
M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*
(`arXiv:2510.09166v1`):

## Main declarations

- **Integrality recovery in DOMP**: `IsLpRecovered` (Definition 2), together with equivalences
  connecting mixed-integer BEP optimality, LP BEP optimality, and `IsDompOptimal`
  (`isBepIpOptimal_of_isBepIpFeasible_of_isBepLpOptimal`,
  `isDompOptimal_openCenterSet_of_isBepIpFeasible_of_isBepLpOptimal`,
  `isBepLpOptimal_of_isLpRecovered_of_isBepIpOptimal`).
- **Dual LP formulation**: `dualObj`, `IsDualFeasible`, `IsDualOptimal` (`eq:lp-d`), exact
  four-term primal–dual objective gap identity `bepObj_sub_dualObj_eq`, weak duality
  `dualObj_le_bepObj`, complementary slackness characterizations
  (`bepObj_eq_dualObj_iff_compSlack`, `bepObj_eq_dualObj_iff_binary_compSlack`), and
  unconditional strong LP duality (`exists_isDualOptimal_of_isBepLpOptimal`).
- **Ordered contribution function**: `sortingPermMatrix`, `dualBeta`, `orderedContribution`
  (`def:ocf`, `eq:ocf`), and beta-tightening (`isDualFeasible_dualBeta`, `isDualOptimal_dualBeta`).
- **Primal–dual integrality recovery characterization**: `IsOcfCertificate`, forward necessity
  (`bepLpOptimal_imp_exists_ocf`, `bepLpOptimal_imp_exists_doublyStochastic_ocf`), sorting-matrix
  converse sufficiency (`ocf_converse_isBepLpOptimal`, `ocf_converse_of_isClosestAssignment`),
  strict uniqueness (`eq_of_isDualOptimal_of_strict_ocf`, `eq_of_isSortingPerm_of_strict_ocf`),
  and the single-center `p = 1` specialization (`IsSingleCenterOcfCertificate`,
  `isOcfCertificate_iff_isSingleCenterOcfCertificate`).

## Source correspondence

- `IsLpRecovered` corresponds to Definition 2 in `contents.tex` lines 227–230.
- `dualObj`, `IsDualFeasible`, and `IsDualOptimal` correspond to `eq:lp-d` in `contents.tex`
  lines 232–241.
- `orderedContribution` and `dualBeta` correspond to Definition `def:ocf` (`eq:ocf`) in
  `contents.tex` lines 244–257.
- Forward, converse, and strict-uniqueness recovery theorems correspond to `th:ocf` (`eq:th1`–
  `eq:th4`, `eq:cs1`–`eq:cs4`, `eq:condition1`–`eq:condition3`) in `contents.tex` lines 262–299.
- `IsSingleCenterOcfCertificate` and its equivalence correspond to the Single Center remark
  (`eq:singleth1`–`eq:singleth2`) in `contents.tex` lines 307–313.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-! ### Integrality recovery in DOMP -/

section Recovery

/-- An instance `(d, lam, p)` of `p`-DOMP is LP-recovered when the BEP linear programming
relaxation admits an optimal solution satisfying the mixed-integer constraints. -/
def IsLpRecovered {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ) : Prop :=
  ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ),
    IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v

lemma isLpRecovered_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ) :
    IsLpRecovered d lam p ↔
      ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ),
        IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v := Iff.rfl

@[simp, grind =]
lemma isLpRecovered_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ) :
    IsLpRecovered d lam p ↔
      ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ),
        IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v := Iff.rfl

/-- Any mixed-integer BEP-feasible solution that is optimal for the LP relaxation is also optimal
for the BEP MILP. -/
theorem isBepIpOptimal_of_isBepIpFeasible_of_isBepLpOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v) :
    IsBepIpOptimal d lam p y z u v :=
  ⟨hIp, fun y' z' u' v' h' ↦ ((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp).2 y' z' u' v'
    h'.isBepLpFeasible⟩

/-- Under non-increasing nonnegative weights and `1 ≤ p`, any mixed-integer BEP-feasible solution
that is LP-optimal induces an optimal `p`-DOMP center set `openCenterSet y` with matching
objective value. -/
theorem isDompOptimal_openCenterSet_of_isBepIpFeasible_of_isBepLpOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) (hp : 1 ≤ p) {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v) :
    IsDompOptimal d lam p (openCenterSet y) ∧
      ∀ hQ : (openCenterSet y).Nonempty,
        orderedMedian d lam (openCenterSet y) hQ = bepObj u v :=
  isDompOptimal_openCenterSet_of_isBepIpOptimal hlam hlam_nonneg hp
    (isBepIpOptimal_of_isBepIpFeasible_of_isBepLpOptimal hIp hLp)

/-- If `(d, lam, p)` is LP-recovered, then every BEP MILP-optimal solution is also optimal for
the LP relaxation. -/
theorem isBepLpOptimal_of_isLpRecovered_of_isBepIpOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hrec : IsLpRecovered d lam p) (hIpOpt : IsBepIpOptimal d lam p y z u v) :
    IsBepLpOptimal d lam p y z u v := by
  obtain ⟨y₀, z₀, u₀, v₀, hIp₀, hLp₀⟩ := (isLpRecovered_iff _ _ _).1 hrec
  obtain ⟨hIp, hIp_min⟩ := (isBepIpOptimal_iff _ _ _ _ _ _ _).1 hIpOpt
  obtain ⟨_, hLp_min⟩ := (isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp₀
  refine (isBepLpOptimal_iff _ _ _ _ _ _ _).2 ⟨hIp.isBepLpFeasible, fun y' z' u' v' h' ↦ ?_⟩
  exact (hIp_min y₀ z₀ u₀ v₀ hIp₀).trans (hLp_min y' z' u' v' h')

/-- LP recovery holds if and only if some tuple is simultaneously BEP MILP-optimal and BEP
LP-optimal. -/
theorem isLpRecovered_iff_exists_isBepIpOptimal_and_isBepLpOptimal {m : ℕ}
    (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ) :
    IsLpRecovered d lam p ↔
      ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ),
        IsBepIpOptimal d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v := by
  constructor
  · rintro ⟨y, z, u, v, hIp, hLp⟩
    exact ⟨y, z, u, v, isBepIpOptimal_of_isBepIpFeasible_of_isBepLpOptimal hIp hLp, hLp⟩
  · rintro ⟨y, z, u, v, hIpOpt, hLp⟩
    exact ⟨y, z, u, v, ((isBepIpOptimal_iff _ _ _ _ _ _ _).1 hIpOpt).1, hLp⟩

/-- When `(d, lam, p)` is LP-recovered, any BEP MILP-optimal solution and any BEP LP-optimal
solution have equal objective value. -/
theorem bepObj_eq_of_isLpRecovered_of_isBepIpOptimal_of_isBepLpOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y z_y : Fin m → ℝ} {z z_z : Matrix (Fin m) (Fin m) ℝ} {u v u' v' : Fin m → ℝ}
    (hrec : IsLpRecovered d lam p) (hIpOpt : IsBepIpOptimal d lam p y z u v)
    (hLpOpt : IsBepLpOptimal d lam p z_y z_z u' v') :
    bepObj u v = bepObj u' v' := by
  have hLp := isBepLpOptimal_of_isLpRecovered_of_isBepIpOptimal hrec hIpOpt
  exact le_antisymm
    (((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp).2 z_y z_z u' v'
      ((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLpOpt).1)
    (((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLpOpt).2 y z u v
      ((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp).1)

/-- Any BEP LP-feasible instance automatically satisfies `p ≤ m`. -/
lemma card_le_of_isBepLpFeasible {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hfeas : IsBepLpFeasible d lam p y z u v) : p ≤ m := by
  obtain ⟨hy, _, hcon⟩ := (isBepLpFeasible_iff _ _ _ _ _ _ _).1 hfeas
  obtain ⟨_, _, hsum, _⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon
  have hle : (p : ℝ) ≤ (m : ℝ) := by
    calc
      (p : ℝ) = ∑ j : Fin m, y j := hsum.symm
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
          (((isUnitIntervalVec_iff y).1 hy) j).2
      _ = (m : ℝ) := by simp
  exact_mod_cast hle

/-- Under binary row-stochastic assignment `z`, if `z i j₀ = 1` then `assignedCost d z i = d i j₀`.
-/
lemma assignedCost_eq_of_isBinaryMat_eq_one {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} (hz : IsBinaryMat z)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, z i j = 1) {i j₀ : Fin m} (hz1 : z i j₀ = 1) :
    assignedCost d z i = d i j₀ := by
  have hz0 : ∀ j : Fin m, j ≠ j₀ → z i j = 0 := fun j hj ↦ by
    refine ((isBinaryMat_iff z).1 hz i j).resolve_right fun h1 ↦ ?_
    have hnonneg : ∀ k : Fin m, 0 ≤ z i k := fun k ↦ by
      rcases (isBinaryMat_iff z).1 hz i k with h | h <;> simp [h]
    have hge : (2 : ℝ) ≤ ∑ k : Fin m, z i k := by
      calc
        (2 : ℝ) = ∑ k ∈ ({j₀, j} : Finset (Fin m)), z i k := by
          rw [Finset.sum_pair hj.symm, hz1, h1]; norm_num
        _ ≤ ∑ k : Fin m, z i k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun k _ _ ↦ hnonneg k
    linarith [hrow i]
  rw [assignedCost_def, Finset.sum_eq_single j₀]
  · simp [hz1]
  · intro j _ hj; simp [hz0 j hj]
  · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim

end Recovery

/-! ### Dual LP formulation, weak duality, complementary slackness, and strong duality -/

section DualLP

/-- Objective `\sum_i \alpha_i - p \omega` of the dual BEP linear program. -/
def dualObj {m : ℕ} (p : ℕ) (α : Fin m → ℝ) (ω : ℝ) : ℝ :=
  (∑ i : Fin m, α i) - (p : ℝ) * ω

lemma dualObj_def {m : ℕ} (p : ℕ) (α : Fin m → ℝ) (ω : ℝ) :
    dualObj p α ω = (∑ i : Fin m, α i) - (p : ℝ) * ω := rfl

@[simp, grind =]
lemma dualObj_apply {m : ℕ} (p : ℕ) (α : Fin m → ℝ) (ω : ℝ) :
    dualObj p α ω = (∑ i : Fin m, α i) - (p : ℝ) * ω := rfl

/-- Dual feasibility predicate for the dual of the BEP LP relaxation. -/
def IsDualFeasible {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j : Fin m, α i ≤ β i j + ∑ r : Fin m, lam r * σ i r * d i j) ∧
    (∀ j : Fin m, ∑ i : Fin m, β i j ≤ ω) ∧
    (∀ r : Fin m, ∑ i : Fin m, σ i r = 1) ∧
    (∀ i : Fin m, ∑ r : Fin m, σ i r = 1) ∧
    (∀ i j : Fin m, 0 ≤ β i j) ∧
    (∀ i r : Fin m, 0 ≤ σ i r)

lemma isDualFeasible_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsDualFeasible d lam α β ω σ ↔
      (∀ i j : Fin m, α i ≤ β i j + ∑ r : Fin m, lam r * σ i r * d i j) ∧
        (∀ j : Fin m, ∑ i : Fin m, β i j ≤ ω) ∧
        (∀ r : Fin m, ∑ i : Fin m, σ i r = 1) ∧
        (∀ i : Fin m, ∑ r : Fin m, σ i r = 1) ∧
        (∀ i j : Fin m, 0 ≤ β i j) ∧
        (∀ i r : Fin m, 0 ≤ σ i r) := Iff.rfl

@[simp, grind =]
lemma isDualFeasible_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsDualFeasible d lam α β ω σ ↔
      (∀ i j : Fin m, α i ≤ β i j + ∑ r : Fin m, lam r * σ i r * d i j) ∧
        (∀ j : Fin m, ∑ i : Fin m, β i j ≤ ω) ∧
        (∀ r : Fin m, ∑ i : Fin m, σ i r = 1) ∧
        (∀ i : Fin m, ∑ r : Fin m, σ i r = 1) ∧
        (∀ i j : Fin m, 0 ≤ β i j) ∧
        (∀ i r : Fin m, 0 ≤ σ i r) := Iff.rfl

/-- Any dual feasible `σ` lies in `doublyStochastic ℝ (Fin m)`. -/
lemma IsDualFeasible.mem_doublyStochastic {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (h : IsDualFeasible d lam α β ω σ) :
    σ ∈ doublyStochastic ℝ (Fin m) := by
  obtain ⟨_, _, hcol, hrow, _, hnonneg⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 h
  exact mem_doublyStochastic_iff_sum.2 ⟨hnonneg, hrow, hcol⟩

/-- Any dual feasible `(α, β, σ)` satisfies `α i ≤ β i j + permWeight lam σ i * d i j`. -/
lemma IsDualFeasible.le_beta_add_permWeight {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (h : IsDualFeasible d lam α β ω σ) (i j : Fin m) :
    α i ≤ β i j + permWeight lam σ i * d i j := by
  have hle := ((isDualFeasible_iff _ _ _ _ _ _).1 h).1 i j
  have hsum : ∑ r : Fin m, lam r * σ i r * d i j = permWeight lam σ i * d i j := by
    rw [permWeight_def, Finset.sum_mul]
  rwa [← hsum]

/-- Dual optimality predicate for the dual of the BEP LP relaxation. -/
def IsDualOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsDualFeasible d lam α β ω σ ∧
    ∀ α' β' ω' σ', IsDualFeasible d lam α' β' ω' σ' → dualObj p α' ω' ≤ dualObj p α ω

lemma isDualOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsDualOptimal d lam p α β ω σ ↔
      IsDualFeasible d lam α β ω σ ∧
        ∀ α' β' ω' σ', IsDualFeasible d lam α' β' ω' σ' → dualObj p α' ω' ≤ dualObj p α ω :=
  Iff.rfl

@[simp, grind =]
lemma isDualOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsDualOptimal d lam p α β ω σ ↔
      IsDualFeasible d lam α β ω σ ∧
        ∀ α' β' ω' σ', IsDualFeasible d lam α' β' ω' σ' → dualObj p α' ω' ≤ dualObj p α ω :=
  Iff.rfl

/-- Exact four-term primal–dual objective gap identity between any equality-feasible primal and
dual configurations. -/
theorem bepObj_sub_dualObj_eq {m p : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hz_row : ∀ i : Fin m, ∑ j : Fin m, z i j = 1)
    (hy_sum : ∑ j : Fin m, y j = (p : ℝ))
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ}
    (hσ_col : ∀ r : Fin m, ∑ i : Fin m, σ i r = 1)
    (hσ_row : ∀ i : Fin m, ∑ r : Fin m, σ i r = 1) :
    bepObj u v - dualObj p α ω =
      (∑ i : Fin m, ∑ r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i)) +
      (∑ i : Fin m, ∑ j : Fin m, z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i)) +
      (∑ i : Fin m, ∑ j : Fin m, β i j * (y j - z i j)) +
      (∑ j : Fin m, y j * (ω - ∑ i : Fin m, β i j)) := by
  have hs1 : ∑ i : Fin m, ∑ r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) =
      bepObj u v - ∑ i : Fin m, ∑ r : Fin m, ∑ j : Fin m, σ i r * (lam r * (z i j * d i j)) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hu : ∑ i : Fin m, ∑ r : Fin m, σ i r * u i = ∑ i : Fin m, u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hσ_row i, one_mul]
    have hv : ∑ i : Fin m, ∑ r : Fin m, σ i r * v r = ∑ r : Fin m, v r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_mul, hσ_col r, one_mul]
    have hlam : ∑ i : Fin m, ∑ r : Fin m, σ i r * (lam r * assignedCost d z i) =
        ∑ i : Fin m, ∑ r : Fin m, ∑ j : Fin m, σ i r * (lam r * (z i j * d i j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [assignedCost_def, Finset.mul_sum, Finset.mul_sum]
    rw [hu, hv, hlam, bepObj_def]
  have hs2 : ∑ i : Fin m, ∑ j : Fin m,
        z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) =
      (∑ i : Fin m, ∑ j : Fin m, z i j * β i j) +
        (∑ i : Fin m, ∑ r : Fin m, ∑ j : Fin m, σ i r * (lam r * (z i j * d i j))) -
        (∑ i : Fin m, α i) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hα : ∑ i : Fin m, ∑ j : Fin m, z i j * α i = ∑ i : Fin m, α i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hz_row i, one_mul]
    have hlam : ∑ i : Fin m, ∑ j : Fin m, z i j * ∑ r : Fin m, lam r * σ i r * d i j =
        ∑ i : Fin m, ∑ r : Fin m, ∑ j : Fin m, σ i r * (lam r * (z i j * d i j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hα, hlam]
  have hs3 : ∑ i : Fin m, ∑ j : Fin m, β i j * (y j - z i j) =
      (∑ i : Fin m, ∑ j : Fin m, β i j * y j) - ∑ i : Fin m, ∑ j : Fin m, z i j * β i j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hs4 : ∑ j : Fin m, y j * (ω - ∑ i : Fin m, β i j) =
      (p : ℝ) * ω - ∑ i : Fin m, ∑ j : Fin m, β i j * y j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hω : ∑ j : Fin m, y j * ω = (p : ℝ) * ω := by
      rw [← Finset.sum_mul, hy_sum]
    have hβ : ∑ j : Fin m, y j * ∑ i : Fin m, β i j = ∑ i : Fin m, ∑ j : Fin m, β i j * y j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hω, hβ]
  rw [hs1, hs2, hs3, hs4, dualObj_def]
  ring

/-- Weak LP duality between the BEP LP relaxation and its dual `IsDualFeasible`. -/
theorem dualObj_le_bepObj {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hP : IsBepLpFeasible d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ) :
    dualObj p α ω ≤ bepObj u v := by
  obtain ⟨hy, hz, hcon⟩ := (isBepLpFeasible_iff _ _ _ _ _ _ _).1 hP
  obtain ⟨hrow, hzy, hysum, hepi⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon
  obtain ⟨hα, hβω, hσc, hσr, hβ0, hσ0⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hD
  have hgap := bepObj_sub_dualObj_eq d lam hrow hysum hσc hσr (u := u) (v := v) (α := α) (β := β)
    (ω := ω)
  have ht1 : 0 ≤ ∑ i : Fin m, ∑ r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hσ0 i r) (sub_nonneg.2 (by simpa [assignedCost_def] using hepi i r))
  have ht2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (((isUnitIntervalMat_iff z).1 hz) i j).1 (sub_nonneg.2 (hα i j))
  have ht3 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, β i j * (y j - z i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hβ0 i j) (sub_nonneg.2 (hzy i j))
  have ht4 : 0 ≤ ∑ j : Fin m, y j * (ω - ∑ i : Fin m, β i j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (((isUnitIntervalVec_iff y).1 hy) j).1 (sub_nonneg.2 (hβω j))
  linarith

/-- Complementary slackness characterization of zero duality gap between BEP LP-feasible and dual
feasible solutions. -/
theorem bepObj_eq_dualObj_iff_compSlack {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hP : IsBepLpFeasible d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ) :
    bepObj u v = dualObj p α ω ↔
      (∀ i j : Fin m, β i j * (z i j - y j) = 0) ∧
      (∀ i j : Fin m, z i j * (α i - β i j - ∑ r : Fin m, lam r * σ i r * d i j) = 0) ∧
      (∀ j : Fin m, y j * (∑ i : Fin m, β i j - ω) = 0) ∧
      (∀ i r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) = 0) := by
  obtain ⟨hy, hz, hcon⟩ := (isBepLpFeasible_iff _ _ _ _ _ _ _).1 hP
  obtain ⟨hrow, hzy, hysum, hepi⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon
  obtain ⟨hα, hβω, hσc, hσr, hβ0, hσ0⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hD
  have hgap := bepObj_sub_dualObj_eq d lam hrow hysum hσc hσr (u := u) (v := v) (α := α) (β := β)
    (ω := ω)
  have ht1_nn : ∀ i : Fin m,
      0 ≤ ∑ r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) := fun i ↦
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hσ0 i r) (sub_nonneg.2 (by simpa [assignedCost_def] using hepi i r))
  have ht2_nn : ∀ i : Fin m,
      0 ≤ ∑ j : Fin m, z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (((isUnitIntervalMat_iff z).1 hz) i j).1 (sub_nonneg.2 (hα i j))
  have ht3_nn : ∀ i : Fin m, 0 ≤ ∑ j : Fin m, β i j * (y j - z i j) := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ0 i j) (sub_nonneg.2 (hzy i j))
  have ht4_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ y j * (ω - ∑ i : Fin m, β i j) :=
    fun j _ ↦ mul_nonneg (((isUnitIntervalVec_iff y).1 hy) j).1 (sub_nonneg.2 (hβω j))
  have h1_nn : 0 ≤ ∑ i : Fin m, ∑ r : Fin m,
      σ i r * (u i + v r - lam r * assignedCost d z i) := Finset.sum_nonneg fun i _ ↦ ht1_nn i
  have h2_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) :=
    Finset.sum_nonneg fun i _ ↦ ht2_nn i
  have h3_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, β i j * (y j - z i j) :=
    Finset.sum_nonneg fun i _ ↦ ht3_nn i
  have h4_nn : 0 ≤ ∑ j : Fin m, y j * (ω - ∑ i : Fin m, β i j) := Finset.sum_nonneg ht4_nn
  constructor
  · intro hEq
    have hs1 : ∑ i : Fin m, ∑ r : Fin m,
        σ i r * (u i + v r - lam r * assignedCost d z i) = 0 := by linarith
    have hs2 : ∑ i : Fin m, ∑ j : Fin m,
        z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) = 0 := by linarith
    have hs3 : ∑ i : Fin m, ∑ j : Fin m, β i j * (y j - z i j) = 0 := by linarith
    have hs4 : ∑ j : Fin m, y j * (ω - ∑ i : Fin m, β i j) = 0 := by linarith
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_, fun i r ↦ ?_⟩
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ ht3_nn a).1 hs3 i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hβ0 i b) (sub_nonneg.2 (hzy i b))).1 hi j (Finset.mem_univ j)
      linarith [show β i j * (z i j - y j) = -(β i j * (y j - z i j)) by ring]
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ ht2_nn a).1 hs2 i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (((isUnitIntervalMat_iff z).1 hz) i b).1 (sub_nonneg.2 (hα i b))).1 hi j
          (Finset.mem_univ j)
      linarith [show z i j * (α i - β i j - ∑ r : Fin m, lam r * σ i r * d i j) =
        -(z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i)) by ring]
    · have hj := (Finset.sum_eq_zero_iff_of_nonneg ht4_nn).1 hs4 j (Finset.mem_univ j)
      linarith [show y j * (∑ i : Fin m, β i j - ω) = -(y j * (ω - ∑ i : Fin m, β i j)) by ring]
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ ht1_nn a).1 hs1 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hσ0 i b) (sub_nonneg.2 (by simpa [assignedCost_def] using hepi i b))).1 hi r
          (Finset.mem_univ r)
  · rintro ⟨hc1, hc2, hc3, hc4⟩
    have hs1 : ∑ i : Fin m, ∑ r : Fin m,
        σ i r * (u i + v r - lam r * assignedCost d z i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦ hc4 i r
    have hs2 : ∑ i : Fin m, ∑ j : Fin m,
        z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        linarith [hc2 i j, show z i j * (β i j + (∑ r : Fin m, lam r * σ i r * d i j) - α i) =
          -(z i j * (α i - β i j - ∑ r : Fin m, lam r * σ i r * d i j)) by ring]
    have hs3 : ∑ i : Fin m, ∑ j : Fin m, β i j * (y j - z i j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        linarith [hc1 i j, show β i j * (y j - z i j) = -(β i j * (z i j - y j)) by ring]
    have hs4 : ∑ j : Fin m, y j * (ω - ∑ i : Fin m, β i j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have h := hc3 j
        linarith [show y j * (ω - ∑ i : Fin m, β i j) = -(y j * (∑ i : Fin m, β i j - ω)) by ring]
    linarith

/-- Complementary slackness certifies primal LP optimality for `(y, z, u, v)`. -/
theorem isBepLpOptimal_of_compSlack {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hP : IsBepLpFeasible d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ)
    (hcs : bepObj u v = dualObj p α ω) : IsBepLpOptimal d lam p y z u v :=
  (isBepLpOptimal_iff _ _ _ _ _ _ _).2
    ⟨hP, fun _ _ _ _ hP' ↦ hcs.le.trans (dualObj_le_bepObj hP' hD)⟩

/-- Complementary slackness certifies dual LP optimality for `(α, β, ω, σ)`. -/
theorem isDualOptimal_of_compSlack {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hP : IsBepLpFeasible d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ)
    (hcs : bepObj u v = dualObj p α ω) : IsDualOptimal d lam p α β ω σ :=
  (isDualOptimal_iff _ _ _ _ _ _ _).2
    ⟨hD, fun _ _ _ _ hD' ↦ (dualObj_le_bepObj hP hD').trans_eq hcs⟩

/-- Simplified complementary slackness characterization when `(y, z, u, v)` is mixed-integer BEP
feasible. -/
theorem bepObj_eq_dualObj_iff_binary_compSlack {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ) :
    bepObj u v = dualObj p α ω ↔
      (∀ i j : Fin m, y j = 1 → z i j = 0 → β i j = 0) ∧
      (∀ i j : Fin m, z i j = 1 → β i j = α i - ∑ r : Fin m, lam r * σ i r * d i j) ∧
      (∀ j : Fin m, y j = 1 → ∑ i : Fin m, β i j = ω) ∧
      (∀ i r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) = 0) := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  obtain ⟨_, hzy, _, _⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon
  rw [bepObj_eq_dualObj_iff_compSlack hIp.isBepLpFeasible hD]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · refine ⟨fun hc1 i j hy1 hz0 ↦ by have h := hc1 i j; rw [hy1, hz0] at h; linarith,
      fun h i j ↦ ?_⟩
    rcases (isBinaryVec_iff y).1 hy j with hy0 | hy1
    · have hz0 : z i j = 0 := ((isBinaryMat_iff z).1 hz i j).resolve_right
        fun h1 ↦ by linarith [hzy i j]
      simp [hy0, hz0]
    · rcases (isBinaryMat_iff z).1 hz i j with hz0 | hz1
      · rw [h i j hy1 hz0, zero_mul]
      · simp [hy1, hz1]
  · refine ⟨fun hc2 i j hz1 ↦ by have h := hc2 i j; rw [hz1, one_mul] at h; linarith,
      fun h i j ↦ ?_⟩
    rcases (isBinaryMat_iff z).1 hz i j with hz0 | hz1
    · simp [hz0]
    · rw [hz1, one_mul, h i j hz1]; ring
  · refine ⟨fun hc3 j hy1 ↦ by have h := hc3 j; rw [hy1, one_mul] at h; linarith,
      fun h j ↦ ?_⟩
    rcases (isBinaryVec_iff y).1 hy j with hy0 | hy1
    · simp [hy0]
    · rw [hy1, one_mul, h j hy1]; ring

section LpStrongDuality

open scoped Matrix

private abbrev BepVar (m : ℕ) := (Fin m ⊕ (Fin m × Fin m)) ⊕ (Fin m ⊕ Fin m)

private abbrev BepRow (m : ℕ) :=
  ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit)) ⊕
    ((Fin m ⊕ (Fin m × Fin m)) ⊕ ((Fin m × Fin m) ⊕ (Fin m × Fin m)))

private def packBepVar {m : ℕ} (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) : BepVar m → ℝ
  | .inl (.inl j) => y j
  | .inl (.inr (i, j)) => z i j
  | .inr (.inl i) => u i
  | .inr (.inr r) => v r

private def bepMatrix {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    Matrix (BepRow m) (BepVar m) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | .inl (.inl (.inl i)) =>
        match col with | .inl (.inr (i', _)) => if i' = i then 1 else 0 | _ => 0
    | .inl (.inl (.inr i)) =>
        match col with | .inl (.inr (i', _)) => if i' = i then -1 else 0 | _ => 0
    | .inl (.inr (.inl ())) => match col with | .inl (.inl _) => 1 | _ => 0
    | .inl (.inr (.inr ())) => match col with | .inl (.inl _) => -1 | _ => 0
    | .inr (.inl (.inl j)) => match col with | .inl (.inl j') => if j' = j then 1 else 0 | _ => 0
    | .inr (.inl (.inr (i, j))) =>
        match col with
        | .inl (.inr (i', j')) => if i' = i then (if j' = j then 1 else 0) else 0
        | _ => 0
    | .inr (.inr (.inl (i, j))) =>
        match col with
        | .inl (.inl j') => if j' = j then 1 else 0
        | .inl (.inr (i', j')) => if i' = i then (if j' = j then -1 else 0) else 0
        | _ => 0
    | .inr (.inr (.inr (i, r))) =>
        match col with
        | .inl (.inr (i', j)) => if i' = i then -(lam r * d i j) else 0
        | .inr (.inl i') => if i' = i then 1 else 0
        | .inr (.inr r') => if r' = r then 1 else 0
        | _ => 0

private def bepRhs {m : ℕ} (p : ℕ) : BepRow m → ℝ
  | .inl (.inl (.inl _)) => 1
  | .inl (.inl (.inr _)) => -1
  | .inl (.inr (.inl ())) => (p : ℝ)
  | .inl (.inr (.inr ())) => -(p : ℝ)
  | _ => 0

private def bepCost {m : ℕ} : BepVar m → ℝ
  | .inr (.inl _) => 1
  | .inr (.inr _) => 1
  | _ => 0

private lemma bepCost_dotProduct_eq {m : ℕ} (x : BepVar m → ℝ) :
    (bepCost (m := m)) ⬝ᵥ x =
      bepObj (fun i ↦ x (.inr (.inl i))) (fun r ↦ x (.inr (.inr r))) := by
  simp [dotProduct, Fintype.sum_sum_type, bepCost]

private lemma bepMatrix_mulVec_packBepVar_of_isLocAlloc {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hfeas : IsBepLpFeasible d lam p y z u v) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (bepMatrix d lam) (bepRhs p)
      (packBepVar y z u v) := by
  obtain ⟨hy, hz, hcon⟩ := (isBepLpFeasible_iff _ _ _ _ _ _ _).1 hfeas
  obtain ⟨hrow, hzy, hysum, hepi⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon
  intro row
  rcases row with ((i | i) | (_ | _)) | ((j | ⟨i, j⟩) | (⟨i, j⟩ | ⟨i, r⟩))
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, packBepVar, hrow i]
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, packBepVar, hrow i]
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, bepMatrix, packBepVar, hysum]
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, bepMatrix, packBepVar, hysum]
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, bepMatrix, packBepVar,
      (((isUnitIntervalVec_iff y).1 hy) j).1]
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, packBepVar, (((isUnitIntervalMat_iff z).1 hz) i j).1]
  · simp [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, packBepVar]
    linarith [hzy i j]
  · simp only [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, Matrix.of_apply, packBepVar, zero_mul, Finset.sum_const_zero, zero_add,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmul :
        (∑ x : Fin m, ∑ x_1 : Fin m,
          if x = i then -(lam r * d i x_1) * z x x_1 else 0) =
          -(lam r * ∑ j : Fin m, z i j * d i j) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h := hepi i r
    linarith [hmul]

private lemma exists_unitInterval_locAlloc_of_nonneg {m p : ℕ} (hpm : p ≤ m)
    {y : Fin m → ℝ} (hy0 : ∀ j : Fin m, 0 ≤ y j) (hysum : ∑ j : Fin m, y j = (p : ℝ))
    {z : Matrix (Fin m) (Fin m) ℝ} (hz0 : ∀ i j : Fin m, 0 ≤ z i j)
    (hzrow : ∀ i : Fin m, ∑ j : Fin m, z i j = 1) (hzy : ∀ i j : Fin m, z i j ≤ y j) :
    ∃ y' : Fin m → ℝ, IsUnitIntervalVec y' ∧ IsUnitIntervalMat z ∧
      IsLocAllocConstraints p y' z := by
  have hz_unit : IsUnitIntervalMat z := (isUnitIntervalMat_iff z).2 fun i j ↦ ⟨hz0 i j, by
    calc
      z i j ≤ ∑ j' : Fin m, z i j' :=
        Finset.single_le_sum (fun j' _ ↦ hz0 i j') (Finset.mem_univ j)
      _ = 1 := hzrow i⟩
  let yc : Fin m → ℝ := fun j ↦ min (y j) 1
  have hyc0 : ∀ j : Fin m, 0 ≤ yc j := fun j ↦ le_min (hy0 j) zero_le_one
  have hyc1 : ∀ j : Fin m, yc j ≤ 1 := fun j ↦ min_le_right _ _
  have hzyc : ∀ i j : Fin m, z i j ≤ yc j := fun i j ↦
    le_min (hzy i j) (((isUnitIntervalMat_iff z).1 hz_unit) i j).2
  let S : ℝ := ∑ j : Fin m, yc j
  have hSp : S ≤ (p : ℝ) := by
    calc
      S ≤ ∑ j : Fin m, y j := Finset.sum_le_sum fun j _ ↦ min_le_left _ _
      _ = (p : ℝ) := hysum
  have hSm : S ≤ (m : ℝ) := hSp.trans (Nat.cast_le.2 hpm)
  rcases eq_or_lt_of_le hSm with hSeq | hSlt
  · have hpm_eq : (p : ℝ) = (m : ℝ) := le_antisymm (Nat.cast_le.2 hpm) (hSeq.symm.trans_le hSp)
    refine ⟨yc, (isUnitIntervalVec_iff yc).2 fun j ↦ ⟨hyc0 j, hyc1 j⟩, hz_unit,
      (isLocAllocConstraints_iff p yc z).2 ⟨hzrow, hzyc, hSeq.trans hpm_eq.symm⟩⟩
  · let t : ℝ := ((p : ℝ) - S) / ((m : ℝ) - S)
    have hden_pos : 0 < (m : ℝ) - S := sub_pos.2 hSlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hSp) hden_pos.le
    have hpm_real : (p : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hpm
    have ht1 : t ≤ 1 := (div_le_one hden_pos).2 (by linarith)
    let y' : Fin m → ℝ := fun j ↦ yc j + t * (1 - yc j)
    refine ⟨y', (isUnitIntervalVec_iff y').2 fun j ↦ ⟨?_, ?_⟩, hz_unit,
      (isLocAllocConstraints_iff p y' z).2 ⟨hzrow, fun i j ↦ ?_, ?_⟩⟩
    · exact add_nonneg (hyc0 j) (mul_nonneg ht0 (sub_nonneg.2 (hyc1 j)))
    · have hmul : t * (1 - yc j) ≤ 1 * (1 - yc j) :=
        mul_le_mul_of_nonneg_right ht1 (sub_nonneg.2 (hyc1 j))
      linarith
    · exact (hzyc i j).trans (le_add_of_nonneg_right (mul_nonneg ht0 (sub_nonneg.2 (hyc1 j))))
    · have hsum_rem : ∑ j : Fin m, (1 - yc j) = (m : ℝ) - S := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fin]
      calc
        ∑ j : Fin m, (yc j + t * (1 - yc j))
          = S + t * ∑ j : Fin m, (1 - yc j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = S + t * ((m : ℝ) - S) := by rw [hsum_rem]
        _ = S + ((p : ℝ) - S) := by rw [div_mul_cancel₀ _ hden_pos.ne']
        _ = (p : ℝ) := by ring

private lemma bepLpFeasible_of_unrestrictedPrimal {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hpm : p ≤ m) {x : BepVar m → ℝ}
    (hx : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (bepMatrix d lam) (bepRhs p) x) :
    ∃ y' : Fin m → ℝ,
      IsBepLpFeasible d lam p y'
        (Matrix.of fun i j ↦ x (.inl (.inr (i, j))))
        (fun i ↦ x (.inr (.inl i))) (fun r ↦ x (.inr (.inr r))) := by
  let y : Fin m → ℝ := fun j ↦ x (.inl (.inl j))
  let z : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ x (.inl (.inr (i, j)))
  let u : Fin m → ℝ := fun i ↦ x (.inr (.inl i))
  let v : Fin m → ℝ := fun r ↦ x (.inr (.inr r))
  have hz_row : ∀ i : Fin m, ∑ j : Fin m, z i j = 1 := fun i ↦ by
    have h1 := hx (.inl (.inl (.inl i)))
    have h2 := hx (.inl (.inl (.inr i)))
    simp only [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul,
      one_mul, neg_mul] at h1 h2
    rw [Finset.sum_comm] at h1 h2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
    have h1' : 1 ≤ ∑ j : Fin m, z i j := by simpa [z] using h1
    have h2' : -1 ≤ -∑ j : Fin m, z i j := by simpa [z, Finset.sum_neg_distrib] using h2
    linarith
  have hy_sum : ∑ j : Fin m, y j = (p : ℝ) := by
    have h1 := hx (.inl (.inr (.inl ())))
    have h2 := hx (.inl (.inr (.inr ())))
    simp only [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul,
      neg_mul] at h1 h2
    have h2' : -(p : ℝ) ≤ -∑ j : Fin m, y j := by
      simpa [y, Finset.sum_neg_distrib] using h2
    linarith
  have hy0 : ∀ j : Fin m, 0 ≤ y j := fun j ↦ by
    have h := hx (.inr (.inl (.inl j)))
    simpa [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      bepMatrix, Matrix.of_apply, y] using h
  have hz0 : ∀ i j : Fin m, 0 ≤ z i j := fun i j ↦ by
    have h := hx (.inr (.inl (.inr (i, j))))
    simpa [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, Matrix.of_apply, z] using h
  have hzy : ∀ i j : Fin m, z i j ≤ y j := fun i j ↦ by
    have h := hx (.inr (.inr (.inl (i, j))))
    simp only [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul,
      neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type] at h
    have h' : 0 ≤ y j + -z i j := by
      simpa [y, z] using h
    linarith
  have hepi : ∀ i r : Fin m, lam r * assignedCost d z i ≤ u i + v r := fun i r ↦ by
    have h := hx (.inr (.inr (.inr (i, r))))
    simp only [bepRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have hsum :
        (∑ i' : Fin m, ∑ j : Fin m, if i' = i then -(lam r * d i j) * z i' j else 0) =
          -(lam r * assignedCost d z i) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, assignedCost_def,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [z, Matrix.of_apply]
        ring
    have h' : 0 ≤ (∑ i' : Fin m, ∑ j : Fin m, if i' = i then -(lam r * d i j) * z i' j else 0) +
        (u i + v r) := by
      simpa [u, v, z] using h
    linarith [hsum]
  obtain ⟨y', hy'_unit, hz_unit, hloc⟩ :=
    exists_unitInterval_locAlloc_of_nonneg hpm hy0 hy_sum hz0 hz_row hzy
  exact ⟨y', (isBepLpFeasible_iff _ _ _ _ _ _ _).2 ⟨hy'_unit, hz_unit, hloc, hepi⟩⟩

private lemma dualFeasible_of_unrestrictedDual {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {μ : BepRow m → ℝ}
    (hμ : LinearProgramming.IsUnrestrictedIneqDualFeasible (bepMatrix d lam) (bepCost (m := m)) μ) :
    let α : Fin m → ℝ := fun i ↦ μ (.inl (.inl (.inl i))) - μ (.inl (.inl (.inr i)))
    let β : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ μ (.inr (.inr (.inl (i, j))))
    let ω : ℝ := μ (.inl (.inr (.inr ()))) - μ (.inl (.inr (.inl ())))
    let σ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i r ↦ μ (.inr (.inr (.inr (i, r))))
    IsDualFeasible d lam α β ω σ ∧ dualObj p α ω = (bepRhs (m := m) p) ⬝ᵥ μ := by
  obtain ⟨hT, hμ0⟩ := (LinearProgramming.isUnrestrictedIneqDualFeasible_iff).1 hμ
  let α : Fin m → ℝ := fun i ↦ μ (.inl (.inl (.inl i))) - μ (.inl (.inl (.inr i)))
  let β : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ μ (.inr (.inr (.inl (i, j))))
  let ω : ℝ := μ (.inl (.inr (.inr ()))) - μ (.inl (.inr (.inl ())))
  let σ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i r ↦ μ (.inr (.inr (.inr (i, r))))
  have hcol_y : ∀ j : Fin m,
      μ (.inl (.inr (.inl ()))) - μ (.inl (.inr (.inr ()))) +
        μ (.inr (.inl (.inl j))) + ∑ i : Fin m, β i j = 0 := fun j ↦ by
    have hc := congrFun hT (.inl (.inl j))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, ite_mul, one_mul, neg_mul, Fintype.sum_unique, bepCost] at hc
    have h1 : ∑ j' : Fin m, (if j = j' then μ (.inr (.inl (.inl j'))) else 0) =
        μ (.inr (.inl (.inl j))) := by simp
    have h2 : ∑ i : Fin m, ∑ j' : Fin m,
        (if j = j' then μ (.inr (.inr (.inl (i, j')))) else 0) =
        ∑ i : Fin m, β i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [β]
    rw [h1, h2] at hc
    change μ (.inl (.inr (.inl ()))) + -μ (.inl (.inr (.inr ()))) +
      (μ (.inr (.inl (.inl j))) + ∑ i : Fin m, β i j) = 0 at hc
    linarith
  have hcol_z : ∀ i j : Fin m,
      α i + μ (.inr (.inl (.inr (i, j)))) - β i j -
        ∑ r : Fin m, lam r * σ i r * d i j = 0 := fun i j ↦ by
    have hc := congrFun hT (.inl (.inr (i, j)))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, ite_mul, one_mul, neg_mul, bepCost] at hc
    have hα_pos : ∑ i' : Fin m, (if i = i' then μ (.inl (.inl (.inl i'))) else 0) =
        μ (.inl (.inl (.inl i))) := by simp
    have hα_neg : ∑ i' : Fin m, (if i = i' then -μ (.inl (.inl (.inr i'))) else 0) =
        -μ (.inl (.inl (.inr i))) := by simp
    have hz0 : ∑ i' : Fin m, ∑ j' : Fin m,
        (if i = i' then if j = j' then μ (.inr (.inl (.inr (i', j')))) else 0 else 0) =
        μ (.inr (.inl (.inr (i, j)))) := by simp
    have hβ_term : ∑ i' : Fin m, ∑ j' : Fin m,
        (if i = i' then if j = j' then -μ (.inr (.inr (.inl (i', j')))) else 0 else 0) =
        -β i j := by simp [β]
    have hepi_term : ∑ i' : Fin m, ∑ r : Fin m,
        (if i = i' then -(lam r * d i' j * μ (.inr (.inr (.inr (i', r))))) else 0) =
        -∑ r : Fin m, lam r * σ i r * d i j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [σ, Matrix.of_apply]
      ring
    rw [hα_pos, hα_neg, hz0, hβ_term, hepi_term] at hc
    linarith [show α i = μ (.inl (.inl (.inl i))) - μ (.inl (.inl (.inr i))) by rfl]
  have hcol_u : ∀ i : Fin m, ∑ r : Fin m, σ i r = 1 := fun i ↦ by
    have hc := congrFun hT (.inr (.inl i))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, ite_mul, one_mul, bepCost] at hc
    rw [Finset.sum_comm] at hc
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hc
    simpa [σ] using hc
  have hcol_v : ∀ r : Fin m, ∑ i : Fin m, σ i r = 1 := fun r ↦ by
    have hc := congrFun hT (.inr (.inr r))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, bepMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, ite_mul, one_mul, bepCost] at hc
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hc
    simpa [σ] using hc
  refine ⟨(isDualFeasible_iff _ _ _ _ _ _).2 ⟨fun i j ↦ ?_, fun j ↦ ?_, hcol_v, hcol_u,
    fun i j ↦ hμ0 _, fun i r ↦ hμ0 _⟩, ?_⟩
  · linarith [hcol_z i j, hμ0 (.inr (.inl (.inr (i, j))))]
  · linarith [hcol_y j, hμ0 (.inr (.inl (.inl j)))]
  · simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, bepRhs, zero_mul,
      Finset.sum_const_zero, add_zero, one_mul, neg_mul]
    rw [dualObj_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring

end LpStrongDuality

/-- Strong LP duality for the BEP LP relaxation: every BEP LP-optimal solution admits a dual
optimal solution `(α, β, ω, σ)` attaining the exact same objective value. -/
theorem exists_isDualOptimal_of_isBepLpOptimal {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hopt : IsBepLpOptimal d lam p y z u v) :
    ∃ (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
      (σ : Matrix (Fin m) (Fin m) ℝ),
      IsDualOptimal d lam p α β ω σ ∧ dualObj p α ω = bepObj u v := by
  obtain ⟨hP, hmin⟩ := (isBepLpOptimal_iff _ _ _ _ _ _ _).1 hopt
  have hpm : p ≤ m := card_le_of_isBepLpFeasible hP
  have hfeas : ∃ x : BepVar m → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (bepMatrix d lam) (bepRhs p) x :=
    ⟨packBepVar y z u v, bepMatrix_mulVec_packBepVar_of_isLocAlloc hP⟩
  have hbound : ∀ x : BepVar m → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (bepMatrix d lam) (bepRhs p) x →
      bepObj u v ≤ (bepCost (m := m)) ⬝ᵥ x := fun x hx ↦ by
    obtain ⟨y', hP'⟩ := bepLpFeasible_of_unrestrictedPrimal hpm hx
    rw [bepCost_dotProduct_eq]
    exact hmin y' _ _ _ hP'
  obtain ⟨μ, hμ_feas, hμ_le⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le hfeas hbound
  obtain ⟨hD, hDobj⟩ := dualFeasible_of_unrestrictedDual hμ_feas
  have hEq : dualObj p (fun i ↦ μ (.inl (.inl (.inl i))) - μ (.inl (.inl (.inr i))))
      (μ (.inl (.inr (.inr ()))) - μ (.inl (.inr (.inl ())))) = bepObj u v :=
    le_antisymm (dualObj_le_bepObj hP hD) (by linarith [hDobj, hμ_le])
  exact ⟨_, _, _, _, isDualOptimal_of_compSlack hP hD hEq.symm, hEq⟩

/-- Any BEP LP-optimal solution and any dual optimal solution have identical objective values. -/
lemma dualObj_eq_bepObj_of_optimal {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hP : IsBepLpOptimal d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualOptimal d lam p α β ω σ) :
    dualObj p α ω = bepObj u v := by
  obtain ⟨α₀, β₀, ω₀, σ₀, hD₀, hEq₀⟩ := exists_isDualOptimal_of_isBepLpOptimal hP
  exact le_antisymm
    (dualObj_le_bepObj ((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hP).1
      ((isDualOptimal_iff _ _ _ _ _ _ _).1 hD).1)
    (hEq₀.symm.trans_le
      (((isDualOptimal_iff _ _ _ _ _ _ _).1 hD).2 α₀ β₀ ω₀ σ₀
        ((isDualOptimal_iff _ _ _ _ _ _ _).1 hD₀).1))

end DualLP

/-! ### Ordered contribution function and beta-tightening -/

section OrderedContribution

/-- Permutation matrix placing point `i` at sorted rank `σ.symm i`, i.e., entry `(i, r)` equals
`1` when `σ r = i` and `0` otherwise. -/
def sortingPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  σ⁻¹.permMatrix ℝ

lemma sortingPermMatrix_def {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    sortingPermMatrix σ = σ⁻¹.permMatrix ℝ := rfl

@[simp, grind =]
lemma sortingPermMatrix_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i r : Fin m) :
    sortingPermMatrix σ i r = if σ r = i then 1 else 0 := by
  simp only [sortingPermMatrix_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.Perm.inv_def]
  by_cases h : σ r = i
  · subst h; simp
  · simp [h, Equiv.symm_apply_eq, Ne.symm h]

lemma sortingPermMatrix_mem_doublyStochastic {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    sortingPermMatrix σ ∈ doublyStochastic ℝ (Fin m) := by
  rw [sortingPermMatrix_def]; exact permMatrix_mem_doublyStochastic

lemma isBinaryMat_sortingPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsBinaryMat (sortingPermMatrix σ) := (isBinaryMat_iff _).2 fun i r ↦ by
  by_cases h : σ r = i <;> simp [h]

lemma sum_col_sortingPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin m) :
    ∑ i : Fin m, sortingPermMatrix σ i r = 1 :=
  sum_col_of_mem_doublyStochastic (sortingPermMatrix_mem_doublyStochastic σ) r

lemma sum_row_sortingPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    ∑ r : Fin m, sortingPermMatrix σ i r = 1 :=
  sum_row_of_mem_doublyStochastic (sortingPermMatrix_mem_doublyStochastic σ) i

lemma sortingPermMatrix_nonneg {m : ℕ} (σ : Equiv.Perm (Fin m)) (i r : Fin m) :
    0 ≤ sortingPermMatrix σ i r :=
  nonneg_of_mem_doublyStochastic (sortingPermMatrix_mem_doublyStochastic σ)

@[grind =]
lemma permWeight_sortingPermMatrix {m : ℕ} (lam : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (i : Fin m) :
    permWeight lam (sortingPermMatrix σ) i = lam (σ.symm i) := by
  rw [sortingPermMatrix_def]
  exact permWeight_permMatrix lam σ⁻¹ i

lemma sum_lam_sigma_mul_eq_permWeight {m : ℕ} (lam : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (d : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ∑ r : Fin m, lam r * σ i r * d i j = permWeight lam σ i * d i j := by
  rw [permWeight_def, Finset.sum_mul]

lemma sum_lam_sortingPermMatrix_mul {m : ℕ} (lam : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (d : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ∑ r : Fin m, lam r * sortingPermMatrix σ i r * d i j = lam (σ.symm i) * d i j := by
  rw [sum_lam_sigma_mul_eq_permWeight, permWeight_sortingPermMatrix]

/-- Tightened dual potential `\beta'_{ij} = \max(\alpha_i - \sum_r \lambda_r \sigma_{ir} d_{ij},
0)` associated to dual variables `(\alpha, \sigma)`. -/
def dualBeta {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ max (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0

lemma dualBeta_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    dualBeta d lam α σ = Matrix.of fun i j ↦ max (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0 :=
  rfl

@[simp, grind =]
lemma dualBeta_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    dualBeta d lam α σ i j = max (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0 := rfl

lemma dualBeta_nonneg {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : 0 ≤ dualBeta d lam α σ i j := le_max_right _ _

lemma le_dualBeta_add {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    α i ≤ dualBeta d lam α σ i j + ∑ r : Fin m, lam r * σ i r * d i j := by
  rw [dualBeta_apply]; linarith [le_max_left (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0]

lemma dualBeta_eq_max_sub_permWeight {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    dualBeta d lam α σ i j = max (α i - permWeight lam σ i * d i j) 0 := by
  rw [dualBeta_apply, sum_lam_sigma_mul_eq_permWeight]

lemma dualBeta_sortingPermMatrix {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    dualBeta d lam α (sortingPermMatrix σ) i j = max (α i - lam (σ.symm i) * d i j) 0 := by
  rw [dualBeta_apply, sum_lam_sortingPermMatrix_mul]

/-- The ordered contribution function
`C_\sigma^\alpha(j) = \sum_i \max(\alpha_i - \sum_r \lambda_r \sigma_{ir} d_{ij}, 0)` measuring the
total ordered contribution received by point `j`. -/
def orderedContribution {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin m, max (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0

lemma orderedContribution_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    orderedContribution d lam α σ j =
      ∑ i : Fin m, max (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0 := rfl

@[simp, grind =]
lemma orderedContribution_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    orderedContribution d lam α σ j =
      ∑ i : Fin m, max (α i - ∑ r : Fin m, lam r * σ i r * d i j) 0 := rfl

lemma orderedContribution_nonneg {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : 0 ≤ orderedContribution d lam α σ j :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

lemma orderedContribution_eq_sum_dualBeta {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    orderedContribution d lam α σ j = ∑ i : Fin m, dualBeta d lam α σ i j := rfl

lemma orderedContribution_eq_sum_max_sub_permWeight {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    orderedContribution d lam α σ j = ∑ i : Fin m, max (α i - permWeight lam σ i * d i j) 0 := by
  simp_rw [orderedContribution_apply, sum_lam_sigma_mul_eq_permWeight]

lemma orderedContribution_sortingPermMatrix {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam α : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    orderedContribution d lam α (sortingPermMatrix σ) j =
      ∑ i : Fin m, max (α i - lam (σ.symm i) * d i j) 0 := by
  simp_rw [orderedContribution_apply, sum_lam_sortingPermMatrix_mul]

/-- Any dual feasible `(α, β, ω, σ)` dominates the tightened potential `dualBeta d lam α σ`. -/
lemma dualBeta_le_of_isDualFeasible {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsDualFeasible d lam α β ω σ) (i j : Fin m) :
    dualBeta d lam α σ i j ≤ β i j := by
  obtain ⟨hα, _, _, _, hβ0, _⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hD
  rw [dualBeta_apply]; exact max_le (by linarith [hα i j]) (hβ0 i j)

/-- For any dual feasible `(α, β, ω, σ)`, `orderedContribution d lam α σ j ≤ ω` for every `j`. -/
lemma orderedContribution_le_of_isDualFeasible {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ) (j : Fin m) :
    orderedContribution d lam α σ j ≤ ω := by
  have hβω := ((isDualFeasible_iff _ _ _ _ _ _).1 hD).2.1 j
  rw [orderedContribution_eq_sum_dualBeta]
  exact (Finset.sum_le_sum fun i _ ↦ dualBeta_le_of_isDualFeasible hD i j).trans hβω

/-- Replacing `β` by `dualBeta d lam α σ` preserves dual feasibility. -/
theorem isDualFeasible_dualBeta {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsDualFeasible d lam α β ω σ) :
    IsDualFeasible d lam α (dualBeta d lam α σ) ω σ := by
  obtain ⟨_, _, hσc, hσr, _, hσ0⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hD
  exact (isDualFeasible_iff _ _ _ _ _ _).2 ⟨le_dualBeta_add d lam α σ,
    fun j ↦ (orderedContribution_eq_sum_dualBeta d lam α σ j).symm ▸
      orderedContribution_le_of_isDualFeasible hD j,
    hσc, hσr, dualBeta_nonneg d lam α σ, hσ0⟩

/-- Replacing `β` by `dualBeta d lam α σ` preserves dual optimality. -/
theorem isDualOptimal_dualBeta {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hopt : IsDualOptimal d lam p α β ω σ) :
    IsDualOptimal d lam p α (dualBeta d lam α σ) ω σ :=
  (isDualOptimal_iff _ _ _ _ _ _ _).2
    ⟨isDualFeasible_dualBeta ((isDualOptimal_iff _ _ _ _ _ _ _).1 hopt).1,
      ((isDualOptimal_iff _ _ _ _ _ _ _).1 hopt).2⟩

/-- Any doubly stochastic `σ` and upper bound `ω` dominating `orderedContribution d lam α σ` yield
a dual feasible tuple `(α, dualBeta d lam α σ, ω, σ)`. -/
theorem isDualFeasible_dualBeta_of_doublyStochastic {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam α : Fin m → ℝ) {ω : ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hσ : σ ∈ doublyStochastic ℝ (Fin m))
    (hω : ∀ j : Fin m, orderedContribution d lam α σ j ≤ ω) :
    IsDualFeasible d lam α (dualBeta d lam α σ) ω σ :=
  (isDualFeasible_iff _ _ _ _ _ _).2 ⟨le_dualBeta_add d lam α σ,
    fun j ↦ (orderedContribution_eq_sum_dualBeta d lam α σ j).symm ▸ hω j,
    fun r ↦ sum_col_of_mem_doublyStochastic hσ r,
    fun i ↦ sum_row_of_mem_doublyStochastic hσ i,
    dualBeta_nonneg d lam α σ, fun _ _ ↦ nonneg_of_mem_doublyStochastic hσ⟩

end OrderedContribution

/-! ### Primal–dual ordered contribution characterization and single-center reduction -/

section OcfCharacterization

/-- Ordered contribution primal–dual optimality conditions for a location–allocation `(y, z)`
and dual parameters `(α, σ)`. -/
def IsOcfCertificate {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ j ∈ openCenterSet y, ∀ j' ∈ openCenterSet y,
    orderedContribution d lam α σ j = orderedContribution d lam α σ j') ∧
  (∀ i ∉ openCenterSet y, ∀ j ∈ openCenterSet y,
    orderedContribution d lam α σ i ≤ orderedContribution d lam α σ j) ∧
  (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j = 1 → ∑ r : Fin m, lam r * σ i r * d i j ≤ α i) ∧
  (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 → α i ≤ ∑ r : Fin m, lam r * σ i r * d i j)

lemma isOcfCertificate_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsOcfCertificate d lam y z α σ ↔
      (∀ j ∈ openCenterSet y, ∀ j' ∈ openCenterSet y,
        orderedContribution d lam α σ j = orderedContribution d lam α σ j') ∧
      (∀ i ∉ openCenterSet y, ∀ j ∈ openCenterSet y,
        orderedContribution d lam α σ i ≤ orderedContribution d lam α σ j) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j = 1 →
        ∑ r : Fin m, lam r * σ i r * d i j ≤ α i) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 →
        α i ≤ ∑ r : Fin m, lam r * σ i r * d i j) := Iff.rfl

@[simp, grind =]
lemma isOcfCertificate_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsOcfCertificate d lam y z α σ ↔
      (∀ j ∈ openCenterSet y, ∀ j' ∈ openCenterSet y,
        orderedContribution d lam α σ j = orderedContribution d lam α σ j') ∧
      (∀ i ∉ openCenterSet y, ∀ j ∈ openCenterSet y,
        orderedContribution d lam α σ i ≤ orderedContribution d lam α σ j) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j = 1 →
        ∑ r : Fin m, lam r * σ i r * d i j ≤ α i) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 →
        α i ≤ ∑ r : Fin m, lam r * σ i r * d i j) := Iff.rfl

/-- Strict ordered contribution conditions enforcing uniqueness of optimal LP location and
assignment decisions. -/
def IsStrictOcfCertificate {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ j ∈ openCenterSet y, ∀ j' ∈ openCenterSet y,
    orderedContribution d lam α σ j = orderedContribution d lam α σ j') ∧
  (∀ i ∉ openCenterSet y, ∀ j ∈ openCenterSet y,
    orderedContribution d lam α σ i < orderedContribution d lam α σ j) ∧
  (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j = 1 → ∑ r : Fin m, lam r * σ i r * d i j < α i) ∧
  (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 → α i < ∑ r : Fin m, lam r * σ i r * d i j)

lemma isStrictOcfCertificate_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsStrictOcfCertificate d lam y z α σ ↔
      (∀ j ∈ openCenterSet y, ∀ j' ∈ openCenterSet y,
        orderedContribution d lam α σ j = orderedContribution d lam α σ j') ∧
      (∀ i ∉ openCenterSet y, ∀ j ∈ openCenterSet y,
        orderedContribution d lam α σ i < orderedContribution d lam α σ j) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j = 1 →
        ∑ r : Fin m, lam r * σ i r * d i j < α i) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 →
        α i < ∑ r : Fin m, lam r * σ i r * d i j) := Iff.rfl

@[simp, grind =]
lemma isStrictOcfCertificate_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsStrictOcfCertificate d lam y z α σ ↔
      (∀ j ∈ openCenterSet y, ∀ j' ∈ openCenterSet y,
        orderedContribution d lam α σ j = orderedContribution d lam α σ j') ∧
      (∀ i ∉ openCenterSet y, ∀ j ∈ openCenterSet y,
        orderedContribution d lam α σ i < orderedContribution d lam α σ j) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j = 1 →
        ∑ r : Fin m, lam r * σ i r * d i j < α i) ∧
      (∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 →
        α i < ∑ r : Fin m, lam r * σ i r * d i j) := Iff.rfl

lemma IsStrictOcfCertificate.isOcfCertificate {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (h : IsStrictOcfCertificate d lam y z α σ) :
    IsOcfCertificate d lam y z α σ := by
  obtain ⟨h1, h2, h3, h4⟩ := (isStrictOcfCertificate_iff _ _ _ _ _ _).1 h
  exact (isOcfCertificate_iff _ _ _ _ _ _).2
    ⟨h1, fun i hi j hj ↦ (h2 i hi j hj).le, fun j hj i hzij ↦ (h3 j hj i hzij).le,
      fun j hj i hzij ↦ (h4 j hj i hzij).le⟩

/-- Strengthened forward direction of the ordered contribution characterization: any mixed-integer
BEP solution optimal for the LP relaxation admits a doubly stochastic dual optimal pair `(α, σ)`
and dual value `ω` satisfying `IsOcfCertificate`, matching contributions `ω` on open centers, and
primal–dual epigraph complementary slackness. -/
theorem bepLpOptimal_imp_exists_doublyStochastic_ocf {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v) :
    ∃ (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ),
      σ ∈ doublyStochastic ℝ (Fin m) ∧
      IsDualOptimal d lam p α (dualBeta d lam α σ) ω σ ∧
      dualObj p α ω = bepObj u v ∧
      IsOcfCertificate d lam y z α σ ∧
      (∀ j ∈ openCenterSet y, orderedContribution d lam α σ j = ω) ∧
      (∀ i r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) = 0) := by
  obtain ⟨α, β, ω, σ, hDualOpt, hEq⟩ := exists_isDualOptimal_of_isBepLpOptimal hLp
  have hDualOpt' := isDualOptimal_dualBeta hDualOpt
  have hDualFeas' := ((isDualOptimal_iff _ _ _ _ _ _ _).1 hDualOpt').1
  obtain ⟨hc1, hc2, hc3, hc4⟩ :=
    (bepObj_eq_dualObj_iff_binary_compSlack hIp hDualFeas').1 hEq.symm
  have hz_bin := ((isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp).2.1
  have hQ_eq : ∀ j ∈ openCenterSet y, orderedContribution d lam α σ j = ω := fun j hj ↦ by
    rw [orderedContribution_eq_sum_dualBeta]; exact hc3 j ((mem_openCenterSet_iff y j).1 hj)
  refine ⟨α, σ, ω, hDualFeas'.mem_doublyStochastic, hDualOpt', hEq,
    (isOcfCertificate_iff _ _ _ _ _ _).2 ⟨fun j hj j' hj' ↦ ?_, fun i _ j hj ↦ ?_,
      fun j _ i hzij ↦ ?_, fun j hj i hzne ↦ ?_⟩, hQ_eq, hc4⟩
  · rw [hQ_eq j hj, hQ_eq j' hj']
  · rw [hQ_eq j hj]; exact orderedContribution_le_of_isDualFeasible hDualFeas' i
  · linarith [hc2 i j hzij, dualBeta_nonneg d lam α σ i j]
  · have hz0 : z i j = 0 := ((isBinaryMat_iff z).1 hz_bin i j).resolve_right hzne
    have hβ0 : dualBeta d lam α σ i j = 0 := hc1 i j ((mem_openCenterSet_iff y j).1 hj) hz0
    linarith [((isDualFeasible_iff _ _ _ _ _ _).1 hDualFeas').1 i j]

/-- Forward direction of the ordered contribution characterization: any mixed-integer BEP solution
optimal for the LP relaxation admits `(α, σ)` satisfying `IsOcfCertificate`. -/
theorem bepLpOptimal_imp_exists_ocf {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v) :
    ∃ (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ), IsOcfCertificate d lam y z α σ := by
  obtain ⟨α, σ, _, _, _, _, hocf, _, _⟩ := bepLpOptimal_imp_exists_doublyStochastic_ocf hIp hLp
  exact ⟨α, σ, hocf⟩

/-- Converse direction of the ordered contribution characterization with full primal–dual
certificate output: under non-increasing `lam`, if `σ` sorts `assignedCost d z` and
`(α, sortingPermMatrix σ)` satisfies `IsOcfCertificate`, then `(y, z)` extends to an LP-optimal,
MILP-optimal, and dual-optimal primal–dual pair achieving `orderedMedianVec lam (assignedCost d z)`.
-/
theorem ocf_converse_dual_and_bepLpOptimal {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) {α : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (assignedCost d z) σ)
    (hocf : IsOcfCertificate d lam y z α (sortingPermMatrix σ)) :
    ∃ (u' v' : Fin m → ℝ) (ω : ℝ),
      IsBepIpFeasible d lam p y z u' v' ∧
      IsBepLpOptimal d lam p y z u' v' ∧
      IsBepIpOptimal d lam p y z u' v' ∧
      IsDualOptimal d lam p α (dualBeta d lam α (sortingPermMatrix σ)) ω (sortingPermMatrix σ) ∧
      dualObj p α ω = bepObj u' v' ∧
      bepObj u' v' = orderedMedianVec lam (assignedCost d z) ∧
      (∀ j ∈ openCenterSet y, orderedContribution d lam α (sortingPermMatrix σ) j = ω) := by
  classical
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  obtain ⟨hloc, _⟩ := (isBepConstraints_def _ _ _ _ _ _ _).1 hcon
  obtain ⟨h1, h2, h3, h4⟩ := (isOcfCertificate_iff _ _ _ _ _ _).1 hocf
  let σM : Matrix (Fin m) (Fin m) ℝ := sortingPermMatrix σ
  let β : Matrix (Fin m) (Fin m) ℝ := dualBeta d lam α σM
  let ω : ℝ :=
    if hQ : (openCenterSet y).Nonempty then orderedContribution d lam α σM hQ.choose else 0
  have hQ_eq : ∀ j ∈ openCenterSet y, orderedContribution d lam α σM j = ω := fun j hj ↦ by
    have hQ : (openCenterSet y).Nonempty := ⟨j, hj⟩
    rw [show ω = orderedContribution d lam α σM hQ.choose from dite_eq_left hQ]
    exact h1 j hj hQ.choose hQ.choose_spec
  have hω_ge : ∀ j : Fin m, orderedContribution d lam α σM j ≤ ω := fun j ↦ by
    obtain ⟨j₀, hj₀Q, _, _⟩ := exists_unique_assigned_center hy hz hloc j
    rw [← hQ_eq j₀ hj₀Q]
    by_cases hjQ : j ∈ openCenterSet y
    · exact (h1 j hjQ j₀ hj₀Q).le
    · exact h2 j hjQ j₀ hj₀Q
  have hDualFeas : IsDualFeasible d lam α β ω σM :=
    isDualFeasible_dualBeta_of_doublyStochastic d lam α (sortingPermMatrix_mem_doublyStochastic σ)
      hω_ge
  let δ : Fin m → ℝ := assignedCost d z
  let u' : Fin m → ℝ := bepDualU lam δ
  let v' : Fin m → ℝ := bepDualV lam δ
  have hIp' : IsBepIpFeasible d lam p y z u' v' :=
    (isBepIpFeasible_iff _ _ _ _ _ _ _).2
      ⟨hy, hz, ⟨hloc, mul_le_bepDualU_add_bepDualV hlam δ⟩⟩
  have hcs1 : ∀ i j : Fin m, y j = 1 → z i j = 0 → β i j = 0 := fun i j hy1 hz0 ↦ by
    have hle := h4 j ((mem_openCenterSet_iff y j).2 hy1) i (by simp [hz0])
    rw [show β i j = max (α i - ∑ r : Fin m, lam r * σM i r * d i j) 0 from rfl]
    exact max_eq_right (sub_nonpos.2 hle)
  have hcs2 : ∀ i j : Fin m,
      z i j = 1 → β i j = α i - ∑ r : Fin m, lam r * σM i r * d i j := fun i j hzij ↦ by
    have hy1 : y j = 1 := ((isBinaryVec_iff y).1 hy j).resolve_left fun hy0 ↦ by
      linarith [((isLocAllocConstraints_iff p y z).1 hloc).2.1 i j]
    have hle := h3 j ((mem_openCenterSet_iff y j).2 hy1) i hzij
    rw [show β i j = max (α i - ∑ r : Fin m, lam r * σM i r * d i j) 0 from rfl]
    exact max_eq_left (sub_nonneg.2 hle)
  have hcs3 : ∀ j : Fin m, y j = 1 → ∑ i : Fin m, β i j = ω := fun j hy1 ↦ by
    rw [← orderedContribution_eq_sum_dualBeta]; exact hQ_eq j ((mem_openCenterSet_iff y j).2 hy1)
  have hcs4 : ∀ i r : Fin m, σM i r * (u' i + v' r - lam r * δ i) = 0 := fun i r ↦ by
    by_cases hir : σ r = i
    · subst hir
      have huv := bepDualU_add_bepDualV_eq_of_isSortingPerm lam δ hσ r
      have hu' : u' (σ r) + v' r - lam r * δ (σ r) = 0 := by linarith
      rw [hu', mul_zero]
    · simp [σM, hir]
  have hObjEq : bepObj u' v' = dualObj p α ω :=
    (bepObj_eq_dualObj_iff_binary_compSlack hIp' hDualFeas).2 ⟨hcs1, hcs2, hcs3, hcs4⟩
  have hLp' := isBepLpOptimal_of_compSlack hIp'.isBepLpFeasible hDualFeas hObjEq
  exact ⟨u', v', ω, hIp', hLp',
    isBepIpOptimal_of_isBepIpFeasible_of_isBepLpOptimal hIp' hLp',
    isDualOptimal_of_compSlack hIp'.isBepLpFeasible hDualFeas hObjEq,
    hObjEq.symm, bepObj_bepDual_eq_orderedMedianVec lam δ, hQ_eq⟩

/-- Converse direction of the ordered contribution characterization: under non-increasing `lam`, a
sorting-permutation certificate `IsOcfCertificate d lam y z α (sortingPermMatrix σ)` guarantees
that `(y, z)` extends to an LP-optimal and MILP-optimal BEP solution (hence LP recovery). -/
theorem ocf_converse_isBepLpOptimal {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) {α : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (assignedCost d z) σ)
    (hocf : IsOcfCertificate d lam y z α (sortingPermMatrix σ)) :
    ∃ u' v' : Fin m → ℝ,
      IsBepIpOptimal d lam p y z u' v' ∧ IsBepLpOptimal d lam p y z u' v' := by
  obtain ⟨u', v', _, _, hLp', hIp', _, _, _, _⟩ :=
    ocf_converse_dual_and_bepLpOptimal hlam hIp hσ hocf
  exact ⟨u', v', hIp', hLp'⟩

/-- Closest-assignment specialization of `ocf_converse_isBepLpOptimal` using `closestDist`
directly. -/
theorem ocf_converse_of_isClosestAssignment {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hQ : (openCenterSet y).Nonempty)
    (hcl : IsClosestAssignment d y z) {α : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (closestDist d (openCenterSet y) hQ) σ)
    (hocf : IsOcfCertificate d lam y z α (sortingPermMatrix σ)) :
    ∃ u' v' : Fin m → ℝ,
      IsBepIpOptimal d lam p y z u' v' ∧ IsBepLpOptimal d lam p y z u' v' := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  have hass : assignedCost d z = closestDist d (openCenterSet y) hQ :=
    assignedCost_eq_closestDist_of_isClosestAssignment d hy hz hloc hcl hQ
  exact ocf_converse_isBepLpOptimal hlam hIp (hass ▸ hσ) hocf

/-- Strict-inequality uniqueness for any dual optimal certificate `(α, β, ω, σ)`: if non-open
centers satisfy `∑ i, β i k < ω` and unassigned pairs `(i, j)` with `j ∈ openCenterSet y` satisfy
`α i < ∑ r, lam r * σ i r * d i j`, then every BEP LP-optimal solution `(y', z', u', v')`
satisfies `y' = y` and `z' = z`. -/
theorem eq_of_isDualOptimal_of_strict {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) {α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hDual : IsDualOptimal d lam p α β ω σ)
    (h2 : ∀ k ∉ openCenterSet y, ∑ i : Fin m, β i k < ω)
    (h4 : ∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 →
      α i < ∑ r : Fin m, lam r * σ i r * d i j)
    {y' : Fin m → ℝ} {z' : Matrix (Fin m) (Fin m) ℝ} {u' v' : Fin m → ℝ}
    (hLp' : IsBepLpOptimal d lam p y' z' u' v') :
    y' = y ∧ z' = z := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  have hysum := ((isLocAllocConstraints_iff p y z).1 hloc).2.2
  have hP' := ((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp').1
  obtain ⟨hy', hz', hcon'⟩ := (isBepLpFeasible_iff _ _ _ _ _ _ _).1 hP'
  obtain ⟨hz'_row, hz'y', hy'sum, _⟩ := (isBepConstraints_iff _ _ _ _ _ _ _).1 hcon'
  have hDualFeas := ((isDualOptimal_iff _ _ _ _ _ _ _).1 hDual).1
  have hβ0 := ((isDualFeasible_iff _ _ _ _ _ _).1 hDualFeas).2.2.2.2.1
  have hEq' := (dualObj_eq_bepObj_of_optimal hLp' hDual).symm
  obtain ⟨_, hc2', hc3', _⟩ := (bepObj_eq_dualObj_iff_compSlack hP' hDualFeas).1 hEq'
  have hy'_off : ∀ k ∉ openCenterSet y, y' k = 0 := fun k hk ↦
    (mul_eq_zero.1 (hc3' k)).resolve_right (sub_ne_zero.2 (h2 k hk).ne)
  have hy'_on : ∀ j ∈ openCenterSet y, y' j = 1 := fun j hj ↦ by
    have hsum_on : ∑ k ∈ openCenterSet y, y' k = (p : ℝ) := by
      rw [Finset.sum_subset (Finset.subset_univ (openCenterSet y))
        fun k _ hk ↦ hy'_off k hk, hy'sum]
    have hcard : (openCenterSet y).card = p := card_openCenterSet_of_isBinaryVec hy hysum
    have hdiff0 : ∑ k ∈ openCenterSet y, (1 - y' k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hsum_on, sub_self]
    have hdiff_nn : ∀ k ∈ openCenterSet y, 0 ≤ 1 - y' k := fun k _ ↦
      sub_nonneg.2 (((isUnitIntervalVec_iff y').1 hy' k).2)
    linarith [(Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).1 hdiff0 j hj]
  have hy'_eq : y' = y := by
    ext k
    by_cases hk : k ∈ openCenterSet y
    · rw [hy'_on k hk, (mem_openCenterSet_iff y k).1 hk]
    · rw [hy'_off k hk]
      exact (((isBinaryVec_iff y).1 hy k).resolve_right
        fun h1 ↦ hk ((mem_openCenterSet_iff y k).2 h1)).symm
  have hz'_zero : ∀ i j : Fin m, z i j ≠ 1 → z' i j = 0 := fun i j hzne ↦ by
    by_cases hj : j ∈ openCenterSet y
    · have hlt : α i - β i j - ∑ r : Fin m, lam r * σ i r * d i j < 0 := by
        linarith [h4 j hj i hzne, hβ0 i j]
      exact (mul_eq_zero.1 (hc2' i j)).resolve_right hlt.ne
    · exact le_antisymm ((hz'y' i j).trans_eq (hy'_off j hj))
        (((isUnitIntervalMat_iff z').1 hz' i j).1)
  have hz'_eq : z' = z := by
    ext i j
    obtain ⟨j₀, _, hj₀1, hj₀0⟩ := exists_unique_assigned_center hy hz hloc i
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have hz'sum : ∑ k : Fin m, z' i k = z' i j := by
        rw [Finset.sum_eq_single j]
        · intro k _ hk; exact hz'_zero i k (by simp [hj₀0 k hk])
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      rw [hj₀1, ← hz'sum, hz'_row i]
    · rw [hj₀0 j hjj₀]; exact hz'_zero i j (by simp [hj₀0 j hjj₀])
  exact ⟨hy'_eq, hz'_eq⟩

/-- Tightened-potential version of `eq_of_isDualOptimal_of_strict` expressed directly in terms
of `orderedContribution d lam α σ`. -/
theorem eq_of_isDualOptimal_dualBeta_of_strict {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) {α : Fin m → ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ}
    (hDual : IsDualOptimal d lam p α (dualBeta d lam α σ) ω σ)
    (h2 : ∀ k ∉ openCenterSet y, orderedContribution d lam α σ k < ω)
    (h4 : ∀ j ∈ openCenterSet y, ∀ i : Fin m, z i j ≠ 1 →
      α i < ∑ r : Fin m, lam r * σ i r * d i j)
    {y' : Fin m → ℝ} {z' : Matrix (Fin m) (Fin m) ℝ} {u' v' : Fin m → ℝ}
    (hLp' : IsBepLpOptimal d lam p y' z' u' v') :
    y' = y ∧ z' = z :=
  eq_of_isDualOptimal_of_strict hIp hDual
    (fun k hk ↦ (orderedContribution_eq_sum_dualBeta d lam α σ k).symm.trans_lt (h2 k hk)) h4 hLp'

/-- Strict ordered-contribution uniqueness in the sorting-permutation regime: if `(y, z, u, v)`
is mixed-integer BEP feasible, `lam` is non-increasing, `σ` sorts `assignedCost d z`, and
`IsStrictOcfCertificate d lam y z α (sortingPermMatrix σ)` holds, then every BEP LP-optimal
solution `(y', z', u', v')` fulfills `y' = y` and `z' = z`. -/
theorem eq_of_isSortingPerm_of_strict_ocf {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) {α : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (assignedCost d z) σ)
    (hstrict : IsStrictOcfCertificate d lam y z α (sortingPermMatrix σ))
    {y' : Fin m → ℝ} {z' : Matrix (Fin m) (Fin m) ℝ} {u' v' : Fin m → ℝ}
    (hLp' : IsBepLpOptimal d lam p y' z' u' v') :
    y' = y ∧ z' = z := by
  obtain ⟨_, _, ω, _, _, _, hDual, _, _, hQ_eq⟩ :=
    ocf_converse_dual_and_bepLpOptimal hlam hIp hσ hstrict.isOcfCertificate
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  obtain ⟨_, h2, _, h4⟩ := (isStrictOcfCertificate_iff _ _ _ _ _ _).1 hstrict
  refine eq_of_isDualOptimal_dualBeta_of_strict hIp hDual (fun k hk ↦ ?_) h4 hLp'
  obtain ⟨j₀, hj₀Q, _, _⟩ := exists_unique_assigned_center hy hz hloc k
  rw [← hQ_eq j₀ hj₀Q]; exact h2 k hk j₀ hj₀Q

/-- Single-center (`p = 1`) ordered contribution conditions for a unique open facility at `j`.
-/
def IsSingleCenterOcfCertificate {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (j : Fin m) (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i : Fin m, i ≠ j → orderedContribution d lam α σ i ≤ orderedContribution d lam α σ j) ∧
  (∀ i : Fin m, ∑ r : Fin m, lam r * σ i r * d i j ≤ α i)

lemma isSingleCenterOcfCertificate_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (j : Fin m) (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsSingleCenterOcfCertificate d lam j α σ ↔
      (∀ i : Fin m, i ≠ j →
        orderedContribution d lam α σ i ≤ orderedContribution d lam α σ j) ∧
      (∀ i : Fin m, ∑ r : Fin m, lam r * σ i r * d i j ≤ α i) := Iff.rfl

@[simp, grind =]
lemma isSingleCenterOcfCertificate_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (j : Fin m) (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsSingleCenterOcfCertificate d lam j α σ ↔
      (∀ i : Fin m, i ≠ j →
        orderedContribution d lam α σ i ≤ orderedContribution d lam α σ j) ∧
      (∀ i : Fin m, ∑ r : Fin m, lam r * σ i r * d i j ≤ α i) := Iff.rfl

/-- For a binary `1`-facility location–allocation `(y, z)` with `y j = 1`, `openCenterSet y` is
`{j}` and every point is assigned to `j`. -/
lemma openCenterSet_eq_singleton_and_col_eq_one_of_one {m : ℕ} {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} (hy : IsBinaryVec y) (hz : IsBinaryMat z)
    (hloc : IsLocAllocConstraints 1 y z) {j : Fin m} (hyj : y j = 1) :
    openCenterSet y = {j} ∧ ∀ i : Fin m, z i j = 1 := by
  have hcard : (openCenterSet y).card = 1 :=
    card_openCenterSet_of_isBinaryVec hy ((isLocAllocConstraints_iff 1 y z).1 hloc).2.2
  have hjQ : j ∈ openCenterSet y := (mem_openCenterSet_iff y j).2 hyj
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  have hQ : openCenterSet y = {j} := (Finset.mem_singleton.1 (ha ▸ hjQ)) ▸ ha
  refine ⟨hQ, fun i ↦ ?_⟩
  obtain ⟨j₀, hj₀Q, hj₀1, _⟩ := exists_unique_assigned_center hy hz hloc i
  rw [hQ, Finset.mem_singleton] at hj₀Q
  rwa [← hj₀Q]

/-- Reduction of `IsOcfCertificate` in the single-center (`p = 1`) case. -/
theorem isOcfCertificate_iff_isSingleCenterOcfCertificate {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {j : Fin m}
    (hQ : openCenterSet y = {j}) (hz : ∀ i : Fin m, z i j = 1)
    (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsOcfCertificate d lam y z α σ ↔ IsSingleCenterOcfCertificate d lam j α σ := by
  rw [isOcfCertificate_iff, isSingleCenterOcfCertificate_iff, hQ]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨_, h2, h3, _⟩; exact ⟨h2, fun i ↦ h3 i (hz i)⟩
  · rintro ⟨h1', h2'⟩; exact ⟨trivial, h1', fun i _ ↦ h2' i, fun i hne ↦ absurd (hz i) hne⟩

/-- Single-center reduction of `IsOcfCertificate` for any binary `1`-BEP feasible `(y, z)` with
open center `j`. -/
theorem isOcfCertificate_iff_isSingleCenterOcfCertificate_of_isBepIpFeasible {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam 1 y z u v) {j : Fin m} (hyj : y j = 1)
    (α : Fin m → ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsOcfCertificate d lam y z α σ ↔ IsSingleCenterOcfCertificate d lam j α σ := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  obtain ⟨hQ, hz_col⟩ := openCenterSet_eq_singleton_and_col_eq_one_of_one hy hz
    ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1 hyj
  exact isOcfCertificate_iff_isSingleCenterOcfCertificate d lam hQ hz_col α σ

/-- Single-center (`p = 1`) converse sufficiency: a sorting permutation for column `j` of `d`
and `IsSingleCenterOcfCertificate` certify both LP and MILP BEP optimality at center `j`. -/
theorem singleCenter_isBepLpOptimal_of_isSingleCenterOcfCertificate {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam 1 y z u v) {j : Fin m} (hyj : y j = 1)
    {α : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (fun i : Fin m ↦ d i j) σ)
    (hsing : IsSingleCenterOcfCertificate d lam j α (sortingPermMatrix σ)) :
    ∃ u' v' : Fin m → ℝ,
      IsBepIpOptimal d lam 1 y z u' v' ∧ IsBepLpOptimal d lam 1 y z u' v' := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  obtain ⟨hQ, hz_col⟩ := openCenterSet_eq_singleton_and_col_eq_one_of_one hy hz hloc hyj
  have hcost : assignedCost d z = fun i : Fin m ↦ d i j := by
    ext i
    exact assignedCost_eq_of_isBinaryMat_eq_one hz ((isLocAllocConstraints_iff 1 y z).1 hloc).1
      (hz_col i)
  have hocf : IsOcfCertificate d lam y z α (sortingPermMatrix σ) :=
    (isOcfCertificate_iff_isSingleCenterOcfCertificate d lam hQ hz_col α _).2 hsing
  exact ocf_converse_isBepLpOptimal hlam hIp (hcost ▸ hσ) hocf

end OcfCharacterization

end Papers.arxiv_2510_09166

