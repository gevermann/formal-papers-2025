module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_01563.PolyhedralCover

/-!
# Reformulating Optimistic Bilevel Problems without Coupling Constraints as Pessimistic Ones

This module formalizes Section 3.3 (`opt-wo-cc-to-pess-wo-cc.tex`)
of Henke, Lefebvre, Schmidt, and Thürauf (`arXiv:2503.01563v3`): any optimistic linear bilevel
problem without coupling constraints (`UncoupledOptimisticBilevel`) can be reformulated as an
equivalent pessimistic linear bilevel problem without coupling constraints
(`UncoupledPessimisticBilevel`) of polynomial bit-encoding size whose globally optimal solutions
project onto those of the original optimistic problem.

The reduction proceeds in three steps:
1. Introduce a duplicate follower variable $\bar{y}$ constrained by $C x + D \bar{y} \ge b$ in the
   leader's feasible set $\tilde{X}$, let the follower compute the optimality gap
   $\varepsilon = f^\top \bar{y} - f^\top y$ subject to $\varepsilon \ge 0$, and enforce
   $\varepsilon = 0$ via a single coupling constraint $-\varepsilon \ge 0$
   (`epsilonCoupledOptimistic`, Lemma 3.5).
2. Penalize the single coupling constraint in the upper-level follower objective by
   $\kappa \varepsilon$ with a polynomial-sized rational parameter $\kappa > 0$
   (`epsilonUncoupledOptimistic`, Lemma 3.6).
3. Observe that for fixed $(x, \bar{y})$, the value of $\varepsilon = f^\top \bar{y} - \varphi(x)$
   is uniquely determined across all lower-level optimal reactions $(y, \varepsilon) \in
   \tilde{S}(x, \bar{y})$, so the optimistic and pessimistic formulations of the penalized problem
   coincide for every $\kappa \in \mathbb{R}$ (`epsilonUncoupledPessimistic`, Proposition 3.7 and
   Theorem 3.8).

## Main declarations

- `Papers.arxiv_2503_01563.epsilonCoupledOptimistic`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_toReal`,
  `Papers.arxiv_2503_01563.mem_epsilonCoupledOptimistic_lowerFeasible_iff`,
  `Papers.arxiv_2503_01563.mem_epsilonCoupledOptimistic_lowerArgmin_iff`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_isFeasible_iff`,
  `UncoupledOptimisticBilevel.SatisfiesStandingAssumptions.epsilonCoupledOptimistic`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_exists_isFeasible`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_bitSize_le`.
- `Papers.arxiv_2503_01563.opt_wo_cc_to_epsilonCoupledOptimistic_feasible`,
  `Papers.arxiv_2503_01563.exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_isGloballyOptimal_proj_of_attains`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_isGloballyOptimal_proj`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_globalOptima_proj_of_attains`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_globalOptima_proj`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_optValue_of_attains`,
  `Papers.arxiv_2503_01563.epsilonCoupledOptimistic_optValue` (Lemma 3.5).
- `Papers.arxiv_2503_01563.epsilonUncoupledOptimistic`,
  `Papers.arxiv_2503_01563.epsilonUncoupledOptimistic_toReal`,
  `Papers.arxiv_2503_01563.penalizedCoupledOptimistic_epsilon_eq`,
  `Papers.arxiv_2503_01563.exists_poly_penalty_epsilonCoupledOptimistic_eq_of_attains`,
  `Papers.arxiv_2503_01563.exists_poly_penalty_epsilonCoupledOptimistic_eq` (Lemma 3.6).
- `Papers.arxiv_2503_01563.epsilonUncoupledPessimistic`,
  `Papers.arxiv_2503_01563.epsilonUncoupledPessimistic_toReal`,
  `Papers.arxiv_2503_01563.epsilonUncoupledPessimistic_bitSize_le`,
  `Papers.arxiv_2503_01563.epsilonUncoupledOptimistic_eq_epsilonUncoupledPessimistic`
  (Proposition 3.7),
  `Papers.arxiv_2503_01563.exists_poly_penalty_uncoupledOptimistic_to_pessimistic_of_attains`,
  `Papers.arxiv_2503_01563.exists_poly_penalty_uncoupledOptimistic_to_pessimistic`
  (Theorem 3.8).

## Source correspondence

Anchored to `opt-wo-cc-to-pess-wo-cc.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- `\label{eq:bilevel-epsilon}`, `\label{eq:bilevel-epsilon-lower}`: `epsilonCoupledOptimistic`,
  `mem_epsilonCoupledOptimistic_lowerFeasible_iff`,
  `mem_epsilonCoupledOptimistic_lowerArgmin_iff`, `epsilonCoupledOptimistic_isFeasible_iff`.
- `\label{lemma:opt-wo-cc-to-bilevel-epsilon}`:
  `opt_wo_cc_to_epsilonCoupledOptimistic_feasible`,
  `exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains`,
  `epsilonCoupledOptimistic_isGloballyOptimal_proj_of_attains`,
  `epsilonCoupledOptimistic_isGloballyOptimal_proj`,
  `epsilonCoupledOptimistic_globalOptima_proj_of_attains`,
  `epsilonCoupledOptimistic_globalOptima_proj`,
  `epsilonCoupledOptimistic_optValue_of_attains`, `epsilonCoupledOptimistic_optValue`.
- `\label{eq:bilevel-epsilon-wo-coupling}`, `\label{lemma:henke-penalized-eps-version}`:
  `epsilonUncoupledOptimistic`, `penalizedCoupledOptimistic_epsilon_eq`,
  `exists_poly_penalty_epsilonCoupledOptimistic_eq_of_attains`,
  `exists_poly_penalty_epsilonCoupledOptimistic_eq`.
- `\label{eq:bilevel-epsilon-wo-coupling-pessimistic}`,
  `\label{prop:opt-wo-cc-to-pess-wo-cc-for-epsilon-problem}`: `epsilonUncoupledPessimistic`,
  `epsilonUncoupledOptimistic_eq_epsilonUncoupledPessimistic`.
- `\label{thm:opt-wo-cc-to-pess-wo-cc}`:
  `exists_poly_penalty_uncoupledOptimistic_to_pessimistic_of_attains`,
  `exists_poly_penalty_uncoupledOptimistic_to_pessimistic`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

/-! ### 1. Auxiliary coupled optimistic problem (11) and lower-level problem (12) -/

section EpsilonCoupledDef

/-- Auxiliary coupled optimistic bilevel problem associated with an uncoupled optimistic problem:
the leader chooses `(x, ȳ)` with `G x ≥ g` and `C x + D ȳ ≥ b` to minimize `c^T x + d^T ȳ`,
the follower minimizes `f^T y` subject to `C x + D y ≥ b`, `f^T ȳ - f^T y = ε`, and `ε ≥ 0`,
and the single coupling constraint `-ε ≥ 0` enforces `ε = 0`. -/
def epsilonCoupledOptimistic {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    CoupledOptimisticBilevel (ι_x ⊕ ι_y) (ι_y ⊕ Unit) (μ_u ⊕ μ_l) Unit
      (((μ_l ⊕ Unit) ⊕ Unit) ⊕ Unit) R where
  G := Matrix.of (Sum.elim (fun k ↦ Sum.elim (P.G k) 0) (fun l ↦ Sum.elim (P.C l) (P.D l)))
  g := Sum.elim P.g P.b
  c := Sum.elim P.c P.d
  d := 0
  f := Sum.elim P.f 0
  A := 0
  B := Matrix.of fun _ w ↦ Sum.elim 0 (fun _ ↦ -1) w
  a := 0
  C := Matrix.of (Sum.elim
    (Sum.elim
      (Sum.elim (fun l ↦ Sum.elim (P.C l) 0) (fun _ ↦ Sum.elim 0 P.f))
      (fun _ ↦ Sum.elim 0 (-P.f)))
    (fun _ ↦ 0))
  D := Matrix.of (Sum.elim
    (Sum.elim
      (Sum.elim (fun l ↦ Sum.elim (P.D l) 0) (fun _ ↦ Sum.elim (-P.f) (fun _ ↦ -1)))
      (fun _ ↦ Sum.elim P.f (fun _ ↦ 1)))
    (fun _ ↦ Sum.elim 0 (fun _ ↦ 1)))
  b := Sum.elim (Sum.elim (Sum.elim P.b (fun _ ↦ 0)) (fun _ ↦ 0)) (fun _ ↦ 0)

lemma epsilonCoupledOptimistic_def {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    epsilonCoupledOptimistic P =
      { G := Matrix.of (Sum.elim (fun k ↦ Sum.elim (P.G k) 0) (fun l ↦ Sum.elim (P.C l) (P.D l)))
        g := Sum.elim P.g P.b
        c := Sum.elim P.c P.d
        d := 0
        f := Sum.elim P.f 0
        A := 0
        B := Matrix.of fun _ w ↦ Sum.elim 0 (fun _ ↦ -1) w
        a := 0
        C := Matrix.of (Sum.elim
          (Sum.elim
            (Sum.elim (fun l ↦ Sum.elim (P.C l) 0) (fun _ ↦ Sum.elim 0 P.f))
            (fun _ ↦ Sum.elim 0 (-P.f)))
          (fun _ ↦ 0))
        D := Matrix.of (Sum.elim
          (Sum.elim
            (Sum.elim (fun l ↦ Sum.elim (P.D l) 0) (fun _ ↦ Sum.elim (-P.f) (fun _ ↦ -1)))
            (fun _ ↦ Sum.elim P.f (fun _ ↦ 1)))
          (fun _ ↦ Sum.elim 0 (fun _ ↦ 1)))
        b := Sum.elim (Sum.elim (Sum.elim P.b (fun _ ↦ 0)) (fun _ ↦ 0)) (fun _ ↦ 0) } := rfl

@[simp] lemma epsilonCoupledOptimistic_g {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).g = Sum.elim P.g P.b := rfl
@[simp] lemma epsilonCoupledOptimistic_c {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).c = Sum.elim P.c P.d := rfl
@[simp] lemma epsilonCoupledOptimistic_d {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).d = 0 := rfl
@[simp] lemma epsilonCoupledOptimistic_f {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).f = Sum.elim P.f 0 := rfl
@[simp] lemma epsilonCoupledOptimistic_A {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).A = 0 := rfl
@[simp] lemma epsilonCoupledOptimistic_a {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).a = 0 := rfl
@[simp] lemma epsilonCoupledOptimistic_b {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) :
    (epsilonCoupledOptimistic P).b =
      Sum.elim (Sum.elim (Sum.elim P.b (fun _ ↦ 0)) (fun _ ↦ 0)) (fun _ ↦ 0) := rfl

/-- Casting `epsilonCoupledOptimistic P` from `ℚ` to `ℝ` commutes with `toReal`. -/
@[simp] theorem epsilonCoupledOptimistic_toReal {ι_x ι_y μ_u μ_l : Type*}
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    (epsilonCoupledOptimistic P).toReal = epsilonCoupledOptimistic P.toReal := by
  ext r w
  · rcases r with k | l <;> rcases w with i | j <;> simp [epsilonCoupledOptimistic_def]
  · rcases r with k | l <;> simp [epsilonCoupledOptimistic_def]
  · rcases r with i | j <;> simp [epsilonCoupledOptimistic_def]
  · simp [epsilonCoupledOptimistic_def]
  · rcases r with j | u <;> simp [epsilonCoupledOptimistic_def]
  · simp [epsilonCoupledOptimistic_def]
  · rcases w with j | v <;> simp [epsilonCoupledOptimistic_def]
  · simp [epsilonCoupledOptimistic_def]
  · rcases r with ((l | u) | u) | u <;> rcases w with i | j <;> simp [epsilonCoupledOptimistic_def]
  · rcases r with ((l | u) | u) | u <;> rcases w with j | v <;> simp [epsilonCoupledOptimistic_def]
  · rcases r with ((l | u) | u) | u <;> simp [epsilonCoupledOptimistic_def]

end EpsilonCoupledDef

section EpsilonCoupledAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]

private lemma continuous_dotProduct_left_ep {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun y : ι → ℝ ↦ v ⬝ᵥ y) := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ j : ι, v j • ContinuousLinearMap.proj j
  have hℓ : (fun y : ι → ℝ ↦ v ⬝ᵥ y) = ℓ := by ext y; simp [ℓ, dotProduct]
  exact hℓ ▸ ℓ.continuous

/-- Upper-level feasibility `z = (x, ȳ) ∈ X̃` in `epsilonCoupledOptimistic P`. -/
@[grind =] lemma mem_epsilonCoupledOptimistic_upperSet_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ} :
    z ∈ (epsilonCoupledOptimistic P).upperSet ↔
      (fun i ↦ z (.inl i)) ∈ P.upperSet ∧
        (fun j ↦ z (.inr j)) ∈ P.lowerFeasible (fun i ↦ z (.inl i)) := by
  rw [(epsilonCoupledOptimistic P).mem_upperSet_iff, P.mem_upperSet_iff, P.mem_lowerFeasible_iff]
  simp only [Pi.le_def, Pi.add_apply, Sum.forall, epsilonCoupledOptimistic_def, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- Single coupling constraint `-ε ≥ 0` in `epsilonCoupledOptimistic P`. -/
@[grind =] lemma epsilonCoupledOptimistic_coupling_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {z : ι_x ⊕ ι_y → ℝ} {w : ι_y ⊕ Unit → ℝ} :
    (epsilonCoupledOptimistic P).a ≤
        (epsilonCoupledOptimistic P).A *ᵥ z + (epsilonCoupledOptimistic P).B *ᵥ w ↔
      w (.inr ()) ≤ 0 := by
  change (∀ u : Unit, (epsilonCoupledOptimistic P).a u ≤
      ((epsilonCoupledOptimistic P).A *ᵥ z + (epsilonCoupledOptimistic P).B *ᵥ w) u) ↔
    w (.inr PUnit.unit) ≤ 0
  simp only [Pi.add_apply, Unique.forall_iff, epsilonCoupledOptimistic_def,
    Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, Left.nonneg_neg_iff]

/-- Lower-level feasibility `(y, ε)` in `epsilonCoupledOptimistic P` at `z = (x, ȳ)`. -/
@[grind =] lemma mem_epsilonCoupledOptimistic_lowerFeasible_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {z : ι_x ⊕ ι_y → ℝ} {w : ι_y ⊕ Unit → ℝ} :
    w ∈ (epsilonCoupledOptimistic P).lowerFeasible z ↔
      (fun j ↦ w (.inl j)) ∈ P.lowerFeasible (fun i ↦ z (.inl i)) ∧
        w (.inr ()) = P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ (fun j ↦ w (.inl j)) ∧
        0 ≤ w (.inr ()) := by
  rw [(epsilonCoupledOptimistic P).mem_lowerFeasible_iff, P.mem_lowerFeasible_iff]
  change (∀ r, (epsilonCoupledOptimistic P).b r ≤
      ((epsilonCoupledOptimistic P).C *ᵥ z + (epsilonCoupledOptimistic P).D *ᵥ w) r) ↔
    (∀ l, P.b l ≤ (P.C *ᵥ (fun i ↦ z (.inl i)) + P.D *ᵥ (fun j ↦ w (.inl j))) l) ∧
      w (.inr PUnit.unit) =
        P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ (fun j ↦ w (.inl j)) ∧
      0 ≤ w (.inr PUnit.unit)
  simp only [Pi.add_apply, Sum.forall, Unique.forall_iff, PUnit.default_eq_unit,
    epsilonCoupledOptimistic_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, zero_mul, neg_mul,
    one_mul, Finset.sum_const_zero, Finset.sum_neg_distrib, add_zero, zero_add,
    Finset.univ_unique, Finset.sum_singleton]
  refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, by linarith, h4⟩,
    fun ⟨h1, h2, h4⟩ ↦ ⟨⟨⟨h1, by linarith⟩, by linarith⟩, h4⟩⟩

/-- Lower-level optimal solution set `S̃(x, ȳ)` of `epsilonCoupledOptimistic P` when
`ȳ ∈ P.lowerFeasible x`. -/
theorem mem_epsilonCoupledOptimistic_lowerArgmin_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {z : ι_x ⊕ ι_y → ℝ}
    (hyBar : (fun j ↦ z (.inr j)) ∈ P.lowerFeasible (fun i ↦ z (.inl i)))
    {w : ι_y ⊕ Unit → ℝ} :
    w ∈ (epsilonCoupledOptimistic P).lowerArgmin z ↔
      (fun j ↦ w (.inl j)) ∈ P.lowerArgmin (fun i ↦ z (.inl i)) ∧
        w (.inr ()) = P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ (fun j ↦ w (.inl j)) := by
  rw [(epsilonCoupledOptimistic P).mem_lowerArgmin_iff,
    mem_epsilonCoupledOptimistic_lowerFeasible_iff, P.mem_lowerArgmin_iff]
  have hf_dot (w' : ι_y ⊕ Unit → ℝ) :
      (epsilonCoupledOptimistic P).f ⬝ᵥ w' = P.f ⬝ᵥ (fun j ↦ w' (.inl j)) := by
    simp [epsilonCoupledOptimistic_f, dotProduct, Fintype.sum_sum_type]
  simp only [hf_dot]
  refine ⟨fun ⟨⟨hyFeas, hε, hε0⟩, hmin⟩ ↦ ⟨⟨hyFeas, fun y' hy' ↦ ?_⟩, hε⟩,
    fun ⟨⟨hyFeas, hmin⟩, hε⟩ ↦ ⟨⟨hyFeas, hε, ?_⟩, fun w' hw' ↦ ?_⟩⟩
  · by_cases hle : P.f ⬝ᵥ y' ≤ P.f ⬝ᵥ (fun j ↦ z (.inr j))
    · let w' : ι_y ⊕ Unit → ℝ :=
        Sum.elim y' (fun _ ↦ P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ y')
      have hw' : w' ∈ (epsilonCoupledOptimistic P).lowerFeasible z :=
        mem_epsilonCoupledOptimistic_lowerFeasible_iff.mpr ⟨hy', rfl, sub_nonneg.mpr hle⟩
      exact hmin w' hw'
    · linarith
  · linarith [hmin _ hyBar]
  · rw [mem_epsilonCoupledOptimistic_lowerFeasible_iff] at hw'
    exact hmin _ hw'.1

/-- Characterization of `coupledLowerArgmin` for `epsilonCoupledOptimistic P` when `z ∈ X̃`. -/
theorem mem_epsilonCoupledOptimistic_coupledLowerArgmin_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {z : ι_x ⊕ ι_y → ℝ} (hz : z ∈ (epsilonCoupledOptimistic P).upperSet)
    {w : ι_y ⊕ Unit → ℝ} :
    w ∈ (epsilonCoupledOptimistic P).coupledLowerArgmin z ↔
      (fun j ↦ z (.inr j)) ∈ P.lowerArgmin (fun i ↦ z (.inl i)) ∧
        (fun j ↦ w (.inl j)) ∈ P.lowerArgmin (fun i ↦ z (.inl i)) ∧
        w (.inr ()) = 0 := by
  have hyBar_feas : (fun j ↦ z (.inr j)) ∈ P.lowerFeasible (fun i ↦ z (.inl i)) :=
    (mem_epsilonCoupledOptimistic_upperSet_iff.mp hz).2
  rw [(epsilonCoupledOptimistic P).mem_coupledLowerArgmin_iff,
    mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar_feas, epsilonCoupledOptimistic_coupling_iff]
  refine ⟨fun ⟨⟨hy, hε⟩, hle0⟩ ↦ ?_, fun ⟨hyBar, hy, hw0⟩ ↦ ?_⟩
  · have hfy : P.f ⬝ᵥ (fun j ↦ w (.inl j)) ≤ P.f ⬝ᵥ (fun j ↦ z (.inr j)) :=
      hy.2 _ hyBar_feas
    have hw0 : w (.inr ()) = 0 := by linarith
    refine ⟨⟨hyBar_feas, fun y' hy' ↦ ?_⟩, hy, hw0⟩
    have hfy' := hy.2 y' hy'
    linarith
  · refine ⟨⟨hy, ?_⟩, by simp [hw0]⟩
    have h1 := hyBar.2 _ hy.1
    have h2 := hy.2 _ hyBar.1
    linarith

/-- Bilevel feasibility characterization for `epsilonCoupledOptimistic P`:
`(x, ȳ)` is bilevel feasible iff `x ∈ P.upperSet` and `ȳ ∈ P.lowerArgmin x`. -/
theorem epsilonCoupledOptimistic_isFeasible_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ} :
    (epsilonCoupledOptimistic P).IsFeasible z ↔
      (fun i ↦ z (.inl i)) ∈ P.upperSet ∧
        (fun j ↦ z (.inr j)) ∈ P.lowerArgmin (fun i ↦ z (.inl i)) := by
  rw [(epsilonCoupledOptimistic P).isFeasible_iff]
  refine ⟨fun ⟨hzU, ⟨w, hw⟩, _⟩ ↦ ?_, fun ⟨hxU, hyBar⟩ ↦ ?_⟩
  · have hzU' := mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU
    have hw' := (mem_epsilonCoupledOptimistic_coupledLowerArgmin_iff hzU).mp hw
    exact ⟨hzU'.1, hw'.1⟩
  · have hzU : z ∈ (epsilonCoupledOptimistic P).upperSet :=
      mem_epsilonCoupledOptimistic_upperSet_iff.mpr ⟨hxU, hyBar.1⟩
    let w₀ : ι_y ⊕ Unit → ℝ := Sum.elim (fun j ↦ z (.inr j)) 0
    have hw₀ : w₀ ∈ (epsilonCoupledOptimistic P).coupledLowerArgmin z :=
      (mem_epsilonCoupledOptimistic_coupledLowerArgmin_iff hzU).mpr ⟨hyBar, hyBar, rfl⟩
    refine ⟨hzU, ⟨w₀, hw₀⟩, ⟨0, ?_⟩⟩
    rintro _ ⟨w', _, rfl⟩
    simp [epsilonCoupledOptimistic_d]

/-- Objective evaluation of `epsilonCoupledOptimistic P` at any bilevel-feasible `z = (x, ȳ)`. -/
theorem epsilonCoupledOptimistic_objective_of_isFeasible
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    (hz : (epsilonCoupledOptimistic P).IsFeasible z) :
    (epsilonCoupledOptimistic P).objective z =
      P.c ⬝ᵥ (fun i ↦ z (.inl i)) + P.d ⬝ᵥ (fun j ↦ z (.inr j)) := by
  obtain ⟨w, hw⟩ := hz.2.1
  rw [(epsilonCoupledOptimistic P).objective_eq_of_isMin hw
    (fun w' _ ↦ by simp [epsilonCoupledOptimistic_d])]
  simp [epsilonCoupledOptimistic_c, epsilonCoupledOptimistic_d, dotProduct, Fintype.sum_sum_type]

/-- Standing assumptions (i)–(iii) are preserved by `epsilonCoupledOptimistic P`. -/
theorem UncoupledOptimisticBilevel.SatisfiesStandingAssumptions.epsilonCoupledOptimistic
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ}
    (hP : P.SatisfiesStandingAssumptions) :
    (Papers.arxiv_2503_01563.epsilonCoupledOptimistic P).SatisfiesStandingAssumptions := by
  rw [CoupledOptimisticBilevel.satisfiesStandingAssumptions_iff]
  simp only [epsilonCoupledOptimistic_toReal]
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · obtain ⟨hxU, hyBar⟩ := mem_epsilonCoupledOptimistic_upperSet_iff.mp hz
    let x := fun i ↦ z (.inl i)
    let yBar := fun j ↦ z (.inr j)
    let w₀ : ι_y ⊕ Unit → ℝ := Sum.elim yBar 0
    have hw₀ :
        w₀ ∈ (Papers.arxiv_2503_01563.epsilonCoupledOptimistic P.toReal).lowerFeasible z :=
      mem_epsilonCoupledOptimistic_lowerFeasible_iff.mpr ⟨hyBar, by simp [w₀, yBar], le_rfl⟩
    let φ : (ι_y → ℝ) → (ι_y ⊕ Unit → ℝ) :=
      fun y ↦ Sum.elim y (fun _ ↦ P.toReal.f ⬝ᵥ yBar - P.toReal.f ⬝ᵥ y)
    have hcont : Continuous φ := by
      refine continuous_pi fun v ↦ ?_
      rcases v with j | _
      · exact continuous_apply j
      · exact continuous_const.sub (continuous_dotProduct_left_ep P.toReal.f)
    have himg : (Papers.arxiv_2503_01563.epsilonCoupledOptimistic P.toReal).lowerFeasible z =
        φ '' (P.toReal.lowerFeasible x ∩ {y | P.toReal.f ⬝ᵥ y ≤ P.toReal.f ⬝ᵥ yBar}) := by
      ext w
      rw [mem_epsilonCoupledOptimistic_lowerFeasible_iff]
      refine ⟨fun ⟨hy, hε, hε0⟩ ↦ ⟨fun j ↦ w (.inl j), ⟨hy, by dsimp [yBar]; linarith⟩, ?_⟩,
        fun ⟨y, ⟨hy, hle⟩, hw⟩ ↦ hw ▸ ⟨hy, rfl, sub_nonneg.mpr hle⟩⟩
      ext (j | _) <;> simp [φ, yBar, hε]
    have hK : IsCompact (P.toReal.lowerFeasible x ∩
        {y | P.toReal.f ⬝ᵥ y ≤ P.toReal.f ⬝ᵥ yBar}) :=
      (hP.lowerFeasible_nonempty_isCompact hxU).2.inter_right
        (isClosed_le (continuous_dotProduct_left_ep P.toReal.f) continuous_const)
    exact ⟨⟨w₀, hw₀⟩, himg ▸ hK.image hcont⟩
  · obtain ⟨x, hxU⟩ := hP.upperSet_nonempty
    obtain ⟨yBar, hyBar⟩ := (hP.lowerFeasible_nonempty_isCompact hxU).1
    exact ⟨Sum.elim x yBar, mem_epsilonCoupledOptimistic_upperSet_iff.mpr ⟨hxU, hyBar⟩⟩
  · obtain ⟨M, hM⟩ := hP.bddBelow_objective
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hxU, hyBar⟩ := epsilonCoupledOptimistic_isFeasible_iff.mp hz
    have hLF := hP.lowerFeasible_nonempty_isCompact hxU
    have hxf := (P.toReal.isFeasible_and_exists_attains_of_isCompact hxU hLF.1 hLF.2).1
    dsimp only
    rw [epsilonCoupledOptimistic_objective_of_isFeasible hz]
    exact (hM ⟨_, hxU, rfl⟩).trans (P.toReal.objective_le_of_mem_lowerArgmin hxf hyBar)

/-- Under standing assumptions (i)–(ii) on `P`, `(epsilonCoupledOptimistic P).toReal` admits at
least one bilevel-feasible leader decision. -/
theorem epsilonCoupledOptimistic_exists_isFeasible
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ}
    (hP : P.SatisfiesStandingAssumptions) :
    ∃ z, (epsilonCoupledOptimistic P).toReal.IsFeasible z := by
  obtain ⟨x, hxU⟩ := hP.upperSet_nonempty
  have hLF := hP.lowerFeasible_nonempty_isCompact hxU
  obtain ⟨yBar, hyBar⟩ := (lowerArgmin_nonempty_and_isCompact (f := P.toReal.f) hLF.1 hLF.2).1
  rw [epsilonCoupledOptimistic_toReal]
  exact ⟨Sum.elim x yBar, epsilonCoupledOptimistic_isFeasible_iff.mpr ⟨hxU, hyBar⟩⟩

end EpsilonCoupledAPI

section EpsilonCoupledBitSize

private lemma ratEntryBitSize_zero_ep : ratEntryBitSize 0 = 3 := by rw [ratEntryBitSize_def]; rfl
private lemma ratEntryBitSize_one_ep : ratEntryBitSize 1 = 3 := by rw [ratEntryBitSize_def]; rfl
private lemma ratEntryBitSize_neg_one_ep : ratEntryBitSize (-1) = 3 := by
  rw [ratEntryBitSize_def]; rfl
private lemma ratEntryBitSize_neg_ep (q : ℚ) : ratEntryBitSize (-q) = ratEntryBitSize q := by
  rw [ratEntryBitSize_def, ratEntryBitSize_def, Rat.neg_num, Int.natAbs_neg, Rat.neg_den]

/-- Polynomial bit-encoding size bound for `epsilonCoupledOptimistic P`. -/
theorem epsilonCoupledOptimistic_bitSize_le {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    (epsilonCoupledOptimistic P).bitSize ≤ 28 * P.bitSize ^ 2 + 40 := by
  have h2 : 2 ≤ P.bitSize := P.two_le_bitSize
  have hPdef := P.bitSize_def
  have hG : ratMatBitSize (epsilonCoupledOptimistic P).G =
      ratMatBitSize P.G + ratMatBitSize P.C + ratMatBitSize P.D +
        3 * (Fintype.card μ_u * Fintype.card ι_y) := by
    simp only [ratMatBitSize_def, epsilonCoupledOptimistic_def, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ratEntryBitSize_zero_ep,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hg : ratVecBitSize (epsilonCoupledOptimistic P).g =
      ratVecBitSize P.g + ratVecBitSize P.b := by
    simp [ratVecBitSize_def, Fintype.sum_sum_type]
  have hc : ratVecBitSize (epsilonCoupledOptimistic P).c =
      ratVecBitSize P.c + ratVecBitSize P.d := by
    simp [ratVecBitSize_def, Fintype.sum_sum_type]
  have hd : ratVecBitSize (epsilonCoupledOptimistic P).d = 3 * Fintype.card ι_y + 3 := by
    simp [ratVecBitSize_def, ratEntryBitSize_zero_ep]; ring
  have hf : ratVecBitSize (epsilonCoupledOptimistic P).f = ratVecBitSize P.f + 3 := by
    simp [ratVecBitSize_def, Fintype.sum_sum_type, ratEntryBitSize_zero_ep]
  have hA : ratMatBitSize (epsilonCoupledOptimistic P).A =
      3 * Fintype.card ι_x + 3 * Fintype.card ι_y := by
    simp [ratMatBitSize_def, ratEntryBitSize_zero_ep]; ring
  have hB : ratMatBitSize (epsilonCoupledOptimistic P).B = 3 * Fintype.card ι_y + 3 := by
    simp [ratMatBitSize_def, epsilonCoupledOptimistic_def, Fintype.sum_sum_type,
      ratEntryBitSize_zero_ep, ratEntryBitSize_neg_one_ep]; ring
  have ha : ratVecBitSize (epsilonCoupledOptimistic P).a = 3 := by
    simp [ratVecBitSize_def, ratEntryBitSize_zero_ep]
  have hC : ratMatBitSize (epsilonCoupledOptimistic P).C =
      ratMatBitSize P.C + 2 * ratVecBitSize P.f +
        3 * (Fintype.card μ_l * Fintype.card ι_y) + 9 * Fintype.card ι_x +
        3 * Fintype.card ι_y := by
    simp only [ratMatBitSize_def, ratVecBitSize_def, epsilonCoupledOptimistic_def,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Pi.neg_apply, ratEntryBitSize_zero_ep, ratEntryBitSize_neg_ep, Finset.univ_unique,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.card_singleton,
      smul_eq_mul]; ring
  have hD : ratMatBitSize (epsilonCoupledOptimistic P).D =
      ratMatBitSize P.D + 2 * ratVecBitSize P.f + 3 * Fintype.card μ_l +
        3 * Fintype.card ι_y + 9 := by
    simp only [ratMatBitSize_def, ratVecBitSize_def, epsilonCoupledOptimistic_def,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Pi.neg_apply, ratEntryBitSize_zero_ep, ratEntryBitSize_one_ep, ratEntryBitSize_neg_ep,
      Finset.univ_unique, Finset.sum_add_distrib, Finset.sum_singleton, Finset.sum_const,
      Finset.card_univ, Finset.card_singleton, smul_eq_mul]; ring
  have hb : ratVecBitSize (epsilonCoupledOptimistic P).b = ratVecBitSize P.b + 9 := by
    simp [ratVecBitSize_def, Fintype.sum_sum_type, ratEntryBitSize_zero_ep]
  have hsq : P.bitSize ≤ P.bitSize ^ 2 := Nat.le_self_pow (by omega) P.bitSize
  have hprod1 : Fintype.card μ_u * Fintype.card ι_y ≤ P.bitSize ^ 2 :=
    (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq P.bitSize).symm
  have hprod2 : Fintype.card μ_l * Fintype.card ι_y ≤ P.bitSize ^ 2 :=
    (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq P.bitSize).symm
  rw [(epsilonCoupledOptimistic P).bitSize_def, hG, hg, hc, hd, hf, hA, hB, ha, hC, hD, hb]
  simp only [Fintype.card_sum, Fintype.card_unique]
  omega

end EpsilonCoupledBitSize

/-! ### 2. Lemma 3.5: Equivalence of (1) and auxiliary coupled problem (11) -/

section Lemma35
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]

private lemma attains_of_lowerFeasible_nonempty_isCompact
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    (h1 : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    ∀ x ∈ P.upperSet, ∃ y ∈ P.lowerArgmin x, ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y' := by
  intro x hx
  obtain ⟨_, y, hy, _, hmin⟩ :=
    P.isFeasible_and_exists_attains_of_isCompact hx (h1 x hx).1 (h1 x hx).2
  exact ⟨y, hy, hmin⟩

/-- For every bilevel-feasible point `x` of `P` and any `ȳ ∈ P.lowerArgmin x` minimizing
`P.d ⬝ᵥ ·` over `P.lowerArgmin x`, `(x, ȳ)` is bilevel feasible for `epsilonCoupledOptimistic P`
with the same objective value. -/
theorem opt_wo_cc_to_epsilonCoupledOptimistic_feasible
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ} {yBar : ι_y → ℝ}
    (hx : P.IsFeasible x) (hyBar : yBar ∈ P.lowerArgmin x)
    (hmin : ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ yBar ≤ P.d ⬝ᵥ y') :
    (epsilonCoupledOptimistic P).IsFeasible (Sum.elim x yBar) ∧
      (epsilonCoupledOptimistic P).objective (Sum.elim x yBar) = P.objective x := by
  have hz : (epsilonCoupledOptimistic P).IsFeasible (Sum.elim x yBar) :=
    epsilonCoupledOptimistic_isFeasible_iff.mpr ⟨hx.1, hyBar⟩
  refine ⟨hz, ?_⟩
  rw [epsilonCoupledOptimistic_objective_of_isFeasible hz, P.objective_eq_of_isMin hyBar hmin]
  simp

/-- Whenever `P.d ⬝ᵥ ·` attains its minimum on `P.lowerArgmin x`, every `x ∈ P.upperSet` is
bilevel feasible for `P` and lifts to a bilevel-feasible `(x, ȳ)` of
`epsilonCoupledOptimistic P` with the same objective value. -/
theorem exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet)
    (hatt : ∃ y ∈ P.lowerArgmin x, ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y') :
    P.IsFeasible x ∧ ∃ yBar ∈ P.lowerArgmin x,
      (epsilonCoupledOptimistic P).IsFeasible (Sum.elim x yBar) ∧
      (epsilonCoupledOptimistic P).objective (Sum.elim x yBar) = P.objective x := by
  obtain ⟨yBar, hyBar, hmin⟩ := hatt
  have hxf : P.IsFeasible x := ⟨hx, ⟨yBar, hyBar⟩, ⟨P.d ⬝ᵥ yBar, Set.forall_mem_image.mpr hmin⟩⟩
  obtain ⟨hzf, hobj⟩ := opt_wo_cc_to_epsilonCoupledOptimistic_feasible hxf hyBar hmin
  exact ⟨hxf, yBar, hyBar, hzf, hobj⟩

/-- Under nonempty compact `P.lowerFeasible x`, every `x ∈ P.upperSet` lifts to a
bilevel-feasible `(x, ȳ)` of `epsilonCoupledOptimistic P` with the same objective value. -/
theorem exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_isCompact
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet) (hne : (P.lowerFeasible x).Nonempty)
    (hK : IsCompact (P.lowerFeasible x)) :
    P.IsFeasible x ∧ ∃ yBar ∈ P.lowerArgmin x,
      (epsilonCoupledOptimistic P).IsFeasible (Sum.elim x yBar) ∧
      (epsilonCoupledOptimistic P).objective (Sum.elim x yBar) = P.objective x := by
  obtain ⟨_, yBar, hyBar, _, hmin⟩ := P.isFeasible_and_exists_attains_of_isCompact hx hne hK
  exact exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hx ⟨yBar, hyBar, hmin⟩

/-- For every globally optimal point `z = (x, ȳ)` of `epsilonCoupledOptimistic P`, `x` is bilevel
feasible for `P` with `P.objective x = (epsilonCoupledOptimistic P).objective z`. Moreover, when
`P.d ⬝ᵥ ·` attains its minimum over `P.lowerArgmin x'` for all `x' ∈ P.upperSet`, `x` is
globally optimal for `P`. -/
theorem epsilonCoupledOptimistic_isGloballyOptimal_proj_of_attains
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    (hz : (epsilonCoupledOptimistic P).IsGloballyOptimal z) :
    P.IsFeasible (fun i ↦ z (.inl i)) ∧
      P.objective (fun i ↦ z (.inl i)) = (epsilonCoupledOptimistic P).objective z ∧
      ((∀ x' ∈ P.upperSet, ∃ y' ∈ P.lowerArgmin x',
          ∀ y'' ∈ P.lowerArgmin x', P.d ⬝ᵥ y' ≤ P.d ⬝ᵥ y'') →
        P.IsGloballyOptimal (fun i ↦ z (.inl i))) := by
  let x := fun i ↦ z (.inl i)
  let yBar := fun j ↦ z (.inr j)
  obtain ⟨hxU, hyBar⟩ := epsilonCoupledOptimistic_isFeasible_iff.mp hz.1
  have hmin : ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ yBar ≤ P.d ⬝ᵥ y' := by
    intro y' hy'
    have hz' : (epsilonCoupledOptimistic P).IsFeasible (Sum.elim x y') :=
      epsilonCoupledOptimistic_isFeasible_iff.mpr ⟨hxU, hy'⟩
    have hle := hz.2 (Sum.elim x y') hz'
    rw [epsilonCoupledOptimistic_objective_of_isFeasible hz.1,
      epsilonCoupledOptimistic_objective_of_isFeasible hz'] at hle
    simp only [Sum.elim_inl, Sum.elim_inr] at hle
    linarith
  have hxf : P.IsFeasible x := ⟨hxU, ⟨yBar, hyBar⟩, ⟨P.d ⬝ᵥ yBar, Set.forall_mem_image.mpr hmin⟩⟩
  have hobj : P.objective x = (epsilonCoupledOptimistic P).objective z := by
    rw [P.objective_eq_of_isMin hyBar hmin, epsilonCoupledOptimistic_objective_of_isFeasible hz.1]
  refine ⟨hxf, hobj, fun hAttain ↦ ⟨hxf, fun x' hx'f ↦ ?_⟩⟩
  obtain ⟨_, y', _, hz'f, hz'obj⟩ :=
    exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hx'f.1 (hAttain x' hx'f.1)
  rw [hobj, ← hz'obj]
  exact hz.2 (Sum.elim x' y') hz'f

/-- When all lower-level feasible sets on `P.upperSet` are nonempty and compact, any global
optimum `z = (x, ȳ)` of `epsilonCoupledOptimistic P` projects to a global optimum `x` of `P`. -/
theorem epsilonCoupledOptimistic_isGloballyOptimal_proj
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    (hz : (epsilonCoupledOptimistic P).IsGloballyOptimal z) :
    P.IsFeasible (fun i ↦ z (.inl i)) ∧
      P.objective (fun i ↦ z (.inl i)) = (epsilonCoupledOptimistic P).objective z ∧
      ((∀ x' ∈ P.upperSet,
        (P.lowerFeasible x').Nonempty ∧ IsCompact (P.lowerFeasible x')) →
          P.IsGloballyOptimal (fun i ↦ z (.inl i))) :=
  let ⟨hxf, hobj, hopt⟩ := epsilonCoupledOptimistic_isGloballyOptimal_proj_of_attains hz
  ⟨hxf, hobj, fun h1 ↦ hopt (attains_of_lowerFeasible_nonempty_isCompact h1)⟩

/-- Whenever `P.d ⬝ᵥ ·` attains its minimum over `P.lowerArgmin x` for every `x ∈ P.upperSet`,
`P.globalOptima` is the `x`-projection of `(epsilonCoupledOptimistic P).globalOptima`. -/
theorem epsilonCoupledOptimistic_globalOptima_proj_of_attains
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    (hAttain : ∀ x ∈ P.upperSet,
      ∃ y ∈ P.lowerArgmin x, ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y') :
    P.globalOptima = (fun z i ↦ z (.inl i)) '' (epsilonCoupledOptimistic P).globalOptima := by
  ext x
  simp only [UncoupledOptimisticBilevel.mem_globalOptima_iff, Set.mem_image,
    CoupledOptimisticBilevel.mem_globalOptima_iff]
  refine ⟨fun hxOpt ↦ ?_, fun ⟨z, hzOpt, hzx⟩ ↦
    hzx ▸ (epsilonCoupledOptimistic_isGloballyOptimal_proj_of_attains hzOpt).2.2 hAttain⟩
  obtain ⟨_, yBar, _, hzf, hzobj⟩ :=
    exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains
      hxOpt.1.1 (hAttain x hxOpt.1.1)
  refine ⟨Sum.elim x yBar, ⟨hzf, fun z' hz'f ↦ ?_⟩, rfl⟩
  let x' := fun i ↦ z' (.inl i)
  obtain ⟨hx'U, hy'⟩ := epsilonCoupledOptimistic_isFeasible_iff.mp hz'f
  obtain ⟨hx'f, _, _, _, _⟩ :=
    exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hx'U (hAttain x' hx'U)
  have hle_obj : P.objective x' ≤ (epsilonCoupledOptimistic P).objective z' := by
    rw [epsilonCoupledOptimistic_objective_of_isFeasible hz'f]
    exact P.objective_le_of_mem_lowerArgmin hx'f hy'
  rw [hzobj]
  exact (hxOpt.2 x' hx'f).trans hle_obj

/-- When lower-level feasible sets on `P.upperSet` are nonempty and compact, `P.globalOptima` is
the `x`-projection of `(epsilonCoupledOptimistic P).globalOptima`. -/
theorem epsilonCoupledOptimistic_globalOptima_proj
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    (h1 : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    P.globalOptima = (fun z i ↦ z (.inl i)) '' (epsilonCoupledOptimistic P).globalOptima :=
  epsilonCoupledOptimistic_globalOptima_proj_of_attains
    (attains_of_lowerFeasible_nonempty_isCompact h1)

/-- Whenever `P.d ⬝ᵥ ·` attains its minimum over `P.lowerArgmin x` for every `x ∈ P.upperSet`, `P`
and `epsilonCoupledOptimistic P` have equal extended-real and real optimal objective values. -/
theorem epsilonCoupledOptimistic_optValue_of_attains
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    (hAttain : ∀ x ∈ P.upperSet,
      ∃ y ∈ P.lowerArgmin x, ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y') :
    P.optValueEReal = (epsilonCoupledOptimistic P).optValueEReal ∧
      (P.upperSet.Nonempty → BddBelow (P.objective '' P.upperSet) →
        P.optValue = (epsilonCoupledOptimistic P).optValue) := by
  have hsub : P.objective '' {x | P.IsFeasible x} ⊆
      (epsilonCoupledOptimistic P).objective ''
        {z | (epsilonCoupledOptimistic P).IsFeasible z} := by
    rintro _ ⟨x, hxf, rfl⟩
    obtain ⟨_, yBar, _, hzf, hzobj⟩ :=
      exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hxf.1 (hAttain x hxf.1)
    exact ⟨Sum.elim x yBar, hzf, hzobj⟩
  have hdom : ∀ z, (epsilonCoupledOptimistic P).IsFeasible z →
      ∃ x, P.IsFeasible x ∧ P.objective x ≤ (epsilonCoupledOptimistic P).objective z := by
    intro z hzf
    obtain ⟨hxU, hyBar⟩ := epsilonCoupledOptimistic_isFeasible_iff.mp hzf
    obtain ⟨hxf, _, _, _, _⟩ :=
      exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hxU (hAttain _ hxU)
    refine ⟨_, hxf, ?_⟩
    rw [epsilonCoupledOptimistic_objective_of_isFeasible hzf]
    exact P.objective_le_of_mem_lowerArgmin hxf hyBar
  have hsubE : (fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x} ⊆
      (fun z ↦ ((epsilonCoupledOptimistic P).objective z : EReal)) ''
        {z | (epsilonCoupledOptimistic P).IsFeasible z} := by
    rintro _ ⟨x, hxf, rfl⟩
    obtain ⟨z, hzf, hzobj⟩ := hsub ⟨x, hxf, rfl⟩
    exact ⟨z, hzf, congrArg Real.toEReal hzobj⟩
  refine ⟨le_antisymm ?_ (sInf_le_sInf hsubE), fun ⟨x₀, hx₀U⟩ hbdd ↦ ?_⟩
  · refine le_sInf ?_
    rintro _ ⟨z, hzf, rfl⟩
    obtain ⟨x, hxf, hle⟩ := hdom z hzf
    have hxmem : (P.objective x : EReal) ∈
        (fun a ↦ (P.objective a : EReal)) '' {a | P.IsFeasible a} := ⟨x, hxf, rfl⟩
    exact (sInf_le hxmem).trans (EReal.coe_le_coe_iff.mpr hle)
  · obtain ⟨hx₀f, _, _, _, _⟩ :=
      exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hx₀U (hAttain x₀ hx₀U)
    have hAne : (P.objective '' {x | P.IsFeasible x}).Nonempty := ⟨P.objective x₀, x₀, hx₀f, rfl⟩
    have hBne : ((epsilonCoupledOptimistic P).objective ''
        {z | (epsilonCoupledOptimistic P).IsFeasible z}).Nonempty :=
      ⟨P.objective x₀, hsub ⟨x₀, hx₀f, rfl⟩⟩
    have hAbdd : BddBelow (P.objective '' {x | P.IsFeasible x}) :=
      hbdd.mono (Set.image_mono fun _ hx ↦ hx.1)
    have hle1 : P.optValue ≤ (epsilonCoupledOptimistic P).optValue := by
      refine le_csInf hBne ?_
      rintro _ ⟨z, hzf, rfl⟩
      obtain ⟨x, hxf, hle⟩ := hdom z hzf
      exact (csInf_le hAbdd ⟨x, hxf, rfl⟩).trans hle
    have hBbdd : BddBelow ((epsilonCoupledOptimistic P).objective ''
        {z | (epsilonCoupledOptimistic P).IsFeasible z}) :=
      ⟨P.optValue, fun _ ⟨z, hzf, h⟩ ↦ h ▸ by
        obtain ⟨x, hxf, hle⟩ := hdom z hzf
        exact (csInf_le hAbdd ⟨x, hxf, rfl⟩).trans hle⟩
    exact le_antisymm hle1 (le_csInf hAne fun _ ⟨x, hxf, h⟩ ↦ h ▸ csInf_le hBbdd (hsub ⟨x, hxf,
      rfl⟩))

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, `P` and
`epsilonCoupledOptimistic P` have equal extended-real and real optimal objective values. -/
theorem epsilonCoupledOptimistic_optValue
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    (h1 : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    P.optValueEReal = (epsilonCoupledOptimistic P).optValueEReal ∧
      (P.upperSet.Nonempty → BddBelow (P.objective '' P.upperSet) →
        P.optValue = (epsilonCoupledOptimistic P).optValue) :=
  epsilonCoupledOptimistic_optValue_of_attains (attains_of_lowerFeasible_nonempty_isCompact h1)

end Lemma35

/-! ### 3. Uncoupled penalized optimistic problem (13) and Lemma 3.6 -/

section EpsilonUncoupledOpt

/-- Uncoupled penalized optimistic bilevel reformulation obtained from
`epsilonCoupledOptimistic P` by moving the coupling constraint `-ε ≥ 0` into the upper-level
follower objective with penalty parameter `κ`. -/
def epsilonUncoupledOptimistic {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    UncoupledOptimisticBilevel (ι_x ⊕ ι_y) (ι_y ⊕ Unit) (μ_u ⊕ μ_l)
      (((μ_l ⊕ Unit) ⊕ Unit) ⊕ Unit) R where
  G := (epsilonCoupledOptimistic P).G
  g := (epsilonCoupledOptimistic P).g
  c := (epsilonCoupledOptimistic P).c
  d := Sum.elim (0 : ι_y → R) (fun _ ↦ κ)
  f := (epsilonCoupledOptimistic P).f
  C := (epsilonCoupledOptimistic P).C
  D := (epsilonCoupledOptimistic P).D
  b := (epsilonCoupledOptimistic P).b

lemma epsilonUncoupledOptimistic_def {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    epsilonUncoupledOptimistic P κ =
      { G := (epsilonCoupledOptimistic P).G
        g := (epsilonCoupledOptimistic P).g
        c := (epsilonCoupledOptimistic P).c
        d := Sum.elim (0 : ι_y → R) (fun _ ↦ κ)
        f := (epsilonCoupledOptimistic P).f
        C := (epsilonCoupledOptimistic P).C
        D := (epsilonCoupledOptimistic P).D
        b := (epsilonCoupledOptimistic P).b } := rfl

@[simp] lemma epsilonUncoupledOptimistic_G {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).G = (epsilonCoupledOptimistic P).G := rfl
@[simp] lemma epsilonUncoupledOptimistic_g {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).g = (epsilonCoupledOptimistic P).g := rfl
@[simp] lemma epsilonUncoupledOptimistic_c {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).c = (epsilonCoupledOptimistic P).c := rfl
@[simp] lemma epsilonUncoupledOptimistic_d {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).d = Sum.elim (0 : ι_y → R) (fun _ ↦ κ) := rfl
@[simp] lemma epsilonUncoupledOptimistic_f {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).f = (epsilonCoupledOptimistic P).f := rfl
@[simp] lemma epsilonUncoupledOptimistic_C {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).C = (epsilonCoupledOptimistic P).C := rfl
@[simp] lemma epsilonUncoupledOptimistic_D {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).D = (epsilonCoupledOptimistic P).D := rfl
@[simp] lemma epsilonUncoupledOptimistic_b {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    (epsilonUncoupledOptimistic P κ).b = (epsilonCoupledOptimistic P).b := rfl

/-- Casting `epsilonUncoupledOptimistic P κ` from `ℚ` to `ℝ` commutes with `toReal`. -/
@[simp] theorem epsilonUncoupledOptimistic_toReal {ι_x ι_y μ_u μ_l : Type*}
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) (κ : ℚ) :
    (epsilonUncoupledOptimistic P κ).toReal = epsilonUncoupledOptimistic P.toReal (κ : ℝ) := by
  ext r w
  · rcases r with k | l <;> rcases w with i | j <;> simp [epsilonUncoupledOptimistic_def,
      epsilonCoupledOptimistic_def]
  · rcases r with k | l <;> simp [epsilonUncoupledOptimistic_def]
  · rcases r with i | j <;> simp [epsilonUncoupledOptimistic_def]
  · rcases r with j | u <;> simp [epsilonUncoupledOptimistic_def]
  · rcases r with j | u <;> simp [epsilonUncoupledOptimistic_def]
  · rcases r with ((l | u) | u) | u <;> rcases w with i | j <;>
      simp [epsilonUncoupledOptimistic_def, epsilonCoupledOptimistic_def]
  · rcases r with ((l | u) | u) | u <;> rcases w with j | v <;>
      simp [epsilonUncoupledOptimistic_def, epsilonCoupledOptimistic_def]
  · rcases r with ((l | u) | u) | u <;> simp [epsilonUncoupledOptimistic_def]

section EquivalenceWithPenalizedCoupled
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]

private lemma epsilonUncoupledOptimistic_d_dot_eq
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (κ : ℝ)
    {z : ι_x ⊕ ι_y → ℝ} {w : ι_y ⊕ Unit → ℝ}
    (hyBar : (fun j ↦ z (.inr j)) ∈ P.lowerFeasible (fun i ↦ z (.inl i)))
    (hw : w ∈ (epsilonUncoupledOptimistic P κ).lowerArgmin z) :
    (epsilonUncoupledOptimistic P κ).d ⬝ᵥ w =
      κ * (P.f ⬝ᵥ (fun j ↦ z (.inr j)) -
        lowerOptVal P.f P.C P.D P.b (fun i ↦ z (.inl i))) := by
  have hw' : w ∈ (epsilonCoupledOptimistic P).lowerArgmin z := hw
  rw [mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar] at hw'
  have hd : (epsilonUncoupledOptimistic P κ).d ⬝ᵥ w = κ * w (.inr ()) := by
    simp [epsilonUncoupledOptimistic_d, dotProduct, Fintype.sum_sum_type]
  rw [hd, hw'.2, dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hw'.1]

/-- Feasibility and objective evaluation of `epsilonUncoupledOptimistic P κ` for any `κ : ℝ`. -/
theorem epsilonUncoupledOptimistic_isFeasible_and_objective
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (κ : ℝ) (z : ι_x ⊕ ι_y → ℝ) :
    ((epsilonUncoupledOptimistic P κ).IsFeasible z ↔
      z ∈ (epsilonCoupledOptimistic P).upperSet ∧
        (P.lowerArgmin (fun i ↦ z (.inl i))).Nonempty) ∧
    ((epsilonUncoupledOptimistic P κ).IsFeasible z →
      (epsilonUncoupledOptimistic P κ).objective z =
        P.c ⬝ᵥ (fun i ↦ z (.inl i)) + P.d ⬝ᵥ (fun j ↦ z (.inr j)) +
          κ * (P.f ⬝ᵥ (fun j ↦ z (.inr j)) -
            lowerOptVal P.f P.C P.D P.b (fun i ↦ z (.inl i)))) := by
  set V := κ * (P.f ⬝ᵥ (fun j ↦ z (.inr j)) - lowerOptVal P.f P.C P.D P.b (fun i ↦ z (.inl i)))
  have hconst (hzU : z ∈ (epsilonCoupledOptimistic P).upperSet) :
      ∀ w ∈ (epsilonUncoupledOptimistic P κ).lowerArgmin z,
        (epsilonUncoupledOptimistic P κ).d ⬝ᵥ w = V :=
    fun _ hw ↦ epsilonUncoupledOptimistic_d_dot_eq P κ
      (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2 hw
  have hfeas : (epsilonUncoupledOptimistic P κ).IsFeasible z ↔
      z ∈ (epsilonCoupledOptimistic P).upperSet ∧
        (P.lowerArgmin (fun i ↦ z (.inl i))).Nonempty := by
    rw [(epsilonUncoupledOptimistic P κ).isFeasible_iff]
    refine ⟨fun ⟨hzU, ⟨w, hw⟩, _⟩ ↦ ?_, fun ⟨hzU, y, hy⟩ ↦ ?_⟩
    · have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
      exact ⟨hzU, ⟨_, ((mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mp hw).1⟩⟩
    · have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
      let w₀ : ι_y ⊕ Unit → ℝ :=
        Sum.elim y (fun _ ↦ P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ y)
      have hw₀ : w₀ ∈ (epsilonUncoupledOptimistic P κ).lowerArgmin z :=
        (mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mpr ⟨hy, rfl⟩
      exact ⟨hzU, ⟨w₀, hw₀⟩, ⟨V, Set.forall_mem_image.mpr fun w hw ↦ (hconst hzU w hw).ge⟩⟩
  refine ⟨hfeas, fun hzf ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := hzf.2.1
  have hzU : z ∈ (epsilonCoupledOptimistic P).upperSet := hzf.1
  rw [(epsilonUncoupledOptimistic P κ).objective_eq_of_isMin hw₀
    (fun w' hw' ↦ by rw [hconst hzU w₀ hw₀, hconst hzU w' hw']), hconst hzU w₀ hw₀]
  simp [epsilonUncoupledOptimistic_c, epsilonCoupledOptimistic_c, dotProduct,
    Fintype.sum_sum_type, V, add_assoc]

/-- For every `κ ≥ 0`, `penalizedCoupledOptimistic (epsilonCoupledOptimistic P) κ` and
`epsilonUncoupledOptimistic P κ` have identical feasible sets, objectives, global optima,
and optimal values. -/
theorem penalizedCoupledOptimistic_epsilon_eq
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∀ z, (penalizedCoupledOptimistic (epsilonCoupledOptimistic P) κ).IsFeasible z ↔
      (epsilonUncoupledOptimistic P κ).IsFeasible z) ∧
    (∀ z, (epsilonUncoupledOptimistic P κ).IsFeasible z →
      (penalizedCoupledOptimistic (epsilonCoupledOptimistic P) κ).objective z =
        (epsilonUncoupledOptimistic P κ).objective z) ∧
    (penalizedCoupledOptimistic (epsilonCoupledOptimistic P) κ).globalOptima =
      (epsilonUncoupledOptimistic P κ).globalOptima ∧
    (penalizedCoupledOptimistic (epsilonCoupledOptimistic P) κ).optValue =
      (epsilonUncoupledOptimistic P κ).optValue ∧
    (penalizedCoupledOptimistic (epsilonCoupledOptimistic P) κ).optValueEReal =
      (epsilonUncoupledOptimistic P κ).optValueEReal := by
  let Q := epsilonCoupledOptimistic P
  have hrow (z : ι_x ⊕ ι_y → ℝ) (w : ι_y ⊕ Unit → ℝ) :
      Q.a () - (Q.A *ᵥ z) () - (Q.B *ᵥ w) () = w (.inr ()) := by
    simp [Q, epsilonCoupledOptimistic_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hviol (z : ι_x ⊕ ι_y → ℝ) (hzU : z ∈ Q.upperSet) (w : ι_y ⊕ Unit → ℝ)
      (hw : w ∈ Q.lowerArgmin z) :
      couplingViolation Q z w = w (.inr ()) := by
    have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
    have hw' := (mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mp hw
    have hε0 : 0 ≤ w (.inr ()) := by have := hw'.1.2 _ hyBar; linarith [hw'.2]
    rw [le_antisymm_iff, couplingViolation_le_iff]
    refine ⟨⟨hε0, fun _ ↦ by linarith [hrow z w]⟩,
      (hrow z w).symm.trans_le (le_couplingViolation Q z w ())⟩
  have hpen_le {z : ι_x ⊕ ι_y → ℝ} (hzU : z ∈ Q.upperSet) {w₀ : ι_y ⊕ Unit → ℝ}
      (hw₀Q : w₀ ∈ Q.lowerArgmin z) {w'' : (ι_y ⊕ Unit) ⊕ Unit → ℝ}
      (hw'' : w'' ∈ (penalizedCoupledOptimistic Q κ).lowerArgmin z) :
      κ * w₀ (.inr ()) ≤ (penalizedCoupledOptimistic Q κ).d ⬝ᵥ w'' := by
    have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
    rw [mem_penalizedCoupledOptimistic_lowerArgmin_iff] at hw''
    have hvw'' : w'' (.inl (.inr ())) ≤ w'' (.inr ()) :=
      (hviol z hzU _ hw''.1).symm.trans_le hw''.2
    have heq_eps : w'' (.inl (.inr ())) = w₀ (.inr ()) := by
      have ha := (mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mp hw''.1
      have hb := (mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mp hw₀Q
      rw [ha.2, hb.2, dotProduct_eq_lowerOptVal_of_mem_lowerArgmin ha.1,
        dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hb.1]
    have hQd : ∀ w : ι_y ⊕ Unit, Q.d w = 0 := fun _ ↦ rfl
    simp only [penalizedCoupledOptimistic_d, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inl,
      Sum.elim_inr, hQd, zero_mul, Finset.sum_const_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (heq_eps ▸ hvw'') hκ
  have hfeas_iff (z : ι_x ⊕ ι_y → ℝ) :
      (penalizedCoupledOptimistic Q κ).IsFeasible z ↔
        (epsilonUncoupledOptimistic P κ).IsFeasible z := by
    rw [(penalizedCoupledOptimistic Q κ).isFeasible_iff,
      (epsilonUncoupledOptimistic_isFeasible_and_objective P κ z).1]
    simp only [penalizedCoupledOptimistic_upperSet]
    refine ⟨fun ⟨hzU, ⟨w', hw'⟩, _⟩ ↦ ?_, fun ⟨hzU, y, hy⟩ ↦ ?_⟩
    · have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
      rw [mem_penalizedCoupledOptimistic_lowerArgmin_iff,
        mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar] at hw'
      exact ⟨hzU, ⟨_, hw'.1.1⟩⟩
    · have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
      let w₀ : ι_y ⊕ Unit → ℝ :=
        Sum.elim y (fun _ ↦ P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ y)
      have hw₀Q : w₀ ∈ Q.lowerArgmin z :=
        (mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mpr ⟨hy, rfl⟩
      let w'₀ : (ι_y ⊕ Unit) ⊕ Unit → ℝ := Sum.elim w₀ (fun _ ↦ couplingViolation Q z w₀)
      have hw'₀ : w'₀ ∈ (penalizedCoupledOptimistic Q κ).lowerArgmin z :=
        mem_penalizedCoupledOptimistic_lowerArgmin_iff.mpr ⟨hw₀Q, le_rfl⟩
      exact ⟨hzU, ⟨w'₀, hw'₀⟩, ⟨κ * w₀ (.inr ()),
        Set.forall_mem_image.mpr fun w'' hw'' ↦ hpen_le hzU hw₀Q hw''⟩⟩
  have hobj_eq (z : ι_x ⊕ ι_y → ℝ) (hzf : (epsilonUncoupledOptimistic P κ).IsFeasible z) :
      (penalizedCoupledOptimistic Q κ).objective z =
        (epsilonUncoupledOptimistic P κ).objective z := by
    obtain ⟨hzU, y, hy⟩ := (epsilonUncoupledOptimistic_isFeasible_and_objective P κ z).1.mp hzf
    have hyBar := (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2
    let w₀ : ι_y ⊕ Unit → ℝ :=
      Sum.elim y (fun _ ↦ P.f ⬝ᵥ (fun j ↦ z (.inr j)) - P.f ⬝ᵥ y)
    have hw₀Q : w₀ ∈ Q.lowerArgmin z :=
      (mem_epsilonCoupledOptimistic_lowerArgmin_iff hyBar).mpr ⟨hy, rfl⟩
    let w'₀ : (ι_y ⊕ Unit) ⊕ Unit → ℝ := Sum.elim w₀ (fun _ ↦ w₀ (.inr ()))
    have hw'₀ : w'₀ ∈ (penalizedCoupledOptimistic Q κ).lowerArgmin z :=
      mem_penalizedCoupledOptimistic_lowerArgmin_iff.mpr ⟨hw₀Q, (hviol z hzU w₀ hw₀Q).le⟩
    have hQd : ∀ w : ι_y ⊕ Unit, Q.d w = 0 := fun _ ↦ rfl
    have hdot_w'₀ : (penalizedCoupledOptimistic Q κ).d ⬝ᵥ w'₀ = κ * w₀ (.inr ()) := by
      simp [w'₀, penalizedCoupledOptimistic_d, dotProduct, Fintype.sum_sum_type, hQd]
    rw [(penalizedCoupledOptimistic Q κ).objective_eq_of_isMin hw'₀
        (fun w'' hw'' ↦ hdot_w'₀.trans_le (hpen_le hzU hw₀Q hw'')),
      (epsilonUncoupledOptimistic_isFeasible_and_objective P κ z).2 hzf]
    have hQc_inl : ∀ i : ι_x, Q.c (.inl i) = P.c i := fun _ ↦ rfl
    have hQc_inr : ∀ j : ι_y, Q.c (.inr j) = P.d j := fun _ ↦ rfl
    rw [hdot_w'₀]
    dsimp only [w₀]
    rw [Sum.elim_inr, dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hy]
    simp only [penalizedCoupledOptimistic_c, dotProduct, Fintype.sum_sum_type, hQc_inl, hQc_inr]
  have hset : {z | (penalizedCoupledOptimistic Q κ).IsFeasible z} =
      {z | (epsilonUncoupledOptimistic P κ).IsFeasible z} := Set.ext hfeas_iff
  refine ⟨hfeas_iff, hobj_eq, ?_, ?_, ?_⟩
  · ext z
    simp only [UncoupledOptimisticBilevel.mem_globalOptima_iff,
      UncoupledOptimisticBilevel.isGloballyOptimal_iff]
    refine ⟨fun ⟨hzf, hmin⟩ ↦ ⟨(hfeas_iff z).mp hzf, fun z' hz'f ↦ ?_⟩,
      fun ⟨hzf, hmin⟩ ↦ ⟨(hfeas_iff z).mpr hzf, fun z' hz'f ↦ ?_⟩⟩
    · rw [← hobj_eq z ((hfeas_iff z).mp hzf), ← hobj_eq z' hz'f]
      exact hmin z' ((hfeas_iff z').mpr hz'f)
    · rw [hobj_eq z hzf, hobj_eq z' ((hfeas_iff z').mp hz'f)]
      exact hmin z' ((hfeas_iff z').mp hz'f)
  · rw [(penalizedCoupledOptimistic Q κ).optValue_def,
      (epsilonUncoupledOptimistic P κ).optValue_def, hset]
    exact congrArg sInf (Set.image_congr fun z hzf ↦ hobj_eq z hzf)
  · rw [(penalizedCoupledOptimistic Q κ).optValueEReal_def,
      (epsilonUncoupledOptimistic P κ).optValueEReal_def, hset]
    exact congrArg sInf
      (Set.image_congr fun z hzf ↦ congrArg Real.toEReal (hobj_eq z hzf))

end EquivalenceWithPenalizedCoupled

section Lemma36Helpers

private def qDfd {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_y] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) : ℕ :=
  ratMatDenomProd P.D * ratVecDenomProd P.f * ratVecDenomProd P.d

private lemma qDfd_pos {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_y] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) : 0 < qDfd P :=
  Nat.mul_pos (Nat.mul_pos (ratMatDenomProd_pos P.D) (ratVecDenomProd_pos P.f))
    (ratVecDenomProd_pos P.d)

private lemma qDfd_le_two_pow_bitSize {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) : qDfd P ≤ 2 ^ P.bitSize := by
  calc qDfd P
      ≤ 2 ^ ratMatBitSize P.D * 2 ^ ratVecBitSize P.f * 2 ^ ratVecBitSize P.d := by
        dsimp [qDfd]; gcongr
        · exact ratMatDenomProd_le_two_pow_ratMatBitSize P.D
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.f
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.d
    _ = 2 ^ (ratMatBitSize P.D + ratVecBitSize P.f + ratVecBitSize P.d) := by
        simp only [← pow_add]
    _ ≤ 2 ^ P.bitSize := by
        rw [P.bitSize_def]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

private def kappaEpsNat {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) : ℕ :=
  2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y + 1

private lemma kappaEpsNat_ratEntryBitSize_le {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    ratEntryBitSize (kappaEpsNat P : ℚ) ≤ 3 * P.bitSize ^ 2 + 4 := by
  let L := P.bitSize
  have hiy_le : Fintype.card ι_y ≤ L := P.card_le_bitSize.2.1
  have hsq : Fintype.card ι_y ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hiy_le 2
  have hmul : 2 * L * Fintype.card ι_y ≤ 2 * L ^ 2 :=
    (Nat.mul_le_mul_left (2 * L) hiy_le).trans_eq (by ring)
  let D₁ := 2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * L)) ^ Fintype.card ι_y
  have hD₁_pos : 1 ≤ D₁ := Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos Nat.one_le_two_pow)
  have hD₁_le : D₁ ≤ 2 ^ (3 * L ^ 2) := by
    calc D₁ = 2 ^ (Fintype.card ι_y ^ 2 + 2 * L * Fintype.card ι_y) := by
          dsimp [D₁]; rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (3 * L ^ 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hκ_le : kappaEpsNat P ≤ 2 ^ (3 * L ^ 2 + 1) := by
    calc kappaEpsNat P = D₁ + 1 := rfl
      _ ≤ 2 * D₁ := by omega
      _ ≤ 2 * 2 ^ (3 * L ^ 2) := Nat.mul_le_mul_left 2 hD₁_le
      _ = 2 ^ (3 * L ^ 2 + 1) := by ring
  rw [ratEntryBitSize_def, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  have hlog : Nat.log2 (kappaEpsNat P) ≤ 3 * L ^ 2 + 1 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hκ_le).trans_eq (Nat.log_pow Nat.one_lt_two _)
  change Nat.log2 (kappaEpsNat P) + Nat.log2 1 + 3 ≤ 3 * L ^ 2 + 4
  have hlog1 : Nat.log2 1 = 0 := rfl
  omega

private lemma objective_add_slack_le_epsilonUncoupled {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ)
    {x : ι_x → ℝ} {yBar : ι_y → ℝ}
    (hxU : x ∈ P.toReal.upperSet) (hyBar : yBar ∈ P.toReal.lowerFeasible x)
    (hatt : ∃ y ∈ P.toReal.lowerArgmin x,
      ∀ y' ∈ P.toReal.lowerArgmin x, P.toReal.d ⬝ᵥ y ≤ P.toReal.d ⬝ᵥ y') :
    P.toReal.objective x +
        (P.toReal.f ⬝ᵥ yBar - lowerOptVal P.toReal.f P.toReal.C P.toReal.D P.toReal.b x) ≤
      (epsilonUncoupledOptimistic P.toReal (kappaEpsNat P : ℝ)).objective (Sum.elim x yBar) := by
  classical
  let Q := qDfd P
  have hQ_pos : 0 < Q := qDfd_pos P
  have hQ_R_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ_le : Q ≤ 2 ^ P.bitSize := qDfd_le_two_pow_bitSize P
  let B₀ := 2 ^ (2 * P.bitSize)
  let D₁ := 2 ^ (Fintype.card ι_y ^ 2) * B₀ ^ Fintype.card ι_y
  have hbnd {q : ℚ} (hq : ratEntryBitSize q ≤ P.bitSize) :
      (scaleRatToInt Q q).natAbs ≤ B₀ :=
    (natAbs_scaleRatToInt_le_two_pow_mul Q q).trans
      ((Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hq) hQ_le).trans_eq
        (by dsimp [B₀]; rw [← pow_add, two_mul]))
  let M_Z : Matrix (μ_l ⊕ Unit) ι_y ℤ := Matrix.of (Sum.elim
    (fun l j ↦ scaleRatToInt Q (P.D l j)) (fun _ j ↦ -scaleRatToInt Q (P.f j)))
  let d_Z : ι_y → ℤ := fun j ↦ scaleRatToInt Q (P.d j)
  have hPdef := P.bitSize_def
  have hM_bnd : ∀ r j, (M_Z r j).natAbs ≤ B₀ := fun r j ↦ match r with
    | .inl l => hbnd ((ratEntryBitSize_le_ratMatBitSize P.D l j).trans (by omega))
    | .inr _ => (Int.natAbs_neg _).trans_le
        (hbnd ((ratEntryBitSize_le_ratVecBitSize P.f j).trans (by omega)))
  have hd_bnd : ∀ j, (d_Z j).natAbs ≤ B₀ := fun j ↦
    hbnd ((ratEntryBitSize_le_ratVecBitSize P.d j).trans (by omega))
  have hD_cast (l : μ_l) (j : ι_y) :
      ((scaleRatToInt Q (P.D l j) : ℤ) : ℝ) = (Q : ℝ) * P.toReal.D l j :=
    cast_scaleRatToInt (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (den_dvd_ratMatDenomProd P.D l j) _) _)
  have hf_cast (j : ι_y) : ((scaleRatToInt Q (P.f j) : ℤ) : ℝ) = (Q : ℝ) * P.toReal.f j :=
    cast_scaleRatToInt (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (den_dvd_ratVecDenomProd P.f j) _) _)
  have hd_cast (j : ι_y) : ((scaleRatToInt Q (P.d j) : ℤ) : ℝ) = (Q : ℝ) * P.toReal.d j :=
    cast_scaleRatToInt (dvd_mul_of_dvd_right (den_dvd_ratVecDenomProd P.d j) _)
  have hD_mulVec (y : ι_y → ℝ) (l : μ_l) :
      (M_Z.map (Int.cast : ℤ → ℝ) *ᵥ y) (.inl l) = (Q : ℝ) * (P.toReal.D *ᵥ y) l := by
    simp only [M_Z, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Sum.elim_inl,
      hD_cast, mul_assoc, ← Finset.mul_sum]
  have hf_mulVec (y : ι_y → ℝ) :
      (M_Z.map (Int.cast : ℤ → ℝ) *ᵥ y) (.inr ()) = -(Q : ℝ) * (P.toReal.f ⬝ᵥ y) := by
    simp only [M_Z, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr,
      Int.cast_neg, hf_cast, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  have hd_dot (y : ι_y → ℝ) : (fun j ↦ (d_Z j : ℝ)) ⬝ᵥ y = (Q : ℝ) * (P.toReal.d ⬝ᵥ y) := by
    simp only [d_Z, dotProduct, hd_cast, mul_assoc, ← Finset.mul_sum]
  obtain ⟨y_opt, hy_opt, hmin⟩ := hatt
  let φ_x := lowerOptVal P.toReal.f P.toReal.C P.toReal.D P.toReal.b x
  have hφ_eq : P.toReal.f ⬝ᵥ y_opt = φ_x := dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hy_opt
  let r_x : μ_l ⊕ Unit → ℝ := Sum.elim
    (fun l ↦ (Q : ℝ) * (P.toReal.b l - (P.toReal.C *ᵥ x) l)) (fun _ ↦ -(Q : ℝ) * φ_x)
  have hr_iff (y : ι_y → ℝ) :
      r_x ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ y ↔ y ∈ P.toReal.lowerArgmin x := by
    rw [UncoupledOptimisticBilevel.lowerArgmin_def,
      mem_lowerArgmin_iff_le_lowerOptVal ⟨y_opt, hy_opt⟩]
    change (∀ s, r_x s ≤ (M_Z.map (Int.cast : ℤ → ℝ) *ᵥ y) s) ↔
      y ∈ P.toReal.lowerFeasible x ∧ P.toReal.f ⬝ᵥ y ≤ φ_x
    simp only [Sum.forall, Unique.forall_iff, r_x, Sum.elim_inl, Sum.elim_inr, hD_mulVec,
      hf_mulVec, P.toReal.mem_lowerFeasible_iff, Pi.le_def, Pi.add_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun l ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun l ↦ ?_, ?_⟩⟩
    · have hl := le_of_mul_le_mul_left (h1 l) hQ_R_pos; linarith
    · have hf_le : (Q : ℝ) * (P.toReal.f ⬝ᵥ y) ≤ (Q : ℝ) * φ_x := by linarith
      exact le_of_mul_le_mul_left hf_le hQ_R_pos
    · exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (h1 l)) hQ_R_pos.le
    · have hf_le := mul_le_mul_of_nonneg_left h2 hQ_R_pos.le; linarith
  obtain ⟨y_star, u_star, hy_star_feas, hy_star_min, hu_star_eq, hu_star_bnd, hstrong⟩ :=
    exists_poly_int_dual_bound_of_ineq_real_rhs (M_Z := M_Z) (r := r_x) (c_Z := d_Z)
      (δ := (Q : ℝ) * (P.toReal.d ⬝ᵥ y_opt)) (B := B₀) Nat.one_le_two_pow hM_bnd hd_bnd
      ⟨y_opt, (hr_iff y_opt).mpr hy_opt⟩
      (fun y hy ↦ (hd_dot y).symm ▸
        mul_le_mul_of_nonneg_left (hmin y ((hr_iff y).mp hy)) hQ_R_pos.le)
  have hy_star : y_star ∈ P.toReal.lowerArgmin x := (hr_iff y_star).mp hy_star_feas
  have hd_star : (fun j ↦ (d_Z j : ℝ)) ⬝ᵥ y_star = (Q : ℝ) * (P.toReal.d ⬝ᵥ y_opt) :=
    le_antisymm ((hy_star_min y_opt ((hr_iff y_opt).mpr hy_opt)).trans_eq (hd_dot y_opt))
      ((hd_dot y_star).symm ▸ mul_le_mul_of_nonneg_left (hmin y_star hy_star) hQ_R_pos.le)
  let ε := P.toReal.f ⬝ᵥ yBar - φ_x
  have hε : 0 ≤ ε := by have := hy_opt.2 yBar hyBar; linarith [hφ_eq]
  have hweak := weak_duality_slack_bound (R₀ := μ_l) (μ_c := Unit) (V_idx := ι_y)
    (fun k ↦ (hu_star_bnd k).1) hu_star_eq hstrong (z := yBar) (Q₀ := (Q : ℝ)) (ε := ε)
    (κ_R := (Q : ℝ) * (D₁ : ℝ))
    (fun l ↦ by
      have hl := hyBar l; simp only [Pi.add_apply] at hl; rw [hD_mulVec]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ_R_pos.le)
    (fun _ ↦ by rw [hf_mulVec]; change -(Q : ℝ) * φ_x ≤ -(Q : ℝ) * (P.toReal.f ⬝ᵥ yBar) +
        (Q : ℝ) * ε; dsimp [ε]; linarith)
    hε (by simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
           exact mul_le_mul_of_nonneg_left (hu_star_bnd (.inr ())).2 hQ_R_pos.le)
  rw [hd_star, hd_dot] at hweak
  have hdy : P.toReal.d ⬝ᵥ y_opt ≤ P.toReal.d ⬝ᵥ yBar + (D₁ : ℝ) * ε :=
    le_of_mul_le_mul_left (by linarith [mul_add (Q : ℝ) (P.toReal.d ⬝ᵥ yBar) ((D₁ : ℝ) * ε)])
      hQ_R_pos
  have hz_feas : (epsilonUncoupledOptimistic P.toReal (kappaEpsNat P : ℝ)).IsFeasible
      (Sum.elim x yBar) :=
    (epsilonUncoupledOptimistic_isFeasible_and_objective P.toReal (kappaEpsNat P : ℝ)
      (Sum.elim x yBar)).1.mpr
      ⟨mem_epsilonCoupledOptimistic_upperSet_iff.mpr ⟨hxU, hyBar⟩, ⟨y_opt, hy_opt⟩⟩
  rw [(epsilonUncoupledOptimistic_isFeasible_and_objective P.toReal (kappaEpsNat P : ℝ)
      (Sum.elim x yBar)).2 hz_feas, P.toReal.objective_eq_of_isMin hy_opt hmin]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hκ_eq : (kappaEpsNat P : ℝ) = (D₁ : ℝ) + 1 := by
    dsimp [kappaEpsNat, D₁, B₀]; push_cast; ring
  change P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y_opt + ε ≤
    P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ yBar + (kappaEpsNat P : ℝ) * ε
  rw [hκ_eq]; nlinarith

end Lemma36Helpers

/-- For a rational `UncoupledOptimisticBilevel` problem `P` such that `P.toReal.upperSet` is
nonempty, `P.toReal.objective` is bounded below on `P.toReal.upperSet`, and `P.toReal.d ⬝ᵥ ·`
attains its minimum over `P.toReal.lowerArgmin x` for every `x ∈ P.toReal.upperSet`, there exists
`κ : ℚ` with `0 < κ` and `ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4` such that
`(epsilonCoupledOptimistic P).toReal` and `(epsilonUncoupledOptimistic P κ).toReal` have identical
global optima and optimal values. -/
theorem exists_poly_penalty_epsilonCoupledOptimistic_eq_of_attains {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ)
    (hAttain : ∀ x ∈ P.toReal.upperSet,
      ∃ y ∈ P.toReal.lowerArgmin x, ∀ y' ∈ P.toReal.lowerArgmin x,
        P.toReal.d ⬝ᵥ y ≤ P.toReal.d ⬝ᵥ y')
    (hne : P.toReal.upperSet.Nonempty)
    (hbdd : BddBelow (P.toReal.objective '' P.toReal.upperSet)) :
    ∃ κ : ℚ, 0 < κ ∧
      ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4 ∧
      (epsilonCoupledOptimistic P).toReal.globalOptima =
        (epsilonUncoupledOptimistic P κ).toReal.globalOptima ∧
      (epsilonCoupledOptimistic P).toReal.optValue =
        (epsilonUncoupledOptimistic P κ).toReal.optValue ∧
      (epsilonCoupledOptimistic P).toReal.optValueEReal =
        (epsilonUncoupledOptimistic P κ).toReal.optValueEReal := by
  let κ_nat := kappaEpsNat P
  have hκ_pos : (0 : ℚ) < (κ_nat : ℚ) := Nat.cast_pos.mpr (by dsimp [κ_nat, kappaEpsNat]; omega)
  let C := epsilonCoupledOptimistic P.toReal
  let U := epsilonUncoupledOptimistic P.toReal (κ_nat : ℝ)
  have hP_bdd : BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x}) :=
    hbdd.mono (Set.image_mono fun _ hx ↦ hx.1)
  have hP_feas_of_U : ∀ x ∈ P.toReal.upperSet, P.toReal.IsFeasible x := fun x hx ↦
    (exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hx (hAttain x hx)).1
  have hC_to_U : ∀ z, C.IsFeasible z → U.IsFeasible z ∧ U.objective z = C.objective z := by
    intro z hzf
    obtain ⟨hxU, hyBar⟩ := epsilonCoupledOptimistic_isFeasible_iff.mp hzf
    have hUf : U.IsFeasible z :=
      (epsilonUncoupledOptimistic_isFeasible_and_objective P.toReal (κ_nat : ℝ) z).1.mpr
        ⟨mem_epsilonCoupledOptimistic_upperSet_iff.mpr ⟨hxU, hyBar.1⟩, ⟨_, hyBar⟩⟩
    rw [(epsilonUncoupledOptimistic_isFeasible_and_objective P.toReal (κ_nat : ℝ) z).2 hUf,
      epsilonCoupledOptimistic_objective_of_isFeasible hzf,
      dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hyBar, sub_self, mul_zero, add_zero]
    exact ⟨hUf, rfl⟩
  have hP_to_U : ∀ x' : ι_x → ℝ, P.toReal.IsFeasible x' →
      ∃ z', U.IsFeasible z' ∧ U.objective z' = P.toReal.objective x' := by
    intro x' hx'f
    obtain ⟨_, y', _, hz'C, hz'obj⟩ :=
      exists_opt_wo_cc_to_epsilonCoupledOptimistic_feasible_of_attains hx'f.1 (hAttain x' hx'f.1)
    exact ⟨_, (hC_to_U _ hz'C).1, (hC_to_U _ hz'C).2.trans hz'obj⟩
  have hU_lb : ∀ z, U.IsFeasible z →
      P.toReal.optValue ≤ U.objective z ∧ (¬ C.IsFeasible z →
        P.toReal.optValue < U.objective z) := by
    intro z hUf
    obtain ⟨hzU, _⟩ :=
      (epsilonUncoupledOptimistic_isFeasible_and_objective P.toReal (κ_nat : ℝ) z).1.mp hUf
    obtain ⟨hxU, hyBar⟩ := mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU
    let x := fun i ↦ z (.inl i); let yBar := fun j ↦ z (.inr j)
    have hsum : Sum.elim x yBar = z := by ext (i | j) <;> rfl
    have hslack := objective_add_slack_le_epsilonUncoupled P hxU hyBar (hAttain x hxU)
    rw [hsum] at hslack
    obtain ⟨y_opt, hy_opt, _⟩ := hAttain x hxU
    have hε0 : 0 ≤ P.toReal.f ⬝ᵥ yBar -
        lowerOptVal P.toReal.f P.toReal.C P.toReal.D P.toReal.b x := by
      have := hy_opt.2 yBar hyBar; linarith [dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hy_opt]
    have hP_le : P.toReal.optValue ≤ P.toReal.objective x :=
      csInf_le hP_bdd ⟨x, hP_feas_of_U x hxU, rfl⟩
    refine ⟨by linarith, fun hnot ↦ ?_⟩
    have hyBar_not : yBar ∉ P.toReal.lowerArgmin x :=
      fun hmem ↦ hnot (epsilonCoupledOptimistic_isFeasible_iff.mpr ⟨hxU, hmem⟩)
    have hε_pos : 0 < P.toReal.f ⬝ᵥ yBar -
        lowerOptVal P.toReal.f P.toReal.C P.toReal.D P.toReal.b x := by
      refine lt_of_le_of_ne hε0 (Ne.symm fun h0 ↦ hyBar_not ?_)
      rw [UncoupledOptimisticBilevel.lowerArgmin_def,
        mem_lowerArgmin_iff_le_lowerOptVal ⟨y_opt, hy_opt⟩]
      exact ⟨hyBar, by linarith⟩
    linarith
  have hne' := hne
  obtain ⟨x₀, hx₀U⟩ := hne'
  have hx₀f := hP_feas_of_U x₀ hx₀U
  obtain ⟨z₀, hz₀U, _⟩ := hP_to_U x₀ hx₀f
  obtain ⟨hL5E, hL5⟩ := epsilonCoupledOptimistic_optValue_of_attains hAttain
  have hP_val_eq_C : P.toReal.optValue = C.optValue := hL5 hne hbdd
  have h_eq_globalOptima : C.globalOptima = U.globalOptima := by
    ext z
    simp only [CoupledOptimisticBilevel.mem_globalOptima_iff,
      CoupledOptimisticBilevel.isGloballyOptimal_iff,
      UncoupledOptimisticBilevel.mem_globalOptima_iff,
      UncoupledOptimisticBilevel.isGloballyOptimal_iff]
    refine ⟨fun ⟨hzC, hzC_min⟩ ↦ ?_, fun ⟨hzU, hzU_min⟩ ↦ ?_⟩
    · refine ⟨(hC_to_U z hzC).1, fun z' hz'U ↦ ?_⟩
      rw [(hC_to_U z hzC).2, C.objective_eq_optValue_of_isGloballyOptimal ⟨hzC, hzC_min⟩,
        ← hP_val_eq_C]
      exact (hU_lb z' hz'U).1
    · have hzC : C.IsFeasible z := by
        by_contra hnot
        have hgt := (hU_lb z hzU).2 hnot
        have hle_P : U.objective z ≤ P.toReal.optValue := by
          refine le_csInf ⟨P.toReal.objective x₀, x₀, hx₀f, rfl⟩ ?_
          rintro _ ⟨x', hx'f, rfl⟩
          obtain ⟨z', hz'U, hz'obj⟩ := hP_to_U x' hx'f
          exact hz'obj ▸ hzU_min z' hz'U
        linarith
      refine ⟨hzC, fun z' hz'C ↦ ?_⟩
      rw [← (hC_to_U z hzC).2, ← (hC_to_U z' hz'C).2]
      exact hzU_min z' (hC_to_U z' hz'C).1
  have h_eq_optValue : C.optValue = U.optValue := by
    rw [← hP_val_eq_C, P.toReal.optValue_def, U.optValue_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨U.objective z₀, z₀, hz₀U, rfl⟩ ?_
      rintro _ ⟨z', hz'U, rfl⟩; exact (hU_lb z' hz'U).1
    · have hUbdd : BddBelow (U.objective '' {z | U.IsFeasible z}) :=
        ⟨P.toReal.optValue, fun _ ⟨z', hz'U, h⟩ ↦ h ▸ (hU_lb z' hz'U).1⟩
      refine le_csInf ⟨P.toReal.objective x₀, x₀, hx₀f, rfl⟩ ?_
      rintro _ ⟨x', hx'f, rfl⟩
      obtain ⟨z', hz'U, hz'obj⟩ := hP_to_U x' hx'f
      exact hz'obj ▸ csInf_le hUbdd ⟨z', hz'U, rfl⟩
  have h_eq_optValueEReal : C.optValueEReal = U.optValueEReal := by
    rw [← hL5E]
    obtain ⟨M, hM⟩ := hP_bdd
    have hne_top : P.toReal.optValueEReal ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨x₀, hx₀f, rfl⟩)
    have hne_bot : P.toReal.optValueEReal ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M)
      (le_sInf fun _ ⟨x'', hx'', h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hM ⟨x'', hx'', rfl⟩)))
    have her_eq := (EReal.coe_toReal hne_top hne_bot).symm
    have her_le : P.toReal.optValueEReal ≤ (P.toReal.optValue : EReal) := by
      rw [her_eq, EReal.coe_le_coe_iff, P.toReal.optValue_def]
      exact le_csInf ⟨P.toReal.objective x₀, x₀, hx₀f, rfl⟩ fun _ ⟨x'', hx'', h⟩ ↦
        h ▸ EReal.coe_le_coe_iff.mp (her_eq ▸ sInf_le ⟨x'', hx'', rfl⟩)
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨z', hz'U, rfl⟩
      exact her_le.trans (EReal.coe_le_coe_iff.mpr (hU_lb z' hz'U).1)
    · refine le_sInf ?_
      rintro _ ⟨x', hx'f, rfl⟩
      obtain ⟨z', hz'U, hz'obj⟩ := hP_to_U x' hx'f
      change U.optValueEReal ≤ ((P.toReal.objective x' : ℝ) : EReal)
      rw [← hz'obj]; exact sInf_le ⟨z', hz'U, rfl⟩
  refine ⟨(κ_nat : ℚ), hκ_pos, kappaEpsNat_ratEntryBitSize_le P, ?_, ?_, ?_⟩
  · simpa [epsilonCoupledOptimistic_toReal, epsilonUncoupledOptimistic_toReal, C, U] using
      h_eq_globalOptima
  · simpa [epsilonCoupledOptimistic_toReal, epsilonUncoupledOptimistic_toReal, C, U] using
      h_eq_optValue
  · simpa [epsilonCoupledOptimistic_toReal, epsilonUncoupledOptimistic_toReal, C, U] using
      h_eq_optValueEReal

/-- For a rational `UncoupledOptimisticBilevel` problem `P` satisfying standing assumptions
(i)–(iii), there exists a positive parameter `κ : ℚ` with
`ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4` such that `(epsilonCoupledOptimistic P).toReal` and
`(epsilonUncoupledOptimistic P κ).toReal` have identical global optima and optimal values. -/
theorem exists_poly_penalty_epsilonCoupledOptimistic_eq {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) :
    ∃ κ : ℚ, 0 < κ ∧
      ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4 ∧
      (epsilonCoupledOptimistic P).toReal.globalOptima =
        (epsilonUncoupledOptimistic P κ).toReal.globalOptima ∧
      (epsilonCoupledOptimistic P).toReal.optValue =
        (epsilonUncoupledOptimistic P κ).toReal.optValue ∧
      (epsilonCoupledOptimistic P).toReal.optValueEReal =
        (epsilonUncoupledOptimistic P κ).toReal.optValueEReal :=
  exists_poly_penalty_epsilonCoupledOptimistic_eq_of_attains P
    (attains_of_lowerFeasible_nonempty_isCompact hP.1) hP.upperSet_nonempty hP.bddBelow_objective

end EpsilonUncoupledOpt

/-! ### 4. Uncoupled pessimistic problem (14), Proposition 3.7, and Theorem 3.8 -/

section EpsilonUncoupledPess

/-- Uncoupled pessimistic counterpart of `epsilonUncoupledOptimistic P κ` with the exact same
problem data. -/
def epsilonUncoupledPessimistic {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    UncoupledPessimisticBilevel (ι_x ⊕ ι_y) (ι_y ⊕ Unit) (μ_u ⊕ μ_l)
      (((μ_l ⊕ Unit) ⊕ Unit) ⊕ Unit) R where
  G := (epsilonUncoupledOptimistic P κ).G
  g := (epsilonUncoupledOptimistic P κ).g
  c := (epsilonUncoupledOptimistic P κ).c
  d := (epsilonUncoupledOptimistic P κ).d
  f := (epsilonUncoupledOptimistic P κ).f
  C := (epsilonUncoupledOptimistic P κ).C
  D := (epsilonUncoupledOptimistic P κ).D
  b := (epsilonUncoupledOptimistic P κ).b

lemma epsilonUncoupledPessimistic_def {ι_x ι_y μ_u μ_l R : Type*} [Ring R]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (κ : R) :
    epsilonUncoupledPessimistic P κ =
      { G := (epsilonUncoupledOptimistic P κ).G
        g := (epsilonUncoupledOptimistic P κ).g
        c := (epsilonUncoupledOptimistic P κ).c
        d := (epsilonUncoupledOptimistic P κ).d
        f := (epsilonUncoupledOptimistic P κ).f
        C := (epsilonUncoupledOptimistic P κ).C
        D := (epsilonUncoupledOptimistic P κ).D
        b := (epsilonUncoupledOptimistic P κ).b } := rfl

/-- Casting `epsilonUncoupledPessimistic P κ` from `ℚ` to `ℝ` commutes with `toReal`. -/
@[simp] theorem epsilonUncoupledPessimistic_toReal {ι_x ι_y μ_u μ_l : Type*}
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) (κ : ℚ) :
    (epsilonUncoupledPessimistic P κ).toReal = epsilonUncoupledPessimistic P.toReal (κ : ℝ) := by
  have h := epsilonUncoupledOptimistic_toReal P κ
  ext r w
  · exact congrFun (congrFun (congrArg UncoupledOptimisticBilevel.G h) r) w
  · exact congrFun (congrArg UncoupledOptimisticBilevel.g h) r
  · exact congrFun (congrArg UncoupledOptimisticBilevel.c h) r
  · exact congrFun (congrArg UncoupledOptimisticBilevel.d h) r
  · exact congrFun (congrArg UncoupledOptimisticBilevel.f h) r
  · exact congrFun (congrFun (congrArg UncoupledOptimisticBilevel.C h) r) w
  · exact congrFun (congrFun (congrArg UncoupledOptimisticBilevel.D h) r) w
  · exact congrFun (congrArg UncoupledOptimisticBilevel.b h) r

/-- Polynomial bit-encoding size bound for `epsilonUncoupledPessimistic P κ`. -/
theorem epsilonUncoupledPessimistic_bitSize_le {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) (κ : ℚ) :
    (epsilonUncoupledPessimistic P κ).bitSize ≤
      28 * P.bitSize ^ 2 + ratEntryBitSize κ + 37 := by
  have hbitC := epsilonCoupledOptimistic_bitSize_le P
  have hd_opt : ratVecBitSize (epsilonUncoupledOptimistic P κ).d =
      3 * Fintype.card ι_y + ratEntryBitSize κ := by
    simp [ratVecBitSize_def, Fintype.sum_sum_type, ratEntryBitSize_zero_ep]; ring
  have hd_coupl : ratVecBitSize (epsilonCoupledOptimistic P).d = 3 * Fintype.card ι_y + 3 := by
    simp [ratVecBitSize_def, ratEntryBitSize_zero_ep]; ring
  have hA : ratMatBitSize (epsilonCoupledOptimistic P).A =
      3 * Fintype.card ι_x + 3 * Fintype.card ι_y := by
    simp [ratMatBitSize_def, ratEntryBitSize_zero_ep]; ring
  have hB : ratMatBitSize (epsilonCoupledOptimistic P).B = 3 * Fintype.card ι_y + 3 := by
    simp [ratMatBitSize_def, epsilonCoupledOptimistic_def, Fintype.sum_sum_type,
      ratEntryBitSize_zero_ep, ratEntryBitSize_neg_one_ep]; ring
  have ha : ratVecBitSize (epsilonCoupledOptimistic P).a = 3 := by
    simp [ratVecBitSize_def, ratEntryBitSize_zero_ep]
  rw [(epsilonUncoupledPessimistic P κ).bitSize_def]
  rw [(epsilonCoupledOptimistic P).bitSize_def, hd_coupl, hA, hB, ha] at hbitC
  simp only [epsilonUncoupledPessimistic_def, hd_opt, epsilonUncoupledOptimistic_G,
    epsilonUncoupledOptimistic_g, epsilonUncoupledOptimistic_c, epsilonUncoupledOptimistic_f,
    epsilonUncoupledOptimistic_C, epsilonUncoupledOptimistic_D, epsilonUncoupledOptimistic_b,
    Fintype.card_unique] at hbitC ⊢
  omega

/-- For any `κ : ℝ`, the optimistic bilevel problem `epsilonUncoupledOptimistic P κ` and its
pessimistic counterpart `epsilonUncoupledPessimistic P κ` have the same feasible set, the same
objective value at every feasible point, and the same global optima and optimal values. -/
theorem epsilonUncoupledOptimistic_eq_epsilonUncoupledPessimistic
    {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (κ : ℝ) :
    (∀ z, (epsilonUncoupledOptimistic P κ).IsFeasible z ↔
      (epsilonUncoupledPessimistic P κ).IsFeasible z) ∧
    (∀ z, (epsilonUncoupledOptimistic P κ).IsFeasible z →
      (epsilonUncoupledOptimistic P κ).objective z =
        (epsilonUncoupledPessimistic P κ).objective z) ∧
    (epsilonUncoupledOptimistic P κ).globalOptima =
      (epsilonUncoupledPessimistic P κ).globalOptima ∧
    (epsilonUncoupledOptimistic P κ).optValue =
      (epsilonUncoupledPessimistic P κ).optValue ∧
    (epsilonUncoupledOptimistic P κ).optValueEReal =
      (epsilonUncoupledPessimistic P κ).optValueEReal := by
  have hconst (z : ι_x ⊕ ι_y → ℝ) (hzU : z ∈ (epsilonCoupledOptimistic P).upperSet)
      {w : ι_y ⊕ Unit → ℝ} (hw : w ∈ (epsilonUncoupledOptimistic P κ).lowerArgmin z) :
      (epsilonUncoupledPessimistic P κ).d ⬝ᵥ w =
        κ * (P.f ⬝ᵥ (fun j ↦ z (.inr j)) -
          lowerOptVal P.f P.C P.D P.b (fun i ↦ z (.inl i))) :=
    epsilonUncoupledOptimistic_d_dot_eq P κ
      (mem_epsilonCoupledOptimistic_upperSet_iff.mp hzU).2 hw
  have hfeas_iff (z : ι_x ⊕ ι_y → ℝ) :
      (epsilonUncoupledOptimistic P κ).IsFeasible z ↔
        (epsilonUncoupledPessimistic P κ).IsFeasible z := by
    rw [(epsilonUncoupledOptimistic P κ).isFeasible_iff,
      (epsilonUncoupledPessimistic P κ).isFeasible_iff,
      (epsilonUncoupledPessimistic P κ).mem_effectiveUpperSet_iff]
    refine ⟨fun ⟨hzU, ⟨w₀, hw₀⟩, _⟩ ↦ ⟨⟨hzU, ⟨w₀, hw₀⟩⟩,
        ⟨(epsilonUncoupledPessimistic P κ).d ⬝ᵥ w₀, Set.forall_mem_image.mpr
          fun w hw ↦ ((hconst z hzU hw).trans (hconst z hzU hw₀).symm).le⟩⟩,
      fun ⟨⟨hzU, ⟨w₀, hw₀⟩⟩, _⟩ ↦ ⟨hzU, ⟨w₀, hw₀⟩,
        ⟨(epsilonUncoupledOptimistic P κ).d ⬝ᵥ w₀, Set.forall_mem_image.mpr
          fun w hw ↦ ((hconst z hzU hw₀).trans (hconst z hzU hw).symm).le⟩⟩⟩
  have hobj_eq (z : ι_x ⊕ ι_y → ℝ) (hzf : (epsilonUncoupledOptimistic P κ).IsFeasible z) :
      (epsilonUncoupledOptimistic P κ).objective z =
        (epsilonUncoupledPessimistic P κ).objective z := by
    obtain ⟨w₀, hw₀⟩ := hzf.2.1; have hzU := hzf.1
    rw [(epsilonUncoupledOptimistic P κ).objective_eq_of_isMin hw₀ (fun w' hw' ↦ by
          change (epsilonUncoupledPessimistic P κ).d ⬝ᵥ w₀ ≤
            (epsilonUncoupledPessimistic P κ).d ⬝ᵥ w'
          rw [hconst z hzU hw₀, hconst z hzU hw']),
      (epsilonUncoupledPessimistic P κ).objective_eq_of_isMax hw₀
        (fun w' hw' ↦ by rw [hconst z hzU hw₀, hconst z hzU hw'])]
    rfl
  have hset : {z | (epsilonUncoupledOptimistic P κ).IsFeasible z} =
      {z | (epsilonUncoupledPessimistic P κ).IsFeasible z} := Set.ext hfeas_iff
  refine ⟨hfeas_iff, hobj_eq, ?_, ?_, ?_⟩
  · ext z
    simp only [UncoupledOptimisticBilevel.mem_globalOptima_iff,
      UncoupledOptimisticBilevel.isGloballyOptimal_iff,
      UncoupledPessimisticBilevel.mem_globalOptima_iff,
      UncoupledPessimisticBilevel.isGloballyOptimal_iff]
    refine ⟨fun ⟨hzf, hmin⟩ ↦ ⟨(hfeas_iff z).mp hzf, fun z' hz'f ↦ ?_⟩,
      fun ⟨hzf, hmin⟩ ↦ ⟨(hfeas_iff z).mpr hzf, fun z' hz'f ↦ ?_⟩⟩
    · rw [← hobj_eq z hzf, ← hobj_eq z' ((hfeas_iff z').mpr hz'f)]
      exact hmin z' ((hfeas_iff z').mpr hz'f)
    · rw [hobj_eq z ((hfeas_iff z).mpr hzf), hobj_eq z' hz'f]
      exact hmin z' ((hfeas_iff z').mp hz'f)
  · rw [(epsilonUncoupledOptimistic P κ).optValue_def,
      (epsilonUncoupledPessimistic P κ).optValue_def, hset]
    exact congrArg sInf (Set.image_congr fun z hzf ↦ hobj_eq z ((hfeas_iff z).mpr hzf))
  · rw [(epsilonUncoupledOptimistic P κ).optValueEReal_def,
      (epsilonUncoupledPessimistic P κ).optValueEReal_def, hset]
    exact congrArg sInf
      (Set.image_congr fun z hzf ↦ congrArg Real.toEReal (hobj_eq z ((hfeas_iff z).mpr hzf)))

/-- For any rational `UncoupledOptimisticBilevel` problem `P` such that `P.toReal.upperSet` is
nonempty, `P.toReal.objective` is bounded below on `P.toReal.upperSet`, and `P.toReal.d ⬝ᵥ ·`
attains its minimum over `P.toReal.lowerArgmin x` for every `x ∈ P.toReal.upperSet`, there exists
a positive parameter `κ : ℚ` with `ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4` such that
`epsilonUncoupledPessimistic P κ` has polynomial bit-encoding size
`≤ 31 * P.bitSize ^ 2 + 41`, `P.toReal` and `(epsilonUncoupledPessimistic P κ).toReal` share
optimal values, and `P.toReal.globalOptima` is the `x`-projection of
`(epsilonUncoupledPessimistic P κ).toReal.globalOptima`. -/
theorem exists_poly_penalty_uncoupledOptimistic_to_pessimistic_of_attains
    {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ)
    (hAttain : ∀ x ∈ P.toReal.upperSet,
      ∃ y ∈ P.toReal.lowerArgmin x, ∀ y' ∈ P.toReal.lowerArgmin x,
        P.toReal.d ⬝ᵥ y ≤ P.toReal.d ⬝ᵥ y')
    (hne : P.toReal.upperSet.Nonempty)
    (hbdd : BddBelow (P.toReal.objective '' P.toReal.upperSet)) :
    ∃ κ : ℚ, 0 < κ ∧
      ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4 ∧
      (epsilonUncoupledPessimistic P κ).bitSize ≤ 31 * P.bitSize ^ 2 + 41 ∧
      P.toReal.globalOptima =
        (fun z i ↦ z (.inl i)) '' (epsilonUncoupledPessimistic P κ).toReal.globalOptima ∧
      P.toReal.optValue = (epsilonUncoupledPessimistic P κ).toReal.optValue ∧
      P.toReal.optValueEReal = (epsilonUncoupledPessimistic P κ).toReal.optValueEReal := by
  obtain ⟨κ, hκ_pos, hbit_κ, hopt_L6, hval_L6, hvalE_L6⟩ :=
    exists_poly_penalty_epsilonCoupledOptimistic_eq_of_attains P hAttain hne hbdd
  obtain ⟨_, _, hopt_P7, hval_P7, hvalE_P7⟩ :=
    epsilonUncoupledOptimistic_eq_epsilonUncoupledPessimistic P.toReal (κ : ℝ)
  rw [← epsilonUncoupledOptimistic_toReal, ← epsilonUncoupledPessimistic_toReal]
    at hopt_P7 hval_P7 hvalE_P7
  obtain ⟨hvalE_L5, hval_L5⟩ := epsilonCoupledOptimistic_optValue_of_attains hAttain
  rw [← epsilonCoupledOptimistic_toReal] at hvalE_L5 hval_L5
  have hbit_P2 : (epsilonUncoupledPessimistic P κ).bitSize ≤ 31 * P.bitSize ^ 2 + 41 :=
    (epsilonUncoupledPessimistic_bitSize_le P κ).trans (by omega)
  refine ⟨κ, hκ_pos, hbit_κ, hbit_P2, ?_, ?_, ?_⟩
  · rw [epsilonCoupledOptimistic_globalOptima_proj_of_attains hAttain,
      ← epsilonCoupledOptimistic_toReal, hopt_L6, hopt_P7]
  · exact (hval_L5 hne hbdd).trans (hval_L6.trans hval_P7)
  · exact hvalE_L5.trans (hvalE_L6.trans hvalE_P7)

/-- For any rational `UncoupledOptimisticBilevel` problem `P` satisfying standing assumptions
(i)–(iii), there exists a positive parameter `κ : ℚ` with
`ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4` such that `epsilonUncoupledPessimistic P κ` has
bit-encoding size `≤ 31 * P.bitSize ^ 2 + 41`, `P.toReal` and
`(epsilonUncoupledPessimistic P κ).toReal` share optimal values, and `P.toReal.globalOptima` is the
`x`-projection of `(epsilonUncoupledPessimistic P κ).toReal.globalOptima`. -/
theorem exists_poly_penalty_uncoupledOptimistic_to_pessimistic {ι_x ι_y μ_u μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) :
    ∃ κ : ℚ, 0 < κ ∧
      ratEntryBitSize κ ≤ 3 * P.bitSize ^ 2 + 4 ∧
      (epsilonUncoupledPessimistic P κ).bitSize ≤ 31 * P.bitSize ^ 2 + 41 ∧
      P.toReal.globalOptima =
        (fun z i ↦ z (.inl i)) '' (epsilonUncoupledPessimistic P κ).toReal.globalOptima ∧
      P.toReal.optValue = (epsilonUncoupledPessimistic P κ).toReal.optValue ∧
      P.toReal.optValueEReal = (epsilonUncoupledPessimistic P κ).toReal.optValueEReal :=
  exists_poly_penalty_uncoupledOptimistic_to_pessimistic_of_attains P
    (attains_of_lowerFeasible_nonempty_isCompact hP.1) hP.upperSet_nonempty hP.bddBelow_objective

end EpsilonUncoupledPess

end Papers.arxiv_2503_01563

end
