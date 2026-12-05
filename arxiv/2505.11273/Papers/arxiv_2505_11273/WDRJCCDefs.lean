module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Xia, Yihong Zhou, Iacopo Savelli,
   Thomas Morstyn, "Bilevel Transmission Expansion Planning with Joint Chance-Constrained
   Dispatch", arXiv:2505.11273, https://arxiv.org/abs/2505.11273. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.ChanceConstrained.WassersteinWorstCase
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# RHS-WDRJCC and Strengthened Linear Approximation Definitions

Core definitions for the right-hand-side Wasserstein distributionally robust joint chance
constraint (RHS-WDRJCC) framework and its exact and convex inner-approximation formulations
in Xia, Zhou, Savelli, and Morstyn (`arXiv:2505.11273`, Section 3 and Appendices B–E).

The uncertainty space is an arbitrary real normed space `E` (covering `ℝ^K` with any norm `‖·‖`),
so each uncertainty coefficient vector `b p : StrongDual ℝ E` carries its exact dual norm
`‖b p‖ = ‖b_p‖_*`. Decisions live in `EuclideanSpace ℝ (Fin L)` with inner product
`inner ℝ (a p) x = a_pᵀ x`.

## Main declarations

* `Papers.arxiv_2505_11273.safetySet`: Polyhedral safety set `S(x)` (eq. `eq:def:safety_set`).
* `Papers.arxiv_2505_11273.unsafeDist`: Distance from a sample to the unsafe set
  `dist(ξ_i, S(x))` (eq. `eq:dist:original`).
* `Papers.arxiv_2505_11273.margin`: Normalized constraint margin `f_{i,p}(x)` (Appendix D).
* `Papers.arxiv_2505_11273.rankIdx`: 0-indexed order-statistic rank `k = ⌊ε N⌋₊` in `Fin N`.
* `Papers.arxiv_2505_11273.quantile`: `(k + 1)`-th smallest value `q_p` of `{b_p(ξ_i)}`
  (eq. `eq:def:qp`).
* `Papers.arxiv_2505_11273.quantileMargin`: Quantile margin `f_p^*(x)` (Appendix D).
* `Papers.arxiv_2505_11273.approxDist`: Inner-approximated distance `dist_hat(ξ_i, S(x))`
  (eq. `eq:dist_approx`).
* `Papers.arxiv_2505_11273.reducedIndexSet`: Reduced sample index set `[N]_p`
  (eq. `eq:def:npset`).
* `Papers.arxiv_2505_11273.wdrjccFeasibleSet`: Feasible set of the 1-Wasserstein DRJCC
  (eq. `constr:wdrjcc`).
* `Papers.arxiv_2505_11273.exactFeasibleSet`, `exactStrenFeasibleSet`, `exactMilpFeasibleSet`:
  Exact, strengthened exact, and Big-M MILP feasible sets (eqs. `eq:exact1`, `eq:exact_stren`,
  `eq:exact_MILP`).
* `Papers.arxiv_2505_11273.slaFeasibleSet`, `laFeasibleSet`, `sflaFeasibleSet`,
  `wcvarFeasibleSet`: SLA, LA, SFLA, and W-CVaR feasible sets (eqs. `eq:SLA`, `eq:LA`, `eq:SFLA`,
  `eq:CVaR`).
* `Papers.arxiv_2505_11273.optimalWcvarWeight`: Optimal W-CVaR weight vector `w^*`
  (Corollary `cor:wcvar`).
-/

public section

namespace Papers.arxiv_2505_11273

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

/-- The RHS polyhedral safety set
`S(x) = {ξ ∈ E | ∀ p, b_p(ξ) + d_p - ⟨a_p, x⟩ ≥ 0}` (`manuscript.tex`, eq. `eq:def:safety_set`). -/
def safetySet (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) : Set E :=
  {ζ : E | ∀ p : Fin P, 0 ≤ b p ζ + d p - inner ℝ (a p) x}

theorem safetySet_def (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    safetySet a b d x = {ζ : E | ∀ p : Fin P, 0 ≤ b p ζ + d p - inner ℝ (a p) x} := by
  rfl

@[simp]
theorem mem_safetySet_iff {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E}
    {d : Fin P → ℝ} {x : EuclideanSpace ℝ (Fin L)} {ζ : E} :
    ζ ∈ safetySet a b d x ↔ ∀ p : Fin P, 0 ≤ b p ζ + d p - inner ℝ (a p) x := by
  rfl

/-- The open interior of the RHS safety set, obtained by replacing `≥ 0` with `> 0`. -/
def openSafetySet (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) : Set E :=
  {ζ : E | ∀ p : Fin P, 0 < b p ζ + d p - inner ℝ (a p) x}

theorem openSafetySet_def (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    openSafetySet a b d x = {ζ : E | ∀ p : Fin P, 0 < b p ζ + d p - inner ℝ (a p) x} := by
  rfl

@[simp]
theorem mem_openSafetySet_iff {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E}
    {d : Fin P → ℝ} {x : EuclideanSpace ℝ (Fin L)} {ζ : E} :
    ζ ∈ openSafetySet a b d x ↔ ∀ p : Fin P, 0 < b p ζ + d p - inner ℝ (a p) x := by
  rfl

theorem openSafetySet_subset_safetySet (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    openSafetySet a b d x ⊆ safetySet a b d x :=
  fun _ hζ p ↦ (hζ p).le

/-- Distance from a point `ζ ∈ E` to the unsafe set `S(x)ᶜ`:
`dist(ζ, S(x)) = inf {‖ζ - ζ'‖ | ζ' ∉ S(x)}` (`manuscript.tex`, eq. `eq:dist:original`). -/
noncomputable def unsafeDist (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) (ζ : E) : ℝ :=
  Metric.infDist ζ (safetySet a b d x)ᶜ

theorem unsafeDist_def (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) (ζ : E) :
    unsafeDist a b d x ζ = Metric.infDist ζ (safetySet a b d x)ᶜ := by
  rfl

/-- Normalized constraint margin `f_{i,p}(x) = (b_p(ξ_i) + d_p - ⟨a_p, x⟩) / ‖b_p‖`
(`manuscript.tex`, Appendix D, line 928). -/
noncomputable def margin (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) (p : Fin P) : ℝ :=
  (b p (ξ i) + d p - inner ℝ (a p) x) / ‖b p‖

theorem margin_def (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) (p : Fin P) :
    margin a b d ξ x i p = (b p (ξ i) + d p - inner ℝ (a p) x) / ‖b p‖ := by
  rfl

@[simp]
theorem margin_apply (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) (p : Fin P) :
    margin a b d ξ x i p = (b p (ξ i) + d p - inner ℝ (a p) x) / ‖b p‖ := by
  rfl

/-- 0-indexed rank `k = ⌊ε * N⌋₊` in `Fin N`, representing the `(k + 1)`-th smallest element in
1-indexed notation (`manuscript.tex`, Section 3.3). -/
noncomputable def rankIdx {N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : Fin N :=
  ⟨⌊ε * (N : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg hε.1.le (Nat.cast_nonneg N))).mpr (by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    nlinarith [hε.2])⟩

@[simp]
theorem rankIdx_val {N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (rankIdx hN hε : ℕ) = ⌊ε * (N : ℝ)⌋₊ := by
  rfl

/-- The `(k + 1)`-th smallest value `q_p = b_p(ξ_{σ(k+1)})` among `{b_p(ξ_i)}_{i ∈ [N]}`
(`manuscript.tex`, eq. `eq:def:qp`). -/
noncomputable def quantile {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E) (p : Fin P) : ℝ :=
  TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ b p (ξ i))

theorem quantile_def {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E) (p : Fin P) :
    quantile hN hε b ξ p = TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ b p (ξ i)) := by
  rfl

/-- Quantile margin `f_p^*(x) = (q_p + d_p - ⟨a_p, x⟩) / ‖b_p‖`
(`manuscript.tex`, Appendix D, line 928). -/
noncomputable def quantileMargin {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (x : EuclideanSpace ℝ (Fin L)) (p : Fin P) : ℝ :=
  (quantile hN hε b ξ p + d p - inner ℝ (a p) x) / ‖b p‖

theorem quantileMargin_def {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (x : EuclideanSpace ℝ (Fin L)) (p : Fin P) :
    quantileMargin hN hε a b d ξ x p =
      (quantile hN hε b ξ p + d p - inner ℝ (a p) x) / ‖b p‖ := by
  rfl

/-- Inner-approximated distance `dist_hat(ξ_i, S(x)) = κ_i * min_{p ∈ [P]} f_{i,p}(x)`
(`manuscript.tex`, eq. `eq:dist_approx`). -/
noncomputable def approxDist [NeZero P] (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (κ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) : ℝ :=
  κ i * Finset.univ.inf' Finset.univ_nonempty (fun p : Fin P ↦ margin a b d ξ x i p)

theorem approxDist_def [NeZero P] (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (κ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) :
    approxDist a b d ξ κ x i =
      κ i * Finset.univ.inf' Finset.univ_nonempty (fun p : Fin P ↦ margin a b d ξ x i p) := by
  rfl

/-- Reduced index set `[N]_p = {i ∈ [N] | b_p(ξ_i) < q_p}` used in SFLA
(`manuscript.tex`, eq. `eq:def:npset`). -/
noncomputable def reducedIndexSet {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E) (p : Fin P) : Finset (Fin N) :=
  by classical exact Finset.univ.filter fun i : Fin N ↦ b p (ξ i) < quantile hN hε b ξ p

@[simp]
theorem mem_reducedIndexSet_iff {ε : ℝ} {hN : 0 < N} {hε : ε ∈ Set.Ioo (0 : ℝ) 1}
    {b : Fin P → StrongDual ℝ E} {ξ : Fin N → E} {p : Fin P} {i : Fin N} :
    i ∈ reducedIndexSet hN hε b ξ p ↔ b p (ξ i) < quantile hN hε b ξ p := by
  classical
  simp [reducedIndexSet]

/-- Feasible set of the 1-Wasserstein distributionally robust joint chance constraint
`sup_{P ∈ F_N(θ)} P(ξ ∉ S(x)) ≤ ε` (`manuscript.tex`, eq. `constr:wdrjcc`). -/
def wdrjccFeasibleSet [MeasurableSpace E] (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∀ P_meas ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ,
    P_meas.real (safetySet a b d x)ᶜ ≤ ε}

theorem wdrjccFeasibleSet_def [MeasurableSpace E] (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) :
    wdrjccFeasibleSet X a b d ξ ε θ =
      {x ∈ X | ∀ P_meas ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ,
        P_meas.real (safetySet a b d x)ᶜ ≤ ε} := by
  rfl

@[simp]
theorem mem_wdrjccFeasibleSet_iff [MeasurableSpace E] {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {ε θ : ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ wdrjccFeasibleSet X a b d ξ ε θ ↔
      x ∈ X ∧ ∀ P_meas ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ,
        P_meas.real (safetySet a b d x)ᶜ ≤ ε := by
  rfl

/-- Exact feasible set `X_Exact` (`manuscript.tex`, eqs. `eq:exact1`, `eq:feasi_set_exact1`). -/
def exactFeasibleSet (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
    0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
    ∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p)}

theorem exactFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) :
    exactFeasibleSet X a b d ξ ε θ =
      {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        ∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p)} := by
  rfl

@[simp]
theorem mem_exactFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {ε θ : ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ exactFeasibleSet X a b d ξ ε θ ↔
      x ∈ X ∧ ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        ∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p) := by
  rfl

/-- Strengthened exact feasible set adding valid quantile inequalities `s ≤ f_p^*(x)`
(`manuscript.tex`, Theorem `prop:1`, eqs. `eq:exact_stren`, `eq:feasible:exact_stren`). -/
def exactStrenFeasibleSet {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L))) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
    0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
    (∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p)) ∧
    ∀ p, s ≤ quantileMargin hN hε a b d ξ x p}

theorem exactStrenFeasibleSet_def {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L))) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (θ : ℝ) :
    exactStrenFeasibleSet hN hε X a b d ξ θ =
      {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p)) ∧
        ∀ p, s ≤ quantileMargin hN hε a b d ξ x p} := by
  rfl

@[simp]
theorem mem_exactStrenFeasibleSet_iff {ε : ℝ} {hN : 0 < N} {hε : ε ∈ Set.Ioo (0 : ℝ) 1}
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ exactStrenFeasibleSet hN hε X a b d ξ θ ↔
      x ∈ X ∧ ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p)) ∧
        ∀ p, s ≤ quantileMargin hN hε a b d ξ x p := by
  rfl

/-- Exact Big-M mixed-integer conic feasible set (`manuscript.tex`, Appendix B,
eq. `eq:exact_MILP`). -/
def exactMilpFeasibleSet (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ M : ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (z : Fin N → ℝ) (s : ℝ) (r : Fin N → ℝ),
    (∀ i, Optimization.IsBinary (z i)) ∧ 0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧
    θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
    (∀ i p, s - r i ≤ margin a b d ξ x i p + M * z i) ∧
    ∀ i, s - r i ≤ M * (1 - z i)}

theorem exactMilpFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ M : ℝ) :
    exactMilpFeasibleSet X a b d ξ ε θ M =
      {x ∈ X | ∃ (z : Fin N → ℝ) (s : ℝ) (r : Fin N → ℝ),
        (∀ i, Optimization.IsBinary (z i)) ∧ 0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧
        θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ i p, s - r i ≤ margin a b d ξ x i p + M * z i) ∧
        ∀ i, s - r i ≤ M * (1 - z i)} := by
  rfl

@[simp]
theorem mem_exactMilpFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {ε θ M : ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ exactMilpFeasibleSet X a b d ξ ε θ M ↔
      x ∈ X ∧ ∃ (z : Fin N → ℝ) (s : ℝ) (r : Fin N → ℝ),
        (∀ i, Optimization.IsBinary (z i)) ∧ 0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧
        θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ i p, s - r i ≤ margin a b d ξ x i p + M * z i) ∧
        ∀ i, s - r i ≤ M * (1 - z i) := by
  rfl

/-- Strengthened Linear Approximation (SLA) feasible set `X_SLA(κ)`
(`manuscript.tex`, eqs. `eq:SLA`, `eq:feasi_set_SLA`). -/
def slaFeasibleSet {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L))) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (θ : ℝ)
    (κ : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
    0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
    (∀ i p, s - r i ≤ κ i * margin a b d ξ x i p) ∧
    ∀ p, s ≤ quantileMargin hN hε a b d ξ x p}

theorem slaFeasibleSet_def {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L))) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (θ : ℝ)
    (κ : Fin N → ℝ) :
    slaFeasibleSet hN hε X a b d ξ θ κ =
      {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ i p, s - r i ≤ κ i * margin a b d ξ x i p) ∧
        ∀ p, s ≤ quantileMargin hN hε a b d ξ x p} := by
  rfl

@[simp]
theorem mem_slaFeasibleSet_iff {ε : ℝ} {hN : 0 < N} {hε : ε ∈ Set.Ioo (0 : ℝ) 1}
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E} {θ : ℝ}
    {κ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ slaFeasibleSet hN hε X a b d ξ θ κ ↔
      x ∈ X ∧ ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ i p, s - r i ≤ κ i * margin a b d ξ x i p) ∧
        ∀ p, s ≤ quantileMargin hN hε a b d ξ x p := by
  rfl

/-- Linear Approximation (LA) feasible set `X_LA(κ)`
(`manuscript.tex`, Appendix C.2, eqs. `eq:LA`, `eq:feasi_set_LA`). -/
def laFeasibleSet (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) (κ : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
    0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
    ∀ i p, s - r i ≤ κ i * margin a b d ξ x i p}

theorem laFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) (κ : Fin N → ℝ) :
    laFeasibleSet X a b d ξ ε θ κ =
      {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        ∀ i p, s - r i ≤ κ i * margin a b d ξ x i p} := by
  rfl

@[simp]
theorem mem_laFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {ε θ : ℝ} {κ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ laFeasibleSet X a b d ξ ε θ κ ↔
      x ∈ X ∧ ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        ∀ i p, s - r i ≤ κ i * margin a b d ξ x i p := by
  rfl

/-- Strengthened and Faster Linear Approximation (SFLA) feasible set `X_SFLA(κ)`
(`manuscript.tex`, Appendix C.3, eqs. `eq:SFLA`, `eq:feasi_set_SFLA`). -/
def sflaFeasibleSet {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L))) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (θ : ℝ)
    (κ : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
    0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
    (∀ p, ∀ i ∈ reducedIndexSet hN hε b ξ p, s - r i ≤ κ i * margin a b d ξ x i p) ∧
    ∀ p, s ≤ quantileMargin hN hε a b d ξ x p}

theorem sflaFeasibleSet_def {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L))) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E) (θ : ℝ)
    (κ : Fin N → ℝ) :
    sflaFeasibleSet hN hε X a b d ξ θ κ =
      {x ∈ X | ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ p, ∀ i ∈ reducedIndexSet hN hε b ξ p, s - r i ≤ κ i * margin a b d ξ x i p) ∧
        ∀ p, s ≤ quantileMargin hN hε a b d ξ x p} := by
  rfl

@[simp]
theorem mem_sflaFeasibleSet_iff {ε : ℝ} {hN : 0 < N} {hε : ε ∈ Set.Ioo (0 : ℝ) 1}
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E} {θ : ℝ}
    {κ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ sflaFeasibleSet hN hε X a b d ξ θ κ ↔
      x ∈ X ∧ ∃ (s : ℝ) (r : Fin N → ℝ),
        0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
        (∀ p, ∀ i ∈ reducedIndexSet hN hε b ξ p, s - r i ≤ κ i * margin a b d ξ x i p) ∧
        ∀ p, s ≤ quantileMargin hN hε a b d ξ x p := by
  rfl

/-- Worst-case CVaR (W-CVaR) feasible set `X_{W-CVaR}(w)`
(`manuscript.tex`, Appendix C.1, eqs. `eq:CVaR`, `eq:feasi_set_wcvar`). -/
def wcvarFeasibleSet (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) (w : Fin P → ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x ∈ X | ∃ (α : Fin N → ℝ) (β τ : ℝ),
    (∀ i, 0 ≤ α i) ∧
    τ + ε⁻¹ * (θ * β + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) ≤ 0 ∧
    (∀ i p, w p * (inner ℝ (a p) x - b p (ξ i) - d p) - τ ≤ α i) ∧
    ∀ p, w p * ‖b p‖ ≤ β}

theorem wcvarFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ)
    (ξ : Fin N → E) (ε θ : ℝ) (w : Fin P → ℝ) :
    wcvarFeasibleSet X a b d ξ ε θ w =
      {x ∈ X | ∃ (α : Fin N → ℝ) (β τ : ℝ),
        (∀ i, 0 ≤ α i) ∧
        τ + ε⁻¹ * (θ * β + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) ≤ 0 ∧
        (∀ i p, w p * (inner ℝ (a p) x - b p (ξ i) - d p) - τ ≤ α i) ∧
        ∀ p, w p * ‖b p‖ ≤ β} := by
  rfl

@[simp]
theorem mem_wcvarFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {ε θ : ℝ} {w : Fin P → ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ wcvarFeasibleSet X a b d ξ ε θ w ↔
      x ∈ X ∧ ∃ (α : Fin N → ℝ) (β τ : ℝ),
        (∀ i, 0 ≤ α i) ∧
        τ + ε⁻¹ * (θ * β + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) ≤ 0 ∧
        (∀ i p, w p * (inner ℝ (a p) x - b p (ξ i) - d p) - τ ≤ α i) ∧
        ∀ p, w p * ‖b p‖ ≤ β := by
  rfl

/-- Optimal W-CVaR weighting vector `w^*_p = ‖b_p‖⁻¹ / ∑_l ‖b_l‖⁻¹`
(`manuscript.tex`, Corollary `cor:wcvar`). -/
noncomputable def optimalWcvarWeight (b : Fin P → StrongDual ℝ E) (p : Fin P) : ℝ :=
  ‖b p‖⁻¹ / ∑ l : Fin P, ‖b l‖⁻¹

theorem optimalWcvarWeight_def (b : Fin P → StrongDual ℝ E) (p : Fin P) :
    optimalWcvarWeight b p = ‖b p‖⁻¹ / ∑ l : Fin P, ‖b l‖⁻¹ := by
  rfl

@[simp]
theorem optimalWcvarWeight_apply (b : Fin P → StrongDual ℝ E) (p : Fin P) :
    optimalWcvarWeight b p = ‖b p‖⁻¹ / ∑ l : Fin P, ‖b l‖⁻¹ := by
  rfl

end Definitions

end Papers.arxiv_2505_11273

end
