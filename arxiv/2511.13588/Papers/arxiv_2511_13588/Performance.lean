module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin Castellano, Shijie Pan, Enrique
   Mallada, "Data-driven Acceleration of MPC with Guarantees", arXiv:2511.13588 (v2),
   https://arxiv.org/abs/2511.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13588.Feasibility

import Mathlib.Tactic.Linarith

/-!
# Performance Guarantees and Suboptimality Bounds

Formalizes Section 4.2, Appendix B.2 (Theorem 1), and Appendix B.3 (Theorem 2) of
*Data-driven Acceleration of MPC with Guarantees* (`arXiv:2511.13588v2`).

## Main declarations

- `Papers.arxiv_2511_13588.jUb`, `Papers.arxiv_2511_13588.jLb`: nonparametric upper and lower
  cost-to-go envelopes (`def:J-ub`).
- `Papers.arxiv_2511_13588.jLb_le_val_le_jUb`: sandwiching of `J_ε` between `jLb` and `jUb`
  when `L_J ≤ lam`.
- `Papers.arxiv_2511_13588.bellmanOp`: Bellman evaluation operator under a stationary policy `π`.
- `Papers.arxiv_2511_13588.policyCost_le_of_bellmanOp_le`: Bellman superharmonic inequality
  `T^π J ≤ J → J^π ≤ J`.
- `Papers.arxiv_2511_13588.bellmanOp_jUb_le`,
  `Papers.arxiv_2511_13588.policyCost_nonparamPolicy_le_jUb`,
  `Papers.arxiv_2511_13588.policyCost_nonparamPolicy_le_jUb_of_stageLip`:
  repaired policy evaluation inequality (`thm:pi-eval`, `eq:lambda`).
- `Papers.arxiv_2511_13588.relGap_conservative_le`,
  `Papers.arxiv_2511_13588.relGap_original_le`,
  `Papers.arxiv_2511_13588.performance_guarantees_nonparamPolicy_of_stageLip`,
  `Papers.arxiv_2511_13588.performance_guarantees_nonparamPolicy`: conservative and original
  relative suboptimality bounds (`thm:performance-guarantees`, `eq:relative-performance`,
  `eq:true-relative-performance`).
- `Papers.arxiv_2511_13588.relErrorBound`, `Papers.arxiv_2511_13588.relErrorBound_le_iff`,
  `Papers.arxiv_2511_13588.relGap_le_relErrorBound`: local relative error certificate
  (`eq:err`).

## Source correspondence

- Definition 3 (`def:J-ub`, `main.tex:345-355`): `jUb`, `jLb`, `jLb_le_val_le_jUb`.
- Theorem 1 & Eq. (7) (`thm:pi-eval`, `eq:lambda`, `main.tex:359-368`, `main.tex:851-936`):
  `bellmanOp`, `policyCost_le_of_bellmanOp_le`, `bellmanOp_jUb_le`,
  `policyCost_nonparamPolicy_le_jUb`, `policyCost_nonparamPolicy_le_jUb_of_stageLip`.
- Theorem 2 (`thm:performance-guarantees`, `main.tex:377-401`, `main.tex:938-1015`):
  `relGap_conservative_le`, `relGap_original_le`,
  `performance_guarantees_nonparamPolicy_of_stageLip`, `performance_guarantees_nonparamPolicy`.
- Remark in draft proof (`eq:err`, `main.tex:1016-1022`): `relErrorBound`, `relErrorBound_le_iff`,
  `relGap_le_relErrorBound`.

## Formalization notes

Theorem 1 (`main.tex:359-368`) relies in its proof (`main.tex:919`) on bounding
`c(x, u_i) + γ J_ε(f(x, u_i)) - j_i ≤ L_J ‖x - x_i‖`, which requires Lipschitzness of the stage
cost / fixed-action Q-function (`L_c + γ L_J L_f ≤ L_J` gives the exact `λ` threshold in
`eq:lambda`, while arbitrary stage Lipschitz `L_c` holds with
`λ ≥ (L_c + 2 γ L_J L_f) / (1 - γ L_f)`). See `README.md#formalization-notes` and
`LipschitzErrata.lean`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2511_13588

section ValueEnvelopes

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Nonparametric upper envelope** (`def:J-ub`, `main.tex:352`):
$J_{\mathrm{ub}}^\lambda(x) = \min_{1 \le i \le N} \{\mathbf{J}_i + \lambda \|x - x_i\|\}$. -/
@[nolint defsWithUnderscore]
def jUb {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ jD i + lam * ‖x - xD i‖)

/-- Definitional formula for `jUb`. -/
theorem jUb_def {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E) :
    jUb xD jD lam x =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ jD i + lam * ‖x - xD i‖) := by
  rfl

/-- Upper bound property of `jUb` at any dataset index `i`. -/
theorem jUb_le {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E)
    (i : Fin N) :
    jUb xD jD lam x ≤ jD i + lam * ‖x - xD i‖ := by
  rw [jUb_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower bound criterion for `jUb`. -/
theorem le_jUb {N : ℕ} [NeZero N] {xD : Fin N → E} {jD : Fin N → ℝ} {lam a : ℝ} (x : E)
    (h : ∀ i : Fin N, a ≤ jD i + lam * ‖x - xD i‖) :
    a ≤ jUb xD jD lam x := by
  rw [jUb_def]
  exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ h i

/-- `jUb` is attained at the nonparametric selector `nonparamIndex xD jD lam x`. -/
theorem jUb_eq_nonparamIndex {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ)
    (x : E) :
    jUb xD jD lam x =
      jD (nonparamIndex xD jD lam x) + lam * ‖x - xD (nonparamIndex xD jD lam x)‖ :=
  le_antisymm (jUb_le xD jD lam x _) (le_jUb x fun k ↦ nonparamIndex_le xD jD lam x k)

/-- Nonnegativity of `jUb` when dataset values `jD` and regularization `lam` are nonnegative. -/
theorem jUb_nonneg {N : ℕ} [NeZero N] {xD : Fin N → E} {jD : Fin N → ℝ} {lam : ℝ}
    (hj : ∀ i : Fin N, 0 ≤ jD i) (hlam : 0 ≤ lam) (x : E) :
    0 ≤ jUb xD jD lam x :=
  le_jUb x fun i ↦ add_nonneg (hj i) (mul_nonneg hlam (norm_nonneg _))

/-- **Nonparametric lower envelope** (`def:J-ub`, `main.tex:353`):
$J_{\mathrm{lb}}^\lambda(x) = \max_{1 \le i \le N} \{\mathbf{J}_i - \lambda \|x - x_i\|\}$. -/
@[nolint defsWithUnderscore]
def jLb {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ jD i - lam * ‖x - xD i‖)

/-- Definitional formula for `jLb`. -/
theorem jLb_def {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E) :
    jLb xD jD lam x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ jD i - lam * ‖x - xD i‖) := by
  rfl

/-- Lower bound property of `jLb` at any dataset index `i`. -/
theorem le_jLb {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E)
    (i : Fin N) :
    jD i - lam * ‖x - xD i‖ ≤ jLb xD jD lam x := by
  rw [jLb_def]
  exact Finset.le_sup' (fun k : Fin N ↦ jD k - lam * ‖x - xD k‖) (Finset.mem_univ i)

/-- Upper bound criterion for `jLb`. -/
theorem jLb_le {N : ℕ} [NeZero N] {xD : Fin N → E} {jD : Fin N → ℝ} {lam a : ℝ} (x' : E)
    (h : ∀ i : Fin N, jD i - lam * ‖x' - xD i‖ ≤ a) :
    jLb xD jD lam x' ≤ a := by
  rw [jLb_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i

/-- Existence of an attaining index for `jLb`. -/
theorem exists_eq_jLb {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ) (lam : ℝ) (x : E) :
    ∃ i : Fin N, jLb xD jD lam x = jD i - lam * ‖x - xD i‖ := by
  rw [jLb_def]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin N ↦ jD i - lam * ‖x - xD i‖)
  exact ⟨i, hi⟩

end ValueEnvelopes

section EnvelopeSandwich

/-- **Envelope sandwiching** (`main.tex:356`): if `J_ε` is `L_J`-Lipschitz on `X`, `L_J ≤ lam`,
and every dataset entry satisfies `xD i ∈ X` and `jD i = J_ε (xD i)`, then
`jLb xD jD lam x ≤ J_ε x ≤ jUb xD jD lam x` for all `x ∈ X`. -/
theorem jLb_le_val_le_jUb {E : Type*} [NormedAddCommGroup E] {X : Set E} {J_ε : E → ℝ}
    {L_J lam : ℝ} (hJ : IsValueLipschitz J_ε X L_J) (hlam : L_J ≤ lam) {N : ℕ} [NeZero N]
    {xD : Fin N → E} {jD : Fin N → ℝ} (hxD : ∀ i : Fin N, xD i ∈ X)
    (hjD : ∀ i : Fin N, jD i = J_ε (xD i)) {x : E} (hx : x ∈ X) :
    jLb xD jD lam x ≤ J_ε x ∧ J_ε x ≤ jUb xD jD lam x := by
  have hJ' := isValueLipschitz_iff.mp hJ
  refine ⟨jLb_le x fun i ↦ ?_, le_jUb x fun i ↦ ?_⟩
  · have hdiff : J_ε (xD i) - J_ε x ≤ L_J * ‖xD i - x‖ := hJ'.2 (xD i) (hxD i) x hx
    rw [norm_sub_rev] at hdiff
    have hmul : L_J * ‖x - xD i‖ ≤ lam * ‖x - xD i‖ :=
      mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
    rw [hjD i]
    linarith
  · have hdiff : J_ε x - J_ε (xD i) ≤ L_J * ‖x - xD i‖ := hJ'.2 x hx (xD i) (hxD i)
    have hmul : L_J * ‖x - xD i‖ ≤ lam * ‖x - xD i‖ :=
      mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
    rw [hjD i]
    linarith

end EnvelopeSandwich

section BellmanOperatorAndLemma

variable {E U : Type*}

/-- **Bellman evaluation operator** (`main.tex:858`) under a stationary policy `π`:
$(\mathcal{T}^\pi J)(x) = c(x, \pi(x)) + \gamma J(f(x, \pi(x)))$. -/
@[nolint defsWithUnderscore]
def bellmanOp (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (π : E → U) (J : E → ℝ) (x : E) : ℝ :=
  c x (π x) + γ * J (f x (π x))

/-- Definitional formula for `bellmanOp`. -/
theorem bellmanOp_def (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (π : E → U) (J : E → ℝ)
    (x : E) :
    bellmanOp f c γ π J x = c x (π x) + γ * J (f x (π x)) := by
  rfl

/-- Monotonicity of `bellmanOp` when `0 ≤ γ` (`main.tex:862-863`). -/
theorem bellmanOp_mono {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {π : E → U}
    {X : Set E} {J₁ J₂ : E → ℝ} (hJ : ∀ y ∈ X, J₁ y ≤ J₂ y) {x : E} (hfx : f x (π x) ∈ X) :
    bellmanOp f c γ π J₁ x ≤ bellmanOp f c γ π J₂ x := by
  rw [bellmanOp_def, bellmanOp_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hJ _ hfx) hγ) _

/-- **Bellman superharmonic lemma** (`main.tex:870-879`): if `π` is recursively feasible on `X`,
stage costs are nonnegative on `X × U_set`, `0 ≤ γ`, `J` is nonnegative on `X`, and
`bellmanOp f c γ π J x ≤ J x` on `X`, then the infinite-horizon stage-cost series is summable and
`policyCost f c γ π x₀ ≤ J x₀` for all `x₀ ∈ X`. (Holds for the full range `γ ∈ (0, 1]` as well as
any `γ ≥ 0`.) -/
theorem policyCost_le_of_bellmanOp_le {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {X : Set E} {U_set : Set U} (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u) {π : E → U}
    (hrec : IsRecursivelyFeasible f X U_set π) {J : E → ℝ} (hJ_nn : ∀ x ∈ X, 0 ≤ J x)
    (hbell : ∀ x ∈ X, bellmanOp f c γ π J x ≤ J x) {x₀ : E} (hx₀ : x₀ ∈ X) :
    Summable (fun t : ℕ ↦ γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t))) ∧
      policyCost f c γ π x₀ ≤ J x₀ := by
  have hpart : ∀ K : ℕ,
      (∑ t ∈ Finset.range K,
          γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t))) +
        γ ^ K * J (policyRollout f π x₀ K) ≤ J x₀ := by
    intro K
    induction K with
    | zero =>
      simp [policyRollout_zero]
    | succ K ih =>
      have hxK : policyRollout f π x₀ K ∈ X := (hrec.policyRollout_mem hx₀ K).1
      have hstep := hbell _ hxK
      rw [bellmanOp_def] at hstep
      have hmul : γ ^ K * (c (policyRollout f π x₀ K) (π (policyRollout f π x₀ K)) +
          γ * J (f (policyRollout f π x₀ K) (π (policyRollout f π x₀ K)))) ≤
          γ ^ K * J (policyRollout f π x₀ K) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hγ K)
      rw [Finset.sum_range_succ, policyRollout_succ]
      have heq : γ ^ K * (c (policyRollout f π x₀ K) (π (policyRollout f π x₀ K)) +
          γ * J (f (policyRollout f π x₀ K) (π (policyRollout f π x₀ K)))) =
          γ ^ K * c (policyRollout f π x₀ K) (π (policyRollout f π x₀ K)) +
            γ ^ (K + 1) * J (f (policyRollout f π x₀ K) (π (policyRollout f π x₀ K))) := by
        rw [pow_succ']
        ring
      rw [heq] at hmul
      linarith
  have hsum_le : ∀ K : ℕ,
      (∑ t ∈ Finset.range K,
          γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t))) ≤ J x₀ := by
    intro K
    have hxK : policyRollout f π x₀ K ∈ X := (hrec.policyRollout_mem hx₀ K).1
    have hrem : 0 ≤ γ ^ K * J (policyRollout f π x₀ K) :=
      mul_nonneg (pow_nonneg hγ K) (hJ_nn _ hxK)
    linarith [hpart K]
  have hterm_nn : ∀ t : ℕ,
      0 ≤ γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t)) := by
    intro t
    have hm := hrec.policyRollout_mem hx₀ t
    exact mul_nonneg (pow_nonneg hγ t) (hc_nn _ hm.1 _ hm.2)
  have hsumm : Summable fun t : ℕ ↦
      γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t)) :=
    summable_of_sum_range_le hterm_nn hsum_le
  refine ⟨hsumm, ?_⟩
  rw [policyCost_def]
  exact hsumm.tsum_le_of_sum_range_le hsum_le

end BellmanOperatorAndLemma

section Theorem1PolicyEvaluation

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]

/-- **Repaired Theorem 1 Bellman contraction step (`thm:pi-eval`, `main.tex:915-935`)**:
for any stage-Lipschitz constant `L_c ≥ 0` on `X`, if
`lam ≥ (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f)` (which reduces to
`lam ≥ ((1 + γ * L_f) / (1 - γ * L_f)) * L_J` whenever `L_c + γ * L_J * L_f ≤ L_J`),
the dataset is consistent with `ε ≥ 0` and closed under transitions, `f` is `(L_f, L_u)`-Lipschitz
with `γ * L_f < 1`, `J_ε` is `L_J`-Lipschitz on `X`, and `π = nonparamPolicy xD uD jD lam` is
recursively feasible on `X`, then `bellmanOp f c γ π (jUb xD jD lam) x ≤ jUb xD jD lam x`
for all `x ∈ X`. -/
theorem bellmanOp_jUb_le_of_stageLip {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {X : Set E} {U_set : Set U} {ε L_f L_u L_J L_c lam : ℝ} {J_ε : E → ℝ} (hε : 0 ≤ ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    {N : ℕ} [NeZero N] {xD : Fin N → E} {uD : Fin N → U} {jD : Fin N → ℝ}
    (hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD)
    (htraj : ∀ i : Fin N, ∃ j : Fin N, xD j = f (xD i) (uD i))
    (hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam))
    (hlam : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤ lam) {x : E} (hx : x ∈ X) :
    bellmanOp f c γ (nonparamPolicy xD uD jD lam) (jUb xD jD lam) x ≤ jUb xD jD lam x := by
  have hhlip := isLipschitzDynamics_iff.mp hlip
  have hLf_nn : 0 ≤ L_f := hhlip.1
  have hJ' := isValueLipschitz_iff.mp hJ
  have hLJ_pos : 0 < L_J := hJ'.1
  have hdenom_pos : 0 < 1 - γ * L_f := sub_pos.mpr hγLf
  have hlam_mul : L_c + 2 * γ * L_J * L_f ≤ lam * (1 - γ * L_f) :=
    (div_le_iff₀ hdenom_pos).mp hlam
  have hlam_nn : 0 ≤ lam := by
    have hnum_nn : 0 ≤ L_c + 2 * γ * L_J * L_f := by positivity
    nlinarith
  let π := nonparamPolicy xD uD jD lam
  let i := nonparamIndex xD jD lam x
  let x' := f x (uD i)
  obtain ⟨j, hj_eq⟩ := htraj i
  have hdi := (isDatasetConsistent_iff.mp hdata) i
  have hdj := (isDatasetConsistent_iff.mp hdata) j
  have hx'_mem : x' ∈ X := by
    have h1 := (isOneStepFeasible_iff.mp ((isRecursivelyFeasible_iff.mp hrec) x hx)).2.2
    simpa [π, nonparamPolicy_def, i, x'] using h1
  have hxj_mem : xD j ∈ X := hdj.1
  have hc_bound : c x (uD i) - c (xD i) (uD i) ≤ L_c * ‖x - xD i‖ :=
    (le_abs_self _).trans (hc_lip x hx (xD i) hdi.1 (uD i) hdi.2.1)
  have hJ_succ : J_ε x' - J_ε (f (xD i) (uD i)) ≤ L_J * L_f * ‖x - xD i‖ := by
    have hxi'_mem : f (xD i) (uD i) ∈ X := erodedSet_subset X hε hdi.2.2.1
    have hlipJ := hJ'.2 x' hx'_mem (f (xD i) (uD i)) hxi'_mem
    have hlipf := norm_dynamics_sub_same_control_le hlip hx hdi.1 hdi.2.1
    calc
      J_ε x' - J_ε (f (xD i) (uD i)) ≤ L_J * ‖x' - f (xD i) (uD i)‖ := hlipJ
      _ ≤ L_J * (L_f * ‖x - xD i‖) := mul_le_mul_of_nonneg_left hlipf hLJ_pos.le
      _ = L_J * L_f * ‖x - xD i‖ := by ring
  have hub_succ : jUb xD jD lam x' - J_ε x' ≤ (lam + L_J) * L_f * ‖x - xD i‖ := by
    have hub_j : jUb xD jD lam x' ≤ jD j + lam * ‖x' - xD j‖ := jUb_le xD jD lam x' j
    have hJ_j : J_ε (xD j) - J_ε x' ≤ L_J * ‖x' - xD j‖ := by
      rw [norm_sub_rev x' (xD j)]
      exact hJ'.2 (xD j) hxj_mem x' hx'_mem
    have hj_val : jD j = J_ε (xD j) := hdj.2.2.2.1
    have hnorm_succ : ‖x' - xD j‖ ≤ L_f * ‖x - xD i‖ := by
      rw [hj_eq]
      exact norm_dynamics_sub_same_control_le hlip hx hdi.1 hdi.2.1
    have hadd_nn : 0 ≤ lam + L_J := by positivity
    calc
      jUb xD jD lam x' - J_ε x'
          ≤ (jD j + lam * ‖x' - xD j‖) - (J_ε (xD j) - L_J * ‖x' - xD j‖) := by linarith
      _ = (lam + L_J) * ‖x' - xD j‖ := by rw [hj_val]; ring
      _ ≤ (lam + L_J) * (L_f * ‖x - xD i‖) := mul_le_mul_of_nonneg_left hnorm_succ hadd_nn
      _ = (lam + L_J) * L_f * ‖x - xD i‖ := by ring
  have hpi_eval : bellmanOp f c γ π (jUb xD jD lam) x =
      c x (uD i) + γ * jUb xD jD lam x' := by
    rw [bellmanOp_def]
    simp [π, nonparamPolicy_def, i, x']
  have hub_x : jUb xD jD lam x = jD i + lam * ‖x - xD i‖ := jUb_eq_nonparamIndex xD jD lam x
  have hji_eq : jD i = c (xD i) (uD i) + γ * J_ε (f (xD i) (uD i)) := hdi.2.2.2.2
  have hdiff_le : bellmanOp f c γ π (jUb xD jD lam) x - jUb xD jD lam x ≤
      (L_c + 2 * γ * L_J * L_f - lam * (1 - γ * L_f)) * ‖x - xD i‖ := by
    rw [hpi_eval, hub_x]
    have hmul_J : γ * (J_ε x' - J_ε (f (xD i) (uD i))) ≤ γ * (L_J * L_f * ‖x - xD i‖) :=
      mul_le_mul_of_nonneg_left hJ_succ hγ₀
    have hmul_ub : γ * (jUb xD jD lam x' - J_ε x') ≤ γ * ((lam + L_J) * L_f * ‖x - xD i‖) :=
      mul_le_mul_of_nonneg_left hub_succ hγ₀
    linarith [hji_eq]
  have hcoeff_nonpos : L_c + 2 * γ * L_J * L_f - lam * (1 - γ * L_f) ≤ 0 := sub_nonpos.mpr hlam_mul
  have hprod_nonpos : (L_c + 2 * γ * L_J * L_f - lam * (1 - γ * L_f)) * ‖x - xD i‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (norm_nonneg _)
  linarith

/-- **Repaired Theorem 1 (`thm:pi-eval`, Bellman step with `eq:lambda` threshold)**:
when `L_c + γ * L_J * L_f ≤ L_J` (as in Proposition 1 with `L_J = L_c / (1 - γ max{L_f, L_u})`),
the paper's exact threshold `lam ≥ ((1 + γ * L_f) / (1 - γ * L_f)) * L_J` yields
`bellmanOp f c γ (nonparamPolicy xD uD jD lam) (jUb xD jD lam) x ≤ jUb xD jD lam x`. -/
theorem bellmanOp_jUb_le {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {X : Set E} {U_set : Set U} {ε L_f L_u L_J L_c lam : ℝ} {J_ε : E → ℝ} (hε : 0 ≤ ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) {N : ℕ} [NeZero N] {xD : Fin N → E} {uD : Fin N → U}
    {jD : Fin N → ℝ} (hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD)
    (htraj : ∀ i : Fin N, ∃ j : Fin N, xD j = f (xD i) (uD i))
    (hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam))
    (hlam : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam) {x : E} (hx : x ∈ X) :
    bellmanOp f c γ (nonparamPolicy xD uD jD lam) (jUb xD jD lam) x ≤ jUb xD jD lam x := by
  have hdenom_pos : 0 < 1 - γ * L_f := sub_pos.mpr hγLf
  have hlam' : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤ lam := by
    have hcmp : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤
        ((1 + γ * L_f) / (1 - γ * L_f)) * L_J := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdenom_pos]
      linarith
    exact hcmp.trans hlam
  exact bellmanOp_jUb_le_of_stageLip hγ₀ hε hlip hγLf hJ hLc_nn hc_lip hdata htraj hrec hlam' hx

/-- **Repaired Theorem 1 (`thm:pi-eval`, full cost bound with `L_c`-Lipschitz stage cost)**:
under recursive feasibility of `π = nonparamPolicy xD uD jD lam`, trajectory closure of `D`,
nonnegative stage costs and dataset values, `L_c`-Lipschitz stage costs, and
`lam ≥ (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f)`, we have
`policyCost f c γ π x ≤ jUb xD jD lam x` for all `x ∈ X`. -/
theorem policyCost_nonparamPolicy_le_jUb_of_stageLip {f : E → U → E} {c : E → U → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) {X : Set E} {U_set : Set U} {ε L_f L_u L_J L_c lam : ℝ} {J_ε : E → ℝ}
    (hε : 0 ≤ ε) (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    {N : ℕ} [NeZero N] {xD : Fin N → E} {uD : Fin N → U} {jD : Fin N → ℝ}
    (hj_nn : ∀ i : Fin N, 0 ≤ jD i)
    (hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD)
    (htraj : ∀ i : Fin N, ∃ j : Fin N, xD j = f (xD i) (uD i))
    (hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam))
    (hlam : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤ lam) {x : E} (hx : x ∈ X) :
    Summable (fun t : ℕ ↦ γ ^ t * c (policyRollout f (nonparamPolicy xD uD jD lam) x t)
        (nonparamPolicy xD uD jD lam (policyRollout f (nonparamPolicy xD uD jD lam) x t))) ∧
      policyCost f c γ (nonparamPolicy xD uD jD lam) x ≤ jUb xD jD lam x := by
  have hLf_nn : 0 ≤ L_f := (isLipschitzDynamics_iff.mp hlip).1
  have hLJ_pos : 0 < L_J := (isValueLipschitz_iff.mp hJ).1
  have hdenom_pos : 0 < 1 - γ * L_f := sub_pos.mpr hγLf
  have hlam_nn : 0 ≤ lam := by
    have hnum_nn : 0 ≤ L_c + 2 * γ * L_J * L_f := by positivity
    exact (div_nonneg hnum_nn hdenom_pos.le).trans hlam
  exact policyCost_le_of_bellmanOp_le hγ₀ hc_nn hrec (fun y _ ↦ jUb_nonneg hj_nn hlam_nn y)
    (fun y hy ↦ bellmanOp_jUb_le_of_stageLip hγ₀ hε hlip hγLf hJ hLc_nn hc_lip hdata htraj
      hrec hlam hy) hx

/-- **Repaired Theorem 1 (`thm:pi-eval`, `main.tex:359-368`, exact `eq:lambda` bound)**:
when `L_c + γ * L_J * L_f ≤ L_J` and `lam ≥ ((1 + γ * L_f) / (1 - γ * L_f)) * L_J`,
`policyCost f c γ (nonparamPolicy xD uD jD lam) x ≤ jUb xD jD lam x` for all `x ∈ X`. -/
theorem policyCost_nonparamPolicy_le_jUb {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {X : Set E} {U_set : Set U} {ε L_f L_u L_J L_c lam : ℝ} {J_ε : E → ℝ} (hε : 0 ≤ ε)
    (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) {N : ℕ} [NeZero N] {xD : Fin N → E} {uD : Fin N → U}
    {jD : Fin N → ℝ} (hj_nn : ∀ i : Fin N, 0 ≤ jD i)
    (hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD)
    (htraj : ∀ i : Fin N, ∃ j : Fin N, xD j = f (xD i) (uD i))
    (hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam))
    (hlam : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam) {x : E} (hx : x ∈ X) :
    Summable (fun t : ℕ ↦ γ ^ t * c (policyRollout f (nonparamPolicy xD uD jD lam) x t)
        (nonparamPolicy xD uD jD lam (policyRollout f (nonparamPolicy xD uD jD lam) x t))) ∧
      policyCost f c γ (nonparamPolicy xD uD jD lam) x ≤ jUb xD jD lam x := by
  have hdenom_pos : 0 < 1 - γ * L_f := sub_pos.mpr hγLf
  have hlam' : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤ lam := by
    have hcmp : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤
        ((1 + γ * L_f) / (1 - γ * L_f)) * L_J := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdenom_pos]
      linarith
    exact hcmp.trans hlam
  exact policyCost_nonparamPolicy_le_jUb_of_stageLip hγ₀ hε hc_nn hlip hγLf hJ hLc_nn hc_lip
    hj_nn hdata htraj hrec hlam' hx

end Theorem1PolicyEvaluation

section ErrorBoundDefinition

/-- Local relative error bound `RErr` (`eq:err`, draft remark `main.tex:1016-1022`):
$\mathrm{Err}(j_i, \lambda, d_i, \eta) = \frac{2 \lambda d_i}{j_i + \eta - \lambda d_i}$. -/
@[nolint defsWithUnderscore]
def relErrorBound (j_i lam d_i eta : ℝ) : ℝ :=
  (2 * lam * d_i) / (j_i + eta - lam * d_i)

/-- Definitional formula for `relErrorBound`. -/
theorem relErrorBound_def (j_i lam d_i eta : ℝ) :
    relErrorBound j_i lam d_i eta = (2 * lam * d_i) / (j_i + eta - lam * d_i) := by
  rfl

/-- Equivalence between `relErrorBound j_i lam d_i eta ≤ β` and the Theorem 2 cell-radius condition
`d_i ≤ (β / ((2 + β) * lam)) * (j_i + eta)`. -/
theorem relErrorBound_le_iff {j_i lam d_i eta β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hden : 0 < j_i + eta - lam * d_i) :
    relErrorBound j_i lam d_i eta ≤ β ↔ d_i ≤ (β / ((2 + β) * lam)) * (j_i + eta) := by
  have h2β_pos : 0 < (2 + β) * lam := mul_pos (by linarith) hlam
  rw [relErrorBound_def, div_le_iff₀ hden]
  constructor
  · intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ h2β_pos]
    linarith
  · intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ h2β_pos] at h
    linarith

/-- **Theorem 2, second part (`thm:performance-guarantees`, `eq:true-relative-performance`,
`main.tex:388-394`, `994-1015`)**: if the conservative gap is bounded by `β ≥ 0` on `X`, `J_ε ≥ 0`,
`IsPerturbLipschitz J_ε J_0 X ε L` with `0 ≤ ε` and `L * ε < η`, then the relative optimality gap
w.r.t. the original optimal cost `J_0` is at most `(β * η + L * ε) / (η - L * ε)`. -/
theorem relGap_original_le {E : Type*} {X : Set E} (hXne : X.Nonempty) {J_π J_ε J_0 : E → ℝ}
    {ε L β η : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hη : 0 < η)
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    (hcons_gap : ∀ x ∈ X, (J_π x - J_ε x) / (J_ε x + η) ≤ β) :
    (∀ x ∈ X, (J_π x - J_0 x) / (J_0 x + η) ≤ (β * η + L * ε) / (η - L * ε)) ∧
      sSup ((fun x ↦ (J_π x - J_0 x) / (J_0 x + η)) '' X) ≤ (β * η + L * ε) / (η - L * ε) := by
  have hpert' := isPerturbLipschitz_iff.mp hpert
  have hL_pos : 0 < L := hpert'.1
  have hLε_nn : 0 ≤ L * ε := mul_nonneg hL_pos.le hε
  have hden_pos : 0 < η - L * ε := sub_pos.mpr hLε
  have hpt : ∀ x ∈ X, (J_π x - J_0 x) / (J_0 x + η) ≤ (β * η + L * ε) / (η - L * ε) := by
    intro x hx
    have hJx_nn : 0 ≤ J_ε x := hJ_nn x hx
    have hdiff : J_ε x - J_0 x ≤ L * ε := hpert'.2 x hx
    have hdenJ_pos : 0 < J_ε x + η := add_pos_of_nonneg_of_pos hJx_nn hη
    have hden0_pos : 0 < J_0 x + η := by linarith
    have hpi_le : J_π x + η ≤ (1 + β) * (J_ε x + η) := by
      have h1 := (div_le_iff₀ hdenJ_pos).mp (hcons_gap x hx)
      linarith
    have hfrac : (J_ε x + η) * (η - L * ε) ≤ η * (J_0 x + η) := by
      have h1 : (J_ε x + η) * (η - L * ε) ≤ η * (J_ε x + η - L * ε) := by
        nlinarith
      have h2 : η * (J_ε x + η - L * ε) ≤ η * (J_0 x + η) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      exact h1.trans h2
    have hcross : (J_π x + η) * (η - L * ε) ≤ (1 + β) * η * (J_0 x + η) := by
      calc
        (J_π x + η) * (η - L * ε)
            ≤ ((1 + β) * (J_ε x + η)) * (η - L * ε) :=
              mul_le_mul_of_nonneg_right hpi_le hden_pos.le
        _ = (1 + β) * ((J_ε x + η) * (η - L * ε)) := by ring
        _ ≤ (1 + β) * (η * (J_0 x + η)) :=
              mul_le_mul_of_nonneg_left hfrac (by linarith)
        _ = (1 + β) * η * (J_0 x + η) := by ring
    rw [div_le_div_iff₀ hden0_pos hden_pos]
    linarith
  refine ⟨hpt, ?_⟩
  refine csSup_le (hXne.image _) ?_
  rintro y ⟨x, hx, rfl⟩
  exact hpt x hx

end ErrorBoundDefinition

section Theorem2PerformanceGuarantees

variable {E : Type*} [NormedAddCommGroup E]

/-- **Theorem 2, first part (`thm:performance-guarantees`, `eq:relative-performance`,
`main.tex:377-387`, `940-961`)**: if `J_π ≤ jUb` on `X`, `J_ε` is `L_J`-Lipschitz on `X` with
`L_J ≤ lam`, `J_ε ≥ 0` on `X`, `β > 0`, `η > 0`, and every `x ∈ X` is within distance
`(β / ((2 + β) * lam)) * (jD i + η)` of some dataset point `xD i`, then the relative optimality gap
w.r.t. the conservative cost `J_ε` is at most `β` pointwise and in supremum over `X`. -/
theorem relGap_conservative_le {X : Set E} (hXne : X.Nonempty) {J_π J_ε : E → ℝ}
    {L_J lam β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hJ : IsValueLipschitz J_ε X L_J)
    (hlam : L_J ≤ lam) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x) {N : ℕ} [NeZero N] {xD : Fin N → E}
    {jD : Fin N → ℝ} (hxD : ∀ i : Fin N, xD i ∈ X) (hjD : ∀ i : Fin N, jD i = J_ε (xD i))
    (hupper : ∀ x ∈ X, J_π x ≤ jUb xD jD lam x)
    (hcov : ∀ x ∈ X, ∃ i : Fin N, ‖x - xD i‖ ≤ (β / ((2 + β) * lam)) * (jD i + η)) :
    (∀ x ∈ X, (J_π x - J_ε x) / (J_ε x + η) ≤ β) ∧
      sSup ((fun x ↦ (J_π x - J_ε x) / (J_ε x + η)) '' X) ≤ β := by
  have hLJ_pos : 0 < L_J := (isValueLipschitz_iff.mp hJ).1
  have hlam_pos : 0 < lam := hLJ_pos.trans_le hlam
  have h2β_pos : 0 < 2 + β := by linarith
  have hpt : ∀ x ∈ X, (J_π x - J_ε x) / (J_ε x + η) ≤ β := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    have hmul : (2 + β) * lam * ‖x - xD i‖ ≤ β * (jD i + η) := by
      have hpos : 0 < (2 + β) * lam := mul_pos h2β_pos hlam_pos
      have h1 : (2 + β) * lam * ‖x - xD i‖ ≤
          (2 + β) * lam * ((β / ((2 + β) * lam)) * (jD i + η)) :=
        mul_le_mul_of_nonneg_left hi hpos.le
      have heq : (2 + β) * lam * ((β / ((2 + β) * lam)) * (jD i + η)) = β * (jD i + η) := by
        field_simp [hpos.ne']
      exact h1.trans_eq heq
    have hpi_le : J_π x ≤ jD i + lam * ‖x - xD i‖ :=
      (hupper x hx).trans (jUb_le xD jD lam x i)
    have hj_le : jD i - lam * ‖x - xD i‖ ≤ J_ε x :=
      (le_jLb xD jD lam x i).trans (jLb_le_val_le_jUb hJ hlam hxD hjD hx).1
    have hstep : J_π x + η ≤ (1 + β) * (J_ε x + η) := by
      have h1 : jD i + η + lam * ‖x - xD i‖ ≤ (1 + β) * (jD i + η - lam * ‖x - xD i‖) := by
        linarith
      have h2 : (1 + β) * (jD i + η - lam * ‖x - xD i‖) ≤ (1 + β) * (J_ε x + η) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hden_pos : 0 < J_ε x + η := add_pos_of_nonneg_of_pos (hJ_nn x hx) hη
    rw [div_le_iff₀ hden_pos]
    linarith
  refine ⟨hpt, ?_⟩
  refine csSup_le (hXne.image _) ?_
  rintro y ⟨x, hx, rfl⟩
  exact hpt x hx

/-- Soundness of `relErrorBound` (`eq:err`, draft remark `main.tex:1016-1022`):
within a dataset ball centered at `xD i`, `(J_π x - J_ε x) / (J_ε x + η) ≤ relErrorBound ...`. -/
theorem relGap_le_relErrorBound {X : Set E} {J_π J_ε : E → ℝ} {L_J lam η : ℝ}
    (hJ : IsValueLipschitz J_ε X L_J) (hlam : L_J ≤ lam) {N : ℕ} [NeZero N] {xD : Fin N → E}
    {jD : Fin N → ℝ} (hxD : ∀ i : Fin N, xD i ∈ X) (hjD : ∀ i : Fin N, jD i = J_ε (xD i))
    {x : E} (hx : x ∈ X) (hupper : J_π x ≤ jUb xD jD lam x) (i : Fin N)
    (hden : 0 < jD i + η - lam * ‖x - xD i‖) :
    (J_π x - J_ε x) / (J_ε x + η) ≤ relErrorBound (jD i) lam ‖x - xD i‖ η := by
  have hLJ_pos : 0 < L_J := (isValueLipschitz_iff.mp hJ).1
  have hlam_pos : 0 < lam := hLJ_pos.trans_le hlam
  have hpi_le : J_π x ≤ jD i + lam * ‖x - xD i‖ := hupper.trans (jUb_le xD jD lam x i)
  have hj_le : jD i - lam * ‖x - xD i‖ ≤ J_ε x :=
    (le_jLb xD jD lam x i).trans (jLb_le_val_le_jUb hJ hlam hxD hjD hx).1
  have hnum : J_π x - J_ε x ≤ 2 * lam * ‖x - xD i‖ := by linarith
  have hnum_nn : 0 ≤ 2 * lam * ‖x - xD i‖ :=
    mul_nonneg (mul_nonneg zero_le_two hlam_pos.le) (norm_nonneg _)
  have hden_le : jD i + η - lam * ‖x - xD i‖ ≤ J_ε x + η := by linarith
  rw [relErrorBound_def]
  exact div_le_div₀ hnum_nn hnum hden hden_le

/-- **Composed Theorem 2 (`thm:performance-guarantees`, `main.tex:377-401`, stage-cost Lipschitz
form)**: under the hypotheses of Theorem 1 (`policyCost_nonparamPolicy_le_jUb_of_stageLip`),
`L_J ≤ lam`, `0 < β`, `0 < η`, `L * ε < η`, and sufficient dataset coverage (`main.tex:382`), the
closed-loop cost `policyCost f c γ (nonparamPolicy xD uD jD lam)` satisfies both the conservative
relative optimality bound `eq:relative-performance` (`≤ β`) and the original relative optimality
bound `eq:true-relative-performance` (`≤ (β * η + L * ε) / (η - L * ε)`), pointwise and in
supremum over `X`. -/
theorem performance_guarantees_nonparamPolicy_of_stageLip {U : Type*} [NormedAddCommGroup U]
    {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {X : Set E} (hXne : X.Nonempty)
    {U_set : Set U} {ε L_f L_u L_J L_c L lam β η : ℝ} {J_ε J_0 : E → ℝ} (hε : 0 ≤ ε)
    (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u) (hlip : IsLipschitzDynamics f X U_set L_f L_u)
    (hγLf : γ * L_f < 1) (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x) {N : ℕ} [NeZero N] {xD : Fin N → E} {uD : Fin N → U}
    {jD : Fin N → ℝ} (hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD)
    (htraj : ∀ i : Fin N, ∃ j : Fin N, xD j = f (xD i) (uD i))
    (hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam))
    (hlam_val : L_J ≤ lam) (hlam_opt : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤ lam)
    (hβ : 0 < β) (hη : 0 < η)
    (hcov : ∀ x ∈ X, ∃ i : Fin N, ‖x - xD i‖ ≤ (β / ((2 + β) * lam)) * (jD i + η))
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) :
    let π := nonparamPolicy xD uD jD lam
    (∀ x ∈ X, (policyCost f c γ π x - J_ε x) / (J_ε x + η) ≤ β) ∧
      sSup ((fun x ↦ (policyCost f c γ π x - J_ε x) / (J_ε x + η)) '' X) ≤ β ∧
      (∀ x ∈ X, (policyCost f c γ π x - J_0 x) / (J_0 x + η) ≤
        (β * η + L * ε) / (η - L * ε)) ∧
      sSup ((fun x ↦ (policyCost f c γ π x - J_0 x) / (J_0 x + η)) '' X) ≤
        (β * η + L * ε) / (η - L * ε) := by
  intro π
  have hdata_iff := isDatasetConsistent_iff.mp hdata
  have hxD : ∀ i : Fin N, xD i ∈ X := fun i ↦ (hdata_iff i).1
  have hjD : ∀ i : Fin N, jD i = J_ε (xD i) := fun i ↦ (hdata_iff i).2.2.2.1
  have hj_nn : ∀ i : Fin N, 0 ≤ jD i := fun i ↦ hjD i ▸ hJ_nn (xD i) (hxD i)
  have hupper : ∀ x ∈ X, policyCost f c γ π x ≤ jUb xD jD lam x := fun x hx ↦
    (policyCost_nonparamPolicy_le_jUb_of_stageLip hγ₀ hε hc_nn hlip hγLf hJ hLc_nn hc_lip hj_nn
      hdata htraj hrec hlam_opt hx).2
  have hcons := relGap_conservative_le hXne hβ hη hJ hlam_val hJ_nn hxD hjD hupper hcov
  have horig := relGap_original_le hXne hε hβ.le hη hpert hLε hJ_nn hcons.1
  exact ⟨hcons.1, hcons.2, horig.1, horig.2⟩

/-- **Composed Theorem 2 (`thm:performance-guarantees`, `main.tex:377-401`, exact `eq:lambda`
threshold)**: when `L_c + γ * L_J * L_f ≤ L_J` and
`lam ≥ ((1 + γ * L_f) / (1 - γ * L_f)) * L_J`, `nonparamPolicy xD uD jD lam` satisfies both
`eq:relative-performance` and `eq:true-relative-performance` pointwise and in supremum over `X`. -/
theorem performance_guarantees_nonparamPolicy {U : Type*} [NormedAddCommGroup U]
    {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {X : Set E} (hXne : X.Nonempty)
    {U_set : Set U} {ε L_f L_u L_J L_c L lam β η : ℝ} {J_ε J_0 : E → ℝ} (hε : 0 ≤ ε)
    (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u) (hlip : IsLipschitzDynamics f X U_set L_f L_u)
    (hγLf : γ * L_f < 1) (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    {N : ℕ} [NeZero N] {xD : Fin N → E} {uD : Fin N → U} {jD : Fin N → ℝ}
    (hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD)
    (htraj : ∀ i : Fin N, ∃ j : Fin N, xD j = f (xD i) (uD i))
    (hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam))
    (hlam : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam) (hβ : 0 < β) (hη : 0 < η)
    (hcov : ∀ x ∈ X, ∃ i : Fin N, ‖x - xD i‖ ≤ (β / ((2 + β) * lam)) * (jD i + η))
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) :
    let π := nonparamPolicy xD uD jD lam
    (∀ x ∈ X, (policyCost f c γ π x - J_ε x) / (J_ε x + η) ≤ β) ∧
      sSup ((fun x ↦ (policyCost f c γ π x - J_ε x) / (J_ε x + η)) '' X) ≤ β ∧
      (∀ x ∈ X, (policyCost f c γ π x - J_0 x) / (J_0 x + η) ≤
        (β * η + L * ε) / (η - L * ε)) ∧
      sSup ((fun x ↦ (policyCost f c γ π x - J_0 x) / (J_0 x + η)) '' X) ≤
        (β * η + L * ε) / (η - L * ε) := by
  have hLf_nn : 0 ≤ L_f := (isLipschitzDynamics_iff.mp hlip).1
  have hLJ_pos : 0 < L_J := (isValueLipschitz_iff.mp hJ).1
  have hden_pos : 0 < 1 - γ * L_f := sub_pos.mpr hγLf
  have hlam_val : L_J ≤ lam := by
    have hge1 : 1 ≤ (1 + γ * L_f) / (1 - γ * L_f) := by
      rw [one_le_div hden_pos]
      have : 0 ≤ γ * L_f := mul_nonneg hγ₀ hLf_nn
      linarith
    exact (le_mul_of_one_le_left hLJ_pos.le hge1).trans hlam
  have hlam_opt : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤ lam := by
    have hcmp : (L_c + 2 * γ * L_J * L_f) / (1 - γ * L_f) ≤
        ((1 + γ * L_f) / (1 - γ * L_f)) * L_J := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden_pos]
      linarith
    exact hcmp.trans hlam
  exact performance_guarantees_nonparamPolicy_of_stageLip hγ₀ hXne hε hc_nn hlip hγLf hJ hLc_nn
    hc_lip hJ_nn hdata htraj hrec hlam_val hlam_opt hβ hη hcov hpert hLε

end Theorem2PerformanceGuarantees

end Papers.arxiv_2511_13588
