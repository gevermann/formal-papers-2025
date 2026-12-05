module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20902.UniversalOracle

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Universal Primal Gradient Method (PGM) and Proximal Growth Bounds

Formalizes Section 5 (Part 1) of Nesterov's paper on universal gradient methods:
1. Proximal quadratic growth bounds for $1$-strongly convex potentials (`eq-DGrow`, `eq-BGrow`).
2. Universal Primal Gradient Method (`met-PGM`) defined by pure `Nat` recursion without
   `*State`/`*Params` structs, using `(1 / 2 : ℝ) * ((2 : ℝ) ^ i * L)` for `2^{i-1} L`.
3. Line-search termination, $L_k \le \gamma_f(\varepsilon)$, descent, weighted rate bound
   (`eq-RatePGM`), and optimal rate (`th-PGM`), deriving
   $\exists t_0, 0 < \hat{\mu}_f(\mathrm{univ}; t_0)$ from $0 < L_0 \le \gamma_f(\varepsilon)$.
4. Inverse and direct complexity bounds (`eq-CGComp1`, `eq-CGComp2`) and a quadratic witness
   under standard Lean axioms.

## Source correspondence (`SelfGMArXiv.tex`, `arXiv:2509.20902v1`)

- Section 5 (`\label{sc-UMSimple}`, lines 1012–1193): `\label{eq-DGrow}`, `\label{eq-BGrow}`,
  `\label{met-PGM}`, `\label{th-PGM}`, `\label{eq-RatePGM}`, `\label{eq-Bound2L}`,
  `\label{eq-CGComp1}`, `\label{eq-CGComp2}`.

## Formalization notes

- Repaired `\label{met-PGM}` / `\label{th-PGM}` (`SelfGMArXiv.tex:1111`): the display writes
  $\tilde{f}_k = S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} \tilde{f}(x_i)$ at $x_i$, whereas the
  telescoping proof (`1166–1172`) bounds the average at $x_{i+1}$ (`pgmAvgObj`).
- Repaired `\label{eq-RatePGM}` (`SelfGMArXiv.tex:1116`): prints $1 / S_k$ in front of
  $\beta(x_0, y)$, whereas line `1172` and the final bound (`1119`) prove $2 / S_k$.
- Minor typo in `SelfGMArXiv.tex:1131`: prints $r_k := \beta(k_k, y)$ for $\beta(x_k, y)$.
-/

public section

open Filter Optimization Set

namespace Papers.arxiv_2509_20902

section ProxGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General quadratic growth bound from minimizing a $1$-strongly convex potential `d` on `Q`:
`d x₀ + (1 / 2) * ‖x - x₀‖ ^ 2 ≤ d x` for all `x ∈ Q`. -/
theorem half_norm_sq_le_sub_of_isMinOn_strongConvex {Q : Set E} {d : E → ℝ} {x₀ : E}
    (hd_sc : StrongConvexOn Q 1 d) (hx₀ : x₀ ∈ Q) (hd_diff : DifferentiableAt ℝ d x₀)
    (hmin : IsMinOn d Q x₀) :
    ∀ x ∈ Q, d x₀ + (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 ≤ d x := by
  have hmin' : IsMinOn (fun z ↦ (0 : StrongDual ℝ E) z + d z + 0 * (0 : E → ℝ) z) Q x₀ :=
    fun z hz ↦ by simpa only [zero_apply, zero_add, zero_mul, add_zero] using hmin hz
  have h := add_half_norm_sq_le_of_isMinOn_strongConvex_add le_rfl hd_sc
    (convexOn_const 0 hd_sc.1) hd_diff hx₀ hmin'
  intro x hx
  simpa only [zero_apply, zero_add, zero_mul, add_zero] using h x hx

/-- **Proximal growth bound** (`eq-DGrow`): if `d` is $1$-strongly convex on `Q`, `x₀ ∈ Q`
minimizes `d` on `Q`, `d` is differentiable at `x₀`, and `d x₀ = 0`, then
`(1 / 2) * ‖x - x₀‖ ^ 2 ≤ d x` for all `x ∈ Q`. -/
theorem half_norm_sq_le_of_isMinOn_strongConvex {Q : Set E} {d : E → ℝ} {x₀ : E}
    (hd_sc : StrongConvexOn Q 1 d) (hx₀ : x₀ ∈ Q) (hd_diff : DifferentiableAt ℝ d x₀)
    (hmin : IsMinOn d Q x₀) (hd0 : d x₀ = 0) :
    ∀ x ∈ Q, (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 ≤ d x := fun x hx ↦ by
  linarith [half_norm_sq_le_sub_of_isMinOn_strongConvex hd_sc hx₀ hd_diff hmin x hx]

/-- **Bregman divergence quadratic lower bound** (`eq-BGrow`): for $1$-strongly convex `d` on
`Q`, `x, y ∈ Q`, and `d` differentiable at `x`,
`(1 / 2) * ‖y - x‖ ^ 2 ≤ bregmanDivergence d y x`. -/
theorem half_norm_sq_le_bregmanDivergence {Q : Set E} {d : E → ℝ} {x y : E}
    (hd_sc : StrongConvexOn Q 1 d) (hx : x ∈ Q) (hy : y ∈ Q)
    (hd_diff : DifferentiableAt ℝ d x) :
    (1 / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ bregmanDivergence d y x :=
  bregmanDivergence_ge_half_mul_norm_sq hd_sc hy hx hd_diff

/-- Nonnegativity of `bregmanDivergence d y x` on `Q` for $1$-strongly convex `d`. -/
theorem bregmanDivergence_nonneg_of_strongConvex {Q : Set E} {d : E → ℝ} {x y : E}
    (hd_sc : StrongConvexOn Q 1 d) (hx : x ∈ Q) (hy : y ∈ Q)
    (hd_diff : DifferentiableAt ℝ d x) :
    0 ≤ bregmanDivergence d y x :=
  (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2).trans
    (half_norm_sq_le_bregmanDivergence hd_sc hx hy hd_diff)

end ProxGrowth

section PGMDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Line-search acceptance condition for Step 1 of PGM (`met-PGM`) at trial index `i : ℕ`. -/
def pgmStepCond (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) (i : ℕ) : Prop :=
  let xPlus := bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x
  f xPlus ≤
    f x + fderiv ℝ f x (xPlus - x) + (1 / 2 : ℝ) * ((2 : ℝ) ^ i * L) * ‖xPlus - x‖ ^ 2 + ε / 2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».pgmStepCond`. -/
theorem pgmStepCond_def (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) (i : ℕ) :
    pgmStepCond Q f d Ψ L ε x i =
      (f (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x) ≤
        f x + fderiv ℝ f x (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x - x) +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ i * L) *
            ‖bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x - x‖ ^ 2 + ε / 2) := by rfl

/-- Smallest line-search exponent `i_k` satisfying `pgmStepCond` at `(L, x)`, returning `0` if
none exists. -/
noncomputable def pgmStepIndex (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) : ℕ :=
  @dite ℕ (∃ i : ℕ, pgmStepCond Q f d Ψ L ε x i) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».pgmStepIndex`. -/
theorem pgmStepIndex_def (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) :
    pgmStepIndex Q f d Ψ L ε x =
      @dite ℕ (∃ i : ℕ, pgmStepCond Q f d Ψ L ε x i) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- If some index satisfies `pgmStepCond`, then `pgmStepIndex` satisfies `pgmStepCond`. -/
theorem pgmStepCond_pgmStepIndex_of_exists {Q : Set E} {f d Ψ : E → ℝ} {L ε : ℝ} {x : E}
    (h : ∃ i : ℕ, pgmStepCond Q f d Ψ L ε x i) :
    pgmStepCond Q f d Ψ L ε x (pgmStepIndex Q f d Ψ L ε x) := by
  rw [pgmStepIndex_def, dite_eq_left h]
  exact @Nat.find_spec _ (Classical.decPred _) h

/-- Any index strictly below `pgmStepIndex` fails `pgmStepCond`. -/
theorem not_pgmStepCond_of_lt_pgmStepIndex {Q : Set E} {f d Ψ : E → ℝ} {L ε : ℝ} {x : E}
    (h : ∃ i : ℕ, pgmStepCond Q f d Ψ L ε x i) {j : ℕ}
    (hj : j < pgmStepIndex Q f d Ψ L ε x) :
    ¬ pgmStepCond Q f d Ψ L ε x j := by
  rw [pgmStepIndex_def, dite_eq_left h] at hj
  exact @Nat.find_min _ (Classical.decPred _) h j hj

/-- Pure `Nat`-recursive iterate and Lipschitz-estimate sequence `(x_k, L_k)` of PGM
(`met-PGM`). -/
noncomputable def pgmSeq (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) : ℕ → E × ℝ
  | 0 => (x₀, L₀)
  | k + 1 =>
    let prev := pgmSeq Q f d Ψ ε x₀ L₀ k
    let M := (2 : ℝ) ^ pgmStepIndex Q f d Ψ prev.2 ε prev.1 * prev.2
    (bregmanMap Q f d Ψ M prev.1, (1 / 2 : ℝ) * M)

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».pgmSeq`. -/
@[simp, grind =]
theorem pgmSeq_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    pgmSeq Q f d Ψ ε x₀ L₀ 0 = (x₀, L₀) := by rfl

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».pgmSeq`. -/
theorem pgmSeq_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmSeq Q f d Ψ ε x₀ L₀ (k + 1) =
      (bregmanMap Q f d Ψ
          ((2 : ℝ) ^ pgmStepIndex Q f d Ψ (pgmSeq Q f d Ψ ε x₀ L₀ k).2 ε
              (pgmSeq Q f d Ψ ε x₀ L₀ k).1 *
            (pgmSeq Q f d Ψ ε x₀ L₀ k).2)
          (pgmSeq Q f d Ψ ε x₀ L₀ k).1,
        (1 / 2 : ℝ) *
          ((2 : ℝ) ^ pgmStepIndex Q f d Ψ (pgmSeq Q f d Ψ ε x₀ L₀ k).2 ε
              (pgmSeq Q f d Ψ ε x₀ L₀ k).1 *
            (pgmSeq Q f d Ψ ε x₀ L₀ k).2)) := by rfl

/-- `k`-th iterate `x_k` of PGM (`met-PGM`). -/
noncomputable def pgmPoint (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  (pgmSeq Q f d Ψ ε x₀ L₀ k).1

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».pgmPoint`. -/
theorem pgmPoint_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmPoint Q f d Ψ ε x₀ L₀ k = (pgmSeq Q f d Ψ ε x₀ L₀ k).1 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».pgmPoint`. -/
@[simp, grind =]
theorem pgmPoint_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    pgmPoint Q f d Ψ ε x₀ L₀ 0 = x₀ := by rfl

/-- `k`-th local curvature estimate `L_k` of PGM (`met-PGM`). -/
noncomputable def pgmLip (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (pgmSeq Q f d Ψ ε x₀ L₀ k).2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».pgmLip`. -/
theorem pgmLip_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmLip Q f d Ψ ε x₀ L₀ k = (pgmSeq Q f d Ψ ε x₀ L₀ k).2 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».pgmLip`. -/
@[simp, grind =]
theorem pgmLip_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    pgmLip Q f d Ψ ε x₀ L₀ 0 = L₀ := by rfl

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».pgmPoint`. -/
theorem pgmPoint_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmPoint Q f d Ψ ε x₀ L₀ (k + 1) =
      bregmanMap Q f d Ψ
        ((2 : ℝ) ^ pgmStepIndex Q f d Ψ (pgmLip Q f d Ψ ε x₀ L₀ k) ε
            (pgmPoint Q f d Ψ ε x₀ L₀ k) * pgmLip Q f d Ψ ε x₀ L₀ k)
        (pgmPoint Q f d Ψ ε x₀ L₀ k) := by
  rw [pgmPoint_def, pgmSeq_succ, pgmPoint_def, pgmLip_def]

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».pgmLip`. -/
theorem pgmLip_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmLip Q f d Ψ ε x₀ L₀ (k + 1) =
      (1 / 2 : ℝ) *
        ((2 : ℝ) ^ pgmStepIndex Q f d Ψ (pgmLip Q f d Ψ ε x₀ L₀ k) ε
            (pgmPoint Q f d Ψ ε x₀ L₀ k) * pgmLip Q f d Ψ ε x₀ L₀ k) := by
  rw [pgmLip_def, pgmSeq_succ, pgmPoint_def, pgmLip_def]

/-- Relation `2 * L_{k+1} = 2^{i_k} * L_k` along the PGM trajectory. -/
theorem two_mul_pgmLip_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    2 * pgmLip Q f d Ψ ε x₀ L₀ (k + 1) =
      (2 : ℝ) ^ pgmStepIndex Q f d Ψ (pgmLip Q f d Ψ ε x₀ L₀ k) ε
          (pgmPoint Q f d Ψ ε x₀ L₀ k) * pgmLip Q f d Ψ ε x₀ L₀ k := by
  rw [pgmLip_succ]; ring

/-- Expression `x_{k+1} = B_{2 * L_{k+1}}(x_k)` along the PGM trajectory. -/
theorem pgmPoint_succ_eq_bregmanMap (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) :
    pgmPoint Q f d Ψ ε x₀ L₀ (k + 1) =
      bregmanMap Q f d Ψ (2 * pgmLip Q f d Ψ ε x₀ L₀ (k + 1)) (pgmPoint Q f d Ψ ε x₀ L₀ k) := by
  rw [pgmPoint_succ, two_mul_pgmLip_succ]

/-- Cumulative inverse step-size weight $S_k = \sum_{i=0}^k L_{i+1}^{-1}$ for PGM. -/
noncomputable def pgmWeightSum (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), 1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».pgmWeightSum`. -/
theorem pgmWeightSum_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmWeightSum Q f d Ψ ε x₀ L₀ k =
      ∑ i ∈ Finset.range (k + 1), 1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1) := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».pgmWeightSum`. -/
@[simp, grind =]
theorem pgmWeightSum_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    pgmWeightSum Q f d Ψ ε x₀ L₀ 0 = 1 / pgmLip Q f d Ψ ε x₀ L₀ 1 := by
  simp [pgmWeightSum_def]

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».pgmWeightSum`. -/
theorem pgmWeightSum_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmWeightSum Q f d Ψ ε x₀ L₀ (k + 1) =
      pgmWeightSum Q f d Ψ ε x₀ L₀ k + 1 / pgmLip Q f d Ψ ε x₀ L₀ (k + 2) := by
  rw [pgmWeightSum_def, pgmWeightSum_def, Finset.sum_range_succ]

/-- Repaired weighted average composite objective
$\tilde{f}_k^* = S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} (f(x_{i+1}) + \Psi(x_{i+1}))$ for PGM. -/
noncomputable def pgmAvgObj (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) : ℝ :=
  (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ k) *
    ∑ i ∈ Finset.range (k + 1),
      (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
        (f (pgmPoint Q f d Ψ ε x₀ L₀ (i + 1)) + Ψ (pgmPoint Q f d Ψ ε x₀ L₀ (i + 1)))

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».pgmAvgObj`. -/
theorem pgmAvgObj_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    pgmAvgObj Q f d Ψ ε x₀ L₀ k =
      (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ k) *
        ∑ i ∈ Finset.range (k + 1),
          (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
            (f (pgmPoint Q f d Ψ ε x₀ L₀ (i + 1)) +
              Ψ (pgmPoint Q f d Ψ ε x₀ L₀ (i + 1))) := by rfl

end PGMDef

section PGMConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any `L > 0` and any bound `B : ℝ`, there exists `i : ℕ` with `B ≤ 2 ^ i * L`. -/
theorem exists_nat_two_pow_mul_ge {L : ℝ} (hL : 0 < L) (B : ℝ) :
    ∃ i : ℕ, B ≤ (2 : ℝ) ^ i * L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / L)
  refine ⟨n, ((div_lt_iff₀ hL).mp hn).le.trans (mul_le_mul_of_nonneg_right ?_ hL.le)⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- Strict positivity of every local curvature estimate `pgmLip ... k` from `0 < L₀`. -/
theorem pgmLip_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (k : ℕ) : 0 < pgmLip Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero => simpa only [pgmLip_zero] using hL₀
  | succ k ih => rw [pgmLip_succ]; positivity

/-- Positivity of `pgmWeightSum Q f d Ψ ε x₀ L₀ k` for all `k` from `0 < L₀`. -/
theorem pgmWeightSum_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (k : ℕ) : 0 < pgmWeightSum Q f d Ψ ε x₀ L₀ k := by
  rw [pgmWeightSum_def]
  exact Finset.sum_pos (fun i _ ↦ div_pos one_pos (pgmLip_pos hL₀ (i + 1)))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Termination of the PGM line search at any point `x : E` and `L > 0`. -/
theorem exists_pgmStepCond {Q : Set E} {f d Ψ : E → ℝ} (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (x : E) :
    ∃ i : ℕ, pgmStepCond Q f d Ψ L ε x i := by
  obtain ⟨i, hi⟩ := exists_nat_two_pow_mul_ge hL (curvatureScaleBound f ε)
  exact ⟨i, by
    rw [pgmStepCond_def]
    exact apply_le_add_fderiv_curvatureScaleBound hdom hconv hε hi x _⟩

/-- Upper bound `2^{i} * L ≤ 2 * curvatureScaleBound f ε` for the accepted PGM trial step. -/
theorem two_pow_pgmStepIndex_mul_le {Q : Set E} {f d Ψ : E → ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hL_le : L ≤ curvatureScaleBound f ε) (x : E) :
    (2 : ℝ) ^ pgmStepIndex Q f d Ψ L ε x * L ≤ 2 * curvatureScaleBound f ε := by
  have hex := exists_pgmStepCond (Q := Q) (d := d) (Ψ := Ψ) hdom hconv hε hL x
  set idx := pgmStepIndex Q f d Ψ L ε x
  cases hidx : idx with
  | zero =>
    have hγ_nn := curvatureScaleBound_nonneg f hε.le
    rw [pow_zero, one_mul]; linarith
  | succ j =>
    have hj_lt : j < pgmStepIndex Q f d Ψ L ε x := by dsimp only [idx] at hidx; omega
    have hnot := not_pgmStepCond_of_lt_pgmStepIndex hex hj_lt
    have hlt : (2 : ℝ) ^ j * L < curvatureScaleBound f ε := by
      by_contra hge
      push Not at hge
      exact hnot (by
        rw [pgmStepCond_def]
        exact apply_le_add_fderiv_curvatureScaleBound hdom hconv hε hge x _)
    rw [pow_succ']; linarith

/-- Uniform upper bound `pgmLip ... k ≤ curvatureScaleBound f ε` (`th-PGM`). -/
theorem pgmLip_le_curvatureScaleBound {Q : Set E} {f d Ψ : E → ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hε : 0 < ε) (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (k : ℕ) :
    pgmLip Q f d Ψ ε x₀ L₀ k ≤ curvatureScaleBound f ε := by
  induction k with
  | zero => simpa only [pgmLip_zero] using hL₀_le
  | succ k ih =>
    rw [pgmLip_succ]
    linarith [two_pow_pgmStepIndex_mul_le (Q := Q) (d := d) (Ψ := Ψ) hdom hconv hε
      (pgmLip_pos hL₀ k) ih (pgmPoint Q f d Ψ ε x₀ L₀ k)]

/-- Bound `2 * L_{k+1} ≤ 2 * curvatureScaleBound f ε` (`eq-Bound2L`). -/
theorem two_mul_pgmLip_succ_le {Q : Set E} {f d Ψ : E → ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hε : 0 < ε) (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (k : ℕ) :
    2 * pgmLip Q f d Ψ ε x₀ L₀ (k + 1) ≤ 2 * curvatureScaleBound f ε := by
  linarith [pgmLip_le_curvatureScaleBound (Q := Q) (d := d) (Ψ := Ψ) (x₀ := x₀) hdom hconv hε
    hL₀ hL₀_le (k + 1)]

/-- Lower bound `((k : ℝ) + 1) / curvatureScaleBound f ε ≤ pgmWeightSum ... k`. -/
theorem div_curvatureScaleBound_le_pgmWeightSum {Q : Set E} {f d Ψ : E → ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hε : 0 < ε) (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (k : ℕ) :
    ((k : ℝ) + 1) / curvatureScaleBound f ε ≤ pgmWeightSum Q f d Ψ ε x₀ L₀ k := by
  rw [pgmWeightSum_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) ↦
    one_div_le_one_div_of_le (pgmLip_pos hL₀ (i + 1))
      (pgmLip_le_curvatureScaleBound (Q := Q) (d := d) (Ψ := Ψ) (x₀ := x₀) hdom hconv hε hL₀
        hL₀_le (i + 1))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith [show ((k : ℝ) + 1) / curvatureScaleBound f ε =
    ((k : ℝ) + 1) * (1 / curvatureScaleBound f ε) by ring]

/-- Domain feasibility `pgmPoint Q f d Ψ ε x₀ L₀ k ∈ Q` for all `k : ℕ`. -/
theorem pgmPoint_mem {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ Q) (hL₀ : 0 < L₀) (k : ℕ) :
    pgmPoint Q f d Ψ ε x₀ L₀ k ∈ Q := by
  cases k with
  | zero => simpa only [pgmPoint_zero] using hx₀
  | succ k =>
    rw [pgmPoint_succ_eq_bregmanMap]
    exact bregmanMap_mem hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv hΨ_lsc
      (mul_pos zero_lt_two (pgmLip_pos hL₀ (k + 1))) _

/-- One-step PGM descent inequality for any comparison point `y ∈ Q` (`th-PGM`). -/
theorem pgm_step_descent {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q)
    {y : E} (hy : y ∈ Q) (k : ℕ) :
    (1 / (2 * pgmLip Q f d Ψ ε x₀ L₀ (k + 1))) *
          (f (pgmPoint Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (pgmPoint Q f d Ψ ε x₀ L₀ (k + 1))) +
        bregmanDivergence d y (pgmPoint Q f d Ψ ε x₀ L₀ (k + 1)) ≤
      (1 / (2 * pgmLip Q f d Ψ ε x₀ L₀ (k + 1))) *
          (f (pgmPoint Q f d Ψ ε x₀ L₀ k) +
            fderiv ℝ f (pgmPoint Q f d Ψ ε x₀ L₀ k) (y - pgmPoint Q f d Ψ ε x₀ L₀ k) +
            Ψ y + ε / 2) +
        bregmanDivergence d y (pgmPoint Q f d Ψ ε x₀ L₀ k) := by
  set xk := pgmPoint Q f d Ψ ε x₀ L₀ k
  set xNext := pgmPoint Q f d Ψ ε x₀ L₀ (k + 1)
  set Lk := pgmLip Q f d Ψ ε x₀ L₀ k
  set M : ℝ := 2 * pgmLip Q f d Ψ ε x₀ L₀ (k + 1)
  have hM_pos : 0 < M := mul_pos zero_lt_two (pgmLip_pos hL₀ (k + 1))
  have hxk_mem : xk ∈ Q := pgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hx₀ hL₀ k
  have hxNext_mem : xNext ∈ Q :=
    pgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hx₀ hL₀ (k + 1)
  have hxNext_eq : xNext = bregmanMap Q f d Ψ M xk :=
    pgmPoint_succ_eq_bregmanMap Q f d Ψ ε x₀ L₀ k
  have hmin := bregmanMapVal_add_mul_bregmanDivergence_le hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one
    hd_diff hΨ_conv hΨ_lsc (f := f) hM_pos xk y hy
  rw [← hxNext_eq, bregmanMapVal_def, ← hxNext_eq, bregmanMapObj_def, bregmanMapObj_def] at hmin
  have hbg := half_norm_sq_le_bregmanDivergence hd_sc hxk_mem hxNext_mem (hd_diff xk hxk_mem)
  have hM_bg : (1 / 2 : ℝ) * M * ‖xNext - xk‖ ^ 2 ≤ M * bregmanDivergence d xNext xk := by
    linarith [mul_le_mul_of_nonneg_left hbg hM_pos.le]
  have hLk_pos : 0 < Lk := pgmLip_pos hL₀ k
  have hcond := pgmStepCond_pgmStepIndex_of_exists
    (exists_pgmStepCond (Q := Q) (d := d) (Ψ := Ψ) hdom hconv hε hLk_pos xk)
  rw [pgmStepCond_def, (two_mul_pgmLip_succ Q f d Ψ ε x₀ L₀ k).symm, ← hxNext_eq] at hcond
  have hdiv := mul_le_mul_of_nonneg_left (by linarith :
      f xNext + Ψ xNext + M * bregmanDivergence d y xNext ≤
        f xk + fderiv ℝ f xk (y - xk) + M * bregmanDivergence d y xk + Ψ y + ε / 2)
    (one_div_nonneg.mpr hM_pos.le)
  have hlhs_eq : (1 / M) * (f xNext + Ψ xNext + M * bregmanDivergence d y xNext) =
      (1 / M) * (f xNext + Ψ xNext) + bregmanDivergence d y xNext := by field_simp [hM_pos.ne']
  have hrhs_eq :
      (1 / M) * (f xk + fderiv ℝ f xk (y - xk) + M * bregmanDivergence d y xk + Ψ y + ε / 2) =
        (1 / M) * (f xk + fderiv ℝ f xk (y - xk) + Ψ y + ε / 2) +
          bregmanDivergence d y xk := by field_simp [hM_pos.ne']; ring
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- Corrected PGM weighted rate bound (`eq-RatePGM`, `SelfGMArXiv.tex:1116, 1172`). -/
theorem pgm_rate_bound {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q)
    {y : E} (hy : y ∈ Q) (k : ℕ) :
    pgmAvgObj Q f d Ψ ε x₀ L₀ k ≤
      (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ k) *
          (∑ i ∈ Finset.range (k + 1),
            (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
              (f (pgmPoint Q f d Ψ ε x₀ L₀ i) +
                fderiv ℝ f (pgmPoint Q f d Ψ ε x₀ L₀ i)
                  (y - pgmPoint Q f d Ψ ε x₀ L₀ i))) +
        Ψ y + ε / 2 +
        (2 / pgmWeightSum Q f d Ψ ε x₀ L₀ k) * bregmanDivergence d y x₀ := by
  let x := pgmPoint Q f d Ψ ε x₀ L₀
  let L := pgmLip Q f d Ψ ε x₀ L₀
  have htele :
      ∑ i ∈ Finset.range (k + 1), (1 / (2 * L (i + 1))) * (f (x (i + 1)) + Ψ (x (i + 1))) +
          bregmanDivergence d y (x (k + 1)) ≤
        ∑ i ∈ Finset.range (k + 1),
            (1 / (2 * L (i + 1))) * (f (x i) + fderiv ℝ f (x i) (y - x i) + Ψ y + ε / 2) +
          bregmanDivergence d y x₀ := by
    induction k with
    | zero =>
      simpa only [zero_add, Finset.sum_range_one, x, L, pgmPoint_zero] using
        pgm_step_descent hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hx₀ hy 0
    | succ k ih =>
      have hstep := pgm_step_descent hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hx₀
        hy (k + 1)
      rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1)]
      linarith
  have hbg_nn : 0 ≤ bregmanDivergence d y (x (k + 1)) :=
    bregmanDivergence_nonneg_of_strongConvex hd_sc
      (pgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hx₀ hL₀ (k + 1)) hy
      (hd_diff _ (pgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hx₀ hL₀ (k + 1)))
  have hsum_le :
      ∑ i ∈ Finset.range (k + 1), (1 / (2 * L (i + 1))) * (f (x (i + 1)) + Ψ (x (i + 1))) ≤
        ∑ i ∈ Finset.range (k + 1),
            (1 / (2 * L (i + 1))) * (f (x i) + fderiv ℝ f (x i) (y - x i) + Ψ y + ε / 2) +
          bregmanDivergence d y x₀ := by linarith
  have hlhs_half :
      ∑ i ∈ Finset.range (k + 1), (1 / (2 * L (i + 1))) * (f (x (i + 1)) + Ψ (x (i + 1))) =
        (1 / 2 : ℝ) *
          ∑ i ∈ Finset.range (k + 1), (1 / L (i + 1)) * (f (x (i + 1)) + Ψ (x (i + 1))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hrhs_half :
      ∑ i ∈ Finset.range (k + 1),
          (1 / (2 * L (i + 1))) * (f (x i) + fderiv ℝ f (x i) (y - x i) + Ψ y + ε / 2) =
        (1 / 2 : ℝ) *
            ∑ i ∈ Finset.range (k + 1), (1 / L (i + 1)) * (f (x i) + fderiv ℝ f (x i) (y - x i)) +
          ((1 / 2 : ℝ) * pgmWeightSum Q f d Ψ ε x₀ L₀ k) * (Ψ y + ε / 2) := by
    rw [pgmWeightSum_def, Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hlhs_half, hrhs_half] at hsum_le
  set S := pgmWeightSum Q f d Ψ ε x₀ L₀ k
  have hS_pos : 0 < S := pgmWeightSum_pos hL₀ k
  have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_two hS_pos.le)
  have h2S_lhs :
      (2 / S) * ((1 / 2 : ℝ) *
          ∑ i ∈ Finset.range (k + 1), (1 / L (i + 1)) * (f (x (i + 1)) + Ψ (x (i + 1)))) =
        pgmAvgObj Q f d Ψ ε x₀ L₀ k := by
    rw [pgmAvgObj_def]; change (2 / S) * _ = (1 / S) * _; field_simp [hS_pos.ne']; rfl
  have h2S_rhs :
      (2 / S) *
          ((1 / 2 : ℝ) * ∑ i ∈ Finset.range (k + 1),
              (1 / L (i + 1)) * (f (x i) + fderiv ℝ f (x i) (y - x i)) +
            ((1 / 2 : ℝ) * S) * (Ψ y + ε / 2) + bregmanDivergence d y x₀) =
        (1 / S) * ∑ i ∈ Finset.range (k + 1),
            (1 / L (i + 1)) * (f (x i) + fderiv ℝ f (x i) (y - x i)) +
          Ψ y + ε / 2 + (2 / S) * bregmanDivergence d y x₀ := by
    field_simp [hS_pos.ne']; ring
  rwa [h2S_lhs, h2S_rhs] at hmul

/-- **Main convergence theorem for the Universal Primal Gradient Method** (`th-PGM`,
`SelfGMArXiv.tex:1112–1120`): for any comparison point `xStar ∈ Q` and every `k : ℕ`,
`pgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤ ε / 2 + (2 / (k + 1)) * γ_f(ε) * β`. -/
theorem pgm_convergence {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) (k : ℕ) :
    pgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤
      ε / 2 + (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀ := by
  let x := pgmPoint Q f d Ψ ε x₀ L₀
  let L := pgmLip Q f d Ψ ε x₀ L₀
  have hrate := pgm_rate_bound hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hx₀
    hxStar k
  have hf_diff := differentiable_of_convexOn_of_hasGlobalCurvatureDom hconv hdom
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hf_diff z).hasFDerivAt.hasFDerivWithinAt)).mp hconv
  have hsum_le :
      ∑ i ∈ Finset.range (k + 1), (1 / L (i + 1)) * (f (x i) + fderiv ℝ f (x i) (xStar - x i)) ≤
        pgmWeightSum Q f d Ψ ε x₀ L₀ k * f xStar := by
    rw [pgmWeightSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (htan xStar (mem_univ _) (x i) (mem_univ _))
      (one_div_nonneg.mpr (pgmLip_pos hL₀ (i + 1)).le)
  set S := pgmWeightSum Q f d Ψ ε x₀ L₀ k
  have hS_pos : 0 < S := pgmWeightSum_pos hL₀ k
  have hlin : (1 / S) * ∑ i ∈ Finset.range (k + 1),
      (1 / L (i + 1)) * (f (x i) + fderiv ℝ f (x i) (xStar - x i)) ≤ f xStar := by
    calc (1 / S) * _ ≤ (1 / S) * (S * f xStar) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hS_pos.le)
      _ = f xStar := by field_simp [hS_pos.ne']
  have hγ_pos : 0 < curvatureScaleBound f ε := hL₀.trans_le hL₀_le
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hS_lb := div_curvatureScaleBound_le_pgmWeightSum (Q := Q) (d := d) (Ψ := Ψ) (x₀ := x₀)
    hdom hconv hε hL₀ hL₀_le k
  have h2S_le : 2 / S ≤ (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε := by
    have hdiv := div_le_div_of_nonneg_left zero_le_two (div_pos hk_pos hγ_pos) hS_lb
    exact hdiv.trans_eq (by field_simp [hγ_pos.ne', hk_pos.ne'])
  have hdiv_le := mul_le_mul_of_nonneg_right h2S_le
    (bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀))
  linarith

end FiniteDim

end PGMConvergence

section PGMComplexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Algebraic identity `(4 / ε) * γ_f(ε) * D = 4 * D / s_f(ε / 2)^2` (`eq-CGComp1`). -/
theorem complexity_scale_mul_eq_div_sq (f : E → ℝ) {ε : ℝ} (hε : ε ≠ 0) (D : ℝ) :
    (4 / ε) * curvatureScaleBound f ε * D = 4 * D / complexityGauge f (ε / 2) ^ 2 := by
  rw [curvatureScaleBound_def]; field_simp [hε]

/-- Generic deduction of `val - opt ≤ ε` from the universal `O(γ_f(ε) * β / (k + 1))` rate bound
and the inverse iteration complexity condition (`eq-CGComp1`). -/
theorem sub_le_of_optimal_rate_of_inverse_complexity {f d : E → ℝ} {x₀ xStar : E}
    {ε D val opt : ℝ} {k : ℕ} (hε : 0 < ε) (hγ : 0 < curvatureScaleBound f ε)
    (hD : bregmanDivergence d xStar x₀ ≤ D)
    (hstep : 4 * D / complexityGauge f (ε / 2) ^ 2 ≤ (k : ℝ) + 1)
    (hrate : val - opt ≤
      ε / 2 + (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀) :
    val - opt ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep' : (4 / ε) * curvatureScaleBound f ε * D ≤ (k : ℝ) + 1 := by
    rwa [complexity_scale_mul_eq_div_sq f hε.ne' D]
  have hmul := mul_le_mul_of_nonneg_left hstep'
    (div_nonneg hε.le (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1)))
  have hlhs :
      (ε / (2 * ((k : ℝ) + 1))) * ((4 / ε) * curvatureScaleBound f ε * D) =
        (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε * D := by
    field_simp [hε.ne', hk_pos.ne']; ring
  have hrhs : (ε / (2 * ((k : ℝ) + 1))) * ((k : ℝ) + 1) = ε / 2 := by
    field_simp [hk_pos.ne']
  rw [hlhs, hrhs] at hmul
  have hmono :
      (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀ ≤
        (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε * D :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  linarith

/-- Generic deduction of `val - opt ≤ ε` from the universal `O(γ_f(ε) * β / k)` rate bound and
the direct iteration complexity condition (`eq-CGComp2`). -/
theorem sub_le_of_optimal_rate_of_direct_complexity {f d : E → ℝ} {x₀ xStar : E}
    {ε D val opt : ℝ} {k : ℕ} (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hε : 0 < ε) (hγ : 0 < curvatureScaleBound f ε) (hD_nn : 0 ≤ D)
    (hD : bregmanDivergence d xStar x₀ ≤ D) (hk : 1 ≤ k)
    (hdir : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / (k : ℝ))) ≤ ε)
    (hrate : val - opt ≤
      ε / 2 + (2 / (k : ℝ)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀) :
    val - opt ≤ ε := by
  have hne := exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound hε hγ
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [show 2 * Real.sqrt (D / (k : ℝ)) = (2 * Real.sqrt D) / Real.sqrt (k : ℝ) by
    rw [Real.sqrt_div hD_nn, mul_div_assoc]] at hdir
  have hinv := (div_complexityGauge_sq_le_iff hdom hconv hne hk_ge hε
    (mul_nonneg zero_le_two (Real.sqrt_nonneg D))).mpr hdir
  rw [show (2 * Real.sqrt D) ^ 2 = 4 * D by rw [mul_pow, Real.sq_sqrt hD_nn]; norm_num] at hinv
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk
  rw [← hk_cast] at hinv hrate
  exact sub_le_of_optimal_rate_of_inverse_complexity hε hγ hD hinv hrate

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- **Inverse complexity bound for PGM** (`eq-CGComp1`, `SelfGMArXiv.tex:1179–1184`). -/
theorem pgm_inverse_complexity {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) {D : ℝ} (hD : bregmanDivergence d xStar x₀ ≤ D) {k : ℕ}
    (hk : 4 * D / complexityGauge f (ε / 2) ^ 2 ≤ (k : ℝ) + 1) :
    pgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤ ε :=
  sub_le_of_optimal_rate_of_inverse_complexity hε (hL₀.trans_le hL₀_le) hD hk
    (pgm_convergence hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hL₀_le hx₀
      hxStar k)

/-- **Direct complexity bound for PGM** (`eq-CGComp2`, `SelfGMArXiv.tex:1188–1192`). -/
theorem pgm_direct_complexity {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) {D : ℝ} (hD : bregmanDivergence d xStar x₀ ≤ D)
    {k : ℕ} (hk : 1 ≤ k)
    (hdir : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / (k : ℝ))) ≤ ε) :
    pgmAvgObj Q f d Ψ ε x₀ L₀ (k - 1) - (f xStar + Ψ xStar) ≤ ε := by
  have hD_nn : 0 ≤ D :=
    (bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD
  have hrate := pgm_convergence hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hL₀_le
    hx₀ hxStar (k - 1)
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  rw [hk_cast] at hrate
  exact sub_le_of_optimal_rate_of_direct_complexity hdom hconv hε (hL₀.trans_le hL₀_le) hD_nn hD
    hk hdir hrate

/-- `(k + 1)`-indexed direct complexity bound for PGM (`eq-CGComp2`). -/
theorem pgm_direct_complexity_succ {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) {D : ℝ} (hD : bregmanDivergence d xStar x₀ ≤ D) (k : ℕ)
    (hdir : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / ((k : ℝ) + 1))) ≤ ε) :
    pgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤ ε := by
  have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have hdir' : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / ((k + 1 : ℕ) : ℝ))) ≤ ε := by
    rwa [hk_cast]
  simpa only [Nat.succ_sub_one] using
    pgm_direct_complexity hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hL₀_le hx₀
      hxStar hD (Nat.succ_pos k) hdir'

end FiniteDim

end PGMComplexity

section Witness

/-- **Non-vacuity witness for PGM (`th-PGM`)**: on `ℝ` with `Q = Set.univ`,
`f x = (1 / 2) * ‖x‖ ^ 2`, `d x = (1 / 2) * ‖x‖ ^ 2`, `Ψ = 0`, `ε = 1`, `L₀ = 1 / 2`, `x₀ = 1`,
and `xStar = 0`, all hypotheses of `pgm_convergence` hold. -/
theorem exists_pgm_witness (k : ℕ) :
    let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    pgmAvgObj Set.univ f f (fun _ ↦ 0) 1 1 (1 / 2) k - (f 0 + 0) ≤
      1 / 2 + 1 / ((k : ℝ) + 1) := by
  let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hd_sc : StrongConvexOn (Set.univ : Set ℝ) 1 f := strongConvexOn_half_norm_sq convex_univ
  have hd_diff : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ f z := fun z _ ↦
    (hasFDerivAt_half_norm_sq z).differentiableAt
  have hdom : HasGlobalCurvatureDom f Set.univ := hasGlobalCurvatureDom_half_norm_sq
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f Set.univ t₀ :=
    ⟨1, by rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num⟩
  have hs : complexityGauge f (1 / 2 : ℝ) = 1 := by
    refine complexityGauge_eq hdom hconv hne zero_le_one ?_
    rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num
  have hγ : curvatureScaleBound f 1 = 1 := by rw [curvatureScaleBound_def, hs]; norm_num
  have hconv_bound := pgm_convergence isClosed_univ hd_sc hd_diff (convexOn_const 0 convex_univ)
    continuousOn_const.lowerSemicontinuousOn hdom hconv zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hγ]; norm_num : (1 / 2 : ℝ) ≤ curvatureScaleBound f 1)
    (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) k
  have hbreg : bregmanDivergence f 0 1 = 1 / 2 := by
    rw [bregmanDivergence_half_norm_sq]; norm_num
  have hsimp : (2 : ℝ) / ((k : ℝ) + 1) * 1 * (1 / 2) = 1 / ((k : ℝ) + 1) := by ring
  rw [hγ, hbreg, hsimp] at hconv_bound
  exact hconv_bound

end Witness

end Papers.arxiv_2509_20902
