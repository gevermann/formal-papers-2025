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

public import Papers.arxiv_2509_20902.PrimalUniversalGM

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Universal Dual Gradient Method (DGM)

Formalizes Section 5 (Part 2) of Nesterov's paper on universal gradient methods:
1. Repaired Universal Dual Gradient Method (`met-DGM`, `SelfGMArXiv.tex:1195–1219`) defined by
   pure `Nat` recursion maintaining $(x_k, L_k, \ell_k, c_k, w_k)$, with candidate points
   $y_k = \mathcal{B}_{2^{i_k} L_k}(x_k)$ evaluated at the estimate-sequence minimizer $x_k$.
2. Exact linear-plus-potential representation of the dual estimate sequence $\phi_k(x)$
   (`dgmPhi_eq_linear`), yielding global optimality of $x_k$ on $Q$ (`isMinOn_dgmPhi`) and the
   Bregman estimate-sequence lower bound (`dgmPhi_add_bregmanDivergence_le`, line `1246`).
3. Line-search termination, $L_k \le \gamma_f(\varepsilon)$, inductive rate bound (`eq-RateDGM`),
   optimal convergence rate (`th-DGM`), inverse/direct complexity bounds (`eq-CGComp1`,
   `eq-CGComp2`), and a quadratic non-vacuity witness under standard Lean axioms.

## Source correspondence (`SelfGMArXiv.tex`, `arXiv:2509.20902v1`)

- Section 5 (`\label{sc-UMSimple}`, lines 1194–1273): `\label{met-DGM}`, `\label{th-DGM}`,
  `\label{eq-RateDGM}`, `\label{eq-CGComp1}`, `\label{eq-CGComp2}`.

## Formalization notes

- Repaired `\label{met-DGM}` (`SelfGMArXiv.tex:1210, 1212`, `arXiv:2509.20902v1`): the display
  prints $\mathcal{B}_{2^{i_k} L_k}(x_{k, i_k})$ (which fails at $k = 0$), whereas the proof
  (`1235–1239`, `1255–1257`) evaluates $y_k = \mathcal{B}_{2^{i_k} L_k}(x_k)$ at $x_k$.
- Minor typo in `SelfGMArXiv.tex:1229`: prints $d(x_0, x^*)$ instead of $\beta(x_0, x^*)$.
- Minor typos in `SelfGMArXiv.tex:1235, 1237`: prints $\psi^*_{2^{i_0} L_0}(y_0)$ for
  $\psi^*_{2^{i_0} L_0}(x_0)$ and omits $f(x_0) + \langle \nabla f(x_0), y_0 - x_0 \rangle$ in
  $\phi_1(y_0)$.
-/

public section

open Filter Optimization Set

namespace Papers.arxiv_2509_20902

section DGMDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Line-search acceptance condition for Step 1 of DGM (`met-DGM`, repaired at `x_k`) at trial
index `i : ℕ`. -/
def dgmStepCond (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) (i : ℕ) : Prop :=
  let yPlus := bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x
  f yPlus + Ψ yPlus ≤ bregmanMapVal Q f d Ψ ((2 : ℝ) ^ i * L) x + ε / 2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmStepCond`. -/
theorem dgmStepCond_def (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) (i : ℕ) :
    dgmStepCond Q f d Ψ L ε x i =
      (f (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x) +
          Ψ (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L) x) ≤
        bregmanMapVal Q f d Ψ ((2 : ℝ) ^ i * L) x + ε / 2) := by rfl

/-- Smallest line-search exponent `i_k` satisfying `dgmStepCond` at `(L, x)`, returning `0` if
none exists. -/
noncomputable def dgmStepIndex (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) : ℕ :=
  @dite ℕ (∃ i : ℕ, dgmStepCond Q f d Ψ L ε x i) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmStepIndex`. -/
theorem dgmStepIndex_def (Q : Set E) (f d Ψ : E → ℝ) (L ε : ℝ) (x : E) :
    dgmStepIndex Q f d Ψ L ε x =
      @dite ℕ (∃ i : ℕ, dgmStepCond Q f d Ψ L ε x i) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- If some index satisfies `dgmStepCond`, then `dgmStepIndex` satisfies `dgmStepCond`. -/
theorem dgmStepCond_dgmStepIndex_of_exists {Q : Set E} {f d Ψ : E → ℝ} {L ε : ℝ} {x : E}
    (h : ∃ i : ℕ, dgmStepCond Q f d Ψ L ε x i) :
    dgmStepCond Q f d Ψ L ε x (dgmStepIndex Q f d Ψ L ε x) := by
  rw [dgmStepIndex_def, dite_eq_left h]
  exact @Nat.find_spec _ (Classical.decPred _) h

/-- Any index strictly below `dgmStepIndex` fails `dgmStepCond`. -/
theorem not_dgmStepCond_of_lt_dgmStepIndex {Q : Set E} {f d Ψ : E → ℝ} {L ε : ℝ} {x : E}
    (h : ∃ i : ℕ, dgmStepCond Q f d Ψ L ε x i) {j : ℕ}
    (hj : j < dgmStepIndex Q f d Ψ L ε x) :
    ¬ dgmStepCond Q f d Ψ L ε x j := by
  rw [dgmStepIndex_def, dite_eq_left h] at hj
  exact @Nat.find_min _ (Classical.decPred _) h j hj

/-- Pure `Nat`-recursive state sequence `(x_k, L_k, ℓ_k, c_k, w_k)` of the repaired Universal
Dual Gradient Method (`met-DGM`), where `φ_k(x) = ℓ_k x + d x + w_k * Ψ x + c_k`. -/
noncomputable def dgmSeq (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ℕ → E × ℝ × StrongDual ℝ E × ℝ × ℝ
  | 0 => (x₀, L₀, -fderiv ℝ d x₀, -d x₀ + fderiv ℝ d x₀ x₀, 0)
  | k + 1 =>
    let st := dgmSeq Q f d Ψ ε x₀ L₀ k
    let M := (2 : ℝ) ^ dgmStepIndex Q f d Ψ st.2.1 ε st.1 * st.2.1
    let LNext := (1 / 2 : ℝ) * M
    let α := 1 / (2 * LNext)
    let ℓNext := st.2.2.1 + α • fderiv ℝ f st.1
    let cNext := st.2.2.2.1 + α * (f st.1 - fderiv ℝ f st.1 st.1)
    let wNext := st.2.2.2.2 + α
    (closedStrongConvexArgmin Q d Ψ ℓNext wNext 1, LNext, ℓNext, cNext, wNext)

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmSeq`. -/
@[simp, grind =]
theorem dgmSeq_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmSeq Q f d Ψ ε x₀ L₀ 0 = (x₀, L₀, -fderiv ℝ d x₀, -d x₀ + fderiv ℝ d x₀ x₀, 0) := by rfl

/-- `k`-th estimate-sequence minimizer `x_k` of DGM (`met-DGM`). -/
noncomputable def dgmPoint (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  (dgmSeq Q f d Ψ ε x₀ L₀ k).1

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmPoint`. -/
theorem dgmPoint_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmPoint Q f d Ψ ε x₀ L₀ k = (dgmSeq Q f d Ψ ε x₀ L₀ k).1 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmPoint`. -/
@[simp, grind =]
theorem dgmPoint_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmPoint Q f d Ψ ε x₀ L₀ 0 = x₀ := by rfl

/-- `k`-th local curvature estimate `L_k` of DGM (`met-DGM`). -/
noncomputable def dgmLip (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (dgmSeq Q f d Ψ ε x₀ L₀ k).2.1

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmLip`. -/
theorem dgmLip_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmLip Q f d Ψ ε x₀ L₀ k = (dgmSeq Q f d Ψ ε x₀ L₀ k).2.1 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmLip`. -/
@[simp, grind =]
theorem dgmLip_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmLip Q f d Ψ ε x₀ L₀ 0 = L₀ := by rfl

/-- `k`-th accumulated linear functional `ℓ_k` in `φ_k`. -/
noncomputable def dgmDual (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    StrongDual ℝ E :=
  (dgmSeq Q f d Ψ ε x₀ L₀ k).2.2.1

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmDual`. -/
theorem dgmDual_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmDual Q f d Ψ ε x₀ L₀ k = (dgmSeq Q f d Ψ ε x₀ L₀ k).2.2.1 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmDual`. -/
@[simp, grind =]
theorem dgmDual_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmDual Q f d Ψ ε x₀ L₀ 0 = -fderiv ℝ d x₀ := by rfl

/-- `k`-th accumulated scalar offset `c_k` in `φ_k`. -/
noncomputable def dgmConst (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (dgmSeq Q f d Ψ ε x₀ L₀ k).2.2.2.1

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmConst`. -/
theorem dgmConst_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmConst Q f d Ψ ε x₀ L₀ k = (dgmSeq Q f d Ψ ε x₀ L₀ k).2.2.2.1 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmConst`. -/
@[simp, grind =]
theorem dgmConst_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmConst Q f d Ψ ε x₀ L₀ 0 = -d x₀ + fderiv ℝ d x₀ x₀ := by rfl

/-- `k`-th accumulated composite weight `w_k` in `φ_k`. -/
noncomputable def dgmWeight (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (dgmSeq Q f d Ψ ε x₀ L₀ k).2.2.2.2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmWeight`. -/
theorem dgmWeight_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmWeight Q f d Ψ ε x₀ L₀ k = (dgmSeq Q f d Ψ ε x₀ L₀ k).2.2.2.2 := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmWeight`. -/
@[simp, grind =]
theorem dgmWeight_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmWeight Q f d Ψ ε x₀ L₀ 0 = 0 := by rfl

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmLip`. -/
theorem dgmLip_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmLip Q f d Ψ ε x₀ L₀ (k + 1) =
      (1 / 2 : ℝ) *
        ((2 : ℝ) ^ dgmStepIndex Q f d Ψ (dgmLip Q f d Ψ ε x₀ L₀ k) ε
            (dgmPoint Q f d Ψ ε x₀ L₀ k) * dgmLip Q f d Ψ ε x₀ L₀ k) := by rfl

/-- Relation `2 * L_{k+1} = 2^{i_k} * L_k` along the DGM trajectory. -/
theorem two_mul_dgmLip_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    2 * dgmLip Q f d Ψ ε x₀ L₀ (k + 1) =
      (2 : ℝ) ^ dgmStepIndex Q f d Ψ (dgmLip Q f d Ψ ε x₀ L₀ k) ε
          (dgmPoint Q f d Ψ ε x₀ L₀ k) * dgmLip Q f d Ψ ε x₀ L₀ k := by
  rw [dgmLip_succ]; ring

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmDual`. -/
theorem dgmDual_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmDual Q f d Ψ ε x₀ L₀ (k + 1) =
      dgmDual Q f d Ψ ε x₀ L₀ k +
        (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (k + 1))) •
          fderiv ℝ f (dgmPoint Q f d Ψ ε x₀ L₀ k) := by rfl

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmConst`. -/
theorem dgmConst_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmConst Q f d Ψ ε x₀ L₀ (k + 1) =
      dgmConst Q f d Ψ ε x₀ L₀ k +
        (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (k + 1))) *
          (f (dgmPoint Q f d Ψ ε x₀ L₀ k) -
            fderiv ℝ f (dgmPoint Q f d Ψ ε x₀ L₀ k) (dgmPoint Q f d Ψ ε x₀ L₀ k)) := by rfl

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmWeight`. -/
theorem dgmWeight_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmWeight Q f d Ψ ε x₀ L₀ (k + 1) =
      dgmWeight Q f d Ψ ε x₀ L₀ k + 1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (k + 1)) := by rfl

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmPoint`. -/
theorem dgmPoint_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmPoint Q f d Ψ ε x₀ L₀ (k + 1) =
      closedStrongConvexArgmin Q d Ψ
        (dgmDual Q f d Ψ ε x₀ L₀ (k + 1)) (dgmWeight Q f d Ψ ε x₀ L₀ (k + 1)) 1 := by rfl

/-- `k`-th candidate point $y_k = \mathcal{B}_{2^{i_k} L_k}(x_k)$ of DGM (`met-DGM`, repaired at
$x_k$). -/
noncomputable def dgmApprox (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  bregmanMap Q f d Ψ
    ((2 : ℝ) ^ dgmStepIndex Q f d Ψ (dgmLip Q f d Ψ ε x₀ L₀ k) ε
        (dgmPoint Q f d Ψ ε x₀ L₀ k) * dgmLip Q f d Ψ ε x₀ L₀ k)
    (dgmPoint Q f d Ψ ε x₀ L₀ k)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmApprox`. -/
theorem dgmApprox_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmApprox Q f d Ψ ε x₀ L₀ k =
      bregmanMap Q f d Ψ
        ((2 : ℝ) ^ dgmStepIndex Q f d Ψ (dgmLip Q f d Ψ ε x₀ L₀ k) ε
            (dgmPoint Q f d Ψ ε x₀ L₀ k) * dgmLip Q f d Ψ ε x₀ L₀ k)
        (dgmPoint Q f d Ψ ε x₀ L₀ k) := by rfl

/-- Expression `y_k = B_{2 * L_{k+1}}(x_k)` along the DGM trajectory. -/
theorem dgmApprox_eq_bregmanMap (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) :
    dgmApprox Q f d Ψ ε x₀ L₀ k =
      bregmanMap Q f d Ψ (2 * dgmLip Q f d Ψ ε x₀ L₀ (k + 1)) (dgmPoint Q f d Ψ ε x₀ L₀ k) := by
  rw [dgmApprox_def, two_mul_dgmLip_succ]

/-- Cumulative inverse step-size weight $S_k = \sum_{i=0}^k L_{i+1}^{-1}$ for DGM. -/
noncomputable def dgmWeightSum (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), 1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmWeightSum`. -/
theorem dgmWeightSum_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmWeightSum Q f d Ψ ε x₀ L₀ k =
      ∑ i ∈ Finset.range (k + 1), 1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1) := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmWeightSum`. -/
@[simp, grind =]
theorem dgmWeightSum_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    dgmWeightSum Q f d Ψ ε x₀ L₀ 0 = 1 / dgmLip Q f d Ψ ε x₀ L₀ 1 := by
  simp [dgmWeightSum_def]

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmWeightSum`. -/
theorem dgmWeightSum_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmWeightSum Q f d Ψ ε x₀ L₀ (k + 1) =
      dgmWeightSum Q f d Ψ ε x₀ L₀ k + 1 / dgmLip Q f d Ψ ε x₀ L₀ (k + 2) := by
  rw [dgmWeightSum_def, dgmWeightSum_def, Finset.sum_range_succ]

/-- Weighted average composite objective
$\tilde{f}_k^* = S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} (f(y_i) + \Psi(y_i))$ for DGM (`1221`). -/
noncomputable def dgmAvgObj (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) : ℝ :=
  (1 / dgmWeightSum Q f d Ψ ε x₀ L₀ k) *
    ∑ i ∈ Finset.range (k + 1),
      (1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
        (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i))

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmAvgObj`. -/
theorem dgmAvgObj_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmAvgObj Q f d Ψ ε x₀ L₀ k =
      (1 / dgmWeightSum Q f d Ψ ε x₀ L₀ k) *
        ∑ i ∈ Finset.range (k + 1),
          (1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
            (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i)) := by rfl

/-- Dual estimate sequence $\phi_k(x) = \beta_d(x_0, x) + \sum_{j=0}^{k-1} \frac{1}{2 L_{j+1}}
(f(x_j) + \langle Df(x_j), x - x_j \rangle + \Psi(x))$ (`met-DGM`). -/
noncomputable def dgmPhi (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ)
    (x : E) : ℝ :=
  bregmanDivergence d x x₀ +
    ∑ j ∈ Finset.range k,
      (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (j + 1))) *
        (f (dgmPoint Q f d Ψ ε x₀ L₀ j) +
          fderiv ℝ f (dgmPoint Q f d Ψ ε x₀ L₀ j) (x - dgmPoint Q f d Ψ ε x₀ L₀ j) + Ψ x)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmPhi`. -/
theorem dgmPhi_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) (x : E) :
    dgmPhi Q f d Ψ ε x₀ L₀ k x =
      bregmanDivergence d x x₀ +
        ∑ j ∈ Finset.range k,
          (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (j + 1))) *
            (f (dgmPoint Q f d Ψ ε x₀ L₀ j) +
              fderiv ℝ f (dgmPoint Q f d Ψ ε x₀ L₀ j) (x - dgmPoint Q f d Ψ ε x₀ L₀ j) +
              Ψ x) := by rfl

/-- Base case `k = 0` for `Papers.«arxiv-2509.20902».dgmPhi`: `dgmPhi ... 0 x = D_d(x, x₀)`. -/
@[simp, grind =]
theorem dgmPhi_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (x : E) :
    dgmPhi Q f d Ψ ε x₀ L₀ 0 x = bregmanDivergence d x x₀ := by
  simp [dgmPhi_def]

/-- Inductive step `k + 1` for `Papers.«arxiv-2509.20902».dgmPhi`. -/
theorem dgmPhi_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) (x : E) :
    dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) x =
      dgmPhi Q f d Ψ ε x₀ L₀ k x +
        (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (k + 1))) *
          (f (dgmPoint Q f d Ψ ε x₀ L₀ k) +
            fderiv ℝ f (dgmPoint Q f d Ψ ε x₀ L₀ k) (x - dgmPoint Q f d Ψ ε x₀ L₀ k) +
            Ψ x) := by
  rw [dgmPhi_def, dgmPhi_def, Finset.sum_range_succ]; ring

end DGMDef

section DGMIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Accumulated weight identity `w_k = ∑ j ∈ range k, 1 / (2 * L_{j+1})`. -/
theorem dgmWeight_eq_sum (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    dgmWeight Q f d Ψ ε x₀ L₀ k =
      ∑ j ∈ Finset.range k, 1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [dgmWeight_succ, Finset.sum_range_succ, ih]

/-- Relation `w_{k+1} = (1 / 2) * S_k` between `dgmWeight` and `dgmWeightSum`. -/
theorem dgmWeight_succ_eq_half_weightSum (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) :
    dgmWeight Q f d Ψ ε x₀ L₀ (k + 1) = (1 / 2 : ℝ) * dgmWeightSum Q f d Ψ ε x₀ L₀ k := by
  rw [dgmWeight_eq_sum, dgmWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Affine-plus-potential representation of `dgmPhi`**: for every `k : ℕ` and `x : E`,
`dgmPhi ... k x = (dgmDual ... k x + d x + dgmWeight ... k * Ψ x) + dgmConst ... k`. -/
theorem dgmPhi_eq_linear (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ)
    (x : E) :
    dgmPhi Q f d Ψ ε x₀ L₀ k x =
      (dgmDual Q f d Ψ ε x₀ L₀ k x + d x + dgmWeight Q f d Ψ ε x₀ L₀ k * Ψ x) +
        dgmConst Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero =>
    rw [dgmPhi_zero, dgmDual_zero, dgmWeight_zero, dgmConst_zero, bregmanDivergence_def]
    simp only [neg_apply, zero_mul, add_zero, map_sub]; ring
  | succ k ih =>
    rw [dgmPhi_succ, ih, dgmDual_succ, dgmWeight_succ, dgmConst_succ]
    simp only [add_apply, smul_apply, smul_eq_mul, map_sub]; ring

end DGMIdentities

section DGMConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict positivity of every local curvature estimate `dgmLip ... k` from `0 < L₀`. -/
theorem dgmLip_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (k : ℕ) : 0 < dgmLip Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero => simpa only [dgmLip_zero] using hL₀
  | succ k ih => rw [dgmLip_succ]; positivity

/-- Nonnegativity of every accumulated weight `dgmWeight ... k` from `0 < L₀`. -/
theorem dgmWeight_nonneg {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (k : ℕ) : 0 ≤ dgmWeight Q f d Ψ ε x₀ L₀ k := by
  rw [dgmWeight_eq_sum]
  refine Finset.sum_nonneg fun j _ ↦ one_div_nonneg.mpr ?_
  have hL : 0 < dgmLip Q f d Ψ ε x₀ L₀ (j + 1) := dgmLip_pos hL₀ (j + 1)
  linarith

/-- Positivity of `dgmWeightSum Q f d Ψ ε x₀ L₀ k` for all `k` from `0 < L₀`. -/
theorem dgmWeightSum_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (k : ℕ) : 0 < dgmWeightSum Q f d Ψ ε x₀ L₀ k := by
  rw [dgmWeightSum_def]
  exact Finset.sum_pos (fun i _ ↦ div_pos one_pos (dgmLip_pos hL₀ (i + 1)))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Domain feasibility `dgmPoint Q f d Ψ ε x₀ L₀ k ∈ Q` for all `k : ℕ`. -/
theorem dgmPoint_mem {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ Q) (hL₀ : 0 < L₀) (k : ℕ) :
    dgmPoint Q f d Ψ ε x₀ L₀ k ∈ Q := by
  cases k with
  | zero => simpa only [dgmPoint_zero] using hx₀
  | succ k =>
    rw [dgmPoint_succ]
    exact closedStrongConvexArgmin_mem hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv
      hΨ_lsc _ (dgmWeight_nonneg hL₀ (k + 1)) zero_lt_one

/-- Termination of the DGM line search at any point `x ∈ Q` and `L > 0`. -/
theorem exists_dgmStepCond {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) {x : E} (hx : x ∈ Q) :
    ∃ i : ℕ, dgmStepCond Q f d Ψ L ε x i := by
  obtain ⟨i, hi⟩ := exists_nat_two_pow_mul_ge hL (curvatureScaleBound f ε)
  exact ⟨i, by
    rw [dgmStepCond_def]
    exact add_le_bregmanMapVal_add_half hQ_closed ⟨x, hx⟩ hd_sc hd_diff hΨ_conv hΨ_lsc hdom
      hconv hε (mul_pos (pow_pos zero_lt_two i) hL) hi hx⟩

/-- Upper bound `2^{i} * L ≤ 2 * curvatureScaleBound f ε` for the accepted DGM trial step. -/
theorem two_pow_dgmStepIndex_mul_le {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hL_le : L ≤ curvatureScaleBound f ε) {x : E} (hx : x ∈ Q) :
    (2 : ℝ) ^ dgmStepIndex Q f d Ψ L ε x * L ≤ 2 * curvatureScaleBound f ε := by
  have hex := exists_dgmStepCond (f := f) (d := d) (Ψ := Ψ) hQ_closed hd_sc hd_diff hΨ_conv
    hΨ_lsc hdom hconv hε hL hx
  set idx := dgmStepIndex Q f d Ψ L ε x
  cases hidx : idx with
  | zero =>
    have hγ_nn := curvatureScaleBound_nonneg f hε.le
    rw [pow_zero, one_mul]; linarith
  | succ j =>
    have hj_lt : j < dgmStepIndex Q f d Ψ L ε x := by dsimp only [idx] at hidx; omega
    have hnot := not_dgmStepCond_of_lt_dgmStepIndex hex hj_lt
    have hlt : (2 : ℝ) ^ j * L < curvatureScaleBound f ε := by
      by_contra hge
      push Not at hge
      exact hnot (by
        rw [dgmStepCond_def]
        exact add_le_bregmanMapVal_add_half hQ_closed ⟨x, hx⟩ hd_sc hd_diff hΨ_conv hΨ_lsc hdom
          hconv hε (mul_pos (pow_pos zero_lt_two j) hL) hge hx)
    rw [pow_succ']; linarith

/-- Uniform upper bound `dgmLip ... k ≤ curvatureScaleBound f ε` (`th-DGM`). -/
theorem dgmLip_le_curvatureScaleBound {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {ε : ℝ} {x₀ : E}
    {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ curvatureScaleBound f ε)
    (hx₀ : x₀ ∈ Q) (k : ℕ) :
    dgmLip Q f d Ψ ε x₀ L₀ k ≤ curvatureScaleBound f ε := by
  induction k with
  | zero => simpa only [dgmLip_zero] using hL₀_le
  | succ k ih =>
    rw [dgmLip_succ]
    have hLk_pos : 0 < dgmLip Q f d Ψ ε x₀ L₀ k := dgmLip_pos hL₀ k
    have hxk_mem := dgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc (f := f) (ε := ε) hx₀ hL₀ k
    linarith [two_pow_dgmStepIndex_mul_le (f := f) (d := d) (Ψ := Ψ) hQ_closed hd_sc hd_diff
      hΨ_conv hΨ_lsc hdom hconv hε hLk_pos ih hxk_mem]

/-- Lower bound `((k : ℝ) + 1) / curvatureScaleBound f ε ≤ dgmWeightSum ... k`. -/
theorem div_curvatureScaleBound_le_dgmWeightSum {Q : Set E} {f d Ψ : E → ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ((k : ℝ) + 1) / curvatureScaleBound f ε ≤ dgmWeightSum Q f d Ψ ε x₀ L₀ k := by
  rw [dgmWeightSum_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) ↦
    one_div_le_one_div_of_le (dgmLip_pos hL₀ (i + 1))
      (dgmLip_le_curvatureScaleBound (x₀ := x₀) hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv
        hε hL₀ hL₀_le hx₀ (i + 1))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith [show ((k : ℝ) + 1) / curvatureScaleBound f ε =
    ((k : ℝ) + 1) * (1 / curvatureScaleBound f ε) by ring]

/-- Domain feasibility `dgmApprox Q f d Ψ ε x₀ L₀ k ∈ Q` for all `k : ℕ`. -/
theorem dgmApprox_mem {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ Q) (hL₀ : 0 < L₀) (k : ℕ) :
    dgmApprox Q f d Ψ ε x₀ L₀ k ∈ Q := by
  rw [dgmApprox_eq_bregmanMap]
  have hL_pos : 0 < dgmLip Q f d Ψ ε x₀ L₀ (k + 1) := dgmLip_pos hL₀ (k + 1)
  exact bregmanMap_mem hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv hΨ_lsc
    (mul_pos zero_lt_two hL_pos) _

/-- Global optimality of `dgmPoint Q f d Ψ ε x₀ L₀ k` for `dgmPhi Q f d Ψ ε x₀ L₀ k` on `Q` for
every `k : ℕ` (`SelfGMArXiv.tex:1221, 1239`). -/
theorem isMinOn_dgmPhi {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ Q) (hL₀ : 0 < L₀) (k : ℕ) :
    IsMinOn (dgmPhi Q f d Ψ ε x₀ L₀ k) Q (dgmPoint Q f d Ψ ε x₀ L₀ k) := by
  cases k with
  | zero =>
    intro y hy
    change dgmPhi Q f d Ψ ε x₀ L₀ 0 (dgmPoint Q f d Ψ ε x₀ L₀ 0) ≤ dgmPhi Q f d Ψ ε x₀ L₀ 0 y
    rw [dgmPhi_zero, dgmPhi_zero, dgmPoint_zero, bregmanDivergence_self]
    exact bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hy (hd_diff x₀ hx₀)
  | succ k =>
    have hw_nn : 0 ≤ dgmWeight Q f d Ψ ε x₀ L₀ (k + 1) := dgmWeight_nonneg hL₀ (k + 1)
    have hmin := isMinOn_closedStrongConvexArgmin hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff
      hΨ_conv hΨ_lsc (dgmDual Q f d Ψ ε x₀ L₀ (k + 1)) hw_nn zero_lt_one
    intro y hy
    change dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) (dgmPoint Q f d Ψ ε x₀ L₀ (k + 1)) ≤
      dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) y
    have hy' := hmin hy
    change (dgmDual Q f d Ψ ε x₀ L₀ (k + 1))
          (closedStrongConvexArgmin Q d Ψ (dgmDual Q f d Ψ ε x₀ L₀ (k + 1))
            (dgmWeight Q f d Ψ ε x₀ L₀ (k + 1)) 1) +
        1 * d (closedStrongConvexArgmin Q d Ψ (dgmDual Q f d Ψ ε x₀ L₀ (k + 1))
          (dgmWeight Q f d Ψ ε x₀ L₀ (k + 1)) 1) +
        dgmWeight Q f d Ψ ε x₀ L₀ (k + 1) *
          Ψ (closedStrongConvexArgmin Q d Ψ (dgmDual Q f d Ψ ε x₀ L₀ (k + 1))
            (dgmWeight Q f d Ψ ε x₀ L₀ (k + 1)) 1) ≤
      (dgmDual Q f d Ψ ε x₀ L₀ (k + 1)) y + 1 * d y +
        dgmWeight Q f d Ψ ε x₀ L₀ (k + 1) * Ψ y at hy'
    rw [dgmPhi_eq_linear, dgmPhi_eq_linear, dgmPoint_succ]
    linarith

/-- **Estimate-sequence Bregman lower bound** (`SelfGMArXiv.tex:1246`): for all `k : ℕ` and
`y ∈ Q`, `dgmPhi ... k x_k + D_d(y, x_k) ≤ dgmPhi ... k y`. -/
theorem dgmPhi_add_bregmanDivergence_le {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q) {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ Q) (hL₀ : 0 < L₀) (k : ℕ) {y : E} (hy : y ∈ Q) :
    dgmPhi Q f d Ψ ε x₀ L₀ k (dgmPoint Q f d Ψ ε x₀ L₀ k) +
        bregmanDivergence d y (dgmPoint Q f d Ψ ε x₀ L₀ k) ≤
      dgmPhi Q f d Ψ ε x₀ L₀ k y := by
  have hmin_phi :=
    isMinOn_dgmPhi hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc (f := f) (ε := ε) hx₀ hL₀ k
  have hmin_lin :
      IsMinOn (fun z ↦ dgmDual Q f d Ψ ε x₀ L₀ k z + d z + dgmWeight Q f d Ψ ε x₀ L₀ k * Ψ z)
        Q (dgmPoint Q f d Ψ ε x₀ L₀ k) := by
    intro z hz
    change dgmDual Q f d Ψ ε x₀ L₀ k (dgmPoint Q f d Ψ ε x₀ L₀ k) +
        d (dgmPoint Q f d Ψ ε x₀ L₀ k) +
        dgmWeight Q f d Ψ ε x₀ L₀ k * Ψ (dgmPoint Q f d Ψ ε x₀ L₀ k) ≤
      dgmDual Q f d Ψ ε x₀ L₀ k z + d z + dgmWeight Q f d Ψ ε x₀ L₀ k * Ψ z
    have hz' := hmin_phi hz
    change dgmPhi Q f d Ψ ε x₀ L₀ k _ ≤ dgmPhi Q f d Ψ ε x₀ L₀ k z at hz'
    rw [dgmPhi_eq_linear, dgmPhi_eq_linear] at hz'
    linarith
  have hxk_mem := dgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc (f := f) (ε := ε) hx₀ hL₀ k
  have hbreg := add_bregmanDivergence_le_of_isMinOn_add (dgmWeight_nonneg hL₀ k) hΨ_conv
    (hd_diff _ hxk_mem) hxk_mem hmin_lin y hy
  rw [dgmPhi_eq_linear, dgmPhi_eq_linear]
  linarith

private lemma dgm_rate_step {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (j : ℕ) :
    dgmPhi Q f d Ψ ε x₀ L₀ j (dgmPoint Q f d Ψ ε x₀ L₀ j) +
        (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (j + 1))) *
          (f (dgmApprox Q f d Ψ ε x₀ L₀ j) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ j)) ≤
      dgmPhi Q f d Ψ ε x₀ L₀ (j + 1) (dgmPoint Q f d Ψ ε x₀ L₀ (j + 1)) +
        (1 / dgmLip Q f d Ψ ε x₀ L₀ (j + 1)) * (ε / 4) := by
  set xj := dgmPoint Q f d Ψ ε x₀ L₀ j
  set xNext := dgmPoint Q f d Ψ ε x₀ L₀ (j + 1)
  set yj := dgmApprox Q f d Ψ ε x₀ L₀ j
  set Lj := dgmLip Q f d Ψ ε x₀ L₀ j
  set LNext := dgmLip Q f d Ψ ε x₀ L₀ (j + 1)
  have hLj_pos : 0 < Lj := dgmLip_pos hL₀ j
  have hLNext_pos : 0 < LNext := dgmLip_pos hL₀ (j + 1)
  have hxj_mem : xj ∈ Q := dgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hx₀ hL₀ j
  have hxNext_mem : xNext ∈ Q :=
    dgmPoint_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hx₀ hL₀ (j + 1)
  have hyj_eq : yj = bregmanMap Q f d Ψ (2 * LNext) xj :=
    dgmApprox_eq_bregmanMap Q f d Ψ ε x₀ L₀ j
  have hcond := dgmStepCond_dgmStepIndex_of_exists
    (exists_dgmStepCond hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hLj_pos hxj_mem)
  rw [dgmStepCond_def, (two_mul_dgmLip_succ Q f d Ψ ε x₀ L₀ j).symm, ← hyj_eq,
    bregmanMapVal_def, ← hyj_eq] at hcond
  have hmin_bmap := isMinOn_bregmanMap hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv
    hΨ_lsc (f := f) (mul_pos zero_lt_two hLNext_pos) xj hxNext_mem
  change bregmanMapObj f d Ψ (2 * LNext) xj (bregmanMap Q f d Ψ (2 * LNext) xj) ≤
    bregmanMapObj f d Ψ (2 * LNext) xj xNext at hmin_bmap
  rw [← hyj_eq] at hmin_bmap
  have hstep_bmap : f yj + Ψ yj ≤ bregmanMapObj f d Ψ (2 * LNext) xj xNext + ε / 2 :=
    hcond.trans (add_le_add_left hmin_bmap _)
  rw [bregmanMapObj_def] at hstep_bmap
  have hmul := mul_le_mul_of_nonneg_left hstep_bmap (by positivity : (0 : ℝ) ≤ 1 / (2 * LNext))
  have hrhs_eq :
      (1 / (2 * LNext)) *
          (f xj + fderiv ℝ f xj (xNext - xj) + 2 * LNext * bregmanDivergence d xNext xj +
            Ψ xNext + ε / 2) =
        (1 / (2 * LNext)) * (f xj + fderiv ℝ f xj (xNext - xj) + Ψ xNext) +
          bregmanDivergence d xNext xj + (1 / LNext) * (ε / 4) := by
    field_simp [hLNext_pos.ne']; ring
  rw [hrhs_eq] at hmul
  have hbreg := dgmPhi_add_bregmanDivergence_le hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc
    (f := f) (ε := ε) hx₀ hL₀ j hxNext_mem
  have hphi_next := dgmPhi_succ Q f d Ψ ε x₀ L₀ j xNext
  dsimp only [xj, xNext, yj, LNext] at *
  linarith

/-- **Inductive estimate-sequence rate bound for DGM** (`eq-RateDGM`,
`SelfGMArXiv.tex:1224–1228`). -/
theorem dgm_rate_bound {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (i + 1))) *
          (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i)) ≤
      dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) (dgmPoint Q f d Ψ ε x₀ L₀ (k + 1)) +
        dgmWeightSum Q f d Ψ ε x₀ L₀ k * (ε / 4) := by
  induction k with
  | zero =>
    have h0 := dgm_rate_step hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hx₀ 0
    rw [dgmPhi_zero, dgmPoint_zero, bregmanDivergence_self, zero_add] at h0
    simpa only [zero_add, Finset.sum_range_one, dgmWeightSum_zero] using h0
  | succ k ih =>
    have hstep := dgm_rate_step hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hx₀
      (k + 1)
    rw [Finset.sum_range_succ (n := k + 1), dgmWeightSum_succ]
    linarith

/-- **Main convergence theorem for the Universal Dual Gradient Method** (`th-DGM`,
`SelfGMArXiv.tex:1222–1230`): for any comparison point `xStar ∈ Q` and every `k : ℕ`,
`dgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤ ε / 2 + (2 / (k + 1)) * γ_f(ε) * β`. -/
theorem dgm_convergence {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) (k : ℕ) :
    dgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤
      ε / 2 + (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀ := by
  have hrate := dgm_rate_bound hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hx₀ k
  have hmin := isMinOn_dgmPhi hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc (f := f) (ε := ε)
    hx₀ hL₀ (k + 1) hxStar
  change dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) (dgmPoint Q f d Ψ ε x₀ L₀ (k + 1)) ≤
    dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) xStar at hmin
  have hf_diff := differentiable_of_convexOn_of_hasGlobalCurvatureDom hconv hdom
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hf_diff z).hasFDerivAt.hasFDerivWithinAt)).mp hconv
  set S := dgmWeightSum Q f d Ψ ε x₀ L₀ k
  have hS_pos : 0 < S := dgmWeightSum_pos hL₀ k
  have hphi_ub :
      dgmPhi Q f d Ψ ε x₀ L₀ (k + 1) xStar ≤
        bregmanDivergence d xStar x₀ + (1 / 2 : ℝ) * S * (f xStar + Ψ xStar) := by
    rw [dgmPhi_def]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦ by
      have hLj : 0 < dgmLip Q f d Ψ ε x₀ L₀ (j + 1) := dgmLip_pos hL₀ (j + 1)
      have hα_nn : 0 ≤ 1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (j + 1)) := by positivity
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left
          (htan xStar (mem_univ _) (dgmPoint Q f d Ψ ε x₀ L₀ j) (mem_univ _)) (Ψ xStar))
        hα_nn
    have hsum_eq :
        ∑ j ∈ Finset.range (k + 1),
            (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (j + 1))) * (f xStar + Ψ xStar) =
          (1 / 2 : ℝ) * S * (f xStar + Ψ xStar) := by
      rw [← Finset.sum_mul, ← dgmWeight_eq_sum, dgmWeight_succ_eq_half_weightSum]
    linarith
  have hlhs_half :
      ∑ i ∈ Finset.range (k + 1),
          (1 / (2 * dgmLip Q f d Ψ ε x₀ L₀ (i + 1))) *
            (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i)) =
        (1 / 2 : ℝ) *
          ∑ i ∈ Finset.range (k + 1),
            (1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
              (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hcomb :
      (1 / 2 : ℝ) *
          ∑ i ∈ Finset.range (k + 1),
            (1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
              (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i)) ≤
        bregmanDivergence d xStar x₀ + (1 / 2 : ℝ) * S * (f xStar + Ψ xStar) + S * (ε / 4) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_two hS_pos.le)
  have h2S_lhs :
      (2 / S) * ((1 / 2 : ℝ) *
          ∑ i ∈ Finset.range (k + 1),
            (1 / dgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
              (f (dgmApprox Q f d Ψ ε x₀ L₀ i) + Ψ (dgmApprox Q f d Ψ ε x₀ L₀ i))) =
        dgmAvgObj Q f d Ψ ε x₀ L₀ k := by
    rw [dgmAvgObj_def]; change (2 / S) * _ = (1 / S) * _; field_simp [hS_pos.ne']
  have h2S_rhs :
      (2 / S) *
          (bregmanDivergence d xStar x₀ + (1 / 2 : ℝ) * S * (f xStar + Ψ xStar) + S * (ε / 4)) =
        (2 / S) * bregmanDivergence d xStar x₀ + (f xStar + Ψ xStar) + ε / 2 := by
    field_simp [hS_pos.ne']; ring
  rw [h2S_lhs, h2S_rhs] at hmul
  have hγ_pos : 0 < curvatureScaleBound f ε := hL₀.trans_le hL₀_le
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hS_lb := div_curvatureScaleBound_le_dgmWeightSum hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc
    hdom hconv hε hL₀ hL₀_le hx₀ k
  have h2S_le : 2 / S ≤ (2 / ((k : ℝ) + 1)) * curvatureScaleBound f ε := by
    have hdiv := div_le_div_of_nonneg_left zero_le_two (div_pos hk_pos hγ_pos) hS_lb
    exact hdiv.trans_eq (by field_simp [hγ_pos.ne', hk_pos.ne'])
  have hdiv_le := mul_le_mul_of_nonneg_right h2S_le
    (bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀))
  linarith

end FiniteDim

end DGMConvergence

section DGMComplexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inverse complexity bound for DGM** (`eq-CGComp1`, `SelfGMArXiv.tex:1272`). -/
theorem dgm_inverse_complexity {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) {D : ℝ} (hD : bregmanDivergence d xStar x₀ ≤ D) {k : ℕ}
    (hk : 4 * D / complexityGauge f (ε / 2) ^ 2 ≤ (k : ℝ) + 1) :
    dgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤ ε :=
  sub_le_of_optimal_rate_of_inverse_complexity hε (hL₀.trans_le hL₀_le) hD hk
    (dgm_convergence hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hL₀_le hx₀
      hxStar k)

/-- **Direct complexity bound for DGM** (`eq-CGComp2`, `SelfGMArXiv.tex:1272`). -/
theorem dgm_direct_complexity {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) {D : ℝ} (hD : bregmanDivergence d xStar x₀ ≤ D)
    {k : ℕ} (hk : 1 ≤ k)
    (hdir : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / (k : ℝ))) ≤ ε) :
    dgmAvgObj Q f d Ψ ε x₀ L₀ (k - 1) - (f xStar + Ψ xStar) ≤ ε := by
  have hD_nn : 0 ≤ D :=
    (bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD
  have hrate := dgm_convergence hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hL₀_le
    hx₀ hxStar (k - 1)
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  rw [hk_cast] at hrate
  exact sub_le_of_optimal_rate_of_direct_complexity hdom hconv hε (hL₀.trans_le hL₀_le) hD_nn hD
    hk hdir hrate

/-- `(k + 1)`-indexed direct complexity bound for DGM (`eq-CGComp2`). -/
theorem dgm_direct_complexity_succ {Q : Set E} {f d Ψ : E → ℝ} (hQ_closed : IsClosed Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} {x₀ : E} {L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q)
    {xStar : E} (hxStar : xStar ∈ Q) {D : ℝ} (hD : bregmanDivergence d xStar x₀ ≤ D) (k : ℕ)
    (hdir : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / ((k : ℝ) + 1))) ≤ ε) :
    dgmAvgObj Q f d Ψ ε x₀ L₀ k - (f xStar + Ψ xStar) ≤ ε := by
  have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have hdir' : 2 * globalCurvatureBound f univ (2 * Real.sqrt (D / ((k + 1 : ℕ) : ℝ))) ≤ ε := by
    rwa [hk_cast]
  simpa only [Nat.succ_sub_one] using
    dgm_direct_complexity hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hL₀ hL₀_le hx₀
      hxStar hD (Nat.succ_pos k) hdir'

end DGMComplexity

section Witness

/-- **Non-vacuity witness for DGM (`th-DGM`)**: on `ℝ` with `Q = Set.univ`,
`f x = (1 / 2) * ‖x‖ ^ 2`, `d x = (1 / 2) * ‖x‖ ^ 2`, `Ψ = 0`, `ε = 1`, `L₀ = 1 / 2`, `x₀ = 1`,
and `xStar = 0`, all hypotheses of `dgm_convergence` hold. -/
theorem exists_dgm_witness (k : ℕ) :
    let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    dgmAvgObj Set.univ f f (fun _ ↦ 0) 1 1 (1 / 2) k - (f 0 + 0) ≤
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
  have hconv_bound := dgm_convergence isClosed_univ hd_sc hd_diff (convexOn_const 0 convex_univ)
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
