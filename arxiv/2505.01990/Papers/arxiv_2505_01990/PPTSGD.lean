module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Hardcore
public import Papers.arxiv_2505_01990.PPTReduction
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Strict PPT Hardcore Moment-Matching Sampler

Constructs a uniform strict PPT realization of the hardcore moment-matching algorithm from
`thm:general-2` and `thm:intro-moment-match` (`t1.tex`, `intro.tex:131-137`) on
`lowDegreeGraphs n d` using exact fixed-point integer SGD for the piecewise-quadratic smooth ReLU
`quadSmooth` followed by bounded-round rejection sampling with fallback.

## Main definitions

* `Papers.arxiv_2505_01990.lowDegNonConstSubsets`: canonical list of nonempty edge subsets of
  size at most $d$.
* `Papers.arxiv_2505_01990.evalQuadDerivNum`: exact integer numerator for
  `(quadSmooth (1 / D_δ)).deriv (1 + basisLinComb w G)`.
* `Papers.arxiv_2505_01990.sgdIntStep`, `pptRunSGD`: uniform strict PPT fixed-denominator
  quantized SGD loop.
* `Papers.arxiv_2505_01990.pptHardcoreWithSupport`, `pptHardcoreSampler`: uniform strict PPT
  hardcore moment-matching sampler (with and without tracked planted-clique indicator).

## Main results

* `Papers.arxiv_2505_01990.quantized_sgd_convergence`: finite-sample Markov convergence bound
  for quantized inexact SGD.
* `Papers.arxiv_2505_01990.isPPTOn_pptHardcoreWithSupport`, `isPPTOn_pptHardcoreSampler`:
  uniform strict PPT certificates.
* `Papers.arxiv_2505_01990.relDensityLInf_plantedClique_approx_le`: pointwise relative density
  stability under dyadic approximation of the clique parameter $q$.
* `Papers.arxiv_2505_01990.eval_pptHardcoreSampler_props`: joint density and low-degree
  advantage guarantees for `pptHardcoreSampler` (and tracked-support density bound).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset BigOperators Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF RealInnerProductSpace

/-! ### Section 1: Quantized Inexact SGD Convergence -/

section QuantizedSGD

variable {Ω : Type*} [Fintype Ω]

/-- `iidPMF (t + 1) P` factors into `iidPMF t P` and one fresh `P`-sample via `Fin.snoc`. -/
theorem iidPMF_succ_eq_snoc (t : ℕ) (P : PMF Ω) :
    iidPMF (t + 1) P = (iidPMF t P).bind fun S ↦ P.map fun x ↦ (Fin.snoc S x : Fin (t + 1) →
      Ω) := by
  classical
  ext v
  rw [PMF.bind_apply, tsum_fintype]
  have hterm (S : Fin t → Ω) :
      (P.map fun x ↦ (Fin.snoc S x : Fin (t + 1) → Ω)) v =
        if S = Fin.init v then P (v (Fin.last t)) else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hS : S = Fin.init v
    · subst hS
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (v (Fin.last t))]
      · simp [Fin.snoc_init_self]
      · intro x _ hx
        have hne : v ≠ Fin.snoc (Fin.init v) x := fun heq ↦ by
          have := congrFun heq (Fin.last t)
          simp only [Fin.snoc_last] at this
          exact hx this.symm
        simp [hne]
      · intro h; exact False.elim (h (mem_univ _))
    · simp only [hS, ↓reduceIte]
      refine sum_eq_zero fun x _ ↦ ?_
      have hne : v ≠ Fin.snoc S x := fun heq ↦ by
        apply hS
        funext i
        have := congrFun heq i.castSucc
        simpa [Fin.init] using this.symm
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (Fin.init v)]
  · simp only [↓reduceIte]
    change (∏ i : Fin (t + 1), P (v i)) = (∏ i : Fin t, P (Fin.init v i)) * P (v (Fin.last t))
    exact Fin.prod_univ_castSucc (fun i : Fin (t + 1) ↦ P (v i))
  · intro S _ hS; simp [hS]
  · intro h; exact False.elim (h (mem_univ _))

/-- Expectation factorization for the last coordinate of `iidPMF (t + 1) P`. -/
theorem expectPMF_iidPMF_snoc (t : ℕ) (P : PMF Ω) (h : (Fin t → Ω) → Ω → ℝ) :
    expectPMF (iidPMF (t + 1) P) (fun S ↦ h (Fin.init S) (S (Fin.last t))) =
      expectPMF (iidPMF t P) (fun S' ↦ expectPMF P (fun x ↦ h S' x)) := by
  rw [iidPMF_succ_eq_snoc, expectPMF_bind]
  refine sum_congr rfl fun S' _ ↦ ?_
  congr 1
  dsimp only
  rw [expectPMF_map]
  refine sum_congr rfl fun x _ ↦ ?_
  have hinit : Fin.init (Fin.snoc S' x : Fin (t + 1) → Ω) = S' := by
    funext i; simp [Fin.init]
  simp [hinit]

/-- Quantized SGD iterate `w_t` after `t` steps starting from `0`. -/
@[expose] noncomputable def quantSgdIter {ℓ : ℕ}
    (step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)) :
    ∀ {t : ℕ}, (Fin t → Ω) → EuclideanSpace ℝ (Fin ℓ)
  | 0, _ => 0
  | _ + 1, S => step (quantSgdIter step (Fin.init S)) (S (Fin.last _))

/-- Cumulative iterate sum `w_0 + w_1 + ... + w_{t-1}`. -/
@[expose] noncomputable def quantSgdSum {ℓ : ℕ}
    (step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)) :
    ∀ {t : ℕ}, (Fin t → Ω) → EuclideanSpace ℝ (Fin ℓ)
  | 0, _ => 0
  | _ + 1, S => quantSgdSum step (Fin.init S) + quantSgdIter step (Fin.init S)

/-- Averaged quantized SGD iterate `(1 / T) * (w_0 + ... + w_{T-1})`. -/
@[expose] noncomputable def quantSgdAvg {ℓ : ℕ}
    (step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ))
    {T : ℕ} (S : Fin T → Ω) : EuclideanSpace ℝ (Fin ℓ) :=
  ((T : ℝ)⁻¹) • quantSgdSum step S

/-- Cumulative objective sum `∑_{i=0}^{t-1} Φ(w_i)`. -/
@[expose] noncomputable def quantSgdLossSum {ℓ : ℕ}
    (Φ : EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)) :
    ∀ {t : ℕ}, (Fin t → Ω) → ℝ
  | 0, _ => 0
  | _ + 1, S => quantSgdLossSum Φ step (Fin.init S) + Φ (quantSgdIter step (Fin.init S))

omit [Fintype Ω] in
/-- Deterministic norm bound `‖w_t‖ ≤ t * M` when each step moves by at most `M`. -/
theorem norm_quantSgdIter_le {ℓ : ℕ}
    {step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ w x, ‖step w x - w‖ ≤ M) :
    ∀ {t : ℕ} (S : Fin t → Ω), ‖quantSgdIter step S‖ ≤ (t : ℝ) * M
  | 0, _ => by simp [quantSgdIter]
  | t + 1, S => by
    rw [quantSgdIter]
    have h1 : ‖step (quantSgdIter step (Fin.init S)) (S (Fin.last t))‖ ≤
        ‖quantSgdIter step (Fin.init S)‖ +
          ‖step (quantSgdIter step (Fin.init S)) (S (Fin.last t)) -
            quantSgdIter step (Fin.init S)‖ := by
      have := norm_add_le (quantSgdIter step (Fin.init S))
        (step (quantSgdIter step (Fin.init S)) (S (Fin.last t)) - quantSgdIter step (Fin.init S))
      rwa [add_sub_cancel] at this
    have ih := norm_quantSgdIter_le hM hstep (Fin.init S)
    have h2 := hstep (quantSgdIter step (Fin.init S)) (S (Fin.last t))
    push_cast
    linarith

/-- Convexity lower bound for `quantSgdAvg` directly from the subgradient inequality. -/
theorem quantSgdAvg_convex_le {ℓ : ℕ} (P : PMF Ω)
    {f : EuclideanSpace ℝ (Fin ℓ) → Ω → ℝ}
    {g : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hsub : ∀ x w u, f w x + ⟪g w x, u - w⟫ ≤ f u x)
    (step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ))
    (wHat : EuclideanSpace ℝ (Fin ℓ)) {T : ℕ} (hT : 0 < T) (S : Fin T → Ω) :
    (T : ℝ) * (expectPMF P (f (quantSgdAvg step S)) - expectPMF P (f wHat)) ≤
      quantSgdLossSum (fun w ↦ expectPMF P (f w) - expectPMF P (f wHat)) step S := by
  let F (w : EuclideanSpace ℝ (Fin ℓ)) : ℝ := expectPMF P (f w)
  let G (w : EuclideanSpace ℝ (Fin ℓ)) : EuclideanSpace ℝ (Fin ℓ) :=
    WithLp.toLp 2 fun i ↦ expectPMF P fun x ↦ (g w x).ofLp i
  have hFsub (w u : EuclideanSpace ℝ (Fin ℓ)) : F w + ⟪G w, u - w⟫ ≤ F u := by
    have hinner : ⟪G w, u - w⟫ = expectPMF P (fun x ↦ ⟪g w x, u - w⟫) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, expectPMF_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [G, PiLp.sub_apply]
      rw [← expectPMF_const_mul]
    rw [hinner, ← expectPMF_add]
    exact expectPMF_mono P fun x ↦ hsub x w u
  have hind (w : EuclideanSpace ℝ (Fin ℓ)) :
      ∀ {t : ℕ} (R : Fin t → Ω),
        (t : ℝ) * (F w - F wHat) + ⟪G w, quantSgdSum step R - (t : ℝ) • w⟫ ≤
          quantSgdLossSum (fun u ↦ F u - F wHat) step R := by
    intro t
    induction t with
    | zero => intro R; simp [quantSgdSum, quantSgdLossSum]
    | succ t ih =>
      intro R
      simp only [quantSgdSum, quantSgdLossSum]
      have h1 := ih (Fin.init R)
      have h2 := hFsub w (quantSgdIter step (Fin.init R))
      have hvec : quantSgdSum step (Fin.init R) + quantSgdIter step (Fin.init R) -
          ((t + 1 : ℕ) : ℝ) • w =
          (quantSgdSum step (Fin.init R) - (t : ℝ) • w) + (quantSgdIter step (Fin.init R) - w) := by
        push_cast; rw [add_smul, one_smul]; abel
      rw [hvec, inner_add_right]
      push_cast; linarith
  have hspec := hind (quantSgdAvg step S) S
  have hzero : quantSgdSum step S - (T : ℝ) • quantSgdAvg step S = 0 := by
    rw [quantSgdAvg, smul_smul, mul_inv_cancel₀ (Nat.cast_pos.mpr hT).ne', one_smul, sub_self]
  rw [hzero, inner_zero_right, add_zero] at hspec
  exact hspec

/-- Finite-sample Markov convergence bound for quantized inexact SGD. -/
theorem quantized_sgd_convergence {ℓ : ℕ} (P : PMF Ω)
    {f : EuclideanSpace ℝ (Fin ℓ) → Ω → ℝ}
    {g : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)}
    {step : EuclideanSpace ℝ (Fin ℓ) → Ω → EuclideanSpace ℝ (Fin ℓ)}
    {η K εq B δ' : ℝ} {wHat : EuclideanSpace ℝ (Fin ℓ)}
    (hη : 0 < η) (hK : 0 ≤ K) (hεq : 0 ≤ εq) (hδ' : 0 < δ')
    (hsub : ∀ x w u, f w x + ⟪g w x, u - w⟫ ≤ f u x)
    (hgrad : ∀ x w, ‖g w x‖ ≤ K)
    (hquant : ∀ w x, ‖(w - step w x) - η • g w x‖ ≤ εq)
    (hmin : ∀ w, expectPMF P (f wHat) ≤ expectPMF P (f w))
    (hwHat : ‖wHat‖ ≤ B) {T : ℕ} (hT : 0 < T) :
    ((iidPMF T P).toOuterMeasure
      {S | δ' ≤ expectPMF P (f (quantSgdAvg step S)) - expectPMF P (f wHat)}).toReal ≤
      (B ^ 2 + (T : ℝ) * (η * K + εq) ^ 2 + 2 * (T : ℝ) * εq * (B + (T : ℝ) * (η * K + εq))) /
        (2 * η * (T : ℝ) * δ') := by
  let F (w : EuclideanSpace ℝ (Fin ℓ)) : ℝ := expectPMF P (f w)
  have hB : 0 ≤ B := (norm_nonneg wHat).trans hwHat
  have hstep_move (w : EuclideanSpace ℝ (Fin ℓ)) (x : Ω) : ‖step w x - w‖ ≤ η * K + εq := by
    have h1 : step w x - w = -(η • g w x) - ((w - step w x) - η • g w x) := by abel
    rw [h1]
    calc ‖-(η • g w x) - ((w - step w x) - η • g w x)‖
        ≤ ‖-(η • g w x)‖ + ‖(w - step w x) - η • g w x‖ := norm_sub_le _ _
      _ = η * ‖g w x‖ + ‖(w - step w x) - η • g w x‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
      _ ≤ η * K + εq := add_le_add (mul_le_mul_of_nonneg_left (hgrad x w) hη.le) (hquant w x)
  have htel : ∀ t : ℕ,
      expectPMF (iidPMF t P) (fun S ↦ ‖quantSgdIter step S - wHat‖ ^ 2) +
        2 * η * expectPMF (iidPMF t P) (quantSgdLossSum (fun w ↦ F w - F wHat) step) ≤
        B ^ 2 + (t : ℝ) * (η * K + εq) ^ 2 + 2 * (t : ℝ) * εq * (B + (t : ℝ) * (η * K + εq)) := by
    intro t
    induction t with
    | zero =>
      simp only [quantSgdIter, quantSgdLossSum, zero_sub, norm_neg, expectPMF_const, mul_zero,
        add_zero, Nat.cast_zero, zero_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hwHat 2
    | succ t ih =>
      -- One-step quadratic expansion for `‖w_{t+1} - wHat‖^2`.
      have h1step (w : EuclideanSpace ℝ (Fin ℓ)) (hw : ‖w‖ ≤ (t : ℝ) * (η * K + εq)) (x : Ω) :
          ‖step w x - wHat‖ ^ 2 ≤
            ‖w - wHat‖ ^ 2 - 2 * η * ⟪g w x, w - wHat⟫ +
              (η * K + εq) ^ 2 + 2 * εq * (B + (t : ℝ) * (η * K + εq)) := by
        let d := w - step w x
        let e := d - η • g w x
        have hdecomp : step w x - wHat = (w - wHat) - d := by simp only [d]; abel
        have hnorm_sq : ‖step w x - wHat‖ ^ 2 =
            ‖w - wHat‖ ^ 2 - 2 * ⟪d, w - wHat⟫ + ‖d‖ ^ 2 := by
          rw [hdecomp, norm_sub_sq_real, real_inner_comm]
        have hd_eq : d = η • g w x + e := by simp only [e]; abel
        have hinner : ⟪d, w - wHat⟫ = η * ⟪g w x, w - wHat⟫ + ⟪e, w - wHat⟫ := by
          rw [hd_eq, inner_add_left, real_inner_smul_left]
        have hd_norm : ‖d‖ ≤ η * K + εq := by
          have : ‖d‖ = ‖step w x - w‖ := by
            rw [← norm_neg (step w x - w)]; congr 1; simp only [d]; abel
          rw [this]; exact hstep_move w x
        have hwwHat : ‖w - wHat‖ ≤ B + (t : ℝ) * (η * K + εq) := by
          calc ‖w - wHat‖ ≤ ‖w‖ + ‖wHat‖ := norm_sub_le w wHat
            _ ≤ (t : ℝ) * (η * K + εq) + B := add_le_add hw hwHat
            _ = B + (t : ℝ) * (η * K + εq) := add_comm _ _
        have he_inner : -⟪e, w - wHat⟫ ≤ εq * (B + (t : ℝ) * (η * K + εq)) := by
          calc -⟪e, w - wHat⟫ ≤ |⟪e, w - wHat⟫| := neg_le_abs _
            _ ≤ ‖e‖ * ‖w - wHat‖ := abs_real_inner_le_norm e (w - wHat)
            _ ≤ εq * (B + (t : ℝ) * (η * K + εq)) :=
                mul_le_mul (hquant w x) hwwHat (norm_nonneg _) hεq
        have hd_sq : ‖d‖ ^ 2 ≤ (η * K + εq) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_norm 2
        linarith
      have hE_next : expectPMF (iidPMF (t + 1) P) (fun S ↦ ‖quantSgdIter step S - wHat‖ ^ 2) ≤
          expectPMF (iidPMF t P) (fun S' ↦ ‖quantSgdIter step S' - wHat‖ ^ 2) -
            2 * η * expectPMF (iidPMF t P) (fun S' ↦ F (quantSgdIter step S') - F wHat) +
            (η * K + εq) ^ 2 + 2 * εq * (B + (t : ℝ) * (η * K + εq)) := by
        have hrew := expectPMF_iidPMF_snoc t P (fun S' x ↦ ‖step (quantSgdIter step S') x -
          wHat‖ ^ 2)
        change expectPMF (iidPMF (t + 1) P)
            (fun S ↦ ‖step (quantSgdIter step (Fin.init S)) (S (Fin.last t)) - wHat‖ ^ 2) ≤ _
        rw [hrew]
        have hinner_le (S' : Fin t → Ω) :
            expectPMF P (fun x ↦ ‖step (quantSgdIter step S') x - wHat‖ ^ 2) ≤
              ‖quantSgdIter step S' - wHat‖ ^ 2 -
                2 * η * (F (quantSgdIter step S') - F wHat) +
                (η * K + εq) ^ 2 + 2 * εq * (B + (t : ℝ) * (η * K + εq)) := by
          set w := quantSgdIter step S'
          have hw : ‖w‖ ≤ (t : ℝ) * (η * K + εq) :=
            norm_quantSgdIter_le (by positivity) hstep_move S'
          have hm := expectPMF_mono P (h1step w hw)
          simp only [expectPMF_add, expectPMF_sub, expectPMF_const, expectPMF_const_mul] at hm
          have hsubE : F w - F wHat ≤ expectPMF P (fun x ↦ ⟪g w x, w - wHat⟫) := by
            have hpt (x : Ω) : f w x - f wHat x ≤ ⟪g w x, w - wHat⟫ := by
              have h := hsub x w wHat
              have hneg : ⟪g w x, wHat - w⟫ = -⟪g w x, w - wHat⟫ := by
                rw [← inner_neg_right]; congr 1; abel
              linarith
            simpa [F, expectPMF_sub] using expectPMF_mono P hpt
          nlinarith
        have hm2 := expectPMF_mono (iidPMF t P) hinner_le
        simp only [expectPMF_add, expectPMF_sub, expectPMF_const, expectPMF_const_mul] at hm2 ⊢
        exact hm2
      have hsum_next : expectPMF (iidPMF (t + 1) P)
            (quantSgdLossSum (fun w ↦ F w - F wHat) step) =
          expectPMF (iidPMF t P) (quantSgdLossSum (fun w ↦ F w - F wHat) step) +
            expectPMF (iidPMF t P) (fun S' ↦ F (quantSgdIter step S') - F wHat) := by
        have hrew := expectPMF_iidPMF_snoc t P
          (fun S' _ ↦ quantSgdLossSum (fun w ↦ F w - F wHat) step S' +
            (F (quantSgdIter step S') - F wHat))
        change expectPMF (iidPMF (t + 1) P)
            (fun S ↦ quantSgdLossSum (fun w ↦ F w - F wHat) step (Fin.init S) +
              (F (quantSgdIter step (Fin.init S)) - F wHat)) = _
        rw [hrew]
        simp_rw [expectPMF_const]
        exact expectPMF_add _ _ _
      rw [hsum_next]
      have hmono_t : (t : ℝ) * (η * K + εq) ≤ ((t + 1 : ℕ) : ℝ) * (η * K + εq) := by
        push_cast; nlinarith [mul_nonneg hη.le hK]
      have h2t : 2 * εq * (B + (t : ℝ) * (η * K + εq)) ≤
          2 * εq * (B + ((t + 1 : ℕ) : ℝ) * (η * K + εq)) := by nlinarith
      have h2tt : 2 * (t : ℝ) * εq * (B + (t : ℝ) * (η * K + εq)) ≤
          2 * (t : ℝ) * εq * (B + ((t + 1 : ℕ) : ℝ) * (η * K + εq)) := by nlinarith
      push_cast at h2t h2tt ⊢
      linarith
  have hnn : ∀ S : Fin T → Ω, 0 ≤ F (quantSgdAvg step S) - F wHat :=
    fun S ↦ sub_nonneg.mpr (hmin _)
  have hmarkov := markov_pmf (iidPMF T P) hnn hδ'
  have hE_avg : expectPMF (iidPMF T P) (fun S ↦ F (quantSgdAvg step S) - F wHat) ≤
      (B ^ 2 + (T : ℝ) * (η * K + εq) ^ 2 + 2 * (T : ℝ) * εq * (B + (T : ℝ) * (η * K + εq))) /
        (2 * η * (T : ℝ)) := by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hconv : (T : ℝ) * expectPMF (iidPMF T P) (fun S ↦ F (quantSgdAvg step S) - F wHat) ≤
        expectPMF (iidPMF T P) (quantSgdLossSum (fun w ↦ F w - F wHat) step) := by
      rw [← expectPMF_const_mul]
      exact expectPMF_mono (iidPMF T P) fun S ↦ quantSgdAvg_convex_le P hsub step wHat hT S
    have hnorm_nn : 0 ≤ expectPMF (iidPMF T P) (fun S ↦ ‖quantSgdIter step S - wHat‖ ^ 2) :=
      expectPMF_nonneg _ fun _ ↦ sq_nonneg _
    rw [le_div_iff₀ (by positivity)]
    nlinarith [htel T]
  refine hmarkov.trans ?_
  rw [div_le_iff₀ hδ']
  have h1 := mul_le_mul_of_nonneg_right hE_avg hδ'.le
  have hrew : (B ^ 2 + (T : ℝ) * (η * K + εq) ^ 2 +
        2 * (T : ℝ) * εq * (B + (T : ℝ) * (η * K + εq))) /
      (2 * η * (T : ℝ) * δ') * δ' =
      (B ^ 2 + (T : ℝ) * (η * K + εq) ^ 2 +
        2 * (T : ℝ) * εq * (B + (T : ℝ) * (η * K + εq))) / (2 * η * (T : ℝ)) := by
    field_simp [hη.ne', (Nat.cast_pos.mpr hT).ne', hδ'.ne']
  rw [hrew]
  exact hE_avg

end QuantizedSGD

/-! ### Section 2: Fixed-Point Integer `quadSmooth` SGD Loop -/

section IntQuadSGD

/-- Canonical list of nonempty degree-`≤ d` edge subsets (length equals
`(lowDegTractableBasis n d).dim`). -/
@[expose] def lowDegNonConstSubsets (n d : ℕ) : List (List (ℕ × ℕ)) :=
  (lowDegBasisSubsets n d).drop 1

/-- Length of `lowDegNonConstSubsets n d` equals `(lowDegTractableBasis n d).dim`. -/
theorem length_lowDegNonConstSubsets (n d : ℕ) :
    (lowDegNonConstSubsets n d).length = (lowDegTractableBasis n d).dim := by
  simp only [lowDegNonConstSubsets, List.length_drop, length_lowDegBasisSubsets]
  omega

/-- For fixed `d`, `lowDegNonConstSubsets · d` is computable in polynomial time. -/
theorem lowDegNonConstSubsets_polyTime (d : ℕ) :
    ComputableInPolyTime (fun n ↦ lowDegNonConstSubsets n d)
      encUnary (encList (encList (encPair encUnary encUnary))) :=
  ComputableInPolyTime.listDropWithInput (lowDegBasisSubsets_polyTime d)
    (ComputableInPolyTime.const 1)

/-- Entry `i` of `lowDegNonConstSubsets n d` evaluates via `graphChiInt` to
`(lowDegTractableBasis n d).basis i.succ`. -/
theorem graphChiInt_lowDegNonConstSubsets (n d : ℕ)
    (i : Fin (lowDegTractableBasis n d).dim) (G : GraphBits n) :
    (graphChiInt n ((lowDegNonConstSubsets n d)[i.val]'(by
        rw [length_lowDegNonConstSubsets]; exact i.isLt)) (encodeGraphBits n G) : ℝ) =
      (lowDegTractableBasis n d).basis i.succ G := by
  have hget : (lowDegNonConstSubsets n d)[i.val]'(by
        rw [length_lowDegNonConstSubsets]; exact i.isLt) =
      (lowDegBasisSubsets n d)[i.succ.val]'(by
        rw [length_lowDegBasisSubsets]; exact i.succ.isLt) := by
    simp only [lowDegNonConstSubsets, List.getElem_drop, Fin.val_succ, Nat.add_comm 1 i.val]
  rw [hget]
  exact graphChiInt_lowDegBasisSubsets n d i.succ G

/-- For EVERY bitstring `gBits` and edge list `s`, `(graphChiInt n s gBits).natAbs = 1`. -/
theorem natAbs_graphChiInt (n : ℕ) (s : List (ℕ × ℕ)) (gBits : List Bool) :
    (graphChiInt n s gBits).natAbs = 1 := by
  rw [graphChiInt_eq_prod]
  induction s with
  | nil => simp
  | cons e s ih =>
    simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, ih, mul_one]
    cases gBits.getD (e.1 * n + e.2) false <;> simp

/-- Exact integer numerator in `[0, 2 * S]` for `(quadSmooth (1 / D_δ)).deriv (1 + g_w(G))`. -/
@[expose] def evalQuadDerivNum (n D_δ S : ℕ) (subs : List (List (ℕ × ℕ)))
    (W : List ℤ) (gBits : List Bool) : ℕ :=
  let uInt : ℤ := (S : ℤ) + ((subs.zip W).map fun p ↦ p.2 * graphChiInt n p.1 gBits).sum
  let raw : ℕ := ((D_δ : ℤ) * uInt + (S : ℤ)).toNat
  if decide (raw ≤ 2 * S) then raw else 2 * S

/-- `evalQuadDerivNum` is always at most `2 * S`. -/
theorem evalQuadDerivNum_le (n D_δ S : ℕ) (subs : List (List (ℕ × ℕ)))
    (W : List ℤ) (gBits : List Bool) :
    evalQuadDerivNum n D_δ S subs W gBits ≤ 2 * S := by
  dsimp only [evalQuadDerivNum]
  split_ifs with h
  · exact decide_eq_true_eq.mp h
  · exact le_rfl

/-- Convert an integer list `W` at scale `S > 0` to `EuclideanSpace ℝ (Fin dim)`. -/
@[expose] noncomputable def vecOfIntList (n d S : ℕ) (W : List ℤ) :
    EuclideanSpace ℝ (Fin (lowDegTractableBasis n d).dim) :=
  WithLp.toLp 2 fun i ↦ ((W.getD i.val 0 : ℤ) : ℝ) / (S : ℝ)

/-- Exact equality between `(evalQuadDerivNum ... : ℝ) / (2 * S)` and
`(quadSmooth (1 / D_δ)).deriv (1 + basisLinComb (lowDegTractableBasis n d) w G)`. -/
theorem evalQuadDerivNum_eq_quadSmooth_deriv (n d D_δ S : ℕ) (hD : 0 < D_δ) (hS : 0 < S)
    (W : List ℤ) (hW : W.length = (lowDegTractableBasis n d).dim) (G : GraphBits n) :
    (evalQuadDerivNum n D_δ S (lowDegNonConstSubsets n d) W (encodeGraphBits n G) : ℝ) /
        (2 * (S : ℝ)) =
      (quadSmooth (by positivity : (0 : ℝ) < 1 / (D_δ : ℝ))).deriv
        (1 + basisLinComb (lowDegTractableBasis n d) (vecOfIntList n d S W) G) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hDR : (0 : ℝ) < (D_δ : ℝ) := Nat.cast_pos.mpr hD
  let subs := lowDegNonConstSubsets n d
  have hlen : subs.length = (lowDegTractableBasis n d).dim := length_lowDegNonConstSubsets n d
  set uInt : ℤ := (S : ℤ) +
    ((subs.zip W).map fun p ↦ p.2 * graphChiInt n p.1 (encodeGraphBits n G)).sum
  have hu_eq : (uInt : ℝ) / (S : ℝ) =
      1 + basisLinComb (lowDegTractableBasis n d) (vecOfIntList n d S W) G := by
    have hzip : subs.zip W = List.ofFn fun i : Fin (lowDegTractableBasis n d).dim ↦
        (subs[i.val]'(by omega), W.getD i.val 0) := by
      apply List.ext_getElem (by simp [hlen, hW])
      intro k hk _
      have hk1 : k < subs.length := by simp [hlen, hW] at hk; omega
      have hk2 : k < W.length := by simp [hlen, hW] at hk; omega
      simp [List.getElem_zip, List.getD_eq_getElem?_getD, hk2]
    have hsum : (((subs.zip W).map fun p ↦
          p.2 * graphChiInt n p.1 (encodeGraphBits n G)).sum : ℝ) / (S : ℝ) =
        basisLinComb (lowDegTractableBasis n d) (vecOfIntList n d S W) G := by
      rw [hzip, List.map_ofFn, List.sum_ofFn, Int.cast_sum, sum_div, basisLinComb_eq_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, Int.cast_mul, vecOfIntList, WithLp.ofLp_toLp, subs,
        graphChiInt_lowDegNonConstSubsets n d i G]
      ring
    simp only [uInt, Int.cast_add, Int.cast_natCast, add_div, div_self hSR.ne', hsum]
  rw [← hu_eq]
  change (evalQuadDerivNum n D_δ S subs W (encodeGraphBits n G) : ℝ) / (2 * (S : ℝ)) =
    max 0 (min 1 (((uInt : ℝ) / (S : ℝ) + 1 / (D_δ : ℝ)) / (2 * (1 / (D_δ : ℝ)))))
  have harg : ((uInt : ℝ) / (S : ℝ) + 1 / (D_δ : ℝ)) / (2 * (1 / (D_δ : ℝ))) =
      (((D_δ : ℤ) * uInt + (S : ℤ) : ℤ) : ℝ) / (2 * (S : ℝ)) := by
    push_cast; field_simp [hSR.ne', hDR.ne']
  rw [harg]
  set numZ : ℤ := (D_δ : ℤ) * uInt + (S : ℤ)
  have hcast_ite : (evalQuadDerivNum n D_δ S subs W (encodeGraphBits n G) : ℝ) =
      if decide (numZ.toNat ≤ 2 * S) then (numZ.toNat : ℝ) else 2 * (S : ℝ) := by
    dsimp only [evalQuadDerivNum]
    change (((if decide (numZ.toNat ≤ 2 * S) then numZ.toNat else 2 * S : ℕ) : ℝ)) = _
    split_ifs <;> push_cast <;> rfl
  rw [hcast_ite]
  rcases le_or_gt numZ 0 with hneg | hpos
  · have htn : numZ.toNat = 0 := Int.toNat_of_nonpos hneg
    have hle : numZ.toNat ≤ 2 * S := by omega
    have hdiv : (numZ : ℝ) / (2 * (S : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (by positivity)
    simp only [htn, decide_eq_true_eq, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_div]
    rw [min_eq_right (by linarith), max_eq_left hdiv]
  · have hcast : (numZ.toNat : ℝ) = (numZ : ℝ) := by
      have hZ : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hpos.le
      exact_mod_cast hZ
    by_cases hle : numZ.toNat ≤ 2 * S
    · have h0 : 0 ≤ (numZ : ℝ) / (2 * (S : ℝ)) :=
        div_nonneg (by exact_mod_cast hpos.le) (by positivity)
      have h1 : (numZ : ℝ) / (2 * (S : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity), ← hcast]
        exact_mod_cast hle
      simp only [hle, decide_true, ↓reduceIte, hcast, min_eq_right h1, max_eq_right h0]
    · have hgt : 2 * S < numZ.toNat := Nat.lt_of_not_ge hle
      have h1 : 1 ≤ (numZ : ℝ) / (2 * (S : ℝ)) := by
        rw [one_le_div (by positivity), ← hcast]
        exact_mod_cast hgt.le
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte,
        div_self (by positivity : (2 : ℝ) * (S : ℝ) ≠ 0), min_eq_left h1]
      norm_num

/-- `evalQuadDerivNum` is computable in polynomial time. -/
theorem evalQuadDerivNum_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        evalQuadDerivNum p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encNat
        (encPair (encList (encList (encPair encUnary encUnary)))
          (encPair (encList encIntBin) encBits))))) encNat := by
  let encS := encList (encPair encUnary encUnary)
  let encSubs := encList encS
  let encW := encList encIntBin
  let hIn := encPair encUnary (encPair encUnary (encPair encNat
    (encPair encSubs (encPair encW encBits))))
  have hn : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.1) hIn encUnary :=
    ComputableInPolyTime.fst encUnary _
  have hD : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.2.1) hIn encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp
      (ComputableInPolyTime.snd encUnary _)).of_enc_eq fun _ ↦ rfl
  have hS : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.2.2.1) hIn encNat :=
    ((ComputableInPolyTime.fst encNat _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.snd encUnary _))).of_enc_eq fun _ ↦ rfl
  have hsubs : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.2.2.2.1) hIn encSubs :=
    ((ComputableInPolyTime.fst encSubs _).comp
      ((ComputableInPolyTime.snd encNat _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          (ComputableInPolyTime.snd encUnary _)))).of_enc_eq fun _ ↦ rfl
  have hW : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.2.2.2.2.1) hIn encW :=
    ((ComputableInPolyTime.fst encW encBits).comp
      ((ComputableInPolyTime.snd encSubs _).comp
        ((ComputableInPolyTime.snd encNat _).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            (ComputableInPolyTime.snd encUnary _))))).of_enc_eq fun _ ↦ rfl
  have hg : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.2.2.2.2.2) hIn encBits :=
    ((ComputableInPolyTime.snd encW encBits).comp
      ((ComputableInPolyTime.snd encSubs _).comp
        ((ComputableInPolyTime.snd encNat _).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            (ComputableInPolyTime.snd encUnary _))))).of_enc_eq fun _ ↦ rfl
  have hzip : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ p.2.2.2.1.zip p.2.2.2.2.1)
      hIn (encList (encPair encS encIntBin)) :=
    ((ComputableInPolyTime.zip encS encIntBin).comp (hsubs.prod hW)).of_enc_eq fun _ ↦ rfl
  let hE := encPair hIn (encPair encS encIntBin)
  have hn' : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool) × (List (ℕ × ℕ) × ℤ) ↦
        q.1.1) hE encUnary := (hn.comp (ComputableInPolyTime.fst hIn _)).of_enc_eq fun _ ↦ rfl
  have hg' : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool) × (List (ℕ × ℕ) × ℤ) ↦
        q.1.2.2.2.2.2) hE encBits :=
    (hg.comp (ComputableInPolyTime.fst hIn _)).of_enc_eq fun _ ↦ rfl
  have hs' : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool) × (List (ℕ × ℕ) × ℤ) ↦
        q.2.1) hE encS :=
    ((ComputableInPolyTime.fst encS encIntBin).comp
      (ComputableInPolyTime.snd hIn _)).of_enc_eq fun _ ↦ rfl
  have hw' : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool) × (List (ℕ × ℕ) × ℤ) ↦
        q.2.2) hE encIntBin :=
    ((ComputableInPolyTime.snd encS encIntBin).comp
      (ComputableInPolyTime.snd hIn _)).of_enc_eq fun _ ↦ rfl
  have hchi : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool) × (List (ℕ × ℕ) × ℤ) ↦
        graphChiInt q.1.1 q.2.1 q.1.2.2.2.2.2) hE encIntBin :=
    (graphChiInt_polyTime.comp (hn'.prod (hs'.prod hg'))).of_enc_eq fun _ ↦ rfl
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool) × (List (ℕ × ℕ) × ℤ) ↦
        q.2.2 * graphChiInt q.1.1 q.2.1 q.1.2.2.2.2.2) hE encIntBin :=
    (ComputableInPolyTime.intBin_mul' hw' hchi).of_enc_eq fun _ ↦ rfl
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        (p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2)
      hIn (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput
      (f := fun p q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2) hzip hbody
  have hsum : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        ((p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2).sum)
      hIn encIntBin :=
    (ComputableInPolyTime.intBin_sum.comp hmap).of_enc_eq fun _ ↦ rfl
  have hSint : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ (p.2.2.1 : ℤ))
      hIn encIntBin :=
    (ComputableInPolyTime.intBin_natCast.comp hS).of_enc_eq fun _ ↦ rfl
  have hDint : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ (p.2.1 : ℤ))
      hIn encIntBin :=
    (ComputableInPolyTime.intBin_natCast_unary.comp hD).of_enc_eq fun _ ↦ rfl
  have huInt : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        (p.2.2.1 : ℤ) +
          ((p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2).sum)
      hIn encIntBin :=
    (ComputableInPolyTime.intBin_add' hSint hsum).of_enc_eq fun _ ↦ rfl
  have hDu : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        (p.2.1 : ℤ) * ((p.2.2.1 : ℤ) +
          ((p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2).sum))
      hIn encIntBin :=
    (ComputableInPolyTime.intBin_mul' hDint huInt).of_enc_eq fun _ ↦ rfl
  have hnumZ : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        (p.2.1 : ℤ) * ((p.2.2.1 : ℤ) +
          ((p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2).sum) +
        (p.2.2.1 : ℤ)) hIn encIntBin :=
    (ComputableInPolyTime.intBin_add' hDu hSint).of_enc_eq fun _ ↦ rfl
  have hraw : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        ((p.2.1 : ℤ) * ((p.2.2.1 : ℤ) +
          ((p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2).sum) +
        (p.2.2.1 : ℤ)).toNat) hIn encNat :=
    (ComputableInPolyTime.intBin_toNat.comp hnumZ).of_enc_eq fun _ ↦ rfl
  have h2S : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦ 2 * p.2.2.1) hIn encNat :=
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hS).of_enc_eq fun _ ↦ rfl
  have hcond : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List (ℕ × ℕ)) × List ℤ × List Bool ↦
        decide (((p.2.1 : ℤ) * ((p.2.2.1 : ℤ) +
          ((p.2.2.2.1.zip p.2.2.2.2.1).map fun q ↦ q.2 * graphChiInt p.1 q.1 p.2.2.2.2.2).sum) +
        (p.2.2.1 : ℤ)).toNat ≤ 2 * p.2.2.1)) hIn encBool :=
    (ComputableInPolyTime.binary_le' hraw h2S).of_enc_eq fun _ ↦ rfl
  exact (hcond.ite' hraw h2S).of_enc_eq fun _ ↦ rfl

/-- Single deterministic fixed-point integer SGD step updating `(W, Wsum)`. -/
@[expose] def sgdIntStep (n D_δ S M_η : ℕ) (subs : List (List (ℕ × ℕ)))
    (st : List ℤ × List ℤ) (gBits : List Bool) : List ℤ × List ℤ :=
  let pNum := evalQuadDerivNum n D_δ S subs st.1 gBits
  let stepMag : ℤ := (pNum / (2 * M_η) : ℕ)
  let W' := (subs.zip st.1).map fun p ↦ p.2 - stepMag * graphChiInt n p.1 gBits
  let Wsum' := (st.2.zip st.1).map fun p ↦ p.1 + p.2
  (W', Wsum')

/-- Deterministic worst-case invariant preserved by `sgdIntStep` for every `gBits`. -/
theorem sgdIntStep_invariant {n D_δ S M_η t : ℕ} (hM : 1 ≤ M_η)
    {subs : List (List (ℕ × ℕ))} {st : List ℤ × List ℤ} (gBits : List Bool)
    (h1 : st.1.length = subs.length) (h2 : st.2.length = subs.length)
    (hb1 : ∀ z ∈ st.1, z.natAbs ≤ t * S) (hb2 : ∀ z ∈ st.2, z.natAbs ≤ t * t * S) :
    let st' := sgdIntStep n D_δ S M_η subs st gBits
    st'.1.length = subs.length ∧ st'.2.length = subs.length ∧
      (∀ z ∈ st'.1, z.natAbs ≤ (t + 1) * S) ∧
      (∀ z ∈ st'.2, z.natAbs ≤ (t + 1) * (t + 1) * S) := by
  intro st'
  have hp_le : evalQuadDerivNum n D_δ S subs st.1 gBits ≤ 2 * S :=
    evalQuadDerivNum_le n D_δ S subs st.1 gBits
  have hmag : evalQuadDerivNum n D_δ S subs st.1 gBits / (2 * M_η) ≤ S := by
    have h2m : 2 ≤ 2 * M_η := by omega
    calc evalQuadDerivNum n D_δ S subs st.1 gBits / (2 * M_η)
        ≤ (2 * S) / (2 * M_η) := Nat.div_le_div_right hp_le
      _ ≤ (2 * S) / 2 := Nat.div_le_div_left h2m (by omega)
      _ = S := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [st', sgdIntStep, h1]
  · simp [st', sgdIntStep, h1, h2]
  · intro z hz
    simp only [st', sgdIntStep, List.mem_map] at hz
    obtain ⟨⟨s, w⟩, hmem, rfl⟩ := hz
    have hw : w ∈ st.1 := (List.of_mem_zip hmem).2
    have hwb : w.natAbs ≤ t * S := hb1 w hw
    have hchi := natAbs_graphChiInt n s gBits
    have htri : (w - ((evalQuadDerivNum n D_δ S subs st.1 gBits / (2 * M_η) : ℕ) : ℤ) *
        graphChiInt n s gBits).natAbs ≤ w.natAbs +
          (((evalQuadDerivNum n D_δ S subs st.1 gBits / (2 * M_η) : ℕ) : ℤ) *
            graphChiInt n s gBits).natAbs := by
      rw [sub_eq_add_neg]
      exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
    rw [Int.natAbs_mul, Int.natAbs_natCast, hchi, mul_one] at htri
    nlinarith
  · intro z hz
    simp only [st', sgdIntStep, List.mem_map] at hz
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := hz
    have ha : a.natAbs ≤ t * t * S := hb2 a (List.of_mem_zip hmem).1
    have hb : b.natAbs ≤ t * S := hb1 b (List.of_mem_zip hmem).2
    have htri := Int.natAbs_add_le a b
    nlinarith

/-- Real-space quantized gradient step matching `sgdIntStep` on all `1 / S`-grid vectors and
having uniform quantization error at most `√dim / S` on all vectors `w`. -/
@[expose] noncomputable def quantDualStep (n d D_δ S M_η : ℕ) (hD : 0 < D_δ)
    (w : EuclideanSpace ℝ (Fin (lowDegTractableBasis n d).dim)) (G : GraphBits n) :
    EuclideanSpace ℝ (Fin (lowDegTractableBasis n d).dim) :=
  let σ := quadSmooth (by positivity : (0 : ℝ) < 1 / (D_δ : ℝ))
  let p := σ.deriv (1 + basisLinComb (lowDegTractableBasis n d) w G)
  let mag : ℝ := (⌊p * (S : ℝ) / (M_η : ℝ)⌋ : ℝ) / (S : ℝ)
  WithLp.toLp 2 fun i ↦ w.ofLp i - mag * (lowDegTractableBasis n d).basis i.succ G

/-- Uniform one-step quantization error bound for `quantDualStep` on ANY vector `w`. -/
theorem norm_quantDualStep_err_le {n d D_δ S M_η : ℕ} (hD : 0 < D_δ) (hS : 0 < S) (hM : 0 < M_η)
    (w : EuclideanSpace ℝ (Fin (lowDegTractableBasis n d).dim)) (G : GraphBits n) :
    let σ := quadSmooth (by positivity : (0 : ℝ) < 1 / (D_δ : ℝ))
    ‖(w - quantDualStep n d D_δ S M_η hD w G) -
      (1 / (M_η : ℝ)) • dualGradSample (lowDegTractableBasis n d) σ w G‖ ≤
      Real.sqrt ((lowDegTractableBasis n d).dim : ℝ) / (S : ℝ) := by
  intro σ
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hMR : (0 : ℝ) < (M_η : ℝ) := Nat.cast_pos.mpr hM
  set p := σ.deriv (1 + basisLinComb (lowDegTractableBasis n d) w G)
  set mag : ℝ := (⌊p * (S : ℝ) / (M_η : ℝ)⌋ : ℝ) / (S : ℝ)
  have herr : |mag - (1 / (M_η : ℝ)) * p| ≤ 1 / (S : ℝ) := by
    have hfl1 : (⌊p * (S : ℝ) / (M_η : ℝ)⌋ : ℝ) ≤ p * (S : ℝ) / (M_η : ℝ) := Int.floor_le _
    have hfl2 : p * (S : ℝ) / (M_η : ℝ) - 1 < (⌊p * (S : ℝ) / (M_η : ℝ)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hrew : (1 / (M_η : ℝ)) * p = (p * (S : ℝ) / (M_η : ℝ)) / (S : ℝ) := by
      field_simp [hSR.ne', hMR.ne']
    rw [hrew, show mag = (⌊p * (S : ℝ) / (M_η : ℝ)⌋ : ℝ) / (S : ℝ) from rfl, ← sub_div, abs_div,
      abs_of_pos hSR]
    refine div_le_div_of_nonneg_right ?_ hSR.le
    rw [abs_le]; constructor <;> linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : Fin (lowDegTractableBasis n d).dim,
        ‖((w - quantDualStep n d D_δ S M_η hD w G) -
          (1 / (M_η : ℝ)) • dualGradSample (lowDegTractableBasis n d) σ w G).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin (lowDegTractableBasis n d).dim, (1 / (S : ℝ)) ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        have hcoord : ((w - quantDualStep n d D_δ S M_η hD w G) -
              (1 / (M_η : ℝ)) • dualGradSample (lowDegTractableBasis n d) σ w G).ofLp i =
            (mag - (1 / (M_η : ℝ)) * p) * (lowDegTractableBasis n d).basis i.succ G := by
          simp only [quantDualStep, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            dualGradSample_eq_toLp,
            p, mag, σ]
          ring
        have hchi_abs : |(lowDegTractableBasis n d).basis i.succ G| = 1 := by
          rw [← graphChiInt_lowDegNonConstSubsets n d i G, ← Int.cast_abs, Int.abs_eq_natAbs,
            Int.cast_natCast, natAbs_graphChiInt, Nat.cast_one]
        rw [hcoord, Real.norm_eq_abs, abs_mul, hchi_abs, mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) herr 2
    _ = ((lowDegTractableBasis n d).dim : ℝ) / (S : ℝ) ^ 2 := by simp [div_eq_mul_inv]

/-- On every grid vector `vecOfIntList n d S st.1`, `quantDualStep` agrees identically with
`vecOfIntList n d S (sgdIntStep ...).1`. -/
theorem quantDualStep_vecOfIntList_eq {n d D_δ S M_η : ℕ} (hD : 0 < D_δ) (hS : 0 < S)
    (hM : 0 < M_η) {st : List ℤ × List ℤ} (h1 : st.1.length = (lowDegTractableBasis n d).dim)
    (G : GraphBits n) :
    quantDualStep n d D_δ S M_η hD (vecOfIntList n d S st.1) G =
      vecOfIntList n d S
        (sgdIntStep n D_δ S M_η (lowDegNonConstSubsets n d) st (encodeGraphBits n G)).1 := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hMR : (0 : ℝ) < (M_η : ℝ) := Nat.cast_pos.mpr hM
  let subs := lowDegNonConstSubsets n d
  have hlen : subs.length = (lowDegTractableBasis n d).dim := length_lowDegNonConstSubsets n d
  set pNum := evalQuadDerivNum n D_δ S subs st.1 (encodeGraphBits n G)
  have hp_eq := evalQuadDerivNum_eq_quadSmooth_deriv n d D_δ S hD hS st.1 h1 G
  have hfl_eq : ⌊(quadSmooth (by positivity : (0 : ℝ) < 1 / (D_δ : ℝ))).deriv
        (1 + basisLinComb (lowDegTractableBasis n d) (vecOfIntList n d S st.1) G) *
        (S : ℝ) / (M_η : ℝ)⌋ = ((pNum / (2 * M_η) : ℕ) : ℤ) := by
    rw [← hp_eq]
    have hrew : (pNum : ℝ) / (2 * (S : ℝ)) * (S : ℝ) / (M_η : ℝ) =
        (pNum : ℝ) / ((2 * M_η : ℕ) : ℝ) := by
      push_cast; field_simp [hSR.ne', hMR.ne']
    rw [hrew, Int.floor_eq_iff]
    constructor
    · exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * M_η : ℕ) : ℝ))).mpr
        (by exact_mod_cast Nat.div_mul_le_self pNum (2 * M_η))
    · have hlt : pNum < (pNum / (2 * M_η) + 1) * (2 * M_η) := by
        have := Nat.div_add_mod pNum (2 * M_η)
        have := Nat.mod_lt pNum (by omega : 0 < 2 * M_η)
        nlinarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 * M_η : ℕ) : ℝ))]
      exact_mod_cast hlt
  ext i
  have hlt_zip : i.val < (subs.zip st.1).length := by simp [hlen, h1, i.isLt]
  have hlt_map : i.val < ((subs.zip st.1).map fun p ↦ p.2 - ((pNum / (2 * M_η) : ℕ) : ℤ) *
      graphChiInt n p.1 (encodeGraphBits n G)).length := by simpa using hlt_zip
  have hgetW' : ((sgdIntStep n D_δ S M_η subs st (encodeGraphBits n G)).1).getD i.val 0 =
      st.1.getD i.val 0 - ((pNum / (2 * M_η) : ℕ) : ℤ) *
        graphChiInt n (subs[i.val]'(by omega)) (encodeGraphBits n G) := by
    dsimp only [sgdIntStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_map, Option.getD_some,
      List.getElem_map, List.getElem_zip, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i.val < st.1.length), Option.getD_some]
  change (vecOfIntList n d S st.1).ofLp i -
      ((⌊(quadSmooth (by positivity : (0 : ℝ) < 1 / (D_δ : ℝ))).deriv
          (1 + basisLinComb (lowDegTractableBasis n d) (vecOfIntList n d S st.1) G) *
          (S : ℝ) / (M_η : ℝ)⌋ : ℤ) : ℝ) / (S : ℝ) *
        (lowDegTractableBasis n d).basis i.succ G =
    (((sgdIntStep n D_δ S M_η subs st (encodeGraphBits n G)).1.getD i.val 0 : ℤ) : ℝ) / (S : ℝ)
  rw [hfl_eq, hgetW']
  simp only [vecOfIntList, WithLp.ofLp_toLp, Int.cast_sub, Int.cast_mul, Int.cast_natCast, subs,
    graphChiInt_lowDegNonConstSubsets n d i G]
  ring

private theorem sgdIntStep_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ × List (List (ℕ × ℕ))) × (List ℤ × List ℤ) × List Bool ↦
        sgdIntStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encNat (encPair encNat
        (encList (encList (encPair encUnary encUnary)))))))
        (encPair (encPair (encList encIntBin) (encList encIntBin)) encBits))
      (encPair (encList encIntBin) (encList encIntBin)) := by
  let encS := encList (encPair encUnary encUnary)
  let encSubs := encList encS
  let encW := encList encIntBin
  let encSt := encPair encW encW
  let encPar := encPair encUnary (encPair encUnary (encPair encNat (encPair encNat encSubs)))
  let hIn := encPair encPar (encPair encSt encBits)
  let Ty := (ℕ × ℕ × ℕ × ℕ × List (List (ℕ × ℕ))) × (List ℤ × List ℤ) × List Bool
  have hPar : ComputableInPolyTime (fun p : Ty ↦ p.1) hIn encPar :=
    ComputableInPolyTime.fst encPar _
  have hR : ComputableInPolyTime (fun p : Ty ↦ p.2) hIn (encPair encSt encBits) :=
    ComputableInPolyTime.snd encPar _
  have hn : ComputableInPolyTime (fun p : Ty ↦ p.1.1) hIn encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp hPar).of_enc_eq fun _ ↦ rfl
  have hD : ComputableInPolyTime (fun p : Ty ↦ p.1.2.1) hIn encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp hPar)).of_enc_eq fun _ ↦ rfl
  have hS : ComputableInPolyTime (fun p : Ty ↦ p.1.2.2.1) hIn encNat :=
    ((ComputableInPolyTime.fst encNat _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp hPar))).of_enc_eq fun _ ↦ rfl
  have hM : ComputableInPolyTime (fun p : Ty ↦ p.1.2.2.2.1) hIn encNat :=
    ((ComputableInPolyTime.fst encNat encSubs).comp
      ((ComputableInPolyTime.snd encNat _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp hPar)))).of_enc_eq fun _ ↦ rfl
  have hsubs : ComputableInPolyTime (fun p : Ty ↦ p.1.2.2.2.2) hIn encSubs :=
    ((ComputableInPolyTime.snd encNat encSubs).comp
      ((ComputableInPolyTime.snd encNat _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp hPar)))).of_enc_eq fun _ ↦ rfl
  have hW : ComputableInPolyTime (fun p : Ty ↦ p.2.1.1) hIn encW :=
    ((ComputableInPolyTime.fst encW encW).comp
      ((ComputableInPolyTime.fst encSt encBits).comp hR)).of_enc_eq fun _ ↦ rfl
  have hWsum : ComputableInPolyTime (fun p : Ty ↦ p.2.1.2) hIn encW :=
    ((ComputableInPolyTime.snd encW encW).comp
      ((ComputableInPolyTime.fst encSt encBits).comp hR)).of_enc_eq fun _ ↦ rfl
  have hg : ComputableInPolyTime (fun p : Ty ↦ p.2.2) hIn encBits :=
    ((ComputableInPolyTime.snd encSt encBits).comp hR).of_enc_eq fun _ ↦ rfl
  have hpNum : ComputableInPolyTime
      (fun p : Ty ↦ evalQuadDerivNum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1.1 p.2.2)
      hIn encNat :=
    (evalQuadDerivNum_polyTime.comp
      (hn.prod (hD.prod (hS.prod (hsubs.prod (hW.prod hg)))))).of_enc_eq fun _ ↦ rfl
  have h2M : ComputableInPolyTime (fun p : Ty ↦ 2 * p.1.2.2.2.1) hIn encNat :=
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hM).of_enc_eq fun _ ↦ rfl
  have hmag : ComputableInPolyTime
      (fun p : Ty ↦ ((evalQuadDerivNum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1.1 p.2.2 /
        (2 * p.1.2.2.2.1) : ℕ) : ℤ)) hIn encIntBin :=
    (ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_div' hpNum h2M)).of_enc_eq fun _ ↦ rfl
  have hzip1 : ComputableInPolyTime (fun p : Ty ↦ p.1.2.2.2.2.zip p.2.1.1)
      hIn (encList (encPair encS encIntBin)) :=
    ((ComputableInPolyTime.zip encS encIntBin).comp (hsubs.prod hW)).of_enc_eq fun _ ↦ rfl
  let hE1 := encPair hIn (encPair encS encIntBin)
  have hmag' : ComputableInPolyTime
      (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦
        ((evalQuadDerivNum q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.2 q.1.2.1.1 q.1.2.2 /
          (2 * q.1.1.2.2.2.1) : ℕ) : ℤ)) hE1 encIntBin :=
    (hmag.comp (ComputableInPolyTime.fst hIn _)).of_enc_eq fun _ ↦ rfl
  have hn' : ComputableInPolyTime (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦ q.1.1.1) hE1 encUnary :=
    (hn.comp (ComputableInPolyTime.fst hIn _)).of_enc_eq fun _ ↦ rfl
  have hg' : ComputableInPolyTime (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦ q.1.2.2) hE1 encBits :=
    (hg.comp (ComputableInPolyTime.fst hIn _)).of_enc_eq fun _ ↦ rfl
  have hs' : ComputableInPolyTime (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦ q.2.1) hE1 encS :=
    ((ComputableInPolyTime.fst encS encIntBin).comp
      (ComputableInPolyTime.snd hIn _)).of_enc_eq fun _ ↦ rfl
  have hw' : ComputableInPolyTime (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦ q.2.2) hE1 encIntBin :=
    ((ComputableInPolyTime.snd encS encIntBin).comp
      (ComputableInPolyTime.snd hIn _)).of_enc_eq fun _ ↦ rfl
  have hchi : ComputableInPolyTime
      (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦ graphChiInt q.1.1.1 q.2.1 q.1.2.2) hE1 encIntBin :=
    (graphChiInt_polyTime.comp (hn'.prod (hs'.prod hg'))).of_enc_eq fun _ ↦ rfl
  have hprod1 : ComputableInPolyTime
      (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦
        ((evalQuadDerivNum q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.2 q.1.2.1.1 q.1.2.2 /
          (2 * q.1.1.2.2.2.1) : ℕ) : ℤ) * graphChiInt q.1.1.1 q.2.1 q.1.2.2) hE1 encIntBin :=
    (ComputableInPolyTime.intBin_mul' hmag' hchi).of_enc_eq fun _ ↦ rfl
  have hbody1 : ComputableInPolyTime
      (fun q : Ty × (List (ℕ × ℕ) × ℤ) ↦
        q.2.2 - ((evalQuadDerivNum q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.2 q.1.2.1.1 q.1.2.2 /
          (2 * q.1.1.2.2.2.1) : ℕ) : ℤ) * graphChiInt q.1.1.1 q.2.1 q.1.2.2) hE1 encIntBin :=
    (ComputableInPolyTime.intBin_sub' hw' hprod1).of_enc_eq fun _ ↦ rfl
  have hW' : ComputableInPolyTime
      (fun p : Ty ↦ (p.1.2.2.2.2.zip p.2.1.1).map fun q ↦
        q.2 - ((evalQuadDerivNum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1.1 p.2.2 /
          (2 * p.1.2.2.2.1) : ℕ) : ℤ) * graphChiInt p.1.1 q.1 p.2.2) hIn encW :=
    ComputableInPolyTime.mapWithInput
      (f := fun p q ↦ q.2 - ((evalQuadDerivNum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1.1 p.2.2 /
        (2 * p.1.2.2.2.1) : ℕ) : ℤ) * graphChiInt p.1.1 q.1 p.2.2) hzip1 hbody1
  have hzip2 : ComputableInPolyTime (fun p : Ty ↦ p.2.1.2.zip p.2.1.1)
      hIn (encList (encPair encIntBin encIntBin)) :=
    ((ComputableInPolyTime.zip encIntBin encIntBin).comp (hWsum.prod hW)).of_enc_eq fun _ ↦ rfl
  have hbody2 : ComputableInPolyTime (fun q : Ty × (ℤ × ℤ) ↦ q.2.1 + q.2.2)
      (encPair hIn (encPair encIntBin encIntBin)) encIntBin :=
    (ComputableInPolyTime.intBin_add.comp (ComputableInPolyTime.snd hIn _)).of_enc_eq fun _ ↦ rfl
  have hWsum' : ComputableInPolyTime
      (fun p : Ty ↦ (p.2.1.2.zip p.2.1.1).map fun q ↦ q.1 + q.2) hIn encW :=
    ComputableInPolyTime.mapWithInput (f := fun _ q ↦ q.1 + q.2) hzip2 hbody2
  exact (hW'.prod hWsum').of_enc_eq fun _ ↦ rfl

/-- Uniform strict PPT fixed-denominator quantized SGD loop outputting `(W_T, Wsum_T)`. -/
@[expose] noncomputable def pptRunSGD (d : ℕ) (qNum : ℕ → ℕ → ℕ) (wP D_δ T S M_η : ℕ → ℕ)
    (n : ℕ) : ProbComp (List ℤ × List ℤ) :=
  let subs := lowDegNonConstSubsets n d
  OracleComp.iterate (T n)
    (fun st ↦ do
      let gBits ← sampleApproxPlantedCliqueBits n (wP n) (qNum n (wP n))
      return sgdIntStep n (D_δ n) (S n) (M_η n) subs st gBits)
    (List.replicate subs.length 0, List.replicate subs.length 0)

private theorem nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  refine Nat.size_le.mpr ?_
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem nat_size_le_self (a : ℕ) : a.size ≤ a := by
  induction a using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    by_cases h0 : Nat.bit b m = 0
    · simp [h0]
    · rw [Nat.size_bit h0]
      cases b
      · have hm : 1 ≤ m := by
          by_contra hm0
          have hm' : m = 0 := by omega
          subst hm'
          exact h0 (by simp)
        simp only [Nat.bit_false]; omega
      · simp only [Nat.bit_true]; omega

/-- `pptRunSGD` is uniformly strict PPT whenever `M_η n ≥ 1` and all schedules are polytime. -/
theorem isPPTOn_pptRunSGD (d : ℕ) {qNum : ℕ → ℕ → ℕ} {wP D_δ T S M_η : ℕ → ℕ}
    (hqNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ qNum p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hwP : ComputableInPolyTime wP encUnary encUnary)
    (hD_δ : ComputableInPolyTime D_δ encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hS : ComputableInPolyTime S encUnary encNat)
    (hM_η : ComputableInPolyTime M_η encUnary encNat)
    (hM1 : ∀ n, 1 ≤ M_η n) :
    IsPPTOn encUnary (encPair (encList encIntBin) (encList encIntBin))
      (pptRunSGD d qNum wP D_δ T S M_η) := by
  let encW := encList encIntBin
  let encSt := encPair encW encW
  have hsubs_pt := lowDegNonConstSubsets_polyTime d
  have hlen_pt : ComputableInPolyTime (fun n ↦ (lowDegNonConstSubsets n d).length)
      encUnary encUnary :=
    ((ComputableInPolyTime.length (encList (encPair encUnary encUnary))).comp hsubs_pt).of_enc_eq
      fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun n : ℕ ↦ (List.replicate (lowDegNonConstSubsets n d).length (0 : ℤ),
        List.replicate (lowDegNonConstSubsets n d).length (0 : ℤ))) encUnary encSt :=
    (ComputableInPolyTime.replicate hlen_pt (ComputableInPolyTime.const (0 : ℤ))).prod
      (ComputableInPolyTime.replicate hlen_pt (ComputableInPolyTime.const (0 : ℤ)))
  have hstep : IsPPTOn (encPair encUnary encSt) encSt
      (fun pair : ℕ × (List ℤ × List ℤ) ↦ do
        let gBits ← sampleApproxPlantedCliqueBits pair.1 (wP pair.1) (qNum pair.1 (wP pair.1))
        return sgdIntStep pair.1 (D_δ pair.1) (S pair.1) (M_η pair.1)
          (lowDegNonConstSubsets pair.1 d) pair.2 gBits) := by
    have hfst : ComputableInPolyTime (fun pair : ℕ × (List ℤ × List ℤ) ↦ pair.1)
        (encPair encUnary encSt) encUnary := ComputableInPolyTime.fst encUnary encSt
    have hwP' : ComputableInPolyTime (fun pair : ℕ × (List ℤ × List ℤ) ↦ wP pair.1)
        (encPair encUnary encSt) encUnary := (hwP.comp hfst).of_enc_eq fun _ ↦ rfl
    have hq' : ComputableInPolyTime (fun pair : ℕ × (List ℤ × List ℤ) ↦ qNum pair.1 (wP pair.1))
        (encPair encUnary encSt) encNat :=
      (hqNum.comp (hfst.prod hwP')).of_enc_eq fun _ ↦ rfl
    have hsamp : IsPPTOn (encPair encUnary encSt) encBits
        (fun pair : ℕ × (List ℤ × List ℤ) ↦
          sampleApproxPlantedCliqueBits pair.1 (wP pair.1) (qNum pair.1 (wP pair.1))) :=
      isPPTOn_sampleApproxPlantedCliqueBits.preprocess (hfst.prod (hwP'.prod hq'))
    let hE := encPair (encPair encUnary encSt) encBits
    have hnE : ComputableInPolyTime (fun r : (ℕ × (List ℤ × List ℤ)) × List Bool ↦ r.1.1)
        hE encUnary :=
      (hfst.comp (ComputableInPolyTime.fst _ encBits)).of_enc_eq fun _ ↦ rfl
    have hstE : ComputableInPolyTime (fun r : (ℕ × (List ℤ × List ℤ)) × List Bool ↦ r.1.2)
        hE encSt :=
      ((ComputableInPolyTime.snd encUnary encSt).comp
        (ComputableInPolyTime.fst _ encBits)).of_enc_eq fun _ ↦ rfl
    have hgE : ComputableInPolyTime (fun r : (ℕ × (List ℤ × List ℤ)) × List Bool ↦ r.2)
        hE encBits := ComputableInPolyTime.snd _ encBits
    have hpost : ComputableInPolyTime
        (fun r : (ℕ × (List ℤ × List ℤ)) × List Bool ↦
          sgdIntStep r.1.1 (D_δ r.1.1) (S r.1.1) (M_η r.1.1)
            (lowDegNonConstSubsets r.1.1 d) r.1.2 r.2) hE encSt :=
      (sgdIntStep_polyTime.comp
        ((hnE.prod ((hD_δ.comp hnE).prod ((hS.comp hnE).prod
          ((hM_η.comp hnE).prod (hsubs_pt.comp hnE))))).prod (hstE.prod hgE))).of_enc_eq fun _ ↦ rfl
    simpa only [bind_pure_comp] using hsamp.map_with hpost
  let inv : ℕ → ℕ → List ℤ × List ℤ → Prop := fun n i st ↦
    st.1.length = (lowDegNonConstSubsets n d).length ∧
      st.2.length = (lowDegNonConstSubsets n d).length ∧
      (∀ z ∈ st.1, z.natAbs ≤ i * S n) ∧
      (∀ z ∈ st.2, z.natAbs ≤ i * i * S n)
  let sizeBound : ℕ → ℕ := fun n ↦
    3 * ((lowDegNonConstSubsets n d).length * (4 * (2 * T n + (encNat (S n)).length) + 7)) + 2
  have hsize_pb : PolyBounded (fun n : ℕ ↦ (encUnary n).length) sizeBound := by
    have hpbL : PolyBounded (fun n : ℕ ↦ (encUnary n).length)
        (fun n ↦ (lowDegNonConstSubsets n d).length) := hlen_pt.polyBounded
    have hpbT : PolyBounded (fun n : ℕ ↦ (encUnary n).length) T := hT.polyBounded
    have hpbS : PolyBounded (fun n : ℕ ↦ (encUnary n).length) (fun n ↦ (encNat (S n)).length) :=
      hS.polyBounded_length
    exact ((PolyBounded.const 3).mul (hpbL.mul
      (((PolyBounded.const 4).mul (((PolyBounded.const 2).mul hpbT).add hpbS)).add
        (.const 7)))).add (.const 2)
  refine (IsPPTOn.iterateWith_spec (stateEncoding := encSt) hT hinit hstep inv ?_ ?_ hsize_pb ?_).1
  · intro n
    refine ⟨by simp, by simp, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [List.mem_replicate.mp hz |>.2]; simp
    · rw [List.mem_replicate.mp hz |>.2]; simp
  · intro n i st _ hi next hnext
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
    obtain ⟨gBits, _, hpure⟩ := hnext
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
    subst hpure
    exact sgdIntStep_invariant (hM1 n) gBits hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  · intro n i st hi hinv
    have hB_size : ∀ z : ℤ, z.natAbs ≤ T n * T n * S n →
        (encIntBin z).length ≤ 2 * T n + (encNat (S n)).length + 1 := by
      intro z hz
      rw [length_encIntBin]
      have h1 : z.natAbs.size ≤ (T n * T n * S n).size := Nat.size_le_size hz
      have h2 : (T n * T n * S n).size ≤ (T n * T n).size + (S n).size :=
        nat_size_mul_le (T n * T n) (S n)
      have h3 : (T n * T n).size ≤ (T n).size + (T n).size := nat_size_mul_le (T n) (T n)
      have h4 : (T n).size ≤ T n := nat_size_le_self (T n)
      have h5 : (S n).size = (encNat (S n)).length := by simp [Nat.size_eq_bits_len]
      omega
    have h1_le : (encList encIntBin st.1).length ≤
        (lowDegNonConstSubsets n d).length * (2 * (2 * T n + (encNat (S n)).length + 1) + 1) := by
      rw [← hinv.1]
      refine length_encList_le encIntBin st.1 fun z hz ↦ hB_size z ?_
      have h1 := hinv.2.2.1 z hz
      have h2 : i ≤ T n * T n := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right (S n) h2)
    have h2_le : (encList encIntBin st.2).length ≤
        (lowDegNonConstSubsets n d).length * (2 * (2 * T n + (encNat (S n)).length + 1) + 1) := by
      rw [← hinv.2.1]
      refine length_encList_le encIntBin st.2 fun z hz ↦ hB_size z ?_
      have h1 := hinv.2.2.2 z hz
      have h2 : i * i ≤ T n * T n := Nat.mul_le_mul hi hi
      exact h1.trans (Nat.mul_le_mul_right (S n) h2)
    have hp := length_encPair (enc₁ := encW) (enc₂ := encW) st
    have heh : (lowDegNonConstSubsets n d).length * (2 * (2 * T n + (encNat (S n)).length + 1) +
      1) ≤
        (lowDegNonConstSubsets n d).length * (4 * (2 * T n + (encNat (S n)).length) + 7) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [encSt, encW, sizeBound] at hp h1_le h2_le ⊢
    omega

/-- Exact distributional identity for `pptRunSGD`: its output is a deterministic function of
`T n` i.i.d. draws from `plantedClique n qApprox`, whose second component divided by `T * S`
equals `quantSgdAvg` of `quantDualStep`. -/
theorem eval_pptRunSGD_eq (d : ℕ) (qNum : ℕ → ℕ → ℕ) (wP D_δ T S M_η : ℕ → ℕ) (n : ℕ)
    (hD : 0 < D_δ n) (hT : 0 < T n) (hS : 0 < S n) (hM : 0 < M_η n) :
    let qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
    let hq0 : 0 ≤ qApprox := by positivity
    let hq1 : qApprox ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wP n : ℕ) : ℝ))]
      exact_mod_cast min_le_left _ _
    let P_approx := plantedClique n qApprox hq0 hq1
    let intFold : ∀ {t : ℕ}, (Fin t → GraphBits n) → List ℤ × List ℤ :=
      fun {t} S_tr ↦
        (List.ofFn S_tr).foldl
          (fun st G ↦ sgdIntStep n (D_δ n) (S n) (M_η n) (lowDegNonConstSubsets n d) st
            (encodeGraphBits n G))
          (List.replicate (lowDegNonConstSubsets n d).length 0,
           List.replicate (lowDegNonConstSubsets n d).length 0)
    ProbComp.eval (pptRunSGD d qNum wP D_δ T S M_η n) =
      (iidPMF (T n) P_approx).map intFold ∧
    (∀ S_tr : Fin (T n) → GraphBits n,
      (intFold S_tr).1.length = (lowDegTractableBasis n d).dim ∧
      (intFold S_tr).2.length = (lowDegTractableBasis n d).dim ∧
      vecOfIntList n d (T n * S n) (intFold S_tr).2 =
        quantSgdAvg (quantDualStep n d (D_δ n) (S n) (M_η n) hD) S_tr) := by
  intro qApprox hq0 hq1 P_approx intFold
  have hSR : (0 : ℝ) < (S n : ℝ) := Nat.cast_pos.mpr hS
  have hTR : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr hT
  let subs := lowDegNonConstSubsets n d
  let stepBits (st : List ℤ × List ℤ) (gBits : List Bool) : List ℤ × List ℤ :=
    sgdIntStep n (D_δ n) (S n) (M_η n) subs st gBits
  let init : List ℤ × List ℤ := (List.replicate subs.length 0, List.replicate subs.length 0)
  have heval_step : ProbComp.eval (sampleApproxPlantedCliqueBits n (wP n) (qNum n (wP n))) =
      P_approx.map (encodeGraphBits n) := by
    obtain ⟨hq0', hq1', hlaw⟩ := eval_sampleApproxPlantedCliqueBits n (wP n) (qNum n (wP n))
    exact hlaw
  have hiter : ∀ t : ℕ,
      ProbComp.eval (OracleComp.iterate t
        (fun st ↦ do
          let gBits ← sampleApproxPlantedCliqueBits n (wP n) (qNum n (wP n))
          return stepBits st gBits) init) =
      (iidPMF t P_approx).map (fun S_tr : Fin t → GraphBits n ↦
        (List.ofFn S_tr).foldl (fun st G ↦ stepBits st (encodeGraphBits n G)) init) := by
    intro t
    induction t with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbComp.eval_pure, List.ofFn_zero, List.foldl_nil]
      exact (PMF.map_const _ _).symm
    | succ t ih =>
      rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih, iidPMF_succ_eq_snoc,
        PMF.map_bind, PMF.bind_map]
      congr 1; funext S_tr
      simp only [Function.comp_apply, ProbComp.eval_bind, ProbComp.eval_pure, heval_step,
        PMF.bind_map, PMF.map_comp]
      change (P_approx.map fun G ↦ stepBits ((List.ofFn S_tr).foldl _ init) (encodeGraphBits n G)) =
        (P_approx.map fun G ↦ (List.ofFn (Fin.snoc S_tr G : Fin (t + 1) →
          GraphBits n)).foldl _ init)
      congr 1; funext G
      rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
      have hinit_eq : (List.ofFn fun i : Fin t ↦ (Fin.snoc S_tr G : Fin (t + 1) → GraphBits n)
          i.castSucc) = List.ofFn S_tr := by
        congr 1; funext i; simp
      rw [hinit_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨hiter (T n), ?_⟩
  let realStep := quantDualStep n d (D_δ n) (S n) (M_η n) hD
  have hfold_props : ∀ {t : ℕ} (S_tr : Fin t → GraphBits n),
      (intFold S_tr).1.length = (lowDegTractableBasis n d).dim ∧
      (intFold S_tr).2.length = (lowDegTractableBasis n d).dim ∧
      vecOfIntList n d (S n) (intFold S_tr).1 = quantSgdIter realStep S_tr ∧
      vecOfIntList n d (S n) (intFold S_tr).2 = quantSgdSum realStep S_tr := by
    intro t
    induction t with
    | zero =>
      intro S_tr
      have hlen := length_lowDegNonConstSubsets n d
      refine ⟨by simp [intFold, hlen], by simp [intFold, hlen], ?_, ?_⟩
      · ext i
        simp [intFold, vecOfIntList, quantSgdIter, List.getD_eq_getElem?_getD, hlen]
      · ext i
        simp [intFold, vecOfIntList, quantSgdSum, List.getD_eq_getElem?_getD, hlen]
    | succ t ih =>
      intro S_tr
      obtain ⟨h1, h2, hv1, hv2⟩ := ih (Fin.init S_tr)
      have hofFn : List.ofFn S_tr = List.ofFn (Fin.init S_tr) ++ [S_tr (Fin.last t)] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      have hstep_eq : intFold S_tr =
          stepBits (intFold (Fin.init S_tr)) (encodeGraphBits n (S_tr (Fin.last t))) := by
        simp only [intFold, hofFn, List.foldl_append, List.foldl_cons, List.foldl_nil, stepBits,
          subs]
      have hlen := length_lowDegNonConstSubsets n d
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]; simp [stepBits, sgdIntStep, subs, hlen, h1]
      · rw [hstep_eq]; simp [stepBits, sgdIntStep, subs, h1, h2]
      · rw [hstep_eq, quantSgdIter, ← hv1]
        exact (quantDualStep_vecOfIntList_eq hD hS hM h1 (S_tr (Fin.last t))).symm
      · rw [hstep_eq, quantSgdSum, ← hv1, ← hv2]
        ext i
        have hlt2 : i.val <
            ((intFold (Fin.init S_tr)).2.zip (intFold (Fin.init S_tr)).1).length := by
          simp [h1, h2, i.isLt]
        have hget : (stepBits (intFold (Fin.init S_tr))
              (encodeGraphBits n (S_tr (Fin.last t)))).2.getD i.val 0 =
            (intFold (Fin.init S_tr)).2.getD i.val 0 +
              (intFold (Fin.init S_tr)).1.getD i.val 0 := by
          simp only [stepBits, sgdIntStep, List.getD_eq_getElem?_getD,
            show i.val < (((intFold (Fin.init S_tr)).2.zip (intFold (Fin.init S_tr)).1).map
              fun p ↦ p.1 + p.2).length by simpa using hlt2,
            List.getElem?_eq_getElem, Option.getD_some, List.getElem_map, List.getElem_zip,
            h1, h2, i.isLt]
        simp only [vecOfIntList, PiLp.add_apply, WithLp.ofLp_toLp, hget, Int.cast_add, add_div]
  intro S_tr
  obtain ⟨h1, h2, _, hv2⟩ := hfold_props S_tr
  refine ⟨h1, h2, ?_⟩
  rw [quantSgdAvg, ← hv2]
  ext i
  simp only [vecOfIntList, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Nat.cast_mul]
  field_simp [hTR.ne', hSR.ne']

end IntQuadSGD

end Papers.arxiv_2505_01990
