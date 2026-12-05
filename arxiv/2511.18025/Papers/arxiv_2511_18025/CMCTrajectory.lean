module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18025.CouplingMarkovChain
public import Papers.arxiv_2511_18025.CorrelationDegree

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Multivariate Coupling Markov Chain Trajectory Law and CMC Leakage Coefficient

This module constructs the genuine multivariate Markovian trajectory law of a Coupling Markov
Chain (CMC) and formalizes the bounded coupling family $\mathbf{\Lambda}(\lambda)$, the CMC
leakage coefficient $\Phi(\lambda, \boldsymbol{A}_t)$ (Definition 11, `def:cmc-coeff`), and
non-collapse, strict AoI-decay, and coupling-dependence theorems on the Section VII.A two-user
binary CMC of Luo, Zhang, Xu, Chen, and Huang, *Correlated-Sequence Differential Privacy*
(`arXiv:2511.18025v1`), under standard Lean axioms.

## Main definitions

- `CMCTransitionBlocks`, `CouplingMarkovChain.toTransitionBlocks`,
  `CMCTransitionBlocks.withCouplingWeight`, `twoUserBinaryTransitionBlocks`: column-stochastic
  transition blocks separated from coupling weights.
- `CouplingMarkovChain.userTransProb`, `CouplingMarkovChain.snapshotTransPMF`, `productSlicePMF`,
  `CouplingMarkovChain.trajectoryPMF`: multivariate one-step Markov kernel and finite-horizon
  trajectory PMF of a CMC.
- `cmcUserMarginal`, `IsCMCTrajectoryLaw`: single-user time marginals and exact CMC trajectory
  law predicate.
- `cmcBoundedFamily`, `cmcLeakageCoeff`: bounded off-diagonal coupling family
  $\mathbf{\Lambda}(\lambda)$ and CMC leakage coefficient $\Phi(\lambda, \boldsymbol{A}_t)$.

## Main results

- `CouplingMarkovChain.trajectoryPMF_sliceMarginal_zero`,
  `CouplingMarkovChain.trajectoryPMF_sliceMarginal_succ`: exact snapshot marginal recursion.
- `IsCMCTrajectoryLaw.cmcUserMarginal_succ`, `IsCMCTrajectoryLaw.cmcUserMarginal_eq_step`:
  one-step and $n$-step marginal evolution matching `CouplingMarkovChain.step`.
- `hasIndependentSources_trajectoryPMF_of_offDiag_zero`,
  `hasCorrelationDegree_cmcBoundedFamily_zero`: source independence and correlation degree $k = 1$
  at zero off-diagonal coupling $\lambda = 0$.
- `cmcLeakageCoeff_twoUserBinary_fresh`, `cmcLeakageCoeff_twoUserBinary_aged_le`,
  `cmcLeakageCoeff_twoUserBinary_aged_lt_fresh`, `cmcLeakageCoeff_twoUserBinary_zero_singleton`,
  `cmcLeakageCoeff_twoUserBinary_zero_lt_one`: exact fresh value $1$, aged upper bound $40/49$,
  strict AoI decay, exact singleton uncoupled value $2/5$, and strict coupling separation
  $\Phi(0, \mathbf{1}) \le 16/25 < 20/29 \le \Phi(1, \mathbf{1})$.
-/

public section

namespace Papers.arxiv_2511_18025

open Matrix Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Transition block families -/

section TransitionBlocks

/-- A family of column-stochastic transition blocks $P^{(jk)} \in \mathbb{R}^{m \times m}$ on `s`
sequences with `m` states, separated from the coupling weight matrix $\lambda$. -/
@[ext]
structure CMCTransitionBlocks (s m : ℕ) : Type where
  /-- Cross-sequence transition matrix $P^{(jk)} \in \mathbb{R}^{m \times m}$ from sequence $k$
  to sequence $j$. -/
  block : Fin s → Fin s → Matrix (Fin m) (Fin m) ℝ
  /-- Entrywise nonnegativity of each transition block $P^{(jk)}$. -/
  block_nonneg : ∀ j k a b, 0 ≤ block j k a b
  /-- Unit column-sum condition $\sum_a P^{(jk)}_{a,b} = 1$ for every $j, k, b$. -/
  block_colSum : ∀ j k b, ∑ a : Fin m, block j k a b = 1

variable {s m : ℕ}

/-- Extract the underlying transition blocks from a `CouplingMarkovChain`. -/
def CouplingMarkovChain.toTransitionBlocks (C : CouplingMarkovChain s m) :
    CMCTransitionBlocks s m where
  block := C.transitionBlock
  block_nonneg := C.transitionBlock_nonneg
  block_colSum := C.transitionBlock_colSum

/-- Combine a transition block family `P` with a row-stochastic coupling weight matrix `W` to
produce a `CouplingMarkovChain`. -/
def CMCTransitionBlocks.withCouplingWeight (P : CMCTransitionBlocks s m)
    (W : Matrix (Fin s) (Fin s) ℝ) (hW : IsStochasticMatrix W) :
    CouplingMarkovChain s m where
  transitionBlock := P.block
  couplingWeight := W
  transitionBlock_nonneg := P.block_nonneg
  transitionBlock_colSum := P.block_colSum
  couplingWeight_stochastic := hW

@[simp]
lemma CouplingMarkovChain.toTransitionBlocks_block (C : CouplingMarkovChain s m) :
    C.toTransitionBlocks.block = C.transitionBlock := by rfl

@[simp]
lemma CMCTransitionBlocks.withCouplingWeight_transitionBlock (P : CMCTransitionBlocks s m)
    (W : Matrix (Fin s) (Fin s) ℝ) (hW : IsStochasticMatrix W) :
    (P.withCouplingWeight W hW).transitionBlock = P.block := by rfl

@[simp]
lemma CMCTransitionBlocks.withCouplingWeight_couplingWeight (P : CMCTransitionBlocks s m)
    (W : Matrix (Fin s) (Fin s) ℝ) (hW : IsStochasticMatrix W) :
    (P.withCouplingWeight W hW).couplingWeight = W := by rfl

/-- The Section VII.A two-user binary transition block family, with all four blocks equal to
`twoUserBinaryTransition`. -/
noncomputable def twoUserBinaryTransitionBlocks : CMCTransitionBlocks 2 2 where
  block := fun _ _ ↦ twoUserBinaryTransition
  block_nonneg := fun _ _ a b ↦ isStochasticMatrix_twoUserBinaryTransition.nonneg a b
  block_colSum := fun _ _ b ↦ by
    simpa using isStochasticMatrix_twoUserBinaryTransition_transpose.row_sum b

@[simp]
lemma twoUserBinaryTransitionBlocks_block (j k : Fin 2) :
    twoUserBinaryTransitionBlocks.block j k = twoUserBinaryTransition := by rfl

end TransitionBlocks

/-! ### 2. Genuine multivariate Markov kernel and trajectory PMF -/

section MultivariateKernel

variable {s m : ℕ}

/-- One-step transition probability for user `j` to move to state `a` given snapshot `x`:
$\Pr[X_{n+1}^{(j)} = a \mid X_n = x] = \sum_k \lambda_{jk} P^{(jk)}_{a, x_k}$. -/
def CouplingMarkovChain.userTransProb (C : CouplingMarkovChain s m) (j : Fin s)
    (x : Fin s → Fin m) (a : Fin m) : ℝ :=
  ∑ k : Fin s, C.couplingWeight j k * C.transitionBlock j k a (x k)

/-- Pointwise evaluation of `CouplingMarkovChain.userTransProb`. -/
lemma CouplingMarkovChain.userTransProb_apply (C : CouplingMarkovChain s m) (j : Fin s)
    (x : Fin s → Fin m) (a : Fin m) :
    C.userTransProb j x a = ∑ k : Fin s, C.couplingWeight j k * C.transitionBlock j k a (x k) := by
  rfl

/-- Every one-step user transition probability is nonnegative. -/
lemma CouplingMarkovChain.userTransProb_nonneg (C : CouplingMarkovChain s m) (j : Fin s)
    (x : Fin s → Fin m) (a : Fin m) : 0 ≤ C.userTransProb j x a :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (C.couplingWeight_nonneg j k) (C.transitionBlock_nonneg j k a (x k))

/-- For each user `j` and snapshot `x`, `C.userTransProb j x` sums to `1` over `Fin m`. -/
lemma CouplingMarkovChain.sum_userTransProb_eq_one (C : CouplingMarkovChain s m) (j : Fin s)
    (x : Fin s → Fin m) : ∑ a : Fin m, C.userTransProb j x a = 1 := by
  simp only [userTransProb_apply]
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin s, ∑ a : Fin m, C.couplingWeight j k * C.transitionBlock j k a (x k)
        = ∑ k : Fin s, C.couplingWeight j k * ∑ a : Fin m, C.transitionBlock j k a (x k) :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ k : Fin s, C.couplingWeight j k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [C.transitionBlock_colSum j k (x k), mul_one]
    _ = 1 := C.couplingWeight_rowSum j

private lemma CouplingMarkovChain.sum_ofReal_userTransProb_eq_one (C : CouplingMarkovChain s m)
    (j : Fin s) (x : Fin s → Fin m) :
    ∑ a : Fin m, ENNReal.ofReal (C.userTransProb j x a) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ C.userTransProb_nonneg j x a),
    C.sum_userTransProb_eq_one j x, ENNReal.ofReal_one]

private lemma pmf_fintype_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 :=
  (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by omega

/-- One-step snapshot transition PMF of a CMC: conditionally on $X_n = x$, the coordinates of
$X_{n+1}$ are drawn independently with marginals `C.userTransProb j x`. -/
noncomputable def CouplingMarkovChain.snapshotTransPMF (C : CouplingMarkovChain s m)
    (x : Fin s → Fin m) : PMF (Fin s → Fin m) :=
  PMF.ofFintype (fun y ↦ ∏ j : Fin s, ENNReal.ofReal (C.userTransProb j x (y j))) (by
    rw [← Fintype.prod_sum (fun j a ↦ ENNReal.ofReal (C.userTransProb j x a))]
    exact Finset.prod_eq_one fun j _ ↦ C.sum_ofReal_userTransProb_eq_one j x)

/-- Pointwise evaluation of `CouplingMarkovChain.snapshotTransPMF`. -/
lemma CouplingMarkovChain.snapshotTransPMF_apply (C : CouplingMarkovChain s m)
    (x y : Fin s → Fin m) :
    C.snapshotTransPMF x y = ∏ j : Fin s, ENNReal.ofReal (C.userTransProb j x (y j)) := by
  exact PMF.ofFintype_apply _ y

private lemma CouplingMarkovChain.snapshotTransPMF_map_eval (C : CouplingMarkovChain s m)
    (x : Fin s → Fin m) (j : Fin s) (a : Fin m) :
    ((C.snapshotTransPMF x).map fun y ↦ y j) a = ENNReal.ofReal (C.userTransProb j x a) := by
  rw [PMF.map_apply, tsum_fintype]
  let g : Fin s → Fin m → ℝ≥0∞ := fun i b ↦
    if i = j then (if a = b then ENNReal.ofReal (C.userTransProb j x a) else 0)
    else ENNReal.ofReal (C.userTransProb i x b)
  trans ∑ y : Fin s → Fin m, ∏ i : Fin s, g i (y i)
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : a = y j
    · simp only [hy, ↓reduceIte, C.snapshotTransPMF_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = j
      · subst hi; simp [g, hy]
      · simp [g, hi]
    · simp only [hy, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hy])).symm
  · rw [← Fintype.prod_sum g]
    have hfac : ∀ i : Fin s, (∑ b : Fin m, g i b) =
        if i = j then ENNReal.ofReal (C.userTransProb j x a) else 1 := fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp only [g, ↓reduceIte]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]; simp
      · simp only [g, hi, ↓reduceIte]; exact C.sum_ofReal_userTransProb_eq_one i x
    simp [hfac]

/-- Product initial snapshot PMF on `Fin s → Fin m` built from independent per-user PMFs `μ₀`. -/
noncomputable def productSlicePMF {s m : ℕ} (μ₀ : Fin s → PMF (Fin m)) : PMF (Fin s → Fin m) :=
  PMF.ofFintype (fun x ↦ ∏ j : Fin s, μ₀ j (x j)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ ↦ pmf_fintype_sum_eq_one (μ₀ j))

/-- Pointwise evaluation of `productSlicePMF`. -/
lemma productSlicePMF_apply {s m : ℕ} (μ₀ : Fin s → PMF (Fin m)) (x : Fin s → Fin m) :
    productSlicePMF μ₀ x = ∏ j : Fin s, μ₀ j (x j) := by
  exact PMF.ofFintype_apply _ x

private def finSuccInitLastEquiv {α : Type*} (T : ℕ) : (Fin (T + 1) → α) ≃ (Fin T → α) × α where
  toFun X := (fun i ↦ X i.castSucc, X (Fin.last T))
  invFun p := Fin.snoc p.1 p.2
  left_inv X := funext <| Fin.lastCases (by simp) fun j ↦ by simp
  right_inv p := by ext i <;> simp

private def finSuccHeadTailEquiv {α : Type*} (T : ℕ) : (Fin (T + 1) → α) ≃ α × (Fin T → α) where
  toFun X := (X 0, fun i ↦ X i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv X := funext <| Fin.cases (by simp) fun j ↦ by simp
  right_inv p := by ext i <;> simp

private lemma markovChain_sum_eq_one {α : Type*} [Fintype α] (K : α → PMF α) :
    ∀ (T : ℕ) (μ₀ : PMF α),
      ∑ X : Fin (T + 1) → α, μ₀ (X 0) * ∏ n : Fin T, K (X n.castSucc) (X n.succ) = 1
  | 0, μ₀ => by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ (fun x ↦ μ₀ x) (fun _ ↦ by simp)]
    exact pmf_fintype_sum_eq_one μ₀
  | T + 1, μ₀ => by
    have hsplit :
        (∑ X : Fin (T + 2) → α, μ₀ (X 0) * ∏ n : Fin (T + 1), K (X n.castSucc) (X n.succ)) =
        ∑ p : (Fin (T + 1) → α) × α,
          (μ₀ (p.1 0) * ∏ n : Fin T, K (p.1 n.castSucc) (p.1 n.succ)) * K (p.1 (Fin.last T)) p.2 :=
      Fintype.sum_equiv (finSuccInitLastEquiv (T + 1)) _ _ fun X ↦ by
        rw [Fin.prod_univ_castSucc, ← mul_assoc]; rfl
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, pmf_fintype_sum_eq_one, mul_one]
    exact markovChain_sum_eq_one K T μ₀

/-- Genuine finite-horizon Markovian trajectory PMF of a Coupling Markov Chain `C` starting from
initial snapshot distribution `μ₀`. -/
noncomputable def CouplingMarkovChain.trajectoryPMF (C : CouplingMarkovChain s m) :
    (T : ℕ) → PMF (Fin s → Fin m) → PMF (Fin T → Fin s → Fin m)
  | 0, _ => PMF.ofFintype (fun _ ↦ 1) (by simp)
  | T + 1, μ₀ =>
    PMF.ofFintype
      (fun X ↦ μ₀ (X 0) * ∏ n : Fin T, C.snapshotTransPMF (X n.castSucc) (X n.succ))
      (markovChain_sum_eq_one C.snapshotTransPMF T μ₀)

/-- Pointwise evaluation of `C.trajectoryPMF 0 μ₀`. -/
lemma CouplingMarkovChain.trajectoryPMF_zero_apply (C : CouplingMarkovChain s m)
    (μ₀ : PMF (Fin s → Fin m)) (X : Fin 0 → Fin s → Fin m) :
    C.trajectoryPMF 0 μ₀ X = 1 := by
  exact PMF.ofFintype_apply _ X

/-- Pointwise Markov factorization of `C.trajectoryPMF (T + 1) μ₀`. -/
lemma CouplingMarkovChain.trajectoryPMF_succ_apply (C : CouplingMarkovChain s m) (T : ℕ)
    (μ₀ : PMF (Fin s → Fin m)) (X : Fin (T + 1) → Fin s → Fin m) :
    C.trajectoryPMF (T + 1) μ₀ X =
      μ₀ (X 0) * ∏ n : Fin T, C.snapshotTransPMF (X n.castSucc) (X n.succ) := by
  exact PMF.ofFintype_apply _ X

private lemma CouplingMarkovChain.trajectoryPMF_map_castSucc (C : CouplingMarkovChain s m) (T : ℕ)
    (μ₀ : PMF (Fin s → Fin m)) :
    (C.trajectoryPMF (T + 2) μ₀).map (fun X (i : Fin (T + 1)) ↦ X i.castSucc) =
      C.trajectoryPMF (T + 1) μ₀ := by
  ext Y
  rw [PMF.map_apply, tsum_fintype, C.trajectoryPMF_succ_apply]
  rw [Fintype.sum_equiv (finSuccInitLastEquiv (T + 1)) _
    (fun p ↦ if Y = p.1 then
      (μ₀ (p.1 0) * ∏ n : Fin T, C.snapshotTransPMF (p.1 n.castSucc) (p.1 n.succ)) *
        C.snapshotTransPMF (p.1 (Fin.last T)) p.2 else 0) (fun X ↦ by
        simp only [finSuccInitLastEquiv, Equiv.coe_fn_mk]
        by_cases hY : Y = fun i ↦ X i.castSucc
        · simp only [hY, ↓reduceIte, C.trajectoryPMF_succ_apply, Fin.prod_univ_castSucc,
            ← mul_assoc, Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
        · simp only [hY, ↓reduceIte])]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single Y (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp only [↓reduceIte, ← Finset.mul_sum, pmf_fintype_sum_eq_one, mul_one]

private lemma CouplingMarkovChain.trajectoryPMF_map_succ (C : CouplingMarkovChain s m) (T : ℕ)
    (μ₀ : PMF (Fin s → Fin m)) :
    (C.trajectoryPMF (T + 2) μ₀).map (fun X (i : Fin (T + 1)) ↦ X i.succ) =
      C.trajectoryPMF (T + 1) (μ₀.bind C.snapshotTransPMF) := by
  ext Y
  rw [PMF.map_apply, tsum_fintype, C.trajectoryPMF_succ_apply, PMF.bind_apply, tsum_fintype]
  rw [Fintype.sum_equiv (finSuccHeadTailEquiv (T + 1)) _
    (fun p ↦ if Y = p.2 then
      (μ₀ p.1 * C.snapshotTransPMF p.1 (p.2 0)) *
        ∏ n : Fin T, C.snapshotTransPMF (p.2 n.castSucc) (p.2 n.succ) else 0) (fun X ↦ by
        simp only [finSuccHeadTailEquiv, Equiv.coe_fn_mk]
        by_cases hY : Y = fun i ↦ X i.succ
        · simp only [hY, ↓reduceIte, C.trajectoryPMF_succ_apply, Fin.prod_univ_succ, ← mul_assoc,
            Fin.castSucc_zero, Fin.succ_castSucc]
        · simp only [hY, ↓reduceIte])]
  rw [Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single Y (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp only [↓reduceIte, ← Finset.sum_mul]

/-- The time-`0` snapshot marginal of `C.trajectoryPMF (T + 1) μ₀` equals `μ₀`. -/
@[simp]
theorem CouplingMarkovChain.trajectoryPMF_sliceMarginal_zero (C : CouplingMarkovChain s m) :
    ∀ (T : ℕ) (μ₀ : PMF (Fin s → Fin m)), sliceMarginal (C.trajectoryPMF (T + 1) μ₀) 0 = μ₀
  | 0, μ₀ => by
    ext x
    rw [sliceMarginal_apply_sum,
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin s → Fin m)) _
        (fun y ↦ if y = x then μ₀ y else 0) (fun X ↦ by
          by_cases hX : X 0 = x
          · rw [Set.indicator_of_mem hX, C.trajectoryPMF_succ_apply]; simp [hX]
          · rw [Set.indicator_of_notMem hX]; simp [hX])]
    rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  | T + 1, μ₀ => by
    have hcomp : sliceMarginal (C.trajectoryPMF (T + 2) μ₀) 0 =
        sliceMarginal ((C.trajectoryPMF (T + 2) μ₀).map
          (fun X (i : Fin (T + 1)) ↦ X i.castSucc)) 0 := by
      rw [sliceMarginal_def, sliceMarginal_def, PMF.map_comp]; rfl
    rw [hcomp, C.trajectoryPMF_map_castSucc, C.trajectoryPMF_sliceMarginal_zero T μ₀]

/-- Snapshot marginal recursion for `C.trajectoryPMF`: the time-`n.succ` slice marginal equals the
one-step kernel pushforward `(sliceMarginal ... n.castSucc).bind C.snapshotTransPMF`. -/
theorem CouplingMarkovChain.trajectoryPMF_sliceMarginal_succ (C : CouplingMarkovChain s m) :
    ∀ (T : ℕ) (μ₀ : PMF (Fin s → Fin m)) (n : Fin T),
      sliceMarginal (C.trajectoryPMF (T + 1) μ₀) n.succ =
        (sliceMarginal (C.trajectoryPMF (T + 1) μ₀) n.castSucc).bind C.snapshotTransPMF
  | 0, _, n => Fin.elim0 n
  | T + 1, μ₀, n => by
    refine Fin.cases ?_ ?_ n
    · have h1 : sliceMarginal (C.trajectoryPMF (T + 2) μ₀) (0 : Fin (T + 1)).succ =
          sliceMarginal ((C.trajectoryPMF (T + 2) μ₀).map
            (fun X (i : Fin (T + 1)) ↦ X i.succ)) 0 := by
        rw [sliceMarginal_def, sliceMarginal_def, PMF.map_comp]; rfl
      rw [h1, C.trajectoryPMF_map_succ, C.trajectoryPMF_sliceMarginal_zero,
        show (0 : Fin (T + 1)).castSucc = (0 : Fin (T + 2)) from rfl,
        C.trajectoryPMF_sliceMarginal_zero]
    · intro k
      have hsucc : sliceMarginal (C.trajectoryPMF (T + 2) μ₀) k.succ.succ =
          sliceMarginal ((C.trajectoryPMF (T + 2) μ₀).map
            (fun X (i : Fin (T + 1)) ↦ X i.succ)) k.succ := by
        rw [sliceMarginal_def, sliceMarginal_def, PMF.map_comp]; rfl
      have hcast : sliceMarginal (C.trajectoryPMF (T + 2) μ₀) k.succ.castSucc =
          sliceMarginal ((C.trajectoryPMF (T + 2) μ₀).map
            (fun X (i : Fin (T + 1)) ↦ X i.succ)) k.castSucc := by
        rw [sliceMarginal_def, sliceMarginal_def, PMF.map_comp]; rfl
      rw [hsucc, hcast, C.trajectoryPMF_map_succ]
      exact C.trajectoryPMF_sliceMarginal_succ T (μ₀.bind C.snapshotTransPMF) k

/-- Explicit time-`1` slice marginal for a two-step CMC trajectory `C.trajectoryPMF 2 μ`. -/
theorem CouplingMarkovChain.sliceMarginal_trajectoryPMF_two {s m : ℕ}
    (C : CouplingMarkovChain s m) (μ : PMF (Fin s → Fin m)) (y : Fin s → Fin m) :
    sliceMarginal (C.trajectoryPMF 2 μ) 1 y =
      ∑ x : Fin s → Fin m, μ x * C.snapshotTransPMF x y := by
  have h1 := congrArg (fun p : PMF (Fin s → Fin m) ↦ p y)
    (C.trajectoryPMF_sliceMarginal_succ 1 μ 0)
  simpa [PMF.bind_apply, tsum_fintype] using h1

/-- Explicit time-`0` posterior given time-`1` snapshot `y` for a two-step CMC trajectory
`C.trajectoryPMF 2 μ`. -/
theorem CouplingMarkovChain.condAgedPMF_trajectoryPMF_two_one {s m : ℕ}
    (C : CouplingMarkovChain s m) (μ : PMF (Fin s → Fin m)) (y : Fin s → Fin m)
    (hy : sliceMarginal (C.trajectoryPMF 2 μ) 1 y ≠ 0) (z : Fin s → Fin m) :
    condAgedPMF (C.trajectoryPMF 2 μ) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) y hy z =
      (μ z * C.snapshotTransPMF z y) / sliceMarginal (C.trajectoryPMF 2 μ) 1 y := by
  rw [condAgedPMF_apply, tsum_fintype]
  have hsnap_eq : ∀ X : Fin 2 → Fin s → Fin m,
      franAgedSnapshot (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) X = X 0 := fun X ↦ by
    ext i
    rw [franAgedSnapshot_apply]
    have hidx : franAgedIndex (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) i = 0 := by ext; simp
    rw [hidx]
  let X₀ : Fin 2 → Fin s → Fin m := fun u ↦ if u = 0 then z else y
  have hX0 : X₀ 0 = z := by simp [X₀]
  have hX1 : X₀ 1 = y := by simp [X₀]
  rw [Finset.sum_eq_single X₀]
  · rw [Set.indicator_of_mem (show franAgedSnapshot (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) X₀ = z
        by rw [hsnap_eq, hX0]),
      condDatabasePMF_apply_of_eq _ _ _ _ hX1, C.trajectoryPMF_succ_apply, Fin.prod_univ_one]
    simp [hX0, hX1]
  · intro X _ hne
    by_cases h0 : X 0 = z
    · by_cases h1 : X 1 = y
      · exfalso
        apply hne
        ext u i
        rcases fin2_cases u with rfl | rfl
        · simp [hX0, h0]
        · simp [hX1, h1]
      · by_cases hmem : franAgedSnapshot (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) X = z
        · rw [Set.indicator_of_mem hmem, condDatabasePMF_apply_of_ne _ _ _ _ h1]
        · exact Set.indicator_of_notMem hmem _
    · exact Set.indicator_of_notMem
        (show franAgedSnapshot (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) X ≠ z by
          rw [hsnap_eq]; exact h0) _
  · intro h; exact absurd (Finset.mem_univ X₀) h

end MultivariateKernel

/-! ### 3. 1-D marginals, `IsCMCTrajectoryLaw`, and source independence -/

section TrajectoryLaw

/-- Real-valued single-sequence marginal distribution $\boldsymbol{\pi}_n^{(j)}(a)$ at slot
`n : Fin T` and sequence `j : Fin s` induced by a joint trajectory law `π`. -/
noncomputable def cmcUserMarginal {s m T : ℕ} (π : PMF (Fin T → Fin s → Fin m))
    (n : Fin T) (j : Fin s) (a : Fin m) : ℝ :=
  ((π.map fun X ↦ X n j) a).toReal

/-- Pointwise evaluation of `cmcUserMarginal`. -/
lemma cmcUserMarginal_apply {s m T : ℕ} (π : PMF (Fin T → Fin s → Fin m))
    (n : Fin T) (j : Fin s) (a : Fin m) :
    cmcUserMarginal π n j a = ((π.map fun X ↦ X n j) a).toReal := by rfl

/-- For every slot `n` and sequence `j`, `cmcUserMarginal π n j` is a probability distribution on
`Fin m`. -/
lemma cmcUserMarginal_isProbDist {s m T : ℕ} (π : PMF (Fin T → Fin s → Fin m))
    (n : Fin T) (j : Fin s) : IsProbDist (cmcUserMarginal π n j) := by
  let μ := π.map fun X ↦ X n j
  refine isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hsum := ENNReal.tsum_toReal_eq fun a : Fin m ↦ μ.apply_ne_top a
  rw [μ.tsum_coe, ENNReal.toReal_one, tsum_fintype] at hsum
  exact hsum.symm

/-- Predicate asserting that `π : PMF (Fin T → Fin s → Fin m)` is the genuine finite-horizon
Markovian trajectory law of `C` for some initial snapshot distribution `μ₀`. -/
def IsCMCTrajectoryLaw {s m T : ℕ} (C : CouplingMarkovChain s m)
    (π : PMF (Fin T → Fin s → Fin m)) : Prop :=
  ∃ μ₀ : PMF (Fin s → Fin m), π = C.trajectoryPMF T μ₀

/-- Characterization of `IsCMCTrajectoryLaw`. -/
lemma isCMCTrajectoryLaw_iff {s m T : ℕ} (C : CouplingMarkovChain s m)
    (π : PMF (Fin T → Fin s → Fin m)) :
    IsCMCTrajectoryLaw C π ↔ ∃ μ₀ : PMF (Fin s → Fin m), π = C.trajectoryPMF T μ₀ := by rfl

private lemma cmcUserMarginal_eq_sliceMarginal {s m T : ℕ} (π : PMF (Fin T → Fin s → Fin m))
    (n : Fin T) (j : Fin s) (a : Fin m) :
    cmcUserMarginal π n j a = (((sliceMarginal π n).map fun x ↦ x j) a).toReal := by
  rw [cmcUserMarginal_apply, sliceMarginal_def, PMF.map_comp]; rfl

/-- One-step 1-D marginal evolution derived from the genuine multivariate Markov kernel of `C`:
$\boldsymbol{\pi}_{n+1}^{(j)}(a) = \sum_k \lambda_{jk} (P^{(jk)} \boldsymbol{\pi}_n^{(k)})(a)$. -/
theorem IsCMCTrajectoryLaw.cmcUserMarginal_succ {s m T : ℕ} {C : CouplingMarkovChain s m}
    {π : PMF (Fin T → Fin s → Fin m)} (hπ : IsCMCTrajectoryLaw C π)
    (n : ℕ) (hn : n + 1 < T) (j : Fin s) (a : Fin m) :
    cmcUserMarginal π ⟨n + 1, hn⟩ j a =
      C.stepVec (cmcUserMarginal π ⟨n, Nat.lt_of_succ_lt hn⟩) j a := by
  cases T with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ T' =>
    obtain ⟨μ₀, rfl⟩ := hπ
    let n' : Fin T' := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
    let ν := sliceMarginal (C.trajectoryPMF (T' + 1) μ₀) n'.castSucc
    have hsucc : sliceMarginal (C.trajectoryPMF (T' + 1) μ₀) ⟨n + 1, hn⟩ =
        ν.bind C.snapshotTransPMF := C.trajectoryPMF_sliceMarginal_succ T' μ₀ n'
    rw [cmcUserMarginal_eq_sliceMarginal, hsucc, PMF.map_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (ν.apply_ne_top x)
        (((C.snapshotTransPMF x).map fun y ↦ y j).apply_ne_top a)]
    have hterm : ∀ x : Fin s → Fin m,
        (ν x * ((C.snapshotTransPMF x).map fun y ↦ y j) a).toReal =
          (ν x).toReal * C.userTransProb j x a := fun x ↦ by
      rw [C.snapshotTransPMF_map_eval, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (C.userTransProb_nonneg j x a)]
    simp_rw [hterm, C.userTransProb_apply, Finset.mul_sum]
    rw [Finset.sum_comm, C.stepVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpull : (∑ x : Fin s → Fin m,
        (ν x).toReal * (C.couplingWeight j k * C.transitionBlock j k a (x k))) =
        C.couplingWeight j k * ∑ x : Fin s → Fin m, (ν x).toReal * C.transitionBlock j k a (x k) :=
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; congr 1
    simp only [mulVec, dotProduct]
    have hgroup : ∀ x : Fin s → Fin m, (ν x).toReal * C.transitionBlock j k a (x k) =
        ∑ b : Fin m, if b = x k then (ν x).toReal * C.transitionBlock j k a b else 0 := fun x ↦ by
      rw [Finset.sum_eq_single (x k) (fun _ _ hb ↦ by simp [hb]) (by simp)]; simp
    simp_rw [hgroup]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmarg : cmcUserMarginal (C.trajectoryPMF (T' + 1) μ₀) ⟨n, Nat.lt_of_succ_lt hn⟩ k b =
        ∑ x : Fin s → Fin m, if b = x k then (ν x).toReal else 0 := by
      rw [cmcUserMarginal_eq_sliceMarginal]
      change ((ν.map fun x ↦ x k) b).toReal = _
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs
        · exact ν.apply_ne_top x
        · simp]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hmarg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Multi-step 1-D marginal evolution: under `IsCMCTrajectoryLaw C π`, the time-`n` sequence
marginals equal `C.step n` applied to the initial sequence marginals at time `0`. -/
theorem IsCMCTrajectoryLaw.cmcUserMarginal_eq_step {s m T : ℕ} {C : CouplingMarkovChain s m}
    {π : PMF (Fin T → Fin s → Fin m)} (hπ : IsCMCTrajectoryLaw C π)
    (n : ℕ) (hn : n < T) :
    cmcUserMarginal π ⟨n, hn⟩ = C.step n (cmcUserMarginal π ⟨0, Nat.zero_lt_of_lt hn⟩) := by
  induction n with
  | zero => rw [CouplingMarkovChain.step_zero]
  | succ n ih =>
    ext j a
    rw [hπ.cmcUserMarginal_succ n hn j a, ih (Nat.lt_of_succ_lt hn), CouplingMarkovChain.step_succ]

private noncomputable def singleSourceTransPMF {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hnonneg : ∀ a b, 0 ≤ P a b) (hcol : ∀ b, ∑ a : Fin m, P a b = 1) (b : Fin m) :
    PMF (Fin m) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (P a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a b), hcol b, ENNReal.ofReal_one])

private lemma singleSourceTransPMF_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hnonneg : ∀ a b, 0 ≤ P a b) (hcol : ∀ b, ∑ a : Fin m, P a b = 1) (b a : Fin m) :
    singleSourceTransPMF P hnonneg hcol b a = ENNReal.ofReal (P a b) :=
  PMF.ofFintype_apply _ a

private noncomputable def singleSourceTrajectoryPMF {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hnonneg : ∀ a b, 0 ≤ P a b) (hcol : ∀ b, ∑ a : Fin m, P a b = 1) :
    (T : ℕ) → PMF (Fin m) → PMF (Fin T → Fin m)
  | 0, _ => PMF.ofFintype (fun _ ↦ 1) (by simp)
  | T + 1, ν₀ =>
    PMF.ofFintype
      (fun seq ↦ ν₀ (seq 0) * ∏ n : Fin T,
        singleSourceTransPMF P hnonneg hcol (seq n.castSucc) (seq n.succ))
      (markovChain_sum_eq_one (singleSourceTransPMF P hnonneg hcol) T ν₀)

private lemma singleSourceTrajectoryPMF_zero_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hnonneg : ∀ a b, 0 ≤ P a b) (hcol : ∀ b, ∑ a : Fin m, P a b = 1)
    (ν₀ : PMF (Fin m)) (seq : Fin 0 → Fin m) :
    singleSourceTrajectoryPMF P hnonneg hcol 0 ν₀ seq = 1 :=
  PMF.ofFintype_apply _ seq

private lemma singleSourceTrajectoryPMF_succ_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hnonneg : ∀ a b, 0 ≤ P a b) (hcol : ∀ b, ∑ a : Fin m, P a b = 1)
    (T : ℕ) (ν₀ : PMF (Fin m)) (seq : Fin (T + 1) → Fin m) :
    singleSourceTrajectoryPMF P hnonneg hcol (T + 1) ν₀ seq =
      ν₀ (seq 0) * ∏ n : Fin T,
        singleSourceTransPMF P hnonneg hcol (seq n.castSucc) (seq n.succ) :=
  PMF.ofFintype_apply _ seq

private lemma CouplingMarkovChain.userTransProb_of_offDiag_zero {s m : ℕ}
    (C : CouplingMarkovChain s m) (hW : ∀ j k, j ≠ k → C.couplingWeight j k = 0)
    (j : Fin s) (x : Fin s → Fin m) (a : Fin m) :
    C.userTransProb j x a = C.transitionBlock j j a (x j) := by
  have hdiag : C.couplingWeight j j = 1 := by
    have hrow := C.couplingWeight_rowSum j
    rwa [Finset.sum_eq_single j (fun k _ hk ↦ hW j k (Ne.symm hk)) (by simp)] at hrow
  rw [C.userTransProb_apply, Finset.sum_eq_single j
    (fun k _ hk ↦ by rw [hW j k (Ne.symm hk), zero_mul]) (by simp), hdiag, one_mul]

/-- When all off-diagonal coupling weights vanish ($\lambda_{jk} = 0$ for $j \neq k$) and the
initial snapshot distribution is a product across users, the CMC trajectory law satisfies
`HasIndependentSources`. -/
theorem hasIndependentSources_trajectoryPMF_of_offDiag_zero {s m T : ℕ}
    (C : CouplingMarkovChain s m) (μ₀ : Fin s → PMF (Fin m))
    (hW : ∀ j k, j ≠ k → C.couplingWeight j k = 0) :
    HasIndependentSources (C.trajectoryPMF T (productSlicePMF μ₀)) := by
  refine (hasIndependentSources_iff _).mpr
    ⟨fun j ↦ singleSourceTrajectoryPMF (C.transitionBlock j j)
      (C.transitionBlock_nonneg j j) (C.transitionBlock_colSum j j) T (μ₀ j), fun X ↦ ?_⟩
  cases T with
  | zero =>
    rw [C.trajectoryPMF_zero_apply]
    exact (Finset.prod_eq_one fun _ _ ↦ singleSourceTrajectoryPMF_zero_apply ..).symm
  | succ T' =>
    rw [C.trajectoryPMF_succ_apply, productSlicePMF_apply]
    have hstep :
        (∏ n : Fin T', C.snapshotTransPMF (X n.castSucc) (X n.succ)) =
          ∏ j : Fin s, ∏ n : Fin T',
            singleSourceTransPMF (C.transitionBlock j j) (C.transitionBlock_nonneg j j)
              (C.transitionBlock_colSum j j) (X n.castSucc j) (X n.succ j) := by
      calc
        (∏ n : Fin T', C.snapshotTransPMF (X n.castSucc) (X n.succ))
            = ∏ n : Fin T', ∏ j : Fin s,
                ENNReal.ofReal (C.userTransProb j (X n.castSucc) (X n.succ j)) :=
              Finset.prod_congr rfl fun n _ ↦ C.snapshotTransPMF_apply _ _
        _ = ∏ j : Fin s, ∏ n : Fin T',
              ENNReal.ofReal (C.userTransProb j (X n.castSucc) (X n.succ j)) := Finset.prod_comm
        _ = _ := Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun n _ ↦ by
              rw [C.userTransProb_of_offDiag_zero hW, singleSourceTransPMF_apply]
    rw [hstep, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      (singleSourceTrajectoryPMF_succ_apply (C.transitionBlock j j)
        (C.transitionBlock_nonneg j j) (C.transitionBlock_colSum j j) T' (μ₀ j)
        (fun u ↦ X u j)).symm

end TrajectoryLaw

/-! ### 4. Bounded coupling family and CMC leakage coefficient (Definition 11) -/

section CMCLeakageCoeff

/-- Family $\mathbf{\Lambda}(\lambda)$ of finite-horizon CMC trajectory laws with fixed transition
blocks `P`, independent initial user distributions `μ₀`, and off-diagonal coupling weights
$\lambda_{jk} \le \lambda$ for $j \neq k$. -/
def cmcBoundedFamily {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ) (lam : ℝ) :
    Set (PMF (Fin T → Fin s → Fin m)) :=
  {π | ∃ (C : CouplingMarkovChain s m) (μ₀ : Fin s → PMF (Fin m)),
    C.transitionBlock = P.block ∧
    (∀ j k, j ≠ k → C.couplingWeight j k ≤ lam) ∧
    π = C.trajectoryPMF T (productSlicePMF μ₀)}

/-- Membership characterization for `cmcBoundedFamily`. -/
lemma mem_cmcBoundedFamily_iff {s m : ℕ} {P : CMCTransitionBlocks s m} {T : ℕ} {lam : ℝ}
    {π : PMF (Fin T → Fin s → Fin m)} :
    π ∈ cmcBoundedFamily P T lam ↔
      ∃ (C : CouplingMarkovChain s m) (μ₀ : Fin s → PMF (Fin m)),
        C.transitionBlock = P.block ∧
        (∀ j k, j ≠ k → C.couplingWeight j k ≤ lam) ∧
        π = C.trajectoryPMF T (productSlicePMF μ₀) := by rfl

private lemma isStochasticMatrix_one (s : ℕ) :
    IsStochasticMatrix (1 : Matrix (Fin s) (Fin s) ℝ) :=
  ⟨fun j k ↦ by by_cases h : j = k <;> simp [Matrix.one_apply, h],
   fun j ↦ by
     rw [Finset.sum_eq_single j (fun _ _ hk ↦ by simp [Ne.symm hk]) (by simp)]
     simp⟩

/-- For nonempty state space `[NeZero m]` and any `0 ≤ lam`, `cmcBoundedFamily P T lam` is
nonempty (witnessed by the uncoupled identity weight matrix $W = I$). -/
theorem cmcBoundedFamily_nonempty {s m : ℕ} [NeZero m] (P : CMCTransitionBlocks s m)
    (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (cmcBoundedFamily P T lam).Nonempty := by
  let C := P.withCouplingWeight 1 (isStochasticMatrix_one s)
  refine ⟨C.trajectoryPMF T (productSlicePMF fun _ ↦ PMF.pure (0 : Fin m)), C,
    fun _ ↦ PMF.pure 0, rfl, fun j k hjk ↦ by simpa [C, Matrix.one_apply, hjk] using hlam, rfl⟩

/-- Monotonicity of `cmcBoundedFamily` in the off-diagonal coupling bound `lam`. -/
lemma cmcBoundedFamily_mono {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    cmcBoundedFamily P T lam₁ ⊆ cmcBoundedFamily P T lam₂ := by
  rintro π ⟨C, μ₀, hblock, hW, hπ⟩
  exact ⟨C, μ₀, hblock, fun j k hjk ↦ (hW j k hjk).trans hlam, hπ⟩

/-- At zero off-diagonal coupling ($\lambda = 0$), `cmcBoundedFamily P T 0` has correlation degree
$k = 1$ with singleton neighbourhoods `fun i ↦ {i}`. -/
theorem hasCorrelationDegree_cmcBoundedFamily_zero {s m T : ℕ} (P : CMCTransitionBlocks s m)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    HasCorrelationDegree (cmcBoundedFamily P T 0) t A hA 1 (fun i ↦ {i}) := by
  refine hasCorrelationDegree_one_of_hasIndependentSources _ t A hA fun π hπ ↦ ?_
  obtain ⟨C, μ₀, _, hW, rfl⟩ := hπ
  exact hasIndependentSources_trajectoryPMF_of_offDiag_zero C μ₀ fun j k hjk ↦
    le_antisymm (hW j k hjk) (C.couplingWeight_nonneg j k)

/-- Set-inclusion monotonicity for `familyAgedCorrDist`. -/
theorem familyAgedCorrDist_mono {𝒳 : Type*} [MeasurableSpace 𝒳] {s T : ℕ}
    {Λ₁ Λ₂ : Set (PMF (Fin T → Fin s → 𝒳))} (hsub : Λ₁ ⊆ Λ₂)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    familyAgedCorrDist Λ₁ t A hA nbr ≤ familyAgedCorrDist Λ₂ t A hA nbr := by
  rw [familyAgedCorrDist_apply, familyAgedCorrDist_apply]
  refine Real.sSup_le ?_ (by rw [← familyAgedCorrDist_apply]; exact familyAgedCorrDist_nonneg ..)
  rintro r ⟨π, hπ, i₀, x_K, x'_K, hx, hx', rfl⟩
  exact le_csSup (bddAbove_familyAgedCorrDist Λ₂ t A hA nbr)
    ⟨π, hsub hπ, i₀, x_K, x'_K, hx, hx', rfl⟩

/-- **Definition 11 (`def:cmc-coeff`, eq. (809))**: CMC leakage coefficient
$\Phi(\lambda, \boldsymbol{A}_t) = \Delta_k(\mathbf{\Lambda}(\lambda), \boldsymbol{A}_t)$. -/
noncomputable def cmcLeakageCoeff {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) (lam : ℝ) : ℝ :=
  familyAgedCorrDist (cmcBoundedFamily P T lam) t A hA nbr

/-- Evaluation formula for `cmcLeakageCoeff`. -/
lemma cmcLeakageCoeff_apply {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) (lam : ℝ) :
    cmcLeakageCoeff P T t A hA nbr lam =
      familyAgedCorrDist (cmcBoundedFamily P T lam) t A hA nbr := by rfl

/-- Nonnegativity of `cmcLeakageCoeff`. -/
lemma cmcLeakageCoeff_nonneg {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) (lam : ℝ) :
    0 ≤ cmcLeakageCoeff P T t A hA nbr lam := by
  exact familyAgedCorrDist_nonneg (cmcBoundedFamily P T lam) t A hA nbr

/-- Unit upper bound `cmcLeakageCoeff ≤ 1`. -/
lemma cmcLeakageCoeff_le_one {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) (lam : ℝ) :
    cmcLeakageCoeff P T t A hA nbr lam ≤ 1 := by
  exact familyAgedCorrDist_le_one (cmcBoundedFamily P T lam) t A hA nbr

/-- Monotonicity of `cmcLeakageCoeff` in the off-diagonal coupling bound `lam`. -/
theorem cmcLeakageCoeff_mono {s m : ℕ} (P : CMCTransitionBlocks s m) (T : ℕ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    cmcLeakageCoeff P T t A hA nbr lam₁ ≤ cmcLeakageCoeff P T t A hA nbr lam₂ := by
  exact familyAgedCorrDist_mono (cmcBoundedFamily_mono P T hlam) t A hA nbr

end CMCLeakageCoeff

/-! ### 5. Non-collapse, AoI decay, and coupling dependence on `twoUserBinaryTransitionBlocks` -/

section TwoUserBinaryNonCollapse

private lemma probTvDist_pmf_eq_finTvDist {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P Q : PMF Ω) :
    probTvDist P.toMeasure Q.toMeasure = finTvDist P.toProbDist Q.toProbDist := by
  rw [probTvDist_def, PMF.tvDist_toMeasure_eq_two_mul_finTvDist]; ring

private lemma finTvDist_eq_one_sub_sum_min {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : ∑ ω : Ω, p ω = 1) (hq : ∑ ω : Ω, q ω = 1) :
    finTvDist p q = 1 - ∑ ω : Ω, min (p ω) (q ω) := by
  have hpt : ∀ ω : Ω, |p ω - q ω| = p ω + q ω - 2 * min (p ω) (q ω) := fun ω ↦ by
    rcases le_total (p ω) (q ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [finTvDist_apply]; simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]; ring

private lemma probTvDist_pmf_eq_one_sub_sum_min {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P Q : PMF Ω) :
    probTvDist P.toMeasure Q.toMeasure = 1 - ∑ ω : Ω, min (P ω).toReal (Q ω).toReal := by
  rw [probTvDist_pmf_eq_finTvDist,
    finTvDist_eq_one_sub_sum_min P.isProbDist_toProbDist.sum_eq_one
      Q.isProbDist_toProbDist.sum_eq_one]; rfl

private lemma condSubsetAgedPMF_fresh_eq_pure {𝒳 : Type*} {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (h0 : ∀ _ : Fin s, 0 ≤ t.1)
    (K : Finset (Fin s)) (x_K : (i : K) → 𝒳) (hx : subsetSliceMarginal π t K x_K ≠ 0) :
    condSubsetAgedPMF π t (fun _ ↦ 0) h0 K x_K hx = PMF.pure x_K := by
  ext z_K
  rw [condSubsetAgedPMF_apply, PMF.pure_apply]
  by_cases hz : z_K = x_K
  · subst hz; simp only [↓reduceIte]
    have hnum : (∑' X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 | (fun i : K ↦ Y t i.1) = z_K ∧
          (fun i : K ↦ Y (franAgedIndex t (fun _ ↦ 0) h0 i.1) i.1) = z_K}.indicator π X) =
        subsetSliceMarginal π t K z_K := by
      rw [subsetSliceMarginal_apply]; exact tsum_congr fun _ ↦ by simp [franAgedIndex_zero]
    rw [hnum, ENNReal.div_self hx ((subsetSliceMarginal π t K).apply_ne_top z_K)]
  · simp only [hz, ↓reduceIte]
    have hnum : (∑' X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 | (fun i : K ↦ Y t i.1) = x_K ∧
          (fun i : K ↦ Y (franAgedIndex t (fun _ ↦ 0) h0 i.1) i.1) = z_K}.indicator π X) = 0 := by
      rw [show (fun X : Fin T → Fin s → 𝒳 ↦
          {Y : Fin T → Fin s → 𝒳 | (fun i : K ↦ Y t i.1) = x_K ∧
            (fun i : K ↦ Y (franAgedIndex t (fun _ ↦ 0) h0 i.1) i.1) = z_K}.indicator π X) =
          fun _ ↦ 0 from funext fun X ↦ Set.indicator_of_notMem (fun h ↦ by
            simp only [Set.mem_ofPred_eq, franAgedIndex_zero] at h
            exact hz (h.2.symm.trans h.1)) _, tsum_zero]
    rw [hnum, ENNReal.zero_div]

private noncomputable def uniformBinaryPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

private lemma uniformBinaryPMF_apply (a : Fin 2) : uniformBinaryPMF a = 2⁻¹ :=
  PMF.ofFintype_apply _ a

private def fin2PairEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl

private def univFin2Equiv : ((i : (Finset.univ : Finset (Fin 2))) → Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun f i := f ⟨i, Finset.mem_univ i⟩
  invFun x i := x i.1
  left_inv _ := rfl
  right_inv _ := rfl

private lemma userTransProb_twoUserBinary_bounds (C : CouplingMarkovChain 2 2)
    (hblock : C.transitionBlock = twoUserBinaryTransitionBlocks.block)
    (j : Fin 2) (x : Fin 2 → Fin 2) (a : Fin 2) :
    3 / 10 ≤ C.userTransProb j x a ∧ C.userTransProb j x a ≤ 7 / 10 := by
  have hE : ∀ k : Fin 2, 3 / 10 ≤ C.transitionBlock j k a (x k) ∧
      C.transitionBlock j k a (x k) ≤ 7 / 10 := fun k ↦ by
    rw [hblock, twoUserBinaryTransitionBlocks_block, twoUserBinaryTransition_apply]
    split_ifs <;> constructor <;> norm_num
  rw [C.userTransProb_apply]
  refine ⟨?_, ?_⟩
  · calc (3 / 10 : ℝ) = ∑ k : Fin 2, C.couplingWeight j k * (3 / 10) := by
          rw [← Finset.sum_mul, C.couplingWeight_rowSum j, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hE k).1 (C.couplingWeight_nonneg j k)
  · calc _ ≤ ∑ k : Fin 2, C.couplingWeight j k * (7 / 10) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hE k).2 (C.couplingWeight_nonneg j k)
      _ = 7 / 10 := by rw [← Finset.sum_mul, C.couplingWeight_rowSum j, one_mul]

private lemma snapshotTransPMF_twoUserBinary_toReal_bounds (C : CouplingMarkovChain 2 2)
    (hblock : C.transitionBlock = twoUserBinaryTransitionBlocks.block) (x y : Fin 2 → Fin 2) :
    9 / 100 ≤ (C.snapshotTransPMF x y).toReal ∧ (C.snapshotTransPMF x y).toReal ≤ 49 / 100 := by
  have h0 := userTransProb_twoUserBinary_bounds C hblock 0 x (y 0)
  have h1 := userTransProb_twoUserBinary_bounds C hblock 1 x (y 1)
  have hval : (C.snapshotTransPMF x y).toReal =
      C.userTransProb 0 x (y 0) * C.userTransProb 1 x (y 1) := by
    rw [C.snapshotTransPMF_apply, Fin.prod_univ_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (C.userTransProb_nonneg 0 x (y 0)),
      ENNReal.toReal_ofReal (C.userTransProb_nonneg 1 x (y 1))]
  rw [hval]; constructor <;> nlinarith

private lemma subsetSliceMarginal_twoStep_univ {s m : ℕ} (C : CouplingMarkovChain s m)
    (μ : PMF (Fin s → Fin m)) (x_K : (i : (Finset.univ : Finset (Fin s))) → Fin m) :
    subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ x_K =
      ∑ x : Fin s → Fin m, μ x * C.snapshotTransPMF x (fun i ↦ x_K ⟨i, Finset.mem_univ i⟩) := by
  let y : Fin s → Fin m := fun i ↦ x_K ⟨i, Finset.mem_univ i⟩
  rw [subsetSliceMarginal_apply, tsum_fintype, Fintype.sum_equiv fin2PairEquiv _
    (fun p ↦ if p.2 = y then μ p.1 * C.snapshotTransPMF p.1 p.2 else 0) (fun X ↦ by
      have hiff : ((fun i : (Finset.univ : Finset (Fin s)) ↦ X 1 i.1) = x_K) ↔ X 1 = y :=
        ⟨fun h ↦ funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩,
         fun h ↦ funext fun i ↦ congrFun h i.1⟩
      by_cases hX : X 1 = y
      · rw [Set.indicator_of_mem (hiff.mpr hX), C.trajectoryPMF_succ_apply]; simp [fin2PairEquiv,
        hX]
      · rw [Set.indicator_of_notMem (mt hiff.mp hX)]; simp [fin2PairEquiv, hX])]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.sum_eq_single y (fun _ _ hz ↦ by simp [hz]) (by simp)]; simp; rfl

private lemma condSubsetAgedPMF_twoStep_univ {s m : ℕ} (C : CouplingMarkovChain s m)
    (μ : PMF (Fin s → Fin m)) (x_K : (i : (Finset.univ : Finset (Fin s))) → Fin m)
    (hx : subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ x_K ≠ 0)
    (z_K : (i : (Finset.univ : Finset (Fin s))) → Fin m) :
    condSubsetAgedPMF (C.trajectoryPMF 2 μ) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x_K hx z_K =
      (μ (fun i ↦ z_K ⟨i, Finset.mem_univ i⟩) *
        C.snapshotTransPMF (fun i ↦ z_K ⟨i, Finset.mem_univ i⟩)
          (fun i ↦ x_K ⟨i, Finset.mem_univ i⟩)) /
        subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ x_K := by
  let x : Fin s → Fin m := fun i ↦ z_K ⟨i, Finset.mem_univ i⟩
  let y : Fin s → Fin m := fun i ↦ x_K ⟨i, Finset.mem_univ i⟩
  rw [condSubsetAgedPMF_apply, tsum_fintype]; congr 1
  rw [Fintype.sum_equiv fin2PairEquiv _
    (fun p ↦ if p.2 = y ∧ p.1 = x then μ p.1 * C.snapshotTransPMF p.1 p.2 else 0) (fun X ↦ by
      have h1 : ((fun i : (Finset.univ : Finset (Fin s)) ↦ X 1 i.1) = x_K) ↔ X 1 = y :=
        ⟨fun h ↦ funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩,
         fun h ↦ funext fun i ↦ congrFun h i.1⟩
      have h0 : ((fun i : (Finset.univ : Finset (Fin s)) ↦
          X (franAgedIndex (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) i.1) i.1) = z_K) ↔
          X 0 = x := by
        have hidx : ∀ i : Fin s, franAgedIndex (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) i = 0 :=
          fun _ ↦ by ext; simp
        simp_rw [hidx]
        exact ⟨fun h ↦ funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩,
               fun h ↦ funext fun i ↦ congrFun h i.1⟩
      by_cases hXy : X 1 = y ∧ X 0 = x
      · rw [Set.indicator_of_mem (show _ ∧ _ from ⟨h1.mpr hXy.1, h0.mpr hXy.2⟩),
          C.trajectoryPMF_succ_apply]; simp [fin2PairEquiv, hXy]
      · rw [Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hXy ⟨h1.mp h.1, h0.mp h.2⟩)]
        simp [fin2PairEquiv, hXy])]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x
    (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single y (fun _ _ hb ↦ by simp [hb]) (by simp)]
  simp; rfl

private lemma twoUserBinary_uniform_marginal_ne_zero (C : CouplingMarkovChain 2 2)
    (hblock : C.transitionBlock = twoUserBinaryTransitionBlocks.block)
    (y_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2) :
    subsetSliceMarginal (C.trajectoryPMF 2 (productSlicePMF fun _ ↦ uniformBinaryPMF)) 1
      Finset.univ y_K ≠ 0 := by
  rw [subsetSliceMarginal_twoStep_univ]
  intro h0
  have hterm := (Finset.sum_eq_zero_iff.mp h0) (fun _ ↦ 0) (Finset.mem_univ _)
  have hμ : productSlicePMF (fun _ : Fin 2 ↦ uniformBinaryPMF) (fun _ ↦ 0) ≠ 0 := by
    rw [productSlicePMF_apply, Fin.prod_univ_two]; simp [uniformBinaryPMF_apply]
  have hK : C.snapshotTransPMF (fun _ ↦ 0) (univFin2Equiv y_K) ≠ 0 := by
    intro hK0
    have hb := (snapshotTransPMF_twoUserBinary_toReal_bounds C hblock
      (fun _ ↦ 0) (univFin2Equiv y_K)).1
    rw [hK0, ENNReal.toReal_zero] at hb; linarith
  exact mul_ne_zero hμ hK hterm

/-- Exact fresh-data CMC leakage coefficient on `twoUserBinaryTransitionBlocks`: for every
$\lambda \ge 0$, $\Phi(\lambda, \mathbf{0}) = 1$. -/
theorem cmcLeakageCoeff_twoUserBinary_fresh {lam : ℝ} (hlam : 0 ≤ lam) :
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
      (fun _ ↦ Finset.univ) lam = 1 := by
  refine le_antisymm (cmcLeakageCoeff_le_one _ _ _ _ _ _ _) ?_
  let C := twoUserBinaryTransitionBlocks.withCouplingWeight 1 (isStochasticMatrix_one 2)
  let π := C.trajectoryPMF 2 (productSlicePMF fun _ ↦ uniformBinaryPMF)
  have hπ : π ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam :=
    ⟨C, fun _ ↦ uniformBinaryPMF, rfl, fun j k hjk ↦ by simpa [C, Matrix.one_apply, hjk] using hlam,
      rfl⟩
  let x_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun _ ↦ 0
  let x'_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun _ ↦ 1
  have hx := twoUserBinary_uniform_marginal_ne_zero C rfl x_K
  have hx' := twoUserBinary_uniform_marginal_ne_zero C rfl x'_K
  have htv : probTvDist
      (condSubsetAgedPMF π 1 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) Finset.univ x_K hx).toMeasure
      (condSubsetAgedPMF π 1 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) Finset.univ x'_K hx').toMeasure =
      1 := by
    rw [condSubsetAgedPMF_fresh_eq_pure, condSubsetAgedPMF_fresh_eq_pure,
      PMF.toMeasure_pure, PMF.toMeasure_pure, probTvDist_dirac_left]
    have hne : x_K ≠ x'_K := fun h ↦ absurd (congrFun h ⟨0, Finset.mem_univ 0⟩) (by decide)
    rw [Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne.symm)]
    simp
  rw [← htv, cmcLeakageCoeff_apply]
  exact probTvDist_le_familyAgedCorrDist hπ 1 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
    (fun _ ↦ Finset.univ) 0 x_K x'_K hx hx'

/-- Uniform aged upper bound on `twoUserBinaryTransitionBlocks`: for every $\lambda \in \mathbb{R}$,
$\Phi(\lambda, \mathbf{1}) \le 40 / 49$. -/
theorem cmcLeakageCoeff_twoUserBinary_aged_le (lam : ℝ) :
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ Finset.univ) lam ≤ 40 / 49 := by
  rw [cmcLeakageCoeff_apply, familyAgedCorrDist_apply]
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨π, hπ, _, x_K, x'_K, hx, hx', rfl⟩
  obtain ⟨C, μ₀, hblock, _, rfl⟩ := hπ
  let μ := productSlicePMF μ₀
  have hlb : ∀ (y_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2)
      (hy : subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ y_K ≠ 0)
      (z_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2),
      (9 / 49 : ℝ) * (μ (univFin2Equiv z_K)).toReal ≤
        (condSubsetAgedPMF (C.trajectoryPMF 2 μ) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
          Finset.univ y_K hy z_K).toReal := fun y_K hy z_K ↦ by
    rw [condSubsetAgedPMF_twoStep_univ, ENNReal.toReal_div, ENNReal.toReal_mul]
    have hZ : (subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ y_K).toReal =
        ∑ x : Fin 2 → Fin 2, (μ x).toReal * (C.snapshotTransPMF x (univFin2Equiv y_K)).toReal := by
      rw [subsetSliceMarginal_twoStep_univ, ENNReal.toReal_sum fun x _ ↦
        ENNReal.mul_ne_top (μ.apply_ne_top x) ((C.snapshotTransPMF x).apply_ne_top _)]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    have hμsum : ∑ x : Fin 2 → Fin 2, (μ x).toReal = 1 := μ.isProbDist_toProbDist.sum_eq_one
    have hZ_lo : 9 / 100 ≤
      (subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ y_K).toReal := by
      rw [hZ]
      calc (9 / 100 : ℝ) = ∑ x : Fin 2 → Fin 2, (μ x).toReal * (9 / 100) := by
            rw [← Finset.sum_mul, hμsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (snapshotTransPMF_twoUserBinary_toReal_bounds C hblock x _).1 ENNReal.toReal_nonneg
    have hZ_hi : (subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ y_K).toReal ≤ 49 / 100 :=
      by
        rw [hZ]
        calc _ ≤ ∑ x : Fin 2 → Fin 2, (μ x).toReal * (49 / 100) := Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left
                (snapshotTransPMF_twoUserBinary_toReal_bounds C hblock x _).2 ENNReal.toReal_nonneg
          _ = 49 / 100 := by rw [← Finset.sum_mul, hμsum, one_mul]
    rw [le_div_iff₀ (by linarith)]
    have hK_lo := (snapshotTransPMF_twoUserBinary_toReal_bounds C hblock
      (univFin2Equiv z_K) (univFin2Equiv y_K)).1
    have hμ0 : 0 ≤ (μ (univFin2Equiv z_K)).toReal := ENNReal.toReal_nonneg
    change (9 / 49 : ℝ) * (μ (univFin2Equiv z_K)).toReal *
        (subsetSliceMarginal (C.trajectoryPMF 2 μ) 1 Finset.univ y_K).toReal ≤
      (μ (univFin2Equiv z_K)).toReal *
        (C.snapshotTransPMF (univFin2Equiv z_K) (univFin2Equiv y_K)).toReal
    nlinarith
  rw [probTvDist_pmf_eq_one_sub_sum_min]
  have hμsum : ∑ x : Fin 2 → Fin 2, (μ x).toReal = 1 := μ.isProbDist_toProbDist.sum_eq_one
  have hsum_min : (9 / 49 : ℝ) ≤
      ∑ z_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2,
        min
          (condSubsetAgedPMF (C.trajectoryPMF 2 μ) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            Finset.univ x_K hx z_K).toReal
          (condSubsetAgedPMF (C.trajectoryPMF 2 μ) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            Finset.univ x'_K hx' z_K).toReal := by
    calc (9 / 49 : ℝ) = (9 / 49) * ∑ x : Fin 2 → Fin 2, (μ x).toReal := by
          rw [hμsum, mul_one]
      _ = ∑ z_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2,
            (9 / 49) * (μ (univFin2Equiv z_K)).toReal := by
          rw [Finset.mul_sum]; exact (Fintype.sum_equiv univFin2Equiv _ _ fun _ ↦ rfl).symm
      _ ≤ _ := Finset.sum_le_sum fun z_K _ ↦ le_min (hlb x_K hx z_K) (hlb x'_K hx' z_K)
  linarith

/-- Strict AoI decay on `twoUserBinaryTransitionBlocks`: for every $\lambda \ge 0$,
$\Phi(\lambda, \mathbf{1}) < \Phi(\lambda, \mathbf{0})$. -/
theorem cmcLeakageCoeff_twoUserBinary_aged_lt_fresh {lam : ℝ} (hlam : 0 ≤ lam) :
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ Finset.univ) lam <
      cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
        (fun _ ↦ Finset.univ) lam :=
  calc _ ≤ 40 / 49 := cmcLeakageCoeff_twoUserBinary_aged_le lam
    _ < 1 := by norm_num
    _ = _ := (cmcLeakageCoeff_twoUserBinary_fresh hlam).symm

private noncomputable def singleBinaryBackwardProb (p : ℝ) (y a : Fin 2) : ℝ :=
  if y = 0 then
    (if a = 0 then (7 / 10 : ℝ) * p else (3 / 10) * (1 - p)) / ((3 + 4 * p) / 10)
  else
    (if a = 0 then (3 / 10 : ℝ) * p else (7 / 10) * (1 - p)) / ((7 - 4 * p) / 10)

private lemma singleBinaryBackwardProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y a : Fin 2) :
    0 ≤ singleBinaryBackwardProb p y a := by
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    simp only [singleBinaryBackwardProb, fin2_one_ne_zero, ↓reduceIte] <;>
    exact div_nonneg (by linarith) (by linarith)

private lemma singleBinaryBackwardProb_sum_eq_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin 2) :
    ∑ a : Fin 2, singleBinaryBackwardProb p y a = 1 := by
  rw [Fin.sum_univ_two]
  have hd0 : ((3 + 4 * p) / 10 : ℝ) ≠ 0 := by linarith
  have hd1 : ((7 - 4 * p) / 10 : ℝ) ≠ 0 := by linarith
  rcases fin2_cases y with rfl | rfl
  · simp only [singleBinaryBackwardProb, fin2_one_ne_zero, ↓reduceIte]
    rw [← add_div, div_eq_one_iff_eq hd0]; ring
  · simp only [singleBinaryBackwardProb, fin2_one_ne_zero, ↓reduceIte]
    rw [← add_div, div_eq_one_iff_eq hd1]; ring

private lemma singleBinaryBackwardProb_tv_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y y' : Fin 2) :
    finTvDist (singleBinaryBackwardProb p y) (singleBinaryBackwardProb p y') ≤ 2 / 5 := by
  have hy := singleBinaryBackwardProb_sum_eq_one hp0 hp1 y
  have hy' := singleBinaryBackwardProb_sum_eq_one hp0 hp1 y'
  have htv : finTvDist (singleBinaryBackwardProb p y) (singleBinaryBackwardProb p y') =
      |singleBinaryBackwardProb p y 0 - singleBinaryBackwardProb p y' 0| := by
    rw [finTvDist_apply, Fin.sum_univ_two]; rw [Fin.sum_univ_two] at hy hy'
    have h1 : singleBinaryBackwardProb p y 1 - singleBinaryBackwardProb p y' 1 =
        -(singleBinaryBackwardProb p y 0 - singleBinaryBackwardProb p y' 0) := by linarith
    rw [h1, abs_neg]; ring
  rw [htv]
  have hd0 : ((3 + 4 * p) / 10 : ℝ) ≠ 0 := by linarith
  have hd1 : ((7 - 4 * p) / 10 : ℝ) ≠ 0 := by linarith
  have hden : (0 : ℝ) < 21 + 16 * (p * (1 - p)) := by nlinarith
  have hdiff : |singleBinaryBackwardProb p 0 0 - singleBinaryBackwardProb p 1 0| =
      40 * (p * (1 - p)) / (21 + 16 * (p * (1 - p))) := by
    have heq : singleBinaryBackwardProb p 0 0 - singleBinaryBackwardProb p 1 0 =
        40 * (p * (1 - p)) / (21 + 16 * (p * (1 - p))) := by
      simp only [singleBinaryBackwardProb, fin2_one_ne_zero, ↓reduceIte]
      rw [div_sub_div _ _ hd0 hd1, div_eq_div_iff (mul_ne_zero hd0 hd1) hden.ne']; ring
    rw [heq, abs_of_nonneg (div_nonneg (by nlinarith) hden.le)]
  have hbd : 40 * (p * (1 - p)) / (21 + 16 * (p * (1 - p))) ≤ 2 / 5 := by
    rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (p - 1 / 2)]
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases y' with rfl | rfl
  · simp; norm_num
  · rw [hdiff]; exact hbd
  · rw [abs_sub_comm, hdiff]; exact hbd
  · simp; norm_num

private lemma sum_prod_transpose_two (f : Fin 2 → (Fin 2 → Fin 2) → ℝ≥0∞) :
    (∑ X : Fin 2 → Fin 2 → Fin 2, ∏ j : Fin 2, f j (fun u ↦ X u j)) =
      ∏ j : Fin 2, ∑ seq : Fin 2 → Fin 2, f j seq := by
  let e : (Fin 2 → Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2 → Fin 2) :=
    ⟨fun X j u ↦ X u j, fun Y u j ↦ Y j u, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e (fun X ↦ ∏ j : Fin 2, f j (fun u ↦ X u j))
    (fun Y ↦ ∏ j : Fin 2, f j (Y j)) (fun _ ↦ rfl), ← Fintype.prod_sum f]

private lemma twoUserBinary_zero_cond_eq {C : CouplingMarkovChain 2 2}
    (hblock : C.transitionBlock = twoUserBinaryTransitionBlocks.block)
    (hW : ∀ j k, j ≠ k → C.couplingWeight j k = 0)
    (μ₀ : Fin 2 → PMF (Fin 2)) (K : Finset (Fin 2)) (x_K : (i : K) → Fin 2)
    (hx : subsetSliceMarginal (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 K x_K ≠ 0)
    (z_K : (i : K) → Fin 2) :
    (condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      K x_K hx z_K).toReal =
      ∏ i : K, singleBinaryBackwardProb (μ₀ i.1 0).toReal (x_K i) (z_K i) := by
  let π := C.trajectoryPMF 2 (productSlicePMF μ₀)
  let π_src : Fin 2 → PMF (Fin 2 → Fin 2) := fun j ↦
    singleSourceTrajectoryPMF (C.transitionBlock j j)
      (C.transitionBlock_nonneg j j) (C.transitionBlock_colSum j j) 2 (μ₀ j)
  have hIndep : ∀ X : Fin 2 → Fin 2 → Fin 2, π X = ∏ j : Fin 2, π_src j (fun u ↦ X u j) := fun X ↦
    by
      rw [C.trajectoryPMF_succ_apply, productSlicePMF_apply, Fin.prod_univ_one,
        C.snapshotTransPMF_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [C.userTransProb_of_offDiag_zero hW, singleSourceTrajectoryPMF_succ_apply,
        Fin.prod_univ_one, singleSourceTransPMF_apply]
  have hsingle : ∀ (j y a : Fin 2), (π_src j (fun u ↦ if u = 0 then a else y)).toReal =
      (if a = 0 then (μ₀ j 0).toReal else 1 - (μ₀ j 0).toReal) *
        (if y = a then (7 / 10 : ℝ) else 3 / 10) := fun j y a ↦ by
    have hsum1 : (μ₀ j 0).toReal + (μ₀ j 1).toReal = 1 := by
      simpa [Fin.sum_univ_two] using (μ₀ j).isProbDist_toProbDist.sum_eq_one
    rw [singleSourceTrajectoryPMF_succ_apply, Fin.prod_univ_one, ENNReal.toReal_mul]
    have htr : (singleSourceTransPMF (C.transitionBlock j j) (C.transitionBlock_nonneg j j)
        (C.transitionBlock_colSum j j) a y).toReal = if y = a then (7 / 10 : ℝ) else 3 / 10 := by
      rw [singleSourceTransPMF_apply, hblock, twoUserBinaryTransitionBlocks_block,
        twoUserBinaryTransition_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, fin2_one_ne_zero, ↓reduceIte]
    rw [htr]
    rcases fin2_cases a with rfl | rfl
    · simp
    · simp only [fin2_one_ne_zero, ↓reduceIte]
      rw [show (μ₀ j 1).toReal = 1 - (μ₀ j 0).toReal by linarith]
  have hmarg : ∀ (j y : Fin 2),
      (∑ seq : Fin 2 → Fin 2, {s' | s' 1 = y}.indicator (π_src j) seq).toReal =
        if y = 0 then (3 + 4 * (μ₀ j 0).toReal) / 10 else (7 - 4 * (μ₀ j 0).toReal) / 10 := by
    intro j y
    rw [ENNReal.toReal_sum fun seq _ ↦ by
      by_cases h : seq 1 = y
      · rw [Set.indicator_of_mem h]; exact (π_src j).apply_ne_top seq
      · rw [Set.indicator_of_notMem h]; simp]
    rw [Fintype.sum_equiv fin2PairEquiv
      (fun seq : Fin 2 → Fin 2 ↦ ({s' | s' 1 = y}.indicator (π_src j) seq).toReal)
      (fun p ↦ if p.2 = y then (π_src j (fin2PairEquiv.symm p)).toReal else 0) (fun seq ↦ by
        by_cases h : seq 1 = y
        · rw [Set.indicator_of_mem h]
          simp only [fin2PairEquiv, Equiv.coe_fn_mk, h, ↓reduceIte]
          congr 2
          ext u
          rcases fin2_cases u with rfl | rfl
          · simp
          · simp [h]
        · rw [Set.indicator_of_notMem h]
          simp [fin2PairEquiv, h])]
    rw [Fintype.sum_prod_type]
    have hcol : ∀ a : Fin 2,
        (∑ b : Fin 2, if b = y then (π_src j (fin2PairEquiv.symm (a, b))).toReal else 0) =
          (π_src j (fun u ↦ if u = 0 then a else y)).toReal := fun a ↦ by
      rw [Finset.sum_eq_single y (fun _ _ hb ↦ by simp [hb]) (by simp)]; simp [fin2PairEquiv]
    simp_rw [hcol, hsingle]; rw [Fin.sum_univ_two]
    rcases fin2_cases y with rfl | rfl <;> simp <;> ring
  have hidx : ∀ i : Fin 2, franAgedIndex (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) i = 0 :=
    fun _ ↦ by ext; simp
  let gNum : Fin 2 → (Fin 2 → Fin 2) → ℝ≥0∞ := fun j seq ↦
    if hj : j ∈ K then
      if seq 1 = x_K ⟨j, hj⟩ ∧ seq 0 = z_K ⟨j, hj⟩ then π_src j seq else 0
    else π_src j seq
  let gDen : Fin 2 → (Fin 2 → Fin 2) → ℝ≥0∞ := fun j seq ↦
    if hj : j ∈ K then {s' | s' 1 = x_K ⟨j, hj⟩}.indicator (π_src j) seq else π_src j seq
  have hnum_eq :
      (∑ X : Fin 2 → Fin 2 → Fin 2,
        {Y : Fin 2 → Fin 2 → Fin 2 | (fun i : K ↦ Y 1 i.1) = x_K ∧
          (fun i : K ↦ Y (franAgedIndex (1 : Fin 2) (fun _ ↦ 1) (fun _ ↦ le_rfl) i.1) i.1) =
            z_K}.indicator π X) =
      ∏ j : Fin 2, if hj : j ∈ K then
        π_src j (fun u ↦ if u = 0 then z_K ⟨j, hj⟩ else x_K ⟨j, hj⟩) else 1 := by
    simp_rw [hidx]
    rw [show (∑ X : Fin 2 → Fin 2 → Fin 2, {Y | (fun i : K ↦ Y 1 i.1) = x_K ∧
        (fun i : K ↦ Y 0 i.1) = z_K}.indicator π X) =
        ∑ X : Fin 2 → Fin 2 → Fin 2, ∏ j : Fin 2, gNum j (fun u ↦ X u j) from
      Finset.sum_congr rfl fun X _ ↦ by
        by_cases hX1 : (fun i : K ↦ X 1 i.1) = x_K
        · by_cases hX0 : (fun i : K ↦ X 0 i.1) = z_K
          · rw [Set.indicator_of_mem (show _ ∧ _ from ⟨hX1, hX0⟩), hIndep]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ K
            · simp [gNum, hj, congrFun hX1 ⟨j, hj⟩, congrFun hX0 ⟨j, hj⟩]
            · simp [gNum, hj]
          · rw [Set.indicator_of_notMem fun (h : _ ∧ _) ↦ hX0 h.2]
            obtain ⟨i₀, hi₀⟩ : ∃ i : K, X 0 i.1 ≠ z_K i := by
              by_contra hA; push Not at hA; exact hX0 (funext hA)
            exact (Finset.prod_eq_zero (Finset.mem_univ i₀.1) (by simp [gNum, i₀.2, hi₀])).symm
        · rw [Set.indicator_of_notMem fun (h : _ ∧ _) ↦ hX1 h.1]
          obtain ⟨i₀, hi₀⟩ : ∃ i : K, X 1 i.1 ≠ x_K i := by
            by_contra hA; push Not at hA; exact hX1 (funext hA)
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀.1) (by simp [gNum, i₀.2, hi₀])).symm]
    rw [sum_prod_transpose_two]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ K
    · simp only [gNum, hj, ↓reduceDIte]
      rw [Finset.sum_eq_single (fun u : Fin 2 ↦ if u = 0 then z_K ⟨j, hj⟩ else x_K ⟨j, hj⟩)
        (fun seq _ hseq ↦ by
          split_ifs with hs
          · exfalso; apply hseq; ext u
            rcases fin2_cases u with rfl | rfl
            · simpa using congrArg Fin.val hs.2
            · simpa [fin2_one_ne_zero] using congrArg Fin.val hs.1
          · rfl) (by simp)]
      simp
    · simp only [gNum, hj, ↓reduceDIte]; exact pmf_fintype_sum_eq_one (π_src j)
  have hden_eq : subsetSliceMarginal π 1 K x_K = ∏ j : Fin 2, if hj : j ∈ K then
      ∑ seq : Fin 2 → Fin 2, {s' | s' 1 = x_K ⟨j, hj⟩}.indicator (π_src j) seq else 1 := by
    rw [subsetSliceMarginal_apply, tsum_fintype,
      show (∑ X : Fin 2 → Fin 2 → Fin 2, {Y | (fun i : K ↦ Y 1 i.1) = x_K}.indicator π X) =
          ∑ X : Fin 2 → Fin 2 → Fin 2, ∏ j : Fin 2, gDen j (fun u ↦ X u j) from
        Finset.sum_congr rfl fun X _ ↦ by
          by_cases hX1 : (fun i : K ↦ X 1 i.1) = x_K
          · rw [Set.indicator_of_mem hX1, hIndep]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ K
            · simp only [gDen, hj, ↓reduceDIte]
              exact (Set.indicator_of_mem (congrFun hX1 ⟨j, hj⟩) (π_src j)).symm
            · simp [gDen, hj]
          · rw [Set.indicator_of_notMem hX1]
            obtain ⟨i₀, hi₀⟩ : ∃ i : K, X 1 i.1 ≠ x_K i := by
              by_contra hA; push Not at hA; exact hX1 (funext hA)
            refine (Finset.prod_eq_zero (Finset.mem_univ i₀.1) ?_).symm
            simp only [gDen, i₀.2, ↓reduceDIte]; exact Set.indicator_of_notMem hi₀ _]
    rw [sum_prod_transpose_two]
    exact Finset.prod_congr rfl fun j _ ↦ by
      by_cases hj : j ∈ K
      · simp only [gDen, hj, ↓reduceDIte]
      · simp only [gDen, hj, ↓reduceDIte]; exact pmf_fintype_sum_eq_one (π_src j)
  rw [condSubsetAgedPMF_apply, tsum_fintype, hnum_eq, hden_eq, ENNReal.toReal_div,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
  have hprod_equiv := Fintype.prod_equiv (Equiv.sumCompl (· ∈ K))
    (fun s' ↦ match s' with
      | Sum.inl i => singleBinaryBackwardProb (μ₀ i.1 0).toReal (x_K i) (z_K i)
      | Sum.inr _ => 1)
    (fun j : Fin 2 ↦
      (if hj : j ∈ K then π_src j (fun u ↦ if u = 0 then z_K ⟨j, hj⟩ else x_K ⟨j, hj⟩)
        else 1).toReal /
      (if hj : j ∈ K then ∑ seq : Fin 2 → Fin 2, {s' | s' 1 = x_K ⟨j, hj⟩}.indicator (π_src j) seq
        else 1).toReal)
    (fun s' ↦ by
      rcases s' with i | i
      · simp only [Equiv.sumCompl_apply_inl, i.2, ↓reduceDIte]
        rw [hsingle i.1 (x_K i) (z_K i), hmarg i.1 (x_K i)]
        rcases fin2_cases (x_K i) with hxi | hxi <;>
          rcases fin2_cases (z_K i) with hzi | hzi <;>
          simp [hxi, hzi, singleBinaryBackwardProb] <;> ring
      · simp [i.2])
  rw [← hprod_equiv, Fintype.prod_sum_type, Finset.prod_const_one, mul_one]

/-- Exact singleton uncoupled CMC leakage coefficient on `twoUserBinaryTransitionBlocks`:
$\Phi(0, \mathbf{1}) = 2 / 5$ for singleton neighbourhoods `fun i ↦ {i}`. -/
theorem cmcLeakageCoeff_twoUserBinary_zero_singleton :
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun i ↦ {i}) 0 = 2 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [cmcLeakageCoeff_apply, familyAgedCorrDist_apply]
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨π, hπ, i₀, x_K, x'_K, hx, hx', rfl⟩
    obtain ⟨C, μ₀, hblock, hW, rfl⟩ := hπ
    have hW0 : ∀ j k, j ≠ k → C.couplingWeight j k = 0 := fun j k hjk ↦
      le_antisymm (hW j k hjk) (C.couplingWeight_nonneg j k)
    let e : ((i : ({i₀} : Finset (Fin 2))) → Fin 2) ≃ Fin 2 :=
      ⟨fun f ↦ f ⟨i₀, Finset.mem_singleton_self i₀⟩, fun a _ ↦ a,
       fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl, fun _ ↦ rfl⟩
    rw [probTvDist_pmf_eq_finTvDist, finTvDist_apply]
    have hsum := Fintype.sum_equiv e
      (fun z_K : (i : ({i₀} : Finset (Fin 2))) → Fin 2 ↦
        |(condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            {i₀} x_K hx z_K).toReal -
          (condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            {i₀} x'_K hx' z_K).toReal|)
      (fun a ↦
        |singleBinaryBackwardProb (μ₀ i₀ 0).toReal (x_K ⟨i₀, Finset.mem_singleton_self i₀⟩) a -
          singleBinaryBackwardProb (μ₀ i₀ 0).toReal (x'_K ⟨i₀, Finset.mem_singleton_self i₀⟩) a|)
      (fun z_K ↦ by
        rw [twoUserBinary_zero_cond_eq hblock hW0 μ₀ {i₀} x_K hx z_K,
          twoUserBinary_zero_cond_eq hblock hW0 μ₀ {i₀} x'_K hx' z_K]
        simp [e]; rfl)
    change (1 / 2 : ℝ) * ∑ z_K,
        |(condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            {i₀} x_K hx z_K).toReal -
          (condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            {i₀} x'_K hx' z_K).toReal| ≤ 2 / 5
    rw [hsum, ← finTvDist_apply]
    exact singleBinaryBackwardProb_tv_le ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (μ₀ i₀) 0)) _ _
  · let C := twoUserBinaryTransitionBlocks.withCouplingWeight 1 (isStochasticMatrix_one 2)
    let μ₀ : Fin 2 → PMF (Fin 2) := fun _ ↦ uniformBinaryPMF
    let π := C.trajectoryPMF 2 (productSlicePMF μ₀)
    have hW0 : ∀ j k, j ≠ k → C.couplingWeight j k = 0 := fun j k hjk ↦ by
      simp [C, hjk]
    have hπ : π ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 0 :=
      ⟨C, μ₀, rfl, fun j k hjk ↦ (hW0 j k hjk).le, rfl⟩
    let x_K : (i : ({(0 : Fin 2)} : Finset (Fin 2))) → Fin 2 := fun _ ↦ 0
    let x'_K : (i : ({(0 : Fin 2)} : Finset (Fin 2))) → Fin 2 := fun _ ↦ 1
    have hsupp : ∀ z : (i : ({(0 : Fin 2)} : Finset (Fin 2))) → Fin 2,
        subsetSliceMarginal π 1 {0} z ≠ 0 := fun z ↦ by
      let y : Fin 2 → Fin 2 := fun i ↦ if i = 0 then z ⟨0, Finset.mem_singleton_self 0⟩ else 0
      have hslice : sliceMarginal π 1 y ≠ 0 := by
        intro h0
        refine twoUserBinary_uniform_marginal_ne_zero C rfl (fun i ↦ y i.1) ?_
        rw [subsetSliceMarginal_apply, ← h0, sliceMarginal_apply]
        refine tsum_congr fun X ↦ ?_
        have hiff : ((fun i : (Finset.univ : Finset (Fin 2)) ↦ X 1 i.1) = fun i ↦ y i.1) ↔
            X 1 = y :=
          ⟨fun h ↦ funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩,
           fun h ↦ funext fun i ↦ congrFun h i.1⟩
        by_cases hX : X 1 = y
        · rw [Set.indicator_of_mem (hiff.mpr hX), Set.indicator_of_mem hX]
        · rw [Set.indicator_of_notMem (mt hiff.mp hX), Set.indicator_of_notMem hX]
      convert subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π 1 {0} hslice using 2
      ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; simp [y]
    have htv : probTvDist
        (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) {0} x_K (hsupp x_K)).toMeasure
        (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) {0} x'_K (hsupp x'_K)).toMeasure =
        2 / 5 := by
      let e : ((i : ({(0 : Fin 2)} : Finset (Fin 2))) → Fin 2) ≃ Fin 2 :=
        ⟨fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩, fun a _ ↦ a,
         fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl, fun _ ↦ rfl⟩
      rw [probTvDist_pmf_eq_finTvDist, finTvDist_apply]
      have hsum := Fintype.sum_equiv e
        (fun z_K : (i : ({(0 : Fin 2)} : Finset (Fin 2))) → Fin 2 ↦
          |(condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) {0} x_K (hsupp x_K) z_K).toReal -
            (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) {0} x'_K (hsupp x'_K) z_K).toReal|)
        (fun a ↦
          |singleBinaryBackwardProb (1 / 2 : ℝ) 0 a - singleBinaryBackwardProb (1 / 2 : ℝ) 1 a|)
        (fun z_K ↦ by
          rw [twoUserBinary_zero_cond_eq rfl hW0 μ₀ {0} x_K (hsupp x_K) z_K,
            twoUserBinary_zero_cond_eq rfl hW0 μ₀ {0} x'_K (hsupp x'_K) z_K]
          have hhalf : (μ₀ 0 0).toReal = 1 / 2 := by simp [μ₀, uniformBinaryPMF_apply]
          simp [e, x_K, x'_K, hhalf]; rfl)
      change (1 / 2 : ℝ) * ∑ z_K,
          |(condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) {0} x_K (hsupp x_K) z_K).toReal -
            (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) {0} x'_K (hsupp x'_K) z_K).toReal| =
        2 / 5
      rw [hsum, Fin.sum_univ_two]; norm_num [singleBinaryBackwardProb]
    rw [← htv, cmcLeakageCoeff_apply]
    exact probTvDist_le_familyAgedCorrDist hπ 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun i ↦ {i}) 0 x_K x'_K (hsupp x_K) (hsupp x'_K)

/-- Strict coupling dependence on `twoUserBinaryTransitionBlocks`: at full-neighbourhood AoI `1`,
$\Phi(0, \mathbf{1}) \le 16 / 25 < 20 / 29 \le \Phi(1, \mathbf{1})$. -/
theorem cmcLeakageCoeff_twoUserBinary_zero_lt_one :
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ Finset.univ) 0 ≤ 16 / 25 ∧
    20 / 29 ≤ cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ Finset.univ) 1 ∧
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ Finset.univ) 0 <
      cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
        (fun _ ↦ Finset.univ) 1 := by
  have hzero :
      cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
        (fun _ ↦ Finset.univ) 0 ≤ 16 / 25 := by
    rw [cmcLeakageCoeff_apply, familyAgedCorrDist_apply]
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨π, hπ, _, x_K, x'_K, hx, hx', rfl⟩
    obtain ⟨C, μ₀, hblock, hW, rfl⟩ := hπ
    have hW0 : ∀ j k, j ≠ k → C.couplingWeight j k = 0 := fun j k hjk ↦
      le_antisymm (hW j k hjk) (C.couplingWeight_nonneg j k)
    let p0 := singleBinaryBackwardProb (μ₀ 0 0).toReal (x_K ⟨0, Finset.mem_univ 0⟩)
    let q0 := singleBinaryBackwardProb (μ₀ 0 0).toReal (x'_K ⟨0, Finset.mem_univ 0⟩)
    let p1 := singleBinaryBackwardProb (μ₀ 1 0).toReal (x_K ⟨1, Finset.mem_univ 1⟩)
    let q1 := singleBinaryBackwardProb (μ₀ 1 0).toReal (x'_K ⟨1, Finset.mem_univ 1⟩)
    have hμ0 : 0 ≤ (μ₀ 0 0).toReal ∧ (μ₀ 0 0).toReal ≤ 1 :=
      ⟨ENNReal.toReal_nonneg,
        by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
    have hμ1 : 0 ≤ (μ₀ 1 0).toReal ∧ (μ₀ 1 0).toReal ≤ 1 :=
      ⟨ENNReal.toReal_nonneg,
        by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
    have hm0 : (3 / 5 : ℝ) ≤ ∑ a : Fin 2, min (p0 a) (q0 a) := by
      have htv := singleBinaryBackwardProb_tv_le hμ0.1 hμ0.2
        (x_K ⟨0, Finset.mem_univ 0⟩) (x'_K ⟨0, Finset.mem_univ 0⟩)
      rw [finTvDist_eq_one_sub_sum_min (singleBinaryBackwardProb_sum_eq_one hμ0.1 hμ0.2 _)
        (singleBinaryBackwardProb_sum_eq_one hμ0.1 hμ0.2 _)] at htv; linarith
    have hm1 : (3 / 5 : ℝ) ≤ ∑ b : Fin 2, min (p1 b) (q1 b) := by
      have htv := singleBinaryBackwardProb_tv_le hμ1.1 hμ1.2
        (x_K ⟨1, Finset.mem_univ 1⟩) (x'_K ⟨1, Finset.mem_univ 1⟩)
      rw [finTvDist_eq_one_sub_sum_min (singleBinaryBackwardProb_sum_eq_one hμ1.1 hμ1.2 _)
        (singleBinaryBackwardProb_sum_eq_one hμ1.1 hμ1.2 _)] at htv; linarith
    rw [probTvDist_pmf_eq_one_sub_sum_min]
    have hsum_eq : (∑ z_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2,
        min
          (condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            Finset.univ x_K hx z_K).toReal
          (condSubsetAgedPMF (C.trajectoryPMF 2 (productSlicePMF μ₀)) 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
            Finset.univ x'_K hx' z_K).toReal) =
        ∑ p : Fin 2 × Fin 2, min (p0 p.1 * p1 p.2) (q0 p.1 * q1 p.2) := by
      refine Fintype.sum_equiv (univFin2Equiv.trans fin2PairEquiv) _ _ fun z_K ↦ ?_
      rw [twoUserBinary_zero_cond_eq hblock hW0 μ₀ Finset.univ x_K hx z_K,
        twoUserBinary_zero_cond_eq hblock hW0 μ₀ Finset.univ x'_K hx' z_K]
      have hprod : ∀ f : (i : (Finset.univ : Finset (Fin 2))) → ℝ,
          (∏ i : (Finset.univ : Finset (Fin 2)), f i) =
            f ⟨0, Finset.mem_univ 0⟩ * f ⟨1, Finset.mem_univ 1⟩ := fun f ↦ by
        rw [Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) f
          (fun j : Fin 2 ↦ f ⟨j, Finset.mem_univ j⟩) (fun _ ↦ rfl), Fin.prod_univ_two]
      rw [hprod, hprod]; rfl
    have hprod_le : (∑ a : Fin 2, min (p0 a) (q0 a)) * (∑ b : Fin 2, min (p1 b) (q1 b)) ≤
        ∑ p : Fin 2 × Fin 2, min (p0 p.1 * p1 p.2) (q0 p.1 * q1 p.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      have hb0 : 0 ≤ min (p1 b) (q1 b) := le_min (singleBinaryBackwardProb_nonneg hμ1.1 hμ1.2 _ b)
        (singleBinaryBackwardProb_nonneg hμ1.1 hμ1.2 _ b)
      exact le_min
        (mul_le_mul (min_le_left _ _) (min_le_left _ _) hb0
          (singleBinaryBackwardProb_nonneg hμ0.1 hμ0.2 _ a))
        (mul_le_mul (min_le_right _ _) (min_le_right _ _) hb0
          (singleBinaryBackwardProb_nonneg hμ0.1 hμ0.2 _ a))
    rw [hsum_eq]; nlinarith
  have hone :
      20 / 29 ≤ cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
        (fun _ ↦ Finset.univ) 1 := by
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then 1 else 0
    have hW : IsStochasticMatrix W :=
      ⟨fun _ k ↦ by fin_cases k <;> norm_num [W], fun j ↦ by fin_cases j <;> simp [W]⟩
    let C := twoUserBinaryTransitionBlocks.withCouplingWeight W hW
    let μ := productSlicePMF (fun _ : Fin 2 ↦ uniformBinaryPMF)
    let π := C.trajectoryPMF 2 μ
    have hπ : π ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 1 :=
      ⟨C, fun _ ↦ uniformBinaryPMF, rfl,
        fun j k _ ↦ by fin_cases j <;> fin_cases k <;> norm_num [C, W], rfl⟩
    have hsnap : ∀ x y : Fin 2 → Fin 2, (C.snapshotTransPMF x y).toReal =
        twoUserBinaryTransition (y 0) (x 0) * twoUserBinaryTransition (y 1) (x 0) := fun x y ↦ by
      have hu : ∀ j a, C.userTransProb j x a = twoUserBinaryTransition a (x 0) := fun j a ↦ by
        rw [C.userTransProb_apply, Fin.sum_univ_two]; simp [C, W]
      rw [C.snapshotTransPMF_apply, Fin.prod_univ_two, hu, hu, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (isStochasticMatrix_twoUserBinaryTransition.nonneg _ _),
        ENNReal.toReal_ofReal (isStochasticMatrix_twoUserBinaryTransition.nonneg _ _)]
    have hμ_val : ∀ x : Fin 2 → Fin 2, (μ x).toReal = 1 / 4 := fun x ↦ by
      rw [productSlicePMF_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
      simp [uniformBinaryPMF_apply]; norm_num
    have hmarg_const : ∀ b : Fin 2,
        (subsetSliceMarginal π 1 Finset.univ (fun _ ↦ b)).toReal = 29 / 100 := fun b ↦ by
      rw [subsetSliceMarginal_twoStep_univ, ENNReal.toReal_sum fun x _ ↦
        ENNReal.mul_ne_top (μ.apply_ne_top x) ((C.snapshotTransPMF x).apply_ne_top _)]
      simp_rw [ENNReal.toReal_mul, hμ_val, hsnap]
      have hsum := Fintype.sum_equiv fin2PairEquiv
        (fun x : Fin 2 → Fin 2 ↦
          (1 / 4 : ℝ) * (twoUserBinaryTransition b (x 0) * twoUserBinaryTransition b (x 0)))
        (fun p : Fin 2 × Fin 2 ↦
          (1 / 4 : ℝ) * (twoUserBinaryTransition b p.1 * twoUserBinaryTransition b p.1))
        (fun _ ↦ rfl)
      rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases fin2_cases b with rfl | rfl <;> norm_num [twoUserBinaryTransition_apply]
    let x_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun _ ↦ 0
    let x'_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun _ ↦ 1
    have hx := twoUserBinary_uniform_marginal_ne_zero C rfl x_K
    have hx' := twoUserBinary_uniform_marginal_ne_zero C rfl x'_K
    have htv : probTvDist
        (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x_K hx).toMeasure
        (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x'_K hx').toMeasure =
        20 / 29 := by
      rw [probTvDist_pmf_eq_finTvDist, finTvDist_apply]
      have hsum := Fintype.sum_equiv (univFin2Equiv.trans fin2PairEquiv)
        (fun z_K : (i : (Finset.univ : Finset (Fin 2))) → Fin 2 ↦
          |(condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x_K hx z_K).toReal -
            (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x'_K hx' z_K).toReal|)
        (fun p : Fin 2 × Fin 2 ↦
          |(1 / 4 : ℝ) * (twoUserBinaryTransition 0 p.1 * twoUserBinaryTransition 0 p.1) /
              (29 / 100) -
            (1 / 4 : ℝ) * (twoUserBinaryTransition 1 p.1 * twoUserBinaryTransition 1 p.1) /
              (29 / 100)|)
        (fun z_K ↦ by
          rw [condSubsetAgedPMF_twoStep_univ, condSubsetAgedPMF_twoStep_univ,
            ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
            hμ_val, hsnap, hsnap, hmarg_const 0, hmarg_const 1]; rfl)
      change (1 / 2 : ℝ) * ∑ z_K,
          |(condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x_K hx z_K).toReal -
            (condSubsetAgedPMF π 1 (fun _ ↦ 1) (fun _ ↦ le_rfl) Finset.univ x'_K hx' z_K).toReal| =
        20 / 29
      rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [twoUserBinaryTransition_apply]
    rw [← htv, cmcLeakageCoeff_apply]
    exact probTvDist_le_familyAgedCorrDist hπ 1 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ Finset.univ) 0 x_K x'_K hx hx'
  exact ⟨hzero, hone, by linarith⟩

end TwoUserBinaryNonCollapse

end Papers.arxiv_2511_18025
