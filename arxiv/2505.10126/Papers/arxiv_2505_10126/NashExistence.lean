module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10126.Continuity
public import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Nonstationary Nonzero-Sum Markov Games: Existence of a Nash Equilibrium (Theorem 2)

This module formalizes Section 4 of *Nonstationary nonzero-sum Markov games under a probability
criterion* (arXiv:2505.10126) under standard Lean axioms: optimal continuation responses
$\hat{F}_n^k$, Bellman optimality operator $T_{n,k}^{\bm{\phi}_n^{-k}}$, value iteration
$u_n^m \uparrow u_n^*$, Theorem 2(a), continuity of $\hat{F}_n^k$, best-response correspondences,
Fan–Glicksberg fixed-point existence, and Theorem 2(b)–(c).

## Main declarations

- `markovSupValue`, `hatValue`, `hatValue_eq_markovSupValue`, `stageOptOp`, `optIter`, `optLimit`,
  `optSelector`, `theorem2a_of_isReachableState`, `theorem2a_of_assumptionATraj`,
  `continuous_hatValue_of_isReachableState`, `continuous_hatValue`, `bestResponseCorrReach`,
  `bestResponseCorr`, `theorem2b_of_isReachableState`, `theorem2b_of_assumptionATraj`,
  `isNashEquilibrium_of_optimality2_of_isReachableState`, `exists_markov_isNashEquilibrium`.

## Source correspondence

- `\label{sec4}`, `\label{thm2}` (`(\ref{algorithm1})`, `(\ref{2.5})`, `(\ref{2.6})`,
  `(\ref{o1})`–`(\ref{o3})`, `(\ref{optimality})`, `(\ref{optimality1})`, `(\ref{f_k})`,
  `(\ref{f_nk})`, `(\ref{optimality2})`): declarations listed above.

## Formalization Notes

Uniqueness in Theorem 2(a) (`(\ref{optimality})`) on arbitrary $(i, \bm{\lambda}) \in
(S_n \setminus D) \times \mathbb{Q}^N$ for $n \ge 1$ requires either reachability
(`IsReachableState n i`) under `AssumptionA` or prefix-level finite hitting (`AssumptionATraj`),
as shown in `Papers.arxiv_2505_10126.UnreachableStates`; Theorem 2(c) holds unconditionally
under `AssumptionA`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2505_10126
namespace NonstationaryMarkovGame

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-! ### 1. Optimal continuation responses $\hat{F}_n^k$ and Bellman optimality operator -/

private lemma updateMarkovMultipolicy_stage (φ : G.MarkovMultipolicy) (k : Fin N)
    (ψ : G.MarkovPolicy k) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ) :
    (fun l ↦ G.updateMarkovMultipolicy φ k ψ l n i lam) =
      Function.update (fun l ↦ φ l n i lam) k (ψ n i lam) := by
  funext l; by_cases hl : l = k; · (subst hl; simp)
  · simp [hl]

/-- Markov optimal continuation response $\sup_{\psi \in \Pi_m^k} F_n^k(i, \bm{\lambda},
[\bm{\phi}^{-k}, \psi])$ for all $n \ge 0$. -/
noncomputable def markovSupValue [Countable State] (k : Fin N) (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) : ℝ :=
  ⨆ ψ : G.MarkovPolicy k, G.markovValue k n i lam (G.updateMarkovMultipolicy φ k ψ)

/-- Definitional expansion of `markovSupValue`. -/
lemma markovSupValue_def [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) : G.markovSupValue k n i lam φ =
      ⨆ ψ : G.MarkovPolicy k, G.markovValue k n i lam (G.updateMarkovMultipolicy φ k ψ) := by rfl

/-- Optimal continuation response $\hat{F}_n^k(i, \bm{\lambda}, \bm{\phi}^{-k})$: over $\Pi^k$
at stage $0$ and over $\Pi_m^k$ at stages $n \ge 1$. -/
noncomputable def hatValue [Countable State] (k : Fin N) :
    (n : ℕ) → G.S n → (Fin N → ℚ) → G.MarkovMultipolicy → ℝ
  | 0, i, lam, φ => G.bestResponseValue k i lam (G.markovToMultipolicy φ)
  | n + 1, i, lam, φ => G.markovSupValue k (n + 1) i lam φ

/-- Stage-$0$ evaluation of `hatValue`. -/
@[simp] lemma hatValue_zero [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) :
    G.hatValue k 0 i lam φ = G.bestResponseValue k i lam (G.markovToMultipolicy φ) := by rfl

/-- Positive-stage evaluation of `hatValue`. -/
@[simp] lemma hatValue_succ [Countable State] (k : Fin N) (n : ℕ) (i : G.S (n + 1))
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.hatValue k (n + 1) i lam φ = G.markovSupValue k (n + 1) i lam φ := by rfl

/-- Every Markov response value is bounded above by `markovSupValue`. -/
lemma markovValue_update_le_markovSupValue [Countable State] (k : Fin N) (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) (ψ : G.MarkovPolicy k) :
    G.markovValue k n i lam (G.updateMarkovMultipolicy φ k ψ) ≤ G.markovSupValue k n i lam φ := by
  rw [G.markovSupValue_def]; exact le_ciSup
    (f := fun ψ' ↦ G.markovValue k n i lam (G.updateMarkovMultipolicy φ k ψ'))
    ⟨1, by rintro _ ⟨_, rfl⟩; exact G.markovValue_le_one _ _ _ _ _⟩ ψ

/-- Bounds `0 ≤ markovSupValue ≤ 1`. -/
lemma markovSupValue_mem_Icc [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) :
    0 ≤ G.markovSupValue k n i lam φ ∧ G.markovSupValue k n i lam φ ≤ 1 :=
  ⟨(G.markovValue_nonneg k n i lam (G.updateMarkovMultipolicy φ k (φ k))).trans
      (G.markovValue_update_le_markovSupValue k n i lam φ (φ k)),
    by rw [G.markovSupValue_def]; exact ciSup_le fun _ ↦ G.markovValue_le_one k n i lam _⟩

/-- For $\lambda^k \le 0$, `markovSupValue` equals $1$. -/
lemma markovSupValue_of_goal_le_zero [Countable State] (k : Fin N) (n : ℕ) (i : G.S n)
    {lam : Fin N → ℚ} (hlam : lam k ≤ 0) (φ : G.MarkovMultipolicy) :
    G.markovSupValue k n i lam φ = 1 :=
  le_antisymm (G.markovSupValue_mem_Icc k n i lam φ).2 <|
    G.markovValue_of_goal_le_zero k n i hlam (G.updateMarkovMultipolicy φ k (φ k)) ▸
      G.markovValue_update_le_markovSupValue k n i lam φ (φ k)

/-- On target states $i \in D$, `markovSupValue` equals $\mathbb{I}_{(-\infty, 0]}(\lambda^k)$. -/
lemma markovSupValue_of_mem_D [Countable State] (k : Fin N) (n : ℕ) {i : G.S n}
    (hi : i.1 ∈ G.D) (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.markovSupValue k n i lam φ = if lam k ≤ 0 then 1 else 0 := by
  have _ : Nonempty (G.MarkovPolicy k) := ⟨φ k⟩
  rw [G.markovSupValue_def]; simp_rw [G.markovValue_of_mem_D k n hi lam]; exact ciSup_const

/-- `markovSupValue` depends only on opponent policies $\bm{\phi}^{-k}$. -/
lemma markovSupValue_update_self [Countable State] (k : Fin N) (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) (ψ : G.MarkovPolicy k) :
    G.markovSupValue k n i lam (G.updateMarkovMultipolicy φ k ψ) =
      G.markovSupValue k n i lam φ := by
  simp [G.markovSupValue_def, G.updateMarkovMultipolicy_def, Function.update_idem]

/-- `hatValue` lies in $\mathscr{U}_n^k$. -/
lemma hatValue_mem_criterionSet [Countable State] (k : Fin N) (n : ℕ) (φ : G.MarkovMultipolicy) :
    (fun (i : G.OutsideD n) (lam : Fin N → ℚ) ↦ G.hatValue k n i.1 lam φ) ∈
      G.criterionSet k n := by
  cases n with
  | zero => exact ⟨fun i lam ↦ ⟨G.bestResponseValue_nonneg k i.1 lam _,
        G.bestResponseValue_le_one k i.1 lam _⟩, fun i lam hlam ↦
      le_antisymm (G.bestResponseValue_le_one k i.1 lam _) <|
        G.valueFun_of_goal_le_zero k i.1 hlam.le (G.markovToMultipolicy φ) ▸
          G.valueFun_le_bestResponseValue k i.1 lam _⟩
  | succ m => exact ⟨fun i lam ↦ G.markovSupValue_mem_Icc k (m + 1) i.1 lam φ,
      fun i _ hlam ↦ G.markovSupValue_of_goal_le_zero k (m + 1) i.1 hlam.le φ⟩

/-- `hatValue` depends only on opponent policies $\bm{\phi}^{-k}$. -/
lemma hatValue_update_self [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) (ψ : G.MarkovPolicy k) :
    G.hatValue k n i lam (G.updateMarkovMultipolicy φ k ψ) = G.hatValue k n i lam φ := by
  cases n with
  | zero => rw [hatValue_zero, hatValue_zero, G.markovToMultipolicy_update,
      G.bestResponseValue_update_self]
  | succ m => exact G.markovSupValue_update_self k (m + 1) i lam φ ψ

/-- Decomposition of `stageMixedOp` as an affine combination of player-$k$ pure-action values. -/
lemma stageMixedOp_update_eq_sum_pure (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ) (i : G.OutsideD n)
    (φ : (l : Fin N) → PMF (G.avail n l i.1)) (ψ : PMF (G.avail n k i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i (Function.update φ k ψ) lam =
      ∑ c : G.avail n k i.1,
        (ψ c).toReal * G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam := by
  classical
  have hprod : ∀ (χ : PMF (G.avail n k i.1)) (a : G.JointAction n i.1),
      (∏ l : Fin N, (Function.update φ k χ l (a l)).toReal) =
        (χ (a k)).toReal * ∏ l ∈ Finset.univ.erase k, (φ l (a l)).toReal := fun χ a ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
  simp_rw [G.stageMixedOp_def, hprod, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (a k)]
  · simp [PMF.pure_apply]; ring
  · intro c _ hne; simp [PMF.pure_apply, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ (a k)) h

/-- Bellman optimality operator $T_{n,k}^{\bm{\phi}_n^{-k}} u(i, \bm{\lambda})$. -/
noncomputable def stageOptOp (n : ℕ) (k : Fin N) (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) : ℝ :=
  ⨆ ψ : PMF (G.avail n k i.1), G.stageMixedOp n k u i (Function.update φ k ψ) lam

/-- Definitional expansion of `stageOptOp`. -/
lemma stageOptOp_def (n : ℕ) (k : Fin N) (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageOptOp n k u i φ lam =
      ⨆ ψ : PMF (G.avail n k i.1), G.stageMixedOp n k u i (Function.update φ k ψ) lam := by rfl

private lemma stageMixedOp_update_le_sup'_pure (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ) (i : G.OutsideD n)
    (φ : (l : Fin N) → PMF (G.avail n l i.1)) (ψ : PMF (G.avail n k i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i (Function.update φ k ψ) lam ≤
      Finset.univ.sup' Finset.univ_nonempty fun c : G.avail n k i.1 ↦
        G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam := by
  let M := Finset.univ.sup' Finset.univ_nonempty fun c : G.avail n k i.1 ↦
    G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam
  have h1 : ∑ c : G.avail n k i.1, (ψ c).toReal = 1 := by
    simpa [PMF.toProbDist_apply] using ψ.isProbDist_toProbDist.sum_eq_one
  rw [G.stageMixedOp_update_eq_sum_pure]
  refine (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' (s := Finset.univ) (f := fun c : G.avail n k i.1 ↦
      G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam) (Finset.mem_univ c))
    ENNReal.toReal_nonneg).trans_eq ?_
  change ∑ c : G.avail n k i.1, (ψ c).toReal * M = M; rw [← Finset.sum_mul, h1, one_mul]

/-- `stageOptOp` equals the finite maximum over pure available actions $a^k \in A_n^k(i)$. -/
lemma stageOptOp_eq_sup'_pure (n : ℕ) (k : Fin N) (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageOptOp n k u i φ lam =
      Finset.univ.sup' Finset.univ_nonempty fun c : G.avail n k i.1 ↦
        G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam := by
  rw [G.stageOptOp_def]
  refine le_antisymm (ciSup_le fun ψ ↦ G.stageMixedOp_update_le_sup'_pure n k u i φ ψ lam)
    (Finset.sup'_le _ _ fun c _ ↦
      le_ciSup (f := fun ψ ↦ G.stageMixedOp n k u i (Function.update φ k ψ) lam)
        ⟨_, by rintro _ ⟨ψ, rfl⟩; exact G.stageMixedOp_update_le_sup'_pure n k u i φ ψ lam⟩
        (PMF.pure c))

/-- Every mixed action value is bounded above by `stageOptOp`. -/
lemma stageMixedOp_update_le_stageOptOp (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ) (i : G.OutsideD n)
    (φ : (l : Fin N) → PMF (G.avail n l i.1)) (ψ : PMF (G.avail n k i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i (Function.update φ k ψ) lam ≤ G.stageOptOp n k u i φ lam := by
  rw [G.stageOptOp_eq_sup'_pure]; exact G.stageMixedOp_update_le_sup'_pure n k u i φ ψ lam

/-- The supremum in `stageOptOp` is attained by a pure action `PMF.pure c`. -/
lemma stageOptOp_attained_pure (n : ℕ) (k : Fin N) (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    ∃ c : G.avail n k i.1, G.stageOptOp n k u i φ lam =
      G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam :=
  let ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun c : G.avail n k i.1 ↦ G.stageMixedOp n k u i (Function.update φ k (PMF.pure c)) lam)
  ⟨c, (G.stageOptOp_eq_sup'_pure n k u i φ lam).trans hc⟩

/-- The supremum in `stageOptOp` is attained by a `PMF` on $A_n^k(i)$. -/
lemma stageOptOp_attained (n : ℕ) (k : Fin N) (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    ∃ ψ : PMF (G.avail n k i.1),
      G.stageOptOp n k u i φ lam = G.stageMixedOp n k u i (Function.update φ k ψ) lam :=
  let ⟨c, hc⟩ := G.stageOptOp_attained_pure n k u i φ lam; ⟨PMF.pure c, hc⟩

/-- `stageOptOp` depends only on opponent mixed actions $\bm{\phi}^{-k}$. -/
lemma stageOptOp_update_self (n : ℕ) (k : Fin N) (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (ψ : PMF (G.avail n k i.1))
    (lam : Fin N → ℚ) :
    G.stageOptOp n k u i (Function.update φ k ψ) lam = G.stageOptOp n k u i φ lam := by
  simp [G.stageOptOp_def, Function.update_idem]

/-- `stageOptOp` maps $\mathscr{U}_{n+1}^k$ into $\mathscr{U}_n^k$. -/
lemma stageOptOp_mem_criterionSet (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (φ : (i : G.OutsideD n) → (Fin N → ℚ) → (l : Fin N) → PMF (G.avail n l i.1)) :
    (fun i lam ↦ G.stageOptOp n k u i (φ i lam) lam) ∈ G.criterionSet k n :=
  ⟨fun i lam ↦ by
      dsimp only; obtain ⟨_, hψ⟩ := G.stageOptOp_attained n k u i (φ i lam) lam
      rw [hψ]; exact ⟨G.stageMixedOp_nonneg n k hu i _ lam, G.stageMixedOp_le_one n k hu i _ lam⟩,
    fun i lam hlam ↦ let ⟨_, hψ⟩ := G.stageOptOp_attained n k u i (φ i lam) lam
      hψ.trans (G.stageMixedOp_of_neg n k hu i _ hlam)⟩

/-- Monotonicity of `stageOptOp` on $\mathscr{U}_{n+1}^k$. -/
lemma stageOptOp_mono (n : ℕ) (k : Fin N) {u v : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
    (hu : u ∈ G.criterionSet k (n + 1)) (hv : v ∈ G.criterionSet k (n + 1))
    (huv : ∀ j lam, u j lam ≤ v j lam) (i : G.OutsideD n)
    (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageOptOp n k u i φ lam ≤ G.stageOptOp n k v i φ lam :=
  let ⟨ψ, hψ⟩ := G.stageOptOp_attained n k u i φ lam
  hψ.trans_le ((G.stageMixedOp_mono n k hu hv huv i _ lam).trans
    (G.stageMixedOp_update_le_stageOptOp n k v i φ ψ lam))

private lemma stageMixedOp_congr_of_trans_pos {n : ℕ} {k : Fin N}
    {u v : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (i : G.OutsideD n)
    (huv : ∀ j : G.OutsideD (n + 1), (∃ a, 0 < G.trans n i.1 a j.1) → ∀ g, u j g = v j g)
    (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i φ lam = G.stageMixedOp n k v i φ lam := by
  rw [G.stageMixedOp_def, G.stageMixedOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * _) ?_
  rw [G.stageActionOp_def, G.stageActionOp_def]; congr 1; refine tsum_congr fun j ↦ ?_
  by_cases hpos : 0 < G.trans n i.1 a j.1
  · rw [huv j ⟨a, hpos⟩]
  · simp [nonpos_iff_eq_zero.mp (le_of_not_gt hpos)]

private lemma tendsto_stageMixedOp {n : ℕ} {k : Fin N}
    {u : ℕ → G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} {uLim : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
    (i : G.OutsideD n) {φs : ℕ → (l : Fin N) → PMF (G.avail n l i.1)}
    {φ : (l : Fin N) → PMF (G.avail n l i.1)} (hu : ∀ m, u m ∈ G.criterionSet k (n + 1))
    (htend_u : ∀ j : G.OutsideD (n + 1), (∃ a, 0 < G.trans n i.1 a j.1) → ∀ g,
      Tendsto (fun m ↦ u m j g) atTop (𝓝 (uLim j g)))
    (htend_φ : ∀ l a, Tendsto (fun m ↦ (φs m l a).toReal) atTop (𝓝 (φ l a).toReal))
    (lam : Fin N → ℚ) :
    Tendsto (fun m ↦ G.stageMixedOp n k (u m) i (φs m) lam) atTop
      (𝓝 (G.stageMixedOp n k uLim i φ lam)) := by
  classical
  have hsum : ∀ (s : Finset (G.JointAction n i.1)) {f : G.JointAction n i.1 → ℕ → ℝ}
      {g : G.JointAction n i.1 → ℝ}, (∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) →
      Tendsto (fun m ↦ ∑ x ∈ s, f x m) atTop (𝓝 (∑ x ∈ s, g x)) := fun s _ _ h ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (h a (Finset.mem_insert_self a s')).add
        (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
  have hprod : ∀ (s : Finset (Fin N)) (a : G.JointAction n i.1), Tendsto
      (fun m ↦ ∏ l ∈ s, (φs m l (a l)).toReal) atTop (𝓝 (∏ l ∈ s, (φ l (a l)).toReal)) :=
    fun s a ↦ Finset.induction_on s (by simp) fun l s' hl ih ↦ by
      simp_rw [Finset.prod_insert hl]; exact (htend_φ l (a l)).mul ih
  simp_rw [G.stageMixedOp_def]
  refine hsum Finset.univ fun a _ ↦ (tendsto_const_nhds.add (tendsto_tsum_of_dominated_convergence
    ((G.summable_toReal_trans n i.1 a).subtype _) (fun j ↦ ?_)
    (Filter.Eventually.of_forall fun m j ↦ ?_))).mul (hprod Finset.univ a)
  · by_cases hpos : 0 < G.trans n i.1 a j.1
    · exact (htend_u j ⟨a, hpos⟩ _).mul_const _
    · simp [nonpos_iff_eq_zero.mp (le_of_not_gt hpos)]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hu m).1 j _).1,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg ((hu m).1 j _).2

/-! ### 2. Value iteration `optIter` and pointwise limit `optLimit` -/

/-- Optimality value-iteration sequence $u_n^m$ from `(\ref{algorithm1})` (also $v_{n,k}^m$ in
Section 5 Lemma 2). -/
noncomputable def optIter (k : Fin N) (φ : G.MarkovMultipolicy) :
    (m : ℕ) → (n : ℕ) → G.OutsideD n → (Fin N → ℚ) → ℝ
  | 0, _, _, lam => if lam k ≤ 0 then 1 else 0
  | m + 1, n, i, lam => G.stageOptOp n k (optIter k φ m (n + 1)) i (fun l ↦ φ l n i.1 lam) lam

/-- Base step of `optIter`: $u_n^0(i, \bm{\lambda}) = \mathbb{I}_{(-\infty, 0]}(\lambda^k)$. -/
@[simp] lemma optIter_zero (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.optIter k φ 0 n i lam = if lam k ≤ 0 then 1 else 0 := by rfl

/-- Inductive step of `optIter`: $u_n^{m+1} = T_{n,k}^{\bm{\phi}_n^{-k}} u_{n+1}^m$. -/
@[simp] lemma optIter_succ (k : Fin N) (φ : G.MarkovMultipolicy) (m n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.optIter k φ (m + 1) n i lam =
      G.stageOptOp n k (G.optIter k φ m (n + 1)) i (fun l ↦ φ l n i.1 lam) lam := by rfl

/-- `optIter` depends only on opponent policies $\bm{\phi}^{-k}$. -/
lemma optIter_update_self (k : Fin N) (φ : G.MarkovMultipolicy) (ψ : G.MarkovPolicy k) (m : ℕ) :
    ∀ (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ),
      G.optIter k (G.updateMarkovMultipolicy φ k ψ) m n i lam = G.optIter k φ m n i lam := by
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro n i lam
    rw [optIter_succ, optIter_succ, show G.optIter k (G.updateMarkovMultipolicy φ k ψ) m (n + 1) =
        G.optIter k φ m (n + 1) from funext fun j ↦ funext fun g ↦ ih (n + 1) j g,
      G.updateMarkovMultipolicy_stage, G.stageOptOp_update_self]

/-- Every iterate $u_n^m$ lies in $\mathscr{U}_n^k$. -/
lemma optIter_mem_criterionSet (k : Fin N) (φ : G.MarkovMultipolicy) (m : ℕ) :
    ∀ n : ℕ, G.optIter k φ m n ∈ G.criterionSet k n := by
  induction m with
  | zero => intro _; exact ⟨fun _ lam ↦ by rw [optIter_zero]; split_ifs <;> norm_num,
      fun _ lam hlam ↦ by simp [optIter_zero, hlam.le]⟩
  | succ m ih => intro n; exact G.stageOptOp_mem_criterionSet n k (ih (n + 1)) _

/-- Monotonicity `(\ref{2.5})`: $u_n^m(i, \bm{\lambda}) \le u_n^{m+1}(i, \bm{\lambda})$. -/
lemma optIter_le_succ (k : Fin N) (φ : G.MarkovMultipolicy) (m : ℕ) :
    ∀ (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ),
      G.optIter k φ m n i lam ≤ G.optIter k φ (m + 1) n i lam := by
  induction m with
  | zero =>
    intro n i lam; rw [optIter_zero, optIter_succ]; split_ifs with hlam
    · refine le_trans ?_ (G.stageMixedOp_update_le_stageOptOp n k (G.optIter k φ 0 (n + 1)) i
        (fun l ↦ φ l n i.1 lam) (φ k n i.1 lam) lam)
      rw [Function.update_eq_self, G.stageMixedOp_eq_sum_prodPMF]
      have hact : ∀ a : G.JointAction n i.1,
          G.stageActionOp n k (G.optIter k φ 0 (n + 1)) i a lam = 1 := fun a ↦ by
        have hr : lam k ≤ G.reward n k i.1 a := hlam.trans (G.reward_nonneg n k i.1 a)
        have hsub : (lam - G.rewardVec n i.1 a) k ≤ 0 := by
          simp only [Pi.sub_apply, rewardVec_apply]; linarith [G.reward_nonneg n k i.1 a]
        rw [G.stageActionOp_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        simp_rw [optIter_zero, ite_eq_left_iff.mpr fun h ↦ absurd hsub h, one_mul]
        rw [← G.complTransProb_eq_tsum_outsideD, G.targetTransProb_add_complTransProb]
      simp_rw [hact, one_mul]; exact (G.sum_prodPMF_toReal_eq_one _).ge
    · exact ((G.optIter_mem_criterionSet k φ 1 n).1 i lam).1
  | succ m ih =>
    intro n i lam; exact G.stageOptOp_mono n k (G.optIter_mem_criterionSet k φ m (n + 1))
      (G.optIter_mem_criterionSet k φ (m + 1) (n + 1)) (ih (n + 1)) i _ lam

/-- Monotonicity of $m \mapsto u_n^m(i, \bm{\lambda})$. -/
lemma optIter_monotone (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : Monotone fun m ↦ G.optIter k φ m n i lam :=
  monotone_nat_of_le_succ fun m ↦ G.optIter_le_succ k φ m n i lam

/-- Pointwise limit $u_n^*(i, \bm{\lambda}) := \lim_{m \to \infty} u_n^m(i, \bm{\lambda})$. -/
noncomputable def optLimit (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : ℝ :=
  ⨆ m : ℕ, G.optIter k φ m n i lam

/-- Definitional expansion of `optLimit`. -/
lemma optLimit_def (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.optLimit k φ n i lam = ⨆ m : ℕ, G.optIter k φ m n i lam := by rfl

/-- Pointwise convergence $u_n^m(i, \bm{\lambda}) \to u_n^*(i, \bm{\lambda})$. -/
lemma tendsto_optIter (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) :
    Tendsto (fun m ↦ G.optIter k φ m n i lam) atTop (𝓝 (G.optLimit k φ n i lam)) := by
  rw [G.optLimit_def]; exact tendsto_atTop_ciSup (G.optIter_monotone k φ n i lam)
    ⟨1, by rintro _ ⟨m, rfl⟩; exact ((G.optIter_mem_criterionSet k φ m n).1 i lam).2⟩

/-- Every iterate $u_n^m$ is bounded above by `optLimit`. -/
lemma optIter_le_optLimit (k : Fin N) (φ : G.MarkovMultipolicy) (m n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.optIter k φ m n i lam ≤ G.optLimit k φ n i lam := by
  rw [G.optLimit_def]; exact le_ciSup (f := fun t ↦ G.optIter k φ t n i lam)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact ((G.optIter_mem_criterionSet k φ t n).1 i lam).2⟩ m

/-- The limit $u_n^*$ lies in $\mathscr{U}_n^k$. -/
lemma optLimit_mem_criterionSet (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) :
    G.optLimit k φ n ∈ G.criterionSet k n := by
  have hle1 : ∀ i lam, G.optLimit k φ n i lam ≤ 1 := fun i lam ↦ by
    rw [G.optLimit_def]; exact ciSup_le fun m ↦ ((G.optIter_mem_criterionSet k φ m n).1 i lam).2
  exact ⟨fun i lam ↦ ⟨((G.optIter_mem_criterionSet k φ 0 n).1 i lam).1.trans
      (G.optIter_le_optLimit k φ 0 n i lam), hle1 i lam⟩,
    fun i lam hlam ↦ le_antisymm (hle1 i lam) <|
      (G.optIter_mem_criterionSet k φ 0 n).2 i lam hlam ▸ G.optIter_le_optLimit k φ 0 n i lam⟩

/-- Fixed-point equation `(\ref{2.6})`: $u_n^* = T_{n,k}^{\bm{\phi}_n^{-k}} u_{n+1}^*$. -/
theorem optLimit_eq_stageOptOp (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.optLimit k φ n i lam =
      G.stageOptOp n k (G.optLimit k φ (n + 1)) i (fun l ↦ φ l n i.1 lam) lam := by
  refine le_antisymm
    (le_of_tendsto ((G.tendsto_optIter k φ n i lam).comp (tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun m ↦ G.stageOptOp_mono n k
        (G.optIter_mem_criterionSet k φ m (n + 1)) (G.optLimit_mem_criterionSet k φ (n + 1))
        (G.optIter_le_optLimit k φ m (n + 1)) i _ lam)) ?_
  rw [G.stageOptOp_def]; refine ciSup_le fun ψ ↦
    le_of_tendsto (G.tendsto_stageMixedOp i (fun m ↦ G.optIter_mem_criterionSet k φ m (n + 1))
      (fun j _ g ↦ G.tendsto_optIter k φ (n + 1) j g) (fun _ _ ↦ tendsto_const_nhds) lam)
      (Filter.Eventually.of_forall fun m ↦
        (G.stageMixedOp_update_le_stageOptOp n k (G.optIter k φ m (n + 1)) i _ ψ lam).trans
          (G.optIter_le_optLimit k φ (m + 1) n i lam))

/-- Markov selector $\psi_*^k \in \Pi_m^k$ attaining `optLimit` at every stage (`(\ref{o3})`). -/
noncomputable def optSelector (k : Fin N) (φ : G.MarkovMultipolicy) : G.MarkovPolicy k :=
  fun n i lam ↦ by
    classical
    exact if hi : i.1 ∉ G.D then
      (G.stageOptOp_attained n k (G.optLimit k φ (n + 1)) ⟨i, hi⟩
        (fun l ↦ φ l n i lam) lam).choose
    else φ k n i lam

/-- Attainment `(\ref{o3})`: `optSelector` achieves `optLimit` under `stageMixedOp`. -/
theorem optLimit_eq_stageMixedOp_optSelector (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ)
    (i : G.OutsideD n) (lam : Fin N → ℚ) : G.optLimit k φ n i lam =
      G.stageMixedOp n k (G.optLimit k φ (n + 1)) i
        (fun l ↦ G.updateMarkovMultipolicy φ k (G.optSelector k φ) l n i.1 lam) lam := by
  rw [G.updateMarkovMultipolicy_stage, G.optLimit_eq_stageOptOp]; classical
  simpa [optSelector, i.2] using
    (G.stageOptOp_attained n k (G.optLimit k φ (n + 1)) i (fun l ↦ φ l n i.1 lam) lam).choose_spec

private lemma continuous_iSup_update (k : Fin N) (f : G.MarkovMultipolicy → ℝ)
    (hf : Continuous f) (hbd : ∀ φ, 0 ≤ f φ ∧ f φ ≤ 1) :
    Continuous (fun φ ↦ ⨆ ψ : G.MarkovPolicy k, f (G.updateMarkovMultipolicy φ k ψ)) := by
  have hcont_upd : Continuous (fun p : G.MarkovMultipolicy × G.MarkovPolicy k ↦
      G.updateMarkovMultipolicy p.1 k p.2) := continuous_pi fun l ↦ by
    by_cases hl : l = k
    · subst hl; convert continuous_snd using 1; funext p; simp
    · convert (continuous_apply l).comp continuous_fst using 1; funext p; simp [hl]
  refine UniformContinuous.continuous ?_
  rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]; intro ε hε
  have hpre := (CompactSpace.uniformContinuous_of_continuous (hf.comp hcont_upd))
    (Metric.dist_mem_uniformity (half_pos hε))
  rw [Filter.mem_map, uniformity_prod_eq_comap_prod, Filter.mem_comap] at hpre
  obtain ⟨W, hW, hWsub⟩ := hpre; obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 hW
  refine Filter.mem_of_superset hU fun ⟨φ₁, φ₂⟩ hφ ↦ ?_
  have hpt : ∀ ψ, |f (G.updateMarkovMultipolicy φ₁ k ψ) - f (G.updateMarkovMultipolicy φ₂ k ψ)| <
      ε / 2 := fun ψ ↦ by
    simpa [Real.dist_eq] using
      (show dist _ _ < ε / 2 from @hWsub ((φ₁, ψ), (φ₂, ψ)) (hUV ⟨hφ, refl_mem_uniformity hV⟩))
  have hbdd : ∀ φ, BddAbove (Set.range fun ψ ↦ f (G.updateMarkovMultipolicy φ k ψ)) :=
    fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; exact (hbd _).2⟩
  have h1 : (⨆ ψ, f (G.updateMarkovMultipolicy φ₁ k ψ)) ≤
      (⨆ ψ, f (G.updateMarkovMultipolicy φ₂ k ψ)) + ε / 2 := ciSup_le fun ψ ↦ by
    linarith [(abs_lt.1 (hpt ψ)).2, le_ciSup (hbdd φ₂) ψ]
  have h2 : (⨆ ψ, f (G.updateMarkovMultipolicy φ₂ k ψ)) ≤
      (⨆ ψ, f (G.updateMarkovMultipolicy φ₁ k ψ)) + ε / 2 := ciSup_le fun ψ ↦ by
    linarith [(abs_lt.1 (hpt ψ)).1, le_ciSup (hbdd φ₁) ψ]
  change dist _ _ < ε; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### 3. Theorem 2(a), continuity of $\hat{F}_n^k$, and reachability invariance -/

section Theorem2
variable [Countable State]

private lemma eq_markovSupValue_of_bellmanOpt_aux (k : Fin N) (φ : G.MarkovMultipolicy)
    (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (heq : ∀ n (i : G.OutsideD n) lam,
      u n i lam = G.stageOptOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam)
    (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ)
    (hcmp : ∀ ψ : G.MarkovPolicy k, (∀ m (j : G.OutsideD m) g, G.stageMixedOp m k (u (m + 1)) j
        (fun l ↦ G.updateMarkovMultipolicy φ k ψ l m j.1 g) g ≤ u m j g) →
      G.markovValue k n i.1 lam (G.updateMarkovMultipolicy φ k ψ) ≤ u n i lam)
    (huniq : ∀ ψ : G.MarkovPolicy k, (∀ m (j : G.OutsideD m) g, u m j g =
        G.stageMixedOp m k (u (m + 1)) j (fun l ↦ G.updateMarkovMultipolicy φ k ψ l m j.1 g) g) →
      u n i lam = G.markovValue k n i.1 lam (G.updateMarkovMultipolicy φ k ψ)) :
    u n i lam = G.markovSupValue k n i.1 lam φ := by
  refine le_antisymm ?_ (by
    rw [G.markovSupValue_def]; refine ciSup_le fun ψ ↦ hcmp ψ fun m j g ↦ ?_
    rw [G.updateMarkovMultipolicy_stage, heq m j g]
    exact G.stageMixedOp_update_le_stageOptOp m k (u (m + 1)) j _ _ g)
  classical
  let ψu : G.MarkovPolicy k := fun m j g ↦ if hj : j.1 ∉ G.D then
    (G.stageOptOp_attained m k (u (m + 1)) ⟨j, hj⟩ (fun l ↦ φ l m j g) g).choose else φ k m j g
  rw [huniq ψu fun m j g ↦ by
    rw [G.updateMarkovMultipolicy_stage, heq m j g]
    simpa [ψu, j.2] using
      (G.stageOptOp_attained m k (u (m + 1)) j (fun l ↦ φ l m j.1 g) g).choose_spec]
  exact G.markovValue_update_le_markovSupValue k n i.1 lam φ ψu

/-- Under Assumption A, the stage-$0$ history-dependent supremum equals the Markov supremum. -/
theorem bestResponseValue_markov_eq_markovSupValue (hA : G.AssumptionA) (k : Fin N) (i : G.S 0)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.bestResponseValue k i lam (G.markovToMultipolicy φ) = G.markovSupValue k 0 i lam φ := by
  by_cases hiD : i.1 ∈ G.D
  · have _ : Nonempty (G.Policy k) := ⟨G.markovToPolicy (φ k)⟩
    rw [G.markovSupValue_of_mem_D k 0 hiD lam φ, G.bestResponseValue_def]
    simp_rw [G.valueFun_of_mem_D k hiD lam]; exact ciSup_const
  · refine le_antisymm ?_ (by
      rw [G.markovSupValue_def]; refine ciSup_le fun ψ ↦ ?_
      rw [G.markovValue_zero, G.markovToMultipolicy_update, G.bestResponseValue_def]
      exact le_ciSup (f := fun π' ↦ G.valueFun k i lam (G.updateMultipolicy _ k π'))
        ⟨1, by rintro _ ⟨_, rfl⟩; exact G.valueFun_le_one _ _ _ _⟩ (G.markovToPolicy ψ))
    rw [← G.eq_markovSupValue_of_bellmanOpt_aux k φ (G.optLimit k φ)
        (G.optLimit_eq_stageOptOp k φ) 0 ⟨i, hiD⟩ lam (fun _ hge ↦
          G.comparison_markov_ge_of_isReachableState hA k _ _ (G.optLimit_mem_criterionSet k φ)
            hge 0 ⟨i, hiD⟩ (G.isReachableState_zero i) lam)
        (fun _ hbell ↦ G.eq_markovValue_of_bellman_of_isReachableState hA k _ _
          (G.optLimit_mem_criterionSet k φ) hbell 0 ⟨i, hiD⟩ (G.isReachableState_zero i) lam),
      G.bestResponseValue_def]
    refine ciSup_le fun π' ↦ G.comparison_history_ge hA k
      (G.updateMultipolicy (G.markovToMultipolicy φ) k π') (G.optLimit k φ)
      (G.optLimit_mem_criterionSet k φ) (fun m h hi ↦ ?_) ⟨i, hiD⟩ lam
    have hupd : (fun l ↦ G.updateMultipolicy (G.markovToMultipolicy φ) k π' l m h) =
        Function.update (fun l ↦ φ l m h.curState h.curGoal) k (π' m h) := by
      funext l; by_cases hl : l = k; · (subst hl; simp)
      · simp [hl]
    rw [hupd, G.optLimit_eq_stageOptOp]
    exact G.stageMixedOp_update_le_stageOptOp m k (G.optLimit k φ (m + 1)) ⟨h.curState, hi⟩ _ _ _

/-- Under Assumption A, $\hat{F}_n^k$ equals `markovSupValue` for all $n \ge 0$ and $i$. -/
theorem hatValue_eq_markovSupValue (hA : G.AssumptionA) (k : Fin N) (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.hatValue k n i lam φ = G.markovSupValue k n i lam φ := by
  cases n with
  | zero => exact G.bestResponseValue_markov_eq_markovSupValue hA k i lam φ
  | succ _ => rfl

/-- Under Assumption A, `optLimit` agrees with $\hat{F}_n^k$ on all reachable states. -/
theorem optLimit_eq_hatValue_of_isReachableState (hA : G.AssumptionA) (k : Fin N)
    (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n) (hreach : G.IsReachableState n i.1)
    (lam : Fin N → ℚ) : G.optLimit k φ n i lam = G.hatValue k n i.1 lam φ :=
  (G.eq_markovSupValue_of_bellmanOpt_aux k φ (G.optLimit k φ) (G.optLimit_eq_stageOptOp k φ) n i
    lam (fun _ hge ↦ G.comparison_markov_ge_of_isReachableState hA k _ _
      (G.optLimit_mem_criterionSet k φ) hge n i hreach lam)
    (fun _ hbell ↦ G.eq_markovValue_of_bellman_of_isReachableState hA k _ _
      (G.optLimit_mem_criterionSet k φ) hbell n i hreach lam)).trans
    (G.hatValue_eq_markovSupValue hA k n i.1 lam φ).symm

/-- Under `AssumptionATraj`, `optLimit` agrees with $\hat{F}_n^k$ on all states outside $D$. -/
theorem optLimit_eq_hatValue (hAT : G.AssumptionATraj) (k : Fin N) (φ : G.MarkovMultipolicy)
    (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    G.optLimit k φ n i lam = G.hatValue k n i.1 lam φ :=
  (G.eq_markovSupValue_of_bellmanOpt_aux k φ (G.optLimit k φ) (G.optLimit_eq_stageOptOp k φ) n i
    lam (fun _ hge ↦ G.comparison_markov_ge hAT k _ _ (G.optLimit_mem_criterionSet k φ) hge n i
      lam) (fun _ hbell ↦ G.eq_markovValue_of_bellman hAT k _ _
      (G.optLimit_mem_criterionSet k φ) hbell n i lam)).trans
    (G.hatValue_eq_markovSupValue hAT.assumptionA k n i.1 lam φ).symm

/-- Under Assumption A, $\hat{F}_n^k$ satisfies `(\ref{optimality})` on all reachable states. -/
theorem hatValue_bellmanOpt_of_isReachableState (hA : G.AssumptionA) (k : Fin N)
    (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n) (hreach : G.IsReachableState n i.1)
    (lam : Fin N → ℚ) : G.hatValue k n i.1 lam φ = G.stageOptOp n k
      (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i (fun l ↦ φ l n i.1 lam) lam := by
  rw [← G.optLimit_eq_hatValue_of_isReachableState hA k φ n i hreach lam,
    G.optLimit_eq_stageOptOp, G.stageOptOp_def, G.stageOptOp_def]
  exact iSup_congr fun _ ↦ G.stageMixedOp_congr_of_trans_pos i (fun j ⟨a, hpos⟩ g ↦
    G.optLimit_eq_hatValue_of_isReachableState hA k φ (n + 1) j
      (G.isReachableState_of_trans_pos hreach a hpos) g) _ lam

/-- Under `AssumptionATraj`, $\hat{F}_n^k$ satisfies `(\ref{optimality})` on all states. -/
theorem hatValue_bellmanOpt (hAT : G.AssumptionATraj) (k : Fin N) (φ : G.MarkovMultipolicy)
    (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) : G.hatValue k n i.1 lam φ =
      G.stageOptOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
        (fun l ↦ φ l n i.1 lam) lam := by
  rw [← G.optLimit_eq_hatValue hAT, show (fun (j : G.OutsideD (n + 1)) g ↦
      G.hatValue k (n + 1) j.1 g φ) = G.optLimit k φ (n + 1) from
    funext fun j ↦ funext fun g ↦ (G.optLimit_eq_hatValue hAT k φ (n + 1) j g).symm,
    G.optLimit_eq_stageOptOp]

/-- **Theorem 2(a) (reachable states, under Assumption A)**: $\hat{F}_n^k \in \mathscr{U}_n^k$
uniquely solves `(\ref{optimality})` on reachable states and admits $\psi_*^k \in \Pi_m^k$
attaining `(\ref{optimality1})` and the supremum value. -/
theorem theorem2a_of_isReachableState (hA : G.AssumptionA) (k : Fin N) (φ : G.MarkovMultipolicy) :
    (∀ n, (fun (i : G.OutsideD n) lam ↦ G.hatValue k n i.1 lam φ) ∈ G.criterionSet k n) ∧
      (∀ n (i : G.OutsideD n), G.IsReachableState n i.1 → ∀ lam, G.hatValue k n i.1 lam φ =
        G.stageOptOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i (fun l ↦ φ l n i.1 lam) lam) ∧
      (∀ (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ), (∀ n, u n ∈ G.criterionSet k n) →
        (∀ n (i : G.OutsideD n) lam,
          u n i lam = G.stageOptOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam) →
        ∀ n (i : G.OutsideD n), G.IsReachableState n i.1 → ∀ lam,
          u n i lam = G.hatValue k n i.1 lam φ) ∧
      ∃ ψStar : G.MarkovPolicy k, ∀ n (i : G.OutsideD n), G.IsReachableState n i.1 → ∀ lam,
        G.hatValue k n i.1 lam φ = G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
            (fun l ↦ G.updateMarkovMultipolicy φ k ψStar l n i.1 lam) lam ∧
          G.hatValue k n i.1 lam φ =
            G.markovValue k n i.1 lam (G.updateMarkovMultipolicy φ k ψStar) :=
  ⟨fun n ↦ G.hatValue_mem_criterionSet k n φ, G.hatValue_bellmanOpt_of_isReachableState hA k φ,
    fun u hu heq n i hi lam ↦ (G.eq_markovSupValue_of_bellmanOpt_aux k φ u heq n i lam
      (fun _ hge ↦ G.comparison_markov_ge_of_isReachableState hA k _ u hu hge n i hi lam)
      (fun _ hbell ↦ G.eq_markovValue_of_bellman_of_isReachableState hA k _ u hu hbell n i hi
        lam)).trans (G.hatValue_eq_markovSupValue hA k n i.1 lam φ).symm,
    ⟨G.optSelector k φ, fun n i hi lam ↦
      ⟨(G.optLimit_eq_hatValue_of_isReachableState hA k φ n i hi lam).symm.trans <|
        (G.optLimit_eq_stageMixedOp_optSelector k φ n i lam).trans <|
          G.stageMixedOp_congr_of_trans_pos i (fun j ⟨a, hpos⟩ g ↦
            G.optLimit_eq_hatValue_of_isReachableState hA k φ (n + 1) j
              (G.isReachableState_of_trans_pos hi a hpos) g) _ lam,
      (G.optLimit_eq_hatValue_of_isReachableState hA k φ n i hi lam).symm.trans <|
        G.eq_markovValue_of_bellman_of_isReachableState hA k _ (G.optLimit k φ)
          (G.optLimit_mem_criterionSet k φ) (G.optLimit_eq_stageMixedOp_optSelector k φ)
          n i hi lam⟩⟩⟩

/-- **Theorem 2(a) (all states, under `AssumptionATraj`)**: $\hat{F}_n^k$ uniquely solves
`(\ref{optimality})` on all $(i, \bm{\lambda}) \in (S_n \setminus D) \times \mathbb{Q}^N$ and
admits a Markov selector attaining `(\ref{optimality1})` and the supremum value. -/
theorem theorem2a_of_assumptionATraj (hAT : G.AssumptionATraj) (k : Fin N)
    (φ : G.MarkovMultipolicy) :
    (∀ n, (fun (i : G.OutsideD n) lam ↦ G.hatValue k n i.1 lam φ) ∈ G.criterionSet k n) ∧
      (∀ n (i : G.OutsideD n) lam, G.hatValue k n i.1 lam φ =
        G.stageOptOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i (fun l ↦ φ l n i.1 lam) lam) ∧
      (∀ (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ), (∀ n, u n ∈ G.criterionSet k n) →
        (∀ n (i : G.OutsideD n) lam,
          u n i lam = G.stageOptOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam) →
        ∀ n (i : G.OutsideD n) lam, u n i lam = G.hatValue k n i.1 lam φ) ∧
      ∃ ψStar : G.MarkovPolicy k, ∀ n (i : G.OutsideD n) lam,
        G.hatValue k n i.1 lam φ = G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
            (fun l ↦ G.updateMarkovMultipolicy φ k ψStar l n i.1 lam) lam ∧
          G.hatValue k n i.1 lam φ =
            G.markovValue k n i.1 lam (G.updateMarkovMultipolicy φ k ψStar) :=
  ⟨fun n ↦ G.hatValue_mem_criterionSet k n φ, G.hatValue_bellmanOpt hAT k φ,
    fun u hu heq n i lam ↦ (G.eq_markovSupValue_of_bellmanOpt_aux k φ u heq n i lam
      (fun _ hge ↦ G.comparison_markov_ge hAT k _ u hu hge n i lam)
      (fun _ hbell ↦ G.eq_markovValue_of_bellman hAT k _ u hu hbell n i lam)).trans
      (G.hatValue_eq_markovSupValue hAT.assumptionA k n i.1 lam φ).symm,
    ⟨G.optSelector k φ, fun n i lam ↦ ⟨by
        rw [← G.optLimit_eq_hatValue hAT, show (fun (j : G.OutsideD (n + 1)) g ↦
            G.hatValue k (n + 1) j.1 g φ) = G.optLimit k φ (n + 1) from
          funext fun j ↦ funext fun g ↦ (G.optLimit_eq_hatValue hAT k φ (n + 1) j g).symm,
          G.optLimit_eq_stageMixedOp_optSelector],
      (G.optLimit_eq_hatValue hAT k φ n i lam).symm.trans <|
        G.eq_markovValue_of_bellman hAT k _ (G.optLimit k φ) (G.optLimit_mem_criterionSet k φ)
          (G.optLimit_eq_stageMixedOp_optSelector k φ) n i lam⟩⟩⟩

/-- Under Assumption A, $\bm{\phi} \mapsto \hat{F}_n^k(i, \bm{\lambda}, \bm{\phi})$ is
continuous on $\bm{\Pi}_m$ for every reachable state $i \in S_n$. -/
theorem continuous_hatValue_of_isReachableState (hA : G.AssumptionA) (k : Fin N) (n : ℕ)
    (i : G.S n) (hreach : G.IsReachableState n i) (lam : Fin N → ℚ) :
    Continuous (fun φ ↦ G.hatValue k n i lam φ) := by
  simp_rw [G.hatValue_eq_markovSupValue hA, G.markovSupValue_def]
  exact G.continuous_iSup_update k _ (G.continuous_markovValue_of_isReachableState hA k n i hreach
    lam) fun φ ↦ ⟨G.markovValue_nonneg k n i lam φ, G.markovValue_le_one k n i lam φ⟩

/-- Under `AssumptionATraj`, $\bm{\phi} \mapsto \hat{F}_n^k(i, \bm{\lambda}, \bm{\phi})$ is
continuous on $\bm{\Pi}_m$ for every state $i \in S_n$. -/
theorem continuous_hatValue (hAT : G.AssumptionATraj) (k : Fin N) (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) : Continuous (fun φ ↦ G.hatValue k n i lam φ) := by
  simp_rw [G.hatValue_eq_markovSupValue hAT.assumptionA, G.markovSupValue_def]
  exact G.continuous_iSup_update k _ (G.continuous_markovValue hAT k n i lam)
    fun φ ↦ ⟨G.markovValue_nonneg k n i lam φ, G.markovValue_le_one k n i lam φ⟩

/-- Under Assumption A, Markov continuation values on reachable states depend on the Markov
multipolicy only through its values on reachable states. -/
theorem markovValue_eq_of_agree_on_reachable (hA : G.AssumptionA) (k : Fin N)
    {φ₁ φ₂ : G.MarkovMultipolicy}
    (hagree : ∀ l m (j : G.S m), G.IsReachableState m j → ∀ g, φ₁ l m j g = φ₂ l m j g)
    (n : ℕ) (i : G.S n) (hreach : G.IsReachableState n i) (lam : Fin N → ℚ) :
    G.markovValue k n i lam φ₁ = G.markovValue k n i lam φ₂ := by
  by_cases hiD : i.1 ∈ G.D
  · rw [G.markovValue_of_mem_D k n hiD lam, G.markovValue_of_mem_D k n hiD lam]
  · have hle : ∀ {ψ₁ ψ₂ : G.MarkovMultipolicy},
        (∀ l m (j : G.S m), G.IsReachableState m j → ∀ g, ψ₁ l m j g = ψ₂ l m j g) →
        G.markovValue k n i lam ψ₂ ≤ G.markovValue k n i lam ψ₁ := fun {ψ₁ ψ₂} h ↦ by
      classical
      let u : ∀ m, G.OutsideD m → (Fin N → ℚ) → ℝ :=
        fun m j g ↦ if G.IsReachableState m j.1 then G.markovValue k m j.1 g ψ₁ else 1
      have hu : ∀ m, u m ∈ G.criterionSet k m := fun m ↦
        ⟨fun j g ↦ by dsimp only [u]; split_ifs; exacts [⟨G.markovValue_nonneg k m j.1 g ψ₁,
            G.markovValue_le_one k m j.1 g ψ₁⟩, by norm_num],
          fun j g hg ↦ by dsimp only [u]; split_ifs; exacts [
            G.markovValue_of_goal_le_zero k m j.1 hg.le ψ₁, rfl]⟩
      refine (G.comparison_markov_ge_of_isReachableState hA k ψ₂ u hu (fun m j g ↦ ?_) n
        ⟨i, hiD⟩ hreach lam).trans_eq (by simp [u, hreach])
      by_cases hj : G.IsReachableState m j.1
      · dsimp only [u]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hj hc,
          show (fun l ↦ ψ₂ l m j.1 g) = fun l ↦ ψ₁ l m j.1 g from
            funext fun l ↦ (h l m j.1 hj g).symm,
          G.stageMixedOp_congr_of_trans_pos j (fun r ⟨a, hpos⟩ q ↦
            ite_eq_left_iff.mpr fun hc ↦ absurd (G.isReachableState_of_trans_pos hj a hpos) hc),
          ← G.markovValue_bellman_eq]
      · dsimp only [u]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj]
        exact G.stageMixedOp_le_one m k (hu (m + 1)) j _ g
    exact le_antisymm (hle fun l m j hj g ↦ (hagree l m j hj g).symm) (hle hagree)

/-! ### 4. Best-response correspondences, Fan–Glicksberg fixed point, and Theorem 2(b)–(c) -/

/-- Player $k$'s best-response set $f_k(\bm{\phi}^{-k})$ (`(\ref{f_k})`) on predicate `P`. -/
def playerBestResponseOn (P : (n : ℕ) → G.S n → Prop) (k : Fin N) (φ : G.MarkovMultipolicy) :
    Set (G.MarkovPolicy k) :=
  {ψ | ∀ (n : ℕ) (i : G.OutsideD n), P n i.1 → ∀ (lam : Fin N → ℚ),
    G.hatValue k n i.1 lam φ = G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
      (Function.update (fun l ↦ φ l n i.1 lam) k (ψ n i.1 lam)) lam}

/-- Membership characterization of `playerBestResponseOn`. -/
@[simp] lemma mem_playerBestResponseOn_iff (P : (n : ℕ) → G.S n → Prop) (k : Fin N)
    (φ : G.MarkovMultipolicy) (ψ : G.MarkovPolicy k) : ψ ∈ G.playerBestResponseOn P k φ ↔
      ∀ (n : ℕ) (i : G.OutsideD n), P n i.1 → ∀ (lam : Fin N → ℚ), G.hatValue k n i.1 lam φ =
        G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
          (Function.update (fun l ↦ φ l n i.1 lam) k (ψ n i.1 lam)) lam := by exact Iff.rfl

/-- Joint best-response correspondence $f(\bm{\phi}) = \prod_k f_k(\bm{\phi}^{-k})$ on `P`. -/
def bestResponseCorrOn (P : (n : ℕ) → G.S n → Prop) (φ : G.MarkovMultipolicy) :
    Set G.MarkovMultipolicy := {ψ | ∀ k : Fin N, ψ k ∈ G.playerBestResponseOn P k φ}

/-- Membership characterization of `bestResponseCorrOn`. -/
@[simp] lemma mem_bestResponseCorrOn_iff (P : (n : ℕ) → G.S n → Prop)
    (φ ψ : G.MarkovMultipolicy) : ψ ∈ G.bestResponseCorrOn P φ ↔
      ∀ k : Fin N, ψ k ∈ G.playerBestResponseOn P k φ := by exact Iff.rfl

/-- Characterization of `bestResponseCorrOn` in the supremum form `(\ref{f_k})`. -/
lemma mem_bestResponseCorrOn_iff_eq_stageOptOp {P : (n : ℕ) → G.S n → Prop}
    {φ ψ : G.MarkovMultipolicy}
    (hopt : ∀ k n (i : G.OutsideD n), P n i.1 → ∀ lam, G.hatValue k n i.1 lam φ =
      G.stageOptOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i (fun l ↦ φ l n i.1 lam) lam) :
    ψ ∈ G.bestResponseCorrOn P φ ↔
      ∀ (k : Fin N) (n : ℕ) (i : G.OutsideD n), P n i.1 → ∀ (lam : Fin N → ℚ),
        G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
            (Function.update (fun l ↦ φ l n i.1 lam) k (ψ k n i.1 lam)) lam =
          G.stageOptOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
            (fun l ↦ φ l n i.1 lam) lam :=
  (G.mem_bestResponseCorrOn_iff P φ ψ).trans <|
    forall₅_congr fun k n i hi lam ↦ by rw [hopt k n i hi lam, eq_comm]

/-- Reachable-state joint best-response correspondence for Assumption A. -/
abbrev bestResponseCorrReach (φ : G.MarkovMultipolicy) : Set G.MarkovMultipolicy :=
  G.bestResponseCorrOn G.IsReachableState φ

/-- All-states joint best-response correspondence $f(\bm{\phi})$ (`(\ref{f_k})`). -/
abbrev bestResponseCorr (φ : G.MarkovMultipolicy) : Set G.MarkovMultipolicy :=
  G.bestResponseCorrOn (fun _ _ ↦ True) φ

/-- Nonemptiness of `bestResponseCorrOn P φ`. -/
lemma nonempty_bestResponseCorrOn {P : (n : ℕ) → G.S n → Prop}
    (hP : ∀ n (i : G.S n) a j, P n i → 0 < G.trans n i a j → P (n + 1) j)
    (φ : G.MarkovMultipolicy) (hopt : ∀ k n (i : G.OutsideD n), P n i.1 → ∀ lam,
      G.optLimit k φ n i lam = G.hatValue k n i.1 lam φ) : (G.bestResponseCorrOn P φ).Nonempty :=
  ⟨fun k ↦ G.optSelector k φ, fun k n i hi lam ↦ by
    rw [← G.updateMarkovMultipolicy_stage, ← hopt k n i hi lam,
      G.optLimit_eq_stageMixedOp_optSelector]
    exact G.stageMixedOp_congr_of_trans_pos i
      (fun j ⟨a, hpos⟩ g ↦ hopt k (n + 1) j (hP n i.1 a j.1 hi hpos) g) _ lam⟩

/-- Embedded convexity of `bestResponseCorrOn P φ` under `markovToReal`. -/
lemma convex_image_bestResponseCorrOn (P : (n : ℕ) → G.S n → Prop) (φ : G.MarkovMultipolicy) :
    Convex ℝ (G.markovToReal '' G.bestResponseCorrOn P φ) := by
  rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
  obtain ⟨ψ, hψ⟩ := G.convex_range_markovToReal ⟨ψ₁, rfl⟩ ⟨ψ₂, rfl⟩ ha hb hab
  refine ⟨ψ, fun k n i hi lam ↦ ?_, hψ⟩
  have hcomb : ∀ c, (ψ k n i.1 lam c).toReal =
      a * (ψ₁ k n i.1 lam c).toReal + b * (ψ₂ k n i.1 lam c).toReal := fun c ↦ by
    simpa [G.markovToReal_apply] using
      congrFun (congrFun (congrFun (congrFun (congrFun hψ k) n) i.1) lam) c
  have hlin : G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
        (Function.update (fun l ↦ φ l n i.1 lam) k (ψ k n i.1 lam)) lam =
      a * G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
          (Function.update (fun l ↦ φ l n i.1 lam) k (ψ₁ k n i.1 lam)) lam +
        b * G.stageMixedOp n k (fun j g ↦ G.hatValue k (n + 1) j.1 g φ) i
          (Function.update (fun l ↦ φ l n i.1 lam) k (ψ₂ k n i.1 lam)) lam := by
    rw [G.stageMixedOp_update_eq_sum_pure, G.stageMixedOp_update_eq_sum_pure,
      G.stageMixedOp_update_eq_sum_pure, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hcomb c]; ring
  rw [hlin, ← hψ₁ k n i hi lam, ← hψ₂ k n i hi lam, ← add_mul, hab, one_mul]

/-- Closed-graph property of `bestResponseCorrOn P` on `Set.univ`. -/
theorem hasClosedGraphOn_bestResponseCorrOn {P : (n : ℕ) → G.S n → Prop}
    (hP : ∀ n (i : G.S n) a j, P n i → 0 < G.trans n i a j → P (n + 1) j)
    (hcont : ∀ k n (i : G.S n), P n i → ∀ lam, Continuous (fun φ ↦ G.hatValue k n i lam φ)) :
    HasClosedGraphOn Set.univ (G.bestResponseCorrOn P) := by
  rw [hasClosedGraphOn_iff_seq]; intro φs ψs φ ψ _ _ _ _ hmem hφ hψ k n i hi lam
  have hlhs : Tendsto (fun t ↦ G.hatValue k n i.1 lam (φs t)) atTop
      (𝓝 (G.hatValue k n i.1 lam φ)) := ((hcont k n i.1 hi lam).tendsto φ).comp hφ
  rw [show (fun t ↦ G.hatValue k n i.1 lam (φs t)) = _ from funext fun t ↦ hmem t k n i hi lam]
    at hlhs
  exact tendsto_nhds_unique hlhs <| G.tendsto_stageMixedOp i
    (φs := fun t ↦ Function.update (fun l ↦ φs t l n i.1 lam) k (ψs t k n i.1 lam))
    (φ := Function.update (fun l ↦ φ l n i.1 lam) k (ψ k n i.1 lam))
    (fun t ↦ G.hatValue_mem_criterionSet k (n + 1) (φs t))
    (fun j ⟨a, hpos⟩ g ↦ ((hcont k (n + 1) j.1 (hP n i.1 a j.1 hi hpos) g).tendsto φ).comp hφ)
    (fun l a ↦ by
      by_cases hl : l = k
      · subst hl; simpa using (G.tendsto_markovMultipolicy_iff).1 hψ l n i.1 lam a
      · simpa [hl] using (G.tendsto_markovMultipolicy_iff).1 hφ l n i.1 lam a) lam

/-- Fan–Glicksberg fixed point of `bestResponseCorrOn P` via `markovToReal`. -/
theorem exists_fixedPt_bestResponseCorrOn {P : (n : ℕ) → G.S n → Prop}
    (hP : ∀ n (i : G.S n) a j, P n i → 0 < G.trans n i a j → P (n + 1) j)
    (hopt : ∀ φ k n (i : G.OutsideD n), P n i.1 → ∀ lam,
      G.optLimit k φ n i lam = G.hatValue k n i.1 lam φ)
    (hcont : ∀ k n (i : G.S n), P n i → ∀ lam, Continuous (fun φ ↦ G.hatValue k n i lam φ)) :
    ∃ φStar : G.MarkovMultipolicy, IsKakutaniFixedPtOn Set.univ (G.bestResponseCorrOn P) φStar :=
  exists_isKakutaniFixedPtOn_of_continuousOn_injOn
    ⟨fun k n i _ ↦ PMF.pure (Classical.arbitrary (G.avail n k i)), Set.mem_univ _⟩
    isCompact_univ G.continuous_markovToReal.continuousOn G.markovToReal_injective.injOn
    (by simpa [Set.image_univ] using G.convex_range_markovToReal)
    (G.hasClosedGraphOn_bestResponseCorrOn hP hcont)
    (fun φ _ ↦ G.nonempty_bestResponseCorrOn hP φ (hopt φ)) (fun _ _ ↦ Set.subset_univ _)
    (fun φ _ ↦ G.convex_image_bestResponseCorrOn P φ)

/-- **Theorem 2(b) (reachable states, under Assumption A)**: there exists $\bm{\phi}^* \in
\bm{\Pi}_m$ satisfying `(\ref{optimality2})` at every reachable state $i \in S_n \setminus D$. -/
theorem theorem2b_of_isReachableState (hA : G.AssumptionA) :
    ∃ φStar : G.MarkovMultipolicy, ∀ (k : Fin N) (n : ℕ) (i : G.OutsideD n),
      G.IsReachableState n i.1 → ∀ (lam : Fin N → ℚ),
        G.markovValue k n i.1 lam φStar = G.hatValue k n i.1 lam φStar ∧
          G.hatValue k n i.1 lam φStar = G.stageOptOp n k
            (fun j g ↦ G.hatValue k (n + 1) j.1 g φStar) i (fun l ↦ φStar l n i.1 lam) lam := by
  classical
  obtain ⟨φStar, hfix⟩ := G.exists_fixedPt_bestResponseCorrOn
    (fun _ _ a _ hi hpos ↦ G.isReachableState_of_trans_pos hi a hpos)
    (fun φ k ↦ G.optLimit_eq_hatValue_of_isReachableState hA k φ)
    (G.continuous_hatValue_of_isReachableState hA)
  refine ⟨φStar, fun k n i hreach lam ↦ ⟨?_,
    G.hatValue_bellmanOpt_of_isReachableState hA k φStar n i hreach lam⟩⟩
  let ψMod : G.MarkovPolicy k := fun m j g ↦
    if G.IsReachableState m j then φStar k m j g else G.optSelector k φStar m j g
  let φMod : G.MarkovMultipolicy := G.updateMarkovMultipolicy φStar k ψMod
  have hagree : ∀ l m (j : G.S m), G.IsReachableState m j → ∀ g,
      φMod l m j g = φStar l m j g := fun l m j hj g ↦ by
    by_cases hl : l = k; · (subst hl; simp [φMod, ψMod, hj])
    · simp [φMod, hl]
  have hbell : ∀ m (j : G.OutsideD m) g, G.optLimit k φStar m j g = G.stageMixedOp m k
      (G.optLimit k φStar (m + 1)) j (fun l ↦ φMod l m j.1 g) g := fun m j g ↦ by
    by_cases hj : G.IsReachableState m j.1
    · rw [show (fun l ↦ φMod l m j.1 g) = fun l ↦ φStar l m j.1 g from
          funext fun l ↦ hagree l m j.1 hj g,
        G.optLimit_eq_hatValue_of_isReachableState hA k φStar m j hj g,
        (by simpa [Function.update_eq_self] using hfix.mem_apply k m j hj g :
          G.hatValue k m j.1 g φStar = _)]
      exact G.stageMixedOp_congr_of_trans_pos j (fun r ⟨a, hpos⟩ q ↦
        (G.optLimit_eq_hatValue_of_isReachableState hA k φStar (m + 1) r
          (G.isReachableState_of_trans_pos hj a hpos) q).symm) _ g
    · rw [show (fun l ↦ φMod l m j.1 g) =
          fun l ↦ G.updateMarkovMultipolicy φStar k (G.optSelector k φStar) l m j.1 g from
        funext fun l ↦ by by_cases hl : l = k; · (subst hl; simp [φMod, ψMod, hj])
                          · simp [φMod, hl]]
      exact G.optLimit_eq_stageMixedOp_optSelector k φStar m j g
  rw [← G.optLimit_eq_hatValue_of_isReachableState hA k φStar n i hreach lam,
    G.eq_markovValue_of_bellman_of_isReachableState hA k φMod (G.optLimit k φStar)
      (G.optLimit_mem_criterionSet k φStar) hbell n i hreach lam,
    G.markovValue_eq_of_agree_on_reachable hA k hagree n i.1 hreach lam]

/-- **Theorem 2(b) (all states, under `AssumptionATraj`)**: there exists $\bm{\phi}^* \in
\bm{\Pi}_m$ satisfying `(\ref{optimality2})` at every $(i, \bm{\lambda}) \in
(S_n \setminus D) \times \mathbb{Q}^N$. -/
theorem theorem2b_of_assumptionATraj (hAT : G.AssumptionATraj) :
    ∃ φStar : G.MarkovMultipolicy, ∀ (k : Fin N) (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ),
      G.markovValue k n i.1 lam φStar = G.hatValue k n i.1 lam φStar ∧
        G.hatValue k n i.1 lam φStar = G.stageOptOp n k
          (fun j g ↦ G.hatValue k (n + 1) j.1 g φStar) i (fun l ↦ φStar l n i.1 lam) lam := by
  obtain ⟨φStar, hfix⟩ := G.exists_fixedPt_bestResponseCorrOn (P := fun _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ trivial) (fun φ k n i _ lam ↦ G.optLimit_eq_hatValue hAT k φ n i lam)
    (fun k n i _ lam ↦ G.continuous_hatValue hAT k n i lam)
  refine ⟨φStar, fun k n i lam ↦ ⟨(G.eq_markovValue_of_bellman hAT k φStar
    (fun m j g ↦ G.hatValue k m j.1 g φStar) (fun m ↦ G.hatValue_mem_criterionSet k m φStar)
    (fun m j g ↦ by simpa [Function.update_eq_self] using hfix.mem_apply k m j trivial g)
    n i lam).symm, G.hatValue_bellmanOpt hAT k φStar n i lam⟩⟩

/-- **Theorem 2(c) (implication)**: any Markov multipolicy satisfying `(\ref{optimality2})` on
reachable states is a Nash equilibrium in $\bm{\Pi}$. -/
theorem isNashEquilibrium_of_optimality2_of_isReachableState {φStar : G.MarkovMultipolicy}
    (hopt : ∀ (k : Fin N) (n : ℕ) (i : G.OutsideD n), G.IsReachableState n i.1 →
      ∀ (lam : Fin N → ℚ), G.markovValue k n i.1 lam φStar = G.hatValue k n i.1 lam φStar) :
    G.IsNashEquilibrium (G.markovToMultipolicy φStar) := by
  intro k i lam; by_cases hiD : i.1 ∈ G.D
  · have _ : Nonempty (G.Policy k) := ⟨G.markovToPolicy (φStar k)⟩
    rw [G.valueFun_of_mem_D k hiD lam, G.bestResponseValue_def]
    simp_rw [G.valueFun_of_mem_D k hiD lam]; exact ciSup_const.symm
  · simpa [G.markovValue_zero, hatValue_zero] using
      hopt k 0 ⟨i, hiD⟩ (G.isReachableState_zero i) lam

/-- **Theorem 2(c) (existence of a Nash equilibrium)**: under Assumption A, the nonstationary
nonzero-sum Markov game admits a Nash equilibrium in randomized Markov multipolicies. -/
theorem exists_markov_isNashEquilibrium (hA : G.AssumptionA) :
    ∃ φStar : G.MarkovMultipolicy, G.IsNashEquilibrium (G.markovToMultipolicy φStar) :=
  let ⟨φStar, hopt⟩ := G.theorem2b_of_isReachableState hA
  ⟨φStar, G.isNashEquilibrium_of_optimality2_of_isReachableState fun k n i hreach lam ↦
    (hopt k n i hreach lam).1⟩

end Theorem2

end NonstationaryMarkovGame
end Papers.arxiv_2505_10126
