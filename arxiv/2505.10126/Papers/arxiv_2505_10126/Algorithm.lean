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

public import Papers.arxiv_2505_10126.NashExistence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonstationary Nonzero-Sum Markov Games: Approximation Algorithm and $\epsilon$-Nash Equilibria

This module formalizes Section 5 of
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms: uniform hitting minorization (`AssumptionB`, `HasUniformTargetLowerBound`),
geometric truncation bounds for $u_{n,k}^m$ and $v_{n,k}^m$, $\epsilon$-Nash equilibria,
Algorithm A parameters (`algoPeriod`, `algoGridDiv`), simplex grid rounding (`IsGridPMF`,
`exists_isGridPMF_dist_lt`), stopping-rule soundness, global grid $\epsilon$-Nash existence,
analysis of the Step-I/II/$G(\epsilon)$ erratum, and finite search over closed windows.

## Source correspondence

- `\label{sec5}` (Assumption B & Lemma 2, `(\ref{E-1})`, `(\ref{E-2})`): `AssumptionB`,
  `HasUniformTargetLowerBound`, `infTargetTransProb`, `evalIter`,
  `evalIter_sub_markovValue_abs_le`, `optIter_sub_hatValue_abs_le`.
- `\label{sec5}` (Definition 3, Algorithm A & Theorem 3, `(\ref{c-1*})`,
  `(\ref{A3})`–`(\ref{A5})`): `IsEpsNashEquilibrium`, `algoPeriod`, `algoGridDiv`, `IsGridPMF`,
  `exists_isGridPMF_dist_lt`, `isEpsNashEquilibrium_of_algoStop`, `evalIter_dist_le_of_pmf_close`,
  `optIter_dist_le_of_pmf_close`, `exists_grid_algoStop_and_isEpsNashEquilibrium`,
  `stepII_gridPolicy_infinite_of_nonempty`, `exists_finite_gridSearch_on_window`.

## Formalization Notes

- **Algorithm A Step-I/II and Theorem 3 (`\label{thm3}`, `G(\epsilon)` finiteness)**: Theorem 3 in
  arXiv:2505.10126v1 asserts a finite search bound
  $G(\epsilon) := \prod_{n=0}^{T(\epsilon)} (K + 1)^{\prod_{k \in I} |A_n^k(i)|}$ for Algorithm A,
  and Step-I writes $\max_{n \le T(\epsilon)} |A_n^k|$ without indexing $i \in S_n \setminus D$:
  1. $i$ is unbound in $G(\epsilon)$, and infinite $S_n \setminus D$ requires uniform finite
     bounds $A_{\max}^k$.
  2. At fixed $(n, i, \bm{\lambda})$, $\prod_k (K + 1)^{|A_n^k(i)|} = (K + 1)^{\sum_k |A_n^k(i)|}$
     (larger than $(K + 1)^{\prod_k |A_n^k(i)|}$ for $N=2$, $|A^1|=1, |A^2|=2$), while exact
     simplex cardinality is $\prod_k \binom{K + |A_n^k(i)| - 1}{|A_n^k(i)| - 1}$.
  3. Step-II assigns $1/K$-grid distributions over all $(S_n \setminus D) \times \mathbb{Q}^N$ and
     Step-III(c) tests `(\ref{c-1*})` over all $(S_0 \setminus D) \times \mathbb{Q}^N$. Since
     $\mathbb{Q}^N$ is infinite for $N \ge 1$, the Step-II policy space is infinite
     (`stepII_gridPolicy_infinite_of_nonempty`, `stepIIWitnessGame`), refuting blind enumeration
     of size $G(\epsilon)$.
  All valid components hold cleanly: `(\ref{c-1*})` implies $\epsilon$-Nash
  (`isEpsNashEquilibrium_of_algoStop`), a global $1/K$-grid solution exists
  (`exists_grid_algoStop_and_isEpsNashEquilibrium`), and over any finite closed window $W$,
  search over `GridWindowTable W T K` succeeds (`exists_finite_gridSearch_on_window`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126
namespace NonstationaryMarkovGame

section AssumptionBSection
variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}

/-- Uniform positive lower bound $\beta > 0$ on $p_n(D \mid i, \bm{a})$ everywhere. -/
def AssumptionB (G : NonstationaryMarkovGame N State Act) (β : ℝ) : Prop :=
  0 < β ∧ ∀ (n : ℕ) (i : G.S n) (a : G.JointAction n i), β ≤ G.targetTransProb n i a

lemma assumptionB_def (G : NonstationaryMarkovGame N State Act) (β : ℝ) :
    G.AssumptionB β = (0 < β ∧
      ∀ (n : ℕ) (i : G.S n) (a : G.JointAction n i), β ≤ G.targetTransProb n i a) := by rfl

@[simp] lemma assumptionB_iff (G : NonstationaryMarkovGame N State Act) (β : ℝ) :
    G.AssumptionB β ↔ 0 < β ∧
      ∀ (n : ℕ) (i : G.S n) (a : G.JointAction n i), β ≤ G.targetTransProb n i a := Iff.rfl

lemma AssumptionB.le_one {G : NonstationaryMarkovGame N State Act} {β : ℝ}
    (hB : G.AssumptionB β) : β ≤ 1 :=
  (hB.2 0 (Classical.arbitrary _) (Classical.arbitrary _)).trans (G.targetTransProb_le_one 0 _ _)

/-- Uniform target-hitting lower bound $\beta \in (0, 1]$ on states outside $D$. -/
def HasUniformTargetLowerBound (G : NonstationaryMarkovGame N State Act) (β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧
    ∀ (n : ℕ) (i : G.OutsideD n) (a : G.JointAction n i.1), β ≤ G.targetTransProb n i.1 a

lemma hasUniformTargetLowerBound_def (G : NonstationaryMarkovGame N State Act) (β : ℝ) :
    G.HasUniformTargetLowerBound β = (0 < β ∧ β ≤ 1 ∧
      ∀ (n : ℕ) (i : G.OutsideD n) (a : G.JointAction n i.1),
        β ≤ G.targetTransProb n i.1 a) := by rfl

@[simp] lemma hasUniformTargetLowerBound_iff (G : NonstationaryMarkovGame N State Act) (β : ℝ) :
    G.HasUniformTargetLowerBound β ↔ 0 < β ∧ β ≤ 1 ∧
      ∀ (n : ℕ) (i : G.OutsideD n) (a : G.JointAction n i.1),
        β ≤ G.targetTransProb n i.1 a := Iff.rfl

lemma AssumptionB.hasUniformTargetLowerBound {G : NonstationaryMarkovGame N State Act} {β : ℝ}
    (hB : G.AssumptionB β) : G.HasUniformTargetLowerBound β :=
  ⟨hB.1, hB.le_one, fun n i a ↦ hB.2 n i.1 a⟩

theorem HasUniformTargetLowerBound.assumptionATraj [Countable State]
    {G : NonstationaryMarkovGame N State Act} {β : ℝ} (hL : G.HasUniformTargetLowerBound β) :
    G.AssumptionATraj := by
  let β' : ℝ := min β (1 / 2)
  refine G.assumptionATraj_of_sum_diverge (β := fun _ ↦ β')
    (fun _ ↦ ⟨(lt_min hL.1 (by norm_num)).le, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩)
    (fun n i hi a ↦ (min_le_left β (1 / 2)).trans (hL.2.2 n ⟨i, hi⟩ a)) fun hsum ↦ ?_
  have := tendsto_nhds_unique (tendsto_const_nhds (x := β')) hsum.tendsto_atTop_zero
  linarith [lt_min hL.1 (by norm_num : (0 : ℝ) < 1 / 2)]

theorem HasUniformTargetLowerBound.assumptionA [Countable State]
    {G : NonstationaryMarkovGame N State Act} {β : ℝ} (hL : G.HasUniformTargetLowerBound β) :
    G.AssumptionA := hL.assumptionATraj.assumptionA

theorem AssumptionB.assumptionATraj [Countable State]
    {G : NonstationaryMarkovGame N State Act} {β : ℝ} (hB : G.AssumptionB β) :
    G.AssumptionATraj := hB.hasUniformTargetLowerBound.assumptionATraj

theorem AssumptionB.assumptionA [Countable State]
    {G : NonstationaryMarkovGame N State Act} {β : ℝ} (hB : G.AssumptionB β) :
    G.AssumptionA := hB.hasUniformTargetLowerBound.assumptionA

/-- Exact infimum $\inf_{n \ge 0, i \in S_n, \bm{a} \in \bm{A}_n(i)} p_n(D \mid i, \bm{a})$. -/
noncomputable def infTargetTransProb (G : NonstationaryMarkovGame N State Act) : ℝ :=
  sInf (Set.range fun p : (n : ℕ) × (i : G.S n) × G.JointAction n i ↦
    G.targetTransProb p.1 p.2.1 p.2.2)

lemma infTargetTransProb_def (G : NonstationaryMarkovGame N State Act) :
    G.infTargetTransProb = sInf (Set.range fun p : (n : ℕ) × (i : G.S n) × G.JointAction n i ↦
      G.targetTransProb p.1 p.2.1 p.2.2) := by rfl

theorem exists_assumptionB_iff_zero_lt_infTargetTransProb
    (G : NonstationaryMarkovGame N State Act) :
    (∃ β : ℝ, G.AssumptionB β) ↔ 0 < G.infTargetTransProb := by
  let S : Set ℝ := Set.range fun p : (n : ℕ) × (i : G.S n) × G.JointAction n i ↦
    G.targetTransProb p.1 p.2.1 p.2.2
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨p, rfl⟩; exact G.targetTransProb_nonneg _ _ _⟩
  have hS_ne : S.Nonempty := ⟨_, ⟨⟨0, Classical.arbitrary _, Classical.arbitrary _⟩, rfl⟩⟩
  refine ⟨fun ⟨β, hpos, hbd⟩ ↦ ?_, fun hinf ↦ ⟨G.infTargetTransProb, hinf, fun n i a ↦ ?_⟩⟩
  · exact lt_of_lt_of_le hpos (infTargetTransProb_def G ▸ le_csInf hS_ne fun _ ⟨p, hp⟩ ↦
      hp ▸ hbd p.1 p.2.1 p.2.2)
  · exact infTargetTransProb_def G ▸ csInf_le hS_bdd ⟨⟨n, i, a⟩, rfl⟩

end AssumptionBSection

section Lemma2Section
variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- Finite-horizon policy evaluation sequence $u_{n,k}^m(i, \bm{\lambda}, \bm{\phi})$. -/
noncomputable def evalIter (k : Fin N) (φ : G.MarkovMultipolicy) :
    (m : ℕ) → (n : ℕ) → G.OutsideD n → (Fin N → ℚ) → ℝ
  | 0, _, _, lam => if lam k ≤ 0 then 1 else 0
  | m + 1, n, i, lam =>
      G.stageMixedOp n k (evalIter k φ m (n + 1)) i (fun l ↦ φ l n i.1 lam) lam

@[simp] lemma evalIter_zero (k : Fin N) (φ : G.MarkovMultipolicy) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.evalIter k φ 0 n i lam = if lam k ≤ 0 then 1 else 0 := by rfl

@[simp] lemma evalIter_succ (k : Fin N) (φ : G.MarkovMultipolicy) (m n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) : G.evalIter k φ (m + 1) n i lam =
      G.stageMixedOp n k (G.evalIter k φ m (n + 1)) i (fun l ↦ φ l n i.1 lam) lam := by rfl

lemma evalIter_mem_criterionSet (k : Fin N) (φ : G.MarkovMultipolicy) (m : ℕ) :
    ∀ n : ℕ, G.evalIter k φ m n ∈ G.criterionSet k n := by
  induction m with
  | zero => exact fun _ ↦ ⟨fun _ lam ↦ by rw [evalIter_zero]; split_ifs <;> norm_num,
      fun _ lam hlam ↦ by simp [evalIter_zero, hlam.le]⟩
  | succ m ih => exact fun n ↦ G.stageMixedOp_mem_criterionSet n k (ih (n + 1)) _

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {x y : ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ r ∈ s, 0 ≤ x r ∧ x r ≤ 1) (hy : ∀ r ∈ s, 0 ≤ y r ∧ y r ≤ 1)
    (hxy : ∀ r ∈ s, |x r - y r| ≤ δ) : |∏ r ∈ s, x r - ∏ r ∈ s, y r| ≤ (s.card : ℝ) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s' hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.card_insert_of_notMem hr]
      have hx' := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
      have hpx0 : 0 ≤ ∏ j ∈ s', x j := Finset.prod_nonneg fun j hj ↦ (hx' j hj).1
      have hpx1 := Finset.prod_le_one₀ (fun j hj ↦ (hx' j hj).1) (fun j hj ↦ (hx' j hj).2)
      have htri : |x r * ∏ j ∈ s', x j - y r * ∏ j ∈ s', y j| ≤
          |(x r - y r) * ∏ j ∈ s', x j| + |y r * (∏ j ∈ s', x j - ∏ j ∈ s', y j)| := by
        simpa [sub_mul, mul_sub, add_sub_cancel] using
          abs_add_le ((x r - y r) * ∏ j ∈ s', x j) (y r * (∏ j ∈ s', x j - ∏ j ∈ s', y j))
      refine htri.trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hpx0,
        abs_of_nonneg (hy r (Finset.mem_insert_self r s')).1]
      refine (add_le_add (mul_le_mul (hxy r (Finset.mem_insert_self r s')) hpx1 hpx0 hδ)
        (mul_le_mul (hy r (Finset.mem_insert_self r s')).2 (ih hx' (fun j hj ↦
          hy j (Finset.mem_insert_of_mem hj)) fun j hj ↦ hxy j (Finset.mem_insert_of_mem hj))
          (abs_nonneg _) zero_le_one)).trans_eq (by push_cast; ring)

private lemma stageMixedOp_abs_sub_le_gen {n : ℕ} {k : Fin N}
    {u₁ u₂ : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
    (hu₁ : u₁ ∈ G.criterionSet k (n + 1)) (hu₂ : u₂ ∈ G.criterionSet k (n + 1))
    {C B δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (huv : ∀ j g, |u₁ j g - u₂ j g| ≤ C)
    (i : G.OutsideD n) (hB : ∀ a : G.JointAction n i.1, G.complTransProb n i.1 a ≤ B)
    (Amax : Fin N → ℕ) (hAmax : ∀ r, (G.avail n r i.1).card ≤ Amax r)
    {ψ₁ ψ₂ : (r : Fin N) → PMF (G.avail n r i.1)}
    (hψ : ∀ r a, |(ψ₁ r a).toReal - (ψ₂ r a).toReal| ≤ δ) (lam : Fin N → ℚ) :
    |G.stageMixedOp n k u₁ i ψ₁ lam - G.stageMixedOp n k u₂ i ψ₂ lam| ≤
      B * C + (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := by
  have h1 : |G.stageMixedOp n k u₁ i ψ₁ lam - G.stageMixedOp n k u₂ i ψ₁ lam| ≤ B * C := by
    rw [G.stageMixedOp_eq_sum_prodPMF, G.stageMixedOp_eq_sum_prodPMF, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : G.JointAction n i.1,
            |G.stageActionOp n k u₁ i a lam * (ProbabilityTheory.prodPMF ψ₁ a).toReal -
              G.stageActionOp n k u₂ i a lam * (ProbabilityTheory.prodPMF ψ₁ a).toReal|
        ≤ ∑ a : G.JointAction n i.1, (B * C) * (ProbabilityTheory.prodPMF ψ₁ a).toReal :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            have hsp := (G.summable_toReal_trans n i.1 a).subtype (fun j ↦ j.1 ∉ G.D)
            have hpt : ∀ j : G.OutsideD (n + 1), |(u₁ j (lam - G.rewardVec n i.1 a) -
                u₂ j (lam - G.rewardVec n i.1 a)) * (G.trans n i.1 a j.1).toReal| ≤
                C * (G.trans n i.1 a j.1).toReal := fun j ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_right (huv j _) ENNReal.toReal_nonneg
            have hsabs := (hsp.mul_left C).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
            refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            rw [G.stageActionOp_def, G.stageActionOp_def, add_sub_add_left_eq_sub,
              ← (G.stageActionOp_summable n k hu₁ i a lam).tsum_sub
                (G.stageActionOp_summable n k hu₂ i a lam)]
            simp_rw [← sub_mul]
            refine (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsabs :
              Summable fun j ↦ ‖(u₁ j (lam - G.rewardVec n i.1 a) - u₂ j
                (lam - G.rewardVec n i.1 a)) * (G.trans n i.1 a j.1).toReal‖)).trans ?_
            simpa only [Real.norm_eq_abs] using (hsabs.tsum_le_tsum hpt (hsp.mul_left C)).trans
              (by rw [tsum_mul_left, ← G.complTransProb_eq_tsum_outsideD n i.1 a, mul_comm B C]
                  exact mul_le_mul_of_nonneg_left (hB a) hC)
      _ = B * C := by rw [← Finset.mul_sum, G.sum_prodPMF_toReal_eq_one ψ₁, mul_one]
  have h2 : |G.stageMixedOp n k u₂ i ψ₁ lam - G.stageMixedOp n k u₂ i ψ₂ lam| ≤
      (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := by
    rw [G.stageMixedOp_def, G.stageMixedOp_def, ← Finset.sum_sub_distrib]
    have hcard : (Fintype.card (G.JointAction n i.1) : ℝ) ≤ ∏ r : Fin N, (Amax r : ℝ) := by
      have hnat : Fintype.card (G.JointAction n i.1) ≤ ∏ r : Fin N, Amax r := by
        rw [Fintype.card_pi]
        exact Finset.prod_le_prod fun r _ ↦ by rw [Fintype.card_coe]; exact hAmax r
      exact_mod_cast hnat
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : G.JointAction n i.1,
            |G.stageActionOp n k u₂ i a lam * ∏ r : Fin N, (ψ₁ r (a r)).toReal -
              G.stageActionOp n k u₂ i a lam * ∏ r : Fin N, (ψ₂ r (a r)).toReal|
        ≤ ∑ _a : G.JointAction n i.1, (N : ℝ) * δ := Finset.sum_le_sum fun a _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (G.stageActionOp_nonneg n k hu₂ i a lam)]
          have hprod := abs_prod_sub_prod_le Finset.univ hδ
            (fun r _ ↦ (ψ₁ r).isProbDist_toProbDist.mem_Icc (a r))
            (fun r _ ↦ (ψ₂ r).isProbDist_toProbDist.mem_Icc (a r)) (fun r _ ↦ hψ r (a r))
          rw [Finset.card_univ, Fintype.card_fin] at hprod
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (G.stageActionOp_le_one n k hu₂ i a lam)).trans hprod
      _ = (Fintype.card (G.JointAction n i.1) : ℝ) * ((N : ℝ) * δ) := by simp
      _ ≤ (∏ r : Fin N, (Amax r : ℝ)) * ((N : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg N) hδ)
      _ = (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := mul_comm _ _
  exact (abs_sub_le _ (G.stageMixedOp n k u₂ i ψ₁ lam) _).trans (add_le_add h1 h2)

private lemma stageOptOp_abs_sub_le_gen {n : ℕ} {k : Fin N}
    {u₁ u₂ : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
    (hu₁ : u₁ ∈ G.criterionSet k (n + 1)) (hu₂ : u₂ ∈ G.criterionSet k (n + 1))
    {C B δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (huv : ∀ j g, |u₁ j g - u₂ j g| ≤ C)
    (i : G.OutsideD n) (hB : ∀ a : G.JointAction n i.1, G.complTransProb n i.1 a ≤ B)
    (Amax : Fin N → ℕ) (hAmax : ∀ r, (G.avail n r i.1).card ≤ Amax r)
    {ψ₁ ψ₂ : (r : Fin N) → PMF (G.avail n r i.1)}
    (hψ : ∀ r a, |(ψ₁ r a).toReal - (ψ₂ r a).toReal| ≤ δ) (lam : Fin N → ℚ) :
    |G.stageOptOp n k u₁ i ψ₁ lam - G.stageOptOp n k u₂ i ψ₂ lam| ≤
      B * C + (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := by
  have hdir : ∀ {w₁ w₂ : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
      {φ₁ φ₂ : (r : Fin N) → PMF (G.avail n r i.1)},
      w₁ ∈ G.criterionSet k (n + 1) → w₂ ∈ G.criterionSet k (n + 1) →
      (∀ j g, |w₁ j g - w₂ j g| ≤ C) → (∀ r a, |(φ₁ r a).toReal - (φ₂ r a).toReal| ≤ δ) →
      G.stageOptOp n k w₁ i φ₁ lam - G.stageOptOp n k w₂ i φ₂ lam ≤
        B * C + (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := by
    intro w₁ w₂ φ₁ φ₂ hw₁ hw₂ hw hφ
    obtain ⟨χ, hχ⟩ := G.stageOptOp_attained n k w₁ i φ₁ lam
    have hle := G.stageMixedOp_update_le_stageOptOp n k w₂ i φ₂ χ lam
    have hupd : ∀ r a, |(Function.update φ₁ k χ r a).toReal -
        (Function.update φ₂ k χ r a).toReal| ≤ δ := fun r a ↦ by
      by_cases hr : r = k
      · subst hr; simp [hδ]
      · simp [Function.update_of_ne hr, hφ r a]
    linarith [hχ, hle, (abs_le.1 (G.stageMixedOp_abs_sub_le_gen hw₁ hw₂ hC hδ hw i hB Amax
      hAmax hupd lam)).2]
  exact abs_sub_le_iff.2 ⟨hdir hu₁ hu₂ huv hψ, hdir hu₂ hu₁
    (fun j g ↦ by rw [abs_sub_comm]; exact huv j g)
    (fun r a ↦ by rw [abs_sub_comm]; exact hψ r a)⟩

lemma tsum_geom_pow_add {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (m : ℕ) :
    (∑' t : ℕ, (1 - β) ^ (m + t)) = (1 - β) ^ m / β := by
  simp_rw [pow_add, tsum_mul_left]
  rcases eq_or_lt_of_le hβ1 with rfl | hlt
  · simp [tsum_eq_single 0]
  · have hg := tsum_geometric_of_lt_one (sub_nonneg.2 hβ1) (sub_lt_self 1 hβ0)
    rw [show 1 - (1 - β) = β by ring] at hg; rw [hg, div_eq_mul_inv]

lemma pow_le_tsum_geom {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (m : ℕ) :
    (1 - β) ^ m ≤ ∑' t : ℕ, (1 - β) ^ (m + t) := by
  rw [tsum_geom_pow_add hβ0 hβ1 m, le_div_iff₀ hβ0]
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hβ1) m) hβ1

private lemma contraction_iter_abs_le_pow {β : ℝ} (hβ1 : β ≤ 1)
    (u : (m n : ℕ) → G.OutsideD n → (Fin N → ℚ) → ℝ)
    (f : (n : ℕ) → G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu0 : ∀ n i lam, |u 0 n i lam - f n i lam| ≤ 1)
    (hstep : ∀ m n i lam C, 0 ≤ C →
      (∀ j g, |u m (n + 1) j g - f (n + 1) j g| ≤ C) →
      |u (m + 1) n i lam - f n i lam| ≤ (1 - β) * C)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |u m n i lam - f n i lam| ≤ (1 - β) ^ m := by
  induction m generalizing n i lam with
  | zero => simpa using hu0 n i lam
  | succ m ih =>
      rw [pow_succ']; exact hstep m n i lam ((1 - β) ^ m)
        (pow_nonneg (sub_nonneg.2 hβ1) m) fun j g ↦ ih (n + 1) j g

theorem evalIter_sub_markovValue_abs_le_pow [Countable State] {β : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (k : Fin N) (φ : G.MarkovMultipolicy)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.evalIter k φ m n i lam - G.markovValue k n i.1 lam φ| ≤ (1 - β) ^ m := by
  refine G.contraction_iter_abs_le_pow hL.2.1 (G.evalIter k φ)
    (fun n i lam ↦ G.markovValue k n i.1 lam φ) (fun n i lam ↦ ?_)
    (fun m n i lam C hC hih ↦ ?_) m n i lam
  · have : 0 ≤ (if lam k ≤ 0 then (1 : ℝ) else 0) ∧
        (if lam k ≤ 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have := G.markovValue_nonneg k n i.1 lam φ; have := G.markovValue_le_one k n i.1 lam φ
    rw [evalIter_zero]; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · rw [evalIter_succ, G.markovValue_bellman_eq]
    simpa using G.stageMixedOp_abs_sub_le_gen (G.evalIter_mem_criterionSet k φ m (n + 1))
      (G.markovValue_mem_criterionSet k (n + 1) φ) hC le_rfl hih i
      (fun a ↦ by rw [G.complTransProb_eq_one_sub]; exact sub_le_sub_left (hL.2.2 n i a) 1)
      (fun r ↦ (G.avail n r i.1).card) (fun _ ↦ le_rfl)
      (ψ₁ := fun l ↦ φ l n i.1 lam) (ψ₂ := fun l ↦ φ l n i.1 lam) (fun _ _ ↦ by simp) lam

/-- Geometric tail truncation bound $|u_{n,k}^m - F_n^k| \le \sum_{t=m}^\infty (1 - \beta)^t$. -/
theorem evalIter_sub_markovValue_abs_le [Countable State] {β : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (k : Fin N) (φ : G.MarkovMultipolicy)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.evalIter k φ m n i lam - G.markovValue k n i.1 lam φ| ≤ ∑' t : ℕ, (1 - β) ^ (m + t) :=
  (G.evalIter_sub_markovValue_abs_le_pow hL k φ m n i lam).trans (pow_le_tsum_geom hL.1 hL.2.1 m)

/-- Closed-form ratio bound $|u_{n,k}^m - F_n^k| \le (1 - \beta)^m / \beta$. -/
theorem evalIter_sub_markovValue_abs_le_div [Countable State] {β : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (k : Fin N) (φ : G.MarkovMultipolicy)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.evalIter k φ m n i lam - G.markovValue k n i.1 lam φ| ≤ (1 - β) ^ m / β :=
  tsum_geom_pow_add hL.1 hL.2.1 m ▸ G.evalIter_sub_markovValue_abs_le hL k φ m n i lam

/-- Sharp contraction bound $|v_{n,k}^m - \hat{F}_n^k| \le (1 - \beta)^m$. -/
theorem optIter_sub_hatValue_abs_le_pow [Countable State] {β : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (k : Fin N) (φ : G.MarkovMultipolicy)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.optIter k φ m n i lam - G.hatValue k n i.1 lam φ| ≤ (1 - β) ^ m := by
  refine G.contraction_iter_abs_le_pow hL.2.1 (G.optIter k φ)
    (fun n i lam ↦ G.hatValue k n i.1 lam φ) (fun n i lam ↦ ?_)
    (fun m n i lam C hC hih ↦ ?_) m n i lam
  · have : 0 ≤ (if lam k ≤ 0 then (1 : ℝ) else 0) ∧
        (if lam k ≤ 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have := (G.hatValue_mem_criterionSet k n φ).1 i lam
    rw [optIter_zero]; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · rw [optIter_succ, G.hatValue_bellmanOpt hL.assumptionATraj]
    simpa using G.stageOptOp_abs_sub_le_gen (G.optIter_mem_criterionSet k φ m (n + 1))
      (G.hatValue_mem_criterionSet k (n + 1) φ) hC le_rfl hih i
      (fun a ↦ by rw [G.complTransProb_eq_one_sub]; exact sub_le_sub_left (hL.2.2 n i a) 1)
      (fun r ↦ (G.avail n r i.1).card) (fun _ ↦ le_rfl)
      (ψ₁ := fun l ↦ φ l n i.1 lam) (ψ₂ := fun l ↦ φ l n i.1 lam) (fun _ _ ↦ by simp) lam

/-- Geometric tail bound $|v_{n,k}^m - \hat{F}_n^k| \le \sum_{t=m}^\infty (1 - \beta)^t$. -/
theorem optIter_sub_hatValue_abs_le [Countable State] {β : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (k : Fin N) (φ : G.MarkovMultipolicy)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.optIter k φ m n i lam - G.hatValue k n i.1 lam φ| ≤ ∑' t : ℕ, (1 - β) ^ (m + t) :=
  (G.optIter_sub_hatValue_abs_le_pow hL k φ m n i lam).trans (pow_le_tsum_geom hL.1 hL.2.1 m)

/-- Closed-form ratio bound $|v_{n,k}^m - \hat{F}_n^k| \le (1 - \beta)^m / \beta$. -/
theorem optIter_sub_hatValue_abs_le_div [Countable State] {β : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (k : Fin N) (φ : G.MarkovMultipolicy)
    (m n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.optIter k φ m n i lam - G.hatValue k n i.1 lam φ| ≤ (1 - β) ^ m / β :=
  tsum_geom_pow_add hL.1 hL.2.1 m ▸ G.optIter_sub_hatValue_abs_le hL k φ m n i lam

end Lemma2Section

section Definition3Section
variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}

/-- $\bm{\pi}$ is an $\epsilon$-Nash equilibrium if
$F^k(i, \bm{\lambda}, \bm{\pi}) \ge \sup_{\pi^k \in \Pi^k}
F^k(i, \bm{\lambda}, [\bm{\pi}^{-k}, \pi^k]) - \epsilon$ everywhere. -/
def IsEpsNashEquilibrium [Countable State] (G : NonstationaryMarkovGame N State Act)
    (ε : ℝ) (π : G.Multipolicy) : Prop :=
  ∀ (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ),
    G.bestResponseValue k i lam π - ε ≤ G.valueFun k i lam π

lemma isEpsNashEquilibrium_def [Countable State] (G : NonstationaryMarkovGame N State Act)
    (ε : ℝ) (π : G.Multipolicy) :
    G.IsEpsNashEquilibrium ε π = ∀ (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ),
      G.bestResponseValue k i lam π - ε ≤ G.valueFun k i lam π := by rfl

@[simp] lemma isEpsNashEquilibrium_iff [Countable State] (G : NonstationaryMarkovGame N State Act)
    (ε : ℝ) (π : G.Multipolicy) :
    G.IsEpsNashEquilibrium ε π ↔ ∀ (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ),
      G.bestResponseValue k i lam π - ε ≤ G.valueFun k i lam π := Iff.rfl

lemma isEpsNashEquilibrium_iff_forall_le [Countable State]
    (G : NonstationaryMarkovGame N State Act) (ε : ℝ) (π : G.Multipolicy) :
    G.IsEpsNashEquilibrium ε π ↔
      ∀ (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ) (π' : G.Policy k),
        G.valueFun k i lam (G.updateMultipolicy π k π') - ε ≤ G.valueFun k i lam π := by
  rw [isEpsNashEquilibrium_def]; refine ⟨fun h k i lam π' ↦ ?_, fun h k i lam ↦ ?_⟩
  · have hsup := G.bestResponseValue_def k i lam π ▸ le_ciSup
      (f := fun π'' ↦ G.valueFun k i lam (G.updateMultipolicy π k π''))
      ⟨1, by rintro _ ⟨_, rfl⟩; exact G.valueFun_le_one _ _ _ _⟩ π'
    linarith [h k i lam]
  · rw [sub_le_iff_le_add, G.bestResponseValue_def]
    exact ciSup_le fun π' ↦ sub_le_iff_le_add.1 (h k i lam π')

lemma IsNashEquilibrium.isEpsNashEquilibrium [Countable State]
    {G : NonstationaryMarkovGame N State Act} {π : G.Multipolicy}
    (h : G.IsNashEquilibrium π) {ε : ℝ} (hε : 0 ≤ ε) : G.IsEpsNashEquilibrium ε π := by
  rw [isEpsNashEquilibrium_def]; intro k i lam; rw [h k i lam]; linarith

lemma isEpsNashEquilibrium_zero_iff [Countable State]
    (G : NonstationaryMarkovGame N State Act) (π : G.Multipolicy) :
    G.IsEpsNashEquilibrium 0 π ↔ G.IsNashEquilibrium π := by
  refine ⟨fun h k i lam ↦ le_antisymm (G.valueFun_le_bestResponseValue k i lam π) ?_,
    fun h ↦ h.isEpsNashEquilibrium le_rfl⟩
  rw [isEpsNashEquilibrium_def] at h; simpa using h k i lam

end Definition3Section

section AlgorithmParamsSection

/-- Truncation horizon $T(\epsilon) := [\log_{1 - \beta}(\frac{\epsilon}{5}\beta)]^+ + 1$. -/
noncomputable def algoPeriod (β ε : ℝ) : ℕ :=
  Int.toNat ⌊Real.log (ε / 5 * β) / Real.log (1 - β)⌋ + 1

lemma algoPeriod_def (β ε : ℝ) :
    algoPeriod β ε = Int.toNat ⌊Real.log (ε / 5 * β) / Real.log (1 - β)⌋ + 1 := by rfl

lemma algoPeriod_pos (β ε : ℝ) : 0 < algoPeriod β ε := Nat.succ_pos _

private lemma lt_toNat_floor_add_one (x : ℝ) : x < ((Int.toNat ⌊x⌋ + 1 : ℕ) : ℝ) := by
  have := Int.lt_floor_add_one x
  have : (⌊x⌋ : ℝ) ≤ ((Int.toNat ⌊x⌋ : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat _
  push_cast; linarith

lemma pow_algoPeriod_lt {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε) :
    (1 - β) ^ algoPeriod β ε < ε / 5 * β := by
  rcases eq_or_lt_of_le hβ1 with rfl | hlt
  · rw [sub_self, zero_pow (algoPeriod_pos 1 ε).ne']; positivity
  · have h1β := sub_pos.2 hlt; have hlog_neg := Real.log_neg h1β (sub_lt_self 1 hβ0)
    have hlog_lt := ((mul_lt_mul_of_neg_right (algoPeriod_def β ε ▸ lt_toNat_floor_add_one _)
      hlog_neg).trans_eq (div_mul_cancel₀ _ hlog_neg.ne))
    rw [← Real.log_pow] at hlog_lt
    exact (Real.log_lt_log_iff (pow_pos h1β _) (by positivity)).1 hlog_lt

/-- Tail geometric bound $\sum_{t = T(\epsilon)}^\infty (1 - \beta)^t < \epsilon / 5$. -/
theorem tsum_geom_algoPeriod_lt {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε) :
    (∑' t : ℕ, (1 - β) ^ (algoPeriod β ε + t)) < ε / 5 :=
  (tsum_geom_pow_add hβ0 hβ1 (algoPeriod β ε) ▸ div_lt_iff₀ hβ0).2
    (pow_algoPeriod_lt hβ0 hβ1 hε)

/-- Grid subdivision parameter $K := [\frac{10 T N \prod_k A_{\max}^k}{\epsilon}]^+ + 1$. -/
noncomputable def algoGridDiv (N T : ℕ) (Amax : Fin N → ℕ) (ε : ℝ) : ℕ :=
  Int.toNat ⌊(10 * (T : ℝ) * (N : ℝ) * ∏ k : Fin N, (Amax k : ℝ)) / ε⌋ + 1

lemma algoGridDiv_def (N T : ℕ) (Amax : Fin N → ℕ) (ε : ℝ) :
    algoGridDiv N T Amax ε =
      Int.toNat ⌊(10 * (T : ℝ) * (N : ℝ) * ∏ k : Fin N, (Amax k : ℝ)) / ε⌋ + 1 := by rfl

lemma algoGridDiv_pos (N T : ℕ) (Amax : Fin N → ℕ) (ε : ℝ) : 0 < algoGridDiv N T Amax ε :=
  Nat.succ_pos _

lemma algoGridDiv_bound (N T : ℕ) (Amax : Fin N → ℕ) {ε : ℝ} (hε : 0 < ε) :
    (T : ℝ) * (N : ℝ) * (∏ k : Fin N, (Amax k : ℝ)) *
      (1 / (algoGridDiv N T Amax ε : ℝ)) < ε / 10 := by
  have hKpos : (0 : ℝ) < algoGridDiv N T Amax ε := by exact_mod_cast algoGridDiv_pos N T Amax ε
  have hmul := mul_lt_mul_of_pos_right (algoGridDiv_def N T Amax ε ▸ lt_toNat_floor_add_one
    ((10 * (T : ℝ) * (N : ℝ) * ∏ k : Fin N, (Amax k : ℝ)) / ε)) hε
  rw [div_mul_cancel₀ _ hε.ne'] at hmul
  rw [mul_one_div, div_lt_div_iff₀ hKpos (by norm_num)]; linarith

/-- Predicate asserting that a `PMF` takes values on $L = \{0, 1/K, \dots, K/K\}$. -/
def IsGridPMF {α : Type*} (K : ℕ) (P : PMF α) : Prop :=
  ∀ a : α, ∃ j : Fin (K + 1), (P a).toReal = (j : ℝ) / (K : ℝ)

lemma isGridPMF_def {α : Type*} (K : ℕ) (P : PMF α) :
    IsGridPMF K P = ∀ a : α, ∃ j : Fin (K + 1), (P a).toReal = (j : ℝ) / (K : ℝ) := by rfl

@[simp] lemma isGridPMF_iff {α : Type*} (K : ℕ) (P : PMF α) :
    IsGridPMF K P ↔ ∀ a : α, ∃ j : Fin (K + 1), (P a).toReal = (j : ℝ) / (K : ℝ) := Iff.rfl

lemma isGridPMF_pure {α : Type*} {K : ℕ} (hK : 0 < K) (a₀ : α) : IsGridPMF K (PMF.pure a₀) := by
  classical
  rw [isGridPMF_def]; intro a; by_cases ha : a = a₀
  · exact ⟨⟨K, Nat.lt_succ_self K⟩, by simp [ha, Nat.cast_ne_zero.2 hK.ne']⟩
  · exact ⟨0, by simp [ha]⟩

lemma isGridPMF_choose_injective {α : Type*} (K : ℕ) :
    Function.Injective (fun P : {P : PMF α // IsGridPMF K P} ↦
      fun a ↦ ((isGridPMF_iff K P.1).1 P.2 a).choose) := by
  intro P₁ P₂ h; refine Subtype.ext <| PMF.ext fun a ↦
    (ENNReal.toReal_eq_toReal_iff' (P₁.1.apply_ne_top a) (P₂.1.apply_ne_top a)).1 ?_
  rw [((isGridPMF_iff K P₁.1).1 P₁.2 a).choose_spec,
    ((isGridPMF_iff K P₂.1).1 P₂.2 a).choose_spec,
    show ((isGridPMF_iff K P₁.1).1 P₁.2 a).choose =
      ((isGridPMF_iff K P₂.1).1 P₂.2 a).choose from congrFun h a]

noncomputable instance instFintypeSubtypeIsGridPMF {α : Type*} [Fintype α] (K : ℕ) :
    Fintype {P : PMF α // IsGridPMF K P} := by
  classical
  exact @Fintype.ofFinite _ (Finite.of_injective _ (isGridPMF_choose_injective K))

/-- Upper bound $(K + 1)^{|\alpha|}$ on the number of $1/K$-grid `PMF`s over a finite type. -/
lemma card_subtype_isGridPMF_le {α : Type*} [Fintype α] (K : ℕ) :
    Fintype.card {P : PMF α // IsGridPMF K P} ≤ (K + 1) ^ Fintype.card α := by
  classical
  simpa using Fintype.card_le_of_injective _ (isGridPMF_choose_injective (α := α) K)

/-- Simplex grid-rounding: every $P \in \mathscr{P}(\alpha)$ on finite $\alpha$ has a $1/K$-grid
`PMF` $Q$ with $|P(a) - Q(a)| < 1 / K$ for all $a \in \alpha$. -/
theorem exists_isGridPMF_dist_lt {α : Type*} [Finite α] {K : ℕ} (hK : 0 < K) (P : PMF α) :
    ∃ Q : PMF α, IsGridPMF K Q ∧ ∀ a : α, |(P a).toReal - (Q a).toReal| < 1 / (K : ℝ) := by
  classical
  let _ := Fintype.ofFinite α; have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let p : α → ℝ := fun a ↦ (P a).toReal; let q0 : α → ℕ := fun a ↦ ⌊(K : ℝ) * p a⌋₊
  have hp_sum : ∑ a : α, p a = 1 := P.isProbDist_toProbDist.sum_eq_one
  have hq0_le : ∀ a, (q0 a : ℝ) ≤ (K : ℝ) * p a :=
    fun a ↦ Nat.floor_le (mul_nonneg hKpos.le ENNReal.toReal_nonneg)
  have hlt_q0 : ∀ a, (K : ℝ) * p a < (q0 a : ℝ) + 1 := fun a ↦ Nat.lt_floor_add_one _
  have hq0_sum_le : ∑ a : α, q0 a ≤ K := Nat.cast_le (α := ℝ).1 <| by
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum fun a _ ↦ hq0_le a).trans_eq (by rw [← Finset.mul_sum, hp_sum]; simp)
  let S : Finset α := Finset.univ.filter fun a ↦ (q0 a : ℝ) < (K : ℝ) * p a
  have hr_le : K - ∑ a : α, q0 a ≤ S.card := by
    by_cases hSne : S.Nonempty
    · refine (Nat.cast_lt (α := ℝ).1 ?_).le
      rw [Nat.cast_sub hq0_sum_le, Nat.cast_sum,
        show (K : ℝ) - ∑ a : α, (q0 a : ℝ) = ∑ a : α, ((K : ℝ) * p a - (q0 a : ℝ)) by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one],
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ (q0 a : ℝ) < (K : ℝ) * p a)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ (q0 a : ℝ) < (K : ℝ) * p a),
          ((K : ℝ) * p a - (q0 a : ℝ)) = 0 := Finset.sum_eq_zero fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        linarith [hq0_le a]
      rw [hz, add_zero]
      have hlt_sum : ∑ a ∈ S, ((K : ℝ) * p a - (q0 a : ℝ)) < ∑ _a ∈ S, (1 : ℝ) :=
        Finset.sum_lt_sum (fun a _ ↦ by linarith [hlt_q0 a])
          (let ⟨a, ha⟩ := hSne; ⟨a, ha, by linarith [hlt_q0 a]⟩)
      simpa [S] using hlt_sum
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hK_eq : ∑ a : α, q0 a = K := Nat.cast_injective (R := ℝ) <| by
        rw [Nat.cast_sum]
        simp_rw [show ∀ a : α, (q0 a : ℝ) = (K : ℝ) * p a from fun a ↦ by
          have hnot : ¬ (q0 a : ℝ) < (K : ℝ) * p a := fun hlt ↦
            absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, hlt⟩) (hSne ▸ Finset.notMem_empty a)
          linarith [hq0_le a], ← Finset.mul_sum, hp_sum, mul_one]
      simp [hK_eq]
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr_le
  let q : α → ℕ := fun a ↦ if a ∈ T then q0 a + 1 else q0 a
  have hq_sum : ∑ a : α, q a = K := by
    simp_rw [show ∀ a, q a = q0 a + if a ∈ T then 1 else 0 from
      fun a ↦ by dsimp [q]; split_ifs <;> omega, Finset.sum_add_distrib]
    rw [show (∑ a : α, if a ∈ T then (1 : ℕ) else 0) = T.card by simp, hTcard]
    exact Nat.add_sub_of_le hq0_sum_le
  let qReal : α → ℝ := fun a ↦ (q a : ℝ) / (K : ℝ)
  have hprob : IsProbDist qReal := ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hKpos.le, by
    simp_rw [qReal, ← Finset.sum_div]
    rw [show (∑ a : α, (q a : ℝ)) = (K : ℝ) by exact_mod_cast hq_sum, div_self hKpos.ne']⟩
  refine ⟨hprob.toPMF, fun a ↦ ⟨⟨q a, Nat.lt_succ_of_le ?_⟩, hprob.toReal_toPMF_apply a⟩, ?_⟩
  · rw [← hq_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  · intro a; rw [hprob.toReal_toPMF_apply]
    have hnum : |(K : ℝ) * p a - (q a : ℝ)| < 1 := by
      dsimp only [q]; split_ifs with haT
      · have haS := (Finset.mem_filter.1 (hTS haT)).2; push_cast
        rw [abs_lt]; constructor <;> linarith [hlt_q0 a]
      · rw [abs_lt]; constructor <;> linarith [hq0_le a, hlt_q0 a]
    rw [show |p a - qReal a| = |(K : ℝ) * p a - (q a : ℝ)| / (K : ℝ) by
      rw [← abs_of_pos hKpos, ← abs_div, abs_of_pos hKpos,
        show ((K : ℝ) * p a - (q a : ℝ)) / (K : ℝ) = p a - qReal a by
          simp only [qReal]; field_simp [hKpos.ne']]]
    exact div_lt_div_of_pos_right hnum hKpos

end AlgorithmParamsSection

section Theorem3Section
variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}

private lemma algoStop_pointwise [Countable State] (G : NonstationaryMarkovGame N State Act)
    {β ε : ℝ} (hL : G.HasUniformTargetLowerBound β) (hε : 0 < ε) (φ : G.MarkovMultipolicy)
    (i : G.OutsideD 0) (lam : Fin N → ℚ) (k : Fin N)
    (hstop : |G.evalIter k φ (algoPeriod β ε) 0 i lam -
      G.optIter k φ (algoPeriod β ε) 0 i lam| < 3 * ε / 5) :
    G.bestResponseValue k i.1 lam (G.markovToMultipolicy φ) - ε <
      G.valueFun k i.1 lam (G.markovToMultipolicy φ) := by
  let T := algoPeriod β ε
  have hC1 := abs_sub_comm (G.evalIter k φ T 0 i lam) (G.markovValue k 0 i.1 lam φ) ▸
    (G.evalIter_sub_markovValue_abs_le hL k φ T 0 i lam).trans_lt
      (tsum_geom_algoPeriod_lt hL.1 hL.2.1 hε)
  have hC2 := abs_sub_comm (G.optIter k φ T 0 i lam) (G.hatValue k 0 i.1 lam φ) ▸
    (G.optIter_sub_hatValue_abs_le hL k φ T 0 i lam).trans_lt
      (tsum_geom_algoPeriod_lt hL.1 hL.2.1 hε)
  rw [← G.markovValue_zero k i.1 lam φ, ← hatValue_zero]; rw [abs_lt] at hC1 hC2 hstop; linarith

/-- Soundness of stopping rule `(c-1*)` on $(S_0 \setminus D) \times \mathbb{Q}^N$. -/
theorem isEpsNashEquilibrium_of_algoStop [Countable State]
    (G : NonstationaryMarkovGame N State Act) {β ε : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (hε : 0 < ε) (φ : G.MarkovMultipolicy)
    (hstop : ∀ (k : Fin N) (i : G.OutsideD 0) (lam : Fin N → ℚ),
      |G.evalIter k φ (algoPeriod β ε) 0 i lam -
        G.optIter k φ (algoPeriod β ε) 0 i lam| < 3 * ε / 5) :
    G.IsEpsNashEquilibrium ε (G.markovToMultipolicy φ) := by
  rw [isEpsNashEquilibrium_def]; intro k i lam
  by_cases hiD : i.1 ∈ G.D
  · have _ : Nonempty (G.Policy k) := ⟨G.markovToPolicy (φ k)⟩
    have hbr : G.bestResponseValue k i lam (G.markovToMultipolicy φ) =
        G.valueFun k i lam (G.markovToMultipolicy φ) := by
      rw [G.bestResponseValue_def, G.valueFun_of_mem_D k hiD lam]
      simp_rw [G.valueFun_of_mem_D k hiD lam]; exact ciSup_const
    linarith
  · exact (G.algoStop_pointwise hL hε φ ⟨i, hiD⟩ lam k (hstop k ⟨i, hiD⟩ lam)).le

private lemma iter_dist_le_of_pmf_close_aux (G : NonstationaryMarkovGame N State Act)
    (T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (Amax : Fin N → ℕ)
    (hAmax : ∀ n ≤ T, ∀ (i : G.OutsideD n) (r : Fin N), (G.avail n r i.1).card ≤ Amax r)
    (φ₁ φ₂ : G.MarkovMultipolicy)
    (hclose : ∀ n ≤ T, ∀ (i : G.OutsideD n) (lam : Fin N → ℚ) (r : Fin N)
      (a : G.avail n r i.1), |(φ₁ r n i.1 lam a).toReal - (φ₂ r n i.1 lam a).toReal| ≤ δ)
    (k : Fin N) (l n : ℕ) (hnl : n + l ≤ T) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    |G.evalIter k φ₁ l n i lam - G.evalIter k φ₂ l n i lam| ≤
        (l : ℝ) * (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) ∧
      |G.optIter k φ₁ l n i lam - G.optIter k φ₂ l n i lam| ≤
        (l : ℝ) * (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := by
  induction l generalizing n i lam with
  | zero => simp
  | succ l ih =>
      have hn : n ≤ T := by omega
      have hC : 0 ≤ (l : ℝ) * (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) := by positivity
      have hB : ∀ a : G.JointAction n i.1, G.complTransProb n i.1 a ≤ 1 := fun a ↦ by
        rw [G.complTransProb_eq_one_sub]; linarith [G.targetTransProb_nonneg n i.1 a]
      have hev := G.stageMixedOp_abs_sub_le_gen (G.evalIter_mem_criterionSet k φ₁ l (n + 1))
        (G.evalIter_mem_criterionSet k φ₂ l (n + 1)) hC hδ
        (fun j g ↦ (ih (n + 1) (by omega) j g).1) i hB Amax (hAmax n hn i) (hclose n hn i lam) lam
      have hop := G.stageOptOp_abs_sub_le_gen (G.optIter_mem_criterionSet k φ₁ l (n + 1))
        (G.optIter_mem_criterionSet k φ₂ l (n + 1)) hC hδ
        (fun j g ↦ (ih (n + 1) (by omega) j g).2) i hB Amax (hAmax n hn i) (hclose n hn i lam) lam
      rw [evalIter_succ, evalIter_succ, optIter_succ, optIter_succ]
      refine ⟨hev.trans_eq ?_, hop.trans_eq ?_⟩ <;> · push_cast; ring

/-- Perturbation bound for $l$-step evaluation iterates $u_{T-l, k}^l$. -/
theorem evalIter_dist_le_of_pmf_close (G : NonstationaryMarkovGame N State Act)
    (T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (Amax : Fin N → ℕ)
    (hAmax : ∀ n ≤ T, ∀ (i : G.OutsideD n) (r : Fin N), (G.avail n r i.1).card ≤ Amax r)
    (φ₁ φ₂ : G.MarkovMultipolicy)
    (hclose : ∀ n ≤ T, ∀ (i : G.OutsideD n) (lam : Fin N → ℚ) (r : Fin N)
      (a : G.avail n r i.1), |(φ₁ r n i.1 lam a).toReal - (φ₂ r n i.1 lam a).toReal| ≤ δ)
    (k : Fin N) {l : ℕ} (hl : l ≤ T) (i : G.OutsideD (T - l)) (lam : Fin N → ℚ) :
    |G.evalIter k φ₁ l (T - l) i lam - G.evalIter k φ₂ l (T - l) i lam| ≤
      (l : ℝ) * (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) :=
  (G.iter_dist_le_of_pmf_close_aux T hδ Amax hAmax φ₁ φ₂ hclose k l (T - l) (by omega) i lam).1

/-- Perturbation bound for $l$-step optimal-response iterates $v_{T-l, k}^l$. -/
theorem optIter_dist_le_of_pmf_close (G : NonstationaryMarkovGame N State Act)
    (T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (Amax : Fin N → ℕ)
    (hAmax : ∀ n ≤ T, ∀ (i : G.OutsideD n) (r : Fin N), (G.avail n r i.1).card ≤ Amax r)
    (φ₁ φ₂ : G.MarkovMultipolicy)
    (hclose : ∀ n ≤ T, ∀ (i : G.OutsideD n) (lam : Fin N → ℚ) (r : Fin N)
      (a : G.avail n r i.1), |(φ₁ r n i.1 lam a).toReal - (φ₂ r n i.1 lam a).toReal| ≤ δ)
    (k : Fin N) {l : ℕ} (hl : l ≤ T) (i : G.OutsideD (T - l)) (lam : Fin N → ℚ) :
    |G.optIter k φ₁ l (T - l) i lam - G.optIter k φ₂ l (T - l) i lam| ≤
      (l : ℝ) * (N : ℝ) * δ * ∏ r : Fin N, (Amax r : ℝ) :=
  (G.iter_dist_le_of_pmf_close_aux T hδ Amax hAmax φ₁ φ₂ hclose k l (T - l) (by omega) i lam).2

/-- Global $1/K$-grid $\epsilon$-Nash existence under uniform hitting minorization and uniform
finite action bound $A_{\max}^k$ on stages $n \le T(\epsilon)$. -/
theorem exists_grid_algoStop_and_isEpsNashEquilibrium [Countable State]
    (G : NonstationaryMarkovGame N State Act) {β ε : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (hε : 0 < ε) (Amax : Fin N → ℕ)
    (hAmax : ∀ n ≤ algoPeriod β ε, ∀ (i : G.OutsideD n) (k : Fin N),
      (G.avail n k i.1).card ≤ Amax k) :
    let T := algoPeriod β ε; let K := algoGridDiv N T Amax ε
    ∃ φ : G.MarkovMultipolicy,
      (∀ (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ), IsGridPMF K (φ k n i lam)) ∧
      (∀ (k : Fin N) (i : G.OutsideD 0) (lam : Fin N → ℚ),
        |G.evalIter k φ T 0 i lam - G.optIter k φ T 0 i lam| < 3 * ε / 5) ∧
      G.IsEpsNashEquilibrium ε (G.markovToMultipolicy φ) := by
  classical
  let T := algoPeriod β ε; let K := algoGridDiv N T Amax ε; have hK := algoGridDiv_pos N T Amax ε
  obtain ⟨φStar, hNE⟩ := G.exists_markov_isNashEquilibrium hL.assumptionA
  let φ : G.MarkovMultipolicy := fun k n i lam ↦
    (exists_isGridPMF_dist_lt hK (φStar k n i lam)).choose
  have hKbd : (T : ℝ) * (N : ℝ) * (1 / (K : ℝ)) * ∏ r : Fin N, (Amax r : ℝ) < ε / 10 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using algoGridDiv_bound N T Amax hε
  have hstop : ∀ (k : Fin N) (i : G.OutsideD 0) (lam : Fin N → ℚ),
      |G.evalIter k φ T 0 i lam - G.optIter k φ T 0 i lam| < 3 * ε / 5 := fun k i lam ↦ by
    have hiter := G.iter_dist_le_of_pmf_close_aux T (by positivity) Amax hAmax φStar φ
      (fun n _ i lam r a ↦ ((exists_isGridPMF_dist_lt hK (φStar r n i.1 lam)).choose_spec.2 a).le)
      k T 0 (zero_add T).le i lam
    have hA4 := hiter.1.trans_lt hKbd; have hA5 := hiter.2.trans_lt hKbd
    have hC1 := (G.evalIter_sub_markovValue_abs_le hL k φStar T 0 i lam).trans_lt
      (tsum_geom_algoPeriod_lt hL.1 hL.2.1 hε)
    have hC2 := (G.optIter_sub_hatValue_abs_le hL k φStar T 0 i lam).trans_lt
      (tsum_geom_algoPeriod_lt hL.1 hL.2.1 hε)
    have hEq : G.markovValue k 0 i.1 lam φStar = G.hatValue k 0 i.1 lam φStar := by
      rw [G.markovValue_zero, hatValue_zero]; exact hNE k i.1 lam
    rw [abs_lt] at hA4 hA5 hC1 hC2 ⊢; constructor <;> linarith
  exact ⟨φ, fun k n i lam ↦ (exists_isGridPMF_dist_lt hK (φStar k n i lam)).choose_spec.1,
    hstop, G.isEpsNashEquilibrium_of_algoStop hL hε φ hstop⟩

/-- Full Step-II search space of $1/K$-grid policy assignments over $0 \le n \le T$ and
$(S_n \setminus D) \times \mathbb{Q}^N$. -/
def StepIIGridPolicySpace (G : NonstationaryMarkovGame N State Act) (T K : ℕ) : Type _ :=
  (k : Fin N) → (n : Finset.Iic T) → (i : G.OutsideD n.1) → (Fin N → ℚ) →
    {P : PMF (G.avail n.1 k i.1) // IsGridPMF K P}

lemma stepIIGridPolicySpace_def (G : NonstationaryMarkovGame N State Act) (T K : ℕ) :
    G.StepIIGridPolicySpace T K = ((k : Fin N) → (n : Finset.Iic T) → (i : G.OutsideD n.1) →
      (Fin N → ℚ) → {P : PMF (G.avail n.1 k i.1) // IsGridPMF K P}) := by rfl

private noncomputable def pickStepII (G : NonstationaryMarkovGame N State Act)
    {K : ℕ} (hK : 0 < K) (hN : 0 < N) (i₀ : G.OutsideD 0) (k₀ : Fin N)
    (a₀ a₁ : G.avail 0 k₀ i₀.1) (q : ℚ) (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ) :
    {P : PMF (G.avail n k i) // IsGridPMF K P} := by
  classical
  by_cases hn : n = 0
  · subst hn; by_cases hk : k = k₀
    · subst hk; by_cases hi : i = i₀.1
      · subst hi; exact ⟨PMF.pure (if lam ⟨0, hN⟩ = q then a₀ else a₁), isGridPMF_pure hK _⟩
      · exact ⟨PMF.pure (Classical.arbitrary _), isGridPMF_pure hK _⟩
    · exact ⟨PMF.pure (Classical.arbitrary _), isGridPMF_pure hK _⟩
  · exact ⟨PMF.pure (Classical.arbitrary _), isGridPMF_pure hK _⟩

/-- Infinitude of the Step-II grid-policy space whenever $N \ge 1$, $K \ge 1$, and some player has
at least $2$ actions at a stage-$0$ state outside $D$. -/
theorem stepII_gridPolicy_infinite_of_nonempty (G : NonstationaryMarkovGame N State Act)
    {T K : ℕ} (hN : 0 < N) (hK : 0 < K) (i₀ : G.OutsideD 0) (k₀ : Fin N)
    (hcard : 2 ≤ (G.avail 0 k₀ i₀.1).card) :
    Infinite (G.StepIIGridPolicySpace T K) ∧
      Infinite {φ : G.MarkovMultipolicy //
        ∀ k n, n ≤ T → ∀ (i : G.OutsideD n) (lam : Fin N → ℚ), IsGridPMF K (φ k n i.1 lam)} := by
  classical
  have _ : Nontrivial (G.avail 0 k₀ i₀.1) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne (G.avail 0 k₀ i₀.1)
  have hpure_ne : PMF.pure a₀ ≠ PMF.pure a₁ := fun h ↦ by
    have h0 := PMF.ext_iff.1 h a₀; rw [PMF.pure_apply_self, PMF.pure_apply] at h0
    split_ifs at h0 with h1; · exact hne h1
    · exact one_ne_zero h0
  have hpick : ∀ q lam, G.pickStepII hK hN i₀ k₀ a₀ a₁ q k₀ 0 i₀.1 lam =
      ⟨PMF.pure (if lam ⟨0, hN⟩ = q then a₀ else a₁), isGridPMF_pure hK _⟩ := fun q lam ↦ by
    dsimp only [pickStepII]; simp
  have hstep : ∀ q₁ q₂, (∀ lam, (G.pickStepII hK hN i₀ k₀ a₀ a₁ q₁ k₀ 0 i₀.1 lam).1 =
      (G.pickStepII hK hN i₀ k₀ a₀ a₁ q₂ k₀ 0 i₀.1 lam).1) → q₁ = q₂ := fun q₁ q₂ h ↦ by
    by_contra hne_q; have hval := h (fun _ ↦ q₁); rw [hpick, hpick] at hval
    simp only [↓reduceIte, ite_eq_right_iff.mpr fun hm ↦ absurd hm hne_q] at hval
    exact hpure_ne hval
  refine ⟨Infinite.of_injective (fun q k n i ↦ G.pickStepII hK hN i₀ k₀ a₀ a₁ q k n.1 i.1)
    fun q₁ q₂ hq ↦ hstep q₁ q₂ fun lam ↦ congrArg Subtype.val (congrFun (congrFun (congrFun
      (congrFun hq k₀) ⟨0, Finset.mem_Iic.2 (Nat.zero_le _)⟩) i₀) lam),
    Infinite.of_injective (fun q ↦
      ⟨fun k n i lam ↦ (G.pickStepII hK hN i₀ k₀ a₀ a₁ q k n i lam).1,
        fun k n _ i lam ↦ (G.pickStepII hK hN i₀ k₀ a₀ a₁ q k n i.1 lam).2⟩)
      fun q₁ q₂ hq ↦ hstep q₁ q₂ fun lam ↦ congrFun (congrFun (congrFun (congrFun
        (congrArg Subtype.val hq) k₀) 0) i₀.1) lam⟩

/-- Minimal $1$-player game witnessing `AssumptionB (1 / 2)` and infinite Step-II space. -/
noncomputable def stepIIWitnessGame : NonstationaryMarkovGame 1 (Fin 2) (fun _ _ ↦ Fin 2) where
  S _ := Set.univ; D := {1}; hD_ne := ⟨1, rfl⟩; hD_sub _ _ _ := trivial
  avail _ _ _ := Finset.univ; avail_nonempty _ _ _ := Finset.univ_nonempty
  trans _ _ _ := IsProbDist.toPMF
    (⟨fun _ ↦ by norm_num, by simp⟩ :
      IsProbDist (fun _ : {x : Fin 2 // x ∈ (Set.univ : Set (Fin 2))} ↦ (1 / 2 : ℝ)))
  reward _ _ _ _ := 0; reward_nonneg _ _ _ _ := le_rfl

/-- `stepIIWitnessGame` satisfies `AssumptionB (1 / 2)` and has an infinite Step-II space. -/
theorem stepIIWitnessGame_assumptionB_and_infinite (T : ℕ) {K : ℕ} (hK : 0 < K) :
    stepIIWitnessGame.AssumptionB (1 / 2) ∧
      Infinite (stepIIWitnessGame.StepIIGridPolicySpace T K) := by
  refine ⟨⟨by norm_num, fun n i a ↦ ?_⟩,
    (stepIIWitnessGame.stepII_gridPolicy_infinite_of_nonempty (T := T) Nat.zero_lt_one hK
      ⟨⟨0, trivial⟩, by simp [stepIIWitnessGame]⟩ 0 (by simp [stepIIWitnessGame])).1⟩
  let j1 : stepIIWitnessGame.S (n + 1) := ⟨1, trivial⟩
  have htarget : stepIIWitnessGame.targetTransProb n i a =
      (stepIIWitnessGame.trans n i a j1).toReal := by
    rw [targetTransProb_def, tsum_eq_single j1]
    · exact Set.indicator_of_mem (rfl : j1.1 ∈ stepIIWitnessGame.D) _
    · intro j hj; rw [Set.indicator_of_notMem]; intro hmem; apply hj; ext
      have hmem' : j.1 ∈ ({1} : Set (Fin 2)) := hmem; rw [Set.mem_singleton_iff.1 hmem']
  rw [htarget, show stepIIWitnessGame.trans n i a j1 = ENNReal.ofReal (1 / 2) from rfl,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Transition closure of a finite evaluation window $W$ up to stage $T$. -/
def IsClosedEvalWindow (G : NonstationaryMarkovGame N State Act) (T : ℕ)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) : Prop :=
  ∀ n < T, ∀ p ∈ W n, ∀ (a : G.JointAction n p.1.1) (j : G.OutsideD (n + 1)),
    0 < G.trans n p.1.1 a j.1 → (j, p.2 - G.rewardVec n p.1.1 a) ∈ W (n + 1)

lemma isClosedEvalWindow_def (G : NonstationaryMarkovGame N State Act) (T : ℕ)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) :
    G.IsClosedEvalWindow T W = ∀ n < T, ∀ p ∈ W n, ∀ (a : G.JointAction n p.1.1)
      (j : G.OutsideD (n + 1)), 0 < G.trans n p.1.1 a j.1 →
        (j, p.2 - G.rewardVec n p.1.1 a) ∈ W (n + 1) := by rfl

@[simp] lemma isClosedEvalWindow_iff (G : NonstationaryMarkovGame N State Act) (T : ℕ)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) :
    G.IsClosedEvalWindow T W ↔ ∀ n < T, ∀ p ∈ W n, ∀ (a : G.JointAction n p.1.1)
      (j : G.OutsideD (n + 1)), 0 < G.trans n p.1.1 a j.1 →
        (j, p.2 - G.rewardVec n p.1.1 a) ∈ W (n + 1) := Iff.rfl

/-- Every finite query set $W_0$ extends to a finite closed window under finite support. -/
theorem exists_closedEvalWindow_of_finiteSupport (G : NonstationaryMarkovGame N State Act) (T : ℕ)
    (hfin : ∀ n < T, ∀ (i : G.OutsideD n) (a : G.JointAction n i.1),
      {j : G.OutsideD (n + 1) | 0 < G.trans n i.1 a j.1}.Finite)
    (W₀ : Finset (G.OutsideD 0 × (Fin N → ℚ))) :
    ∃ W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ)),
      W 0 = W₀ ∧ G.IsClosedEvalWindow T W := by
  classical
  let nextSet : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ)) →
      Finset (G.OutsideD (n + 1) × (Fin N → ℚ)) := fun n S ↦
    if hn : n < T then S.biUnion fun p ↦ Finset.univ.biUnion fun a : G.JointAction n p.1.1 ↦
      (hfin n hn p.1 a).toFinset.image fun j ↦ (j, p.2 - G.rewardVec n p.1.1 a)
    else ∅
  refine ⟨Nat.rec W₀ nextSet, rfl, fun n hn p hp a j hj ↦ ?_⟩
  change (j, p.2 - G.rewardVec n p.1.1 a) ∈ nextSet n (Nat.rec W₀ nextSet n)
  simp only [nextSet, hn, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨p, hp, a, j, hj, rfl⟩

/-- Finite type of $1/K$-grid policy tables restricted to a finite evaluation window $W$. -/
def GridWindowTable (G : NonstationaryMarkovGame N State Act)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) (T K : ℕ) : Type _ :=
  (n : Finset.Iic T) → (p : W n.1) → (k : Fin N) →
    {P : PMF (G.avail n.1 k p.1.1.1) // IsGridPMF K P}

lemma gridWindowTable_def (G : NonstationaryMarkovGame N State Act)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) (T K : ℕ) :
    G.GridWindowTable W T K = ((n : Finset.Iic T) → (p : W n.1) → (k : Fin N) →
      {P : PMF (G.avail n.1 k p.1.1.1) // IsGridPMF K P}) := by rfl

noncomputable instance instFintypeGridWindowTable (G : NonstationaryMarkovGame N State Act)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) (T K : ℕ) :
    Fintype (G.GridWindowTable W T K) := by
  classical
  exact Fintype.ofEquiv _ (Equiv.cast (G.gridWindowTable_def W T K)).symm

/-- Repaired finite cardinality bound for `GridWindowTable`. -/
theorem card_gridWindowTable_le (G : NonstationaryMarkovGame N State Act)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))) (T K : ℕ) :
    Fintype.card (G.GridWindowTable W T K) ≤
      ∏ n ∈ Finset.Iic T, ∏ p ∈ W n, ∏ k : Fin N, (K + 1) ^ (G.avail n k p.1.1).card := by
  classical
  rw [Fintype.card_congr (Equiv.cast (G.gridWindowTable_def W T K)), Fintype.card_pi]
  simp_rw [Fintype.card_pi]
  rw [Finset.prod_coe_sort (Finset.Iic T) fun n ↦
    ∏ p : W n, ∏ k : Fin N, Fintype.card {P : PMF (G.avail n k p.1.1.1) // IsGridPMF K P}]
  refine Finset.prod_le_prod fun n _ ↦ ?_
  rw [Finset.prod_coe_sort (W n) fun p ↦
    ∏ k : Fin N, Fintype.card {P : PMF (G.avail n k p.1.1) // IsGridPMF K P}]
  exact Finset.prod_le_prod fun p _ ↦ Finset.prod_le_prod fun k _ ↦ by
    simpa using card_subtype_isGridPMF_le (α := G.avail n k p.1.1) K

/-- Canonical extension of a table `τ : G.GridWindowTable W T K` to a `MarkovMultipolicy`. -/
noncomputable def extendGridWindowTable (G : NonstationaryMarkovGame N State Act)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ)))
    (T K : ℕ) (τ : G.GridWindowTable W T K) : G.MarkovMultipolicy :=
  fun k n i lam ↦ by
    classical
    exact if h : n ≤ T ∧ ∃ hi : i.1 ∉ G.D, (⟨i, hi⟩, lam) ∈ W n then
      (cast (G.gridWindowTable_def W T K) τ
        ⟨n, Finset.mem_Iic.2 h.1⟩ ⟨(⟨i, h.2.choose⟩, lam), h.2.choose_spec⟩ k).1
    else PMF.pure (Classical.arbitrary (G.avail n k i))

private lemma iter_congr_on_closedWindow (G : NonstationaryMarkovGame N State Act) {T : ℕ}
    {W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ))} (hW : G.IsClosedEvalWindow T W)
    {φ₁ φ₂ : G.MarkovMultipolicy}
    (hagree : ∀ (k : Fin N) {n : ℕ}, n ≤ T → ∀ p ∈ W n, φ₁ k n p.1.1 p.2 = φ₂ k n p.1.1 p.2)
    (k : Fin N) (l n : ℕ) (hnl : n + l ≤ T) (p : W n) :
    G.evalIter k φ₁ l n p.1.1 p.1.2 = G.evalIter k φ₂ l n p.1.1 p.1.2 ∧
      G.optIter k φ₁ l n p.1.1 p.1.2 = G.optIter k φ₂ l n p.1.1 p.1.2 := by
  induction l generalizing n p with
  | zero => simp
  | succ l ih =>
      have hφ : (fun r ↦ φ₁ r n p.1.1.1 p.1.2) = fun r ↦ φ₂ r n p.1.1.1 p.1.2 :=
        funext fun r ↦ hagree r (by omega) p.1 p.2
      have hact : ∀ {u₁ u₂ : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ},
          (∀ q ∈ W (n + 1), u₁ q.1 q.2 = u₂ q.1 q.2) → ∀ a : G.JointAction n p.1.1.1,
            G.stageActionOp n k u₁ p.1.1 a p.1.2 = G.stageActionOp n k u₂ p.1.1 a p.1.2 :=
        fun hu a ↦ by
          rw [G.stageActionOp_def, G.stageActionOp_def]; congr 1; refine tsum_congr fun j ↦ ?_
          by_cases hj : 0 < G.trans n p.1.1.1 a j.1
          · rw [hu _ (hW n (by omega) p.1 p.2 a j hj)]
          · simp [nonpos_iff_eq_zero.mp (le_of_not_gt hj)]
      refine ⟨?_, ?_⟩
      · rw [evalIter_succ, evalIter_succ, hφ, G.stageMixedOp_def, G.stageMixedOp_def]
        exact Finset.sum_congr rfl fun a _ ↦ congrArg (· * _) (hact (fun q hq ↦
          (ih (n + 1) (by omega) ⟨q, hq⟩).1) a)
      · rw [optIter_succ, optIter_succ, hφ, G.stageOptOp_def, G.stageOptOp_def]
        refine iSup_congr fun ψ ↦ ?_; rw [G.stageMixedOp_def, G.stageMixedOp_def]
        exact Finset.sum_congr rfl fun a _ ↦ congrArg (· * _) (hact (fun q hq ↦
          (ih (n + 1) (by omega) ⟨q, hq⟩).2) a)

/-- Repaired finite search over any closed evaluation window $W$ up to horizon $T(\epsilon)$. -/
theorem exists_finite_gridSearch_on_window [Countable State]
    (G : NonstationaryMarkovGame N State Act) {β ε : ℝ}
    (hL : G.HasUniformTargetLowerBound β) (hε : 0 < ε) (Amax : Fin N → ℕ)
    (hAmax : ∀ n ≤ algoPeriod β ε, ∀ (i : G.OutsideD n) (k : Fin N),
      (G.avail n k i.1).card ≤ Amax k)
    (W : (n : ℕ) → Finset (G.OutsideD n × (Fin N → ℚ)))
    (hW : G.IsClosedEvalWindow (algoPeriod β ε) W) :
    let T := algoPeriod β ε; let K := algoGridDiv N T Amax ε
    Fintype.card (G.GridWindowTable W T K) ≤
        (∏ n ∈ Finset.Iic T, ∏ p ∈ W n, ∏ k : Fin N, (K + 1) ^ (G.avail n k p.1.1).card) ∧
      ∃ τ : G.GridWindowTable W T K,
        let φ := G.extendGridWindowTable W T K τ
        ∀ (k : Fin N), ∀ p ∈ W 0,
          |G.evalIter k φ T 0 p.1 p.2 - G.optIter k φ T 0 p.1 p.2| < 3 * ε / 5 ∧
            G.bestResponseValue k p.1.1 p.2 (G.markovToMultipolicy φ) - ε <
              G.valueFun k p.1.1 p.2 (G.markovToMultipolicy φ) := by
  let T := algoPeriod β ε; let K := algoGridDiv N T Amax ε
  refine ⟨G.card_gridWindowTable_le W T K, ?_⟩
  obtain ⟨φGrid, hgrid, hstopGrid, _⟩ :=
    G.exists_grid_algoStop_and_isEpsNashEquilibrium hL hε Amax hAmax
  let τ : G.GridWindowTable W T K := cast (G.gridWindowTable_def W T K).symm
    fun n p k ↦ ⟨φGrid k n.1 p.1.1.1 p.1.2, hgrid k n.1 _ _⟩
  let φ : G.MarkovMultipolicy := G.extendGridWindowTable W T K τ
  refine ⟨τ, fun k p hp ↦ ?_⟩
  have hagree : ∀ (r : Fin N) {n : ℕ}, n ≤ T → ∀ q ∈ W n,
      φ r n q.1.1 q.2 = φGrid r n q.1.1 q.2 := fun r {n} hn q hq ↦ by
    classical
    have h2 : ∃ hi : q.1.1.1 ∉ G.D, (⟨q.1.1, hi⟩, q.2) ∈ W n := ⟨q.1.2, hq⟩
    dsimp only [φ, extendGridWindowTable]; simp [hn, h2, τ]
  have hiter := G.iter_congr_on_closedWindow hW hagree k T 0 (by simp [T]) ⟨p, hp⟩
  have hstop : |G.evalIter k φ T 0 p.1 p.2 - G.optIter k φ T 0 p.1 p.2| < 3 * ε / 5 :=
    hiter.1 ▸ hiter.2 ▸ hstopGrid k p.1 p.2
  exact ⟨hstop, G.algoStop_pointwise hL hε φ p.1 p.2 k hstop⟩

end Theorem3Section

end NonstationaryMarkovGame
end Papers.arxiv_2505_10126
