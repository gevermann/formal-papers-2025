module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.QMCAnalysis
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module proves compiling counterexamples under standard Lean axioms for the two literal source
discrepancies in §3.2/§4.2 of `arXiv:2504.15276`, together with a joint non-vacuity witness on
the 3-vertex path `P_3`:

1. Algorithm 3 (`alg:algo_qmc`, `main.tex` line 279) and §4.2 (`main.tex` line 549) write
   `θ = 1.286` (and `1.288` for `d = 1`) rather than the complementary angle `π / 2 - 1.286`
   matching Lemma 1 (`lem:qmc_energy_by_edge`).
2. Algorithm 2 Step 3 (`main.tex` lines 262–265) selects `M̃` from the random weights `t_{ij}`,
   correlating the indicator of `S̃₀` with `t_{ij}` in Eq. (`eq:lower_bound_algp_1`) → Eq.
   (`eq:e1_qmc`).

## Main definitions

* `completeBipartiteGraphFin`: complete bipartite simple graph `K_{m, n}` on `Fin m ⊕ Fin n`.

## Main results

* `counterexample_qmc_theta_1286_minimax`: single-edge minimax failure at literal `θ = 1.286`.
* `counterexample_qmc_theta_1286_complete_bipartite`: graph-level failure on `K_{100, 100}` at
  literal `θ = 1.286`.
* `counterexample_random_matching_expectation`: strict correlation inequality on `K_2` showing
  `𝔼[1_{t_{01} ≥ 1/(1 + sin θ)} t_{01}] > 0 = ℙ(t_{01} ≥ 1/(1 + sin θ)) F₃(0)`.
* `witness_P3_nonvacuity`: unconditional non-degenerate witness on `P_3` (`d = 1 / 2`).
-/

public section

open Matrix Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2504_15276

section SourceCounterexamples

/-- Complete bipartite graph `K_{m, n}` on `Fin m ⊕ Fin n`. -/
@[expose] def completeBipartiteGraphFin (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

instance instDecidableRelCompleteBipartiteGraphFin (m n : ℕ) :
    DecidableRel (completeBipartiteGraphFin m n).Adj := fun u v =>
  inferInstanceAs (Decidable (((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))))

/-- **Counterexample 2a (minimax failure at literal `θ = 1.286`, `alg:algo_qmc` / line 549)**:
at `d = 14 / 15`, `θ = 1.286`, and `s = -1 / 3 ∈ [-1, 0)`, every convex combination
`μ E_{PM}(1.286) + (1 - μ) E_M` for `μ ∈ [0, 1]` is strictly below `0.52 < 0.611`. -/
theorem counterexample_qmc_theta_1286_minimax {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    μ * qmcEPM (14 / 15) 1.286 (-1 / 3) + (1 - μ) * qmcEM (14 / 15) (-1 / 3) < 0.611 := by
  have hcos_eq : Real.cos 1.286 = Real.sin qmcThetaOpt := by
    rw [show (1.286 : ℝ) = Real.pi / 2 - qmcThetaOpt by rw [qmcThetaOpt_eq_sub]; ring,
      Real.cos_pi_div_two_sub]
  have hsin_le : Real.sin qmcThetaOpt ≤ qmcThetaOpt := Real.sin_le qmcThetaOpt_mem.1
  have hsin_nn : 0 ≤ Real.sin qmcThetaOpt :=
    Real.sin_nonneg_of_nonneg_of_le_pi qmcThetaOpt_mem.1
      (by linarith [qmcThetaOpt_mem.2, Real.pi_pos])
  have hθ_lt : qmcThetaOpt < 0.3 := by rw [qmcThetaOpt_eq_sub]; linarith [Real.pi_lt_d6]
  have hcos_sq : Real.cos 1.286 ^ 2 ≤ 0.09 := by
    rw [hcos_eq]; nlinarith
  have hF_abs : |brietF3 (-1 / 3)| ≤ 1 / 3 := by
    have h := abs_brietF3_le_abs (s := -1 / 3) (by norm_num)
    exact h.trans_eq (by norm_num)
  have hF_lb : -(1 / 3 : ℝ) ≤ brietF3 (-1 / 3) := (abs_le.mp hF_abs).1
  have hEM : qmcEM (14 / 15) (-1 / 3) = 1 / 2 := by
    rw [qmcEM_eq_div]; norm_num
  have hEPM : qmcEPM (14 / 15) 1.286 (-1 / 3) ≤ 0.515 := by
    rw [qmcEPM_eq_div]
    have hm0 : max (-(1 + 3 * (-1 / 3 : ℝ)) / 2) 0 = 0 := by norm_num
    rw [hm0]
    nlinarith [sq_nonneg (Real.cos 1.286)]
  rw [hEM]
  nlinarith [hμ.1, hμ.2]

/-- **Counterexample 2b (graph-level failure of Algorithm 3 at literal `θ = 1.286`)**:
on the complete bipartite graph `K_{100, 100}` with unit edge weights and the Néel product state
`b(inl _) = e_z`, `b(inr _) = -e_z`, we have `λ_max(H_G^{QMC}) ≥ 10000`, while both `MATCH` and
`PMATCH(1.286)` (for every maximum-weight matching `M` of the rescaled graph) achieve strictly less
than `0.611 * λ_max(H_G^{QMC})`. -/
theorem counterexample_qmc_theta_1286_complete_bipartite :
    let V := Fin 100 ⊕ Fin 100
    let G : SimpleGraph V := completeBipartiteGraphFin 100 100
    let w : Sym2 V → ℝ := fun _ => 1
    let b : V → Fin 3 → ℝ := fun v => match v with
      | Sum.inl _ => ![0, 0, 1]
      | Sum.inr _ => ![0, 0, -1]
    (∀ v, b v ⬝ᵥ b v = 1) ∧
    (10000 : ℝ) ≤ maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ∧
    (∀ (M : Finset (Sym2 V)) (hM : IsMatchingSet G M),
      ((qmcHamiltonian G w * matchState G M hM).trace).re <
        0.611 * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w)) ∧
    (∀ (M : Finset (Sym2 V)) (hM : IsMatchingSet G M),
      (∑ e ∈ M, pmatchRescaledWeight w (blochDotSym2 b) 1.286 e) =
        maxIntegralMatching G (pmatchRescaledWeight w (blochDotSym2 b) 1.286) →
      ((qmcHamiltonian G w * pmatchState G M hM b 1.286).trace).re <
        0.611 * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w)) := by
  intro V G w b
  have hb_unit : ∀ v : V, b v ⬝ᵥ b v = 1 := fun v => by
    cases v <;> simp [b, dotProduct, Fin.sum_univ_three]
  -- Count edges of `K_{100, 100}`: `G.edgeFinset.card = 10000`
  have hcardE : G.edgeFinset.card = 10000 := by
    have hbij : G.edgeFinset = (Finset.univ : Finset (Fin 100 × Fin 100)).image
        (fun p => s(Sum.inl p.1, Sum.inr p.2)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
        change ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ↔
          ∃ p ∈ (Finset.univ : Finset (Fin 100 × Fin 100)), s(Sum.inl p.1, Sum.inr p.2) = s(u, v)
        simp only [Finset.mem_univ, true_and, Prod.exists]
        constructor
        · intro hadj
          cases u with
          | inl a =>
            cases v with
            | inl _ => simp at hadj
            | inr c => exact ⟨a, c, rfl⟩
          | inr c =>
            cases v with
            | inl a => exact ⟨a, c, Sym2.eq_swap⟩
            | inr _ => simp at hadj
        · rintro ⟨a, c, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro p₁ p₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 (by simp)
  have hW : totalWeight G w = 10000 := by
    rw [totalWeight_eq_sum]
    simp [w, hcardE]
  -- On every edge `e ∈ E`, `blochDotSym2 b e = -1`
  have hdot_neg1 : ∀ e ∈ G.edgeFinset, blochDotSym2 b e = -1 := fun e he => by
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      cases u <;> cases v <;>
        simp [G, completeBipartiteGraphFin, blochDotSym2_mk, b, dotProduct,
          Fin.sum_univ_three] at hadj ⊢
  -- Every matching `M` on `K_{100, 100}` has `M.card ≤ 100`
  have hM_card_le : ∀ (M : Finset (Sym2 V)), IsMatchingSet G M → M.card ≤ 100 := fun M hM => by
    let f : Sym2 V → Fin 100 := fun e =>
      if h : ∃ a : Fin 100, Sum.inl a ∈ e then Classical.choose h else 0
    have hinj : Set.InjOn f M := by
      intro e₁ h₁ e₂ h₂ hfeq
      have hex : ∀ e ∈ M, ∃ a : Fin 100, Sum.inl a ∈ e := fun e he => by
        have heG := hM.1 he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
          cases u with
          | inl a => exact ⟨a, Sym2.mem_mk_left _ _⟩
          | inr _ =>
            cases v with
            | inl a => exact ⟨a, Sym2.mem_mk_right _ _⟩
            | inr _ => simp [G, completeBipartiteGraphFin] at hadj
      have h1 := hex e₁ h₁
      have h2 := hex e₂ h₂
      have ha1 : Sum.inl (f e₁) ∈ e₁ := by
        simp only [f, dite_eq_left h1]; exact Classical.choose_spec h1
      have ha2 : Sum.inl (f e₂) ∈ e₂ := by
        simp only [f, dite_eq_left h2]; exact Classical.choose_spec h2
      by_contra hne
      exact hM.2 e₁ h₁ e₂ h₂ hne (Sum.inl (f e₁)) ⟨ha1, hfeq ▸ ha2⟩
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  -- Lower bound `λ_max ≥ 10000` via the Néel product state `pmatchState G ∅ ... b 0`
  have hlam :
      (10000 : ℝ) ≤ maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) := by
    have hdm := pmatchState_isDensityMatrix G ∅ (isMatchingSet_empty G) hb_unit 0
    have hen := pmatch_energy_eq G w ∅ (isMatchingSet_empty G) hb_unit 0
    have hS0 : unmatchedEdgesS0 G ∅ = G.edgeFinset := by
      ext e; simp [unmatchedEdgesS0_eq_filter, isMatchedVertex_iff]
    have hS1 : unmatchedEdgesS1 G ∅ = ∅ := by
      ext e; simp [unmatchedEdgesS1_eq_filter, isMatchedVertex_iff]
    rw [hS0, hS1] at hen
    simp only [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
      mul_one, mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_empty,
      Finset.sum_const_zero] at hen
    have hsum : ∑ e ∈ G.edgeFinset, w e / 2 * (1 - blochDotSym2 b e) = 10000 := by
      have hcon : ∀ e ∈ G.edgeFinset, w e / 2 * (1 - blochDotSym2 b e) = 1 := fun e he => by
        rw [hdot_neg1 e he]; norm_num [w]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one, hcardE]
      norm_num
    rw [hsum] at hen
    linarith [re_trace_mul_le_maxEigenvalue (qmcHamiltonian_isHermitian G w) hdm]
  refine ⟨hb_unit, hlam, ?_, ?_⟩
  · intro M hM
    rw [matchState_energy G w M hM, hW]
    have hsumM : ∑ e ∈ M, w e = (M.card : ℝ) := by simp [w]
    have hcardR : (M.card : ℝ) ≤ 100 := by exact_mod_cast hM_card_le M hM
    rw [hsumM]
    linarith
  · intro M hM hM_max
    -- Rescaled weight on every edge is the same strictly positive constant `c₀ > 0`
    have hsin_pos : 0 < Real.sin 1.286 :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_d6])
    set c₀ := Real.sin 1.286 * (1 - (-1) * (1 + Real.sin 1.286)) / 2
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; nlinarith only [hsin_pos]
    have hwtilde : ∀ e ∈ G.edgeFinset,
        pmatchRescaledWeight w (blochDotSym2 b) 1.286 e = c₀ := fun e he => by
      simp only [pmatchRescaledWeight_eq_mul_max, w, one_mul, hdot_neg1 e he]
      exact max_eq_left hc₀_pos.le
    -- Existence of a perfect matching of size 100 forces `M.card = 100`
    let Mperf : Finset (Sym2 V) :=
      (Finset.univ : Finset (Fin 100)).image fun i => s(Sum.inl i, Sum.inr i)
    have hMperf : IsMatchingSet G Mperf := by
      refine ⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ hne v ⟨hv₁, hv₂⟩ => ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact G.mem_edgeFinset.mpr (Or.inl ⟨rfl, rfl⟩)
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
        · exact hne (by rw [Sum.inl.inj h])
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact hne (by rw [Sum.inr.inj h])
    have hMperf_card : Mperf.card = 100 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · exact absurd h1 (by simp)
    have hM_ge : (100 : ℝ) * c₀ ≤ (M.card : ℝ) * c₀ := by
      have h1 : ∑ e ∈ Mperf, pmatchRescaledWeight w (blochDotSym2 b) 1.286 e ≤
          maxIntegralMatching G (pmatchRescaledWeight w (blochDotSym2 b) 1.286) :=
        sum_le_maxIntegralMatching _ hMperf
      rw [← hM_max] at h1
      have hsumM :
          ∑ e ∈ M, pmatchRescaledWeight w (blochDotSym2 b) 1.286 e = (M.card : ℝ) * c₀ := by
        rw [Finset.sum_congr rfl fun e he => hwtilde e (hM.1 he), Finset.sum_const, nsmul_eq_mul]
      have hsumP :
          ∑ e ∈ Mperf, pmatchRescaledWeight w (blochDotSym2 b) 1.286 e = (100 : ℝ) * c₀ := by
        rw [Finset.sum_congr rfl fun e he => hwtilde e (hMperf.1 he), Finset.sum_const,
          nsmul_eq_mul, hMperf_card]
        norm_num
      linarith
    have hM_card : M.card = 100 :=
      le_antisymm (hM_card_le M hM) (by exact_mod_cast le_of_mul_le_mul_right hM_ge hc₀_pos)
    -- Since `M` has 100 disjoint edges, all 200 vertices are covered, so `S̃₀ = S̃₁ = ∅`
    have hall_matched : ∀ v : V, isMatchedVertex M v := by
      let cov := Finset.univ.filter (isMatchedVertex M)
      have hcov_card : cov.card = 200 := by
        let pairOf : {e // e ∈ M} → Finset V := fun e =>
          {edgeFst e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)),
           edgeSnd e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))}
        have hbi : cov = M.attach.biUnion pairOf := by
          ext v
          simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_attach, pairOf, Finset.mem_insert, Finset.mem_singleton, isMatchedVertex_iff]
          constructor
          · rintro ⟨e, he, hve⟩
            have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
            rw [← mk_edgeFst_edgeSnd e hnd, Sym2.mem_iff] at hve
            exact ⟨⟨e, he⟩, hve⟩
          · rintro ⟨⟨e, he⟩, rfl | rfl⟩
            · exact ⟨e, he, edgeFst_mem e _⟩
            · exact ⟨e, he, edgeSnd_mem e _⟩
        have hdisj : (M.attach : Set {e // e ∈ M}).PairwiseDisjoint pairOf := by
          intro e₁ _ e₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro v hv₁ hv₂
          have hmem₁ : v ∈ e₁.1 := by
            simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hv₁
            rcases hv₁ with rfl | rfl
            · exact edgeFst_mem e₁.1 _
            · exact edgeSnd_mem e₁.1 _
          have hmem₂ : v ∈ e₂.1 := by
            simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hv₂
            rcases hv₂ with rfl | rfl
            · exact edgeFst_mem e₂.1 _
            · exact edgeSnd_mem e₂.1 _
          exact hM.2 e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h)) v ⟨hmem₁, hmem₂⟩
        rw [hbi, Finset.card_biUnion hdisj]
        have hpair2 : ∀ e ∈ M.attach, (pairOf e).card = 2 := fun e _ =>
          Finset.card_pair (edgeFst_ne_edgeSnd e.1 _)
        rw [Finset.sum_congr rfl hpair2, Finset.sum_const, Finset.card_attach, hM_card]
        norm_num
      intro v
      have hcard_univ : cov.card = Fintype.card V := by
        rw [hcov_card, Fintype.card_sum, Fintype.card_fin]
      have hcov_univ : cov = Finset.univ := Finset.eq_univ_of_card cov hcard_univ
      exact (Finset.mem_filter.mp (hcov_univ.symm ▸ Finset.mem_univ v)).2
    have hS0_empty : unmatchedEdgesS0 G M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v => exact (Finset.mem_filter.mp he).2 u (Sym2.mem_mk_left u v) (hall_matched u)
    have hS1_empty : unmatchedEdgesS1 G M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨_, _, v, _, hnv⟩ := Finset.mem_filter.mp he
      exact hnv (hall_matched v)
    -- Bound energy via `pmatch_energy_eq`
    rw [pmatch_energy_eq G w M hM hb_unit 1.286, hS0_empty, hS1_empty,
      Finset.sum_empty, Finset.sum_empty, sub_zero, add_zero]
    have hcos_sq : Real.cos 1.286 ^ 2 ≤ 0.09 := by
      have hcos_eq : Real.cos 1.286 = Real.sin qmcThetaOpt := by
        rw [show (1.286 : ℝ) = Real.pi / 2 - qmcThetaOpt by rw [qmcThetaOpt_eq_sub]; ring,
          Real.cos_pi_div_two_sub]
      have hsin_le : Real.sin qmcThetaOpt ≤ qmcThetaOpt := Real.sin_le qmcThetaOpt_mem.1
      have hsin_nn : 0 ≤ Real.sin qmcThetaOpt :=
        Real.sin_nonneg_of_nonneg_of_le_pi qmcThetaOpt_mem.1
          (by linarith [qmcThetaOpt_mem.2, Real.pi_pos])
      have hθ_lt : qmcThetaOpt < 0.3 := by rw [qmcThetaOpt_eq_sub]; linarith [Real.pi_lt_d6]
      rw [hcos_eq]; nlinarith only [hsin_le, hsin_nn, hθ_lt]
    have hsin_le1 : Real.sin 1.286 ≤ 1 := Real.sin_le_one 1.286
    have hsum1 : ∑ e ∈ G.edgeFinset, w e / 2 * (1 - blochDotSym2 b e * Real.cos 1.286 ^ 2) ≤
        5450 := by
      calc ∑ e ∈ G.edgeFinset, w e / 2 * (1 - blochDotSym2 b e * Real.cos 1.286 ^ 2)
          ≤ ∑ _e ∈ G.edgeFinset, (0.545 : ℝ) := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [hdot_neg1 e he]; simp only [w]; linarith
        _ = 5450 := by rw [Finset.sum_const, nsmul_eq_mul, hcardE]; norm_num
    have hsum2 : ∑ e ∈ M, w e / 2 *
        (Real.sin 1.286 * (1 - blochDotSym2 b e * (1 + Real.sin 1.286))) ≤ 200 := by
      calc ∑ e ∈ M, w e / 2 *
            (Real.sin 1.286 * (1 - blochDotSym2 b e * (1 + Real.sin 1.286)))
          ≤ ∑ _e ∈ M, (2 : ℝ) := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [hdot_neg1 e (hM.1 he)]; simp only [w]; nlinarith only [hsin_pos, hsin_le1]
        _ = 200 := by rw [Finset.sum_const, nsmul_eq_mul, hM_card]; norm_num
    linarith

/-- **Counterexample 3 (random-matching correlation in Algorithm 2 Step 3 / Eq. 454 → Eq. 468)**:
on `K_2` with SDP correlation matrix `S = I` (`s_{01} = 0`, `F₃(0) = 0`), for every `θ ∈ (0, π/2]`,
the random indicator `1_{t_{01} ≥ 1/(1 + sin θ)}` (corresponding to `{0, 1} ∈ S̃₀(Z)` under the
literal randomized Step 3 of Algorithm 2) satisfies
`𝔼[1_{t_{01} ≥ 1/(1 + sin θ)} * t_{01}] > 0 = ℙ(t_{01} ≥ 1/(1 + sin θ)) * F₃(0)`. -/
theorem counterexample_random_matching_expectation {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hS : S.PosSemidef := Matrix.PosSemidef.one
    let t : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun Z =>
      prodRoundBloch S hS Z 0 ⬝ᵥ prodRoundBloch S hS Z 1
    let τ : ℝ := 1 / (1 + Real.sin θ)
    (0 : ℝ) < ∫ Z, (if τ ≤ t Z then t Z else 0) ∂(stdGaussianMat (Fin 2)) ∧
    (stdGaussianMat (Fin 2)).real {Z | τ ≤ t Z} * brietF3 (S 0 1) = 0 := by
  intro S hS t τ
  have hS01 : S 0 1 = 0 := by simp [S]
  refine ⟨?_, by rw [hS01, brietF3_zero, mul_zero]⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hτ_ge : (1 / 2 : ℝ) ≤ τ := by
    simp only [τ]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hτ_lt : τ < 1 := by
    simp only [τ]; rw [div_lt_one (by linarith)]; linarith
  set u₀ := psdGramVectors S hS 0
  set u₁ := psdGramVectors S hS 1
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, psdGramVectors_inner hS 0 0]; simp [S]
    nlinarith [norm_nonneg u₀]
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, psdGramVectors_inner hS 1 1]; simp [S]
    nlinarith [norm_nonneg u₁]
  have hu_orth : ⟪u₀, u₁⟫ = 0 := by
    rw [psdGramVectors_inner hS 0 1]; simp [S]
  let proj1 : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x => (⟪u₀, x⟫, ⟪u₁, x⟫)
  let proj : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 3 → ℝ × ℝ) := fun Z r => proj1 (Z r)
  have hproj1_meas : Measurable proj1 :=
    (Continuous.measurable (continuous_const.inner continuous_id)).prodMk
      (Continuous.measurable (continuous_const.inner continuous_id))
  have hproj_meas : Measurable proj :=
    Measurable.of_eval fun r => hproj1_meas.comp (measurable_pi_apply r)
  have hproj1_map : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map proj1 =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have hmap := ProbabilityTheory.stdGaussian_map_inner_prod hu_orth
    have hn0 : ‖u₀‖₊ ^ 2 = 1 := by ext; simp [hu₀_norm]
    have hn1 : ‖u₁‖₊ ^ 2 = 1 := by ext; simp [hu₁_norm]
    simpa [proj1, hn0, hn1] using hmap
  set δ : ℝ := Real.sqrt ((1 - τ) / 4)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ2 : δ ^ 2 = (1 - τ) / 4 := Real.sq_sqrt (by linarith)
  let box1 : Set ℝ := Set.Ioo 1 2
  let box0 : Set ℝ := Set.Ioo (-δ) δ
  let B : Set (Fin 3 → ℝ × ℝ) :=
    Set.univ.pi fun r => if r = 0 then box1 ×ˢ box1 else box0 ×ˢ box0
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun r => by
      split_ifs <;> exact measurableSet_Ioo.prod measurableSet_Ioo
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  -- On `proj ⁻¹' B`, `t Z ≥ τ`
  have hB_ge : ∀ Z, proj Z ∈ B → τ ≤ t Z := by
    intro Z hZ
    have h0 := hZ 0 (Set.mem_univ 0)
    have h1 := hZ 1 (Set.mem_univ 1)
    have h2 := hZ 2 (Set.mem_univ 2)
    simp only [↓reduceIte, h10, h20, Set.mem_prod, box1, box0, Set.mem_Ioo] at h0 h1 h2
    set X : Fin 3 → ℝ := fun r => (proj Z r).1
    set Y : Fin 3 → ℝ := fun r => (proj Z r).2
    have hXne : X ≠ 0 := fun h => by
      have hx := congrFun h 0
      simp only [Pi.zero_apply] at hx
      linarith [h0.1.1]
    have hYne : Y ≠ 0 := fun h => by
      have hy := congrFun h 0
      simp only [Pi.zero_apply] at hy
      linarith [h0.2.1]
    have hX2 : X ⬝ᵥ X ≤ X 0 ^ 2 * (1 + 2 * δ ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three]
      have hx1 : X 1 ^ 2 ≤ δ ^ 2 := by nlinarith only [h1.1.1, h1.1.2]
      have hx2 : X 2 ^ 2 ≤ δ ^ 2 := by nlinarith only [h2.1.1, h2.1.2]
      have hx0 : 1 ≤ X 0 ^ 2 := by nlinarith only [h0.1.1]
      nlinarith only [hx1, hx2, hx0, sq_nonneg δ]
    have hY2 : Y ⬝ᵥ Y ≤ Y 0 ^ 2 * (1 + 2 * δ ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three]
      have hy1 : Y 1 ^ 2 ≤ δ ^ 2 := by nlinarith only [h1.2.1, h1.2.2]
      have hy2 : Y 2 ^ 2 ≤ δ ^ 2 := by nlinarith only [h2.2.1, h2.2.2]
      have hy0 : 1 ≤ Y 0 ^ 2 := by nlinarith only [h0.2.1]
      nlinarith only [hy1, hy2, hy0, sq_nonneg δ]
    have hXY : X 0 * Y 0 - 2 * δ ^ 2 ≤ X ⬝ᵥ Y := by
      simp only [dotProduct, Fin.sum_univ_three]
      have h1' : -(δ ^ 2) ≤ X 1 * Y 1 := by nlinarith only [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
      have h2' : -(δ ^ 2) ≤ X 2 * Y 2 := by nlinarith only [h2.1.1, h2.1.2, h2.2.1, h2.2.2]
      linarith
    have hXpos : 0 < X ⬝ᵥ X := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith only [h0.1.1, sq_nonneg (X 1), sq_nonneg (X 2)]
    have hYpos : 0 < Y ⬝ᵥ Y := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith only [h0.2.1, sq_nonneg (Y 1), sq_nonneg (Y 2)]
    have ht_eq : t Z = (X ⬝ᵥ Y) / (Real.sqrt (X ⬝ᵥ X) * Real.sqrt (Y ⬝ᵥ Y)) := by
      exact prodRoundBloch_dotProduct_eq hS Z hXne hYne
    rw [ht_eq, le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hXpos) (Real.sqrt_pos.mpr hYpos))]
    have hden_le : Real.sqrt (X ⬝ᵥ X) * Real.sqrt (Y ⬝ᵥ Y) ≤ X 0 * Y 0 * (1 + 2 * δ ^ 2) := by
      have hsq : (Real.sqrt (X ⬝ᵥ X) * Real.sqrt (Y ⬝ᵥ Y)) ^ 2 ≤
          (X 0 * Y 0 * (1 + 2 * δ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hXpos.le, Real.sq_sqrt hYpos.le]
        exact (mul_le_mul hX2 hY2 hYpos.le (by positivity)).trans_eq (by ring)
      have hlhs : 0 ≤ Real.sqrt (X ⬝ᵥ X) * Real.sqrt (Y ⬝ᵥ Y) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hrhs : 0 ≤ X 0 * Y 0 * (1 + 2 * δ ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith [h0.1.1]) (by linarith [h0.2.1])) (by positivity)
      nlinarith only [hsq, hlhs, hrhs]
    have hxy1 : 1 ≤ X 0 * Y 0 := by nlinarith only [h0.1.1, h0.2.1]
    have hstep1 : τ * (Real.sqrt (X ⬝ᵥ X) * Real.sqrt (Y ⬝ᵥ Y)) ≤
        τ * (X 0 * Y 0 * (1 + 2 * δ ^ 2)) :=
      mul_le_mul_of_nonneg_left hden_le (by linarith [hτ_ge])
    have hstep2 : τ * (X 0 * Y 0 * (1 + 2 * δ ^ 2)) ≤ X 0 * Y 0 - 2 * δ ^ 2 := by
      rw [hδ2]
      have hcoef : (1 - τ) / 2 ≤ 1 - τ - τ * ((1 - τ) / 2) := by nlinarith only [hτ_lt]
      have hmul : 1 * ((1 - τ) / 2) ≤ (X 0 * Y 0) * (1 - τ - τ * ((1 - τ) / 2)) :=
        mul_le_mul hxy1 hcoef (by linarith [hτ_lt]) (by linarith [hxy1])
      linarith
    exact hstep1.trans (hstep2.trans hXY)
  -- `stdGaussianMat (Fin 2) (proj ⁻¹' B) > 0`
  have hB_pos : 0 < stdGaussianMat (Fin 2) (proj ⁻¹' B) := by
    have hproj_map : (stdGaussianMat (Fin 2)).map proj =
        Measure.pi (fun _ : Fin 3 => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have hsf : ∀ r : Fin 3,
          SigmaFinite ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map proj1) :=
        fun _ => by rw [hproj1_map]; infer_instance
      have h := MeasureTheory.Measure.pi_map_pi
        (μ := fun _ : Fin 3 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
        (f := fun _ => proj1) (fun _ => hproj1_meas.aemeasurable)
      simpa [stdGaussianMat_eq_pi, proj, hproj1_map] using h
    rw [← Measure.map_apply hproj_meas hB_meas, hproj_map, Measure.pi_pi]
    have hgauss_Ioo : ∀ {a b : ℝ}, a < b → 0 < gaussianReal 0 1 (Set.Ioo a b) := fun {a b} hab => by
      rw [ProbabilityTheory.gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
      have hpos_ae : ∀ x ∈ Set.Ioo a b, 0 < gaussianPDF 0 1 x := fun x _ => by
        rw [ProbabilityTheory.gaussianPDF_def, ENNReal.ofReal_pos,
          ProbabilityTheory.gaussianPDFReal_def]
        positivity
      exact (MeasureTheory.setLIntegral_pos_iff (by fun_prop)).mpr
        (by
          have hvol : 0 < volume (Set.Ioo a b) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
          refine lt_of_lt_of_le hvol (measure_mono fun x hx => ?_)
          exact ⟨(hpos_ae x hx).ne', hx⟩)
    rw [Fin.prod_univ_three]
    simp only [↓reduceIte, h10, h20, Measure.prod_prod]
    have h12 : gaussianReal 0 1 box1 ≠ 0 := (hgauss_Ioo (by norm_num : (1 : ℝ) < 2)).ne'
    have hdd : gaussianReal 0 1 box0 ≠ 0 := (hgauss_Ioo (by linarith : -δ < δ)).ne'
    exact ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.mul_pos h12 h12).ne' (ENNReal.mul_pos hdd hdd).ne').ne'
      (ENNReal.mul_pos hdd hdd).ne'
  -- Integrability & positivity of `∫ (if τ ≤ t Z then t Z else 0)`
  have hA_meas : MeasurableSet {Z | τ ≤ t Z} :=
    measurableSet_le measurable_const (measurable_prodRoundBloch_dotProduct hS 0 1)
  have hf_int : Integrable (fun Z => if τ ≤ t Z then t Z else 0) (stdGaussianMat (Fin 2)) :=
    (integrable_prodRoundBloch_dotProduct hS 0 1).indicator hA_meas |>.congr
      (Filter.Eventually.of_forall fun Z => by simp [Set.indicator, t])
  have hf_nn : ∀ Z, 0 ≤ (if τ ≤ t Z then t Z else 0) := fun Z => by
    split_ifs with h
    · linarith
    · exact le_rfl
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
  refine lt_of_lt_of_le hB_pos (measure_mono fun Z hZ => ?_)
  have hge := hB_ge Z hZ
  simp only [Function.mem_support, ite_eq_left hge]
  linarith

end SourceCounterexamples

section NonVacuity

/-- Non-degenerate joint non-vacuity witness on `P_3` (the motivating 3-vertex path graph of §3):
all hypotheses of `lem_qmc_energy_by_edge`, `lem_qmc_energy_by_edge_all`, `lem_minimax_reduction`,
`integral_prodRoundBloch_dotProduct`, and `thm_qmc_improved` (at the unconditionally proved
`d = 1 / 2`) hold simultaneously on a connected graph with strictly positive weights and
`λ_max > 0`. -/
theorem witness_P3_nonvacuity :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (w : Sym2 (Fin 3) → ℝ),
      (∀ e ∈ G.edgeFinset, 0 < w e) ∧
      G.edgeFinset.card = 2 ∧
      0 < maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ∧
      StrengthenedMonogamyHypothesis (1 / 2) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun _ _ h => by tauto⟩
      loopless := ⟨fun i h => by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  let instDec : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))
  let w : Sym2 (Fin 3) → ℝ := fun _ => 1
  refine ⟨G, instDec, w, fun _ _ => zero_lt_one, ?_, ?_, strengthenedMonogamyHypothesis_half⟩
  · have hE : G.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by decide
    rw [hE]; decide
  · have hM := matchState_isDensityMatrix G ∅ (isMatchingSet_empty G)
    have hen := matchState_energy G w ∅ (isMatchingSet_empty G)
    have hE : G.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by decide
    have hW : totalWeight G w = 2 := by
      rw [totalWeight_eq_sum]
      simp [w, hE]
    rw [Finset.sum_empty, hW] at hen
    have hle := re_trace_mul_le_maxEigenvalue (qmcHamiltonian_isHermitian G w) hM
    linarith

end NonVacuity

end Papers.arxiv_2504_15276
