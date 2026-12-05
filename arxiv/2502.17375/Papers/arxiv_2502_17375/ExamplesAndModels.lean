module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17375.ConservationCone
public import Papers.arxiv_2502_17375.Defs
public import Papers.arxiv_2502_17375.DetailedBalance
public import Papers.arxiv_2502_17375.ResponseHierarchy
public import Papers.arxiv_2502_17375.SignallingConvergence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Examples of Response and Adaptation, and Classical Biological Models

Formalizes Examples 3.1, 3.2, and 3.4 of Section 3 and the mathematical claims for the three
biological adaptation models of Section 4 (Segel--Goldbeter--Devreotes--Knox and Walz--Caplan,
Barkai--Leibler, and Ferrell) from Franco and Velázquez (`arXiv:2502.17375v1`).

## Main declarations

- `Papers.arxiv_2502_17375.nonResponseExample`, `nonResponseExample_satisfiesDetailedBalance`,
  `nonResponseExample_connected`, `nonResponseExample_no_response`,
  `nonResponseExample_not_satisfiesAdaptation`: Example 3.1, a
  connected detailed-balanced network whose product `(4)` remains constant at `1` for every signal.
- `Papers.arxiv_2502_17375.genericResponseExample`, `genericResponseExample_isEnergy`,
  `genericResponseExample_connected`, `genericResponseExample_responseCoeff_two`,
  `genericResponseExample_responseCoeff_ne_zero_iff`, `genericResponseExample_exists_response`,
  `genericResponseExample_exists_conservation_signal_ne_zero`: Example 3.2, exact leading
  response coefficient $(1/6)\, e^{E(0)} K_1 K_2 e^{-E(2)} (e^{-E(2)} - e^{-E(1)})$,
  fine-tuning locus $E(1) = E(2)$, and signal conservation law.
- `Papers.arxiv_2502_17375.nonMConnectedExample`, `nonMConnectedExample_isClosed`,
  `nonMConnectedExample_mem_conservationSpace_iff`, `nonMConnectedExample_not_areMConnected`,
  `nonMConnectedExample_responseCoeff_one`, `nonMConnectedExample_tendsto_equilibrium`,
  `nonMConnectedExample_satisfiesAdaptation`: Example 3.4, unconditional closed adaptation when
  $\mathcal{M}$-connectivity fails.
- `Papers.arxiv_2502_17375.segelNetwork`, `segelNetwork_mem_conservationSpace_iff`,
  `segelNetwork_isConservative`, `segelNetwork_isGraphMConnected`,
  `segelNetwork_not_isPairwiseMConnected`, `segelCycleSpace_eq`, `segelCompletionOne`,
  `segelCompletionOne_cycleSpace_eq`, `segelCompletionTwo`,
  `segelCompletionTwo_linearIndependent_reducedReactions`: Section 4.1 Segel and Walz--Caplan
  networks, $\mathcal{M}$-connectivity, and cycle spaces.
- `Papers.arxiv_2502_17375.barkaiLeibler_steadyState`, `barkaiLeibler_qssa_algebra`,
  `barkaiLeibler_qssa_limit`: Section 4.2 linear Barkai--Leibler steady state and enzymatic QSSA
  reduction.
- `Papers.arxiv_2502_17375.ferrellCompletion`,
  `ferrellCompletion_linearIndependent_reducedReactions`,
  `ferrellCompletion_satisfiesDetailedBalance`, `ferrellCompletion_isConservative`,
  `ferrellCompletion_isClosed`, `erratum_ferrell_conserved_vector_check`: Section 4.3 Ferrell
  closed completion and verification that the printed 9-entry vector fails conservation.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 3.2, Example 3.1 (`\label{ex1:nonresponse}`, lines 572--599): `nonResponseExample`.
  - Section 3.2, Example 3.2 (lines 854--889): `genericResponseExample`.
  - Section 3.4, Example 3.4 (lines 935--947): `nonMConnectedExample`.
  - Section 4.1 (lines 1103--1138): `segelNetwork`, `segelCompletionOne`, `segelCompletionTwo`.
  - Section 4.2 (lines 1139--1202): `barkaiLeibler_steadyState`, `barkaiLeibler_qssa_algebra`,
    `barkaiLeibler_qssa_limit`.
  - Section 4.3 (lines 1203--1237): `ferrellCompletion`, `erratum_ferrell_conserved_vector_check`.

## Formalization Notes

- Example 3.2 (line 886) prints the leading coefficient of $\varphi_4(t)$ with factor $1/2$ and
  omits $t^3$; integrating $t^2 \mapsto t^3/3$ gives the exact factor $1/6$ proved in
  `genericResponseExample_responseCoeff_two`.
- Section 4.1 (line 1123) states that the Segel network is $\mathcal{M}$-connected; it is graph
  $\mathcal{M}$-connected (`segelNetwork_isGraphMConnected`) but fails pairwise
  $\mathcal{M}$-connectivity (`segelNetwork_not_isPairwiseMConnected`).
- Section 4.3 (line 1236) prints a 9-entry vector $(1,3,2,2,3,5,4,1,4)$ for the 10-species
  completion (4.5), violating $m_1 + m_2 = m_3$ (`erratum_ferrell_conserved_vector_check`); the
  positive conservation law $(1,1,2,2,1,3,1,2,1,2)$ establishes `ferrellCompletion_isClosed`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2502_17375

/-! ## Private Helpers for Bidirectional Reaction Families -/

private def bidirReactions {N M : ℕ} (R : Fin M → Fin N → ℤ) : Finset (Fin N → ℤ) :=
  Finset.univ.image R ∪ Finset.univ.image (fun k ↦ -R k)

private lemma mem_bidirReactions {N M : ℕ} {R : Fin M → Fin N → ℤ} {r : Fin N → ℤ} :
    r ∈ bidirReactions R ↔ (∃ k : Fin M, R k = r) ∨ (∃ k : Fin M, -R k = r) := by
  simp [bidirReactions]

private def mkBidirSystem {N M : ℕ} [NeZero M] (R : Fin M → Fin N → ℤ) (K : (Fin N → ℤ) → ℝ)
    (hne0 : ∀ k : Fin M, R k ≠ 0) (hact : ∀ i : Fin N, ∃ k : Fin M, R k i ≠ 0)
    (hK : ∀ r ∈ bidirReactions R, 0 < K r) : KineticSystem N where
  reactions := bidirReactions R
  rate := K
  reactions_nonempty := ⟨R 0, mem_bidirReactions.mpr (Or.inl ⟨0, rfl⟩)⟩
  ne_zero_of_mem r hr := by
    rcases mem_bidirReactions.mp hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hne0 k
    · exact neg_ne_zero.mpr (hne0 k)
  species_active i :=
    let ⟨k, hk⟩ := hact i
    ⟨R k, mem_bidirReactions.mpr (Or.inl ⟨k, rfl⟩), hk⟩
  rate_pos := hK

private lemma initialSet_min_lt_finalSet_min {N : ℕ} {R : Fin N → ℤ} (i₀ : Fin N)
    (hi₀ : R i₀ < 0) (hgt : ∀ j : Fin N, 0 < R j → i₀ < j) :
    (initialSet R).min < (finalSet R).min := by
  have hi₀_mem : i₀ ∈ initialSet R := mem_initialSet.mpr hi₀
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty ⟨i₀, hi₀_mem⟩
  have hale : a ≤ i₀ := Finset.min_le_of_eq hi₀_mem ha
  rw [ha]
  cases hf : (finalSet R).min with
  | top => exact WithTop.coe_lt_top a
  | coe b =>
    exact WithTop.coe_lt_coe.mpr
      (lt_of_le_of_lt hale (hgt b (mem_finalSet.mp (Finset.mem_of_min hf))))

private lemma isBidirectional_of_bidir {N M : ℕ} {S : KineticSystem N} {R : Fin M → Fin N → ℤ}
    (hS : S.reactions = bidirReactions R) : S.IsBidirectional := by
  rw [S.isBidirectional_def]
  intro r hr
  rw [hS, mem_bidirReactions] at hr ⊢
  rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inl ⟨k, (neg_neg (R k)).symm⟩

private lemma reducedReactions_eq_of_bidir {N M : ℕ} {S : KineticSystem N} {R : Fin M → Fin N → ℤ}
    (hS : S.reactions = bidirReactions R)
    (hori : ∀ k : Fin M, (initialSet (R k)).min < (finalSet (R k)).min) :
    S.reducedReactions = Finset.univ.image R := by
  have hbi := S.isBidirectional_def.mp (isBidirectional_of_bidir hS)
  ext r
  rw [S.mem_reducedReactions_iff, Finset.mem_image]
  constructor
  · rintro ⟨hr, hcond⟩
    have hr' := hr
    rw [hS, mem_bidirReactions] at hr'
    rcases hr' with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, Finset.mem_univ k, rfl⟩
    · exfalso
      rcases hcond with hnot | hlt
      · exact hnot (hbi (-R k) hr)
      · rw [initialSet_neg, finalSet_neg] at hlt
        exact lt_asymm (hori k) hlt
  · rintro ⟨k, _, rfl⟩
    exact ⟨by rw [hS, mem_bidirReactions]; exact Or.inl ⟨k, rfl⟩, Or.inr (hori k)⟩

private lemma mem_conservationSpace_iff_of_bidir {N M : ℕ} {S : KineticSystem N}
    {R : Fin M → Fin N → ℤ} (hS : S.reactions = bidirReactions R) (m : Fin N → ℝ) :
    m ∈ S.conservationSpace ↔ ∀ k : Fin M, m ⬝ᵥ (fun i ↦ (R k i : ℝ)) = 0 := by
  rw [S.mem_conservationSpace_iff]
  constructor
  · intro hm k
    exact hm (R k) (by rw [hS, mem_bidirReactions]; exact Or.inl ⟨k, rfl⟩)
  · intro hm r hr
    rw [hS, mem_bidirReactions] at hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hm k
    · have hk := hm k
      simp only [dotProduct, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
        neg_eq_zero]
      exact hk

private lemma isEnergy_iff_of_bidir {N M : ℕ} {S : KineticSystem N} {R : Fin M → Fin N → ℤ}
    (hS : S.reactions = bidirReactions R)
    (hori : ∀ k : Fin M, (initialSet (R k)).min < (finalSet (R k)).min) (E : Fin N → ℝ) :
    S.IsEnergy E ↔
      ∀ k : Fin M, S.rate (-R k) = S.rate (R k) * Real.exp (∑ i : Fin N, (R k i : ℝ) * E i) := by
  rw [S.isEnergy_iff_rate_eq (isBidirectional_of_bidir hS), reducedReactions_eq_of_bidir hS hori]
  simp

private lemma nonempty_initial_final_of_bidir {N M : ℕ} {S : KineticSystem N}
    {R : Fin M → Fin N → ℤ} (hS : S.reactions = bidirReactions R)
    (hne : ∀ k : Fin M, (initialSet (R k)).Nonempty ∧ (finalSet (R k)).Nonempty) :
    ∀ r ∈ S.reactions, (initialSet r).Nonempty ∧ (finalSet r).Nonempty := by
  intro r hr
  rw [hS, mem_bidirReactions] at hr
  rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hne k
  · rw [initialSet_neg, finalSet_neg]; exact ⟨(hne k).2, (hne k).1⟩

private lemma networkGraph_adj_iff_of_bidir {N M : ℕ} {S : KineticSystem N}
    {R : Fin M → Fin N → ℤ} (hS : S.reactions = bidirReactions R) (i j : Fin N) :
    S.networkGraph.Adj i j ↔ i ≠ j ∧ ∃ k : Fin M, R k i * R k j ≠ 0 := by
  rw [S.networkGraph_adj_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, hr, hmul⟩
    rw [hS, mem_bidirReactions] at hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, hmul⟩
    · exact ⟨k, by simpa using hmul⟩
  · rintro ⟨k, hmul⟩
    exact ⟨R k, by rw [hS, mem_bidirReactions]; exact Or.inl ⟨k, rfl⟩, hmul⟩

private lemma drift_eq_sum_of_bidir {N M : ℕ} {S : KineticSystem N} {R : Fin M → Fin N → ℤ}
    (hS : S.reactions = bidirReactions R)
    (hori : ∀ k : Fin M, (initialSet (R k)).min < (finalSet (R k)).min)
    (hinj : Function.Injective R) (n : Fin N → ℝ) (i : Fin N) :
    S.drift n i = ∑ k : Fin M, (R k i : ℝ) * S.reactionFlux (R k) n := by
  rw [← S.fluxDrift_eq_drift (isBidirectional_of_bidir hS), S.fluxDrift_apply,
    reducedReactions_eq_of_bidir hS hori, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

private lemma linearizationMatrix_eq_sum_of_bidir {N M : ℕ} {S : KineticSystem N}
    {R : Fin M → Fin N → ℤ} (hS : S.reactions = bidirReactions R)
    (hori : ∀ k : Fin M, (initialSet (R k)).min < (finalSet (R k)).min)
    (hinj : Function.Injective R) (E : Fin N → ℝ) (l j : Fin N) :
    S.linearizationMatrix E l j = -Real.exp (E l) *
      ∑ k : Fin M,
        (R k j : ℝ) * (R k l : ℝ) * S.rate (R k) * KineticSystem.energyWeight (R k) E := by
  rw [S.linearizationMatrix_def, reducedReactions_eq_of_bidir hS hori,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

private lemma linearIndependent_reducedReactions_of_bidir {N M : ℕ} {S : KineticSystem N}
    {R : Fin M → Fin N → ℤ} (hS : S.reactions = bidirReactions R)
    (hori : ∀ k : Fin M, (initialSet (R k)).min < (finalSet (R k)).min)
    (hli : LinearIndependent ℝ (fun (k : Fin M) (i : Fin N) ↦ (R k i : ℝ))) :
    LinearIndependent ℝ (fun (r : S.reducedReactions) (i : Fin N) ↦ (r.1 i : ℝ)) := by
  have hred := reducedReactions_eq_of_bidir hS hori
  have hmem : ∀ r : S.reducedReactions, ∃ k : Fin M, R k = r.1 := fun r ↦ by
    have hr : r.1 ∈ Finset.univ.image R := hred ▸ r.2
    rcases Finset.mem_image.mp hr with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  let g : S.reducedReactions → Fin M := fun r ↦ Classical.choose (hmem r)
  have hg : ∀ r : S.reducedReactions, R (g r) = r.1 := fun r ↦ Classical.choose_spec (hmem r)
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ Subtype.ext (by rw [← hg r₁, ← hg r₂, h])
  have hcomp : (fun (r : S.reducedReactions) (i : Fin N) ↦ (r.1 i : ℝ)) =
      (fun (k : Fin M) (i : Fin N) ↦ (R k i : ℝ)) ∘ g := by
    ext r i; simp [hg r]
  rw [hcomp]
  exact hli.comp g hg_inj

/-! ## Section 1: Example 3.1 — Connected Detailed-Balanced System with No Response -/

private def nonResponseGen : Fin 3 → Fin 4 → ℤ
  | 0 => ![-1, 1, 0, 0]
  | 1 => ![-1, 0, 1, 0]
  | 2 => ![0, -1, 1, 1]

private def nonResponseRate (α : ℝ) (R : Fin 4 → ℤ) : ℝ :=
  if R = ![1, -1, 0, 0] ∨ R = ![1, 0, -1, 0] then α else 1

private lemma nonResponseRate_eval (α : ℝ) :
    nonResponseRate α (nonResponseGen 0) = 1 ∧ nonResponseRate α (-nonResponseGen 0) = α ∧
    nonResponseRate α (nonResponseGen 1) = 1 ∧ nonResponseRate α (-nonResponseGen 1) = α ∧
    nonResponseRate α (nonResponseGen 2) = 1 ∧ nonResponseRate α (-nonResponseGen 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [nonResponseRate]
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide)]

/-- Explicit 4-species kinetic system $(1) \leftrightarrows (2)$, $(1) \leftrightarrows (3)$,
$(2) \leftrightarrows (3) + (4)$ with reverse rates $\alpha > 0$ on $(2) \to (1)$ and
$(3) \to (1)$ and unit rates on all other reactions. -/
def nonResponseExample (α : ℝ) (hα : 0 < α) : KineticSystem 4 :=
  mkBidirSystem nonResponseGen (nonResponseRate α) (by decide) (by decide) fun R _ ↦ by
    dsimp [nonResponseRate]; split_ifs <;> linarith

private lemma nonResponseGen_ori :
    ∀ k : Fin 3, (initialSet (nonResponseGen k)).min < (finalSet (nonResponseGen k)).min
  | 0 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
  | 1 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
  | 2 => initialSet_min_lt_finalSet_min 1 (by decide) (by decide)

private lemma nonResponseGen_inj : Function.Injective nonResponseGen := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

/-- The 4-species system `nonResponseExample α hα` satisfies detailed balance for every
$\alpha > 0$. -/
theorem nonResponseExample_satisfiesDetailedBalance (α : ℝ) (hα : 0 < α) :
    (nonResponseExample α hα).SatisfiesDetailedBalance := by
  refine (nonResponseExample α hα).satisfiesDetailedBalance_of_isEnergy
    (isBidirectional_of_bidir (R := nonResponseGen) rfl) (E := ![-Real.log α, 0, 0, 0]) ?_
  rw [isEnergy_iff_of_bidir (R := nonResponseGen) rfl nonResponseGen_ori]
  obtain ⟨hr0, hnr0, hr1, hnr1, hr2, hnr2⟩ := nonResponseRate_eval α
  intro k
  match k with
  | 0 =>
    change nonResponseRate α (-nonResponseGen 0) = nonResponseRate α (nonResponseGen 0) * _
    rw [hnr0, hr0, one_mul, Fin.sum_univ_four]; simp [nonResponseGen, Real.exp_log hα]
  | 1 =>
    change nonResponseRate α (-nonResponseGen 1) = nonResponseRate α (nonResponseGen 1) * _
    rw [hnr1, hr1, one_mul, Fin.sum_univ_four]; simp [nonResponseGen, Real.exp_log hα]
  | 2 =>
    change nonResponseRate α (-nonResponseGen 2) = nonResponseRate α (nonResponseGen 2) * _
    rw [hnr2, hr2, one_mul, Fin.sum_univ_four]; simp [nonResponseGen]

/-- The species interaction graph of `nonResponseExample α hα` is connected. -/
theorem nonResponseExample_connected (α : ℝ) (hα : 0 < α) :
    (nonResponseExample α hα).networkGraph.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have hreach1 : ∀ k : Fin 4, (nonResponseExample α hα).networkGraph.Reachable 1 k
    | 0 => SimpleGraph.Adj.reachable
        ((networkGraph_adj_iff_of_bidir (R := nonResponseGen) rfl 1 0).mpr
          ⟨by decide, 0, by decide⟩)
    | 1 => SimpleGraph.Reachable.refl 1
    | 2 => SimpleGraph.Adj.reachable
        ((networkGraph_adj_iff_of_bidir (R := nonResponseGen) rfl 1 2).mpr
          ⟨by decide, 2, by decide⟩)
    | 3 => SimpleGraph.Adj.reachable
        ((networkGraph_adj_iff_of_bidir (R := nonResponseGen) rfl 1 3).mpr
          ⟨by decide, 2, by decide⟩)
  exact (hreach1 i).symm.trans (hreach1 j)

private lemma nonResponseExample_drift (α : ℝ) (hα : 0 < α) (n : Fin 4 → ℝ) :
    (nonResponseExample α hα).drift n 1 = n 0 - (α + 1) * n 1 + n 2 * n 3 ∧
    (nonResponseExample α hα).drift n 2 = n 0 - α * n 2 + n 1 - n 2 * n 3 ∧
    (nonResponseExample α hα).drift n 3 = n 1 - n 2 * n 3 := by
  obtain ⟨hr0, hnr0, hr1, hnr1, hr2, hnr2⟩ := nonResponseRate_eval α
  have hflux0 : (nonResponseExample α hα).reactionFlux (nonResponseGen 0) n = n 0 - α * n 1 := by
    rw [KineticSystem.reactionFlux_def, reactantMonomial_eq_prod_univ, productMonomial_eq_prod_univ]
    change nonResponseRate α (nonResponseGen 0) * _ - nonResponseRate α (-nonResponseGen 0) * _ = _
    rw [hr0, hnr0, Fin.prod_univ_four, Fin.prod_univ_four]; simp [nonResponseGen]
  have hflux1 : (nonResponseExample α hα).reactionFlux (nonResponseGen 1) n = n 0 - α * n 2 := by
    rw [KineticSystem.reactionFlux_def, reactantMonomial_eq_prod_univ, productMonomial_eq_prod_univ]
    change nonResponseRate α (nonResponseGen 1) * _ - nonResponseRate α (-nonResponseGen 1) * _ = _
    rw [hr1, hnr1, Fin.prod_univ_four, Fin.prod_univ_four]; simp [nonResponseGen]
  have hflux2 : (nonResponseExample α hα).reactionFlux (nonResponseGen 2) n = n 1 - n 2 * n 3 := by
    rw [KineticSystem.reactionFlux_def, reactantMonomial_eq_prod_univ, productMonomial_eq_prod_univ]
    change nonResponseRate α (nonResponseGen 2) * _ - nonResponseRate α (-nonResponseGen 2) * _ = _
    rw [hr2, hnr2, Fin.prod_univ_four, Fin.prod_univ_four]; simp [nonResponseGen]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [drift_eq_sum_of_bidir (R := nonResponseGen) rfl nonResponseGen_ori nonResponseGen_inj,
      Fin.sum_univ_three, hflux0, hflux1, hflux2]
    simp only [nonResponseGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_one,
      Int.cast_zero]
    ring

/-- For every signal `f` (`IsSignal f`) and every signalling solution `n` of
`nonResponseExample α hα` starting at $(f(0), f(0)/\alpha, f(0)/\alpha, 1)$, coordinate `3`
remains identically equal to `1` and $n_t(1) = n_t(2)$ for all $t \ge 0$. -/
theorem nonResponseExample_no_response (α : ℝ) (hα : 0 < α) {f : ℝ → ℝ} (hf : IsSignal f)
    {n : ℝ → Fin 4 → ℝ} (hn : (nonResponseExample α hα).IsSignallingSolution f n)
    (hn0 : n 0 = ![f 0, f 0 / α, f 0 / α, 1]) :
    ∀ t ≥ 0, n t 3 = 1 ∧ n t 1 = n t 2 := by
  let fExt : ℝ → ℝ := fun s ↦ f (max s 0)
  have hfExt_cont : Continuous fExt :=
    hf.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hfExt_eq : ∀ {t : ℝ}, 0 ≤ t → fExt t = f t := fun ht ↦ by simp [fExt, max_eq_left ht]
  let h : ℝ → ℝ := fun s ↦ Real.exp (α * s) * fExt s
  have hh_cont : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hfExt_cont
  let y : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * (f 0 / α + ∫ s in (0 : ℝ)..t, h s)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (fExt t - α * y t) t := fun t ↦ by
    have hI : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, h s) (h t) t :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
        (hh_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hh_cont.continuousAt
    have hE : HasDerivAt (fun τ ↦ Real.exp (-α * τ)) (-α * Real.exp (-α * t)) t := by
      have h1 : HasDerivAt (fun τ ↦ -α * τ) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      convert h1.exp using 1; ring
    convert hE.fun_mul (hI.const_add (f 0 / α)) using 1
    dsimp only [y, h]
    have hexp : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
    calc fExt t - α * (Real.exp (-α * t) * (f 0 / α + ∫ s in (0 : ℝ)..t, Real.exp (α * s) * fExt s))
        = -α * Real.exp (-α * t) * (f 0 / α + ∫ s in (0 : ℝ)..t, Real.exp (α * s) * fExt s) +
            (Real.exp (-α * t) * Real.exp (α * t)) * fExt t := by rw [hexp]; ring
      _ = _ := by ring
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  let nTilde : ℝ → Fin 4 → ℝ := fun t ↦ ![f t, y t, y t, 1]
  have hnTilde_sol : (nonResponseExample α hα).IsSignallingSolution f nTilde := by
    rw [KineticSystem.isSignallingSolution_def]
    refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun _ _ ↦ rfl, fun i hi t ht ↦ ?_⟩
    · match i with
      | 0 => simpa [nTilde] using hf.continuousOn
      | 1 => simpa [nTilde] using hy_cont.continuousOn
      | 2 => simpa [nTilde] using hy_cont.continuousOn
      | 3 => simpa [nTilde] using continuousOn_const
    · obtain ⟨hd1, hd2, hd3⟩ := nonResponseExample_drift α hα (nTilde t)
      match i with
      | 0 => exact absurd rfl hi
      | 1 =>
        rw [hd1]; simp only [nTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [show f t - (α + 1) * y t + y t * 1 = fExt t - α * y t by rw [hfExt_eq ht]; ring]
        exact (hy_deriv t).hasDerivWithinAt
      | 2 =>
        rw [hd2]; simp only [nTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [show f t - α * y t + y t - y t * 1 = fExt t - α * y t by rw [hfExt_eq ht]; ring]
        exact (hy_deriv t).hasDerivWithinAt
      | 3 =>
        rw [hd3]
        have h0 : nTilde t 1 - nTilde t 2 * nTilde t 3 = 0 := by simp [nTilde]
        rw [h0]
        simpa [nTilde] using hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)
  have hnTilde0 : n 0 = nTilde 0 := by
    rw [hn0]; ext i; fin_cases i <;> simp [nTilde, y]
  intro t ht
  rw [(nonResponseExample α hα).signalling_solution_unique hn hnTilde_sol hnTilde0 ht]
  simp [nTilde]

/-- For every energy `E₀`, signal `f`, and trajectory `n`, the connected detailed-balanced network
`nonResponseExample α hα` fails `SatisfiesAdaptation` for product `3 : Fin 4`. -/
theorem nonResponseExample_not_satisfiesAdaptation (α : ℝ) (hα : 0 < α) (f : ℝ → ℝ)
    (E₀ : Fin 4 → ℝ) (n : ℝ → Fin 4 → ℝ) :
    ¬ (nonResponseExample α hα).SatisfiesAdaptation f E₀ n 3 := by
  intro hadapt
  rw [KineticSystem.satisfiesAdaptation_def] at hadapt
  rcases hadapt with ⟨_, hE₀, hf, hf0, hn0, hn, _, t, ht, hne⟩
  rw [isEnergy_iff_of_bidir (R := nonResponseGen) rfl nonResponseGen_ori] at hE₀
  obtain ⟨hr0, hnr0, hr1, hnr1, hr2, hnr2⟩ := nonResponseRate_eval α
  have heq0 : α = Real.exp (-E₀ 0 + E₀ 1) := by
    have h := hE₀ 0
    change nonResponseRate α (-nonResponseGen 0) = nonResponseRate α (nonResponseGen 0) * _ at h
    rw [hnr0, hr0, one_mul, Fin.sum_univ_four] at h
    rw [h]; congr 1; simp [nonResponseGen]
  have heq1 : α = Real.exp (-E₀ 0 + E₀ 2) := by
    have h := hE₀ 1
    change nonResponseRate α (-nonResponseGen 1) = nonResponseRate α (nonResponseGen 1) * _ at h
    rw [hnr1, hr1, one_mul, Fin.sum_univ_four] at h
    rw [h]; congr 1; simp [nonResponseGen]
  have heq2 : (1 : ℝ) = Real.exp (-E₀ 1 + E₀ 2 + E₀ 3) := by
    have h := hE₀ 2
    change nonResponseRate α (-nonResponseGen 2) = nonResponseRate α (nonResponseGen 2) * _ at h
    rw [hnr2, hr2, one_mul, Fin.sum_univ_four] at h
    rw [h]; congr 1; simp [nonResponseGen]
  have hE12 : E₀ 1 = E₀ 2 := by linarith [Real.exp_injective (heq0.symm.trans heq1)]
  have hE3 : E₀ 3 = 0 := by
    linarith [Real.exp_injective ((Real.exp_zero.trans heq2) : Real.exp 0 = _)]
  have hinit : n 0 = ![f 0, f 0 / α, f 0 / α, 1] := by
    rw [hn0]; ext i
    match i with
    | 0 => simp [hf0]
    | 1 => simp only [Matrix.cons_val_one, hf0, heq0, ← Real.exp_sub]; congr 1; ring
    | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hf0, heq1,
             ← Real.exp_sub]; congr 1; ring
    | 3 => simp [hE3]
  have hconst := (nonResponseExample_no_response α hα hf hn hinit t ht.le).1
  rw [hE3, neg_zero, Real.exp_zero] at hne
  exact hne hconst

/-! ## Generic Response and Fine-Tuning Locus $E(1) = E(2)$ -/

private def genericResponseGen : Fin 2 → Fin 4 → ℤ
  | 0 => ![-1, 1, 1, 0]
  | 1 => ![0, -1, 1, 1]

private noncomputable def genericResponseRate (K₁ K₂ : ℝ) (E : Fin 4 → ℝ) (R : Fin 4 → ℤ) : ℝ :=
  if R = ![1, -1, -1, 0] then K₁
  else if R = ![-1, 1, 1, 0] then K₁ * Real.exp (E 0 - E 1 - E 2)
  else if R = ![0, 1, -1, -1] then K₂
  else if R = ![0, -1, 1, 1] then K₂ * Real.exp (E 1 - E 2 - E 3)
  else 1

/-- The 4-species closed detailed-balanced system $(1) \leftrightarrows (2)+(3)$,
$(2) \leftrightarrows (3)+(4)$ with $R_1 = (1,-1,-1,0)^T$, $R_2 = (0,1,-1,-1)^T$, rates
$K_{R_1} = K_1$, $K_{-R_1} = K_1 e^{E(0)-E(1)-E(2)}$, $K_{R_2} = K_2$, and
$K_{-R_2} = K_2 e^{E(1)-E(2)-E(3)}$. -/
noncomputable def genericResponseExample (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (E : Fin 4 → ℝ) : KineticSystem 4 :=
  mkBidirSystem genericResponseGen (genericResponseRate K₁ K₂ E) (by decide) (by decide) fun _ _ ↦
    by dsimp [genericResponseRate]; split_ifs <;> positivity

private lemma genericResponseGen_ori :
    ∀ k : Fin 2, (initialSet (genericResponseGen k)).min < (finalSet (genericResponseGen k)).min
  | 0 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
  | 1 => initialSet_min_lt_finalSet_min 1 (by decide) (by decide)

private lemma genericResponseGen_inj : Function.Injective genericResponseGen := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

private lemma genericResponseRate_eval (K₁ K₂ : ℝ) (E : Fin 4 → ℝ) :
    genericResponseRate K₁ K₂ E (genericResponseGen 0) = K₁ * Real.exp (E 0 - E 1 - E 2) ∧
    genericResponseRate K₁ K₂ E (-genericResponseGen 0) = K₁ ∧
    genericResponseRate K₁ K₂ E (genericResponseGen 1) = K₂ * Real.exp (E 1 - E 2 - E 3) ∧
    genericResponseRate K₁ K₂ E (-genericResponseGen 1) = K₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [genericResponseRate]
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

/-- The parameter vector `E` is an energy of `genericResponseExample K₁ K₂ hK₁ hK₂ E`. -/
theorem genericResponseExample_isEnergy (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (E : Fin 4 → ℝ) : (genericResponseExample K₁ K₂ hK₁ hK₂ E).IsEnergy E := by
  rw [isEnergy_iff_of_bidir (R := genericResponseGen) rfl genericResponseGen_ori]
  obtain ⟨hr0, hnr0, hr1, hnr1⟩ := genericResponseRate_eval K₁ K₂ E
  intro k
  match k with
  | 0 =>
    change genericResponseRate K₁ K₂ E (-genericResponseGen 0) =
      genericResponseRate K₁ K₂ E (genericResponseGen 0) * _
    rw [hnr0, hr0, mul_assoc, ← Real.exp_add]
    have h0 : E 0 - E 1 - E 2 + ∑ i : Fin 4, (genericResponseGen 0 i : ℝ) * E i = 0 := by
      simp [Fin.sum_univ_four, genericResponseGen]
    rw [h0, Real.exp_zero, mul_one]
  | 1 =>
    change genericResponseRate K₁ K₂ E (-genericResponseGen 1) =
      genericResponseRate K₁ K₂ E (genericResponseGen 1) * _
    rw [hnr1, hr1, mul_assoc, ← Real.exp_add]
    have h0 : E 1 - E 2 - E 3 + ∑ i : Fin 4, (genericResponseGen 1 i : ℝ) * E i = 0 := by
      simp [Fin.sum_univ_four, genericResponseGen]
    rw [h0, Real.exp_zero, mul_one]

/-- `genericResponseExample` satisfies detailed balance. -/
theorem genericResponseExample_satisfiesDetailedBalance (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (E : Fin 4 → ℝ) : (genericResponseExample K₁ K₂ hK₁ hK₂ E).SatisfiesDetailedBalance :=
  (genericResponseExample K₁ K₂ hK₁ hK₂ E).satisfiesDetailedBalance_of_isEnergy
    (isBidirectional_of_bidir (R := genericResponseGen) rfl)
    (genericResponseExample_isEnergy K₁ K₂ hK₁ hK₂ E)

/-- The species interaction graph of `genericResponseExample` is connected, with distance layers
$S_1 = \{1, 2\}$ and $S_2 = \{3\}$. -/
theorem genericResponseExample_connected (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (E : Fin 4 → ℝ) :
    (genericResponseExample K₁ K₂ hK₁ hK₂ E).networkGraph.Connected ∧
      (genericResponseExample K₁ K₂ hK₁ hK₂ E).distLayer 1 = {1, 2} ∧
      (genericResponseExample K₁ K₂ hK₁ hK₂ E).distLayer 2 = {3} := by
  let S := genericResponseExample K₁ K₂ hK₁ hK₂ E
  have hadj01 : S.networkGraph.Adj 0 1 :=
    (networkGraph_adj_iff_of_bidir (R := genericResponseGen) rfl 0 1).mpr ⟨by decide, 0, by decide⟩
  have hadj02 : S.networkGraph.Adj 0 2 :=
    (networkGraph_adj_iff_of_bidir (R := genericResponseGen) rfl 0 2).mpr ⟨by decide, 0, by decide⟩
  have hadj13 : S.networkGraph.Adj 1 3 :=
    (networkGraph_adj_iff_of_bidir (R := genericResponseGen) rfl 1 3).mpr ⟨by decide, 1, by decide⟩
  have hnot03 : ¬ S.networkGraph.Adj 0 3 := by
    rw [networkGraph_adj_iff_of_bidir (R := genericResponseGen) rfl]
    rintro ⟨_, k, hk⟩; fin_cases k <;> simp [genericResponseGen] at hk
  have hed1 : S.networkGraph.edist 0 1 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj01
  have hed2 : S.networkGraph.edist 0 2 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj02
  have hed3 : S.networkGraph.edist 0 3 = 2 := by
    have hle : S.networkGraph.edist 0 3 ≤ 2 :=
      SimpleGraph.edist_triangle.trans (by
        rw [hed1, SimpleGraph.edist_eq_one_iff_adj.mpr hadj13]; norm_num)
    have hne0 : S.networkGraph.edist 0 3 ≠ 0 := by rw [ne_eq, SimpleGraph.edist_eq_zero_iff]; decide
    have hne1 : S.networkGraph.edist 0 3 ≠ 1 := by
      rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]; exact hnot03
    cases hd : S.networkGraph.edist 0 3 with
    | top => rw [hd] at hle; simp at hle
    | coe d =>
      rw [hd] at hle hne0 hne1
      have h1 : d ≤ 2 := by exact_mod_cast hle
      have h2 : d ≠ 0 := fun h ↦ hne0 (by exact_mod_cast h)
      have h3 : d ≠ 1 := fun h ↦ hne1 (by exact_mod_cast h)
      exact_mod_cast (by omega : d = 2)
  refine ⟨⟨fun i j ↦ ?_⟩, ?_, ?_⟩
  · have hreach0 : ∀ k : Fin 4, S.networkGraph.Reachable 0 k
      | 0 => SimpleGraph.Reachable.refl 0
      | 1 => hadj01.reachable
      | 2 => hadj02.reachable
      | 3 => hadj01.reachable.trans hadj13.reachable
    exact (hreach0 i).symm.trans (hreach0 j)
  · ext i; rw [S.mem_distLayer_iff]; fin_cases i <;> simp [hed1, hed2, hed3]
  · ext i; rw [S.mem_distLayer_iff]; fin_cases i <;> simp [hed1, hed2, hed3]

/-- Exact leading response coefficient $c_{2, 3}(\mathcal{K}, E) = \frac{1}{6}
e^{E(0)} K_1 K_2 e^{-E(2)} (e^{-E(2)} - e^{-E(1)})$ for `genericResponseExample`. -/
theorem genericResponseExample_responseCoeff_two (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (E : Fin 4 → ℝ) :
    (genericResponseExample K₁ K₂ hK₁ hK₂ E).responseCoeff E 2 3 =
      (1 / 6) * Real.exp (E 0) * K₁ * K₂ * Real.exp (-E 2) *
        (Real.exp (-E 2) - Real.exp (-E 1)) := by
  let S := genericResponseExample K₁ K₂ hK₁ hK₂ E
  obtain ⟨hr0, _, hr1, _⟩ := genericResponseRate_eval K₁ K₂ E
  have hlayers := genericResponseExample_connected K₁ K₂ hK₁ hK₂ E
  have hw0 : S.rate (genericResponseGen 0) * KineticSystem.energyWeight (genericResponseGen 0) E =
      K₁ * Real.exp (-E 1 - E 2) := by
    change genericResponseRate K₁ K₂ E (genericResponseGen 0) * _ = _
    rw [hr0, KineticSystem.energyWeight_def, reactantMonomial_eq_prod_univ, Fin.prod_univ_four]
    simp only [genericResponseGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hw1 : S.rate (genericResponseGen 1) * KineticSystem.energyWeight (genericResponseGen 1) E =
      K₂ * Real.exp (-E 2 - E 3) := by
    change genericResponseRate K₁ K₂ E (genericResponseGen 1) * _ = _
    rw [hr1, KineticSystem.energyWeight_def, reactantMonomial_eq_prod_univ, Fin.prod_univ_four]
    simp only [genericResponseGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hA10 : S.linearizationMatrix E 1 0 = K₁ * Real.exp (-E 2) := by
    rw [linearizationMatrix_eq_sum_of_bidir (R := genericResponseGen) rfl genericResponseGen_ori
      genericResponseGen_inj, Fin.sum_univ_two, mul_assoc _ (S.rate _), hw0,
      mul_assoc _ (S.rate _), hw1]
    have hcoeff : ((genericResponseGen 0 0 : ℤ) : ℝ) * (genericResponseGen 0 1 : ℝ) = -1 ∧
        ((genericResponseGen 1 0 : ℤ) : ℝ) * (genericResponseGen 1 1 : ℝ) = 0 := by
      simp [genericResponseGen]
    rw [hcoeff.1, hcoeff.2, zero_mul, add_zero]
    rw [show -Real.exp (E 1) * (-1 * (K₁ * Real.exp (-E 1 - E 2))) =
      K₁ * (Real.exp (E 1) * Real.exp (-E 1 - E 2)) by ring, ← Real.exp_add]
    congr 2; ring
  have hA20 : S.linearizationMatrix E 2 0 = K₁ * Real.exp (-E 1) := by
    rw [linearizationMatrix_eq_sum_of_bidir (R := genericResponseGen) rfl genericResponseGen_ori
      genericResponseGen_inj, Fin.sum_univ_two, mul_assoc _ (S.rate _), hw0,
      mul_assoc _ (S.rate _), hw1]
    have hcoeff : ((genericResponseGen 0 0 : ℤ) : ℝ) * (genericResponseGen 0 2 : ℝ) = -1 ∧
        ((genericResponseGen 1 0 : ℤ) : ℝ) * (genericResponseGen 1 2 : ℝ) = 0 := by
      simp [genericResponseGen]
    rw [hcoeff.1, hcoeff.2, zero_mul, add_zero]
    rw [show -Real.exp (E 2) * (-1 * (K₁ * Real.exp (-E 1 - E 2))) =
      K₁ * (Real.exp (E 2) * Real.exp (-E 1 - E 2)) by ring, ← Real.exp_add]
    congr 2; ring
  have hA31 : S.linearizationMatrix E 3 1 = K₂ * Real.exp (-E 2) := by
    rw [linearizationMatrix_eq_sum_of_bidir (R := genericResponseGen) rfl genericResponseGen_ori
      genericResponseGen_inj, Fin.sum_univ_two, mul_assoc _ (S.rate _), hw0,
      mul_assoc _ (S.rate _), hw1]
    have hcoeff : ((genericResponseGen 0 1 : ℤ) : ℝ) * (genericResponseGen 0 3 : ℝ) = 0 ∧
        ((genericResponseGen 1 1 : ℤ) : ℝ) * (genericResponseGen 1 3 : ℝ) = -1 := by
      simp [genericResponseGen]
    rw [hcoeff.1, hcoeff.2, zero_mul, zero_add]
    rw [show -Real.exp (E 3) * (-1 * (K₂ * Real.exp (-E 2 - E 3))) =
      K₂ * (Real.exp (E 3) * Real.exp (-E 2 - E 3)) by ring, ← Real.exp_add]
    congr 2; ring
  have hA32 : S.linearizationMatrix E 3 2 = -(K₂ * Real.exp (-E 2)) := by
    rw [linearizationMatrix_eq_sum_of_bidir (R := genericResponseGen) rfl genericResponseGen_ori
      genericResponseGen_inj, Fin.sum_univ_two, mul_assoc _ (S.rate _), hw0,
      mul_assoc _ (S.rate _), hw1]
    have hcoeff : ((genericResponseGen 0 2 : ℤ) : ℝ) * (genericResponseGen 0 3 : ℝ) = 0 ∧
        ((genericResponseGen 1 2 : ℤ) : ℝ) * (genericResponseGen 1 3 : ℝ) = 1 := by
      simp [genericResponseGen]
    rw [hcoeff.1, hcoeff.2, zero_mul, zero_add]
    rw [show -Real.exp (E 3) * (1 * (K₂ * Real.exp (-E 2 - E 3))) =
      -(K₂ * (Real.exp (E 3) * Real.exp (-E 2 - E 3))) by ring, ← Real.exp_add]
    congr 3; ring
  change S.responseCoeff E 2 3 = _
  have hS1 : S.distLayer 1 = {1, 2} := hlayers.2.1
  simp only [S.responseCoeff_succ, hS1, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
    S.distLayer_zero, Finset.sum_singleton, S.responseCoeff_zero, hA10, hA20, hA31, hA32]
  norm_num; ring

/-- The leading response coefficient of species `3` in `genericResponseExample` is nonzero if
and only if $E(1) \neq E(2)$. -/
theorem genericResponseExample_responseCoeff_ne_zero_iff (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (E : Fin 4 → ℝ) :
    (genericResponseExample K₁ K₂ hK₁ hK₂ E).responseCoeff E 2 3 ≠ 0 ↔ E 1 ≠ E 2 := by
  rw [genericResponseExample_responseCoeff_two]
  have hpos : 0 < (1 / 6 : ℝ) * Real.exp (E 0) * K₁ * K₂ * Real.exp (-E 2) := by positivity
  rw [mul_ne_zero_iff, and_iff_right hpos.ne', sub_ne_zero, ne_eq, Real.exp_eq_exp, neg_inj,
    eq_comm]

/-- Whenever $E(1) \neq E(2)$, every admissible signal with $f(0) = e^{-E(0)}$ drives a transient
response in species `3` of `genericResponseExample`. -/
theorem genericResponseExample_exists_response (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {E : Fin 4 → ℝ} (hEne : E 1 ≠ E 2) {f : ℝ → ℝ} (hf : IsAdmissibleSignal f)
    (hf0 : f 0 = Real.exp (-E 0)) {n : ℝ → Fin 4 → ℝ}
    (hn : (genericResponseExample K₁ K₂ hK₁ hK₂ E).IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) :
    ∃ t > 0, n t 3 ≠ Real.exp (-E 3) := by
  let S := genericResponseExample K₁ K₂ hK₁ hK₂ E
  have hmem : (3 : Fin 4) ∈ S.distLayer 2 := by
    rw [(genericResponseExample_connected K₁ K₂ hK₁ hK₂ E).2.2]
    exact Finset.mem_singleton_self 3
  obtain ⟨t, ht, hne⟩ := S.exists_response_of_responseCoeff_ne_zero
    (genericResponseExample_satisfiesDetailedBalance K₁ K₂ hK₁ hK₂ E)
    (genericResponseExample_isEnergy K₁ K₂ hK₁ hK₂ E) hf hf0 hn hn0 hmem
    ((genericResponseExample_responseCoeff_ne_zero_iff K₁ K₂ hK₁ hK₂ E).mpr hEne) one_pos
  exact ⟨t, ht.1, hne⟩

/-- Conservation law witness for `genericResponseExample`: $(2, 1, 1, 0)$ lies in
`conservationSpace` and is nonzero at signal species `0`. -/
theorem genericResponseExample_exists_conservation_signal_ne_zero (K₁ K₂ : ℝ) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (E : Fin 4 → ℝ) :
    ∃ m ∈ (genericResponseExample K₁ K₂ hK₁ hK₂ E).conservationSpace, m 0 ≠ 0 := by
  refine ⟨![2, 1, 1, 0], ?_, by simp⟩
  rw [mem_conservationSpace_iff_of_bidir (R := genericResponseGen) rfl]
  intro k; fin_cases k
  · simp [dotProduct, Fin.sum_univ_four, genericResponseGen]; norm_num
  · simp [dotProduct, Fin.sum_univ_four, genericResponseGen]

/-! ## Unconditional Closed Adaptation Without $\mathcal{M}$-Connectivity -/

private def nonMConnGen : Fin 3 → Fin 4 → ℤ
  | 0 => ![-1, 1, -1, 1]
  | 1 => ![-1, 1, 0, 0]
  | 2 => ![0, 0, -1, 1]

private noncomputable def nonMConnRate (K₁ K₂ K₃ : ℝ) (E₀ : Fin 4 → ℝ) (R : Fin 4 → ℤ) : ℝ :=
  if R = ![-1, 1, -1, 1] then K₁
  else if R = ![1, -1, 1, -1] then K₁ * Real.exp (-E₀ 0 + E₀ 1 - E₀ 2 + E₀ 3)
  else if R = ![-1, 1, 0, 0] then K₂
  else if R = ![1, -1, 0, 0] then K₂ * Real.exp (-E₀ 0 + E₀ 1)
  else if R = ![0, 0, -1, 1] then K₃
  else if R = ![0, 0, 1, -1] then K₃ * Real.exp (-E₀ 2 + E₀ 3)
  else 1

/-- The closed 4-species system $(1)+(3) \leftrightarrows (2)+(4)$, $(1) \leftrightarrows (2)$,
$(3) \leftrightarrows (4)$ with detailed-balance rates determined by $K_1, K_2, K_3 > 0$ and
energy $E_0 \in \mathbb{R}^4$. -/
noncomputable def nonMConnectedExample (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (E₀ : Fin 4 → ℝ) : KineticSystem 4 :=
  mkBidirSystem nonMConnGen (nonMConnRate K₁ K₂ K₃ E₀) (by decide) (by decide) fun _ _ ↦ by
    dsimp [nonMConnRate]; split_ifs <;> positivity

private lemma nonMConnGen_ori :
    ∀ k : Fin 3, (initialSet (nonMConnGen k)).min < (finalSet (nonMConnGen k)).min
  | 0 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
  | 1 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
  | 2 => initialSet_min_lt_finalSet_min 2 (by decide) (by decide)

private lemma nonMConnGen_inj : Function.Injective nonMConnGen := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

private lemma nonMConnRate_eval (K₁ K₂ K₃ : ℝ) (E₀ : Fin 4 → ℝ) :
    nonMConnRate K₁ K₂ K₃ E₀ (nonMConnGen 0) = K₁ ∧
    nonMConnRate K₁ K₂ K₃ E₀ (-nonMConnGen 0) = K₁ * Real.exp (-E₀ 0 + E₀ 1 - E₀ 2 + E₀ 3) ∧
    nonMConnRate K₁ K₂ K₃ E₀ (nonMConnGen 1) = K₂ ∧
    nonMConnRate K₁ K₂ K₃ E₀ (-nonMConnGen 1) = K₂ * Real.exp (-E₀ 0 + E₀ 1) ∧
    nonMConnRate K₁ K₂ K₃ E₀ (nonMConnGen 2) = K₃ ∧
    nonMConnRate K₁ K₂ K₃ E₀ (-nonMConnGen 2) = K₃ * Real.exp (-E₀ 2 + E₀ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [nonMConnRate]
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

/-- The energy vector `E₀` is an energy of `nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀`. -/
theorem nonMConnectedExample_isEnergy (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (E₀ : Fin 4 → ℝ) : (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsEnergy E₀ := by
  rw [isEnergy_iff_of_bidir (R := nonMConnGen) rfl nonMConnGen_ori]
  obtain ⟨hr0, hnr0, hr1, hnr1, hr2, hnr2⟩ := nonMConnRate_eval K₁ K₂ K₃ E₀
  intro k
  match k with
  | 0 =>
    change nonMConnRate K₁ K₂ K₃ E₀ (-nonMConnGen 0) = nonMConnRate K₁ K₂ K₃ E₀ (nonMConnGen 0) * _
    rw [hnr0, hr0]; congr 2; simp [Fin.sum_univ_four, nonMConnGen]; ring
  | 1 =>
    change nonMConnRate K₁ K₂ K₃ E₀ (-nonMConnGen 1) = nonMConnRate K₁ K₂ K₃ E₀ (nonMConnGen 1) * _
    rw [hnr1, hr1]; congr 2; simp [Fin.sum_univ_four, nonMConnGen]
  | 2 =>
    change nonMConnRate K₁ K₂ K₃ E₀ (-nonMConnGen 2) = nonMConnRate K₁ K₂ K₃ E₀ (nonMConnGen 2) * _
    rw [hnr2, hr2]; congr 2; simp [Fin.sum_univ_four, nonMConnGen]

/-- The conservation space of `nonMConnectedExample` is
$\{m \in \mathbb{R}^4 : m_0 = m_1 \land m_2 = m_3\}$. -/
theorem nonMConnectedExample_mem_conservationSpace_iff (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) {m : Fin 4 → ℝ} :
    m ∈ (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).conservationSpace ↔
      m 0 = m 1 ∧ m 2 = m 3 := by
  rw [mem_conservationSpace_iff_of_bidir (R := nonMConnGen) rfl]
  constructor
  · intro hm
    have h1 := hm 1; have h2 := hm 2
    simp [dotProduct, Fin.sum_univ_four, nonMConnGen] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h23⟩ k
    fin_cases k <;> simp [dotProduct, Fin.sum_univ_four, nonMConnGen] <;> linarith

/-- `nonMConnectedExample` is a closed kinetic system for all positive rates and energies. -/
theorem nonMConnectedExample_isClosed (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (E₀ : Fin 4 → ℝ) : (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsClosed := by
  let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  rw [KineticSystem.isClosed_def]
  refine ⟨S.satisfiesDetailedBalance_of_isEnergy (isBidirectional_of_bidir (R := nonMConnGen) rfl)
      (nonMConnectedExample_isEnergy K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀), ?_, ?_⟩
  · rw [KineticSystem.isConservative_def]
    refine ⟨![1, 1, 1, 1],
      (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, rfl⟩,
      fun i ↦ by fin_cases i <;> norm_num⟩
  · refine nonempty_initial_final_of_bidir (R := nonMConnGen) rfl fun
      | 0 => ⟨⟨0, by simp [nonMConnGen]⟩, ⟨1, by simp [nonMConnGen]⟩⟩
      | 1 => ⟨⟨0, by simp [nonMConnGen]⟩, ⟨1, by simp [nonMConnGen]⟩⟩
      | 2 => ⟨⟨2, by simp [nonMConnGen]⟩, ⟨3, by simp [nonMConnGen]⟩⟩

/-- In `nonMConnectedExample`, species `0` and `3` are not $\mathcal{M}$-connected, and both
graph and pairwise $\mathcal{M}$-connectivity fail. -/
theorem nonMConnectedExample_not_areMConnected (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) :
    ¬ (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).AreMConnected 0 3 ∧
      ¬ (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsGraphMConnected ∧
      ¬ (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsPairwiseMConnected := by
  let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hnot03 : ¬ S.AreMConnected 0 3 := by
    rw [S.areMConnected_def]
    rintro ⟨m, hm_ext, hm0, hm3⟩
    have hm_eq := (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mp
      hm_ext.mem_conservationSpace
    let u : Fin 4 → ℝ := ![m 0, m 1, 0, 0]
    let v : Fin 4 → ℝ := ![0, 0, m 2, m 3]
    have hu : u ∈ S.conservationCone := S.mem_conservationCone_iff.mpr
      ⟨(nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨hm_eq.1, rfl⟩,
        fun i ↦ by fin_cases i <;> simp [u, hm_ext.nonneg]⟩
    have hv : v ∈ S.conservationCone := S.mem_conservationCone_iff.mpr
      ⟨(nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, hm_eq.2⟩,
        fun i ↦ by fin_cases i <;> simp [v, hm_ext.nonneg]⟩
    have huv : u + v = m := by ext i; fin_cases i <;> simp [u, v]
    rcases ((S.isExtremeRayGenerator_def m).mp hm_ext).2.2 u v hu hv huv |>.1 with ⟨a, _, hua⟩
    have ha1 : a = 1 := by
      have h0 : m 0 = a * m 0 := by simpa [u] using congrFun hua 0
      nlinarith
    have h3 : (0 : ℝ) = a * m 3 := by simpa [u] using congrFun hua 3
    rw [ha1, one_mul] at h3; linarith
  have hsplit : ∀ m ∈ S.conservationSpace,
      ({0, 1} : Set (Fin 4)).indicator m ∈ S.conservationSpace := by
    intro m hm
    have hm_eq := (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mp hm
    rw [nonMConnectedExample_mem_conservationSpace_iff]
    exact ⟨by simp [Set.indicator_of_mem, hm_eq.1], by
      rw [Set.indicator_of_notMem (by decide : (2 : Fin 4) ∉ ({0, 1} : Set (Fin 4))),
        Set.indicator_of_notMem (by decide : (3 : Fin 4) ∉ ({0, 1} : Set (Fin 4)))]⟩
  exact ⟨hnot03, S.not_isGraphMConnected_of_conservation_split ⟨0, by simp⟩ ⟨3, by decide⟩ hsplit,
    fun hpw ↦ hnot03 ((S.isPairwiseMConnected_def.mp hpw) 0 3)⟩

/-- In `nonMConnectedExample`, species `3` lies at graph distance `1` from `0` and has strictly
positive leading response coefficient $c_{1, 3}(\mathcal{K}, E_0) = \frac{1}{2} e^{E_0(0)}
e^{E_0(3)} K_1 e^{-E_0(0) - E_0(2)} > 0$. -/
theorem nonMConnectedExample_responseCoeff_one (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) :
    (3 : Fin 4) ∈ (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).distLayer 1 ∧
      (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).responseCoeff E₀ 1 3 =
        (1 / 2) * Real.exp (E₀ 0) * Real.exp (E₀ 3) * K₁ * Real.exp (-E₀ 0 - E₀ 2) ∧
      0 < (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).responseCoeff E₀ 1 3 := by
  let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hmem : (3 : Fin 4) ∈ S.distLayer 1 := by
    rw [S.mem_distLayer_iff]
    exact SimpleGraph.edist_eq_one_iff_adj.mpr
      ((networkGraph_adj_iff_of_bidir (R := nonMConnGen) rfl 0 3).mpr ⟨by decide, 0, by decide⟩)
  have hcoeff : S.responseCoeff E₀ 1 3 =
      (1 / 2) * Real.exp (E₀ 0) * Real.exp (E₀ 3) * K₁ * Real.exp (-E₀ 0 - E₀ 2) := by
    rw [S.responseCoeff_succ, S.distLayer_zero, Finset.sum_singleton, S.responseCoeff_zero,
      ite_eq_left rfl,
      linearizationMatrix_eq_sum_of_bidir (R := nonMConnGen) rfl nonMConnGen_ori nonMConnGen_inj,
      Fin.sum_univ_three]
    have hw0 : KineticSystem.energyWeight (nonMConnGen 0) E₀ = Real.exp (-E₀ 0 - E₀ 2) := by
      rw [KineticSystem.energyWeight_def, reactantMonomial_eq_prod_univ, Fin.prod_univ_four]
      simp [nonMConnGen, ← Real.exp_add, sub_eq_add_neg]
    have hr0 : S.rate (nonMConnGen 0) = K₁ := (nonMConnRate_eval K₁ K₂ K₃ E₀).1
    have hc0 : ((nonMConnGen 0 0 : ℤ) : ℝ) * (nonMConnGen 0 3 : ℝ) = -1 := by simp [nonMConnGen]
    have hc1 : ((nonMConnGen 1 0 : ℤ) : ℝ) * (nonMConnGen 1 3 : ℝ) = 0 := by simp [nonMConnGen]
    have hc2 : ((nonMConnGen 2 0 : ℤ) : ℝ) * (nonMConnGen 2 3 : ℝ) = 0 := by simp [nonMConnGen]
    rw [hc0, hc1, hc2, hr0, hw0]
    norm_num; ring
  refine ⟨hmem, hcoeff, ?_⟩
  rw [hcoeff]; positivity

/-- Convergence and product-conservation invariant for `nonMConnectedExample`: for any signal
`f` (`IsSignal f`, regardless of initial slope) and any signalling solution `n` starting at
$e^{-E_0}$, $n(t)$ converges to a steady state $e^{-E}$ whose product concentration equals
$e^{-E_0(3)}$. -/
theorem nonMConnectedExample_tendsto_equilibrium (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) {f : ℝ → ℝ} (hf : IsSignal f) {n : ℝ → Fin 4 → ℝ}
    (hn : (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E₀ i)) :
    let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
    ∃ E : Fin 4 → ℝ, S.IsEnergy E ∧ Tendsto n atTop (𝓝 fun i ↦ Real.exp (-E i)) ∧
      Real.exp (-E 3) = Real.exp (-E₀ 3) := by
  intro S
  have hE₀ : S.IsEnergy E₀ := nonMConnectedExample_isEnergy K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hbi : S.IsBidirectional := isBidirectional_of_bidir (R := nonMConnGen) rfl
  have hdb : S.SatisfiesDetailedBalance := S.satisfiesDetailedBalance_of_isEnergy hbi hE₀
  obtain ⟨_, _, _, nbar, hnbar_pos, hf_lim⟩ := (isSignal_def f).mp hf
  have hm0 : ∃ m ∈ S.conservationSpace, m 0 ≠ 0 :=
    ⟨![1, 1, 1, 1],
      (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, rfl⟩,
      by simp⟩
  have hnoBdry : ∀ y : Fin 4 → ℝ, (∀ j, 0 ≤ y j) → y 0 = nbar →
      (∀ R ∈ S.reducedReactions, S.reactionFlux R y = 0) →
      (∀ m' ∈ S.conservationSpace, m' 0 = 0 → m' ⬝ᵥ y = m' ⬝ᵥ fun i ↦ Real.exp (-E₀ i)) →
      ∀ j, 0 < y j := by
    intro y hy_nn hy0 hflux hcons
    have hred := reducedReactions_eq_of_bidir (S := S) (R := nonMConnGen) rfl nonMConnGen_ori
    have hR1 : nonMConnGen 1 ∈ S.reducedReactions :=
      hred ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 1)
    have hR2 : nonMConnGen 2 ∈ S.reducedReactions :=
      hred ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 2)
    have hflux1 := hflux (nonMConnGen 1) hR1
    have hflux2 := hflux (nonMConnGen 2) hR2
    rw [S.reactionFlux_eq_of_isEnergy hbi hE₀ hR1, reactantMonomial_eq_prod_univ,
      productMonomial_eq_prod_univ] at hflux1
    rw [S.reactionFlux_eq_of_isEnergy hbi hE₀ hR2, reactantMonomial_eq_prod_univ,
      productMonomial_eq_prod_univ] at hflux2
    have h1_pos : 0 < S.rate (nonMConnGen 1) * KineticSystem.energyWeight (nonMConnGen 1) E₀ :=
      mul_pos (S.rate_pos _ (S.reducedReactions_subset hR1)) (KineticSystem.energyWeight_pos _ _)
    have h2_pos : 0 < S.rate (nonMConnGen 2) * KineticSystem.energyWeight (nonMConnGen 2) E₀ :=
      mul_pos (S.rate_pos _ (S.reducedReactions_subset hR2)) (KineticSystem.energyWeight_pos _ _)
    have hrel1 : y 0 * Real.exp (E₀ 0) = y 1 * Real.exp (E₀ 1) := by
      have h0 := (mul_eq_zero.mp hflux1).resolve_left h1_pos.ne'
      simp only [nonMConnGen, Fin.prod_univ_four] at h0; norm_num at h0; linarith
    have hrel2 : y 2 * Real.exp (E₀ 2) = y 3 * Real.exp (E₀ 3) := by
      have h0 := (mul_eq_zero.mp hflux2).resolve_left h2_pos.ne'
      simp only [nonMConnGen, Fin.prod_univ_four] at h0; norm_num at h0; linarith
    have hsum23 : y 2 + y 3 = Real.exp (-E₀ 2) + Real.exp (-E₀ 3) := by
      have hm23_mem : (![0, 0, 1, 1] : Fin 4 → ℝ) ∈ S.conservationSpace :=
        (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, rfl⟩
      simpa [dotProduct, Fin.sum_univ_four] using hcons ![0, 0, 1, 1] hm23_mem rfl
    have hy0_pos : 0 < y 0 := hy0 ▸ hnbar_pos
    have hy1_pos : 0 < y 1 := by
      have hpos : 0 < y 0 * Real.exp (E₀ 0) := mul_pos hy0_pos (Real.exp_pos _)
      rw [hrel1] at hpos; exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
    have hy3_pos : 0 < y 3 := by
      rcases eq_or_lt_of_le (hy_nn 3) with h30 | h3pos
      · exfalso
        have h20 : y 2 = 0 :=
          (mul_eq_zero.mp (by rw [hrel2, ← h30, zero_mul])).resolve_right (Real.exp_pos _).ne'
        linarith [Real.exp_pos (-E₀ 2), Real.exp_pos (-E₀ 3)]
      · exact h3pos
    have hy2_pos : 0 < y 2 := by
      have hpos : 0 < y 3 * Real.exp (E₀ 3) := mul_pos hy3_pos (Real.exp_pos _)
      rw [← hrel2] at hpos; exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
    intro j; fin_cases j <;> assumption
  obtain ⟨E, _, hE, hn_lim, _, hbal, _, _⟩ :=
    S.prop_signalling_convergence_of_noBoundaryEquilibria hdb hm0 hf hf_lim
      (fun _ ↦ Real.exp_pos _) hn hn0 hnoBdry
  have hE3_eq : Real.exp (-E 3) = Real.exp (-E₀ 3) := by
    have hdiff := (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mp
      (S.isEnergy_sub_mem_conservationSpace hbi hE hE₀)
    have h23 : E 2 - E₀ 2 = E 3 - E₀ 3 := hdiff.2
    have hm23 : Real.exp (-E 2) + Real.exp (-E 3) = Real.exp (-E₀ 2) + Real.exp (-E₀ 3) := by
      have h := hbal ![0, 0, 1, 1]
        ((nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, rfl⟩)
      have h' : Real.exp (-E 2) + Real.exp (-E 3) - (Real.exp (-E₀ 2) + Real.exp (-E₀ 3)) = 0 := by
        simpa [dotProduct, Fin.sum_univ_four] using h
      linarith
    have hfac : Real.exp (-E 2) + Real.exp (-E 3) =
        Real.exp (-(E 3 - E₀ 3)) * (Real.exp (-E₀ 2) + Real.exp (-E₀ 3)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> linarith
    have hpos_sum : 0 < Real.exp (-E₀ 2) + Real.exp (-E₀ 3) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hexp1 : Real.exp (-(E 3 - E₀ 3)) = 1 := by nlinarith
    have hc0 : -(E 3 - E₀ 3) = 0 := Real.exp_injective (by rwa [Real.exp_zero])
    congr 1; linarith
  exact ⟨E, hE, hn_lim, hE3_eq⟩

/-- For any positive rate parameters `K₁, K₂, K₃`, any energy `E₀`, any admissible signal `f`
with $f(0) = e^{-E_0(0)}$, and any signalling trajectory `n` starting at $e^{-E_0}$, the closed
system `nonMConnectedExample` satisfies `SatisfiesAdaptation` with respect to product `3`. -/
theorem nonMConnectedExample_satisfiesAdaptation (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) {f : ℝ → ℝ} (hf : IsAdmissibleSignal f)
    (hf0 : f 0 = Real.exp (-E₀ 0)) {n : ℝ → Fin 4 → ℝ}
    (hn : (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E₀ i)) :
    (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).SatisfiesAdaptation f E₀ n 3 := by
  let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hE₀ : S.IsEnergy E₀ := nonMConnectedExample_isEnergy K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hbi : S.IsBidirectional := isBidirectional_of_bidir (R := nonMConnGen) rfl
  have hdb : S.SatisfiesDetailedBalance := S.satisfiesDetailedBalance_of_isEnergy hbi hE₀
  have hsig : IsSignal f := ((isAdmissibleSignal_def f).mp hf).1
  obtain ⟨E, hE, hn_lim, hE3_eq⟩ :=
    nonMConnectedExample_tendsto_equilibrium K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀ hsig hn hn0
  have hresp := nonMConnectedExample_responseCoeff_one K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  obtain ⟨t, ht, hne⟩ := S.exists_response_of_responseCoeff_ne_zero hdb hE₀ hf hf0 hn hn0
    hresp.1 hresp.2.2.ne' one_pos
  rw [KineticSystem.satisfiesAdaptation_def]
  exact ⟨by decide, hE₀, hsig, hf0, hn0, hn,
    ⟨fun i ↦ Real.exp (-E i), (S.isPositiveSteadyState_iff_exists_isEnergy hdb _).mpr ⟨E, hE, rfl⟩,
      hn_lim, hE3_eq⟩,
    t, ht.1, hne⟩

/-- Uniqueness and unconditional adaptation for `nonMConnectedExample`: for every admissible
signal `f` with $f(0) = e^{-E_0(0)}$, the unique global signalling solution starting at
$e^{-E_0}$ exists and satisfies `SatisfiesAdaptation` for product `3 : Fin 4`. -/
theorem nonMConnectedExample_exists_unique_satisfiesAdaptation (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) {f : ℝ → ℝ} (hf : IsAdmissibleSignal f)
    (hf0 : f 0 = Real.exp (-E₀ 0)) :
    let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
    ∃ n : ℝ → Fin 4 → ℝ, n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧ S.SatisfiesAdaptation f E₀ n 3 ∧
      ∀ n' : ℝ → Fin 4 → ℝ, n' 0 = (fun i ↦ Real.exp (-E₀ i)) →
        S.IsSignallingSolution f n' → ∀ t ≥ 0, n' t = n t := by
  intro S
  have hdb : S.SatisfiesDetailedBalance :=
    (S.isClosed_def.mp (nonMConnectedExample_isClosed K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀)).1
  have hm0 : ∃ m ∈ S.conservationSpace, m 0 ≠ 0 :=
    ⟨![1, 1, 1, 1],
      (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, rfl⟩,
      by simp⟩
  obtain ⟨n, hn0, hsol, _, huniq⟩ := S.exists_unique_signallingSolution hdb hm0
    ((isAdmissibleSignal_def f).mp hf).1 (n₀ := fun i ↦ Real.exp (-E₀ i))
    (fun _ ↦ Real.exp_pos _) hf0.symm
  exact ⟨n, hn0, nonMConnectedExample_satisfiesAdaptation K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀ hf hf0 hsol hn0,
    huniq⟩

/-! ## Segel--Goldbeter--Devreotes--Knox (1986) & Walz--Caplan (1987) Networks -/

/-- The cycle space $\{c \in \mathbb{R}^M : \sum_{k=0}^{M-1} c_k R_k = 0\}$ of an indexed family
of $M$ reaction vectors $R : \mathrm{Fin}\,M \to \mathrm{Fin}\,N \to \mathbb{Z}$. -/
def reactionCycleSpace {N M : ℕ} (R : Fin M → Fin N → ℤ) : Submodule ℝ (Fin M → ℝ) where
  carrier := {c | ∑ k : Fin M, c k • (fun i : Fin N ↦ (R k i : ℝ)) = 0}
  add_mem' {a b} ha hb := by
    change ∑ k : Fin M, (a k + b k) • (fun i : Fin N ↦ (R k i : ℝ)) = 0
    simp only [add_smul, Finset.sum_add_distrib]
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' a c hc := by
    change ∑ k : Fin M, (a * c k) • (fun i : Fin N ↦ (R k i : ℝ)) = 0
    have hrew : ∑ k : Fin M, (a * c k) • (fun i : Fin N ↦ (R k i : ℝ)) =
        a • ∑ k : Fin M, c k • (fun i : Fin N ↦ (R k i : ℝ)) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_smul a (c k) _
    rw [hrew, hc, smul_zero]

@[simp]
theorem mem_reactionCycleSpace_iff {N M : ℕ} {R : Fin M → Fin N → ℤ} {c : Fin M → ℝ} :
    c ∈ reactionCycleSpace R ↔ ∑ k : Fin M, c k • (fun i : Fin N ↦ (R k i : ℝ)) = 0 := Iff.rfl

/-- Reduced forward reaction vectors of the Segel--Goldbeter--Devreotes--Knox (1986) network on
species $(L, R, D, X, Y) = (0, 1, 2, 3, 4)$. -/
def segelReducedVec : Fin 4 → Fin 5 → ℤ
  | 0 => ![-1, -1, 0, 1, 0]
  | 1 => ![-1, 0, -1, 0, 1]
  | 2 => ![0, -1, 1, 0, 0]
  | 3 => ![0, 0, 0, -1, 1]

/-- The bidirectional reaction set of the Segel--Goldbeter--Devreotes--Knox network. -/
def segelReactions : Finset (Fin 5 → ℤ) := bidirReactions segelReducedVec

/-- The 5-species Segel--Goldbeter--Devreotes--Knox (1986) receptor-ligand network
$L+R \leftrightarrows X$, $L+D \leftrightarrows Y$, $R \leftrightarrows D$,
$X \leftrightarrows Y$. -/
def segelNetwork (K : (Fin 5 → ℤ) → ℝ) (hK : ∀ R ∈ segelReactions, 0 < K R) :
    KineticSystem 5 :=
  mkBidirSystem segelReducedVec K (by decide) (by decide) hK

/-- The conservation space of the Segel network consists of linear combinations of ligand
conservation $(1,0,0,1,1)$ and receptor conservation $(0,1,1,1,1)$. -/
theorem segelNetwork_mem_conservationSpace_iff (K : (Fin 5 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelReactions, 0 < K R) {m : Fin 5 → ℝ} :
    m ∈ (segelNetwork K hK).conservationSpace ↔
      m 1 = m 2 ∧ m 3 = m 0 + m 1 ∧ m 4 = m 0 + m 1 := by
  rw [mem_conservationSpace_iff_of_bidir (R := segelReducedVec) rfl]
  constructor
  · intro hm
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
    simp [dotProduct, Fin.sum_univ_five, segelReducedVec] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h12, h3, h4⟩ k
    fin_cases k <;> simp [dotProduct, Fin.sum_univ_five, segelReducedVec] <;> linarith

/-- The Segel network is conservative, witnessed by $(1, 1, 1, 2, 2)$. -/
theorem segelNetwork_isConservative (K : (Fin 5 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelReactions, 0 < K R) : (segelNetwork K hK).IsConservative := by
  rw [KineticSystem.isConservative_def]
  refine ⟨![1, 1, 1, 2, 2],
    (segelNetwork_mem_conservationSpace_iff K hK).mpr (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num⟩

/-- The Segel network is graph $\mathcal{M}$-connected via the extreme rays $(1,0,0,1,1)$ and
$(0,1,1,1,1)$, which share species $X = 3$ and $Y = 4$. -/
theorem segelNetwork_isGraphMConnected (K : (Fin 5 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelReactions, 0 < K R) : (segelNetwork K hK).IsGraphMConnected := by
  let S := segelNetwork K hK
  let mL : Fin 5 → ℝ := ![1, 0, 0, 1, 1]
  let mR : Fin 5 → ℝ := ![0, 1, 1, 1, 1]
  have hmL_ext : S.IsExtremeRayGenerator mL := by
    rw [S.isExtremeRayGenerator_iff_support_minimal]
    refine ⟨S.mem_conservationCone_iff.mpr ⟨(segelNetwork_mem_conservationSpace_iff K hK).mpr
        (by norm_num [mL]), fun i ↦ by fin_cases i <;> norm_num [mL]⟩,
      fun h ↦ by have := congrFun h 0; simp [mL] at this, ?_⟩
    intro w hw hw0 hsub
    have hw_eq := (segelNetwork_mem_conservationSpace_iff K hK).mp
      (S.mem_conservationCone_iff.mp hw).1
    have hw1 : w 1 = 0 := by
      by_contra hne
      have hmem := mem_vecSupport.mp (hsub (mem_vecSupport.mpr hne)); simp [mL] at hmem
    have hw2 : w 2 = 0 := by linarith
    have hw0_ne : w 0 ≠ 0 := fun h0 ↦
      hw0 (by ext i; fin_cases i <;> simp [h0, hw1, hw2, hw_eq.2.1, hw_eq.2.2])
    ext i; fin_cases i <;> simp [mL, hw0_ne, hw1, hw2, hw_eq.2.1, hw_eq.2.2]
  have hmR_ext : S.IsExtremeRayGenerator mR := by
    rw [S.isExtremeRayGenerator_iff_support_minimal]
    refine ⟨S.mem_conservationCone_iff.mpr ⟨(segelNetwork_mem_conservationSpace_iff K hK).mpr
        (by norm_num [mR]), fun i ↦ by fin_cases i <;> norm_num [mR]⟩,
      fun h ↦ by have := congrFun h 1; simp [mR] at this, ?_⟩
    intro w hw hw0 hsub
    have hw_eq := (segelNetwork_mem_conservationSpace_iff K hK).mp
      (S.mem_conservationCone_iff.mp hw).1
    have hw0' : w 0 = 0 := by
      by_contra hne
      have hmem := mem_vecSupport.mp (hsub (mem_vecSupport.mpr hne)); simp [mR] at hmem
    have hw1_ne : w 1 ≠ 0 := fun h1 ↦
      hw0 (by ext i; fin_cases i <;> simp [hw0', h1, ← hw_eq.1, hw_eq.2.1, hw_eq.2.2])
    ext i; fin_cases i <;> simp [mR, hw0', hw1_ne, ← hw_eq.1, hw_eq.2.1, hw_eq.2.2]
  rw [S.isGraphMConnected_def]
  refine ⟨fun i j ↦ ?_⟩
  have hreach3 : ∀ k : Fin 5, S.mConnectivityGraph.Reachable 3 k
    | 0 => SimpleGraph.Adj.reachable ((S.mConnectivityGraph_adj_iff 3 0).mpr
        ⟨by decide, (S.areMConnected_def 3 0).mpr
          ⟨mL, hmL_ext, by norm_num [mL], by norm_num [mL]⟩⟩)
    | 1 => SimpleGraph.Adj.reachable ((S.mConnectivityGraph_adj_iff 3 1).mpr
        ⟨by decide, (S.areMConnected_def 3 1).mpr
          ⟨mR, hmR_ext, by norm_num [mR], by norm_num [mR]⟩⟩)
    | 2 => SimpleGraph.Adj.reachable ((S.mConnectivityGraph_adj_iff 3 2).mpr
        ⟨by decide, (S.areMConnected_def 3 2).mpr
          ⟨mR, hmR_ext, by norm_num [mR], by norm_num [mR]⟩⟩)
    | 3 => SimpleGraph.Reachable.refl 3
    | 4 => SimpleGraph.Adj.reachable ((S.mConnectivityGraph_adj_iff 3 4).mpr
        ⟨by decide, (S.areMConnected_def 3 4).mpr
          ⟨mL, hmL_ext, by norm_num [mL], by norm_num [mL]⟩⟩)
  exact (hreach3 i).symm.trans (hreach3 j)

/-- The Segel network is not pairwise $\mathcal{M}$-connected: ligand `0` ($L$) and receptor `1`
($R$) do not belong to a common extreme ray of $\mathcal{M}_+$. -/
theorem segelNetwork_not_isPairwiseMConnected (K : (Fin 5 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelReactions, 0 < K R) : ¬ (segelNetwork K hK).IsPairwiseMConnected := by
  let S := segelNetwork K hK
  intro hpw
  rcases (S.areMConnected_def 0 1).mp ((S.isPairwiseMConnected_def.mp hpw) 0 1) with
    ⟨w, hw_ext, hw0, hw1⟩
  have hw_eq := (segelNetwork_mem_conservationSpace_iff K hK).mp hw_ext.mem_conservationSpace
  let u : Fin 5 → ℝ := ![w 0, 0, 0, w 0, w 0]
  let v : Fin 5 → ℝ := ![0, w 1, w 1, w 1, w 1]
  have hu : u ∈ S.conservationCone := S.mem_conservationCone_iff.mpr
    ⟨(segelNetwork_mem_conservationSpace_iff K hK).mpr (by simp [u]),
      fun i ↦ by fin_cases i <;> simp [u, hw0.le]⟩
  have hv : v ∈ S.conservationCone := S.mem_conservationCone_iff.mpr
    ⟨(segelNetwork_mem_conservationSpace_iff K hK).mpr (by simp [v]),
      fun i ↦ by fin_cases i <;> simp [v, hw1.le]⟩
  have huv : u + v = w := by ext i; fin_cases i <;> simp [u, v, hw_eq.1, hw_eq.2.1, hw_eq.2.2]
  rcases ((S.isExtremeRayGenerator_def w).mp hw_ext).2.2 u v hu hv huv |>.1 with ⟨a, _, hua⟩
  have ha1 : a = 1 := by
    have h0 : w 0 = a * w 0 := by simpa [u] using congrFun hua 0
    nlinarith
  have h1 : (0 : ℝ) = a * w 1 := by simpa [u] using congrFun hua 1
  rw [ha1, one_mul] at h1; linarith

/-- The cycle space of the four reduced Segel reactions is $\mathrm{span}\{(1, -1, -1, 1)\}$. -/
theorem segelCycleSpace_eq :
    reactionCycleSpace segelReducedVec = Submodule.span ℝ {![1, -1, -1, 1]} := by
  ext c
  rw [mem_reactionCycleSpace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h3 := congrFun hc 3
    simp [Fin.sum_univ_four, segelReducedVec] at h0 h1 h3
    refine ⟨c 0, ?_⟩; ext k; fin_cases k <;> simp <;> linarith
  · rintro ⟨a, rfl⟩
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, segelReducedVec]

/-- Reduced forward reaction vectors of the first Walz--Caplan (1987) completion on 7 species
$(L, R, D, X, Y, A, B) = (0..6)$. -/
def segelCompletionOneVec : Fin 4 → Fin 7 → ℤ
  | 0 => ![-1, -1, 0, 1, 0, 0, 0]
  | 1 => ![-1, 0, -1, 0, 1, 0, 0]
  | 2 => ![0, -1, 1, 0, 0, -1, 1]
  | 3 => ![0, 0, 0, -1, 1, -1, 1]

/-- The bidirectional reaction set of the first Walz--Caplan completion. -/
def segelCompletionOneReactions : Finset (Fin 7 → ℤ) := bidirReactions segelCompletionOneVec

/-- First Walz--Caplan (1987) completion of the Segel network adding species $(A), (B)$ to
$R \leftrightarrows D$ and $X \leftrightarrows Y$. -/
def segelCompletionOne (K : (Fin 7 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelCompletionOneReactions, 0 < K R) : KineticSystem 7 :=
  mkBidirSystem segelCompletionOneVec K (by decide) (by decide) hK

/-- The first Walz--Caplan completion has the same cycle space $\mathrm{span}\{(1, -1, -1, 1)\}$
as the Segel network. -/
theorem segelCompletionOne_cycleSpace_eq :
    reactionCycleSpace segelCompletionOneVec = Submodule.span ℝ {![1, -1, -1, 1]} := by
  ext c
  rw [mem_reactionCycleSpace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h3 := congrFun hc 3
    simp [Fin.sum_univ_four, segelCompletionOneVec] at h0 h1 h3
    refine ⟨c 0, ?_⟩; ext k; fin_cases k <;> simp <;> linarith
  · rintro ⟨a, rfl⟩
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, segelCompletionOneVec]

/-- Reduced forward reaction vectors of the second Walz--Caplan (1987) completion on 9 species
$(L, R, D, X, Y, A, B, W, Z) = (0..8)$. -/
def segelCompletionTwoVec : Fin 4 → Fin 9 → ℤ
  | 0 => ![-1, -1, 0, 1, 0, 0, 0, 0, 0]
  | 1 => ![-1, 0, -1, 0, 1, 0, 0, 0, 0]
  | 2 => ![0, -1, 1, 0, 0, -1, 1, 0, 0]
  | 3 => ![0, 0, 0, -1, 1, 0, 0, -1, 1]

/-- The bidirectional reaction set of the second Walz--Caplan completion. -/
def segelCompletionTwoReactions : Finset (Fin 9 → ℤ) := bidirReactions segelCompletionTwoVec

/-- Second Walz--Caplan (1987) completion of the Segel network adding species $(A), (B), (W), (Z)$
to $R+A \leftrightarrows D+B$ and $X+W \leftrightarrows Y+Z$. -/
def segelCompletionTwo (K : (Fin 9 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelCompletionTwoReactions, 0 < K R) : KineticSystem 9 :=
  mkBidirSystem segelCompletionTwoVec K (by decide) (by decide) hK

private lemma segelCompletionTwoVec_linearIndependent :
    LinearIndependent ℝ (fun (k : Fin 4) (i : Fin 9) ↦ (segelCompletionTwoVec k i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h5 := congrFun hc 5; have h7 := congrFun hc 7
  have h3 := congrFun hc 3; have h4 := congrFun hc 4
  simp [Fin.sum_univ_four, segelCompletionTwoVec] at h5 h7 h3 h4
  intro k
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith
  | 3 => linarith

/-- The four reduced reaction vectors of the second Walz--Caplan completion are linearly
independent, so its cycle space is trivial (`⊥`). -/
theorem segelCompletionTwo_linearIndependent_reducedReactions (K : (Fin 9 → ℤ) → ℝ)
    (hK : ∀ R ∈ segelCompletionTwoReactions, 0 < K R) :
    LinearIndependent ℝ
        (fun (r : (segelCompletionTwo K hK).reducedReactions) (i : Fin 9) ↦ (r.1 i : ℝ)) ∧
      reactionCycleSpace segelCompletionTwoVec = ⊥ := by
  have hori : ∀ k : Fin 4,
      (initialSet (segelCompletionTwoVec k)).min < (finalSet (segelCompletionTwoVec k)).min
    | 0 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
    | 1 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
    | 2 => initialSet_min_lt_finalSet_min 1 (by decide) (by decide)
    | 3 => initialSet_min_lt_finalSet_min 3 (by decide) (by decide)
  refine ⟨linearIndependent_reducedReactions_of_bidir (R := segelCompletionTwoVec) rfl hori
      segelCompletionTwoVec_linearIndependent, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [mem_reactionCycleSpace_iff] at hc
  exact funext (Fintype.linearIndependent_iff.mp segelCompletionTwoVec_linearIndependent c hc)

/-! ## Barkai--Leibler (1997) Model -/

/-- For any $c > 0$ and signal limit $\overline{n}_1 \in \mathbb{R}$, $(X, Y)$ is a steady state
of the linear Barkai--Leibler ODE $X' = Y - (1 - c) X + \overline{n}_1$, $Y' = 1 - c X$ if and
only if $X = 1 / c$ and $Y = (1 - c) / c - \overline{n}_1$; in particular, the equilibrium value
of $X$ is independent of $\overline{n}_1$. -/
theorem barkaiLeibler_steadyState {c nbar X Y : ℝ} (hc : 0 < c) :
    (Y - (1 - c) * X + nbar = 0 ∧ 1 - c * X = 0) ↔
      X = 1 / c ∧ Y = (1 - c) / c - nbar := by
  constructor
  · rintro ⟨hX, hY⟩
    have hXval : X = 1 / c := by field_simp [hc.ne']; linarith
    refine ⟨hXval, ?_⟩
    rw [hXval] at hX; field_simp [hc.ne'] at hX ⊢; linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> (field_simp [hc.ne']; ring)

/-- Algebraic quasi-steady-state elimination for the enzymatic Barkai--Leibler subsystem. -/
theorem barkaiLeibler_qssa_algebra {α₁ α₂ C₀ X Y E yE xyE : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hX : 0 < X) (hY : 0 < Y) (hyE : yE = α₁ * E * Y) (hxyE : xyE = α₂ * X * yE)
    (hcons : E + yE + xyE = C₀) :
    E = C₀ / (1 + α₁ * Y + α₁ * α₂ * Y * X) ∧
      xyE = C₀ * α₁ * α₂ * Y * X / (1 + α₁ * Y + α₁ * α₂ * Y * X) := by
  have hden : 0 < 1 + α₁ * Y + α₁ * α₂ * Y * X := by positivity
  have hE : E = C₀ / (1 + α₁ * Y + α₁ * α₂ * Y * X) := by
    rw [eq_div_iff hden.ne']; rw [hxyE, hyE] at hcons; linarith
  refine ⟨hE, ?_⟩
  rw [hxyE, hyE, hE]; field_simp [hden.ne']

/-- In the joint limit $\alpha_2 \to 0$ (with $\lambda \alpha_2 = c_0$ fixed) and $\alpha_1 \to
\infty$, the effective enzymatic reaction rate
$c_0 C_0 \alpha_1 Y X / (1 + \alpha_1 Y + \alpha_1 \alpha_2 Y X)$ converges to $c_0 C_0 X$. -/
theorem barkaiLeibler_qssa_limit {c₀ C₀ X Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun p : ℝ × ℝ ↦ c₀ * C₀ * p.2 * Y * X / (1 + p.2 * Y + p.2 * p.1 * Y * X))
      (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 (c₀ * C₀ * X)) := by
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ (p.2)⁻¹) (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_snd
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ p.1 * Y * X) (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 0) := by
    simpa using ((tendsto_fst.mul_const Y).mul_const X :
      Tendsto (fun p : ℝ × ℝ ↦ p.1 * Y * X) (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 (0 * Y * X)))
  have hden : Tendsto (fun p : ℝ × ℝ ↦ (p.2)⁻¹ + Y + p.1 * Y * X)
      (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 Y) := by
    simpa using (h1.add tendsto_const_nhds).add h2
  have hquot : Tendsto (fun p : ℝ × ℝ ↦ c₀ * C₀ * Y * X / ((p.2)⁻¹ + Y + p.1 * Y * X))
      (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 (c₀ * C₀ * X)) := by
    have hq := (tendsto_const_nhds (x := c₀ * C₀ * Y * X)).div hden hY.ne'
    have hval : c₀ * C₀ * Y * X / Y = c₀ * C₀ * X := by field_simp [hY.ne']
    rwa [hval] at hq
  refine hquot.congr' ?_
  filter_upwards [Filter.prod_mem_prod Filter.univ_mem (Filter.eventually_gt_atTop (0 : ℝ))]
    with p hp
  have hp2 : p.2 ≠ 0 := hp.2.ne'
  field_simp [hp2]

/-! ## Ferrell (2016) Gene Expression Closed Completion -/

/-- Reduced forward reaction vectors of the 10-species closed completion of the Ferrell (2016)
gene expression network. -/
def ferrellReducedVec : Fin 6 → Fin 10 → ℤ
  | 0 => ![-1, -1, 1, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, -1, 0, 0, 0, 0, -1, 1, 0, 0]
  | 2 => ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, -1, -1, 1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, -1, 0, 0, 0, -1, 1]
  | 5 => ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The bidirectional reaction set of the 10-species Ferrell closed completion. -/
def ferrellReactions : Finset (Fin 10 → ℤ) := bidirReactions ferrellReducedVec

/-- The 10-species bidirectional completion $(1)+(2)\leftrightarrows(3)$,
$(2)+(7)\leftrightarrows(8)$, $(3)\leftrightarrows(4)$, $(4)+(5)\leftrightarrows(6)$,
$(5)+(9)\leftrightarrows(10)$, $(2)\leftrightarrows(5)$. -/
def ferrellCompletion (K : (Fin 10 → ℤ) → ℝ) (hK : ∀ R ∈ ferrellReactions, 0 < K R) :
    KineticSystem 10 :=
  mkBidirSystem ferrellReducedVec K (by decide) (by decide) hK

private lemma ferrellReducedVec_ori :
    ∀ k : Fin 6, (initialSet (ferrellReducedVec k)).min < (finalSet (ferrellReducedVec k)).min
  | 0 => initialSet_min_lt_finalSet_min 0 (by decide) (by decide)
  | 1 => initialSet_min_lt_finalSet_min 1 (by decide) (by decide)
  | 2 => initialSet_min_lt_finalSet_min 2 (by decide) (by decide)
  | 3 => initialSet_min_lt_finalSet_min 3 (by decide) (by decide)
  | 4 => initialSet_min_lt_finalSet_min 4 (by decide) (by decide)
  | 5 => initialSet_min_lt_finalSet_min 1 (by decide) (by decide)

private lemma ferrellReducedVec_linearIndependent :
    LinearIndependent ℝ (fun (k : Fin 6) (i : Fin 10) ↦ (ferrellReducedVec k i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0; have h7 := congrFun hc 7; have h2 := congrFun hc 2
  have h5 := congrFun hc 5; have h9 := congrFun hc 9; have h1 := congrFun hc 1
  simp [Fin.sum_univ_six, ferrellReducedVec] at h0 h7 h2 h5 h9 h1
  intro k
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith
  | 3 => linarith
  | 4 => linarith
  | 5 => linarith

/-- The 6 reduced reaction vectors of `ferrellCompletion` are linearly independent, so the
network has no cycles. -/
theorem ferrellCompletion_linearIndependent_reducedReactions (K : (Fin 10 → ℤ) → ℝ)
    (hK : ∀ R ∈ ferrellReactions, 0 < K R) :
    LinearIndependent ℝ
      (fun (r : (ferrellCompletion K hK).reducedReactions) (i : Fin 10) ↦ (r.1 i : ℝ)) :=
  linearIndependent_reducedReactions_of_bidir (R := ferrellReducedVec) rfl ferrellReducedVec_ori
    ferrellReducedVec_linearIndependent

/-- Because `ferrellCompletion` has no cycles, it satisfies detailed balance for every positive
rate function `K`. -/
theorem ferrellCompletion_satisfiesDetailedBalance (K : (Fin 10 → ℤ) → ℝ)
    (hK : ∀ R ∈ ferrellReactions, 0 < K R) :
    (ferrellCompletion K hK).SatisfiesDetailedBalance :=
  (ferrellCompletion K hK).detailedBalance_of_linearIndependent_reducedReactions
    (isBidirectional_of_bidir (R := ferrellReducedVec) rfl)
    (ferrellCompletion_linearIndependent_reducedReactions K hK)

/-- `ferrellCompletion` is conservative, witnessed by the strictly positive conservation law
$(1, 1, 2, 2, 1, 3, 1, 2, 1, 2)$. -/
theorem ferrellCompletion_isConservative (K : (Fin 10 → ℤ) → ℝ)
    (hK : ∀ R ∈ ferrellReactions, 0 < K R) : (ferrellCompletion K hK).IsConservative := by
  let mZ : Fin 10 → ℤ := ![1, 1, 2, 2, 1, 3, 1, 2, 1, 2]
  rw [KineticSystem.isConservative_def]
  refine ⟨fun i ↦ (mZ i : ℝ), ?_,
    fun i ↦ Int.cast_pos.mpr ((by decide : ∀ j : Fin 10, 0 < mZ j) i)⟩
  rw [mem_conservationSpace_iff_of_bidir (R := ferrellReducedVec) rfl]
  intro k
  change ∑ i : Fin 10, (mZ i : ℝ) * (ferrellReducedVec k i : ℝ) = 0
  have hint : ∀ j : Fin 6, ∑ i : Fin 10, mZ i * ferrellReducedVec j i = 0 := by decide
  exact_mod_cast hint k

/-- `ferrellCompletion` is a closed kinetic system for every positive rate function `K`. -/
theorem ferrellCompletion_isClosed (K : (Fin 10 → ℤ) → ℝ)
    (hK : ∀ R ∈ ferrellReactions, 0 < K R) : (ferrellCompletion K hK).IsClosed := by
  rw [KineticSystem.isClosed_def]
  refine ⟨ferrellCompletion_satisfiesDetailedBalance K hK,
    ferrellCompletion_isConservative K hK, ?_⟩
  refine nonempty_initial_final_of_bidir (R := ferrellReducedVec) rfl fun
    | 0 => ⟨⟨0, by simp [ferrellReducedVec]⟩, ⟨2, by simp [ferrellReducedVec]⟩⟩
    | 1 => ⟨⟨1, by simp [ferrellReducedVec]⟩, ⟨7, by simp [ferrellReducedVec]⟩⟩
    | 2 => ⟨⟨2, by simp [ferrellReducedVec]⟩, ⟨3, by simp [ferrellReducedVec]⟩⟩
    | 3 => ⟨⟨3, by simp [ferrellReducedVec]⟩, ⟨5, by simp [ferrellReducedVec]⟩⟩
    | 4 => ⟨⟨4, by simp [ferrellReducedVec]⟩, ⟨9, by simp [ferrellReducedVec]⟩⟩
    | 5 => ⟨⟨1, by simp [ferrellReducedVec]⟩, ⟨4, by simp [ferrellReducedVec]⟩⟩

/-- Any 10-entry extension of $(1, 3, 2, 2, 3, 5, 4, 1, 4)$ violates the first reaction
conservation relation $m_0 + m_1 = m_2$ ($1 + 3 \neq 2$), hence does not lie in
`(ferrellCompletion K hK).conservationSpace`. -/
theorem erratum_ferrell_conserved_vector_check (K : (Fin 10 → ℤ) → ℝ)
    (hK : ∀ R ∈ ferrellReactions, 0 < K R) (m : Fin 10 → ℝ)
    (hm : ∀ i : Fin 9, m i.castSucc = (![1, 3, 2, 2, 3, 5, 4, 1, 4] : Fin 9 → ℝ) i) :
    m ∉ (ferrellCompletion K hK).conservationSpace := by
  intro hmem
  have h0 := ((mem_conservationSpace_iff_of_bidir (R := ferrellReducedVec) rfl m).mp hmem) 0
  have hsum : m ⬝ᵥ (fun i ↦ (ferrellReducedVec 0 i : ℝ)) = -m 0 - m 1 + m 2 := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, ferrellReducedVec,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Int.cast_neg, Int.cast_one, Int.cast_zero,
      mul_zero, add_zero, mul_neg, mul_one]
    have h1 : (Fin.succ (0 : Fin 9) : Fin 10) = 1 := rfl
    have h2 : (Fin.succ (Fin.succ (0 : Fin 8)) : Fin 10) = 2 := rfl
    rw [h1, h2]; ring
  have hm0 : m 0 = 1 := by simpa using hm 0
  have hm1 : m 1 = 3 := by simpa using hm 1
  have hm2 : m 2 = 2 := by simpa using hm 2
  rw [hsum, hm0, hm1, hm2] at h0
  norm_num at h0

end Papers.arxiv_2502_17375
