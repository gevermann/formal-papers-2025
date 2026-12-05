module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Phan, Ilie Ugarcovici, "On the Expected
   Duration of a Generalized Bingo Game", arXiv:2511.20932 (v1),
   https://arxiv.org/abs/2511.20932v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2511_20932.Cards
public import Papers.arxiv_2511_20932.PatternFramework

/-!
# Multiplayer Generalized Bingo Duration and Game Variations

This module formalizes under standard Lean axioms the multiplayer generalized `(n, m)`-Bingo
game with `N` simultaneous cards, its conditional probability and expectation formulas given a
card realization, the linearity of the expected game duration with respect to the column range `m`
for fixed cards, the Bernoulli(`p`) marking interpretation, and the full-grid and Four Corners
game variations.

In a game with `N` cards `cards : Fin N → BingoCard n m`, winning lines may overlap or even
coincide across distinct cards. The multiplayer game ends at the first caller draw completing at
least one line in the deduplicated family `multiplayerUniqueLines cards` of unique winning number
sets across all `N` cards, equivalently the minimum of the individual single-card hitting times.
On the joint probability space of `N` uniformly random `(n, m)`-Bingo cards and a uniformly random
caller draw order (`jointMultiplayerMeasure N n m`), conditioning on the realized family of unique
lines (`multiplayerCondMeasure cards`) yields a uniform caller marginal (`callerMeasure`), from
which we establish the conditional CDF, conditional PMF, and exact conditional expectation
`(m * n + 1) * (1 - multiplayerBingoSum cards)`.

## Main declarations

* `Papers.arxiv_2511_20932.multiplayerUniqueLines`,
  `Papers.arxiv_2511_20932.multiplayerBingoCalls`,
  `Papers.arxiv_2511_20932.multiplayerBingoSum`: the deduplicated family $\mathcal{L}_N$ of
  winning lines across `N` cards, the multiplayer hitting time $\mathbf{B}_N$, and the alternating
  pattern-union sum $S_{n,N}$.
* `Papers.arxiv_2511_20932.multiplayerBingoCalls_eq_inf_players`: equivalence between the
  deduplicated-pattern hitting time and the minimum of the `N` players' individual hitting times.
* `Papers.arxiv_2511_20932.jointMultiplayerMeasure`,
  `Papers.arxiv_2511_20932.multiplayerCondMeasure`,
  `Papers.arxiv_2511_20932.map_snd_multiplayerCondMeasure`: joint uniform measure over `N`-card
  tuples and caller orders, conditional probability measure given $\mathcal{L}_N$, and exact
  identification of its caller marginal with `callerMeasure`.
* `Papers.arxiv_2511_20932.multiplayerBingoCdf_cond_eq`,
  `Papers.arxiv_2511_20932.multiplayerBingoPmf_cond_eq`,
  `Papers.arxiv_2511_20932.expectedMultiplayerBingoCalls_eq`,
  `Papers.arxiv_2511_20932.expectedMultiplayerBingoCalls_cond_eq`: exact inclusion-exclusion
  conditional CDF, conditional PMF, and multiplayer expectation formulas.
* `Papers.arxiv_2511_20932.multiplayerBingoSum_widenColumnRange`,
  `Papers.arxiv_2511_20932.expectedMultiplayerBingoCalls_widenColumnRange_linear`: invariance of
  $S_{n,N}$ under widening `m` and affine linearity of $\mathbb{E}[\mathbf{B}_N \mid \mathcal{L}_N]$
  in `m` with slope $n(1 - S_{n,N})$ and intercept $1 - S_{n,N}$.
* `Papers.arxiv_2511_20932.multiplayerNoLineProb`,
  `Papers.arxiv_2511_20932.one_sub_multiplayerBingoSum_eq_integral`,
  `Papers.arxiv_2511_20932.one_sub_multiplayerBingoSum_pos_and_lt_one`,
  `Papers.arxiv_2511_20932.expectedMultiplayerBingoCalls_cond_eq_mul_uniformExpectation`:
  Bernoulli(`p`) unmarked-card polynomial $Q_N(p)$, `[0, 1]` integral representation, strict
  `(0, 1)` bounds, and product expectation identity.
* `Papers.arxiv_2511_20932.multiplayerFullBingoCalls`,
  `Papers.arxiv_2511_20932.expectedMultiplayerFullBingoCalls_eq`,
  `Papers.arxiv_2511_20932.multiplayerFourCornersCalls`,
  `Papers.arxiv_2511_20932.expectedMultiplayerFourCornersCalls_eq`,
  `Papers.arxiv_2511_20932.standardTwoPlayerBingoCards_nondegenerate`: full-grid and Four Corners
  multiplayer variants together with concrete `(N, n, m) = (2, 5, 15)` non-vacuity benchmarks.

## Source correspondence

* Section 4 of `arXiv:2511.20932v1` (`main.tex`, lines 222–311): unique winning lines
  $\mathcal{L}_N$, conditional CDF, conditional PMF, Theorem 2
  ($\mathbb{E}[\mathbf{B}_N \mid \mathcal{L}_N] = (mn + 1)(1 - S_{n,N})$), Remark on independence
  of $S_{n,N}$ from $m$ and linearity in $m$, full-grid numerical validation setup (Table 2), and
  probabilistic interpretation via $Q_N(p)$.
* Section 5 of `arXiv:2511.20932v1` (`main.tex`, lines 322–338): Four Corners multiplayer Bingo
  variation across `N` cards.

## Formalization Notes

None.
-/

public section

open scoped Finset ProbabilityTheory

namespace Papers.arxiv_2511_20932

/-! ### Part 1: Multiplayer unique winning lines, hitting time, and conditional measure -/

/-- The family $\mathcal{L}_N$ of all unique classical Bingo winning number lines across `N`
cards `cards : Fin N → BingoCard n m`. -/
def multiplayerUniqueLines {N n m : ℕ} (cards : Fin N → BingoCard n m) : Finset (Finset ℕ) :=
  Finset.univ.biUnion (fun p : Fin N ↦ cardWinningLines (cards p))

/-- Definitional unfolding of `multiplayerUniqueLines`. -/
theorem multiplayerUniqueLines_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerUniqueLines cards =
      Finset.univ.biUnion (fun p : Fin N ↦ cardWinningLines (cards p)) := by
  rfl

/-- Membership characterization for `multiplayerUniqueLines`. -/
@[simp, grind =]
theorem mem_multiplayerUniqueLines {N n m : ℕ} {cards : Fin N → BingoCard n m} {L : Finset ℕ} :
    L ∈ multiplayerUniqueLines cards ↔ ∃ p : Fin N, L ∈ cardWinningLines (cards p) := by
  simp [multiplayerUniqueLines]

/-- When `0 < N`, the family `multiplayerUniqueLines cards` of unique winning lines is nonempty. -/
theorem multiplayerUniqueLines_nonempty {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    (multiplayerUniqueLines cards).Nonempty := by
  rcases cardWinningLines_nonempty (cards ⟨0, hN⟩) with ⟨L, hL⟩
  exact ⟨L, mem_multiplayerUniqueLines.mpr ⟨⟨0, hN⟩, hL⟩⟩

/-- Every winning line in `multiplayerUniqueLines cards` is contained in `callPool n m`. -/
theorem subset_callPool_of_mem_multiplayerUniqueLines {N n m : ℕ}
    (cards : Fin N → BingoCard n m) {L : Finset ℕ} (hL : L ∈ multiplayerUniqueLines cards) :
    L ⊆ callPool n m := by
  rcases mem_multiplayerUniqueLines.mp hL with ⟨p, hp⟩
  exact subset_callPool_of_mem_cardWinningLines (cards p) hp

/-- When `2 ≤ n`, every winning line in `multiplayerUniqueLines cards` is nonempty. -/
theorem nonempty_of_mem_multiplayerUniqueLines {N n m : ℕ} (hn : 2 ≤ n)
    (cards : Fin N → BingoCard n m) {L : Finset ℕ} (hL : L ∈ multiplayerUniqueLines cards) :
    L.Nonempty := by
  rcases mem_multiplayerUniqueLines.mp hL with ⟨p, hp⟩
  exact nonempty_of_mem_cardWinningLines hn (cards p) hp

/-- Number of caller draws $\mathbf{B}_N$ required until at least one of the `N` players achieves
classical Bingo under caller sequence `σ`. -/
noncomputable def multiplayerBingoCalls {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (σ : CallerOrder (callPool n m)) : ℕ :=
  patternHittingTime (multiplayerUniqueLines cards) σ

/-- Definitional unfolding of `multiplayerBingoCalls`. -/
theorem multiplayerBingoCalls_def {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    multiplayerBingoCalls cards σ = patternHittingTime (multiplayerUniqueLines cards) σ := by
  rfl

/-- The multiplayer game ends at the minimum over all `N` players of each player's individual
card completion time. -/
theorem multiplayerBingoCalls_eq_inf_players {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) (σ : CallerOrder (callPool n m)) :
    multiplayerBingoCalls cards σ =
      (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun p ↦ patternHittingTime (cardWinningLines (cards p)) σ) := by
  have h𝓛 := multiplayerUniqueLines_nonempty hN cards
  have hsub := fun L (hL : L ∈ multiplayerUniqueLines cards) ↦
    subset_callPool_of_mem_multiplayerUniqueLines cards hL
  rw [multiplayerBingoCalls_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun p _ ↦ ?_
    have h𝓛p := cardWinningLines_nonempty (cards p)
    have hsubp := fun L (hL : L ∈ cardWinningLines (cards p)) ↦
      subset_callPool_of_mem_cardWinningLines (cards p) hL
    rcases (patternHittingTime_le_iff h𝓛p hsubp σ _).mp le_rfl with ⟨L, hL, hLsub⟩
    exact (patternHittingTime_le_iff h𝓛 hsub σ _).mpr
      ⟨L, mem_multiplayerUniqueLines.mpr ⟨p, hL⟩, hLsub⟩
  · rcases (patternHittingTime_le_iff h𝓛 hsub σ _).mp le_rfl with ⟨L, hL, hLsub⟩
    rcases mem_multiplayerUniqueLines.mp hL with ⟨p, hp⟩
    have h𝓛p := cardWinningLines_nonempty (cards p)
    have hsubp := fun L' (hL' : L' ∈ cardWinningLines (cards p)) ↦
      subset_callPool_of_mem_cardWinningLines (cards p) hL'
    exact (Finset.inf'_le (fun q ↦ patternHittingTime (cardWinningLines (cards q)) σ)
      (Finset.mem_univ p)).trans ((patternHittingTime_le_iff h𝓛p hsubp σ _).mpr ⟨L, hp, hLsub⟩)

/-- Alternating pattern-union sum $S_{n,N}$ over the family of unique winning lines across `N`
cards. -/
noncomputable def multiplayerBingoSum {N n m : ℕ} (cards : Fin N → BingoCard n m) : ℝ :=
  patternAlternatingSum (multiplayerUniqueLines cards)

/-- Definitional unfolding of `multiplayerBingoSum`. -/
theorem multiplayerBingoSum_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerBingoSum cards = patternAlternatingSum (multiplayerUniqueLines cards) := by
  rfl

/-- Joint uniform probability measure over `N`-tuples of `(n, m)`-Bingo cards and caller draw
sequences over `callPool n m`. -/
noncomputable def jointMultiplayerMeasure (N n m : ℕ) :
    MeasureTheory.Measure ((Fin N → BingoCard n m) × CallerOrder (callPool n m)) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `jointMultiplayerMeasure`. -/
theorem jointMultiplayerMeasure_def (N n m : ℕ) :
    jointMultiplayerMeasure N n m = ProbabilityTheory.uniformOn Set.univ := by
  rfl

/-- When `n ≤ m`, the joint multiplayer sample space is nonempty and `jointMultiplayerMeasure N n m`
is a probability measure. -/
theorem isProbabilityMeasure_jointMultiplayerMeasure (N : ℕ) {n m : ℕ} (hm : n ≤ m) :
    MeasureTheory.IsProbabilityMeasure (jointMultiplayerMeasure N n m) := by
  let ⟨σ₀⟩ := instNonemptyCallerOrder (callPool n m)
  rw [jointMultiplayerMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ
    ⟨(fun _ ↦ canonicalBingoCard hm, σ₀), trivial⟩

/-- Conditional probability measure on the joint `N`-card and caller sample space given that the
realized family of unique winning lines equals `multiplayerUniqueLines cards`. -/
noncomputable def multiplayerCondMeasure {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    MeasureTheory.Measure ((Fin N → BingoCard n m) × CallerOrder (callPool n m)) :=
  (jointMultiplayerMeasure N n m)[|{ω | multiplayerUniqueLines ω.1 = multiplayerUniqueLines cards}]

/-- Definitional unfolding of `multiplayerCondMeasure`. -/
theorem multiplayerCondMeasure_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerCondMeasure cards =
      (jointMultiplayerMeasure N n m)[|
        {ω | multiplayerUniqueLines ω.1 = multiplayerUniqueLines cards}] := by
  rfl

private theorem multiplayerCondMeasure_eq_uniformOn {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerCondMeasure cards =
      ProbabilityTheory.uniformOn
        ({c : Fin N → BingoCard n m |
            multiplayerUniqueLines c = multiplayerUniqueLines cards} ×ˢ Set.univ) := by
  let E : Set ((Fin N → BingoCard n m) × CallerOrder (callPool n m)) :=
    {ω | multiplayerUniqueLines ω.1 = multiplayerUniqueLines cards}
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hcount_lt : MeasureTheory.Measure.count
      (Set.univ : Set ((Fin N → BingoCard n m) × CallerOrder (callPool n m))) ≠ ⊤ :=
    (MeasureTheory.Measure.count_apply_lt_top.mpr Set.finite_univ).ne
  have hprod : E =
      {c : Fin N → BingoCard n m |
        multiplayerUniqueLines c = multiplayerUniqueLines cards} ×ˢ Set.univ := by
    ext ⟨c, σ⟩
    simp [E]
  rw [multiplayerCondMeasure_def, jointMultiplayerMeasure_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_cond_eq_cond_inter' MeasurableSet.univ hE_meas hcount_lt,
    Set.univ_inter, hprod]

/-- Conditioning `jointMultiplayerMeasure N n m` on the realized unique-line family of `cards`
always yields a probability measure, since `cards` itself witnesses nonemptiness of the fiber. -/
instance instIsProbabilityMeasureMultiplayerCondMeasure {N n m : ℕ}
    (cards : Fin N → BingoCard n m) :
    MeasureTheory.IsProbabilityMeasure (multiplayerCondMeasure cards) := by
  let ⟨σ₀⟩ := instNonemptyCallerOrder (callPool n m)
  rw [multiplayerCondMeasure_eq_uniformOn]
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ?_
  exact ⟨(cards, σ₀), rfl, trivial⟩

/-- Under `multiplayerCondMeasure cards`, the marginal distribution of the caller draw sequence
`Prod.snd` is the uniform caller measure `callerMeasure (callPool n m)`. -/
theorem map_snd_multiplayerCondMeasure {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    (multiplayerCondMeasure cards).map Prod.snd = callerMeasure (callPool n m) := by
  classical
  ext T hT
  rw [MeasureTheory.Measure.map_apply measurable_snd hT, multiplayerCondMeasure_eq_uniformOn,
    callerMeasure_def]
  let S : Set (Fin N → BingoCard n m) :=
    {c | multiplayerUniqueLines c = multiplayerUniqueLines cards}
  let Sfin : Finset (Fin N → BingoCard n m) := Set.Finite.toFinset (Set.toFinite S)
  let Tfin : Finset (CallerOrder (callPool n m)) := Set.Finite.toFinset (Set.toFinite T)
  let Ufin : Finset (CallerOrder (callPool n m)) := Finset.univ
  have hS_coe : (Sfin : Set (Fin N → BingoCard n m)) = S := Set.Finite.coe_toFinset _
  have hT_coe : (Tfin : Set (CallerOrder (callPool n m))) = T := Set.Finite.coe_toFinset _
  have hprod_univ : S ×ˢ (Set.univ : Set (CallerOrder (callPool n m))) =
      ((Sfin ×ˢ Ufin : Finset ((Fin N → BingoCard n m) × CallerOrder (callPool n m))) :
        Set ((Fin N → BingoCard n m) × CallerOrder (callPool n m))) := by
    rw [Finset.coe_product, hS_coe, Finset.coe_univ]
  have hpre : Prod.snd ⁻¹' T =
      ((Finset.univ ×ˢ Tfin : Finset ((Fin N → BingoCard n m) × CallerOrder (callPool n m))) :
        Set ((Fin N → BingoCard n m) × CallerOrder (callPool n m))) := by
    rw [Finset.coe_product, Finset.coe_univ, hT_coe]
    ext ⟨c, σ⟩
    simp
  rw [hprod_univ, hpre, ProbabilityTheory.uniformOn_apply_finset]
  have hinter : (Sfin ×ˢ Ufin) ∩ (Finset.univ ×ˢ Tfin) = Sfin ×ˢ Tfin := by
    ext ⟨c, σ⟩
    simp [Ufin]
  have hT_univ : (Set.univ : Set (CallerOrder (callPool n m))) = (Ufin : Set _) := by
    simp [Ufin]
  rw [hinter, hT_univ, ← hT_coe, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_product, Finset.card_product]
  have hS_pos : 0 < #Sfin := Finset.card_pos.mpr ⟨cards, by simp [Sfin, S]⟩
  have hS_ne_zero : (#Sfin : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have hS_ne_top : (#Sfin : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top #Sfin
  push_cast
  exact ENNReal.mul_div_mul_left (#Tfin : ENNReal) (#Ufin : ENNReal) hS_ne_zero hS_ne_top

/-- Any event depending only on the realized unique-line family `multiplayerUniqueLines ω.1` and
the caller sequence `ω.2` has the same conditional probability under `multiplayerCondMeasure cards`
as the fiber event at `multiplayerUniqueLines cards` under `callerMeasure (callPool n m)`. -/
theorem multiplayerCondMeasure_real_eq_callerMeasure {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (P : Finset (Finset ℕ) → CallerOrder (callPool n m) → Prop) :
    (multiplayerCondMeasure cards).real {ω | P (multiplayerUniqueLines ω.1) ω.2} =
      (callerMeasure (callPool n m)).real {σ | P (multiplayerUniqueLines cards) σ} := by
  let E : Set ((Fin N → BingoCard n m) × CallerOrder (callPool n m)) :=
    {ω | multiplayerUniqueLines ω.1 = multiplayerUniqueLines cards}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hinter : E ∩ {ω | P (multiplayerUniqueLines ω.1) ω.2} =
      E ∩ (Prod.snd ⁻¹' {σ | P (multiplayerUniqueLines cards) σ}) := by
    ext ⟨c, σ⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, E]
    exact ⟨fun ⟨hc, hp⟩ ↦ ⟨hc, hc ▸ hp⟩, fun ⟨hc, hp⟩ ↦ ⟨hc, hc.symm ▸ hp⟩⟩
  have hmeas : multiplayerCondMeasure cards {ω | P (multiplayerUniqueLines ω.1) ω.2} =
      callerMeasure (callPool n m) {σ | P (multiplayerUniqueLines cards) σ} := by
    rw [multiplayerCondMeasure_def, ← ProbabilityTheory.cond_inter_self hE, hinter,
      ProbabilityTheory.cond_inter_self hE, ← multiplayerCondMeasure_def,
      ← MeasureTheory.Measure.map_apply measurable_snd (Set.toFinite _).measurableSet,
      map_snd_multiplayerCondMeasure]
  simp only [MeasureTheory.measureReal_def, hmeas]

/-- Integrating any observable `g (multiplayerUniqueLines ω.1) ω.2` against
`multiplayerCondMeasure cards` reduces to integrating `g (multiplayerUniqueLines cards)` against
`callerMeasure (callPool n m)`. -/
theorem integral_multiplayerCondMeasure_eq_callerMeasure {N n m : ℕ}
    (cards : Fin N → BingoCard n m)
    (g : Finset (Finset ℕ) → CallerOrder (callPool n m) → ℝ) :
    ∫ ω, g (multiplayerUniqueLines ω.1) ω.2 ∂(multiplayerCondMeasure cards) =
      ∫ σ, g (multiplayerUniqueLines cards) σ ∂(callerMeasure (callPool n m)) := by
  let E : Set ((Fin N → BingoCard n m) × CallerOrder (callPool n m)) :=
    {ω | multiplayerUniqueLines ω.1 = multiplayerUniqueLines cards}
  have hae : ∀ᵐ ω ∂(multiplayerCondMeasure cards),
      g (multiplayerUniqueLines ω.1) ω.2 = g (multiplayerUniqueLines cards) ω.2 := by
    rw [multiplayerCondMeasure_def]
    exact ProbabilityTheory.ae_cond_of_forall_mem (Set.toFinite E).measurableSet
      (fun ω hω ↦ congrArg (fun 𝓛 ↦ g 𝓛 ω.2) hω)
  rw [MeasureTheory.integral_congr_ae hae, ← map_snd_multiplayerCondMeasure cards,
    MeasureTheory.integral_map measurable_snd.aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]

/-! ### Part 2: Conditional CDF, conditional PMF, and multiplayer expectation formula -/

/-- Fiber cumulative distribution function of `multiplayerBingoCalls` on `callerMeasure`. -/
theorem multiplayerBingoCdf_eq {N n m k : ℕ} (hN : 0 < N) (hk : k ≤ m * n)
    (cards : Fin N → BingoCard n m) :
    (callerMeasure (callPool n m)).real {σ | multiplayerBingoCalls cards σ ≤ k} =
      ∑ Y ∈ (multiplayerUniqueLines cards).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#Y + 1) *
          ((k.choose (patternUnionCard Y) : ℝ) / (m * n).choose (patternUnionCard Y)) := by
  have hk_pool : k ≤ #(callPool n m) := by rwa [card_callPool]
  simpa only [multiplayerBingoCalls_def, card_callPool] using
    patternCdf_eq_sum_choose (multiplayerUniqueLines_nonempty hN cards)
      (fun L hL ↦ subset_callPool_of_mem_multiplayerUniqueLines cards hL) hk_pool

/-- Conditional cumulative distribution function of `multiplayerBingoCalls` given the realized
family of unique winning lines across `N` cards. -/
theorem multiplayerBingoCdf_cond_eq {N n m k : ℕ} (hN : 0 < N) (hk : k ≤ m * n)
    (cards : Fin N → BingoCard n m) :
    (multiplayerCondMeasure cards).real {ω | multiplayerBingoCalls ω.1 ω.2 ≤ k} =
      ∑ Y ∈ (multiplayerUniqueLines cards).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#Y + 1) *
          ((k.choose (patternUnionCard Y) : ℝ) / (m * n).choose (patternUnionCard Y)) :=
  (multiplayerCondMeasure_real_eq_callerMeasure cards
    (fun 𝓛 σ ↦ patternHittingTime 𝓛 σ ≤ k)).trans (multiplayerBingoCdf_eq hN hk cards)

/-- Fiber probability mass function of `multiplayerBingoCalls` on `callerMeasure`. -/
theorem multiplayerBingoPmf_eq {N n m k : ℕ} (hN : 0 < N) (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk : k ≤ m * n) (cards : Fin N → BingoCard n m) :
    (callerMeasure (callPool n m)).real {σ | multiplayerBingoCalls cards σ = k} =
      ∑ Y ∈ (multiplayerUniqueLines cards).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#Y + 1) *
          (((k - 1).choose (patternUnionCard Y - 1) : ℝ) /
            (m * n).choose (patternUnionCard Y)) := by
  have hk_pool : k ≤ #(callPool n m) := by rwa [card_callPool]
  simpa only [multiplayerBingoCalls_def, card_callPool] using
    patternPmf_eq_sum_choose_pred (multiplayerUniqueLines_nonempty hN cards)
      (fun L hL ↦ subset_callPool_of_mem_multiplayerUniqueLines cards hL)
      (fun L hL ↦ nonempty_of_mem_multiplayerUniqueLines hn cards hL) hk1 hk_pool

/-- Conditional probability mass function of `multiplayerBingoCalls` given the realized family of
unique winning lines across `N` cards. -/
theorem multiplayerBingoPmf_cond_eq {N n m k : ℕ} (hN : 0 < N) (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk : k ≤ m * n) (cards : Fin N → BingoCard n m) :
    (multiplayerCondMeasure cards).real {ω | multiplayerBingoCalls ω.1 ω.2 = k} =
      ∑ Y ∈ (multiplayerUniqueLines cards).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#Y + 1) *
          (((k - 1).choose (patternUnionCard Y - 1) : ℝ) /
            (m * n).choose (patternUnionCard Y)) :=
  (multiplayerCondMeasure_real_eq_callerMeasure cards
    (fun 𝓛 σ ↦ patternHittingTime 𝓛 σ = k)).trans (multiplayerBingoPmf_eq hN hn hk1 hk cards)

/-- Expected number of calls to complete an `N`-player `(n, m)`-Bingo game for a fixed `N`-card
configuration `cards`, evaluated against `callerMeasure (callPool n m)`. -/
theorem expectedMultiplayerBingoCalls_eq {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    ∫ σ, (multiplayerBingoCalls cards σ : ℝ) ∂(callerMeasure (callPool n m)) =
      ((m * n : ℝ) + 1) * (1 - multiplayerBingoSum cards) := by
  have h := patternExpectedCalls_eq (multiplayerUniqueLines_nonempty hN cards)
    (fun L hL ↦ subset_callPool_of_mem_multiplayerUniqueLines cards hL)
  simpa only [multiplayerBingoCalls_def, multiplayerBingoSum_def, card_callPool,
    Nat.cast_mul] using h

/-- Conditional expected number of calls $\mathbb{E}[\mathbf{B}_N \mid \mathcal{L}_N] =
(mn + 1)(1 - S_{n,N})$ on `multiplayerCondMeasure cards` given a realization of `N` Bingo cards. -/
theorem expectedMultiplayerBingoCalls_cond_eq {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    ∫ ω, (multiplayerBingoCalls ω.1 ω.2 : ℝ) ∂(multiplayerCondMeasure cards) =
      ((m * n : ℝ) + 1) * (1 - multiplayerBingoSum cards) :=
  (integral_multiplayerCondMeasure_eq_callerMeasure cards
    (fun 𝓛 σ ↦ (patternHittingTime 𝓛 σ : ℝ))).trans (expectedMultiplayerBingoCalls_eq hN cards)

/-! ### Part 3: Independence of $S_{n,N}$ from `m` and linearity in `m` for fixed cards -/

/-- Widening the column range from `m₀` to `m ≥ m₀` on a fixed `N`-tuple of cards relabels every
unique winning line via the injective embedding `widenPoolEmb hm₀ hm`. -/
theorem multiplayerUniqueLines_widenColumnRange {N n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (cards : Fin N → BingoCard n m₀) :
    multiplayerUniqueLines (fun p ↦ (cards p).widenColumnRange hm₀ hm) =
      (multiplayerUniqueLines cards).image (fun L ↦ L.map (widenPoolEmb hm₀ hm)) := by
  ext L'
  simp only [mem_multiplayerUniqueLines, Finset.mem_image, cardWinningLines_widenColumnRange hm₀ hm]
  exact ⟨fun ⟨p, L, hL, hmap⟩ ↦ ⟨L, ⟨p, hL⟩, hmap⟩,
    fun ⟨L, ⟨p, hL⟩, hmap⟩ ↦ ⟨p, L, hL, hmap⟩⟩

/-- For any fixed `N`-card configuration `cards`, the alternating sum `multiplayerBingoSum` is
invariant when widening the column range from `m₀` to `m ≥ m₀`. -/
theorem multiplayerBingoSum_widenColumnRange {N n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (cards : Fin N → BingoCard n m₀) :
    multiplayerBingoSum (fun p ↦ (cards p).widenColumnRange hm₀ hm) =
      multiplayerBingoSum cards := by
  rw [multiplayerBingoSum_def, multiplayerUniqueLines_widenColumnRange hm₀ hm,
    patternAlternatingSum_image_emb, ← multiplayerBingoSum_def]

/-- For any fixed `N`-card configuration `cards` embedded into column range `m ≥ m₀`, the
conditional expected number of calls is an affine-linear function of `m` with slope
`n * (1 - multiplayerBingoSum cards)` and intercept `1 - multiplayerBingoSum cards`. -/
theorem expectedMultiplayerBingoCalls_widenColumnRange_linear {N n m₀ m : ℕ} (hN : 0 < N)
    (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) (cards : Fin N → BingoCard n m₀) :
    ∫ ω, (multiplayerBingoCalls ω.1 ω.2 : ℝ)
        ∂(multiplayerCondMeasure (fun p ↦ (cards p).widenColumnRange hm₀ hm)) =
      ((n : ℝ) * (1 - multiplayerBingoSum cards)) * (m : ℝ) +
        (1 - multiplayerBingoSum cards) := by
  rw [expectedMultiplayerBingoCalls_cond_eq hN, multiplayerBingoSum_widenColumnRange hm₀ hm]
  ring

/-! ### Part 4: Probabilistic interpretation of $1 - S_{n,N}$ -/

/-- Polynomial $Q_N(p)$ giving the probability that no winning line across the `N` cards is
completely marked under independent Bernoulli(`p`) marking. -/
def multiplayerNoLineProb {N n m : ℕ} (cards : Fin N → BingoCard n m) (p : ℝ) : ℝ :=
  markedNonePoly (multiplayerUniqueLines cards) p

/-- Definitional unfolding of `multiplayerNoLineProb`. -/
theorem multiplayerNoLineProb_def {N n m : ℕ} (cards : Fin N → BingoCard n m) (p : ℝ) :
    multiplayerNoLineProb cards p = markedNonePoly (multiplayerUniqueLines cards) p := by
  rfl

/-- Under independent Bernoulli(`p`) marking of `callPool n m`, `multiplayerNoLineProb cards p`
equals the probability that no winning line in `multiplayerUniqueLines cards` is completely marked
`true`. -/
theorem multiplayerNoLineProb_eq_bernoulli {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (p : unitInterval) :
    multiplayerNoLineProb cards (p : ℝ) =
      (bernoulliMarkingMeasure (callPool n m) p).real
        {ω : callPool n m → Bool |
          ∀ L ∈ multiplayerUniqueLines cards, ¬ ∀ x : callPool n m, x.1 ∈ L → ω x = true} := by
  rw [multiplayerNoLineProb_def, ← bernoulliMarkingMeasure_none_eq
    (fun L hL ↦ subset_callPool_of_mem_multiplayerUniqueLines cards hL) p]

/-- Integral representation $1 - S_{n,N} = \int_0^1 Q_N(p)\,dp$. -/
theorem one_sub_multiplayerBingoSum_eq_integral {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    1 - multiplayerBingoSum cards = ∫ p in (0 : ℝ)..1, multiplayerNoLineProb cards p := by
  simpa only [multiplayerBingoSum_def, multiplayerNoLineProb_def] using
    one_sub_patternAlternatingSum_eq_integral (multiplayerUniqueLines cards)

/-- Expectation identity $1 - S_{n,N} = \mathbb{E}[Q_N(p)]$ with respect to the uniform
probability measure on `[0, 1]`. -/
theorem one_sub_multiplayerBingoSum_eq_uniformExpectation {N n m : ℕ}
    (cards : Fin N → BingoCard n m) :
    1 - multiplayerBingoSum cards =
      ∫ p, multiplayerNoLineProb cards p ∂(MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) := by
  simpa only [multiplayerBingoSum_def, multiplayerNoLineProb_def] using
    one_sub_patternAlternatingSum_eq_uniformExpectation (multiplayerUniqueLines cards)

/-- When `0 < N` and `2 ≤ n`, the factor `1 - multiplayerBingoSum cards` lies strictly in
`(0, 1)`. -/
theorem one_sub_multiplayerBingoSum_pos_and_lt_one {N n m : ℕ} (hN : 0 < N) (hn : 2 ≤ n)
    (cards : Fin N → BingoCard n m) :
    0 < 1 - multiplayerBingoSum cards ∧ 1 - multiplayerBingoSum cards < 1 := by
  rw [multiplayerBingoSum_def]
  exact one_sub_patternAlternatingSum_pos_and_lt_one
    (multiplayerUniqueLines_nonempty hN cards)
    (fun L hL ↦ nonempty_of_mem_multiplayerUniqueLines hn cards hL)

/-- Conditional expected multiplayer duration expressed as $(mn + 1)\,\mathbb{E}[Q_N(p)]$, the
product of `(m * n + 1)` and the `[0, 1]`-average probability that no winning line is marked. -/
theorem expectedMultiplayerBingoCalls_cond_eq_mul_uniformExpectation {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    ∫ ω, (multiplayerBingoCalls ω.1 ω.2 : ℝ) ∂(multiplayerCondMeasure cards) =
      ((m * n : ℝ) + 1) *
        ∫ p, multiplayerNoLineProb cards p ∂(MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) := by
  rw [expectedMultiplayerBingoCalls_cond_eq hN,
    one_sub_multiplayerBingoSum_eq_uniformExpectation]

/-! ### Part 5: Full-grid multiplayer variant, Four Corners Bingo, and concrete benchmarks -/

/-- Family of unique full `n`-square winning number lines across `N` cards (without a center free
square). -/
def multiplayerFullUniqueLines {N n m : ℕ} (cards : Fin N → BingoCard n m) : Finset (Finset ℕ) :=
  Finset.univ.biUnion (fun p : Fin N ↦ cardFullWinningLines (cards p))

/-- Definitional unfolding of `multiplayerFullUniqueLines`. -/
theorem multiplayerFullUniqueLines_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerFullUniqueLines cards =
      Finset.univ.biUnion (fun p : Fin N ↦ cardFullWinningLines (cards p)) := by
  rfl

/-- Membership characterization for `multiplayerFullUniqueLines`. -/
@[simp, grind =]
theorem mem_multiplayerFullUniqueLines {N n m : ℕ} {cards : Fin N → BingoCard n m}
    {L : Finset ℕ} :
    L ∈ multiplayerFullUniqueLines cards ↔ ∃ p : Fin N, L ∈ cardFullWinningLines (cards p) := by
  simp [multiplayerFullUniqueLines]

/-- When `0 < N`, `multiplayerFullUniqueLines cards` is nonempty. -/
theorem multiplayerFullUniqueLines_nonempty {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    (multiplayerFullUniqueLines cards).Nonempty := by
  rcases cardFullWinningLines_nonempty (cards ⟨0, hN⟩) with ⟨L, hL⟩
  exact ⟨L, mem_multiplayerFullUniqueLines.mpr ⟨⟨0, hN⟩, hL⟩⟩

/-- Every full winning line in `multiplayerFullUniqueLines cards` lies in `callPool n m`. -/
theorem subset_callPool_of_mem_multiplayerFullUniqueLines {N n m : ℕ}
    (cards : Fin N → BingoCard n m) {L : Finset ℕ} (hL : L ∈ multiplayerFullUniqueLines cards) :
    L ⊆ callPool n m := by
  rcases mem_multiplayerFullUniqueLines.mp hL with ⟨p, hp⟩
  exact subset_callPool_of_mem_cardFullWinningLines (cards p) hp

/-- When `1 ≤ n`, every full winning line in `multiplayerFullUniqueLines cards` is nonempty. -/
theorem nonempty_of_mem_multiplayerFullUniqueLines {N n m : ℕ} (hn : 1 ≤ n)
    (cards : Fin N → BingoCard n m) {L : Finset ℕ} (hL : L ∈ multiplayerFullUniqueLines cards) :
    L.Nonempty := by
  rcases mem_multiplayerFullUniqueLines.mp hL with ⟨p, hp⟩
  exact nonempty_of_mem_cardFullWinningLines hn (cards p) hp

/-- Number of caller draws until at least one player completes a full `n`-square line (without a
center free square). -/
noncomputable def multiplayerFullBingoCalls {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (σ : CallerOrder (callPool n m)) : ℕ :=
  patternHittingTime (multiplayerFullUniqueLines cards) σ

/-- Definitional unfolding of `multiplayerFullBingoCalls`. -/
theorem multiplayerFullBingoCalls_def {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    multiplayerFullBingoCalls cards σ =
      patternHittingTime (multiplayerFullUniqueLines cards) σ := by
  rfl

/-- Alternating pattern-union sum over `multiplayerFullUniqueLines cards`. -/
noncomputable def multiplayerFullBingoSum {N n m : ℕ} (cards : Fin N → BingoCard n m) : ℝ :=
  patternAlternatingSum (multiplayerFullUniqueLines cards)

/-- Definitional unfolding of `multiplayerFullBingoSum`. -/
theorem multiplayerFullBingoSum_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerFullBingoSum cards =
      patternAlternatingSum (multiplayerFullUniqueLines cards) := by
  rfl

/-- Expected number of calls for the full-grid `N`-player `(n, m)`-Bingo variant. -/
theorem expectedMultiplayerFullBingoCalls_eq {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    ∫ σ, (multiplayerFullBingoCalls cards σ : ℝ) ∂(callerMeasure (callPool n m)) =
      ((m * n : ℝ) + 1) * (1 - multiplayerFullBingoSum cards) := by
  have h := patternExpectedCalls_eq (multiplayerFullUniqueLines_nonempty hN cards)
    (fun L hL ↦ subset_callPool_of_mem_multiplayerFullUniqueLines cards hL)
  simpa only [multiplayerFullBingoCalls_def, multiplayerFullBingoSum_def, card_callPool,
    Nat.cast_mul] using h

/-- When `0 < N` and `1 ≤ n`, `1 - multiplayerFullBingoSum cards` lies strictly in `(0, 1)`. -/
theorem one_sub_multiplayerFullBingoSum_pos_and_lt_one {N n m : ℕ} (hN : 0 < N) (hn : 1 ≤ n)
    (cards : Fin N → BingoCard n m) :
    0 < 1 - multiplayerFullBingoSum cards ∧ 1 - multiplayerFullBingoSum cards < 1 := by
  rw [multiplayerFullBingoSum_def]
  exact one_sub_patternAlternatingSum_pos_and_lt_one
    (multiplayerFullUniqueLines_nonempty hN cards)
    (fun L hL ↦ nonempty_of_mem_multiplayerFullUniqueLines hn cards hL)

/-- Widening the column range from `m₀` to `m ≥ m₀` preserves `multiplayerFullBingoSum`. -/
theorem multiplayerFullBingoSum_widenColumnRange {N n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (cards : Fin N → BingoCard n m₀) :
    multiplayerFullBingoSum (fun p ↦ (cards p).widenColumnRange hm₀ hm) =
      multiplayerFullBingoSum cards := by
  have himg : multiplayerFullUniqueLines (fun p ↦ (cards p).widenColumnRange hm₀ hm) =
      (multiplayerFullUniqueLines cards).image (fun L ↦ L.map (widenPoolEmb hm₀ hm)) := by
    ext L'
    simp only [mem_multiplayerFullUniqueLines, Finset.mem_image,
      cardFullWinningLines_widenColumnRange hm₀ hm]
    exact ⟨fun ⟨p, L, hL, hmap⟩ ↦ ⟨L, ⟨p, hL⟩, hmap⟩,
      fun ⟨L, ⟨p, hL⟩, hmap⟩ ↦ ⟨p, L, hL, hmap⟩⟩
  rw [multiplayerFullBingoSum_def, himg, patternAlternatingSum_image_emb,
    ← multiplayerFullBingoSum_def]

/-- Family of unique four-corner number sets across `N` cards for multiplayer Four Corners
Bingo. -/
def multiplayerFourCornersLines {N n m : ℕ} (cards : Fin N → BingoCard n m) : Finset (Finset ℕ) :=
  Finset.univ.image (fun p : Fin N ↦ cardFourCorners (cards p))

/-- Definitional unfolding of `multiplayerFourCornersLines`. -/
theorem multiplayerFourCornersLines_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerFourCornersLines cards =
      Finset.univ.image (fun p : Fin N ↦ cardFourCorners (cards p)) := by
  rfl

/-- Membership characterization for `multiplayerFourCornersLines`. -/
@[simp, grind =]
theorem mem_multiplayerFourCornersLines {N n m : ℕ} {cards : Fin N → BingoCard n m}
    {L : Finset ℕ} :
    L ∈ multiplayerFourCornersLines cards ↔ ∃ p : Fin N, cardFourCorners (cards p) = L := by
  simp [multiplayerFourCornersLines]

/-- When `0 < N`, `multiplayerFourCornersLines cards` is nonempty. -/
theorem multiplayerFourCornersLines_nonempty {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    (multiplayerFourCornersLines cards).Nonempty :=
  ⟨cardFourCorners (cards ⟨0, hN⟩), mem_multiplayerFourCornersLines.mpr ⟨⟨0, hN⟩, rfl⟩⟩

/-- Every four-corner pattern in `multiplayerFourCornersLines cards` lies in `callPool n m`. -/
theorem subset_callPool_of_mem_multiplayerFourCornersLines {N n m : ℕ}
    (cards : Fin N → BingoCard n m) {L : Finset ℕ} (hL : L ∈ multiplayerFourCornersLines cards) :
    L ⊆ callPool n m := by
  rcases mem_multiplayerFourCornersLines.mp hL with ⟨p, rfl⟩
  exact cardFourCorners_subset_callPool (cards p)

/-- When `1 ≤ n`, every four-corner pattern in `multiplayerFourCornersLines cards` is nonempty. -/
theorem nonempty_of_mem_multiplayerFourCornersLines {N n m : ℕ} (hn : 1 ≤ n)
    (cards : Fin N → BingoCard n m) {L : Finset ℕ} (hL : L ∈ multiplayerFourCornersLines cards) :
    L.Nonempty := by
  rcases mem_multiplayerFourCornersLines.mp hL with ⟨p, rfl⟩
  exact cardFourCorners_nonempty hn (cards p)

/-- Number of caller draws required until at least one of the `N` cards has all four corner
numbers called. -/
noncomputable def multiplayerFourCornersCalls {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (σ : CallerOrder (callPool n m)) : ℕ :=
  patternHittingTime (multiplayerFourCornersLines cards) σ

/-- Definitional unfolding of `multiplayerFourCornersCalls`. -/
theorem multiplayerFourCornersCalls_def {N n m : ℕ} (cards : Fin N → BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    multiplayerFourCornersCalls cards σ =
      patternHittingTime (multiplayerFourCornersLines cards) σ := by
  rfl

/-- Alternating pattern-union sum over the unique four-corner sets across `N` cards. -/
noncomputable def multiplayerFourCornersSum {N n m : ℕ} (cards : Fin N → BingoCard n m) : ℝ :=
  patternAlternatingSum (multiplayerFourCornersLines cards)

/-- Definitional unfolding of `multiplayerFourCornersSum`. -/
theorem multiplayerFourCornersSum_def {N n m : ℕ} (cards : Fin N → BingoCard n m) :
    multiplayerFourCornersSum cards =
      patternAlternatingSum (multiplayerFourCornersLines cards) := by
  rfl

/-- Expected number of calls to achieve Four Corners Bingo across `N` cards. -/
theorem expectedMultiplayerFourCornersCalls_eq {N n m : ℕ} (hN : 0 < N)
    (cards : Fin N → BingoCard n m) :
    ∫ σ, (multiplayerFourCornersCalls cards σ : ℝ) ∂(callerMeasure (callPool n m)) =
      ((m * n : ℝ) + 1) * (1 - multiplayerFourCornersSum cards) := by
  have h := patternExpectedCalls_eq (multiplayerFourCornersLines_nonempty hN cards)
    (fun L hL ↦ subset_callPool_of_mem_multiplayerFourCornersLines cards hL)
  simpa only [multiplayerFourCornersCalls_def, multiplayerFourCornersSum_def, card_callPool,
    Nat.cast_mul] using h

/-- When `0 < N` and `1 ≤ n`, `1 - multiplayerFourCornersSum cards` lies strictly in `(0, 1)`. -/
theorem one_sub_multiplayerFourCornersSum_pos_and_lt_one {N n m : ℕ} (hN : 0 < N) (hn : 1 ≤ n)
    (cards : Fin N → BingoCard n m) :
    0 < 1 - multiplayerFourCornersSum cards ∧ 1 - multiplayerFourCornersSum cards < 1 := by
  rw [multiplayerFourCornersSum_def]
  exact one_sub_patternAlternatingSum_pos_and_lt_one
    (multiplayerFourCornersLines_nonempty hN cards)
    (fun L hL ↦ nonempty_of_mem_multiplayerFourCornersLines hn cards hL)

/-- Widening the column range from `m₀` to `m ≥ m₀` preserves `multiplayerFourCornersSum`. -/
theorem multiplayerFourCornersSum_widenColumnRange {N n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (cards : Fin N → BingoCard n m₀) :
    multiplayerFourCornersSum (fun p ↦ (cards p).widenColumnRange hm₀ hm) =
      multiplayerFourCornersSum cards := by
  have himg : multiplayerFourCornersLines (fun p ↦ (cards p).widenColumnRange hm₀ hm) =
      (multiplayerFourCornersLines cards).image (fun L ↦ L.map (widenPoolEmb hm₀ hm)) := by
    ext L'
    simp only [mem_multiplayerFourCornersLines, Finset.mem_image,
      cardFourCorners_widenColumnRange hm₀ hm]
    exact ⟨fun ⟨p, hL⟩ ↦ ⟨cardFourCorners (cards p), ⟨p, rfl⟩, hL⟩,
      fun ⟨L, ⟨p, hLp⟩, hL⟩ ↦ ⟨p, hLp ▸ hL⟩⟩
  rw [multiplayerFourCornersSum_def, himg, patternAlternatingSum_image_emb,
    ← multiplayerFourCornersSum_def]

/-- Expected number of calls for Four Corners Bingo on fixed cards widened to column range `m ≥ m₀`
is affine-linear in `m`. -/
theorem expectedMultiplayerFourCornersCalls_widenColumnRange_linear {N n m₀ m : ℕ} (hN : 0 < N)
    (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) (cards : Fin N → BingoCard n m₀) :
    ∫ σ, (multiplayerFourCornersCalls (fun p ↦ (cards p).widenColumnRange hm₀ hm) σ : ℝ)
        ∂(callerMeasure (callPool n m)) =
      ((n : ℝ) * (1 - multiplayerFourCornersSum cards)) * (m : ℝ) +
        (1 - multiplayerFourCornersSum cards) := by
  rw [expectedMultiplayerFourCornersCalls_eq hN, multiplayerFourCornersSum_widenColumnRange hm₀ hm]
  ring

/-- Concrete two-player pair of distinct standard `(5, 15)`-Bingo cards consisting of the
canonical card and the row-reversed card. -/
def standardTwoPlayerBingoCards : Fin 2 → BingoCard 5 15 :=
  ![canonicalBingoCard (by decide), reversedBingoCard (by decide)]

/-- Definitional unfolding of `standardTwoPlayerBingoCards`. -/
theorem standardTwoPlayerBingoCards_def :
    standardTwoPlayerBingoCards =
      ![canonicalBingoCard (by decide), reversedBingoCard (by decide)] := by
  rfl

/-- On `standardTwoPlayerBingoCards`, the two distinct cards share their first column winning line
`{1, 2, 3, 4, 5}`, witnessing non-trivial line overlap across distinct multiplayer cards. -/
theorem standardTwoPlayerBingoCards_overlap :
    (cardWinningLines (standardTwoPlayerBingoCards 0) ∩
      cardWinningLines (standardTwoPlayerBingoCards 1)).Nonempty := by
  let col0 := gridCol 5 0 \ freeSquares 5
  have hcol0_mem : col0 ∈ bingoGridLines 5 := by
    rw [bingoGridLines_def]
    refine Finset.mem_image.mpr ⟨gridCol 5 0, ?_, rfl⟩
    rw [fullGridLines_def]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
  have hmap_eq : col0.map (standardTwoPlayerBingoCards 0).entryEmb =
      col0.map (standardTwoPlayerBingoCards 1).entryEmb := by
    ext x
    simp only [Finset.mem_map, BingoCard.entryEmb_apply, standardTwoPlayerBingoCards_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, canonicalBingoCard_entry,
      reversedBingoCard_entry, col0, Finset.mem_sdiff, mem_gridCol, mem_freeSquares]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hj, _⟩, rfl⟩
      subst hj
      refine ⟨(⟨4 - i.val, by omega⟩, 0), ⟨rfl, ?_⟩, by dsimp; omega⟩
      simp
    · rintro ⟨⟨i, j⟩, ⟨hj, _⟩, rfl⟩
      subst hj
      refine ⟨(⟨4 - i.val, by omega⟩, 0), ⟨rfl, ?_⟩, rfl⟩
      simp
  refine ⟨col0.map (standardTwoPlayerBingoCards 0).entryEmb, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [cardWinningLines_def]
    exact Finset.mem_image.mpr ⟨col0, hcol0_mem, rfl⟩
  · rw [hmap_eq, cardWinningLines_def]
    exact Finset.mem_image.mpr ⟨col0, hcol0_mem, rfl⟩

/-- Concrete intended-domain non-vacuity benchmark for standard two-player `(5, 15)`-Bingo: there
exist two distinct valid `5 × 5` cards (`Odd 5`, `5 ≤ 15`) whose alternating sum satisfies
`0 < 1 - multiplayerBingoSum cards < 1` and whose conditional expected game duration lies strictly
between `0` and `76`. -/
theorem standardTwoPlayerBingoCards_nondegenerate :
    ∃ cards : Fin 2 → BingoCard 5 15,
      cards 0 ≠ cards 1 ∧
      Odd 5 ∧
      5 ≤ 15 ∧
      (0 < 1 - multiplayerBingoSum cards ∧ 1 - multiplayerBingoSum cards < 1) ∧
      (0 < ∫ ω, (multiplayerBingoCalls ω.1 ω.2 : ℝ) ∂(multiplayerCondMeasure cards) ∧
        ∫ ω, (multiplayerBingoCalls ω.1 ω.2 : ℝ) ∂(multiplayerCondMeasure cards) < 76) := by
  refine ⟨standardTwoPlayerBingoCards, ?_, ⟨2, rfl⟩, by decide, ?_, ?_⟩
  · simpa [standardTwoPlayerBingoCards_def] using
      canonicalBingoCard_ne_reversedBingoCard (n := 5) (m := 15) (by decide) (by decide)
  · exact one_sub_multiplayerBingoSum_pos_and_lt_one (by decide) (by decide)
      standardTwoPlayerBingoCards
  · obtain ⟨hpos, hlt⟩ :=
      one_sub_multiplayerBingoSum_pos_and_lt_one (by decide) (by decide)
        standardTwoPlayerBingoCards
    rw [expectedMultiplayerBingoCalls_cond_eq (by decide) standardTwoPlayerBingoCards]
    norm_num at *
    exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2511_20932
