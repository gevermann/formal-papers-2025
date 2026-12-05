module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.ZeroSum
public import Papers.arxiv_2512_17790.BlueprintPartition
public import Papers.arxiv_2512_17790.PhaseOne
public import Papers.arxiv_2512_17790.PhaseTwo

import PaperLib.Combinatorics.Ramsey.BoundedDegreeLinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem, Degenerate Conjecture, and Ordered Zero-Sum Variant (Sections 1, 7, 10, 11)

Formalization of the main theorem (`Theorem \ref{main}`) and surrounding Section 1 and Section 11
results of Katz, Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`):

- `exists_zeroSum_copy_of_card_eq_card_edgeSet`: termination of `Embedding-Algorithm` and
  extraction of a zero-sum copy when `|Γ₀| = e(G) ≥ 200 * Δ^9` and `|V(G)| ≤ 2 * |Γ₀|`.
- `exists_linear_isZeroSumRamsey_maxDegree`, `exists_linear_zeroSumRamseyNumber_maxDegree`,
  `main_theorem`: linear upper bound `R(G, Γ₀) ≤ C(Δ) * v(G)` for all bounded-degree graphs `G`
  and finite abelian groups `Γ₀` with `|Γ₀| ∣ e(G)` (`Theorem \ref{main}`).
- `exists_linear_zeroSumRamseyNumber_edgeSet_of_no_isolated`: linear bound `R(G, Γ₀) ≤ C * e(G)`
  for graphs without isolated vertices.
- `nonmonotone_zeroSumRamsey_c4_matching`, `zeroSumRamsey_zmod_necessary_and_sufficient`,
  `monochromatic_obstruction_nsmul_ne_zero`: Section 1 non-monotonicity (`R(C₄, ℤ₂) = 4 < 5 =
  R(2K₂, ℤ₂)`) and divisibility/exponent obstructions.
- `abelian_orderedZeroSum_linear`, `boundedDegree_degenerateZeroSum`: Section 11 commutative case
  of `Problem \ref{prob:nonabelian}` and bounded-degree specialization of
  `Conjecture \ref{prob:degenerate}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `\label{embG}` (termination / zero-sum extraction): `exists_zeroSum_copy_of_card_eq_card_edgeSet`.
- `\label{main}`: `exists_linear_isZeroSumRamsey_maxDegree`,
  `exists_linear_zeroSumRamseyNumber_maxDegree`, `main_theorem`,
  `exists_linear_zeroSumRamseyNumber_edgeSet_of_no_isolated`.
- Section 1 (`zero_sum.tex:258, 262`): `nonmonotone_zeroSumRamsey_c4_matching`,
  `zeroSumRamsey_zmod_necessary_and_sufficient`, `monochromatic_obstruction_nsmul_ne_zero`.
- `\label{prob:nonabelian}`, `\label{prob:degenerate}`: `abelian_orderedZeroSum_linear`,
  `boundedDegree_degenerateZeroSum`.

## Formalization notes

See `Papers/arxiv-2512.17790/README.md` (`## Formalization Notes`) for intermediate-step repairs
in `\label{K_partition}`, `\label{R_size}`, `\label{K_size}`, `\label{core_phase_arg}`, and
`\label{vertex_step}`.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. Termination of `Embedding-Algorithm` and Normalized Main Case -/

section AlgorithmTermination

private lemma exists_finderResult
    {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀] [DecidableEq Γ₀]
    {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ)
    (hwb_min : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb.size ≤ wb'.size)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (C_ram : ℕ) (hC_ram : 0 < C_ram)
    (hRam : ∀ N : ℕ, C_ram * Fintype.card V ≤ N →
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin (alpha Δ * beta Δ) ↦ G))
    (hR₀ : phase1Threshold C_ram Δ * Nat.card Γ₀ ≤ Fintype.card R₀)
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)}
    (hK_card : Nat.card Γ₀ ≤ 5 * Δ ^ 6 * K₀.card)
    {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
    {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)}
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ ∧
      Nat.gcd (Nat.gcd p.type₁ p.type₂) (Nat.card Γ₀) = κ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta,
      #(P0.part u) ≤ κ ∧ Disjoint (P0.part u \ {u}) p.vertices)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) [DecidableEq (wb.Γ ⧸ st.H')]
    (hmono : ¬ ∃ (f : G.Copy (⊤ : SimpleGraph R₀)) (g : Γ₀),
      ∀ e : G.edgeSet, c₀ (f.mapEdgeSet e) = g)
    {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF) :
    Nonempty (FinderResult wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj)) := by
  classical
  by_cases hcos :
      HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F)
  · rw [hasNontrivialCoset_iff] at hcos
    obtain ⟨H, r, hH, hr⟩ := hcos
    exact ⟨⟨stF, f_run, H, r, hH, hr⟩⟩
  · have hK_ne := run.finder_K_nonempty hΔ hn hK_card hm f_run hcos
    obtain ⟨pair, hpair⟩ := hK_ne
    have hbr : Nonempty
        (BlueprintRealization wb.Γ st.H' stF.R (finderColoring wb st.H') wb.C pair P0
          st.effLam) := by
      cases heff : st.inPhase1Eff
      · have hR₀_v : vertexThreshold Δ * Nat.card Γ₀ ≤ Fintype.card R₀ :=
          (Nat.mul_le_mul_right _ (vertexThreshold_le_phase1Threshold hΔ C_ram)).trans hR₀
        exact nonempty_blueprintRealization_phase2 wb hwb_min hΔ hn hκ hκ_le hR₀_v hdeg
          hP0_κ hT_mul h0max run heff hm f_run hcos hpair
      · exact nonempty_blueprintRealization_phase1 wb hwb_min hΔ hn hκ hκ_le hV C_ram hC_ram
          hRam hR₀ hdeg hP0_κ hT_mul h0max run heff hm f_run hcos hpair hmono
    obtain ⟨br⟩ := hbr
    exact exists_finderResult wb hwb_min hΔ hn hκ hκ_le hV C_ram hC_ram hRam hR₀ hK_card hdeg
      hP0_κ hT_mul h0max run hm hmono (FinderRun.step f_run hcos pair hpair br rfl)
termination_by stF.K.card
decreasing_by
  rw [FinderState.step_K]
  exact Finset.card_erase_lt_of_mem hpair

private lemma exists_terminal_algoRun
    {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀] [DecidableEq Γ₀]
    {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ)
    (hwb_min : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb.size ≤ wb'.size)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (C_ram : ℕ) (hC_ram : 0 < C_ram)
    (hRam : ∀ N : ℕ, C_ram * Fintype.card V ≤ N →
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin (alpha Δ * beta Δ) ↦ G))
    (hR₀ : phase1Threshold C_ram Δ * Nat.card Γ₀ ≤ Fintype.card R₀)
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)}
    (hK_card : Nat.card Γ₀ ≤ 5 * Δ ^ 6 * K₀.card)
    {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
    {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)}
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ ∧
      Nat.gcd (Nat.gcd p.type₁ p.type₂) (Nat.card Γ₀) = κ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta,
      #(P0.part u) ≤ κ ∧ Disjoint (P0.part u \ {u}) p.vertices)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    (hmono : ¬ ∃ (f : G.Copy (⊤ : SimpleGraph R₀)) (g : Γ₀),
      ∀ e : G.edgeSet, c₀ (f.mapEdgeSet e) = g)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) :
    ∃ final : AlgoPhaseState wb P0 K₀ Δ,
      Nonempty (AlgoRun wb P0 K₀ Δ hK_pw hP0_disj final) ∧ Nat.card (wb.Γ ⧸ final.H') = 1 := by
  classical
  by_cases hm : 1 < Nat.card (wb.Γ ⧸ st.H')
  · let := Classical.decEq (wb.Γ ⧸ st.H')
    obtain ⟨res⟩ := exists_finderResult wb hwb_min hΔ hn hκ hκ_le hV C_ram hC_ram hRam hR₀
      hK_card hdeg hP0_κ hT_mul h0max run hm hmono (FinderRun.init rfl)
    exact exists_terminal_algoRun wb hwb_min hΔ hn hκ hκ_le hV C_ram hC_ram hRam hR₀ hK_card
      hdeg hP0_κ hT_mul h0max hmono (AlgoRun.step run hm res rfl)
  · exact ⟨st, ⟨run⟩, Nat.le_antisymm (Nat.le_of_not_lt hm) Nat.card_pos⟩
termination_by Nat.card (wb.Γ ⧸ st.H')
decreasing_by
  rw [AlgoPhaseState.step_H']
  exact natCard_quotient_liftSubgroup_lt st.H' res.H_ne_bot

/-- Normalized main case: when `2 ≤ Δ`, `G.maxDegree ≤ Δ`, `200 * Δ ^ 9 ≤ Nat.card Γ₀`,
`Nat.card Γ₀ = Fintype.card G.edgeSet`, `Fintype.card V ≤ 2 * Nat.card Γ₀`, and `R₀` satisfies the
Phase 1 Ramsey and vertex thresholds, every `Γ₀`-edge labeling of `⊤ : SimpleGraph R₀` contains a
zero-sum copy of `G`. -/
theorem exists_zeroSum_copy_of_card_eq_card_edgeSet
    {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [instE : Fintype G.edgeSet] [Fintype R₀] [AddCommGroup Γ₀] [Finite Γ₀]
    {Δ C_ram : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀)
    (hcard_eq : Nat.card Γ₀ = Fintype.card G.edgeSet)
    (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (hC_ram : 0 < C_ram)
    (hRam : ∀ N : ℕ, C_ram * Fintype.card V ≤ N →
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin (alpha Δ * beta Δ) ↦ G))
    (hR₀ : phase1Threshold C_ram Δ * Nat.card Γ₀ ≤ Fintype.card R₀)
    (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) :
    ∃ f : G.Copy (⊤ : SimpleGraph R₀), f.edgeSum c₀ = 0 := by
  classical
  obtain rfl := Subsingleton.elim instE G.fintypeEdgeSet
  by_contra hno_zero
  have hmono : ¬ ∃ (f : G.Copy (⊤ : SimpleGraph R₀)) (g : Γ₀),
      ∀ e : G.edgeSet, c₀ (f.mapEdgeSet e) = g := by
    rintro ⟨f, g, hg⟩
    refine hno_zero ⟨f, ?_⟩
    rw [SimpleGraph.Copy.edgeSum_eq_sum]
    have hsum : ∑ e : G.edgeSet, c₀ (f.mapEdgeSet e) = Fintype.card G.edgeSet • g := by
      rw [Finset.sum_congr rfl fun e _ ↦ hg e, Finset.sum_const, Finset.card_univ]
    rw [hsum, ← hcard_eq, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard g)]
  have hn20 : 20 * Δ ^ 7 ≤ Fintype.card G.edgeSet := by
    have hpow : 20 * Δ ^ 7 ≤ 200 * Δ ^ 9 := by
      have : 1 ≤ Δ ^ 2 := Nat.one_le_pow 2 Δ (by omega)
      calc 20 * Δ ^ 7 ≤ 20 * Δ ^ 7 * (10 * Δ ^ 2) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = 200 * Δ ^ 9 := by ring
    exact hpow.trans (hn.trans_eq hcard_eq)
  obtain ⟨κ', K₀, P0, hκ'_pos, hκ'_le, hκ_pos, hκ_le, _, hκ_dvd_e, _, _, hK_card_e,
      hK_deg_e, hK_pw, hP0_dvd, hP0_disj, hP0_κ_raw, hiota, hP0_lt⟩ :=
    exists_blueprint_pool_and_partition G hΔ hdeg hn20
  let κ := Nat.gcd κ' (Fintype.card G.edgeSet)
  have hK_card : Nat.card Γ₀ ≤ 5 * Δ ^ 6 * K₀.card := hcard_eq.symm ▸ hK_card_e
  have hK_deg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ ∧
      Nat.gcd (Nat.gcd p.type₁ p.type₂) (Nat.card Γ₀) = κ := fun p hp ↦ by
    have hp' := hK_deg_e p hp
    exact ⟨hp'.1, hp'.2.1, hcard_eq.symm ▸ hp'.2.2.2⟩
  have hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta,
      #(P0.part u) ≤ κ ∧ Disjoint (P0.part u \ {u}) p.vertices :=
    fun p hp u hu ↦ ⟨(hP0_κ_raw p hp u hu).1, (hP0_κ_raw p hp u hu).2 p hp⟩
  obtain ⟨wb, hwb_min, hT_mul, h0max_raw⟩ := exists_min_wellBehavedTuple c₀ Δ κ (by omega)
  have h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card :=
    fun hR ↦ (h0max_raw hR).2
  obtain ⟨final, ⟨run_final⟩, hcard1⟩ := exists_terminal_algoRun (hK_pw := hK_pw)
    (hP0_disj := hP0_disj) wb hwb_min hΔ hn hκ_pos hκ_le hV C_ram hC_ram hRam hR₀ hK_card
    hK_deg hP0_κ hT_mul h0max hmono (AlgoRun.init rfl)
  have hR₀_v : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤
      Fintype.card R₀ := by
    rw [← vertexThreshold_def]
    exact (Nat.mul_le_mul_right _ (vertexThreshold_le_phase1Threshold hΔ C_ram)).trans hR₀
  have hR_size := run_final.eight_mul_sq_card_le_R hR₀_v hΔ hn hκ_pos hκ_le
    (fun p hp ↦ ⟨(hK_deg p hp).1, (hK_deg p hp).2.1⟩) (fun p hp u hu ↦ (hP0_κ p hp u hu).1)
    hT_mul h0max
  have hP0_card : ∀ π ∈ P0.parts, #π ≤ 2 * Δ ^ 2 := fun π hπ ↦ by
    have := hP0_lt π hπ; nlinarith
  have hdvd : Nat.card Γ₀ ∣ Fintype.card G.edgeSet := hcard_eq ▸ dvd_rfl
  obtain ⟨f, hf⟩ := exists_zeroSum_copy_of_algoRun final hcard1 (by omega) hV hdvd hK_pw hP0_disj
    hiota hP0_card hP0_dvd hR_size
  exact hno_zero ⟨f, hf⟩

end AlgorithmTermination

/-! ### 2. Main Linear Zero-Sum Ramsey Theorem (`Theorem \ref{main}`) -/

section MainTheorem

universe u v w

/-- Linear zero-sum Ramsey arrow theorem for bounded-degree graphs: for every `Δ : ℕ`, there exists
`C > 0` depending only on `Δ` such that every finite graph `G` with `G.maxDegree ≤ Δ` and every
finite additive abelian group `Γ₀` with `|Γ₀| ∣ |E(G)|` satisfy
`G.IsZeroSumRamsey R₀ Γ₀` whenever `C * Fintype.card W ≤ Fintype.card R₀`. -/
theorem exists_linear_isZeroSumRamsey_maxDegree (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} {Γ₀ : Type v} [Fintype W] [AddCommGroup Γ₀] [Finite Γ₀]
      (G : SimpleGraph W) [DecidableRel G.Adj] [Fintype G.edgeSet],
      G.maxDegree ≤ Δ → Nat.card Γ₀ ∣ Fintype.card G.edgeSet →
      ∀ {R₀ : Type w} [Fintype R₀], C * Fintype.card W ≤ Fintype.card R₀ →
        G.IsZeroSumRamsey R₀ Γ₀ := by
  let Δ' : ℕ := max Δ 2
  have hΔ' : 2 ≤ Δ' := le_max_right Δ 2
  obtain ⟨C_small, hC_small, hCRST_small⟩ :=
    SimpleGraph.exists_linear_isEdgeRamsey_maxDegree.{u, w} (200 * Δ' ^ 9) Δ'
      (by have : 1 ≤ Δ' ^ 9 := Nat.one_le_pow 9 Δ' (by omega); omega)
  have hαβ_pos : 1 ≤ alpha Δ' * beta Δ' := by
    have hα_pos := alpha_pos (by omega : 1 ≤ Δ')
    have hβ_pos := beta_pos (by omega : 1 ≤ Δ')
    exact Nat.mul_pos hα_pos hβ_pos
  obtain ⟨C_ram, hC_ram, hCRST_main⟩ :=
    SimpleGraph.exists_linear_isEdgeRamsey_maxDegree.{u, 0} (alpha Δ' * beta Δ') Δ' hαβ_pos
  let C : ℕ := max 1 (max C_small (Δ' * phase1Threshold C_ram Δ'))
  have hC_pos : 0 < C := lt_of_lt_of_le (by omega) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {W} {Γ₀} _ _ _ G _ instE hdeg hdvd {R₀} _ hR₀ ↦ ?_⟩
  obtain rfl := Subsingleton.elim instE G.fintypeEdgeSet
  have hdeg' : G.maxDegree ≤ Δ' := hdeg.trans (le_max_left Δ 2)
  set e : ℕ := Fintype.card G.edgeSet
  by_cases he0 : e = 0
  · rw [isZeroSumRamsey_iff_exists_copy_edgeSum]
    intro c₀
    have hW_le : Fintype.card W ≤ Fintype.card R₀ :=
      (Nat.le_mul_of_pos_left _ hC_pos).trans hR₀
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hW_le
    let f : G.Copy (⊤ : SimpleGraph R₀) := ⟨⟨g, fun {u v} huv ↦ g.injective.ne (G.ne_of_adj huv)⟩,
      g.injective⟩
    refine ⟨f, ?_⟩
    have hempty : IsEmpty G.edgeSet := Fintype.card_eq_zero_iff.mp he0
    rw [SimpleGraph.Copy.edgeSum_eq_sum, Fintype.sum_empty]
  · have he_pos : 0 < e := Nat.pos_of_ne_zero he0
    by_cases he_small : e < 200 * Δ' ^ 9
    · rw [isZeroSumRamsey_iff_exists_copy_edgeSum]
      intro c₀
      have hC_small_le : C_small * Fintype.card W ≤ Fintype.card R₀ :=
        (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))).trans hR₀
      have hRam_s : (⊤ : SimpleGraph R₀).IsEdgeRamsey (fun _ : Fin (200 * Δ' ^ 9) ↦ G) :=
        hCRST_small G hdeg' hC_small_le
      let : Fintype Γ₀ := Fintype.ofFinite Γ₀
      have hΓ_le : Fintype.card Γ₀ ≤ 200 * Δ' ^ 9 := by
        rw [← Nat.card_eq_fintype_card]
        exact (Nat.le_of_dvd he_pos hdvd).trans he_small.le
      let ι : Γ₀ ↪ Fin (200 * Δ' ^ 9) :=
        (Fintype.equivFin Γ₀).toEmbedding.trans (Fin.castLEEmb hΓ_le)
      let c₀' : SimpleGraph.TopEdgeLabeling R₀ (Fin (200 * Δ' ^ 9)) := c₀.compRight ι
      obtain ⟨k₀, ⟨g_copy⟩⟩ := (SimpleGraph.isEdgeRamsey_iff.mp hRam_s) c₀'
      let f : G.Copy (⊤ : SimpleGraph R₀) :=
        (SimpleGraph.Copy.ofLE _ _ (SimpleGraph.EdgeLabeling.labelGraph_le c₀')).comp g_copy
      have he_nonempty : Nonempty G.edgeSet := Fintype.card_pos_iff.mp he_pos
      let e₀ : G.edgeSet := Classical.arbitrary G.edgeSet
      let g₀ : Γ₀ := c₀ (f.mapEdgeSet e₀)
      have hconst : ∀ edge : G.edgeSet, c₀ (f.mapEdgeSet edge) = g₀ := by
        rintro ⟨ed, hed⟩
        induction ed using Sym2.inductionOn with | hf u v =>
        have hcol_uv : c₀' (f.mapEdgeSet ⟨s(u, v), hed⟩) = k₀ :=
          ((SimpleGraph.EdgeLabeling.labelGraph_adj (g_copy u) (g_copy v)).mp
            (g_copy.toHom.map_adj hed)).2
        have hcol_e₀ : c₀' (f.mapEdgeSet e₀) = k₀ := by
          rcases e₀ with ⟨ed₀, hed₀⟩
          induction ed₀ using Sym2.inductionOn with | hf u₀ v₀ =>
          exact ((SimpleGraph.EdgeLabeling.labelGraph_adj (g_copy u₀) (g_copy v₀)).mp
            (g_copy.toHom.map_adj hed₀)).2
        have huv_eq : c₀' (f.mapEdgeSet ⟨s(u, v), hed⟩) = c₀' (f.mapEdgeSet e₀) :=
          hcol_uv.trans hcol_e₀.symm
        simp only [c₀', SimpleGraph.EdgeLabeling.compRight_apply] at huv_eq
        exact ι.injective huv_eq
      refine ⟨f, ?_⟩
      rw [SimpleGraph.Copy.edgeSum_eq_sum, Finset.sum_congr rfl fun edge _ ↦ hconst edge,
        Finset.sum_const, Finset.card_univ]
      obtain ⟨m, hm⟩ := hdvd
      change e • g₀ = 0
      rw [hm, mul_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard g₀),
        smul_zero]
    · have he_ge : 200 * Δ' ^ 9 ≤ e := Nat.le_of_not_lt he_small
      classical
      let S : Set W := {w : W | 0 < G.degree w}
      let G' : SimpleGraph S := G.induce S
      have hmax' : G'.maxDegree ≤ Δ' := (maxDegree_induce_nonIsolated_le G).trans hdeg'
      have hcard_e' : Fintype.card G'.edgeSet = e := card_edgeSet_induce_nonIsolated G
      have hS_card : Fintype.card S ≤ 2 * e := card_nonIsolated_le_twice_card_edgeSet G
      let q : ℕ := e / Nat.card Γ₀
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd he_pos hdvd) Nat.card_pos
      have hq_mul : Nat.card Γ₀ * q = e := Nat.mul_div_cancel' hdvd
      have : NeZero q := ⟨Nat.ne_of_gt hq_pos⟩
      let Γ : Type v := Γ₀ × ZMod q
      have hΓ_card : Nat.card Γ = e := by
        rw [Nat.card_prod, Nat.card_zmod, hq_mul]
      have hn' : 200 * Δ' ^ 9 ≤ Nat.card Γ := hΓ_card ▸ he_ge
      have hV' : Fintype.card S ≤ 2 * Nat.card Γ := hΓ_card ▸ hS_card
      have he_le_mul : e ≤ Δ' * Fintype.card W := by
        have hsum : ∑ w : W, G.degree w = 2 * e := by
          rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card]
        have hsum_le : ∑ w : W, G.degree w ≤ Δ' * Fintype.card W := by
          calc ∑ w : W, G.degree w ≤ ∑ _w : W, Δ' :=
                Finset.sum_le_sum fun w _ ↦ (G.degree_le_maxDegree w).trans hdeg'
            _ = Fintype.card W * Δ' := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ = Δ' * Fintype.card W := mul_comm _ _
        omega
      have hR₀' : phase1Threshold C_ram Δ' * Nat.card Γ ≤ Fintype.card R₀ := by
        calc phase1Threshold C_ram Δ' * Nat.card Γ
            ≤ phase1Threshold C_ram Δ' * (Δ' * Fintype.card W) :=
              Nat.mul_le_mul_left _ (hΓ_card ▸ he_le_mul)
          _ = (Δ' * phase1Threshold C_ram Δ') * Fintype.card W := by ring
          _ ≤ C * Fintype.card W :=
              Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))
          _ ≤ Fintype.card R₀ := hR₀
      have hRam' : ∀ N : ℕ, C_ram * Fintype.card S ≤ N →
          (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin (alpha Δ' * beta Δ') ↦ G') :=
        fun N hN ↦ hCRST_main G' hmax' (by simpa [Fintype.card_fin] using hN)
      have hZSR_prod : G'.IsZeroSumRamsey R₀ Γ := by
        rw [isZeroSumRamsey_iff_exists_copy_edgeSum]
        intro c'
        exact exists_zeroSum_copy_of_card_eq_card_edgeSet hΔ' hmax' hn'
          (hΓ_card.trans hcard_e'.symm) hV' hC_ram hRam' hR₀' c'
      have hZSR_G' : G'.IsZeroSumRamsey R₀ Γ₀ :=
        hZSR_prod.of_addMonoidHom_injective (AddMonoidHom.inl Γ₀ (ZMod q))
          fun _ _ h ↦ (Prod.ext_iff.mp h).1
      have hW_le : Fintype.card W ≤ Fintype.card R₀ :=
        (Nat.le_mul_of_pos_left _ hC_pos).trans hR₀
      exact isZeroSumRamsey_of_induce_nonIsolated G hZSR_G' hW_le

/-- Linear upper bound on the zero-sum Ramsey number of bounded-degree graphs: for every `Δ : ℕ`,
there exists `C > 0` such that every finite graph `G` with `G.maxDegree ≤ Δ` and every finite
additive abelian group `Γ₀` with `|Γ₀| ∣ |E(G)|` satisfy
`zeroSumRamseyNumber G Γ₀ ≤ C * Fintype.card W`. -/
theorem exists_linear_zeroSumRamseyNumber_maxDegree (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} {Γ₀ : Type v} [Fintype W] [AddCommGroup Γ₀] [Finite Γ₀]
      (G : SimpleGraph W) [DecidableRel G.Adj] [Fintype G.edgeSet],
      G.maxDegree ≤ Δ → Nat.card Γ₀ ∣ Fintype.card G.edgeSet →
      zeroSumRamseyNumber G Γ₀ ≤ C * Fintype.card W := by
  obtain ⟨C, hC_pos, hZSR⟩ := exists_linear_isZeroSumRamsey_maxDegree.{u, v, 0} Δ
  refine ⟨C, hC_pos, fun {W} {Γ₀} _ _ _ G _ _ hdeg hdvd ↦
    (zeroSumRamseyNumber_le_iff_of_dvd_card hdvd).mpr ?_⟩
  exact hZSR G hdeg hdvd (R₀ := Fin (C * Fintype.card W)) (by simp [Fintype.card_fin])

/-- Main theorem of Katz, Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`): for every `Δ : ℕ`
(in particular `Δ ≥ 1`), there exists `C > 0` depending only on `Δ` such that every finite graph `G`
on `W` with `G.maxDegree = Δ` and every finite additive abelian group `Γ₀` with `|Γ₀| ∣ |E(G)|`
satisfy `zeroSumRamseyNumber G Γ₀ ≤ C * Fintype.card W`. -/
theorem main_theorem (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} {Γ₀ : Type v} [Fintype W] [AddCommGroup Γ₀] [Finite Γ₀]
      (G : SimpleGraph W) [DecidableRel G.Adj] [Fintype G.edgeSet],
      G.maxDegree = Δ → Nat.card Γ₀ ∣ Fintype.card G.edgeSet →
      zeroSumRamseyNumber G Γ₀ ≤ C * Fintype.card W := by
  obtain ⟨C, hC_pos, hZSR⟩ := exists_linear_zeroSumRamseyNumber_maxDegree.{u, v} Δ
  exact ⟨C, hC_pos, fun {W} {Γ₀} _ _ _ G _ _ hdeg hdvd ↦ hZSR G hdeg.le hdvd⟩

/-- Linear upper bound in terms of the edge count `|E(G)|` for bounded-degree graphs without
isolated vertices. -/
theorem exists_linear_zeroSumRamseyNumber_edgeSet_of_no_isolated (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} {Γ₀ : Type v} [Fintype W] [AddCommGroup Γ₀] [Finite Γ₀]
      (G : SimpleGraph W) [DecidableRel G.Adj] [Fintype G.edgeSet],
      G.maxDegree ≤ Δ → (∀ w : W, 0 < G.degree w) → Nat.card Γ₀ ∣ Fintype.card G.edgeSet →
      zeroSumRamseyNumber G Γ₀ ≤ C * Fintype.card G.edgeSet := by
  obtain ⟨C, hC_pos, hZSR⟩ := exists_linear_zeroSumRamseyNumber_maxDegree.{u, v} Δ
  refine ⟨2 * C, by positivity, fun {W} {Γ₀} _ _ _ G _ instE hdeg hno_iso hdvd ↦ ?_⟩
  obtain rfl := Subsingleton.elim instE G.fintypeEdgeSet
  have hW_le : Fintype.card W ≤ 2 * Fintype.card G.edgeSet := by
    have hsum : ∑ w : W, G.degree w = 2 * Fintype.card G.edgeSet := by
      rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card]
    calc Fintype.card W = ∑ _w : W, 1 := by simp
      _ ≤ ∑ w : W, G.degree w := Finset.sum_le_sum fun w _ ↦ hno_iso w
      _ = 2 * Fintype.card G.edgeSet := hsum
  exact (hZSR G hdeg hdvd).trans
    ((Nat.mul_le_mul_left C hW_le).trans_eq (by ring))

end MainTheorem

/-! ### 3. Section 1 Non-Monotonicity, Divisibility, and Section 11 Variants -/

section RemarksAndFurtherWork

universe u v

/-- Non-monotonicity of zero-sum Ramsey numbers under target graph containment: `2K₂ ⊑ C₄`,
`K₄` is zero-sum Ramsey for `(C₄, ZMod 2)` but not for `(2K₂, ZMod 2)`, and
`R(C₄, ZMod 2) = 4 < 5 = R(2K₂, ZMod 2)`. -/
theorem nonmonotone_zeroSumRamsey_c4_matching :
    (cycleGraph 4)ᶜ ⊑ cycleGraph 4 ∧
      (cycleGraph 4).IsZeroSumRamsey (Fin 4) (ZMod 2) ∧
      ¬ (cycleGraph 4)ᶜ.IsZeroSumRamsey (Fin 4) (ZMod 2) ∧
      zeroSumRamseyNumber (cycleGraph 4) (ZMod 2) = 4 ∧
      zeroSumRamseyNumber (cycleGraph 4)ᶜ (ZMod 2) = 5 :=
  ⟨exists_isZeroSumRamsey_nonmonotone.1, exists_isZeroSumRamsey_nonmonotone.2.1,
    exists_isZeroSumRamsey_nonmonotone.2.2.1, zeroSumRamseyNumber_cycleGraph_four_zmod_two,
    zeroSumRamseyNumber_compl_cycleGraph_four_zmod_two⟩

/-- Necessary and sufficient divisibility criterion for cyclic groups `ZMod d` (`d ≥ 1`). -/
theorem zeroSumRamsey_zmod_necessary_and_sufficient {W : Type*} [Finite W]
    (G : SimpleGraph W) [Fintype G.edgeSet] {d : ℕ} [NeZero d] :
    (∃ N : ℕ, G.IsZeroSumRamsey (Fin N) (ZMod d)) ↔
      d ∣ Fintype.card G.edgeSet :=
  exists_isZeroSumRamsey_zmod_iff

/-- Monochromatic obstruction when `|E(G)|` does not annihilate `M`: no complete graph is
zero-sum Ramsey for `(G, M)`. -/
theorem monochromatic_obstruction_nsmul_ne_zero {V W M : Type*} [AddCommMonoid M]
    (G : SimpleGraph W) [Fintype G.edgeSet] (hm : ∃ m : M, Fintype.card G.edgeSet • m ≠ 0) :
    ¬ G.IsZeroSumRamsey V M :=
  not_isZeroSumRamsey_of_exists_nsmul_ne_zero G hm

/-- Commutative specialization of `SimpleGraph.BoundedDegreeOrderedZeroSumProblem`: for every
`Δ : ℕ`, there exists `C > 0` such that for every finite graph `G` with `G.maxDegree ≤ Δ`, every
finite commutative group `M` with `|M| ∣ |E(G)|`, and every edge ordering `σ`, the ordered
zero-sum Ramsey number satisfies `orderedZeroSumRamseyNumber G M σ ≤ C * Fintype.card W`. -/
theorem abelian_orderedZeroSum_linear (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} {M : Type v} [Fintype W] [CommGroup M] [Finite M]
      (G : SimpleGraph W) [DecidableRel G.Adj] [Fintype G.edgeSet]
      (σ : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet), G.maxDegree ≤ Δ →
      Nat.card M ∣ Fintype.card G.edgeSet →
      orderedZeroSumRamseyNumber G M σ ≤ C * Fintype.card W := by
  obtain ⟨C, hC_pos, hZSR⟩ := exists_linear_zeroSumRamseyNumber_maxDegree.{u, v} Δ
  refine ⟨C, hC_pos, fun {W} {M} _ _ _ G _ _ σ hdeg hdvd ↦ ?_⟩
  have hord_iff : ∀ N : ℕ,
      (⊤ : SimpleGraph (Fin N)).IsOrderedZeroSumRamsey G M σ ↔
        G.IsZeroSumRamsey (Fin N) (Additive M) := fun N ↦ by
    rw [isOrderedZeroSumRamsey_iff, isZeroSumRamsey_iff_exists_copy_edgeSum]
    have hprod (C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling M)
        (f : G.Copy (⊤ : SimpleGraph (Fin N))) :
        Additive.ofMul (List.ofFn fun i ↦ C (f.mapEdgeSet (σ i))).prod =
          f.edgeSum (C.compRight Additive.ofMul) := by
      rw [Fin.prod_ofFn, ofMul_prod, SimpleGraph.Copy.edgeSum_eq_sum]
      simpa [SimpleGraph.EdgeLabeling.compRight_apply] using
        Fintype.sum_equiv σ (fun i ↦ Additive.ofMul (C (f.mapEdgeSet (σ i))))
          (fun e ↦ Additive.ofMul (C (f.mapEdgeSet e))) fun _ ↦ rfl
    refine ⟨fun h C_add ↦ ?_, fun h C_mul ↦ ?_⟩
    · obtain ⟨f, hf⟩ := h (C_add.compRight Additive.toMul)
      have h0 := congrArg Additive.ofMul hf
      rw [hprod, ofMul_one] at h0
      exact ⟨f, (show (C_add.compRight Additive.toMul).compRight Additive.ofMul = C_add from
        by ext e; rfl) ▸ h0⟩
    · obtain ⟨f, hf⟩ := h (C_mul.compRight Additive.ofMul)
      exact ⟨f, Additive.ofMul.injective (by rw [hprod, ofMul_one]; exact hf)⟩
  have heq : orderedZeroSumRamseyNumber G M σ = zeroSumRamseyNumber G (Additive M) := by
    simp only [orderedZeroSumRamseyNumber_def, zeroSumRamseyNumber_def]
    congr 1; ext N; exact hord_iff N
  rw [heq]
  have hdvd' : Nat.card (Additive M) ∣ Fintype.card G.edgeSet :=
    (Nat.card_congr Additive.ofMul).symm ▸ hdvd
  exact hZSR G hdeg hdvd'

/-- The bounded-degree subcase of `SimpleGraph.DegenerateZeroSumLinearConjecture` holds
unconditionally under standard Lean axioms (`G.maxDegree ≤ d` implies `G.IsSubgraphDegenerate d`).
-/
theorem boundedDegree_degenerateZeroSum (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} {M : Type v} [Fintype W] [AddCommGroup M] [Finite M]
      (G : SimpleGraph W) [DecidableRel G.Adj] [Fintype G.edgeSet],
      G.maxDegree ≤ d → G.IsSubgraphDegenerate d ∧
        (Nat.card M ∣ Fintype.card G.edgeSet →
          zeroSumRamseyNumber G M ≤ C * Fintype.card W) := by
  obtain ⟨C, hC_pos, hZSR⟩ := exists_linear_zeroSumRamseyNumber_maxDegree.{u, v} d
  exact ⟨C, hC_pos, fun {W} {M} _ _ _ G _ _ hdeg ↦
    ⟨G.isSubgraphDegenerate_maxDegree.mono hdeg, fun hdvd ↦ hZSR G hdeg hdvd⟩⟩

end RemarksAndFurtherWork

end Papers.arxiv_2512_17790

end
