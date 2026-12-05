module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.BBKOIndicator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hardness from the Random 2-to-1 Condition (§2, Proposition 2.2 & Theorem 1.14)

This module formalizes Section 2 (`s.random_condition.tex`) of Katzper Michno,
*"On Boolean PCSPs with Polynomial Threshold Polymorphisms"* (`arXiv:2509.26248`).

## Main definitions

- `graphToMinorCondition`: the direct polynomial-time translation of a Rich 2-to-1 Label Cover
  instance `g : Graph (Fin (2 * n) → Fin n)` into a bipartite minor condition of bound `2 * n`.

## Main results

- `polyTimeReducible_gapRichTwoToOne_pmc`: for every nonempty minion `M` satisfying the random
  2-to-1 condition (`Condition 1.13`) with parameters `(K, τ)`, `GapRichTwoToOne n 1 ε ≤_p
  PMC (2 * n) M` for `ε = min (1 / 2) (τ / (2 * (max K 1)²))` and every `n > 0`.
- `proposition_pmc_npHard` (**Proposition 2.2**): assuming the Rich 2-to-1 Conjecture
  (Conjecture 1.12), `PMC (2 * n) M` is NP-hard for sufficiently large `n`.
- `theorem_randomTwoToOne_npHard` (**Theorem 1.14**): assuming the Rich 2-to-1 Conjecture, if
  `Pol(A, B)` satisfies the random 2-to-1 condition, then `PCSP(A, B)` is NP-hard.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function
open Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-- Translate an edge of a `2n`-to-`n` Label Cover instance into a minor identity of arity
bound `2 * n`. -/
def edgeToMinorId (n : ℕ) (e : Edge (Fin (2 * n) → Fin n)) : MinorIdentity (2 * n) :=
  ⟨e.src, e.dst, 2 * n, n, (List.finRange (2 * n)).map fun i ↦ (e.constraint i).1⟩

/-- Translate a `2n`-to-`n` Label Cover instance into a bipartite minor condition of arity
bound `2 * n` (`s.random_condition.tex:30-35`). -/
def graphToMinorCondition (n : ℕ) (g : Graph (Fin (2 * n) → Fin n)) : MinorCondition (2 * n) :=
  g.edges.map (edgeToMinorId n)

private theorem edgeToMinorId_wellFormed {n : ℕ} (hn : 0 < n)
    (e : Edge (Fin (2 * n) → Fin n)) : (edgeToMinorId n e).WellFormed := by
  rw [minorIdentity_wellFormed_iff]
  dsimp only [edgeToMinorId]
  refine ⟨by omega, le_rfl, hn, by omega, by simp, fun y hy ↦ ?_⟩
  simp only [List.mem_map] at hy
  rcases hy with ⟨i, _, rfl⟩
  exact (e.constraint i).2

private theorem graphToMinorCondition_wellFormed {n : ℕ} (hn : 0 < n)
    (g : Graph (Fin (2 * n) → Fin n)) : (graphToMinorCondition n g).WellFormed := by
  rw [minorCondition_wellFormed_iff]
  refine ⟨fun idn hidn ↦ ?_, fun e₁ he₁ e₂ he₂ _ ↦ ?_, fun e₁ he₁ e₂ he₂ _ ↦ ?_⟩
  · rcases List.mem_map.1 hidn with ⟨e, _, rfl⟩
    exact edgeToMinorId_wellFormed hn e
  · rcases List.mem_map.1 he₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.1 he₂ with ⟨_, _, rfl⟩
    rfl
  · rcases List.mem_map.1 he₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.1 he₂ with ⟨_, _, rfl⟩
    rfl

private theorem edgeToMinorId_toMap {n : ℕ} (hn : 0 < n)
    (e : Edge (Fin (2 * n) → Fin n)) :
    (edgeToMinorId n e).toMap (edgeToMinorId_wellFormed hn e) = e.constraint := by
  funext i
  ext
  rw [minorIdentity_toMap_val]
  simp only [edgeToMinorId, List.getElem_map, List.getElem_finRange]
  rfl

private theorem polyTime_graphToMinorCondition (n : ℕ) :
    ComputableInPolyTime (graphToMinorCondition n)
      (Graph.encoding (encPi (encFinEnum (Fin n)))) (encMinorCondition (2 * n)) := by
  rw [encMinorCondition_eq]
  let encFn : (Fin (2 * n) → Fin n) ↪ List Bool := encPi (encFinEnum (Fin n))
  let encEdge := Edge.encoding encFn
  have hpi : ComputableInPolyTime
      (fun π : Fin (2 * n) → Fin n ↦ (List.finRange (2 * n)).map fun i ↦ (π i).1)
      encFn (encList encUnary) :=
    ComputableInPolyTime.of_finite _
  have hedge : ComputableInPolyTime (edgeToMinorId n) encEdge (encMinorIdentity (2 * n)) := by
    have hsrc : ComputableInPolyTime (fun e : Edge (Fin (2 * n) → Fin n) ↦ e.src)
        encEdge encUnary := Edge.isPolyTime_src ComputableInPolyTime.id'
    have hdst : ComputableInPolyTime (fun e : Edge (Fin (2 * n) → Fin n) ↦ e.dst)
        encEdge encUnary := Edge.isPolyTime_dst ComputableInPolyTime.id'
    have hmap : ComputableInPolyTime
        (fun e : Edge (Fin (2 * n) → Fin n) ↦
          (List.finRange (2 * n)).map fun i ↦ (e.constraint i).1)
        encEdge (encList encUnary) :=
      hpi.comp (Edge.isPolyTime_constraint ComputableInPolyTime.id')
    exact (hsrc.prod (hdst.prod ((ComputableInPolyTime.const (2 * n)).prod
      ((ComputableInPolyTime.const n).prod hmap)))).of_enc_eq fun e ↦
      encMinorIdentity_apply (2 * n) (edgeToMinorId n e)
  exact ComputableInPolyTime.mapWith
    (hedge.comp (ComputableInPolyTime.snd encBool encEdge))
    (ComputableInPolyTime.const true)
    (Graph.isPolyTime_edges ComputableInPolyTime.id')

/-- **Polynomial-time reduction from Rich 2-to-1 Label Cover to `PMC (2 * n) M`**
(`s.random_condition.tex:25-76`): if `M` satisfies the random 2-to-1 condition with parameters
`(K, τ)`, then `GapRichTwoToOne n 1 ε ≤_p PMC (2 * n) M` for
`ε = min (1 / 2) (τ / (2 * (max K 1)²))`. -/
theorem polyTimeReducible_gapRichTwoToOne_pmc {A B : Type*} (M : Minion A B) (hM : M.IsNonempty)
    {K : ℕ} {τ : ℝ} {C : ChoiceFn M} (hτ : 0 < τ)
    (hcard : ∀ m f (hf : f ∈ M.ops m), (C m f hf).card ≤ K)
    (hrand : ∀ (n : ℕ) (hn : 0 < n) (f : (Fin (2 * n) → A) → B) (hf : f ∈ M.ops (2 * n)),
      τ * ((twoToOneMaps n).card : ℝ) ≤
        (((twoToOneMaps n).filter (fun π ↦
          ((C (2 * n) f hf).image π ∩
            C n (minor f π) (M.minor_closed (by omega) hn π hf)).Nonempty)).card : ℝ))
    (n : ℕ) (hn : 0 < n) :
    PromiseProblem.PolyTimeReducible
      (Graph.encoding (encPi (encFinEnum (Fin n))))
      (encMinorCondition (2 * n))
      (GapRichTwoToOne n 1 (min (1 / 2) (τ / (2 * (max K 1 : ℝ) ^ 2))))
      (PMC (2 * n) M hM) := by
  classical
  let K' : ℕ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hK'_ge : K ≤ K' := le_max_left K 1
  let ε : ℝ := min (1 / 2) (τ / (2 * (K' : ℝ) ^ 2))
  have hε_eq : min (1 / 2) (τ / (2 * (max K 1 : ℝ) ^ 2)) = ε := by
    simp only [ε, K', Nat.cast_max, Nat.cast_one]
  rw [hε_eq]
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨graphToMinorCondition n, polyTime_graphToMinorCondition n, ?_, ?_⟩
  · -- Completeness: value `1` implies satisfiable, hence trivial minor condition.
    intro g hg
    have : Nonempty (Fin (2 * n) × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, hn⟩)⟩
    rw [gapRichTwoToOne_eq, PromiseProblem.yes_restrict] at hg
    have hval : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal :=
      (PromiseProblem.mem_yes_gapMax).1 hg.1
    have hunsat0 : (g.toGraph projectionEval).unsatVal = 0 :=
      le_antisymm (by linarith) (ConstraintGraph.unsatVal_nonneg _)
    have hsat : (g.toGraph projectionEval).Satisfiable :=
      (ConstraintGraph.unsatVal_eq_zero_iff _).1 hunsat0
    obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1 hsat
    rw [mem_pmc_yes_iff, minorCondition_isTrivial_iff, minorCondition_satisfiedIn_iff]
    refine ⟨graphToMinorCondition_wellFormed hn g,
      fun u ar har ↦ if h : ar = 2 * n then fun x ↦ x (h ▸ ℓ u) else fun x ↦ x ⟨0, har⟩,
      fun v ar har ↦ if h : ar = n then fun x ↦ x (h ▸ r v) else fun x ↦ x ⟨0, har⟩,
      ?_, ?_, ?_⟩
    · intro idn hidn hwf
      rcases List.mem_map.1 hidn with ⟨e, _, rfl⟩
      rw [mem_projMinion_iff]
      exact ⟨ℓ e.src, by simp [edgeToMinorId]⟩
    · intro idn hidn hwf
      rcases List.mem_map.1 hidn with ⟨e, _, rfl⟩
      rw [mem_projMinion_iff]
      exact ⟨r e.dst, by simp [edgeToMinorId]⟩
    · intro idn hidn hwf
      rcases List.mem_map.1 hidn with ⟨e, he, rfl⟩
      have hmap : (edgeToMinorId n e).toMap hwf = e.constraint := edgeToMinorId_toMap hn e
      funext x
      rw [minor]
      simp only [edgeToMinorId, ↓reduceDIte]
      change x ((edgeToMinorId n e).toMap hwf (ℓ e.src)) = x (r e.dst)
      rw [hmap, hℓr e he]
  · -- Soundness: if `graphToMinorCondition n g` is satisfied in `M`, then `g` has value `> ε`.
    intro g hg
    rw [gapRichTwoToOne_eq, PromiseProblem.no_restrict] at hg
    have hval_le : 1 - (g.toGraph projectionEval).unsatVal ≤ ε :=
      ((PromiseProblem.mem_no_gapMax_of_lt hε_lt_one).1 hg.1)
    have hrich : IsRichTwoToOne g := hg.2
    rw [isRichTwoToOne_iff] at hrich
    obtain ⟨hE_ne, hE_2to1, hE_bal⟩ := hrich
    rw [mem_pmc_no_iff]
    right
    intro hsat
    rw [minorCondition_satisfiedIn_iff] at hsat
    obtain ⟨_, ζL, ζR, hζL, hζR, hζid⟩ := hsat
    have h2n : 0 < 2 * n := by omega
    -- Choose nonempty candidate sets `AL u ⊆ Fin (2 * n)` and `AR v ⊆ Fin n` of size `≤ K'`.
    let AL : ℕ → Finset (Fin (2 * n)) := fun u ↦
      if h : ∃ hm : ζL u (2 * n) h2n ∈ M.ops (2 * n), (C (2 * n) (ζL u (2 * n) h2n) hm).Nonempty
      then C (2 * n) (ζL u (2 * n) h2n) h.choose
      else {⟨0, h2n⟩}
    let AR : ℕ → Finset (Fin n) := fun v ↦
      if h : ∃ hm : ζR v n hn ∈ M.ops n, (C n (ζR v n hn) hm).Nonempty
      then C n (ζR v n hn) h.choose
      else {⟨0, hn⟩}
    have hAL_ne : ∀ u, (AL u).Nonempty := fun u ↦ by
      dsimp only [AL]; split_ifs with h
      · exact h.choose_spec
      · exact Finset.singleton_nonempty _
    have hAR_ne : ∀ v, (AR v).Nonempty := fun v ↦ by
      dsimp only [AR]; split_ifs with h
      · exact h.choose_spec
      · exact Finset.singleton_nonempty _
    have hAL_card : ∀ u, (AL u).card ≤ K' := fun u ↦ by
      dsimp only [AL]; split_ifs with h
      · exact (hcard _ _ h.choose).trans hK'_ge
      · rw [Finset.card_singleton]; exact Nat.succ_le_of_lt hK'_pos
    have hAR_card : ∀ v, (AR v).card ≤ K' := fun v ↦ by
      dsimp only [AR]; split_ifs with h
      · exact (hcard _ _ h.choose).trans hK'_ge
      · rw [Finset.card_singleton]; exact Nat.succ_le_of_lt hK'_pos
    -- Active vertex sets `U` (left) and `V` (right).
    let U : Finset ℕ := (g.edges.map Edge.src).toFinset
    let V : Finset ℕ := (g.edges.map Edge.dst).toFinset
    -- Product space of labellings `(ℓ, r)` chosen from `AL` and `AR`.
    let ΩL := ∀ u : U, {a : Fin (2 * n) // a ∈ AL u.1}
    let ΩR := ∀ v : V, {b : Fin n // b ∈ AR v.1}
    let Ω := ΩL × ΩR
    have : Nonempty Ω := by
      refine ⟨(fun u ↦ ⟨(hAL_ne u.1).choose, (hAL_ne u.1).choose_spec⟩,
        fun v ↦ ⟨(hAR_ne v.1).choose, (hAR_ne v.1).choose_spec⟩)⟩
    have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos
    -- Define the full labelling `σ ω : ℕ → Fin (2 * n) × Fin n` for `ω ∈ Ω`.
    let toLabel : Ω → ℕ → Fin (2 * n) × Fin n := fun ω x ↦
      (if hu : x ∈ U then (ω.1 ⟨x, hu⟩).1 else ⟨0, h2n⟩,
       if hv : x ∈ V then (ω.2 ⟨x, hv⟩).1 else ⟨0, hn⟩)
    -- Good edges: those `i : Fin g.edges.length` where `(C(ζL u)).image π ∩ C(ζR v)` is nonempty.
    let isGood : Fin g.edges.length → Prop := fun i ↦
      let e := g.edges.get i
      have he : edgeToMinorId n e ∈ graphToMinorCondition n g :=
        List.mem_map_of_mem (List.get_mem g.edges i)
      have hwf := edgeToMinorId_wellFormed hn e
      have hL : ζL e.src (2 * n) h2n ∈ M.ops (2 * n) := hζL _ he hwf
      have hR : ζR e.dst n hn ∈ M.ops n := hζR _ he hwf
      ((C (2 * n) (ζL e.src (2 * n) h2n) hL).image e.constraint ∩
        C n (ζR e.dst n hn) hR).Nonempty
    -- For every good edge `i`, at least `|Ω| / K'²` labellings `ω ∈ Ω` satisfy edge `i`.
    have hgood_sat : ∀ i : Fin g.edges.length, isGood i →
        (Fintype.card Ω : ℝ) ≤
          ((K' : ℝ) ^ 2) *
            ((Finset.univ.filter (fun ω : Ω ↦
              (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) := by
      intro i hi
      let e := g.edges.get i
      have he_mem : e ∈ g.edges := List.get_mem g.edges i
      have huU : e.src ∈ U := List.mem_toFinset.2 (List.mem_map_of_mem he_mem)
      have hvV : e.dst ∈ V := List.mem_toFinset.2 (List.mem_map_of_mem he_mem)
      have he : edgeToMinorId n e ∈ graphToMinorCondition n g := List.mem_map_of_mem he_mem
      have hwf := edgeToMinorId_wellFormed hn e
      have hL : ζL e.src (2 * n) h2n ∈ M.ops (2 * n) := hζL _ he hwf
      have hR : ζR e.dst n hn ∈ M.ops n := hζR _ he hwf
      obtain ⟨b₀, hb₀⟩ := hi
      rw [Finset.mem_inter, Finset.mem_image] at hb₀
      obtain ⟨⟨a₀, ha₀, hab₀⟩, hb₀R⟩ := hb₀
      have ha₀AL : a₀ ∈ AL e.src := by
        have hcond : ∃ hm : ζL e.src (2 * n) h2n ∈ M.ops (2 * n),
            (C (2 * n) (ζL e.src (2 * n) h2n) hm).Nonempty := ⟨hL, ⟨a₀, ha₀⟩⟩
        simp only [AL, hcond, ↓reduceDIte]
        exact ha₀
      have hb₀AR : b₀ ∈ AR e.dst := by
        have hcond : ∃ hm : ζR e.dst n hn ∈ M.ops n,
            (C n (ζR e.dst n hn) hm).Nonempty := ⟨hR, ⟨b₀, hb₀R⟩⟩
        simp only [AR, hcond, ↓reduceDIte]
        exact hb₀R
      -- Every `ω` with `ω.1 ⟨e.src, huU⟩ = ⟨a₀, ha₀AL⟩` and `ω.2 ⟨e.dst, hvV⟩ = ⟨b₀, hb₀AR⟩`
      -- satisfies edge `i`. Count via `Function.update` fiber bijection.
      let S_fix : Finset Ω := Finset.univ.filter (fun ω : Ω ↦
        ω.1 ⟨e.src, huU⟩ = ⟨a₀, ha₀AL⟩ ∧ ω.2 ⟨e.dst, hvV⟩ = ⟨b₀, hb₀AR⟩)
      have hsub : S_fix ⊆
          Finset.univ.filter (fun ω : Ω ↦ (g.toGraph projectionEval).Satisfies (toLabel ω) i) := by
        intro ω hω
        rw [Finset.mem_filter] at hω ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [satisfies_toGraph_projectionEval_iff]
        dsimp only [toLabel]
        simp only [e, huU, hvV, dite_true, hω.2.1, hω.2.2, hab₀]
      -- `|AL e.src| * |AR e.dst| * |S_fix| = |Ω|`.
      have hmul_card : (AL e.src).card * (AR e.dst).card * S_fix.card = Fintype.card Ω := by
        let f : Ω → ({a : Fin (2 * n) // a ∈ AL e.src} × {b : Fin n // b ∈ AR e.dst}) × S_fix :=
          fun ω ↦ ((ω.1 ⟨e.src, huU⟩, ω.2 ⟨e.dst, hvV⟩),
            ⟨(Function.update ω.1 ⟨e.src, huU⟩ ⟨a₀, ha₀AL⟩,
              Function.update ω.2 ⟨e.dst, hvV⟩ ⟨b₀, hb₀AR⟩),
             Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩)
        let ginv : ({a : Fin (2 * n) // a ∈ AL e.src} × {b : Fin n // b ∈ AR e.dst}) × S_fix → Ω :=
          fun p ↦ (Function.update p.2.1.1 ⟨e.src, huU⟩ p.1.1,
                   Function.update p.2.1.2 ⟨e.dst, hvV⟩ p.1.2)
        have hbi : Function.Bijective f := by
          refine Function.bijective_iff_has_inverse.2 ⟨ginv, fun ω ↦ ?_, fun ⟨⟨a, b⟩, ⟨ω, hω⟩⟩ ↦ ?_⟩
          · dsimp only [f, ginv]
            ext u
            · by_cases h : u = ⟨e.src, huU⟩ <;> simp [h]
            · by_cases h : u = ⟨e.dst, hvV⟩ <;> simp [h]
          · rw [Finset.mem_filter] at hω
            dsimp only [f, ginv]
            refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
            apply Subtype.ext
            refine Prod.ext ?_ ?_
            · funext u
              by_cases h : u = ⟨e.src, huU⟩
              · subst h; simp [hω.2.1]
              · simp [h]
            · funext v
              by_cases h : v = ⟨e.dst, hvV⟩
              · subst h; simp [hω.2.2]
              · simp [h]
        have hEq := Fintype.card_of_bijective hbi
        simp only [Fintype.card_prod, Fintype.card_coe] at hEq
        exact hEq.symm
      have hcard_nat : Fintype.card Ω ≤ K' * K' *
          (Finset.univ.filter (fun ω : Ω ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card := by
        rw [← hmul_card]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hAL_card e.src) (hAR_card e.dst))
          (Finset.card_le_card hsub)
      have hcast : (Fintype.card Ω : ℝ) ≤
          ((K' * K' * (Finset.univ.filter (fun ω : Ω ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℕ) : ℝ) :=
        Nat.cast_le.2 hcard_nat
      push_cast at hcast
      linarith [sq (K' : ℝ)]
    -- Count good edges via `IsRichTwoToOne` and `hrand`: `τ * g.edges.length ≤ #{i | isGood i}`.
    have hgood_count : τ * (g.edges.length : ℝ) ≤
        ((Finset.univ.filter isGood).card : ℝ) := by
      -- Partition `Fin g.edges.length` by `src ∈ U`.
      have hpart : ∀ (P : Fin g.edges.length → Prop) [DecidablePred P],
          (Finset.univ.filter P).card =
            ∑ u ∈ U, (Finset.univ.filter (fun i : Fin g.edges.length ↦
              (g.edges.get i).src = u ∧ P i)).card := by
        intro P _
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun hP ↦ ⟨(g.edges.get i).src,
            List.mem_toFinset.2 (List.mem_map_of_mem (List.get_mem g.edges i)), rfl, hP⟩,
            fun ⟨_, _, _, hP⟩ ↦ hP⟩
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact hne (h1.2.1.symm.trans h2.2.1)
      have htot_u : (g.edges.length : ℝ) =
          ∑ u ∈ U, ((Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.edges.get i).src = u)).card : ℝ) := by
        have h1 := hpart (fun _ ↦ True)
        simp only [and_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hgood_u : ((Finset.univ.filter isGood).card : ℝ) =
          ∑ u ∈ U, ((Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.edges.get i).src = u ∧ isGood i)).card : ℝ) := by
        exact_mod_cast hpart isGood
      rw [htot_u, hgood_u, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      -- Pick any edge leaving `u` to witness `ζL u ∈ M.ops (2 * n)`.
      have hu_ex : ∃ e ∈ g.edges, e.src = u := by
        have hmem := List.mem_toFinset.1 hu
        rcases List.mem_map.1 hmem with ⟨e, he, rfl⟩
        exact ⟨e, he, rfl⟩
      obtain ⟨e₀, he₀, he₀_src⟩ := hu_ex
      have hL_u : ζL u (2 * n) h2n ∈ M.ops (2 * n) := by
        have h1 := hζL (edgeToMinorId n e₀) (List.mem_map_of_mem he₀)
          (edgeToMinorId_wellFormed hn e₀)
        dsimp only [edgeToMinorId] at h1
        rw [← he₀_src]
        exact h1
      obtain ⟨π₀, hπ₀⟩ := twoToOneMaps_nonempty n
      let c_u : ℕ := (g.edges.filter (fun e ↦ e.src == u && decide (e.constraint = π₀))).length
      -- For every `π ∈ twoToOneMaps n`, the number of edge indices with `src = u` and
      -- `constraint = π` is `c_u`.
      have hfiber_π : ∀ π ∈ twoToOneMaps n,
          (Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.edges.get i).src = u ∧ (g.edges.get i).constraint = π)).card = c_u := by
        intro π hπ
        have hbal := hE_bal u π hπ π₀ hπ₀
        dsimp only [c_u]
        rw [← hbal]
        -- Relate `Finset.filter` over `Fin l.length` to `(l.filter p).length`.
        have hlen_filter : ∀ (l : List (Edge (Fin (2 * n) → Fin n)))
            (p : Edge (Fin (2 * n) → Fin n) → Bool),
            (Finset.univ.filter (fun i : Fin l.length ↦ p (l.get i) = true)).card =
              (l.filter p).length := by
          intro l p
          induction l with
          | nil => simp
          | cons a ls ih =>
            rw [List.filter_cons]
            have hsplit : (Finset.univ.filter (fun i : Fin (a :: ls).length ↦
                  p ((a :: ls).get i) = true)).card =
                (if p a = true then 1 else 0) +
                (Finset.univ.filter (fun i : Fin ls.length ↦ p (ls.get i) = true)).card := by
              change (Finset.univ.filter (fun i : Fin (ls.length + 1) ↦
                  p ((a :: ls).get i) = true)).card = _
              rw [Fin.card_filter_univ_succ]
              simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ]
              split_ifs <;> ring
            rw [hsplit, ih]
            cases hp : p a <;> simp [Nat.add_comm]
        have h1 := hlen_filter g.edges (fun e ↦ e.src == u && decide (e.constraint = π))
        convert h1 using 2
        ext i
        simp
      -- Total edges leaving `u`: `c_u * (twoToOneMaps n).card`.
      have htot_eq : (Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.edges.get i).src = u)).card = c_u * (twoToOneMaps n).card := by
        have hpart_π : (Finset.univ.filter (fun i : Fin g.edges.length ↦
              (g.edges.get i).src = u)).card =
            ∑ π ∈ twoToOneMaps n, (Finset.univ.filter (fun i : Fin g.edges.length ↦
              (g.edges.get i).src = u ∧ (g.edges.get i).constraint = π)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun hsrc ↦ ⟨(g.edges.get i).constraint,
              mem_twoToOneMaps_iff.2 (hE_2to1 _ (List.get_mem g.edges i)), hsrc, rfl⟩,
              fun ⟨_, _, hsrc, _⟩ ↦ hsrc⟩
          · intro π₁ _ π₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro i h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.2.symm.trans h2.2.2)
        rw [hpart_π, Finset.sum_congr rfl fun π hπ ↦ hfiber_π π hπ, Finset.sum_const, smul_eq_mul,
          mul_comm]
      -- Good edges leaving `u`: `c_u * |goodMaps u|`.
      let goodMaps := (twoToOneMaps n).filter (fun π ↦
        ((C (2 * n) (ζL u (2 * n) h2n) hL_u).image π ∩
          C n (minor (ζL u (2 * n) h2n) π) (M.minor_closed h2n hn π hL_u)).Nonempty)
      have hgood_eq : (Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.edges.get i).src = u ∧ isGood i)).card = c_u * goodMaps.card := by
        have htr : ∀ {f₁ f₂ : (Fin (2 * n) → A) → B} {g₁ g₂ : (Fin n → A) → B}
            (π : Fin (2 * n) → Fin n), f₁ = f₂ → g₁ = g₂ →
            ∀ (hf₁ : f₁ ∈ M.ops (2 * n)) (hf₂ : f₂ ∈ M.ops (2 * n))
              (hg₁ : g₁ ∈ M.ops n) (hg₂ : g₂ ∈ M.ops n),
            ((C (2 * n) f₁ hf₁).image π ∩ C n g₁ hg₁).Nonempty →
            ((C (2 * n) f₂ hf₂).image π ∩ C n g₂ hg₂).Nonempty := by
          rintro f₁ _ g₁ _ π rfl rfl hf₁ hf₂ hg₁ hg₂ h; exact h
        have hpart_π : (Finset.univ.filter (fun i : Fin g.edges.length ↦
              (g.edges.get i).src = u ∧ isGood i)).card =
            ∑ π ∈ goodMaps, (Finset.univ.filter (fun i : Fin g.edges.length ↦
              (g.edges.get i).src = u ∧ (g.edges.get i).constraint = π)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodMaps]
            constructor
            · rintro ⟨hsrc, hgd⟩
              refine ⟨(g.edges.get i).constraint,
                ⟨mem_twoToOneMaps_iff.2 (hE_2to1 _ (List.get_mem g.edges i)), ?_⟩, hsrc, rfl⟩
              have he_mem := List.get_mem g.edges i
              have hid := hζid (edgeToMinorId n (g.edges.get i)) (List.mem_map_of_mem he_mem)
                (edgeToMinorId_wellFormed hn (g.edges.get i))
              have hmap := edgeToMinorId_toMap hn (g.edges.get i)
              rw [hmap] at hid
              dsimp only [edgeToMinorId] at hid
              have hfeqL : ζL (g.edges.get i).src (2 * n) h2n = ζL u (2 * n) h2n :=
                congrArg (fun s ↦ ζL s (2 * n) h2n) hsrc
              have hfeqR : ζR (g.edges.get i).dst n hn =
                  minor (ζL u (2 * n) h2n) (g.edges.get i).constraint := by
                rw [← hid, hfeqL]
              exact htr (g.edges.get i).constraint hfeqL hfeqR _ _ _ _ hgd
            · rintro ⟨π, ⟨_, hπgd⟩, hsrc, hcon⟩
              refine ⟨hsrc, ?_⟩
              have he_mem := List.get_mem g.edges i
              have hid := hζid (edgeToMinorId n (g.edges.get i)) (List.mem_map_of_mem he_mem)
                (edgeToMinorId_wellFormed hn (g.edges.get i))
              have hmap := edgeToMinorId_toMap hn (g.edges.get i)
              rw [hmap] at hid
              dsimp only [edgeToMinorId] at hid
              have hfeqL : ζL u (2 * n) h2n = ζL (g.edges.get i).src (2 * n) h2n :=
                congrArg (fun s ↦ ζL s (2 * n) h2n) hsrc.symm
              have hfeqR : minor (ζL u (2 * n) h2n) π = ζR (g.edges.get i).dst n hn := by
                rw [← hid, ← hcon, hfeqL]
              dsimp only [isGood]
              rw [hcon]
              exact htr π hfeqL hfeqR _ _ _ _ hπgd
          · intro π₁ _ π₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro i h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.2.symm.trans h2.2.2)
        rw [hpart_π, Finset.sum_congr rfl fun π hπ ↦ hfiber_π π (Finset.mem_filter.1 hπ).1,
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [htot_eq, hgood_eq]
      push_cast
      have hr := hrand n hn (ζL u (2 * n) h2n) hL_u
      have hc_nn : (0 : ℝ) ≤ (c_u : ℝ) := Nat.cast_nonneg c_u
      have := mul_le_mul_of_nonneg_left hr hc_nn
      linarith
    -- Double-counting over `Ω × Fin g.edges.length` yields a labelling `ω₀` satisfying `≥ τ / K'²`.
    have hdouble : ∑ ω : Ω,
          ((Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) =
        ∑ i : Fin g.edges.length,
          ((Finset.univ.filter (fun ω : Ω ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    have hsum_lb : (τ / (K' : ℝ) ^ 2) * (g.edges.length : ℝ) * (Fintype.card Ω : ℝ) ≤
        ∑ ω : Ω, ((Finset.univ.filter (fun i : Fin g.edges.length ↦
          (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) := by
      rw [hdouble]
      have hKsq : (0 : ℝ) < (K' : ℝ) ^ 2 := by positivity
      have h1 : ∑ i ∈ Finset.univ.filter isGood,
            ((Finset.univ.filter (fun ω : Ω ↦
              (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) ≤
          ∑ i : Fin g.edges.length,
            ((Finset.univ.filter (fun ω : Ω ↦
              (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
      have h2 : ((Finset.univ.filter isGood).card : ℝ) * ((Fintype.card Ω : ℝ) / (K' : ℝ) ^ 2) ≤
          ∑ i ∈ Finset.univ.filter isGood,
            ((Finset.univ.filter (fun ω : Ω ↦
              (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) := by
        calc ((Finset.univ.filter isGood).card : ℝ) * ((Fintype.card Ω : ℝ) / (K' : ℝ) ^ 2)
            = ∑ _i ∈ Finset.univ.filter isGood, ((Fintype.card Ω : ℝ) / (K' : ℝ) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.univ.filter isGood,
                ((Finset.univ.filter (fun ω : Ω ↦
                  (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [div_le_iff₀ hKsq]
                have hs := hgood_sat i (Finset.mem_filter.1 hi).2
                linarith
      have h3 : (τ / (K' : ℝ) ^ 2) * (g.edges.length : ℝ) * (Fintype.card Ω : ℝ) ≤
          ((Finset.univ.filter isGood).card : ℝ) * ((Fintype.card Ω : ℝ) / (K' : ℝ) ^ 2) := by
        have hlhs_eq : (τ / (K' : ℝ) ^ 2) * (g.edges.length : ℝ) * (Fintype.card Ω : ℝ) =
            (τ * (g.edges.length : ℝ)) * ((Fintype.card Ω : ℝ) / (K' : ℝ) ^ 2) := by ring
        rw [hlhs_eq]
        exact mul_le_mul_of_nonneg_right hgood_count (by positivity)
      exact h3.trans (h2.trans h1)
    -- Extract a single `ω₀ ∈ Ω` achieving at least the average.
    have hex_ω : ∃ ω₀ : Ω,
        (τ / (K' : ℝ) ^ 2) * (g.edges.length : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω₀) i)).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ ω : Ω,
            ((Finset.univ.filter (fun i : Fin g.edges.length ↦
              (g.toGraph projectionEval).Satisfies (toLabel ω) i)).card : ℝ) <
          ∑ _ω : Ω, ((τ / (K' : ℝ) ^ 2) * (g.edges.length : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ ↦ hall ω
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      linarith
    obtain ⟨ω₀, hω₀⟩ := hex_ω
    -- Convert to `1 - unsatVal ≥ τ / K'² > ε`.
    have hE_pos : (0 : ℝ) < (g.edges.length : ℝ) :=
      Nat.cast_pos.2 (List.length_pos_of_ne_nil hE_ne)
    have hcomp_card :
        ((Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω₀) i)).card : ℝ) +
        (((g.toGraph projectionEval).unsatEdges (toLabel ω₀)).card : ℝ) =
          (g.edges.length : ℝ) := by
      have hnat : (Finset.univ.filter (fun i : Fin g.edges.length ↦
            (g.toGraph projectionEval).Satisfies (toLabel ω₀) i)).card +
          ((g.toGraph projectionEval).unsatEdges (toLabel ω₀)).card =
            g.edges.length := by
        have hun : (g.toGraph projectionEval).unsatEdges (toLabel ω₀) =
            Finset.univ.filter (fun i : Fin g.edges.length ↦
              ¬ (g.toGraph projectionEval).Satisfies (toLabel ω₀) i) := by
          ext i; simp [ConstraintGraph.mem_unsatEdges]
        rw [hun, ← Finset.card_union_of_disjoint]
        · have hunion : (Finset.univ.filter fun i : Fin g.edges.length ↦
              (g.toGraph projectionEval).Satisfies (toLabel ω₀) i) ∪
            (Finset.univ.filter fun i : Fin g.edges.length ↦
              ¬ (g.toGraph projectionEval).Satisfies (toLabel ω₀) i) = Finset.univ := by
            ext i; simp [em]
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
      exact_mod_cast hnat
    have hunsat_le : (g.toGraph projectionEval).unsatFrac (toLabel ω₀) ≤ 1 - τ / (K' : ℝ) ^ 2 := by
      rw [ConstraintGraph.unsatFrac, Fintype.card_fin, div_le_iff₀ hE_pos]
      linarith
    have hval_ge : τ / (K' : ℝ) ^ 2 ≤ 1 - (g.toGraph projectionEval).unsatVal := by
      have h1 : (g.toGraph projectionEval).unsatVal ≤
          (g.toGraph projectionEval).unsatFrac (toLabel ω₀) :=
        ConstraintGraph.unsatVal_le (G := g.toGraph projectionEval) (toLabel ω₀)
      linarith
    have hε_lt : ε < τ / (K' : ℝ) ^ 2 := by
      have h1 : ε ≤ τ / (2 * (K' : ℝ) ^ 2) := min_le_right _ _
      have h2 : τ / (2 * (K' : ℝ) ^ 2) < τ / (K' : ℝ) ^ 2 := by
        have hpos : (0 : ℝ) < τ / (K' : ℝ) ^ 2 := by positivity
        have : τ / (2 * (K' : ℝ) ^ 2) = (τ / (K' : ℝ) ^ 2) / 2 := by ring
        linarith
      linarith
    linarith

/-- **Proposition 2.2** (`proposition:random_condition:pmc_hardness`, `s.random_condition.tex:25`):
assuming the Rich 2-to-1 Conjecture (Conjecture 1.12), if a nonempty minion `M` satisfies the
random 2-to-1 condition (`Condition 1.13`), then `PMC (2 * n) M` is NP-hard for sufficiently
large `n`. -/
theorem proposition_pmc_npHard {A B : Type*} (M : Minion A B) (hM : M.IsNonempty)
    (hConj : RichTwoToOneConjecture) (hCond : RandomTwoToOneCondition M) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
      PromiseProblem.NPHard (encMinorCondition (2 * n)) (PMC (2 * n) M hM) := by
  rw [randomTwoToOneCondition_iff] at hCond
  obtain ⟨K, τ, C, hτ, hcard, hrand⟩ := hCond
  let ε : ℝ := min (1 / 2) (τ / (2 * (max K 1 : ℝ) ^ 2))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  rw [richTwoToOneConjecture_iff] at hConj
  obtain ⟨n₀, hn₀⟩ := hConj ε hε0 hε1
  refine ⟨n₀, fun n hge hn ↦ ?_⟩
  exact (hn₀ n hge hn).trans
    (polyTimeReducible_gapRichTwoToOne_pmc M hM hτ hcard hrand n hn)

/-- **Theorem 1.14** (`theorem:introduction:random_condition_hardness`,
`s.introduction.tex:191-194`): assuming the Rich 2-to-1 Conjecture (Conjecture 1.12), if the
polymorphism minion `Pol(A, B)` of a finite nonempty PCSP template `(A, B)` over a finite
signature satisfies the random 2-to-1 condition (`Condition 1.13`), then `PCSP(A, B)` is
NP-hard. -/
theorem theorem_randomTwoToOne_npHard {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Finite A] [Nonempty A] [Finite Rel]
    (T : PCSPTemplate Rel arity A B) (encRel : Rel ↪ List Bool)
    (hConj : RichTwoToOneConjecture)
    (hCond : RandomTwoToOneCondition (Pol T.left T.right)) :
    PromiseProblem.NPHard (encCSP encRel encNat) (PCSP T) := by
  have : Nonempty Rel := nonempty_rel_of_randomTwoToOneCondition T hCond
  obtain ⟨n₀, hn₀⟩ := proposition_pmc_npHard (Pol T.left T.right) T.pol_isNonempty hConj hCond
  let n := max n₀ 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  exact (hn₀ n (le_max_left _ _) hn_pos).trans
    (polyTimeReducible_pmc_pcsp (2 * n) (by omega) T encRel)

end Papers.arxiv_2509_26248
