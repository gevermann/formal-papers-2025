module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.ModelCheckingPSPACEHard

import Papers.arxiv_2504_01733.ModelCheckingP
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Hintikka Game Verifier Infrastructure for `PSPACE` Model Checking

This module defines the single-branch alternating Hintikka game verifier (`mcGameStep`,
`mcGameVerifier`) and proves its helper lemmas (deduplication, prefix-formula skipping,
`G`-reachability, player bit extraction, skill-mask capability updates, and the modal game step
equivalence). The main game correctness proof, polynomial-time computability of the verifier,
and headline `PSPACE` membership/completeness theorems are in `ModelCheckingPSPACE.lean`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section GameVerifierInfra

/-! ### Deduplication of skill lists -/

/-- Deduplicate a list of natural numbers while preserving membership. -/
@[expose] def dedupNat (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => if acc.elem x then acc else acc ++ [x]) []

private theorem mem_dedupNat_aux (l acc : List ℕ) (y : ℕ) :
    y ∈ l.foldl (fun a x => if a.elem x then a else a ++ [x]) acc ↔ y ∈ acc ∨ y ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : acc.elem x = true
    · have hx : x ∈ acc := by simpa [List.elem_eq_mem] using h
      simp only [h, ↓reduceIte]
      exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h')),
        fun h => h.elim Or.inl (fun h' => h'.elim (fun heq => Or.inl (heq ▸ hx)) Or.inr)⟩
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
      tauto

theorem mem_dedupNat (l : List ℕ) (y : ℕ) : y ∈ dedupNat l ↔ y ∈ l := by
  simpa [dedupNat] using mem_dedupNat_aux l [] y

private theorem nodup_dedupNat_aux (l acc : List ℕ) (hacc : acc.Nodup) :
    (l.foldl (fun a x => if a.elem x then a else a ++ [x]) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h : acc.elem x = true
    · simp only [h, ↓reduceIte]; exact ih acc hacc
    · simp only [Bool.not_eq_true] at h
      have hnot : x ∉ acc := by
        intro hx
        simp [hx] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ih (acc ++ [x]) ?_
      rw [List.nodup_append]
      exact ⟨hacc, List.nodup_singleton x, fun a ha b hb hab => by
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnot ha⟩

theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  nodup_dedupNat_aux l [] List.nodup_nil

private theorem length_encList_nat_mem_le {x : ℕ} {l : List ℕ} (hx : x ∈ l) :
    (encNat x).length ≤ (encList encNat l).length := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hys
    · omega
    · have := ih hys; omega

@[fun_prop]
theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  have hstep : ComputableInPolyTime
      (fun p : (Bool × List ℕ) × ℕ => if p.1.2.elem p.2 then p.1.2 else p.1.2 ++ [p.2])
      (encPair (encPair encBool (encList encNat)) encNat) (encList encNat) := by
    have hacc : ComputableInPolyTime (fun p : (Bool × List ℕ) × ℕ => p.1.2)
        (encPair (encPair encBool (encList encNat)) encNat) (encList encNat) :=
      (ComputableInPolyTime.snd encBool (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encBool (encList encNat)) encNat)
    have hx : ComputableInPolyTime (fun p : (Bool × List ℕ) × ℕ => p.2)
        (encPair (encPair encBool (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.snd (encPair encBool (encList encNat)) encNat
    have hcond : ComputableInPolyTime (fun p : (Bool × List ℕ) × ℕ => p.1.2.elem p.2)
        (encPair (encPair encBool (encList encNat)) encNat) encBool := by
      polytime
    have happ : ComputableInPolyTime (fun p : (Bool × List ℕ) × ℕ => p.1.2 ++ [p.2])
        (encPair (encPair encBool (encList encNat)) encNat) (encList encNat) := by
      polytime
    exact ComputableInPolyTime.ite' hcond hacc happ
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encBool) (encA := encNat) (encB := encList encNat)
    (par := fun _ => false) (list := id) (init := fun _ => ([] : List ℕ))
    (step := fun _ acc x => if acc.elem x then acc else acc ++ [x])
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const []) hstep
    (growth := fun l => 2 * (encList encNat l).length + 4)
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const 4)) ?_
  intro l acc x hx
  have hle : (encNat x).length ≤ (encList encNat l).length := length_encList_nat_mem_le hx
  split_ifs
  · omega
  · simp only [encList_append, encList_cons, encList_nil, List.length_append, List.length_nil,
      length_frame]
    omega

@[fun_prop]
theorem computableInPolyTime_freshSkill :
    ComputableInPolyTime freshSkill (encList encNat) encNat := by
  have hstep : ComputableInPolyTime
      (fun p : (Bool × ℕ) × ℕ => max p.1.2 p.2)
      (encPair (encPair encBool encNat) encNat) encNat := by
    have hacc : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => p.1.2)
        (encPair (encPair encBool encNat) encNat) encNat :=
      (ComputableInPolyTime.snd encBool encNat).comp
        (ComputableInPolyTime.fst (encPair encBool encNat) encNat)
    have hx : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => p.2)
        (encPair (encPair encBool encNat) encNat) encNat :=
      ComputableInPolyTime.snd (encPair encBool encNat) encNat
    have hite := ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hacc hx) hx hacc
    convert hite using 1
    funext p
    by_cases hlt : p.1.2 < p.2
    · simp [hlt, Nat.max_eq_right (Nat.le_of_lt hlt)]
    · simp [hlt, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
  have hmax : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
    refine ComputableInPolyTime.foldlWith
      (encP := encBool) (encA := encNat) (encB := encNat)
      (par := fun _ => false) (list := id) (init := fun _ => (0 : ℕ))
      (step := fun _ acc x => max acc x)
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) hstep
      (B := fun l => (encList encNat l).length + (encNat 0).length)
      (PolyBounded.self.add (.const _)) ?_
    intro l
    suffices h : ∀ (xs : List ℕ) (acc : ℕ),
        (∀ x ∈ xs, x ∈ l) →
        (encNat acc).length ≤ (encList encNat l).length + (encNat 0).length →
        ∀ k ≤ xs.length,
          (encNat ((xs.take k).foldl max acc)).length ≤
            (encList encNat l).length + (encNat 0).length by
      exact fun i hi => h l 0 (fun _ hx => hx) (by omega) i hi
    intro xs
    induction xs with
    | nil => intro acc _ hacc k _; simp only [List.take_nil, List.foldl_nil]; exact hacc
    | cons y ys ih =>
      intro acc hmem hacc k hk
      cases k with
      | zero => simp only [List.take_zero, List.foldl_nil]; exact hacc
      | succ k =>
        simp only [List.take_succ_cons, List.foldl_cons]
        refine ih (max acc y) (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) ?_ k
          (Nat.le_of_succ_le_succ hk)
        have hy : (encNat y).length ≤ (encList encNat l).length :=
          length_encList_nat_mem_le (hmem y (List.mem_cons_self ..))
        rcases le_total acc y with hle | hle
        · rw [Nat.max_eq_right hle]; omega
        · rw [Nat.max_eq_left hle]; exact hacc
  exact ComputableInPolyTime.binary_add' hmax (ComputableInPolyTime.const 1)

/-! ### Prefix-formula skipping and `G`-reachability -/

/-- One step of prefix-formula skipping: tracks how many subformulas `need` remain to be skipped. -/
@[expose] def skipStep (st : ℕ × List FormulaToken) : ℕ × List FormulaToken :=
  if st.1 == 0 || st.2.isEmpty then st
  else
    let t := st.2.headD (.atom, 0, [])
    if t.1 == .atom then (st.1 - 1, st.2.tail)
    else if t.1 == .imp then (st.1 + 1, st.2.tail)
    else (st.1, st.2.tail)

/-- Skip one complete prefix-serialized formula at the head of `ts`. -/
@[expose] def skipFormula (ts : List FormulaToken) : List FormulaToken :=
  (skipStep^[ts.length] (1, ts)).2

private theorem skipStep_zero (rest : List FormulaToken) (k : ℕ) :
    skipStep^[k] (0, rest) = (0, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [skipStep]

private theorem skipStep_formula (φ : Formula) (need : ℕ) (rest : List FormulaToken) :
    skipStep^[φ.tokens.length] (need + 1, φ.tokens ++ rest) = (need, rest) := by
  induction φ generalizing need rest with
  | atom p =>
    simp [skipStep]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.tokens_imp, List.length_cons, List.length_append, List.cons_append,
      List.append_assoc]
    rw [show ψ.tokens.length + χ.tokens.length + 1 =
      χ.tokens.length + (ψ.tokens.length + 1) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have h1 : skipStep (need + 1, (.imp, 0, []) :: (ψ.tokens ++ (χ.tokens ++ rest))) =
        (need + 2, ψ.tokens ++ (χ.tokens ++ rest)) := by simp [skipStep]
    rw [h1, ih₁ (need + 1) (χ.tokens ++ rest), ih₂ need rest]
  | neg ψ ih | know _ ψ ih | common _ ψ ih | distrib _ ψ ih | every _ ψ ih | field _ ψ ih
  | upskill _ _ ψ ih | downskill _ _ ψ ih | reskill _ _ ψ ih | learn _ _ ψ ih
  | boxPlus _ ψ ih | boxMinus _ ψ ih | boxReskill _ ψ ih | univ ψ ih =>
    simp only [Formula.tokens_neg, Formula.tokens_know, Formula.tokens_common,
      Formula.tokens_distrib, Formula.tokens_every, Formula.tokens_field,
      Formula.tokens_upskill, Formula.tokens_downskill, Formula.tokens_reskill,
      Formula.tokens_learn, Formula.tokens_boxPlus, Formula.tokens_boxMinus,
      Formula.tokens_boxReskill, Formula.tokens_univ, List.length_cons, List.cons_append]
    rw [Function.iterate_succ_apply]
    simp only [skipStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq,
      List.isEmpty_cons, Bool.or_false, ↓reduceIte, List.headD_cons,
      List.tail_cons, reduceCtorEq]
    exact ih need rest

theorem skipFormula_tokens (φ : Formula) (rest : List FormulaToken) :
    skipFormula (φ.tokens ++ rest) = rest := by
  unfold skipFormula
  have hlen : φ.tokens.length ≤ (φ.tokens ++ rest).length := by simp
  rw [show (φ.tokens ++ rest).length = ((φ.tokens ++ rest).length - φ.tokens.length) +
    φ.tokens.length by omega, Function.iterate_add_apply, skipStep_formula φ 0 rest,
    skipStep_zero]

theorem isSuffix_tail {α : Type} (l : List α) : l.tail <:+ l := by
  cases l with
  | nil => exact List.suffix_refl []
  | cons a l => exact ⟨[a], rfl⟩

theorem skipStep_suffix (st : ℕ × List FormulaToken) : (skipStep st).2 <:+ st.2 := by
  unfold skipStep
  dsimp only
  split_ifs
  · exact List.suffix_refl _
  · exact isSuffix_tail _
  · exact isSuffix_tail _
  · exact isSuffix_tail _

theorem skipFormula_suffix (ts : List FormulaToken) : skipFormula ts <:+ ts := by
  unfold skipFormula
  suffices ∀ k, (skipStep^[k] (1, ts)).2 <:+ ts from this ts.length
  intro k
  induction k with
  | zero => exact List.suffix_refl ts
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (skipStep_suffix _).trans ih

theorem length_encList_of_suffix {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁ <:+ l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  rcases h with ⟨pref, rfl⟩
  rw [encList_append, List.length_append]
  omega

/-- Forward reachability step for testing `GPath` from `w` to `u` in polynomial time. -/
@[expose] def gReachStep (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (reach : List Bool) : List Bool :=
  let N := M.numWorlds + 1
  (List.range N).map fun y =>
    reach.getD y false ||
      (List.range N).any fun z => reach.getD z false && gStepBool M allAgents allSkills cap G z y

/-- Test whether world `u` is `G`-reachable from `w` via a nonempty `G`-path. -/
@[expose] def gPathBool (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (w u : ℕ) : Bool :=
  let N := M.numWorlds + 1
  let init := (List.range N).map fun y => gStepBool M allAgents allSkills cap G w y
  ((gReachStep M allAgents allSkills cap G)^[N] init).getD u false

private theorem gReachStep_iterate_spec {M : FinModel} {allAgents allSkills : List ℕ}
    {C : ℕ → Set ℕ} {cap : CapTable} (hcap : CapMatches allAgents allSkills C cap)
    (G : AgentGroup) {w : ℕ} (hw : w < M.numWorlds + 1) (k : ℕ) :
    ∀ (u : ℕ) (hu : u < M.numWorlds + 1),
      ((gReachStep M allAgents allSkills cap G.toList)^[k]
        ((List.range (M.numWorlds + 1)).map fun y =>
          gStepBool M allAgents allSkills cap G.toList w y)).getD u false = true ↔
        ∃ m, 1 ≤ m ∧ m ≤ k + 1 ∧ GPathN (M.toWeightedModel.withCap C) G m ⟨w, hw⟩ ⟨u, hu⟩ := by
  induction k with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some, gStepBool_iff hcap G hw hu]
    constructor
    · intro h; exact ⟨1, le_rfl, le_rfl, ⟨⟨u, hu⟩, h, rfl⟩⟩
    · rintro ⟨m, hm1, hm2, hp⟩
      have hm : m = 1 := by omega
      subst hm
      rcases hp with ⟨v, hv, rfl⟩
      exact hv
  | succ k ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    simp only [gReachStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · rintro (hold | ⟨z, hz, hrz, hstep⟩)
      · rcases (ih u hu).mp (by simpa [List.getD_eq_getElem?_getD] using hold) with
          ⟨m, hm1, hmk, hp⟩
        exact ⟨m, hm1, by omega, hp⟩
      · rcases (ih z hz).mp (by simpa [List.getD_eq_getElem?_getD] using hrz) with
          ⟨m, hm1, hmk, hp⟩
        have hs := (gStepBool_iff hcap G hz hu).mp hstep
        refine ⟨m + 1, by omega, by omega, ?_⟩
        clear ih hrz hstep hmk
        induction m generalizing w with
        | zero => omega
        | succ m' ihm =>
          rcases hp with ⟨v, hv, hrest⟩
          cases m' with
          | zero =>
            rcases hrest with rfl
            exact ⟨⟨z, hz⟩, hv, ⟨u, hu⟩, hs, rfl⟩
          | succ m'' =>
            exact ⟨v, hv, ihm v.2 (by omega) hrest⟩
    · rintro ⟨m, hm1, hmk, hp⟩
      by_cases hle : m ≤ k + 1
      · left
        rw [← List.getD_eq_getElem?_getD]
        exact (ih u hu).mpr ⟨m, hm1, hle, hp⟩
      · right
        have hm_eq : m = k + 2 := by omega
        subst hm_eq
        have hsplit : ∀ (n : ℕ) (x : Fin (M.numWorlds + 1)),
            GPathN (M.toWeightedModel.withCap C) G (n + 2) x ⟨u, hu⟩ →
            ∃ z : Fin (M.numWorlds + 1),
              GPathN (M.toWeightedModel.withCap C) G (n + 1) x z ∧
              (M.toWeightedModel.withCap C).gStep G z ⟨u, hu⟩ := by
          intro n
          induction n with
          | zero =>
            intro x ⟨v, hv, z, hz, hzu⟩
            rcases hzu with rfl
            exact ⟨v, ⟨v, hv, rfl⟩, hz⟩
          | succ n' ihn =>
            intro x ⟨v, hv, hrest⟩
            rcases ihn v hrest with ⟨z, hz1, hz2⟩
            exact ⟨z, ⟨v, hv, hz1⟩, hz2⟩
        rcases hsplit k ⟨w, hw⟩ hp with ⟨z, hz1, hz2⟩
        refine ⟨z.1, z.2, ?_, (gStepBool_iff hcap G z.2 hu).mpr hz2⟩
        rw [← List.getD_eq_getElem?_getD]
        exact (ih z.1 z.2).mpr ⟨k + 1, by omega, le_rfl, hz1⟩

theorem gPathBool_iff {M : FinModel} {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ}
    {cap : CapTable} (hcap : CapMatches allAgents allSkills C cap) (G : AgentGroup)
    {w u : ℕ} (hw : w < M.numWorlds + 1) (hu : u < M.numWorlds + 1) :
    gPathBool M allAgents allSkills cap G.toList w u = true ↔
      (M.toWeightedModel.withCap C).GPath G ⟨w, hw⟩ ⟨u, hu⟩ := by
  unfold gPathBool
  rw [gReachStep_iterate_spec hcap G hw (M.numWorlds + 1) u hu, gPath_fin_iff_exists_le]
  constructor
  · rintro ⟨m, hm1, _, hp⟩
    rw [← gPath_fin_iff_exists_le, gPath_iff_exists_gPathN]
    exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm1]⟩
  · rintro ⟨m, hm1, hmN, hp⟩
    exact ⟨m, hm1, by omega, hp⟩

/-! ### Hintikka game step and verifier -/

/-- Extract `k` bits chosen by player `isEx` (`true` = even indices, `false` = odd indices) from
a chunk of `2 * R` bits. -/
@[expose] def playerBits (isEx : Bool) (k : ℕ) (chunk : List Bool) : List Bool :=
  (List.range k).map fun i => chunk.getD (if isEx then 2 * i else 2 * i + 1) false

/-- Apply a Boolean skill mask `mask` (over `allSkills`) to agent `a` for a quantifier token. -/
@[expose] def applyQuantMask (allAgents allSkills : List ℕ) (cap : CapTable)
    (k : FormulaKind) (a : ℕ) (mask : List Bool) : CapTable :=
  (List.range allAgents.length).map fun i =>
    if allAgents.getD i 0 == a then
      if k == .boxPlus then
        (List.range allSkills.length).map fun j =>
          (cap.getD i []).getD j false || mask.getD j false
      else if k == .boxMinus then
        (List.range allSkills.length).map fun j =>
          (cap.getD i []).getD j false && !(mask.getD j false)
      else
        (List.range allSkills.length).map fun j => mask.getD j false
    else
      cap.getD i (List.replicate allSkills.length false)

/-- State of the single-branch Hintikka evaluation game:
`(remainingTokens, cap, world, polarity, status, remainingBits)` where `status = 0` (running),
`1` (existential won), `2` (existential lost). -/
abbrev GameState := List FormulaToken × CapTable × ℕ × Bool × ℕ × List Bool

/-- Static parameters for the Hintikka game: `(M, allAgents, allSkills, roundsPerStep)`. -/
abbrev GameParams := FinModel × List ℕ × List ℕ × ℕ

/-- One step of the alternating polynomial-time Hintikka game verifier. -/
@[expose] def mcGameStep (par : GameParams) (st : GameState) : GameState :=
  let M := par.1
  let allAgents := par.2.1
  let allSkills := par.2.2.1
  let R := par.2.2.2
  let rem := st.1
  let cap := st.2.1
  let w := st.2.2.1
  let pol := st.2.2.2.1
  let status := st.2.2.2.2.1
  let bits := st.2.2.2.2.2
  if status != 0 || rem.isEmpty then st
  else
    let t := rem.headD (.atom, 0, [])
    let rem' := rem.tail
    let chunk := bits.take (2 * R)
    let bits' := bits.drop (2 * R)
    if t.1 == .atom then
      let holds := (M.valAtoms w).elem t.2.1
      let won := (holds == pol)
      (rem', cap, w, pol, if won then 1 else 2, bits')
    else if t.1 == .neg then
      (rem', cap, w, !pol, 0, bits')
    else if t.1 == .imp then
      let b := (playerBits pol 1 chunk).headD false
      if b then
        (skipFormula rem', cap, w, pol, 0, bits')
      else
        (rem', cap, w, !pol, 0, bits')
    else if t.1 == .know then
      let u := (playerBits (!pol) M.numWorlds chunk).countP id
      let acc := rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap t.2.1) w u
      if acc then (rem', cap, u, pol, 0, bits')
      else (rem', cap, w, pol, if pol then 1 else 2, bits')
    else if t.1 == .common then
      let G := t.2.1 :: t.2.2
      let u := (playerBits (!pol) M.numWorlds chunk).countP id
      let acc := gPathBool M allAgents allSkills cap G w u
      if acc then (rem', cap, u, pol, 0, bits')
      else (rem', cap, w, pol, if pol then 1 else 2, bits')
    else if t.1 == .distrib then
      let G := t.2.1 :: t.2.2
      let u := (playerBits (!pol) M.numWorlds chunk).countP id
      let unionRow := (List.range allSkills.length).map fun j =>
        G.any fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
      let acc := rowSubsetEdge M allSkills unionRow w u
      if acc then (rem', cap, u, pol, 0, bits')
      else (rem', cap, w, pol, if pol then 1 else 2, bits')
    else if t.1 == .every then
      let G := t.2.1 :: t.2.2
      let u := (playerBits (!pol) M.numWorlds chunk).countP id
      let acc := gStepBool M allAgents allSkills cap G w u
      if acc then (rem', cap, u, pol, 0, bits')
      else (rem', cap, w, pol, if pol then 1 else 2, bits')
    else if t.1 == .field then
      let G := t.2.1 :: t.2.2
      let u := (playerBits (!pol) M.numWorlds chunk).countP id
      let interRow := (List.range allSkills.length).map fun j =>
        G.all fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
      let acc := rowSubsetEdge M allSkills interRow w u
      if acc then (rem', cap, u, pol, 0, bits')
      else (rem', cap, w, pol, if pol then 1 else 2, bits')
    else if t.1 == .upskill || t.1 == .downskill || t.1 == .reskill || t.1 == .learn then
      (rem', applyCapToken allAgents allSkills cap t, w, pol, 0, bits')
    else
      let mask := playerBits (!pol) allSkills.length chunk
      let cap' := applyQuantMask allAgents allSkills cap t.1 t.2.1 mask
      (rem', cap', w, pol, 0, bits')

/-- Deduplicated finite skill universe used by the game verifier. -/
@[expose] def gameSkills (addFresh : Bool) (M : FinModel) (φ : Formula) : List ℕ :=
  let U₀ := dedupNat (baseSkills M φ)
  if addFresh then freshSkill U₀ :: U₀ else U₀

theorem nodup_gameSkills (addFresh : Bool) (M : FinModel) (φ : Formula) :
    (gameSkills addFresh M φ).Nodup := by
  unfold gameSkills
  cases addFresh
  · exact nodup_dedupNat _
  · exact List.nodup_cons.mpr ⟨freshSkill_not_mem _, nodup_dedupNat _⟩

/-- Number of 2-bit rounds allocated to each formula step of the game. -/
@[expose] def gameRoundsPerStep (addFresh : Bool) (M : FinModel) (φ : Formula) : ℕ :=
  M.numWorlds + (gameSkills addFresh M φ).length + 1

/-- Convert `w : ℕ` (bounded by `N`) to unary via counting `{i < N + 1 | i < w}`. -/
@[expose] def clampWorldUnary (N w : ℕ) : ℕ :=
  (List.range (N + 1)).countP fun i => decide (i < w)

theorem clampWorldUnary_eq {N w : ℕ} (hw : w < N + 1) : clampWorldUnary N w = w := by
  unfold clampWorldUnary
  suffices h : ∀ k, w ≤ k → (List.range k).countP (fun i => decide (i < w)) = w from
    h (N + 1) (by omega)
  intro k
  induction k with
  | zero =>
    intro hk
    have hw0 : w = 0 := by omega
    simp [hw0]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hlt : k < w
    · have hwk : w = k + 1 := by omega
      have hall : (List.range k).countP (fun i => decide (i < w)) = k := by
        rw [List.countP_eq_length.mpr (fun i hi => by
          simp only [List.mem_range] at hi; simp; omega), List.length_range]
      simp only [hlt, decide_true, ↓reduceIte, hall]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)

theorem clampWorldUnary_le (N w : ℕ) : clampWorldUnary N w ≤ N + 1 := by
  unfold clampWorldUnary
  exact (List.countP_le_length).trans (by simp)

/-- Game verifier `V ((M, w, φ), bits)` for `ModelChecking m`. -/
@[expose] def mcGameVerifier (addFresh : Bool) (m : LangMask) (p : MCInstance × List Bool) : Bool :=
  let M := p.1.1
  let w := p.1.2.1
  let φ := p.1.2.2
  if !(decide (w < M.numWorlds + 1) && φ.inLang m) then false
  else
    let allAgents := mcAgents M φ
    let allSkills := gameSkills addFresh M φ
    let R := gameRoundsPerStep addFresh M φ
    let initCap := initCapTable M allAgents allSkills
    let wU := clampWorldUnary M.numWorlds w
    let initSt : GameState := (φ.tokens, initCap, wU, true, 0, p.2)
    let finalSt := (mcGameStep (M, allAgents, allSkills, R))^[φ.tokens.length] initSt
    finalSt.2.2.2.2.1 == 1

/-! ### Alternation helpers and capability-table matching -/

theorem initCapTable_matches_of_sub (M : FinModel) (allAgents allSkills : List ℕ)
    (hag : ∀ a, a ∉ allAgents → M.toWeightedModel.C a = ∅)
    (hsk : ∀ a s, s ∈ M.toWeightedModel.C a → s ∈ allSkills) :
    CapMatches allAgents allSkills M.toWeightedModel.C (initCapTable M allAgents allSkills) := by
  refine ⟨by simp [initCapTable_def], ?_, ?_, hag, hsk⟩
  · intro i hi
    simp [initCapTable_def, List.getD_eq_getElem?_getD, hi]
  · intro i hi j hj
    simp only [initCapTable_def, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hj, List.elem_eq_mem, decide_eq_true_eq]
    rfl

theorem alternation_take_split {k m : ℕ} {P : List Bool → List Bool → Prop} :
    Alternation true (List.replicate (2 * (k + m)) 1)
        (fun z => P (z.take (2 * k)) (z.drop (2 * k))) ↔
      Alternation true (List.replicate (2 * k) 1) fun z₁ =>
        Alternation true (List.replicate (2 * m) 1) fun z₂ => P z₁ z₂ := by
  have heq : 2 * (k + m) = 2 * k + 2 * m := by omega
  rw [heq, List.replicate_add]
  have hgen : ∀ (a b : ℕ) (Q : List Bool → List Bool → Prop),
      Alternation true (List.replicate (2 * a) 1 ++ List.replicate (2 * b) 1)
          (fun z => Q (z.take (2 * a)) (z.drop (2 * a))) ↔
        Alternation true (List.replicate (2 * a) 1) fun z₁ =>
          Alternation true (List.replicate (2 * b) 1) fun z₂ => Q z₁ z₂ := by
    intro a
    induction a with
    | zero => intro b Q; simp
    | succ a ih =>
      intro b Q
      have h1 : 2 * (a + 1) = 2 * a + 1 + 1 := by omega
      rw [h1, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      simp_rw [alternation_true_one_cons, alternation_false_one_cons]
      refine exists_congr fun x => forall_congr' fun y => ?_
      have := ih b (fun z₁ z₂ => Q (x :: y :: z₁) z₂)
      simpa [show 2 * a + 1 + 1 = (2 * a + 1) + 1 by omega] using this
  exact hgen k m P

theorem alternation_playerBits_true {k R : ℕ} (hk : k ≤ R) {P : List Bool → Prop} :
    Alternation true (List.replicate (2 * R) 1) (fun z => P (playerBits true k z)) ↔
      ∃ bs : List Bool, bs.length = k ∧ P bs := by
  have hsplit : R = k + (R - k) := by omega
  rw [hsplit]
  have htake : ∀ z : List Bool, playerBits true k z = playerBits true k (z.take (2 * k)) := by
    intro z; unfold playerBits
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : 2 * i < 2 * k)]
  have hfn : (fun z : List Bool => P (playerBits true k z)) =
      (fun z => P (playerBits true k (z.take (2 * k)))) :=
    funext fun z => congrArg P (htake z)
  rw [hfn, alternation_take_split (P := fun z₁ _ => P (playerBits true k z₁))]
  simp_rw [alternation_const]
  clear hsplit htake hfn hk R
  induction k generalizing P with
  | zero => simp [playerBits]
  | succ k ih =>
    rw [alternation_replicate_succ]
    have hpb : ∀ x y (v : List Bool),
        playerBits true (k + 1) (x :: y :: v) = x :: playerBits true k v := by
      intro x y v; unfold playerBits
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [↓reduceIte, Nat.mul_zero, List.getD_cons_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun i _ => ?_
      simp [show 2 * (i + 1) = 2 * i + 2 by omega]
    simp_rw [hpb]
    constructor
    · rintro ⟨x, hx⟩
      rcases (ih (P := fun bs => P (x :: bs))).mp (hx false) with ⟨bs, hlen, hp⟩
      exact ⟨x :: bs, by simp [hlen], hp⟩
    · rintro ⟨bs, hlen, hp⟩
      cases bs with
      | nil => simp at hlen
      | cons x bs =>
        exact ⟨x, fun _ => (ih (P := fun bs' => P (x :: bs'))).mpr ⟨bs, by simpa using hlen, hp⟩⟩

theorem alternation_playerBits_false {k R : ℕ} (hk : k ≤ R) {P : List Bool → Prop} :
    Alternation true (List.replicate (2 * R) 1) (fun z => P (playerBits false k z)) ↔
      ∀ bs : List Bool, bs.length = k → P bs := by
  have hsplit : R = k + (R - k) := by omega
  rw [hsplit]
  have htake : ∀ z : List Bool, playerBits false k z = playerBits false k (z.take (2 * k)) := by
    intro z; unfold playerBits
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : 2 * i + 1 < 2 * k)]
  have hfn : (fun z : List Bool => P (playerBits false k z)) =
      (fun z => P (playerBits false k (z.take (2 * k)))) :=
    funext fun z => congrArg P (htake z)
  rw [hfn, alternation_take_split (P := fun z₁ _ => P (playerBits false k z₁))]
  simp_rw [alternation_const]
  clear hsplit htake hfn hk R
  induction k generalizing P with
  | zero => simp [playerBits]
  | succ k ih =>
    rw [alternation_replicate_succ]
    have hpb : ∀ x y (v : List Bool),
        playerBits false (k + 1) (x :: y :: v) = y :: playerBits false k v := by
      intro x y v; unfold playerBits
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun i _ => ?_
      simp [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
    simp_rw [hpb]
    constructor
    · rintro ⟨_, hx⟩ bs hlen
      cases bs with
      | nil => simp at hlen
      | cons y bs =>
        exact (ih (P := fun bs' => P (y :: bs'))).mp (hx y) bs (by simpa using hlen)
    · intro hall
      exact ⟨false, fun y => (ih (P := fun bs' => P (y :: bs'))).mpr fun bs hlen =>
        hall (y :: bs) (by simp [hlen])⟩

theorem countP_id_surj (N : ℕ) (u : ℕ) (hu : u < N + 1) :
    ∃ bs : List Bool, bs.length = N ∧ bs.countP id = u := by
  refine ⟨List.replicate u true ++ List.replicate (N - u) false, by simp; omega, ?_⟩
  simp [List.countP_replicate]

theorem countP_id_lt {N : ℕ} {bs : List Bool} (hbs : bs.length = N) :
    bs.countP id < N + 1 := by
  have := List.countP_le_length (p := id) (l := bs)
  omega

/-- Subset of `allSkills` selected by Boolean mask `mask`. -/
def maskToSet (allSkills : List ℕ) (mask : List Bool) : Set ℕ :=
  {s | ∃ j, ∃ hj : j < allSkills.length, allSkills[j] = s ∧ mask.getD j false = true}

theorem maskToSet_subset (allSkills : List ℕ) (mask : List Bool) :
    maskToSet allSkills mask ⊆ {s | s ∈ allSkills} := by
  rintro s ⟨j, hj, rfl, _⟩
  exact List.getElem_mem hj

theorem mem_maskToSet_getElem {allSkills : List ℕ} (hnd : allSkills.Nodup)
    (mask : List Bool) {j : ℕ} (hj : j < allSkills.length) :
    allSkills[j] ∈ maskToSet allSkills mask ↔ mask.getD j false = true := by
  constructor
  · rintro ⟨j', hj', heq, hm⟩
    have hjj : j' = j := (List.Nodup.getElem_inj_iff hnd).mp heq
    subst hjj
    exact hm
  · intro hm
    exact ⟨j, hj, rfl, hm⟩

theorem exists_mask_of_subset {allSkills : List ℕ} (_hnd : allSkills.Nodup)
    {S : Set ℕ} (hS : S ⊆ {s | s ∈ allSkills}) :
    ∃ mask : List Bool, mask.length = allSkills.length ∧ maskToSet allSkills mask = S := by
  classical
  refine ⟨allSkills.map fun s => decide (s ∈ S), by simp, ?_⟩
  ext s
  constructor
  · rintro ⟨j, hj, rfl, hm⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, decide_eq_true_eq] at hm
    exact hm
  · intro hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hS hs)
    refine ⟨j, hj, rfl, ?_⟩
    simp [List.getD_eq_getElem?_getD, hj, hs]

theorem applyQuantMask_matches {allAgents allSkills : List ℕ} (hnd : allSkills.Nodup)
    {C : ℕ → Set ℕ} {cap : CapTable} (hcap : CapMatches allAgents allSkills C cap) {a : ℕ}
    (ha : a ∈ allAgents) (mask : List Bool) :
    let S := maskToSet allSkills mask
    CapMatches allAgents allSkills (updUnion C a S)
        (applyQuantMask allAgents allSkills cap .boxPlus a mask) ∧
    CapMatches allAgents allSkills (updDiff C a S)
        (applyQuantMask allAgents allSkills cap .boxMinus a mask) ∧
    CapMatches allAgents allSkills (updAssign C a S)
        (applyQuantMask allAgents allSkills cap .boxReskill a mask) := by
  rcases hcap with ⟨hlen, hrowlen, hcell, hout, hin⟩
  dsimp only
  refine ⟨⟨by simp [applyQuantMask], ?_, ?_, ?_, ?_⟩,
    ⟨by simp [applyQuantMask], ?_, ?_, ?_, ?_⟩,
    ⟨by simp [applyQuantMask], ?_, ?_, ?_, ?_⟩⟩
  -- boxPlus
  · intro i hi
    simp only [applyQuantMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, beq_iff_eq,
      ↓reduceIte]
    split_ifs
    · simp
    · have h := hrowlen i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
        using h
  · intro i hi j hj
    simp only [applyQuantMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hi, beq_iff_eq, ↓reduceIte, updUnion_def]
    split_ifs with heq
    · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
        Bool.or_eq_true, Set.mem_union]
      simp_rw [← List.getD_eq_getElem?_getD]
      rw [hcell i hi j hj, ← mem_maskToSet_getElem hnd mask hj, heq]
    · have hcap_eq : cap.getD i (List.replicate allSkills.length false) = cap.getD i [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
      simp_rw [← List.getD_eq_getElem?_getD]
      rw [hcap_eq, hcell i hi j hj]
  · intro x hx
    have hne : x ≠ a := fun h => hx (h ▸ ha)
    simp [updUnion_def, hne, hout x hx]
  · intro x s hs
    simp only [updUnion_def] at hs
    split_ifs at hs
    · rcases hs with hs | hs
      · exact hin a s hs
      · exact maskToSet_subset allSkills mask hs
    · exact hin x s hs
  -- boxMinus
  · intro i hi
    simp only [applyQuantMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, beq_iff_eq,
      reduceCtorEq, ↓reduceIte]
    split_ifs
    · simp
    · have h := hrowlen i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
        using h
  · intro i hi j hj
    simp only [applyQuantMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hi, beq_iff_eq, reduceCtorEq, ↓reduceIte, updDiff_def]
    split_ifs with heq
    · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
        Bool.and_eq_true, Bool.not_eq_true', Set.mem_sdiff]
      simp_rw [← List.getD_eq_getElem?_getD]
      rw [hcell i hi j hj, heq, mem_maskToSet_getElem hnd mask hj]
      cases mask.getD j false <;> simp
    · have hcap_eq : cap.getD i (List.replicate allSkills.length false) = cap.getD i [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
      simp_rw [← List.getD_eq_getElem?_getD]
      rw [hcap_eq, hcell i hi j hj]
  · intro x hx
    have hne : x ≠ a := fun h => hx (h ▸ ha)
    simp [updDiff_def, hne, hout x hx]
  · intro x s hs
    simp only [updDiff_def] at hs
    split_ifs at hs
    · exact hin a s hs.1
    · exact hin x s hs
  -- boxReskill
  · intro i hi
    simp only [applyQuantMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, beq_iff_eq,
      reduceCtorEq, ↓reduceIte]
    split_ifs
    · simp
    · have h := hrowlen i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
        using h
  · intro i hi j hj
    simp only [applyQuantMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hi, beq_iff_eq, reduceCtorEq, ↓reduceIte, updAssign_def]
    split_ifs with heq
    · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
      simp_rw [← List.getD_eq_getElem?_getD]
      exact (mem_maskToSet_getElem hnd mask hj).symm
    · have hcap_eq : cap.getD i (List.replicate allSkills.length false) = cap.getD i [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
      simp_rw [← List.getD_eq_getElem?_getD]
      rw [hcap_eq, hcell i hi j hj]
  · intro x hx
    have hne : x ≠ a := fun h => hx (h ▸ ha)
    simp [updAssign_def, hne, hout x hx]
  · intro x s hs
    simp only [updAssign_def] at hs
    split_ifs at hs
    · exact maskToSet_subset allSkills mask hs
    · exact hin x s hs

theorem mcGameStep_status_ne_zero (par : GameParams) (rem : List FormulaToken)
    (cap : CapTable) (w : ℕ) (pol : Bool) {st : ℕ} (hst : st ≠ 0) (bits : List Bool) (k : ℕ) :
    (mcGameStep par)^[k] (rem, cap, w, pol, st, bits) = (rem, cap, w, pol, st, bits) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [mcGameStep, hst]

/-- Accessibility step lemma unifying `K_a`, `C_G`, `D_G`, `E_G`, `F_G` in the game proof. -/
theorem modal_game_step_iff {M : FinModel} {R k : ℕ} (hR : M.numWorlds ≤ R)
    (pol : Bool)
    (accBool : ℕ → Bool) (accProp : Fin (M.numWorlds + 1) → Prop)
    (hacc : ∀ u (hu : u < M.numWorlds + 1), accBool u = true ↔ accProp ⟨u, hu⟩)
    (body : ℕ → List Bool → Bool) (bodyProp : Fin (M.numWorlds + 1) → Prop)
    (hbody : ∀ u (hu : u < M.numWorlds + 1),
      Alternation true (List.replicate (2 * (k * R)) 1) (fun z => body u z = true) ↔
        (if pol then bodyProp ⟨u, hu⟩ else ¬ bodyProp ⟨u, hu⟩)) :
    Alternation true (List.replicate (2 * ((k + 1) * R)) 1)
      (fun z =>
        let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
        (if accBool u then body u (z.drop (2 * R)) else pol) = true) ↔
      (if pol then ∀ u : Fin (M.numWorlds + 1), accProp u → bodyProp u
       else ¬ ∀ u : Fin (M.numWorlds + 1), accProp u → bodyProp u) := by
  have heq : (k + 1) * R = R + k * R := by ring
  rw [heq, alternation_take_split (k := R) (m := k * R)
    (P := fun chunk z' =>
      let u := (playerBits (!pol) M.numWorlds chunk).countP id
      (if accBool u then body u z' else pol) = true)]
  cases pol
  · -- pol = false: existential chooses u
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [alternation_playerBits_true hR (P := fun bs =>
      Alternation true (List.replicate (2 * (k * R)) 1) fun z' =>
        (if accBool (bs.countP id) then body (bs.countP id) z' else false) = true)]
    constructor
    · rintro ⟨bs, hbs, hwin⟩ hall
      have hu : bs.countP id < M.numWorlds + 1 := countP_id_lt hbs
      by_cases ha : accBool (bs.countP id) = true
      · simp only [ha, ↓reduceIte] at hwin
        have hnb := (hbody _ hu).mp hwin
        simp only [Bool.false_eq_true, ↓reduceIte] at hnb
        exact hnb (hall ⟨_, hu⟩ ((hacc _ hu).mp ha))
      · simp only [Bool.not_eq_true] at ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte, alternation_const] at hwin
    · intro hnot
      rw [not_forall] at hnot
      rcases hnot with ⟨u, hu⟩
      rw [not_imp] at hu
      rcases countP_id_surj M.numWorlds u.1 u.2 with ⟨bs, hbs, hcnt⟩
      refine ⟨bs, hbs, ?_⟩
      rw [hcnt, (hacc u.1 u.2).mpr hu.1]
      simp only [↓reduceIte]
      exact (hbody u.1 u.2).mpr (by simpa using hu.2)
  · -- pol = true: universal chooses u
    simp only [Bool.not_true, ↓reduceIte]
    rw [alternation_playerBits_false hR (P := fun bs =>
      Alternation true (List.replicate (2 * (k * R)) 1) fun z' =>
        (if accBool (bs.countP id) then body (bs.countP id) z' else true) = true)]
    constructor
    · intro hall u ha
      rcases countP_id_surj M.numWorlds u.1 u.2 with ⟨bs, hbs, hcnt⟩
      have hwin := hall bs hbs
      rw [hcnt, (hacc u.1 u.2).mpr ha] at hwin
      simp only [↓reduceIte] at hwin
      exact (hbody u.1 u.2).mp hwin
    · intro hall bs hbs
      have hu : bs.countP id < M.numWorlds + 1 := countP_id_lt hbs
      by_cases ha : accBool (bs.countP id) = true
      · simp only [ha, ↓reduceIte]
        exact (hbody _ hu).mpr (by simpa using hall ⟨_, hu⟩ ((hacc _ hu).mp ha))
      · simp only [Bool.not_eq_true] at ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte, alternation_const]

end GameVerifierInfra

/-! ### Public equation API -/

section PSPACEGameAPI

theorem LangMask.LCDEFull_def : LangMask.LCDEFull =
    { hasC := true, hasD := true, hasE := true, hasF := false,
      hasUp := true, hasDown := true, hasReskill := true, hasLearn := true,
      hasBoxPlus := true, hasBoxMinus := true, hasBoxReskill := true, hasU := false } := rfl
theorem LangMask.LCDEFBoxMinus_def : LangMask.LCDEFBoxMinus =
    { hasC := true, hasD := true, hasE := true, hasF := true,
      hasUp := true, hasDown := true, hasReskill := true, hasLearn := true,
      hasBoxPlus := false, hasBoxMinus := true, hasBoxReskill := false, hasU := false } := rfl
theorem baseSkills_def (M : FinModel) (φ : Formula) :
    baseSkills M φ =
      M.edges.flatMap (fun e => e.2.2) ++ M.caps.flatMap Prod.snd ++ φ.tokens.flatMap tokenSkills :=
  rfl
theorem freshSkill_def (U₀ : List ℕ) : freshSkill U₀ = U₀.foldl max 0 + 1 := rfl
theorem collapseSet_def (U₀ : List ℕ) (sStar : ℕ) (X : Set ℕ) :
    collapseSet U₀ sStar X =
      (X ∩ {s | s ∈ U₀}) ∪
        @ite _ (X \ {s | s ∈ U₀}).Nonempty (Classical.propDecidable _) {sStar} ∅ := rfl
theorem collapseCap_def (U₀ : List ℕ) (sStar : ℕ) (C : ℕ → Set ℕ) (a : ℕ) :
    collapseCap U₀ sStar C a = collapseSet U₀ sStar (C a) := rfl

section FinSkillModelsAPI

variable {U : List ℕ} {M : FinModel} {C : ℕ → Set ℕ} {w : Fin (M.numWorlds + 1)}

theorem FinSkillModels_atom (p : ℕ) :
    FinSkillModels U M C w (.atom p) ↔ p ∈ M.toWeightedModel.val w := Iff.rfl
theorem FinSkillModels_neg (ψ : Formula) :
    FinSkillModels U M C w (.neg ψ) ↔ ¬ FinSkillModels U M C w ψ := Iff.rfl
theorem FinSkillModels_imp (ψ χ : Formula) :
    FinSkillModels U M C w (.imp ψ χ) ↔
      (FinSkillModels U M C w ψ → FinSkillModels U M C w χ) := Iff.rfl
theorem FinSkillModels_know (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.know a ψ) ↔
      ∀ u, C a ⊆ M.toWeightedModel.E w u → FinSkillModels U M C u ψ := Iff.rfl
theorem FinSkillModels_common (G : AgentGroup) (ψ : Formula) :
    FinSkillModels U M C w (.common G ψ) ↔
      ∀ u, (M.toWeightedModel.withCap C).GPath G w u → FinSkillModels U M C u ψ := Iff.rfl
theorem FinSkillModels_distrib (G : AgentGroup) (ψ : Formula) :
    FinSkillModels U M C w (.distrib G ψ) ↔
      ∀ u, (M.toWeightedModel.withCap C).groupUnionCap G ⊆ M.toWeightedModel.E w u →
        FinSkillModels U M C u ψ := Iff.rfl
theorem FinSkillModels_every (G : AgentGroup) (ψ : Formula) :
    FinSkillModels U M C w (.every G ψ) ↔
      ∀ a ∈ G.toList, ∀ u, C a ⊆ M.toWeightedModel.E w u → FinSkillModels U M C u ψ := Iff.rfl
theorem FinSkillModels_field (G : AgentGroup) (ψ : Formula) :
    FinSkillModels U M C w (.field G ψ) ↔
      ∀ u, (M.toWeightedModel.withCap C).groupInterCap G ⊆ M.toWeightedModel.E w u →
        FinSkillModels U M C u ψ := Iff.rfl
theorem FinSkillModels_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.upskill S a ψ) ↔
      FinSkillModels U M (updUnion C a {s | s ∈ S}) w ψ := Iff.rfl
theorem FinSkillModels_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.downskill S a ψ) ↔
      FinSkillModels U M (updDiff C a {s | s ∈ S}) w ψ := Iff.rfl
theorem FinSkillModels_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.reskill S a ψ) ↔
      FinSkillModels U M (updAssign C a {s | s ∈ S}) w ψ := Iff.rfl
theorem FinSkillModels_learn (b a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.learn b a ψ) ↔ FinSkillModels U M (updLearn C a b) w ψ := Iff.rfl
theorem FinSkillModels_boxPlus (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.boxPlus a ψ) ↔
      ∀ S : Set ℕ, S ⊆ {s | s ∈ U} → FinSkillModels U M (updUnion C a S) w ψ := Iff.rfl
theorem FinSkillModels_boxMinus (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.boxMinus a ψ) ↔
      ∀ S : Set ℕ, S ⊆ {s | s ∈ U} → FinSkillModels U M (updDiff C a S) w ψ := Iff.rfl
theorem FinSkillModels_boxReskill (a : ℕ) (ψ : Formula) :
    FinSkillModels U M C w (.boxReskill a ψ) ↔
      ∀ S : Set ℕ, S ⊆ {s | s ∈ U} → FinSkillModels U M (updAssign C a S) w ψ := Iff.rfl
theorem FinSkillModels_univ (ψ : Formula) :
    FinSkillModels U M C w (.univ ψ) ↔ ∀ u, FinSkillModels U M C u ψ := Iff.rfl

end FinSkillModelsAPI

theorem playerBits_def (isEx : Bool) (k : ℕ) (chunk : List Bool) :
    playerBits isEx k chunk =
      (List.range k).map fun i => chunk.getD (if isEx then 2 * i else 2 * i + 1) false := rfl
theorem gameSkills_def (addFresh : Bool) (M : FinModel) (φ : Formula) :
    gameSkills addFresh M φ =
      let U₀ := dedupNat (baseSkills M φ)
      if addFresh then freshSkill U₀ :: U₀ else U₀ := rfl
theorem gameRoundsPerStep_def (addFresh : Bool) (M : FinModel) (φ : Formula) :
    gameRoundsPerStep addFresh M φ = M.numWorlds + (gameSkills addFresh M φ).length + 1 := rfl
theorem clampWorldUnary_def (N w : ℕ) :
    clampWorldUnary N w = (List.range (N + 1)).countP fun i => decide (i < w) := rfl
theorem skipStep_def (st : ℕ × List FormulaToken) :
    skipStep st =
      if st.1 == 0 || st.2.isEmpty then st
      else
        let t := st.2.headD (.atom, 0, [])
        if t.1 == .atom then (st.1 - 1, st.2.tail)
        else if t.1 == .imp then (st.1 + 1, st.2.tail)
        else (st.1, st.2.tail) := rfl
theorem skipFormula_def (ts : List FormulaToken) :
    skipFormula ts = (skipStep^[ts.length] (1, ts)).2 := rfl
theorem gReachStep_def (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (reach : List Bool) :
    gReachStep M allAgents allSkills cap G reach =
      let N := M.numWorlds + 1
      (List.range N).map fun y =>
        reach.getD y false ||
          (List.range N).any fun z =>
            reach.getD z false && gStepBool M allAgents allSkills cap G z y := rfl
theorem gPathBool_def (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (w u : ℕ) :
    gPathBool M allAgents allSkills cap G w u =
      let N := M.numWorlds + 1
      let init := (List.range N).map fun y => gStepBool M allAgents allSkills cap G w y
      ((gReachStep M allAgents allSkills cap G)^[N] init).getD u false := rfl
theorem applyQuantMask_def (allAgents allSkills : List ℕ) (cap : CapTable)
    (k : FormulaKind) (a : ℕ) (mask : List Bool) :
    applyQuantMask allAgents allSkills cap k a mask =
      (List.range allAgents.length).map fun i =>
        if allAgents.getD i 0 == a then
          if k == .boxPlus then
            (List.range allSkills.length).map fun j =>
              (cap.getD i []).getD j false || mask.getD j false
          else if k == .boxMinus then
            (List.range allSkills.length).map fun j =>
              (cap.getD i []).getD j false && !(mask.getD j false)
          else
            (List.range allSkills.length).map fun j => mask.getD j false
        else
          cap.getD i (List.replicate allSkills.length false) := rfl

theorem mcGameStep_def (par : GameParams) (st : GameState) :
    mcGameStep par st =
      let M := par.1; let allAgents := par.2.1; let allSkills := par.2.2.1; let R := par.2.2.2
      let rem := st.1; let cap := st.2.1; let w := st.2.2.1
      let pol := st.2.2.2.1; let status := st.2.2.2.2.1; let bits := st.2.2.2.2.2
      if status != 0 || rem.isEmpty then st
      else
        let t := rem.headD (.atom, 0, []); let rem' := rem.tail
        let chunk := bits.take (2 * R); let bits' := bits.drop (2 * R)
        if t.1 == .atom then
          let holds := (M.valAtoms w).elem t.2.1
          (rem', cap, w, pol, if holds == pol then 1 else 2, bits')
        else if t.1 == .neg then (rem', cap, w, !pol, 0, bits')
        else if t.1 == .imp then
          if (playerBits pol 1 chunk).headD false then (skipFormula rem', cap, w, pol, 0, bits')
          else (rem', cap, w, !pol, 0, bits')
        else if t.1 == .know then
          let u := (playerBits (!pol) M.numWorlds chunk).countP id
          let acc := rowSubsetEdge M allSkills
            (lookupCapRow allAgents allSkills.length cap t.2.1) w u
          if acc then (rem', cap, u, pol, 0, bits')
          else (rem', cap, w, pol, if pol then 1 else 2, bits')
        else if t.1 == .common then
          let G := t.2.1 :: t.2.2; let u := (playerBits (!pol) M.numWorlds chunk).countP id
          if gPathBool M allAgents allSkills cap G w u then (rem', cap, u, pol, 0, bits')
          else (rem', cap, w, pol, if pol then 1 else 2, bits')
        else if t.1 == .distrib then
          let G := t.2.1 :: t.2.2; let u := (playerBits (!pol) M.numWorlds chunk).countP id
          let unionRow := (List.range allSkills.length).map fun j =>
            G.any fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
          if rowSubsetEdge M allSkills unionRow w u then (rem', cap, u, pol, 0, bits')
          else (rem', cap, w, pol, if pol then 1 else 2, bits')
        else if t.1 == .every then
          let G := t.2.1 :: t.2.2; let u := (playerBits (!pol) M.numWorlds chunk).countP id
          if gStepBool M allAgents allSkills cap G w u then (rem', cap, u, pol, 0, bits')
          else (rem', cap, w, pol, if pol then 1 else 2, bits')
        else if t.1 == .field then
          let G := t.2.1 :: t.2.2; let u := (playerBits (!pol) M.numWorlds chunk).countP id
          let interRow := (List.range allSkills.length).map fun j =>
            G.all fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
          if rowSubsetEdge M allSkills interRow w u then (rem', cap, u, pol, 0, bits')
          else (rem', cap, w, pol, if pol then 1 else 2, bits')
        else if t.1 == .upskill || t.1 == .downskill || t.1 == .reskill || t.1 == .learn then
          (rem', applyCapToken allAgents allSkills cap t, w, pol, 0, bits')
        else
          let mask := playerBits (!pol) allSkills.length chunk
          (rem', applyQuantMask allAgents allSkills cap t.1 t.2.1 mask, w, pol, 0, bits') := rfl

theorem mcGameVerifier_def (addFresh : Bool) (m : LangMask) (p : MCInstance × List Bool) :
    mcGameVerifier addFresh m p =
      let M := p.1.1; let w := p.1.2.1; let φ := p.1.2.2
      if !(decide (w < M.numWorlds + 1) && φ.inLang m) then false
      else
        let allAgents := mcAgents M φ; let allSkills := gameSkills addFresh M φ
        let R := gameRoundsPerStep addFresh M φ
        let initCap := initCapTable M allAgents allSkills
        let initSt : GameState := (φ.tokens, initCap, clampWorldUnary M.numWorlds w, true, 0, p.2)
        ((mcGameStep (M, allAgents, allSkills, R))^[φ.tokens.length] initSt).2.2.2.2.1 == 1 :=
  rfl

end PSPACEGameAPI

end Papers.arxiv_2504_01733
