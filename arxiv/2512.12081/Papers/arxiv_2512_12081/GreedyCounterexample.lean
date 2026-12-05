module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12081.ChargerPlacement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eight-Node Counterexample to Optimality of Greedy EV Charger Placement

This module formalizes the eight-node network counterexample from Section IV-A
(`\subsection{Greedy Selection does not guarantee optimality}`, Figure `\label{fig:non-optimal}`)
of `2025_version.tex` (`arXiv:2512.12081v1`), proving that greedy
station placement (`Algorithm \ref{alg:greedyEV}`) selects `{c_2, c_1}` or `{c_2, c_3}` with total
equilibrium delay `2`, whereas the optimal placement `{c_1, c_3}` achieves total delay `1.6`.

## Main declarations

- **Eight-node network and link delays**:
  `Papers.arxiv_2512_12081.CounterPred`, `Papers.arxiv_2512_12081.CounterHom`,
  `Papers.arxiv_2512_12081.counterLinkDelay`, `Papers.arxiv_2512_12081.counterChargerDelay`,
  `Papers.arxiv_2512_12081.counterBenefit`, `Papers.arxiv_2512_12081.counterDemand`,
  `Papers.arxiv_2512_12081.counterCandidateSet`.
- **Equilibrium delay evaluation and suboptimality of greedy placement**:
  `Papers.arxiv_2512_12081.exists_counter_wardropEquilibrium`,
  `Papers.arxiv_2512_12081.counterEquilibriumFlow`,
  `Papers.arxiv_2512_12081.counterEquilibriumFlow_isFeasible`,
  `Papers.arxiv_2512_12081.counterEquilibriumFlow_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.counterEvalDelay`,
  `Papers.arxiv_2512_12081.totalDelay_counter_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.counterEvalDelay_eq`,
  `Papers.arxiv_2512_12081.isGreedyOutcome_suboptimal_of_wardrop`,
  `Papers.arxiv_2512_12081.greedyPlacement_suboptimal_counterexample`,
  `Papers.arxiv_2512_12081.exists_greedy_suboptimal_counterexample`.

## Source correspondence

Formalizes Section IV-A (`\subsection{Greedy Selection does not guarantee optimality}`, lines
622–667, Figure `\label{fig:non-optimal}`) of `2025_version.tex`
(`arXiv:2512.12081v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Section IV-A eight-node non-optimality counterexample -/

section Counterexample

/-- Directed edge predicate of the eight-node network (`0=O, 1=c0, 2=c4, 3=c3, 4=c2, 5=c5, 6=c1,
7=D`). -/
abbrev CounterPred (u v : Fin 8) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 7) ∨
  (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 7) ∨
  (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 5)

/-- Arrow family of the eight-node counterexample network. -/
def CounterHom (u v : Fin 8) : Type := PLift (CounterPred u v)

/-- Decidable equality on arrows of the eight-node counterexample network. -/
instance instDecidableEqCounterHom (u v : Fin 8) : DecidableEq (CounterHom u v) := by
  unfold CounterHom; infer_instance

/-- Fintype instance on arrows of the eight-node counterexample network. -/
instance instFintypeCounterHom (u v : Fin 8) : Fintype (CounterHom u v) := by
  unfold CounterHom; infer_instance

/-- At most one directed arrow joins any ordered pair of vertices in `CounterHom`. -/
instance instSubsingletonCounterHom (u v : Fin 8) : Subsingleton (CounterHom u v) := by
  unfold CounterHom; infer_instance

/-- Link delay functions of the eight-node network: `10` on `(O, c0)` and `(c0, D)`, `x` on
`(O, c4)` and `(c5, D)`, `1.1 = 11/10` on `(c3, D)` and `(c1, c5)`, and `0` on `(c4, c3)`,
`(c4, c2)`, `(c2, c5)`, and `(O, c1)`. -/
noncomputable def counterLinkDelay : LinkDelay CounterHom :=
  fun u v _ x ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) then 10
    else if (u = 0 ∧ v = 2) ∨ (u = 5 ∧ v = 7) then x
    else if (u = 3 ∧ v = 7) ∨ (u = 6 ∧ v = 5) then 11 / 10
    else 0

/-- Charging station delay functions in the eight-node network (zero). -/
def counterChargerDelay : Fin 8 → ℝ → ℝ := fun _ _ ↦ 0

/-- Charging benefit vector in the eight-node network (zero; only `F2` drivers are present). -/
def counterBenefit : Fin 1 → ℝ := fun _ ↦ 0

/-- OD demand vector in the eight-node network: unit flow (`1`) of mandatory-charging `F2` drivers
from `O = 0` to `D = 7`. -/
def counterDemand : Fin 1 → AgentCategory → ℝ :=
  fun _ t ↦ match t with | .F1 => 0 | .F2 => 1 | .F3 => 0

/-- Candidate EV charging station locations `{c3, c2, c1} = {3, 4, 6}` in the eight-node
counterexample network (in addition to the default station `c0 = 1`). -/
def counterCandidateSet : Finset (Fin 8) := {3, 4, 6}

theorem counterCandidateSet_def : counterCandidateSet = {3, 4, 6} := rfl

private lemma counterLinkDelay_apply {u v : Fin 8} (e : CounterHom u v) (x : ℝ) :
    counterLinkDelay e x =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) then 10
      else if (u = 0 ∧ v = 2) ∨ (u = 5 ∧ v = 7) then x
      else if (u = 3 ∧ v = 7) ∨ (u = 6 ∧ v = 5) then 11 / 10
      else 0 := rfl

private lemma counterHom_eq {u v : Fin 8} (e₁ e₂ : CounterHom u v) : e₁ = e₂ :=
  Subsingleton.elim e₁ e₂

private def counterRank : Fin 8 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨5, _⟩ => 3
  | ⟨1, _⟩ => 4
  | ⟨7, _⟩ => 5

private lemma counterRank_lt_of_hom {u v : Fin 8} (e : CounterHom u v) :
    counterRank u < counterRank v := by
  have hd := e.down
  dsimp only [CounterPred] at hd
  fin_cases u <;> fin_cases v <;> simp_all [counterRank]

private lemma counterRank_le_of_walk {u v : Fin 8} (w : TauCeti.ArrowWalk CounterHom u v) :
    counterRank u ≤ counterRank v := by
  induction w with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (counterRank_lt_of_hom e).le

private lemma eq_of_rank_eq_of_walk {u v : Fin 8} (w : TauCeti.ArrowWalk CounterHom u v)
    (h : counterRank u = counterRank v) : u = v := by
  cases w with
  | nil => rfl
  | cons w' e =>
      have := counterRank_le_of_walk w'; have := counterRank_lt_of_hom e; omega

private lemma walk_self_eq_nil {u : Fin 8} (w : TauCeti.ArrowWalk CounterHom u u) :
    w = TauCeti.ArrowWalk.nil u := by
  cases w with
  | nil => rfl
  | cons w' e =>
      have := counterRank_le_of_walk w'; have := counterRank_lt_of_hom e; omega

private lemma no_walk_of_rank_gt {u v : Fin 8} (h : counterRank v < counterRank u)
    (w : TauCeti.ArrowWalk CounterHom u v) : False :=
  Nat.not_le_of_gt h (counterRank_le_of_walk w)

private def ce01 : CounterHom 0 1 := ⟨by decide⟩
private def ce17 : CounterHom 1 7 := ⟨by decide⟩
private def ce02 : CounterHom 0 2 := ⟨by decide⟩
private def ce23 : CounterHom 2 3 := ⟨by decide⟩
private def ce37 : CounterHom 3 7 := ⟨by decide⟩
private def ce24 : CounterHom 2 4 := ⟨by decide⟩
private def ce45 : CounterHom 4 5 := ⟨by decide⟩
private def ce57 : CounterHom 5 7 := ⟨by decide⟩
private def ce06 : CounterHom 0 6 := ⟨by decide⟩
private def ce65 : CounterHom 6 5 := ⟨by decide⟩

private lemma pred_0_of_hom {v : Fin 8} (hv : v = 1 ∨ v = 2 ∨ v = 6) {u : Fin 8}
    (e : CounterHom u v) : u = 0 := by
  have hd := e.down; dsimp only [CounterPred] at hd; fin_cases u <;> fin_cases v <;> simp_all

private lemma pred_2_of_hom {v : Fin 8} (hv : v = 3 ∨ v = 4) {u : Fin 8}
    (e : CounterHom u v) : u = 2 := by
  have hd := e.down; dsimp only [CounterPred] at hd; fin_cases u <;> fin_cases v <;> simp_all

private lemma walk_0_of_pred_0 {v : Fin 8} (hv : v = 1 ∨ v = 2 ∨ v = 6)
    (e₀ : CounterHom 0 v) (w : TauCeti.ArrowWalk CounterHom 0 v) :
    w = (TauCeti.ArrowWalk.nil 0).cons e₀ := by
  cases w with
  | nil => simp at hv
  | cons w' e =>
      have hu := pred_0_of_hom hv e; subst hu
      rw [walk_self_eq_nil w', counterHom_eq e e₀]

private lemma walk_0_1_eq (w : TauCeti.ArrowWalk CounterHom 0 1) :
    w = (TauCeti.ArrowWalk.nil 0).cons ce01 :=
  walk_0_of_pred_0 (by decide) ce01 w

private lemma walk_0_2_eq (w : TauCeti.ArrowWalk CounterHom 0 2) :
    w = (TauCeti.ArrowWalk.nil 0).cons ce02 :=
  walk_0_of_pred_0 (by decide) ce02 w

private lemma walk_0_6_eq (w : TauCeti.ArrowWalk CounterHom 0 6) :
    w = (TauCeti.ArrowWalk.nil 0).cons ce06 :=
  walk_0_of_pred_0 (by decide) ce06 w

private lemma walk_0_of_pred_2 {v : Fin 8} (hv : v = 3 ∨ v = 4)
    (e₀ : CounterHom 2 v) (w : TauCeti.ArrowWalk CounterHom 0 v) :
    w = ((TauCeti.ArrowWalk.nil 0).cons ce02).cons e₀ := by
  cases w with
  | nil => simp at hv
  | cons w' e =>
      have hu := pred_2_of_hom hv e; subst hu
      rw [walk_0_2_eq w', counterHom_eq e e₀]

private lemma walk_0_3_eq (w : TauCeti.ArrowWalk CounterHom 0 3) :
    w = ((TauCeti.ArrowWalk.nil 0).cons ce02).cons ce23 :=
  walk_0_of_pred_2 (by decide) ce23 w

private lemma walk_0_4_eq (w : TauCeti.ArrowWalk CounterHom 0 4) :
    w = ((TauCeti.ArrowWalk.nil 0).cons ce02).cons ce24 :=
  walk_0_of_pred_2 (by decide) ce24 w

private lemma no_walk_to_1_of_rank_two {s : Fin 8} (hs : counterRank s = 2)
    (w : TauCeti.ArrowWalk CounterHom s 1) : False := by
  cases w with
  | nil => simp [counterRank] at hs
  | cons w' e =>
      rename_i m
      have hm : m = 0 := by
        have hd := e.down; dsimp only [CounterPred] at hd; fin_cases m <;> simp_all
      subst hm
      exact no_walk_of_rank_gt (by change 0 < counterRank s; omega) w'

private lemma walk_1_7_eq (w : TauCeti.ArrowWalk CounterHom 1 7) :
    w = (TauCeti.ArrowWalk.nil 1).cons ce17 := by
  cases w with
  | cons w' e =>
      rename_i u
      have hu : u = 1 ∨ u = 3 ∨ u = 5 := by
        have hd := e.down; dsimp only [CounterPred] at hd; fin_cases u <;> simp_all
      rcases hu with rfl | rfl | rfl
      · rw [walk_self_eq_nil w', counterHom_eq e ce17]
      · exact False.elim (no_walk_of_rank_gt (by decide) w')
      · exact False.elim (no_walk_of_rank_gt (by decide) w')

private lemma walk_to_7_decomp {s : Fin 8} (hs : counterRank s = 2)
    (w : TauCeti.ArrowWalk CounterHom s 7) :
    (∃ e : CounterHom s 7, w = (TauCeti.ArrowWalk.nil s).cons e) ∨
      (∃ e₁ : CounterHom s 5, w = ((TauCeti.ArrowWalk.nil s).cons e₁).cons ce57) := by
  cases w with
  | nil => simp [counterRank] at hs
  | cons w' e =>
      rename_i u
      have hu : u = 1 ∨ u = 3 ∨ u = 5 := by
        have hd := e.down; dsimp only [CounterPred] at hd; fin_cases u <;> simp_all
      rcases hu with rfl | rfl | rfl
      · exact False.elim (no_walk_to_1_of_rank_two hs w')
      · have hs3 : s = 3 := eq_of_rank_eq_of_walk w' (by change counterRank s = 2; exact hs)
        subst hs3
        exact Or.inl ⟨e, by rw [walk_self_eq_nil w']⟩
      · cases w' with
        | nil => simp [counterRank] at hs
        | cons w'' e₁ =>
            rename_i m
            have hm : m = 4 ∨ m = 6 := by
              have hd := e₁.down; dsimp only [CounterPred] at hd; fin_cases m <;> simp_all
            have hsm : s = m := eq_of_rank_eq_of_walk w''
              (by rcases hm with rfl | rfl <;> exact hs)
            subst hsm
            exact Or.inr ⟨e₁, by rw [walk_self_eq_nil w'', counterHom_eq e ce57]⟩

private lemma walk_3_7_eq (w : TauCeti.ArrowWalk CounterHom 3 7) :
    w = (TauCeti.ArrowWalk.nil 3).cons ce37 := by
  rcases walk_to_7_decomp rfl w with ⟨e, rfl⟩ | ⟨e₁, _⟩
  · rw [counterHom_eq e ce37]
  · have hd := e₁.down; dsimp only [CounterPred] at hd; simp at hd

private lemma walk_4_7_eq (w : TauCeti.ArrowWalk CounterHom 4 7) :
    w = ((TauCeti.ArrowWalk.nil 4).cons ce45).cons ce57 := by
  rcases walk_to_7_decomp rfl w with ⟨e, _⟩ | ⟨e₁, rfl⟩
  · have hd := e.down; dsimp only [CounterPred] at hd; simp at hd
  · rw [counterHom_eq e₁ ce45]

private lemma walk_6_7_eq (w : TauCeti.ArrowWalk CounterHom 6 7) :
    w = ((TauCeti.ArrowWalk.nil 6).cons ce65).cons ce57 := by
  rcases walk_to_7_decomp rfl w with ⟨e, _⟩ | ⟨e₁, rfl⟩
  · have hd := e.down; dsimp only [CounterPred] at hd; simp at hd
  · rw [counterHom_eq e₁ ce65]

private def spTwo {a b c : Fin 8} (e₁ : CounterHom a b) (e₂ : CounterHom b c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : TauCeti.SimplePath CounterHom a c :=
  ⟨((TauCeti.ArrowWalk.nil a).cons e₁).cons e₂, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
    simp [hab, hac, hbc]⟩

private def cp01 : TauCeti.SimplePath CounterHom 0 1 := TauCeti.SimplePath.single ce01 (by decide)
private def cp17 : TauCeti.SimplePath CounterHom 1 7 := TauCeti.SimplePath.single ce17 (by decide)
private def cp03 := spTwo ce02 ce23 (by decide) (by decide) (by decide)
private def cp37 : TauCeti.SimplePath CounterHom 3 7 := TauCeti.SimplePath.single ce37 (by decide)
private def cp04 := spTwo ce02 ce24 (by decide) (by decide) (by decide)
private def cp47 := spTwo ce45 ce57 (by decide) (by decide) (by decide)
private def cp06 : TauCeti.SimplePath CounterHom 0 6 := TauCeti.SimplePath.single ce06 (by decide)
private def cp67 := spTwo ce65 ce57 (by decide) (by decide) (by decide)

private def chargingRouteOfVal (S : Finset (Fin 8)) (k : Fin 8) (hk : k ∈ S)
    (h : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6) : Route CounterHom S 0 7 :=
  match k, hk, h with
  | ⟨1, _⟩, hk, _ => .charging ⟨1, hk⟩ cp01 cp17
  | ⟨3, _⟩, hk, _ => .charging ⟨3, hk⟩ cp03 cp37
  | ⟨4, _⟩, hk, _ => .charging ⟨4, hk⟩ cp04 cp47
  | ⟨6, _⟩, hk, _ => .charging ⟨6, hk⟩ cp06 cp67
  | ⟨0, _⟩, _, h | ⟨2, _⟩, _, h | ⟨5, _⟩, _, h | ⟨7, _⟩, _, h =>
      False.elim (by rcases h with h | h | h | h <;> cases h)

private lemma linkId_counter_eq_iff {u v u' v' : Fin 8} (e : CounterHom u v)
    (e' : CounterHom u' v') :
    (⟨u, v, e⟩ : LinkId CounterHom) = ⟨u', v', e'⟩ ↔ u = u' ∧ v = v' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rw [counterHom_eq e e']

private def mkHom {u v : Fin 8} (hp : CounterPred u v) : CounterHom u v := ⟨hp⟩

private lemma sum_hom_eq_ite {u v : Fin 8} (g : CounterHom u v → ℝ) :
    (∑ e : CounterHom u v, g e) = if hp : CounterPred u v then g (mkHom hp) else 0 := by
  split_ifs with hp
  · exact Finset.sum_eq_single (mkHom hp) (fun e _ he ↦ False.elim (he (counterHom_eq e _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  · exact Finset.sum_eq_zero fun e _ ↦ False.elim (hp e.down)

private lemma sum_counter_links (g : ∀ u v : Fin 8, CounterHom u v → ℝ) :
    (∑ u : Fin 8, ∑ v : Fin 8, ∑ e : CounterHom u v, g u v e) =
      g 0 1 ce01 + g 1 7 ce17 + g 0 2 ce02 + g 2 3 ce23 + g 3 7 ce37 +
      g 2 4 ce24 + g 4 5 ce45 + g 5 7 ce57 + g 0 6 ce06 + g 6 5 ce65 := by
  simp [Fin.sum_univ_eight, sum_hom_eq_ite, CounterPred]
  simp only [counterHom_eq _ ce01, counterHom_eq _ ce17, counterHom_eq _ ce02,
    counterHom_eq _ ce23, counterHom_eq _ ce37, counterHom_eq _ ce24, counterHom_eq _ ce45,
    counterHom_eq _ ce57, counterHom_eq _ ce06, counterHom_eq _ ce65]
  ring

private def routeValAt (S : Finset (Fin 8)) (hS : S ⊆ {1, 3, 4, 6})
    (g : Route CounterHom S 0 7 → ℝ) (k : Fin 8) : ℝ :=
  if hk : k ∈ S then
    g (chargingRouteOfVal S k hk (by
      have h := hS hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact h))
  else 0

private lemma sum_unique_fintype {α : Type*} [Fintype α] (a₀ : α) (ha : ∀ a : α, a = a₀)
    (g : α → ℝ) : (∑ a : α, g a) = g a₀ :=
  Finset.sum_eq_single a₀ (fun a _ h ↦ False.elim (h (ha a)))
    (fun h ↦ False.elim (h (Finset.mem_univ a₀)))

private lemma sum_simplePath_unique {a b : Fin 8} (p₀ : TauCeti.SimplePath CounterHom a b)
    (hp : ∀ p : TauCeti.SimplePath CounterHom a b, p = p₀)
    (g : TauCeti.SimplePath CounterHom a b → ℝ) :
    (∑ p ∈ TauCeti.simplePathFinset CounterHom a b, g p) = g p₀ := by
  let _ : Fintype (TauCeti.SimplePath CounterHom a b) := Fintype.ofFinite _
  have hsp : TauCeti.simplePathFinset CounterHom a b = Finset.univ := rfl
  rw [hsp]
  exact sum_unique_fintype p₀ hp g

private lemma sum_simplePath_charging {S : Finset (Fin 8)} (w : ↥S)
    (hw : w.1 = 1 ∨ w.1 = 3 ∨ w.1 = 4 ∨ w.1 = 6)
    (g : Route CounterHom S 0 7 → ℝ) :
    (∑ p₁ ∈ TauCeti.simplePathFinset CounterHom 0 w.1,
      ∑ p₂ ∈ TauCeti.simplePathFinset CounterHom w.1 7, g (.charging w p₁ p₂)) =
      g (chargingRouteOfVal S w.1 w.2 hw) := by
  rcases w with ⟨val, hmem⟩
  dsimp only at hw ⊢
  rcases hw with rfl | rfl | rfl | rfl
  · rw [sum_simplePath_unique cp01 (fun p ↦ Subtype.ext (walk_0_1_eq p.1)),
      sum_simplePath_unique cp17 (fun p ↦ Subtype.ext (walk_1_7_eq p.1))]; rfl
  · rw [sum_simplePath_unique cp03 (fun p ↦ Subtype.ext (walk_0_3_eq p.1)),
      sum_simplePath_unique cp37 (fun p ↦ Subtype.ext (walk_3_7_eq p.1))]; rfl
  · rw [sum_simplePath_unique cp04 (fun p ↦ Subtype.ext (walk_0_4_eq p.1)),
      sum_simplePath_unique cp47 (fun p ↦ Subtype.ext (walk_4_7_eq p.1))]; rfl
  · rw [sum_simplePath_unique cp06 (fun p ↦ Subtype.ext (walk_0_6_eq p.1)),
      sum_simplePath_unique cp67 (fun p ↦ Subtype.ext (walk_6_7_eq p.1))]; rfl

private lemma sum_feasibleRoutes_F2_eq {S : Finset (Fin 8)} (hS : S ⊆ {1, 3, 4, 6})
    (g : Route CounterHom S 0 7 → ℝ) (hg : ∀ p, g (.nonCharging p) = 0) :
    (∑ r ∈ feasibleRoutes CounterHom S 0 7 .F2, g r) =
      routeValAt S hS g 1 + routeValAt S hS g 3 +
        routeValAt S hS g 4 + routeValAt S hS g 6 := by
  have huniv :
      (∑ r ∈ feasibleRoutes CounterHom S 0 7 .F2, g r) =
      ∑ r : Route CounterHom S 0 7, g r := by
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    cases r with
    | nonCharging p => exact hg p
    | charging w p₁ p₂ => exact False.elim (hr (by simp))
  let _ : ∀ a b : Fin 8, Fintype (TauCeti.SimplePath CounterHom a b) :=
    fun a b ↦ Fintype.ofFinite _
  have hw : ∀ w : ↥S, w.1 = 1 ∨ w.1 = 3 ∨ w.1 = 4 ∨ w.1 = 6 := by
    intro w; have h := hS w.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h; exact h
  rw [huniv, ← Equiv.sum_comp (routeEquivSum CounterHom S 0 7).symm, Fintype.sum_sum_type]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  have hnc : (∑ p : TauCeti.SimplePath CounterHom 0 7,
      g ((routeEquivSum CounterHom S 0 7).symm (Sum.inl p))) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ hg p
  rw [hnc, zero_add]
  have hchg : (∑ w : ↥S, ∑ p₁ : TauCeti.SimplePath CounterHom 0 w.1,
      ∑ p₂ : TauCeti.SimplePath CounterHom w.1 7,
        g ((routeEquivSum CounterHom S 0 7).symm (Sum.inr ⟨w, p₁, p₂⟩))) =
      ∑ k ∈ S, routeValAt S hS g k := by
    rw [← Finset.sum_coe_sort S (routeValAt S hS g)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change (∑ p₁ ∈ TauCeti.simplePathFinset CounterHom 0 w.1,
      ∑ p₂ ∈ TauCeti.simplePathFinset CounterHom w.1 7, g (.charging w p₁ p₂)) = _
    rw [sum_simplePath_charging w (hw w)]
    simp [routeValAt, w.2]
  rw [hchg]
  have hsub : (∑ k ∈ S, routeValAt S hS g k) =
      ∑ k ∈ ({1, 3, 4, 6} : Finset (Fin 8)), routeValAt S hS g k :=
    Finset.sum_subset hS fun k _ hk ↦ by simp [routeValAt, hk]
  rw [hsub]
  simp only [Finset.sum_insert (by decide : (1 : Fin 8) ∉ ({3, 4, 6} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 6} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({6} : Finset (Fin 8))),
    Finset.sum_singleton]
  ring

private lemma walkAssignment_cons_one {s x y u v : Fin 8}
    (p : TauCeti.ArrowWalk CounterHom s x) (a : CounterHom x y) (e : CounterHom u v) :
    TauCeti.walkAssignment (p.cons a) (1 : ℝ) e =
      TauCeti.walkAssignment p (1 : ℝ) e + if u = x ∧ v = y then 1 else 0 := by
  classical
  simp only [TauCeti.walkAssignment_apply, TauCeti.ArrowWalk.arrows_cons, List.count_append,
    List.count_singleton, beq_iff_eq, linkId_counter_eq_iff, nsmul_eq_mul, mul_one]
  split_ifs
  · norm_num
  · exfalso; rename_i h1 h2; exact h2 ⟨h1.1.symm, h1.2.symm⟩
  · exfalso; rename_i h1 h2; exact h1 ⟨h2.1.symm, h2.2.symm⟩
  · norm_num

private def counterRouteLinkWeight (k : Fin 8) {u v : Fin 8} (_ : CounterHom u v) : ℝ :=
  if k = 1 then (if u = 0 ∧ v = 1 then 1 else 0) + (if u = 1 ∧ v = 7 then 1 else 0)
  else if k = 3 then (if u = 0 ∧ v = 2 then 1 else 0) + (if u = 2 ∧ v = 3 then 1 else 0) +
      (if u = 3 ∧ v = 7 then 1 else 0)
  else if k = 4 then (if u = 0 ∧ v = 2 then 1 else 0) + (if u = 2 ∧ v = 4 then 1 else 0) +
      (if u = 4 ∧ v = 5 then 1 else 0) + (if u = 5 ∧ v = 7 then 1 else 0)
  else if k = 6 then (if u = 0 ∧ v = 6 then 1 else 0) + (if u = 6 ∧ v = 5 then 1 else 0) +
      (if u = 5 ∧ v = 7 then 1 else 0)
  else 0

private lemma chargingRoute_linkWeight_eq (S : Finset (Fin 8)) (k : Fin 8) (hk : k ∈ S)
    (h : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6) {u v : Fin 8} (e : CounterHom u v) :
    (chargingRouteOfVal S k hk h).linkWeight e = counterRouteLinkWeight k e := by
  match k, hk, h with
  | ⟨1, _⟩, hk, _ =>
      simp [chargingRouteOfVal, cp01, cp17, counterRouteLinkWeight, walkAssignment_cons_one]
  | ⟨3, _⟩, hk, _ =>
      simp [chargingRouteOfVal, cp03, cp37, spTwo, counterRouteLinkWeight,
        walkAssignment_cons_one, add_assoc]
  | ⟨4, _⟩, hk, _ =>
      simp [chargingRouteOfVal, cp04, cp47, spTwo, counterRouteLinkWeight,
        walkAssignment_cons_one, add_assoc]
  | ⟨6, _⟩, hk, _ =>
      simp [chargingRouteOfVal, cp06, cp67, spTwo, counterRouteLinkWeight,
        walkAssignment_cons_one, add_assoc]
  | ⟨0, _⟩, _, h | ⟨2, _⟩, _, h | ⟨5, _⟩, _, h | ⟨7, _⟩, _, h =>
      exact False.elim (by rcases h with h | h | h | h <;> cases h)

private lemma counter_flow_zero_of_demand_zero {S : Finset (Fin 8)} (t : AgentCategory)
    (ht : counterDemand 0 t = 0)
    {f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f) (r : Route CounterHom S 0 7) :
    f 0 t r = 0 := by
  by_cases hr : r ∈ feasibleRoutes CounterHom S 0 7 t
  · have hsum : (∑ r' ∈ feasibleRoutes CounterHom S 0 7 t, f 0 t r') = 0 :=
      (hf.sum_eq 0 t).trans ht
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hf.nonneg 0 t r').mp hsum r hr
  · exact hf.eq_zero_of_notMem 0 t hr

private lemma linkFlowOfRoute_counter_eq {S : Finset (Fin 8)}
    {f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f) {u v : Fin 8} (e : CounterHom u v) :
    linkFlowOfRoute f e =
      ∑ r ∈ feasibleRoutes CounterHom S 0 7 .F2, f 0 .F2 r * r.linkWeight e := by
  rw [linkFlowOfRoute_apply, Fin.sum_univ_one, sum_agentCategory]
  have h1 : (∑ r ∈ feasibleRoutes CounterHom S 0 7 .F1, f 0 .F1 r * r.linkWeight e) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [counter_flow_zero_of_demand_zero .F1 rfl hf r, zero_mul]
  have h3 : (∑ r ∈ feasibleRoutes CounterHom S 0 7 .F3, f 0 .F3 r * r.linkWeight e) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [counter_flow_zero_of_demand_zero .F3 rfl hf r, zero_mul]
  rw [h1, zero_add, h3, add_zero]

private lemma routeValAt_mul_linkWeight {S : Finset (Fin 8)} (hS : S ⊆ {1, 3, 4, 6})
    (f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7))
    {u v : Fin 8} (e : CounterHom u v) (k : Fin 8) :
    routeValAt S hS (fun r ↦ f 0 .F2 r * r.linkWeight e) k =
      routeValAt S hS (f 0 .F2) k * counterRouteLinkWeight k e := by
  dsimp only [routeValAt]
  split_ifs with hk
  · rw [chargingRoute_linkWeight_eq S k hk _ e]
  · rw [zero_mul]

private lemma linkFlowOfRoute_counter_formula {S : Finset (Fin 8)} (hS : S ⊆ {1, 3, 4, 6})
    {f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f) {u v : Fin 8} (e : CounterHom u v) :
    linkFlowOfRoute f e =
      routeValAt S hS (f 0 .F2) 1 * counterRouteLinkWeight 1 e +
      routeValAt S hS (f 0 .F2) 3 * counterRouteLinkWeight 3 e +
      routeValAt S hS (f 0 .F2) 4 * counterRouteLinkWeight 4 e +
      routeValAt S hS (f 0 .F2) 6 * counterRouteLinkWeight 6 e := by
  rw [linkFlowOfRoute_counter_eq hf e, sum_feasibleRoutes_F2_eq hS _ (fun p ↦ by
    rw [hf.eq_zero_of_notMem 0 .F2 (by simp), zero_mul])]
  simp only [routeValAt_mul_linkWeight hS f e]

private lemma counter_routeCost_eq {S : Finset (Fin 8)} (hS : S ⊆ {1, 3, 4, 6})
    {f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f) (k : Fin 8) (hk : k ∈ S)
    (h : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6) :
    routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal S k hk h) =
      counterRouteLinkWeight k ce01 * 10 + counterRouteLinkWeight k ce17 * 10 +
      counterRouteLinkWeight k ce02 *
        (routeValAt S hS (f 0 .F2) 3 + routeValAt S hS (f 0 .F2) 4) +
      counterRouteLinkWeight k ce37 * (11 / 10) +
      counterRouteLinkWeight k ce57 *
        (routeValAt S hS (f 0 .F2) 4 + routeValAt S hS (f 0 .F2) 6) +
      counterRouteLinkWeight k ce65 * (11 / 10) := by
  rw [routeCost_F2]
  have hchg : (∑ c : ↥S, (chargingRouteOfVal S k hk h).chargerWeight c *
      counterChargerDelay c.1 (chargerFlowOfRoute f c)) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by simp [counterChargerDelay]
  rw [hchg, add_zero, sum_counter_links]
  simp only [chargingRoute_linkWeight_eq S k hk h, counterLinkDelay_apply,
    linkFlowOfRoute_counter_formula hS hf, counterRouteLinkWeight]
  norm_num

private lemma counter_totalDelay_eq {S : Finset (Fin 8)} (hS : S ⊆ {1, 3, 4, 6})
    {f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f) :
    totalDelay counterLinkDelay counterChargerDelay f =
      20 * routeValAt S hS (f 0 .F2) 1 +
      (routeValAt S hS (f 0 .F2) 3 + routeValAt S hS (f 0 .F2) 4) *
        (routeValAt S hS (f 0 .F2) 3 + routeValAt S hS (f 0 .F2) 4) +
      (11 / 10) * routeValAt S hS (f 0 .F2) 3 +
      (routeValAt S hS (f 0 .F2) 4 + routeValAt S hS (f 0 .F2) 6) *
        (routeValAt S hS (f 0 .F2) 4 + routeValAt S hS (f 0 .F2) 6) +
      (11 / 10) * routeValAt S hS (f 0 .F2) 6 := by
  rw [totalDelay_def]
  have hchg : (∑ c : ↥S, chargerFlowOfRoute f c *
      counterChargerDelay c.1 (chargerFlowOfRoute f c)) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by simp [counterChargerDelay]
  rw [hchg, add_zero, sum_counter_links]
  simp only [counterLinkDelay_apply, linkFlowOfRoute_counter_formula hS hf,
    counterRouteLinkWeight]
  norm_num; ring

private lemma counter_wardrop_le {S : Finset (Fin 8)} (hS : S ⊆ {1, 3, 4, 6})
    {f : RouteFlow CounterHom S (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (heq : IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit f)
    {k m : Fin 8} (hk : k ∈ S) (hm : m ∈ S)
    (hpk : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6) (hpm : m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 6)
    (hpos : 0 < routeValAt S hS (f 0 .F2) k) :
    routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal S k hk hpk) ≤
    routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal S m hm hpm) := by
  have hpos' : 0 < f 0 .F2 (chargingRouteOfVal S k hk hpk) := by
    simpa [routeValAt, hk] using hpos
  have hmem : ∀ (j : Fin 8) (hj : j ∈ S) (hpj : j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 6),
      chargingRouteOfVal S j hj hpj ∈ feasibleRoutes CounterHom S 0 7 .F2 := by
    intro j hj hpj
    match j, hj, hpj with
    | ⟨1, _⟩, _, _ | ⟨3, _⟩, _, _ | ⟨4, _⟩, _, _ | ⟨6, _⟩, _, _ => simp [chargingRouteOfVal]
    | ⟨0, _⟩, _, h | ⟨2, _⟩, _, h | ⟨5, _⟩, _, h | ⟨7, _⟩, _, h =>
        exact False.elim (by rcases h with h | h | h | h <;> cases h)
  exact heq 0 .F2 _ (hmem k hk hpk) _ (hmem m hm hpm) hpos'

private lemma counter_wardrop_params {S : Finset (Fin 8)} (hS : S ⊆ counterCandidateSet)
    {f : RouteFlow CounterHom (insert 1 S) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f)
    (heq : IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit f) :
    ∃ f1 f3 f4 f6 : ℝ,
      0 ≤ f1 ∧ 0 ≤ f3 ∧ 0 ≤ f4 ∧ 0 ≤ f6 ∧
      f1 + f3 + f4 + f6 = 1 ∧
      (3 ∉ S → f3 = 0) ∧ (4 ∉ S → f4 = 0) ∧ (6 ∉ S → f6 = 0) ∧
      (3 ∈ S → 0 < f1 → 20 ≤ f3 + f4 + 11 / 10) ∧
      (4 ∈ S → 0 < f1 → 20 ≤ f3 + 2 * f4 + f6) ∧
      (6 ∈ S → 0 < f1 → 20 ≤ f4 + f6 + 11 / 10) ∧
      (3 ∈ S → 4 ∈ S → 0 < f3 → f3 + f4 + 11 / 10 ≤ f3 + 2 * f4 + f6) ∧
      (6 ∈ S → 4 ∈ S → 0 < f6 → f4 + f6 + 11 / 10 ≤ f3 + 2 * f4 + f6) ∧
      (3 ∈ S → 6 ∈ S → 0 < f3 → f3 + f4 + 11 / 10 ≤ f4 + f6 + 11 / 10) ∧
      (6 ∈ S → 3 ∈ S → 0 < f6 → f4 + f6 + 11 / 10 ≤ f3 + f4 + 11 / 10) ∧
      totalDelay counterLinkDelay counterChargerDelay f =
        20 * f1 + (f3 + f4) * (f3 + f4) + (11 / 10) * f3 +
          (f4 + f6) * (f4 + f6) + (11 / 10) * f6 := by
  have hA : insert 1 S ⊆ {1, 3, 4, 6} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp
    · have h := hS hxS
      simp only [counterCandidateSet_def, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      tauto
  let f1 := routeValAt (insert 1 S) hA (f 0 .F2) 1
  let f3 := routeValAt (insert 1 S) hA (f 0 .F2) 3
  let f4 := routeValAt (insert 1 S) hA (f 0 .F2) 4
  let f6 := routeValAt (insert 1 S) hA (f 0 .F2) 6
  have hnn : ∀ k, 0 ≤ routeValAt (insert 1 S) hA (f 0 .F2) k := fun k ↦ by
    dsimp only [routeValAt]; split_ifs
    · exact hf.nonneg 0 .F2 _
    · exact le_rfl
  have hsum : f1 + f3 + f4 + f6 = 1 := by
    have h1 := sum_feasibleRoutes_F2_eq hA (f 0 .F2)
      (fun p ↦ hf.eq_zero_of_notMem 0 .F2 (by simp))
    have h2 : (∑ r ∈ feasibleRoutes CounterHom (insert 1 S) 0 7 .F2, f 0 .F2 r) = 1 :=
      (hf.sum_eq 0 .F2).trans rfl
    linarith
  have hrc1 : ∀ hk h, routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal (insert 1 S) 1 hk h) = 20 := fun hk h ↦ by
    rw [counter_routeCost_eq hA hf 1 hk h]; simp [counterRouteLinkWeight]; norm_num
  have hrc3 : ∀ hk h, routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal (insert 1 S) 3 hk h) = f3 + f4 + 11 / 10 := fun hk h ↦ by
    rw [counter_routeCost_eq hA hf 3 hk h]; simp [counterRouteLinkWeight, f3, f4]
  have hrc4 : ∀ hk h, routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal (insert 1 S) 4 hk h) = f3 + 2 * f4 + f6 := fun hk h ↦ by
    rw [counter_routeCost_eq hA hf 4 hk h]; simp [counterRouteLinkWeight, f3, f4, f6]; ring
  have hrc6 : ∀ hk h, routeCost counterLinkDelay counterChargerDelay counterBenefit f 0 .F2
      (chargingRouteOfVal (insert 1 S) 6 hk h) = f4 + f6 + 11 / 10 := fun hk h ↦ by
    rw [counter_routeCost_eq hA hf 6 hk h]; simp [counterRouteLinkWeight, f4, f6]
  have h1A : (1 : Fin 8) ∈ insert 1 S := Finset.mem_insert_self 1 S
  have hmemS : ∀ {k : Fin 8}, k ∈ S → k ∈ insert 1 S := fun hk ↦ Finset.mem_insert_of_mem hk
  let cw := @counter_wardrop_le (insert 1 S) hA f heq
  refine ⟨f1, f3, f4, f6, hnn 1, hnn 3, hnn 4, hnn 6, hsum,
    fun h ↦ by simp [f3, routeValAt, h], fun h ↦ by simp [f4, routeValAt, h],
    fun h ↦ by simp [f6, routeValAt, h],
    fun h3 hp ↦ by simpa [hrc1, hrc3] using cw h1A (hmemS h3) (by decide) (by decide) hp,
    fun h4 hp ↦ by simpa [hrc1, hrc4] using cw h1A (hmemS h4) (by decide) (by decide) hp,
    fun h6 hp ↦ by simpa [hrc1, hrc6] using cw h1A (hmemS h6) (by decide) (by decide) hp,
    fun h3 h4 hp ↦ by simpa [hrc3, hrc4] using cw (hmemS h3) (hmemS h4) (by decide) (by decide) hp,
    fun h6 h4 hp ↦ by simpa [hrc6, hrc4] using cw (hmemS h6) (hmemS h4) (by decide) (by decide) hp,
    fun h3 h6 hp ↦ by simpa [hrc3, hrc6] using cw (hmemS h3) (hmemS h6) (by decide) (by decide) hp,
    fun h6 h3 hp ↦ by simpa [hrc6, hrc3] using cw (hmemS h6) (hmemS h3) (by decide) (by decide) hp,
    counter_totalDelay_eq hA hf⟩

private lemma eq_zero_of_not_pos {x : ℝ} (hx : 0 ≤ x) (h : 0 < x → False) : x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rfl
  · exact False.elim (h hpos)

private lemma counter_delay_of_params {S : Finset (Fin 8)} {f1 f3 f4 f6 td : ℝ}
    (hf1 : 0 ≤ f1) (hf3 : 0 ≤ f3) (hf4 : 0 ≤ f4) (hf6 : 0 ≤ f6)
    (hsum : f1 + f3 + f4 + f6 = 1)
    (hz3 : 3 ∉ S → f3 = 0) (hz4 : 4 ∉ S → f4 = 0) (hz6 : 6 ∉ S → f6 = 0)
    (h13 : 3 ∈ S → 0 < f1 → 20 ≤ f3 + f4 + 11 / 10)
    (h14 : 4 ∈ S → 0 < f1 → 20 ≤ f3 + 2 * f4 + f6)
    (h16 : 6 ∈ S → 0 < f1 → 20 ≤ f4 + f6 + 11 / 10)
    (h34 : 3 ∈ S → 4 ∈ S → 0 < f3 → f3 + f4 + 11 / 10 ≤ f3 + 2 * f4 + f6)
    (h64 : 6 ∈ S → 4 ∈ S → 0 < f6 → f4 + f6 + 11 / 10 ≤ f3 + 2 * f4 + f6)
    (h36 : 3 ∈ S → 6 ∈ S → 0 < f3 → f3 + f4 + 11 / 10 ≤ f4 + f6 + 11 / 10)
    (h63 : 6 ∈ S → 3 ∈ S → 0 < f6 → f4 + f6 + 11 / 10 ≤ f3 + f4 + 11 / 10)
    (htd : td = 20 * f1 + (f3 + f4) * (f3 + f4) + (11 / 10) * f3 +
      (f4 + f6) * (f4 + f6) + (11 / 10) * f6) :
    (S = ∅ → td = 20) ∧ (S = {3} → td = 21 / 10) ∧ (S = {4} → td = 2) ∧
    (S = {6} → td = 21 / 10) ∧ (S = {3, 4} → td = 2) ∧ (S = {4, 6} → td = 2) ∧
    (S = {3, 6} → td = 8 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have e3 := hz3 (by decide); have e4 := hz4 (by decide); have e6 := hz6 (by decide)
    rw [htd, show f1 = 1 by linarith, e3, e4, e6]; norm_num
  · rintro rfl
    have e4 := hz4 (by decide); have e6 := hz6 (by decide)
    have e1 := eq_zero_of_not_pos hf1 fun h ↦ by linarith [h13 (by decide) h]
    rw [htd, e1, show f3 = 1 by linarith, e4, e6]; norm_num
  · rintro rfl
    have e3 := hz3 (by decide); have e6 := hz6 (by decide)
    have e1 := eq_zero_of_not_pos hf1 fun h ↦ by linarith [h14 (by decide) h]
    rw [htd, e1, e3, show f4 = 1 by linarith, e6]; norm_num
  · rintro rfl
    have e3 := hz3 (by decide); have e4 := hz4 (by decide)
    have e1 := eq_zero_of_not_pos hf1 fun h ↦ by linarith [h16 (by decide) h]
    rw [htd, e1, e3, e4, show f6 = 1 by linarith]; norm_num
  · rintro rfl
    have e6 := hz6 (by decide)
    have e1 := eq_zero_of_not_pos hf1 fun h ↦ by linarith [h14 (by decide) h]
    have e3 := eq_zero_of_not_pos hf3 fun h ↦ by linarith [h34 (by decide) (by decide) h]
    rw [htd, e1, e3, show f4 = 1 by linarith, e6]; norm_num
  · rintro rfl
    have e3 := hz3 (by decide)
    have e1 := eq_zero_of_not_pos hf1 fun h ↦ by linarith [h14 (by decide) h]
    have e6 := eq_zero_of_not_pos hf6 fun h ↦ by linarith [h64 (by decide) (by decide) h]
    rw [htd, e1, e3, show f4 = 1 by linarith, e6]; norm_num
  · rintro rfl
    have e4 := hz4 (by decide)
    have e1 := eq_zero_of_not_pos hf1 fun h ↦ by linarith [h13 (by decide) h]
    have h3_le : f3 ≤ f6 := by
      rcases eq_or_lt_of_le hf3 with rfl | hpos
      · exact hf6
      · linarith [h36 (by decide) (by decide) hpos]
    have h6_le : f6 ≤ f3 := by
      rcases eq_or_lt_of_le hf6 with rfl | hpos
      · exact hf3
      · linarith [h63 (by decide) (by decide) hpos]
    rw [htd, e1, show f3 = 1 / 2 by linarith, e4, show f6 = 1 / 2 by linarith]; norm_num

/-- **Exact equilibrium total delay on the eight-node network**: for any subset `S ⊆ {3, 4, 6}`
and any feasible Wardrop equilibrium `f` with active chargers `insert 1 S`, the total user delay
takes the exact values `20` (`S = ∅`), `21/10` (`S = {3}` or `{6}`), `2` (`S = {4}`, `{3, 4}`, or
`{4, 6}`), and `8/5` (`S = {3, 6}`). -/
theorem totalDelay_counter_of_isWardropEquilibrium {S : Finset (Fin 8)}
    (hS : S ⊆ counterCandidateSet)
    {f : RouteFlow CounterHom (insert 1 S) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7)}
    (hf : IsFeasibleRouteFlow counterDemand f)
    (heq : IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit f) :
    (S = ∅ → totalDelay counterLinkDelay counterChargerDelay f = 20) ∧
    (S = {3} → totalDelay counterLinkDelay counterChargerDelay f = 21 / 10) ∧
    (S = {4} → totalDelay counterLinkDelay counterChargerDelay f = 2) ∧
    (S = {6} → totalDelay counterLinkDelay counterChargerDelay f = 21 / 10) ∧
    (S = {3, 4} → totalDelay counterLinkDelay counterChargerDelay f = 2) ∧
    (S = {4, 6} → totalDelay counterLinkDelay counterChargerDelay f = 2) ∧
    (S = {3, 6} → totalDelay counterLinkDelay counterChargerDelay f = 8 / 5) := by
  obtain ⟨f1, f3, f4, f6, hf1, hf3, hf4, hf6, hsum, hz3, hz4, hz6,
    h13, h14, h16, h34, h64, h36, h63, htd⟩ := counter_wardrop_params hS hf heq
  exact counter_delay_of_params hf1 hf3 hf4 hf6 hsum hz3 hz4 hz6
    h13 h14 h16 h34 h64 h36 h63 htd

private lemma counterLinkDelay_monoOn :
    ∀ ⦃u v : Fin 8⦄ (e : CounterHom u v), MonotoneOn (counterLinkDelay e) (Set.Ici 0) := by
  intro u v _ x _ y _ hxy
  dsimp only [counterLinkDelay]
  split_ifs <;> linarith

private lemma counterLinkDelay_continuousOn :
    ∀ ⦃u v : Fin 8⦄ (e : CounterHom u v), ContinuousOn (counterLinkDelay e) (Set.Ici 0) := by
  intro u v _
  change ContinuousOn (fun x : ℝ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) then 10
    else if (u = 0 ∧ v = 2) ∨ (u = 5 ∧ v = 7) then x
    else if (u = 3 ∧ v = 7) ∨ (u = 6 ∧ v = 5) then 11 / 10
    else 0) (Set.Ici 0)
  split_ifs <;> fun_prop

/-- Existence of a feasible Wardrop equilibrium route flow on the eight-node network when
candidate stations `S` are added to the default charger `c0 = 1`. -/
theorem exists_counter_wardropEquilibrium (S : Finset (Fin 8)) :
    ∃ f : RouteFlow CounterHom (insert 1 S) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7),
      IsFeasibleRouteFlow counterDemand f ∧
      IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit f :=
  exists_wardropEquilibrium counterBenefit
    counterLinkDelay_monoOn counterLinkDelay_continuousOn
    (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ ↦ continuousOn_const)
    (fun _ t ↦ by cases t <;> simp [counterDemand])
    (fun i t ht ↦ by
      fin_cases i; cases t
      · simp [counterDemand] at ht
      · exact ⟨.charging ⟨1, Finset.mem_insert_self 1 S⟩ cp01 cp17, by simp⟩
      · simp [counterDemand] at ht)

/-- Chosen Wardrop equilibrium route flow for the eight-node network when candidate stations `S`
are added to the default charger `c0 = 1`. -/
noncomputable def counterEquilibriumFlow (S : Finset (Fin 8)) :
    RouteFlow CounterHom (insert 1 S) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7) :=
  Classical.choose (exists_counter_wardropEquilibrium S)

/-- `counterEquilibriumFlow S` is a feasible route flow for `counterDemand`. -/
theorem counterEquilibriumFlow_isFeasible (S : Finset (Fin 8)) :
    IsFeasibleRouteFlow counterDemand (counterEquilibriumFlow S) :=
  (Classical.choose_spec (exists_counter_wardropEquilibrium S)).1

/-- `counterEquilibriumFlow S` is a Wardrop equilibrium for the eight-node network. -/
theorem counterEquilibriumFlow_isWardropEquilibrium (S : Finset (Fin 8)) :
    IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit
      (counterEquilibriumFlow S) :=
  (Classical.choose_spec (exists_counter_wardropEquilibrium S)).2

/-- Equilibrium total user delay `c_d(x^*(insert 1 S))` on the eight-node network when candidate
stations `S` are added to the default charger `c0 = 1`. -/
noncomputable def counterEvalDelay (S : Finset (Fin 8)) : ℝ :=
  totalDelay counterLinkDelay counterChargerDelay (counterEquilibriumFlow S)

theorem counterEvalDelay_def (S : Finset (Fin 8)) :
    counterEvalDelay S =
      totalDelay counterLinkDelay counterChargerDelay (counterEquilibriumFlow S) := rfl

/-- **Suboptimality of all greedy trajectories on the eight-node network**: for any objective
function `evalDelay : Finset (Fin 8) → ℝ` matching the total delay of some feasible Wardrop
equilibrium on `insert 1 S` for every `S ⊆ {3, 4, 6}`, `{3, 6}` (`{c3, c1}`) is globally optimal
with delay `8 / 5`, whereas every 2-step greedy outcome `S_greedy` equals `{4, 3}` or `{4, 6}`
with delay `2` and is not optimal. -/
theorem isGreedyOutcome_suboptimal_of_wardrop (evalDelay : Finset (Fin 8) → ℝ)
    (heval : ∀ S ⊆ counterCandidateSet,
      ∃ f : RouteFlow CounterHom (insert 1 S) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7),
        IsFeasibleRouteFlow counterDemand f ∧
        IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit f ∧
        evalDelay S = totalDelay counterLinkDelay counterChargerDelay f) :
    evalDelay ∅ = 20 ∧ evalDelay {3} = 21 / 10 ∧ evalDelay {4} = 2 ∧
    evalDelay {6} = 21 / 10 ∧ evalDelay {3, 4} = 2 ∧ evalDelay {4, 6} = 2 ∧
    evalDelay {3, 6} = 8 / 5 ∧
    IsOptimalPlacement evalDelay counterCandidateSet 2 {3, 6} ∧
    ∀ S_greedy, IsGreedyOutcome evalDelay counterCandidateSet 2 S_greedy →
      (S_greedy = {4, 3} ∨ S_greedy = {4, 6}) ∧
      evalDelay S_greedy = 2 ∧
      ¬ IsOptimalPlacement evalDelay counterCandidateSet 2 S_greedy := by
  have hval : ∀ S ⊆ counterCandidateSet,
      (S = ∅ → evalDelay S = 20) ∧ (S = {3} → evalDelay S = 21 / 10) ∧
      (S = {4} → evalDelay S = 2) ∧ (S = {6} → evalDelay S = 21 / 10) ∧
      (S = {3, 4} → evalDelay S = 2) ∧ (S = {4, 6} → evalDelay S = 2) ∧
      (S = {3, 6} → evalDelay S = 8 / 5) := by
    intro S hS; obtain ⟨f, hf, heq, htd⟩ := heval S hS; rw [htd]
    exact totalDelay_counter_of_isWardropEquilibrium hS hf heq
  have ⟨h0, h3, h4, h6, h34, h46, h36⟩ :
      evalDelay ∅ = 20 ∧ evalDelay {3} = 21 / 10 ∧ evalDelay {4} = 2 ∧
      evalDelay {6} = 21 / 10 ∧ evalDelay {3, 4} = 2 ∧ evalDelay {4, 6} = 2 ∧
      evalDelay {3, 6} = 8 / 5 :=
    ⟨(hval ∅ (by decide)).1 rfl, (hval {3} (by decide)).2.1 rfl,
      (hval {4} (by decide)).2.2.1 rfl, (hval {6} (by decide)).2.2.2.1 rfl,
      (hval {3, 4} (by decide)).2.2.2.2.1 rfl, (hval {4, 6} (by decide)).2.2.2.2.2.1 rfl,
      (hval {3, 6} (by decide)).2.2.2.2.2.2 rfl⟩
  have hopt36 : IsOptimalPlacement evalDelay counterCandidateSet 2 {3, 6} := by
    refine ⟨by decide, fun T hT ↦ ?_⟩
    have hpow : placementFinsets counterCandidateSet 2 = {{3, 4}, {3, 6}, {4, 6}} := by decide
    rw [hpow] at hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> linarith
  refine ⟨h0, h3, h4, h6, h34, h46, h36, hopt36, fun S_greedy hgreedy ↦ ?_⟩
  cases hgreedy with
  | step h1 hstep2 =>
      cases h1 with
      | step h0' hstep1 =>
          cases h0'
          obtain ⟨e₁, he₁, rfl, hmin₁⟩ := hstep1
          have he₁_cases : e₁ = 3 ∨ e₁ = 4 ∨ e₁ = 6 := by
            fin_cases e₁ <;> simp_all [counterCandidateSet_def]
          have he₁_eq : e₁ = 4 := by
            rcases he₁_cases with rfl | rfl | rfl
            · have hle := hmin₁ 4 (by decide)
              change evalDelay {3} ≤ evalDelay {4} at hle; linarith
            · rfl
            · have hle := hmin₁ 4 (by decide)
              change evalDelay {6} ≤ evalDelay {4} at hle; linarith
          subst he₁_eq
          obtain ⟨e₂, he₂, rfl, _⟩ := hstep2
          have he₂_cases : e₂ = 3 ∨ e₂ = 6 := by
            fin_cases e₂ <;> simp_all [counterCandidateSet_def]
          have hpair34 : insert 3 (insert 4 ∅ : Finset (Fin 8)) = {4, 3} := by decide
          have hpair46 : insert 6 (insert 4 ∅ : Finset (Fin 8)) = {4, 6} := by decide
          have h43_eq : ({4, 3} : Finset (Fin 8)) = {3, 4} := by decide
          rcases he₂_cases with rfl | rfl
          · rw [hpair34]
            refine ⟨Or.inl rfl, by rw [h43_eq, h34], fun hopt ↦ ?_⟩
            have hle := hopt.2 {3, 6} (by decide); rw [h43_eq, h34, h36] at hle; linarith
          · rw [hpair46]
            refine ⟨Or.inr rfl, h46, fun hopt ↦ ?_⟩
            have hle := hopt.2 {3, 6} (by decide); rw [h46, h36] at hle; linarith

private lemma counterEvalDelay_spec (S : Finset (Fin 8)) :
    ∃ f : RouteFlow CounterHom (insert 1 S) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 7),
      IsFeasibleRouteFlow counterDemand f ∧
      IsWardropEquilibrium counterLinkDelay counterChargerDelay counterBenefit f ∧
      counterEvalDelay S = totalDelay counterLinkDelay counterChargerDelay f :=
  ⟨counterEquilibriumFlow S, counterEquilibriumFlow_isFeasible S,
    counterEquilibriumFlow_isWardropEquilibrium S, rfl⟩

/-- Exact values of `counterEvalDelay` across all subsets of `counterCandidateSet = {3, 4, 6}`
of size at most `2`. -/
theorem counterEvalDelay_eq :
    counterEvalDelay ∅ = 20 ∧ counterEvalDelay {3} = 21 / 10 ∧ counterEvalDelay {4} = 2 ∧
    counterEvalDelay {6} = 21 / 10 ∧ counterEvalDelay {3, 4} = 2 ∧
    counterEvalDelay {4, 6} = 2 ∧ counterEvalDelay {3, 6} = 8 / 5 := by
  have h := isGreedyOutcome_suboptimal_of_wardrop counterEvalDelay fun S _ ↦ counterEvalDelay_spec S
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **Suboptimality of deterministic greedy placement on the eight-node network**:
`greedyPlacement counterEvalDelay counterCandidateSet 2` selects `{4, 3}` or `{4, 6}` with
equilibrium total delay `2`, whereas `{3, 6}` is optimal with total delay `8 / 5`. -/
theorem greedyPlacement_suboptimal_counterexample :
    (greedyPlacement counterEvalDelay counterCandidateSet 2 = {4, 3} ∨
      greedyPlacement counterEvalDelay counterCandidateSet 2 = {4, 6}) ∧
    counterEvalDelay (greedyPlacement counterEvalDelay counterCandidateSet 2) = 2 ∧
    counterEvalDelay {3, 6} = 8 / 5 ∧
    counterEvalDelay {3, 6} <
      counterEvalDelay (greedyPlacement counterEvalDelay counterCandidateSet 2) ∧
    IsOptimalPlacement counterEvalDelay counterCandidateSet 2 {3, 6} ∧
    ¬ IsOptimalPlacement counterEvalDelay counterCandidateSet 2
      (greedyPlacement counterEvalDelay counterCandidateSet 2) := by
  have hmain := isGreedyOutcome_suboptimal_of_wardrop counterEvalDelay
    fun S _ ↦ counterEvalDelay_spec S
  have hg := hmain.2.2.2.2.2.2.2.2 (greedyPlacement counterEvalDelay counterCandidateSet 2)
    (greedyPlacement_isGreedyOutcome counterEvalDelay counterCandidateSet (by decide))
  refine ⟨hg.1, hg.2.1, hmain.2.2.2.2.2.2.1, ?_, hmain.2.2.2.2.2.2.2.1, hg.2.2⟩
  linarith [hg.2.1, hmain.2.2.2.2.2.2.1]

/-- **Existential counterexample to greedy optimality in EV charger placement**: there exists a
finite road network with default chargers `S₀`, candidate charger sites `Vc`, station budget
`ns ≤ Vc.card`, monotone continuous link and charger delays on `[0, ∞)`, nonnegative OD demands,
and an equilibrium total-delay evaluation function `evalDelay` realizing a feasible Wardrop
equilibrium on `S₀ ∪ S` for every `S ⊆ Vc`, such that every greedy outcome (and in particular
`greedyPlacement evalDelay Vc ns`) fails to be globally optimal while a strictly better optimal
placement exists. -/
theorem exists_greedy_suboptimal_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (Q : V → V → Type) (_ : ∀ u v, Fintype (Q u v)) (_ : ∀ u v, DecidableEq (Q u v))
      (S₀ Vc : Finset V) (ns : ℕ) (O D : Fin 1 → V)
      (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin 1 → ℝ)
      (q : Fin 1 → AgentCategory → ℝ) (evalDelay : Finset V → ℝ),
      ns ≤ Vc.card ∧
      (∀ u v (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0)) ∧
      (∀ u v (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0)) ∧
      (∀ v x y, 0 ≤ x → x ≤ y → dCharger v x ≤ dCharger v y) ∧
      (∀ v, ContinuousOn (dCharger v) (Set.Ici 0)) ∧
      (∀ i t, 0 ≤ q i t) ∧
      (∀ S ⊆ Vc, ∃ f : RouteFlow Q (S₀ ∪ S) O D,
        IsFeasibleRouteFlow q f ∧
        IsWardropEquilibrium dLink dCharger benefit f ∧
        evalDelay S = totalDelay dLink dCharger f) ∧
      (∃ S_opt, IsOptimalPlacement evalDelay Vc ns S_opt ∧
        evalDelay S_opt < evalDelay (greedyPlacement evalDelay Vc ns)) ∧
      (∀ S_greedy, IsGreedyOutcome evalDelay Vc ns S_greedy →
        ¬ IsOptimalPlacement evalDelay Vc ns S_greedy) ∧
      ¬ IsOptimalPlacement evalDelay Vc ns (greedyPlacement evalDelay Vc ns) := by
  have hmain := isGreedyOutcome_suboptimal_of_wardrop counterEvalDelay
    fun S _ ↦ counterEvalDelay_spec S
  have hgreedy := greedyPlacement_suboptimal_counterexample
  refine ⟨Fin 8, inferInstance, inferInstance, CounterHom, instFintypeCounterHom,
    instDecidableEqCounterHom, {1}, counterCandidateSet, 2, (fun _ ↦ 0), (fun _ ↦ 7),
    counterLinkDelay, counterChargerDelay, counterBenefit, counterDemand, counterEvalDelay,
    by decide, fun _ _ e ↦ counterLinkDelay_monoOn e, fun _ _ e ↦ counterLinkDelay_continuousOn e,
    fun _ _ _ _ _ ↦ le_rfl, fun _ ↦ continuousOn_const,
    (fun _ t ↦ by cases t <;> simp [counterDemand]),
    fun S _ ↦ by rw [Finset.singleton_union]; exact counterEvalDelay_spec S,
    ⟨{3, 6}, hgreedy.2.2.2.2.1, hgreedy.2.2.2.1⟩,
    fun S_greedy hg ↦ (hmain.2.2.2.2.2.2.2.2 S_greedy hg).2.2, hgreedy.2.2.2.2.2⟩

end Counterexample

end Papers.arxiv_2512_12081
