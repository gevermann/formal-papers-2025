module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import TauCeti.ModelTheory.BackAndForth.Graph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ehrenfeucht–Fraïssé Games on Graphs, Appendices A–B, and the Zero–One Law

This module formalizes Section 1 and Appendices A and B of Ilijas Farah,
*Games in the matrix: Director's cut* (`arXiv:2511.07456v1`).

## Main declarations

- `Papers.arxiv_2511_07456.DuplicatorWins`, `Papers.arxiv_2511_07456.GraphChallengerStrategy`,
  `Papers.arxiv_2511_07456.ChallengerWins`: finite-round Ehrenfeucht–Fraïssé games on graphs,
  determinacy and exclusion (`duplicatorWins_or_challengerWins`,
  `not_duplicatorWins_and_challengerWins`), preservation under `SimpleGraph.Iso`
  (`duplicatorWins_of_iso`), and isomorphism extraction on `n`-vertex graphs.
- `Papers.arxiv_2511_07456.NonRepeatGraphStrategy`,
  `Papers.arxiv_2511_07456.nonempty_nonRepeatGraphStrategy_iff_duplicatorWins`: the literal
  non-repetition variant of the graph game and its exact equivalence with `DuplicatorWins` when at
  least one graph has cardinality at least `n`.
- `Papers.arxiv_2511_07456.duplicatorWins_iff_boundedRankEquiv`,
  `Papers.arxiv_2511_07456.duplicatorWins_iff_forall_sentence`,
  `Papers.arxiv_2511_07456.challengerWins_of_sentence_disagree`: Ehrenfeucht–Fraïssé equivalence
  for `FirstOrder.Language.graph` at quantifier rank at most `n`.
- `Papers.arxiv_2511_07456.phi1`, `Papers.arxiv_2511_07456.phi2`,
  `Papers.arxiv_2511_07456.k33`, `Papers.arxiv_2511_07456.cycleGraph6_models_phi2`,
  `Papers.arxiv_2511_07456.k33_not_models_phi2`,
  `Papers.arxiv_2511_07456.challengerWins_cycleGraph6_k33_three`: sentences separating $C_6$
  from $K_{3,3}$ and Challenger's 3-inning winning strategy (Appendix A).
- `Papers.arxiv_2511_07456.mobiusLadder8`,
  `Papers.arxiv_2511_07456.duplicatorWins_mobiusLadder8_gp52_three`,
  `Papers.arxiv_2511_07456.challengerWins_mobiusLadder8_gp52_four`: exact 4-inning threshold
  separating the 8-vertex Möbius ladder $M_8$ from the Petersen graph $GP(5, 2)$ (Appendix B).
- `Papers.arxiv_2511_07456.HasExtensionProperty`,
  `Papers.arxiv_2511_07456.duplicatorWins_of_hasExtensionProperty`,
  `Papers.arxiv_2511_07456.tendsto_erdosRenyiMeasure_hasExtensionProperty`,
  `Papers.arxiv_2511_07456.zero_one_law_sentence`,
  `Papers.arxiv_2511_07456.tendsto_erdosRenyiMeasure_prod_duplicatorWins`,
  `Papers.arxiv_2511_07456.exists_bound_duplicatorWins_of_eventually_hasExtensionProperty`:
  extension property in $G(m, 1/2)$, first-order zero–one law, and asymptotic EF equivalence of
  sufficiently large random graphs.

## Source correspondence

- Source: `games-in-the-matrix.tex` (`arXiv:2511.07456v1`),
  Section 1 (`\section{Games}`), Appendix A, and Appendix B.
-/

public section

namespace Papers.arxiv_2511_07456

open FirstOrder FirstOrder.Language SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped FirstOrder Topology

/-! ### 1. Graph Ehrenfeucht–Fraïssé Games and Non-Repetition Equivalence -/

section GraphEFGame

universe u v

/-- Duplicator has a winning `n`-round strategy in the Ehrenfeucht–Fraïssé graph game
`Γ(G₁, G₂, n)`. -/
@[expose] def DuplicatorWins {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (n : ℕ) : Prop :=
  Nonempty (@TauCeti.EFStrategy Language.graph _ V₁ V₂ G₁.structure G₂.structure n 0 ![] ![])

/-- Definitional unfolding of `DuplicatorWins`. -/
theorem duplicatorWins_def {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (n : ℕ) :
    DuplicatorWins G₁ G₂ n =
      Nonempty (@TauCeti.EFStrategy Language.graph _ V₁ V₂ G₁.structure G₂.structure n 0
        ![] ![]) := rfl

/-- An explicit inductive winning strategy for Challenger in the graph Ehrenfeucht–Fraïssé game
from paired vertex tuples `a` and `b` with `k` rounds remaining. -/
inductive GraphChallengerStrategy {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ℕ → {m : ℕ} → (Fin m → V₁) → (Fin m → V₂) → Type (max u v) where
  /-- With no moves remaining, Challenger wins iff the tuples have different atomic types. -/
  | zero {m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂}
      (not_atomic :
        ¬ @TauCeti.SameAtomicType Language.graph m V₁ V₂ G₁.structure G₂.structure _ a b) :
      GraphChallengerStrategy G₁ G₂ 0 a b
  /-- Challenger plays a vertex in `G₁` and has a continuation for every response in `G₂`. -/
  | left {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂} (x : V₁)
      (cont : ∀ y : V₂, GraphChallengerStrategy G₁ G₂ k (Fin.snoc a x) (Fin.snoc b y)) :
      GraphChallengerStrategy G₁ G₂ (k + 1) a b
  /-- Challenger plays a vertex in `G₂` and has a continuation for every response in `G₁`. -/
  | right {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂} (y : V₂)
      (cont : ∀ x : V₁, GraphChallengerStrategy G₁ G₂ k (Fin.snoc a x) (Fin.snoc b y)) :
      GraphChallengerStrategy G₁ G₂ (k + 1) a b

/-- Challenger has a winning `n`-round strategy in `Γ(G₁, G₂, n)`. -/
def ChallengerWins {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (n : ℕ) : Prop :=
  Nonempty (GraphChallengerStrategy G₁ G₂ n ![] ![])

/-- Definitional unfolding of `ChallengerWins`. -/
theorem challengerWins_def {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (n : ℕ) :
    ChallengerWins G₁ G₂ n = Nonempty (GraphChallengerStrategy G₁ G₂ n ![] ![]) := by rfl

private theorem pitStrategies {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂}
    (ds : @TauCeti.EFStrategy Language.graph _ V₁ V₂ G₁.structure G₂.structure k m a b)
    (cs : GraphChallengerStrategy G₁ G₂ k a b) : False :=
  let := G₁.structure; let := G₂.structure
  match k, m, a, b, ds, cs with
  | 0, _, _, _, .zero h, .zero hn => hn h
  | _ + 1, _, _, _, .succ _ forth _ fc _, .left x cont => pitStrategies (fc x) (cont (forth x))
  | _ + 1, _, _, _, .succ _ _ back _ bc, .right y cont => pitStrategies (bc y) (cont (back y))

/-- Duplicator and Challenger cannot both have winning strategies in `Γ(G₁, G₂, n)`. -/
theorem not_duplicatorWins_and_challengerWins {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (n : ℕ) :
    ¬ (DuplicatorWins G₁ G₂ n ∧ ChallengerWins G₁ G₂ n) := by
  rintro ⟨⟨ds⟩, ⟨cs⟩⟩; exact pitStrategies ds cs

private theorem ef_or_challenger {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∀ (k : ℕ) {m : ℕ} (a : Fin m → V₁) (b : Fin m → V₂),
      Nonempty (@TauCeti.EFStrategy Language.graph _ V₁ V₂ G₁.structure G₂.structure k m a b) ∨
        Nonempty (GraphChallengerStrategy G₁ G₂ k a b)
  | 0, m, a, b => by
    let := G₁.structure; let := G₂.structure
    by_cases h : TauCeti.SameAtomicType (L := Language.graph) a b
    · exact Or.inl ⟨.zero h⟩
    · exact Or.inr ⟨.zero h⟩
  | k + 1, m, a, b => by
    let := G₁.structure; let := G₂.structure
    by_cases hat : TauCeti.SameAtomicType (L := Language.graph) a b
    · by_cases hL : ∃ x : V₁, ∀ y : V₂,
          Nonempty (GraphChallengerStrategy G₁ G₂ k (Fin.snoc a x) (Fin.snoc b y))
      · obtain ⟨x, hx⟩ := hL; exact Or.inr ⟨.left x fun y ↦ Classical.choice (hx y)⟩
      · by_cases hR : ∃ y : V₂, ∀ x : V₁,
            Nonempty (GraphChallengerStrategy G₁ G₂ k (Fin.snoc a x) (Fin.snoc b y))
        · obtain ⟨y, hy⟩ := hR; exact Or.inr ⟨.right y fun x ↦ Classical.choice (hy x)⟩
        · push Not at hL hR
          have hf : ∀ x : V₁, ∃ y : V₂,
              Nonempty (TauCeti.EFStrategy Language.graph k (Fin.snoc a x) (Fin.snoc b y)) :=
            fun x ↦ let ⟨y, hy⟩ := hL x
            ⟨y, (ef_or_challenger G₁ G₂ k _ _).resolve_right (not_nonempty_iff.mpr hy)⟩
          have hb : ∀ y : V₂, ∃ x : V₁,
              Nonempty (TauCeti.EFStrategy Language.graph k (Fin.snoc a x) (Fin.snoc b y)) :=
            fun y ↦ let ⟨x, hx⟩ := hR y
            ⟨x, (ef_or_challenger G₁ G₂ k _ _).resolve_right (not_nonempty_iff.mpr hx)⟩
          exact Or.inl ⟨.succ hat (fun x ↦ Classical.choose (hf x))
            (fun y ↦ Classical.choose (hb y))
            (fun x ↦ Classical.choice (Classical.choose_spec (hf x)))
            (fun y ↦ Classical.choice (Classical.choose_spec (hb y)))⟩
    · cases m with
      | zero =>
        exfalso
        have : IsEmpty (Language.graph.Relations 0) := ⟨by rintro ⟨⟩⟩
        rw [Subsingleton.elim a Fin.elim0, Subsingleton.elim b Fin.elim0] at hat
        exact hat TauCeti.sameAtomicType_elim0
      | succ _ =>
        refine Or.inr ⟨.left (a 0) fun y ↦ Classical.choice
          ((ef_or_challenger G₁ G₂ k (Fin.snoc a (a 0)) (Fin.snoc b y)).resolve_left ?_)⟩
        rintro ⟨s⟩
        have hcomp :=
          (TauCeti.EFStrategy.bfEquiv.{_, _, _, _, 0} s).sameAtomicType.comp Fin.castSucc
        rw [Fin.snoc_comp_castSucc, Fin.snoc_comp_castSucc] at hcomp
        exact hat hcomp

/-- Finite determinacy of `Γ(G₁, G₂, n)`: either Duplicator or Challenger has a winning strategy. -/
theorem duplicatorWins_or_challengerWins {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (n : ℕ) :
    DuplicatorWins G₁ G₂ n ∨ ChallengerWins G₁ G₂ n :=
  ef_or_challenger G₁ G₂ n ![] ![]

/-- Challenger has a winning strategy in `Γ(G₁, G₂, n)` iff Duplicator does not. -/
@[simp] theorem challengerWins_iff_not_duplicatorWins {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (n : ℕ) :
    ChallengerWins G₁ G₂ n ↔ ¬ DuplicatorWins G₁ G₂ n :=
  ⟨fun hc hd ↦ not_duplicatorWins_and_challengerWins G₁ G₂ n ⟨hd, hc⟩,
    fun hnd ↦ (duplicatorWins_or_challengerWins G₁ G₂ n).resolve_left hnd⟩

/-- An isomorphism between two graphs yields a winning Duplicator strategy in `Γ(G₁, G₂, n)` for
every `n`. -/
theorem duplicatorWins_of_iso {V₁ : Type u} {V₂ : Type v} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (n : ℕ) : DuplicatorWins G₁ G₂ n := by
  let := G₁.structure; let := G₂.structure
  rw [duplicatorWins_def, TauCeti.EFStrategy.nonempty_iff_bfEquiv]
  have h := e.toLanguageEquiv.bfEquiv (n : Ordinal.{0}) (Fin.elim0 : Fin 0 → V₁)
  rwa [Subsingleton.elim (e.toLanguageEquiv ∘ (Fin.elim0 : Fin 0 → V₁)) Fin.elim0] at h

/-- Winning Duplicator strategy in the literal non-repetition graph game: players must select
unused vertices at every inning, and after `k` more rounds Duplicator wins iff adjacency agrees on
all played positions. -/
inductive NonRepeatGraphStrategy {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ℕ → {m : ℕ} → (Fin m → V₁) → (Fin m → V₂) → Type (max u v) where
  /-- After all rounds conclude, induced adjacency must match across all chosen vertices. -/
  | zero {m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂}
      (adj : ∀ i j : Fin m, G₁.Adj (a i) (a j) ↔ G₂.Adj (b i) (b j)) :
      NonRepeatGraphStrategy G₁ G₂ 0 a b
  /-- At each inning, Challenger picks an unused vertex in either graph and Duplicator responds
  with an unused vertex in the other graph, continuing for `k` remaining rounds. -/
  | succ {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂}
      (forth : ∀ x : V₁, x ∉ Set.range a → {y : V₂ // y ∉ Set.range b})
      (back : ∀ y : V₂, y ∉ Set.range b → {x : V₁ // x ∉ Set.range a})
      (forth_cont : ∀ x (hx : x ∉ Set.range a),
        NonRepeatGraphStrategy G₁ G₂ k (Fin.snoc a x) (Fin.snoc b (forth x hx).1))
      (back_cont : ∀ y (hy : y ∉ Set.range b),
        NonRepeatGraphStrategy G₁ G₂ k (Fin.snoc a (back y hy).1) (Fin.snoc b y)) :
      NonRepeatGraphStrategy G₁ G₂ (k + 1) a b

private lemma injective_snoc_of_notMem {α : Type*} {m : ℕ} {a : Fin m → α}
    (ha : Function.Injective a) {x : α} (hx : x ∉ Set.range a) :
    Function.Injective (Fin.snoc a x) := by
  intro i j hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rfl
  · rename_i j; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨j, hij.symm⟩ hx
  · rename_i i; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd ⟨i, hij⟩ hx
  · rename_i i j; simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (ha hij)

private lemma exists_notMem_range {α : Type*} {m : ℕ} (a : Fin m → α)
    (hm : (m : ℕ∞) < ENat.card α) : ∃ x : α, x ∉ Set.range a := by
  by_contra h; push Not at h
  have hle : ENat.card α ≤ (m : ℕ∞) := calc
    ENat.card α = (Set.univ : Set α).encard := (Set.encard_univ α).symm
    _ = (a '' Set.univ).encard := by rw [Set.image_univ, Set.eq_univ_iff_forall.mpr h]
    _ ≤ (Set.univ : Set (Fin m)).encard := Set.encard_image_le a Set.univ
    _ = (m : ℕ∞) := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact not_le_of_gt hm hle

private def ef_to_nonRepeat {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂}
    (ds : @TauCeti.EFStrategy Language.graph _ V₁ V₂ G₁.structure G₂.structure k m a b) :
    NonRepeatGraphStrategy G₁ G₂ k a b :=
  let := G₁.structure; let := G₂.structure
  match k, m, a, b, ds with
  | 0, _, a, b, .zero hat =>
    .zero ((SimpleGraph.sameAtomicType_iff G₁ G₂ a b).mp hat).2
  | k + 1, m, a, b, .succ _ forth back fc bc =>
    have hforth_notMem : ∀ x, x ∉ Set.range a → forth x ∉ Set.range b := by
      intro x hx ⟨i, hi⟩
      have heq := ((SimpleGraph.sameAtomicType_iff G₁ G₂ _ _).mp
        (TauCeti.EFStrategy.bfEquiv.{_, _, _, _, 0} (fc x)).sameAtomicType).1
          i.castSucc (Fin.last m)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
      exact hx ⟨i, heq.mpr hi⟩
    have hback_notMem : ∀ y, y ∉ Set.range b → back y ∉ Set.range a := by
      intro y hy ⟨i, hi⟩
      have heq := ((SimpleGraph.sameAtomicType_iff G₁ G₂ _ _).mp
        (TauCeti.EFStrategy.bfEquiv.{_, _, _, _, 0} (bc y)).sameAtomicType).1
          i.castSucc (Fin.last m)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
      exact hy ⟨i, heq.mp hi⟩
    .succ (fun x hx ↦ ⟨forth x, hforth_notMem x hx⟩)
      (fun y hy ↦ ⟨back y, hback_notMem y hy⟩)
      (fun x _ ↦ ef_to_nonRepeat (fc x)) (fun y _ ↦ ef_to_nonRepeat (bc y))

private theorem nonRepeat_dropLast {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂},
      (((k + 1 + m : ℕ) : ℕ∞) ≤ ENat.card V₁ ∨ ((k + 1 + m : ℕ) : ℕ∞) ≤ ENat.card V₂) →
      NonRepeatGraphStrategy G₁ G₂ (k + 1) a b → Nonempty (NonRepeatGraphStrategy G₁ G₂ k a b)
  | 0, m, a, b, hcard, .succ _ _ fc bc => by
    rcases hcard with hV₁ | hV₂
    · obtain ⟨x, hx⟩ := exists_notMem_range a (lt_of_lt_of_le (by exact_mod_cast by omega) hV₁)
      obtain ⟨hadj⟩ := fc x hx
      exact ⟨.zero fun i j ↦ by simpa [Fin.snoc_castSucc] using hadj i.castSucc j.castSucc⟩
    · obtain ⟨y, hy⟩ := exists_notMem_range b (lt_of_lt_of_le (by exact_mod_cast by omega) hV₂)
      obtain ⟨hadj⟩ := bc y hy
      exact ⟨.zero fun i j ↦ by simpa [Fin.snoc_castSucc] using hadj i.castSucc j.castSucc⟩
  | k + 1, m, a, b, hcard, .succ forth back fc bc => by
    have hcard' :
        (((k + 1 + (m + 1) : ℕ) : ℕ∞) ≤ ENat.card V₁ ∨
          ((k + 1 + (m + 1) : ℕ) : ℕ∞) ≤ ENat.card V₂) := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hcard
    exact ⟨.succ forth back (fun x hx ↦ Classical.choice (nonRepeat_dropLast hcard' (fc x hx)))
      (fun y hy ↦ Classical.choice (nonRepeat_dropLast hcard' (bc y hy)))⟩

private theorem nonRepeat_to_bfEquiv {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ {k m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂},
      Function.Injective a → Function.Injective b →
      (((k + m : ℕ) : ℕ∞) ≤ ENat.card V₁ ∨ ((k + m : ℕ) : ℕ∞) ≤ ENat.card V₂) →
      NonRepeatGraphStrategy G₁ G₂ k a b →
      @TauCeti.BFEquiv Language.graph _ V₁ V₂ G₁.structure G₂.structure (k : Ordinal.{0}) m a b
  | 0, m, a, b, ha, hb, _, .zero hadj => by
    let := G₁.structure; let := G₂.structure
    rw [Nat.cast_zero, TauCeti.BFEquiv.zero, SimpleGraph.sameAtomicType_iff]
    exact ⟨fun i j ↦ ha.eq_iff.trans hb.eq_iff.symm, hadj⟩
  | k + 1, m, a, b, ha, hb, hcard, nr@(.succ forth back fc bc) => by
    let := G₁.structure; let := G₂.structure
    have hle : ((k + m : ℕ) : ℕ∞) ≤ ((k + 1 + m : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : k + m ≤ k + 1 + m)
    have hcard_next :
        (((k + (m + 1) : ℕ) : ℕ∞) ≤ ENat.card V₁ ∨
          ((k + (m + 1) : ℕ) : ℕ∞) ≤ ENat.card V₂) := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hcard
    have hprev := nonRepeat_to_bfEquiv ha hb (hcard.imp hle.trans hle.trans)
      (Classical.choice (nonRepeat_dropLast hcard nr))
    rw [Nat.cast_succ, TauCeti.BFEquiv.add_one]
    refine ⟨hprev, fun x ↦ ?_, fun y ↦ ?_⟩
    · by_cases hx : x ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hx
        exact ⟨b i, by
          simpa only [Fin.comp_snoc, Function.comp_id] using hprev.comp (Fin.snoc id i)⟩
      · exact ⟨(forth x hx).1, nonRepeat_to_bfEquiv (injective_snoc_of_notMem ha hx)
          (injective_snoc_of_notMem hb (forth x hx).2) hcard_next (fc x hx)⟩
    · by_cases hy : y ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hy
        exact ⟨a i, by
          simpa only [Fin.comp_snoc, Function.comp_id] using hprev.comp (Fin.snoc id i)⟩
      · exact ⟨(back y hy).1, nonRepeat_to_bfEquiv (injective_snoc_of_notMem ha (back y hy).2)
          (injective_snoc_of_notMem hb hy) hcard_next (bc y hy)⟩

/-- Exact equivalence between the non-repetition graph game and `DuplicatorWins` whenever at least
one graph has at least `n` vertices (in particular whenever both have at least `n` vertices). -/
theorem nonempty_nonRepeatGraphStrategy_iff_duplicatorWins {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {n : ℕ}
    (hcard : (n : ℕ∞) ≤ ENat.card V₁ ∨ (n : ℕ∞) ≤ ENat.card V₂) :
    Nonempty (NonRepeatGraphStrategy G₁ G₂ n ![] ![]) ↔ DuplicatorWins G₁ G₂ n := by
  let := G₁.structure; let := G₂.structure
  constructor
  · rintro ⟨nr⟩
    rw [duplicatorWins_def, TauCeti.EFStrategy.nonempty_iff_bfEquiv]
    exact nonRepeat_to_bfEquiv (Function.injective_of_subsingleton ![])
      (Function.injective_of_subsingleton ![]) (by simpa only [Nat.add_zero] using hcard) nr
  · rintro ⟨ds⟩; exact ⟨ef_to_nonRepeat ds⟩

/-- Any non-repeating `n`-tuple play on `n`-vertex graphs preserving adjacency yields a graph
isomorphism. -/
theorem iso_of_injective_adj_iff {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n : ℕ}
    (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n)
    {a : Fin n → V₁} {b : Fin n → V₂} (ha : Function.Injective a) (hb : Function.Injective b)
    (hadj : ∀ i j : Fin n, G₁.Adj (a i) (a j) ↔ G₂.Adj (b i) (b j)) :
    Nonempty (G₁ ≃g G₂) := by
  let ea := Equiv.ofBijective a
    ((Fintype.bijective_iff_injective_and_card a).mpr ⟨ha, by simp [h₁]⟩)
  let eb := Equiv.ofBijective b
    ((Fintype.bijective_iff_injective_and_card b).mpr ⟨hb, by simp [h₂]⟩)
  refine ⟨⟨ea.symm.trans eb, fun {u v} ↦ ?_⟩⟩
  have hu : a (ea.symm u) = u := ea.apply_symm_apply u
  have hv : a (ea.symm v) = v := ea.apply_symm_apply v
  refine (?_ : G₁.Adj u v ↔ G₂.Adj ((ea.symm.trans eb) u) ((ea.symm.trans eb) v)).symm
  calc G₁.Adj u v ↔ G₁.Adj (a (ea.symm u)) (a (ea.symm v)) := by rw [hu, hv]
    _ ↔ G₂.Adj (b (ea.symm u)) (b (ea.symm v)) := hadj _ _
    _ ↔ G₂.Adj ((ea.symm.trans eb) u) ((ea.symm.trans eb) v) := Iff.rfl

/-- If both graphs have `n` vertices and Duplicator wins `Γ(G₁, G₂, n)`, then `G₁ ≃g G₂`. -/
theorem nonempty_iso_of_duplicatorWins {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n : ℕ}
    (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n)
    (hw : DuplicatorWins G₁ G₂ n) : Nonempty (G₁ ≃g G₂) := by
  let := G₁.structure; let := G₂.structure
  rw [duplicatorWins_def, TauCeti.EFStrategy.nonempty_iff_bfEquiv] at hw
  let a : Fin n → V₁ := (Fintype.equivFin V₁).symm ∘ Fin.cast h₁.symm
  have ha : Function.Injective a := (Fintype.equivFin V₁).symm.injective.comp (Fin.cast_injective _)
  obtain ⟨b, hb_bf⟩ := TauCeti.BFEquiv.exists_bfEquiv_append (β := (0 : Ordinal.{0})) n
    (by simpa only [zero_add] using hw) a
  have hsat : TauCeti.SameAtomicType (L := Language.graph) a b := by
    have hsat' := (TauCeti.BFEquiv.zero.mp hb_bf).comp (Fin.cast (Nat.zero_add n).symm)
    rwa [show Fin.append (![] : Fin 0 → V₁) a ∘ Fin.cast (Nat.zero_add n).symm = a from
        (funext fun _ ↦ by simp [Fin.append, Fin.addCases]),
      show Fin.append (![] : Fin 0 → V₂) b ∘ Fin.cast (Nat.zero_add n).symm = b from
        (funext fun _ ↦ by simp [Fin.append, Fin.addCases])] at hsat'
  have hiff := (SimpleGraph.sameAtomicType_iff G₁ G₂ _ _).mp hsat
  exact iso_of_injective_adj_iff h₁ h₂ ha (fun i j hij ↦ ha ((hiff.1 i j).mpr hij)) hiff.2

/-- If both graphs have `n` vertices and Duplicator has a winning `NonRepeatGraphStrategy`, then
`G₁ ≃g G₂`. -/
theorem nonempty_iso_of_nonRepeatGraphStrategy {V₁ : Type u} {V₂ : Type v} [Fintype V₁]
    [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n : ℕ}
    (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n)
    (hw : Nonempty (NonRepeatGraphStrategy G₁ G₂ n ![] ![])) : Nonempty (G₁ ≃g G₂) :=
  nonempty_iso_of_duplicatorWins h₁ h₂
    ((nonempty_nonRepeatGraphStrategy_iff_duplicatorWins G₁ G₂
      (Or.inl (by rw [ENat.card_eq_coe_fintype_card, h₁]))).mp hw)

end GraphEFGame

/-! ### 2. Ehrenfeucht–Fraïssé Equivalence at Quantifier Depth at Most `n` -/

section EFEquivalence

universe u v

/-- `DuplicatorWins G₁ G₂ n` is equivalent to `BoundedRankEquiv` at rank `n` on empty tuples. -/
theorem duplicatorWins_iff_boundedRankEquiv {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (n : ℕ) :
    DuplicatorWins G₁ G₂ n ↔
      @Language.BoundedRankEquiv Language.graph V₁ V₂ G₁.structure G₂.structure n 0
        Fin.elim0 Fin.elim0 := by
  let := G₁.structure; let := G₂.structure
  have : Finite (Σ l, Language.graph.Relations l) :=
    Finite.of_injective (fun _ : Σ l, Language.graph.Relations l ↦ ())
      (by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _; rfl)
  exact nonempty_efStrategy_iff_boundedRankEquiv (L := Language.graph)

/-- **Ehrenfeucht–Fraïssé Theorem for Graphs**: Duplicator wins `Γ(G₁, G₂, n)` iff `G₁` and `G₂`
agree on every graph sentence of quantifier rank at most `n`. -/
theorem duplicatorWins_iff_forall_sentence {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (n : ℕ) :
    DuplicatorWins G₁ G₂ n ↔
      ∀ φ : Language.graph.Sentence, φ.quantifierRank ≤ n →
        (@Sentence.Realize Language.graph V₁ G₁.structure φ ↔
          @Sentence.Realize Language.graph V₂ G₂.structure φ) := by
  let := G₁.structure; let := G₂.structure
  rw [duplicatorWins_iff_boundedRankEquiv, boundedRankEquiv_iff]
  refine forall₂_congr fun φ _ ↦ ?_
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → V₁) Empty.elim,
    Subsingleton.elim (default : Empty → V₂) Empty.elim,
    Subsingleton.elim (default : Fin 0 → V₁) Fin.elim0,
    Subsingleton.elim (default : Fin 0 → V₂) Fin.elim0]

/-- If `G₁` and `G₂` disagree on a graph sentence `φ` of quantifier rank at most `n`, then
Challenger has a winning strategy in `Γ(G₁, G₂, n)`. -/
theorem challengerWins_of_sentence_disagree {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n : ℕ} {φ : Language.graph.Sentence}
    (hφ : φ.quantifierRank ≤ n)
    (hdis : ¬ (@Sentence.Realize Language.graph V₁ G₁.structure φ ↔
      @Sentence.Realize Language.graph V₂ G₂.structure φ)) :
    ChallengerWins G₁ G₂ n := by
  rw [challengerWins_iff_not_duplicatorWins, duplicatorWins_iff_forall_sentence]
  exact fun h ↦ hdis (h φ hφ)

end EFEquivalence

/-! ### 3. Sentences `φ₁`, `φ₂` and Appendix A (`C₆` vs `K₃,₃`) -/

section SentencesAndAppendixA

/-- First-order graph sentence `φ₁`: `(∃ x) (∀ y) y ≠ x → y E x` (universal vertex). -/
def phi1 : Language.graph.Sentence :=
  ∃' ∀' (∼(&1 =' &0) ⟹ adj.boundedFormula₂ (&1) &0)

/-- First-order graph sentence `φ₂`: `(∀ x) (∀ y) x ≠ y → (∃ z) z E x ∧ ¬ (z E y)`. -/
def phi2 : Language.graph.Sentence :=
  ∀' ∀' (∼(&0 =' &1) ⟹ ∃' (adj.boundedFormula₂ (&2) &0 ⊓ ∼(adj.boundedFormula₂ (&2) &1)))

/-- `phi1` has quantifier rank `2`. -/
@[simp] theorem quantifierRank_phi1 : phi1.quantifierRank = 2 := by
  simp [phi1, Relations.boundedFormula₂]

/-- `phi2` has quantifier rank `3`. -/
@[simp] theorem quantifierRank_phi2 : phi2.quantifierRank = 3 := by
  simp [phi2, Relations.boundedFormula₂]

/-- Satisfaction characterization of `phi1` in a simple graph. -/
theorem realize_phi1_iff {V : Type*} (G : SimpleGraph V) :
    @Sentence.Realize Language.graph V G.structure phi1 ↔
      ∃ x : V, ∀ y : V, y ≠ x → G.Adj y x := by
  let := G.structure
  simp only [phi1, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, SimpleGraph.relMap_adj]
  rfl

/-- Satisfaction characterization of `phi2` in a simple graph. -/
theorem realize_phi2_iff {V : Type*} (G : SimpleGraph V) :
    @Sentence.Realize Language.graph V G.structure phi2 ↔
      ∀ x y : V, x ≠ y → ∃ z : V, G.Adj z x ∧ ¬ G.Adj z y := by
  let := G.structure
  simp only [phi2, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂,
    SimpleGraph.relMap_adj]
  rfl

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` (Appendix A). -/
def k33 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 3) (Fin 3)

/-- Adjacency in `k33`. -/
@[simp] theorem k33_adj (u v : Fin 3 ⊕ Fin 3) :
    k33.Adj u v ↔ u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft := Iff.rfl

/-- Decidable adjacency instance for `k33`. -/
scoped instance instDecidableRelK33Adj : DecidableRel k33.Adj :=
  fun u v ↦ decidable_of_iff _ (k33_adj u v).symm

/-- The 6-cycle $C_6$ satisfies `phi2`. -/
theorem cycleGraph6_models_phi2 :
    @Sentence.Realize Language.graph (Fin 6) (cycleGraph 6).structure phi2 := by
  rw [realize_phi2_iff]; decide

/-- $K_{3,3}$ does not satisfy `phi2` (e.g. `Sum.inl 0` and `Sum.inl 1` have identical
neighborhoods). -/
theorem k33_not_models_phi2 :
    ¬ @Sentence.Realize Language.graph (Fin 3 ⊕ Fin 3) k33.structure phi2 := by
  rw [realize_phi2_iff]; push Not
  refine ⟨.inl 0, .inl 1, by decide, fun z hz ↦ ?_⟩
  rcases z with z | z <;> revert z hz <;> decide

/-- Direct 3-inning winning strategy for Challenger whenever `G₁` satisfies `phi2` and `G₂` does
not. -/
theorem challengerWins_three_of_phi2_sep {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (h₁ : @Sentence.Realize Language.graph V₁ G₁.structure phi2)
    (h₂ : ¬ @Sentence.Realize Language.graph V₂ G₂.structure phi2) : ChallengerWins G₁ G₂ 3 := by
  classical
  let := G₁.structure; let := G₂.structure
  rw [realize_phi2_iff] at h₁ h₂
  push Not at h₂
  obtain ⟨a₁, a₂, ha_ne, hno⟩ := h₂
  constructor
  refine .right a₁ fun b₁ ↦ .right a₂ fun b₂ ↦ ?_
  by_cases hb_eq : b₁ = b₂
  · refine .left b₁ fun _ ↦ .zero fun hsat ↦ ha_ne ?_
    exact (((SimpleGraph.sameAtomicType_iff G₁ G₂ _ _).mp hsat).1 0 1).mp hb_eq
  · let b₃ := Classical.choose (h₁ b₁ b₂ hb_eq)
    have hb₃ := Classical.choose_spec (h₁ b₁ b₂ hb_eq)
    refine .left b₃ fun a₃ ↦ .zero fun hsat ↦ ?_
    have hadj := ((SimpleGraph.sameAtomicType_iff G₁ G₂ _ _).mp hsat).2
    exact hb₃.2 ((hadj 2 1).mpr (hno a₃ ((hadj 2 0).mp hb₃.1)))

/-- Challenger wins the 3-inning game `Γ(C_6, K_{3,3}, 3)` from Appendix A. -/
theorem challengerWins_cycleGraph6_k33_three : ChallengerWins (cycleGraph 6) k33 3 :=
  challengerWins_three_of_phi2_sep (cycleGraph 6) k33 cycleGraph6_models_phi2 k33_not_models_phi2

end SentencesAndAppendixA

private lemma sameAtomicType_snoc {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {m : ℕ} {a : Fin m → V₁} {b : Fin m → V₂}
    (hab : @TauCeti.SameAtomicType Language.graph m V₁ V₂ G₁.structure G₂.structure _ a b)
    {x : V₁} {y : V₂} (heq : ∀ i : Fin m, a i = x ↔ b i = y)
    (hadj : ∀ i : Fin m, G₁.Adj x (a i) ↔ G₂.Adj y (b i)) :
    @TauCeti.SameAtomicType Language.graph (m + 1) V₁ V₂ G₁.structure G₂.structure _
      (Fin.snoc a x) (Fin.snoc b y) := by
  let := G₁.structure; let := G₂.structure
  rw [SimpleGraph.sameAtomicType_iff] at hab ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · rename_i j
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact eq_comm.trans ((heq j).trans eq_comm)
    · rename_i i; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact heq i
    · rename_i i j; simp only [Fin.snoc_castSucc]; exact hab.1 i j
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · rename_i j; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hadj j
    · rename_i i
      simp only [Fin.snoc_castSucc, Fin.snoc_last, G₁.adj_comm (a i) x, G₂.adj_comm (b i) y]
      exact hadj i
    · rename_i i j; simp only [Fin.snoc_castSucc]; exact hab.2 i j

/-! ### 4. Appendix B: Möbius Ladder `M₈` vs Petersen Graph `GP(5, 2)` -/

section AppendixB

/-- The 8-vertex Möbius ladder graph $M_8$ on `Fin 8`, with cycle edges `i ~ i + 1` and
antipodal rungs `i ~ i + 4` (Appendix B). -/
def mobiusLadder8 : SimpleGraph (Fin 8) where
  Adj i j := j - i = 1 ∨ i - j = 1 ∨ j - i = 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `mobiusLadder8`. -/
@[simp] theorem mobiusLadder8_adj (i j : Fin 8) :
    mobiusLadder8.Adj i j ↔ j - i = 1 ∨ i - j = 1 ∨ j - i = 4 := Iff.rfl

/-- Decidable adjacency instance for `mobiusLadder8`. -/
scoped instance instDecidableRelMobiusLadder8Adj :
    DecidableRel mobiusLadder8.Adj :=
  fun i j ↦ decidable_of_iff _ (mobiusLadder8_adj i j).symm

private def mobiusShift (c : Fin 8) : mobiusLadder8 ≃g mobiusLadder8 where
  toFun := (· + c)
  invFun := (· - c)
  left_inv := (add_sub_cancel_right · c)
  right_inv := (sub_add_cancel · c)
  map_rel_iff' := by simp

private lemma mobiusLadder8_triangle_free (u v w : Fin 8) :
    mobiusLadder8.Adj u v → mobiusLadder8.Adj u w → ¬ mobiusLadder8.Adj v w := by
  let φ := mobiusShift (-u)
  have hu : φ u = 0 := add_neg_cancel u
  intro huv huw hvw
  have h0 : ∀ a b : Fin 8, mobiusLadder8.Adj 0 a → mobiusLadder8.Adj 0 b →
      ¬ mobiusLadder8.Adj a b := by decide
  exact h0 (φ v) (φ w) (hu ▸ φ.map_adj_iff.mpr huv) (hu ▸ φ.map_adj_iff.mpr huw)
    (φ.map_adj_iff.mpr hvw)

private lemma mobiusLadder8_ext_of {P : Fin 8 → Fin 8 → Fin 8 → Prop}
    (hiso : ∀ (φ : mobiusLadder8 ≃g mobiusLadder8) (u v w : Fin 8),
      P u v w ↔ P (φ u) (φ v) (φ w))
    (hbase : ∀ x : Fin 8, x ≠ 0 → ∃ z : Fin 8, P 0 x z) {u v : Fin 8} (huv : u ≠ v) :
    ∃ w : Fin 8, P u v w := by
  let φ := mobiusShift (-u)
  have hu : φ u = 0 := add_neg_cancel u
  obtain ⟨z, hz⟩ := hbase (φ v) fun h ↦ huv (φ.injective (hu.trans h.symm))
  exact ⟨φ.symm z, (hiso φ u v (φ.symm z)).mpr (by rw [hu, φ.apply_symm_apply]; exact hz)⟩

private lemma mobiusLadder8_ext_TF {u v : Fin 8} (huv : u ≠ v) :
    ∃ w : Fin 8, w ≠ v ∧ mobiusLadder8.Adj u w ∧ ¬ mobiusLadder8.Adj v w :=
  mobiusLadder8_ext_of (P := fun u v w ↦ w ≠ v ∧ mobiusLadder8.Adj u w ∧ ¬ mobiusLadder8.Adj v w)
    (fun φ _ _ _ ↦ by
      have hinj : Function.Injective φ := φ.injective
      simp only [ne_eq, hinj.eq_iff, φ.map_adj_iff]) (by decide) huv

private lemma mobiusLadder8_ext_FF {u v : Fin 8} (huv : u ≠ v) :
    ∃ w : Fin 8, w ≠ u ∧ w ≠ v ∧ ¬ mobiusLadder8.Adj u w ∧ ¬ mobiusLadder8.Adj v w :=
  mobiusLadder8_ext_of (P := fun u v w ↦
      w ≠ u ∧ w ≠ v ∧ ¬ mobiusLadder8.Adj u w ∧ ¬ mobiusLadder8.Adj v w)
    (fun φ _ _ _ ↦ by
      have hinj : Function.Injective φ := φ.injective
      simp only [ne_eq, hinj.eq_iff, φ.map_adj_iff]) (by decide) huv

private lemma mobiusLadder8_ext_TT {u v : Fin 8} (huv : u ≠ v) (hnot : ¬ mobiusLadder8.Adj u v) :
    ∃ w : Fin 8, mobiusLadder8.Adj u w ∧ mobiusLadder8.Adj v w := by
  let φ := mobiusShift (-u)
  have hu : φ u = 0 := add_neg_cancel u
  have hbase : ∀ x : Fin 8, x ≠ 0 → ¬ mobiusLadder8.Adj 0 x →
      ∃ z : Fin 8, mobiusLadder8.Adj 0 z ∧ mobiusLadder8.Adj x z := by decide
  obtain ⟨z, hz⟩ := hbase (φ v) (fun h ↦ huv (φ.injective (hu.trans h.symm)))
    (fun h ↦ hnot (by rw [← φ.map_adj_iff, hu]; exact h))
  exact ⟨φ.symm z,
    φ.map_adj_iff.mp (by rw [hu, φ.apply_symm_apply]; exact hz.1),
    φ.map_adj_iff.mp (by rw [φ.apply_symm_apply]; exact hz.2)⟩

private lemma gp52_zero_nbrs_disj {x₀ : ZMod 5 ⊕ ZMod 5} (S : List (ZMod 5 ⊕ ZMod 5))
    (hS : ∀ z, (generalizedPetersenGraph 5 2).Adj x₀ z → z ∈ S)
    (huniq : ∀ w : ZMod 5 ⊕ ZMod 5, w ≠ x₀ → ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ¬ ((generalizedPetersenGraph 5 2).Adj w a ∧ (generalizedPetersenGraph 5 2).Adj w b))
    (htri : ∀ a ∈ S, ∀ b ∈ S, ¬ (generalizedPetersenGraph 5 2).Adj a b) :
    (∀ y z₁ z₂, x₀ ≠ y → (generalizedPetersenGraph 5 2).Adj x₀ z₁ →
      (generalizedPetersenGraph 5 2).Adj y z₁ → (generalizedPetersenGraph 5 2).Adj x₀ z₂ →
      (generalizedPetersenGraph 5 2).Adj y z₂ → z₁ = z₂) ∧
    (∀ v w, (generalizedPetersenGraph 5 2).Adj x₀ v → (generalizedPetersenGraph 5 2).Adj x₀ w →
      ¬ (generalizedPetersenGraph 5 2).Adj v w) :=
  ⟨fun y z₁ z₂ hxy h1 hy1 h2 hy2 ↦ by_contra fun hne ↦
      huniq y hxy.symm z₁ (hS z₁ h1) z₂ (hS z₂ h2) hne ⟨hy1, hy2⟩,
    fun v w hv hw ↦ htri v (hS v hv) w (hS w hw)⟩

private lemma gp52_common_and_triangle (u : ZMod 5 ⊕ ZMod 5) :
    (∀ y z₁ z₂, u ≠ y → (generalizedPetersenGraph 5 2).Adj u z₁ →
      (generalizedPetersenGraph 5 2).Adj y z₁ → (generalizedPetersenGraph 5 2).Adj u z₂ →
      (generalizedPetersenGraph 5 2).Adj y z₂ → z₁ = z₂) ∧
    (∀ v w, (generalizedPetersenGraph 5 2).Adj u v → (generalizedPetersenGraph 5 2).Adj u w →
      ¬ (generalizedPetersenGraph 5 2).Adj v w) := by
  have h_step : ∀ (u₀ x₀ : ZMod 5 ⊕ ZMod 5)
      (φ : generalizedPetersenGraph 5 2 ≃g generalizedPetersenGraph 5 2),
      φ u₀ = x₀ →
      ((∀ y z₁ z₂, x₀ ≠ y → (generalizedPetersenGraph 5 2).Adj x₀ z₁ →
        (generalizedPetersenGraph 5 2).Adj y z₁ → (generalizedPetersenGraph 5 2).Adj x₀ z₂ →
        (generalizedPetersenGraph 5 2).Adj y z₂ → z₁ = z₂) ∧
      (∀ v w, (generalizedPetersenGraph 5 2).Adj x₀ v → (generalizedPetersenGraph 5 2).Adj x₀ w →
        ¬ (generalizedPetersenGraph 5 2).Adj v w)) →
      ((∀ y z₁ z₂, u₀ ≠ y → (generalizedPetersenGraph 5 2).Adj u₀ z₁ →
        (generalizedPetersenGraph 5 2).Adj y z₁ → (generalizedPetersenGraph 5 2).Adj u₀ z₂ →
        (generalizedPetersenGraph 5 2).Adj y z₂ → z₁ = z₂) ∧
      (∀ v w, (generalizedPetersenGraph 5 2).Adj u₀ v → (generalizedPetersenGraph 5 2).Adj u₀ w →
        ¬ (generalizedPetersenGraph 5 2).Adj v w)) := fun u₀ x₀ φ hx h0 ↦
    ⟨fun y z₁ z₂ hxy h1 hy1 h2 hy2 ↦ φ.injective (h0.1 (φ y) (φ z₁) (φ z₂)
      (fun h ↦ hxy (φ.injective (hx.trans h))) (hx ▸ φ.map_adj_iff.mpr h1)
      (φ.map_adj_iff.mpr hy1) (hx ▸ φ.map_adj_iff.mpr h2) (φ.map_adj_iff.mpr hy2)),
    fun v w hv hw hvw ↦ h0.2 (φ v) (φ w) (hx ▸ φ.map_adj_iff.mpr hv)
      (hx ▸ φ.map_adj_iff.mpr hw) (φ.map_adj_iff.mpr hvw)⟩
  rcases u with i | i
  · refine h_step (.inl i) (.inl 0) (gpShift 5 2 (-i)) (by simp)
      (gp52_zero_nbrs_disj [.inl 1, .inl (-1), .inr 0] (fun z hz ↦ ?_) (by decide) (by decide))
    have hz' : z ∈ (generalizedPetersenGraph 5 2).neighborSet (.inl 0) := hz
    rw [neighborSet_generalizedPetersenGraph_inl (by decide)] at hz'
    simpa [List.mem_cons] using hz'
  · refine h_step (.inr i) (.inr 0) (gpShift 5 2 (-i)) (by simp)
      (gp52_zero_nbrs_disj [.inr 2, .inr (-2), .inl 0] (fun z hz ↦ ?_) (by decide) (by decide))
    have hz' : z ∈ (generalizedPetersenGraph 5 2).neighborSet (.inr 0) := hz
    rw [neighborSet_generalizedPetersenGraph_inr (by decide) (by decide)] at hz'
    simpa [List.mem_cons] using hz'

private lemma gp52_ext_TF {u v : ZMod 5 ⊕ ZMod 5} (huv : u ≠ v) :
    ∃ w : ZMod 5 ⊕ ZMod 5, w ≠ v ∧
      (generalizedPetersenGraph 5 2).Adj u w ∧ ¬ (generalizedPetersenGraph 5 2).Adj v w := by
  classical
  let N := (generalizedPetersenGraph 5 2).neighborSet u
  have hN_card : N.ncard = 3 :=
    ncard_neighborSet_generalizedPetersenGraph (by decide) (by decide) (by decide) u
  by_contra hnone; push Not at hnone
  have hsub : N ⊆ insert v {z ∈ N | (generalizedPetersenGraph 5 2).Adj v z} := fun w hw ↦
    if hwv : w = v then Set.mem_insert_iff.mpr (Or.inl hwv)
    else Set.mem_insert_of_mem v ⟨hw, hnone w hwv hw⟩
  have hcom : {z ∈ N | (generalizedPetersenGraph 5 2).Adj v z}.Subsingleton := fun z₁ h1 z₂ h2 ↦
    (gp52_common_and_triangle u).1 v z₁ z₂ huv h1.1 h1.2 h2.1 h2.2
  have hle : N.ncard ≤ 2 := calc
    N.ncard ≤ (insert v {z ∈ N | (generalizedPetersenGraph 5 2).Adj v z}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ {z ∈ N | (generalizedPetersenGraph 5 2).Adj v z}.ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add_right ((Set.ncard_le_one (Set.toFinite _)).mpr hcom) 1
  omega

private lemma gp52_ext_FF {u v : ZMod 5 ⊕ ZMod 5} :
    ∃ w : ZMod 5 ⊕ ZMod 5, w ≠ u ∧ w ≠ v ∧
      ¬ (generalizedPetersenGraph 5 2).Adj u w ∧ ¬ (generalizedPetersenGraph 5 2).Adj v w := by
  classical
  let G := generalizedPetersenGraph 5 2
  let S : Set (ZMod 5 ⊕ ZMod 5) := {u, v} ∪ G.neighborSet u ∪ G.neighborSet v
  have hS_lt : S.ncard < (Set.univ : Set (ZMod 5 ⊕ ZMod 5)).ncard := by
    have hu : (G.neighborSet u).ncard = 3 :=
      ncard_neighborSet_generalizedPetersenGraph (by decide) (by decide) (by decide) u
    have hv : (G.neighborSet v).ncard = 3 :=
      ncard_neighborSet_generalizedPetersenGraph (by decide) (by decide) (by decide) v
    have hcard_univ : (Set.univ : Set (ZMod 5 ⊕ ZMod 5)).ncard = 10 :=
      (Set.ncard_univ _).trans (by rw [Nat.card_eq_fintype_card]; decide)
    have hle : S.ncard ≤ ({u, v} : Set (ZMod 5 ⊕ ZMod 5)).ncard + (G.neighborSet u).ncard +
        (G.neighborSet v).ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    have huv_le : ({u, v} : Set (ZMod 5 ⊕ ZMod 5)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    omega
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem S).mp fun h ↦
    lt_irrefl _ (h ▸ hS_lt)
  simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet,
    not_or] at hw
  exact ⟨w, hw.1.1.1, hw.1.1.2, hw.1.2, hw.2⟩

private lemma gp52_ext_TT {u v : ZMod 5 ⊕ ZMod 5} (huv : u ≠ v)
    (hnot : ¬ (generalizedPetersenGraph 5 2).Adj u v) :
    ∃ w : ZMod 5 ⊕ ZMod 5,
      (generalizedPetersenGraph 5 2).Adj u w ∧ (generalizedPetersenGraph 5 2).Adj v w := by
  let G := generalizedPetersenGraph 5 2
  have hconn := connected_generalizedPetersenGraph (n := 5) (k := 2) (by decide)
  have htop : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hle2 : G.dist u v ≤ 2 := (dist_le_diam htop).trans_eq diam_generalizedPetersenGraph_five_two
  have hne0 : G.dist u v ≠ 0 := by rwa [ne_eq, hconn.dist_eq_zero_iff]
  have hne1 : G.dist u v ≠ 1 := by rwa [ne_eq, dist_eq_one_iff_adj]
  have hed2 : G.edist u v = 2 := by
    have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top htop edist_le_ediam
    rw [← ENat.natCast_toNat hne_top, show (G.edist u v).toNat = G.dist u v from rfl,
      show G.dist u v = 2 by omega]
    rfl
  obtain ⟨_, _, w, hw⟩ := edist_eq_two_iff.mp hed2
  exact ⟨w, hw.1, hw.2⟩

private lemma deg_of_ext {V : Type*} {G : SimpleGraph V} [Nontrivial V]
    (htf : ∀ u v : V, u ≠ v → ∃ w : V, w ≠ v ∧ G.Adj u w ∧ ¬ G.Adj v w)
    (hff : ∀ u v : V, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w) (u : V) :
    (∃ v, G.Adj u v) ∧ (∃ v, v ≠ u ∧ ¬ G.Adj u v) := by
  classical
  obtain ⟨v₀, v₁, hv⟩ := exists_pair_ne V
  obtain ⟨v, hvu⟩ : ∃ v : V, v ≠ u := if h : v₀ = u then ⟨v₁, h ▸ hv.symm⟩ else ⟨v₀, h⟩
  obtain ⟨w, -, huw, -⟩ := htf u v hvu.symm
  obtain ⟨z, hzu, -, huz, -⟩ := hff u v hvu.symm
  exact ⟨⟨w, huw⟩, ⟨z, hzu, huz⟩⟩

private lemma step1_ext {U₁ U₂ : Type*} (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂)
    (deg₂ : ∀ u : U₂, (∃ v, H₂.Adj u v) ∧ (∃ v, v ≠ u ∧ ¬ H₂.Adj u v))
    (u₀ : U₁) (v₀ : U₂) (x : U₁) :
    ∃ y : U₂, @TauCeti.SameAtomicType Language.graph 2 U₁ U₂ H₁.structure H₂.structure _
      (Fin.snoc (Fin.snoc ![] u₀) x) (Fin.snoc (Fin.snoc ![] v₀) y) := by
  let := H₁.structure; let := H₂.structure
  have : IsEmpty (Language.graph.Relations 0) := ⟨by rintro ⟨⟩⟩
  have h1 : TauCeti.SameAtomicType (L := Language.graph) (Fin.snoc ![] u₀) (Fin.snoc ![] v₀) :=
    sameAtomicType_snoc TauCeti.sameAtomicType_elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  by_cases hx : u₀ = x
  · exact ⟨v₀, sameAtomicType_snoc h1 (by simp [hx]) (by simp [hx])⟩
  · by_cases hadj : H₁.Adj u₀ x
    · obtain ⟨y, hy⟩ := (deg₂ v₀).1
      exact ⟨y, sameAtomicType_snoc h1 (by simp [iff_of_false hx hy.ne])
        (by simp [iff_of_true hadj.symm hy.symm])⟩
    · obtain ⟨y, hyn, hyna⟩ := (deg₂ v₀).2
      exact ⟨y, sameAtomicType_snoc h1 (by simp [iff_of_false hx hyn.symm])
        (by simp [iff_of_false (fun h : H₁.Adj x u₀ ↦ hadj h.symm)
          (fun h : H₂.Adj y v₀ ↦ hyna h.symm)])⟩

private lemma step3_ext {U₁ U₂ : Type*} (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂)
    (tri₁ : ∀ u v w, H₁.Adj u v → H₁.Adj u w → ¬ H₁.Adj v w)
    (tf₂ : ∀ u v : U₂, u ≠ v → ∃ w : U₂, w ≠ v ∧ H₂.Adj u w ∧ ¬ H₂.Adj v w)
    (ff₂ : ∀ u v : U₂, u ≠ v → ∃ w : U₂, w ≠ u ∧ w ≠ v ∧ ¬ H₂.Adj u w ∧ ¬ H₂.Adj v w)
    (tt₂ : ∀ u v : U₂, u ≠ v → ¬ H₂.Adj u v → ∃ w : U₂, H₂.Adj u w ∧ H₂.Adj v w)
    (deg₂ : ∀ u : U₂, (∃ v, H₂.Adj u v) ∧ (∃ v, v ≠ u ∧ ¬ H₂.Adj u v))
    {p : Fin 2 → U₁} {q : Fin 2 → U₂}
    (hpq : @TauCeti.SameAtomicType Language.graph 2 U₁ U₂ H₁.structure H₂.structure _ p q)
    (x : U₁) :
    ∃ y : U₂, @TauCeti.SameAtomicType Language.graph 3 U₁ U₂ H₁.structure H₂.structure _
      (Fin.snoc p x) (Fin.snoc q y) := by
  let := H₁.structure; let := H₂.structure
  have hs := (SimpleGraph.sameAtomicType_iff H₁ H₂ p q).mp hpq
  by_cases hx0 : x = p 0
  · exact ⟨q 0, sameAtomicType_snoc hpq
      (Fin.forall_fin_two.mpr ⟨by simp [hx0], by simp [hx0, hs.1 1 0]⟩)
      (Fin.forall_fin_two.mpr ⟨by simp [hx0], by simp [hx0, hs.2 0 1]⟩)⟩
  · by_cases hx1 : x = p 1
    · exact ⟨q 1, sameAtomicType_snoc hpq
        (Fin.forall_fin_two.mpr ⟨by simp [hx1, hs.1 0 1], by simp [hx1]⟩)
        (Fin.forall_fin_two.mpr ⟨by simp [hx1, hs.2 1 0], by simp [hx1]⟩)⟩
    · by_cases hp01 : p 0 = p 1
      · have hq01 : q 0 = q 1 := (hs.1 0 1).mp hp01
        by_cases ha0 : H₁.Adj x (p 0)
        · obtain ⟨y, hy⟩ := (deg₂ (q 0)).1
          exact ⟨y, sameAtomicType_snoc hpq
            (Fin.forall_fin_two.mpr ⟨iff_of_false (Ne.symm hx0) hy.ne,
              iff_of_false (Ne.symm hx1) (hq01 ▸ hy.ne)⟩)
            (Fin.forall_fin_two.mpr ⟨iff_of_true ha0 hy.symm,
              iff_of_true (hp01 ▸ ha0) (hq01 ▸ hy.symm)⟩)⟩
        · obtain ⟨y, hyn, hyna⟩ := (deg₂ (q 0)).2
          exact ⟨y, sameAtomicType_snoc hpq
            (Fin.forall_fin_two.mpr ⟨iff_of_false (Ne.symm hx0) hyn.symm,
              iff_of_false (Ne.symm hx1) (hq01 ▸ hyn.symm)⟩)
            (Fin.forall_fin_two.mpr ⟨iff_of_false ha0 fun h ↦ hyna h.symm,
              iff_of_false (hp01 ▸ ha0) fun h ↦ hyna (hq01 ▸ h.symm)⟩)⟩
      · have hq01 : q 0 ≠ q 1 := fun h ↦ hp01 ((hs.1 0 1).mpr h)
        by_cases ha0 : H₁.Adj x (p 0) <;> by_cases ha1 : H₁.Adj x (p 1)
        · obtain ⟨y, hy0, hy1⟩ := tt₂ (q 0) (q 1) hq01 fun h ↦
            tri₁ x (p 0) (p 1) ha0 ha1 ((hs.2 0 1).mpr h)
          exact ⟨y, sameAtomicType_snoc hpq
            (Fin.forall_fin_two.mpr ⟨iff_of_false (Ne.symm hx0) hy0.ne,
              iff_of_false (Ne.symm hx1) hy1.ne⟩)
            (Fin.forall_fin_two.mpr ⟨iff_of_true ha0 hy0.symm, iff_of_true ha1 hy1.symm⟩)⟩
        · obtain ⟨y, hy1, hy0, hny1⟩ := tf₂ (q 0) (q 1) hq01
          exact ⟨y, sameAtomicType_snoc hpq
            (Fin.forall_fin_two.mpr ⟨iff_of_false (Ne.symm hx0) hy0.ne,
              iff_of_false (Ne.symm hx1) hy1.symm⟩)
            (Fin.forall_fin_two.mpr ⟨iff_of_true ha0 hy0.symm,
              iff_of_false ha1 fun h ↦ hny1 h.symm⟩)⟩
        · obtain ⟨y, hy0, hy1, hny0⟩ := tf₂ (q 1) (q 0) hq01.symm
          exact ⟨y, sameAtomicType_snoc hpq
            (Fin.forall_fin_two.mpr ⟨iff_of_false (Ne.symm hx0) hy0.symm,
              iff_of_false (Ne.symm hx1) hy1.ne⟩)
            (Fin.forall_fin_two.mpr ⟨iff_of_false ha0 fun h ↦ hny0 h.symm,
              iff_of_true ha1 hy1.symm⟩)⟩
        · obtain ⟨y, hy0, hy1, hny0, hny1⟩ := ff₂ (q 0) (q 1) hq01
          exact ⟨y, sameAtomicType_snoc hpq
            (Fin.forall_fin_two.mpr ⟨iff_of_false (Ne.symm hx0) hy0.symm,
              iff_of_false (Ne.symm hx1) hy1.symm⟩)
            (Fin.forall_fin_two.mpr ⟨iff_of_false ha0 fun h ↦ hny0 h.symm,
              iff_of_false ha1 fun h ↦ hny1 h.symm⟩)⟩

private theorem duplicatorWins_three_of_ext {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Nonempty V₁] [Nonempty V₂]
    [Nontrivial V₁] [Nontrivial V₂]
    (htri₁ : ∀ u v w : V₁, G₁.Adj u v → G₁.Adj u w → ¬ G₁.Adj v w)
    (htri₂ : ∀ u v w : V₂, G₂.Adj u v → G₂.Adj u w → ¬ G₂.Adj v w)
    (htf₁ : ∀ u v : V₁, u ≠ v → ∃ w : V₁, w ≠ v ∧ G₁.Adj u w ∧ ¬ G₁.Adj v w)
    (htf₂ : ∀ u v : V₂, u ≠ v → ∃ w : V₂, w ≠ v ∧ G₂.Adj u w ∧ ¬ G₂.Adj v w)
    (hff₁ : ∀ u v : V₁, u ≠ v → ∃ w : V₁, w ≠ u ∧ w ≠ v ∧ ¬ G₁.Adj u w ∧ ¬ G₁.Adj v w)
    (hff₂ : ∀ u v : V₂, u ≠ v → ∃ w : V₂, w ≠ u ∧ w ≠ v ∧ ¬ G₂.Adj u w ∧ ¬ G₂.Adj v w)
    (htt₁ : ∀ u v : V₁, u ≠ v → ¬ G₁.Adj u v → ∃ w : V₁, G₁.Adj u w ∧ G₁.Adj v w)
    (htt₂ : ∀ u v : V₂, u ≠ v → ¬ G₂.Adj u v → ∃ w : V₂, G₂.Adj u w ∧ G₂.Adj v w) :
    DuplicatorWins G₁ G₂ 3 := by
  let := G₁.structure; let := G₂.structure
  have : IsEmpty (Language.graph.Relations 0) := ⟨by rintro ⟨⟩⟩
  rw [duplicatorWins_def, TauCeti.EFStrategy.nonempty_iff_bfEquiv]
  have hdeg₁ := deg_of_ext htf₁ hff₁; have hdeg₂ := deg_of_ext htf₂ hff₂
  have step3 : ∀ {a : Fin 2 → V₁} {b : Fin 2 → V₂},
      TauCeti.SameAtomicType (L := Language.graph) a b →
      TauCeti.BFEquiv (L := Language.graph) (1 : Ordinal.{0}) 2 a b := fun hab ↦ by
    rw [TauCeti.BFEquiv.one]
    exact ⟨hab, step3_ext G₁ G₂ htri₁ htf₂ hff₂ htt₂ hdeg₂ hab, fun y ↦
      let ⟨x, hx⟩ := step3_ext G₂ G₁ htri₂ htf₁ hff₁ htt₁ hdeg₁ hab.symm y; ⟨x, hx.symm⟩⟩
  have step2 : ∀ (x₀ : V₁) (y₀ : V₂),
      TauCeti.BFEquiv (L := Language.graph) (2 : Ordinal.{0}) 1
        (Fin.snoc ![] x₀) (Fin.snoc ![] y₀) := fun x₀ y₀ ↦ by
    have h1 : TauCeti.SameAtomicType (L := Language.graph) (Fin.snoc ![] x₀) (Fin.snoc ![] y₀) :=
      sameAtomicType_snoc TauCeti.sameAtomicType_elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    have hbf1 : TauCeti.BFEquiv (L := Language.graph) (1 : Ordinal.{0}) 1
        (Fin.snoc ![] x₀) (Fin.snoc ![] y₀) := by
      rw [TauCeti.BFEquiv.one]
      refine ⟨h1, step1_ext G₁ G₂ hdeg₂ x₀ y₀, fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ := step1_ext G₂ G₁ hdeg₁ y₀ x₀ y
      exact ⟨x, TauCeti.SameAtomicType.symm hx⟩
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, TauCeti.BFEquiv.add_one]
    refine ⟨hbf1, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := step1_ext G₁ G₂ hdeg₂ x₀ y₀ x; exact ⟨y, step3 hy⟩
    · obtain ⟨x, hx⟩ := step1_ext G₂ G₁ hdeg₁ y₀ x₀ y
      exact ⟨x, step3 (TauCeti.SameAtomicType.symm hx)⟩
  have h01 : TauCeti.BFEquiv (L := Language.graph) (1 : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → V₁) (Fin.elim0 : Fin 0 → V₂) := by
    rw [TauCeti.BFEquiv.one]
    refine ⟨TauCeti.sameAtomicType_elim0, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y⟩ := ‹Nonempty V₂›; exact ⟨y, (step2 x y).sameAtomicType⟩
    · obtain ⟨x⟩ := ‹Nonempty V₁›; exact ⟨x, (step2 x y).sameAtomicType⟩
  have h02 : TauCeti.BFEquiv (L := Language.graph) (2 : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → V₁) (Fin.elim0 : Fin 0 → V₂) := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, TauCeti.BFEquiv.add_one]
    refine ⟨h01, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y⟩ := ‹Nonempty V₂›; exact ⟨y, (step2 x y).mono (by norm_num)⟩
    · obtain ⟨x⟩ := ‹Nonempty V₁›; exact ⟨x, (step2 x y).mono (by norm_num)⟩
  rw [show ((3 : ℕ) : Ordinal.{0}) = 2 + 1 by norm_num, TauCeti.BFEquiv.add_one]
  refine ⟨h02, fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨y⟩ := ‹Nonempty V₂›; exact ⟨y, step2 x y⟩
  · obtain ⟨x⟩ := ‹Nonempty V₁›; exact ⟨x, step2 x y⟩

/-- Duplicator wins the 3-inning game between the 8-vertex Möbius ladder and the Petersen graph
`GP(5, 2)` (Appendix B). -/
theorem duplicatorWins_mobiusLadder8_gp52_three :
    DuplicatorWins mobiusLadder8 (generalizedPetersenGraph 5 2) 3 := by
  have : Nonempty (ZMod 5 ⊕ ZMod 5) := ⟨.inl 0⟩
  have : Nontrivial (ZMod 5 ⊕ ZMod 5) := ⟨⟨.inl 0, .inl 1, by decide⟩⟩
  exact duplicatorWins_three_of_ext mobiusLadder8 (generalizedPetersenGraph 5 2)
    mobiusLadder8_triangle_free (fun u ↦ (gp52_common_and_triangle u).2)
    (fun _ _ h ↦ mobiusLadder8_ext_TF h) (fun _ _ h ↦ gp52_ext_TF h)
    (fun _ _ h ↦ mobiusLadder8_ext_FF h) (fun _ _ _ ↦ gp52_ext_FF)
    (fun _ _ h hn ↦ mobiusLadder8_ext_TT h hn) (fun _ _ h hn ↦ gp52_ext_TT h hn)

/-- Challenger wins the 4-inning game between the 8-vertex Möbius ladder and the Petersen graph
`GP(5, 2)` (Appendix B): vertices `0` and `3` in `M₈` have two distinct common neighbors `4` and
`7`, whereas any two distinct vertices in `GP(5, 2)` have at most one common neighbor. -/
theorem challengerWins_mobiusLadder8_gp52_four :
    ChallengerWins mobiusLadder8 (generalizedPetersenGraph 5 2) 4 := by
  constructor
  refine .left 0 fun y₀ ↦ .left 3 fun y₁ ↦ .left 4 fun y₂ ↦ .left 7 fun y₃ ↦ .zero ?_
  intro hsat
  have h := (SimpleGraph.sameAtomicType_iff mobiusLadder8 (generalizedPetersenGraph 5 2) _ _).mp
    hsat
  have hy01 : y₀ ≠ y₁ := fun heq ↦ (by decide : (0 : Fin 8) ≠ 3) ((h.1 0 1).mpr heq)
  have hy23 : y₂ ≠ y₃ := fun heq ↦ (by decide : (4 : Fin 8) ≠ 7) ((h.1 2 3).mpr heq)
  exact hy23 ((gp52_common_and_triangle y₀).1 y₁ y₂ y₃ hy01
    ((h.2 0 2).mp (by decide : mobiusLadder8.Adj 0 4))
    ((h.2 1 2).mp (by decide : mobiusLadder8.Adj 3 4))
    ((h.2 0 3).mp (by decide : mobiusLadder8.Adj 0 7))
    ((h.2 1 3).mp (by decide : mobiusLadder8.Adj 3 7)))

end AppendixB

/-! ### 5. Random Graphs, the Extension Property, and the Zero–One Law -/

section RandomGraphZeroOneLaw

/-- A graph `G` satisfies the `n`-extension property if for every pair of disjoint vertex finsets
`A, B` with `A.card + B.card < n`, some vertex outside `A ∪ B` is adjacent to all of `A` and
non-adjacent to all of `B`. -/
def HasExtensionProperty {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ A B : Finset V, Disjoint A B → A.card + B.card < n →
    ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b)

/-- Definitional unfolding of `HasExtensionProperty`. -/
theorem hasExtensionProperty_def {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    HasExtensionProperty G n =
      ∀ A B : Finset V, Disjoint A B → A.card + B.card < n →
        ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b) := by rfl

/-- Logical characterization of `HasExtensionProperty`. -/
theorem hasExtensionProperty_iff {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    HasExtensionProperty G n ↔
      ∀ A B : Finset V, Disjoint A B → A.card + B.card < n →
        ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b) := Iff.rfl

private lemma extend_of_hasExtensionProperty {U₁ U₂ : Type*} {n m : ℕ} (hm : m < n)
    (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂) (hH₂ : HasExtensionProperty H₂ n)
    {p : Fin m → U₁} {q : Fin m → U₂}
    (hpq : @TauCeti.SameAtomicType Language.graph m U₁ U₂ H₁.structure H₂.structure _ p q)
    (x : U₁) :
    ∃ y : U₂, @TauCeti.SameAtomicType Language.graph (m + 1) U₁ U₂ H₁.structure H₂.structure _
      (Fin.snoc p x) (Fin.snoc q y) := by
  classical
  let := H₁.structure; let := H₂.structure
  have hs := (SimpleGraph.sameAtomicType_iff H₁ H₂ p q).mp hpq
  by_cases hx : ∃ i : Fin m, p i = x
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨q i, by simpa only [Fin.comp_snoc, Function.comp_id] using hpq.comp (Fin.snoc id i)⟩
  · push Not at hx
    let A : Finset U₂ := (Finset.univ.filter fun i : Fin m ↦ H₁.Adj x (p i)).image q
    let B : Finset U₂ := (Finset.univ.filter fun i : Fin m ↦ ¬ H₁.Adj x (p i)).image q
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvA
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hvB
      exact (Finset.mem_filter.mp hj).2 ((hs.1 i j).mpr hji.symm ▸ (Finset.mem_filter.mp hi).2)
    have hcard : A.card + B.card < n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hsub : A ∪ B ⊆ Finset.univ.image q := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv | hv <;>
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv <;>
          exact Finset.mem_image_of_mem q (Finset.mem_univ i)
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt
        (by simpa [Finset.card_fin] using hm)
    obtain ⟨z, hzA, hzB, hadjA, hadjB⟩ := hH₂ A B hdisj hcard
    refine ⟨z, sameAtomicType_snoc hpq (fun i ↦ iff_of_false (hx i) fun hqi ↦ ?_) fun i ↦ ?_⟩
    · by_cases had : H₁.Adj x (p i)
      · exact hzA (hqi ▸ Finset.mem_image_of_mem q (Finset.mem_filter.mpr ⟨Finset.mem_univ i, had⟩))
      · exact hzB (hqi ▸ Finset.mem_image_of_mem q (Finset.mem_filter.mpr ⟨Finset.mem_univ i, had⟩))
    · exact ⟨fun h ↦ hadjA (q i) (Finset.mem_image_of_mem q
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)),
        fun h ↦ by_contra fun hn ↦ hadjB (q i) (Finset.mem_image_of_mem q
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)) h⟩

private noncomputable def ef_of_hasExtensionProperty {V₁ V₂ : Type*} {n : ℕ}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : HasExtensionProperty G₁ n) (h₂ : HasExtensionProperty G₂ n)
    {k m : ℕ} (hkm : k + m ≤ n) (a : Fin m → V₁) (b : Fin m → V₂)
    (hab : @TauCeti.SameAtomicType Language.graph m V₁ V₂ G₁.structure G₂.structure _ a b) :
    @TauCeti.EFStrategy Language.graph _ V₁ V₂ G₁.structure G₂.structure k m a b :=
  let := G₁.structure; let := G₂.structure
  match k, m, hkm, a, b, hab with
  | 0, _, _, _, _, hab => .zero hab
  | k + 1, m, hkm, a, b, hab =>
    have hforth := fun x ↦ Classical.choose_spec
      (extend_of_hasExtensionProperty (by omega) G₁ G₂ h₂ hab x)
    have hback := fun y ↦ Classical.choose_spec
      (extend_of_hasExtensionProperty (by omega) G₂ G₁ h₁
        (TauCeti.SameAtomicType.symm hab) y)
    .succ hab
      (fun x ↦ Classical.choose (extend_of_hasExtensionProperty (by omega) G₁ G₂ h₂ hab x))
      (fun y ↦ Classical.choose
        (extend_of_hasExtensionProperty (by omega) G₂ G₁ h₁ (TauCeti.SameAtomicType.symm hab) y))
      (fun x ↦ ef_of_hasExtensionProperty h₁ h₂ (by omega) _ _ (hforth x))
      (fun y ↦ ef_of_hasExtensionProperty h₁ h₂ (by omega) _ _
        (TauCeti.SameAtomicType.symm (hback y)))

/-- Any two graphs satisfying the `n`-extension property admit a winning Duplicator strategy in
`Γ(G₁, G₂, n)`. -/
theorem duplicatorWins_of_hasExtensionProperty {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n : ℕ}
    (h₁ : HasExtensionProperty G₁ n) (h₂ : HasExtensionProperty G₂ n) :
    DuplicatorWins G₁ G₂ n := by
  let := G₁.structure; let := G₂.structure
  have : IsEmpty (Language.graph.Relations 0) := ⟨by rintro ⟨⟩⟩
  exact ⟨ef_of_hasExtensionProperty h₁ h₂ (Nat.le_refl n) ![] ![] TauCeti.sameAtomicType_elim0⟩

private lemma bernoulliHomMeasure_real_iInter_compl_domRestrict {ι α : Type*} [Finite ι]
    (p : unitInterval) (S : α → Set ι) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (target : ∀ i : α, S i → Bool) (s : Finset α) :
    (bernoulliHomMeasure ι p).real (⋂ i ∈ s, {ω : ι → Bool | (S i).domRestrict ω = target i}ᶜ) =
      ∏ i ∈ s, (1 - (bernoulliHomMeasure ι p).real
        {ω : ι → Bool | (S i).domRestrict ω = target i}) := by
  classical
  have _hfin : Fintype ι := Fintype.ofFinite ι
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a s ha ih =>
    let A : α → Set (ι → Bool) := fun i ↦ {ω | (S i).domRestrict ω = target i}
    have hA_meas : ∀ i, MeasurableSet (A i) := fun _ ↦ by
      rw [measurableSpace_pi_bool_eq_top]; trivial
    let S₁ : Set ι := S a
    let S₂ : Set ι := ⋃ i ∈ s, S i
    have hS_disj : Disjoint S₁ S₂ := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (fun h ↦ ha (h ▸ hi))
    have hindep : IndepFun (fun ω : ι → Bool ↦ S₁.domRestrict ω)
        (fun ω : ι → Bool ↦ S₂.domRestrict ω) (bernoulliHomMeasure ι p) := by
      rw [bernoulliHomMeasure_def]
      exact indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p) hS_disj
    let U₁ : Set (S₁ → Bool) := ({target a} : Set (S₁ → Bool))ᶜ
    let U₂ : Set (S₂ → Bool) := ⋂ (i : α), ⋂ (hi : i ∈ s),
      {z : S₂ → Bool | (fun e : S i ↦ z ⟨e.1, Set.mem_biUnion hi e.2⟩) = target i}ᶜ
    have hU₁_meas : MeasurableSet U₁ := by rw [measurableSpace_pi_bool_eq_top]; trivial
    have hU₂_meas : MeasurableSet U₂ := by rw [measurableSpace_pi_bool_eq_top]; trivial
    have hpre₁ : (fun ω : ι → Bool ↦ S₁.domRestrict ω) ⁻¹' U₁ = (A a)ᶜ := rfl
    have hpre₂ : (fun ω : ι → Bool ↦ S₂.domRestrict ω) ⁻¹' U₂ = ⋂ i ∈ s, (A i)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, U₂, Set.mem_iInter, Set.mem_compl_iff, A]
      rfl
    have hinter : (bernoulliHomMeasure ι p) ((A a)ᶜ ∩ ⋂ i ∈ s, (A i)ᶜ) =
        (bernoulliHomMeasure ι p) (A a)ᶜ * (bernoulliHomMeasure ι p) (⋂ i ∈ s, (A i)ᶜ) := by
      rw [← hpre₁, ← hpre₂]
      exact hindep.measure_inter_preimage_eq_mul U₁ U₂ hU₁_meas hU₂_meas
    rw [Finset.prod_insert ha, Finset.set_biInter_insert, measureReal_def, hinter,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih,
      probReal_compl_eq_one_sub (hA_meas a)]

private lemma erdosRenyiMeasure_real_not_ext_pair_le (m n : ℕ)
    {A B : Finset (Fin m)} (hAB : Disjoint A B) (hcard : A.card + B.card < n) :
    (erdosRenyiMeasure (Fin m) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin m) |
          ¬ ∃ z : Fin m, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b)} ≤
      (1 - (1 / 2 : ℝ) ^ n) ^ (m - n) := by
  classical
  let ι := {e : Sym2 (Fin m) // ¬ e.IsDiag}
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let R : Finset (Fin m) := Finset.univ \ (A ∪ B)
  let E : R → Finset ι := fun z ↦ (A ∪ B).attach.image fun v ↦
    ⟨s(z.1, v.1), Sym2.mk_isDiag_iff.not.mpr fun h ↦ (Finset.mem_sdiff.mp z.2).2 (h ▸ v.2)⟩
  let S : R → Set ι := fun z ↦ (E z : Set ι)
  have hS_disj : Pairwise fun z₁ z₂ : R ↦ Disjoint (S z₁) (S z₂) := by
    intro z₁ z₂ hne
    refine Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_)
    obtain ⟨v₁, -, hv₁⟩ := Finset.mem_image.mp he₁
    obtain ⟨v₂, -, hv₂⟩ := Finset.mem_image.mp he₂
    rcases Sym2.eq_iff.mp (congrArg Subtype.val (hv₁.trans hv₂.symm)) with ⟨hz, _⟩ | ⟨hz, _⟩
    · exact hne (Subtype.ext hz)
    · exact (Finset.mem_sdiff.mp z₁.2).2 (hz ▸ v₂.2)
  have hE_card : ∀ z : R, (E z).card ≤ n := fun z ↦
    (Finset.card_image_le.trans_eq Finset.card_attach).trans
      ((Finset.card_union_le A B).trans hcard.le)
  let target : ∀ z : R, S z → Bool := fun z e ↦ decide (∃ a ∈ A, e.1.1 = s(z.1, a))
  have hprob : ∀ z : R, (1 / 2 : ℝ) ^ n ≤
      (bernoulliHomMeasure ι half).real {ω : ι → Bool | (S z).domRestrict ω = target z} := by
    intro z
    have hm_dom : Measurable ((S z).domRestrict : (ι → Bool) → (S z → Bool)) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply e.1
    have hm_sing : MeasurableSet ({target z} : Set (S z → Bool)) := by
      rw [measurableSpace_pi_bool_eq_top]; trivial
    rw [show {ω : ι → Bool | (S z).domRestrict ω = target z} =
          (S z).domRestrict ⁻¹' ({target z} : Set (S z → Bool)) from rfl,
      bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
      map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
    have heq : (∏ e : S z, if target z e then (half : ℝ) else 1 - (half : ℝ)) =
        (1 / 2 : ℝ) ^ (E z).card := by
      trans (∏ _ : S z, (1 / 2 : ℝ))
      · refine Finset.prod_congr rfl fun e _ ↦ ?_; cases target z e <;> norm_num [half]
      · simp [S, Finset.prod_const]
    rw [heq]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hE_card z)
  have hsub : edgeBoolEquiv (Fin m) ⁻¹'
        {G : SimpleGraph (Fin m) |
          ¬ ∃ z : Fin m, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b)} ⊆
      ⋂ z ∈ (Finset.univ : Finset R), {ω : ι → Bool | (S z).domRestrict ω = target z}ᶜ := by
    intro ω hω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_compl_iff]
    intro z hz; apply hω
    have hzAB := Finset.mem_sdiff.mp z.2
    have hzA : z.1 ∉ A := fun h ↦ hzAB.2 (Finset.mem_union_left B h)
    have hzB : z.1 ∉ B := fun h ↦ hzAB.2 (Finset.mem_union_right A h)
    refine ⟨z.1, hzA, hzB, fun a ha ↦ ?_, fun b hb hadj ↦ ?_⟩
    · have hza : z.1 ≠ a := fun h ↦ hzA (h ▸ ha)
      have heEz : (⟨s(z.1, a), Sym2.mk_isDiag_iff.not.mpr hza⟩ : ι) ∈ E z :=
        Finset.mem_image.mpr ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_attach _ _, rfl⟩
      have hval := congrArg (fun f ↦ f ⟨_, heEz⟩) hz
      dsimp only [Set.domRestrict, target] at hval
      have htrue : decide (∃ a' ∈ A, s(z.1, a) = s(z.1, a')) = true :=
        decide_eq_true ⟨a, ha, rfl⟩
      rw [htrue] at hval
      exact (edgeBoolEquiv_adj (Fin m) ω z.1 a).mpr ⟨hza, hval⟩
    · have hzb : z.1 ≠ b := fun h ↦ hzB (h ▸ hb)
      have heEz : (⟨s(z.1, b), Sym2.mk_isDiag_iff.not.mpr hzb⟩ : ι) ∈ E z :=
        Finset.mem_image.mpr ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_attach _ _, rfl⟩
      have hval := congrArg (fun f ↦ f ⟨_, heEz⟩) hz
      dsimp only [Set.domRestrict, target] at hval
      have hnotA : ¬ ∃ a ∈ A, s(z.1, b) = s(z.1, a) := by
        rintro ⟨a, ha, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hza, _⟩
        · exact Finset.disjoint_left.mp hAB ha hb
        · exact hzA (hza ▸ ha)
      have hfalse : decide (∃ a ∈ A, s(z.1, b) = s(z.1, a)) = false := decide_eq_false hnotA
      rw [hfalse, ((edgeBoolEquiv_adj (Fin m) ω z.1 b).mp hadj).2] at hval
      exact Bool.noConfusion hval
  have hR_card : m - n ≤ R.card := by
    have hAB_card : (A ∪ B).card ≤ n := (Finset.card_union_le A B).trans hcard.le
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [erdosRenyiMeasure_real_apply]
  calc (bernoulliHomMeasure ι half).real _
      ≤ (bernoulliHomMeasure ι half).real
          (⋂ z ∈ (Finset.univ : Finset R), {ω : ι → Bool | (S z).domRestrict ω = target z}ᶜ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ∏ z : R, (1 - (bernoulliHomMeasure ι half).real
          {ω : ι → Bool | (S z).domRestrict ω = target z}) :=
        bernoulliHomMeasure_real_iInter_compl_domRestrict half S hS_disj target Finset.univ
    _ ≤ ∏ _ : R, (1 - (1 / 2 : ℝ) ^ n) := by
        gcongr with z _
        · intro _ _; exact sub_nonneg.mpr (measureReal_le_one (μ := bernoulliHomMeasure ι half))
        · exact hprob z
    _ = (1 - (1 / 2 : ℝ) ^ n) ^ R.card := by simp [Finset.prod_const]
    _ ≤ (1 - (1 / 2 : ℝ) ^ n) ^ (m - n) := pow_le_pow_of_le_one
        (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        (sub_le_self 1 (by positivity)) hR_card

/-- For every `n : ℕ`, the Erdős–Rényi random graph $G(m, 1/2)$ satisfies `HasExtensionProperty n`
with probability tending to `1` as `m → ∞`. -/
theorem tendsto_erdosRenyiMeasure_hasExtensionProperty (n : ℕ) :
    Tendsto (fun m : ℕ ↦ (erdosRenyiMeasure (Fin m) ⟨1 / 2, by norm_num⟩).real
        {G | HasExtensionProperty G n}) atTop (nhds 1) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    rw [show {G : SimpleGraph (Fin m) | HasExtensionProperty G 0} = Set.univ by
        ext; simp [hasExtensionProperty_iff],
      probReal_univ]
  · have hbad : Tendsto (fun m : ℕ ↦
        (erdosRenyiMeasure (Fin m) half).real {G | ¬ HasExtensionProperty G n}) atTop (nhds 0) := by
      let r : ℝ := 1 - (1 / 2 : ℝ) ^ n
      have hr0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      have hr_pos : 0 < r := by
        dsimp only [r]; linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn.ne']
      have hr1 : r < 1 := by dsimp only [r]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
      have hlim : Tendsto (fun m : ℕ ↦ ((n : ℝ) ^ 2 / r ^ n) * ((m : ℝ) ^ (2 * n) * r ^ m))
          atTop (nhds 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (2 * n) hr0 hr1).const_mul
          ((n : ℝ) ^ 2 / r ^ n)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
      filter_upwards [eventually_ge_atTop (max 1 n)] with m hm
      have hm1 : 1 ≤ m := le_trans (le_max_left 1 n) hm
      have hmn : n ≤ m := le_trans (le_max_right 1 n) hm
      let P : Finset (Finset (Fin m) × Finset (Fin m)) :=
        Finset.univ.filter fun ab ↦ Disjoint ab.1 ab.2 ∧ ab.1.card + ab.2.card < n
      have hsub : {G : SimpleGraph (Fin m) | ¬ HasExtensionProperty G n} ⊆
          ⋃ ab ∈ P, {G : SimpleGraph (Fin m) |
            ¬ ∃ z : Fin m, z ∉ ab.1 ∧ z ∉ ab.2 ∧
              (∀ a ∈ ab.1, G.Adj z a) ∧ (∀ b ∈ ab.2, ¬ G.Adj z b)} := by
        intro G hG; rw [Set.mem_ofPred_eq, hasExtensionProperty_iff] at hG; push Not at hG
        obtain ⟨A, B, hAB, hcard, hno⟩ := hG
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (A, B), hAB, hcard⟩)
          (by simpa using hno)
      have hP_card : P.card ≤ n ^ 2 * m ^ (2 * n) := by
        let S : Finset (Finset (Fin m)) :=
          (Finset.range n).biUnion fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k
        have hP_sub : P ⊆ S ×ˢ S := fun ⟨A, B⟩ hmem ↦ by
          obtain ⟨-, -, hcard⟩ := Finset.mem_filter.mp hmem
          dsimp only at hcard
          exact Finset.mem_product.mpr
            ⟨Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr (by omega),
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩⟩,
            Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_range.mpr (by omega),
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, rfl⟩⟩⟩
        have hS_card : S.card ≤ n * m ^ n := calc
          S.card ≤ ∑ k ∈ Finset.range n,
                ((Finset.univ : Finset (Fin m)).powersetCard k).card := Finset.card_biUnion_le
          _ = ∑ k ∈ Finset.range n, m.choose k :=
              Finset.sum_congr rfl fun k _ ↦ by simp [Finset.card_powersetCard]
          _ ≤ ∑ _ ∈ Finset.range n, m ^ n := Finset.sum_le_sum fun k hk ↦
              (Nat.choose_le_pow m k).trans (Nat.pow_le_pow_right hm1 (Finset.mem_range.mp hk).le)
          _ = n * m ^ n := by simp
        calc P.card ≤ (S ×ˢ S).card := Finset.card_le_card hP_sub
          _ = S.card * S.card := Finset.card_product S S
          _ ≤ (n * m ^ n) * (n * m ^ n) := Nat.mul_le_mul hS_card hS_card
          _ = n ^ 2 * m ^ (2 * n) := by ring
      have hpow_eq : r ^ (m - n) = (r ^ n)⁻¹ * r ^ m := by
        rw [inv_mul_eq_div, eq_div_iff (pow_ne_zero n hr_pos.ne'), ← pow_add,
          Nat.sub_add_cancel hmn]
      calc (erdosRenyiMeasure (Fin m) half).real {G | ¬ HasExtensionProperty G n}
          ≤ (erdosRenyiMeasure (Fin m) half).real _ := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ ab ∈ P, (erdosRenyiMeasure (Fin m) half).real _ :=
            measureReal_biUnion_finset_le P _
        _ ≤ ∑ _ ∈ P, (1 - (1 / 2 : ℝ) ^ n) ^ (m - n) := Finset.sum_le_sum fun ab hab ↦
            erdosRenyiMeasure_real_not_ext_pair_le m n
              (Finset.mem_filter.mp hab).2.1 (Finset.mem_filter.mp hab).2.2
        _ = (P.card : ℝ) * r ^ (m - n) := by simp [r, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ 2 * (m : ℝ) ^ (2 * n)) * r ^ (m - n) := by
            gcongr; exact_mod_cast hP_card
        _ = ((n : ℝ) ^ 2 / r ^ n) * ((m : ℝ) ^ (2 * n) * r ^ m) := by rw [hpow_eq]; ring
    refine (by simpa using tendsto_const_nhds.sub hbad : Tendsto
        (fun m : ℕ ↦ 1 - (erdosRenyiMeasure (Fin m) half).real {G | ¬ HasExtensionProperty G n})
        atTop (nhds 1)).congr fun m ↦ ?_
    have hm : MeasurableSet {G : SimpleGraph (Fin m) | HasExtensionProperty G n} := by
      change @MeasurableSet _ (inferInstance : MeasurableSpace (SimpleGraph (Fin m))) _
      rw [measurableSpace_simpleGraph_eq_top]
      trivial
    rw [show {G : SimpleGraph (Fin m) | ¬ HasExtensionProperty G n} =
        {G : SimpleGraph (Fin m) | HasExtensionProperty G n}ᶜ from rfl,
      probReal_compl_eq_one_sub hm]; ring

/-- **Zero–One Law for Random Graphs**: for every first-order graph sentence `φ`, the probability
that `G(m, 1/2)` satisfies `φ` converges either to `0` or to `1` as `m → ∞`. -/
theorem zero_one_law_sentence (φ : Language.graph.Sentence) :
    Tendsto (fun m : ℕ ↦ (erdosRenyiMeasure (Fin m) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin m) | @Sentence.Realize Language.graph (Fin m) G.structure φ})
      atTop (nhds 0) ∨
    Tendsto (fun m : ℕ ↦ (erdosRenyiMeasure (Fin m) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin m) | @Sentence.Realize Language.graph (Fin m) G.structure φ})
      atTop (nhds 1) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let n := φ.quantifierRank
  have hten := tendsto_erdosRenyiMeasure_hasExtensionProperty n
  obtain ⟨m₀, hm₀⟩ := (hten.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hne : {G : SimpleGraph (Fin m₀) | HasExtensionProperty G n}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hm₀; linarith
  obtain ⟨G₀, hG₀⟩ := hne
  have hequiv : ∀ {m : ℕ} (G : SimpleGraph (Fin m)), HasExtensionProperty G n →
      (@Sentence.Realize Language.graph (Fin m₀) G₀.structure φ ↔
        @Sentence.Realize Language.graph (Fin m) G.structure φ) := fun G hG ↦
    (duplicatorWins_iff_forall_sentence G₀ G n).mp
      (duplicatorWins_of_hasExtensionProperty hG₀ hG) φ le_rfl
  by_cases hG₀φ : @Sentence.Realize Language.graph (Fin m₀) G₀.structure φ
  · exact Or.inr (tendsto_of_tendsto_of_tendsto_of_le_of_le hten tendsto_const_nhds
      (fun m ↦ measureReal_mono (fun G hG ↦ (hequiv G hG).mp hG₀φ) (measure_ne_top _ _))
      (fun _ ↦ measureReal_le_one))
  · have hbad : Tendsto (fun m : ℕ ↦ (erdosRenyiMeasure (Fin m) half).real
        {G : SimpleGraph (Fin m) | ¬ HasExtensionProperty G n}) atTop (nhds 0) := by
      have hsub_ten : Tendsto (fun m : ℕ ↦
          1 - (erdosRenyiMeasure (Fin m) half).real {G | HasExtensionProperty G n})
          atTop (nhds 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hten
      refine hsub_ten.congr fun m ↦ ?_
      have hm : MeasurableSet {G : SimpleGraph (Fin m) | HasExtensionProperty G n} := by
        change @MeasurableSet _ (inferInstance : MeasurableSpace (SimpleGraph (Fin m))) _
        rw [measurableSpace_simpleGraph_eq_top]
        trivial
      rw [show {G : SimpleGraph (Fin m) | ¬ HasExtensionProperty G n} =
          {G : SimpleGraph (Fin m) | HasExtensionProperty G n}ᶜ from rfl,
        probReal_compl_eq_one_sub hm]
    exact Or.inl (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ ↦ measureReal_nonneg)
      (fun m ↦ measureReal_mono (fun G hG hExt ↦ hG₀φ ((hequiv G hExt).mpr hG))
        (measure_ne_top _ _)))

/-- Asymptotically almost surely as `m, k → ∞`, Duplicator wins `Γ(G_m, G_k, n)` between two
independent Erdős–Rényi random graphs `G_m ~ G(m, 1/2)` and `G_k ~ G(k, 1/2)`. -/
theorem tendsto_erdosRenyiMeasure_prod_duplicatorWins (n : ℕ) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        ((erdosRenyiMeasure (Fin p.1) ⟨1 / 2, by norm_num⟩).prod
          (erdosRenyiMeasure (Fin p.2) ⟨1 / 2, by norm_num⟩)).real
            {G | DuplicatorWins G.1 G.2 n})
      (atTop ×ˢ atTop) (nhds 1) := by
  have hten := tendsto_erdosRenyiMeasure_hasExtensionProperty n
  have hprod : Tendsto
      (fun p : ℕ × ℕ ↦
        (erdosRenyiMeasure (Fin p.1) ⟨1 / 2, by norm_num⟩).real {G | HasExtensionProperty G n} *
        (erdosRenyiMeasure (Fin p.2) ⟨1 / 2, by norm_num⟩).real {G | HasExtensionProperty G n})
      (atTop ×ˢ atTop) (nhds 1) := by
    simpa only [mul_one, Function.comp_apply] using
      (hten.comp tendsto_fst).mul (hten.comp tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hprod tendsto_const_nhds
    (fun p ↦ ?_) (fun _ ↦ measureReal_le_one)
  let S₁ : Set (SimpleGraph (Fin p.1)) := {G | HasExtensionProperty G n}
  let S₂ : Set (SimpleGraph (Fin p.2)) := {G | HasExtensionProperty G n}
  have hsub : S₁ ×ˢ S₂ ⊆ {G : SimpleGraph (Fin p.1) × SimpleGraph (Fin p.2) |
      DuplicatorWins G.1 G.2 n} := fun ⟨_, _⟩ ⟨h₁, h₂⟩ ↦
    duplicatorWins_of_hasExtensionProperty h₁ h₂
  calc (erdosRenyiMeasure (Fin p.1) ⟨1 / 2, by norm_num⟩).real S₁ *
        (erdosRenyiMeasure (Fin p.2) ⟨1 / 2, by norm_num⟩).real S₂
      = ((erdosRenyiMeasure (Fin p.1) ⟨1 / 2, by norm_num⟩).prod
          (erdosRenyiMeasure (Fin p.2) ⟨1 / 2, by norm_num⟩)).real (S₁ ×ˢ S₂) := by
        simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    _ ≤ ((erdosRenyiMeasure (Fin p.1) ⟨1 / 2, by norm_num⟩).prod
          (erdosRenyiMeasure (Fin p.2) ⟨1 / 2, by norm_num⟩)).real
          {G | DuplicatorWins G.1 G.2 n} := measureReal_mono hsub (measure_ne_top _ _)

/-- For any family of graphs `(G j)` that eventually satisfies `HasExtensionProperty _ n` for
every `n`, for each `n` there is a threshold `N` such that `min m k ≥ N` implies
`DuplicatorWins (G m) (G k) n` (matching the random-graph consequence in Section 1). -/
theorem exists_bound_duplicatorWins_of_eventually_hasExtensionProperty
    (G : ∀ j : ℕ, SimpleGraph (Fin j))
    (hext : ∀ n : ℕ, ∀ᶠ j in atTop, HasExtensionProperty (G j) n) (n : ℕ) :
    ∃ N : ℕ, ∀ m k : ℕ, N ≤ min m k → DuplicatorWins (G m) (G k) n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hext n)
  exact ⟨N, fun m k hmk ↦ duplicatorWins_of_hasExtensionProperty
    (hN m (le_min_iff.mp hmk).1) (hN k (le_min_iff.mp hmk).2)⟩

end RandomGraphZeroOneLaw

end Papers.arxiv_2511_07456
