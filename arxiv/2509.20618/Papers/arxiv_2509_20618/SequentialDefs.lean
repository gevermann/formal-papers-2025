module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Littlestone
public import PaperLib.Probability.Decision.OnlineRegret.WeightedLittlestone
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.Linarith

/-!
# Sequential Gapped Dimensions, Tree Covering Numbers, and Sequential Fat-Shattering

Sequential tree definitions and basic API lemmas for Section 3 of `arXiv:2509.20618v1`, built on
`ProbabilityTheory.MistakeTree` and connected to `ProbabilityTheory.WeightedMistakeTree`:

- **Tree relabeling and causality** (`mapMistakeTree`, `queryAt_mapMistakeTree`,
  `queryAt_eq_of_eq_lt`).
- **Sequential gapped dimensions and tree covering numbers** (`SeqGappedShatters`, `seqGappedDim`,
  `IsSeqCover`, `seqCoveringNumber`, `SeqRealGappedShatters`, `seqRealGappedDim`,
  `IsSeqRealCover`, `seqRealCoveringNumber`).
- **Sequential scale-sensitive (fat-shattering) dimension** (`SeqScaleShatters`, `HasSeqScaleDimGe`,
  `seqScaleSensitiveDim`, and equivalence bridge `hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe`
  to `ProbabilityTheory.HasWeightedLittlestoneDimGe`).

## Main declarations

- `Papers.arxiv_2509_20618.mapMistakeTree`,
  `Papers.arxiv_2509_20618.queryAt_mapMistakeTree`,
  `Papers.arxiv_2509_20618.queryAt_eq_of_eq_lt`
- `Papers.arxiv_2509_20618.SeqGappedShatters`,
  `Papers.arxiv_2509_20618.HasSeqGappedDimGe`,
  `Papers.arxiv_2509_20618.seqGappedDim`
- `Papers.arxiv_2509_20618.IsSeqCover`,
  `Papers.arxiv_2509_20618.seqCoveringNumber`
- `Papers.arxiv_2509_20618.SeqRealGappedShatters`,
  `Papers.arxiv_2509_20618.HasSeqRealGappedDimGe`,
  `Papers.arxiv_2509_20618.seqRealGappedDim`
- `Papers.arxiv_2509_20618.IsSeqRealCover`,
  `Papers.arxiv_2509_20618.seqRealCoveringNumber`
- `Papers.arxiv_2509_20618.SeqScaleShatters`,
  `Papers.arxiv_2509_20618.HasSeqScaleDimGe`,
  `Papers.arxiv_2509_20618.seqScaleSensitiveDim`,
  `Papers.arxiv_2509_20618.hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe`

## Source correspondence

Section 3 of `arXiv:2509.20618v1` (`natarajan.tex`):
- Tree setup (`natarajan.tex:270-272`): causal queries on `ProbabilityTheory.MistakeTree`
  (`queryAt_eq_of_eq_lt`).
- `\label{def: shattering-finite}` (`L279-288`): `SeqGappedShatters`, `seqGappedDim`.
- Finite-alphabet sequential covering (`L290-294`): `IsSeqCover`, `seqCoveringNumber`.
- `\label{def: seq-real-dim}` (`L306-314`): `SeqRealGappedShatters`, `seqRealGappedDim`.
- `\label{def: seq-covering}` (`L319-323`): `IsSeqRealCover`, `seqRealCoveringNumber`.
- `\label{def: sequential-fat}` (`L342-346`): `SeqScaleShatters`, `seqScaleSensitiveDim`, and
  `hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe`.

## Formalization Notes

In `\label{def: sequential-fat}` (`natarajan.tex:343`, `README.md#formalization-notes` item 6), the
source writes
`{-1, 1}^n` instead of `{-1, 1}^d` for the path space of a depth-`d` tree (`SeqScaleShatters`
quantifies over `Fin d → Bool`).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset Filter ProbabilityTheory Real Set

/-! ### Internal Lattice and Tree Helpers -/

section Helpers

private lemma le_sSup_seqDim {P : ℕ → Prop} {d : ℕ} (h : P d) :
    (d : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } := le_sSup ⟨d, rfl, h⟩

private lemma sSup_seqDim_le_nat_iff {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) {d : ℕ} :
    sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ≤ (d : ℕ∞) ↔ ¬ P (d + 1) :=
  ⟨fun hle hsucc ↦ Nat.not_succ_le_self d (Nat.cast_le.mp ((le_sSup_seqDim hsucc).trans hle)),
   fun hnot ↦ sSup_le fun _ ⟨_, hm, hPm⟩ ↦
     hm ▸ Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ hnot (hanti hlt hPm))⟩

private lemma succ_natCast_le_sSup_seqDim_iff {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) {d : ℕ} :
    ((d + 1 : ℕ) : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ↔ P (d + 1) := by
  rw [← not_iff_not, not_le, Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff,
    sSup_seqDim_le_nat_iff hanti]

private lemma natCast_le_sSup_seqDim_iff {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ↔ P d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  exact succ_natCast_le_sSup_seqDim_iff hanti

private lemma sSup_seqDim_mono {P Q : ℕ → Prop} (h : ∀ d, P d → Q d) :
    sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ Q m } :=
  sSup_le_sSup fun _ ⟨d, hEq, hd⟩ ↦ ⟨d, hEq, h d hd⟩

private def GenTreeShatters {X Y Z : Type*} (Pnode : Z → Prop)
    (Preal : (X → Y) → X → Z → Bool → Prop) (F : Set (X → Y))
    {d : ℕ} (x : MistakeTree X d) : Prop :=
  ∃ s : MistakeTree Z d, (∀ b : Fin d → Bool, ∀ t : Fin d, Pnode (s.queryAt b t)) ∧
    ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d, Preal f (x.queryAt b t) (s.queryAt b t) (b t)

private lemma genTreeShatters_leaf {X Y Z : Type*} (Pnode : Z → Prop)
    (Preal : (X → Y) → X → Z → Bool → Prop) (F : Set (X → Y)) :
    GenTreeShatters Pnode Preal F (.leaf : MistakeTree X 0) ↔ F.Nonempty :=
  ⟨fun ⟨_, _, h⟩ ↦ let ⟨f, hf, _⟩ := h Fin.elim0; ⟨f, hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨.leaf, fun _ t ↦ t.elim0, fun _ ↦ ⟨f, hf, fun t ↦ t.elim0⟩⟩⟩

private lemma genTreeShatters_node {X Y Z : Type*} (Pnode : Z → Prop)
    (Preal : (X → Y) → X → Z → Bool → Prop) (F : Set (X → Y))
    {d : ℕ} (x₀ : X) (left right : MistakeTree X d) :
    GenTreeShatters Pnode Preal F (.node x₀ left right) ↔ ∃ s₀ : Z, Pnode s₀ ∧
      GenTreeShatters Pnode Preal {f ∈ F | Preal f x₀ s₀ false} left ∧
      GenTreeShatters Pnode Preal {f ∈ F | Preal f x₀ s₀ true} right := by
  constructor
  · rintro ⟨s, hsP, hreal⟩; cases s with
    | node s₀ sL sR =>
      refine ⟨s₀, by simpa using hsP (fun _ ↦ false) 0,
        ⟨sL, fun b' t' ↦ by simpa using hsP (Fin.cons false b') t'.succ, fun b' ↦
          let ⟨f, hf, hEq⟩ := hreal (Fin.cons false b')
          ⟨f, ⟨hf, by simpa using hEq 0⟩, fun t' ↦ by simpa using hEq t'.succ⟩⟩,
        ⟨sR, fun b' t' ↦ by simpa using hsP (Fin.cons true b') t'.succ, fun b' ↦
          let ⟨f, hf, hEq⟩ := hreal (Fin.cons true b')
          ⟨f, ⟨hf, by simpa using hEq 0⟩, fun t' ↦ by simpa using hEq t'.succ⟩⟩⟩
  · rintro ⟨s₀, hs₀, ⟨sL, hsLP, hsLreal⟩, ⟨sR, hsRP, hsRreal⟩⟩
    refine ⟨.node s₀ sL sR, fun b t ↦ Fin.cases (by simpa using hs₀) (fun t' ↦ by
      rw [MistakeTree.queryAt_node_succ]; cases b 0 <;> [exact hsLP _ t'; exact hsRP _ t']) t,
      fun b ↦ ?_⟩
    cases hb0 : b 0
    · obtain ⟨f, ⟨hf, hfx₀⟩, hp⟩ := hsLreal (fun k ↦ b k.succ)
      refine ⟨f, hf, Fin.cases (by simpa [hb0] using hfx₀) (fun t' ↦ by
        rw [MistakeTree.queryAt_node_succ, MistakeTree.queryAt_node_succ]
        simpa [hb0] using hp t')⟩
    · obtain ⟨f, ⟨hf, hfx₀⟩, hp⟩ := hsRreal (fun k ↦ b k.succ)
      refine ⟨f, hf, Fin.cases (by simpa [hb0] using hfx₀) (fun t' ↦ by
        rw [MistakeTree.queryAt_node_succ, MistakeTree.queryAt_node_succ]
        simpa [hb0] using hp t')⟩

private lemma genTreeShatters_mono_set {X Y Z : Type*} {Pnode : Z → Prop}
    {Preal : (X → Y) → X → Z → Bool → Prop} {F G : Set (X → Y)} {d : ℕ} {x : MistakeTree X d}
    (h : GenTreeShatters Pnode Preal F x) (hsub : F ⊆ G) : GenTreeShatters Pnode Preal G x :=
  let ⟨s, hsP, hreal⟩ := h; ⟨s, hsP, fun b ↦ let ⟨f, hf, ht⟩ := hreal b; ⟨f, hsub hf, ht⟩⟩

private lemma genTreeDim_anti_depth {X Y Z : Type*} {Pnode : Z → Prop}
    {Preal : (X → Y) → X → Z → Bool → Prop} {F : Set (X → Y)} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : ∃ x : MistakeTree X d₂, GenTreeShatters Pnode Preal F x) :
    ∃ x : MistakeTree X d₁, GenTreeShatters Pnode Preal F x := by
  have hpred : ∀ k : ℕ, ∀ V : Set (X → Y),
      (∃ x : MistakeTree X (k + 1), GenTreeShatters Pnode Preal V x) →
      (∃ x : MistakeTree X k, GenTreeShatters Pnode Preal V x) := fun k V ⟨x, hx⟩ ↦ by
    cases x with | node x₀ left _ =>
      obtain ⟨_, _, hL, _⟩ := (genTreeShatters_node Pnode Preal V x₀ left _).mp hx
      exact ⟨left, genTreeShatters_mono_set hL fun _ hf ↦ hf.1⟩
  induction hd with | refl => exact h | @step m _ ih => exact ih (hpred m F h)

private lemma genTreeDim_succ_iff {X Y Z : Type*} (Pnode : Z → Prop)
    (Preal : (X → Y) → X → Z → Bool → Prop) (F : Set (X → Y)) (d : ℕ) :
    (∃ x : MistakeTree X (d + 1), GenTreeShatters Pnode Preal F x) ↔
      ∃ (x₀ : X) (s₀ : Z), Pnode s₀ ∧
        (∃ xL : MistakeTree X d, GenTreeShatters Pnode Preal {f ∈ F | Preal f x₀ s₀ false} xL) ∧
        (∃ xR : MistakeTree X d, GenTreeShatters Pnode Preal {f ∈ F | Preal f x₀ s₀ true} xR) := by
  constructor
  · rintro ⟨x, hx⟩; cases x with | node x₀ left right =>
      rw [genTreeShatters_node] at hx; obtain ⟨s₀, hs₀, hL, hR⟩ := hx
      exact ⟨x₀, s₀, hs₀, ⟨left, hL⟩, ⟨right, hR⟩⟩
  · rintro ⟨x₀, s₀, hs₀, ⟨left, hL⟩, ⟨right, hR⟩⟩
    exact ⟨.node x₀ left right,
      (genTreeShatters_node Pnode Preal F x₀ left right).mpr ⟨s₀, hs₀, hL, hR⟩⟩

end Helpers

/-! ### 1. Tree Relabeling and Causality -/

/-- Relabel all internal query nodes of a `ProbabilityTheory.MistakeTree` along `f : X → Y`. -/
def mapMistakeTree {X Y : Type*} (f : X → Y) : ∀ {d : ℕ}, MistakeTree X d → MistakeTree Y d
  | 0, .leaf => .leaf
  | _ + 1, .node x left right => .node (f x) (mapMistakeTree f left) (mapMistakeTree f right)

/-- Relabeling a leaf yields `.leaf`. -/
@[simp, grind =]
lemma mapMistakeTree_leaf {X Y : Type*} (f : X → Y) :
    mapMistakeTree f (MistakeTree.leaf : MistakeTree X 0) = .leaf := by rfl

/-- Relabeling an internal node maps its label and both subtrees. -/
@[simp, grind =]
lemma mapMistakeTree_node {X Y : Type*} (f : X → Y) {d : ℕ} (x : X)
    (left right : MistakeTree X d) :
    mapMistakeTree f (MistakeTree.node x left right) =
      .node (f x) (mapMistakeTree f left) (mapMistakeTree f right) := by rfl

/-- Querying `mapMistakeTree f T` applies `f` to `T.queryAt`. -/
@[simp, grind =]
lemma queryAt_mapMistakeTree {X Y : Type*} (f : X → Y) {d : ℕ}
    (T : MistakeTree X d) (b : Fin d → Bool) (i : Fin d) :
    (mapMistakeTree f T).queryAt b i = f (T.queryAt b i) := by
  induction T with
  | leaf => exact i.elim0
  | node x left right ihL ihR =>
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [mapMistakeTree_node, MistakeTree.queryAt_node_succ, MistakeTree.queryAt_node_succ]
    cases b 0 <;> simp [ihL, ihR]

/-- Causality of `MistakeTree.queryAt`: the node queried at depth `t` depends only on signs `< t`.
-/
lemma queryAt_eq_of_eq_lt {X : Type*} :
    ∀ {n : ℕ} (T : MistakeTree X n) {ε₁ ε₂ : Fin n → Bool} {t : Fin n},
      (∀ j : Fin n, j.1 < t.1 → ε₁ j = ε₂ j) → T.queryAt ε₁ t = T.queryAt ε₂ t
  | _ + 1, .node _ left right, ε₁, ε₂, t, hlt => by
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
    · simp
    · rw [MistakeTree.queryAt_node_succ, MistakeTree.queryAt_node_succ, hlt 0 (by simp)]
      exact queryAt_eq_of_eq_lt (if ε₂ 0 then right else left)
        fun s hs ↦ hlt s.succ (by simp [hs])

/-! ### 2. Sequential Gapped Dimensions and Tree Covering Numbers -/

section SeqDefs

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Sequential `α`-gapped shattering of a depth-`d` `MistakeTree X d` by `F ⊆ (X → Y)`:
there exists `s : MistakeTree (Y × Y) d` with `α ≤ dist (s.queryAt b t).2 (s.queryAt b t).1`
along every path `b : Fin d → Bool` and depth `t`, realizing every path in `F`. -/
def SeqGappedShatters (F : Set (X → Y)) (α : ℝ) {d : ℕ} (x : MistakeTree X d) : Prop :=
  ∃ s : MistakeTree (Y × Y) d,
    (∀ b : Fin d → Bool, ∀ t : Fin d, α ≤ dist (s.queryAt b t).2 (s.queryAt b t).1) ∧
    ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
      f (x.queryAt b t) = if b t then (s.queryAt b t).2 else (s.queryAt b t).1

/-- Definitional unfolding of `SeqGappedShatters`. -/
lemma seqGappedShatters_def (F : Set (X → Y)) (α : ℝ) {d : ℕ} (x : MistakeTree X d) :
    SeqGappedShatters F α x = (∃ s : MistakeTree (Y × Y) d,
      (∀ b : Fin d → Bool, ∀ t : Fin d, α ≤ dist (s.queryAt b t).2 (s.queryAt b t).1) ∧
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
        f (x.queryAt b t) = if b t then (s.queryAt b t).2 else (s.queryAt b t).1) := by rfl

/-- Equivalence characterization of `SeqGappedShatters`. -/
theorem seqGappedShatters_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} {x : MistakeTree X d} :
    SeqGappedShatters F α x ↔ ∃ s : MistakeTree (Y × Y) d,
      (∀ b : Fin d → Bool, ∀ t : Fin d, α ≤ dist (s.queryAt b t).2 (s.queryAt b t).1) ∧
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
        f (x.queryAt b t) = if b t then (s.queryAt b t).2 else (s.queryAt b t).1 := by rfl

private lemma seqGappedShatters_eq_gen (F : Set (X → Y)) (α : ℝ) {d : ℕ} (x : MistakeTree X d) :
    SeqGappedShatters F α x = GenTreeShatters (fun p : Y × Y ↦ α ≤ dist p.2 p.1)
      (fun f z p bt ↦ f z = if bt then p.2 else p.1) F x := rfl

/-- At `.leaf`, `SeqGappedShatters` holds iff `F` is nonempty. -/
@[simp, grind =]
theorem seqGappedShatters_leaf {F : Set (X → Y)} {α : ℝ} :
    SeqGappedShatters F α (MistakeTree.leaf : MistakeTree X 0) ↔ F.Nonempty := by
  rw [seqGappedShatters_eq_gen]; exact genTreeShatters_leaf _ _ F

/-- Recursive `.node` characterization of `SeqGappedShatters`. -/
@[simp, grind =]
theorem seqGappedShatters_node {F : Set (X → Y)} {α : ℝ} {d : ℕ} {x₀ : X}
    {left right : MistakeTree X d} :
    SeqGappedShatters F α (MistakeTree.node x₀ left right) ↔ ∃ s₀ : Y × Y, α ≤ dist s₀.2 s₀.1 ∧
      SeqGappedShatters {f ∈ F | f x₀ = s₀.1} α left ∧
      SeqGappedShatters {f ∈ F | f x₀ = s₀.2} α right := by
  simp only [seqGappedShatters_eq_gen]; rw [genTreeShatters_node]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Monotonicity of `SeqGappedShatters` in `F`. -/
theorem SeqGappedShatters.mono_set {F G : Set (X → Y)} (hsub : F ⊆ G) {α : ℝ} {d : ℕ}
    {x : MistakeTree X d} (h : SeqGappedShatters F α x) : SeqGappedShatters G α x := by
  rw [seqGappedShatters_eq_gen] at h ⊢; exact genTreeShatters_mono_set h hsub

/-- Nonemptiness of `F` from `SeqGappedShatters`. -/
theorem SeqGappedShatters.nonempty {F : Set (X → Y)} {α : ℝ} {d : ℕ} {x : MistakeTree X d}
    (h : SeqGappedShatters F α x) : F.Nonempty :=
  let ⟨_, _, hreal⟩ := h; let ⟨f, hf, _⟩ := hreal (fun _ ↦ false); ⟨f, hf⟩

/-- Existence of a sequentially `α`-gapped shattered depth-`d` tree in `F`. -/
def HasSeqGappedDimGe (F : Set (X → Y)) (α : ℝ) (d : ℕ) : Prop :=
  ∃ x : MistakeTree X d, SeqGappedShatters F α x

/-- Definitional unfolding of `HasSeqGappedDimGe`. -/
lemma hasSeqGappedDimGe_def (F : Set (X → Y)) (α : ℝ) (d : ℕ) :
    HasSeqGappedDimGe F α d = ∃ x : MistakeTree X d, SeqGappedShatters F α x := by rfl

/-- Equivalence characterization of `HasSeqGappedDimGe`. -/
theorem hasSeqGappedDimGe_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} :
    HasSeqGappedDimGe F α d ↔ ∃ x : MistakeTree X d, SeqGappedShatters F α x := by rfl

/-- At `d = 0`, `HasSeqGappedDimGe` holds iff `F` is nonempty. -/
@[simp, grind =]
theorem hasSeqGappedDimGe_zero_iff {F : Set (X → Y)} {α : ℝ} :
    HasSeqGappedDimGe F α 0 ↔ F.Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ hx.nonempty, fun hF ↦ ⟨.leaf, seqGappedShatters_leaf.mpr hF⟩⟩

/-- Recursive step `d + 1` characterization of `HasSeqGappedDimGe`. -/
lemma hasSeqGappedDimGe_succ_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} :
    HasSeqGappedDimGe F α (d + 1) ↔ ∃ (x₀ : X) (s₀ : Y × Y), α ≤ dist s₀.2 s₀.1 ∧
      HasSeqGappedDimGe {f ∈ F | f x₀ = s₀.1} α d ∧
      HasSeqGappedDimGe {f ∈ F | f x₀ = s₀.2} α d := by
  simp only [hasSeqGappedDimGe_def, seqGappedShatters_eq_gen]
  rw [genTreeDim_succ_iff]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- Monotonicity of `HasSeqGappedDimGe` in `F`. -/
theorem HasSeqGappedDimGe.mono_set {F G : Set (X → Y)} (hsub : F ⊆ G) {α : ℝ} {d : ℕ}
    (h : HasSeqGappedDimGe F α d) : HasSeqGappedDimGe G α d :=
  let ⟨x, hx⟩ := h; ⟨x, hx.mono_set hsub⟩

/-- Downward closure of `HasSeqGappedDimGe` in `d`. -/
theorem HasSeqGappedDimGe.anti_depth {F : Set (X → Y)} {α : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasSeqGappedDimGe F α d₂) : HasSeqGappedDimGe F α d₁ := by
  simp only [hasSeqGappedDimGe_def, seqGappedShatters_eq_gen] at h ⊢
  exact genTreeDim_anti_depth hd h

/-- Sequential `α`-gapped dimension `d_seq(F, α) ∈ ℕ∞`, the supremum of tree depths `d`
sequentially `α`-gapped shattered by `F`. -/
def seqGappedDim (F : Set (X → Y)) (α : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqGappedDimGe F α d }

/-- Definitional unfolding of `seqGappedDim`. -/
lemma seqGappedDim_def (F : Set (X → Y)) (α : ℝ) :
    seqGappedDim F α = sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqGappedDimGe F α d } := by rfl

/-- Shattering depth `d` gives `(d : ℕ∞) ≤ seqGappedDim F α`. -/
theorem HasSeqGappedDimGe.le_seqGappedDim {F : Set (X → Y)} {α : ℝ} {d : ℕ}
    (h : HasSeqGappedDimGe F α d) : (d : ℕ∞) ≤ seqGappedDim F α := le_sSup_seqDim h

/-- Upper bound `seqGappedDim F α ≤ d` iff depth `d + 1` is not shattered. -/
theorem seqGappedDim_le_nat_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} :
    seqGappedDim F α ≤ (d : ℕ∞) ↔ ¬ HasSeqGappedDimGe F α (d + 1) :=
  sSup_seqDim_le_nat_iff HasSeqGappedDimGe.anti_depth

/-- Lower bound `(d : ℕ∞) ≤ seqGappedDim F α` for `1 ≤ d`. -/
theorem natCast_le_seqGappedDim_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ seqGappedDim F α ↔ HasSeqGappedDimGe F α d :=
  natCast_le_sSup_seqDim_iff HasSeqGappedDimGe.anti_depth hd

/-- Monotonicity of `seqGappedDim` in `F`. -/
theorem seqGappedDim_mono_set {F G : Set (X → Y)} (hsub : F ⊆ G) (α : ℝ) :
    seqGappedDim F α ≤ seqGappedDim G α := sSup_seqDim_mono fun _ h ↦ h.mono_set hsub

/-- Sequential `ℓ_∞` `α`-cover `V : Finset (MistakeTree Y n)` of `F` on a depth-`n` tree `x`:
each `f ∈ F` and path `b` is matched within `dist ≤ α` at every depth `t` by some `v ∈ V`. -/
def IsSeqCover (F : Set (X → Y)) {n : ℕ} (x : MistakeTree X n) (α : ℝ)
    (V : Finset (MistakeTree Y n)) : Prop :=
  ∀ f ∈ F, ∀ b : Fin n → Bool, ∃ v ∈ V, ∀ t : Fin n,
    dist (f (x.queryAt b t)) (v.queryAt b t) ≤ α

/-- Definitional unfolding of `IsSeqCover`. -/
lemma isSeqCover_def (F : Set (X → Y)) {n : ℕ} (x : MistakeTree X n) (α : ℝ)
    (V : Finset (MistakeTree Y n)) :
    IsSeqCover F x α V = (∀ f ∈ F, ∀ b : Fin n → Bool, ∃ v ∈ V, ∀ t : Fin n,
      dist (f (x.queryAt b t)) (v.queryAt b t) ≤ α) := by rfl

/-- Equivalence characterization of `IsSeqCover`. -/
@[simp, grind =]
theorem isSeqCover_iff {F : Set (X → Y)} {n : ℕ} {x : MistakeTree X n} {α : ℝ}
    {V : Finset (MistakeTree Y n)} :
    IsSeqCover F x α V ↔ ∀ f ∈ F, ∀ b : Fin n → Bool, ∃ v ∈ V, ∀ t : Fin n,
      dist (f (x.queryAt b t)) (v.queryAt b t) ≤ α := by rfl

/-- Sequential `ℓ_∞` covering number `N_∞^seq(F, x, α) ∈ ℕ∞`, the minimum cardinality of a
finite sequential `α`-cover of `F` on `x`. -/
def seqCoveringNumber (F : Set (X → Y)) {n : ℕ} (x : MistakeTree X n) (α : ℝ) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ V : Finset (MistakeTree Y n), k = V.card ∧ IsSeqCover F x α V }

/-- Definitional unfolding of `seqCoveringNumber`. -/
lemma seqCoveringNumber_def (F : Set (X → Y)) {n : ℕ} (x : MistakeTree X n) (α : ℝ) :
    seqCoveringNumber F x α =
      sInf { k : ℕ∞ | ∃ V : Finset (MistakeTree Y n), k = V.card ∧ IsSeqCover F x α V } := by rfl

/-- Every finite tree cover bounds `seqCoveringNumber` above. -/
theorem seqCoveringNumber_le_card {F : Set (X → Y)} {n : ℕ} {x : MistakeTree X n} {α : ℝ}
    {V : Finset (MistakeTree Y n)} (hV : IsSeqCover F x α V) :
    seqCoveringNumber F x α ≤ V.card := sInf_le ⟨V, rfl, hV⟩

/-- The empty class has `seqCoveringNumber ∅ x α = 0`. -/
@[simp, grind =]
theorem seqCoveringNumber_empty {n : ℕ} (x : MistakeTree X n) (α : ℝ) :
    seqCoveringNumber (∅ : Set (X → Y)) x α = 0 :=
  le_antisymm (sInf_le ⟨∅, rfl, fun _ hf ↦ False.elim (notMem_empty _ hf)⟩) bot_le

/-- Real-valued sequential `(α, β)`-gapped shattering of a depth-`d` tree `x` by `F` with
respect to an arbitrary cost `c : ℝ → ℝ → ℝ`: there exists a witness tree
`s : MistakeTree (ℝ × ℝ) d` with all node entries in `[-1, 1]` and
`α ≤ c (s.queryAt b t).2 (s.queryAt b t).1`, such that every path `b` has some `f ∈ F`
satisfying `c (f (x.queryAt b t)) (if b t then (s.queryAt b t).2 else (s.queryAt b t).1) ≤ β`
for all `t`. -/
def SeqRealGappedShatters (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) {d : ℕ}
    (x : MistakeTree X d) : Prop :=
  ∃ s : MistakeTree (ℝ × ℝ) d,
    (∀ b : Fin d → Bool, ∀ t : Fin d,
      (s.queryAt b t).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (s.queryAt b t).2 ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ b : Fin d → Bool, ∀ t : Fin d, α ≤ c (s.queryAt b t).2 (s.queryAt b t).1) ∧
    ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
      c (f (x.queryAt b t)) (if b t then (s.queryAt b t).2 else (s.queryAt b t).1) ≤ β

/-- Definitional unfolding of `SeqRealGappedShatters`. -/
lemma seqRealGappedShatters_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) {d : ℕ}
    (x : MistakeTree X d) : SeqRealGappedShatters c F α β x = (∃ s : MistakeTree (ℝ × ℝ) d,
      (∀ b : Fin d → Bool, ∀ t : Fin d,
        (s.queryAt b t).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (s.queryAt b t).2 ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ b : Fin d → Bool, ∀ t : Fin d, α ≤ c (s.queryAt b t).2 (s.queryAt b t).1) ∧
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
        c (f (x.queryAt b t)) (if b t then (s.queryAt b t).2 else (s.queryAt b t).1) ≤ β) := by rfl

/-- Equivalence characterization of `SeqRealGappedShatters`. -/
theorem seqRealGappedShatters_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ}
    {x : MistakeTree X d} :
    SeqRealGappedShatters c F α β x ↔ ∃ s : MistakeTree (ℝ × ℝ) d,
      (∀ b : Fin d → Bool, ∀ t : Fin d,
        (s.queryAt b t).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (s.queryAt b t).2 ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ b : Fin d → Bool, ∀ t : Fin d, α ≤ c (s.queryAt b t).2 (s.queryAt b t).1) ∧
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
        c (f (x.queryAt b t)) (if b t then (s.queryAt b t).2 else (s.queryAt b t).1) ≤ β := by rfl

private lemma seqRealGappedShatters_iff_gen (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ)
    {d : ℕ} (x : MistakeTree X d) : SeqRealGappedShatters c F α β x ↔
      GenTreeShatters (fun p : ℝ × ℝ ↦ (p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) ∧
        α ≤ c p.2 p.1) (fun f z p bt ↦ c (f z) (if bt then p.2 else p.1) ≤ β) F x := by
  simp only [seqRealGappedShatters_def, GenTreeShatters]; simp_rw [forall_and, and_assoc]

/-- At `.leaf`, `SeqRealGappedShatters` holds iff `F` is nonempty. -/
@[simp, grind =]
theorem seqRealGappedShatters_leaf {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} :
    SeqRealGappedShatters c F α β (MistakeTree.leaf : MistakeTree X 0) ↔ F.Nonempty := by
  rw [seqRealGappedShatters_iff_gen]; exact genTreeShatters_leaf _ _ F

/-- Recursive `.node` characterization of `SeqRealGappedShatters`. -/
@[simp, grind =]
theorem seqRealGappedShatters_node {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ} {x₀ : X}
    {left right : MistakeTree X d} :
    SeqRealGappedShatters c F α β (MistakeTree.node x₀ left right) ↔
      ∃ s₀ : ℝ × ℝ, (s₀.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ s₀.2 ∈ Set.Icc (-1 : ℝ) 1) ∧ α ≤ c s₀.2 s₀.1 ∧
        SeqRealGappedShatters c {f ∈ F | c (f x₀) s₀.1 ≤ β} α β left ∧
        SeqRealGappedShatters c {f ∈ F | c (f x₀) s₀.2 ≤ β} α β right := by
  simp only [seqRealGappedShatters_iff_gen]; rw [genTreeShatters_node]
  simp only [Bool.false_eq_true, ↓reduceIte, and_assoc]

/-- Monotonicity of `SeqRealGappedShatters` in `F`. -/
theorem SeqRealGappedShatters.mono_set {c : ℝ → ℝ → ℝ} {F G : Set (X → ℝ)} (hsub : F ⊆ G)
    {α β : ℝ} {d : ℕ} {x : MistakeTree X d} (h : SeqRealGappedShatters c F α β x) :
    SeqRealGappedShatters c G α β x :=
  (seqRealGappedShatters_iff_gen c G α β x).mpr
    (genTreeShatters_mono_set ((seqRealGappedShatters_iff_gen c F α β x).mp h) hsub)

/-- Nonemptiness of `F` from `SeqRealGappedShatters`. -/
theorem SeqRealGappedShatters.nonempty {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ}
    {x : MistakeTree X d} (h : SeqRealGappedShatters c F α β x) : F.Nonempty :=
  let ⟨_, _, _, hreal⟩ := h; let ⟨f, hf, _⟩ := hreal (fun _ ↦ false); ⟨f, hf⟩

/-- Existence of a sequentially `(α, β)`-gapped shattered depth-`d` tree in `F`. -/
def HasSeqRealGappedDimGe (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) (d : ℕ) : Prop :=
  ∃ x : MistakeTree X d, SeqRealGappedShatters c F α β x

/-- Definitional unfolding of `HasSeqRealGappedDimGe`. -/
lemma hasSeqRealGappedDimGe_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) (d : ℕ) :
    HasSeqRealGappedDimGe c F α β d = ∃ x : MistakeTree X d, SeqRealGappedShatters c F α β x := by
  rfl

/-- Equivalence characterization of `HasSeqRealGappedDimGe`. -/
theorem hasSeqRealGappedDimGe_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ} :
    HasSeqRealGappedDimGe c F α β d ↔ ∃ x : MistakeTree X d, SeqRealGappedShatters c F α β x := by
  rfl

/-- At `d = 0`, `HasSeqRealGappedDimGe` holds iff `F` is nonempty. -/
@[simp, grind =]
theorem hasSeqRealGappedDimGe_zero_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} :
    HasSeqRealGappedDimGe c F α β 0 ↔ F.Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ hx.nonempty, fun hF ↦ ⟨.leaf, seqRealGappedShatters_leaf.mpr hF⟩⟩

/-- Recursive step `d + 1` characterization of `HasSeqRealGappedDimGe`. -/
lemma hasSeqRealGappedDimGe_succ_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ} :
    HasSeqRealGappedDimGe c F α β (d + 1) ↔ ∃ (x₀ : X) (s₀ : ℝ × ℝ),
      (s₀.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ s₀.2 ∈ Set.Icc (-1 : ℝ) 1) ∧ α ≤ c s₀.2 s₀.1 ∧
      HasSeqRealGappedDimGe c {f ∈ F | c (f x₀) s₀.1 ≤ β} α β d ∧
      HasSeqRealGappedDimGe c {f ∈ F | c (f x₀) s₀.2 ≤ β} α β d := by
  simp only [hasSeqRealGappedDimGe_def, seqRealGappedShatters_iff_gen]
  rw [genTreeDim_succ_iff]; simp only [Bool.false_eq_true, ↓reduceIte, and_assoc]

/-- Monotonicity of `HasSeqRealGappedDimGe` in `F`. -/
theorem HasSeqRealGappedDimGe.mono_set {c : ℝ → ℝ → ℝ} {F G : Set (X → ℝ)} (hsub : F ⊆ G)
    {α β : ℝ} {d : ℕ} (h : HasSeqRealGappedDimGe c F α β d) :
    HasSeqRealGappedDimGe c G α β d := let ⟨x, hx⟩ := h; ⟨x, hx.mono_set hsub⟩

/-- Downward closure of `HasSeqRealGappedDimGe` in `d`. -/
theorem HasSeqRealGappedDimGe.anti_depth {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : HasSeqRealGappedDimGe c F α β d₂) :
    HasSeqRealGappedDimGe c F α β d₁ := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := genTreeDim_anti_depth hd ⟨x, (seqRealGappedShatters_iff_gen c F α β x).mp hx⟩
  exact ⟨y, (seqRealGappedShatters_iff_gen c F α β y).mpr hy⟩

/-- Nonemptiness of `F` from `HasSeqRealGappedDimGe`. -/
theorem HasSeqRealGappedDimGe.nonempty {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ}
    (h : HasSeqRealGappedDimGe c F α β d) : F.Nonempty :=
  hasSeqRealGappedDimGe_zero_iff.mp (h.anti_depth (Nat.zero_le d))

/-- Sequential `(α, β)`-gapped scale-sensitive dimension `d_seq(F, α, β) ∈ ℕ∞` with respect to
cost `c : ℝ → ℝ → ℝ`, the supremum of depths `d` of `(α, β)`-gapped shattered trees. -/
def seqRealGappedDim (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqRealGappedDimGe c F α β d }

/-- Definitional unfolding of `seqRealGappedDim`. -/
lemma seqRealGappedDim_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) :
    seqRealGappedDim c F α β =
      sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqRealGappedDimGe c F α β d } := by rfl

/-- Shattering depth `d` gives `(d : ℕ∞) ≤ seqRealGappedDim c F α β`. -/
theorem HasSeqRealGappedDimGe.le_seqRealGappedDim {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)}
    {α β : ℝ} {d : ℕ} (h : HasSeqRealGappedDimGe c F α β d) :
    (d : ℕ∞) ≤ seqRealGappedDim c F α β := le_sSup_seqDim h

/-- Upper bound `seqRealGappedDim c F α β ≤ d` iff depth `d + 1` is not shattered. -/
theorem seqRealGappedDim_le_nat_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ} :
    seqRealGappedDim c F α β ≤ (d : ℕ∞) ↔ ¬ HasSeqRealGappedDimGe c F α β (d + 1) :=
  sSup_seqDim_le_nat_iff HasSeqRealGappedDimGe.anti_depth

/-- Lower bound `(d : ℕ∞) ≤ seqRealGappedDim c F α β` for `1 ≤ d`. -/
theorem natCast_le_seqRealGappedDim_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ}
    {d : ℕ} (hd : 1 ≤ d) : (d : ℕ∞) ≤ seqRealGappedDim c F α β ↔ HasSeqRealGappedDimGe c F α β d :=
  natCast_le_sSup_seqDim_iff HasSeqRealGappedDimGe.anti_depth hd

/-- Antitonicity of `seqRealGappedDim` in `α`. -/
theorem seqRealGappedDim_anti_alpha (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (β : ℝ) : seqRealGappedDim c F α₂ β ≤ seqRealGappedDim c F α₁ β :=
  sSup_seqDim_mono fun _ ⟨x, s, hI, hs, hr⟩ ↦
    ⟨x, s, hI, fun b t ↦ hα.trans (hs b t), hr⟩

/-- Monotonicity of `seqRealGappedDim` in `β`. -/
theorem seqRealGappedDim_mono_beta (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α : ℝ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) : seqRealGappedDim c F α β₁ ≤ seqRealGappedDim c F α β₂ :=
  sSup_seqDim_mono fun _ ⟨x, s, hI, hs, hr⟩ ↦
    ⟨x, s, hI, hs, fun b ↦ let ⟨f, hf, hb⟩ := hr b; ⟨f, hf, fun t ↦ (hb t).trans hβ⟩⟩

/-- Real-valued sequential `ℓ_∞` `α`-cover `V : Finset (MistakeTree ℝ n)` of `F` on a
depth-`n` tree `x` with respect to cost `c : ℝ → ℝ → ℝ`. -/
def IsSeqRealCover (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : MistakeTree X n) (α : ℝ)
    (V : Finset (MistakeTree ℝ n)) : Prop :=
  ∀ f ∈ F, ∀ b : Fin n → Bool, ∃ v ∈ V, ∀ t : Fin n,
    c (f (x.queryAt b t)) (v.queryAt b t) ≤ α

/-- Definitional unfolding of `IsSeqRealCover`. -/
lemma isSeqRealCover_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : MistakeTree X n)
    (α : ℝ) (V : Finset (MistakeTree ℝ n)) :
    IsSeqRealCover c F x α V = (∀ f ∈ F, ∀ b : Fin n → Bool, ∃ v ∈ V, ∀ t : Fin n,
      c (f (x.queryAt b t)) (v.queryAt b t) ≤ α) := by rfl

/-- Equivalence characterization of `IsSeqRealCover`. -/
@[simp, grind =]
theorem isSeqRealCover_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {n : ℕ} {x : MistakeTree X n}
    {α : ℝ} {V : Finset (MistakeTree ℝ n)} :
    IsSeqRealCover c F x α V ↔ ∀ f ∈ F, ∀ b : Fin n → Bool, ∃ v ∈ V, ∀ t : Fin n,
      c (f (x.queryAt b t)) (v.queryAt b t) ≤ α := by rfl

/-- Real-valued sequential `ℓ_∞` covering number `N_{c, ∞}^seq(F, x, α) ∈ ℕ∞` with respect
to cost `c : ℝ → ℝ → ℝ`. -/
def seqRealCoveringNumber (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : MistakeTree X n)
    (α : ℝ) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ V : Finset (MistakeTree ℝ n), k = V.card ∧ IsSeqRealCover c F x α V }

/-- Definitional unfolding of `seqRealCoveringNumber`. -/
lemma seqRealCoveringNumber_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : MistakeTree X n)
    (α : ℝ) : seqRealCoveringNumber c F x α =
      sInf { k : ℕ∞ | ∃ V : Finset (MistakeTree ℝ n), k = V.card ∧ IsSeqRealCover c F x α V } := by
  rfl

/-- Every finite real tree cover bounds `seqRealCoveringNumber` above. -/
theorem seqRealCoveringNumber_le_card {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {n : ℕ}
    {x : MistakeTree X n} {α : ℝ} {V : Finset (MistakeTree ℝ n)}
    (hV : IsSeqRealCover c F x α V) : seqRealCoveringNumber c F x α ≤ V.card := sInf_le ⟨V, rfl, hV⟩

/-- For `c(a, b) = |a - b|`, `seqRealCoveringNumber` agrees with `seqCoveringNumber`. -/
theorem seqRealCoveringNumber_dist_eq (F : Set (X → ℝ)) {n : ℕ} (x : MistakeTree X n) (α : ℝ) :
    seqRealCoveringNumber (fun a b ↦ |a - b|) F x α = seqCoveringNumber F x α := by
  simp only [seqRealCoveringNumber_def, seqCoveringNumber_def, isSeqRealCover_def,
    isSeqCover_def, Real.dist_eq]

/-- Antitonicity of `seqRealCoveringNumber` in `α`. -/
theorem seqRealCoveringNumber_anti_alpha (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ}
    (x : MistakeTree X n) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    seqRealCoveringNumber c F x α₂ ≤ seqRealCoveringNumber c F x α₁ :=
  le_sInf fun _ ⟨_, hV, hc⟩ ↦ hV ▸ seqRealCoveringNumber_le_card
    fun f hf b ↦ let ⟨v, hv, ht⟩ := hc f hf b; ⟨v, hv, fun t ↦ (ht t).trans hα⟩

/-! ### 3. Sequential Scale-Sensitive Dimension and `WeightedMistakeTree` Bridge -/

/-- Sequential `α`-fat shattering of a depth-`d` tree `x` by `F` via a witness tree
`v : MistakeTree ℝ d` with entries in `[-1, 1]`. -/
def SeqScaleShatters (F : Set (X → ℝ)) (α : ℝ) {d : ℕ} (x : MistakeTree X d) : Prop :=
  ∃ v : MistakeTree ℝ d,
    (∀ b : Fin d → Bool, ∀ t : Fin d, v.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
      α / 2 ≤ (if b t then (1 : ℝ) else -1) * (f (x.queryAt b t) - v.queryAt b t)

/-- Definitional unfolding of `SeqScaleShatters`. -/
lemma seqScaleShatters_def (F : Set (X → ℝ)) (α : ℝ) {d : ℕ} (x : MistakeTree X d) :
    SeqScaleShatters F α x = (∃ v : MistakeTree ℝ d,
      (∀ b : Fin d → Bool, ∀ t : Fin d, v.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
        α / 2 ≤ (if b t then (1 : ℝ) else -1) * (f (x.queryAt b t) - v.queryAt b t)) := by rfl

/-- Equivalence characterization of `SeqScaleShatters`. -/
theorem seqScaleShatters_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} {x : MistakeTree X d} :
    SeqScaleShatters F α x ↔ ∃ v : MistakeTree ℝ d,
      (∀ b : Fin d → Bool, ∀ t : Fin d, v.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ t : Fin d,
        α / 2 ≤ (if b t then (1 : ℝ) else -1) * (f (x.queryAt b t) - v.queryAt b t) := by rfl

private lemma seqScaleShatters_eq_gen (F : Set (X → ℝ)) (α : ℝ) {d : ℕ} (x : MistakeTree X d) :
    SeqScaleShatters F α x = GenTreeShatters (fun v : ℝ ↦ v ∈ Set.Icc (-1 : ℝ) 1)
      (fun f z v bt ↦ α / 2 ≤ (if bt then (1 : ℝ) else -1) * (f z - v)) F x := rfl

/-- At `.leaf`, `SeqScaleShatters` holds iff `F` is nonempty. -/
@[simp, grind =]
theorem seqScaleShatters_leaf {F : Set (X → ℝ)} {α : ℝ} :
    SeqScaleShatters F α (MistakeTree.leaf : MistakeTree X 0) ↔ F.Nonempty := by
  rw [seqScaleShatters_eq_gen]; exact genTreeShatters_leaf _ _ F

/-- Recursive `.node` characterization of `SeqScaleShatters`. -/
@[simp, grind =]
theorem seqScaleShatters_node {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} {x₀ : X}
    {left right : MistakeTree X d} :
    SeqScaleShatters F α (MistakeTree.node x₀ left right) ↔ ∃ v₀ ∈ Set.Icc (-1 : ℝ) 1,
      SeqScaleShatters {f ∈ F | α / 2 ≤ -(f x₀ - v₀)} α left ∧
      SeqScaleShatters {f ∈ F | α / 2 ≤ f x₀ - v₀} α right := by
  simp only [seqScaleShatters_eq_gen]; rw [genTreeShatters_node]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]

/-- Monotonicity of `SeqScaleShatters` in `F`. -/
theorem SeqScaleShatters.mono_set {F G : Set (X → ℝ)} (hsub : F ⊆ G) {α : ℝ} {d : ℕ}
    {x : MistakeTree X d} (h : SeqScaleShatters F α x) : SeqScaleShatters G α x := by
  rw [seqScaleShatters_eq_gen] at h ⊢; exact genTreeShatters_mono_set h hsub

/-- Existence of a sequentially `α`-fat shattered depth-`d` tree in `F`. -/
def HasSeqScaleDimGe (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) : Prop :=
  ∃ x : MistakeTree X d, SeqScaleShatters F α x

/-- Definitional unfolding of `HasSeqScaleDimGe`. -/
lemma hasSeqScaleDimGe_def (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) :
    HasSeqScaleDimGe F α d = ∃ x : MistakeTree X d, SeqScaleShatters F α x := by rfl

/-- Equivalence characterization of `HasSeqScaleDimGe`. -/
theorem hasSeqScaleDimGe_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    HasSeqScaleDimGe F α d ↔ ∃ x : MistakeTree X d, SeqScaleShatters F α x := by rfl

/-- At `d = 0`, `HasSeqScaleDimGe` holds iff `F` is nonempty. -/
@[simp, grind =]
theorem hasSeqScaleDimGe_zero_iff {F : Set (X → ℝ)} {α : ℝ} :
    HasSeqScaleDimGe F α 0 ↔ F.Nonempty :=
  ⟨fun ⟨_, _, _, hr⟩ ↦ let ⟨f, hf, _⟩ := hr (fun _ ↦ false); ⟨f, hf⟩,
   fun hF ↦ ⟨.leaf, seqScaleShatters_leaf.mpr hF⟩⟩

/-- Recursive step `d + 1` characterization of `HasSeqScaleDimGe`. -/
lemma hasSeqScaleDimGe_succ_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    HasSeqScaleDimGe F α (d + 1) ↔ ∃ (x₀ : X) (v₀ : ℝ), v₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
      HasSeqScaleDimGe {f ∈ F | α / 2 ≤ -(f x₀ - v₀)} α d ∧
      HasSeqScaleDimGe {f ∈ F | α / 2 ≤ f x₀ - v₀} α d := by
  simp only [hasSeqScaleDimGe_def, seqScaleShatters_eq_gen]
  rw [genTreeDim_succ_iff]; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]

/-- Monotonicity of `HasSeqScaleDimGe` in `F`. -/
theorem HasSeqScaleDimGe.mono_set {F G : Set (X → ℝ)} (hsub : F ⊆ G) {α : ℝ} {d : ℕ}
    (h : HasSeqScaleDimGe F α d) : HasSeqScaleDimGe G α d := let ⟨x, hx⟩ := h; ⟨x, hx.mono_set hsub⟩

/-- Downward closure of `HasSeqScaleDimGe` in `d`. -/
theorem HasSeqScaleDimGe.anti_depth {F : Set (X → ℝ)} {α : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasSeqScaleDimGe F α d₂) : HasSeqScaleDimGe F α d₁ := by
  simp only [hasSeqScaleDimGe_def, seqScaleShatters_eq_gen] at h ⊢
  exact genTreeDim_anti_depth hd h

/-- Equivalence between `HasSeqScaleDimGe` and `ProbabilityTheory.HasWeightedLittlestoneDimGe`
for `[-1, 1]`-valued classes at scale `α ≥ 0`. -/
theorem hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α : ℝ} (hα : 0 ≤ α) (d : ℕ) :
    HasSeqScaleDimGe F α d ↔ HasWeightedLittlestoneDimGe F α d := by
  induction d generalizing F with
  | zero => rw [hasSeqScaleDimGe_zero_iff, hasWeightedLittlestoneDimGe_zero_iff]
  | succ k ih =>
    rw [hasSeqScaleDimGe_succ_iff, hasWeightedLittlestoneDimGe_succ_iff]
    constructor
    · rintro ⟨x₀, v₀, _, hL, hR⟩
      refine ⟨x₀, v₀, ?_, ?_⟩
      · refine (ih (F := {f ∈ F | v₀ + α / 2 ≤ f x₀})
            (fun f hf z ↦ hF f (Set.mem_sep_iff.mp hf).1 z)).mp (hR.mono_set fun f hf ↦ ?_)
        obtain ⟨hfF, hge⟩ := Set.mem_sep_iff.mp hf
        exact Set.mem_sep_iff.mpr ⟨hfF, by linarith⟩
      · refine (ih (F := {f ∈ F | f x₀ ≤ v₀ - α / 2})
            (fun f hf z ↦ hF f (Set.mem_sep_iff.mp hf).1 z)).mp (hL.mono_set fun f hf ↦ ?_)
        obtain ⟨hfF, hge⟩ := Set.mem_sep_iff.mp hf
        exact Set.mem_sep_iff.mpr ⟨hfF, by linarith⟩
    · rintro ⟨x₀, w, hpos, hneg⟩
      obtain ⟨f₁, hf₁⟩ := hpos.nonempty; obtain ⟨hf₁F, hfx₁⟩ := Set.mem_sep_iff.mp hf₁
      obtain ⟨f₂, hf₂⟩ := hneg.nonempty; obtain ⟨hf₂F, hfx₂⟩ := Set.mem_sep_iff.mp hf₂
      have hw : w ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hα, hfx₂, (hF f₂ hf₂F x₀).1], by linarith [hα, hfx₁, (hF f₁ hf₁F x₀).2]⟩
      refine ⟨x₀, w, hw, ?_, ?_⟩
      · refine ((ih (F := {f ∈ F | f x₀ ≤ w - α / 2})
            (fun f hf z ↦ hF f (Set.mem_sep_iff.mp hf).1 z)).mpr hneg).mono_set fun f hf ↦ ?_
        obtain ⟨hfF, hle⟩ := Set.mem_sep_iff.mp hf
        exact Set.mem_sep_iff.mpr ⟨hfF, by linarith⟩
      · refine ((ih (F := {f ∈ F | w + α / 2 ≤ f x₀})
            (fun f hf z ↦ hF f (Set.mem_sep_iff.mp hf).1 z)).mpr hpos).mono_set fun f hf ↦ ?_
        obtain ⟨hfF, hge⟩ := Set.mem_sep_iff.mp hf
        exact Set.mem_sep_iff.mpr ⟨hfF, by linarith⟩

/-- Sequential scale-sensitive (fat-shattering) dimension `sfat(F, α) ∈ ℕ∞`. -/
def seqScaleSensitiveDim (F : Set (X → ℝ)) (α : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqScaleDimGe F α d }

/-- Definitional unfolding of `seqScaleSensitiveDim`. -/
lemma seqScaleSensitiveDim_def (F : Set (X → ℝ)) (α : ℝ) :
    seqScaleSensitiveDim F α = sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasSeqScaleDimGe F α d } := by rfl

/-- Shattering depth `d` gives `(d : ℕ∞) ≤ seqScaleSensitiveDim F α`. -/
theorem HasSeqScaleDimGe.le_seqScaleSensitiveDim {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (h : HasSeqScaleDimGe F α d) : (d : ℕ∞) ≤ seqScaleSensitiveDim F α := le_sSup_seqDim h

/-- Upper bound `seqScaleSensitiveDim F α ≤ d` iff depth `d + 1` is not shattered. -/
theorem seqScaleSensitiveDim_le_nat_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    seqScaleSensitiveDim F α ≤ (d : ℕ∞) ↔ ¬ HasSeqScaleDimGe F α (d + 1) :=
  sSup_seqDim_le_nat_iff HasSeqScaleDimGe.anti_depth

/-- Lower bound `(d : ℕ∞) ≤ seqScaleSensitiveDim F α` for `1 ≤ d`. -/
theorem natCast_le_seqScaleSensitiveDim_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ seqScaleSensitiveDim F α ↔ HasSeqScaleDimGe F α d :=
  natCast_le_sSup_seqDim_iff HasSeqScaleDimGe.anti_depth hd

end SeqDefs

end Papers.arxiv_2509_20618
