module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilai Liu, Yuxuan Tian, Xiangyuan Wang,
   Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie, "ResidualSketch: Enhancing Layer Efficiency and
   Error Reduction in Hierarchical Heavy Hitter Detection with ResNet Innovations",
   arXiv:2505.12445, https://arxiv.org/abs/2505.12445. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.CountMin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hierarchical Heavy Hitter (HHH) Definitions and Bottom-Up Detection

This module formalizes Section 2.1 (Problem Definition, Definitions 1 and 2,
`main.tex:318-365`) and the bottom-up HHH detection procedure of Section 3.1
(`main.tex:514-532`) of `arXiv:2505.12445` (*ResidualSketch*).

## Main definitions

* `Papers.arxiv_2505_12445.Prefix`: 1D hierarchical prefix of depth `d` at layer
  `l ∈ {0, ..., d}` (prefix length `d - l`), covering 1D-bit (`α = Bool`, `d = 32`) and
  1D-byte (`α = Fin 256`, `d = 4`) IP hierarchies.
* `Papers.arxiv_2505_12445.Prefix2D`: 2D hierarchical prefix pair `(p₁, p₂)` with
  `(d + 1)²` layer pairs and `2d + 1` aggregate layers (Figure 2, `main.tex:336`).
* `Papers.arxiv_2505_12445.IsDescendant`, `Papers.arxiv_2505_12445.IsStrictDescendant`:
  prefix generalization relations `p ⪯ q` and `p ≺ q`.
* `Papers.arxiv_2505_12445.prefixFreq`, `Papers.arxiv_2505_12445.condCount`:
  aggregated prefix frequency `V_p` and conditional count `C_{p | P}`.
* `Papers.arxiv_2505_12445.IsHeavyHitter`: Definition 1 (`def:first`, `main.tex:324-327`).
* `Papers.arxiv_2505_12445.hhhSet`, `Papers.arxiv_2505_12445.hhhTarget`:
  Definition 2 (`def:two`, `main.tex:357-365`) constructing `HHH_l` and `HHH_d`.
* `Papers.arxiv_2505_12445.bottomUpBuckets`, `Papers.arxiv_2505_12445.bottomUpDetect`:
  bottom-up bucket-merging HHH detection (`main.tex:514-532`).

## Main results

* `Papers.arxiv_2505_12445.prefix2D_layer_counts`: 2D hierarchy has `(d + 1)²` layer pairs and
  `2d + 1` aggregate layers (Figure 2, `main.tex:336`).
* `Papers.arxiv_2505_12445.prefixFreq_fullPrefix`: at layer 0, `prefixFreq` coincides with
  `Cslib.DataStructure.CountMin.frequency`.
* `Papers.arxiv_2505_12445.prefixFreq_apex`: at apex layer `d`, `prefixFreq` coincides with
  `Cslib.DataStructure.CountMin.mass`.
* `Papers.arxiv_2505_12445.hhhTarget_card_le`: in a 1D hierarchy with `0 < mass s`,
  `|HHH_d| · θ ≤ 1`.
* `Papers.arxiv_2505_12445.bottomUpDetect_eq_hhhTarget`: exact equivalence between the
  bottom-up bucket-merging detection algorithm and Definition 2.
-/

public section

namespace Papers.arxiv_2505_12445

open Cslib.DataStructure.CountMin

/-- A 1D hierarchical prefix of depth `d` over alphabet `α` (`main.tex:342`).
Layer `0` corresponds to fully specified flows (prefix length `d`), and layer `d` corresponds
to the fully generalized apex `*` (prefix length `0`). -/
@[ext]
public structure Prefix (α : Type*) (d : ℕ) where
  /-- Layer index `l ∈ {0, ..., d}`, inversely related to prefix length `d - l`. -/
  layer : Fin (d + 1)
  /-- The `d - l` leading symbols determining the prefix. -/
  bits : Fin (d - layer.val) → α

/-- Prefix length `p = d - l` corresponding to layer `l` (`main.tex:342, 626`). -/
@[expose]
public def Prefix.prefixLen {α : Type*} {d : ℕ} (p : Prefix α d) : ℕ :=
  d - p.layer.val

/-- Equivalence between `Prefix α d` and the dependent pair `Σ l : Fin (d + 1), Fin (d - l) → α`. -/
@[expose]
public def Prefix.equivSigma (α : Type*) (d : ℕ) :
    Prefix α d ≃ (l : Fin (d + 1)) × (Fin (d - l.val) → α) where
  toFun p := ⟨p.layer, p.bits⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance Prefix.instDecidableEq {α : Type*} {d : ℕ} [DecidableEq α] :
    DecidableEq (Prefix α d) :=
  fun p q => decidable_of_iff (Prefix.equivSigma α d p = Prefix.equivSigma α d q)
    (Prefix.equivSigma α d).injective.eq_iff

public instance Prefix.instFintype {α : Type*} {d : ℕ} [Fintype α] :
    Fintype (Prefix α d) :=
  Fintype.ofEquiv _ (Prefix.equivSigma α d).symm

/-- Truncate a fully specified flow key `f : Fin d → α` to layer `l` (prefix length `d - l`),
modeling `f & mask[l]` (`main.tex:342, 504`). -/
@[expose]
public def truncate {α : Type*} {d : ℕ} (l : Fin (d + 1)) (f : Fin d → α) : Prefix α d where
  layer := l
  bits := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d l.val)⟩

/-- Embed a fully specified flow key `f : Fin d → α` at base layer `0`. -/
@[expose]
public def fullPrefix {α : Type*} {d : ℕ} (f : Fin d → α) : Prefix α d :=
  truncate ⟨0, Nat.zero_lt_succ d⟩ f

/-- The fully generalized apex prefix `*` at layer `d` (prefix length `0`). -/
@[expose]
public def apexPrefix (α : Type*) (d : ℕ) : Prefix α d where
  layer := ⟨d, Nat.lt_succ_self d⟩
  bits := fun i => absurd i.isLt (by simp)

@[simp]
public theorem truncate_layer {α : Type*} {d : ℕ} (l : Fin (d + 1)) (f : Fin d → α) :
    (truncate l f).layer = l := rfl

@[simp]
public theorem fullPrefix_layer {α : Type*} {d : ℕ} (f : Fin d → α) :
    (fullPrefix f).layer = ⟨0, Nat.zero_lt_succ d⟩ := rfl

@[simp]
public theorem apexPrefix_layer (α : Type*) (d : ℕ) :
    (apexPrefix α d).layer = ⟨d, Nat.lt_succ_self d⟩ := rfl

/-- `p` is a descendant of `q` (`p ⪯ q`, equivalently `q` generalizes `p` or is a prefix of `p`)
(`main.tex:342`). -/
@[expose]
public def IsDescendant {α : Type*} {d : ℕ} (p q : Prefix α d) : Prop :=
  ∃ h : p.layer.val ≤ q.layer.val,
    ∀ (i : Fin (d - q.layer.val)),
      p.bits ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le_sub_left h d)⟩ = q.bits i

/-- Strict descendant relation `p ≺ q` (`p ⪯ q` with `p.layer < q.layer`). -/
@[expose]
public def IsStrictDescendant {α : Type*} {d : ℕ} (p q : Prefix α d) : Prop :=
  IsDescendant p q ∧ p.layer.val < q.layer.val

public instance instDecidableIsDescendant {α : Type*} {d : ℕ} [DecidableEq α]
    (p q : Prefix α d) : Decidable (IsDescendant p q) := by
  by_cases h : p.layer.val ≤ q.layer.val
  · exact decidable_of_iff
      (∀ i : Fin (d - q.layer.val),
        p.bits ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le_sub_left h d)⟩ = q.bits i)
      ⟨fun hbits => ⟨h, hbits⟩, fun ⟨_, hbits⟩ => hbits⟩
  · exact isFalse (fun ⟨hle, _⟩ => h hle)

public instance instDecidableIsStrictDescendant {α : Type*} {d : ℕ} [DecidableEq α]
    (p q : Prefix α d) : Decidable (IsStrictDescendant p q) :=
  inferInstanceAs (Decidable (IsDescendant p q ∧ p.layer.val < q.layer.val))

/-- Reflexivity of prefix generalization. -/
public theorem isDescendant_refl {α : Type*} {d : ℕ} (p : Prefix α d) :
    IsDescendant p p :=
  ⟨le_rfl, fun _ => rfl⟩

/-- Antisymmetry of prefix generalization. -/
public theorem isDescendant_antisymm {α : Type*} {d : ℕ} {p q : Prefix α d}
    (hpq : IsDescendant p q) (hqp : IsDescendant q p) : p = q := by
  have hl : p.layer = q.layer := Fin.ext (le_antisymm hpq.1 hqp.1)
  cases p with
  | mk lp bp =>
    cases q with
    | mk lq bq =>
      simp only at hl
      subst hl
      congr
      funext i
      exact hpq.2 i

/-- Transitivity of prefix generalization. -/
public theorem isDescendant_trans {α : Type*} {d : ℕ} {p q r : Prefix α d}
    (hpq : IsDescendant p q) (hqr : IsDescendant q r) : IsDescendant p r :=
  ⟨le_trans hpq.1 hqr.1, fun i => by
    have h1 := hpq.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le_sub_left hqr.1 d)⟩
    have h2 := hqr.2 i
    exact h1.trans h2⟩

/-- Every prefix is a descendant of the apex prefix `*`. -/
public theorem isDescendant_apex {α : Type*} {d : ℕ} (p : Prefix α d) :
    IsDescendant p (apexPrefix α d) :=
  ⟨Nat.le_of_lt_succ p.layer.isLt, fun i => absurd i.isLt (by simp)⟩

/-- A full key `f` descends from `truncate l f` for every layer `l`. -/
public theorem isDescendant_truncate {α : Type*} {d : ℕ} (l : Fin (d + 1)) (f : Fin d → α) :
    IsDescendant (fullPrefix f) (truncate l f) :=
  ⟨Nat.zero_le _, fun _ => rfl⟩

/-- `fullPrefix f ⪯ truncate l g` iff `f` and `g` agree on the first `d - l` coordinates. -/
public theorem isDescendant_fullPrefix_truncate_iff {α : Type*} {d : ℕ}
    (l : Fin (d + 1)) (f g : Fin d → α) :
    IsDescendant (fullPrefix f) (truncate l g) ↔
      ∀ (i : Fin (d - l.val)),
        f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d l.val)⟩ =
          g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d l.val)⟩ :=
  ⟨fun h i => h.2 i, fun h => ⟨Nat.zero_le _, h⟩⟩

/-- Truncation characterizes descendants of a full flow key: `fullPrefix f ⪯ p` iff
`truncate p.layer f = p`. -/
public theorem isDescendant_fullPrefix_iff {α : Type*} {d : ℕ}
    (f : Fin d → α) (p : Prefix α d) :
    IsDescendant (fullPrefix f) p ↔ truncate p.layer f = p := by
  constructor
  · intro h
    cases p with
    | mk lp bp =>
      dsimp only [truncate]
      congr
      funext i
      exact h.2 i
  · intro h
    rw [← h]
    exact isDescendant_truncate p.layer f

/-- At layer `0`, `fullPrefix f ⪯ fullPrefix e` iff `f = e`. -/
public theorem isDescendant_fullPrefix_fullPrefix_iff {α : Type*} {d : ℕ}
    (f e : Fin d → α) :
    IsDescendant (fullPrefix f) (fullPrefix e) ↔ f = e := by
  constructor
  · intro h
    funext i
    exact h.2 ⟨i.val, by simp [fullPrefix, truncate]⟩
  · intro h
    subst h
    exact isDescendant_refl _

/-- Tree property of 1D prefixes: if two prefixes `p` and `q` share a common descendant `r`
and `p.layer ≤ q.layer`, then `p ⪯ q`. -/
public theorem isDescendant_of_common_descendant {α : Type*} {d : ℕ} {r p q : Prefix α d}
    (hrp : IsDescendant r p) (hrq : IsDescendant r q) (hle : p.layer.val ≤ q.layer.val) :
    IsDescendant p q := by
  refine ⟨hle, fun i => ?_⟩
  have h1 := hrp.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le_sub_left hle d)⟩
  have h2 := hrq.2 i
  exact h1.symm.trans h2

/-- Equality of same-layer prefixes sharing a common descendant. -/
public theorem eq_of_common_descendant_same_layer {α : Type*} {d : ℕ} {r p q : Prefix α d}
    (hrp : IsDescendant r p) (hrq : IsDescendant r q) (heq : p.layer = q.layer) :
    p = q :=
  isDescendant_antisymm
    (isDescendant_of_common_descendant hrp hrq (le_of_eq (congrArg Fin.val heq)))
    (isDescendant_of_common_descendant hrq hrp (le_of_eq (congrArg Fin.val heq.symm)))

/-- Lifting a prefix `p` to an ancestor layer `l ≥ p.layer`. -/
@[expose]
public def Prefix.lift {α : Type*} {d : ℕ} (p : Prefix α d) (l : Fin (d + 1))
    (hl : p.layer.val ≤ l.val) : Prefix α d where
  layer := l
  bits := fun i => p.bits ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le_sub_left hl d)⟩

@[simp]
public theorem Prefix.lift_layer {α : Type*} {d : ℕ} (p : Prefix α d) (l : Fin (d + 1))
    (hl : p.layer.val ≤ l.val) : (p.lift l hl).layer = l := rfl

/-- `p` is always a descendant of `p.lift l hl`. -/
public theorem Prefix.isDescendant_lift {α : Type*} {d : ℕ} (p : Prefix α d) (l : Fin (d + 1))
    (hl : p.layer.val ≤ l.val) : IsDescendant p (p.lift l hl) :=
  ⟨hl, fun _ => rfl⟩

/-- Lifting `truncate l₁ f` to layer `l₂ ≥ l₁` equals `truncate l₂ f`. -/
public theorem truncate_lift {α : Type*} {d : ℕ} (f : Fin d → α) (l₁ l₂ : Fin (d + 1))
    (hl : l₁.val ≤ l₂.val) :
    (truncate l₁ f).lift l₂ hl = truncate l₂ f := by
  ext
  · rfl
  · simp [Prefix.lift, truncate]

/-- For `l ≤ q.layer`, `truncate l f ⪯ q` iff `fullPrefix f ⪯ q`. -/
public theorem isDescendant_truncate_iff {α : Type*} {d : ℕ}
    (f : Fin d → α) (l : Fin (d + 1)) (q : Prefix α d) (hl : l.val ≤ q.layer.val) :
    IsDescendant (truncate l f) q ↔ IsDescendant (fullPrefix f) q := by
  constructor
  · intro h
    exact isDescendant_trans (isDescendant_truncate l f) h
  · intro h
    exact isDescendant_of_common_descendant (isDescendant_truncate l f) h hl

/-- Parent of a prefix `p` with `p.layer < d` (dropping the last symbol to move from layer `l`
to layer `l + 1`). -/
@[expose]
public def Prefix.parent {α : Type*} {d : ℕ} (p : Prefix α d) (hp : p.layer.val < d) :
    Prefix α d :=
  p.lift ⟨p.layer.val + 1, by omega⟩ (Nat.le_succ _)

/-- A 2D hierarchical prefix pair `(src, dst)` (`main.tex:329, 336`). -/
@[ext]
public structure Prefix2D (α : Type*) (d : ℕ) where
  /-- First dimension prefix (e.g., source IP prefix). -/
  fst : Prefix α d
  /-- Second dimension prefix (e.g., destination IP prefix). -/
  snd : Prefix α d

/-- Aggregate layer of a 2D prefix, ranging from `0` to `2d` (`2d + 1` layers, `main.tex:336`). -/
@[expose]
public def Prefix2D.layer {α : Type*} {d : ℕ} (p : Prefix2D α d) : Fin (2 * d + 1) :=
  ⟨p.fst.layer.val + p.snd.layer.val, by
    have h1 := p.fst.layer.isLt
    have h2 := p.snd.layer.isLt
    omega⟩

/-- 2D generalization relation: `(p₁, p₂) ⪯ (q₁, q₂) ↔ p₁ ⪯ q₁ ∧ p₂ ⪯ q₂`. -/
@[expose]
public def IsDescendant2D {α : Type*} {d : ℕ} (p q : Prefix2D α d) : Prop :=
  IsDescendant p.fst q.fst ∧ IsDescendant p.snd q.snd

/-- Reflexivity of 2D prefix generalization. -/
public theorem isDescendant2D_refl {α : Type*} {d : ℕ} (p : Prefix2D α d) :
    IsDescendant2D p p :=
  ⟨isDescendant_refl p.fst, isDescendant_refl p.snd⟩

/-- Antisymmetry of 2D prefix generalization. -/
public theorem isDescendant2D_antisymm {α : Type*} {d : ℕ} {p q : Prefix2D α d}
    (hpq : IsDescendant2D p q) (hqp : IsDescendant2D q p) : p = q := by
  ext : 1
  · exact isDescendant_antisymm hpq.1 hqp.1
  · exact isDescendant_antisymm hpq.2 hqp.2

/-- Transitivity of 2D prefix generalization. -/
public theorem isDescendant2D_trans {α : Type*} {d : ℕ} {p q r : Prefix2D α d}
    (hpq : IsDescendant2D p q) (hqr : IsDescendant2D q r) : IsDescendant2D p r :=
  ⟨isDescendant_trans hpq.1 hqr.1, isDescendant_trans hpq.2 hqr.2⟩

/-- The 2D hierarchy has `(d + 1)²` layer-index pairs and `2d + 1` aggregate layers
(Figure 2 caption, `main.tex:336`). -/
public theorem prefix2D_layer_counts (d : ℕ) :
    Fintype.card (Fin (d + 1) × Fin (d + 1)) = (d + 1) ^ 2 ∧
      Fintype.card (Fin (2 * d + 1)) = 2 * d + 1 := by
  simp [sq]

section StreamFrequencies

variable {α : Type*} {d : ℕ} [DecidableEq α]

/-- Aggregated frequency `V_p` of a prefix `p` in a finite data stream `s` (`main.tex:322, 355`). -/
@[expose]
public def prefixFreq (s : List ((Fin d → α) × ℕ)) (p : Prefix α d) : ℕ :=
  match s with
  | [] => 0
  | u :: rest =>
    (if IsDescendant (fullPrefix u.1) p then u.2 else 0) + prefixFreq rest p

@[simp]
public theorem prefixFreq_nil (p : Prefix α d) :
    prefixFreq ([] : List ((Fin d → α) × ℕ)) p = 0 := rfl

@[simp]
public theorem prefixFreq_cons (u : (Fin d → α) × ℕ) (s : List ((Fin d → α) × ℕ))
    (p : Prefix α d) :
    prefixFreq (u :: s) p =
      (if IsDescendant (fullPrefix u.1) p then u.2 else 0) + prefixFreq s p := rfl

/-- Prefix frequency is additive under stream concatenation. -/
public theorem prefixFreq_append (s t : List ((Fin d → α) × ℕ)) (p : Prefix α d) :
    prefixFreq (s ++ t) p = prefixFreq s p + prefixFreq t p := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp [prefixFreq_cons, ih, Nat.add_assoc]

/-- At layer `0`, `prefixFreq` coincides with `Cslib.DataStructure.CountMin.frequency`. -/
public theorem prefixFreq_fullPrefix (s : List ((Fin d → α) × ℕ)) (e : Fin d → α) :
    prefixFreq s (fullPrefix e) = frequency s e := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp [prefixFreq_cons, frequency_cons, isDescendant_fullPrefix_fullPrefix_iff, ih]

/-- At apex layer `d`, `prefixFreq` coincides with `Cslib.DataStructure.CountMin.mass`. -/
public theorem prefixFreq_apex (s : List ((Fin d → α) × ℕ)) :
    prefixFreq s (apexPrefix α d) = mass s := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp [prefixFreq_cons, mass_cons, isDescendant_apex, ih]

/-- Prefix frequency is bounded above by the total stream mass `N`. -/
public theorem prefixFreq_le_mass (s : List ((Fin d → α) × ℕ)) (p : Prefix α d) :
    prefixFreq s p ≤ mass s := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [prefixFreq_cons, mass_cons]
    split_ifs <;> omega

/-- Definition 1 (`def:first`, `main.tex:324-327`): Heavy Hitter (HH).
A prefix `p` is a heavy hitter at threshold `θ` on stream `s` if its frequency satisfies
`v_p ≥ θ · N`, where `N = mass s`. -/
public def IsHeavyHitter (s : List ((Fin d → α) × ℕ)) (θ : ℝ) (p : Prefix α d) : Prop :=
  θ * (mass s : ℝ) ≤ (prefixFreq s p : ℝ)

/-- Definition 1 specialized to fully specified flows (`main.tex:326`). -/
public theorem isHeavyHitter_fullPrefix_iff (s : List ((Fin d → α) × ℕ)) (θ : ℝ)
    (e : Fin d → α) :
    IsHeavyHitter s θ (fullPrefix e) ↔ θ * (mass s : ℝ) ≤ (frequency s e : ℝ) := by
  rw [IsHeavyHitter, prefixFreq_fullPrefix]

/-- Conditional count `C_{p | P}` (`main.tex:355`): total weight of stream arrivals descending
from `p` that are not already covered by any strict descendant `q ∈ P` of `p`. -/
@[expose]
public def condCount (s : List ((Fin d → α) × ℕ)) (P : Finset (Prefix α d))
    (p : Prefix α d) : ℕ :=
  match s with
  | [] => 0
  | u :: rest =>
    (if IsDescendant (fullPrefix u.1) p ∧
        ∀ q ∈ P, IsStrictDescendant q p → ¬ IsDescendant (fullPrefix u.1) q
      then u.2 else 0) + condCount rest P p

@[simp]
public theorem condCount_nil (P : Finset (Prefix α d)) (p : Prefix α d) :
    condCount ([] : List ((Fin d → α) × ℕ)) P p = 0 := rfl

@[simp]
public theorem condCount_cons (u : (Fin d → α) × ℕ) (s : List ((Fin d → α) × ℕ))
    (P : Finset (Prefix α d)) (p : Prefix α d) :
    condCount (u :: s) P p =
      (if IsDescendant (fullPrefix u.1) p ∧
          ∀ q ∈ P, IsStrictDescendant q p → ¬ IsDescendant (fullPrefix u.1) q
        then u.2 else 0) + condCount s P p := rfl

/-- Conditional count with an empty discount set equals `prefixFreq`. -/
public theorem condCount_empty (s : List ((Fin d → α) × ℕ)) (p : Prefix α d) :
    condCount s ∅ p = prefixFreq s p := by
  induction s with
  | nil => simp
  | cons u s ih => simp [ih]

/-- Conditional count is bounded above by `prefixFreq`. -/
public theorem condCount_le_prefixFreq (s : List ((Fin d → α) × ℕ)) (P : Finset (Prefix α d))
    (p : Prefix α d) :
    condCount s P p ≤ prefixFreq s p := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [condCount_cons, prefixFreq_cons]
    split_ifs with h1 h2
    · omega
    · exact absurd h1.1 h2
    · omega
    · omega

/-- Conditional count is antitone in the discount set `P`. -/
public theorem condCount_anti (s : List ((Fin d → α) × ℕ)) {P Q : Finset (Prefix α d)}
    (hPQ : P ⊆ Q) (p : Prefix α d) :
    condCount s Q p ≤ condCount s P p := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [condCount_cons]
    split_ifs with hQ hP
    · omega
    · exfalso
      exact hP ⟨hQ.1, fun q hq => hQ.2 q (hPQ hq)⟩
    · omega
    · omega

/-- Conditional count `C_{p | P}` depends only on elements of `P` strictly below `p.layer`. -/
public theorem condCount_eq_of_above_layer (s : List ((Fin d → α) × ℕ))
    {P Q : Finset (Prefix α d)} (p : Prefix α d)
    (hPQ : ∀ q, q.layer.val < p.layer.val → (q ∈ P ↔ q ∈ Q)) :
    condCount s P p = condCount s Q p := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    simp only [condCount_cons, ih]
    congr 1
    split_ifs with hL hR hR
    · rfl
    · exfalso
      exact hR ⟨hL.1, fun q hq hlt => hL.2 q ((hPQ q hlt.2).mpr hq) hlt⟩
    · exfalso
      exact hL ⟨hR.1, fun q hq hlt => hR.2 q ((hPQ q hlt.2).mp hq) hlt⟩
    · rfl

/-- In a 1D prefix tree, summing conditional counts `C_{p | P}` over all `p ∈ P` cannot exceed
the total stream mass `mass s`, because each stream packet is attributed to at most one
(lowest-layer) ancestor in `P`. -/
public theorem sum_condCount_le_mass (s : List ((Fin d → α) × ℕ)) (P : Finset (Prefix α d)) :
    ∑ p ∈ P, condCount s P p ≤ mass s := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [condCount_cons, mass_cons, Finset.sum_add_distrib]
    suffices hstep :
        ∑ p ∈ P, (if IsDescendant (fullPrefix u.1) p ∧
            ∀ q ∈ P, IsStrictDescendant q p → ¬ IsDescendant (fullPrefix u.1) q
          then u.2 else 0) ≤ u.2 by
      omega
    by_cases hex : ∃ p ∈ P, IsDescendant (fullPrefix u.1) p ∧
        ∀ q ∈ P, IsStrictDescendant q p → ¬ IsDescendant (fullPrefix u.1) q
    · rcases hex with ⟨p₀, hp₀P, hp₀⟩
      have huniq : ∀ p ∈ P, (IsDescendant (fullPrefix u.1) p ∧
          ∀ q ∈ P, IsStrictDescendant q p → ¬ IsDescendant (fullPrefix u.1) q) → p = p₀ := by
        intro p hpP hp
        rcases lt_trichotomy p.layer.val p₀.layer.val with hlt | heq | hgt
        · exfalso
          have hpp₀ : IsStrictDescendant p p₀ :=
            ⟨isDescendant_of_common_descendant hp.1 hp₀.1 (Nat.le_of_lt hlt), hlt⟩
          exact hp₀.2 p hpP hpp₀ hp.1
        · exact eq_of_common_descendant_same_layer hp.1 hp₀.1 (Fin.ext heq)
        · exfalso
          have hp₀p : IsStrictDescendant p₀ p :=
            ⟨isDescendant_of_common_descendant hp₀.1 hp.1 (Nat.le_of_lt hgt), hgt⟩
          exact hp.2 p₀ hp₀P hp₀p hp₀.1
      rw [Finset.sum_eq_single p₀]
      · split_ifs; omega
      · intro p hpP hne
        split_ifs with hp
        · exact absurd (huniq p hpP hp) hne
        · rfl
      · intro hnot
        exact absurd hp₀P hnot
    · have hzero : ∑ p ∈ P, (if IsDescendant (fullPrefix u.1) p ∧
          ∀ q ∈ P, IsStrictDescendant q p → ¬ IsDescendant (fullPrefix u.1) q
        then u.2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hpP
        split_ifs with hp
        · exact absurd ⟨p, hpP, hp⟩ hex
        · rfl
      omega

end StreamFrequencies

section HierarchicalHeavyHitter

variable {α : Type*} {d : ℕ} [Fintype α] [DecidableEq α]

/-- Definition 2 (`def:two`, `main.tex:357-365`): cumulative Hierarchical Heavy Hitter set
`HHH_l` up to layer `l`.
`HHH_0` consists of base-layer heavy hitters, and for `l + 1`,
`HHH_{l+1} = HHH_l ∪ { p ∈ layer(l + 1) | C_{p | HHH_l} ≥ θ · N }`. -/
public noncomputable def hhhSet (s : List ((Fin d → α) × ℕ)) (θ : ℝ) :
    ℕ → Finset (Prefix α d)
  | 0 =>
    @Finset.filter (Prefix α d) (fun p =>
      p.layer.val = 0 ∧ θ * (mass s : ℝ) ≤ (prefixFreq s p : ℝ)) (Classical.decPred _)
      Finset.univ
  | l + 1 =>
    let prev := hhhSet s θ l
    prev ∪ @Finset.filter (Prefix α d) (fun p =>
      p.layer.val = l + 1 ∧ θ * (mass s : ℝ) ≤ (condCount s prev p : ℝ)) (Classical.decPred _)
      Finset.univ

/-- The cumulative HHH detection target `HHH_d` (`main.tex:363`). -/
public noncomputable def hhhTarget (s : List ((Fin d → α) × ℕ)) (θ : ℝ) : Finset (Prefix α d) :=
  hhhSet s θ d

/-- Membership characterization for `hhhSet` at layer `0`. -/
public theorem mem_hhhSet_zero_iff (s : List ((Fin d → α) × ℕ)) (θ : ℝ) (p : Prefix α d) :
    p ∈ hhhSet s θ 0 ↔ p.layer.val = 0 ∧ IsHeavyHitter s θ p := by
  classical
  simp [hhhSet, IsHeavyHitter]

/-- Membership characterization for `hhhSet` at layer `l + 1`. -/
public theorem mem_hhhSet_succ_iff (s : List ((Fin d → α) × ℕ)) (θ : ℝ) (l : ℕ)
    (p : Prefix α d) :
    p ∈ hhhSet s θ (l + 1) ↔
      p ∈ hhhSet s θ l ∨
        (p.layer.val = l + 1 ∧ θ * (mass s : ℝ) ≤ (condCount s (hhhSet s θ l) p : ℝ)) := by
  classical
  simp [hhhSet]

/-- Monotonicity of `HHH_l` across layers: `l₁ ≤ l₂ → HHH_{l₁} ⊆ HHH_{l₂}`. -/
public theorem hhhSet_mono (s : List ((Fin d → α) × ℕ)) (θ : ℝ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    hhhSet s θ l₁ ⊆ hhhSet s θ l₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    intro p hp
    rw [mem_hhhSet_succ_iff]
    exact Or.inl (ih hp)

/-- Every element of `HHH_l` lies in layer `≤ l`. -/
public theorem layer_le_of_mem_hhhSet (s : List ((Fin d → α) × ℕ)) (θ : ℝ) {l : ℕ}
    {p : Prefix α d} (hp : p ∈ hhhSet s θ l) :
    p.layer.val ≤ l := by
  induction l with
  | zero =>
    rw [mem_hhhSet_zero_iff] at hp
    omega
  | succ l ih =>
    rw [mem_hhhSet_succ_iff] at hp
    rcases hp with hprev | ⟨hl, _⟩
    · exact Nat.le_succ_of_le (ih hprev)
    · omega

/-- For any `p ∈ HHH_d`, its conditional count against `HHH_d` itself meets the threshold `θ · N`.
-/
public theorem threshold_le_condCount_hhhTarget (s : List ((Fin d → α) × ℕ)) (θ : ℝ)
    {p : Prefix α d} (hp : p ∈ hhhTarget s θ) :
    θ * (mass s : ℝ) ≤ (condCount s (hhhTarget s θ) p : ℝ) := by
  have hlayer : ∀ l, p ∈ hhhSet s θ l →
      θ * (mass s : ℝ) ≤ (condCount s (hhhTarget s θ) p : ℝ) := by
    intro l
    induction l with
    | zero =>
      intro h0
      rw [mem_hhhSet_zero_iff] at h0
      have hcc : condCount s (hhhTarget s θ) p = prefixFreq s p := by
        rw [← condCount_empty]
        apply condCount_eq_of_above_layer
        intro q hq
        omega
      rw [hcc]
      exact h0.2
    | succ l ih =>
      intro hs
      rw [mem_hhhSet_succ_iff] at hs
      rcases hs with hprev | ⟨hl, hth⟩
      · exact ih hprev
      · have hcc : condCount s (hhhTarget s θ) p = condCount s (hhhSet s θ l) p := by
          apply condCount_eq_of_above_layer
          intro q hq
          constructor
          · intro hqt
            have hrec : ∀ k, l ≤ k → q ∈ hhhSet s θ k → q ∈ hhhSet s θ l := by
              intro k hk
              induction k with
              | zero =>
                have : l = 0 := by omega
                subst this
                exact id
              | succ k ihk =>
                intro hqk
                by_cases hlk : l = k + 1
                · subst hlk; exact hqk
                · rw [mem_hhhSet_succ_iff] at hqk
                  rcases hqk with hqk | ⟨hql, _⟩
                  · exact ihk (by omega) hqk
                  · omega
            exact hrec d (by have := p.layer.isLt; omega) hqt
          · intro hql
            exact hhhSet_mono s θ (by have := p.layer.isLt; omega) hql
        rw [hcc]
        exact hth
  exact hlayer d hp

/-- Cardinality bound for 1D Hierarchical Heavy Hitters: whenever `0 < mass s`,
`|HHH_d| · θ ≤ 1` (and for `0 < θ`, `|HHH_d| ≤ 1 / θ`). -/
public theorem hhhTarget_card_le (s : List ((Fin d → α) × ℕ)) (θ : ℝ)
    (hmass : 0 < mass s) :
    ((hhhTarget s θ).card : ℝ) * θ ≤ 1 := by
  have hmass_pos : (0 : ℝ) < (mass s : ℝ) := Nat.cast_pos.mpr hmass
  have hsum : ∑ p ∈ hhhTarget s θ, (θ * (mass s : ℝ)) ≤
      ∑ p ∈ hhhTarget s θ, (condCount s (hhhTarget s θ) p : ℝ) :=
    Finset.sum_le_sum (fun p hp => threshold_le_condCount_hhhTarget s θ hp)
  have hbound : ∑ p ∈ hhhTarget s θ, (condCount s (hhhTarget s θ) p : ℝ) ≤ (mass s : ℝ) := by
    have hcast : ∀ (t : Finset (Prefix α d)) (f : Prefix α d → ℕ),
        ∑ p ∈ t, (f p : ℝ) = ((∑ p ∈ t, f p : ℕ) : ℝ) := by
      intro t f
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hcast]
    exact Nat.cast_le.mpr (sum_condCount_le_mass s (hhhTarget s θ))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcomb : ((hhhTarget s θ).card : ℝ) * θ * (mass s : ℝ) ≤ 1 * (mass s : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hcomb hmass_pos

/-- Bottom-up bucket-merging state at layer `l` (`main.tex:514-532`): holds the current
residual bucket counts for prefixes at layer `l`. -/
public noncomputable def bottomUpBuckets (s : List ((Fin d → α) × ℕ)) (θ : ℝ) :
    ℕ → Prefix α d → ℕ
  | 0, p => if p.layer.val = 0 then prefixFreq s p else 0
  | l + 1, p =>
    if p.layer.val = l + 1 then
      ∑ q ∈ @Finset.filter (Prefix α d) (fun q =>
        q.layer.val = l ∧ IsDescendant q p ∧
          ¬ (θ * (mass s : ℝ) ≤ (bottomUpBuckets s θ l q : ℝ))) (Classical.decPred _)
        Finset.univ,
        bottomUpBuckets s θ l q
    else 0

/-- Bottom-up HHH detection output (`main.tex:514-532`): collects prefixes whose merged bucket
count meets `θ · N` at each layer from `0` up to `l`. -/
public noncomputable def bottomUpDetect (s : List ((Fin d → α) × ℕ)) (θ : ℝ) :
    ℕ → Finset (Prefix α d)
  | 0 =>
    @Finset.filter (Prefix α d) (fun p =>
      p.layer.val = 0 ∧ θ * (mass s : ℝ) ≤ (bottomUpBuckets s θ 0 p : ℝ)) (Classical.decPred _)
      Finset.univ
  | l + 1 =>
    let prev := bottomUpDetect s θ l
    prev ∪ @Finset.filter (Prefix α d) (fun p =>
      p.layer.val = l + 1 ∧ θ * (mass s : ℝ) ≤ (bottomUpBuckets s θ (l + 1) p : ℝ))
      (Classical.decPred _) Finset.univ

private lemma condCount_succ_eq_sum_nonmem_children (s : List ((Fin d → α) × ℕ))
    (P : Finset (Prefix α d)) (l : ℕ) (hP : ∀ r ∈ P, r.layer.val ≤ l)
    (p : Prefix α d) (hp : p.layer.val = l + 1) :
    condCount s P p =
      ∑ q ∈ Finset.univ.filter (fun q : Prefix α d =>
        q.layer.val = l ∧ IsDescendant q p ∧ q ∉ P),
        condCount s P q := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [condCount_cons, ih, Finset.sum_add_distrib]
    congr 1
    have hlt : l < d + 1 := by
      have := p.layer.isLt
      omega
    let q₀ : Prefix α d := truncate ⟨l, hlt⟩ u.1
    have hq₀l : q₀.layer.val = l := rfl
    by_cases hdesc : IsDescendant (fullPrefix u.1) p
    · have hq₀_desc : IsDescendant q₀ p :=
        isDescendant_of_common_descendant (isDescendant_truncate ⟨l, hlt⟩ u.1) hdesc (by omega)
      have hq₀_strict : IsStrictDescendant q₀ p := ⟨hq₀_desc, by omega⟩
      have huniq : ∀ q : Prefix α d, q.layer.val = l → IsDescendant (fullPrefix u.1) q →
          q = q₀ := by
        intro q hql hqd
        exact eq_of_common_descendant_same_layer hqd (isDescendant_truncate ⟨l, hlt⟩ u.1)
          (Fin.ext (by omega))
      by_cases hq₀_mem : q₀ ∈ P
      · have hL : ¬ (IsDescendant (fullPrefix u.1) p ∧
            ∀ r ∈ P, IsStrictDescendant r p → ¬ IsDescendant (fullPrefix u.1) r) := by
          intro h
          exact h.2 q₀ hq₀_mem hq₀_strict (isDescendant_truncate ⟨l, hlt⟩ u.1)
        split_ifs
        symm
        apply Finset.sum_eq_zero
        intro q hq
        rw [Finset.mem_filter] at hq
        split_ifs with hqcond
        · exfalso
          have heq := huniq q hq.2.1 hqcond.1
          subst heq
          exact hq.2.2.2 hq₀_mem
        · rfl
      · have hq₀_in : q₀ ∈ Finset.univ.filter (fun q : Prefix α d =>
            q.layer.val = l ∧ IsDescendant q p ∧ q ∉ P) := by
          simp [hq₀l, hq₀_desc, hq₀_mem]
        rw [Finset.sum_eq_single q₀]
        · have hiff :
              (IsDescendant (fullPrefix u.1) p ∧
                ∀ r ∈ P, IsStrictDescendant r p → ¬ IsDescendant (fullPrefix u.1) r) ↔
              (IsDescendant (fullPrefix u.1) q₀ ∧
                ∀ r ∈ P, IsStrictDescendant r q₀ → ¬ IsDescendant (fullPrefix u.1) r) := by
            constructor
            · intro ⟨_, hall⟩
              exact ⟨isDescendant_truncate ⟨l, hlt⟩ u.1,
                fun r hr hrl => hall r hr ⟨isDescendant_trans hrl.1 hq₀_desc,
                  by have := hrl.2; omega⟩⟩
            · intro ⟨_, hall⟩
              refine ⟨hdesc, fun r hr hrl hru => ?_⟩
              have hrle : r.layer.val ≤ l := hP r hr
              rcases lt_or_eq_of_le hrle with hrlt | hreq
              · exact hall r hr
                  ⟨isDescendant_of_common_descendant hru (isDescendant_truncate ⟨l, hlt⟩ u.1)
                    (by omega), by omega⟩ hru
              · have heq := huniq r hreq hru
                subst heq
                exact hq₀_mem hr
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        · intro q hq hne
          rw [Finset.mem_filter] at hq
          split_ifs with hqcond
          · exact absurd (huniq q hq.2.1 hqcond.1) hne
          · rfl
        · intro hnot
          exact absurd hq₀_in hnot
    · split_ifs with hcond
      · exact absurd hcond.1 hdesc
      · symm
        apply Finset.sum_eq_zero
        intro q hq
        rw [Finset.mem_filter] at hq
        split_ifs with hqcond
        · exact absurd (isDescendant_trans hqcond.1 hq.2.2.1) hdesc
        · rfl

/-- Exactness of Section 3.1 bottom-up bucket-merging HHH detection (`main.tex:514-532`):
at every layer `l`, the merged bucket counts equal the conditional counts against `HHH_{l-1}`
and the accumulated detected set equals `HHH_l`. -/
public theorem bottomUpDetect_eq_hhhSet_and_buckets (s : List ((Fin d → α) × ℕ)) (θ : ℝ)
    (l : ℕ) :
    (∀ p : Prefix α d, p.layer.val = l →
      bottomUpBuckets s θ l p =
        match l with
        | 0 => prefixFreq s p
        | l' + 1 => condCount s (hhhSet s θ l') p) ∧
    bottomUpDetect s θ l = hhhSet s θ l := by
  induction l with
  | zero =>
    refine ⟨fun p hp => by simp [bottomUpBuckets, hp], ?_⟩
    classical
    ext p
    simp only [bottomUpDetect, hhhSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hth⟩
      simp only [bottomUpBuckets, hp, ↓reduceIte] at hth
      exact ⟨hp, hth⟩
    · rintro ⟨hp, hth⟩
      refine ⟨hp, ?_⟩
      simp only [bottomUpBuckets, hp, ↓reduceIte]
      exact hth
  | succ l ih =>
    rcases ih with ⟨ihB, ihD⟩
    have hB : ∀ p : Prefix α d, p.layer.val = l + 1 →
        bottomUpBuckets s θ (l + 1) p = condCount s (hhhSet s θ l) p := by
      intro p hp
      classical
      have hstep : bottomUpBuckets s θ (l + 1) p =
          ∑ q ∈ @Finset.filter (Prefix α d) (fun q =>
            q.layer.val = l ∧ IsDescendant q p ∧
              ¬ (θ * (mass s : ℝ) ≤ (bottomUpBuckets s θ l q : ℝ))) (Classical.decPred _)
            Finset.univ,
            bottomUpBuckets s θ l q := by
        simp [bottomUpBuckets, hp]
      rw [hstep, condCount_succ_eq_sum_nonmem_children s (hhhSet s θ l) l
        (fun r hr => layer_le_of_mem_hhhSet s θ hr) p hp]
      have hfilt :
          @Finset.filter (Prefix α d) (fun q =>
            q.layer.val = l ∧ IsDescendant q p ∧
              ¬ (θ * (mass s : ℝ) ≤ (bottomUpBuckets s θ l q : ℝ))) (Classical.decPred _)
            Finset.univ =
          Finset.univ.filter (fun q : Prefix α d =>
            q.layer.val = l ∧ IsDescendant q p ∧ q ∉ hhhSet s θ l) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hql, hqp, hlt⟩
          refine ⟨hql, hqp, fun hq => hlt ?_⟩
          rw [ihB q hql]
          cases l with
          | zero =>
            rw [mem_hhhSet_zero_iff] at hq
            exact hq.2
          | succ l' =>
            rw [mem_hhhSet_succ_iff] at hq
            rcases hq with hprev | ⟨_, hth⟩
            · have := layer_le_of_mem_hhhSet s θ hprev
              omega
            · exact hth
        · rintro ⟨hql, hqp, hnot⟩
          refine ⟨hql, hqp, fun hge => hnot ?_⟩
          rw [ihB q hql] at hge
          cases l with
          | zero =>
            rw [mem_hhhSet_zero_iff]
            exact ⟨hql, hge⟩
          | succ l' =>
            rw [mem_hhhSet_succ_iff]
            exact Or.inr ⟨hql, hge⟩
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [ihB q hq.2.1]
      cases l with
      | zero =>
        rw [← condCount_empty]
        apply condCount_eq_of_above_layer
        intro r hr
        omega
      | succ l' =>
        apply condCount_eq_of_above_layer
        intro r hr
        constructor
        · intro hrl
          exact hhhSet_mono s θ (Nat.le_succ _) hrl
        · intro hrsucc
          rw [mem_hhhSet_succ_iff] at hrsucc
          rcases hrsucc with hrl | ⟨hreq, _⟩
          · exact hrl
          · omega
    refine ⟨hB, ?_⟩
    classical
    ext p
    simp only [bottomUpDetect, hhhSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ihD]
    constructor
    · rintro (h | ⟨hp, hth⟩)
      · exact Or.inl h
      · rw [hB p hp] at hth
        exact Or.inr ⟨hp, hth⟩
    · rintro (h | ⟨hp, hth⟩)
      · exact Or.inl h
      · rw [← hB p hp] at hth
        exact Or.inr ⟨hp, hth⟩

/-- Exactness of Section 3.1 bottom-up HHH detection for the final target `HHH_d`. -/
public theorem bottomUpDetect_eq_hhhTarget (s : List ((Fin d → α) × ℕ)) (θ : ℝ) :
    bottomUpDetect s θ d = hhhTarget s θ :=
  (bottomUpDetect_eq_hhhSet_and_buckets s θ d).2

end HierarchicalHeavyHitter

end Papers.arxiv_2505_12445
