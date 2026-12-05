module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2501_02136.Defs

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Hard Random Forest Distribution for the Unbounded-Degree Lower Bound

This module constructs the hard random forest instance of Section 3.1 of
*Locally computing edge orientations* (`arXiv:2501.02136`):

1. `HardLayout`, `HardRole`, `ColoredConfig`, `PermSpace`, and `mkHardGraph`: the deterministic
   black-star skeleton `(A, S_a, B, S_b)` together with the hidden red star `(a₀, redSet)`, blue
   degree-fixing matching `blueMap`, and independent adjacency-list permutations `π`.
2. `mkHardGraph_isAcyclic`, `mkHardGraph_deg`, and `card_redEdgeConfigs_isColoredEdge_le`:
   acyclicity, fixed degrees, center symmetry, and single-probe colored-edge probability bounds.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph

/-! ### Part 1: Vertex layout and hard random forest construction -/

/-- Disjoint vertex layout inside `Fin n` for the hard forest construction
(`arXiv:2501.02136`, Section 3.1): blocks `A`, `S_a`, `B`, `S_b`, and isolated padding. -/
structure HardLayout (n s t : ℕ) where
  /-- Size parameter `s = 24 r₀ ≥ 24`. -/
  hs : 24 ≤ s
  /-- Block parameter `t ≥ 10`. -/
  ht : 10 ≤ t
  /-- Total vertex count fits inside `n`. -/
  hn : (s * t + 1) * (s * t) + (t + 1) * (s * s * t - 2 * s) ≤ n

/-- Number of vertices in `A` (`|A| = s * t`). -/
abbrev HardLayout.nA {n s t : ℕ} (_ : HardLayout n s t) : ℕ := s * t

/-- Number of vertices in `B` (`|B| = s^2 * t - 2 * s`). -/
abbrev HardLayout.nB {n s t : ℕ} (_ : HardLayout n s t) : ℕ := s * s * t - 2 * s

/-- Lower bound `|A| ≥ 240`. -/
theorem HardLayout.two_le_nA {n s t : ℕ} (L : HardLayout n s t) : 240 ≤ L.nA := by
  have := L.hs; have := L.ht; nlinarith

/-- Additive identity `|B| + 2 s = s^2 t`. -/
theorem HardLayout.nB_eq {n s t : ℕ} (L : HardLayout n s t) : L.nB + 2 * s = s * s * t := by
  have hle : 2 * s ≤ s * s * t := by nlinarith [L.hs, L.ht]
  exact Nat.sub_add_cancel hle

/-- Embedding of `A` into `Fin n`. -/
def HardLayout.vA {n s t : ℕ} (L : HardLayout n s t) (a : Fin L.nA) : Fin n :=
  ⟨a.1, by have h1 := a.2; have h2 := L.hn; nlinarith [L.hs, L.ht]⟩

/-- Embedding of the black star leaves `S_a` into `Fin n`. -/
def HardLayout.vSa {n s t : ℕ} (L : HardLayout n s t) (a j : Fin L.nA) : Fin n :=
  ⟨L.nA + a.1 * L.nA + j.1, by
    have ha := a.2; have hj := j.2; have h2 := L.hn; nlinarith [L.hs, L.ht]⟩

/-- Embedding of `B` into `Fin n`. -/
def HardLayout.vB {n s t : ℕ} (L : HardLayout n s t) (b : Fin L.nB) : Fin n :=
  ⟨L.nA + L.nA * L.nA + b.1, by have hb := b.2; have h2 := L.hn; nlinarith [L.hs, L.ht]⟩

/-- Embedding of the black star leaves `S_b` into `Fin n`. -/
def HardLayout.vSb {n s t : ℕ} (L : HardLayout n s t) (b : Fin L.nB) (j : Fin t) : Fin n :=
  ⟨L.nA + L.nA * L.nA + L.nB + b.1 * t + j.1, by
    have hb := b.2; have hj := j.2; have h2 := L.hn; nlinarith [L.hs, L.ht]⟩

/-- Role of a vertex `w : Fin n` in the hard graph layout. -/
inductive HardRole (nA nB t : ℕ) : Type
  | inA (a : Fin nA)
  | inSa (a j : Fin nA)
  | inB (b : Fin nB)
  | inSb (b : Fin nB) (j : Fin t)
  | iso
  deriving DecidableEq

/-- Classify every vertex `w : Fin n` into its unique `HardRole`. -/
def HardLayout.role {n s t : ℕ} (L : HardLayout n s t) (w : Fin n) : HardRole L.nA L.nB t :=
  if h1 : w.1 < L.nA then
    .inA ⟨w.1, h1⟩
  else if h2 : w.1 < L.nA + L.nA * L.nA then
    let off := w.1 - L.nA
    have hnA : 0 < L.nA := by have := L.two_le_nA; omega
    .inSa ⟨off / L.nA, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨off % L.nA, Nat.mod_lt _ hnA⟩
  else if h3 : w.1 < L.nA + L.nA * L.nA + L.nB then
    .inB ⟨w.1 - (L.nA + L.nA * L.nA), by omega⟩
  else if h4 : w.1 < L.nA + L.nA * L.nA + L.nB + L.nB * t then
    let off := w.1 - (L.nA + L.nA * L.nA + L.nB)
    have ht : 0 < t := by have := L.ht; omega
    .inSb ⟨off / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨off % t, Nat.mod_lt _ ht⟩
  else
    .iso

/-- Role of an `A` vertex. -/
@[simp]
theorem HardLayout.role_vA {n s t : ℕ} (L : HardLayout n s t) (a : Fin L.nA) :
    L.role (L.vA a) = .inA a := by
  simp [HardLayout.role, HardLayout.vA, a.2]

/-- Role of an `S_a` leaf vertex. -/
@[simp]
theorem HardLayout.role_vSa {n s t : ℕ} (L : HardLayout n s t) (a j : Fin L.nA) :
    L.role (L.vSa a j) = .inSa a j := by
  have hnA : 0 < L.nA := by have := L.two_le_nA; omega
  have h1 : ¬ (L.vSa a j).1 < L.nA := by simp [HardLayout.vSa]; omega
  have h2 : (L.vSa a j).1 < L.nA + L.nA * L.nA := by
    simp only [HardLayout.vSa]; nlinarith [a.2, j.2]
  simp only [HardLayout.role, h1, h2, ↓reduceDIte]
  have hoff : (L.vSa a j).1 - L.nA = j.1 + a.1 * L.nA := by simp [HardLayout.vSa]; omega
  congr 1
  · apply Fin.ext; dsimp only
    rw [hoff, Nat.add_mul_div_right _ _ hnA, Nat.div_eq_of_lt j.2]; omega
  · apply Fin.ext; dsimp only
    rw [hoff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Role of a `B` vertex. -/
@[simp]
theorem HardLayout.role_vB {n s t : ℕ} (L : HardLayout n s t) (b : Fin L.nB) :
    L.role (L.vB b) = .inB b := by
  have h1 : ¬ (L.vB b).1 < L.nA := by simp [HardLayout.vB]; omega
  have h2 : ¬ (L.vB b).1 < L.nA + L.nA * L.nA := by simp [HardLayout.vB]
  have h3 : (L.vB b).1 < L.nA + L.nA * L.nA + L.nB := by simp [HardLayout.vB, b.2]
  simp only [HardLayout.role, h1, h2, h3, ↓reduceDIte]
  congr 1; apply Fin.ext; simp [HardLayout.vB]

/-- Role of an `S_b` leaf vertex. -/
@[simp]
theorem HardLayout.role_vSb {n s t : ℕ} (L : HardLayout n s t) (b : Fin L.nB) (j : Fin t) :
    L.role (L.vSb b j) = .inSb b j := by
  have ht : 0 < t := by have := L.ht; omega
  have h1 : ¬ (L.vSb b j).1 < L.nA := by simp [HardLayout.vSb]; omega
  have h2 : ¬ (L.vSb b j).1 < L.nA + L.nA * L.nA := by simp [HardLayout.vSb]; omega
  have h3 : ¬ (L.vSb b j).1 < L.nA + L.nA * L.nA + L.nB := by simp [HardLayout.vSb]; omega
  have h4 : (L.vSb b j).1 < L.nA + L.nA * L.nA + L.nB + L.nB * t := by
    simp only [HardLayout.vSb]; nlinarith [b.2, j.2]
  simp only [HardLayout.role, h1, h2, h3, h4, ↓reduceDIte]
  have hoff : (L.vSb b j).1 - (L.nA + L.nA * L.nA + L.nB) = j.1 + b.1 * t := by
    simp [HardLayout.vSb]; omega
  congr 1
  · apply Fin.ext; dsimp only
    rw [hoff, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt j.2]; omega
  · apply Fin.ext; dsimp only
    rw [hoff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Injectivity of `HardLayout.vA`. -/
theorem HardLayout.vA_inj {n s t : ℕ} (L : HardLayout n s t) : Function.Injective L.vA :=
  fun _ _ h ↦ by
    have hr := congrArg L.role h
    simp only [HardLayout.role_vA, HardRole.inA.injEq] at hr
    exact hr

/-- Order monotonicity of `HardLayout.vA`. -/
theorem HardLayout.vA_lt_vA {n s t : ℕ} (L : HardLayout n s t) {a b : Fin L.nA} (h : a < b) :
    L.vA a < L.vA b := h

/-- Injectivity of `HardLayout.vSa a`. -/
theorem HardLayout.vSa_inj {n s t : ℕ} (L : HardLayout n s t) (a : Fin L.nA) :
    Function.Injective (L.vSa a) :=
  fun _ _ h ↦ by
    have hr := congrArg L.role h
    simp only [HardLayout.role_vSa, HardRole.inSa.injEq, true_and] at hr
    exact hr

/-- Injectivity of `HardLayout.vB`. -/
theorem HardLayout.vB_inj {n s t : ℕ} (L : HardLayout n s t) : Function.Injective L.vB :=
  fun _ _ h ↦ by
    have hr := congrArg L.role h
    simp only [HardLayout.role_vB, HardRole.inB.injEq] at hr
    exact hr

/-- Injectivity of `HardLayout.vSb b`. -/
theorem HardLayout.vSb_inj {n s t : ℕ} (L : HardLayout n s t) (b : Fin L.nB) :
    Function.Injective (L.vSb b) :=
  fun _ _ h ↦ by
    have hr := congrArg L.role h
    simp only [HardLayout.role_vSb, HardRole.inSb.injEq, true_and] at hr
    exact hr

/-- Recover `w = L.vA a` from `L.role w = .inA a`. -/
theorem HardLayout.eq_vA_of_role {n s t : ℕ} (L : HardLayout n s t) {w : Fin n} {a : Fin L.nA}
    (hw : L.role w = .inA a) : w = L.vA a := by
  unfold HardLayout.role at hw
  by_cases h1 : w.1 < L.nA
  · simp only [h1, ↓reduceDIte, HardRole.inA.injEq] at hw
    apply Fin.ext; simp [HardLayout.vA, ← hw]
  · simp only [h1, ↓reduceDIte] at hw
    split_ifs at hw

/-- Recover `w = L.vSa a j` from `L.role w = .inSa a j`. -/
theorem HardLayout.eq_vSa_of_role {n s t : ℕ} (L : HardLayout n s t) {w : Fin n}
    {a j : Fin L.nA} (hw : L.role w = .inSa a j) : w = L.vSa a j := by
  unfold HardLayout.role at hw
  by_cases h1 : w.1 < L.nA
  · simp only [h1, ↓reduceDIte] at hw; cases hw
  · by_cases h2 : w.1 < L.nA + L.nA * L.nA
    · simp only [h1, h2, ↓reduceDIte, HardRole.inSa.injEq] at hw
      apply Fin.ext
      simp only [HardLayout.vSa, ← hw.1, ← hw.2]
      have hdm := Nat.div_add_mod (w.1 - L.nA) L.nA
      linarith [Nat.mul_comm L.nA ((w.1 - L.nA) / L.nA),
        Nat.sub_add_cancel (Nat.le_of_not_lt h1)]
    · simp only [h1, h2, ↓reduceDIte] at hw; split_ifs at hw

/-- Recover `w = L.vB b` from `L.role w = .inB b`. -/
theorem HardLayout.eq_vB_of_role {n s t : ℕ} (L : HardLayout n s t) {w : Fin n} {b : Fin L.nB}
    (hw : L.role w = .inB b) : w = L.vB b := by
  unfold HardLayout.role at hw
  by_cases h1 : w.1 < L.nA
  · simp only [h1, ↓reduceDIte] at hw; cases hw
  · by_cases h2 : w.1 < L.nA + L.nA * L.nA
    · simp only [h1, h2, ↓reduceDIte] at hw; cases hw
    · by_cases h3 : w.1 < L.nA + L.nA * L.nA + L.nB
      · simp only [h1, h2, h3, ↓reduceDIte, HardRole.inB.injEq] at hw
        apply Fin.ext; rw [← hw]; simp only [HardLayout.vB]; omega
      · simp only [h1, h2, h3, ↓reduceDIte] at hw; split_ifs at hw

/-- Recover `w = L.vSb b j` from `L.role w = .inSb b j`. -/
theorem HardLayout.eq_vSb_of_role {n s t : ℕ} (L : HardLayout n s t) {w : Fin n}
    {b : Fin L.nB} {j : Fin t} (hw : L.role w = .inSb b j) : w = L.vSb b j := by
  unfold HardLayout.role at hw
  by_cases h1 : w.1 < L.nA
  · simp only [h1, ↓reduceDIte] at hw; cases hw
  · by_cases h2 : w.1 < L.nA + L.nA * L.nA
    · simp only [h1, h2, ↓reduceDIte] at hw; cases hw
    · by_cases h3 : w.1 < L.nA + L.nA * L.nA + L.nB
      · simp only [h1, h2, h3, ↓reduceDIte] at hw; cases hw
      · by_cases h4 : w.1 < L.nA + L.nA * L.nA + L.nB + L.nB * t
        · simp only [h1, h2, h3, h4, ↓reduceDIte, HardRole.inSb.injEq] at hw
          apply Fin.ext
          simp only [HardLayout.vSb, ← hw.1, ← hw.2]
          have hdm := Nat.div_add_mod (w.1 - (L.nA + L.nA * L.nA + L.nB)) t
          linarith [Nat.mul_comm t ((w.1 - (L.nA + L.nA * L.nA + L.nB)) / t),
            Nat.sub_add_cancel (Nat.le_of_not_lt h3)]
        · simp only [h1, h2, h3, h4, ↓reduceDIte] at hw; cases hw

/-- Deterministic fixed degree of each vertex `w : Fin n` in every hard forest realization. -/
def HardLayout.fixedDeg {n s t : ℕ} (L : HardLayout n s t) (w : Fin n) : ℕ :=
  match L.role w with
  | .inA _ => L.nA + s
  | .inSa _ _ => 1
  | .inB _ => t + 1
  | .inSb _ _ => 1
  | .iso => 0

/-- Deterministic black-edge adjacency predicate. -/
def HardLayout.isBlackEdge {n s t : ℕ} (L : HardLayout n s t) (x y : Fin n) : Bool :=
  match L.role x, L.role y with
  | .inA a, .inSa a' _ => decide (a = a')
  | .inSa a' _, .inA a => decide (a = a')
  | .inB b, .inSb b' _ => decide (b = b')
  | .inSb b' _, .inB b => decide (b = b')
  | _, _ => false

/-- Number of blue edges incident to `a ∈ A` given center `a0` and red neighbor set `redSet`. -/
def hardBlueDeg {nA : ℕ} (s : ℕ) (a0 : Fin nA) (redSet : Finset (Fin nA)) (a : Fin nA) : ℕ :=
  if a = a0 then 0 else if a ∈ redSet then s - 1 else s

/-- A colored-edge configuration: center `a0 ∈ A`, red star `redSet ⊆ A \ {a0}` of size `s`, and
blue matching `blueMap : B → A` giving each `a ∈ A` exactly `hardBlueDeg` blue neighbors. -/
@[ext]
structure ColoredConfig {n s t : ℕ} (L : HardLayout n s t) where
  /-- Hidden star center in `A`. -/
  a0 : Fin L.nA
  /-- The `s` red neighbors of `a0` in `A \ {a0}`. -/
  redSet : Finset (Fin L.nA)
  /-- `redSet` has cardinality `s`. -/
  redSet_card : redSet.card = s
  /-- `a0` is not in `redSet`. -/
  a0_notMem : a0 ∉ redSet
  /-- Assignment of each `b ∈ B` to its unique blue neighbor in `A`. -/
  blueMap : Fin L.nB → Fin L.nA
  /-- Exact blue-degree condition fixing the degree of every `a ∈ A` to `s * t + s`. -/
  blueMap_card : ∀ a : Fin L.nA,
    (Finset.univ.filter fun b ↦ blueMap b = a).card = hardBlueDeg s a0 redSet a

/-- Decidable equality on `ColoredConfig L`. -/
instance ColoredConfig.instDecidableEq {n s t : ℕ} (L : HardLayout n s t) :
    DecidableEq (ColoredConfig L) := fun C₁ C₂ ↦
  decidable_of_iff (C₁.a0 = C₂.a0 ∧ C₁.redSet = C₂.redSet ∧ C₁.blueMap = C₂.blueMap)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ColoredConfig.ext h1 h2 h3, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Finiteness of `ColoredConfig L`. -/
noncomputable instance ColoredConfig.instFintype {n s t : ℕ} (L : HardLayout n s t) :
    Fintype (ColoredConfig L) := by
  classical
  let emb : ColoredConfig L ↪ Fin L.nA × Finset (Fin L.nA) × (Fin L.nB → Fin L.nA) :=
    ⟨fun C ↦ (C.a0, C.redSet, C.blueMap), fun _ _ h ↦ by
      rcases Prod.ext_iff.mp h with ⟨h1, h23⟩
      rcases Prod.ext_iff.mp h23 with ⟨h2, h3⟩
      exact ColoredConfig.ext h1 h2 h3⟩
  exact Fintype.ofInjective emb emb.injective

private theorem sum_hardBlueDeg {n s t : ℕ} (L : HardLayout n s t) (a0 : Fin L.nA)
    (redSet : Finset (Fin L.nA)) (hcard : redSet.card = s) (ha0 : a0 ∉ redSet) :
    ∑ a : Fin L.nA, hardBlueDeg s a0 redSet a = L.nB := by
  have hs : 24 ≤ s := L.hs
  have h1 : ∑ a : Fin L.nA, hardBlueDeg s a0 redSet a =
      ∑ a ∈ Finset.univ.erase a0, (if a ∈ redSet then s - 1 else s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    simp only [hardBlueDeg, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
  rw [h1]
  have hsub : redSet ⊆ Finset.univ.erase a0 := fun a ha ↦
    Finset.mem_erase.mpr ⟨fun h ↦ ha0 (h ▸ ha), Finset.mem_univ a⟩
  have hpart : Finset.univ.erase a0 = redSet ∪ ((Finset.univ.erase a0) \ redSet) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases ha : a ∈ redSet
    · simp [ha, show a ≠ a0 from fun h ↦ ha0 (h ▸ ha)]
    · simp [ha]
  rw [hpart, Finset.sum_union Finset.disjoint_sdiff]
  have hsum1 : ∑ a ∈ redSet, (if a ∈ redSet then s - 1 else s) = s * (s - 1) := by
    have h1 : ∀ a ∈ redSet, (if a ∈ redSet then s - 1 else s) = s - 1 := fun a ha ↦ by simp [ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard, smul_eq_mul]
  have hsum2 : ∑ a ∈ (Finset.univ.erase a0) \ redSet, (if a ∈ redSet then s - 1 else s) =
      (L.nA - 1 - s) * s := by
    have h2 : ∀ a ∈ (Finset.univ.erase a0) \ redSet,
        (if a ∈ redSet then s - 1 else s) = s := fun a ha ↦ by simp [(Finset.mem_sdiff.mp ha).2]
    rw [Finset.sum_congr rfl h2, Finset.sum_const,
      Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ a0),
      Finset.card_univ, Fintype.card_fin, hcard, smul_eq_mul]
  rw [hsum1, hsum2]
  have h240 := L.two_le_nA
  have hnB := L.nB_eq
  have hsub1 : s ≤ L.nA - 1 := by
    change s ≤ s * t - 1
    have : s + 1 ≤ s * t := by nlinarith [L.hs, L.ht]
    omega
  zify [hsub1, show 1 ≤ s by omega, show 1 ≤ L.nA by omega] at hnB ⊢
  nlinarith

private theorem exists_blueMap {n s t : ℕ} (L : HardLayout n s t) (a0 : Fin L.nA)
    (redSet : Finset (Fin L.nA)) (hcard : redSet.card = s) (ha0 : a0 ∉ redSet) :
    ∃ f : Fin L.nB → Fin L.nA,
      ∀ a : Fin L.nA, (Finset.univ.filter fun b ↦ f b = a).card = hardBlueDeg s a0 redSet a := by
  classical
  let ST := Σ a : Fin L.nA, Fin (hardBlueDeg s a0 redSet a)
  have hcardS : Fintype.card ST = Fintype.card (Fin L.nB) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using sum_hardBlueDeg L a0 redSet hcard ha0
  let e : Fin L.nB ≃ ST := Fintype.equivOfCardEq hcardS.symm
  refine ⟨fun b ↦ (e b).1, fun a ↦ ?_⟩
  refine Finset.card_bij (fun b hb ↦ cast (by
      have h : (e b).1 = a := (Finset.mem_filter.mp hb).2
      rw [h]) (e b).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
  · intro b₁ hb₁ b₂ hb₂ hcast
    have h1 : (e b₁).1 = a := (Finset.mem_filter.mp hb₁).2
    have h2 : (e b₂).1 = a := (Finset.mem_filter.mp hb₂).2
    apply e.injective
    apply Sigma.ext (h1.trans h2.symm)
    have hheq1 : HEq (cast (by rw [h1]) (e b₁).2) (e b₁).2 := cast_heq _ _
    have hheq2 : HEq (cast (by rw [h2]) (e b₂).2) (e b₂).2 := cast_heq _ _
    exact hheq1.symm.trans ((heq_of_eq hcast).trans hheq2)
  · intro k _
    refine ⟨e.symm ⟨a, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    exact eq_of_heq ((cast_heq _ _).trans (by rw [e.apply_symm_apply]))

/-- `ColoredConfig L` is always nonempty. -/
instance ColoredConfig.instNonempty {n s t : ℕ} (L : HardLayout n s t) :
    Nonempty (ColoredConfig L) := by
  have hnA := L.two_le_nA
  let a0 : Fin L.nA := ⟨0, by omega⟩
  have hs_lt : s + 1 ≤ L.nA := by change s + 1 ≤ s * t; nlinarith [L.hs, L.ht]
  let redSet : Finset (Fin L.nA) := (Finset.Ico 1 (s + 1)).attach.map
    ⟨fun k ↦ ⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩
  have hcard : redSet.card = s := by simp [redSet]
  have ha0 : a0 ∉ redSet := by
    simp only [redSet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro k hk hEq
    have hv : k = 0 := congrArg Fin.val hEq
    have hk1 := (Finset.mem_Ico.mp hk).1
    omega
  obtain ⟨f, hf⟩ := exists_blueMap L a0 redSet hcard ha0
  exact ⟨⟨a0, redSet, hcard, ha0, f, hf⟩⟩

private def ColoredConfig.pushA {n s t : ℕ} {L : HardLayout n s t}
    (σ : Equiv.Perm (Fin L.nA)) (C : ColoredConfig L) : ColoredConfig L where
  a0 := σ C.a0
  redSet := C.redSet.map σ.toEmbedding
  redSet_card := by rw [Finset.card_map, C.redSet_card]
  a0_notMem := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
    intro x hx hEq
    exact C.a0_notMem (σ.injective hEq ▸ hx)
  blueMap b := σ (C.blueMap b)
  blueMap_card a := by
    have heq : (Finset.univ.filter fun b ↦ σ (C.blueMap b) = a) =
        (Finset.univ.filter fun b ↦ C.blueMap b = σ.symm a) := by
      ext b; simp [Equiv.eq_symm_apply]
    rw [heq, C.blueMap_card]
    have hiff1 : σ.symm a = C.a0 ↔ a = σ C.a0 := Equiv.symm_apply_eq σ
    have hiff2 : σ.symm a ∈ C.redSet ↔ a ∈ C.redSet.map σ.toEmbedding := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨σ.symm a, h, σ.apply_symm_apply a⟩,
        fun ⟨x, hx, hxa⟩ ↦ σ.injective (hxa.trans (σ.apply_symm_apply a).symm) ▸ hx⟩
    simp only [hardBlueDeg, hiff1, hiff2]

/-- Permuting `Fin L.nA` acts on `ColoredConfig L` by a bijection. -/
def ColoredConfig.mapPermA {n s t : ℕ} {L : HardLayout n s t}
    (σ : Equiv.Perm (Fin L.nA)) : Equiv.Perm (ColoredConfig L) where
  toFun := ColoredConfig.pushA σ
  invFun := ColoredConfig.pushA σ.symm
  left_inv C := ColoredConfig.ext (σ.symm_apply_apply C.a0)
    (by ext x; simp [ColoredConfig.pushA]) (funext fun b ↦ σ.symm_apply_apply _)
  right_inv C := ColoredConfig.ext (σ.apply_symm_apply C.a0)
    (by ext x; simp [ColoredConfig.pushA]) (funext fun b ↦ σ.apply_symm_apply _)

@[simp]
private theorem ColoredConfig.mapPermA_a0 {n s t : ℕ} {L : HardLayout n s t}
    (σ : Equiv.Perm (Fin L.nA)) (C : ColoredConfig L) :
    (ColoredConfig.mapPermA σ C).a0 = σ C.a0 := rfl

@[simp]
private theorem ColoredConfig.mapPermA_redSet {n s t : ℕ} {L : HardLayout n s t}
    (σ : Equiv.Perm (Fin L.nA)) (C : ColoredConfig L) :
    (ColoredConfig.mapPermA σ C).redSet = C.redSet.map σ.toEmbedding := rfl

@[simp]
private theorem ColoredConfig.mapPermA_blueMap {n s t : ℕ} {L : HardLayout n s t}
    (σ : Equiv.Perm (Fin L.nA)) (C : ColoredConfig L) (b : Fin L.nB) :
    (ColoredConfig.mapPermA σ C).blueMap b = σ (C.blueMap b) := rfl

private def ColoredConfig.pushB {n s t : ℕ} {L : HardLayout n s t}
    (τ : Equiv.Perm (Fin L.nB)) (C : ColoredConfig L) : ColoredConfig L where
  a0 := C.a0
  redSet := C.redSet
  redSet_card := C.redSet_card
  a0_notMem := C.a0_notMem
  blueMap b := C.blueMap (τ b)
  blueMap_card a := by
    rw [← C.blueMap_card a]
    exact Finset.card_bij (fun b _ ↦ τ b)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h ↦ τ.injective h)
      (fun b hb ↦ ⟨τ.symm b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩,
        τ.apply_symm_apply b⟩)

/-- Permuting `Fin L.nB` acts on `ColoredConfig L` preserving `(a0, redSet)`. -/
def ColoredConfig.mapPermB {n s t : ℕ} {L : HardLayout n s t}
    (τ : Equiv.Perm (Fin L.nB)) : Equiv.Perm (ColoredConfig L) where
  toFun := ColoredConfig.pushB τ
  invFun := ColoredConfig.pushB τ.symm
  left_inv C := ColoredConfig.ext rfl rfl (funext fun b ↦ by simp [ColoredConfig.pushB])
  right_inv C := ColoredConfig.ext rfl rfl (funext fun b ↦ by simp [ColoredConfig.pushB])

@[simp]
private theorem ColoredConfig.mapPermB_a0 {n s t : ℕ} {L : HardLayout n s t}
    (τ : Equiv.Perm (Fin L.nB)) (C : ColoredConfig L) :
    (ColoredConfig.mapPermB τ C).a0 = C.a0 := rfl

@[simp]
private theorem ColoredConfig.mapPermB_redSet {n s t : ℕ} {L : HardLayout n s t}
    (τ : Equiv.Perm (Fin L.nB)) (C : ColoredConfig L) :
    (ColoredConfig.mapPermB τ C).redSet = C.redSet := rfl

@[simp]
private theorem ColoredConfig.mapPermB_blueMap {n s t : ℕ} {L : HardLayout n s t}
    (τ : Equiv.Perm (Fin L.nB)) (C : ColoredConfig L) (b : Fin L.nB) :
    (ColoredConfig.mapPermB τ C).blueMap b = C.blueMap (τ b) := rfl

/-- Colored-edge adjacency predicate (red star edges inside `A`, blue edges between `A` and `B`). -/
def ColoredConfig.isColoredEdge {n s t : ℕ} {L : HardLayout n s t}
    (C : ColoredConfig L) (x y : Fin n) : Bool :=
  match L.role x, L.role y with
  | .inA a, .inA a' => decide ((a = C.a0 ∧ a' ∈ C.redSet) ∨ (a' = C.a0 ∧ a ∈ C.redSet))
  | .inA a, .inB b => decide (C.blueMap b = a)
  | .inB b, .inA a => decide (C.blueMap b = a)
  | _, _ => false

/-- Evaluation of `ColoredConfig.isColoredEdge` on two vertices in `A`. -/
@[simp]
theorem ColoredConfig.isColoredEdge_vA {n s t : ℕ} {L : HardLayout n s t}
    (C : ColoredConfig L) (a a' : Fin L.nA) :
    C.isColoredEdge (L.vA a) (L.vA a') =
      decide ((a = C.a0 ∧ a' ∈ C.redSet) ∨ (a' = C.a0 ∧ a ∈ C.redSet)) := by
  simp [ColoredConfig.isColoredEdge]

/-- The set of `s` colored neighbors of `a ∈ A` in `Fin n`. -/
noncomputable def ColoredConfig.coloredNbrsA {n s t : ℕ} {L : HardLayout n s t}
    (C : ColoredConfig L) (a : Fin L.nA) : Finset (Fin n) :=
  (if a = C.a0 then C.redSet.image L.vA
   else if a ∈ C.redSet then {L.vA C.a0} else ∅) ∪
  (Finset.univ.filter fun b : Fin L.nB ↦ C.blueMap b = a).image L.vB

private theorem ColoredConfig.card_coloredNbrsA {n s t : ℕ} {L : HardLayout n s t}
    (C : ColoredConfig L) (a : Fin L.nA) : (C.coloredNbrsA a).card = s := by
  have hdisj : Disjoint
      (if a = C.a0 then C.redSet.image L.vA else if a ∈ C.redSet then {L.vA C.a0} else ∅)
      ((Finset.univ.filter fun b : Fin L.nB ↦ C.blueMap b = a).image L.vB) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw2 with ⟨b, -, rfl⟩
    split_ifs at hw1 with h1 h2
    · rcases Finset.mem_image.mp hw1 with ⟨a', -, hEq⟩
      have := congrArg L.role hEq; simp at this
    · rw [Finset.mem_singleton] at hw1
      have := congrArg L.role hw1; simp at this
    · simp at hw1
  rw [ColoredConfig.coloredNbrsA, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ L.vB_inj, C.blueMap_card a]
  unfold hardBlueDeg
  split_ifs with h1 h2
  · rw [Finset.card_image_of_injective _ L.vA_inj, C.redSet_card]; omega
  · simp; have := L.hs; omega
  · simp

private theorem ColoredConfig.mem_coloredNbrsA {n s t : ℕ} {L : HardLayout n s t}
    (C : ColoredConfig L) (a : Fin L.nA) (w : Fin n) :
    w ∈ C.coloredNbrsA a ↔ C.isColoredEdge (L.vA a) w = true := by
  simp only [ColoredConfig.coloredNbrsA, Finset.mem_union, ColoredConfig.isColoredEdge, L.role_vA]
  cases hr : L.role w with
  | inA a' =>
      have hw : w = L.vA a' := L.eq_vA_of_role hr
      subst hw
      have hnoB : L.vA a' ∉ (Finset.univ.filter fun b : Fin L.nB ↦ C.blueMap b = a).image L.vB := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨b, -, hEq⟩
        have := congrArg L.role hEq; simp at this
      simp only [hnoB, or_false, decide_eq_true_eq]
      split_ifs with h1 h2
      · subst h1
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, hEq⟩; exact Or.inl ⟨trivial, L.vA_inj hEq ▸ hx⟩
        · rintro (⟨-, ha'⟩ | ⟨rfl, ha'⟩)
          · exact ⟨a', ha', rfl⟩
          · exact absurd ha' C.a0_notMem
      · simp only [Finset.mem_singleton]
        constructor
        · intro h; exact Or.inr ⟨L.vA_inj h, h2⟩
        · rintro (⟨hEq, -⟩ | ⟨rfl, -⟩)
          · exact absurd hEq h1
          · rfl
      · simp only [Finset.notMem_empty, false_iff, not_or, not_and]
        exact ⟨fun h _ ↦ h1 h, fun _ h ↦ h2 h⟩
  | inB b =>
      have hw : w = L.vB b := L.eq_vB_of_role hr
      subst hw
      have hnoA : L.vB b ∉ (if a = C.a0 then C.redSet.image L.vA
          else if a ∈ C.redSet then {L.vA C.a0} else ∅) := by
        intro hmem
        split_ifs at hmem with h1 h2
        · rcases Finset.mem_image.mp hmem with ⟨x, -, hEq⟩
          have := congrArg L.role hEq; simp at this
        · rw [Finset.mem_singleton] at hmem
          have := congrArg L.role hmem; simp at this
        · simp at hmem
      simp only [hnoA, false_or, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      exact ⟨fun ⟨b', hb', hEq⟩ ↦ L.vB_inj hEq ▸ hb', fun h ↦ ⟨b, h, rfl⟩⟩
  | inSa _ _ | inSb _ _ | iso =>
      simp only [Bool.false_eq_true, iff_false, not_or]
      refine ⟨?_, ?_⟩
      · intro hmem
        split_ifs at hmem with h1 h2
        · rcases Finset.mem_image.mp hmem with ⟨x, -, hEq⟩
          rw [← hEq, L.role_vA] at hr; cases hr
        · rw [Finset.mem_singleton] at hmem; rw [hmem, L.role_vA] at hr; cases hr
        · simp at hmem
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨b, -, hEq⟩
        rw [← hEq, L.role_vB] at hr; cases hr

/-- Independent adjacency-list permutation space for all `a ∈ A` and `b ∈ B`. -/
abbrev PermSpace {n s t : ℕ} (L : HardLayout n s t) :=
  (∀ _ : Fin L.nA, Equiv.Perm (Fin (L.nA + s))) × (∀ _ : Fin L.nB, Equiv.Perm (Fin (t + 1)))

private def mkHardSimpleGraph {n s t : ℕ} (L : HardLayout n s t)
    (C : ColoredConfig L) : SimpleGraph (Fin n) where
  Adj x y := L.isBlackEdge x y = true ∨ C.isColoredEdge x y = true
  symm := ⟨fun x y h ↦ by
    rcases h with hb | hc
    · left; unfold HardLayout.isBlackEdge at hb ⊢
      cases hrx : L.role x <;> cases hry : L.role y <;> simp_all
    · right; unfold ColoredConfig.isColoredEdge at hc ⊢
      cases hrx : L.role x <;> cases hry : L.role y <;> simp_all [or_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases h with hb | hc
    · unfold HardLayout.isBlackEdge at hb
      cases hrx : L.role x <;> simp [hrx] at hb
    · unfold ColoredConfig.isColoredEdge at hc
      cases hx : L.role x with
      | inA a =>
          rw [hx] at hc
          simp only [decide_eq_true_eq, or_self] at hc
          exact C.a0_notMem (hc.1 ▸ hc.2)
      | _ => rw [hx] at hc; simp at hc⟩

private noncomputable def mkHardAdjList {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (w : Fin n) (i : ℕ) : Option (Fin n) :=
  match L.role w with
  | .inA a =>
      if hi : i < L.nA + s then
        let k := (π.1 a ⟨i, hi⟩).1
        if hk : k < L.nA then
          some (L.vSa a ⟨k, hk⟩)
        else
          have hk' : k - L.nA < ((C.coloredNbrsA a).sort (· ≤ ·)).length := by
            have hlt := (π.1 a ⟨i, hi⟩).2
            rw [Finset.length_sort, C.card_coloredNbrsA a]; omega
          some ((C.coloredNbrsA a).sort (· ≤ ·))[k - L.nA]
      else none
  | .inSa a _ => if i = 0 then some (L.vA a) else none
  | .inB b =>
      if hi : i < t + 1 then
        let k := (π.2 b ⟨i, hi⟩).1
        if hk : k < t then some (L.vSb b ⟨k, hk⟩) else some (L.vA (C.blueMap b))
      else none
  | .inSb b _ => if i = 0 then some (L.vB b) else none
  | .iso => none

private theorem mkHardAdjList_isSome {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (w : Fin n) (i : ℕ) :
    (mkHardAdjList L π C w i).isSome ↔ i < L.fixedDeg w := by
  unfold mkHardAdjList HardLayout.fixedDeg
  cases L.role w with
  | inA a =>
      by_cases hi : i < L.nA + s
      · simp only [hi, ↓reduceDIte, iff_true]
        by_cases hk : (π.1 a ⟨i, hi⟩).1 < L.nA <;> simp [hk]
      · simp [hi]
  | inSa a j => by_cases hi : i = 0 <;> simp [hi]
  | inB b =>
      by_cases hi : i < t + 1
      · simp only [hi, ↓reduceDIte, iff_true]
        by_cases hk : (π.2 b ⟨i, hi⟩).1 < t <;> simp [hk]
      · simp [hi]
  | inSb b j => by_cases hi : i = 0 <;> simp [hi]
  | iso => simp

private theorem mkHardAdjList_mem {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (w : Fin n) (i : ℕ) (u : Fin n)
    (hu : mkHardAdjList L π C w i = some u) : (mkHardSimpleGraph L C).Adj w u := by
  unfold mkHardAdjList at hu
  cases hw : L.role w with
  | inA a =>
      rw [hw] at hu; dsimp only at hu
      have hi : i < L.nA + s := by by_contra h; simp [h] at hu
      simp only [hi, ↓reduceDIte] at hu
      by_cases hk : (π.1 a ⟨i, hi⟩).1 < L.nA
      · simp only [hk, ↓reduceDIte, Option.some.injEq] at hu
        subst hu; left; simp [HardLayout.isBlackEdge, hw]
      · simp only [hk, ↓reduceDIte, Option.some.injEq] at hu
        subst hu; right
        have hlen : (π.1 a ⟨i, hi⟩).1 - L.nA < ((C.coloredNbrsA a).sort (· ≤ ·)).length := by
          have hlt := (π.1 a ⟨i, hi⟩).2
          rw [Finset.length_sort, C.card_coloredNbrsA a]; omega
        have hmem : ((C.coloredNbrsA a).sort (· ≤ ·))[(π.1 a ⟨i, hi⟩).1 - L.nA]'hlen ∈
            C.coloredNbrsA a := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
        rw [L.eq_vA_of_role hw]
        exact (C.mem_coloredNbrsA a _).mp hmem
  | inSa a j =>
      rw [hw] at hu; dsimp only at hu
      have hi : i = 0 := by by_contra h; simp [h] at hu
      simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hu; left; simp [HardLayout.isBlackEdge, hw]
  | inB b =>
      rw [hw] at hu; dsimp only at hu
      have hi : i < t + 1 := by by_contra h; simp [h] at hu
      simp only [hi, ↓reduceDIte] at hu
      by_cases hk : (π.2 b ⟨i, hi⟩).1 < t
      · simp only [hk, ↓reduceDIte, Option.some.injEq] at hu
        subst hu; left; simp [HardLayout.isBlackEdge, hw]
      · simp only [hk, ↓reduceDIte, Option.some.injEq] at hu
        subst hu; right; simp [ColoredConfig.isColoredEdge, hw]
  | inSb b j =>
      rw [hw] at hu; dsimp only at hu
      have hi : i = 0 := by by_contra h; simp [h] at hu
      simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hu; left; simp [HardLayout.isBlackEdge, hw]
  | iso => rw [hw] at hu; simp at hu

private theorem mkHardAdjList_inj {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (w : Fin n) (i j : ℕ) (u : Fin n)
    (hi : mkHardAdjList L π C w i = some u) (hj : mkHardAdjList L π C w j = some u) : i = j := by
  unfold mkHardAdjList at hi hj
  cases hw : L.role w with
  | inA a =>
      rw [hw] at hi hj; dsimp only at hi hj
      have hi1 : i < L.nA + s := by by_contra h; simp [h] at hi
      have hj1 : j < L.nA + s := by by_contra h; simp [h] at hj
      simp only [hi1, hj1, ↓reduceDIte] at hi hj
      by_cases hk1 : (π.1 a ⟨i, hi1⟩).1 < L.nA <;> by_cases hk2 : (π.1 a ⟨j, hj1⟩).1 < L.nA <;>
        simp only [hk1, hk2, ↓reduceDIte, Option.some.injEq] at hi hj
      · have hEq := L.vSa_inj a (hi.trans hj.symm)
        have hval : (π.1 a ⟨i, hi1⟩).1 = (π.1 a ⟨j, hj1⟩).1 :=
          congrArg (Fin.val : Fin L.nA → ℕ) hEq
        exact congrArg Fin.val ((π.1 a).injective (Fin.ext hval))
      · exfalso
        have hmem : L.vSa a ⟨(π.1 a ⟨i, hi1⟩).1, hk1⟩ ∈ C.coloredNbrsA a :=
          (hi.trans hj.symm) ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hc := (C.mem_coloredNbrsA a _).mp hmem
        simp [ColoredConfig.isColoredEdge] at hc
      · exfalso
        have hmem : L.vSa a ⟨(π.1 a ⟨j, hj1⟩).1, hk2⟩ ∈ C.coloredNbrsA a :=
          (hj.trans hi.symm) ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hc := (C.mem_coloredNbrsA a _).mp hmem
        simp [ColoredConfig.isColoredEdge] at hc
      · have hnodup : ((C.coloredNbrsA a).sort (· ≤ ·)).Nodup :=
          Finset.sort_nodup (C.coloredNbrsA a) (· ≤ ·)
        have hli : (π.1 a ⟨i, hi1⟩).1 - L.nA < ((C.coloredNbrsA a).sort (· ≤ ·)).length := by
          have := (π.1 a ⟨i, hi1⟩).2; rw [Finset.length_sort, C.card_coloredNbrsA a]; omega
        have hlj : (π.1 a ⟨j, hj1⟩).1 - L.nA < ((C.coloredNbrsA a).sort (· ≤ ·)).length := by
          have := (π.1 a ⟨j, hj1⟩).2; rw [Finset.length_sort, C.card_coloredNbrsA a]; omega
        have hidx : (π.1 a ⟨i, hi1⟩).1 - L.nA = (π.1 a ⟨j, hj1⟩).1 - L.nA :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨_, hli⟩) (a₂ := ⟨_, hlj⟩) (hi.trans hj.symm))
        have hkEq : (π.1 a ⟨i, hi1⟩).1 = (π.1 a ⟨j, hj1⟩).1 := by omega
        exact congrArg Fin.val ((π.1 a).injective (Fin.ext hkEq))
  | inSa _ _ =>
      rw [hw] at hi hj; dsimp only at hi hj
      have h1 : i = 0 := by by_contra h; simp [h] at hi
      have h2 : j = 0 := by by_contra h; simp [h] at hj
      exact h1.trans h2.symm
  | inB b =>
      rw [hw] at hi hj; dsimp only at hi hj
      have hi1 : i < t + 1 := by by_contra h; simp [h] at hi
      have hj1 : j < t + 1 := by by_contra h; simp [h] at hj
      simp only [hi1, hj1, ↓reduceDIte] at hi hj
      by_cases hk1 : (π.2 b ⟨i, hi1⟩).1 < t <;> by_cases hk2 : (π.2 b ⟨j, hj1⟩).1 < t <;>
        simp only [hk1, hk2, ↓reduceDIte, Option.some.injEq] at hi hj
      · have hEq := L.vSb_inj b (hi.trans hj.symm)
        have hval : (π.2 b ⟨i, hi1⟩).1 = (π.2 b ⟨j, hj1⟩).1 :=
          congrArg (Fin.val : Fin t → ℕ) hEq
        exact congrArg Fin.val ((π.2 b).injective (Fin.ext hval))
      · exfalso; have hEq := congrArg L.role (hi.trans hj.symm); simp at hEq
      · exfalso; have hEq := congrArg L.role (hi.trans hj.symm); simp at hEq
      · have h1 := (π.2 b ⟨i, hi1⟩).2; have h2 := (π.2 b ⟨j, hj1⟩).2
        have hkEq : (π.2 b ⟨i, hi1⟩).1 = (π.2 b ⟨j, hj1⟩).1 := by omega
        exact congrArg Fin.val ((π.2 b).injective (Fin.ext hkEq))
  | inSb _ _ =>
      rw [hw] at hi hj; dsimp only at hi hj
      have h1 : i = 0 := by by_contra h; simp [h] at hi
      have h2 : j = 0 := by by_contra h; simp [h] at hj
      exact h1.trans h2.symm
  | iso => rw [hw] at hi; simp at hi

private theorem mkHardSimpleGraph_ncard {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (w : Fin n) :
    ((mkHardSimpleGraph L C).neighborSet w).ncard = L.fixedDeg w := by
  have hcol_len : ∀ a, ((C.coloredNbrsA a).sort (· ≤ ·)).length = s := fun a ↦ by
    rw [Finset.length_sort, C.card_coloredNbrsA a]
  have hset : (mkHardSimpleGraph L C).neighborSet w = Set.range (fun i : Fin (L.fixedDeg w) ↦
      Option.get _ ((mkHardAdjList_isSome L π C w i.1).mpr i.2)) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_range]
    constructor
    · intro hadj
      rcases hadj with hb | hc
      · unfold HardLayout.isBlackEdge at hb
        cases hw : L.role w with
        | inA a =>
            rw [hw] at hb
            cases hu : L.role u with
            | inSa a' j =>
                rw [hu] at hb
                have ha : a = a' := of_decide_eq_true hb; subst ha
                rw [L.eq_vSa_of_role hu]
                let idx := (π.1 a).symm ⟨j.1, by omega⟩
                refine ⟨⟨idx.1, by rw [HardLayout.fixedDeg, hw]; exact idx.2⟩, ?_⟩
                apply Option.some.inj; rw [Option.some_get]
                simp [mkHardAdjList, hw, idx, j.2]
            | _ => rw [hu] at hb; simp at hb
        | inSa a _ =>
            rw [hw] at hb
            cases hu : L.role u with
            | inA a' =>
                rw [hu] at hb; have ha : a' = a := of_decide_eq_true hb; subst ha
                rw [L.eq_vA_of_role hu]
                refine ⟨⟨0, by simp [HardLayout.fixedDeg, hw]⟩, ?_⟩
                apply Option.some.inj; rw [Option.some_get]; simp [mkHardAdjList, hw]
            | _ => rw [hu] at hb; simp at hb
        | inB b =>
            rw [hw] at hb
            cases hu : L.role u with
            | inSb b' j =>
                rw [hu] at hb; have hb' : b = b' := of_decide_eq_true hb; subst hb'
                rw [L.eq_vSb_of_role hu]
                let idx := (π.2 b).symm ⟨j.1, by omega⟩
                refine ⟨⟨idx.1, by rw [HardLayout.fixedDeg, hw]; exact idx.2⟩, ?_⟩
                apply Option.some.inj; rw [Option.some_get]
                simp [mkHardAdjList, hw, idx, idx.2, j.2]
            | _ => rw [hu] at hb; simp at hb
        | inSb b _ =>
            rw [hw] at hb
            cases hu : L.role u with
            | inB b' =>
                rw [hu] at hb; have hb' : b' = b := of_decide_eq_true hb; subst hb'
                rw [L.eq_vB_of_role hu]
                refine ⟨⟨0, by simp [HardLayout.fixedDeg, hw]⟩, ?_⟩
                apply Option.some.inj; rw [Option.some_get]; simp [mkHardAdjList, hw]
            | _ => rw [hu] at hb; simp at hb
        | iso => rw [hw] at hb; simp at hb
      · cases hw : L.role w with
        | inA a =>
            rw [L.eq_vA_of_role hw] at hc ⊢
            have hmem : u ∈ (C.coloredNbrsA a).sort (· ≤ ·) :=
              (Finset.mem_sort (· ≤ ·)).mpr ((C.mem_coloredNbrsA a u).mpr hc)
            obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp hmem
            have hk' : k < s := by rw [← hcol_len a]; exact hk
            let idx := (π.1 a).symm ⟨L.nA + k, by omega⟩
            refine ⟨⟨idx.1, by rw [HardLayout.fixedDeg, L.role_vA]; exact idx.2⟩, ?_⟩
            apply Option.some.inj; rw [Option.some_get]
            have hnotlt : ¬ (L.nA + k) < L.nA := by omega
            have hpi : π.1 a ⟨idx.1, idx.2⟩ = ⟨L.nA + k, by omega⟩ :=
              (π.1 a).apply_symm_apply _
            simp only [mkHardAdjList, L.role_vA, idx.2, ↓reduceDIte, hpi, hnotlt,
              Nat.add_sub_cancel_left]
            exact congrArg some hku
        | inB b =>
            unfold ColoredConfig.isColoredEdge at hc; rw [hw] at hc
            cases hu : L.role u with
            | inA a =>
                rw [hu] at hc; have hba : C.blueMap b = a := of_decide_eq_true hc
                rw [L.eq_vA_of_role hu]
                let idx := (π.2 b).symm ⟨t, by omega⟩
                refine ⟨⟨idx.1, by rw [HardLayout.fixedDeg, hw]; exact idx.2⟩, ?_⟩
                apply Option.some.inj; rw [Option.some_get]
                simp [mkHardAdjList, hw, idx, idx.2, hba]
            | _ => rw [hu] at hc; simp at hc
        | inSa _ _ | inSb _ _ | iso =>
            unfold ColoredConfig.isColoredEdge at hc; rw [hw] at hc; simp at hc
    · rintro ⟨i, rfl⟩; exact mkHardAdjList_mem L π C w i.1 _ (Option.some_get _).symm
  rw [hset, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    dsimp only at hij
    exact Fin.ext (mkHardAdjList_inj L π C w i.1 j.1 _ (Option.some_get _).symm
      (hij.symm ▸ (Option.some_get _).symm))

/-- Construct the concrete `GraphInput n` determined by `(π, C)`. -/
noncomputable def mkHardGraph {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) : GraphInput n where
  graph := mkHardSimpleGraph L C
  adjList := mkHardAdjList L π C
  adjList_isSome_iff w i := by
    rw [mkHardSimpleGraph_ncard L π C w]; exact mkHardAdjList_isSome L π C w i
  adjList_mem := mkHardAdjList_mem L π C
  adjList_inj := mkHardAdjList_inj L π C

/-- Adjacency characterization of `mkHardGraph L π C`. -/
theorem mkHardGraph_adj {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (x y : Fin n) :
    (mkHardGraph L π C).graph.Adj x y ↔
      L.isBlackEdge x y = true ∨ C.isColoredEdge x y = true :=
  Iff.rfl

/-- Every vertex has deterministic degree `L.fixedDeg w` in `mkHardGraph L π C`. -/
theorem mkHardGraph_deg {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) (w : Fin n) :
    (mkHardGraph L π C).deg w = L.fixedDeg w := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnone : (mkHardGraph L π C).adjList w ((mkHardGraph L π C).deg w) = none :=
      (mkHardGraph L π C).adjList_none_of_ge le_rfl
    have hsome : ((mkHardGraph L π C).adjList w ((mkHardGraph L π C).deg w)).isSome :=
      (mkHardAdjList_isSome L π C w _).mpr hlt
    simp [hnone] at hsome
  · have hsome : ((mkHardGraph L π C).adjList w (L.fixedDeg w)).isSome :=
      (mkHardGraph L π C).adjList_isSome_of_lt hgt
    have hlt := (mkHardAdjList_isSome L π C w (L.fixedDeg w)).mp hsome
    exact Nat.lt_irrefl _ hlt

/-- Black-slot adjacency-list entry at `w ∈ A`. -/
theorem mkHardGraph_adjList_inA_black {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} {a : Fin L.nA} (hw : L.role w = .inA a)
    {i : ℕ} (hi : i < L.nA + s) (hk : (π.1 a ⟨i, hi⟩).1 < L.nA) :
    (mkHardGraph L π C).adjList w i = some (L.vSa a ⟨(π.1 a ⟨i, hi⟩).1, hk⟩) := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw, hi, hk]

/-- Out-of-bounds adjacency-list entry at `w ∈ A`. -/
theorem mkHardGraph_adjList_inA_none {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} {a : Fin L.nA} (hw : L.role w = .inA a)
    {i : ℕ} (hi : ¬ i < L.nA + s) :
    (mkHardGraph L π C).adjList w i = none := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw, hi]

/-- Black-slot adjacency-list entry at `w ∈ B`. -/
theorem mkHardGraph_adjList_inB_black {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} {b : Fin L.nB} (hw : L.role w = .inB b)
    {i : ℕ} (hi : i < t + 1) (hk : (π.2 b ⟨i, hi⟩).1 < t) :
    (mkHardGraph L π C).adjList w i = some (L.vSb b ⟨(π.2 b ⟨i, hi⟩).1, hk⟩) := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw, hi, hk]

/-- Out-of-bounds adjacency-list entry at `w ∈ B`. -/
theorem mkHardGraph_adjList_inB_none {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} {b : Fin L.nB} (hw : L.role w = .inB b)
    {i : ℕ} (hi : ¬ i < t + 1) :
    (mkHardGraph L π C).adjList w i = none := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw, hi]

/-- Adjacency-list entry at `w ∈ S_a`. -/
theorem mkHardGraph_adjList_inSa {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} {a j : Fin L.nA}
    (hw : L.role w = .inSa a j) (i : ℕ) :
    (mkHardGraph L π C).adjList w i = if i = 0 then some (L.vA a) else none := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw]

/-- Adjacency-list entry at `w ∈ S_b`. -/
theorem mkHardGraph_adjList_inSb {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} {b : Fin L.nB} {j : Fin t}
    (hw : L.role w = .inSb b j) (i : ℕ) :
    (mkHardGraph L π C).adjList w i = if i = 0 then some (L.vB b) else none := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw]

/-- Adjacency-list entry at an isolated vertex. -/
theorem mkHardGraph_adjList_iso {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) {w : Fin n} (hw : L.role w = .iso) (i : ℕ) :
    (mkHardGraph L π C).adjList w i = none := by
  change mkHardAdjList L π C w i = _
  simp [mkHardAdjList, hw]

/-- Every hard graph realization `mkHardGraph L π C` is acyclic (a forest). -/
theorem mkHardGraph_isAcyclic {n s t : ℕ} (L : HardLayout n s t)
    (π : PermSpace L) (C : ColoredConfig L) : (mkHardGraph L π C).graph.IsAcyclic := by
  let lvl : Fin n → ℕ := fun w ↦
    match L.role w with
    | .inA a => if a = C.a0 then 0 else 1
    | .inB _ => 2
    | .inSa _ _ => 3
    | .inSb _ _ => 3
    | .iso => 4
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq lvl ?_
  intro v u₁ u₂ hu₁ hu₂ hl₁ hl₂
  rw [mkHardGraph_adj] at hu₁ hu₂
  cases hv : L.role v with
  | inA a =>
      by_cases ha : a = C.a0
      · have hl1' : lvl u₁ = 0 := by simp [lvl, hv, ha] at hl₁; omega
        cases hu1 : L.role u₁ with
        | inA a₁ =>
            simp only [lvl, hu1] at hl1'
            have ha1 : a₁ = C.a0 := by
              by_cases h : a₁ = C.a0
              · exact h
              · simp [h] at hl1'
            rcases hu₁ with hb | hc
            · simp [HardLayout.isBlackEdge, hv, hu1] at hb
            · simp only [ColoredConfig.isColoredEdge, hv, hu1, ha, ha1, true_and, or_self,
                decide_eq_true_eq] at hc
              exact absurd hc C.a0_notMem
        | _ => simp [lvl, hu1] at hl1'
      · have honly : ∀ u, (L.isBlackEdge v u = true ∨ C.isColoredEdge v u = true) →
            lvl u ≤ lvl v → u = L.vA C.a0 := by
          intro u hu hl
          simp only [lvl, hv, ha, ↓reduceIte] at hl
          cases hru : L.role u with
          | inA a' =>
              rcases hu with hb | hc
              · simp [HardLayout.isBlackEdge, hv, hru] at hb
              · simp only [ColoredConfig.isColoredEdge, hv, hru, ha, false_and, false_or,
                  decide_eq_true_eq] at hc
                exact (L.eq_vA_of_role hru).trans (congrArg L.vA hc.1)
          | _ => simp [hru] at hl
        exact (honly u₁ hu₁ hl₁).trans (honly u₂ hu₂ hl₂).symm
  | inB b =>
      have honly : ∀ u, (L.isBlackEdge v u = true ∨ C.isColoredEdge v u = true) →
          lvl u ≤ lvl v → u = L.vA (C.blueMap b) := by
        intro u hu hl
        simp only [lvl, hv] at hl
        cases hru : L.role u with
        | inA a' =>
            rcases hu with hb | hc
            · simp [HardLayout.isBlackEdge, hv, hru] at hb
            · simp only [ColoredConfig.isColoredEdge, hv, hru, decide_eq_true_eq] at hc
              exact (L.eq_vA_of_role hru).trans (congrArg L.vA hc.symm)
        | inB _ =>
            rcases hu with hb | hc
            · simp [HardLayout.isBlackEdge, hv, hru] at hb
            · simp [ColoredConfig.isColoredEdge, hv, hru] at hc
        | _ => simp [hru] at hl
      exact (honly u₁ hu₁ hl₁).trans (honly u₂ hu₂ hl₂).symm
  | inSa a _ =>
      have honly : ∀ u, (L.isBlackEdge v u = true ∨ C.isColoredEdge v u = true) → u = L.vA a := by
        intro u hu
        rcases hu with hb | hc
        · unfold HardLayout.isBlackEdge at hb; rw [hv] at hb
          cases hru : L.role u with
          | inA a' =>
              rw [hru] at hb
              exact (L.eq_vA_of_role hru).trans (congrArg L.vA (of_decide_eq_true hb))
          | _ => rw [hru] at hb; simp at hb
        · simp [ColoredConfig.isColoredEdge, hv] at hc
      exact (honly u₁ hu₁).trans (honly u₂ hu₂).symm
  | inSb b _ =>
      have honly : ∀ u, (L.isBlackEdge v u = true ∨ C.isColoredEdge v u = true) → u = L.vB b := by
        intro u hu
        rcases hu with hb | hc
        · unfold HardLayout.isBlackEdge at hb; rw [hv] at hb
          cases hru : L.role u with
          | inB b' =>
              rw [hru] at hb
              exact (L.eq_vB_of_role hru).trans (congrArg L.vB (of_decide_eq_true hb))
          | _ => rw [hru] at hb; simp at hb
        · simp [ColoredConfig.isColoredEdge, hv] at hc
      exact (honly u₁ hu₁).trans (honly u₂ hu₂).symm
  | iso =>
      rcases hu₁ with hb | hc
      · simp [HardLayout.isBlackEdge, hv] at hb
      · simp [ColoredConfig.isColoredEdge, hv] at hc

/-! ### Part 3: Conditional red-edge symmetry and single-probe colored-edge bounds -/

/-- The configurations in which `{u, v}` is a red edge. -/
noncomputable def redEdgeConfigs {n s t : ℕ} (L : HardLayout n s t) (u v : Fin L.nA) :
    Finset (ColoredConfig L) :=
  Finset.univ.filter fun C ↦ (C.a0 = u ∧ v ∈ C.redSet) ∨ (C.a0 = v ∧ u ∈ C.redSet)

/-- Membership characterization for `redEdgeConfigs`. -/
@[simp]
theorem mem_redEdgeConfigs_iff {n s t : ℕ} {L : HardLayout n s t} {u v : Fin L.nA}
    {C : ColoredConfig L} :
    C ∈ redEdgeConfigs L u v ↔ (C.a0 = u ∧ v ∈ C.redSet) ∨ (C.a0 = v ∧ u ∈ C.redSet) := by
  simp [redEdgeConfigs]

/-- Exactly half of `redEdgeConfigs L u v` have `a0 = u`, and half have `a0 = v`. -/
theorem card_redEdgeConfigs_center_half {n s t : ℕ} (L : HardLayout n s t)
    {u v : Fin L.nA} (huv : u ≠ v) :
    2 * ((redEdgeConfigs L u v).filter fun C ↦ C.a0 = u).card = (redEdgeConfigs L u v).card ∧
    2 * ((redEdgeConfigs L u v).filter fun C ↦ C.a0 = v).card = (redEdgeConfigs L u v).card := by
  let S_u := (redEdgeConfigs L u v).filter fun C ↦ C.a0 = u
  let S_v := (redEdgeConfigs L u v).filter fun C ↦ C.a0 = v
  have hpart : redEdgeConfigs L u v = S_u ∪ S_v := by
    ext C
    simp only [S_u, S_v, redEdgeConfigs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj : Disjoint S_u S_v := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbij : S_u.card = S_v.card := by
    let σ := ColoredConfig.mapPermA (L := L) (Equiv.swap u v)
    refine Finset.card_bij (fun C _ ↦ σ C) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro C hC
      simp only [S_u, S_v, redEdgeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      rcases hC with ⟨⟨-, hv⟩ | ⟨hvu, -⟩, hu0⟩
      · refine ⟨Or.inr ⟨by simp [σ, hu0], ?_⟩, by simp [σ, hu0]⟩
        simp only [σ, ColoredConfig.mapPermA_redSet, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨v, hv, Equiv.swap_apply_right u v⟩
      · exact absurd (hu0.symm.trans hvu) huv
    · intro C hC
      simp only [S_v, redEdgeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨⟨huv', -⟩ | ⟨-, hu⟩, hv0⟩
      · exact absurd (hv0.symm.trans huv') huv.symm
      · refine ⟨σ C, ?_, ?_⟩
        · simp only [S_u, redEdgeConfigs, Finset.mem_filter, Finset.mem_univ, true_and,
            σ, ColoredConfig.mapPermA_a0, ColoredConfig.mapPermA_redSet, Finset.mem_map,
            Equiv.coe_toEmbedding, hv0]
          exact ⟨Or.inl ⟨Equiv.swap_apply_right u v, ⟨u, hu, Equiv.swap_apply_left u v⟩⟩,
            Equiv.swap_apply_right u v⟩
        · apply ColoredConfig.ext
          · simp [σ]
          · ext z; simp [σ]
          · funext x; simp [σ]
  have htot : (redEdgeConfigs L u v).card = S_u.card + S_v.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  change 2 * S_u.card = (redEdgeConfigs L u v).card ∧ 2 * S_v.card = (redEdgeConfigs L u v).card
  omega

private theorem card_redEdgeConfigs_blue_le {n s t : ℕ} (L : HardLayout n s t)
    (u v a : Fin L.nA) (b : Fin L.nB) :
    t * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card ≤
      (redEdgeConfigs L u v).card := by
  have hsymB : ∀ b' : Fin L.nB,
      ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b' = a).card =
      ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card := by
    intro b'
    let τ := ColoredConfig.mapPermB (L := L) (Equiv.swap b b')
    refine Finset.card_bij (fun C _ ↦ τ C) ?_ (fun _ _ _ _ h ↦ τ.injective h) ?_
    · intro C hC
      simp only [Finset.mem_filter, redEdgeConfigs, Finset.mem_univ, true_and, τ,
        ColoredConfig.mapPermB_a0, ColoredConfig.mapPermB_redSet, ColoredConfig.mapPermB_blueMap,
        Equiv.swap_apply_left] at hC ⊢
      exact hC
    · intro C hC
      refine ⟨τ C, ?_, ?_⟩
      · simp only [Finset.mem_filter, redEdgeConfigs, Finset.mem_univ, true_and, τ,
          ColoredConfig.mapPermB_a0, ColoredConfig.mapPermB_redSet, ColoredConfig.mapPermB_blueMap,
          Equiv.swap_apply_right] at hC ⊢
        exact hC
      · apply ColoredConfig.ext
        · rfl
        · rfl
        · funext x; simp [τ]
  have hsumB : L.nB * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card ≤
      s * (redEdgeConfigs L u v).card := by
    calc L.nB * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card
        = ∑ b' : Fin L.nB,
            ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b' = a).card := by
              rw [Finset.sum_congr rfl fun b' _ ↦ hsymB b', Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ C ∈ redEdgeConfigs L u v,
            (Finset.univ.filter fun b' : Fin L.nB ↦ C.blueMap b' = a).card := by
              simp only [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ _C ∈ redEdgeConfigs L u v, s := by
              refine Finset.sum_le_sum fun C _ ↦ ?_
              rw [C.blueMap_card a]; unfold hardBlueDeg; split_ifs <;> omega
      _ = s * (redEdgeConfigs L u v).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hst : s * t ≤ L.nB := by have := L.hs; have := L.ht; have := L.nB_eq; nlinarith
  have hmul : s * (t * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card) ≤
      s * (redEdgeConfigs L u v).card := by
    calc s * (t * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card)
        = (s * t) * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card := by ring
      _ ≤ L.nB * ((redEdgeConfigs L u v).filter fun C ↦ C.blueMap b = a).card :=
            Nat.mul_le_mul_right _ hst
      _ ≤ s * (redEdgeConfigs L u v).card := hsumB
  exact Nat.le_of_mul_le_mul_left hmul (by have := L.hs; omega)

private theorem card_redEdgeConfigs_third_red {n s t : ℕ} (L : HardLayout n s t)
    {c d w : Fin L.nA} (hcd : c ≠ d) (hwc : w ≠ c) (hwd : w ≠ d) :
    (L.nA - 2) * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c ∧ w ∈ C.redSet).card =
      (s - 1) * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c).card := by
  let Base := (redEdgeConfigs L c d).filter fun C ↦ C.a0 = c
  let Wset := (Finset.univ.erase c).erase d
  have hWcard : Wset.card = L.nA - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    omega
  have hsym : ∀ w' ∈ Wset,
      (Base.filter fun C ↦ w' ∈ C.redSet).card = (Base.filter fun C ↦ w ∈ C.redSet).card := by
    intro w' hw'
    have hw'd : w' ≠ d := Finset.ne_of_mem_erase hw'
    have hw'c : w' ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw')
    let σ := ColoredConfig.mapPermA (L := L) (Equiv.swap w w')
    have hfix_c : Equiv.swap w w' c = c := Equiv.swap_apply_of_ne_of_ne hwc.symm hw'c.symm
    have hfix_d : Equiv.swap w w' d = d := Equiv.swap_apply_of_ne_of_ne hwd.symm hw'd.symm
    have hmem_base : ∀ C, C ∈ Base → σ C ∈ Base := by
      intro C hC
      simp only [Base, redEdgeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      rcases hC with ⟨⟨-, hd⟩ | ⟨hdc, -⟩, hc0⟩
      · refine ⟨Or.inl ⟨by simp [σ, hc0, hfix_c], ?_⟩, by simp [σ, hc0, hfix_c]⟩
        simp only [σ, ColoredConfig.mapPermA_redSet, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨d, hd, hfix_d⟩
      · exact absurd (hc0.symm.trans hdc) hcd
    refine Finset.card_bij (fun C _ ↦ σ C) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro C hC
      rw [Finset.mem_filter] at hC ⊢
      refine ⟨hmem_base C hC.1, ?_⟩
      simp only [σ, ColoredConfig.mapPermA_redSet, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨w', hC.2, Equiv.swap_apply_right w w'⟩
    · intro C hC
      rw [Finset.mem_filter] at hC
      refine ⟨σ C, Finset.mem_filter.mpr ⟨hmem_base C hC.1, ?_⟩, ?_⟩
      · simp only [σ, ColoredConfig.mapPermA_redSet, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨w, hC.2, Equiv.swap_apply_left w w'⟩
      · apply ColoredConfig.ext
        · simp [σ]
        · ext z; simp [σ]
        · funext x; simp [σ]
  have hfilt_eq : ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c ∧ w ∈ C.redSet) =
      Base.filter fun C ↦ w ∈ C.redSet := by
    ext C; simp only [Base, Finset.mem_filter]; tauto
  rw [hfilt_eq]
  calc (L.nA - 2) * (Base.filter fun C ↦ w ∈ C.redSet).card
      = ∑ w' ∈ Wset, (Base.filter fun C ↦ w' ∈ C.redSet).card := by
          rw [Finset.sum_congr rfl hsym, Finset.sum_const, hWcard, smul_eq_mul]
    _ = ∑ C ∈ Base, (Wset.filter fun w' ↦ w' ∈ C.redSet).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ = ∑ _C ∈ Base, (s - 1) := by
          refine Finset.sum_congr rfl fun C hC ↦ ?_
          simp only [Base, redEdgeConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hC
          rcases hC with ⟨⟨-, hd⟩ | ⟨hdc, -⟩, hc0⟩
          · have hset : (Wset.filter fun w' ↦ w' ∈ C.redSet) = C.redSet.erase d := by
              ext z
              simp only [Wset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun ⟨⟨hzd, _⟩, hz⟩ ↦ ⟨hzd, hz⟩,
                fun ⟨hzd, hz⟩ ↦ ⟨⟨hzd, fun h ↦ C.a0_notMem ((hc0.trans h.symm) ▸ hz)⟩, hz⟩⟩
            rw [hset, Finset.card_erase_of_mem hd, C.redSet_card]
          · exact absurd (hc0.symm.trans hdc) hcd
    _ = (s - 1) * Base.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Claim B (single adjacency-matrix probe)**: for any fixed pair `(x, y)` other than
`{vA u, vA v}`, at most a `1 / t` fraction of `C ∈ redEdgeConfigs L u v` make `(x, y)` a colored
edge. -/
theorem card_redEdgeConfigs_isColoredEdge_le {n s t : ℕ} (L : HardLayout n s t)
    {u v : Fin L.nA} (huv : u ≠ v) (x y : Fin n)
    (hne1 : ¬ (x = L.vA u ∧ y = L.vA v)) (hne2 : ¬ (x = L.vA v ∧ y = L.vA u)) :
    t * ((redEdgeConfigs L u v).filter fun C ↦ C.isColoredEdge x y = true).card ≤
      (redEdgeConfigs L u v).card := by
  have hhalf := card_redEdgeConfigs_center_half L huv
  unfold ColoredConfig.isColoredEdge
  cases hx : L.role x with
  | inA a =>
      cases hy : L.role y with
      | inA a' =>
          have hx_eq : x = L.vA a := L.eq_vA_of_role hx
          have hy_eq : y = L.vA a' := L.eq_vA_of_role hy
          have hbound_third : ∀ (c d w : Fin L.nA), (c = u ∧ d = v) ∨ (c = v ∧ d = u) →
              w ≠ c → w ≠ d →
              t * ((redEdgeConfigs L u v).filter fun C ↦ C.a0 = c ∧ w ∈ C.redSet).card ≤
                (redEdgeConfigs L u v).card := by
            intro c d w hcd_uv hwc hwd
            have hcd : c ≠ d := by
              rcases hcd_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
            have hred_eq : redEdgeConfigs L u v = redEdgeConfigs L c d := by
              rcases hcd_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · ext C; simp only [redEdgeConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
                tauto
            have hcnt := card_redEdgeConfigs_third_red L hcd hwc hwd
            have hhalf_c : 2 * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c).card =
                (redEdgeConfigs L c d).card := by
              rcases hcd_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hhalf.1
              · rw [← hred_eq]; exact hhalf.2
            have h2t : t * (s - 1) ≤ 2 * (L.nA - 2) := by
              have := L.hs; have := L.ht; have := L.two_le_nA
              zify [show 1 ≤ s by omega, show 2 ≤ L.nA by omega]
              nlinarith
            rw [hred_eq]
            have hmul : (2 * (L.nA - 2)) *
                  (t * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c ∧ w ∈ C.redSet).card) ≤
                (2 * (L.nA - 2)) * (redEdgeConfigs L c d).card := by
              calc (2 * (L.nA - 2)) *
                    (t * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c ∧ w ∈ C.redSet).card)
                  = 2 * t * ((L.nA - 2) *
                      ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c ∧ w ∈ C.redSet).card) := by
                        ring
                _ = 2 * t * ((s - 1) * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c).card) := by
                      rw [hcnt]
                _ = (t * (s - 1)) * (2 * ((redEdgeConfigs L c d).filter fun C ↦ C.a0 = c).card) :=
                      by ring
                _ = (t * (s - 1)) * (redEdgeConfigs L c d).card := by rw [hhalf_c]
                _ ≤ (2 * (L.nA - 2)) * (redEdgeConfigs L c d).card := Nat.mul_le_mul_right _ h2t
            exact Nat.le_of_mul_le_mul_left hmul (by have := L.two_le_nA; omega)
          have hpair : ∀ (p q : Fin L.nA),
              ((p = u ∧ q ≠ u ∧ q ≠ v) ∨ (p = v ∧ q ≠ v ∧ q ≠ u)) →
              t * ((redEdgeConfigs L u v).filter fun C ↦
                decide ((p = C.a0 ∧ q ∈ C.redSet) ∨ (q = C.a0 ∧ p ∈ C.redSet)) = true).card ≤
                (redEdgeConfigs L u v).card := by
            intro p q hpq
            have hq_ne : q ≠ u ∧ q ≠ v := by
              rcases hpq with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> exact ⟨by assumption, by assumption⟩
            have hfilt : ((redEdgeConfigs L u v).filter fun C ↦
                  decide ((p = C.a0 ∧ q ∈ C.redSet) ∨ (q = C.a0 ∧ p ∈ C.redSet)) = true) =
                ((redEdgeConfigs L u v).filter fun C ↦ C.a0 = p ∧ q ∈ C.redSet) := by
              ext C; simp only [Finset.mem_filter, decide_eq_true_eq]
              constructor
              · rintro ⟨hC, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
                · exact ⟨hC, h1.symm, h2⟩
                · exfalso; rcases (Finset.mem_filter.mp hC).2 with ⟨h0, -⟩ | ⟨h0, -⟩
                  · exact hq_ne.1 (h1.trans h0)
                  · exact hq_ne.2 (h1.trans h0)
              · rintro ⟨hC, h1, h2⟩; exact ⟨hC, Or.inl ⟨h1.symm, h2⟩⟩
            rw [hfilt]
            rcases hpq with ⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩
            · rw [hp]; exact hbound_third u v q (Or.inl ⟨rfl, rfl⟩) h1 h2
            · rw [hp]; exact hbound_third v u q (Or.inr ⟨rfl, rfl⟩) h1 h2
          have hsym_filt : ∀ p q : Fin L.nA,
              ((redEdgeConfigs L u v).filter fun C ↦
                decide ((p = C.a0 ∧ q ∈ C.redSet) ∨ (q = C.a0 ∧ p ∈ C.redSet)) = true) =
              ((redEdgeConfigs L u v).filter fun C ↦
                decide ((q = C.a0 ∧ p ∈ C.redSet) ∨ (p = C.a0 ∧ q ∈ C.redSet)) = true) := by
            intro p q; ext C; simp only [Finset.mem_filter, decide_eq_true_eq]; tauto
          by_cases ha_eq : a = a'
          · subst ha_eq
            have hempty : ((redEdgeConfigs L u v).filter fun C ↦
                decide ((a = C.a0 ∧ a ∈ C.redSet) ∨ (a = C.a0 ∧ a ∈ C.redSet)) = true) = ∅ := by
              ext C; simp only [Finset.mem_filter, decide_eq_true_eq, or_self,
                Finset.notMem_empty, iff_false, not_and]
              intro _ h1 h2; exact C.a0_notMem (h1 ▸ h2)
            rw [hempty]; simp
          · by_cases ha_u : a = u
            · rw [ha_u]
              exact hpair u a' (Or.inl ⟨rfl, fun h ↦ ha_eq (ha_u.trans h.symm),
                fun h ↦ hne1 ⟨ha_u ▸ hx_eq, h ▸ hy_eq⟩⟩)
            · by_cases ha_v : a = v
              · rw [ha_v]
                exact hpair v a' (Or.inr ⟨rfl, fun h ↦ ha_eq (ha_v.trans h.symm),
                  fun h ↦ hne2 ⟨ha_v ▸ hx_eq, h ▸ hy_eq⟩⟩)
              · by_cases ha'_u : a' = u
                · rw [ha'_u, hsym_filt]
                  exact hpair u a (Or.inl ⟨rfl, ha_u, ha_v⟩)
                · by_cases ha'_v : a' = v
                  · rw [ha'_v, hsym_filt]
                    exact hpair v a (Or.inr ⟨rfl, ha_v, ha_u⟩)
                  · have hempty : ((redEdgeConfigs L u v).filter fun C ↦
                        decide ((a = C.a0 ∧ a' ∈ C.redSet) ∨ (a' = C.a0 ∧ a ∈ C.redSet)) = true) =
                        ∅ := by
                      ext C; simp only [Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty,
                        iff_false, not_and]
                      intro hC h
                      rcases (Finset.mem_filter.mp hC).2 with ⟨h0, -⟩ | ⟨h0, -⟩
                      · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
                        · exact ha_u (h1.trans h0)
                        · exact ha'_u (h1.trans h0)
                      · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
                        · exact ha_v (h1.trans h0)
                        · exact ha'_v (h1.trans h0)
                    rw [hempty]; simp
      | inB b => simpa using card_redEdgeConfigs_blue_le L u v a b
      | _ => simp
  | inB b =>
      cases hy : L.role y with
      | inA a => simpa using card_redEdgeConfigs_blue_le L u v a b
      | _ => simp
  | _ => simp

end Papers.arxiv_2501_02136
