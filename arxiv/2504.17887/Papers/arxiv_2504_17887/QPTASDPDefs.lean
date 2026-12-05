module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASComb3
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Definitions and Finite Tabulation Primitives for the QPTAS

Defines the finite enumeration primitives in `Cslib.Algorithms.Lean.TimeM ℕ` (`tabulateAllM`,
`findFirstAllM`), profile-level cost invariants (`Profile1OK`, `Profile2OK`), transition candidate
functions (`candMerge1`, `candSplit1`, `candSplit2MFork`, `candSplit2LeftFirst`,
`candSplit2RightFirst`), and the bottom-up dynamic program (`dpCluster1M`, `dpCluster2M`,
`dpRootM`) over a balanced 2-boundary cluster decomposition.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section TabulationPrimitives

universe u

/-- Iteratively folds `f : α → Option (β × γ)` over a list `l`, inserting produced entries into
a lookup table `β → Option γ` while charging `stepCost` ticks per element in `TimeM ℕ`. -/
def tabulateListM {α β γ : Type*} [DecidableEq β] (stepCost : ℕ) (f : α → Option (β × γ))
    (init : β → Option γ) : List α → TimeM ℕ (β → Option γ)
  | [] => do
    TimeM.tick 1
    pure init
  | x :: xs => do
    let tbl ← tabulateListM stepCost f init xs
    TimeM.tick stepCost
    match f x with
    | none => pure tbl
    | some (b, g) => pure (fun b' ↦ if b' = b then some g else tbl b')

theorem tabulateListM_time {α β γ : Type*} [DecidableEq β] (stepCost : ℕ)
    (f : α → Option (β × γ)) (init : β → Option γ) (l : List α) :
    (tabulateListM stepCost f init l).time = l.length * stepCost + 1 := by
  induction l with
  | nil => simp [tabulateListM, TimeM.time_tick]
  | cons x xs ih =>
    simp only [tabulateListM, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    cases f x <;> simp [TimeM.time_pure] <;> ring

theorem tabulateListM_sound {α β γ : Type*} [DecidableEq β] (stepCost : ℕ)
    (f : α → Option (β × γ)) (init : β → Option γ) (l : List α) {b : β} {g : γ}
    (h : (tabulateListM stepCost f init l).ret b = some g) :
    init b = some g ∨ ∃ x ∈ l, f x = some (b, g) := by
  induction l with
  | nil =>
    simp only [tabulateListM, TimeM.ret_bind, TimeM.ret_pure] at h
    exact Or.inl h
  | cons x xs ih =>
    simp only [tabulateListM, TimeM.ret_bind] at h
    cases hfx : f x with
    | none =>
      rw [hfx] at h
      simp only [TimeM.ret_pure] at h
      rcases ih h with h0 | ⟨y, hy, hfy⟩
      · exact Or.inl h0
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
    | some bg =>
      rw [hfx] at h
      simp only [TimeM.ret_pure] at h
      split_ifs at h with hEq
      · cases h; exact Or.inr ⟨x, List.mem_cons_self, by rw [hEq]; exact hfx⟩
      · rcases ih h with h0 | ⟨y, hy, hfy⟩
        · exact Or.inl h0
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem tabulateListM_complete_init {α β γ : Type*} [DecidableEq β] (stepCost : ℕ)
    (f : α → Option (β × γ)) (init : β → Option γ) (l : List α) {b : β} {g : γ}
    (h : init b = some g) :
    ∃ g', (tabulateListM stepCost f init l).ret b = some g' := by
  induction l with
  | nil =>
    exact ⟨g, by simpa [tabulateListM, TimeM.ret_bind, TimeM.ret_pure] using h⟩
  | cons x xs ih =>
    obtain ⟨g', hg'⟩ := ih
    simp only [tabulateListM, TimeM.ret_bind]
    cases hfx : f x with
    | none => exact ⟨g', by simpa [TimeM.ret_pure] using hg'⟩
    | some bg =>
      simp only [TimeM.ret_pure]
      split_ifs with hEq
      · exact ⟨bg.2, rfl⟩
      · exact ⟨g', hg'⟩

theorem tabulateListM_complete {α β γ : Type*} [DecidableEq β] (stepCost : ℕ)
    (f : α → Option (β × γ)) (init : β → Option γ) (l : List α) {x : α} {b : β} {g : γ}
    (hx : x ∈ l) (hfx : f x = some (b, g)) :
    ∃ g', (tabulateListM stepCost f init l).ret b = some g' := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [tabulateListM, TimeM.ret_bind]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hfx]; exact ⟨g, by simp [TimeM.ret_pure]⟩
    · obtain ⟨g', hg'⟩ := ih hmem
      cases hfy : f y with
      | none => exact ⟨g', by simpa [TimeM.ret_pure] using hg'⟩
      | some bg =>
        simp only [TimeM.ret_pure]
        split_ifs with hEq
        · exact ⟨bg.2, rfl⟩
        · exact ⟨g', hg'⟩

/-- Canonical enumeration of a finite type `α` via `Fintype.equivFin α`. -/
noncomputable def fintypeEnum (α : Type*) [Fintype α] : List α :=
  (List.finRange (Fintype.card α)).map (Fintype.equivFin α).symm

theorem fintypeEnum_length (α : Type*) [Fintype α] :
    (fintypeEnum α).length = Fintype.card α := by
  simp [fintypeEnum]

theorem mem_fintypeEnum {α : Type*} [Fintype α] (x : α) : x ∈ fintypeEnum α := by
  simp only [fintypeEnum, List.mem_map]
  exact ⟨Fintype.equivFin α x, List.mem_finRange _, (Fintype.equivFin α).symm_apply_apply x⟩

/-- Tabulates `f` over all elements of a finite type `α` in `Fintype.card α * stepCost + 1`
steps. -/
noncomputable def tabulateAllM {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) : TimeM ℕ (β → Option γ) :=
  tabulateListM stepCost f init (fintypeEnum α)

theorem tabulateAllM_time {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) :
    (tabulateAllM stepCost f init).time = Fintype.card α * stepCost + 1 := by
  rw [tabulateAllM, tabulateListM_time, fintypeEnum_length]

theorem tabulateAllM_sound {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) {b : β} {g : γ}
    (h : (tabulateAllM stepCost f init).ret b = some g) :
    init b = some g ∨ ∃ x : α, f x = some (b, g) := by
  rcases tabulateListM_sound stepCost f init (fintypeEnum α) h with h0 | ⟨x, _, hfx⟩
  · exact Or.inl h0
  · exact Or.inr ⟨x, hfx⟩

theorem tabulateAllM_complete_init {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) {b : β} {g : γ}
    (h : init b = some g) :
    ∃ g', (tabulateAllM stepCost f init).ret b = some g' :=
  tabulateListM_complete_init stepCost f init (fintypeEnum α) h

theorem tabulateAllM_complete {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) {x : α} {b : β} {g : γ}
    (hfx : f x = some (b, g)) :
    ∃ g', (tabulateAllM stepCost f init).ret b = some g' :=
  tabulateListM_complete stepCost f init (fintypeEnum α) (mem_fintypeEnum x) hfx

/-- Scans a list `l` for the first element with `f x = some y`, charging `stepCost` per step. -/
def findFirstListM {α γ : Type*} (stepCost : ℕ) (f : α → Option γ) : List α → TimeM ℕ (Option γ)
  | [] => do
    TimeM.tick 1
    pure none
  | x :: xs => do
    TimeM.tick stepCost
    match f x with
    | some y => pure (some y)
    | none => findFirstListM stepCost f xs

theorem findFirstListM_time_le {α γ : Type*} (stepCost : ℕ) (f : α → Option γ) (l : List α) :
    (findFirstListM stepCost f l).time ≤ l.length * stepCost + 1 := by
  induction l with
  | nil => simp [findFirstListM, TimeM.time_tick]
  | cons x xs ih =>
    simp only [findFirstListM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    cases f x with
    | some y =>
      simp only [TimeM.time_pure, add_zero]
      nlinarith
    | none =>
      linarith

theorem findFirstListM_sound {α γ : Type*} (stepCost : ℕ) (f : α → Option γ) (l : List α) {y : γ}
    (h : (findFirstListM stepCost f l).ret = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp [findFirstListM] at h
  | cons x xs ih =>
    simp only [findFirstListM, TimeM.ret_bind] at h
    cases hfx : f x with
    | some y' =>
      rw [hfx] at h
      simp only [TimeM.ret_pure, Option.some.injEq] at h
      subst h
      exact ⟨x, List.mem_cons_self, hfx⟩
    | none =>
      rw [hfx] at h
      obtain ⟨z, hz, hfz⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

theorem findFirstListM_complete {α γ : Type*} (stepCost : ℕ) (f : α → Option γ) (l : List α)
    {x : α} {y : γ} (hx : x ∈ l) (hfx : f x = some y) :
    ∃ y', (findFirstListM stepCost f l).ret = some y' := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [findFirstListM, TimeM.ret_bind]
    cases hfz : f z with
    | some y' => exact ⟨y', by simp [TimeM.ret_pure]⟩
    | none =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · rw [hfz] at hfx; simp at hfx
      · exact ih hmem

/-- Scans all elements of a finite type `α` for one with `f x = some y`. -/
noncomputable def findFirstAllM {α γ : Type*} [Fintype α] (stepCost : ℕ) (f : α → Option γ) :
    TimeM ℕ (Option γ) :=
  findFirstListM stepCost f (fintypeEnum α)

theorem findFirstAllM_time_le {α γ : Type*} [Fintype α] (stepCost : ℕ) (f : α → Option γ) :
    (findFirstAllM stepCost f).time ≤ Fintype.card α * stepCost + 1 := by
  rw [findFirstAllM, ← fintypeEnum_length α]
  exact findFirstListM_time_le stepCost f _

theorem findFirstAllM_sound {α γ : Type*} [Fintype α] (stepCost : ℕ) (f : α → Option γ) {y : γ}
    (h : (findFirstAllM stepCost f).ret = some y) : ∃ x : α, f x = some y := by
  obtain ⟨x, _, hfx⟩ := findFirstListM_sound stepCost f (fintypeEnum α) h
  exact ⟨x, hfx⟩

theorem findFirstAllM_complete {α γ : Type*} [Fintype α] (stepCost : ℕ) (f : α → Option γ)
    {x : α} {y : γ} (hfx : f x = some y) : ∃ y', (findFirstAllM stepCost f).ret = some y' :=
  findFirstListM_complete stepCost f (fintypeEnum α) (mem_fintypeEnum x) hfx

end TabulationPrimitives

section DPAlgorithm

universe u

variable {V : Type u}

/-- 1-boundary DP table type. -/
abbrev DPTable1 (V : Type u) (K W Δ : ℕ) := Profile1 K W Δ → Option (Plan1 V K)

/-- 2-boundary DP table type. -/
abbrev DPTable2 (V : Type u) (K W Δ : ℕ) := Profile2 K W Δ → Option (Plan2 V K)

/-- Profile-level `Plan1CostOK` wrapper. -/
@[expose] def Profile1OK {K W Δ : ℕ} (w : V → ℕ) (h : ℕ) (a : V)
    (π : Profile1 K W Δ) (p : Plan1 V K) : Prop :=
  Plan1CostOK w W Δ h a π.rA (fun r ↦ (π.s r).1) (fun r ↦ (π.b r).1) p

theorem profile1OK_iff {K W Δ : ℕ} {w : V → ℕ} {h : ℕ} {a : V}
    {π : Profile1 K W Δ} {p : Plan1 V K} :
    Profile1OK w h a π p ↔
      Plan1CostOK w W Δ h a π.rA (fun r ↦ (π.s r).1) (fun r ↦ (π.b r).1) p := Iff.rfl

/-- Profile-level `Plan2CostOK` wrapper. -/
@[expose] def Profile2OK {K W Δ : ℕ} (w : V → ℕ) (h : ℕ) (a b : V)
    (π : Profile2 K W Δ) (p : Plan2 V K) : Prop :=
  p.mode = π.mode ∧
  Plan2CostOK w W Δ h a b π.rA π.rB π.rFork π.forkW.1
    (fun r ↦ (π.preS r).1) (fun r ↦ (π.preB r).1)
    (fun r ↦ (π.postAS r).1) (fun r ↦ (π.postAB r).1)
    (fun r ↦ (π.postBS r).1) (fun r ↦ (π.postBB r).1) p

/-- Swaps the two boundaries of a `Profile2`. -/
@[expose] def Profile2.swap {K W Δ : ℕ} (π : Profile2 K W Δ) : Profile2 K W Δ where
  mode := match π.mode with | .beforeA => .beforeB | .beforeB => .beforeA | .splitInC => .splitInC
  rA := π.rB
  rB := π.rA
  rFork := π.rFork
  forkW := π.forkW
  preS := π.preS
  preB := π.preB
  postAS := π.postBS
  postAB := π.postBB
  postBS := π.postAS
  postBB := π.postAB

theorem Profile2.swap_mode {K W Δ : ℕ} (π : Profile2 K W Δ) :
    π.swap.mode = match π.mode with
      | .beforeA => .beforeB | .beforeB => .beforeA | .splitInC => .splitInC := rfl
theorem Profile2.swap_rA {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.rA = π.rB := rfl
theorem Profile2.swap_rB {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.rB = π.rA := rfl
theorem Profile2.swap_rFork {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.rFork = π.rFork := rfl
theorem Profile2.swap_forkW {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.forkW = π.forkW := rfl
theorem Profile2.swap_preS {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.preS = π.preS := rfl
theorem Profile2.swap_preB {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.preB = π.preB := rfl
theorem Profile2.swap_postAS {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.postAS = π.postBS := rfl
theorem Profile2.swap_postAB {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.postAB = π.postBB := rfl
theorem Profile2.swap_postBS {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.postBS = π.postAS := rfl
theorem Profile2.swap_postBB {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.postBB = π.postAB := rfl

theorem Profile2.swap_swap {K W Δ : ℕ} (π : Profile2 K W Δ) : π.swap.swap = π := by
  rcases π with ⟨m, rA, rB, rF, fw, pS, pB, aS, aB, bS, bB⟩
  cases m <;> rfl

theorem profile2OK_swap {K W Δ : ℕ} {w : V → ℕ} {h : ℕ} {a b : V}
    {π : Profile2 K W Δ} {p : Plan2 V K} (hOK : Profile2OK w h a b π p) :
    Profile2OK w h b a π.swap p.swap := by
  refine ⟨?_, plan2CostOK_swap hOK.2⟩
  cases hm : p.mode <;> simp [Plan2.swap_mode, Profile2.swap_mode, ← hOK.1, hm]

/-- Helper: under strictly positive weights `1 ≤ w v`, `b r = 0` forces `p.big r = none`. -/
theorem big_eq_none_of_zero {K : ℕ} {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {p : Plan1 V K} {r : Fin K}
    (hb : (match p.big r with | none => 0 | some st => w st.q) = 0) : p.big r = none := by
  cases h : p.big r with
  | none => rfl
  | some st => rw [h] at hb; dsimp only at hb; have := hw st.q; omega

/-- Helper: swaps a `DPTable2` via `Profile2.swap` and `Plan2.swap`. -/
@[expose] def DPTable2.swap {K W Δ : ℕ} (tbl : DPTable2 V K W Δ) : DPTable2 V K W Δ :=
  fun π ↦ (tbl π.swap).map Plan2.swap

theorem DPTable2.swap_apply {K W Δ : ℕ} (tbl : DPTable2 V K W Δ) (π : Profile2 K W Δ) :
    tbl.swap π = (tbl π.swap).map Plan2.swap := rfl

/-- Constructs a `Fin (2 * Δ)` vector if every entry is `< 2 * Δ`. -/
@[expose] def mkSmallVec {K Δ : ℕ} (f : Fin K → ℕ) (h : ∀ r : Fin K, f r < 2 * Δ) :
    Fin K → Fin (2 * Δ) := fun r ↦ ⟨f r, h r⟩

theorem mkSmallVec_val {K Δ : ℕ} (f : Fin K → ℕ) (h : ∀ r : Fin K, f r < 2 * Δ) (r : Fin K) :
    (mkSmallVec f h r).1 = f r := rfl

/-- Constructs a `Fin (W + 1)` vector if every entry is `≤ W`. -/
@[expose] def mkBigVec {K W : ℕ} (f : Fin K → ℕ) (h : ∀ r : Fin K, f r ≤ W) :
    Fin K → Fin (W + 1) := fun r ↦ ⟨f r, Nat.lt_succ_of_le (h r)⟩

theorem mkBigVec_val {K W : ℕ} (f : Fin K → ℕ) (h : ∀ r : Fin K, f r ≤ W) (r : Fin K) :
    (mkBigVec f h r).1 = f r := rfl

/-- Empty 1-boundary DP table (for `rest = none` / `side = none`, `C = ∅`, height `0`). -/
@[expose] noncomputable def dpEmpty1M (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a : V) :
    TimeM ℕ (DPTable1 V K W Δ) :=
  tabulateAllM (K + 1) (fun rA : Fin K ↦
    if rA.1 * Δ + w a ≤ W then
      some (⟨rA, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩, Plan1.empty K)
    else none) (fun _ ↦ none)

/-- Empty 2-boundary DP table (for `mid`/`left`/`right = none`, `C = ∅`, `T.Adj a b`,
height `0`). -/
@[expose] noncomputable def dpEmpty2M (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a b : V) :
    TimeM ℕ (DPTable2 V K W Δ) := do
  let zS : Fin K → Fin (2 * Δ) := fun _ ↦ ⟨0, by omega⟩
  let zB : Fin K → Fin (W + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩
  let t1 ← tabulateAllM (K + 1) (fun p : Fin K × Fin K ↦
    if h : p.1.1 ≤ p.2.1 ∧ w a ≤ W ∧ p.1.1 * Δ + w a ≤ W ∧ p.2.1 * Δ + w b ≤ W then
      some (⟨.beforeA, p.1, p.2, p.1, ⟨w a, Nat.lt_succ_of_le h.2.1⟩,
        zS, zB, zS, zB, zS, zB⟩, Plan2.emptyBeforeA p.1)
    else none) (fun _ ↦ none)
  tabulateAllM (K + 1) (fun p : Fin K × Fin K ↦
    if h : p.2.1 ≤ p.1.1 ∧ w b ≤ W ∧ p.1.1 * Δ + w a ≤ W ∧ p.2.1 * Δ + w b ≤ W then
      some (⟨.beforeB, p.1, p.2, p.2, ⟨w b, Nat.lt_succ_of_le h.2.1⟩,
        zS, zB, zS, zB, zS, zB⟩, (Plan2.emptyBeforeA p.2).swap)
    else none) t1

/-- Leaf 1-boundary DP table (`Cluster1.leaf u a`, `C = {u}`, height `0`). -/
@[expose] noncomputable def dpLeaf1M (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (u a : V) :
    TimeM ℕ (DPTable1 V K W Δ) := do
  let t1 ← tabulateAllM (K + 1) (fun x : Fin K × Fin K × Bool ↦
    let rA := x.1; let r₀ := x.2.1; let isBig := x.2.2
    let fS : Fin K → ℕ := fun r ↦ if !isBig && r = r₀ then w u else 0
    let fB : Fin K → ℕ := fun r ↦ if isBig && r = r₀ then w u else 0
    if h : (if isBig then r₀.1 < rA.1 else r₀.1 ≤ rA.1) ∧
        r₀.1 * Δ + w u ≤ W ∧ rA.1 * Δ + w a ≤ W ∧
        (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) then
      some (⟨rA, mkSmallVec fS h.2.2.2.1, mkBigVec fB h.2.2.2.2⟩,
        Plan1.leafBefore u r₀ isBig)
    else none) (fun _ ↦ none)
  tabulateAllM (K + 1) (fun rA : Fin K ↦
    if rA.1 * Δ + w a + w u ≤ W then
      some (⟨rA, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩,
        Plan1.leafAfter K u)
    else none) t1

/-- Candidate function for `Cluster1.merge` combining two 1-boundary tables `t₁`, `t₂`. -/
@[expose] def candMerge1 {K W Δ : ℕ} (t₁ t₂ : DPTable1 V K W Δ)
    (x : Profile1 K W Δ × Profile1 K W Δ) : Option (Profile1 K W Δ × Plan1 V K) :=
  let π₁ := x.1; let π₂ := x.2
  match t₁ π₁, t₂ π₂ with
  | some p₁, some p₂ =>
    let fS : Fin K → ℕ := fun r ↦ (π₁.s r).1 + (π₂.s r).1
    let fB : Fin K → ℕ := fun r ↦ (π₁.b r).1 + (π₂.b r).1
    if h : π₁.rA = π₂.rA ∧
        (∀ r : Fin K, (π₁.b r).1 = 0 ∨ (π₂.b r).1 = 0) ∧
        (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) then
      some (⟨π₁.rA, mkSmallVec fS h.2.2.1, mkBigVec fB h.2.2.2⟩, Plan1.merge p₁ p₂)
    else none
  | _, _ => none

/-- Candidate function for `Cluster1.split a b` combining a 2-boundary table `tM` and 1-boundary
table `tR`. -/
@[expose] noncomputable def candSplit1 {K W Δ : ℕ} (w : V → ℕ) (a b : V)
    (tM : DPTable2 V K W Δ) (tR : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile1 K W Δ) : Option (Profile1 K W Δ × Plan1 V K) := by
  classical
  exact let πM := x.1; let πR := x.2
  match tM πM, tR πR with
  | some pM, some pR =>
    let rF := πM.rFork
    let fW := πM.forkW.1
    let fS := cluster1SplitOutS Δ πM.mode rF fW
      (fun r ↦ (πM.preS r).1) (fun r ↦ (πM.postAS r).1) (fun r ↦ (πR.s r).1)
    let fB := cluster1SplitOutB Δ πM.mode rF fW
      (fun r ↦ (πM.preB r).1) (fun r ↦ (πM.postAB r).1) (fun r ↦ (πR.b r).1)
    if h : πR.rA = πM.rB ∧
        (∀ r : Fin K, r < rF → (πM.preB r).1 = 0 ∨ (πR.b r).1 = 0) ∧
        (∀ r : Fin K, rF ≤ r → (πM.postBB r).1 = 0 ∨ (πR.b r).1 = 0) ∧
        (Δ ≤ fW → πM.mode ≠ .beforeA → rF.1 < πM.rA.1) ∧
        (Δ ≤ fW → πM.mode ≠ .beforeB → rF.1 < πM.rB.1) ∧
        (Δ ≤ fW → πM.mode ≠ .beforeB → (πR.b rF).1 = 0) ∧
        (πM.mode ≠ .beforeB → ∀ r : Fin K,
          (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun j ↦ (πR.s j).1) r <
            2 * Δ) ∧
        (πM.mode ≠ .beforeB → ∀ r : Fin K, rF.1 ≤ r.1 → r.1 ≤ πM.rB.1 →
          (Δ ≤ fW → rF.1 < r.1) →
          (0 < (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) r ∨
           0 < (πM.postBB r).1 + suffixBigWeights rF (fun i ↦ (πR.b i).1) r ∨ r = πM.rB) →
          (if Δ ≤ fW then fW else 0) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
              (((πM.postBS j).1 +
                  suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) j) +
               ((πM.postBB j).1 +
                  suffixBigWeights rF (fun i ↦ (πR.b i).1) j))) < (r.1 - rF.1 + 1) * Δ) ∧
        (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) then
      some (⟨πM.rA, mkSmallVec fS h.2.2.2.2.2.2.2.2.1, mkBigVec fB h.2.2.2.2.2.2.2.2.2⟩,
        cluster1SplitPlan w Δ a b pM pR)
    else none
  | _, _ => none

/-- Leaf 2-boundary DP table (`Cluster2.leaf u a b`, `C = {u}`, height `0`). -/
@[expose] noncomputable def dpLeaf2M (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (u a b : V) :
    TimeM ℕ (DPTable2 V K W Δ) := do
  let zS : Fin K → Fin (2 * Δ) := fun _ ↦ ⟨0, by omega⟩
  let zB : Fin K → Fin (W + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩
  let tSplit : DPTable2 V K W Δ ← tabulateAllM (K + 1) (fun x : Fin K × Fin K × Fin K ↦
    let rA := x.1; let rB := x.2.1; let rF := x.2.2
    if h : rF.1 ≤ rA.1 ∧ rF.1 ≤ rB.1 ∧ w u ≤ W ∧
        rF.1 * Δ + w u ≤ W ∧ rA.1 * Δ + w a ≤ W ∧ rB.1 * Δ + w b ≤ W then
      some (⟨.splitInC, rA, rB, rF, ⟨w u, Nat.lt_succ_of_le h.2.2.1⟩,
        zS, zB, zS, zB, zS, zB⟩, Plan2.leafSplit u rF)
    else none) (fun _ ↦ none)
  let tLuB ← dpLeaf1M w K W Δ hΔ u b
  let tBefA : DPTable2 V K W Δ ← tabulateAllM (K + 1) (fun x : Fin K × Profile1 K W Δ ↦
    let rA := x.1; let πB := x.2
    match tLuB πB with
    | none => none
    | some pB =>
      if h : rA.1 ≤ πB.rA.1 ∧ w a ≤ W ∧ rA.1 * Δ + w a ≤ W ∧
          (∀ r : Fin K, r.1 < rA.1 → (πB.s r).1 = 0 ∧ (πB.b r).1 = 0) ∧
          (Δ ≤ w a → (πB.s rA).1 = 0 ∧ (πB.b rA).1 = 0) then
        some (⟨.beforeA, rA, πB.rA, rA, ⟨w a, Nat.lt_succ_of_le h.2.1⟩,
          zS, zB, zS, zB, πB.s, πB.b⟩, Plan2.leafBeforeA rA pB)
      else none) tSplit
  let tLuA ← dpLeaf1M w K W Δ hΔ u a
  tabulateAllM (K + 1) (fun x : Fin K × Profile1 K W Δ ↦
    let rB := x.1; let πA := x.2
    match tLuA πA with
    | none => none
    | some pA =>
      if h : rB.1 ≤ πA.rA.1 ∧ w b ≤ W ∧ rB.1 * Δ + w b ≤ W ∧
          (∀ r : Fin K, r.1 < rB.1 → (πA.s r).1 = 0 ∧ (πA.b r).1 = 0) ∧
          (Δ ≤ w b → (πA.s rB).1 = 0 ∧ (πA.b rB).1 = 0) then
        some (⟨.beforeB, πA.rA, rB, rB, ⟨w b, Nat.lt_succ_of_le h.2.1⟩,
          zS, zB, πA.s, πA.b, zS, zB⟩, (Plan2.leafBeforeA rB pA).swap)
      else none) tBefA

/-- Candidate function for `Cluster2.split` Case A (`m` is the fork separating `a` and `b`). -/
@[expose] def candSplit2MFork {K W Δ : ℕ} (w : V → ℕ) (m : V)
    (tL tR : DPTable2 V K W Δ) (tS : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ) :
    Option (Profile2 K W Δ × Plan2 V K) :=
  let πL := x.1; let πR := x.2.1; let πS := x.2.2
  match tL πL, tR πR, tS πS with
  | some pL, some pR, some pS =>
    let rM := πL.rB
    let preS : Fin K → ℕ := fun r ↦ (πL.preS r).1 + (πR.preS r).1 + (πS.s r).1
    let preB : Fin K → ℕ := fun r ↦ (πL.preB r).1 + (πR.preB r).1 + (πS.b r).1
    if h : πL.mode = .beforeB ∧ πR.mode = .beforeA ∧
        πL.rFork = rM ∧ πR.rA = rM ∧ πR.rFork = rM ∧ πS.rA = rM ∧
        w m ≤ W ∧
        (∀ r : Fin K, r < rM → (πL.preB r).1 = 0 ∨ (πR.preB r).1 = 0) ∧
        (∀ r : Fin K, r < rM → ((πL.preB r).1 = 0 ∧ (πR.preB r).1 = 0) ∨ (πS.b r).1 = 0) ∧
        (∀ r : Fin K, preS r < 2 * Δ) ∧ (∀ r : Fin K, preB r ≤ W) then
      some (⟨.splitInC, πL.rA, πR.rB, rM, ⟨w m, Nat.lt_succ_of_le h.2.2.2.2.2.2.1⟩,
        mkSmallVec preS h.2.2.2.2.2.2.2.2.2.1, mkBigVec preB h.2.2.2.2.2.2.2.2.2.2,
        πL.postAS, πL.postAB, πR.postBS, πR.postBB⟩,
        cluster2SplitPlan_mFork m pL pR pS)
    else none
  | _, _, _ => none

/-- Candidate function for `Cluster2.split` Case B (`leftFirst`, `pL.mode ≠ .beforeB`). -/
@[expose] noncomputable def candSplit2LeftFirst {K W Δ : ℕ} (w : V → ℕ) (a b m : V)
    (tL tR : DPTable2 V K W Δ) (tS : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ) :
    Option (Profile2 K W Δ × Plan2 V K) := by
  classical
  exact let πL := x.1; let πR := x.2.1; let πS := x.2.2
  match tL πL, tR πR, tS πS with
  | some pL, some pR, some pS =>
    let rM := πL.rB; let rFL := πL.rFork; let rFR := πR.rFork
    let fWL := πL.forkW.1; let fWR := πR.forkW.1
    let isBigL := decide (Δ ≤ fWL)
    let outPreS : Fin K → ℕ := fun r ↦
      (πL.preS r).1 + prefixSmallWeights rFL isBigL (fun j ↦ (πS.s j).1) r +
      prefixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1) r
    let outPreB : Fin K → ℕ := fun r ↦
      (πL.preB r).1 + prefixBigWeights rFL (fun j ↦ (πS.b j).1) r +
      prefixBigWeights rFL (fun j ↦ (πR.preB j).1) r
    let outPostBS := cluster1SplitOutS Δ πR.swap.mode rFR fWR
      (suffixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1)) (fun j ↦ (πR.postBS j).1)
      (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j)
    let outPostBB := cluster1SplitOutB Δ πR.swap.mode rFR fWR
      (suffixBigWeights rFL (fun j ↦ (πR.preB j).1)) (fun j ↦ (πR.postBB j).1)
      (fun j ↦ (πL.postBB j).1 + suffixBigWeights rFL (fun i ↦ (πS.b i).1) j)
    if h : πL.mode ≠ .beforeB ∧ πR.rA = rM ∧ πS.rA = rM ∧
        rFL.1 ≤ rFR.1 ∧ (Δ ≤ fWL → rFL.1 < rFR.1) ∧ rFL.1 ≤ πR.rB.1 ∧
        (∀ r : Fin K, r < rFL → (πL.preB r).1 = 0 ∨ (πS.b r).1 = 0) ∧
        (∀ r : Fin K, r < rFL → ((πL.preB r).1 = 0 ∧ (πS.b r).1 = 0) ∨ (πR.preB r).1 = 0) ∧
        (∀ r : Fin K, rFL ≤ r → (πL.postBB r).1 = 0 ∨ (πS.b r).1 = 0) ∧
        (∀ r : Fin K, rFL ≤ r → r < rFR →
          (πR.preB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0)) ∧
        (∀ r : Fin K, rFR ≤ r →
          (πR.postAB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0)) ∧
        (Δ ≤ fWR → πR.mode ≠ .beforeB → rFR.1 < πR.rB.1) ∧
        (Δ ≤ fWR → πR.mode ≠ .beforeA → rFR.1 < rM.1) ∧
        (Δ ≤ fWR → πR.mode ≠ .beforeA → (πL.postBB rFR).1 = 0 ∧ (πS.b rFR).1 = 0) ∧
        (Δ ≤ fWL → (πR.preB rFL).1 = 0) ∧
        (Δ ≤ fWL → (πS.b rFL).1 = 0) ∧
        (πR.mode ≠ .beforeA → ∀ r : Fin K,
          (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
            (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j) r <
            2 * Δ) ∧
        (πR.mode ≠ .beforeA → ∀ r : Fin K, rFR.1 ≤ r.1 → r.1 ≤ rM.1 →
          (Δ ≤ fWR → rFR.1 < r.1) →
          (0 < (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
              (fun i ↦ (πL.postBS i).1 +
                suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) r ∨
           0 < (πR.postAB r).1 + suffixBigWeights rFR
              (fun i ↦ (πL.postBB i).1 +
                suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) r ∨ r = rM) →
          (if Δ ≤ fWR then fWR else 0) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
              (((πR.postAS j).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
                  (fun i ↦ (πL.postBS i).1 +
                    suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) j) +
               ((πR.postAB j).1 + suffixBigWeights rFR
                  (fun i ↦ (πL.postBB i).1 +
                    suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) j))) <
            (r.1 - rFR.1 + 1) * Δ) ∧
        (∀ r : Fin K, outPreS r < 2 * Δ) ∧ (∀ r : Fin K, outPreB r ≤ W) ∧
        (∀ r : Fin K, outPostBS r < 2 * Δ) ∧ (∀ r : Fin K, outPostBB r ≤ W) then
      some (⟨πL.mode, πL.rA, πR.rB, rFL, πL.forkW,
        mkSmallVec outPreS h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        mkBigVec outPreB h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        πL.postAS, πL.postAB,
        mkSmallVec outPostBS h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        mkBigVec outPostBB h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
        cluster2SplitPlan_leftFirst w Δ a b m pL pR pS)
    else none
  | _, _, _ => none

/-- Candidate function for `Cluster2.split` Case C (`rightFirst`): symmetric to `leftFirst` via
`Plan2.swap` and `Profile2.swap`. -/
@[expose] noncomputable def candSplit2RightFirst {K W Δ : ℕ} (w : V → ℕ) (a b m : V)
    (tL tR : DPTable2 V K W Δ) (tS : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ) :
    Option (Profile2 K W Δ × Plan2 V K) :=
  (candSplit2LeftFirst w b a m tR.swap tL.swap tS x).map (fun p ↦ (p.1.swap, p.2.swap))

mutual
/-- Bottom-up DP over a `Cluster1` decomposition tree in `TimeM ℕ`. -/
@[expose] noncomputable def dpCluster1M (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Cluster1 V → TimeM ℕ (DPTable1 V K W Δ)
  | .leaf u a => dpLeaf1M w K W Δ hΔ u a
  | .merge _ t₁ t₂ => do
    let tbl₁ ← dpCluster1M w K W Δ hΔ t₁
    let tbl₂ ← dpCluster1M w K W Δ hΔ t₂
    tabulateAllM (K + 1) (candMerge1 tbl₁ tbl₂) (fun _ ↦ none)
  | .split a b mid rest =>
    (match mid with
      | none => dpEmpty2M w K W Δ hΔ a b
      | some tM => dpCluster2M w K W Δ hΔ tM) >>= fun tblM ↦
    (match rest with
      | none => dpEmpty1M w K W Δ hΔ b
      | some tR => dpCluster1M w K W Δ hΔ tR) >>= fun tblR ↦
    tabulateAllM (K * K + 1) (candSplit1 w a b tblM tblR) (fun _ ↦ none)

/-- Bottom-up DP over a `Cluster2` decomposition tree in `TimeM ℕ`. -/
@[expose] noncomputable def dpCluster2M (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Cluster2 V → TimeM ℕ (DPTable2 V K W Δ)
  | .leaf u a b => dpLeaf2M w K W Δ hΔ u a b
  | .split a b m left right side =>
    (match left with
      | none => dpEmpty2M w K W Δ hΔ a m
      | some tL => dpCluster2M w K W Δ hΔ tL) >>= fun tblL ↦
    (match right with
      | none => dpEmpty2M w K W Δ hΔ m b
      | some tR => dpCluster2M w K W Δ hΔ tR) >>= fun tblR ↦
    (match side with
      | none => dpEmpty1M w K W Δ hΔ m
      | some tS => dpCluster1M w K W Δ hΔ tS) >>= fun tblS ↦
    tabulateAllM (K + 1) (candSplit2MFork w m tblL tblR tblS) (fun _ ↦ none) >>= fun t1 ↦
    tabulateAllM (K * K + 1) (candSplit2LeftFirst w a b m tblL tblR tblS) t1 >>= fun t2 ↦
    tabulateAllM (K * K + 1) (candSplit2RightFirst w a b m tblL tblR tblS) t2
end

/-- Root DP driver: runs `dpCluster1M` on `CT.rest` and extracts a valid decision tree satisfying
the root prefix slot bounds. -/
@[expose] noncomputable def dpRootM (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (CT : RootCluster V) :
    TimeM ℕ (Option (SearchTree V)) :=
  (match CT.rest with
    | none => dpEmpty1M w K W Δ hΔ CT.root
    | some tR => dpCluster1M w K W Δ hΔ tR) >>= fun tbl ↦
  findFirstAllM (K * K + 1) (fun π : Profile1 K W Δ ↦
    match tbl π with
    | none => none
    | some p =>
      if ∀ r : Fin K, r.1 ≤ π.rA.1 →
          (0 < (π.s r).1 ∨ 0 < (π.b r).1 ∨ r = π.rA) →
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1),
            ((π.s j).1 + (π.b j).1)) < (r.1 + 1) * Δ then
        some (p.compile CT.root)
      else none)

theorem dpEmpty1M_eq (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a : V) :
    dpEmpty1M w K W Δ hΔ a =
      tabulateAllM (K + 1) (fun rA : Fin K ↦
        if rA.1 * Δ + w a ≤ W then
          some (⟨rA, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩, Plan1.empty K)
        else none) (fun _ ↦ none) := rfl

theorem dpEmpty2M_eq (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a b : V) :
    dpEmpty2M w K W Δ hΔ a b = (do
      let zS : Fin K → Fin (2 * Δ) := fun _ ↦ ⟨0, by omega⟩
      let zB : Fin K → Fin (W + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩
      let t1 : DPTable2 V K W Δ ← tabulateAllM (K + 1) (fun p : Fin K × Fin K ↦
        if h : p.1.1 ≤ p.2.1 ∧ w a ≤ W ∧ p.1.1 * Δ + w a ≤ W ∧ p.2.1 * Δ + w b ≤ W then
          some (⟨.beforeA, p.1, p.2, p.1, ⟨w a, Nat.lt_succ_of_le h.2.1⟩,
            zS, zB, zS, zB, zS, zB⟩, Plan2.emptyBeforeA p.1)
        else none) (fun _ ↦ none)
      tabulateAllM (K + 1) (fun p : Fin K × Fin K ↦
        if h : p.2.1 ≤ p.1.1 ∧ w b ≤ W ∧ p.1.1 * Δ + w a ≤ W ∧ p.2.1 * Δ + w b ≤ W then
          some (⟨.beforeB, p.1, p.2, p.2, ⟨w b, Nat.lt_succ_of_le h.2.1⟩,
            zS, zB, zS, zB, zS, zB⟩, (Plan2.emptyBeforeA p.2).swap)
        else none) t1) := rfl

theorem dpLeaf1M_eq (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (u a : V) :
    dpLeaf1M w K W Δ hΔ u a = (do
      let t1 : DPTable1 V K W Δ ← tabulateAllM (K + 1) (fun x : Fin K × Fin K × Bool ↦
        let rA := x.1; let r₀ := x.2.1; let isBig := x.2.2
        let fS : Fin K → ℕ := fun r ↦ if !isBig && r = r₀ then w u else 0
        let fB : Fin K → ℕ := fun r ↦ if isBig && r = r₀ then w u else 0
        if h : (if isBig then r₀.1 < rA.1 else r₀.1 ≤ rA.1) ∧
            r₀.1 * Δ + w u ≤ W ∧ rA.1 * Δ + w a ≤ W ∧
            (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) then
          some (⟨rA, mkSmallVec fS h.2.2.2.1, mkBigVec fB h.2.2.2.2⟩,
            Plan1.leafBefore u r₀ isBig)
        else none) (fun _ ↦ none)
      tabulateAllM (K + 1) (fun rA : Fin K ↦
        if rA.1 * Δ + w a + w u ≤ W then
          some (⟨rA, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩,
            Plan1.leafAfter K u)
        else none) t1) := rfl

theorem dpLeaf2M_eq (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (u a b : V) :
    dpLeaf2M w K W Δ hΔ u a b = (do
      let zS : Fin K → Fin (2 * Δ) := fun _ ↦ ⟨0, by omega⟩
      let zB : Fin K → Fin (W + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩
      let tSplit : DPTable2 V K W Δ ← tabulateAllM (K + 1) (fun x : Fin K × Fin K × Fin K ↦
        let rA := x.1; let rB := x.2.1; let rF := x.2.2
        if h : rF.1 ≤ rA.1 ∧ rF.1 ≤ rB.1 ∧ w u ≤ W ∧
            rF.1 * Δ + w u ≤ W ∧ rA.1 * Δ + w a ≤ W ∧ rB.1 * Δ + w b ≤ W then
          some (⟨.splitInC, rA, rB, rF, ⟨w u, Nat.lt_succ_of_le h.2.2.1⟩,
            zS, zB, zS, zB, zS, zB⟩, Plan2.leafSplit u rF)
        else none) (fun _ ↦ none)
      let tLuB ← dpLeaf1M w K W Δ hΔ u b
      let tBefA : DPTable2 V K W Δ ← tabulateAllM (K + 1) (fun x : Fin K × Profile1 K W Δ ↦
        let rA := x.1; let πB := x.2
        match tLuB πB with
        | none => none
        | some pB =>
          if h : rA.1 ≤ πB.rA.1 ∧ w a ≤ W ∧ rA.1 * Δ + w a ≤ W ∧
              (∀ r : Fin K, r.1 < rA.1 → (πB.s r).1 = 0 ∧ (πB.b r).1 = 0) ∧
              (Δ ≤ w a → (πB.s rA).1 = 0 ∧ (πB.b rA).1 = 0) then
            some (⟨.beforeA, rA, πB.rA, rA, ⟨w a, Nat.lt_succ_of_le h.2.1⟩,
              zS, zB, zS, zB, πB.s, πB.b⟩, Plan2.leafBeforeA rA pB)
          else none) tSplit
      let tLuA ← dpLeaf1M w K W Δ hΔ u a
      tabulateAllM (K + 1) (fun x : Fin K × Profile1 K W Δ ↦
        let rB := x.1; let πA := x.2
        match tLuA πA with
        | none => none
        | some pA =>
          if h : rB.1 ≤ πA.rA.1 ∧ w b ≤ W ∧ rB.1 * Δ + w b ≤ W ∧
              (∀ r : Fin K, r.1 < rB.1 → (πA.s r).1 = 0 ∧ (πA.b r).1 = 0) ∧
              (Δ ≤ w b → (πA.s rB).1 = 0 ∧ (πA.b rB).1 = 0) then
            some (⟨.beforeB, πA.rA, rB, rB, ⟨w b, Nat.lt_succ_of_le h.2.1⟩,
              zS, zB, πA.s, πA.b, zS, zB⟩, (Plan2.leafBeforeA rB pA).swap)
          else none) tBefA) := rfl

theorem candMerge1_apply {K W Δ : ℕ} (t₁ t₂ : DPTable1 V K W Δ)
    (x : Profile1 K W Δ × Profile1 K W Δ) :
    candMerge1 t₁ t₂ x =
      let π₁ := x.1; let π₂ := x.2
      match t₁ π₁, t₂ π₂ with
      | some p₁, some p₂ =>
        let fS : Fin K → ℕ := fun r ↦ (π₁.s r).1 + (π₂.s r).1
        let fB : Fin K → ℕ := fun r ↦ (π₁.b r).1 + (π₂.b r).1
        if h : π₁.rA = π₂.rA ∧
            (∀ r : Fin K, (π₁.b r).1 = 0 ∨ (π₂.b r).1 = 0) ∧
            (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) then
          some (⟨π₁.rA, mkSmallVec fS h.2.2.1, mkBigVec fB h.2.2.2⟩, Plan1.merge p₁ p₂)
        else none
      | _, _ => none := rfl

theorem candSplit1_apply {K W Δ : ℕ} (w : V → ℕ) (a b : V)
    (tM : DPTable2 V K W Δ) (tR : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile1 K W Δ) :
    candSplit1 w a b tM tR x = by
      classical
      exact let πM := x.1; let πR := x.2
      match tM πM, tR πR with
      | some pM, some pR =>
        let rF := πM.rFork
        let fW := πM.forkW.1
        let fS := cluster1SplitOutS Δ πM.mode rF fW
          (fun r ↦ (πM.preS r).1) (fun r ↦ (πM.postAS r).1) (fun r ↦ (πR.s r).1)
        let fB := cluster1SplitOutB Δ πM.mode rF fW
          (fun r ↦ (πM.preB r).1) (fun r ↦ (πM.postAB r).1) (fun r ↦ (πR.b r).1)
        if h : πR.rA = πM.rB ∧
            (∀ r : Fin K, r < rF → (πM.preB r).1 = 0 ∨ (πR.b r).1 = 0) ∧
            (∀ r : Fin K, rF ≤ r → (πM.postBB r).1 = 0 ∨ (πR.b r).1 = 0) ∧
            (Δ ≤ fW → πM.mode ≠ .beforeA → rF.1 < πM.rA.1) ∧
            (Δ ≤ fW → πM.mode ≠ .beforeB → rF.1 < πM.rB.1) ∧
            (Δ ≤ fW → πM.mode ≠ .beforeB → (πR.b rF).1 = 0) ∧
            (πM.mode ≠ .beforeB → ∀ r : Fin K,
              (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun j ↦ (πR.s j).1) r <
                2 * Δ) ∧
            (πM.mode ≠ .beforeB → ∀ r : Fin K, rF.1 ≤ r.1 → r.1 ≤ πM.rB.1 →
              (Δ ≤ fW → rF.1 < r.1) →
              (0 < (πM.postBS r).1 +
                  suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) r ∨
               0 < (πM.postBB r).1 + suffixBigWeights rF (fun i ↦ (πR.b i).1) r ∨ r = πM.rB) →
              (if Δ ≤ fW then fW else 0) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
                  (((πM.postBS j).1 +
                      suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) j) +
                   ((πM.postBB j).1 +
                      suffixBigWeights rF (fun i ↦ (πR.b i).1) j))) < (r.1 - rF.1 + 1) * Δ) ∧
            (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) then
          some (⟨πM.rA, mkSmallVec fS h.2.2.2.2.2.2.2.2.1, mkBigVec fB h.2.2.2.2.2.2.2.2.2⟩,
            cluster1SplitPlan w Δ a b pM pR)
        else none
      | _, _ => none := rfl

theorem candSplit2MFork_apply {K W Δ : ℕ} (w : V → ℕ) (m : V)
    (tL tR : DPTable2 V K W Δ) (tS : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ) :
    candSplit2MFork w m tL tR tS x =
      let πL := x.1; let πR := x.2.1; let πS := x.2.2
      match tL πL, tR πR, tS πS with
      | some pL, some pR, some pS =>
        let rM := πL.rB
        let preS : Fin K → ℕ := fun r ↦ (πL.preS r).1 + (πR.preS r).1 + (πS.s r).1
        let preB : Fin K → ℕ := fun r ↦ (πL.preB r).1 + (πR.preB r).1 + (πS.b r).1
        if h : πL.mode = .beforeB ∧ πR.mode = .beforeA ∧
            πL.rFork = rM ∧ πR.rA = rM ∧ πR.rFork = rM ∧ πS.rA = rM ∧
            w m ≤ W ∧
            (∀ r : Fin K, r < rM → (πL.preB r).1 = 0 ∨ (πR.preB r).1 = 0) ∧
            (∀ r : Fin K, r < rM →
              ((πL.preB r).1 = 0 ∧ (πR.preB r).1 = 0) ∨ (πS.b r).1 = 0) ∧
            (∀ r : Fin K, preS r < 2 * Δ) ∧ (∀ r : Fin K, preB r ≤ W) then
          some (⟨.splitInC, πL.rA, πR.rB, rM, ⟨w m, Nat.lt_succ_of_le h.2.2.2.2.2.2.1⟩,
            mkSmallVec preS h.2.2.2.2.2.2.2.2.2.1, mkBigVec preB h.2.2.2.2.2.2.2.2.2.2,
            πL.postAS, πL.postAB, πR.postBS, πR.postBB⟩,
            cluster2SplitPlan_mFork m pL pR pS)
        else none
      | _, _, _ => none := rfl

theorem candSplit2LeftFirst_apply {K W Δ : ℕ} (w : V → ℕ) (a b m : V)
    (tL tR : DPTable2 V K W Δ) (tS : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ) :
    candSplit2LeftFirst w a b m tL tR tS x = by
      classical
      exact let πL := x.1; let πR := x.2.1; let πS := x.2.2
      match tL πL, tR πR, tS πS with
      | some pL, some pR, some pS =>
        let rM := πL.rB; let rFL := πL.rFork; let rFR := πR.rFork
        let fWL := πL.forkW.1; let fWR := πR.forkW.1
        let isBigL := decide (Δ ≤ fWL)
        let outPreS : Fin K → ℕ := fun r ↦
          (πL.preS r).1 + prefixSmallWeights rFL isBigL (fun j ↦ (πS.s j).1) r +
          prefixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1) r
        let outPreB : Fin K → ℕ := fun r ↦
          (πL.preB r).1 + prefixBigWeights rFL (fun j ↦ (πS.b j).1) r +
          prefixBigWeights rFL (fun j ↦ (πR.preB j).1) r
        let outPostBS := cluster1SplitOutS Δ πR.swap.mode rFR fWR
          (suffixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1)) (fun j ↦ (πR.postBS j).1)
          (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j)
        let outPostBB := cluster1SplitOutB Δ πR.swap.mode rFR fWR
          (suffixBigWeights rFL (fun j ↦ (πR.preB j).1)) (fun j ↦ (πR.postBB j).1)
          (fun j ↦ (πL.postBB j).1 + suffixBigWeights rFL (fun i ↦ (πS.b i).1) j)
        if h : πL.mode ≠ .beforeB ∧ πR.rA = rM ∧ πS.rA = rM ∧
            rFL.1 ≤ rFR.1 ∧ (Δ ≤ fWL → rFL.1 < rFR.1) ∧ rFL.1 ≤ πR.rB.1 ∧
            (∀ r : Fin K, r < rFL → (πL.preB r).1 = 0 ∨ (πS.b r).1 = 0) ∧
            (∀ r : Fin K, r < rFL →
              ((πL.preB r).1 = 0 ∧ (πS.b r).1 = 0) ∨ (πR.preB r).1 = 0) ∧
            (∀ r : Fin K, rFL ≤ r → (πL.postBB r).1 = 0 ∨ (πS.b r).1 = 0) ∧
            (∀ r : Fin K, rFL ≤ r → r < rFR →
              (πR.preB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0)) ∧
            (∀ r : Fin K, rFR ≤ r →
              (πR.postAB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0)) ∧
            (Δ ≤ fWR → πR.mode ≠ .beforeB → rFR.1 < πR.rB.1) ∧
            (Δ ≤ fWR → πR.mode ≠ .beforeA → rFR.1 < rM.1) ∧
            (Δ ≤ fWR → πR.mode ≠ .beforeA → (πL.postBB rFR).1 = 0 ∧ (πS.b rFR).1 = 0) ∧
            (Δ ≤ fWL → (πR.preB rFL).1 = 0) ∧
            (Δ ≤ fWL → (πS.b rFL).1 = 0) ∧
            (πR.mode ≠ .beforeA → ∀ r : Fin K,
              (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
                (fun j ↦ (πL.postBS j).1 +
                  suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j) r < 2 * Δ) ∧
            (πR.mode ≠ .beforeA → ∀ r : Fin K, rFR.1 ≤ r.1 → r.1 ≤ rM.1 →
              (Δ ≤ fWR → rFR.1 < r.1) →
              (0 < (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
                  (fun i ↦ (πL.postBS i).1 +
                    suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) r ∨
               0 < (πR.postAB r).1 + suffixBigWeights rFR
                  (fun i ↦ (πL.postBB i).1 +
                    suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) r ∨ r = rM) →
              (if Δ ≤ fWR then fWR else 0) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
                  (((πR.postAS j).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
                      (fun i ↦ (πL.postBS i).1 +
                        suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) j) +
                   ((πR.postAB j).1 + suffixBigWeights rFR
                      (fun i ↦ (πL.postBB i).1 +
                        suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) j))) <
                (r.1 - rFR.1 + 1) * Δ) ∧
            (∀ r : Fin K, outPreS r < 2 * Δ) ∧ (∀ r : Fin K, outPreB r ≤ W) ∧
            (∀ r : Fin K, outPostBS r < 2 * Δ) ∧ (∀ r : Fin K, outPostBB r ≤ W) then
          some (⟨πL.mode, πL.rA, πR.rB, rFL, πL.forkW,
            mkSmallVec outPreS h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            mkBigVec outPreB h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            πL.postAS, πL.postAB,
            mkSmallVec outPostBS h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            mkBigVec outPostBB h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
            cluster2SplitPlan_leftFirst w Δ a b m pL pR pS)
        else none
      | _, _, _ => none := rfl

theorem candSplit2RightFirst_apply {K W Δ : ℕ} (w : V → ℕ) (a b m : V)
    (tL tR : DPTable2 V K W Δ) (tS : DPTable1 V K W Δ)
    (x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ) :
    candSplit2RightFirst w a b m tL tR tS x =
      (candSplit2LeftFirst w b a m tR.swap tL.swap tS x).map (fun p ↦ (p.1.swap, p.2.swap)) := rfl

theorem dpCluster1M_leaf (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (u a : V) :
    dpCluster1M w K W Δ hΔ (.leaf u a) = dpLeaf1M w K W Δ hΔ u a := rfl

theorem dpCluster1M_merge (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a : V) (t₁ t₂ : Cluster1 V) :
    dpCluster1M w K W Δ hΔ (.merge a t₁ t₂) = (do
      let tbl₁ ← dpCluster1M w K W Δ hΔ t₁
      let tbl₂ ← dpCluster1M w K W Δ hΔ t₂
      tabulateAllM (K + 1) (candMerge1 tbl₁ tbl₂) (fun _ ↦ none)) := rfl

theorem dpCluster1M_split (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a b : V)
    (mid : Option (Cluster2 V)) (rest : Option (Cluster1 V)) :
    dpCluster1M w K W Δ hΔ (.split a b mid rest) =
      ((match mid with
        | none => dpEmpty2M w K W Δ hΔ a b
        | some tM => dpCluster2M w K W Δ hΔ tM) : TimeM ℕ (DPTable2 V K W Δ)) >>= fun tblM ↦
      ((match rest with
        | none => dpEmpty1M w K W Δ hΔ b
        | some tR => dpCluster1M w K W Δ hΔ tR) : TimeM ℕ (DPTable1 V K W Δ)) >>= fun tblR ↦
      tabulateAllM (K * K + 1) (candSplit1 w a b tblM tblR) (fun _ ↦ none) := by
  rw [dpCluster1M.eq_def]

theorem dpCluster2M_leaf (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (u a b : V) :
    dpCluster2M w K W Δ hΔ (.leaf u a b) = dpLeaf2M w K W Δ hΔ u a b := rfl

theorem dpCluster2M_split (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (a b m : V)
    (left right : Option (Cluster2 V)) (side : Option (Cluster1 V)) :
    dpCluster2M w K W Δ hΔ (.split a b m left right side) =
      ((match left with
        | none => dpEmpty2M w K W Δ hΔ a m
        | some tL => dpCluster2M w K W Δ hΔ tL) : TimeM ℕ (DPTable2 V K W Δ)) >>= fun tblL ↦
      ((match right with
        | none => dpEmpty2M w K W Δ hΔ m b
        | some tR => dpCluster2M w K W Δ hΔ tR) : TimeM ℕ (DPTable2 V K W Δ)) >>= fun tblR ↦
      ((match side with
        | none => dpEmpty1M w K W Δ hΔ m
        | some tS => dpCluster1M w K W Δ hΔ tS) : TimeM ℕ (DPTable1 V K W Δ)) >>= fun tblS ↦
      tabulateAllM (K + 1) (candSplit2MFork w m tblL tblR tblS) (fun _ ↦ none) >>= fun t1 ↦
      tabulateAllM (K * K + 1) (candSplit2LeftFirst w a b m tblL tblR tblS) t1 >>= fun t2 ↦
      tabulateAllM (K * K + 1) (candSplit2RightFirst w a b m tblL tblR tblS) t2 := by
  rw [dpCluster2M.eq_def]

theorem dpRootM_eq (w : V → ℕ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (CT : RootCluster V) :
    dpRootM w K W Δ hΔ CT =
      (match CT.rest with
        | none => dpEmpty1M w K W Δ hΔ CT.root
        | some tR => dpCluster1M w K W Δ hΔ tR) >>= fun tbl ↦
      findFirstAllM (K * K + 1) (fun π : Profile1 K W Δ ↦
        match tbl π with
        | none => none
        | some p =>
          if ∀ r : Fin K, r.1 ≤ π.rA.1 →
              (0 < (π.s r).1 ∨ 0 < (π.b r).1 ∨ r = π.rA) →
              (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1),
                ((π.s j).1 + (π.b j).1)) < (r.1 + 1) * Δ then
            some (p.compile CT.root)
          else none) := rfl

end DPAlgorithm

end Papers.arxiv_2504_17887
