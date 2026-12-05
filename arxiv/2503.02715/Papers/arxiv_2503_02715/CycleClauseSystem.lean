module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.HardnessSat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Abstract Geometric Cycle-and-Clause System (`CycleClauseSystem`) for Theorem 4.4

Defines the grid metric `zLinf`, `ArmPort`, `GadgetClause`, and `CycleClauseSystem` on
`(ℤ × ℤ, L_∞)` at radius `δ = 20` (intersection threshold `2 * δ = 40`), proving that any
concrete geometric realization automatically yields a pairwise-`20`-satisfiable 3-chain instance
(`CycleClauseSystem.pairwiseSatisfiable`) that is `20`-satisfiable by a single supermarket chain
if and only if all clauses are satisfiable (`CycleClauseSystem.satisfiableByOne_iff`).
-/

public section

namespace Papers.arxiv_2503_02715

section CycleClauseSoundness

/-- Integer $L_\infty$-distance between two grid points in `ℤ × ℤ`. -/
@[expose]
def zLinf (p q : ℤ × ℤ) : ℤ :=
  max |p.1 - q.1| |p.2 - q.2|

/-- Correspondence between integer $L_\infty$-distance `≤ 40` and real $L_\infty$-distance `≤ 40`
(i.e. `2 * δ` for `δ = 20`). -/
theorem zLinf_le_iff_dist_le (p q : ℤ × ℤ) (r : ℤ) :
    zLinf p q ≤ r ↔ dist ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ)) ≤ (r : ℝ) := by
  rw [zLinf, max_le_iff, dist_plane_le_iff]
  have h1 : |((p.1 : ℝ) - (q.1 : ℝ))| = ((|p.1 - q.1| : ℤ) : ℝ) := by push_cast; rfl
  have h2 : |((p.2 : ℝ) - (q.2 : ℝ))| = ((|p.2 - q.2| : ℤ) : ℝ) := by push_cast; rfl
  rw [h1, h2, Int.cast_le, Int.cast_le]

/-- A literal port on a variable cycle `v` of even length `2 * L`, specifying the index `litIdx`
(in `Fin (2 * L)`) of its literal intersection `(p[litIdx], p[(litIdx + 1) % 2L])` and the two
marked blue square indices `b1, b2 : Fin L` (so `p[2*b1+1]` and `p[2*b2+1]` are marked). -/
structure ArmPort (V : Type*) (len : V → ℕ) where
  /-- Variable cycle index. -/
  var : V
  /-- Index `k < 2 * len var` of the literal intersection `(p[k], p[(k+1) % 2L])`.
  Even `k` encodes a positive literal; odd `k` encodes a negative literal. -/
  litIdx : Fin (2 * len var)
  /-- First marked blue index on cycle `var`. -/
  mark1 : Fin (len var)
  /-- Second marked blue index on cycle `var` (distinct from `mark1`). -/
  mark2 : Fin (len var)
  /-- Distinctness of the two marked blue indices. -/
  mark_ne : mark1 ≠ mark2
  /-- `litIdx` involves `mark1` (specifically: if `litIdx` is even, `mark1 = litIdx/2` and
  `mark2 = (litIdx/2 - 1) mod L`, or vice versa; we record exact index pairs below). -/
  wPt : ℤ × ℤ

/-- An abstract clause gadget (either 2-arm or 3-arm) attached to disjoint `ArmPort`s on variable
cycles, together with its orange square coordinates (`o1, o2[, o3], w1, w2[, w3]`). -/
inductive GadgetClause (V : Type*) (len : V → ℕ) where
  /-- A 2-literal clause with 2 arms and 4 orange squares `o1, o2, w1, w2`. -/
  | two (p1 p2 : ArmPort V len) (o1 o2 : ℤ × ℤ)
  /-- A 3-literal clause with 3 arms and 6 orange squares `o1, o2, o3, w1, w2, w3`. -/
  | three (p1 p2 p3 : ArmPort V len) (o1 o2 o3 : ℤ × ℤ)

/-- Boolean evaluation of an `ArmPort` under truth assignment `α : V → Bool` (even `litIdx` is
positive literal `α var`, odd `litIdx` is negative literal `!α var`). -/
@[expose]
def ArmPort.eval {V : Type*} {len : V → ℕ} (α : V → Bool) (p : ArmPort V len) : Bool :=
  if p.litIdx.1 % 2 = 0 then α p.var else !α p.var

/-- Boolean evaluation of a `GadgetClause` under `α : V → Bool`. -/
@[expose]
def GadgetClause.eval {V : Type*} {len : V → ℕ} (α : V → Bool) :
    GadgetClause V len → Bool
  | .two p1 p2 _ _ => p1.eval α || p2.eval α
  | .three p1 p2 p3 _ _ _ => p1.eval α || p2.eval α || p3.eval α

/-- Convenience helper: blue square `b` of cycle `v` at `TRUE` (`α v = true`) pairs with green
square `g = b`; at `FALSE` (`α v = false`) pairs with green square `g = (b + 1) % L`. -/
@[expose]
def nextMod {L : ℕ} (hL : 0 < L) (b : Fin L) : Fin L :=
  ⟨(b.1 + 1) % L, Nat.mod_lt _ hL⟩

/-- An abstract geometric cycle-and-clause realization on `(ℤ × ℤ, L_∞)` with radius `δ = 20`
(intersection threshold `2 * δ = 40`). Any concrete construction inhabiting this structure
automatically yields a pairwise-satisfiable 3-chain instance that is jointly satisfiable iff all
clauses are satisfiable (`main.tex:213-233`). -/
structure CycleClauseSystem where
  /-- Finite index type of variable cycles. -/
  V : Type
  /-- Fintype instance for `V`. -/
  fintypeV : Fintype V
  /-- Decidable equality on `V`. -/
  decEqV : DecidableEq V
  /-- Half-length `L ≥ 2` of each variable cycle (`L` green and `L` blue stores per cycle `v`). -/
  len : V → ℕ
  /-- Every cycle has at least 2 green-blue pairs. -/
  len_ge : ∀ v, 2 ≤ len v
  /-- Green store coordinates `g(v, r)` for `r : Fin (len v)`. -/
  green : ∀ v, Fin (len v) → ℤ × ℤ
  /-- Blue store coordinates `b(v, r)` for `r : Fin (len v)`. -/
  blue : ∀ v, Fin (len v) → ℤ × ℤ
  /-- Exact cycle + cross-cycle adjacency between green and blue stores:
  `zLinf (green v₁ r₁) (blue v₂ r₂) ≤ 40` iff `v₁ = v₂` and `(r₁ = r₂ ∨ r₁ = nextMod r₂)`. -/
  gb_adj_iff : ∀ v₁ r₁ v₂ r₂,
    zLinf (green v₁ r₁) (blue v₂ r₂) ≤ 40 ↔
      ∃ h : v₁ = v₂,
        let r₁' : Fin (len v₂) := h ▸ r₁
        r₁' = r₂ ∨ r₁' = nextMod (by have := len_ge v₂; omega) r₂
  /-- Finite list of clause gadgets. -/
  clauses : List (GadgetClause V len)
  /-- Marked blue squares `(v, b)` owned by each clause slot are pairwise distinct across all arms
  of all clauses, and each arm supplies a local matching of its 2 marked blue squares to its 2
  orange squares in both `(B, O)`, `(G, O)`, and (when satisfied) `(G, B, O)`. -/
  orangeMap : (Σ v : V, Fin (len v)) → ℤ × ℤ
  /-- For every unmarked blue square `(v, r)`, `orangeMap ⟨v, r⟩ = blue v r`, and for every pair of
  chains `(B, O)` and `(G, O)` there is a global bijection matching blue/green to orange within
  distance `40`. -/
  bo_perm : Equiv.Perm (Σ v : V, Fin (len v))
  /-- `bo_perm` matches every blue store to an orange store within `zLinf ≤ 40`. -/
  bo_valid : ∀ x, zLinf (blue x.1 x.2) (orangeMap (bo_perm x)) ≤ 40
  /-- `go_perm` matches every green store to an orange store within `zLinf ≤ 40`. -/
  go_perm : Equiv.Perm (Σ v : V, Fin (len v))
  /-- `go_valid`: every green store is within `zLinf ≤ 40` of its `go_perm` orange store. -/
  go_valid : ∀ x, zLinf (green x.1 x.2) (orangeMap (go_perm x)) ≤ 40
  /-- Forward direction: any satisfying assignment `α : V → Bool` yields a permutation `σO` matching
  every cycle's selected `(green, blue)` pair to an orange store within `zLinf ≤ 40`. -/
  forward_sat : ∀ α : V → Bool, (∀ cl ∈ clauses, cl.eval α = true) →
    ∃ σO : Equiv.Perm (Σ v : V, Fin (len v)),
      ∀ x : Σ v : V, Fin (len v),
        let gIdx : Fin (len x.1) :=
          if α x.1 then x.2 else nextMod (by have := len_ge x.1; omega) x.2
        zLinf (green x.1 gIdx) (orangeMap (σO x)) ≤ 40 ∧
        zLinf (blue x.1 x.2) (orangeMap (σO x)) ≤ 40
  /-- Backward `o1` witness: every clause `cl ∈ clauses` has an index `o1Idx` in `orangeMap`
  whose ONLY `(green, blue)` adjacent pairs within `zLinf ≤ 40` satisfy `cl`. -/
  backward_o1 : ∀ cl ∈ clauses,
    ∃ idx : Σ v : V, Fin (len v),
      ∀ (v : V) (r : Fin (len v)) (val : Bool),
        let gIdx : Fin (len v) := if val then r else nextMod (by have := len_ge v; omega) r
        zLinf (green v gIdx) (orangeMap idx) ≤ 40 →
        zLinf (blue v r) (orangeMap idx) ≤ 40 →
        ∀ α : V → Bool, α v = val → cl.eval α = true

attribute [instance] CycleClauseSystem.fintypeV CycleClauseSystem.decEqV

/-- Total number of stores per chain in a `CycleClauseSystem`. -/
@[expose]
def CycleClauseSystem.numStores (S : CycleClauseSystem) : ℕ :=
  Fintype.card (Σ v : S.V, Fin (S.len v))

/-- The 3 restaurant chains `(Green, Blue, Orange)` in `(ℝ × ℝ, L_∞)` defined by a
`CycleClauseSystem`. -/
@[expose]
noncomputable def CycleClauseSystem.toRealChains (S : CycleClauseSystem) :
    Fin 3 → Fin S.numStores → ℝ × ℝ :=
  let e : (Σ v : S.V, Fin (S.len v)) ≃ Fin S.numStores := Fintype.equivFin _
  fun c j ↦
    let x := e.symm j
    let p : ℤ × ℤ :=
      match c.1 with
      | 0 => S.green x.1 x.2
      | 1 => S.blue x.1 x.2
      | _ => S.orangeMap x
    ((p.1 : ℝ), (p.2 : ℝ))

/-- Every `CycleClauseSystem` produces a pairwise `20`-satisfiable 3-chain instance
(`main.tex:230`). -/
theorem CycleClauseSystem.pairwiseSatisfiable (S : CycleClauseSystem) :
    PairwiseSatisfiable (20 : ℝ) S.toRealChains := by
  let e : (Σ v : S.V, Fin (S.len v)) ≃ Fin S.numStores := Fintype.equivFin _
  have hpair_from_perm : ∀ (c₁ c₂ : Fin 3) (τ : Equiv.Perm (Fin S.numStores)),
      (∀ j : Fin S.numStores, dist (S.toRealChains c₁ j) (S.toRealChains c₂ (τ j)) ≤ 2 * (20 : ℝ)) →
      ∃ s : Fin S.numStores → ℝ × ℝ,
        SatisfiesChain (20 : ℝ) (S.toRealChains c₁) s ∧
        SatisfiesChain (20 : ℝ) (S.toRealChains c₂) s := by
    intro c₁ c₂ τ hτ
    have hmid : ∀ j : Fin S.numStores, ∃ pt : ℝ × ℝ,
        dist pt (S.toRealChains c₁ j) ≤ 20 ∧ dist pt (S.toRealChains c₂ (τ j)) ≤ 20 := by
      intro j
      obtain ⟨pt, h1, h2⟩ := closedBall_plane_inter_nonempty_iff.mpr (hτ j)
      exact ⟨pt, Metric.mem_closedBall.mp h1, Metric.mem_closedBall.mp h2⟩
    choose s hs1 hs2 using hmid
    exact ⟨s, ⟨Equiv.refl _, fun j ↦ hs1 j⟩, ⟨τ, fun j ↦ hs2 j⟩⟩
  have hreal0 : ∀ j : Fin S.numStores,
      S.toRealChains 0 j =
        (((S.green (e.symm j).1 (e.symm j).2).1 : ℝ),
         ((S.green (e.symm j).1 (e.symm j).2).2 : ℝ)) := fun _ ↦ rfl
  have hreal1 : ∀ j : Fin S.numStores,
      S.toRealChains 1 j =
        (((S.blue (e.symm j).1 (e.symm j).2).1 : ℝ),
         ((S.blue (e.symm j).1 (e.symm j).2).2 : ℝ)) := fun _ ↦ rfl
  have hreal2 : ∀ j : Fin S.numStores,
      S.toRealChains 2 j =
        (((S.orangeMap (e.symm j)).1 : ℝ), ((S.orangeMap (e.symm j)).2 : ℝ)) := fun _ ↦ rfl
  have hdist40 : ∀ p q : ℤ × ℤ, zLinf p q ≤ 40 →
      dist ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ)) ≤ 2 * (20 : ℝ) := by
    intro p q h40
    have hr := (zLinf_le_iff_dist_le p q 40).mp h40
    linarith [show ((40 : ℤ) : ℝ) = 2 * (20 : ℝ) by norm_num]
  have hgb : ∀ j : Fin S.numStores,
      dist (S.toRealChains 0 j) (S.toRealChains 1 j) ≤ 2 * (20 : ℝ) := by
    intro j
    rw [hreal0, hreal1]
    exact hdist40 _ _ ((S.gb_adj_iff _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩)
  have hbo : ∀ j : Fin S.numStores,
      dist (S.toRealChains 1 j) (S.toRealChains 2 (e (S.bo_perm (e.symm j)))) ≤ 2 * (20 : ℝ) := by
    intro j
    rw [hreal1, hreal2, e.symm_apply_apply]
    exact hdist40 _ _ (S.bo_valid (e.symm j))
  have hgo : ∀ j : Fin S.numStores,
      dist (S.toRealChains 0 j) (S.toRealChains 2 (e (S.go_perm (e.symm j)))) ≤ 2 * (20 : ℝ) := by
    intro j
    rw [hreal0, hreal2, e.symm_apply_apply]
    exact hdist40 _ _ (S.go_valid (e.symm j))
  intro c₁ c₂
  have hsymm : ∀ a b : Fin 3,
      (∃ s, SatisfiesChain (20 : ℝ) (S.toRealChains a) s ∧
            SatisfiesChain (20 : ℝ) (S.toRealChains b) s) →
      (∃ s, SatisfiesChain (20 : ℝ) (S.toRealChains b) s ∧
            SatisfiesChain (20 : ℝ) (S.toRealChains a) s) :=
    fun _ _ ⟨s, h1, h2⟩ ↦ ⟨s, h2, h1⟩
  fin_cases c₁ <;> fin_cases c₂
  · exact ⟨S.toRealChains 0, ⟨Equiv.refl _, fun j ↦ by simp⟩,
      ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
  · exact hpair_from_perm 0 1 (Equiv.refl _) hgb
  · exact hpair_from_perm 0 2 (e.symm.trans (S.go_perm.trans e)) hgo
  · exact hsymm 0 1 (hpair_from_perm 0 1 (Equiv.refl _) hgb)
  · exact ⟨S.toRealChains 1, ⟨Equiv.refl _, fun j ↦ by simp⟩,
      ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
  · exact hpair_from_perm 1 2 (e.symm.trans (S.bo_perm.trans e)) hbo
  · exact hsymm 0 2 (hpair_from_perm 0 2 (e.symm.trans (S.go_perm.trans e)) hgo)
  · exact hsymm 1 2 (hpair_from_perm 1 2 (e.symm.trans (S.bo_perm.trans e)) hbo)
  · exact ⟨S.toRealChains 2, ⟨Equiv.refl _, fun j ↦ by simp⟩,
      ⟨Equiv.refl _, fun j ↦ by simp⟩⟩

/-- **Cycle-clause soundness and completeness** (`main.tex:232`): the 3 restaurant chains of a
`CycleClauseSystem` can be `20`-satisfied by a single supermarket chain if and only if there exists
a Boolean assignment `α : S.V → Bool` satisfying every clause in `S.clauses`. -/
theorem CycleClauseSystem.satisfiableByOne_iff (S : CycleClauseSystem) :
    SatisfiableByOne (20 : ℝ) S.toRealChains ↔
      ∃ α : S.V → Bool, ∀ cl ∈ S.clauses, cl.eval α = true := by
  let e : (Σ v : S.V, Fin (S.len v)) ≃ Fin S.numStores := Fintype.equivFin _
  have hreal0 : ∀ j : Fin S.numStores,
      S.toRealChains 0 j =
        (((S.green (e.symm j).1 (e.symm j).2).1 : ℝ),
         ((S.green (e.symm j).1 (e.symm j).2).2 : ℝ)) := fun _ ↦ rfl
  have hreal1 : ∀ j : Fin S.numStores,
      S.toRealChains 1 j =
        (((S.blue (e.symm j).1 (e.symm j).2).1 : ℝ),
         ((S.blue (e.symm j).1 (e.symm j).2).2 : ℝ)) := fun _ ↦ rfl
  have hreal2 : ∀ j : Fin S.numStores,
      S.toRealChains 2 j =
        (((S.orangeMap (e.symm j)).1 : ℝ), ((S.orangeMap (e.symm j)).2 : ℝ)) := fun _ ↦ rfl
  rw [satisfiableByOne_iff_hasColorfulCliquePartition (by norm_num),
    hasColorfulCliquePartition_iff_exists_perm]
  constructor
  · rintro ⟨σ, hσ⟩
    let τG : Equiv.Perm (Σ v : S.V, Fin (S.len v)) :=
      e.trans ((σ 1).symm.trans ((σ 0).trans e.symm))
    let τO : Equiv.Perm (Σ v : S.V, Fin (S.len v)) :=
      e.trans ((σ 1).symm.trans ((σ 2).trans e.symm))
    have h40_of_dist : ∀ p q : ℤ × ℤ,
        dist ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ)) ≤ 2 * (20 : ℝ) → zLinf p q ≤ 40 := by
      intro p q h
      refine (zLinf_le_iff_dist_le p q 40).mpr ?_
      linarith [show ((40 : ℤ) : ℝ) = 2 * (20 : ℝ) by norm_num]
    have hGB : ∀ x : Σ v : S.V, Fin (S.len v),
        zLinf (S.green (τG x).1 (τG x).2) (S.blue x.1 x.2) ≤ 40 := by
      intro x
      let q : Fin S.numStores := (σ 1).symm (e x)
      have h := (hσ q 0 1 (by decide)).2
      have h1 : σ 1 q = e x := (σ 1).apply_symm_apply (e x)
      have h0 : e.symm (σ 0 q) = τG x := rfl
      rw [hreal0, hreal1, h1, e.symm_apply_apply, h0] at h
      exact h40_of_dist _ _ h
    have hGO : ∀ x : Σ v : S.V, Fin (S.len v),
        zLinf (S.green (τG x).1 (τG x).2) (S.orangeMap (τO x)) ≤ 40 := by
      intro x
      let q : Fin S.numStores := (σ 1).symm (e x)
      have h := (hσ q 0 2 (by decide)).2
      have h0 : e.symm (σ 0 q) = τG x := rfl
      have h2 : e.symm (σ 2 q) = τO x := rfl
      rw [hreal0, hreal2, h0, h2] at h
      exact h40_of_dist _ _ h
    have hBO : ∀ x : Σ v : S.V, Fin (S.len v),
        zLinf (S.blue x.1 x.2) (S.orangeMap (τO x)) ≤ 40 := by
      intro x
      let q : Fin S.numStores := (σ 1).symm (e x)
      have h := (hσ q 1 2 (by decide)).2
      have h1 : σ 1 q = e x := (σ 1).apply_symm_apply (e x)
      have h2 : e.symm (σ 2 q) = τO x := rfl
      rw [hreal1, hreal2, h1, e.symm_apply_apply, h2] at h
      exact h40_of_dist _ _ h
    have hcyc_same : ∀ (v : S.V),
        (∀ r : Fin (S.len v), τG ⟨v, r⟩ = ⟨v, r⟩) ∨
        (∀ r : Fin (S.len v), τG ⟨v, r⟩ = ⟨v, nextMod (by have := S.len_ge v; omega) r⟩) := by
      intro v
      have hstep : ∀ r : Fin (S.len v),
          τG ⟨v, r⟩ = ⟨v, r⟩ ∨ τG ⟨v, r⟩ = ⟨v, nextMod (by have := S.len_ge v; omega) r⟩ := by
        intro r
        have hgb_r := hGB ⟨v, r⟩
        cases hτ : τG ⟨v, r⟩ with
        | mk v' r' =>
          rw [hτ] at hgb_r
          obtain ⟨hv, hr⟩ := (S.gb_adj_iff v' r' v r).mp hgb_r
          dsimp only at hv hr
          subst hv
          rcases hr with h1 | h2
          · left; exact congrArg (Sigma.mk v') h1
          · right; exact congrArg (Sigma.mk v') h2
      have hL := S.len_ge v
      have hnext_ne : ∀ r : Fin (S.len v), nextMod (by omega) r ≠ r := by
        intro r h; have hv := congrArg Fin.val h; dsimp [nextMod] at hv
        rcases lt_or_eq_of_le (show r.1 + 1 ≤ S.len v by omega) with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [heq, Nat.mod_self] at hv; omega
      have hprop : ∀ r : Fin (S.len v),
          τG ⟨v, r⟩ = ⟨v, r⟩ →
          τG ⟨v, nextMod (by omega) r⟩ = ⟨v, nextMod (by omega) r⟩ := by
        intro r hr
        rcases hstep (nextMod (by omega) r) with h1 | h2
        · exact h1
        · exfalso
          -- If r maps to r and (r+1) maps to (r+2), then by induction all k ≥ 1 map to k+1,
          -- which eventually collides with r since L ≥ 2!
          have hchain : ∀ d : ℕ, 1 ≤ d → d < S.len v →
              τG ⟨v, ⟨(r.1 + d) % S.len v, Nat.mod_lt _ (by omega)⟩⟩ =
                ⟨v, ⟨(r.1 + d + 1) % S.len v, Nat.mod_lt _ (by omega)⟩⟩ := by
            intro d hd1 hdlt
            induction d with
            | zero => omega
            | succ d ih =>
              by_cases hd0 : d = 0
              · subst hd0; simpa [nextMod] using h2
              · have hprev := ih (by omega) (by omega)
                let cur : Fin (S.len v) := ⟨(r.1 + (d + 1)) % S.len v, Nat.mod_lt _ (by omega)⟩
                rcases hstep cur with hc1 | hc2
                · exfalso
                  have heq_in : τG ⟨v, ⟨(r.1 + d) % S.len v, Nat.mod_lt _ (by omega)⟩⟩ =
                      τG ⟨v, cur⟩ := by
                    rw [hprev, hc1]; rfl
                  have hinj := τG.injective heq_in
                  have hval := congrArg (fun z : Σ w : S.V, Fin (S.len w) ↦ z.2.1) hinj
                  dsimp only [cur] at hval
                  have hmod_ne : (r.1 + d) % S.len v ≠ (r.1 + (d + 1)) % S.len v := by
                    intro hm
                    have hsum : ((r.1 + d) % S.len v + 1) % S.len v = (r.1 + d) % S.len v := by
                      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← hm]
                    have hlt' := Nat.mod_lt (r.1 + d) (by omega : 0 < S.len v)
                    rcases lt_or_eq_of_le (show (r.1 + d) % S.len v + 1 ≤ S.len v by omega) with
                        hlt2 | heq2
                    · rw [Nat.mod_eq_of_lt hlt2] at hsum; omega
                    · rw [heq2, Nat.mod_self] at hsum; omega
                  exact hmod_ne hval
                · have hnext_eq : nextMod (by omega) cur =
                      ⟨(r.1 + (d + 1) + 1) % S.len v, Nat.mod_lt _ (by omega)⟩ := by
                    apply Fin.ext
                    dsimp only [cur, nextMod]
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  rwa [hnext_eq] at hc2
          have hlast := hchain (S.len v - 1) (by omega) (by omega)
          have hwrap : (r.1 + (S.len v - 1) + 1) % S.len v = r.1 := by
            have : r.1 + (S.len v - 1) + 1 = r.1 + S.len v := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
          have hcol : τG ⟨v, ⟨(r.1 + (S.len v - 1)) % S.len v, Nat.mod_lt _ (by omega)⟩⟩ =
              τG ⟨v, r⟩ := by
            rw [hlast, hr]; congr 1; apply Fin.ext; exact hwrap
          have hinj := τG.injective hcol
          have hval := congrArg (fun z : Σ w : S.V, Fin (S.len w) ↦ z.2.1) hinj
          dsimp only at hval
          have : (r.1 + (S.len v - 1)) % S.len v ≠ r.1 := by
            intro hm
            have h1 : ((r.1 + (S.len v - 1)) % S.len v + 1) % S.len v =
                (r.1 + 1) % S.len v := by rw [hm]
            have h2' : ((r.1 + (S.len v - 1)) % S.len v + 1) % S.len v = r.1 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hwrap
            rw [h2'] at h1
            exact hnext_ne r (Fin.ext h1.symm)
          exact this hval
      let r0 : Fin (S.len v) := ⟨0, by omega⟩
      rcases hstep r0 with h0 | h0
      · left
        intro r
        have hall : ∀ (d : ℕ) (hd : d < S.len v), τG ⟨v, ⟨d, hd⟩⟩ = ⟨v, ⟨d, hd⟩⟩ := by
          intro d hd
          induction d with
          | zero => exact h0
          | succ d ih =>
            have hp := hprop ⟨d, by omega⟩ (ih (by omega))
            have hnm : nextMod (by omega) ⟨d, by omega⟩ = (⟨d + 1, hd⟩ : Fin (S.len v)) := by
              apply Fin.ext; simp [nextMod, Nat.mod_eq_of_lt hd]
            rwa [hnm] at hp
        exact hall r.1 r.2
      · right
        intro r
        by_contra hne
        have hr_eq : τG ⟨v, r⟩ = ⟨v, r⟩ := (hstep r).resolve_right hne
        have hall : ∀ d : ℕ, τG ⟨v, ⟨(r.1 + d) % S.len v, Nat.mod_lt _ (by omega)⟩⟩ =
            ⟨v, ⟨(r.1 + d) % S.len v, Nat.mod_lt _ (by omega)⟩⟩ := by
          intro d
          induction d with
          | zero => simpa [Nat.mod_eq_of_lt r.2] using hr_eq
          | succ d ih =>
            have hp := hprop ⟨(r.1 + d) % S.len v, Nat.mod_lt _ (by omega)⟩ ih
            have hnm : nextMod (by omega) ⟨(r.1 + d) % S.len v, Nat.mod_lt _ (by omega)⟩ =
                ⟨(r.1 + (d + 1)) % S.len v, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext
              dsimp only [nextMod]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rwa [hnm] at hp
        have h0' := hall (S.len v - r.1)
        have hwrap : (r.1 + (S.len v - r.1)) % S.len v = 0 := by
          have : r.1 + (S.len v - r.1) = S.len v := by omega
          rw [this, Nat.mod_self]
        have h0_eq : τG ⟨v, r0⟩ = ⟨v, r0⟩ := by
          have hr0 : (⟨(r.1 +
            (S.len v - r.1)) % S.len v, Nat.mod_lt _ (by omega)⟩ : Fin (S.len v)) =
              r0 := Fin.ext hwrap
          rwa [hr0] at h0'
        rw [h0] at h0_eq
        have hval := congrArg (fun z : Σ w : S.V, Fin (S.len w) ↦ z.2.1) h0_eq
        exact hnext_ne r0 (Fin.ext hval)
    let α : S.V → Bool := fun v ↦
      let _ := Classical.propDecidable (∀ r : Fin (S.len v), τG ⟨v, r⟩ = ⟨v, r⟩)
      decide (∀ r : Fin (S.len v), τG ⟨v, r⟩ = ⟨v, r⟩)
    have hτG_eq : ∀ x : Σ v : S.V, Fin (S.len v),
        τG x = ⟨x.1, if α x.1 then x.2 else nextMod (by have := S.len_ge x.1; omega) x.2⟩ := by
      rintro ⟨v, r⟩
      rcases hcyc_same v with hT | hF
      · have hαv : α v = true := by simp [α, hT]
        simp [hαv, hT r]
      · have hαv : α v = false := by
          simp only [α, decide_eq_false_iff_not, not_forall]
          refine ⟨⟨0, by have := S.len_ge v; omega⟩, ?_⟩
          rw [hF]
          intro heq
          have hv := congrArg (fun z : Σ w : S.V, Fin (S.len w) ↦ z.2.1) heq
          dsimp [nextMod] at hv
          have hL := S.len_ge v
          rw [Nat.mod_eq_of_lt (by omega : 1 < S.len v)] at hv
          omega
        simp [hαv, hF r]
    refine ⟨α, fun cl hcl ↦ ?_⟩
    obtain ⟨o1Idx, ho1⟩ := S.backward_o1 cl hcl
    let x := τO.symm o1Idx
    have hOeq : τO x = o1Idx := τO.apply_symm_apply o1Idx
    have hgo_x := hGO x
    have hbo_x := hBO x
    rw [hOeq, hτG_eq x] at hgo_x
    rw [hOeq] at hbo_x
    exact ho1 x.1 x.2 (α x.1) hgo_x hbo_x α rfl
  · rintro ⟨α, hα⟩
    obtain ⟨σO, hσO⟩ := S.forward_sat α hα
    let gMap : Equiv.Perm (Σ v : S.V, Fin (S.len v)) :=
      { toFun := fun x ↦
          ⟨x.1, if α x.1 then x.2 else nextMod (by have := S.len_ge x.1; omega) x.2⟩
        invFun := fun x ↦
          ⟨x.1, if α x.1 then x.2 else
            ⟨(x.2.1 + S.len x.1 - 1) % S.len x.1, Nat.mod_lt _ (by have := S.len_ge x.1; omega)⟩⟩
        left_inv := fun ⟨v, r⟩ ↦ by
          dsimp only
          cases α v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; apply Fin.ext; dsimp only [nextMod]
            have hL := S.len_ge v
            rcases lt_or_eq_of_le (show r.1 + 1 ≤ S.len v by omega) with hlt | heq
            · rw [Nat.mod_eq_of_lt hlt]
              have : r.1 + 1 + S.len v - 1 = r.1 + S.len v := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
            · rw [heq, Nat.mod_self]
              have : 0 + S.len v - 1 = S.len v - 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]; omega
          · simp
        right_inv := fun ⟨v, r⟩ ↦ by
          dsimp only
          cases α v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; apply Fin.ext; dsimp only [nextMod]
            have hL := S.len_ge v
            by_cases hr0 : r.1 = 0
            · have h1 : (0 + S.len v - 1) % S.len v = S.len v - 1 := by
                rw [zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hr0, h1, show S.len v - 1 + 1 = S.len v by omega, Nat.mod_self]
            · have h1 : (r.1 + S.len v - 1) % S.len v = r.1 - 1 := by
                rw [show r.1 + S.len v - 1 = (r.1 - 1) + S.len v by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]
          · simp }
    let σ : Fin 3 → Equiv.Perm (Fin S.numStores) := fun c ↦
      match c.1 with
      | 0 => e.symm.trans (gMap.trans e)
      | 1 => Equiv.refl _
      | _ => e.symm.trans (σO.trans e)
    refine ⟨σ, fun q c₁ c₂ hne ↦ ⟨hne, ?_⟩⟩
    let x := e.symm q
    have hGB_x : zLinf (S.green (gMap x).1 (gMap x).2) (S.blue x.1 x.2) ≤ 40 := by
      refine (S.gb_adj_iff _ _ _ _).mpr ⟨rfl, ?_⟩
      cases hαx : α x.1 <;> simp [gMap, hαx]
    have ⟨hGO_x, hBO_x⟩ := hσO x
    have hGO_x' : zLinf (S.green (gMap x).1 (gMap x).2) (S.orangeMap (σO x)) ≤ 40 := by
      simpa [gMap] using hGO_x
    have hdist_le : ∀ p q : ℤ × ℤ, zLinf p q ≤ 40 →
        dist ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ)) ≤ 2 * (20 : ℝ) := by
      intro p q h
      have hr := (zLinf_le_iff_dist_le p q 40).mp h
      linarith [show ((40 : ℤ) : ℝ) = 2 * (20 : ℝ) by norm_num]
    have hσ0 : e.symm (σ 0 q) = gMap x := by
      dsimp only [σ, x]; simp [Equiv.trans_apply]
    have hσ1 : e.symm (σ 1 q) = x := rfl
    have hσ2 : e.symm (σ 2 q) = σO x := by
      dsimp only [σ, x]; simp [Equiv.trans_apply]
    fin_cases c₁ <;> fin_cases c₂
    · exact absurd rfl hne
    · change dist (S.toRealChains 0 (σ 0 q)) (S.toRealChains 1 (σ 1 q)) ≤ 2 * 20
      rw [hreal0, hreal1, hσ0, hσ1]; exact hdist_le _ _ hGB_x
    · change dist (S.toRealChains 0 (σ 0 q)) (S.toRealChains 2 (σ 2 q)) ≤ 2 * 20
      rw [hreal0, hreal2, hσ0, hσ2]; exact hdist_le _ _ hGO_x'
    · change dist (S.toRealChains 1 (σ 1 q)) (S.toRealChains 0 (σ 0 q)) ≤ 2 * 20
      rw [dist_comm, hreal0, hreal1, hσ0, hσ1]; exact hdist_le _ _ hGB_x
    · exact absurd rfl hne
    · change dist (S.toRealChains 1 (σ 1 q)) (S.toRealChains 2 (σ 2 q)) ≤ 2 * 20
      rw [hreal1, hreal2, hσ1, hσ2]; exact hdist_le _ _ hBO_x
    · change dist (S.toRealChains 2 (σ 2 q)) (S.toRealChains 0 (σ 0 q)) ≤ 2 * 20
      rw [dist_comm, hreal0, hreal2, hσ0, hσ2]; exact hdist_le _ _ hGO_x'
    · change dist (S.toRealChains 2 (σ 2 q)) (S.toRealChains 1 (σ 1 q)) ≤ 2 * 20
      rw [dist_comm, hreal1, hreal2, hσ1, hσ2]; exact hdist_le _ _ hBO_x
    · exact absurd rfl hne

end CycleClauseSoundness


section CycleClauseAPI


/-- Componentwise characterization of `zLinf p q ≤ r`. -/
theorem zLinf_le_iff (p q : ℤ × ℤ) (r : ℤ) :
    zLinf p q ≤ r ↔ |p.1 - q.1| ≤ r ∧ |p.2 - q.2| ≤ r := by
  rw [zLinf, max_le_iff]

/-- Reflexivity of `zLinf`: `zLinf p p = 0`. -/
theorem zLinf_self (p : ℤ × ℤ) : zLinf p p = 0 := by
  simp [zLinf]

/-- Value of `nextMod hL b`. -/
theorem nextMod_val {L : ℕ} (hL : 0 < L) (b : Fin L) : (nextMod hL b).1 = (b.1 + 1) % L := rfl

/-- Evaluation equation for `ArmPort.eval`. -/
theorem ArmPort.eval_eq {V : Type*} {len : V → ℕ} (α : V → Bool) (p : ArmPort V len) :
    p.eval α = if p.litIdx.1 % 2 = 0 then α p.var else !α p.var := rfl

/-- Evaluation equation for a 2-arm `GadgetClause`. -/
theorem GadgetClause.eval_two {V : Type*} {len : V → ℕ} (α : V → Bool)
    (p1 p2 : ArmPort V len) (o1 o2 : ℤ × ℤ) :
    (GadgetClause.two p1 p2 o1 o2).eval α = (p1.eval α || p2.eval α) := rfl

/-- Evaluation equation for a 3-arm `GadgetClause`. -/
theorem GadgetClause.eval_three {V : Type*} {len : V → ℕ} (α : V → Bool)
    (p1 p2 p3 : ArmPort V len) (o1 o2 o3 : ℤ × ℤ) :
    (GadgetClause.three p1 p2 p3 o1 o2 o3).eval α = (p1.eval α || p2.eval α || p3.eval α) := rfl

/-- Pointwise coordinate formula for `CycleClauseSystem.toRealChains`. -/
theorem CycleClauseSystem.toRealChains_eq (S : CycleClauseSystem) (c : Fin 3)
    (j : Fin S.numStores) :
    S.toRealChains c j =
      let x := (Fintype.equivFin (Σ v : S.V, Fin (S.len v))).symm j
      let p : ℤ × ℤ :=
        match c.1 with
        | 0 => S.green x.1 x.2
        | 1 => S.blue x.1 x.2
        | _ => S.orangeMap x
      ((p.1 : ℝ), (p.2 : ℝ)) := rfl


end CycleClauseAPI

end Papers.arxiv_2503_02715
