module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.ExamplesGraphs
import Papers.arxiv_2511_15855.BoundedGeometry
import Papers.arxiv_2511_15855.PropertyA
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Example 3 and Example 7 (Theta-Chain Graphs) for `arXiv:2511.15855`

This module constructs and analyzes Example 3 (Section 3, pp. 6–7),
Example 7 (Section 5, p. 11), and Section 6 (p. 12) for the $\Theta$-chain graphs of V. Manuilov,
*Paths in graphs: bounded geometry and property A* (`arXiv:2511.15855`), under standard Lean axioms:

* `Example3Vert`, `Example3Edge`, `example3Graph r`: chain of $\Theta(2r_i, 2r_i, 2r_i)$ blocks
  glued at cut-vertex midpoints.
* `example3Graph_loopless`, `example3Graph_connected`,
  `example3Graph_hasUniformlyBoundedDegree` (maximum degree $4$).
* `example3Graph_cycle_characterization`: every cycle lies in a unique block `i` and has length
  `4 * r i`.
* `example3Graph_hasControlledCycles`: `example3Graph r` has controlled cycles.
* `example3Graph_cycle_bound_iff_tendsto`: uniform short-cycle intersection bound holds iff
  $r_i \to \infty$.
* `example3Graph_hasBoundedGeometry_iff_tendsto`, `example3Graph_hasPropertyA_iff_tendsto`,
  `example3Graph_satisfiesHigsonRoe_iff_tendsto`: $P(\Gamma)$ has bounded geometry (equivalently
  property $\mathrm{A}$, equivalently the Higson–Roe condition) iff $r_i \to \infty$.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

/-! ## Section 1: Example 3 — Shared-Edge Equal-Length Cycle Blocks -/

section Example3ThetaChain

/-- Vertices of the $\Theta(2r_i, 2r_i, 2r_i)$ chain `example3Graph r` (Section 3, Example 3,
pp. 6–7): cut vertices `cut i` joining block `i - 1` and block `i`, poles
`top i` and `bot i` in block `i`, and internal vertices along each of the 3 branches. -/
inductive Example3Vert (r : ℕ → ℕ)
  | cut (i : ℕ)
  | top (i : ℕ)
  | bot (i : ℕ)
  | inner (i : ℕ) (b : Fin 3) (m : Fin (2 * r i - 1)) (hmid : b = 1 ∨ m.1 + 1 ≠ r i)
  deriving DecidableEq

/-- Edges of `example3Graph r`: `step i b m` is the $m$-th edge along branch `b : Fin 3` of
block `i` ($0 \le m < 2 r_i$). -/
inductive Example3Edge (r : ℕ → ℕ)
  | step (i : ℕ) (b : Fin 3) (m : Fin (2 * r i))
  deriving DecidableEq

instance instCountableExample3Vert (r : ℕ → ℕ) : Countable (Example3Vert r) := by
  let f : Example3Vert r → (ℕ ⊕ ℕ ⊕ ℕ) ⊕ (ℕ × ℕ × ℕ) := fun v ↦ match v with
    | .cut i => Sum.inl (Sum.inl i)
    | .top i => Sum.inl (Sum.inr (Sum.inl i))
    | .bot i => Sum.inl (Sum.inr (Sum.inr i))
    | .inner i b m _ => Sum.inr (i, b.1, m.1)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;>
      simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · exact congrArg Example3Vert.cut h
    · exact congrArg Example3Vert.top h
    · exact congrArg Example3Vert.bot h
    · rcases h with ⟨rfl, hb, hm⟩
      congr 1
      · exact Fin.ext hb
      · exact Fin.ext hm
  exact hf.countable

instance instCountableExample3Edge (r : ℕ → ℕ) : Countable (Example3Edge r) := by
  let f : Example3Edge r → ℕ × ℕ × ℕ := fun e ↦ match e with | .step i b m => (i, b.1, m.1)
  have hf : Function.Injective f := by
    rintro ⟨i₁, b₁, m₁⟩ ⟨i₂, b₂, m₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hb, hm⟩
    congr 1
    · exact Fin.ext hb
    · exact Fin.ext hm
  exact hf.countable

/-- The $m$-th vertex along branch `b : Fin 3` of block `i` in `example3Graph r`
($0 \le m \le 2 r_i$): `top i` at $m = 0$, `cut i` at $(b, m) = (0, r_i)$, `cut (i + 1)` at
$(b, m) = (2, r_i)$, `bot i` at $m \ge 2 r_i$, and `inner` elsewhere. -/
def example3BranchVert (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) : ℕ → Example3Vert r
  | 0 => .top i
  | m + 1 =>
    if hlt : m + 1 < 2 * r i then
      if h0 : b = 0 ∧ m + 1 = r i then .cut i
      else if h2 : b = 2 ∧ m + 1 = r i then .cut (i + 1)
      else .inner i b ⟨m, by omega⟩ (by
        by_cases hm : m + 1 = r i
        · left; fin_cases b <;> simp_all
        · exact Or.inr hm)
    else .bot i

@[simp]
theorem example3BranchVert_zero (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) :
    example3BranchVert r i b 0 = .top i := by rfl

theorem example3BranchVert_end (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) (hr : 1 ≤ r i) :
    example3BranchVert r i b (2 * r i) = .bot i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * r i ≠ 0)
  rw [hd]
  simp only [example3BranchVert, dite_eq_right_iff]
  intro hlt
  omega

theorem example3BranchVert_mid_left (r : ℕ → ℕ) (i : ℕ) (hr : 1 ≤ r i) :
    example3BranchVert r i 0 (r i) = .cut i := by
  have hd : r i = (r i - 1) + 1 := by omega
  have hlt : (r i - 1) + 1 < 2 * r i := by omega
  conv_lhs => rw [hd]
  rw [example3BranchVert, dite_eq_left hlt]
  simp [← hd]

theorem example3BranchVert_mid_right (r : ℕ → ℕ) (i : ℕ) (hr : 1 ≤ r i) :
    example3BranchVert r i 2 (r i) = .cut (i + 1) := by
  have hd : r i = (r i - 1) + 1 := by omega
  have hlt : (r i - 1) + 1 < 2 * r i := by omega
  conv_lhs => rw [hd]
  rw [example3BranchVert, dite_eq_left hlt]
  simp [← hd]

/-- Source endpoint of an edge in `example3Graph r`. -/
def example3Src (r : ℕ → ℕ) : Example3Edge r → Example3Vert r
  | .step i b m => example3BranchVert r i b m.1

/-- Target endpoint of an edge in `example3Graph r`. -/
def example3Dst (r : ℕ → ℕ) : Example3Edge r → Example3Vert r
  | .step i b m => example3BranchVert r i b (m.1 + 1)

/-- **Example 3** (Section 3, pp. 6–7): chain of $\Theta(2r_i, 2r_i, 2r_i)$
blocks glued at the midpoints `cut i` of their left and right branches. -/
def example3Graph (r : ℕ → ℕ) : Graph (Example3Vert r) (Example3Edge r) :=
  graphOfEnds (example3Src r) (example3Dst r)

@[simp]
theorem example3Graph_vertexSet (r : ℕ → ℕ) : (example3Graph r).vertexSet = Set.univ :=
  graphOfEnds_vertexSet (example3Src r) (example3Dst r)

@[simp]
theorem example3Graph_isLink (r : ℕ → ℕ) (e : Example3Edge r) (x y : Example3Vert r) :
    (example3Graph r).IsLink e x y ↔
      (x = example3Src r e ∧ y = example3Dst r e) ∨
        (x = example3Dst r e ∧ y = example3Src r e) :=
  graphOfEnds_isLink (example3Src r) (example3Dst r) e x y

@[simp]
theorem example3Graph_inc (r : ℕ → ℕ) (e : Example3Edge r) (x : Example3Vert r) :
    (example3Graph r).Inc e x ↔ x = example3Src r e ∨ x = example3Dst r e :=
  graphOfEnds_inc (example3Src r) (example3Dst r) e x

theorem example3Graph_isLink_step (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) (m : Fin (2 * r i)) :
    (example3Graph r).IsLink (.step i b m)
      (example3BranchVert r i b m.1) (example3BranchVert r i b (m.1 + 1)) :=
  (example3Graph_isLink r _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma notMem_support_tail_of_isPath {V E : Type*} {G : Graph V E} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons e h q =>
    have hnd := hp.support_nodup
    rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
    simpa using hnd.1

private lemma example3BranchVert_inj (r : ℕ → ℕ) (i : ℕ) (b : Fin 3)
    {t₁ t₂ : ℕ} (h₁ : t₁ ≤ 2 * r i) (h₂ : t₂ ≤ 2 * r i)
    (heq : example3BranchVert r i b t₁ = example3BranchVert r i b t₂) : t₁ = t₂ := by
  cases t₁ with
  | zero =>
    cases t₂ with
    | zero => rfl
    | succ t₂ =>
      simp only [example3BranchVert] at heq
      split_ifs at heq
  | succ t₁ =>
    cases t₂ with
    | zero =>
      simp only [example3BranchVert] at heq
      split_ifs at heq
    | succ t₂ =>
      simp only [example3BranchVert] at heq
      by_cases ha : t₁ + 1 < 2 * r i <;> by_cases hb : t₂ + 1 < 2 * r i <;>
        simp only [ha, hb, ↓reduceDIte] at heq
      · split_ifs at heq <;> first | omega | (cases heq; rfl)
      · split_ifs at heq
      · split_ifs at heq
      · omega

instance example3Graph_loopless (r : ℕ → ℕ) : (example3Graph r).Loopless := by
  refine graphOfEnds_loopless ?_
  rintro ⟨i, b, m⟩ h
  have h' : example3BranchVert r i b m.1 = example3BranchVert r i b (m.1 + 1) := h
  have := example3BranchVert_inj r i b (by omega) (by omega) h'
  omega

/-- Partial walk along branch `b` of block `i` from `top i` to step `m` ($m \le 2 r_i$). -/
def example3BranchPrefix (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) :
    ∀ m : ℕ, m ≤ 2 * r i →
      (example3Graph r).Walk (example3BranchVert r i b 0) (example3BranchVert r i b m)
  | 0, _ => Graph.Walk.nil
  | m + 1, hm =>
    (example3BranchPrefix r i b m (by omega)).append
      (Graph.Walk.cons (.step i b ⟨m, by omega⟩)
        (example3Graph_isLink_step r i b ⟨m, by omega⟩) Graph.Walk.nil)

private lemma example3BranchPrefix_edges (r : ℕ → ℕ) (i : ℕ) (b : Fin 3)
    (m : ℕ) (hm : m ≤ 2 * r i) (e : Example3Edge r) :
    e ∈ (example3BranchPrefix r i b m hm).edges ↔
      ∃ t : Fin (2 * r i), t.1 < m ∧ e = .step i b t := by
  induction m with
  | zero => simp [example3BranchPrefix]
  | succ m ih =>
    simp only [example3BranchPrefix, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htm : t.1 < m
      · exact Or.inl ⟨t, htm, rfl⟩
      · have hteq : t = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (by rw [hteq])

private lemma example3BranchPrefix_support (r : ℕ → ℕ) (i : ℕ) (b : Fin 3)
    (m : ℕ) (hm : m ≤ 2 * r i) (v : Example3Vert r) :
    v ∈ (example3BranchPrefix r i b m hm).support ↔
      ∃ t ≤ m, v = example3BranchVert r i b t := by
  induction m with
  | zero => simp [example3BranchPrefix]
  | succ m ih =>
    simp only [example3BranchPrefix, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨m + 1, le_rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htm : t ≤ m
      · exact Or.inl ⟨t, htm, rfl⟩
      · exact Or.inr (by congr 1; omega)

private lemma example3BranchPrefix_isPath (r : ℕ → ℕ) (i : ℕ) (b : Fin 3)
    (m : ℕ) (hm : m ≤ 2 * r i) : (example3BranchPrefix r i b m hm).IsPath := by
  induction m with
  | zero => simp [example3BranchPrefix]
  | succ m ih =>
    rw [Graph.Walk.isPath_def]
    simp only [example3BranchPrefix, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append, List.nodup_singleton,
      List.mem_singleton, true_and]
    refine ⟨(Graph.Walk.isPath_def _).mp (ih (by omega)), ?_⟩
    intro v hv w hw hEq
    subst hw hEq
    obtain ⟨t, ht, hvt⟩ := (example3BranchPrefix_support r i b m (by omega) _).mp hv
    have := example3BranchVert_inj r i b hm (by omega) hvt
    omega

/-- Full simple path along branch `b : Fin 3` of block `i` from `top i` to `bot i`. -/
def example3BranchWalk (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) (hr : 1 ≤ r i) :
    (example3Graph r).Walk (.top i) (.bot i) :=
  (example3BranchPrefix r i b (2 * r i) le_rfl).copy
    (example3BranchVert_zero r i b) (example3BranchVert_end r i b hr)

/-- Finset of all `2 * r i` edges on branch `b : Fin 3` of block `i` in `example3Graph r`. -/
def example3BranchEdges (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) : Finset (Example3Edge r) :=
  Finset.univ.image (fun m : Fin (2 * r i) ↦ Example3Edge.step i b m)

@[simp]
theorem mem_example3BranchEdges_iff (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) (e : Example3Edge r) :
    e ∈ example3BranchEdges r i b ↔ ∃ m, e = .step i b m := by
  simp only [example3BranchEdges, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem card_example3BranchEdges (r : ℕ → ℕ) (i : ℕ) (b : Fin 3) :
    (example3BranchEdges r i b).card = 2 * r i := by
  rw [example3BranchEdges, Finset.card_image_of_injective]
  · simp
  · intro m₁ m₂ h; cases h; rfl

theorem example3Graph_connected {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i) :
    (example3Graph r).Connected := by
  have htop_left : ∀ i, (example3Graph r).Reachable (.cut i) (.top i) := fun i ↦
    (((example3BranchPrefix r i 0 (r i) (by have := hr i; omega)).copy
      (example3BranchVert_zero r i 0) (example3BranchVert_mid_left r i (hr i))).reverse).reachable
      (by simp)
  have htop_right : ∀ i, (example3Graph r).Reachable (.top i) (.cut (i + 1)) := fun i ↦
    ((example3BranchPrefix r i 2 (r i) (by have := hr i; omega)).copy
      (example3BranchVert_zero r i 2) (example3BranchVert_mid_right r i (hr i))).reachable
      (by simp)
  have hcut : ∀ i, (example3Graph r).Reachable (.cut 0) (.cut i) := by
    intro i
    induction i with
    | zero => exact Graph.Reachable.refl (by simp)
    | succ i ih => exact ih.trans ((htop_left i).trans (htop_right i))
  refine graphOfEnds_connected (.cut 0) ?_
  rintro (i | i | i | ⟨i, b, m, hmid⟩)
  · exact hcut i
  · exact (hcut i).trans (htop_left i)
  · exact ((hcut i).trans (htop_left i)).trans
      ((example3BranchWalk r i 0 (hr i)).reachable (by simp))
  · have hvert : example3BranchVert r i b (m.1 + 1) = .inner i b m hmid := by
      have hlt : m.1 + 1 < 2 * r i := by omega
      simp only [example3BranchVert, hlt, ↓reduceDIte]
      have h0 : ¬ (b = 0 ∧ m.1 + 1 = r i) := by
        rintro ⟨rfl, hm⟩; rcases hmid with h | h <;> simp_all
      have h2 : ¬ (b = 2 ∧ m.1 + 1 = r i) := by
        rintro ⟨rfl, hm⟩; rcases hmid with h | h <;> simp_all
      simp [h0, h2]
    have hw := (example3BranchPrefix r i b (m.1 + 1) (by omega)).copy
      (example3BranchVert_zero r i b) hvert
    exact ((hcut i).trans (htop_left i)).trans (hw.reachable (by simp))

private lemma example3BranchVert_eq_top_iff (r : ℕ → ℕ) (a : ℕ) (b : Fin 3) (m : ℕ) (i : ℕ) :
    example3BranchVert r a b m = .top i ↔ m = 0 ∧ a = i := by
  cases m with
  | zero => simp [example3BranchVert]
  | succ m =>
    simp only [example3BranchVert, Nat.succ_ne_zero, false_and, iff_false]
    split_ifs <;> intro h <;> cases h

private lemma example3BranchVert_eq_bot_iff (r : ℕ → ℕ) (a : ℕ) (b : Fin 3) (m : ℕ) (i : ℕ) :
    example3BranchVert r a b m = .bot i ↔ 0 < m ∧ ¬ m < 2 * r a ∧ a = i := by
  cases m with
  | zero => simp [example3BranchVert]
  | succ m =>
    simp only [example3BranchVert, Nat.succ_pos, true_and]
    by_cases hlt : m + 1 < 2 * r a
    · simp only [hlt, ↓reduceDIte, not_true_eq_false, false_and, iff_false]
      split_ifs <;> intro h <;> cases h
    · simp [hlt]

private lemma example3BranchVert_eq_cut_iff (r : ℕ → ℕ) (a : ℕ) (b : Fin 3) (m : ℕ) (i : ℕ) :
    example3BranchVert r a b m = .cut i ↔
      m < 2 * r a ∧ m = r a ∧ ((b = 0 ∧ a = i) ∨ (b = 2 ∧ a + 1 = i)) := by
  cases m with
  | zero =>
    simp only [example3BranchVert, reduceCtorEq, false_iff]
    rintro ⟨hlt, h0, _⟩; omega
  | succ m =>
    simp only [example3BranchVert]
    by_cases hlt : m + 1 < 2 * r a
    · simp only [hlt, ↓reduceDIte, true_and]
      by_cases h0 : b = 0 ∧ m + 1 = r a
      · simp only [dite_eq_left h0, Example3Vert.cut.injEq]
        constructor
        · intro ha; exact ⟨h0.2, Or.inl ⟨h0.1, ha⟩⟩
        · rintro ⟨_, ⟨_, ha⟩ | ⟨hb2, _⟩⟩
          · exact ha
          · exact absurd (h0.1.symm.trans hb2) (by decide)
      · by_cases h2 : b = 2 ∧ m + 1 = r a
        · simp only [dite_eq_right h0, dite_eq_left h2, Example3Vert.cut.injEq]
          constructor
          · intro ha; exact ⟨h2.2, Or.inr ⟨h2.1, ha⟩⟩
          · rintro ⟨_, ⟨hb0, _⟩ | ⟨_, ha⟩⟩
            · exact absurd (hb0.symm.trans h2.1) (by decide)
            · exact ha
        · simp only [dite_eq_right h0, dite_eq_right h2, reduceCtorEq, false_iff]
          rintro ⟨hm, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact h0 ⟨rfl, hm⟩
          · exact h2 ⟨rfl, hm⟩
    · simp [hlt]

private lemma example3BranchVert_eq_inner_iff (r : ℕ → ℕ) (a : ℕ) (b : Fin 3) (m : ℕ)
    (i : ℕ) (b' : Fin 3) (t : Fin (2 * r i - 1)) (hmid : b' = 1 ∨ t.1 + 1 ≠ r i) :
    example3BranchVert r a b m = .inner i b' t hmid ↔
      0 < m ∧ m < 2 * r a ∧ a = i ∧ b = b' ∧ m - 1 = t.1 := by
  cases m with
  | zero => simp [example3BranchVert]
  | succ m =>
    simp only [example3BranchVert, Nat.succ_pos, true_and]
    by_cases hlt : m + 1 < 2 * r a
    · simp only [hlt, ↓reduceDIte, true_and]
      split_ifs with h0 h2
      · constructor
        · intro h; cases h
        · rintro ⟨rfl, rfl, hm⟩
          rcases hmid with hb1 | hne
          · exact absurd (h0.1.symm.trans hb1) (by decide)
          · exact hne (by omega)
      · constructor
        · intro h; cases h
        · rintro ⟨rfl, rfl, hm⟩
          rcases hmid with hb1 | hne
          · exact absurd (h2.1.symm.trans hb1) (by decide)
          · exact hne (by omega)
      · constructor
        · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, hm⟩; congr 1; exact Fin.ext hm
    · simp [hlt]

/-- Every vertex of `example3Graph r` has extended degree at most $4$, so `example3Graph r` has
uniformly bounded degree. -/
theorem example3Graph_hasUniformlyBoundedDegree {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i) :
    HasUniformlyBoundedDegree (example3Graph r) := by
  rw [hasUniformlyBoundedDegree_iff]
  refine ⟨4, fun v _ ↦ ?_⟩
  cases v with
  | top i =>
    have hri := hr i
    let F : Finset (Example3Edge r) :=
      Finset.univ.image (fun b : Fin 3 ↦ Example3Edge.step i b ⟨0, by omega⟩)
    refine eDegree_le_of_incidenceSet_subset (F := F) ?_ (Finset.card_image_le.trans (by simp))
    rintro ⟨a, b, m⟩ hinc
    rw [Graph.mem_incidenceSet, example3Graph_inc] at hinc
    simp only [example3Src, example3Dst, eq_comm (a := Example3Vert.top i),
      example3BranchVert_eq_top_iff] at hinc
    rcases hinc with ⟨hm0, rfl⟩ | ⟨h0, _⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b,
        by congr 1; exact Fin.ext hm0.symm⟩)
    · omega
  | bot i =>
    have hri := hr i
    let F : Finset (Example3Edge r) :=
      Finset.univ.image (fun b : Fin 3 ↦ Example3Edge.step i b ⟨2 * r i - 1, by omega⟩)
    refine eDegree_le_of_incidenceSet_subset (F := F) ?_ (Finset.card_image_le.trans (by simp))
    rintro ⟨a, b, m⟩ hinc
    rw [Graph.mem_incidenceSet, example3Graph_inc] at hinc
    simp only [example3Src, example3Dst, eq_comm (a := Example3Vert.bot i),
      example3BranchVert_eq_bot_iff] at hinc
    rcases hinc with ⟨_, hge, _⟩ | ⟨_, hge, rfl⟩
    · exact absurd m.2 hge
    · have hmlt := m.2
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b,
        by congr 1; exact Fin.ext (by dsimp; omega)⟩)
  | inner i b t hmid =>
    have hri := hr i
    let e₁ : Example3Edge r := .step i b ⟨t.1, by omega⟩
    let e₂ : Example3Edge r := .step i b ⟨t.1 + 1, by omega⟩
    refine eDegree_le_of_incidenceSet_subset (F := {e₁, e₂}) ?_
      (Finset.card_le_two.trans (by omega))
    rintro ⟨a, b', m⟩ hinc
    rw [Graph.mem_incidenceSet, example3Graph_inc] at hinc
    simp only [example3Src, example3Dst, eq_comm (a := Example3Vert.inner i b t hmid),
      example3BranchVert_eq_inner_iff] at hinc
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, e₁, e₂]
    rcases hinc with ⟨_, _, rfl, rfl, hm⟩ | ⟨_, _, rfl, rfl, hm⟩
    · exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
    · exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))
  | cut i =>
    have hri := hr i
    cases i with
    | zero =>
      let e₁ : Example3Edge r := .step 0 0 ⟨r 0 - 1, by omega⟩
      let e₂ : Example3Edge r := .step 0 0 ⟨r 0, by omega⟩
      refine eDegree_le_of_incidenceSet_subset (F := {e₁, e₂}) ?_
        (Finset.card_le_two.trans (by omega))
      rintro ⟨a, b, m⟩ hinc
      rw [Graph.mem_incidenceSet, example3Graph_inc] at hinc
      simp only [example3Src, example3Dst, eq_comm (a := Example3Vert.cut 0),
        example3BranchVert_eq_cut_iff] at hinc
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, e₁, e₂]
      rcases hinc with ⟨_, hm, ⟨rfl, rfl⟩ | ⟨_, h⟩⟩ | ⟨_, hm, ⟨rfl, rfl⟩ | ⟨_, h⟩⟩
      · exact Or.inr (by congr 1; exact Fin.ext hm)
      · omega
      · exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))
      · omega
    | succ i =>
      have hri' := hr i
      let e₁ : Example3Edge r := .step i 2 ⟨r i - 1, by omega⟩
      let e₂ : Example3Edge r := .step i 2 ⟨r i, by omega⟩
      let e₃ : Example3Edge r := .step (i + 1) 0 ⟨r (i + 1) - 1, by omega⟩
      let e₄ : Example3Edge r := .step (i + 1) 0 ⟨r (i + 1), by omega⟩
      have hcard4 : ({e₁, e₂, e₃, e₄} : Finset (Example3Edge r)).card ≤ 4 := by
        calc
          ({e₁, e₂, e₃, e₄} : Finset (Example3Edge r)).card
              ≤ ({e₂, e₃, e₄} : Finset (Example3Edge r)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({e₃, e₄} : Finset (Example3Edge r)).card + 1 + 1 := by
              linarith [Finset.card_insert_le e₂ {e₃, e₄}]
          _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := e₃) (b := e₄)]
          _ = 4 := by norm_num
      refine eDegree_le_of_incidenceSet_subset (F := {e₁, e₂, e₃, e₄}) ?_ hcard4
      rintro ⟨a, b, m⟩ hinc
      rw [Graph.mem_incidenceSet, example3Graph_inc] at hinc
      simp only [example3Src, example3Dst, eq_comm (a := Example3Vert.cut (i + 1)),
        example3BranchVert_eq_cut_iff] at hinc
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, e₁, e₂, e₃, e₄]
      rcases hinc with ⟨_, hm, ⟨rfl, rfl⟩ | ⟨rfl, ha⟩⟩ | ⟨_, hm, ⟨rfl, rfl⟩ | ⟨rfl, ha⟩⟩
      · exact Or.inr (Or.inr (Or.inr (by congr 1; exact Fin.ext hm)))
      · have ha' : a = i := by omega
        subst ha'
        exact Or.inr (Or.inl (by congr 1; exact Fin.ext hm))
      · exact Or.inr (Or.inr (Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))))
      · have ha' : a = i := by omega
        subst ha'
        exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))

private lemma example3_disjoint_branchEdges (r : ℕ → ℕ) (i : ℕ) {b₁ b₂ : Fin 3} (hne : b₁ ≠ b₂) :
    Disjoint (example3BranchEdges r i b₁) (example3BranchEdges r i b₂) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  rw [mem_example3BranchEdges_iff] at h₁ h₂
  rcases h₁ with ⟨_, rfl⟩
  rcases h₂ with ⟨_, h⟩
  cases h
  exact hne rfl

/-- Any two distinct branches `b₁ ≠ b₂ : Fin 3` in block `i` of `example3Graph r` form a cycle
of length `4 * r i`. -/
theorem example3Graph_isCycle_two_branches {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i) (i : ℕ)
    {b₁ b₂ : Fin 3} (hne : b₁ ≠ b₂) :
    IsCycleEdgeFinset (example3Graph r)
      (example3BranchEdges r i b₁ ∪ example3BranchEdges r i b₂) := by
  let p₁ := example3BranchWalk r i b₁ (hr i)
  let p₂ := example3BranchWalk r i b₂ (hr i)
  have hp₁ : p₁.IsPath := by
    dsimp only [p₁]
    rw [example3BranchWalk, Graph.Walk.isPath_copy]
    exact example3BranchPrefix_isPath r i b₁ (2 * r i) le_rfl
  have hp₂ : p₂.IsPath := by
    dsimp only [p₂]
    rw [example3BranchWalk, Graph.Walk.isPath_copy]
    exact example3BranchPrefix_isPath r i b₂ (2 * r i) le_rfl
  have hedge₁ : walkEdgeFinset p₁ = example3BranchEdges r i b₁ := by
    ext e
    dsimp only [p₁]
    rw [mem_walkEdgeFinset_iff, example3BranchWalk, Graph.Walk.edges_copy,
      example3BranchPrefix_edges, mem_example3BranchEdges_iff]
    exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, t.2, ht⟩⟩
  have hedge₂ : walkEdgeFinset p₂ = example3BranchEdges r i b₂ := by
    ext e
    dsimp only [p₂]
    rw [mem_walkEdgeFinset_iff, example3BranchWalk, Graph.Walk.edges_copy,
      example3BranchPrefix_edges, mem_example3BranchEdges_iff]
    exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, t.2, ht⟩⟩
  have hint : p₁.InternallyDisjoint p₂ := by
    rw [Graph.Walk.internallyDisjoint_def]
    intro v hv₁ hv₂
    dsimp only [p₁, p₂] at hv₁ hv₂
    rw [example3BranchWalk, Graph.Walk.support_copy, example3BranchPrefix_support] at hv₁ hv₂
    rcases hv₁ with ⟨t₁, ht₁, rfl⟩
    rcases hv₂ with ⟨t₂, ht₂, hEq⟩
    cases t₁ with
    | zero => exact Or.inl rfl
    | succ t₁ =>
      by_cases hlt₁ : t₁ + 1 < 2 * r i
      · cases t₂ with
        | zero =>
          simp only [example3BranchVert, hlt₁, ↓reduceDIte] at hEq
          split_ifs at hEq
        | succ t₂ =>
          by_cases hlt₂ : t₂ + 1 < 2 * r i
          · simp only [example3BranchVert, hlt₁, hlt₂, ↓reduceDIte] at hEq
            split_ifs at hEq
            · exact absurd (‹b₁ = 0 ∧ t₁ + 1 = r i›.1.trans ‹b₂ = 0 ∧ t₂ + 1 = r i›.1.symm) hne
            · cases hEq
            · cases hEq
            · exact absurd (‹b₁ = 2 ∧ t₁ + 1 = r i›.1.trans ‹b₂ = 2 ∧ t₂ + 1 = r i›.1.symm) hne
            · cases hEq; exact absurd rfl hne
          · simp only [example3BranchVert, hlt₁, hlt₂, ↓reduceDIte] at hEq
            split_ifs at hEq
      · have ht₁eq : t₁ + 1 = 2 * r i := by omega
        exact Or.inr (by rw [ht₁eq]; exact example3BranchVert_end r i b₁ (hr i))
  have hedge : p₁.edges.Disjoint p₂.edges := by
    intro e he₁ he₂
    have hm₁ : e ∈ example3BranchEdges r i b₁ := hedge₁ ▸ mem_walkEdgeFinset_iff.mpr he₁
    have hm₂ : e ∈ example3BranchEdges r i b₂ := hedge₂ ▸ mem_walkEdgeFinset_iff.mpr he₂
    exact Finset.disjoint_left.mp (example3_disjoint_branchEdges r i hne) hm₁ hm₂
  have hc := isCycle_append_reverse_of_internallyDisjoint (by intro h; cases h) hp₁ hp₂ hint hedge
  refine isCycleEdgeFinset_iff.mpr ⟨.top i, (by simp), p₁.append p₂.reverse, hc, ?_⟩
  rw [walkEdgeFinset_append, walkEdgeFinset_reverse, hedge₁, hedge₂]

private lemma example3_side_const (r : ℕ → ℕ) (t : ℕ) :
    let side : Example3Vert r → Bool := fun v ↦ match v with
      | .cut a => decide (a < t)
      | .top a => decide (a < t)
      | .bot a => decide (a < t)
      | .inner a _ _ _ => decide (a < t)
    ∀ e x y, (example3Graph r).IsLink e x y → x ≠ .cut t → y ≠ .cut t → side x = side y := by
  intro side e x y hlink hx hy
  rcases e with ⟨a, b, m⟩
  have hmem : ∀ u : ℕ, example3BranchVert r a b u ≠ .cut t →
      side (example3BranchVert r a b u) = decide (a < t) := by
    intro u hne
    cases u with
    | zero => rfl
    | succ u =>
      simp only [example3BranchVert] at hne ⊢
      split_ifs at hne ⊢
      · rfl
      · simp only [side, decide_eq_decide]
        have : a + 1 ≠ t := fun hEq ↦ hne (congrArg Example3Vert.cut hEq)
        omega
      · rfl
      · rfl
  rw [example3Graph_isLink] at hlink
  rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hmem m.1 hx).trans (hmem (m.1 + 1) hy).symm
  · exact (hmem (m.1 + 1) hx).trans (hmem m.1 hy).symm

/-- Exact cycle classification for `example3Graph r`: every cycle `C` lies in a unique block `i`,
is the union of two distinct branches `b₁ ≠ b₂ : Fin 3` of block `i`, and has length
`C.card = 4 * r i`. -/
theorem example3Graph_cycle_characterization {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i)
    {C : Finset (Example3Edge r)} (hC : IsCycleEdgeFinset (example3Graph r) C) :
    ∃ (i : ℕ) (b₁ b₂ : Fin 3), b₁ ≠ b₂ ∧
      C = example3BranchEdges r i b₁ ∪ example3BranchEdges r i b₂ ∧
      C.card = 4 * r i := by
  classical
  have hCcard : 2 ≤ C.card := two_le_card_of_isCycleEdgeFinset hC
  obtain ⟨e₀, he₀C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  rcases e₀ with ⟨i, b₀, m₀⟩
  obtain ⟨u, _, c, hc, rfl⟩ := isCycleEdgeFinset_iff.mp hC
  -- Every edge in `walkEdgeFinset c` lies in block `i`.
  have hsame_block : ∀ (a : ℕ) (b : Fin 3) (m' : Fin (2 * r a)),
      Example3Edge.step a b m' ∈ walkEdgeFinset c → a = i := by
    intro a b m' hmem'
    let side : ℕ → Example3Vert r → Bool := fun t v ↦ match v with
      | .cut d => decide (d < t)
      | .top d => decide (d < t)
      | .bot d => decide (d < t)
      | .inner d _ _ _ => decide (d < t)
    have hlink0 := example3Graph_isLink_step r i b₀ m₀
    have hlink' := example3Graph_isLink_step r a b m'
    have h0_src := c.mem_support_of_isLink_of_mem_edges hlink0 (mem_walkEdgeFinset_iff.mp he₀C)
    have h0_dst := c.mem_support_of_isLink_of_mem_edges hlink0.symm (mem_walkEdgeFinset_iff.mp he₀C)
    have h'_src := c.mem_support_of_isLink_of_mem_edges hlink' (mem_walkEdgeFinset_iff.mp hmem')
    have h'_dst :=
      c.mem_support_of_isLink_of_mem_edges hlink'.symm (mem_walkEdgeFinset_iff.mp hmem')
    -- For any edge in block `d`, at least one endpoint is not `.cut t` and has `side t = (d < t)`.
    have hpick : ∀ (d : ℕ) (bd : Fin 3) (md : Fin (2 * r d)) (t : ℕ),
        (example3BranchVert r d bd md.1 ≠ .cut t ∧
          side t (example3BranchVert r d bd md.1) = decide (d < t)) ∨
        (example3BranchVert r d bd (md.1 + 1) ≠ .cut t ∧
          side t (example3BranchVert r d bd (md.1 + 1)) = decide (d < t)) := by
      intro d bd md t
      have hne_end : example3BranchVert r d bd md.1 ≠ example3BranchVert r d bd (md.1 + 1) :=
        fun hEq ↦ by have := example3BranchVert_inj r d bd (by omega) (by omega) hEq; omega
      have hside_of_ne : ∀ w : ℕ, example3BranchVert r d bd w ≠ .cut t →
          side t (example3BranchVert r d bd w) = decide (d < t) := by
        intro w hne
        cases w with
        | zero => rfl
        | succ w =>
          simp only [example3BranchVert] at hne ⊢
          split_ifs at hne ⊢
          · rfl
          · simp only [side, decide_eq_decide]
            have : d + 1 ≠ t := fun hEq ↦ hne (congrArg Example3Vert.cut hEq)
            omega
          · rfl
          · rfl
      by_cases h1 : example3BranchVert r d bd md.1 = .cut t
      · right
        have h2 : example3BranchVert r d bd (md.1 + 1) ≠ .cut t :=
          fun h2 ↦ hne_end (h1.trans h2.symm)
        exact ⟨h2, hside_of_ne (md.1 + 1) h2⟩
      · exact Or.inl ⟨h1, hside_of_ne md.1 h1⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hpick a b m' i with ⟨hne_a, hsa⟩ | ⟨hne_a, hsa⟩ <;>
        rcases hpick i b₀ m₀ i with ⟨hne_i, hsi⟩ | ⟨hne_i, hsi⟩
      all_goals
        have heq := cycle_no_cross_cut_vertex (example3_side_const r i) hc
          (by assumption) (by assumption) hne_a hne_i
        change side i _ = side i _ at heq
        rw [hsa, hsi] at heq
        simp [hlt] at heq
    · rcases hpick i b₀ m₀ a with ⟨hne_i, hsi⟩ | ⟨hne_i, hsi⟩ <;>
        rcases hpick a b m' a with ⟨hne_a, hsa⟩ | ⟨hne_a, hsa⟩
      all_goals
        have heq := cycle_no_cross_cut_vertex (example3_side_const r a) hc
          (by assumption) (by assumption) hne_i hne_a
        change side a _ = side a _ at heq
        rw [hsi, hsa] at heq
        simp [hgt] at heq
  -- Inside block `i`, every intermediate vertex `example3BranchVert r i b (m + 1)`
  -- (`m + 1 < 2 * r i`) has only two incident edges in `walkEdgeFinset c`:
  -- `step i b m` and `step i b (m + 1)`.
  have hmid_pair : ∀ (b : Fin 3) (m : ℕ) (hm : m + 1 < 2 * r i) (e : Example3Edge r),
      e ∈ walkEdgeFinset c → (example3Graph r).Inc e (example3BranchVert r i b (m + 1)) →
      e = .step i b ⟨m, by omega⟩ ∨ e = .step i b ⟨m + 1, hm⟩ := by
    intro b m hm ⟨a, b', t⟩ heC hinc
    have ha : a = i := hsame_block a b' t heC
    subst ha
    have hbv_eq : ∀ u : ℕ, u ≤ 2 * r a →
        example3BranchVert r a b' u = example3BranchVert r a b (m + 1) →
        b' = b ∧ u = m + 1 := by
      intro u hu hEq
      cases u with
      | zero =>
        simp only [example3BranchVert, hm, ↓reduceDIte] at hEq
        split_ifs at hEq
      | succ u =>
        by_cases hlu : u + 1 < 2 * r a
        · simp only [example3BranchVert, hlu, hm, ↓reduceDIte] at hEq
          split_ifs at hEq
          · exact ⟨‹b' = 0 ∧ u + 1 = r a›.1.trans ‹b = 0 ∧ m + 1 = r a›.1.symm,
              ‹b' = 0 ∧ u + 1 = r a›.2.trans ‹b = 0 ∧ m + 1 = r a›.2.symm⟩
          · cases hEq
          · cases hEq
          · exact ⟨‹b' = 2 ∧ u + 1 = r a›.1.trans ‹b = 2 ∧ m + 1 = r a›.1.symm,
              ‹b' = 2 ∧ u + 1 = r a›.2.trans ‹b = 2 ∧ m + 1 = r a›.2.symm⟩
          · cases hEq; exact ⟨rfl, rfl⟩
        · simp only [example3BranchVert, hlu, hm, ↓reduceDIte] at hEq
          split_ifs at hEq
    rw [example3Graph_inc] at hinc
    rcases hinc with h1 | h2
    · obtain ⟨rfl, ht⟩ := hbv_eq t.1 (by omega) h1.symm
      exact Or.inr (by congr 1; exact Fin.ext ht)
    · obtain ⟨rfl, ht⟩ := hbv_eq (t.1 + 1) (by omega) h2.symm
      exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))
  have hstep_up : ∀ (b : Fin 3) (m : ℕ) (hm : m + 1 < 2 * r i),
      Example3Edge.step i b ⟨m, by omega⟩ ∈ walkEdgeFinset c →
      Example3Edge.step i b ⟨m + 1, hm⟩ ∈ walkEdgeFinset c := fun b m hm hmem ↦
    mem_cycle_of_incidence_pair hC (v := example3BranchVert r i b (m + 1))
      (fun e heC hinc ↦ hmid_pair b m hm e heC hinc)
      ((example3Graph_inc r _ _).mpr (Or.inr rfl)) hmem
  have hstep_down : ∀ (b : Fin 3) (m : ℕ) (hm : m + 1 < 2 * r i),
      Example3Edge.step i b ⟨m + 1, hm⟩ ∈ walkEdgeFinset c →
      Example3Edge.step i b ⟨m, by omega⟩ ∈ walkEdgeFinset c := fun b m hm hmem ↦
    mem_cycle_of_incidence_pair hC (v := example3BranchVert r i b (m + 1))
      (fun e heC hinc ↦ (hmid_pair b m hm e heC hinc).symm)
      ((example3Graph_inc r _ _).mpr (Or.inl rfl)) hmem
  have hri : 0 < 2 * r i := by have := hr i; omega
  have hbranch_all : ∀ (b : Fin 3) (t : Fin (2 * r i)),
      Example3Edge.step i b t ∈ walkEdgeFinset c →
      ∀ s : Fin (2 * r i), Example3Edge.step i b s ∈ walkEdgeFinset c := by
    intro b t ht
    have h0 : Example3Edge.step i b ⟨0, hri⟩ ∈ walkEdgeFinset c := by
      suffices h : ∀ m (hm : m < 2 * r i), Example3Edge.step i b ⟨m, hm⟩ ∈ walkEdgeFinset c →
          Example3Edge.step i b ⟨0, hri⟩ ∈ walkEdgeFinset c from h t.1 t.2 ht
      intro m
      induction m with
      | zero => intro _ hm; exact hm
      | succ m ih => intro hm hmem; exact ih (by omega) (hstep_down b m hm hmem)
    intro s
    suffices h : ∀ m (hm : m < 2 * r i), Example3Edge.step i b ⟨m, hm⟩ ∈ walkEdgeFinset c from
      h s.1 s.2
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih => intro hm; exact hstep_up b m hm (ih (by omega))
  -- Count branches used at `top i`.
  let J : Finset (Fin 3) :=
    Finset.univ.filter (fun b : Fin 3 ↦ Example3Edge.step i b ⟨0, hri⟩ ∈ walkEdgeFinset c)
  have hJ_nonempty : J.Nonempty :=
    ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hbranch_all b₀ m₀ he₀C ⟨0, hri⟩⟩⟩
  have htop_inc : ((walkEdgeFinset c).filter fun e ↦ (example3Graph r).Inc e (.top i)) =
      J.image (fun b : Fin 3 ↦ Example3Edge.step i b ⟨0, hri⟩) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, J, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heC, hinc⟩
      rcases e with ⟨a, b, t⟩
      have ha : a = i := hsame_block a b t heC
      subst ha
      rw [example3Graph_inc] at hinc
      simp only [example3Src, example3Dst, eq_comm (a := Example3Vert.top a),
        example3BranchVert_eq_top_iff] at hinc
      have ht0 : t.1 = 0 := by omega
      have hteq : t = ⟨0, hri⟩ := Fin.ext ht0
      subst hteq
      exact ⟨b, heC, rfl⟩
    · rintro ⟨b, hbC, rfl⟩
      exact ⟨hbC, (example3Graph_inc r _ _).mpr (Or.inl rfl)⟩
  have hJ_card_eq :
      J.card = ((walkEdgeFinset c).filter fun e ↦ (example3Graph r).Inc e (.top i)).card := by
    rw [htop_inc, Finset.card_image_of_injective]
    intro b₁ b₂ h; cases h; rfl
  have hJ_card : J.card = 2 := by
    have hpos : 0 < J.card := Finset.card_pos.mpr hJ_nonempty
    rcases cycle_edge_inc_card_eq_zero_or_two hC (.top i) with h0 | h2 <;> omega
  obtain ⟨b₁, b₂, hne, hJeq⟩ := Finset.card_eq_two.mp hJ_card
  have hCeq : walkEdgeFinset c =
      example3BranchEdges r i b₁ ∪ example3BranchEdges r i b₂ := by
    ext e
    simp only [Finset.mem_union, mem_example3BranchEdges_iff]
    constructor
    · intro heC
      rcases e with ⟨a, b, t⟩
      have ha : a = i := hsame_block a b t heC
      subst ha
      have hbJ : b ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbranch_all b t heC ⟨0, hri⟩⟩
      rw [hJeq, Finset.mem_insert, Finset.mem_singleton] at hbJ
      rcases hbJ with rfl | rfl
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · have hb₁ : b₁ ∈ J := by rw [hJeq]; simp
        exact hbranch_all b₁ ⟨0, hri⟩ (Finset.mem_filter.mp hb₁).2 t
      · have hb₂ : b₂ ∈ J := by rw [hJeq]; simp
        exact hbranch_all b₂ ⟨0, hri⟩ (Finset.mem_filter.mp hb₂).2 t
  refine ⟨i, b₁, b₂, hne, hCeq, ?_⟩
  rw [hCeq, Finset.card_union_of_disjoint (example3_disjoint_branchEdges r i hne),
    card_example3BranchEdges, card_example3BranchEdges]
  omega

/-- **Example 3** (Section 3, pp. 6–7): `example3Graph r` is a graph with
controlled cycles for every `r` with `∀ i, 1 ≤ r i`. -/
theorem example3Graph_hasControlledCycles {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i) :
    HasControlledCycles (example3Graph r) := by
  let w : Example3Edge r → ℕ := fun e ↦ match e with | .step i _ _ => 4 * r i
  refine hasControlledCycles_of_cycle_max_weight (example3Graph_connected hr) w ?_
  intro C hC
  obtain ⟨i, b₁, b₂, _, hEq, hcard⟩ := example3Graph_cycle_characterization hr hC
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hEq, Finset.mem_union, mem_example3BranchEdges_iff, mem_example3BranchEdges_iff] at he
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [w, hcard]
  · have hri : 0 < 2 * r i := by have := hr i; omega
    exact ⟨.step i b₁ ⟨0, hri⟩, hEq ▸ Finset.mem_union_left _ (by simp), by simp [w, hcard]⟩

/-- One block step of the upper spine in `example3Graph r`: from `cut i` up branch `0` to `top i`
and down branch `2` to `cut (i + 1)`. -/
def example3SpineStep (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) (i : ℕ) :
    (example3Graph r).Walk (.cut i) (.cut (i + 1)) :=
  (((example3BranchPrefix r i 0 (r i) (by have := hr i; omega)).copy
      (example3BranchVert_zero r i 0) (example3BranchVert_mid_left r i (hr i))).reverse).append
    ((example3BranchPrefix r i 2 (r i) (by have := hr i; omega)).copy
      (example3BranchVert_zero r i 2) (example3BranchVert_mid_right r i (hr i)))

private lemma example3SpineStep_support (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) (i : ℕ)
    (v : Example3Vert r) :
    v ∈ (example3SpineStep r hr i).support ↔
      (∃ t ≤ r i, v = example3BranchVert r i 0 t) ∨
        (∃ t ≤ r i, v = example3BranchVert r i 2 t) := by
  rw [example3SpineStep, Graph.Walk.support_append, List.mem_append]
  have h1 : v ∈ (((example3BranchPrefix r i 0 (r i) (by have := hr i; omega)).copy
      (example3BranchVert_zero r i 0) (example3BranchVert_mid_left r i (hr i))).reverse).support ↔
      ∃ t ≤ r i, v = example3BranchVert r i 0 t := by
    rw [Graph.Walk.support_reverse, List.mem_reverse, Graph.Walk.support_copy,
      example3BranchPrefix_support]
  have h2 : v ∈ ((example3BranchPrefix r i 2 (r i) (by have := hr i; omega)).copy
      (example3BranchVert_zero r i 2) (example3BranchVert_mid_right r i (hr i))).support ↔
      ∃ t ≤ r i, v = example3BranchVert r i 2 t := by
    rw [Graph.Walk.support_copy, example3BranchPrefix_support]
  constructor
  · rintro (hv | hv)
    · exact Or.inl (h1.mp hv)
    · exact Or.inr (h2.mp (List.mem_of_mem_tail hv))
  · rintro (hv | ⟨t, ht, rfl⟩)
    · exact Or.inl (h1.mpr hv)
    · cases t with
      | zero => exact Or.inl (h1.mpr ⟨0, Nat.zero_le _, rfl⟩)
      | succ t =>
        right
        have hmem := h2.mpr ⟨t + 1, ht, rfl⟩
        rw [Graph.Walk.mem_support_iff] at hmem
        refine hmem.resolve_left ?_
        have hlt : t + 1 < 2 * r i := by omega
        simp only [example3BranchVert, hlt, ↓reduceDIte]
        split_ifs <;> intro h <;> cases h

private lemma example3SpineStep_isPath (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) (i : ℕ) :
    (example3SpineStep r hr i).IsPath := by
  let p₁ := ((example3BranchPrefix r i 0 (r i) (by have := hr i; omega)).copy
    (example3BranchVert_zero r i 0) (example3BranchVert_mid_left r i (hr i))).reverse
  let p₂ := (example3BranchPrefix r i 2 (r i) (by have := hr i; omega)).copy
    (example3BranchVert_zero r i 2) (example3BranchVert_mid_right r i (hr i))
  have hp₁ : p₁.IsPath := by
    rw [Graph.Walk.isPath_reverse, Graph.Walk.isPath_copy]
    exact example3BranchPrefix_isPath r i 0 (r i) (by have := hr i; omega)
  have hp₂ : p₂.IsPath := by
    rw [Graph.Walk.isPath_copy]
    exact example3BranchPrefix_isPath r i 2 (r i) (by have := hr i; omega)
  rw [Graph.Walk.isPath_def, example3SpineStep, Graph.Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun v hv₁ w hv₂ hEq ↦ ?_⟩
  subst hEq
  have h1 : ∃ t₁ ≤ r i, v = example3BranchVert r i 0 t₁ := by
    simpa [p₁, Graph.Walk.support_reverse, Graph.Walk.support_copy,
      example3BranchPrefix_support] using hv₁
  have h2 : ∃ t₂ ≤ r i, v = example3BranchVert r i 2 t₂ := by
    have := List.mem_of_mem_tail hv₂
    simpa [p₂, Graph.Walk.support_copy, example3BranchPrefix_support] using this
  have hne_top : v ≠ .top i := by
    intro htop
    subst htop
    exact notMem_support_tail_of_isPath hp₂ hv₂
  rcases h1 with ⟨t₁, ht₁, rfl⟩
  rcases h2 with ⟨t₂, ht₂, hEq⟩
  cases t₁ with
  | zero => exact hne_top rfl
  | succ t₁ =>
    cases t₂ with
    | zero => exact hne_top hEq
    | succ t₂ =>
      have hlt₁ : t₁ + 1 < 2 * r i := by omega
      have hlt₂ : t₂ + 1 < 2 * r i := by omega
      simp only [example3BranchVert, hlt₁, hlt₂, ↓reduceDIte] at hEq
      split_ifs at hEq <;> first | (cases hEq; omega) | cases hEq

/-- Spine walk from `cut 0` to `cut M` in `example3Graph r`. -/
def example3SpineWalk (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) :
    ∀ M : ℕ, (example3Graph r).Walk (.cut 0) (.cut M)
  | 0 => Graph.Walk.nil
  | M + 1 => (example3SpineWalk r hr M).append (example3SpineStep r hr M)

private lemma example3SpineWalk_block_lt (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) (M : ℕ)
    (v : Example3Vert r) :
    v ∈ (example3SpineWalk r hr M).support →
    match v with
    | .cut a => a ≤ M
    | .top a => a < M
    | .bot a => a < M
    | .inner a _ _ _ => a < M := by
  intro hv
  induction M with
  | zero =>
    simp only [example3SpineWalk, Graph.Walk.support_nil, List.mem_singleton] at hv
    subst hv; exact le_rfl
  | succ M ih =>
    rw [example3SpineWalk, Graph.Walk.support_append, List.mem_append] at hv
    rcases hv with h1 | h2
    · have := ih h1
      cases v <;> omega
    · have hm := (example3SpineStep_support r hr M v).mp (List.mem_of_mem_tail h2)
      rcases hm with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      · cases t with
        | zero => simp only [example3BranchVert]; omega
        | succ t =>
          have hlt : t + 1 < 2 * r M := by have := hr M; omega
          simp only [example3BranchVert, hlt, ↓reduceDIte]
          split_ifs <;> dsimp <;> omega

private lemma example3SpineWalk_isPath (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) (M : ℕ) :
    (example3SpineWalk r hr M).IsPath := by
  induction M with
  | zero => simp [example3SpineWalk]
  | succ M ih =>
    rw [Graph.Walk.isPath_def, example3SpineWalk, Graph.Walk.support_append, List.nodup_append]
    refine ⟨ih.support_nodup, (example3SpineStep_isPath r hr M).support_nodup.tail,
      fun v hv₁ w hv₂ hEq ↦ ?_⟩
    subst hEq
    have hlt := example3SpineWalk_block_lt r hr M v hv₁
    have hne_cut : v ≠ .cut M := by
      intro hEq; subst hEq
      exact notMem_support_tail_of_isPath (example3SpineStep_isPath r hr M) hv₂
    have hm := (example3SpineStep_support r hr M v).mp (List.mem_of_mem_tail hv₂)
    rcases hm with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    · cases t with
      | zero => simp only [example3BranchVert] at hlt; omega
      | succ t =>
        have hlt' : t + 1 < 2 * r M := by have := hr M; omega
        simp only [example3BranchVert, hlt', ↓reduceDIte] at hlt hne_cut
        split_ifs at hlt hne_cut <;> first | exact hne_cut rfl | omega

private lemma example3SpineWalk_mem_edges (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ r i) (M i : ℕ) (hi : i < M) :
    Example3Edge.step i 0 ⟨0, by have := hr i; omega⟩ ∈ (example3SpineWalk r hr M).edges := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [example3SpineWalk, Graph.Walk.edges_append, List.mem_append]
    by_cases him : i < M
    · exact Or.inl (ih him)
    · have hEq : i = M := by omega
      subst hEq
      right
      rw [example3SpineStep, Graph.Walk.edges_append, List.mem_append]
      left
      rw [Graph.Walk.edges_reverse, List.mem_reverse, Graph.Walk.edges_copy,
        example3BranchPrefix_edges]
      exact ⟨⟨0, by have := hr i; omega⟩, hr i, rfl⟩

/-- **Cycle-count characterization for Example 3 / Example 7** (Section 5, p. 11): the uniform
bounded-intersection condition for cycles of length $\le n$ holds in `example3Graph r` if and
only if $r_i \to \infty$ as $i \to \infty$. -/
theorem example3Graph_cycle_bound_iff_tendsto {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i) :
    (∀ n : ℕ, ∃ m : ℕ, ∀ (v : (example3Graph r).vertexSet)
        (γ : EndpointSimplePath (example3Graph r) (.cut 0) v.1),
        {C : Finset (Example3Edge r) |
          IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ n ∧
          PathIntersectsCycle γ.edgeFinset C}.Finite ∧
        {C : Finset (Example3Edge r) |
          IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ n ∧
          PathIntersectsCycle γ.edgeFinset C}.ncard ≤ m) ↔
      Filter.Tendsto r Filter.atTop Filter.atTop := by
  constructor
  · intro hbd
    rw [Filter.tendsto_atTop_atTop]
    by_contra hnot
    push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    obtain ⟨m, hm⟩ := hbd (4 * B)
    have hexM : ∀ k : ℕ, ∃ M : ℕ, k ≤ ((Finset.range M).filter (fun i ↦ r i ≤ B)).card := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨M, hM⟩ := ih
        obtain ⟨i, hiM, hiB⟩ := hB M
        refine ⟨i + 1, ?_⟩
        have hsub : (Finset.range M).filter (fun j ↦ r j ≤ B) ⊆
            ((Finset.range (i + 1)).filter (fun j ↦ r j ≤ B)).erase i := by
          intro j hj
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨by omega, by omega, hj.2⟩
        have hi_mem : i ∈ (Finset.range (i + 1)).filter (fun j ↦ r j ≤ B) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), by omega⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi_mem] at hcard
        have hpos : 0 < ((Finset.range (i + 1)).filter (fun j ↦ r j ≤ B)).card :=
          Finset.card_pos.mpr ⟨i, hi_mem⟩
        omega
    obtain ⟨M, hM⟩ := hexM (m + 1)
    let γ : EndpointSimplePath (example3Graph r) (.cut 0) (.cut M) :=
      ⟨example3SpineWalk r hr M, example3SpineWalk_isPath r hr M⟩
    obtain ⟨hfin, hncard⟩ := hm ⟨.cut M, by rw [example3Graph_vertexSet]; exact Set.mem_univ _⟩ γ
    let f : ℕ → Finset (Example3Edge r) := fun i ↦
      example3BranchEdges r i 0 ∪ example3BranchEdges r i 1
    have hfinj : Function.Injective f := by
      intro i₁ i₂ hEq
      have hmem : Example3Edge.step i₁ 0 ⟨0, by have := hr i₁; omega⟩ ∈ f i₁ :=
        Finset.mem_union_left _ (by simp)
      rw [hEq, Finset.mem_union, mem_example3BranchEdges_iff, mem_example3BranchEdges_iff] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; rfl
    have hfsub : (((Finset.range M).filter (fun i ↦ r i ≤ B)).image f :
        Set (Finset (Example3Edge r))) ⊆
        {C | IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ 4 * B ∧
          PathIntersectsCycle γ.edgeFinset C} := by
      intro C hC
      rw [Finset.mem_coe, Finset.mem_image] at hC
      obtain ⟨i, hi, rfl⟩ := hC
      rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨example3Graph_isCycle_two_branches hr i (by decide), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint (example3_disjoint_branchEdges r i (by decide)),
          card_example3BranchEdges, card_example3BranchEdges]
        omega
      · rw [pathIntersectsCycle_iff]
        refine ⟨.step i 0 ⟨0, by have := hr i; omega⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact (EndpointSimplePath.mem_edgeFinset_iff γ _).mpr
            (example3SpineWalk_mem_edges r hr M i hi.1)
        · exact Finset.mem_union_left _ (by simp)
    have hle : m + 1 ≤ {C : Finset (Example3Edge r) |
        IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ 4 * B ∧
        PathIntersectsCycle γ.edgeFinset C}.ncard := by
      calc
        m + 1 ≤ ((Finset.range M).filter (fun i ↦ r i ≤ B)).card := hM
        _ = (((Finset.range M).filter (fun i ↦ r i ≤ B)).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
        _ = ((((Finset.range M).filter (fun i ↦ r i ≤ B)).image f :
            Set (Finset (Example3Edge r)))).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ _ := Set.ncard_le_ncard hfsub hfin
    omega
  · intro htend n
    have hev := (Filter.tendsto_atTop.mp htend) (n + 1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let allCycs : Finset (Finset (Example3Edge r)) :=
      ((Finset.range N) ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)))).image
        (fun t ↦ example3BranchEdges r t.1 t.2.1 ∪ example3BranchEdges r t.1 t.2.2)
    have hfin : {C : Finset (Example3Edge r) |
        IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ n}.Finite := by
      refine (Finset.finite_toSet allCycs).subset ?_
      rintro C ⟨hC, hle⟩
      obtain ⟨i, b₁, b₂, _, hEq, hcard⟩ := example3Graph_cycle_characterization hr hC
      have hiN : i < N := by
        by_contra hge; push Not at hge; have := hN i hge; omega
      rw [Finset.mem_coe, hEq]
      exact Finset.mem_image.mpr ⟨(i, (b₁, b₂)),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiN,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl⟩
    refine ⟨{C : Finset (Example3Edge r) |
      IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ n}.ncard, fun v γ ↦ ?_⟩
    have hsub : {C : Finset (Example3Edge r) |
        IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C} ⊆
        {C : Finset (Example3Edge r) | IsCycleEdgeFinset (example3Graph r) C ∧ C.card ≤ n} :=
      fun _ h ↦ ⟨h.1, h.2.1⟩
    exact ⟨hfin.subset hsub, Set.ncard_le_ncard hsub hfin⟩

/-- **Example 7** (Section 5, p. 11): the path space $P(\Gamma)$ of `example3Graph r` has
bounded geometry if and only if $r_i \to \infty$ as $i \to \infty$. -/
theorem example3Graph_hasBoundedGeometry_iff_tendsto {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i)
    (D : PathCoarseUnionData (example3Graph r) (.cut 0)) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      Filter.Tendsto r Filter.atTop Filter.atTop := by
  have h1 := hasBoundedGeometry_pathSpace_iff (example3Graph_hasControlledCycles hr) D
  simp only [cyclesLeIntersecting_def] at h1
  exact h1.trans (example3Graph_cycle_bound_iff_tendsto hr)

/-- **Section 6** (p. 12): the path space $P(\Gamma)$ of `example3Graph r` has property
$\mathrm{A}$ if and only if $r_i \to \infty$ as $i \to \infty$. -/
theorem example3Graph_hasPropertyA_iff_tendsto {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i)
    (D : PathCoarseUnionData (example3Graph r) (.cut 0)) [DecidableEq (PathSpace D)] :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ ↔
      Filter.Tendsto r Filter.atTop Filter.atTop :=
  (hasBoundedGeometry_iff_hasPropertyA_of_boundedDegree (example3Graph_hasControlledCycles hr)
    (example3Graph_hasUniformlyBoundedDegree hr) D).symm.trans
    (example3Graph_hasBoundedGeometry_iff_tendsto hr D)

/-- **Section 6** (p. 12): the path space $P(\Gamma)$ of `example3Graph r` satisfies the
Higson–Roe condition if and only if $r_i \to \infty$ as $i \to \infty$. -/
theorem example3Graph_satisfiesHigsonRoe_iff_tendsto {r : ℕ → ℕ} (hr : ∀ i, 1 ≤ r i)
    (D : PathCoarseUnionData (example3Graph r) (.cut 0)) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      Filter.Tendsto r Filter.atTop Filter.atTop :=
  (hasBoundedGeometry_iff_satisfiesHigsonRoe_of_boundedDegree
    (example3Graph_hasControlledCycles hr)
    (example3Graph_hasUniformlyBoundedDegree hr) D).symm.trans
    (example3Graph_hasBoundedGeometry_iff_tendsto hr D)

end Example3ThetaChain

end Papers.arxiv_2511_15855
