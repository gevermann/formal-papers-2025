module

public import Papers.arxiv_2512_17071.SurgeryStubs
public import Papers.arxiv_2512_17071.WalkParity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17071.OddCycleBlowup
import Papers.arxiv_2512_17071.SchreierGadgets

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Combinatorial Boundary Surgery Pieces (Balanced Orientation and Schreier Decoration)

Formalizes the finite `2d`-regular boundary surgery pieces for Kun–Tóth (`arXiv:2512.17071`),
Section 4.1 (`\label{subsec:balanced_orientation}`) and Section 4.2
(`\label{subsec:Shreier_graphing}`):
1. Vertex-count bound `combSurgeryVertBound`.
2. Balanced orientation boundary surgery piece `BalancedSurgeryPiece` and existence theorem
   `exists_balancedSurgeryPiece`.
3. `d`-label Schreier decoration boundary surgery piece `SchreierSurgeryPiece` and existence
   theorem `exists_schreierSurgeryPiece`.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

/-- Upper bound factor on the number of vertices of a combinatorial boundary surgery piece per
unit of `max L₀ 1 * A.card`. -/
def combSurgeryVertBound (d cardV : ℕ) : ℕ :=
  3 + cardV * d + 4 * (1 + 2 * cardV) * (2 * d - 1)

lemma combSurgeryVertBound_def (d cardV : ℕ) :
    combSurgeryVertBound d cardV =
      3 + cardV * d + 4 * (1 + 2 * cardV) * (2 * d - 1) := by rfl

/-- Boundary surgery piece supporting a balanced orientation (`±1` edge values with net port
outflows matching `α` and zero outflow elsewhere). -/
structure BalancedSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V] (G : SimpleGraph V)
    (β : ι → V × V → ℚ) (K M_n D_n d L₀ : ℕ) (lo hi : ℝ)
    (A : Finset (CopyStub G β K M_n D_n)) (α : V × V → ℝ)
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ) where
  /-- Vertex set of the surgery piece. -/
  Vert : Type (max u₁ u₂)
  /-- Finite type witness on `Vert` (not registered as a global instance). -/
  [fintypeVert : Fintype Vert]
  /-- Decidable equality on `Vert` (not registered as a global instance). -/
  [decEqVert : DecidableEq Vert]
  /-- Graph structure on `Vert`. -/
  graph : SimpleGraph Vert
  /-- Decidable adjacency on `graph` (not registered as a global instance). -/
  [decRelGraph : DecidableRel graph.Adj]
  /-- Port injection identifying boundary stubs `↥A` with degree-`2d - 1` terminals. -/
  port : ↥A → Vert
  /-- `port` is injective. -/
  port_inj : Function.Injective port
  /-- Each port has degree `2 * d - 1`. -/
  deg_port : ∀ s : ↥A, graph.degree (port s) = 2 * d - 1
  /-- Every non-port vertex has degree `2 * d`. -/
  deg_other : ∀ u, (∀ s, port s ≠ u) → graph.degree u = 2 * d
  /-- Every vertex in `Vert` is reachable from some port vertex. -/
  reach_port : ∀ u : Vert, ∃ s : ↥A, graph.Reachable (port s) u
  /-- Graph homomorphism into the base graph `G`. -/
  hom : graph →g G
  /-- Each port maps to the target endpoint `s.1.1.2` of its boundary stub. -/
  hom_port : ∀ s : ↥A, hom (port s) = s.1.1.2
  /-- Balanced orientation on directed pairs of `Vert`. -/
  orient : Vert × Vert → ℝ
  /-- `orient` is antisymmetric. -/
  orient_antisymm : ∀ u v, orient (v, u) = -orient (u, v)
  /-- `orient` vanishes off edges of `graph`. -/
  orient_eq_zero_of_not_adj : ∀ u v, ¬ graph.Adj u v → orient (u, v) = 0
  /-- `orient` takes values in `{1, -1}` on every edge of `graph`. -/
  orient_mem_pm_one : ∀ u v, graph.Adj u v → orient (u, v) ∈ ({1, -1} : Set ℝ)
  /-- Net outflow of `orient` at `port s` equals `α (s.1.1.1.1, s.1.1.2)`. -/
  orient_port_sum : ∀ s : ↥A, finiteVertexSum graph orient (port s) = α (s.1.1.1.1, s.1.1.2)
  /-- Net outflow of `orient` vanishes at every non-port vertex. -/
  orient_other_sum : ∀ u, (∀ s, port s ≠ u) → finiteVertexSum graph orient u = 0
  /-- Interpolated potentials on `Vert`. -/
  pot : ι → Vert → ℝ
  /-- Potentials stay in `[lo, hi]`. -/
  pot_range : ∀ b u, pot b u ∈ Set.Icc lo hi
  /-- Potential at `port s` matches `potTarget s.1.1.1`. -/
  pot_port : ∀ b (s : ↥A), pot b (port s) = potTarget s.1.1.1 b
  /-- Potential gradient along every edge is at most `M_n`. -/
  pot_grad : ∀ b u v, graph.Adj u v → |pot b v - pot b u| ≤ (M_n : ℝ)
  /-- Linear vertex-count bound in `A.card`. -/
  card_le : Fintype.card Vert ≤ combSurgeryVertBound d (Fintype.card V) * max L₀ 1 * A.card
  /-- Non-bipartiteness whenever `A` is nonempty. -/
  not_bipartite : A.Nonempty → ¬ IsBipartiteGraph graph

/-- Boundary surgery piece supporting a `d`-label Schreier decoration (`flow : Fin d → ...`
with disjoint edge labels and unique `+1`/`-1` edges at non-port vertices and signed ports). -/
structure SchreierSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V] (G : SimpleGraph V)
    (β : ι → V × V → ℚ) (K M_n D_n d L₀ : ℕ) (lo hi : ℝ)
    (A : Finset (CopyStub G β K M_n D_n)) (α : Fin d → V × V → ℝ)
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ) where
  /-- Vertex set of the surgery piece. -/
  Vert : Type (max u₁ u₂)
  /-- Finite type witness on `Vert` (not registered as a global instance). -/
  [fintypeVert : Fintype Vert]
  /-- Decidable equality on `Vert` (not registered as a global instance). -/
  [decEqVert : DecidableEq Vert]
  /-- Graph structure on `Vert`. -/
  graph : SimpleGraph Vert
  /-- Decidable adjacency on `graph` (not registered as a global instance). -/
  [decRelGraph : DecidableRel graph.Adj]
  /-- Port injection identifying boundary stubs `↥A` with degree-`2d - 1` terminals. -/
  port : ↥A → Vert
  /-- `port` is injective. -/
  port_inj : Function.Injective port
  /-- Each port has degree `2 * d - 1`. -/
  deg_port : ∀ s : ↥A, graph.degree (port s) = 2 * d - 1
  /-- Every non-port vertex has degree `2 * d`. -/
  deg_other : ∀ u, (∀ s, port s ≠ u) → graph.degree u = 2 * d
  /-- Every vertex in `Vert` is reachable from some port vertex. -/
  reach_port : ∀ u : Vert, ∃ s : ↥A, graph.Reachable (port s) u
  /-- Graph homomorphism into the base graph `G`. -/
  hom : graph →g G
  /-- Each port maps to the target endpoint `s.1.1.2` of its boundary stub. -/
  hom_port : ∀ s : ↥A, hom (port s) = s.1.1.2
  /-- `d`-label Schreier flow on directed pairs of `Vert`. -/
  flow : Fin d → Vert × Vert → ℝ
  /-- Each label flow is antisymmetric. -/
  flow_antisymm : ∀ c u v, flow c (v, u) = -flow c (u, v)
  /-- Each label flow vanishes off edges of `graph`. -/
  flow_eq_zero_of_not_adj : ∀ c u v, ¬ graph.Adj u v → flow c (u, v) = 0
  /-- Each label flow takes values in `{-1, 0, 1}`. -/
  flow_mem : ∀ c u v, flow c (u, v) ∈ ({-1, 0, 1} : Set ℝ)
  /-- Every edge carries nonzero flow in a unique label `c : Fin d`. -/
  flow_disj : ∀ u v, graph.Adj u v → ∃! c : Fin d, flow c (u, v) ≠ 0
  /-- Net outflow of label `c` at `port s` equals `α c (s.1.1.1.1, s.1.1.2)`. -/
  flow_port_sum : ∀ c (s : ↥A),
    finiteVertexSum graph (flow c) (port s) = α c (s.1.1.1.1, s.1.1.2)
  /-- Net outflow of label `c` vanishes at every non-port vertex. -/
  flow_other_sum : ∀ c u, (∀ s, port s ≠ u) → finiteVertexSum graph (flow c) u = 0
  /-- Every non-port vertex has a unique `+1` edge in each label `c`. -/
  flow_other_unique_pos : ∀ c u, (∀ s, port s ≠ u) → ∃! v, graph.Adj u v ∧ flow c (u, v) = 1
  /-- Every non-port vertex has a unique `-1` edge in each label `c`. -/
  flow_other_unique_neg : ∀ c u, (∀ s, port s ≠ u) → ∃! v, graph.Adj u v ∧ flow c (u, v) = -1
  /-- When `α c s = 1`, `port s` has a unique `+1` edge and no `-1` edge in label `c`. -/
  flow_port_pos_case : ∀ c (s : ↥A), α c (s.1.1.1.1, s.1.1.2) = 1 →
    (∃! v, graph.Adj (port s) v ∧ flow c (port s, v) = 1) ∧ ∀ v, flow c (port s, v) ≠ -1
  /-- When `α c s = -1`, `port s` has a unique `-1` edge and no `+1` edge in label `c`. -/
  flow_port_neg_case : ∀ c (s : ↥A), α c (s.1.1.1.1, s.1.1.2) = -1 →
    (∃! v, graph.Adj (port s) v ∧ flow c (port s, v) = -1) ∧ ∀ v, flow c (port s, v) ≠ 1
  /-- When `α c s = 0`, `port s` has both a unique `+1` and a unique `-1` edge in label `c`. -/
  flow_port_zero_case : ∀ c (s : ↥A), α c (s.1.1.1.1, s.1.1.2) = 0 →
    (∃! v, graph.Adj (port s) v ∧ flow c (port s, v) = 1) ∧
    (∃! v, graph.Adj (port s) v ∧ flow c (port s, v) = -1)
  /-- Interpolated potentials on `Vert`. -/
  pot : ι → Vert → ℝ
  /-- Potentials stay in `[lo, hi]`. -/
  pot_range : ∀ b u, pot b u ∈ Set.Icc lo hi
  /-- Potential at `port s` matches `potTarget s.1.1.1`. -/
  pot_port : ∀ b (s : ↥A), pot b (port s) = potTarget s.1.1.1 b
  /-- Potential gradient along every edge is at most `M_n`. -/
  pot_grad : ∀ b u v, graph.Adj u v → |pot b v - pot b u| ≤ (M_n : ℝ)
  /-- Linear vertex-count bound in `A.card`. -/
  card_le : Fintype.card Vert ≤ combSurgeryVertBound d (Fintype.card V) * max L₀ 1 * A.card
  /-- Non-bipartiteness whenever `A` is nonempty. -/
  not_bipartite : A.Nonempty → ¬ IsBipartiteGraph graph

section Helpers

private lemma mem_three_iff {x a b c : ℝ} (h : x ∈ ({a, b, c} : Set ℝ)) :
    x = a ∨ x = b ∨ x = c := by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h
private lemma mem_two_iff {x a b : ℝ} (h : x ∈ ({a, b} : Set ℝ)) : x = a ∨ x = b := by
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h
private lemma finiteVertexSum_eq_sum {V : Type*} [Fintype V] {H : SimpleGraph V} {f : V × V → ℝ}
    (hz : ∀ {x y}, ¬H.Adj x y → f (x, y) = 0) (x) : finiteVertexSum H f x = ∑ y, f (x, y) := by
  classical rw [finiteVertexSum_def]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs with h; exacts [rfl, (hz h).symm]

private lemma flow_sum_zero_of_unique {V : Type*} [Fintype V] {H : SimpleGraph V} (f : V × V → ℝ)
    (hf : ∀ x y, f (x, y) ∈ ({-1, 0, 1} : Set ℝ)) (hz : ∀ {x y}, ¬H.Adj x y → f (x, y) = 0)
    {x : V} (h1 : ∃! y, H.Adj x y ∧ f (x, y) = 1) (h2 : ∃! y, H.Adj x y ∧ f (x, y) = -1) :
    finiteVertexSum H f x = 0 := by
  classical
  obtain ⟨y₁, ⟨_, hy₁⟩, hu₁⟩ := h1; obtain ⟨y₂, ⟨_, hy₂⟩, hu₂⟩ := h2
  have hne : y₁ ≠ y₂ := fun h ↦ by linarith [hy₁, hy₂, congrArg (fun y ↦ f (x, y)) h]
  rw [finiteVertexSum_eq_sum hz, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩), hy₁, hy₂,
    Finset.sum_eq_zero fun y hy ↦ ?_, add_zero, add_neg_cancel]
  rcases mem_three_iff (hf x y) with h | h | h
  exacts [absurd (hu₂ y ⟨by_contra fun hn ↦ by linarith [hz hn], h⟩) (Finset.ne_of_mem_erase hy),
    h, absurd (hu₁ y ⟨by_contra fun hn ↦ by linarith [hz hn], h⟩)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy))]

private lemma flow_sum_val_of_unique {V : Type*} [Fintype V] {H : SimpleGraph V} (f : V × V → ℝ)
    (hf : ∀ x y, f (x, y) ∈ ({-1, 0, 1} : Set ℝ)) (hz : ∀ {x y}, ¬H.Adj x y → f (x, y) = 0)
    {x : V} {v : ℝ} (hv : v = 1 ∨ v = -1) (h1 : ∃! y, H.Adj x y ∧ f (x, y) = v)
    (hno : ∀ y, f (x, y) ≠ -v) : finiteVertexSum H f x = v := by
  obtain ⟨y₀, ⟨_, hy₀⟩, hu⟩ := h1
  rw [finiteVertexSum_eq_sum hz, Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ y₀) h), hy₀]
  rcases mem_three_iff (hf x y) with h | h | h <;> rcases hv with rfl | rfl
  exacts [absurd h (hno y), absurd (hu y ⟨by_contra fun hn ↦ by linarith [hz hn], h⟩) hy, h,
    h, absurd (hu y ⟨by_contra fun hn ↦ by linarith [hz hn], h⟩) hy,
    absurd (by linarith : f (x, y) = -(-1)) (hno y)]

private lemma finiteVertexSum_sum {W : Type*} [Fintype W] {d : ℕ} (H : SimpleGraph W)
    (f : Fin d → W × W → ℝ) (x : W) :
    finiteVertexSum H (fun p ↦ ∑ c, f c p) x = ∑ c, finiteVertexSum H (f c) x := by
  classical simp_rw [finiteVertexSum_def]
  exact (Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp).trans Finset.sum_comm
@[instance_reducible]
private noncomputable def uliftGraphDecRel {α : Type*} (H : SimpleGraph α) :
    DecidableRel (SimpleGraph.comap (ULift.down : ULift.{u₁} α → α) H).Adj :=
  fun _ _ ↦ Classical.propDecidable _

end Helpers

section CombGraph

private abbrev CombGad (d k : ℕ) (m : Option (Fin k) → ℕ) := Σ g, GadVert (2 * d) (m g)
private abbrev CombVert (d k L_cyc : ℕ) (m : Option (Fin k) → ℕ) : Type :=
  CombGad d k m ⊕ (Fin (2 * L_cyc + 1) × Fin d)
private abbrev gadR1 {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) : CombGad d k m :=
  ⟨some ⟨0, hk⟩, gadRight (2 * d) (m (some ⟨0, hk⟩))⟩
private abbrev gadL2 {d k : ℕ} (m : Option (Fin k) → ℕ) : CombGad d k m :=
  ⟨none, gadLeft (2 * d) (m none)⟩
private abbrev blow0 {d L_cyc : ℕ} (_ : 2 ≤ d) : Fin (2 * L_cyc + 1) × Fin d := (0, ⟨0, by omega⟩)
private abbrev blow1 {d L_cyc : ℕ} (_ : 2 ≤ d) : Fin (2 * L_cyc + 1) × Fin d := (1, ⟨0, by omega⟩)

private lemma gadR1_ne_gadL2 {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) :
    gadR1 (d := d) hk m ≠ gadL2 m := fun h ↦ by cases congrArg Sigma.fst h
private lemma blow1_ne_blow0 {d L_cyc : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L_cyc) :
    blow1 (L_cyc := L_cyc) hd ≠ blow0 hd := fun h ↦ by
  simpa [Nat.mod_eq_of_lt (by omega : 1 < 2 * L_cyc + 1)] using congrArg (·.1.val) h

private def combGraph {d k L_cyc : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L_cyc)
    {m : Option (Fin k) → ℕ} (hm : ∀ g, 1 ≤ m g) : SimpleGraph (CombVert d k L_cyc m) where
  Adj
    | Sum.inl s₁, Sum.inl s₂ =>
        ∃ h : s₁.1 = s₂.1, (gadGraph (2 * d) (m s₁.1) (hm s₁.1)).Adj s₁.2 (h ▸ s₂.2)
    | Sum.inr x, Sum.inr y => (oddCycleBlowup d L_cyc hd hL).Adj x y
    | Sum.inl s, Sum.inr x => (s = gadR1 hk m ∧ x = blow1 hd) ∨ (s = gadL2 m ∧ x = blow0 hd)
    | Sum.inr x, Sum.inl s => (s = gadR1 hk m ∧ x = blow1 hd) ∨ (s = gadL2 m ∧ x = blow0 hd)
  symm := ⟨by rintro (⟨_, _⟩ | _) (⟨_, _⟩ | _) h
              · rcases h with ⟨h', hz⟩; dsimp only at h' hz; subst h'; exact ⟨rfl, hz.symm⟩
              exacts [h, h, h.symm]⟩
  loopless := ⟨by rintro (⟨g, z⟩ | x) h
                  · rcases h with ⟨h', hz⟩; rw [Subsingleton.elim h' rfl] at hz
                    exact (gadGraph (2 * d) (m g) (hm g)).loopless.irrefl z hz
                  · exact (oddCycleBlowup d L_cyc hd hL).loopless.irrefl x h⟩
private def portGad {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) :
    Fin k × Bool → CombGad d k m
  | (p, false) => ⟨some p, gadLeft (2 * d) (m (some p))⟩
  | (p, true) => if p = ⟨0, hk⟩ then ⟨none, gadRight (2 * d) (m none)⟩
      else ⟨some p, gadRight (2 * d) (m (some p))⟩

private lemma portGad_true_zero {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) :
    portGad (d := d) hk m (⟨0, hk⟩, true) = ⟨none, gadRight (2 * d) (m none)⟩ := by simp [portGad]
private lemma portGad_true_of_ne {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) {p : Fin k}
    (hp : p ≠ ⟨0, hk⟩) : portGad (d := d) hk m (p, true) =
      ⟨some p, gadRight (2 * d) (m (some p))⟩ := by simp [portGad, hp]
private abbrev combPort {d k L_cyc : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ)
    (q : Fin k × Bool) : CombVert d k L_cyc m := Sum.inl (portGad hk m q)

private lemma portGad_inj {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) :
    Function.Injective (portGad (d := d) hk m) := by
  have hl {p₁ p₂} (h : portGad (d := d) hk m (p₁, false) = portGad hk m (p₂, true)) : False := by
    dsimp only [portGad] at h; split_ifs at h; exacts [absurd (Sigma.ext_iff.mp h).1 (by simp), by
      obtain ⟨hg, hz⟩ := Sigma.ext_iff.mp h; obtain rfl := Option.some.inj hg
      exact gadLeft_ne_gadRight (2 * d) _ (eq_of_heq hz)]
  rintro ⟨p₁, _ | _⟩ ⟨p₂, _ | _⟩ h <;> dsimp only [portGad] at h
  exacts [Prod.ext (Option.some.inj (Sigma.ext_iff.mp h).1) rfl, (hl h).elim, (hl h.symm).elim, by
    split_ifs at h with h1 h2; exacts [by subst h1 h2; rfl,
      absurd (Sigma.ext_iff.mp h).1 (by simp), absurd (Sigma.ext_iff.mp h).1 (by simp),
      Prod.ext (Option.some.inj (Sigma.ext_iff.mp h).1) rfl]]
private lemma portGad_ne_gadR1 {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ)
    (q : Fin k × Bool) : portGad (d := d) hk m q ≠ gadR1 hk m := by
  rcases q with ⟨p, _ | _⟩ <;> dsimp only [portGad] <;> intro h
  · obtain ⟨hg, hz⟩ := Sigma.ext_iff.mp h; obtain rfl := Option.some.inj hg
    exact gadLeft_ne_gadRight (2 * d) _ (eq_of_heq hz)
  · split_ifs at h with hp; exacts [absurd (Sigma.ext_iff.mp h).1 (by simp),
      hp (Option.some.inj (Sigma.ext_iff.mp h).1)]
private lemma portGad_ne_gadL2 {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ)
    (q : Fin k × Bool) : portGad (d := d) hk m q ≠ gadL2 m := by
  rcases q with ⟨p, _ | _⟩ <;> dsimp only [portGad] <;> intro h
  · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
  · split_ifs at h; exacts [gadRight_ne_gadLeft (2 * d) (m none)
      (eq_of_heq (Sigma.ext_iff.mp h).2), absurd (Sigma.ext_iff.mp h).1 (by simp)]
private lemma gadLayer_ne_gadR1_or_L2 {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ)
    {g : Option (Fin k)} (l : Fin (2 * m g)) (j : Fin (2 * d - 1)) {s : CombGad d k m}
    (hs : s = gadR1 hk m ∨ s = gadL2 m) : (⟨g, gadLayer l j⟩ : CombGad d k m) ≠ s := by
  intro h; obtain ⟨hg, h'⟩ := Sigma.ext_iff.mp h; dsimp only at hg h'; subst hg
  rcases hs with rfl | rfl
  exacts [gadLayer_ne_gadRight l j (eq_of_heq h'), gadLayer_ne_gadLeft l j (eq_of_heq h')]
private lemma nonPort_cases {d k L_cyc : ℕ} (hk : 1 ≤ k) {m : Option (Fin k) → ℕ}
    {u : CombVert d k L_cyc m} (hu : ∀ q : Fin k × Bool, combPort hk m q ≠ u) :
    u = Sum.inl (gadR1 hk m) ∨ u = Sum.inl (gadL2 m) ∨
    (∃ g l j, u = Sum.inl ⟨g, gadLayer l j⟩) ∨ (∃ x, u = Sum.inr x) := by
  rcases u with ⟨g, z⟩ | x
  · induction z using gadVert_cases with
    | hL => rcases g with _ | p; exacts [Or.inr (Or.inl rfl), absurd rfl (hu (p, false))]
    | hR => rcases g with _ | p
            · exact absurd (by simp [combPort, portGad]) (hu (⟨0, hk⟩, true))
            · by_cases hp : p = ⟨0, hk⟩; exacts [by subst hp; exact Or.inl rfl,
                absurd (by simp [combPort, portGad, hp]) (hu (p, true))]
    | hM l j => exact Or.inr (Or.inr (Or.inl ⟨g, l, j, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))

private lemma combVert_card_le {d k L_cyc cardV L₀ A_card : ℕ} (hk : 1 ≤ k)
    (m : Option (Fin k) → ℕ) (hA : A_card = 2 * k) (hL : 2 * L_cyc + 1 ≤ cardV)
    (hm : ∀ g, m g ≤ max L₀ 1 + 2 * cardV) :
    Fintype.card (CombVert d k L_cyc m) ≤ combSurgeryVertBound d cardV * max L₀ 1 * A_card := by
  let M := max L₀ 1; have hM : 1 ≤ M := le_max_right L₀ 1; have hA1 : 1 ≤ A_card := by omega
  have hgad (g : Option (Fin k)) : Fintype.card (GadVert (2 * d) (m g)) =
      2 + 2 * m g * (2 * d - 1) := by simp [Fintype.card_sum, Fintype.card_prod]; omega
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hgad, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, smul_eq_mul]
  have hsum_m : (∑ g : Option (Fin k), 2 * m g * (2 * d - 1)) ≤
      4 * (1 + 2 * cardV) * (2 * d - 1) * M * A_card :=
    (Finset.sum_le_card_nsmul _ _ _ fun g _ ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      ((hm g).trans ((Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hM) M).trans_eq
        (by ring) : _ ≤ (1 + 2 * cardV) * M)))).trans (by
      simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (by omega : k + 1 ≤ 2 * A_card)).trans_eq (by ring))
  have h1 : (k + 1) * 2 ≤ 3 * M * A_card := by nlinarith
  have h2 : (2 * L_cyc + 1) * d ≤ cardV * d * M * A_card := by
    simpa [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_right d hL) (Nat.mul_pos hM hA1)
  dsimp only [M] at hsum_m h1 h2; rw [combSurgeryVertBound_def]; zify at *; linarith

private noncomputable def combPot {ι : Type*} {d k L_cyc : ℕ} (m : Option (Fin k) → ℕ)
    (valL valR : Option (Fin k) → ι → ℝ) (valM : ι → ℝ) (b : ι) : CombVert d k L_cyc m → ℝ
  | Sum.inl ⟨g, z⟩ => gadLinearPotential (valL g b) (valR g b) z | Sum.inr _ => valM b
private lemma combPot_range {ι : Type*} {d k L_cyc : ℕ} (m : Option (Fin k) → ℕ)
    (valL valR : Option (Fin k) → ι → ℝ) (valM : ι → ℝ) {lo hi : ℝ}
    (hLR : ∀ g b, valL g b ∈ Set.Icc lo hi ∧ valR g b ∈ Set.Icc lo hi)
    (hM : ∀ b, valM b ∈ Set.Icc lo hi) (b : ι) (u : CombVert d k L_cyc m) :
    combPot m valL valR valM b u ∈ Set.Icc lo hi := by
  rcases u with ⟨g, z⟩ | _; exacts [gadLinearPotential_mem_Icc (hLR g b).1 (hLR g b).2 z, hM b]

section
variable {d k L_cyc : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L_cyc) {m : Option (Fin k) → ℕ}
  (hm : ∀ g, 1 ≤ m g)

private lemma combGraph_card_neighborSet_inl (s : CombGad d k m)
    [Fintype ((combGraph hd hk hL hm).neighborSet (Sum.inl s))] :
    Fintype.card ((combGraph hd hk hL hm).neighborSet (Sum.inl s)) =
      (gadGraph (2 * d) (m s.1) (hm s.1)).degree s.2 +
        if s = gadR1 hk m ∨ s = gadL2 m then 1 else 0 := by
  classical
  rcases s with ⟨g, z⟩
  let e : (combGraph hd hk hL hm).neighborSet (Sum.inl ⟨g, z⟩) ≃
      (gadGraph (2 * d) (m g) (hm g)).neighborSet z ⊕
        {x // (combGraph hd hk hL hm).Adj (Sum.inl ⟨g, z⟩) (Sum.inr x)} :=
    ⟨fun | ⟨Sum.inl ⟨_, z'⟩, hx⟩ => Sum.inl ⟨(hx.elim fun h _ ↦ h.symm : _ = g) ▸ z',
             by obtain ⟨h', hz⟩ := hx; dsimp at h' hz; subst h'; exact hz⟩
         | ⟨Sum.inr x, hx⟩ => Sum.inr ⟨x, hx⟩,
     fun | Sum.inl z' => ⟨Sum.inl ⟨g, z'.1⟩, ⟨rfl, z'.2⟩⟩ | Sum.inr x => ⟨Sum.inr x.1, x.2⟩,
     by rintro ⟨⟨_, _⟩ | _, hx⟩; exacts [by rcases hx with ⟨h, _⟩; dsimp at h; subst h; rfl, rfl],
     by rintro (_ | _) <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, SimpleGraph.card_neighborSet_eq_degree]; congr 1
  split_ifs with hs
  · exact Fintype.card_eq_one_iff.mpr (hs.elim
      (fun h ↦ ⟨⟨blow1 hd, Or.inl ⟨h, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (hx.elim And.right
        fun ⟨hb, _⟩ ↦ absurd (h.symm.trans hb) (gadR1_ne_gadL2 hk m))⟩)
      (fun h ↦ ⟨⟨blow0 hd, Or.inr ⟨h, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (hx.elim
        (fun ⟨hb, _⟩ ↦ absurd (hb.symm.trans h) (gadR1_ne_gadL2 hk m)) And.right)⟩))
  · exact Fintype.card_eq_zero_iff.mpr
      ⟨fun ⟨_, hx⟩ ↦ hs (hx.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left))⟩
private lemma combGraph_card_neighborSet_inr (x : Fin (2 * L_cyc + 1) × Fin d)
    [Fintype ((combGraph hd hk hL hm).neighborSet (Sum.inr x))] :
    Fintype.card ((combGraph hd hk hL hm).neighborSet (Sum.inr x)) = 2 * d := by
  classical
  let e : (combGraph hd hk hL hm).neighborSet (Sum.inr x) ≃
      (oddCycleBlowup d L_cyc hd hL).neighborSet x ⊕
        {s // (combGraph hd hk hL hm).Adj (Sum.inr x) (Sum.inl s)} :=
    ⟨fun | ⟨Sum.inr y', hy⟩ => Sum.inl ⟨y', hy⟩ | ⟨Sum.inl s, hs⟩ => Sum.inr ⟨s, hs⟩,
     fun | Sum.inl y' => ⟨Sum.inr y'.1, y'.2⟩ | Sum.inr s => ⟨Sum.inl s.1, s.2⟩,
     by rintro ⟨_ | _, _⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, SimpleGraph.card_neighborSet_eq_degree]
  by_cases hx0 : x = blow0 hd
  · subst hx0; rw [oddCycleBlowup_degree_zero_zero hd hL, Fintype.card_eq_one_iff.mpr ⟨⟨gadL2 m,
      Or.inr ⟨rfl, rfl⟩⟩, fun ⟨_, hs⟩ ↦ Subtype.ext (hs.elim
      (fun ⟨_, hb⟩ ↦ absurd hb.symm (blow1_ne_blow0 hd hL)) And.left)⟩]; omega
  · by_cases hx1 : x = blow1 hd
    · subst hx1; rw [oddCycleBlowup_degree_one_zero hd hL, Fintype.card_eq_one_iff.mpr
        ⟨⟨gadR1 hk m, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, hs⟩ ↦ Subtype.ext (hs.elim And.left
        fun ⟨_, hb⟩ ↦ absurd hb.symm (blow1_ne_blow0 hd hL).symm)⟩]; omega
    · rw [oddCycleBlowup_degree_of_ne hd hL hx0 hx1, Fintype.card_eq_zero_iff.mpr
        ⟨fun ⟨_, hs⟩ ↦ hs.elim (hx1 ∘ And.right) (hx0 ∘ And.right)⟩, add_zero]
private lemma combGraph_card_neighborSet_port (q : Fin k × Bool)
    [Fintype ((combGraph hd hk hL hm).neighborSet (combPort hk m q))] :
    Fintype.card ((combGraph hd hk hL hm).neighborSet (combPort hk m q)) = 2 * d - 1 := by
  rw [combGraph_card_neighborSet_inl hd hk hL hm (portGad hk m q), ite_eq_right_iff.mpr
    fun h ↦ absurd h (not_or.mpr ⟨portGad_ne_gadR1 hk m q, portGad_ne_gadL2 hk m q⟩), add_zero]
  rcases q with ⟨p, _ | _⟩; · exact gadGraph_degree_leftEnd (hm _)
  · by_cases hp : p = ⟨0, hk⟩
    exacts [by subst hp; rw [portGad_true_zero]; exact gadGraph_degree_rightEnd (hm none),
      by rw [portGad_true_of_ne hk m hp]; exact gadGraph_degree_rightEnd (hm (some p))]
private lemma combGraph_card_neighborSet_other {u : CombVert d k L_cyc m}
    (hu : ∀ q, combPort hk m q ≠ u) [Fintype ((combGraph hd hk hL hm).neighborSet u)] :
    Fintype.card ((combGraph hd hk hL hm).neighborSet u) = 2 * d := by
  rcases nonPort_cases hk hu with rfl | rfl | ⟨g, l, j, rfl⟩ | ⟨x, rfl⟩
  · rw [combGraph_card_neighborSet_inl hd hk hL hm (gadR1 hk m),
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, gadGraph_degree_rightEnd (hm _)]; omega
  · rw [combGraph_card_neighborSet_inl hd hk hL hm (gadL2 m),
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, gadGraph_degree_leftEnd (hm _)]; omega
  · rw [combGraph_card_neighborSet_inl hd hk hL hm ⟨g, gadLayer l j⟩,
      ite_eq_right_iff.mpr fun h ↦ absurd rfl (gadLayer_ne_gadR1_or_L2 hk m l j h),
      gadGraph_degree_layer (by omega) (hm g) l j, add_zero]
  · exact combGraph_card_neighborSet_inr hd hk hL hm x

private def combHom {V : Type*} {G : SimpleGraph V} {x_c : V} (c_cyc : G.Walk x_c x_c)
    (hc_len : c_cyc.length = 2 * L_cyc + 1) {leftV rightV : Option (Fin k) → V}
    (w : ∀ g, G.Walk (leftV g) (rightV g)) (hw : ∀ g, (w g).length = 2 * m g + 1)
    (hvR1 : rightV (some ⟨0, hk⟩) = x_c) (hvL2 : leftV none = c_cyc.getVert 1) :
    combGraph hd hk hL hm →g G where
  toFun | Sum.inl ⟨g, z⟩ => gadHomOfWalk (hm g) (w g) (hw g) z
        | Sum.inr x => oddCycleBlowupHomOfWalk hd hL c_cyc hc_len x
  map_rel' := by
    have hcr {s : CombGad d k m} {x}
        (h : (s = gadR1 hk m ∧ x = blow1 hd) ∨ (s = gadL2 m ∧ x = blow0 hd)) :
        G.Adj (gadHomOfWalk (hm s.1) (w s.1) (hw s.1) s.2)
          (oddCycleBlowupHomOfWalk hd hL c_cyc hc_len x) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [gadHomOfWalk_right, oddCycleBlowupHomOfWalk_apply, hvR1,
          Nat.mod_eq_of_lt (by omega : 1 < 2 * L_cyc + 1)] using
          c_cyc.adj_getVert_succ (i := 0) (by omega)
      · simpa [gadHomOfWalk_left, oddCycleBlowupHomOfWalk_apply, hvL2] using
          (c_cyc.adj_getVert_succ (i := 0) (by omega)).symm
    rintro (⟨g₁, z₁⟩ | x) (⟨g₂, z₂⟩ | y) huv
    · obtain ⟨h', hz⟩ := huv; dsimp at h'; subst h'
      exact (gadHomOfWalk (hm g₁) (w g₁) (hw g₁)).map_rel hz
    exacts [hcr huv, (hcr huv).symm, (oddCycleBlowupHomOfWalk hd hL c_cyc hc_len).map_rel huv]

private lemma combPot_grad {ι : Type*} {M_n L₀ : ℕ} (hm_ge : ∀ g, max L₀ 1 ≤ m g)
    (valL valR : Option (Fin k) → ι → ℝ) (valM : ι → ℝ)
    (hvR1 : ∀ b, valR (some ⟨0, hk⟩) b = valM b) (hvL2 : ∀ b, valL none b = valM b)
    (hgrad : ∀ g b, |valR g b - valL g b| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ))
    (b : ι) {u v : CombVert d k L_cyc m} (huv : (combGraph hd hk hL hm).Adj u v) :
    |combPot m valL valR valM b v - combPot m valL valR valM b u| ≤ (M_n : ℝ) := by
  have hMn : (0 : ℝ) ≤ M_n := Nat.cast_nonneg _
  have hcr {s : CombGad d k m} {x} (h : (combGraph hd hk hL hm).Adj (Sum.inl s) (Sum.inr x)) :
      |valM b - combPot (L_cyc := L_cyc) m valL valR valM b (Sum.inl s)| ≤ M_n := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [combPot, gadLinearPotential_right, gadLinearPotential_left, hvR1 b, hvL2 b, hMn]
  rcases u with ⟨g₁, z₁⟩ | x <;> rcases v with ⟨g₂, z₂⟩ | y
  · obtain ⟨h', hz⟩ := huv; dsimp at h'; subst h'; dsimp only [combPot]
    refine (abs_gadLinearPotential_sub_le (hm g₁) (valL g₁ b) (valR g₁ b) hz).trans ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m g₁ : ℝ) + 1)]
    have : ((max L₀ 1 : ℕ) : ℝ) ≤ m g₁ := Nat.cast_le.mpr (hm_ge g₁)
    exact (hgrad g₁ b).trans (by nlinarith)
  exacts [hcr huv, by rw [abs_sub_comm]; exact hcr huv, by simp [combPot, hMn]]

end

end CombGraph

section SchreierConstruction

private def sigmaGadSchreier {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ) (lbl : Fin k → Fin d)
    (c : Fin d) (s₁ s₂ : CombGad d k m) : ℝ := if h : s₁.1 = s₂.1 then
  gadSchreierFlow d (m s₁.1) (s₁.1.elim (lbl ⟨0, hk⟩) lbl) c s₁.2 (h ▸ s₂.2) else 0
private lemma sigmaGadSchreier_self {d k : ℕ} (hk : 1 ≤ k) (m : Option (Fin k) → ℕ)
    (lbl : Fin k → Fin d) (c : Fin d) (g : Option (Fin k)) (z₁ z₂ : GadVert (2 * d) (m g)) :
    sigmaGadSchreier hk m lbl c ⟨g, z₁⟩ ⟨g, z₂⟩ =
      gadSchreierFlow d (m g) (g.elim (lbl ⟨0, hk⟩) lbl) c z₁ z₂ := by
  dsimp only [sigmaGadSchreier]; split_ifs with h; exacts [rfl, absurd rfl h]

private def combSchreierFlow {d k L_cyc : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L_cyc)
    (m : Option (Fin k) → ℕ) (lbl : Fin k → Fin d) (c : Fin d) :
    CombVert d k L_cyc m × CombVert d k L_cyc m → ℝ
  | (Sum.inl s₁, Sum.inl s₂) => sigmaGadSchreier hk m lbl c s₁ s₂
  | (Sum.inr x, Sum.inr y) => oddCycleBlowupSchreierFlow d L_cyc hd hL (lbl ⟨0, hk⟩) c x y
  | (Sum.inl s, Sum.inr x) => if c = lbl ⟨0, hk⟩ then if s = gadR1 hk m ∧ x = blow1 hd
      then 1 else if s = gadL2 m ∧ x = blow0 hd then -1 else 0 else 0
  | (Sum.inr x, Sum.inl s) => if c = lbl ⟨0, hk⟩ then if s = gadR1 hk m ∧ x = blow1 hd
      then -1 else if s = gadL2 m ∧ x = blow0 hd then 1 else 0 else 0

private lemma combSchreierFlow_antisymm {d k L_cyc : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L_cyc)
    (m : Option (Fin k) → ℕ) (lbl : Fin k → Fin d) (c : Fin d) (u v : CombVert d k L_cyc m) :
    combSchreierFlow hd hk hL m lbl c (v, u) = -combSchreierFlow hd hk hL m lbl c (u, v) := by
  rcases u with ⟨g₁, z₁⟩ | x <;> rcases v with ⟨g₂, z₂⟩ | y <;> dsimp only [combSchreierFlow]
  · by_cases h : g₁ = g₂
    · subst h; rw [sigmaGadSchreier_self, sigmaGadSchreier_self, gadSchreierFlow_antisymm]
    · dsimp only [sigmaGadSchreier]; split_ifs <;> simp_all [Ne.symm]
  exacts [by split_ifs <;> ring, by split_ifs <;> ring,
    oddCycleBlowupSchreierFlow_antisymm hd hL (lbl ⟨0, hk⟩) c x y]

private lemma combSchreierFlow_mem {d k L_cyc : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L_cyc)
    (m) (lbl) (c) (u v) : combSchreierFlow hd hk hL m lbl c (u, v) ∈ ({-1, 0, 1} : Set ℝ) := by
  rcases u with ⟨g₁, z₁⟩ | x <;> rcases v with ⟨g₂, z₂⟩ | y <;> dsimp only [combSchreierFlow]
  · dsimp only [sigmaGadSchreier]; split_ifs with h
    exacts [by subst h; exact gadSchreierFlow_mem_neg_one_zero_one d (m g₁) _ c z₁ z₂, by simp]
  exacts [by split_ifs <;> simp, by split_ifs <;> simp,
    oddCycleBlowupSchreierFlow_mem_neg_one_zero_one hd hL (lbl ⟨0, hk⟩) c x y]

section
variable {d k L_cyc : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L_cyc) {m : Option (Fin k) → ℕ}
  (hm : ∀ g, 1 ≤ m g) (lbl : Fin k → Fin d)

private lemma combSchreierFlow_eq_zero_of_not_adj (c : Fin d) {u v : CombVert d k L_cyc m}
    (hnot : ¬(combGraph hd hk hL hm).Adj u v) : combSchreierFlow hd hk hL m lbl c (u, v) = 0 := by
  have hlr {s : CombGad d k m} {x} (h : ¬(combGraph hd hk hL hm).Adj (Sum.inl s) (Sum.inr x)) :
      combSchreierFlow hd hk hL m lbl c (Sum.inl s, Sum.inr x) = 0 := by
    dsimp only [combSchreierFlow]; change ¬(_ ∨ _) at h; rw [not_or] at h; split_ifs <;> simp_all
  rcases u with ⟨g₁, z₁⟩ | x <;> rcases v with ⟨g₂, z₂⟩ | y
  · dsimp only [combSchreierFlow, sigmaGadSchreier]; split_ifs with h; exacts [by
      subst h; exact gadSchreierFlow_eq_zero_of_not_adj (hm g₁) _ c fun ha ↦ hnot ⟨rfl, ha⟩, rfl]
  exacts [hlr hnot, by rw [combSchreierFlow_antisymm, hlr (hnot ·.symm), neg_zero],
    oddCycleBlowupSchreierFlow_eq_zero_of_not_adj hd hL (lbl ⟨0, hk⟩) c hnot]

private lemma combSchreierFlow_disj {u v : CombVert d k L_cyc m}
    (hadj : (combGraph hd hk hL hm).Adj u v) :
    ∃! c : Fin d, combSchreierFlow hd hk hL m lbl c (u, v) ≠ 0 := by
  have hlr {s x} (h : (combGraph hd hk hL hm).Adj (Sum.inl s) (Sum.inr x)) :
      ∃! c : Fin d, combSchreierFlow hd hk hL m lbl c (Sum.inl s, Sum.inr x) ≠ 0 := by
    refine ⟨lbl ⟨0, hk⟩, ?_, fun c hc ↦ by_contra fun hc' ↦ by simp [combSchreierFlow, hc'] at hc⟩
    dsimp only [combSchreierFlow]; split_ifs with hc h1 h2
    exacts [one_ne_zero, by norm_num, (h.elim h1 h2).elim, (hc rfl).elim]
  rcases u with ⟨g₁, z₁⟩ | x <;> rcases v with ⟨g₂, z₂⟩ | y
  · obtain ⟨h', hz⟩ := hadj; dsimp at h'; subst h'; dsimp only [combSchreierFlow]
    simp only [sigmaGadSchreier_self]; exact gadSchreierFlow_existsUnique_ne_zero (hm g₁) _ hz
  · exact hlr hadj
  · obtain ⟨c₀, hc₀, hu⟩ := hlr hadj.symm
    exact ⟨c₀, by dsimp only; rw [combSchreierFlow_antisymm]; exact neg_ne_zero.mpr hc₀,
      fun c hc ↦ hu c fun h ↦ hc (by rw [combSchreierFlow_antisymm, h, neg_zero])⟩
  · exact oddCycleBlowupSchreierFlow_existsUnique_ne_zero hd hL (lbl ⟨0, hk⟩) hadj

private lemma combSchreierFlow_inl_unique (c) (s : CombGad d k m) {val : ℝ} (hval : val ≠ 0)
    (h1 : ¬(c = lbl ⟨0, hk⟩ ∧ s = gadR1 hk m ∧ val = 1))
    (h2 : ¬(c = lbl ⟨0, hk⟩ ∧ s = gadL2 m ∧ val = -1))
    (hgad : ∃! z', (gadGraph (2 * d) (m s.1) (hm s.1)).Adj s.2 z' ∧ gadSchreierFlow d (m s.1)
      (s.1.elim (lbl ⟨0, hk⟩) lbl) c s.2 z' = val) : ∃! v, (combGraph hd hk hL hm).Adj
      (Sum.inl s) v ∧ combSchreierFlow hd hk hL m lbl c (Sum.inl s, v) = val := by
  rcases s with ⟨g, z⟩; obtain ⟨z₀, ⟨hz₀, hf₀⟩, huz₀⟩ := hgad
  refine ⟨Sum.inl ⟨g, z₀⟩, ⟨⟨rfl, hz₀⟩, by simp [combSchreierFlow, sigmaGadSchreier_self, hf₀]⟩,
    fun | Sum.inl ⟨g', z'⟩, ⟨⟨h', hz'⟩, hfv⟩ => ?_ | Sum.inr x, ⟨_, hfv⟩ => ?_⟩
  · dsimp at h'; subst h'; simp only [combSchreierFlow, sigmaGadSchreier_self] at hfv
    exact congrArg (fun q ↦ (Sum.inl ⟨g, q⟩ : CombVert d k L_cyc m)) (huz₀ z' ⟨hz', hfv⟩)
  · exfalso; dsimp only [combSchreierFlow] at hfv; split_ifs at hfv with hc hb1 hb2
    exacts [h1 ⟨hc, hb1.1, hfv.symm⟩, h2 ⟨hc, hb2.1, hfv.symm⟩, hval hfv.symm, hval hfv.symm]

private lemma combSchreierFlow_inr_unique (c : Fin d) (x : Fin (2 * L_cyc + 1) × Fin d) {val : ℝ}
    (hval : val = 1 ∨ val = -1) : ∃! v : CombVert d k L_cyc m,
      (combGraph hd hk hL hm).Adj (Sum.inr x) v ∧
        combSchreierFlow hd hk hL m lbl c (Sum.inr x, v) = val := by
  have h10 := blow1_ne_blow0 (L_cyc := L_cyc) hd hL
  have hnz : val ≠ 0 := by rcases hval with rfl | rfl <;> norm_num
  by_cases hb1 : c = lbl ⟨0, hk⟩ ∧ x = blow1 hd ∧ val = -1
  · rcases hb1 with ⟨rfl, rfl, rfl⟩
    refine ⟨Sum.inl (gadR1 hk m), ⟨Or.inl ⟨rfl, rfl⟩, by simp [combSchreierFlow]⟩, fun
      | Sum.inl s, ⟨hv, _⟩ => congrArg Sum.inl (hv.elim And.left fun ⟨_, hb⟩ ↦ absurd hb h10)
      | Sum.inr y, ⟨_, hfv⟩ =>
          absurd hfv (oddCycleBlowupSchreierFlow_one_zero_in_ne_neg_one hd hL _ y)⟩
  · by_cases hb0 : c = lbl ⟨0, hk⟩ ∧ x = blow0 hd ∧ val = 1
    · rcases hb0 with ⟨rfl, rfl, rfl⟩
      refine ⟨Sum.inl (gadL2 m), ⟨Or.inr ⟨rfl, rfl⟩, by simp [combSchreierFlow]⟩, fun
        | Sum.inl s, ⟨hv, _⟩ => congrArg Sum.inl
            (hv.elim (fun ⟨_, hb⟩ ↦ absurd hb h10.symm) And.left)
        | Sum.inr y, ⟨_, hfv⟩ =>
            absurd hfv (oddCycleBlowupSchreierFlow_zero_zero_out_ne_one hd hL _ y)⟩
    · obtain ⟨y₀, ⟨hy₀, hf₀⟩, huy₀⟩ := hval.elim
        (fun h ↦ h ▸ oddCycleBlowupSchreierFlow_out_unique hd hL _ _ fun a b ↦ hb0 ⟨b, a, h⟩)
        (fun h ↦ h ▸ oddCycleBlowupSchreierFlow_in_unique hd hL _ _ fun a b ↦ hb1 ⟨b, a, h⟩)
      refine ⟨Sum.inr y₀, ⟨hy₀, hf₀⟩, fun
        | Sum.inl s, ⟨_, hfv⟩ => by
            exfalso; dsimp [combSchreierFlow] at hfv; split_ifs at hfv <;> simp_all [eq_comm]
        | Sum.inr y, ⟨hv, hfv⟩ => congrArg Sum.inr (huy₀ y ⟨hv, hfv⟩)⟩

private lemma combSchreierFlow_other_unique (c : Fin d) {u : CombVert d k L_cyc m}
    (hu : ∀ q, combPort hk m q ≠ u) {val : ℝ} (hval : val = 1 ∨ val = -1) :
    ∃! v : CombVert d k L_cyc m, (combGraph hd hk hL hm).Adj u v ∧
      combSchreierFlow hd hk hL m lbl c (u, v) = val := by
  have hnz : val ≠ 0 := by rcases hval with rfl | rfl <;> norm_num
  have hbr {s₀ : CombGad d k m} {x₀ v₀}
      (ha : (combGraph hd hk hL hm).Adj (Sum.inl s₀) (Sum.inr x₀))
      (hf : combSchreierFlow hd hk hL m lbl (lbl ⟨0, hk⟩) (Sum.inl s₀, Sum.inr x₀) = v₀)
      (hx : ∀ x, (combGraph hd hk hL hm).Adj (Sum.inl s₀) (Sum.inr x) → x = x₀)
      (hz : ∀ z', gadSchreierFlow d (m s₀.1) (s₀.1.elim (lbl ⟨0, hk⟩) lbl)
        (lbl ⟨0, hk⟩) s₀.2 z' ≠ v₀) : ∃! v, (combGraph hd hk hL hm).Adj (Sum.inl s₀) v ∧
        combSchreierFlow hd hk hL m lbl (lbl ⟨0, hk⟩) (Sum.inl s₀, v) = v₀ :=
    ⟨Sum.inr x₀, ⟨ha, hf⟩, fun
      | Sum.inl ⟨_, _⟩, ⟨⟨h', _⟩, hf'⟩ => by
          dsimp at h'; subst h'
          exact absurd (by simpa [combSchreierFlow, sigmaGadSchreier] using hf') (hz _)
      | Sum.inr x, ⟨hv, _⟩ => congrArg Sum.inr (hx x hv)⟩
  rcases nonPort_cases hk hu with rfl | rfl | ⟨g, l, j, rfl⟩ | ⟨x, rfl⟩
  · by_cases hcv : c = lbl ⟨0, hk⟩ ∧ val = 1
    · rcases hcv with ⟨rfl, rfl⟩; exact hbr (Or.inl ⟨rfl, rfl⟩) (by simp [combSchreierFlow])
        (fun x h ↦ h.elim And.right fun ⟨hb, _⟩ ↦ absurd hb (gadR1_ne_gadL2 hk m))
        (gadSchreierFlow_right_out_eq_zero (hm _) _)
    · exact combSchreierFlow_inl_unique hd hk hL hm lbl c (gadR1 hk m) hnz
        (fun ⟨hc, _, hv⟩ ↦ hcv ⟨hc, hv⟩) (fun ⟨_, h, _⟩ ↦ gadR1_ne_gadL2 hk m h)
        (hval.elim (fun h ↦ h ▸ gadSchreierFlow_right_out_unique (hm _) fun hc ↦ hcv ⟨hc, h⟩)
          (fun h ↦ h ▸ gadSchreierFlow_right_in_unique (hm _) _ c))
  · by_cases hcv : c = lbl ⟨0, hk⟩ ∧ val = -1
    · rcases hcv with ⟨rfl, rfl⟩; exact hbr (Or.inr ⟨rfl, rfl⟩) (by simp [combSchreierFlow])
        (fun x h ↦ h.elim (fun ⟨hb, _⟩ ↦ absurd hb (gadR1_ne_gadL2 hk m).symm) And.right)
        (gadSchreierFlow_left_in_eq_zero (hm _) _)
    · exact combSchreierFlow_inl_unique hd hk hL hm lbl c (gadL2 m) hnz
        (fun ⟨_, h, _⟩ ↦ gadR1_ne_gadL2 hk m h.symm) (fun ⟨hc, _, hv⟩ ↦ hcv ⟨hc, hv⟩)
        (hval.elim (fun h ↦ h ▸ gadSchreierFlow_left_out_unique (hm _) _ c)
          (fun h ↦ h ▸ gadSchreierFlow_left_in_unique (hm _) fun hc ↦ hcv ⟨hc, h⟩))
  · exact combSchreierFlow_inl_unique hd hk hL hm lbl c ⟨g, gadLayer l j⟩ hnz
      (fun ⟨_, h, _⟩ ↦ gadLayer_ne_gadR1_or_L2 hk m l j (Or.inl rfl) h)
      (fun ⟨_, h, _⟩ ↦ gadLayer_ne_gadR1_or_L2 hk m l j (Or.inr rfl) h)
      (hval.elim (fun h ↦ h ▸ gadSchreierFlow_layer_out_unique hd (hm g) _ c l j)
        (fun h ↦ h ▸ gadSchreierFlow_layer_in_unique hd (hm g) _ c l j))
  · exact combSchreierFlow_inr_unique hd hk hL hm lbl c x hval

private lemma combSchreierFlow_port_unique (q : Fin k × Bool) (c : Fin d) {val : ℝ}
    (hval : val = 1 ∨ val = -1) (hne : c = lbl q.1 → val = if q.2 then -1 else 1) :
    ∃! v : CombVert d k L_cyc m, (combGraph hd hk hL hm).Adj (combPort hk m q) v ∧
      combSchreierFlow hd hk hL m lbl c (combPort hk m q, v) = val := by
  have hwrap {g z} (hq : portGad hk m q = ⟨g, z⟩)
      (hgad : ∃! z', (gadGraph (2 * d) (m g) (hm g)).Adj z z' ∧ gadSchreierFlow d (m g)
        (g.elim (lbl ⟨0, hk⟩) lbl) c z z' = val) : ∃! v, (combGraph hd hk hL hm).Adj
        (combPort hk m q) v ∧ combSchreierFlow hd hk hL m lbl c (combPort hk m q, v) = val := by
    dsimp only [combPort]; rw [hq]; exact combSchreierFlow_inl_unique hd hk hL hm lbl c ⟨g, z⟩
      (by rcases hval with rfl | rfl <;> norm_num) (fun ⟨_, h, _⟩ ↦ portGad_ne_gadR1 hk m q
        (hq.trans h)) (fun ⟨_, h, _⟩ ↦ portGad_ne_gadL2 hk m q (hq.trans h)) hgad
  rcases q with ⟨p, _ | _⟩
  · exact hwrap rfl (hval.elim (fun h ↦ h ▸ gadSchreierFlow_left_out_unique (hm _) _ c)
      (fun h ↦ h ▸ gadSchreierFlow_left_in_unique (hm _)
        fun hc ↦ by have := hne hc; simp only [Bool.false_eq_true, ↓reduceIte] at this; linarith))
  · have hrt {g} (hg : g.elim (lbl ⟨0, hk⟩) lbl = lbl p)
        (hq : portGad (d := d) hk m (p, true) = ⟨g, gadRight (2 * d) (m g)⟩) := hwrap hq
      (hval.elim (fun h ↦ h ▸ gadSchreierFlow_right_out_unique (hm g)
          fun hc ↦ by have := hne (hc.trans hg); simp only [↓reduceIte] at this; linarith)
        (fun h ↦ h ▸ gadSchreierFlow_right_in_unique (hm g) _ c))
    by_cases hp : p = ⟨0, hk⟩; exacts [by subst hp; exact hrt rfl (portGad_true_zero hk m),
      hrt rfl (portGad_true_of_ne hk m hp)]

include hm in
private lemma combSchreierFlow_port_forbid (q : Fin k × Bool) (v : CombVert d k L_cyc m) :
    combSchreierFlow hd hk hL m lbl (lbl q.1) (combPort hk m q, v) ≠ if q.2 then 1 else -1 := by
  intro hfv; rcases v with ⟨g', z'⟩ | x
  · have hinl {g z val} (hq : portGad hk m q = ⟨g, z⟩) (hnz : val ≠ 0)
        (hno : ∀ z', gadSchreierFlow d (m g) (g.elim (lbl ⟨0, hk⟩) lbl) (lbl q.1) z z' ≠ val)
        (h : combSchreierFlow hd hk hL m lbl (lbl q.1)
          (combPort hk m q, Sum.inl ⟨g', z'⟩) = val) : False := by
      dsimp only [combPort, combSchreierFlow, sigmaGadSchreier] at h; rw [hq] at h; dsimp at h
      split_ifs at h with heq; exacts [by subst heq; exact hno _ h, hnz h.symm]
    rcases q with ⟨p, _ | _⟩
    · exact hinl rfl (by norm_num) (gadSchreierFlow_left_in_eq_zero (hm _) _) (by simpa using hfv)
    · by_cases hp : p = ⟨0, hk⟩
      · subst hp; exact hinl (portGad_true_zero hk m) one_ne_zero
          (gadSchreierFlow_right_out_eq_zero (hm none) _) (by simpa using hfv)
      · exact hinl (portGad_true_of_ne hk m hp) one_ne_zero
          (gadSchreierFlow_right_out_eq_zero (hm (some p)) _) (by simpa using hfv)
  · rcases q with ⟨p, _ | _⟩ <;>
      simp only [combSchreierFlow, ↓reduceIte, Bool.false_eq_true] at hfv <;>
      split_ifs at hfv with hc h1 h2 <;>
      first | exact portGad_ne_gadR1 hk m _ h1.1
            | exact portGad_ne_gadL2 hk m _ h2.1 | norm_num at hfv

end

end SchreierConstruction

section MainTheorems

/-- Existence of a `2d`-regular combinatorial boundary surgery piece carrying a `d`-label
Schreier decoration matching `α` at all stubs in `A`. -/
theorem exists_schreierSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ} {K M_n D_n d L₀ : ℕ}
    (lo hi : ℝ) (hd : 2 ≤ d) (_hdeg : ∀ u, G.degree u = 2 * d) (hconn : G.Connected)
    (hnb : ¬ IsBipartiteGraph G) (A : Finset (CopyStub G β K M_n D_n))
    {α : Fin d → V × V → ℝ} (_hα_anti : ∀ c u v, G.Adj u v → α c (v, u) = -α c (u, v))
    (hα_mem : ∀ c u v, G.Adj u v → α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (hα_sum : ∀ c, ∑ s ∈ A, α c (s.1.1.1, s.1.2) = 0)
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ)
    (hpot_range : ∀ s ∈ A, ∀ b, potTarget s.1.1 b ∈ Set.Icc lo hi)
    (hpot_grad : ∀ s₁ ∈ A, ∀ s₂ ∈ A, ∀ b,
      |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ)) :
    Nonempty (SchreierSurgeryPiece G β K M_n D_n d L₀ lo hi A α potTarget) := by
  classical
  by_cases hAne : A.Nonempty
  · let αs (c : Fin d) (s : CopyStub G β K M_n D_n) : ℝ := α c (s.1.1.1, s.1.2)
    let posF (c) := A.filter fun s ↦ αs c s = 1; let negF (c) := A.filter fun s ↦ αs c s = -1
    have hdisj_pn (c) : Disjoint (posF c) (negF c) := Finset.disjoint_left.mpr fun s h1 h2 ↦
      by simp only [posF, negF, Finset.mem_filter] at h1 h2; linarith
    have hcard_eq (c : Fin d) : (posF c).card = (negF c).card := by
      have hsub := (hα_sum c).symm.trans <| Finset.sum_congr rfl fun s _ ↦ show αs c s =
          (if αs c s = 1 then 1 else 0) - (if αs c s = -1 then 1 else 0) by
        rcases mem_three_iff (hα_mem c _ _ (isCopyStub_iff.mp s.2).1) with h | h | h <;>
          (simp only [αs, h]; norm_num)
      simp only [Finset.sum_sub_distrib, Finset.sum_boole] at hsub
      exact Nat.cast_injective (by linarith : ((posF c).card : ℝ) = (negF c).card)
    have hdisj_c (c₁ c₂) (hc : c₁ ≠ c₂) : Disjoint (posF c₁ ∪ negF c₁) (posF c₂ ∪ negF c₂) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by
        obtain ⟨_, _, hc₀⟩ := hα_disj s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1
        simp only [posF, negF, Finset.mem_union, Finset.mem_filter] at h1 h2
        exact hc ((hc₀ c₁ (by rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)).trans
          (hc₀ c₂ (by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)).symm)
    have hunion : Finset.univ.biUnion (fun c : Fin d ↦ posF c ∪ negF c) = A := by
      ext s; simp only [posF, negF, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim And.left And.left, fun hs ↦ ?_⟩
      obtain ⟨c₀, hc₀, _⟩ := hα_disj s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1
      rcases mem_three_iff (hα_mem c₀ s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1) with h | h | h
      exacts [⟨c₀, Or.inr ⟨hs, h⟩⟩, absurd h hc₀, ⟨c₀, Or.inl ⟨hs, h⟩⟩]
    let P := Σ c : Fin d, Fin (posF c).card; let k := Fintype.card P
    have hA_card : A.card = 2 * k := by
      have h := (Finset.card_biUnion fun c₁ _ c₂ _ ↦ hdisj_c c₁ c₂).symm.trans <|
        congrArg Finset.card hunion
      simp_rw [Finset.card_union_of_disjoint (hdisj_pn _), ← hcard_eq, ← two_mul,
        ← Finset.mul_sum] at h; simpa [k, P] using h.symm
    have hk : 1 ≤ k := by have := hAne.card_pos; omega
    let toStub : P × Bool → ↥A
      | (⟨c, i⟩, false) => ⟨_, (Finset.mem_filter.mp ((posF c).equivFin.symm i).2).1⟩
      | (⟨c, i⟩, true) =>
          ⟨_, (Finset.mem_filter.mp ((negF c).equivFin.symm (finCongr (hcard_eq c) i)).2).1⟩
    have hstub_val (c i b) : αs c (toStub (⟨c, i⟩, b)).1 = if b then -1 else 1 := by
      cases b; exacts [(Finset.mem_filter.mp ((posF c).equivFin.symm i).2).2,
        (Finset.mem_filter.mp ((negF c).equivFin.symm (finCongr (hcard_eq c) i)).2).2]
    have hto_inj : Function.Injective toStub := by
      rintro ⟨⟨c₁, i₁⟩, b₁⟩ ⟨⟨c₂, i₂⟩, b₂⟩ h
      have hnz (c' i' b') : αs c' (toStub (⟨c', i'⟩, b')).1 ≠ 0 := by
        rw [hstub_val]; cases b' <;> norm_num
      obtain ⟨_, _, hc₀⟩ := hα_disj _ _ (isCopyStub_iff.mp (toStub (⟨c₁, i₁⟩, b₁)).1.2).1
      obtain rfl : c₁ = c₂ :=
        (hc₀ c₁ (hnz c₁ i₁ b₁)).trans (hc₀ c₂ (by rw [h]; exact hnz c₂ i₂ b₂)).symm
      have h1 := hstub_val c₁ i₁ b₁; rw [h, hstub_val c₁ i₂ b₂] at h1
      cases b₁ <;> cases b₂ <;> norm_num at h1
      exacts [congrArg (fun i ↦ ((⟨c₁, i⟩ : P), false)) ((posF c₁).equivFin.symm.injective
          (Subtype.ext (congrArg (·.1) h))), congrArg (fun i ↦ ((⟨c₁, i⟩ : P), true))
          ((finCongr (hcard_eq c₁)).injective ((negF c₁).equivFin.symm.injective
            (Subtype.ext (congrArg (·.1) h))))]
    let e : Fin k × Bool ≃ ↥A := ((Fintype.equivFin P).symm.prodCongr (Equiv.refl Bool)).trans
      (Equiv.ofBijective toStub ((Fintype.bijective_iff_injective_and_card toStub).mpr
        ⟨hto_inj, by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hA_card]; ring⟩))
    let lbl : Fin k → Fin d := fun p ↦ ((Fintype.equivFin P).symm p).1
    have he_val (p : Fin k) (b : Bool) (c : Fin d) :
        αs c (e (p, b)).1 = if c = lbl p then (if b then -1 else 1) else 0 := by
      set q := (Fintype.equivFin P).symm p
      have h1 : αs q.1 (toStub (q, b)).1 = if b then -1 else 1 := hstub_val q.1 q.2 b
      change αs c (toStub (q, b)).1 = _; by_cases hc : c = lbl p
      · simp only [hc, ↓reduceIte]; exact h1
      · simp only [hc, ↓reduceIte]; by_contra hne
        obtain ⟨_, _, hc₀⟩ := hα_disj _ _ (isCopyStub_iff.mp (toStub (q, b)).1.2).1
        have h2 : αs q.1 (toStub (q, b)).1 ≠ 0 := by rw [h1]; cases b <;> norm_num
        exact hc ((hc₀ c hne).trans (hc₀ q.1 h2).symm)
    obtain ⟨x_c, c_cyc, ⟨L_cyc, hc_len⟩, hL_le⟩ := exists_oddCycle_length_le hnb
    have hL_cyc : 1 ≤ L_cyc := by_contra fun h0 ↦ G.loopless.irrefl x_c <| by
      simpa [show (1 : ℕ) = c_cyc.length by omega] using
        c_cyc.adj_getVert_succ (i := 0) (by omega)
    let leftV : Option (Fin k) → V | some p => (e (p, false)).1.1.2 | none => c_cyc.getVert 1
    let rightV : Option (Fin k) → V
      | some p => if p = ⟨0, hk⟩ then x_c else (e (p, true)).1.1.2
      | none => (e (⟨0, hk⟩, true)).1.1.2
    choose m w hm_ge hm_le hw using
      fun g : Option (Fin k) ↦ exists_oddWalk_boundedLen hconn hnb L₀ (leftV g) (rightV g)
    have hm : ∀ g, 1 ≤ m g := fun g ↦ (le_max_right L₀ 1).trans (hm_ge g)
    let valM : ι → ℝ := fun b ↦
      (potTarget (e (⟨0, hk⟩, false)).1.1.1 b + potTarget (e (⟨0, hk⟩, true)).1.1.1 b) / 2
    let valL : Option (Fin k) → ι → ℝ
      | some p => fun b ↦ potTarget (e (p, false)).1.1.1 b | none => valM
    let valR : Option (Fin k) → ι → ℝ
      | some p => if p = ⟨0, hk⟩ then valM else fun b ↦ potTarget (e (p, true)).1.1.1 b
      | none => fun b ↦ potTarget (e (⟨0, hk⟩, true)).1.1.1 b
    have hM_range (b) : valM b ∈ Set.Icc lo hi := by
      have ⟨a1, a2⟩ := hpot_range _ (e (⟨0, hk⟩, false)).2 b
      have ⟨b1, b2⟩ := hpot_range _ (e (⟨0, hk⟩, true)).2 b
      constructor <;> dsimp only [valM] <;> linarith
    have hLR_range : ∀ g b, valL g b ∈ Set.Icc lo hi ∧ valR g b ∈ Set.Icc lo hi
      | none, b => ⟨hM_range b, hpot_range _ (e (⟨0, hk⟩, true)).2 b⟩
      | some p, b => ⟨hpot_range _ (e (p, false)).2 b, by
          dsimp only [valR]; split_ifs; exacts [hM_range b, hpot_range _ (e (p, true)).2 b]⟩
    have hgrad (g b) : |valR g b - valL g b| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ) := by
      have h0 := hpot_grad _ (e (⟨0, hk⟩, false)).2 _ (e (⟨0, hk⟩, true)).2 b
      have hh {x y : ℝ} (hxy : |y - x| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ)) :
          |(y - x) / 2| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ) :=
        by rw [abs_div, abs_two]; exact (div_le_self (abs_nonneg _) (by norm_num)).trans hxy
      rcases g with _ | p; · convert hh h0 using 2; simp [valL, valR, valM]; ring
      · dsimp only [valR, valL]; split_ifs with hp
        exacts [by subst hp; convert hh h0 using 2; simp [valM]; ring,
          hpot_grad _ (e (p, false)).2 _ (e (p, true)).2 b]
    let Vert : Type (max u₁ u₂) := ULift.{max u₁ u₂} (CombVert d k L_cyc m)
    let baseG := combGraph hd hk hL_cyc hm
    let graph : SimpleGraph Vert := SimpleGraph.comap ULift.down baseG
    let port : ↥A → Vert := fun s ↦ ULift.up (combPort hk m (e.symm s))
    let homCore := combHom hd hk hL_cyc hm c_cyc hc_len w hw (by simp [rightV]) rfl
    let potCore := combPot (d := d) (L_cyc := L_cyc) m valL valR valM
    let flowCore := combSchreierFlow hd hk hL_cyc m lbl
    have hdegN (u : Vert) : graph.degree u = Fintype.card (baseG.neighborSet u.down) :=
      (SimpleGraph.card_neighborSet_eq_degree _ _).symm.trans
        (Fintype.card_congr (Equiv.subtypeEquiv Equiv.ulift fun _ ↦ Iff.rfl))
    have huniq (c u val) :
        (∃! v' : CombVert d k L_cyc m, baseG.Adj u.down v' ∧ flowCore c (u.down, v') = val) →
        ∃! v : Vert, graph.Adj u v ∧ flowCore c (u.down, v.down) = val :=
      fun ⟨v', hv', huv'⟩ ↦ ⟨⟨v'⟩, hv', fun v hv ↦ ULift.ext (huv' v.down hv)⟩
    have hport_pn (b : Bool) (c) (s : ↥A) (hs : αs c s.1 = if b then -1 else 1) :
        (∃! v : Vert, graph.Adj (port s) v ∧ flowCore c ((port s).down, v.down) =
          (if b then -1 else 1)) ∧ ∀ v : Vert, flowCore c ((port s).down, v.down) ≠
          (if b then 1 else -1) := by
      obtain ⟨⟨p, b'⟩, rfl⟩ := e.surjective s
      have hb' : b' = b ∧ c = lbl p := by
        rw [he_val p b' c] at hs; cases b <;> cases b' <;> by_cases hc : c = lbl p <;>
          simp [hc] at hs <;> norm_num at hs; exacts [⟨rfl, hc⟩, ⟨rfl, hc⟩]
      rcases hb' with ⟨rfl, rfl⟩; exact ⟨huniq _ _ _ (by
          simpa [port] using combSchreierFlow_port_unique hd hk hL_cyc hm lbl (p, b') (lbl p)
            (by cases b' <;> simp) fun _ ↦ rfl),
        fun v ↦ by simpa [port] using combSchreierFlow_port_forbid hd hk hL_cyc hm lbl _ v.down⟩
    have hport_zero (c) (s : ↥A) (hs : αs c s.1 = 0) :
        (∃! v : Vert, graph.Adj (port s) v ∧ flowCore c ((port s).down, v.down) = 1) ∧
        (∃! v : Vert, graph.Adj (port s) v ∧ flowCore c ((port s).down, v.down) = -1) := by
      obtain ⟨⟨p, b⟩, rfl⟩ := e.surjective s; have hne : c ≠ lbl p := fun heq ↦ by
        rw [he_val p b c] at hs; simp only [heq, ↓reduceIte] at hs; cases b <;> norm_num at hs
      have hu (v) (hv) := huniq c (port (e (p, b))) v <| by
        simpa [port] using
          combSchreierFlow_port_unique hd hk hL_cyc hm lbl (p, b) c hv (absurd · hne)
      exact ⟨hu 1 (Or.inl rfl), hu (-1) (Or.inr rfl)⟩
    have hother (val) (hval : val = 1 ∨ val = -1) (c u) (hu : ∀ s, port s ≠ u) :=
      huniq c u val (combSchreierFlow_other_unique hd hk hL_cyc hm lbl c
        (fun q hq ↦ hu (e q) (ULift.ext (by simp [port, hq]))) hval)
    let flowFn (c : Fin d) (p : Vert × Vert) : ℝ := flowCore c (p.1.down, p.2.down)
    have hflow_mem (c) (x y : Vert) := combSchreierFlow_mem hd hk hL_cyc m lbl c x.down y.down
    have hflow_zero (c) {x y : Vert} (h : ¬graph.Adj x y) :=
      combSchreierFlow_eq_zero_of_not_adj hd hk hL_cyc hm lbl c h
    refine ⟨{
      Vert := Vert, fintypeVert := inferInstance, decEqVert := Classical.decEq Vert,
      graph := graph, decRelGraph := uliftGraphDecRel baseG, port := port,
      port_inj := fun _ _ h ↦
        e.symm.injective (portGad_inj hk m (Sum.inl.inj (congrArg ULift.down h))),
      deg_port := fun s ↦ by
        convert (hdegN (port s)).trans (combGraph_card_neighborSet_port hd hk hL_cyc hm _),
      deg_other := fun u hu ↦ by convert (hdegN u).trans (combGraph_card_neighborSet_other hd hk
        hL_cyc hm fun q hq ↦ hu (e q) (ULift.ext (by simp [port, hq]))),
      reach_port := by
        let liftHom : baseG →g graph := ⟨fun x ↦ ULift.up x, fun h ↦ h⟩
        let gadHom (g : Option (Fin k)) :
            gadGraph (2 * d) (m g) (hm g) →g baseG := ⟨fun z ↦ Sum.inl ⟨g, z⟩, fun h ↦ ⟨rfl, h⟩⟩
        have hbase : ∀ u' : CombVert d k L_cyc m, ∃ q : Fin k × Bool,
            baseG.Reachable (combPort hk m q) u' := by
          rintro (⟨g, z⟩ | x)
          · rcases g with _ | p
            · obtain ⟨w⟩ := gadGraph_connected (by omega : 2 ≤ 2 * d) (hm none)
                (gadRight (2 * d) (m none)) z
              refine ⟨(⟨0, hk⟩, true), ?_⟩
              simpa [combPort, portGad_true_zero] using ⟨w.map (gadHom none)⟩
            · obtain ⟨w⟩ := gadGraph_connected (by omega : 2 ≤ 2 * d) (hm (some p))
                (gadLeft (2 * d) (m (some p))) z
              exact ⟨(p, false), ⟨w.map (gadHom (some p))⟩⟩
          · obtain ⟨w₁⟩ := gadGraph_connected (by omega : 2 ≤ 2 * d) (hm (some ⟨0, hk⟩))
              (gadLeft (2 * d) (m (some ⟨0, hk⟩))) (gadRight (2 * d) (m (some ⟨0, hk⟩)))
            have h1 : baseG.Reachable (combPort hk m (⟨0, hk⟩, false)) (Sum.inl (gadR1 hk m)) :=
              ⟨w₁.map (gadHom (some ⟨0, hk⟩))⟩
            have h2 : baseG.Adj (Sum.inl (gadR1 hk m)) (Sum.inr (blow1 hd)) := Or.inl ⟨rfl, rfl⟩
            obtain ⟨w₃⟩ := oddCycleBlowup_connected hd hL_cyc (blow1 hd) x
            let blowHom : oddCycleBlowup d L_cyc hd hL_cyc →g baseG :=
              ⟨fun y ↦ Sum.inr y, fun h ↦ h⟩
            exact ⟨(⟨0, hk⟩, false), (h1.trans h2.reachable).trans ⟨w₃.map blowHom⟩⟩
        intro u
        obtain ⟨q, ⟨wq⟩⟩ := hbase u.down
        exact ⟨e q, by simpa [port] using ⟨wq.map liftHom⟩⟩,
      hom := ⟨fun u ↦ homCore u.down, fun {u v} h ↦ homCore.map_rel h⟩,
      hom_port := fun s ↦ by
        obtain ⟨⟨p, _ | _⟩, rfl⟩ := e.surjective s
        · simp [port, homCore, combHom, combPort, portGad, gadHomOfWalk_left, leftV]
        · by_cases hp : p = ⟨0, hk⟩ <;>
            simp [port, homCore, combHom, combPort, portGad, hp, gadHomOfWalk_right, rightV],
      flow := flowFn, flow_eq_zero_of_not_adj := fun c _ _ h ↦ hflow_zero c h,
      flow_antisymm := fun c u v ↦ combSchreierFlow_antisymm hd hk hL_cyc m lbl c u.down v.down,
      flow_mem := hflow_mem, flow_disj := fun u v h ↦ combSchreierFlow_disj hd hk hL_cyc hm lbl h,
      flow_port_sum := fun c s ↦ by
        have hf {b : Bool} (h : αs c s.1 = if b then -1 else 1) :
            finiteVertexSum graph (flowFn c) (port s) = αs c s.1 := by
          have hp := hport_pn b c s h; rw [h]
          refine flow_sum_val_of_unique _ (hflow_mem c) (hflow_zero c) (by cases b <;> simp)
            hp.1 fun v hv ↦ hp.2 v (by dsimp only [flowFn] at hv; rw [hv]; cases b <;> norm_num)
        rcases mem_three_iff (hα_mem c _ _ (isCopyStub_iff.mp s.1.2).1) with h | h | h
        exacts [hf (b := true) h, h.symm ▸ flow_sum_zero_of_unique _ (hflow_mem c) (hflow_zero c)
          (hport_zero c s h).1 (hport_zero c s h).2, hf (b := false) h],
      flow_other_sum := fun c u hu ↦ flow_sum_zero_of_unique (flowFn c) (hflow_mem c)
        (hflow_zero c) (hother 1 (Or.inl rfl) c u hu) (hother (-1) (Or.inr rfl) c u hu),
      flow_other_unique_pos := hother 1 (Or.inl rfl),
      flow_other_unique_neg := hother (-1) (Or.inr rfl), flow_port_pos_case := hport_pn false,
      flow_port_neg_case := hport_pn true, flow_port_zero_case := hport_zero,
      pot := fun b u ↦ potCore b u.down,
      pot_range := fun b u ↦ combPot_range m valL valR valM hLR_range hM_range b u.down,
      pot_port := fun b s ↦ by
        obtain ⟨⟨p, _ | _⟩, rfl⟩ := e.surjective s
        · simp [port, potCore, combPot, combPort, portGad, gadLinearPotential_left, valL]
        · by_cases hp : p = ⟨0, hk⟩ <;>
            simp [port, potCore, combPot, combPort, portGad, hp, gadLinearPotential_right, valR],
      pot_grad := fun b u v huv ↦ combPot_grad hd hk hL_cyc hm hm_ge valL valR valM
        (by simp [valR]) (fun _ ↦ rfl) hgrad b huv,
      card_le := by
        rw [Fintype.card_ulift]; exact combVert_card_le hk m hA_card (hc_len ▸ hL_le) hm_le,
      not_bipartite := fun _ ↦ not_isBipartiteGraph_of_oddWalk ((oddCycleBlowupCycle hd
          hL_cyc).map ⟨fun x ↦ ⟨Sum.inr x⟩, fun h ↦ h⟩)
        ⟨L_cyc, by rw [SimpleGraph.Walk.length_map, oddCycleBlowupCycle_length]⟩ }⟩
  · let b (s : ↥A) : False := hAne ⟨s.1, s.2⟩
    exact ⟨{
      Vert := PEmpty.{max u₁ u₂ + 1}, graph := ⊥, decRelGraph := fun _ _ ↦ inferInstance,
      port := fun s ↦ (b s).elim, port_inj := fun s ↦ (b s).elim, deg_port := fun s ↦ (b s).elim,
      deg_other := fun u ↦ u.elim, reach_port := fun u ↦ u.elim,
      hom := ⟨PEmpty.elim, fun {u} _ ↦ u.elim⟩,
      hom_port := fun s ↦ (b s).elim, flow := fun _ _ ↦ 0, flow_antisymm := fun _ u ↦ u.elim,
      flow_mem := fun _ u ↦ u.elim, flow_eq_zero_of_not_adj := fun _ u ↦ u.elim,
      flow_disj := fun u ↦ u.elim, flow_port_sum := fun _ s ↦ (b s).elim,
      flow_other_sum := fun _ u ↦ u.elim, pot := fun _ u ↦ u.elim, pot_range := fun _ u ↦ u.elim,
      flow_other_unique_pos := fun _ u ↦ u.elim, flow_other_unique_neg := fun _ u ↦ u.elim,
      flow_port_pos_case := fun _ s ↦ (b s).elim, flow_port_neg_case := fun _ s ↦ (b s).elim,
      flow_port_zero_case := fun _ s ↦ (b s).elim, pot_port := fun _ s ↦ (b s).elim,
      pot_grad := fun _ u ↦ u.elim, card_le := by simp, not_bipartite := fun h ↦ absurd h hAne }⟩

/-- Existence of a `2d`-regular combinatorial boundary surgery piece carrying a balanced
orientation matching `α` at all stubs in `A`. -/
theorem exists_balancedSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ} {K M_n D_n d L₀ : ℕ}
    (lo hi : ℝ) (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u = 2 * d) (hconn : G.Connected)
    (hnb : ¬ IsBipartiteGraph G) (A : Finset (CopyStub G β K M_n D_n)) {α : V × V → ℝ}
    (hα_anti : ∀ u v, G.Adj u v → α (v, u) = -α (u, v))
    (hα_mem : ∀ u v, G.Adj u v → α (u, v) ∈ ({1, -1} : Set ℝ))
    (hα_sum : ∑ s ∈ A, α (s.1.1.1, s.1.2) = 0)
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ)
    (hpot_range : ∀ s ∈ A, ∀ b, potTarget s.1.1 b ∈ Set.Icc lo hi)
    (hpot_grad : ∀ s₁ ∈ A, ∀ s₂ ∈ A, ∀ b,
      |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ)) :
    Nonempty (BalancedSurgeryPiece G β K M_n D_n d L₀ lo hi A α potTarget) := by
  let c₀ : Fin d := ⟨0, by omega⟩
  let α' : Fin d → V × V → ℝ := fun c p ↦ if c = c₀ then α p else 0
  obtain ⟨S⟩ := exists_schreierSurgeryPiece (α := α') lo hi hd hdeg hconn hnb A
    (fun c u v huv ↦ by dsimp only [α']; split_ifs; exacts [hα_anti u v huv, neg_zero.symm])
    (fun c u v huv ↦ by
      dsimp only [α']; split_ifs
      · rcases mem_two_iff (hα_mem u v huv) with h | h; exacts [Or.inr (Or.inr h), Or.inl h]
      · simp)
    (fun u v huv ↦ ⟨c₀, by
        rcases mem_two_iff (hα_mem u v huv) with h1 | h1 <;> simp [α'] <;> linarith,
      fun c hc ↦ by_contra fun hne ↦ by simp [α', hne] at hc⟩)
    (fun c ↦ by dsimp only [α']; split_ifs; exacts [hα_sum, Finset.sum_eq_zero fun _ _ ↦ rfl])
    potTarget hpot_range hpot_grad
  let := S.fintypeVert
  refine ⟨{
    Vert := S.Vert, fintypeVert := S.fintypeVert, decEqVert := S.decEqVert, graph := S.graph,
    decRelGraph := S.decRelGraph, port := S.port, port_inj := S.port_inj, deg_port := S.deg_port,
    deg_other := S.deg_other, reach_port := S.reach_port, hom := S.hom, hom_port := S.hom_port,
    orient := fun p ↦ ∑ c : Fin d, S.flow c p,
    orient_antisymm := fun u v ↦ by
      simp only [fun c ↦ S.flow_antisymm c u v, Finset.sum_neg_distrib]
    orient_eq_zero_of_not_adj := fun _ _ h ↦ by simp [S.flow_eq_zero_of_not_adj _ _ _ h]
    orient_mem_pm_one := fun u v hadj ↦ by
      obtain ⟨c₁, hc₁, hu⟩ := S.flow_disj u v hadj
      rw [Finset.sum_eq_single c₁ (fun c _ hc ↦ by_contra fun hn ↦ hc (hu c hn)) (by simp)]
      rcases mem_three_iff (S.flow_mem c₁ u v) with h | h | h
      exacts [Or.inr h, absurd h hc₁, Or.inl h]
    orient_port_sum := fun s ↦ by simp [finiteVertexSum_sum, S.flow_port_sum, α']
    orient_other_sum := fun u hu ↦ by simp [finiteVertexSum_sum, S.flow_other_sum _ u hu]
    pot := S.pot, pot_range := S.pot_range, pot_port := S.pot_port, pot_grad := S.pot_grad,
    card_le := S.card_le, not_bipartite := S.not_bipartite }⟩

end MainTheorems

end Papers.arxiv_2512_17071
