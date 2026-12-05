module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.PolyTimeLinSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Simps.Basic

/-!
# Layered Digraphs, Block System `B^i_j`, `nlhard`, and `lemma:goodhash` (`log2.tex`)

This module formalizes:

1. **Power-of-2 Padded Rectangular Layered Digraphs & `nlhard` (`prelims.tex:40-42`)**:
   `RectLayeredDigraph`, `paddedLayeredDigraph`, `paddedLayeredDigraph_reachable_iff`, and
   `nlhard_layered_reduction`.
2. **Block System `B^i_j`, Middle Layers `L_i`, `def:isor`, `def:weight`, and `lemma:goodhash`
   (`log2.tex:5-74`)**: `IsMinIsolatingPair`, `fullPathWeight`,
   `isMinIsolatingPair_full_iff_internal`, `InBlock`, `IsMinIsolatingBlocks`, `layerLevel`,
   `reachGamma`, `reachWeight`, `reachWeightV`, `internalWeight_reachWeightStep_le`, and
   `reach_goodhash_lemma`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib Cslib.Complexity

/-! ### 1. Rectangular Layered Digraphs, Power-of-2 Padding & `nlhard` (`prelims.tex:40-42`) -/

section LayeredDigraphs

/-- A finite rectangular layered digraph on `{0, …, depth} × {0, …, width - 1}` whose edges advance
one layer at a time (`edge l u v = true` encodes `(l, u) → (l + 1, v)`). -/
structure RectLayeredDigraph where
  /-- Number of vertices per layer. -/
  width : ℕ
  /-- Number of edge layers (vertices lie on layers `0 .. depth`). -/
  depth : ℕ
  hwidth : 0 < width
  /-- Boolean adjacency predicate from `(l, u)` to `(l + 1, v)`. -/
  edge : ℕ → ℕ → ℕ → Bool

namespace RectLayeredDigraph

/-- Canonical `Cslib.LayeredDigraph` view on `Fin (G.depth + 1) × Fin G.width`. -/
@[simps -isSimp, expose] def toLayeredDigraph (G : RectLayeredDigraph) :
    Cslib.LayeredDigraph (Fin (G.depth + 1) × Fin G.width) where
  Adj a b := b.1.val = a.1.val + 1 ∧ G.edge a.1.val a.2.val b.2.val = true
  layer a := a.1.val
  layer_adj h := h.1

theorem toLayeredDigraph_eq (G : RectLayeredDigraph) :
    G.toLayeredDigraph =
      { Adj := fun a b => b.1.val = a.1.val + 1 ∧ G.edge a.1.val a.2.val b.2.val = true
        layer := fun a => a.1.val
        layer_adj := fun h => h.1 } := rfl

/-- Total number of vertices `(depth + 1) * width`. -/
@[expose] def numVertices (G : RectLayeredDigraph) : ℕ := (G.depth + 1) * G.width

theorem numVertices_eq (G : RectLayeredDigraph) : G.numVertices = (G.depth + 1) * G.width := rfl

/-- Canonical vertex index `l * width + u ∈ {0, …, numVertices - 1}`. -/
@[expose] def vertexIdx (G : RectLayeredDigraph) (v : Fin (G.depth + 1) × Fin G.width) : ℕ :=
  v.1.val * G.width + v.2.val

theorem vertexIdx_lt (G : RectLayeredDigraph) (v : Fin (G.depth + 1) × Fin G.width) :
    G.vertexIdx v < G.numVertices := by
  unfold vertexIdx numVertices
  have hl : v.1.val + 1 ≤ G.depth + 1 := v.1.isLt
  have hu : v.2.val < G.width := v.2.isLt
  calc v.1.val * G.width + v.2.val
      < v.1.val * G.width + G.width := Nat.add_lt_add_left hu _
    _ = (v.1.val + 1) * G.width := by ring
    _ ≤ (G.depth + 1) * G.width := Nat.mul_le_mul_right G.width hl

theorem vertexIdx_injective (G : RectLayeredDigraph) : Function.Injective G.vertexIdx := by
  intro a b h
  unfold vertexIdx at h
  have hq : a.1.val = b.1.val := by
    have ha := Nat.mul_add_div G.hwidth a.1.val a.2.val
    have hb := Nat.mul_add_div G.hwidth b.1.val b.2.val
    rw [Nat.div_eq_of_lt a.2.isLt, add_zero] at ha
    rw [Nat.div_eq_of_lt b.2.isLt, add_zero] at hb
    rw [mul_comm] at ha hb
    rw [← ha, ← hb, h]
  have hr : a.2.val = b.2.val := by
    have : a.1.val * G.width = b.1.val * G.width := congrArg (· * G.width) hq
    omega
  exact Prod.ext (Fin.ext hq) (Fin.ext hr)

end RectLayeredDigraph

/-- Power-of-2 depth parameter `ℓ = Nat.log2 (n - 1) + 1` (ensuring `n - 1 ≤ 2 ^ ℓ` and `1 ≤ ℓ`). -/
@[expose] def stconLogDepth (n : ℕ) : ℕ := Nat.log2 (n - 1) + 1

theorem stconLogDepth_eq (n : ℕ) : stconLogDepth n = Nat.log2 (n - 1) + 1 := rfl

/-- Power-of-2 padded rectangular layered digraph of any `STCONInstance I`, with depth `2 ^ ℓ`
where `ℓ = stconLogDepth I.n` and self-waiting edges on every layer. -/
@[simps -isSimp, expose] def paddedLayeredDigraph (I : STCONInstance) : RectLayeredDigraph where
  width := I.n
  depth := 2 ^ stconLogDepth I.n
  hwidth := Nat.pos_of_ne_zero fun h0 => by have := I.s.isLt; omega
  edge _ u v := decide (u = v) ||
    if hu : u < I.n then if hv : v < I.n then I.adj ⟨u, hu⟩ ⟨v, hv⟩ else false else false

theorem paddedLayeredDigraph_reachable_iff (I : STCONInstance) :
    Nonempty ((paddedLayeredDigraph I).toLayeredDigraph.Path
      (⟨0, Nat.succ_pos _⟩, I.s)
      (⟨(paddedLayeredDigraph I).depth, Nat.lt_succ_self _⟩, I.t)) ↔ I ∈ STCON := by
  set G := paddedLayeredDigraph I
  let _ := G.toLayeredDigraph.toQuiver
  have hStep : ∀ (k : ℕ) (hk : k ≤ G.depth) (u v : Fin I.n),
      Nonempty (G.toLayeredDigraph.Path (⟨0, Nat.succ_pos _⟩, u) (⟨k, Nat.lt_succ_of_le hk⟩, v)) ↔
      Relation.RelatesWithinSteps I.Adj u v k := by
    intro k
    induction k with
    | zero =>
      intro _ u v
      constructor
      · rintro ⟨p⟩
        have hlen := LayeredDigraph.Path.layer_end p
        change 0 = 0 + p.length at hlen
        have h0 : p.length = 0 := by omega
        have heq := Quiver.Path.eq_of_length_zero p h0
        have huv : u = v := congrArg Prod.snd heq
        exact ⟨0, le_rfl, huv ▸ Relation.RelatesInSteps.refl u⟩
      · rintro ⟨m, hm, hrel⟩
        obtain rfl : m = 0 := by omega
        obtain rfl : u = v := by cases hrel; rfl
        exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro hk u v
      constructor
      · rintro ⟨p⟩
        obtain ⟨mid, p1, p2, _, hlayer⟩ := LayeredDigraph.Path.exists_eq_comp_of_layer p (k := k)
          (Nat.zero_le k) (Nat.le_succ k)
        change mid.1.val = k at hlayer
        have hmid1 : mid.1 = ⟨k, by omega⟩ := Fin.ext hlayer
        obtain ⟨m, hm, hrel⟩ := (ih (by omega) u mid.2).mp ⟨by
          have hmidEq : mid = (⟨k, by omega⟩, mid.2) := Prod.ext hmid1 rfl
          exact hmidEq ▸ p1⟩
        have hedge : G.toLayeredDigraph.Adj mid (⟨k + 1, Nat.lt_succ_of_le hk⟩, v) := by
          cases p2 with
          | nil => simp at hlayer
          | @cons mid2 _ q e =>
            have hqlen := LayeredDigraph.Path.layer_end q
            change mid2.1.val = mid.1.val + q.length at hqlen
            have he1 : k + 1 = mid2.1.val + 1 := e.down.1
            have hq0 : q.length = 0 := by omega
            have hqeq := Quiver.Path.eq_of_length_zero q hq0
            exact hqeq ▸ e.down
        have hrel_step : mid.2 = v ∨ I.Adj mid.2 v := by
          have he2 := hedge.2
          have hmidLt : mid.2.val < I.n := mid.2.isLt
          simp only [G, paddedLayeredDigraph, Bool.or_eq_true, decide_eq_true_eq,
            hmidLt, v.isLt, ↓reduceDIte] at he2
          rcases he2 with heq | hadj
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr hadj
        rcases hrel_step with rfl | hadj
        · exact ⟨m, by omega, hrel⟩
        · exact ⟨m + 1, by omega, Relation.RelatesInSteps.tail u mid.2 v m hrel hadj⟩
      · rintro ⟨m, hm, hrel⟩
        rcases Nat.lt_or_eq_of_le hm with hlt | rfl
        · obtain ⟨p1⟩ := (ih (by omega) u v).mpr ⟨m, by omega, hrel⟩
          have hedge : G.toLayeredDigraph.Adj (⟨k, by omega⟩, v)
              (⟨k + 1, Nat.lt_succ_of_le hk⟩, v) :=
            ⟨rfl, by simp [G, paddedLayeredDigraph]⟩
          exact ⟨LayeredDigraph.Path.comp p1 (LayeredDigraph.Path.ofAdj hedge)⟩
        · match hrel with
          | .tail _ mid _ _ hprev hadj =>
            obtain ⟨p1⟩ := (ih (by omega) u mid).mpr ⟨k, le_rfl, hprev⟩
            have hedge : G.toLayeredDigraph.Adj (⟨k, by omega⟩, mid)
                (⟨k + 1, Nat.lt_succ_of_le hk⟩, v) :=
              ⟨rfl, by
                simp only [G, paddedLayeredDigraph, Bool.or_eq_true, mid.isLt, v.isLt, ↓reduceDIte]
                exact Or.inr hadj⟩
            exact ⟨LayeredDigraph.Path.comp p1 (LayeredDigraph.Path.ofAdj hedge)⟩
  rw [hStep G.depth le_rfl I.s I.t]
  change Relation.RelatesWithinSteps I.Adj I.s I.t G.depth ↔ Relation.ReflTransGen I.Adj I.s I.t
  have hle : I.n - 1 ≤ G.depth := by
    have hlt : I.n - 1 < 2 ^ stconLogDepth I.n := Nat.lt_log2_self
    exact hlt.le
  exact (Relation.reflTransGen_iff_relatesWithinSteps (r := I.Adj) (N := G.depth)
    (by rw [Nat.card_fin]; have := I.s.isLt; omega)).symm

/-- **Fact `nlhard` (`prelims.tex:40-42`)**: Every language `L ∈ NL enc` reduces via a deterministic
logspace-computable configuration graph to power-of-2 padded layered digraph reachability of
polynomial width `N` and logarithmic log-depth `stconLogDepth N = O(log n)`. -/
theorem nlhard_layered_reduction {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ NL enc) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (ntm : MultiTapeNTM k Bool State) (c dL : ℕ),
      1 ≤ dL ∧
      ComputableInLogSpace (fun a => STCON.configurationInstance ntm c (enc a))
        (encFramed enc) encSTCON ∧
      (∀ a,
        let I := STCON.configurationInstance ntm c (enc a)
        stconLogDepth I.n ≤ dL * (Nat.log2 (enc a).length + 1) ∧
        (a ∈ L ↔ Nonempty ((paddedLayeredDigraph I).toLayeredDigraph.Path
          (⟨0, Nat.succ_pos _⟩, I.s)
          (⟨(paddedLayeredDigraph I).depth, Nat.lt_succ_self _⟩, I.t)))) := by
  classical
  obtain ⟨k, State, hFin, ntm, c, hSpace, _⟩ := hL
  cases nonempty_fintype State
  let D := radixExponent State c
  let R := Fintype.card (Register k)
  let dL := 2 * (D * R + 1)
  have hred : ComputableInLogSpace (fun a => STCON.configurationInstance ntm c (enc a))
      (encFramed enc) encSTCON := by
    obtain ⟨tM, cM, kM, SM, hFM, tmM, hM⟩ := STCON.computableInLogSpace_configurationInstance ntm c
    exact ⟨fun a => tM (enc a), cM, kM, SM, hFM, tmM, fun a => hM (enc a)⟩
  refine ⟨k, State, inferInstance, ntm, c, dL, by dsimp only [dL]; omega, hred, fun a => ?_⟩
  set I := STCON.configurationInstance ntm c (enc a)
  have hIn : I.n - 1 = ((enc a).length + 2) ^ (D * R) := by
    change vertexBound (k := k) (radix D (enc a).length) + 1 - 1 = _
    rw [Nat.add_sub_cancel, vertexBound, radix, ← pow_mul]
  have hlog : stconLogDepth I.n ≤ dL * (Nat.log2 (enc a).length + 1) := by
    unfold stconLogDepth
    rw [hIn]
    have hlt1 : (enc a).length + 2 ≤ 2 ^ (2 * (Nat.log2 (enc a).length + 1)) := by
      have h0 : (enc a).length < 2 ^ (Nat.log2 (enc a).length + 1) := Nat.lt_log2_self
      have h1 : 2 ^ (Nat.log2 (enc a).length + 1) ≥ 2 :=
        Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
      rw [two_mul, pow_add]
      nlinarith
    have hlt2 : ((enc a).length + 2) ^ (D * R) <
        2 ^ (2 * (D * R) * (Nat.log2 (enc a).length + 1) + 1) := by
      calc ((enc a).length + 2) ^ (D * R)
          ≤ (2 ^ (2 * (Nat.log2 (enc a).length + 1))) ^ (D * R) :=
            Nat.pow_le_pow_left hlt1 (D * R)
        _ = 2 ^ (2 * (D * R) * (Nat.log2 (enc a).length + 1)) := by
            rw [← pow_mul]; congr 1; ring
        _ < 2 ^ (2 * (D * R) * (Nat.log2 (enc a).length + 1) + 1) :=
            Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    have hlg : Nat.log2 (((enc a).length + 2) ^ (D * R)) ≤
        2 * (D * R) * (Nat.log2 (enc a).length + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hlt2)
    have hL1 : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.succ_pos _
    have hdL : dL * (Nat.log2 (enc a).length + 1) =
        2 * (D * R) * (Nat.log2 (enc a).length + 1) + 2 * (Nat.log2 (enc a).length + 1) := by
      dsimp only [dL]; ring
    omega
  refine ⟨hlog, ?_⟩
  rw [paddedLayeredDigraph_reachable_iff,
    STCON.configurationInstance_mem_iff ntm c (hSpace a).1, (hSpace a).2]

end LayeredDigraphs

/-! ### 2. Block System `B^i_j`, Middle Layers `L_i`, `def:isor`, `def:weight` & `lemma:goodhash` -/

section BlockSystemIsolation

/-- **Definition `def:isor` (`log2.tex:5-7`)** for an endpoint pair `(a, b)` in a layered digraph
under internal path weights. -/
@[expose] def IsMinIsolatingPair {V : Type*} (G : Cslib.LayeredDigraph V)
    (w : V → ℕ) (a b : V) : Prop :=
  ∀ p q : G.Path a b,
    (∀ r : G.Path a b, p.internalWeight w ≤ r.internalWeight w) →
    (∀ r : G.Path a b, q.internalWeight w ≤ r.internalWeight w) →
    p = q

/-- Full vertex-sum weight of a layered path (including both endpoints). -/
@[expose] def fullPathWeight {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b : V} (p : G.Path a b) : ℕ :=
  (p.vertices.map w).sum

theorem fullPathWeight_eq {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b : V} (p : G.Path a b) : fullPathWeight w p = (p.vertices.map w).sum := rfl

theorem fullPathWeight_eq_internal {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b : V} (p : G.Path a b) (hlt : G.layer a < G.layer b) :
    fullPathWeight w p = w a + p.internalWeight w + w b := by
  let _ := G.toQuiver
  have hlen : 2 ≤ p.vertices.length := by
    have h1 := p.layer_end
    have h2 : p.vertices.length = p.length + 1 := Quiver.Path.vertices_length p
    omega
  have hlast : p.vertices.dropLast ++ [b] = p.vertices := by
    have hne : p.vertices ≠ [] := Quiver.Path.vertices_ne_nil p
    have hgl : p.vertices.getLast hne = b := Quiver.Path.vertices_getLast p
    have hdl := List.dropLast_append_getLast hne
    rw [hgl] at hdl
    exact hdl
  have hdl_ne : p.vertices.dropLast ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
  have hhead : p.vertices.dropLast.head? = some a := by
    have h1 : (p.vertices.dropLast ++ [b]).head? = p.vertices.dropLast.head? :=
      List.head?_append_of_ne_nil _ hdl_ne
    rw [← h1, hlast]
    exact Quiver.Path.vertices_head? p
  have hcons : a :: p.internalVertices = p.vertices.dropLast :=
    List.cons_head?_tail (by simp [hhead])
  unfold fullPathWeight LayeredDigraph.Path.internalWeight
  rw [← hlast, ← hcons]
  simp [add_assoc]

/-- Endpoint weights are constant across all `a → b` paths, so min-isolation under full vertex
weights is equivalent to `IsMinIsolatingPair` under internal weights. -/
theorem isMinIsolatingPair_full_iff_internal {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) (a b : V) :
    (∀ p q : G.Path a b,
      (∀ r : G.Path a b, fullPathWeight w p ≤ fullPathWeight w r) →
      (∀ r : G.Path a b, fullPathWeight w q ≤ fullPathWeight w r) → p = q) ↔
    IsMinIsolatingPair G w a b := by
  by_cases hlt : G.layer a < G.layer b
  · constructor <;> intro h p q hp hq <;> apply h p q <;> intro r
    · have := hp r
      rw [fullPathWeight_eq_internal w p hlt, fullPathWeight_eq_internal w r hlt]; omega
    · have := hq r
      rw [fullPathWeight_eq_internal w q hlt, fullPathWeight_eq_internal w r hlt]; omega
    · have := hp r
      rw [fullPathWeight_eq_internal w p hlt, fullPathWeight_eq_internal w r hlt] at this; omega
    · have := hq r
      rw [fullPathWeight_eq_internal w q hlt, fullPathWeight_eq_internal w r hlt] at this; omega
  · constructor <;> intro _ p q _ _
    · exact LayeredDigraph.Path.eq_of_layer_le_succ (by omega) p q
    · exact LayeredDigraph.Path.eq_of_layer_le_succ (by omega) p q

/-- Block membership `B^i_j`: layers `j * 2^i ≤ l ≤ (j + 1) * 2^i` (`log2.tex:18`). -/
@[expose] def InBlock (i j l : ℕ) : Prop :=
  j * 2 ^ i ≤ l ∧ l ≤ (j + 1) * 2 ^ i

/-- `w` is min-isolating for every pair `(a, b)` inside the same block of `B^i` (`log2.tex:18`). -/
@[expose] def IsMinIsolatingBlocks (G : RectLayeredDigraph)
    (w : Fin (G.depth + 1) × Fin G.width → ℕ) (i : ℕ) : Prop :=
  ∀ j (a b : Fin (G.depth + 1) × Fin G.width),
    InBlock i j a.1.val → InBlock i j b.1.val → IsMinIsolatingPair G.toLayeredDigraph w a b

theorem isMinIsolatingBlocks_zero (G : RectLayeredDigraph)
    (w : Fin (G.depth + 1) × Fin G.width → ℕ) : IsMinIsolatingBlocks G w 0 := by
  intro j a b ha hb p q _ _
  exact LayeredDigraph.Path.eq_of_layer_le_succ
    (by
      simp only [RectLayeredDigraph.toLayeredDigraph, InBlock, pow_zero, mul_one] at ha hb ⊢
      omega) p q

theorem isMinIsolatingBlocks_top_iff {G : RectLayeredDigraph} {ℓ : ℕ} (hd : G.depth = 2 ^ ℓ)
    (w : Fin (G.depth + 1) × Fin G.width → ℕ) :
    IsMinIsolatingBlocks G w ℓ ↔
      ∀ a b : Fin (G.depth + 1) × Fin G.width, IsMinIsolatingPair G.toLayeredDigraph w a b := by
  constructor
  · intro h a b
    exact h 0 a b ⟨by simp, by have := a.1.isLt; omega⟩
      ⟨by simp, by have := b.1.isLt; omega⟩
  · intro h _ a b _ _
    exact h a b

/-- Middle-layer index `i` such that `l ∈ L_i` (`1 + v₂(l)` for `l ≥ 1`, and `0` for `l = 0`). -/
@[expose] def layerLevel : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then 1 else layerLevel ((n + 1) / 2) + 1

theorem layerLevel_zero : layerLevel 0 = 0 := by unfold layerLevel; rfl

theorem layerLevel_succ (n : ℕ) :
    layerLevel (n + 1) = if (n + 1) % 2 = 1 then 1 else layerLevel ((n + 1) / 2) + 1 := by
  conv_lhs => unfold layerLevel

theorem layerLevel_pos {l : ℕ} (hl : 0 < l) : 1 ≤ layerLevel l := by
  cases l with
  | zero => omega
  | succ n => unfold layerLevel; split_ifs <;> omega

theorem layerLevel_odd_mul_pow (q k : ℕ) : layerLevel ((2 * q + 1) * 2 ^ k) = k + 1 := by
  induction k with
  | zero =>
    have hpos : 0 < 2 * q + 1 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp only [pow_zero, mul_one, hm, layerLevel]
    have hodd : (m + 1) % 2 = 1 := by omega
    simp [hodd]
  | succ k ih =>
    have hpos : 0 < (2 * q + 1) * 2 ^ (k + 1) := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [Nat.succ_eq_add_one] at hm
    rw [hm, layerLevel]
    have heven : (m + 1) % 2 = 0 := by
      rw [← hm, pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ 2
    have hdiv : (m + 1) / 2 = (2 * q + 1) * 2 ^ k := by
      rw [← hm, pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ two_pos
    simp [heven, hdiv, ih]

theorem two_pow_dvd_iff_layerLevel (i l : ℕ) :
    2 ^ i ∣ l ↔ l = 0 ∨ i < layerLevel l := by
  induction i generalizing l with
  | zero =>
    simp only [pow_zero, one_dvd, true_iff]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact Or.inl rfl
    · exact Or.inr (layerLevel_pos hl)
  | succ i ih =>
    cases l with
    | zero => simp
    | succ n =>
      rw [layerLevel]
      by_cases hodd : (n + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte, Nat.succ_ne_zero, false_or]
        constructor
        · intro hdvd
          have h2 : 2 ∣ n + 1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero i)) hdvd
          omega
        · intro h; omega
      · have heven : (n + 1) % 2 = 0 := by omega
        have hmul : 2 * ((n + 1) / 2) = n + 1 := by omega
        have hpos : (n + 1) / 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, Nat.succ_ne_zero, false_or]
        rw [pow_succ', ← hmul, mul_dvd_mul_iff_left two_pos.ne', ih]
        simp [hpos]

theorem layerLevel_of_strict_inBlock {i j l : ℕ}
    (h1 : j * 2 ^ i < l) (h2 : l < (j + 1) * 2 ^ i) : layerLevel l ≤ i := by
  by_contra hgt
  have hlt : i < layerLevel l := by omega
  obtain ⟨q, hq⟩ := (two_pow_dvd_iff_layerLevel i l).mpr (Or.inr hlt)
  have hpow : 0 < 2 ^ i := by positivity
  have hq1 : j < q := by nlinarith
  have hq2 : q < j + 1 := by nlinarith
  omega

/-- Shift base `γ = 8 * r + 1` (`log2.tex:56`, `circuit.tex:57`). -/
@[expose] def reachGamma (r : ℕ) : ℕ := 8 * r + 1

theorem reachGamma_eq (r : ℕ) : reachGamma r = 8 * r + 1 := rfl

/-- **Definition `def:weight` / `Alg. 4` (`log2.tex:62-66`, `reach.tex:10-26`)**:
`reachWeight G Δ r hs l u` assigns `cwHashBits m r (hs.getD i₁ 0) (l * width + u) * γ ^ i₀` on
every middle layer `l ∈ L_i` with `1 ≤ i ≤ hs.length * Δ` (where `i - 1 = Δ * i₁ + i₀`), and `0`
on boundary layers (`l = 0`, `l = G.depth`, or `hs.length * Δ < i`). -/
@[expose] def reachWeight (G : RectLayeredDigraph) (Δ r : ℕ) (hs : List ℕ)
    (l u : ℕ) : ℕ :=
  let i := layerLevel l
  if l = 0 ∨ l = G.depth ∨ Δ = 0 ∨ hs.length * Δ < i then 0
  else
    let i₁ := (i - 1) / Δ
    let i₀ := (i - 1) % Δ
    cwHashBits G.numVertices r (hs.getD i₁ 0) (l * G.width + u) * (reachGamma r) ^ i₀

theorem reachWeight_eq (G : RectLayeredDigraph) (Δ r : ℕ) (hs : List ℕ) (l u : ℕ) :
    reachWeight G Δ r hs l u =
      let i := layerLevel l
      if l = 0 ∨ l = G.depth ∨ Δ = 0 ∨ hs.length * Δ < i then 0
      else
        let i₁ := (i - 1) / Δ
        let i₀ := (i - 1) % Δ
        cwHashBits G.numVertices r (hs.getD i₁ 0) (l * G.width + u) * (reachGamma r) ^ i₀ := rfl

/-- Curried vertex-weight view of `reachWeight` for `G.toLayeredDigraph`. -/
@[expose] def reachWeightV (G : RectLayeredDigraph) (Δ r : ℕ) (hs : List ℕ)
    (v : Fin (G.depth + 1) × Fin G.width) : ℕ :=
  reachWeight G Δ r hs v.1.val v.2.val

theorem reachWeightV_eq (G : RectLayeredDigraph) (Δ r : ℕ) (hs : List ℕ)
    (v : Fin (G.depth + 1) × Fin G.width) :
    reachWeightV G Δ r hs v = reachWeight G Δ r hs v.1.val v.2.val := rfl

/-- Extra weight contributed by the single newly appended hash `hNew` across layers
`L_{k*Δ + 1} .. L_{k*Δ + j}` (`0 ≤ j ≤ Δ`). -/
@[expose] def reachWeightStep (G : RectLayeredDigraph) (Δ r k j hNew : ℕ)
    (v : Fin (G.depth + 1) × Fin G.width) : ℕ :=
  let i := layerLevel v.1.val
  if v.1.val = 0 ∨ v.1.val = G.depth ∨ i ≤ k * Δ ∨ k * Δ + j < i then 0
  else cwHashBits G.numVertices r hNew (G.vertexIdx v) * (reachGamma r) ^ (i - 1 - k * Δ)

theorem reachWeightV_append_eq (G : RectLayeredDigraph) {Δ r : ℕ} (hΔ : 1 ≤ Δ)
    (hs : List ℕ) (hNew : ℕ) (v : Fin (G.depth + 1) × Fin G.width) :
    reachWeightV G Δ r (hs ++ [hNew]) v =
      reachWeightV G Δ r hs v + reachWeightStep G Δ r hs.length Δ hNew v := by
  unfold reachWeightV reachWeight reachWeightStep RectLayeredDigraph.vertexIdx
  set i := layerLevel v.1.val
  by_cases h0 : v.1.val = 0 ∨ v.1.val = G.depth
  · rcases h0 with h0 | h0 <;> simp [h0]
  · push Not at h0
    have hi1 : 1 ≤ i := layerLevel_pos (Nat.pos_of_ne_zero h0.1)
    have hΔ0 : Δ ≠ 0 := by omega
    have hlen : (hs.length + 1) * Δ = hs.length * Δ + Δ := by ring
    by_cases hle : i ≤ hs.length * Δ
    · have hlt1 : ¬(hs.length * Δ < i) := by omega
      have hlt2 : ¬((hs.length + 1) * Δ < i) := by omega
      have hidx : (i - 1) / Δ < hs.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      simp [h0.1, h0.2, hΔ0, hle, hlt1, hlt2, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]
    · by_cases hle2 : i ≤ hs.length * Δ + Δ
      · have hlt1 : hs.length * Δ < i := by omega
        have hlt2 : ¬((hs.length + 1) * Δ < i) := by omega
        have hlt3 : ¬(hs.length * Δ + Δ < i) := by omega
        have hdiv : (i - 1) / Δ = hs.length := by
          apply Nat.div_eq_of_lt_le
          · omega
          · rw [hlen]; omega
        have hmod : (i - 1) % Δ = i - 1 - hs.length * Δ := by
          have := Nat.div_add_mod (i - 1) Δ
          rw [hdiv, mul_comm] at this; omega
        simp [h0.1, h0.2, hΔ0, hle, hlt1, hlt2, hlt3, hdiv, hmod, List.getD_eq_getElem?_getD]
      · have hlt1 : hs.length * Δ < i := by omega
        have hlt2 : (hs.length + 1) * Δ < i := by omega
        have hgt : hs.length * Δ + Δ < i := by omega
        simp [h0.1, h0.2, hΔ0, hlt1, hlt2, hgt]

theorem reachWeightStep_zero (G : RectLayeredDigraph) (Δ r k hNew : ℕ)
    (v : Fin (G.depth + 1) × Fin G.width) :
    reachWeightStep G Δ r k 0 hNew v = 0 := by
  unfold reachWeightStep
  by_cases h : v.1.val = 0 ∨ v.1.val = G.depth ∨
      layerLevel v.1.val ≤ k * Δ ∨ k * Δ + 0 < layerLevel v.1.val
  · simp only [h, ↓reduceIte]
  · omega

theorem reachWeightStep_le_full (G : RectLayeredDigraph) {Δ r k j hNew : ℕ}
    (hj : j ≤ Δ) (v : Fin (G.depth + 1) × Fin G.width)
    (hlev : layerLevel v.1.val ≤ k * Δ + j) :
    reachWeightStep G Δ r k j hNew v = reachWeightStep G Δ r k Δ hNew v := by
  unfold reachWeightStep
  have h1 : ¬(k * Δ + j < layerLevel v.1.val) := by omega
  have h2 : ¬(k * Δ + Δ < layerLevel v.1.val) := by omega
  simp [h1, h2]

/-- **Perturbation bound inside any block of `B^{k*Δ + j}`**: the internal weight contributed by
the new hash `hNew` along any path inside a single block of `B^{k*Δ + j}` is at most
`shiftBound r (reachGamma r) j`. -/
theorem internalWeight_reachWeightStep_le (G : RectLayeredDigraph) {Δ r k hNew : ℕ}
    (hr : 0 < r) :
    ∀ j ≤ Δ, ∀ q (a b : Fin (G.depth + 1) × Fin G.width),
      InBlock (k * Δ + j) q a.1.val → InBlock (k * Δ + j) q b.1.val →
      ∀ p : G.toLayeredDigraph.Path a b,
        p.internalWeight (reachWeightStep G Δ r k j hNew) ≤ shiftBound r (reachGamma r) j := by
  intro j
  induction j with
  | zero =>
    intro _ q a b _ _ p
    have h0 : p.internalWeight (reachWeightStep G Δ r k 0 hNew) = 0 := by
      rw [LayeredDigraph.Path.internalWeight_eq_sum_layers]
      exact Finset.sum_eq_zero fun _ _ => reachWeightStep_zero G Δ r k hNew _
    rw [h0]; exact Nat.zero_le _
  | succ j ih =>
    intro hj q a b ha hb p
    set midL := (2 * q + 1) * 2 ^ (k * Δ + j)
    have hL : q * 2 ^ (k * Δ + (j + 1)) = (2 * q) * 2 ^ (k * Δ + j) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    have hR : (q + 1) * 2 ^ (k * Δ + (j + 1)) = (2 * q + 2) * 2 ^ (k * Δ + j) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    have hR1 : (2 * q + 1 + 1) * 2 ^ (k * Δ + j) = (2 * q + 2) * 2 ^ (k * Δ + j) := by ring
    have ha' : (2 * q) * 2 ^ (k * Δ + j) ≤ a.1.val ∧ a.1.val ≤ (2 * q + 2) * 2 ^ (k * Δ + j) := by
      simpa only [InBlock, hL, hR] using ha
    have hb' : (2 * q) * 2 ^ (k * Δ + j) ≤ b.1.val ∧ b.1.val ≤ (2 * q + 2) * 2 ^ (k * Δ + j) := by
      simpa only [InBlock, hL, hR] using hb
    by_cases hcross : a.1.val < midL ∧ midL < b.1.val
    · obtain ⟨u, p1, p2, rfl, huL⟩ := p.exists_eq_comp_of_layer (k := midL) hcross.1.le hcross.2.le
      change u.1.val = midL at huL
      rw [LayeredDigraph.Path.internalWeight_comp _ p1 p2
        (by change a.1.val < u.1.val; omega) (by change u.1.val < b.1.val; omega)]
      have hagree1 : p1.internalWeight (reachWeightStep G Δ r k (j + 1) hNew) =
          p1.internalWeight (reachWeightStep G Δ r k j hNew) := by
        rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
          LayeredDigraph.Path.internalWeight_eq_sum_layers]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hI := Finset.mem_Icc.mp ht
        change a.1.val + 1 ≤ t ∧ t ≤ u.1.val - 1 at hI
        have hvL : (p1.vertexAtLayer t).1.val = t := by
          obtain ⟨v, ⟨hv, hvl⟩, _⟩ := p1.existsUnique_vertex
            (by change a.1.val ≤ t; omega) (by change t ≤ u.1.val; omega)
          change v.1.val = t at hvl
          rw [p1.vertexAtLayer_eq hv hvl]; exact hvl
        have hlev : layerLevel (p1.vertexAtLayer t).1.val ≤ k * Δ + j := by
          rw [hvL]; exact layerLevel_of_strict_inBlock (j := 2 * q) (by omega) (by omega)
        rw [reachWeightStep_le_full G (j := j + 1) hj _ (by omega),
          reachWeightStep_le_full G (j := j) (by omega) _ hlev]
      have hagree2 : p2.internalWeight (reachWeightStep G Δ r k (j + 1) hNew) =
          p2.internalWeight (reachWeightStep G Δ r k j hNew) := by
        rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
          LayeredDigraph.Path.internalWeight_eq_sum_layers]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hI := Finset.mem_Icc.mp ht
        change u.1.val + 1 ≤ t ∧ t ≤ b.1.val - 1 at hI
        have hvL : (p2.vertexAtLayer t).1.val = t := by
          obtain ⟨v, ⟨hv, hvl⟩, _⟩ := p2.existsUnique_vertex
            (by change u.1.val ≤ t; omega) (by change t ≤ b.1.val; omega)
          change v.1.val = t at hvl
          rw [p2.vertexAtLayer_eq hv hvl]; exact hvl
        have hlev : layerLevel (p2.vertexAtLayer t).1.val ≤ k * Δ + j := by
          rw [hvL]; exact layerLevel_of_strict_inBlock (j := 2 * q + 1) (by omega) (by omega)
        rw [reachWeightStep_le_full G (j := j + 1) hj _ (by omega),
          reachWeightStep_le_full G (j := j) (by omega) _ hlev]
      have hp1 := ih (by omega) (2 * q) a u ⟨ha'.1, by omega⟩ ⟨by omega, by omega⟩ p1
      have hp2 := ih (by omega) (2 * q + 1) u b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ p2
      have hmidW : reachWeightStep G Δ r k (j + 1) hNew u ≤ r * (reachGamma r) ^ j := by
        unfold reachWeightStep
        by_cases h : u.1.val = 0 ∨ u.1.val = G.depth ∨
            layerLevel u.1.val ≤ k * Δ ∨ k * Δ + (j + 1) < layerLevel u.1.val
        · simp only [h, ↓reduceIte]; exact Nat.zero_le _
        · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h)]
          have hll : layerLevel u.1.val = k * Δ + j + 1 := by
            rw [huL]; exact layerLevel_odd_mul_pow q (k * Δ + j)
          have hsub : layerLevel u.1.val - 1 - k * Δ = j := by omega
          rw [hsub]
          exact Nat.mul_le_mul_right _ (cwHashBits_lt _ hr _ _).le
      rw [hagree1, hagree2, shiftBound_succ]
      omega
    · have hhalf : InBlock (k * Δ + j) (2 * q) a.1.val ∧ InBlock (k * Δ + j) (2 * q) b.1.val ∨
          InBlock (k * Δ + j) (2 * q + 1) a.1.val ∧ InBlock (k * Δ + j) (2 * q + 1) b.1.val := by
        have hab := p.layer_end
        change b.1.val = a.1.val + p.length at hab
        unfold InBlock
        by_cases h1 : b.1.val ≤ midL
        · exact Or.inl ⟨⟨ha'.1, by omega⟩, ⟨by omega, h1⟩⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hagree : p.internalWeight (reachWeightStep G Δ r k (j + 1) hNew) =
          p.internalWeight (reachWeightStep G Δ r k j hNew) := by
        rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
          LayeredDigraph.Path.internalWeight_eq_sum_layers]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hI := Finset.mem_Icc.mp ht
        change a.1.val + 1 ≤ t ∧ t ≤ b.1.val - 1 at hI
        have hvL : (p.vertexAtLayer t).1.val = t := by
          obtain ⟨v, ⟨hv, hvl⟩, _⟩ := p.existsUnique_vertex
            (by change a.1.val ≤ t; omega) (by change t ≤ b.1.val; omega)
          change v.1.val = t at hvl
          rw [p.vertexAtLayer_eq hv hvl]; exact hvl
        have hlev : layerLevel (p.vertexAtLayer t).1.val ≤ k * Δ + j := by
          rw [hvL]
          rcases hhalf with ⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩ | ⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩
          · exact layerLevel_of_strict_inBlock (j := 2 * q) (by omega) (by omega)
          · exact layerLevel_of_strict_inBlock (j := 2 * q + 1) (by omega) (by omega)
        rw [reachWeightStep_le_full G (j := j + 1) hj _ (by omega),
          reachWeightStep_le_full G (j := j) (by omega) _ hlev]
      rw [hagree, shiftBound_succ]
      rcases hhalf with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · have := ih (by omega) (2 * q) a b ha0 hb0 p; omega
      · have := ih (by omega) (2 * q + 1) a b ha0 hb0 p; omega

/-- Minimum internal path weight between two vertices of a finite layered digraph
(`0` if unreachable). -/
noncomputable def minLayeredWeight (G : RectLayeredDigraph)
    (w : Fin (G.depth + 1) × Fin G.width → ℕ)
    (a b : Fin (G.depth + 1) × Fin G.width) : ℕ :=
  @dite _ (Nonempty (G.toLayeredDigraph.Path a b)) (Classical.propDecidable _)
    (fun h =>
      ((Set.toFinite (Set.univ : Set (G.toLayeredDigraph.Path a b))).toFinset.image
        fun p => p.internalWeight w).min'
          (((Set.Finite.toFinset_nonempty _).mpr ⟨h.some, Set.mem_univ _⟩).image _))
    (fun _ => 0)

theorem minLayeredWeight_le (G : RectLayeredDigraph)
    (w : Fin (G.depth + 1) × Fin G.width → ℕ)
    {a b : Fin (G.depth + 1) × Fin G.width} (p : G.toLayeredDigraph.Path a b) :
    minLayeredWeight G w a b ≤ p.internalWeight w := by
  classical
  have hne : Nonempty (G.toLayeredDigraph.Path a b) := ⟨p⟩
  rw [minLayeredWeight, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp))

theorem exists_path_minLayeredWeight (G : RectLayeredDigraph)
    (w : Fin (G.depth + 1) × Fin G.width → ℕ)
    {a b : Fin (G.depth + 1) × Fin G.width} (hne : Nonempty (G.toLayeredDigraph.Path a b)) :
    ∃ p : G.toLayeredDigraph.Path a b, p.internalWeight w = minLayeredWeight G w a b := by
  classical
  rw [minLayeredWeight, dite_eq_left hne]
  have hmem := Finset.min'_mem
    ((Set.toFinite (Set.univ : Set (G.toLayeredDigraph.Path a b))).toFinset.image
      fun p => p.internalWeight w)
    (((Set.Finite.toFinset_nonempty _).mpr ⟨hne.some, Set.mem_univ _⟩).image _)
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
  exact ⟨p, hp⟩

/-- **Lemma `lemma:goodhash` (`log2.tex:68-74`)**: Given a prefix `hs` of length `k` such that
`reachWeightV G Δ r hs` is min-isolating for `B^{k*Δ}`, at most `(Δ * |V|^4 / r) * M`
Carter–Wegman seeds `(a, b) ∈ Fin (p - 1) × Fin p` fail to make
`reachWeightV G Δ r (hs ++ [a * p + b])` min-isolating for `B^{(k+1)*Δ}`. -/
theorem reach_goodhash_lemma (G : RectLayeredDigraph) {Δ r : ℕ}
    (hΔ : 1 ≤ Δ) (hr : 1 ≤ r)
    (hs : List ℕ) (hPrev : IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (hs.length * Δ)) :
    let m := G.numVertices
    let p := cwPrime m r
    r * (@Finset.filter _ (fun ab : Fin (p - 1) × Fin p =>
        ¬ IsMinIsolatingBlocks G (reachWeightV G Δ r (hs ++ [ab.1.val * p + ab.2.val]))
          ((hs.length + 1) * Δ))
      (fun _ => Classical.propDecidable _) Finset.univ).card ≤
      Δ * m ^ 4 * cwSeedSpace m r := by
  classical
  intro m p
  let k := hs.length
  let w0 : Fin (G.depth + 1) × Fin G.width → ℕ := reachWeightV G Δ r hs
  let V := Fin (G.depth + 1) × Fin G.width
  have hcardV : Fintype.card V = m := by
    simp [V, m, RectLayeredDigraph.numVertices]
  have hcw_seed : ∀ (ab : Fin (p - 1) × Fin p) (u : ℕ),
      cwHashBits m r (ab.1.val * p + ab.2.val) u = cwHash m r ab.1.val ab.2.val u := by
    intro ab u
    dsimp only [cwHashBits_eq, p]
    have hlt : ab.1.val * cwPrime m r + ab.2.val < (cwPrime m r - 1) * cwPrime m r := by
      have ha : ab.1.val + 1 ≤ cwPrime m r - 1 := ab.1.isLt
      have hb : ab.2.val < cwPrime m r := ab.2.isLt
      nlinarith
    have hp0 : 0 < cwPrime m r := (cwPrime_spec m r).1.pos
    rw [Nat.mod_eq_of_lt hlt, mul_comm ab.1.val (cwPrime m r),
      Nat.mul_add_div hp0, Nat.div_eq_of_lt ab.2.isLt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.isLt]
  let BadQ (j : Fin Δ) (s t u v : V) (ab : Fin (p - 1) × Fin p) : Prop :=
    u ≠ v ∧ u.1.val = v.1.val ∧ s.1.val < u.1.val ∧ u.1.val < t.1.val ∧
    (∃ q, InBlock (k * Δ + (j.val + 1)) q s.1.val ∧ InBlock (k * Δ + (j.val + 1)) q t.1.val ∧
      u.1.val = (2 * q + 1) * 2 ^ (k * Δ + j.val)) ∧
    Nonempty (G.toLayeredDigraph.Path s u) ∧ Nonempty (G.toLayeredDigraph.Path u t) ∧
    Nonempty (G.toLayeredDigraph.Path s v) ∧ Nonempty (G.toLayeredDigraph.Path v t) ∧
    (let wJ := fun x => w0 x + reachWeightStep G Δ r k j.val (ab.1.val * p + ab.2.val) x
     minLayeredWeight G wJ s u + minLayeredWeight G wJ u t +
       cwHash m r ab.1.val ab.2.val (G.vertexIdx u) * (reachGamma r) ^ j.val =
     minLayeredWeight G wJ s v + minLayeredWeight G wJ v t +
       cwHash m r ab.1.val ab.2.val (G.vertexIdx v) * (reachGamma r) ^ j.val)
  -- Step 1: Violating `IsMinIsolatingBlocks` at `(k + 1) * Δ` implies some `BadQ` fires.
  have hSub : (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
      ¬ IsMinIsolatingBlocks G (reachWeightV G Δ r (hs ++ [ab.1.val * p + ab.2.val]))
        ((k + 1) * Δ)) ⊆
      Finset.univ.biUnion fun tup : Fin Δ × V × V × V × V =>
        Finset.univ.filter (BadQ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2) := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hab ⊢
    set hNew := ab.1.val * p + ab.2.val
    by_contra hnone
    push Not at hnone
    have hIso : ∀ j (hj : j ≤ Δ),
        IsMinIsolatingBlocks G (fun x => w0 x + reachWeightStep G Δ r k j hNew x) (k * Δ + j) := by
      intro j
      induction j with
      | zero =>
        intro _ q a b ha hb
        have heq : (fun x => w0 x + reachWeightStep G Δ r k 0 hNew x) = w0 := by
          funext x; simp [reachWeightStep_zero]
        rw [heq]; exact hPrev q a b ha hb
      | succ j ih =>
        intro hj q s t hsB htB p1 p2 hp1 hp2
        have hIsoJ := ih (by omega)
        let wJ := fun x => w0 x + reachWeightStep G Δ r k j hNew x
        let wJ1 := fun x => w0 x + reachWeightStep G Δ r k (j + 1) hNew x
        set midL := (2 * q + 1) * 2 ^ (k * Δ + j)
        have hL : q * 2 ^ (k * Δ + (j + 1)) = (2 * q) * 2 ^ (k * Δ + j) := by
          rw [← Nat.add_assoc, pow_succ]; ring
        have hR : (q + 1) * 2 ^ (k * Δ + (j + 1)) = (2 * q + 2) * 2 ^ (k * Δ + j) := by
          rw [← Nat.add_assoc, pow_succ]; ring
        have hR1 : (2 * q + 1 + 1) * 2 ^ (k * Δ + j) = (2 * q + 2) * 2 ^ (k * Δ + j) := by ring
        have hs' : (2 * q) * 2 ^ (k * Δ + j) ≤ s.1.val ∧ s.1.val ≤ (2 * q + 2) * 2 ^ (k * Δ + j) :=
          by simpa only [InBlock, hL, hR] using hsB
        have ht' : (2 * q) * 2 ^ (k * Δ + j) ≤ t.1.val ∧ t.1.val ≤ (2 * q + 2) * 2 ^ (k * Δ + j) :=
          by simpa only [InBlock, hL, hR] using htB
        by_cases hcross : s.1.val < midL ∧ midL < t.1.val
        · have hwt_split : ∀ (rP : G.toLayeredDigraph.Path s t) (x : V)
              (r1 : G.toLayeredDigraph.Path s x) (r2 : G.toLayeredDigraph.Path x t),
              rP = r1.comp r2 → x.1.val = midL →
              rP.internalWeight wJ1 =
                r1.internalWeight wJ + r2.internalWeight wJ +
                  cwHash m r ab.1.val ab.2.val (G.vertexIdx x) * (reachGamma r) ^ j := by
            intro rP x r1 r2 hrP hxL
            subst hrP
            rw [LayeredDigraph.Path.internalWeight_comp wJ1 r1 r2
              (by change s.1.val < x.1.val; omega) (by change x.1.val < t.1.val; omega)]
            have ha1 : r1.internalWeight wJ1 = r1.internalWeight wJ := by
              rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
                LayeredDigraph.Path.internalWeight_eq_sum_layers]
              refine Finset.sum_congr rfl fun l hl => ?_
              have hI := Finset.mem_Icc.mp hl
              change s.1.val + 1 ≤ l ∧ l ≤ x.1.val - 1 at hI
              obtain ⟨z, ⟨hz, hzl⟩, _⟩ := r1.existsUnique_vertex
                (by change s.1.val ≤ l; omega) (by change l ≤ x.1.val; omega)
              change z.1.val = l at hzl
              have hzv := r1.vertexAtLayer_eq hz hzl
              have hlev : layerLevel (r1.vertexAtLayer l).1.val ≤ k * Δ + j := by
                rw [hzv, hzl]; exact layerLevel_of_strict_inBlock (j := 2 * q) (by omega) (by omega)
              dsimp only [wJ1, wJ]
              rw [reachWeightStep_le_full G (j := j + 1) hj _ (by omega),
                reachWeightStep_le_full G (j := j) (by omega) _ hlev]
            have ha2 : r2.internalWeight wJ1 = r2.internalWeight wJ := by
              rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
                LayeredDigraph.Path.internalWeight_eq_sum_layers]
              refine Finset.sum_congr rfl fun l hl => ?_
              have hI := Finset.mem_Icc.mp hl
              change x.1.val + 1 ≤ l ∧ l ≤ t.1.val - 1 at hI
              obtain ⟨z, ⟨hz, hzl⟩, _⟩ := r2.existsUnique_vertex
                (by change x.1.val ≤ l; omega) (by change l ≤ t.1.val; omega)
              change z.1.val = l at hzl
              have hzv := r2.vertexAtLayer_eq hz hzl
              have hlev : layerLevel (r2.vertexAtLayer l).1.val ≤ k * Δ + j := by
                rw [hzv, hzl]
                exact layerLevel_of_strict_inBlock (j := 2 * q + 1) (by omega) (by omega)
              dsimp only [wJ1, wJ]
              rw [reachWeightStep_le_full G (j := j + 1) hj _ (by omega),
                reachWeightStep_le_full G (j := j) (by omega) _ hlev]
            have hxW : wJ1 x = cwHash m r ab.1.val ab.2.val (G.vertexIdx x) *
                (reachGamma r) ^ j := by
              have hll : layerLevel x.1.val = k * Δ + j + 1 := by
                rw [hxL]; exact layerLevel_odd_mul_pow q (k * Δ + j)
              have hx0 : x.1.val ≠ 0 := by omega
              have hxd : x.1.val ≠ G.depth := by have := t.1.isLt; omega
              have hw0x : w0 x = 0 := by
                dsimp only [w0, reachWeightV, reachWeight]
                have hgt : hs.length * Δ < layerLevel x.1.val := by dsimp only [k] at hll; omega
                simp [hgt]
              have hstx : reachWeightStep G Δ r k (j + 1) hNew x =
                  cwHash m r ab.1.val ab.2.val (G.vertexIdx x) * (reachGamma r) ^ j := by
                unfold reachWeightStep
                have h1 : ¬(layerLevel x.1.val ≤ k * Δ) := by omega
                have h2 : ¬(k * Δ + (j + 1) < layerLevel x.1.val) := by omega
                have hsub : layerLevel x.1.val - 1 - k * Δ = j := by omega
                simp only [hx0, hxd, h1, h2, or_self, ↓reduceIte, hsub]
                dsimp only [hNew]
                exact congrArg (· * (reachGamma r) ^ j) (hcw_seed ab (G.vertexIdx x))
              dsimp only [wJ1]; rw [hw0x, zero_add, hstx]
            rw [ha1, ha2, hxW]; ring
          obtain ⟨u, q1, q2, hEq1, huL⟩ :=
            p1.exists_eq_comp_of_layer (k := midL) hcross.1.le hcross.2.le
          obtain ⟨v, r1, r2, hEq2, hvL⟩ :=
            p2.exists_eq_comp_of_layer (k := midL) hcross.1.le hcross.2.le
          change u.1.val = midL at huL
          change v.1.val = midL at hvL
          have hq1_min : ∀ aP : G.toLayeredDigraph.Path s u,
              q1.internalWeight wJ ≤ aP.internalWeight wJ := by
            intro aP
            have hle := hp1 (aP.comp q2)
            rw [hwt_split p1 u q1 q2 hEq1 huL, hwt_split (aP.comp q2) u aP q2 rfl huL] at hle
            omega
          have hq2_min : ∀ aP : G.toLayeredDigraph.Path u t,
              q2.internalWeight wJ ≤ aP.internalWeight wJ := by
            intro aP
            have hle := hp1 (q1.comp aP)
            rw [hwt_split p1 u q1 q2 hEq1 huL, hwt_split (q1.comp aP) u q1 aP rfl huL] at hle
            omega
          have hr1_min : ∀ aP : G.toLayeredDigraph.Path s v,
              r1.internalWeight wJ ≤ aP.internalWeight wJ := by
            intro aP
            have hle := hp2 (aP.comp r2)
            rw [hwt_split p2 v r1 r2 hEq2 hvL, hwt_split (aP.comp r2) v aP r2 rfl hvL] at hle
            omega
          have hr2_min : ∀ aP : G.toLayeredDigraph.Path v t,
              r2.internalWeight wJ ≤ aP.internalWeight wJ := by
            intro aP
            have hle := hp2 (r1.comp aP)
            rw [hwt_split p2 v r1 r2 hEq2 hvL, hwt_split (r1.comp aP) v r1 aP rfl hvL] at hle
            omega
          have hq1_eq : q1.internalWeight wJ = minLayeredWeight G wJ s u := by
            obtain ⟨mP, hmP⟩ := exists_path_minLayeredWeight G wJ ⟨q1⟩
            exact le_antisymm (hmP ▸ hq1_min mP) (minLayeredWeight_le G wJ q1)
          have hq2_eq : q2.internalWeight wJ = minLayeredWeight G wJ u t := by
            obtain ⟨mP, hmP⟩ := exists_path_minLayeredWeight G wJ ⟨q2⟩
            exact le_antisymm (hmP ▸ hq2_min mP) (minLayeredWeight_le G wJ q2)
          have hr1_eq : r1.internalWeight wJ = minLayeredWeight G wJ s v := by
            obtain ⟨mP, hmP⟩ := exists_path_minLayeredWeight G wJ ⟨r1⟩
            exact le_antisymm (hmP ▸ hr1_min mP) (minLayeredWeight_le G wJ r1)
          have hr2_eq : r2.internalWeight wJ = minLayeredWeight G wJ v t := by
            obtain ⟨mP, hmP⟩ := exists_path_minLayeredWeight G wJ ⟨r2⟩
            exact le_antisymm (hmP ▸ hr2_min mP) (minLayeredWeight_le G wJ r2)
          have huv : u = v := by
            by_contra hne
            have hEqW : p1.internalWeight wJ1 = p2.internalWeight wJ1 :=
              le_antisymm (hp1 p2) (hp2 p1)
            rw [hwt_split p1 u q1 q2 hEq1 huL, hwt_split p2 v r1 r2 hEq2 hvL,
              hq1_eq, hq2_eq, hr1_eq, hr2_eq] at hEqW
            exact hnone (⟨j, by omega⟩, s, t, u, v)
              ⟨hne, huL.trans hvL.symm, by dsimp only; omega, by dsimp only; omega,
                ⟨q, hsB, htB, huL⟩, ⟨q1⟩, ⟨q2⟩, ⟨r1⟩, ⟨r2⟩, hEqW⟩
          subst huv
          have h1eq : q1 = r1 := hIsoJ (2 * q) s u ⟨hs'.1, by omega⟩ ⟨by omega, by omega⟩
            q1 r1 hq1_min hr1_min
          have h2eq : q2 = r2 := hIsoJ (2 * q + 1) u t ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            q2 r2 hq2_min hr2_min
          rw [hEq1, hEq2, h1eq, h2eq]
        · have hhalf :
              InBlock (k * Δ + j) (2 * q) s.1.val ∧ InBlock (k * Δ + j) (2 * q) t.1.val ∨
              InBlock (k * Δ + j) (2 * q + 1) s.1.val ∧
                InBlock (k * Δ + j) (2 * q + 1) t.1.val := by
            have hab := p1.layer_end
            change t.1.val = s.1.val + p1.length at hab
            unfold InBlock
            by_cases h1 : t.1.val ≤ midL
            · exact Or.inl ⟨⟨hs'.1, by omega⟩, ⟨by omega, h1⟩⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          have hagree : ∀ rP : G.toLayeredDigraph.Path s t,
              rP.internalWeight wJ1 = rP.internalWeight wJ := fun rP => by
            rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
              LayeredDigraph.Path.internalWeight_eq_sum_layers]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hI := Finset.mem_Icc.mp hl
            change s.1.val + 1 ≤ l ∧ l ≤ t.1.val - 1 at hI
            obtain ⟨z, ⟨hz, hzl⟩, _⟩ := rP.existsUnique_vertex
              (by change s.1.val ≤ l; omega) (by change l ≤ t.1.val; omega)
            change z.1.val = l at hzl
            have hzv := rP.vertexAtLayer_eq hz hzl
            have hlev : layerLevel (rP.vertexAtLayer l).1.val ≤ k * Δ + j := by
              rw [hzv, hzl]
              rcases hhalf with ⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩ | ⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩
              · exact layerLevel_of_strict_inBlock (j := 2 * q) (by omega) (by omega)
              · exact layerLevel_of_strict_inBlock (j := 2 * q + 1) (by omega) (by omega)
            dsimp only [wJ1, wJ]
            rw [reachWeightStep_le_full G (j := j + 1) hj _ (by omega),
              reachWeightStep_le_full G (j := j) (by omega) _ hlev]
          have hp1' : ∀ rP : G.toLayeredDigraph.Path s t,
              p1.internalWeight wJ ≤ rP.internalWeight wJ :=
            fun rP => by rw [← hagree p1, ← hagree rP]; exact hp1 rP
          have hp2' : ∀ rP : G.toLayeredDigraph.Path s t,
              p2.internalWeight wJ ≤ rP.internalWeight wJ :=
            fun rP => by rw [← hagree p2, ← hagree rP]; exact hp2 rP
          rcases hhalf with ⟨hs0, ht0⟩ | ⟨hs0, ht0⟩
          · exact hIsoJ (2 * q) s t hs0 ht0 p1 p2 hp1' hp2'
          · exact hIsoJ (2 * q + 1) s t hs0 ht0 p1 p2 hp1' hp2'
    have hFull := hIso Δ le_rfl
    have heq : reachWeightV G Δ r (hs ++ [hNew]) =
        fun x => w0 x + reachWeightStep G Δ r k Δ hNew x :=
      funext fun x => reachWeightV_append_eq G (r := r) hΔ hs hNew x
    have hkΔ : k * Δ + Δ = (k + 1) * Δ := by ring
    rw [heq, ← hkΔ] at hab
    exact hab hFull
  -- Step 2: Each single `(j, s, t, u, v)` has `r * |BadQ| ≤ M` by perturbation + universal hashing.
  have hEach : ∀ tup : Fin Δ × V × V × V × V,
      r * (Finset.univ.filter (BadQ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2)).card ≤
        cwSeedSpace m r := by
    rintro ⟨j, s, t, u, v⟩
    by_cases hvalid : u ≠ v ∧ u.1.val = v.1.val ∧ s.1.val < u.1.val ∧ u.1.val < t.1.val ∧
        (∃ q, InBlock (k * Δ + (j.val + 1)) q s.1.val ∧ InBlock (k * Δ + (j.val + 1)) q t.1.val ∧
          u.1.val = (2 * q + 1) * 2 ^ (k * Δ + j.val)) ∧
        Nonempty (G.toLayeredDigraph.Path s u) ∧ Nonempty (G.toLayeredDigraph.Path u t) ∧
        Nonempty (G.toLayeredDigraph.Path s v) ∧ Nonempty (G.toLayeredDigraph.Path v t)
    · rcases hvalid with ⟨huv, huvL, hsu, hut, ⟨q, hsB, htB, huM⟩, hPsu, hPut, hPsv, hPvt⟩
      set B₁ := minLayeredWeight G w0 s u + minLayeredWeight G w0 u t
      set B₂ := minLayeredWeight G w0 s v + minLayeredWeight G w0 v t
      set P := 2 * shiftBound r (reachGamma r) j.val
      have hP : 2 * P < (reachGamma r) ^ j.val := two_mul_shiftBound_lt_pow hr j.val
      obtain ⟨δ, hδ⟩ := exists_unique_shift_of_perturbation (B₁ := B₁) (B₂ := B₂) hP
      have hL : q * 2 ^ (k * Δ + (j.val + 1)) = (2 * q) * 2 ^ (k * Δ + j.val) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      have hR : (q + 1) * 2 ^ (k * Δ + (j.val + 1)) = (2 * q + 2) * 2 ^ (k * Δ + j.val) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      have hR1 : (2 * q + 1 + 1) * 2 ^ (k * Δ + j.val) =
          (2 * q + 2) * 2 ^ (k * Δ + j.val) := by ring
      have hs' : (2 * q) * 2 ^ (k * Δ + j.val) ≤ s.1.val := by simpa only [InBlock, hL] using hsB.1
      have ht' : t.1.val ≤ (2 * q + 2) * 2 ^ (k * Δ + j.val) := by
        simpa only [InBlock, hR] using htB.2
      have hFilter : (Finset.univ.filter (BadQ j s t u v)) ⊆
          Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
            ((cwHash m r ab.1.val ab.2.val (G.vertexIdx u) : ℕ) : ℤ) =
              δ + ((cwHash m r ab.1.val ab.2.val (G.vertexIdx v) : ℕ) : ℤ) := by
        intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        set hNew := ab.1.val * p + ab.2.val
        let wJ := fun x => w0 x + reachWeightStep G Δ r k j.val hNew x
        have hMinBound : ∀ {q0 : ℕ} {a b : V},
            InBlock (k * Δ + j.val) q0 a.1.val → InBlock (k * Δ + j.val) q0 b.1.val →
            Nonempty (G.toLayeredDigraph.Path a b) →
            minLayeredWeight G w0 a b ≤ minLayeredWeight G wJ a b ∧
            minLayeredWeight G wJ a b ≤
              minLayeredWeight G w0 a b + shiftBound r (reachGamma r) j.val := by
          intro q0 a b ha0 hb0 hne
          have hadd : ∀ pP : G.toLayeredDigraph.Path a b,
              pP.internalWeight wJ =
                pP.internalWeight w0 + pP.internalWeight (reachWeightStep G Δ r k j.val hNew) := by
            intro pP
            rw [LayeredDigraph.Path.internalWeight_eq_sum_layers,
              LayeredDigraph.Path.internalWeight_eq_sum_layers,
              LayeredDigraph.Path.internalWeight_eq_sum_layers, ← Finset.sum_add_distrib]
          constructor
          · obtain ⟨pJ, hpJ⟩ := exists_path_minLayeredWeight G wJ hne
            have := minLayeredWeight_le G w0 pJ
            rw [← hpJ, hadd pJ]; omega
          · obtain ⟨p0, hp0⟩ := exists_path_minLayeredWeight G w0 hne
            have hle := minLayeredWeight_le G wJ p0
            have hsh := internalWeight_reachWeightStep_le G (Δ := Δ) (r := r) (k := k)
              (hNew := hNew) (by omega) j.val j.isLt.le q0 a b ha0 hb0 p0
            have hp0' : p0.internalWeight wJ = minLayeredWeight G w0 a b +
                p0.internalWeight (reachWeightStep G Δ r k j.val hNew) := by
              rw [hadd p0, hp0]
            omega
        have hb1 := hMinBound (q0 := 2 * q) ⟨hs', by omega⟩ ⟨by omega, by omega⟩ hPsu
        have hb2 := hMinBound (q0 := 2 * q + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hPut
        have hb3 := hMinBound (q0 := 2 * q) ⟨hs', by omega⟩ ⟨by omega, by omega⟩ hPsv
        have hb4 := hMinBound (q0 := 2 * q + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hPvt
        exact hδ (minLayeredWeight G wJ s u + minLayeredWeight G wJ u t)
          (minLayeredWeight G wJ s v + minLayeredWeight G wJ v t)
          (cwHash m r ab.1.val ab.2.val (G.vertexIdx u))
          (cwHash m r ab.1.val ab.2.val (G.vertexIdx v))
          (by omega) (by omega) (by omega) (by omega) hab.2.2.2.2.2.2.2.2.2
      exact (Nat.mul_le_mul_left r (Finset.card_le_card hFilter)).trans
        (universal_hashing_lemma (by omega) (G.vertexIdx_lt u) (G.vertexIdx_lt v)
          (fun h => huv (G.vertexIdx_injective h)) δ)
    · have hemp : Finset.univ.filter (BadQ j s t u v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ab _ hbad
        exact hvalid ⟨hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2.1,
          hbad.2.2.2.2.1, hbad.2.2.2.2.2.1, hbad.2.2.2.2.2.2.1,
          hbad.2.2.2.2.2.2.2.1, hbad.2.2.2.2.2.2.2.2.1⟩
      rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  -- Step 3: Union bound over `Fin Δ × V × V × V × V`.
  refine le_trans (le_of_eq (congrArg (fun s : Finset (Fin (p - 1) × Fin p) => r * s.card)
    (Finset.filter_congr_decidable ..))) ?_
  calc r * (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
          ¬ IsMinIsolatingBlocks G (reachWeightV G Δ r (hs ++ [ab.1.val * p + ab.2.val]))
            ((hs.length + 1) * Δ)).card
      ≤ r * (Finset.univ.biUnion fun tup : Fin Δ × V × V × V × V =>
          Finset.univ.filter (BadQ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2)).card :=
        Nat.mul_le_mul_left r (Finset.card_le_card hSub)
    _ ≤ r * ∑ tup : Fin Δ × V × V × V × V,
          (Finset.univ.filter (BadQ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2)).card :=
        Nat.mul_le_mul_left r Finset.card_biUnion_le
    _ = ∑ tup : Fin Δ × V × V × V × V,
          r * (Finset.univ.filter (BadQ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _tup : Fin Δ × V × V × V × V, cwSeedSpace m r :=
        Finset.sum_le_sum fun tup _ => hEach tup
    _ = Fintype.card (Fin Δ × V × V × V × V) * cwSeedSpace m r := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Δ * m ^ 4 * cwSeedSpace m r := by
        simp only [Fintype.card_prod, Fintype.card_fin, hcardV]; ring

end BlockSystemIsolation

end Papers.arxiv_2512_09374
