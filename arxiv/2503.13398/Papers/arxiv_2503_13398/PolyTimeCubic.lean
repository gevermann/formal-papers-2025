module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.CubicVertexCover
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Reduction from Independent Set to Cubic Vertex Cover

Formalizes the polynomial-time reduction of Garey, Johnson, and Stockmeyer (1976) from
`Computability.independentSetLanguage` to `cubicVertexCoverLanguage` cited in Section 3 of
De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, line 432).

## Main declarations

- `Papers.arxiv_2503_13398.independentSetToCubicVertexCover`
- `Papers.arxiv_2503_13398.isCubicFinGraph_independentSetToCubicVertexCover`
- `Papers.arxiv_2503_13398.independentSetToCubicVertexCover_mem_iff`
- `Papers.arxiv_2503_13398.computableInPolyTime_independentSetToCubicVertexCover`
- `Papers.arxiv_2503_13398.polyTimeManyOneReducible_independentSet_cubicVertexCover`

## Source correspondence

- `main.tex` (Section 3, line 432, Garey–Johnson–Stockmeyer 1976).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 1: Cycle-and-Gadget Cubic Graph Construction -/

/-- Whether cycle vertex `idx = u * (2 * N + 4) + t` carries a cross-edge `(u, 2v) ↔ (v, 2u)` for
an edge `{u, v}` of `G`. -/
noncomputable def hasCrossEdge (G : SimpleGraph.FinGraph) (idx : ℕ) : Bool :=
  let _ := Classical.decRel G.2.Adj
  let N := G.1; let L := 2 * N + 4; let u := idx / L; let t := idx % L
  if hu : u < N then
    if hv : t / 2 < N then
      decide (t % 2 = 0) && decide (t / 2 ≠ u) && decide (G.2.Adj ⟨u, hu⟩ ⟨t / 2, hv⟩)
    else false
  else false

/-- Whether cycle offset `idx % (2 * N + 4)` is an endpoint of the internal cycle chord
`{(u, 2N + 1), (u, 2N + 3)}`. -/
def hasChord (N idx : ℕ) : Bool :=
  let t := idx % (2 * N + 4)
  decide (t = 2 * N + 1) || decide (t = 2 * N + 3)

/-- Whether cycle vertex `idx` has degree `2` before attaching cubic-completion gadgets. -/
noncomputable def isDeg2 (G : SimpleGraph.FinGraph) (idx : ℕ) : Bool :=
  !(hasCrossEdge G idx) && !(hasChord G.1 idx)

/-- Number of degree-`2` cycle vertices strictly preceding `idx`. -/
noncomputable def deg2Idx (G : SimpleGraph.FinGraph) (idx : ℕ) : ℕ :=
  ((List.range idx).filter (isDeg2 G)).length

/-- Total number of degree-`2` cycle vertices across all `N * (2 * N + 4)` cycle vertices. -/
noncomputable def totalDeg2 (G : SimpleGraph.FinGraph) : ℕ :=
  ((List.range (G.1 * (2 * G.1 + 4))).filter (isDeg2 G)).length

/-- Internal adjacency on the `5`-vertex cubic-completion gadget `{0, 1, 2, 3, 4}`. -/
def gadgetRel (r₁ r₂ : ℕ) : Bool :=
  (decide (r₁ = 0) && (decide (r₂ = 1) || decide (r₂ = 2))) ||
    ((decide (r₁ = 1) || decide (r₁ = 2)) &&
      (decide (r₂ = 0) || decide (r₂ = 3) || decide (r₂ = 4))) ||
    (decide (r₁ = 3) && (decide (r₂ = 1) || decide (r₂ = 2) || decide (r₂ = 4))) ||
    (decide (r₁ = 4) && (decide (r₂ = 1) || decide (r₂ = 2) || decide (r₂ = 3)))

/-- Cycle, cross-edge, and internal chord adjacency among cycle vertices `x, y < N * (2N + 4)`. -/
noncomputable def cyclePartAdj (G : SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  let N := G.1; let L := 2 * N + 4; let P := N * L
  let ux := x / L; let tx := x % L; let uy := y / L; let ty := y % L
  decide (x < P) && decide (y < P) &&
    ((decide (ux = uy) && (decide ((tx + 1) % L = ty) || decide ((ty + 1) % L = tx))) ||
      (hasCrossEdge G x && decide (y = (tx / 2) * L + 2 * ux)) ||
      (decide (ux = uy) &&
        ((decide (tx = 2 * N + 1) && decide (ty = 2 * N + 3)) ||
          (decide (tx = 2 * N + 3) && decide (ty = 2 * N + 1)))))

/-- Directed bridge from a degree-`2` cycle vertex `x < P` to its gadget root `P + 5 * deg2Idx`. -/
noncomputable def bridgePartAdj (G : SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  let P := G.1 * (2 * G.1 + 4)
  decide (x < P) && decide (P ≤ y) && isDeg2 G x && decide (y = P + 5 * deg2Idx G x)

/-- Internal adjacency within `5`-vertex cubic-completion gadgets `P ≤ x, y`. -/
def gadgetPartAdj (P x y : ℕ) : Bool :=
  decide (P ≤ x) && decide (P ≤ y) &&
    decide ((x - P) / 5 = (y - P) / 5) && gadgetRel ((x - P) % 5) ((y - P) % 5)

/-- Symmetric irreflexive Boolean adjacency predicate on `0 .. N * (2N + 4) + 5 * totalDeg2 G - 1`.
-/
noncomputable def cubicGadgetAdj (G : SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  cyclePartAdj G x y || bridgePartAdj G x y || bridgePartAdj G y x ||
    gadgetPartAdj (G.1 * (2 * G.1 + 4)) x y

private lemma cycle_lt_prod {N u t : ℕ} (hu : u < N) (ht : t < 2 * N + 4) :
    u * (2 * N + 4) + t < N * (2 * N + 4) := by
  have : (u + 1) * (2 * N + 4) ≤ N * (2 * N + 4) := Nat.mul_le_mul_right _ hu
  have : u * (2 * N + 4) + (2 * N + 4) = (u + 1) * (2 * N + 4) := by ring
  omega

private lemma gadget_lt_total {P M k r : ℕ} (hk : k < M) (hr : r < 5) :
    P + 5 * k + r < P + 5 * M := by
  have : (k + 1) * 5 ≤ M * 5 := Nat.mul_le_mul_right 5 hk; omega

private lemma mul_add_div_eq {q L r : ℕ} (hr : r < L) : (q * L + r) / L = q := by
  rw [Nat.mul_comm q L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_eq {q L r : ℕ} (hr : r < L) : (q * L + r) % L = r := by
  rw [Nat.mul_comm q L, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma mod_succ_eq {L a : ℕ} (ha : a < L) :
    (a + 1) % L = if a + 1 = L then 0 else a + 1 := by
  split_ifs with hl
  · rw [hl, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_prev_eq {L a : ℕ} (hL : 4 ≤ L) (ha : a < L) :
    (a + L - 1) % L = if a = 0 then L - 1 else a - 1 := by
  split_ifs with h0
  · subst h0; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)]
  · rw [show a + L - 1 = L + (a - 1) by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)

private lemma hasCrossEdge_eq_true_iff (G : SimpleGraph.FinGraph) (x : ℕ) :
    hasCrossEdge G x = true ↔
      ∃ (hu : x / (2 * G.1 + 4) < G.1) (hv : (x % (2 * G.1 + 4)) / 2 < G.1),
        (x % (2 * G.1 + 4)) % 2 = 0 ∧ (x % (2 * G.1 + 4)) / 2 ≠ x / (2 * G.1 + 4) ∧
        G.2.Adj ⟨x / (2 * G.1 + 4), hu⟩ ⟨(x % (2 * G.1 + 4)) / 2, hv⟩ := by
  classical
  dsimp only [hasCrossEdge]; split_ifs with hu hv
  · simp only [Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hu, hv, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · simp [hv]
  · simp [hu]

private abbrev CubicAdjProp (G : SimpleGraph.FinGraph) (x y : ℕ) : Prop :=
  (x < G.1 * (2 * G.1 + 4) ∧ y < G.1 * (2 * G.1 + 4) ∧
    ((x / (2 * G.1 + 4) = y / (2 * G.1 + 4) ∧
        ((x % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) = y % (2 * G.1 + 4) ∨
          (y % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) = x % (2 * G.1 + 4))) ∨
      (hasCrossEdge G x = true ∧
        y = (x % (2 * G.1 + 4) / 2) * (2 * G.1 + 4) + 2 * (x / (2 * G.1 + 4))) ∨
      (x / (2 * G.1 + 4) = y / (2 * G.1 + 4) ∧
        ((x % (2 * G.1 + 4) = 2 * G.1 + 1 ∧ y % (2 * G.1 + 4) = 2 * G.1 + 3) ∨
          (x % (2 * G.1 + 4) = 2 * G.1 + 3 ∧ y % (2 * G.1 + 4) = 2 * G.1 + 1))))) ∨
  (x < G.1 * (2 * G.1 + 4) ∧ G.1 * (2 * G.1 + 4) ≤ y ∧
    isDeg2 G x = true ∧ y = G.1 * (2 * G.1 + 4) + 5 * deg2Idx G x) ∨
  (y < G.1 * (2 * G.1 + 4) ∧ G.1 * (2 * G.1 + 4) ≤ x ∧
    isDeg2 G y = true ∧ x = G.1 * (2 * G.1 + 4) + 5 * deg2Idx G y) ∨
  (G.1 * (2 * G.1 + 4) ≤ x ∧ G.1 * (2 * G.1 + 4) ≤ y ∧
    (x - G.1 * (2 * G.1 + 4)) / 5 = (y - G.1 * (2 * G.1 + 4)) / 5 ∧
    gadgetRel ((x - G.1 * (2 * G.1 + 4)) % 5) ((y - G.1 * (2 * G.1 + 4)) % 5) = true)

private lemma cubicGadgetAdj_eq_true_iff (G : SimpleGraph.FinGraph) (x y : ℕ) :
    cubicGadgetAdj G x y = true ↔ CubicAdjProp G x y := by
  simp only [cubicGadgetAdj, cyclePartAdj, bridgePartAdj, gadgetPartAdj, CubicAdjProp,
    Bool.or_assoc, Bool.and_assoc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private lemma hasCrossEdge_partner {G : SimpleGraph.FinGraph} {x : ℕ}
    (hce : hasCrossEdge G x = true) :
    let L := 2 * G.1 + 4; let y := (x % L / 2) * L + 2 * (x / L)
    y < G.1 * L ∧ hasCrossEdge G y = true ∧ (y % L / 2) * L + 2 * (y / L) = x := by
  obtain ⟨hu, hv, heven, hne, hadj⟩ := (hasCrossEdge_eq_true_iff G x).mp hce
  have hy_div : ((x % (2 * G.1 + 4) / 2) * (2 * G.1 + 4) + 2 * (x / (2 * G.1 + 4))) /
      (2 * G.1 + 4) = x % (2 * G.1 + 4) / 2 := mul_add_div_eq (by omega)
  have hy_mod : ((x % (2 * G.1 + 4) / 2) * (2 * G.1 + 4) + 2 * (x / (2 * G.1 + 4))) %
      (2 * G.1 + 4) = 2 * (x / (2 * G.1 + 4)) := mul_add_mod_eq (by omega)
  refine ⟨cycle_lt_prod hv (by omega), (hasCrossEdge_eq_true_iff G _).mpr ?_, ?_⟩
  · refine ⟨by rw [hy_div]; exact hv, by rw [hy_mod]; omega, by rw [hy_mod]; omega,
      by rw [hy_div, hy_mod]; omega, ?_⟩
    have h1 : (⟨((x % (2 * G.1 + 4) / 2) * (2 * G.1 + 4) + 2 * (x / (2 * G.1 + 4))) /
        (2 * G.1 + 4), by rw [hy_div]; exact hv⟩ : Fin G.1) = ⟨x % (2 * G.1 + 4) / 2, hv⟩ :=
      Fin.ext hy_div
    have h2_val : ((x % (2 * G.1 + 4) / 2) * (2 * G.1 + 4) + 2 * (x / (2 * G.1 + 4))) %
        (2 * G.1 + 4) / 2 = x / (2 * G.1 + 4) := by rw [hy_mod]; omega
    have h2 : (⟨((x % (2 * G.1 + 4) / 2) * (2 * G.1 + 4) + 2 * (x / (2 * G.1 + 4))) %
        (2 * G.1 + 4) / 2, by rw [hy_mod]; omega⟩ : Fin G.1) = ⟨x / (2 * G.1 + 4), hu⟩ :=
      Fin.ext h2_val
    rw [h1, h2]; exact hadj.symm
  · rw [hy_div, hy_mod, Nat.mul_div_right _ (by omega)]
    have hdm := Nat.div_add_mod x (2 * G.1 + 4)
    rw [Nat.mul_comm] at hdm
    omega

private lemma gadgetRel_symm {r₁ r₂ : ℕ} (h₁ : r₁ < 5) (h₂ : r₂ < 5) :
    gadgetRel r₁ r₂ = gadgetRel r₂ r₁ := by interval_cases r₁ <;> interval_cases r₂ <;> rfl

private lemma gadgetRel_nonzero_iff {r m : ℕ} (hr0 : r ≠ 0) (hr : r < 5) (hm : m < 5) :
    gadgetRel r m = true ↔
      m = (if r = 1 ∨ r = 2 then 0 else 1) ∨
      m = (if r = 1 ∨ r = 2 then 3 else 2) ∨
      m = (if r = 4 then 3 else 4) := by
  have hr14 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr14 with rfl | rfl | rfl | rfl <;> interval_cases m <;> simp [gadgetRel]

private lemma cubicGadgetAdj_symm (G : SimpleGraph.FinGraph) (x y : ℕ) :
    cubicGadgetAdj G x y = cubicGadgetAdj G y x := by
  apply Bool.eq_iff_iff.mpr; simp only [cubicGadgetAdj_eq_true_iff]
  suffices h : ∀ a b : ℕ, CubicAdjProp G a b → CubicAdjProp G b a from ⟨h x y, h y x⟩
  rintro a b (⟨ha, hb, ⟨hu, hs⟩ | ⟨hc, hp⟩ | ⟨hu, hch⟩⟩ | h2 | h3 | ⟨h1, h2, hk, hr⟩)
  · exact Or.inl ⟨hb, ha, Or.inl ⟨hu.symm, hs.symm⟩⟩
  · obtain ⟨_, hc', hp'⟩ := hasCrossEdge_partner hc
    exact Or.inl ⟨hb, ha, Or.inr (Or.inl ⟨hp.symm ▸ hc', hp.symm ▸ hp'.symm⟩)⟩
  · exact Or.inl ⟨hb, ha, Or.inr (Or.inr ⟨hu.symm,
      hch.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩)⟩
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, hk.symm,
      (gadgetRel_symm (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).symm.trans hr⟩))

private lemma cubicGadgetAdj_irrefl (G : SimpleGraph.FinGraph) (x : ℕ) :
    cubicGadgetAdj G x x = false := by
  rw [Bool.eq_false_iff, ne_eq, cubicGadgetAdj_eq_true_iff]
  rintro (⟨_, _, ⟨_, hs⟩ | ⟨hce, heq⟩ | ⟨_, hch⟩⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, hr⟩)
  · have hmod := Nat.mod_lt x (by omega : 0 < 2 * G.1 + 4)
    have hstep : (x % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) ≠ x % (2 * G.1 + 4) := by
      rw [mod_succ_eq hmod]; split_ifs <;> omega
    omega
  · obtain ⟨_, hv, _, hne, _⟩ := (hasCrossEdge_eq_true_iff G x).mp hce
    have hdiv := congrArg (· / (2 * G.1 + 4)) heq
    rw [mul_add_div_eq (by omega)] at hdiv; exact hne hdiv.symm
  · omega
  · omega
  · omega
  · simp [gadgetRel] at hr; omega

/-- The $3$-regular gadget graph constructed from `G : SimpleGraph.FinGraph`. -/
noncomputable def cubicGadgetGraph (G : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨G.1 * (2 * G.1 + 4) + 5 * totalDeg2 G,
    { Adj := fun x y ↦ cubicGadgetAdj G x.1 y.1 = true
      symm := ⟨fun x y h ↦ by rw [cubicGadgetAdj_symm]; exact h⟩
      loopless := ⟨fun x h ↦ by rw [cubicGadgetAdj_irrefl] at h; cases h⟩ }⟩

/-- Garey–Johnson–Stockmeyer (1976) reduction from `independentSetLanguage` to
`cubicVertexCoverLanguage`. -/
noncomputable def independentSetToCubicVertexCover (I : IndependentSetInstance) :
    IndependentSetInstance :=
  if I.1.1 < I.2 then ⟨k4FinGraph, 2⟩
  else if I.2 = 0 then ⟨k4FinGraph, 3⟩
  else (cubicGadgetGraph I.1, (I.1.1 - I.2) + I.1.1 * (I.1.1 + 2) + 3 * totalDeg2 I.1)

/-! ### Section 2: Proof of $3$-Regularity (`IsCubicFinGraph`) -/

/-- Strict monotonicity of filtered prefix counts on `List.range`. -/
lemma filter_range_lt_of_true {p : ℕ → Bool} {n x : ℕ} (hxn : x < n) (hx : p x = true) :
    ((List.range x).filter p).length < ((List.range n).filter p).length := by
  obtain ⟨m, rfl⟩ : ∃ m, n = x + (m + 1) := ⟨n - x - 1, by omega⟩
  rw [List.range_add, List.filter_append, List.length_append]
  have hpos : 0 < (((List.range (m + 1)).map (x + ·)).filter p).length := by
    rw [List.length_pos_iff]; intro hemp
    have hmem : x ∈ ((List.range (m + 1)).map (x + ·)).filter p := by simp [hx]
    rw [hemp] at hmem; cases hmem
  omega

private lemma exists_unique_rank_lt {p : ℕ → Bool} {n k : ℕ}
    (hk : k < ((List.range n).filter p).length) :
    ∃! x : ℕ, x < n ∧ p x = true ∧ ((List.range x).filter p).length = k := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append] at hk
    by_cases hpn : p n = true
    · have h1 : ([n].filter p).length = 1 := by simp [hpn]
      by_cases hkn : k = ((List.range n).filter p).length
      · subst hkn; refine ⟨n, ⟨Nat.lt_succ_self n, hpn, rfl⟩, fun y ⟨hyn, hpy, hry⟩ ↦ ?_⟩
        by_contra hne; have := filter_range_lt_of_true (n := n) (by omega) hpy; omega
      · obtain ⟨x, ⟨hxn, hpx, hrx⟩, huniq⟩ := ih (k := k) (by omega)
        refine ⟨x, ⟨Nat.lt_succ_of_lt hxn, hpx, hrx⟩, fun y ⟨hyn, hpy, hry⟩ ↦ ?_⟩
        by_cases hyn' : y = n
        · subst hyn'; exact absurd hry.symm hkn
        · exact huniq y ⟨by omega, hpy, hry⟩
    · have hpnf : p n = false := Bool.eq_false_iff.mpr hpn
      have h0 : ([n].filter p).length = 0 := by simp [hpnf]
      obtain ⟨x, ⟨hxn, hpx, hrx⟩, huniq⟩ := ih (k := k) (by omega)
      refine ⟨x, ⟨Nat.lt_succ_of_lt hxn, hpx, hrx⟩, fun y ⟨hyn, hpy, hry⟩ ↦ ?_⟩
      have hne : y ≠ n := fun heq ↦ by subst heq; rw [hpy] at hpnf; cases hpnf
      exact huniq y ⟨by omega, hpy, hry⟩

private lemma cycle_mod_neighbors_iff {L t t' : ℕ} (hL : 4 ≤ L) (ht : t < L) (ht' : t' < L) :
    ((t + 1) % L = t' ∨ (t' + 1) % L = t) ↔ (t' = (t + 1) % L ∨ t' = (t + L - 1) % L) := by
  rw [mod_succ_eq ht, mod_succ_eq ht', mod_prev_eq hL ht]; split_ifs <;> omega

private lemma degree_eq_three_of_adj_iff (G : SimpleGraph.FinGraph) (v w₁ w₂ w₃ : Fin G.1)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hiff : ∀ w : Fin G.1, G.2.Adj v w ↔ w = w₁ ∨ w = w₂ ∨ w = w₃) :
    (let _ := Classical.decRel G.2.Adj; G.2.degree v) = 3 := by
  classical
  have hset : G.2.neighborFinset v = ({w₁, w₂, w₃} : Finset (Fin G.1)) := by
    ext w; rw [SimpleGraph.mem_neighborFinset]; simp [hiff w]
  rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem, Finset.card_pair h23]
  simp [h12, h13]

/-- Every graph `cubicGadgetGraph G` is $3$-regular (`IsCubicFinGraph`). -/
theorem isCubicFinGraph_cubicGadgetGraph (G : SimpleGraph.FinGraph) :
    IsCubicFinGraph (cubicGadgetGraph G) := by
  intro v
  by_cases hvP : v.1 < G.1 * (2 * G.1 + 4)
  · have huN : v.1 / (2 * G.1 + 4) < G.1 :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm G.1 (2 * G.1 + 4) ▸ hvP)
    have htL : v.1 % (2 * G.1 + 4) < 2 * G.1 + 4 := Nat.mod_lt v.1 (by omega)
    have hw1P : (v.1 / (2 * G.1 + 4)) * (2 * G.1 + 4) + (v.1 % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) <
        G.1 * (2 * G.1 + 4) := cycle_lt_prod huN (Nat.mod_lt _ (by omega))
    have hw2P : (v.1 / (2 * G.1 + 4)) * (2 * G.1 + 4) +
        (v.1 % (2 * G.1 + 4) + (2 * G.1 + 4) - 1) % (2 * G.1 + 4) <
        G.1 * (2 * G.1 + 4) := cycle_lt_prod huN (Nat.mod_lt _ (by omega))
    let w₁ : Fin (cubicGadgetGraph G).1 :=
      ⟨(v.1 / (2 * G.1 + 4)) * (2 * G.1 + 4) + (v.1 % (2 * G.1 + 4) + 1) % (2 * G.1 + 4),
        by dsimp [cubicGadgetGraph]; omega⟩
    let w₂ : Fin (cubicGadgetGraph G).1 :=
      ⟨(v.1 / (2 * G.1 + 4)) * (2 * G.1 + 4) +
        (v.1 % (2 * G.1 + 4) + (2 * G.1 + 4) - 1) % (2 * G.1 + 4),
        Nat.lt_of_lt_of_le hw2P (Nat.le_add_right _ _)⟩
    have hw1_div : w₁.1 / (2 * G.1 + 4) = v.1 / (2 * G.1 + 4) :=
      mul_add_div_eq (Nat.mod_lt _ (by omega))
    have hw2_div : w₂.1 / (2 * G.1 + 4) = v.1 / (2 * G.1 + 4) :=
      mul_add_div_eq (Nat.mod_lt _ (by omega))
    have hw1_mod : w₁.1 % (2 * G.1 + 4) = (v.1 % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) :=
      mul_add_mod_eq (Nat.mod_lt _ (by omega))
    have hw2_mod : w₂.1 % (2 * G.1 + 4) =
        (v.1 % (2 * G.1 + 4) + (2 * G.1 + 4) - 1) % (2 * G.1 + 4) :=
      mul_add_mod_eq (Nat.mod_lt _ (by omega))
    have h12 : w₁ ≠ w₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [w₁, w₂] at this
      rw [mod_succ_eq htL, mod_prev_eq (by omega) htL] at this; split_ifs at this <;> omega
    have hcyc_iff : ∀ w : Fin (cubicGadgetGraph G).1,
        (v.1 / (2 * G.1 + 4) = w.1 / (2 * G.1 + 4) ∧
          ((v.1 % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) = w.1 % (2 * G.1 + 4) ∨
            (w.1 % (2 * G.1 + 4) + 1) % (2 * G.1 + 4) = v.1 % (2 * G.1 + 4))) ↔
          (w = w₁ ∨ w = w₂) := by
      intro w
      rw [cycle_mod_neighbors_iff (by omega : 4 ≤ 2 * G.1 + 4) htL (Nat.mod_lt w.1 (by omega))]
      refine ⟨?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨hw1_div.symm, Or.inl hw1_mod⟩)
        (fun h ↦ h ▸ ⟨hw2_div.symm, Or.inr hw2_mod⟩)⟩
      rintro ⟨hd, hm | hm⟩
      · left; ext; dsimp only [w₁]
        have h := Nat.div_add_mod w.1 (2 * G.1 + 4)
        rw [← hd, hm, Nat.mul_comm] at h; exact h.symm
      · right; ext; dsimp only [w₂]
        have h := Nat.div_add_mod w.1 (2 * G.1 + 4)
        rw [← hd, hm, Nat.mul_comm] at h; exact h.symm
    have hcyc12 : ∀ w : Fin (cubicGadgetGraph G).1,
        w = w₁ ∨ w = w₂ → (cubicGadgetGraph G).2.Adj v w := by
      rintro w (rfl | rfl) <;> dsimp only [cubicGadgetGraph] <;> rw [cubicGadgetAdj_eq_true_iff]
      · exact Or.inl ⟨hvP, hw1P, Or.inl ((hcyc_iff w₁).mpr (Or.inl rfl))⟩
      · exact Or.inl ⟨hvP, hw2P, Or.inl ((hcyc_iff w₂).mpr (Or.inr rfl))⟩
    by_cases hce : hasCrossEdge G v.1 = true
    · obtain ⟨_, hv_lt, _, hne, _⟩ := (hasCrossEdge_eq_true_iff G v.1).mp hce
      have hw3P : ((v.1 % (2 * G.1 + 4)) / 2) * (2 * G.1 + 4) + 2 * (v.1 / (2 * G.1 + 4)) <
          G.1 * (2 * G.1 + 4) := cycle_lt_prod hv_lt (by omega)
      let w₃ : Fin (cubicGadgetGraph G).1 :=
        ⟨((v.1 % (2 * G.1 + 4)) / 2) * (2 * G.1 + 4) + 2 * (v.1 / (2 * G.1 + 4)),
          Nat.lt_of_lt_of_le hw3P (Nat.le_add_right _ _)⟩
      have hw3_div : w₃.1 / (2 * G.1 + 4) = (v.1 % (2 * G.1 + 4)) / 2 := mul_add_div_eq (by omega)
      refine degree_eq_three_of_adj_iff (cubicGadgetGraph G) v w₁ w₂ w₃ h12
        (fun h ↦ hne (hw3_div.symm.trans ((congrArg (·.1 / (2 * G.1 + 4)) h).symm.trans hw1_div)))
        (fun h ↦ hne (hw3_div.symm.trans ((congrArg (·.1 / (2 * G.1 + 4)) h).symm.trans hw2_div)))
        fun w ↦ ?_
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (hcyc12 w ∘ Or.inl) (fun h ↦ h.elim
        (hcyc12 w ∘ Or.inr) fun h ↦ ?_)⟩
      · dsimp only [cubicGadgetGraph] at h; rw [cubicGadgetAdj_eq_true_iff] at h
        have hnd2 : isDeg2 G v.1 = false := by simp [isDeg2, hce]
        rcases h with ⟨_, _, h1 | ⟨_, h2⟩ | _⟩ | ⟨_, _, hd, _⟩ | _ | _
        · exact (hcyc_iff w).mp h1 |>.elim Or.inl (Or.inr ∘ Or.inl)
        · exact Or.inr (Or.inr (Fin.ext h2))
        · omega
        · rw [hd] at hnd2; cases hnd2
        · omega
        · omega
      · subst h; dsimp only [cubicGadgetGraph]; rw [cubicGadgetAdj_eq_true_iff]
        exact Or.inl ⟨hvP, hw3P, Or.inr (Or.inl ⟨hce, rfl⟩)⟩
    · by_cases hch : hasChord G.1 v.1 = true
      · have ht_ch : v.1 % (2 * G.1 + 4) = 2 * G.1 + 1 ∨ v.1 % (2 * G.1 + 4) = 2 * G.1 + 3 := by
          dsimp only [hasChord] at hch; simpa [Bool.or_eq_true] using hch
        let t' := if v.1 % (2 * G.1 + 4) = 2 * G.1 + 1 then 2 * G.1 + 3 else 2 * G.1 + 1
        have ht'L : t' < 2 * G.1 + 4 := by dsimp [t']; split_ifs <;> omega
        have hw3P : (v.1 / (2 * G.1 + 4)) * (2 * G.1 + 4) + t' < G.1 * (2 * G.1 + 4) :=
          cycle_lt_prod huN ht'L
        let w₃ : Fin (cubicGadgetGraph G).1 :=
          ⟨(v.1 / (2 * G.1 + 4)) * (2 * G.1 + 4) + t',
            Nat.lt_of_lt_of_le hw3P (Nat.le_add_right _ _)⟩
        have hw3_div : w₃.1 / (2 * G.1 + 4) = v.1 / (2 * G.1 + 4) := mul_add_div_eq ht'L
        have hw3_mod : w₃.1 % (2 * G.1 + 4) = t' := mul_add_mod_eq ht'L
        refine degree_eq_three_of_adj_iff (cubicGadgetGraph G) v w₁ w₂ w₃ h12
          (fun h ↦ by
            have hm := congrArg (·.1 % (2 * G.1 + 4)) h
            rw [hw1_mod, hw3_mod, mod_succ_eq htL] at hm
            dsimp only [t'] at hm; split_ifs at hm <;> omega)
          (fun h ↦ by
            have hm := congrArg (·.1 % (2 * G.1 + 4)) h
            rw [hw2_mod, hw3_mod, mod_prev_eq (by omega) htL] at hm
            dsimp only [t'] at hm; split_ifs at hm <;> omega) fun w ↦ ?_
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim (hcyc12 w ∘ Or.inl) (fun h ↦ h.elim
          (hcyc12 w ∘ Or.inr) fun h ↦ ?_)⟩
        · dsimp only [cubicGadgetGraph] at h; rw [cubicGadgetAdj_eq_true_iff] at h
          have hnd2 : isDeg2 G v.1 = false := by simp [isDeg2, hch]
          rcases h with ⟨_, _, h1 | ⟨hc', _⟩ | ⟨hu_eq, h3⟩⟩ | ⟨_, _, hd, _⟩ | _ | _
          · exact (hcyc_iff w).mp h1 |>.elim Or.inl (Or.inr ∘ Or.inl)
          · exact absurd hc' hce
          · right; right; ext; dsimp only [w₃, t']
            have hm := Nat.div_add_mod w.1 (2 * G.1 + 4)
            rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> split_ifs <;>
              (try omega) <;> rw [← hu_eq, Nat.mul_comm] at hm <;> rw [← h3b] <;> exact hm.symm
          · rw [hd] at hnd2; cases hnd2
          · omega
          · omega
        · subst h; dsimp only [cubicGadgetGraph]; rw [cubicGadgetAdj_eq_true_iff]
          exact Or.inl ⟨hvP, hw3P, Or.inr (Or.inr ⟨hw3_div.symm, by
            rw [hw3_mod]; dsimp only [t']; rcases ht_ch with ht1 | ht2 <;> split_ifs <;> omega⟩)⟩
      · have hdeg2 : isDeg2 G v.1 = true := by
          simp [isDeg2, Bool.eq_false_iff.mpr hce, Bool.eq_false_iff.mpr hch]
        let w₃ : Fin (cubicGadgetGraph G).1 :=
          ⟨G.1 * (2 * G.1 + 4) + 5 * deg2Idx G v.1,
            gadget_lt_total (filter_range_lt_of_true hvP hdeg2) (by omega : 0 < 5)⟩
        refine degree_eq_three_of_adj_iff (cubicGadgetGraph G) v w₁ w₂ w₃ h12
          (fun h ↦ by have := congrArg Fin.val h; dsimp only [w₁, w₃] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp only [w₂, w₃] at this; omega) fun w ↦ ?_
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim (hcyc12 w ∘ Or.inl) (fun h ↦ h.elim
          (hcyc12 w ∘ Or.inr) fun h ↦ ?_)⟩
        · dsimp only [cubicGadgetGraph] at h; rw [cubicGadgetAdj_eq_true_iff] at h
          rcases h with ⟨_, _, h1 | ⟨hc', _⟩ | ⟨_, hch'⟩⟩ | ⟨_, hw_ge, _, heq⟩ | _ | _
          · exact (hcyc_iff w).mp h1 |>.elim Or.inl (Or.inr ∘ Or.inl)
          · exact absurd hc' hce
          · dsimp only [hasChord] at hch
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hch; omega
          · exact Or.inr (Or.inr (Fin.ext heq))
          · omega
          · omega
        · subst h; dsimp only [cubicGadgetGraph]; rw [cubicGadgetAdj_eq_true_iff]
          exact Or.inr (Or.inl ⟨hvP, le_add_right le_rfl, hdeg2, rfl⟩)
  · have hv_ge : G.1 * (2 * G.1 + 4) ≤ v.1 := by omega
    have hk_lt : (v.1 - G.1 * (2 * G.1 + 4)) / 5 < totalDeg2 G :=
      Nat.div_lt_of_lt_mul (by have := v.2; dsimp [cubicGadgetGraph] at this; omega)
    have hr_lt : (v.1 - G.1 * (2 * G.1 + 4)) % 5 < 5 := Nat.mod_lt _ (by omega)
    let gVert (i : ℕ) (hi : i < 5) : Fin (cubicGadgetGraph G).1 :=
      ⟨G.1 * (2 * G.1 + 4) + 5 * ((v.1 - G.1 * (2 * G.1 + 4)) / 5) + i,
        gadget_lt_total hk_lt hi⟩
    have hg_adj : ∀ i (hi : i < 5), gadgetRel ((v.1 - G.1 * (2 * G.1 + 4)) % 5) i = true →
        (cubicGadgetGraph G).2.Adj v (gVert i hi) := fun i hi hrel ↦ by
      dsimp only [cubicGadgetGraph, gVert]; rw [cubicGadgetAdj_eq_true_iff]
      have hsub : G.1 * (2 * G.1 + 4) + 5 * ((v.1 - G.1 * (2 * G.1 + 4)) / 5) + i -
          G.1 * (2 * G.1 + 4) = ((v.1 - G.1 * (2 * G.1 + 4)) / 5) * 5 + i := by omega
      refine Or.inr (Or.inr (Or.inr ⟨hv_ge, by omega, ?_, ?_⟩))
      · rw [hsub, mul_add_div_eq hi]
      · rw [hsub, mul_add_mod_eq hi]; exact hrel
    have hg_eq : ∀ (w : Fin (cubicGadgetGraph G).1) (i : ℕ) (hi : i < 5),
        G.1 * (2 * G.1 + 4) ≤ w.1 →
        (w.1 - G.1 * (2 * G.1 + 4)) / 5 = (v.1 - G.1 * (2 * G.1 + 4)) / 5 →
        (w.1 - G.1 * (2 * G.1 + 4)) % 5 = i → w = gVert i hi := fun w i hi hw_ge hk_e hr_e ↦ by
      ext; dsimp only [gVert]; have hm := Nat.div_add_mod (w.1 - G.1 * (2 * G.1 + 4)) 5; omega
    have hg_ne : ∀ i j (hi : i < 5) (hj : j < 5), i ≠ j → gVert i hi ≠ gVert j hj :=
      fun i j hi hj hij h ↦ hij (by have := congrArg Fin.val h; dsimp only [gVert] at this; omega)
    by_cases hr0 : (v.1 - G.1 * (2 * G.1 + 4)) % 5 = 0
    · obtain ⟨x₀, ⟨hx₀P, hx₀d, hx₀r⟩, huniq⟩ := exists_unique_rank_lt hk_lt
      let w₃ : Fin (cubicGadgetGraph G).1 := ⟨x₀, by dsimp [cubicGadgetGraph]; omega⟩
      refine degree_eq_three_of_adj_iff (cubicGadgetGraph G) v
        (gVert 1 (by omega)) (gVert 2 (by omega)) w₃ (hg_ne 1 2 (by omega) (by omega) (by omega))
        (fun h ↦ by have := congrArg Fin.val h; dsimp only [gVert, w₃] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp only [gVert, w₃] at this; omega) fun w ↦ ?_
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · dsimp only [cubicGadgetGraph] at h; rw [cubicGadgetAdj_eq_true_iff] at h
        rcases h with _ | _ | ⟨hwP, _, hwd, heq⟩ | ⟨_, hw_ge, hk_eq, hrel⟩
        · omega
        · omega
        · right; right; ext; exact huniq w.1 ⟨hwP, hwd, by dsimp only [deg2Idx] at heq; omega⟩
        · have hmod_lt : (w.1 - G.1 * (2 * G.1 + 4)) % 5 < 5 := Nat.mod_lt _ (by omega)
          have h12 : (w.1 - G.1 * (2 * G.1 + 4)) % 5 = 1 ∨
              (w.1 - G.1 * (2 * G.1 + 4)) % 5 = 2 := by
            rw [hr0] at hrel; revert hrel
            generalize (w.1 - G.1 * (2 * G.1 + 4)) % 5 = m at hmod_lt ⊢
            interval_cases m <;> decide
          rcases h12 with h1 | h2
          · exact Or.inl (hg_eq w 1 (by omega) hw_ge hk_eq.symm h1)
          · exact Or.inr (Or.inl (hg_eq w 2 (by omega) hw_ge hk_eq.symm h2))
      · rcases h with rfl | rfl | rfl
        · exact hg_adj 1 (by omega) (by rw [hr0]; rfl)
        · exact hg_adj 2 (by omega) (by rw [hr0]; rfl)
        · dsimp only [cubicGadgetGraph]; rw [cubicGadgetAdj_eq_true_iff]
          exact Or.inr (Or.inr (Or.inl ⟨hx₀P, hv_ge, hx₀d, by dsimp only [w₃, deg2Idx]; omega⟩))
    · let r := (v.1 - G.1 * (2 * G.1 + 4)) % 5
      let a := if r = 1 ∨ r = 2 then 0 else 1
      let b := if r = 1 ∨ r = 2 then 3 else 2
      let c := if r = 4 then 3 else 4
      have ha : a < 5 := by dsimp [a]; split_ifs <;> omega
      have hb : b < 5 := by dsimp [b]; split_ifs <;> omega
      have hc : c < 5 := by dsimp [c]; split_ifs <;> omega
      refine degree_eq_three_of_adj_iff (cubicGadgetGraph G) v
        (gVert a ha) (gVert b hb) (gVert c hc)
        (hg_ne a b ha hb (by by_cases h12 : r = 1 ∨ r = 2 <;> simp [a, b, h12]))
        (hg_ne a c ha hc
          (by by_cases h12 : r = 1 ∨ r = 2 <;> by_cases h4 : r = 4 <;>
            simp [a, c, h12, h4]))
        (hg_ne b c hb hc
          (by by_cases h12 : r = 1 ∨ r = 2 <;> by_cases h4 : r = 4 <;>
            simp [b, c, h12, h4])) fun w ↦ ?_
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · dsimp only [cubicGadgetGraph] at h; rw [cubicGadgetAdj_eq_true_iff] at h
        rcases h with _ | _ | _ | ⟨_, hw_ge, hk_eq, hrel⟩
        · omega
        · omega
        · omega
        · rcases (gadgetRel_nonzero_iff hr0 hr_lt (Nat.mod_lt _ (by omega))).mp hrel with
            h1 | h2 | h3
          · exact Or.inl (hg_eq w a ha hw_ge hk_eq.symm h1)
          · exact Or.inr (Or.inl (hg_eq w b hb hw_ge hk_eq.symm h2))
          · exact Or.inr (Or.inr (hg_eq w c hc hw_ge hk_eq.symm h3))
      · rcases h with rfl | rfl | rfl
        · exact hg_adj a ha ((gadgetRel_nonzero_iff hr0 hr_lt ha).mpr (Or.inl rfl))
        · exact hg_adj b hb ((gadgetRel_nonzero_iff hr0 hr_lt hb).mpr (Or.inr (Or.inl rfl)))
        · exact hg_adj c hc ((gadgetRel_nonzero_iff hr0 hr_lt hc).mpr (Or.inr (Or.inr rfl)))

/-- Every graph produced by `independentSetToCubicVertexCover` is $3$-regular. -/
theorem isCubicFinGraph_independentSetToCubicVertexCover (I : IndependentSetInstance) :
    IsCubicFinGraph (independentSetToCubicVertexCover I).1 := by
  dsimp only [independentSetToCubicVertexCover]; split_ifs
  · exact isCubicFinGraph_k4FinGraph
  · exact isCubicFinGraph_k4FinGraph
  · exact isCubicFinGraph_cubicGadgetGraph I.1

/-! ### Section 3: Soundness and Completeness of the Reduction -/

private def cVert (G : SimpleGraph.FinGraph) (u : Fin G.1) (t : ℕ) (ht : t < 2 * G.1 + 4) :
    Fin (cubicGadgetGraph G).1 :=
  ⟨u.1 * (2 * G.1 + 4) + t, by have := cycle_lt_prod u.2 ht; dsimp [cubicGadgetGraph]; omega⟩

private def gVertOf (G : SimpleGraph.FinGraph) (k r : ℕ) (hk : k < totalDeg2 G) (hr : r < 5) :
    Fin (cubicGadgetGraph G).1 :=
  ⟨G.1 * (2 * G.1 + 4) + 5 * k + r, by
    have := gadget_lt_total (P := G.1 * (2 * G.1 + 4)) hk hr; dsimp [cubicGadgetGraph]; omega⟩

private lemma card_biUnion_const_le {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → Finset β) (c : ℕ) (hc : ∀ a ∈ S, (f a).card = c) :
    (S.biUnion f).card ≤ S.card * c :=
  Finset.card_biUnion_le.trans (by rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul])

private lemma cubicGadget_vertexCover_bounds {G : SimpleGraph.FinGraph}
    {s : Finset (Fin (cubicGadgetGraph G).1)}
    (hvc : (cubicGadgetGraph G).2.IsVertexCover (s : Set (Fin (cubicGadgetGraph G).1))) :
    (∀ k < totalDeg2 G,
      3 ≤ (s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
        decide (G.1 * (2 * G.1 + 4) + 5 * k ≤ w.1 ∧
          w.1 < G.1 * (2 * G.1 + 4) + 5 * k + 5)).card) ∧
    (∀ u : Fin G.1,
      G.1 + 2 ≤ (s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
        decide (u.1 * (2 * G.1 + 4) ≤ w.1 ∧ w.1 < (u.1 + 1) * (2 * G.1 + 4))).card) ∧
    (∀ u : Fin G.1,
      (s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
        decide (u.1 * (2 * G.1 + 4) ≤ w.1 ∧ w.1 < (u.1 + 1) * (2 * G.1 + 4))).card = G.1 + 2 →
      ∀ v : Fin G.1, cVert G u (2 * v.1) (by omega) ∉ s) := by
  have hgad_adj : ∀ (k : ℕ) (hk : k < totalDeg2 G) (r₁ r₂ : ℕ) (hr₁ : r₁ < 5) (hr₂ : r₂ < 5),
      gadgetRel r₁ r₂ = true →
      (cubicGadgetGraph G).2.Adj (gVertOf G k r₁ hk hr₁) (gVertOf G k r₂ hk hr₂) := by
    intro k hk r₁ r₂ hr₁ hr₂ hrel
    dsimp only [cubicGadgetGraph, gVertOf]; rw [cubicGadgetAdj_eq_true_iff]
    have h1 : G.1 * (2 * G.1 + 4) + 5 * k + r₁ - G.1 * (2 * G.1 + 4) = k * 5 + r₁ := by omega
    have h2 : G.1 * (2 * G.1 + 4) + 5 * k + r₂ - G.1 * (2 * G.1 + 4) = k * 5 + r₂ := by omega
    refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_, ?_⟩))
    · rw [h1, h2, mul_add_div_eq hr₁, mul_add_div_eq hr₂]
    · rw [h1, h2, mul_add_mod_eq hr₁, mul_add_mod_eq hr₂]; exact hrel
  have hcyc_adj : ∀ (u : Fin G.1) (t₁ t₂ : ℕ) (ht₁ : t₁ < 2 * G.1 + 4) (ht₂ : t₂ < 2 * G.1 + 4),
      ((t₁ + 1) % (2 * G.1 + 4) = t₂ ∨ (t₁ = 2 * G.1 + 1 ∧ t₂ = 2 * G.1 + 3)) →
      (cubicGadgetGraph G).2.Adj (cVert G u t₁ ht₁) (cVert G u t₂ ht₂) := by
    intro u t₁ t₂ ht₁ ht₂ hrel
    dsimp only [cubicGadgetGraph, cVert]; rw [cubicGadgetAdj_eq_true_iff]
    refine Or.inl ⟨cycle_lt_prod u.2 ht₁, cycle_lt_prod u.2 ht₂, ?_⟩
    rw [mul_add_div_eq ht₁, mul_add_mod_eq ht₁, mul_add_div_eq ht₂, mul_add_mod_eq ht₂]
    exact hrel.elim (fun h ↦ Or.inl ⟨rfl, Or.inl h⟩) (fun h ↦ Or.inr (Or.inr ⟨rfl, Or.inl h⟩))
  have hgad_bound : ∀ k < totalDeg2 G,
      3 ≤ (s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
        decide (G.1 * (2 * G.1 + 4) + 5 * k ≤ w.1 ∧
          w.1 < G.1 * (2 * G.1 + 4) + 5 * k + 5)).card := by
    intro k hk
    let Gset := (Finset.univ : Finset (Fin 5)).image fun r ↦ gVertOf G k r.1 hk r.2
    have hmemG : ∀ r : Fin 5, gVertOf G k r.1 hk r.2 ∈ Gset :=
      fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hsub : Gset ∩ s ⊆ s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
        decide (G.1 * (2 * G.1 + 4) + 5 * k ≤ w.1 ∧
          w.1 < G.1 * (2 * G.1 + 4) + 5 * k + 5) := by
      intro w hw; obtain ⟨hwG, hws⟩ := Finset.mem_inter.mp hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hwG
      exact Finset.mem_filter.mpr ⟨hws, decide_eq_true ⟨by dsimp [gVertOf]; omega,
        by dsimp [gVertOf]; omega⟩⟩
    have hcompl : (Gset \ (Gset ∩ s)).card ≤ 2 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (Gset \ (Gset ∩ s)).card)
      obtain ⟨haG, hna⟩ := Finset.mem_sdiff.mp ha; obtain ⟨ra, _, rfl⟩ := Finset.mem_image.mp haG
      obtain ⟨hbG, hnb⟩ := Finset.mem_sdiff.mp hb; obtain ⟨rb, _, rfl⟩ := Finset.mem_image.mp hbG
      obtain ⟨hcG, hnc⟩ := Finset.mem_sdiff.mp hc; obtain ⟨rc, _, rfl⟩ := Finset.mem_image.mp hcG
      have hna' : gVertOf G k ra.1 hk ra.2 ∉ s := fun h ↦ hna (Finset.mem_inter.mpr ⟨hmemG ra, h⟩)
      have hnb' : gVertOf G k rb.1 hk rb.2 ∉ s := fun h ↦ hnb (Finset.mem_inter.mpr ⟨hmemG rb, h⟩)
      have hnc' : gVertOf G k rc.1 hk rc.2 ∉ s := fun h ↦ hnc (Finset.mem_inter.mpr ⟨hmemG rc, h⟩)
      have hrab : ra ≠ rb := fun h ↦ hab (congrArg (fun r : Fin 5 ↦ gVertOf G k r.1 hk r.2) h)
      have hrac : ra ≠ rc := fun h ↦ hac (congrArg (fun r : Fin 5 ↦ gVertOf G k r.1 hk r.2) h)
      have hrbc : rb ≠ rc := fun h ↦ hbc (congrArg (fun r : Fin 5 ↦ gVertOf G k r.1 hk r.2) h)
      have hor : gadgetRel ra.1 rb.1 = true ∨ gadgetRel ra.1 rc.1 = true ∨
          gadgetRel rb.1 rc.1 = true := by
        revert hrab hrac hrbc; fin_cases ra <;> fin_cases rb <;> fin_cases rc <;> decide
      rcases hor with h1 | h2 | h3
      · rcases hvc (hgad_adj k hk ra.1 rb.1 ra.2 rb.2 h1) with h | h <;>
          [exact hna' h; exact hnb' h]
      · rcases hvc (hgad_adj k hk ra.1 rc.1 ra.2 rc.2 h2) with h | h <;>
          [exact hna' h; exact hnc' h]
      · rcases hvc (hgad_adj k hk rb.1 rc.1 rb.2 rc.2 h3) with h | h <;>
          [exact hnb' h; exact hnc' h]
    have hGcard : Gset.card = 5 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext
        (by have := congrArg Fin.val h; dsimp [gVertOf] at this; omega))]; simp
    have hdiff := Finset.card_sdiff_of_subset (s := Gset ∩ s) (t := Gset) Finset.inter_subset_left
    have hle := Finset.card_le_card hsub; omega
  let pair (u : Fin G.1) (r : Fin (G.1 + 2)) : Finset (Fin (cubicGadgetGraph G).1) :=
    {cVert G u (2 * r.1) (by omega), cVert G u (2 * r.1 + 1) (by omega)}
  have hp1 : ∀ (u : Fin G.1) (r : Fin (G.1 + 2)), 1 ≤ (pair u r ∩ s).card := fun u r ↦ by
    by_contra h0
    have h1 : cVert G u (2 * r.1) (by omega) ∉ s := fun hm ↦ by
      have hmem : cVert G u (2 * r.1) (by omega) ∈ pair u r ∩ s := by simp [pair, hm]
      have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
    have h2 : cVert G u (2 * r.1 + 1) (by omega) ∉ s := fun hm ↦ by
      have hmem : cVert G u (2 * r.1 + 1) (by omega) ∈ pair u r ∩ s := by simp [pair, hm]
      have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
    rcases hvc (hcyc_adj u (2 * r.1) (2 * r.1 + 1) (by omega) (by omega)
      (Or.inl (Nat.mod_eq_of_lt (by omega)))) with hm | hm <;> [exact h1 hm; exact h2 hm]
  have hp2 : ∀ u : Fin G.1, (∑ r : Fin (G.1 + 2), (pair u r ∩ s).card) ≤
      (s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
        decide (u.1 * (2 * G.1 + 4) ≤ w.1 ∧ w.1 < (u.1 + 1) * (2 * G.1 + 4))).card := by
    intro u
    have hsub : (Finset.univ : Finset (Fin (G.1 + 2))).biUnion (fun r ↦ pair u r ∩ s) ⊆
        s.filter fun w : Fin (cubicGadgetGraph G).1 ↦
          decide (u.1 * (2 * G.1 + 4) ≤ w.1 ∧ w.1 < (u.1 + 1) * (2 * G.1 + 4)) := by
      intro w hw; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        pair, Finset.mem_insert, Finset.mem_singleton] at hw
      have hL_eq : u.1 * (2 * G.1 + 4) + (2 * G.1 + 4) = (u.1 + 1) * (2 * G.1 + 4) := by ring
      obtain ⟨r, rfl | rfl, hws⟩ := hw <;>
        exact Finset.mem_filter.mpr ⟨hws, decide_eq_true ⟨by dsimp [cVert]; omega,
          by dsimp [cVert] at hL_eq ⊢; omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (G.1 + 2)))
        (fun r ↦ pair u r ∩ s) := by
      intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_inter, pair, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1.1 with rfl | rfl <;> rcases hw2.1 with h | h <;>
        have := congrArg Fin.val h <;> dsimp [cVert] at this <;> exact hne (Fin.ext (by omega))
    rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
  refine ⟨hgad_bound, fun u ↦ ?_, fun u hcard_eq v ↦ ?_⟩
  · have hsum : G.1 + 2 ≤ ∑ r : Fin (G.1 + 2), (pair u r ∩ s).card := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (G.1 + 2)))) fun r _ ↦ hp1 u r
    exact hsum.trans (hp2 u)
  · have hpair_eq1 : ∀ r : Fin (G.1 + 2), (pair u r ∩ s).card = 1 := by
      by_contra hne; push Not at hne; obtain ⟨r₀, hr₀⟩ := hne
      have hgt : 2 ≤ (pair u r₀ ∩ s).card := by have := hp1 u r₀; omega
      have hle := hp2 u; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hcard_eq] at hle
      have hrest : G.1 + 1 ≤ ∑ r ∈ Finset.univ.erase r₀, (pair u r ∩ s).card := by
        simpa using Finset.sum_le_sum (s := Finset.univ.erase r₀) (fun r _ ↦ hp1 u r)
      omega
    have hnb : ∀ r : Fin (G.1 + 2),
        ¬ (cVert G u (2 * r.1) (by omega) ∈ s ∧ cVert G u (2 * r.1 + 1) (by omega) ∈ s) := by
      intro r ⟨h0, h1⟩
      have hsub2 : ({cVert G u (2 * r.1) (by omega), cVert G u (2 * r.1 + 1) (by omega)} :
          Finset (Fin (cubicGadgetGraph G).1)) ⊆ pair u r ∩ s := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [pair, h0, h1]
      have hne : cVert G u (2 * r.1) (by omega) ≠ cVert G u (2 * r.1 + 1) (by omega) := fun h ↦ by
        have := congrArg Fin.val h; dsimp [cVert] at this; omega
      have hle2 := Finset.card_le_card hsub2; rw [Finset.card_pair hne, hpair_eq1 r] at hle2; omega
    have hstep : ∀ r : ℕ, (hr : r + 1 < G.1 + 2) →
        cVert G u (2 * r) (by omega) ∈ s → cVert G u (2 * (r + 1)) (by omega) ∈ s := by
      intro r hr h0
      have h1 : cVert G u (2 * r + 1) (by omega) ∉ s := fun h1 ↦ hnb ⟨r, by omega⟩ ⟨h0, h1⟩
      rcases hvc (hcyc_adj u (2 * r + 1) (2 * (r + 1)) (by omega) (by omega)
        (Or.inl (Nat.mod_eq_of_lt (by omega)))) with hm | hm
      · exact (h1 hm).elim
      · exact hm
    have hall : ∀ r : ℕ, (hr : r < G.1 + 2) → cVert G u (2 * r) (by omega) ∈ s →
        ∀ k : ℕ, (hk : k < G.1 + 2) → cVert G u (2 * k) (by omega) ∈ s := by
      intro r hr h0
      have hup : ∀ d : ℕ, (hd : r + d < G.1 + 2) → cVert G u (2 * (r + d)) (by omega) ∈ s := by
        intro d; induction d with
        | zero => intro _; simpa using h0
        | succ d ih => intro hd; convert hstep (r + d) hd (ih (by omega)) using 2
      have hlast : cVert G u (2 * (G.1 + 1)) (by omega) ∈ s := by
        have := hup (G.1 + 1 - r) (by omega); convert this using 2; omega
      have hzero : cVert G u 0 (by omega) ∈ s := by
        have hodd_last : cVert G u (2 * (G.1 + 1) + 1) (by omega) ∉ s :=
          fun h1 ↦ hnb ⟨G.1 + 1, by omega⟩ ⟨hlast, h1⟩
        rcases hvc (hcyc_adj u (2 * (G.1 + 1) + 1) 0 (by omega) (by omega)
          (Or.inl (by rw [show 2 * (G.1 + 1) + 1 + 1 = 2 * G.1 + 4 by omega, Nat.mod_self])))
          with hm | hm
        · exact (hodd_last hm).elim
        · exact hm
      intro k; induction k with
      | zero => intro _; simpa using hzero
      | succ k ih => intro hk; exact hstep k hk (ih (by omega))
    intro hv_in
    have hch1 := hall v.1 (by omega) hv_in G.1 (by omega)
    have hch2 := hall v.1 (by omega) hv_in (G.1 + 1) (by omega)
    rcases hvc (hcyc_adj u (2 * G.1 + 1) (2 * (G.1 + 1) + 1) (by omega) (by omega)
      (Or.inr ⟨rfl, by omega⟩)) with hm1 | hm2
    · exact hnb ⟨G.1, by omega⟩ ⟨hch1, hm1⟩
    · exact hnb ⟨G.1 + 1, by omega⟩ ⟨hch2, hm2⟩

/-- Exact soundness and completeness of `independentSetToCubicVertexCover`:
`independentSetToCubicVertexCover I ∈ cubicVertexCoverLanguage ↔ I ∈ independentSetLanguage`. -/
theorem independentSetToCubicVertexCover_mem_iff (I : IndependentSetInstance) :
    independentSetToCubicVertexCover I ∈ cubicVertexCoverLanguage ↔ I ∈ independentSetLanguage := by
  dsimp only [independentSetToCubicVertexCover]
  split_ifs with hlt hzero
  · constructor
    · intro h; exact absurd h k4_not_mem_cubicVertexCoverLanguage
    · intro h; obtain ⟨s, hs⟩ := mem_independentSetLanguage_iff.mp h
      have hcard := Finset.card_le_univ s; rw [Fintype.card_fin, hs.card_eq] at hcard; omega
  · constructor
    · intro _; rw [← Prod.mk.eta (p := I), hzero]; exact zero_mem_independentSetLanguage I.1
    · intro _; exact k4_mem_cubicVertexCoverLanguage
  · have hK_le : I.2 ≤ I.1.1 := by omega
    refine ⟨fun ⟨_, s, hvc, hcard⟩ ↦ ?_, fun h ↦ ⟨isCubicFinGraph_cubicGadgetGraph I.1, ?_⟩⟩
    · obtain ⟨hgad, hcyc, hodd⟩ := cubicGadget_vertexCover_bounds hvc
      let cycSet (u : Fin I.1.1) : Finset (Fin (cubicGadgetGraph I.1).1) :=
        s.filter fun w ↦ decide (u.1 * (2 * I.1.1 + 4) ≤ w.1 ∧ w.1 < (u.1 + 1) * (2 * I.1.1 + 4))
      let gadSet (k : ℕ) : Finset (Fin (cubicGadgetGraph I.1).1) :=
        s.filter fun w ↦ decide (I.1.1 * (2 * I.1.1 + 4) + 5 * k ≤ w.1 ∧
          w.1 < I.1.1 * (2 * I.1.1 + 4) + 5 * k + 5)
      let indep : Finset (Fin I.1.1) :=
        Finset.univ.filter fun u : Fin I.1.1 ↦ (cycSet u).card = I.1.1 + 2
      have hsum_cyc :
          I.1.1 * (I.1.1 + 2) + (I.1.1 - indep.card) ≤ ∑ u : Fin I.1.1, (cycSet u).card := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin I.1.1))
          (fun u ↦ (cycSet u).card = I.1.1 + 2)]
        have h1 : ∑ u ∈ indep, (cycSet u).card = indep.card * (I.1.1 + 2) := by
          rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.sum_const,
            smul_eq_mul]
        have hnot_eq : Finset.univ.filter (fun u : Fin I.1.1 ↦ ¬ (cycSet u).card = I.1.1 + 2) =
            Finset.univ \ indep := by ext u; simp [indep]
        have hnot_card : (Finset.univ \ indep).card = I.1.1 - indep.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have h2 : (I.1.1 - indep.card) * (I.1.1 + 3) ≤
            ∑ u ∈ Finset.univ \ indep, (cycSet u).card := by
          calc (I.1.1 - indep.card) * (I.1.1 + 3)
            _ = ∑ _ ∈ Finset.univ \ indep, (I.1.1 + 3) := by
              rw [Finset.sum_const, smul_eq_mul, hnot_card]
            _ ≤ _ := Finset.sum_le_sum fun u hu ↦ by
              have hne : (cycSet u).card ≠ I.1.1 + 2 := by
                simpa [indep] using (Finset.mem_sdiff.mp hu).2
              have hge := hcyc u; change I.1.1 + 2 ≤ (cycSet u).card at hge; omega
        rw [h1, hnot_eq]
        have hind_le : indep.card ≤ I.1.1 := by simpa using Finset.card_le_univ indep
        have hm1 : indep.card * (I.1.1 + 2) + (I.1.1 - indep.card) * (I.1.1 + 2) =
            I.1.1 * (I.1.1 + 2) := by rw [← Nat.add_mul, Nat.add_sub_of_le hind_le]
        have hm2 : (I.1.1 - indep.card) * (I.1.1 + 3) =
            (I.1.1 - indep.card) * (I.1.1 + 2) + (I.1.1 - indep.card) := by ring
        omega
      have hdisj_all :
          ((Finset.univ : Finset (Fin I.1.1)).biUnion cycSet) ∪
            ((Finset.range (totalDeg2 I.1)).biUnion gadSet) ⊆ s := by
        intro w hw; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_range, cycSet, gadSet, Finset.mem_filter] at hw
        rcases hw with ⟨u, hws, _⟩ | ⟨k, _, hws, _⟩ <;> exact hws
      have hdisj_cg : Disjoint ((Finset.univ : Finset (Fin I.1.1)).biUnion cycSet)
          ((Finset.range (totalDeg2 I.1)).biUnion gadSet) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
          cycSet, gadSet, Finset.mem_filter, decide_eq_true_eq] at h1 h2
        obtain ⟨u, _, _, hw1⟩ := h1; obtain ⟨k, _, _, hw2, _⟩ := h2
        have : (u.1 + 1) * (2 * I.1.1 + 4) ≤ I.1.1 * (2 * I.1.1 + 4) := Nat.mul_le_mul_right _ u.2
        omega
      have hdisj_c : Set.PairwiseDisjoint (Finset.univ : Finset (Fin I.1.1)) cycSet := by
        intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
        simp only [cycSet, Finset.mem_filter, decide_eq_true_eq] at h1 h2
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have : (u₁.1 + 1) * (2 * I.1.1 + 4) ≤ u₂.1 * (2 * I.1.1 + 4) := Nat.mul_le_mul_right _ h
          omega
        · have : (u₂.1 + 1) * (2 * I.1.1 + 4) ≤ u₁.1 * (2 * I.1.1 + 4) := Nat.mul_le_mul_right _ h
          omega
      have hdisj_g : Set.PairwiseDisjoint (Finset.range (totalDeg2 I.1)) gadSet := by
        intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
        simp only [gadSet, Finset.mem_filter, decide_eq_true_eq] at h1 h2; omega
      have hsum_gad : 3 * totalDeg2 I.1 ≤ ∑ k ∈ Finset.range (totalDeg2 I.1), (gadSet k).card := by
        have := Finset.sum_le_sum (s := Finset.range (totalDeg2 I.1))
          (fun k hk ↦ hgad k (Finset.mem_range.mp hk))
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
        exact (by omega : 3 * totalDeg2 I.1 ≤ totalDeg2 I.1 * 3).trans this
      have htotal_le := Finset.card_le_card hdisj_all
      rw [Finset.card_union_of_disjoint hdisj_cg, Finset.card_biUnion hdisj_c,
        Finset.card_biUnion hdisj_g] at htotal_le
      have hind_le : indep.card ≤ I.1.1 := by simpa using Finset.card_le_univ indep
      refine (mem_independentSetLanguage_iff_exists_isIndepSet_le I).mpr ⟨indep, ?_, by omega⟩
      intro u hu v hv _ hadj
      have hu_not := hodd u (Finset.mem_filter.mp hu).2 v
      have hv_not := hodd v (Finset.mem_filter.mp hv).2 u
      have hcross : (cubicGadgetGraph I.1).2.Adj
          (cVert I.1 u (2 * v.1) (by omega)) (cVert I.1 v (2 * u.1) (by omega)) := by
        dsimp only [cubicGadgetGraph, cVert]; rw [cubicGadgetAdj_eq_true_iff]
        refine Or.inl ⟨cycle_lt_prod u.2 (by omega), cycle_lt_prod v.2 (by omega),
          Or.inr (Or.inl ⟨(hasCrossEdge_eq_true_iff I.1 (u.1 * (2 * I.1.1 + 4) + 2 * v.1)).mpr ?_,
            ?_⟩)⟩
        · rw [mul_add_div_eq (by omega), mul_add_mod_eq (by omega)]
          refine ⟨u.2, by omega, by omega, ?_, ?_⟩
          · intro h; exact I.1.2.ne_of_adj hadj (Fin.ext (by omega))
          · have hv_eq : (⟨2 * v.1 / 2, by omega⟩ : Fin I.1.1) = v :=
              Fin.ext (Nat.mul_div_right v.1 (by omega))
            rw [hv_eq]; exact hadj
        · rw [mul_add_div_eq (by omega), mul_add_mod_eq (by omega)]; congr 1
          rw [Nat.mul_div_right v.1 (by omega)]
      rcases hvc hcross with h1 | h2
      · exact hu_not h1
      · exact hv_not h2
    · obtain ⟨indep, hind⟩ := mem_independentSetLanguage_iff.mp h
      let oddCyc (u : Fin I.1.1) : Finset (Fin (cubicGadgetGraph I.1).1) :=
        (Finset.univ : Finset (Fin (I.1.1 + 2))).image fun r ↦ cVert I.1 u (2 * r.1 + 1) (by omega)
      let evenCyc (u : Fin I.1.1) : Finset (Fin (cubicGadgetGraph I.1).1) :=
        insert (cVert I.1 u (2 * I.1.1 + 1) (by omega))
          ((Finset.univ : Finset (Fin (I.1.1 + 2))).image fun r ↦ cVert I.1 u (2 * r.1) (by omega))
      let gadCov (k : ℕ) (hk : k < totalDeg2 I.1) : Finset (Fin (cubicGadgetGraph I.1).1) :=
        {gVertOf I.1 k 0 hk (by omega), gVertOf I.1 k 3 hk (by omega),
          gVertOf I.1 k 4 hk (by omega)}
      let s : Finset (Fin (cubicGadgetGraph I.1).1) :=
        (indep.biUnion oddCyc) ∪ ((Finset.univ \ indep).biUnion evenCyc) ∪
          ((Finset.univ : Finset (Fin (totalDeg2 I.1))).biUnion fun k ↦ gadCov k.1 k.2)
      have mem_even : ∀ (u : Fin I.1.1) (hu : u ∉ indep) (r : ℕ) (hr : r < I.1.1 + 2),
          cVert I.1 u (2 * r) (by omega) ∈ s := fun u hu r hr ↦
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩,
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)⟩))
      refine ⟨s, ?_, ?_⟩
      · intro x y hadj
        dsimp only [cubicGadgetGraph] at hadj; rw [cubicGadgetAdj_eq_true_iff] at hadj
        rcases hadj with
          ⟨hxP, hyP, hcyc⟩ | ⟨hxP, _, _, hy_eq⟩ | ⟨hyP, _, _, hx_eq⟩ | ⟨_, _, hk_eq, hrel⟩
        · let ux : Fin I.1.1 := ⟨x.1 / (2 * I.1.1 + 4),
            Nat.div_lt_of_lt_mul (Nat.mul_comm I.1.1 (2 * I.1.1 + 4) ▸ hxP)⟩
          have hcov_cyc : ∀ (u : Fin I.1.1) (t₁ t₂ : ℕ) (ht₁ : t₁ < 2 * I.1.1 + 4)
              (ht₂ : t₂ < 2 * I.1.1 + 4), x.1 = u.1 * (2 * I.1.1 + 4) + t₁ →
              y.1 = u.1 * (2 * I.1.1 + 4) + t₂ →
              ((t₁ + 1) % (2 * I.1.1 + 4) = t₂ ∨ (t₂ + 1) % (2 * I.1.1 + 4) = t₁ ∨
                (t₁ = 2 * I.1.1 + 1 ∧ t₂ = 2 * I.1.1 + 3) ∨
                (t₁ = 2 * I.1.1 + 3 ∧ t₂ = 2 * I.1.1 + 1)) →
              x ∈ s ∨ y ∈ s := by
            intro u t₁ t₂ ht₁ ht₂ hxeq hyeq hrel
            by_cases hu : u ∈ indep
            · have hodd_in : ∀ (t : ℕ) (ht : t < 2 * I.1.1 + 4),
                  t % 2 = 1 → cVert I.1 u t ht ∈ s := fun t ht ho ↦
                Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
                    ⟨⟨t / 2, by omega⟩, Finset.mem_univ _, by dsimp [cVert]; congr 1; omega⟩⟩))
              suffices h : t₁ % 2 = 1 ∨ t₂ % 2 = 1 by
                rcases h with ho1 | ho2
                · left; rw [show x = cVert I.1 u t₁ ht₁ from Fin.ext hxeq]
                  exact hodd_in t₁ ht₁ ho1
                · right; rw [show y = cVert I.1 u t₂ ht₂ from Fin.ext hyeq]
                  exact hodd_in t₂ ht₂ ho2
              rw [mod_succ_eq ht₁, mod_succ_eq ht₂] at hrel; split_ifs at hrel <;> omega
            · have h2n1_in : cVert I.1 u (2 * I.1.1 + 1) (by omega) ∈ s :=
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩,
                    Finset.mem_insert_self _ _⟩))
              suffices h : t₁ % 2 = 0 ∨ t₂ % 2 = 0 ∨ t₁ = 2 * I.1.1 + 1 ∨ t₂ = 2 * I.1.1 + 1 by
                rcases h with he1 | he2 | h1 | h2
                · left; rw [show x = cVert I.1 u t₁ ht₁ from Fin.ext hxeq]
                  convert mem_even u hu (t₁ / 2) (by omega) using 2; omega
                · right; rw [show y = cVert I.1 u t₂ ht₂ from Fin.ext hyeq]
                  convert mem_even u hu (t₂ / 2) (by omega) using 2; omega
                · left; rw [show x = cVert I.1 u t₁ ht₁ from Fin.ext hxeq]; subst h1; exact h2n1_in
                · right; rw [show y = cVert I.1 u t₂ ht₂ from Fin.ext hyeq]; subst h2; exact h2n1_in
              rw [mod_succ_eq ht₁, mod_succ_eq ht₂] at hrel; split_ifs at hrel <;> omega
          rcases hcyc with ⟨huxy, hstep⟩ | ⟨hce, hy_cross⟩ | ⟨huxy, hch⟩
          · have hxm := Nat.div_add_mod x.1 (2 * I.1.1 + 4)
            rw [Nat.mul_comm (2 * I.1.1 + 4) (x.1 / (2 * I.1.1 + 4))] at hxm
            have hym := Nat.div_add_mod y.1 (2 * I.1.1 + 4)
            rw [Nat.mul_comm (2 * I.1.1 + 4) (y.1 / (2 * I.1.1 + 4)), ← huxy] at hym
            exact hcov_cyc ux (x.1 % (2 * I.1.1 + 4)) (y.1 % (2 * I.1.1 + 4))
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by dsimp [ux]; omega)
              (by dsimp [ux]; omega) (hstep.elim Or.inl (Or.inr ∘ Or.inl))
          · obtain ⟨_, hv_lt, _, hne, hadjG⟩ := (hasCrossEdge_eq_true_iff I.1 x.1).mp hce
            let v : Fin I.1.1 := ⟨(x.1 % (2 * I.1.1 + 4)) / 2, hv_lt⟩
            have hxm := Nat.div_add_mod x.1 (2 * I.1.1 + 4)
            rw [Nat.mul_comm (2 * I.1.1 + 4) (x.1 / (2 * I.1.1 + 4))] at hxm
            by_cases hux_in : ux ∈ indep
            · have hv_out : v ∉ indep := fun hv_in ↦
                hind.isIndepSet hux_in hv_in (Fin.ne_of_val_ne hne.symm) hadjG
              have hy_eq : y = cVert I.1 v (2 * ux.1) (by omega) :=
                Fin.ext (by dsimp [cVert, v, ux]; omega)
              right; rw [hy_eq]; exact mem_even v hv_out ux.1 (by omega)
            · have hx_eq : x = cVert I.1 ux (2 * v.1) (by omega) :=
                Fin.ext (by dsimp [cVert, v, ux]; omega)
              left; rw [hx_eq]; exact mem_even ux hux_in v.1 (by omega)
          · have hxm := Nat.div_add_mod x.1 (2 * I.1.1 + 4)
            rw [Nat.mul_comm (2 * I.1.1 + 4) (x.1 / (2 * I.1.1 + 4))] at hxm
            have hym := Nat.div_add_mod y.1 (2 * I.1.1 + 4)
            rw [Nat.mul_comm (2 * I.1.1 + 4) (y.1 / (2 * I.1.1 + 4)), ← huxy] at hym
            exact hcov_cyc ux (x.1 % (2 * I.1.1 + 4)) (y.1 % (2 * I.1.1 + 4))
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by dsimp [ux]; omega)
              (by dsimp [ux]; omega) (Or.inr (Or.inr hch))
        · have hk_lt : deg2Idx I.1 x.1 < totalDeg2 I.1 := by
            have := y.2; dsimp [cubicGadgetGraph] at this; omega
          right; have hy_v : y = gVertOf I.1 (deg2Idx I.1 x.1) 0 hk_lt (by omega) :=
            Fin.ext (by dsimp [gVertOf]; omega)
          rw [hy_v]; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨deg2Idx I.1 x.1, hk_lt⟩, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
        · have hk_lt : deg2Idx I.1 y.1 < totalDeg2 I.1 := by
            have := x.2; dsimp [cubicGadgetGraph] at this; omega
          left; have hx_v : x = gVertOf I.1 (deg2Idx I.1 y.1) 0 hk_lt (by omega) :=
            Fin.ext (by dsimp [gVertOf]; omega)
          rw [hx_v]; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨deg2Idx I.1 y.1, hk_lt⟩, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
        · have hk_lt : (x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5 < totalDeg2 I.1 := by
            have := x.2; dsimp [cubicGadgetGraph] at this; omega
          have hxm : x.1 = I.1.1 * (2 * I.1.1 + 4) +
              5 * ((x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5) +
              (x.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 := by
            have hm := Nat.div_add_mod (x.1 - I.1.1 * (2 * I.1.1 + 4)) 5; omega
          have hym : y.1 = I.1.1 * (2 * I.1.1 + 4) +
              5 * ((x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5) +
              (y.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 := by
            have hm := Nat.div_add_mod (y.1 - I.1.1 * (2 * I.1.1 + 4)) 5; rw [← hk_eq] at hm; omega
          have hrx : (x.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 < 5 := Nat.mod_lt _ (by omega)
          have hry : (y.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 < 5 := Nat.mod_lt _ (by omega)
          have h034 : (x.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 ∈ ({0, 3, 4} : Finset ℕ) ∨
              (y.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 ∈ ({0, 3, 4} : Finset ℕ) := by
            revert hrel; generalize (x.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 = a at hrx ⊢
            generalize (y.1 - I.1.1 * (2 * I.1.1 + 4)) % 5 = b at hry ⊢
            interval_cases a <;> interval_cases b <;> decide
          have hg_in : ∀ r : ℕ, (hr : r < 5) → r ∈ ({0, 3, 4} : Finset ℕ) →
              gVertOf I.1 ((x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5) r hk_lt hr ∈ s := fun r hr hm ↦
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨⟨(x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5, hk_lt⟩, Finset.mem_univ _, by
                simp only [gadCov, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl <;> simp⟩)
          rcases h034 with hx0 | hy0
          · have hx_eq : x = gVertOf I.1 ((x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5)
                ((x.1 - I.1.1 * (2 * I.1.1 + 4)) % 5) hk_lt hrx :=
              Fin.ext (by dsimp [gVertOf]; omega)
            left; rw [hx_eq]; exact hg_in _ hrx hx0
          · have hy_eq : y = gVertOf I.1 ((x.1 - I.1.1 * (2 * I.1.1 + 4)) / 5)
                ((y.1 - I.1.1 * (2 * I.1.1 + 4)) % 5) hk_lt hry :=
              Fin.ext (by dsimp [gVertOf]; omega)
            right; rw [hy_eq]; exact hg_in _ hry hy0
      · have hodd_card : ∀ u : Fin I.1.1, (oddCyc u).card = I.1.1 + 2 := fun u ↦ by
          rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ Fin.ext
            (by have := congrArg Fin.val h; dsimp [cVert] at this; omega))]; simp
        have heven_card : ∀ u : Fin I.1.1, (evenCyc u).card = I.1.1 + 3 := fun u ↦ by
          rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ Fin.ext
            (by have := congrArg Fin.val h; dsimp [cVert] at this; omega))]
          · simp
          · simp only [Finset.mem_image, Finset.mem_univ, true_and]
            rintro ⟨r, hr⟩; have := congrArg Fin.val hr; dsimp [cVert] at this; omega
        have hgad_card : ∀ k : Fin (totalDeg2 I.1), (gadCov k.1 k.2).card = 3 := fun k ↦ by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro h; have := congrArg Fin.val h; dsimp [gVertOf] at this; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h) <;> have := congrArg Fin.val h <;> dsimp [gVertOf] at this <;> omega
        have h1 : s.card ≤ (indep.biUnion oddCyc).card +
            ((Finset.univ \ indep).biUnion evenCyc).card +
            ((Finset.univ : Finset (Fin (totalDeg2 I.1))).biUnion fun k ↦ gadCov k.1 k.2).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2 := card_biUnion_const_le indep oddCyc (I.1.1 + 2) fun u _ ↦ hodd_card u
        have h3 := card_biUnion_const_le (Finset.univ \ indep) evenCyc (I.1.1 + 3)
          fun u _ ↦ heven_card u
        have h4 := card_biUnion_const_le (Finset.univ : Finset (Fin (totalDeg2 I.1)))
          (fun k ↦ gadCov k.1 k.2) 3 fun k _ ↦ hgad_card k
        rw [hind.card_eq] at h2
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hind.card_eq] at h3
        rw [Finset.card_univ, Fintype.card_fin] at h4
        have hsum_id : I.2 * (I.1.1 + 2) + (I.1.1 - I.2) * (I.1.1 + 3) + totalDeg2 I.1 * 3 =
            (I.1.1 - I.2) + I.1.1 * (I.1.1 + 2) + 3 * totalDeg2 I.1 := by
          have : I.2 * (I.1.1 + 2) + (I.1.1 - I.2) * (I.1.1 + 2) = I.1.1 * (I.1.1 + 2) := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hK_le]
          have : (I.1.1 - I.2) * (I.1.1 + 3) = (I.1.1 - I.2) * (I.1.1 + 2) + (I.1.1 - I.2) := by
            ring
          omega
        omega

/-! ### Section 4: Polynomial-Time Computability via `ArrayMachine` Combinators -/

section PolyTimeHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

/-- Row-major lookup in `SimpleGraph.encodeFinGraph G` equals `decide (G.2.Adj u v)`. -/
lemma encodeFinGraph_getD_eq (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v) := by
  classical
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  have hlen : ∀ a : Fin G.1,
      ((List.finRange G.1).map fun b ↦ decide (G.2.Adj a b)).length = G.1 := fun _ ↦ by simp
  have hlt : u.1 * G.1 + v.1 <
      ((List.finRange G.1).flatMap fun a ↦
        (List.finRange G.1).map fun b ↦ decide (G.2.Adj a b)).length := by
    rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_finRange]; nlinarith [u.2, v.2]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  have haux : ∀ (L : List (Fin G.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap fun a ↦ (List.finRange G.1).map fun b ↦ decide (G.2.Adj a b))[
        k * G.1 + v.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [v.2]) =
        decide (G.2.Adj (L[k]'hk) v) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact v.2)]; simp
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * G.1 + v.1 - G.1 = k * G.1 + v.1 := by rw [Nat.add_one_mul]; omega
        simp only [hlen, hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa using haux (List.finRange G.1) u.1 (by simp [u.2])

private lemma poly_hasCrossEdge {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fidx : α → ℕ}
    (hI : ComputableInPolyTime ea encodeIndependentSet fI)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea encodeBool (fun q ↦ hasCrossEdge (fI q).1 (fidx q)) := by
  have hN := hI.comp computableInPolyTime_numVertices_independentSet
  have hbits : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph (fI q).1) :=
    (hI.comp computableInPolyTime_graph_independentSet).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hL := padd (pmul (pconst 2) hN) (pconst 4)
  have hu := pdiv hidx hL; have ht := pmod hidx hL; have hv := pdiv ht (pconst 2)
  have hadj := pgetD hbits (padd (pmul hu hN) hv)
  refine ((plt hu hN).and ((plt hv hN).and
    ((peq (pmod ht (pconst 2)) (pconst 0)).and ((peq hv hu).not.and hadj)))).of_eq fun q ↦ ?_
  dsimp only [hasCrossEdge, Function.comp_apply]
  let G := (fI q).1; let u := fidx q / (2 * G.1 + 4); let t := fidx q % (2 * G.1 + 4)
  by_cases huN : u < G.1 <;> by_cases hvN : t / 2 < G.1
  · simp only [u, t, G, huN, hvN, ↓reduceDIte, decide_true, Bool.true_and,
      encodeFinGraph_getD_eq G ⟨u, huN⟩ ⟨t / 2, hvN⟩]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    tauto
  · dsimp only [u, t, G] at huN hvN; simp [huN, hvN]
  · dsimp only [u, t, G] at huN hvN; simp [huN, hvN]
  · dsimp only [u, t, G] at huN hvN; simp [huN, hvN]

private lemma poly_isDeg2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fidx : α → ℕ}
    (hI : ComputableInPolyTime ea encodeIndependentSet fI)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea encodeBool (fun q ↦ isDeg2 (fI q).1 (fidx q)) := by
  have hN := hI.comp computableInPolyTime_numVertices_independentSet
  have ht := pmod hidx (padd (pmul (pconst 2) hN) (pconst 4))
  have hch := (peq ht (padd (pmul (pconst 2) hN) (pconst 1))).or
    (peq ht (padd (pmul (pconst 2) hN) (pconst 3)))
  exact ((poly_hasCrossEdge hI hidx).not.and hch.not).of_eq fun _ ↦ rfl

private lemma poly_deg2Idx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fidx : α → ℕ}
    (hI : ComputableInPolyTime ea encodeIndependentSet fI)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea unaryUnit (fun q ↦ deg2Idx (fI q).1 (fidx q)) :=
  (hidx.count_lt (poly_isDeg2 (pfst.comp hI) psnd)).of_eq fun _ ↦ rfl

private lemma poly_totalDeg2 :
    ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ totalDeg2 I.1) := by
  have hN := computableInPolyTime_numVertices_independentSet
  have hP := pmul hN (padd (pmul (pconst 2) hN) (pconst 4))
  exact (hP.count_lt (poly_isDeg2 pfst psnd)).of_eq fun _ ↦ rfl

private lemma poly_cubicGadgetAdj :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit)
      encodeBool (fun q ↦ cubicGadgetAdj q.1.1.1 q.1.2 q.2) := by
  let enc2 := encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
  have hI : ComputableInPolyTime enc2 encodeIndependentSet (fun q ↦ q.1.1) := pfst.comp pfst
  have hx : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hy : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hN := hI.comp computableInPolyTime_numVertices_independentSet
  have hL := padd (pmul (pconst 2) hN) (pconst 4); have hP := pmul hN hL
  have hxP := plt hx hP; have hyP := plt hy hP; have hPx := ple hP hx; have hPy := ple hP hy
  have hux := pdiv hx hL; have htx := pmod hx hL; have huy := pdiv hy hL; have hty := pmod hy hL
  have hcyc := (peq hux huy).and
    ((peq (pmod (padd htx (pconst 1)) hL) hty).or (peq (pmod (padd hty (pconst 1)) hL) htx))
  have hcross := (poly_hasCrossEdge hI hx).and
    (peq hy (padd (pmul (pdiv htx (pconst 2)) hL) (pmul (pconst 2) hux)))
  have hchord := (peq hux huy).and
    (((peq htx (padd (pmul (pconst 2) hN) (pconst 1))).and
        (peq hty (padd (pmul (pconst 2) hN) (pconst 3)))).or
      ((peq htx (padd (pmul (pconst 2) hN) (pconst 3))).and
        (peq hty (padd (pmul (pconst 2) hN) (pconst 1)))))
  have hpart1 := (hxP.and hyP).and ((hcyc.or hcross).or hchord)
  have hpart2 := ((hxP.and hPy).and (poly_isDeg2 hI hx)).and
    (peq hy (padd hP (pmul (pconst 5) (poly_deg2Idx hI hx))))
  have hpart3 := ((hyP.and hPx).and (poly_isDeg2 hI hy)).and
    (peq hx (padd hP (pmul (pconst 5) (poly_deg2Idx hI hy))))
  have hkx := pdiv (psub hx hP) (pconst 5); have hrx := pmod (psub hx hP) (pconst 5)
  have hky := pdiv (psub hy hP) (pconst 5); have hry := pmod (psub hy hP) (pconst 5)
  have hpart4 := (((hPx.and hPy).and (peq hkx hky)).and
    ((((peq hrx (pconst 0)).and ((peq hry (pconst 1)).or (peq hry (pconst 2)))).or
      (((peq hrx (pconst 1)).or (peq hrx (pconst 2))).and
        ((peq hry (pconst 0)).or ((peq hry (pconst 3)).or (peq hry (pconst 4)))))).or
      (((peq hrx (pconst 3)).and
        ((peq hry (pconst 1)).or ((peq hry (pconst 2)).or (peq hry (pconst 4))))).or
      ((peq hrx (pconst 4)).and
        ((peq hry (pconst 1)).or ((peq hry (pconst 2)).or (peq hry (pconst 3))))))))
  exact (((hpart1.or hpart2).or hpart3).or hpart4).of_eq fun q ↦ by
    dsimp only [cubicGadgetAdj, cyclePartAdj, bridgePartAdj, gadgetPartAdj, gadgetRel,
      Function.comp_apply]
    simp only [Bool.or_assoc, Bool.and_assoc]

end PolyTimeHelpers

/-- `independentSetToCubicVertexCover` is computable in polynomial time under
`encodeIndependentSet`. -/
theorem computableInPolyTime_independentSetToCubicVertexCover :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet
      independentSetToCubicVertexCover := by
  have hN := computableInPolyTime_numVertices_independentSet
  have hK := computableInPolyTime_target_independentSet
  have htot := poly_totalDeg2
  have hP := pmul hN (padd (pmul (pconst 2) hN) (pconst 4))
  have hV := padd hP (pmul (pconst 5) htot)
  have hB := padd (padd (psub hN hK) (pmul hN (padd hN (pconst 2)))) (pmul (pconst 3) htot)
  have hV1 : ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
      (fun p ↦ p.1.1.1 * (2 * p.1.1.1 + 4) + 5 * totalDeg2 p.1.1) := pfst.comp hV
  have hbits := hV.build_flatMap_bool (hV1.build_bool_list poly_cubicGadgetAdj)
  have hmain : ComputableInPolyTime encodeIndependentSet
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun I ↦
        ((List.range (I.1.1 * (2 * I.1.1 + 4) + 5 * totalDeg2 I.1)).flatMap fun x ↦
          (List.range (I.1.1 * (2 * I.1.1 + 4) + 5 * totalDeg2 I.1)).map fun y ↦
            cubicGadgetAdj I.1 x y).map Sum.inl ++
          (unaryUnit ((I.1.1 - I.2) + I.1.1 * (I.1.1 + 2) + 3 * totalDeg2 I.1)).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hbits.prodMk hB) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ by
           simpa [encodeProdList_apply] using M.outputsFun I }⟩
  have hfull := ComputableInPolyTime.ite (plt hN hK)
    (pconst (encodeIndependentSet ⟨k4FinGraph, 2⟩))
    (ComputableInPolyTime.ite (peq hK (pconst 0))
      (pconst (encodeIndependentSet ⟨k4FinGraph, 3⟩)) hmain)
  refine hfull.of_encode_eq fun I ↦ ?_
  dsimp only [independentSetToCubicVertexCover, Function.comp_apply]
  by_cases hlt : I.1.1 < I.2
  · simp [hlt]
  · by_cases hzero : I.2 = 0
    · simp [hzero]
    · simp only [hlt, hzero, decide_false, Bool.false_eq_true, ↓reduceIte,
        encodeIndependentSet_apply]
      congr 2
      rw [SimpleGraph.encodeFinGraph_def]; dsimp only [cubicGadgetGraph]
      have hfin : ∀ m : ℕ, (List.finRange m).map Fin.val = List.range m := fun m ↦
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [← hfin _, List.flatMap_map]
      refine List.flatMap_congr fun x _ ↦ ?_
      rw [List.map_map]
      exact List.map_congr_left fun y _ ↦ Bool.decide_eq_true

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`cubicVertexCoverLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_cubicVertexCover :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      independentSetLanguage cubicVertexCoverLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToCubicVertexCover, computableInPolyTime_independentSetToCubicVertexCover,
      fun I ↦ (independentSetToCubicVertexCover_mem_iff I).symm⟩

end Papers.arxiv_2503_13398
