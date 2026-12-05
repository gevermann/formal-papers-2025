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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2501_02136.HardForest

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Papers.arxiv_2501_02136.PermFiber
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Lower Bound for Local Orientation in Unbounded-Degree Forests

This module formalizes Section 3.1 of *Locally computing edge orientations* (`arXiv:2501.02136`):

- `prop_lower_bound`: any randomized LCA that `r`-orients every
  `n`-vertex forest with probability at least `0.9` requires `Ω(n^{1/2} / r)` worst-case probes
  per query (quantitatively, at least `√n / (864 r)` whenever `0 < r ≤ √n / 2000`, even when
  adjacency-list, adjacency-matrix, and degree probes are all permitted).
- `thm_lower_bound_arb`: the front-matter restatement covering all
  `n ≥ 2` and `r > 0`.

## Proof outline

Using Yao's minimax principle (`yao_minimax`) on the uniform product distribution over
`PermSpace L × ColoredConfig L` constructed in `HardForest.lean`, we fix a deterministic LCA `A`
with worst-case probe complexity `f` satisfying `9 f ≤ t`:

1. Truncate every query tree `A q` to depth `f` (preserving evaluation on all graphs while bounding
   probe depth on all dummy-oracle branches).
2. Couple `(mkHardGraph L π C)` to a `C`-independent dummy oracle `dummyAnswer L u v π` whenever no
   colored adjacency-list slot (`hitsColoredSlot`) or non-target colored adjacency-matrix edge
   (`hitsColoredMatrix`) is encountered.
3. Bound `Pr_π[hitsColoredSlot] ≤ 2 f / t` by induction on `ProbeTree` over product fibers of
   partial black assignments (`PartialBlack`, `ProdPartial`), and `Pr_C[hitsColoredMatrix] ≤ f / t`
   for every fixed `π` via union bound over `card_redEdgeConfigs_isColoredEdge_le`.
4. Conclude that at least a `1/6` fraction of red-edge instances orient away from `a₀`, forcing the
   average red out-degree of `a₀` to be at least `4 r₀`, whereas success probability `≥ 0.9` bounds
   it by `0.9 r₀ + 0.1 · 24 r₀ = 3.3 r₀`, a contradiction.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph

/-! ### Part 1: `C`-independent dummy oracle and coupling -/

private def dummyAnswer {n s t : ℕ} (L : HardLayout n s t) (u v : Fin L.nA) (π : PermSpace L) :
    (q : GraphProbe n) → ProbeAnswer q
  | .degree w => L.fixedDeg w
  | .adjMatrix x y =>
      decide ((x = L.vA u ∧ y = L.vA v) ∨ (x = L.vA v ∧ y = L.vA u)) || L.isBlackEdge x y
  | .adjList w i =>
      match L.role w with
      | .inA a =>
          if hi : i < L.nA + s then
            if hk : (π.1 a ⟨i, hi⟩).1 < L.nA then some (L.vSa a ⟨(π.1 a ⟨i, hi⟩).1, hk⟩) else none
          else none
      | .inSa a _ => if i = 0 then some (L.vA a) else none
      | .inB b =>
          if hi : i < t + 1 then
            if hk : (π.2 b ⟨i, hi⟩).1 < t then some (L.vSb b ⟨(π.2 b ⟨i, hi⟩).1, hk⟩) else none
          else none
      | .inSb b _ => if i = 0 then some (L.vB b) else none
      | .iso => none

private def evalDummy {n s t : ℕ} {β : Type*} (L : HardLayout n s t) (u v : Fin L.nA)
    (π : PermSpace L) : ProbeTree n β → β
  | .ret ans => ans
  | .probe q next => evalDummy L u v π (next (dummyAnswer L u v π q))

private def probeCountDummy {n s t : ℕ} {β : Type*} (L : HardLayout n s t) (u v : Fin L.nA)
    (π : PermSpace L) : ProbeTree n β → ℕ
  | .ret _ => 0
  | .probe q next => 1 + probeCountDummy L u v π (next (dummyAnswer L u v π q))

private theorem probeCountDummy_truncate_le {n s t : ℕ} {β : Type*} (L : HardLayout n s t)
    (u v : Fin L.nA) (π : PermSpace L) (d : β) :
    ∀ (B : ℕ) (T : ProbeTree n β), probeCountDummy L u v π (T.truncate B d) ≤ B
  | 0, .ret _ => by simp [probeCountDummy]
  | _ + 1, .ret _ => by simp [probeCountDummy]
  | 0, .probe _ _ => by simp [probeCountDummy]
  | B + 1, .probe q next => by
      simp only [ProbeTree.truncate_succ_probe, probeCountDummy]
      have ih := probeCountDummy_truncate_le L u v π d B (next (dummyAnswer L u v π q))
      omega

private def hitsColoredSlot {n s t : ℕ} {β : Type*} (L : HardLayout n s t) (u v : Fin L.nA)
    (π : PermSpace L) : ProbeTree n β → Bool
  | .ret _ => false
  | .probe q next =>
      let hitHere : Bool :=
        match q with
        | .adjList w i =>
            match L.role w with
            | .inA a => if hi : i < L.nA + s then decide (L.nA ≤ (π.1 a ⟨i, hi⟩).1) else false
            | .inB b => if hi : i < t + 1 then decide (t ≤ (π.2 b ⟨i, hi⟩).1) else false
            | _ => false
        | _ => false
      hitHere || hitsColoredSlot L u v π (next (dummyAnswer L u v π q))

private def matProbesDummy {n s t : ℕ} {β : Type*} (L : HardLayout n s t) (u v : Fin L.nA)
    (π : PermSpace L) : ProbeTree n β → List (Fin n × Fin n)
  | .ret _ => []
  | .probe q next =>
      let rest := matProbesDummy L u v π (next (dummyAnswer L u v π q))
      match q with
      | .adjMatrix x y =>
          if (x = L.vA u ∧ y = L.vA v) ∨ (x = L.vA v ∧ y = L.vA u) ∨ L.isBlackEdge x y = true then
            rest
          else (x, y) :: rest
      | _ => rest

private theorem length_matProbesDummy_le {n s t : ℕ} {β : Type*} (L : HardLayout n s t)
    (u v : Fin L.nA) (π : PermSpace L) :
    ∀ T : ProbeTree n β, (matProbesDummy L u v π T).length ≤ probeCountDummy L u v π T
  | .ret _ => le_rfl
  | .probe q next => by
      have ih := length_matProbesDummy_le L u v π (next (dummyAnswer L u v π q))
      cases q with
      | adjMatrix x y => simp only [matProbesDummy, probeCountDummy]; split_ifs <;> simp <;> omega
      | adjList _ _ => simp only [matProbesDummy, probeCountDummy]; omega
      | degree _ => simp only [matProbesDummy, probeCountDummy]; omega

private theorem mem_matProbesDummy_ne {n s t : ℕ} {β : Type*} (L : HardLayout n s t)
    (u v : Fin L.nA) (π : PermSpace L) (T : ProbeTree n β) :
    ∀ {p : Fin n × Fin n}, p ∈ matProbesDummy L u v π T →
      ¬ (p.1 = L.vA u ∧ p.2 = L.vA v) ∧ ¬ (p.1 = L.vA v ∧ p.2 = L.vA u) := by
  induction T with
  | ret _ => intro _ hp; simp [matProbesDummy] at hp
  | probe q next ih =>
      intro p hp
      cases q with
      | adjMatrix x y =>
          simp only [matProbesDummy] at hp
          split_ifs at hp with hcond
          · exact ih _ hp
          · rcases List.mem_cons.mp hp with rfl | hrest
            · push Not at hcond
              exact ⟨fun ⟨h1, h2⟩ ↦ hcond.1 h1 h2, fun ⟨h1, h2⟩ ↦ hcond.2.1 h1 h2⟩
            · exact ih _ hrest
      | adjList _ _ => exact ih _ hp
      | degree _ => exact ih _ hp

private def hitsColoredMatrix {n s t : ℕ} {β : Type*} (L : HardLayout n s t) (u v : Fin L.nA)
    (π : PermSpace L) (C : ColoredConfig L) (T : ProbeTree n β) : Bool :=
  (matProbesDummy L u v π T).any fun p ↦ C.isColoredEdge p.1 p.2

private theorem eval_eq_evalDummy_of_no_hit {n s t : ℕ} {β : Type*} (L : HardLayout n s t)
    {u v : Fin L.nA} (π : PermSpace L) (C : ColoredConfig L)
    (hred : (C.a0 = u ∧ v ∈ C.redSet) ∨ (C.a0 = v ∧ u ∈ C.redSet)) :
    ∀ T : ProbeTree n β,
      hitsColoredSlot L u v π T = false →
      hitsColoredMatrix L u v π C T = false →
      T.eval (mkHardGraph L π C) = evalDummy L u v π T
  | .ret _, _, _ => by simp [evalDummy]
  | .probe q next, hslot, hmat => by
      simp only [hitsColoredSlot, Bool.or_eq_false_iff] at hslot
      rcases hslot with ⟨hslot_here, hslot_rest⟩
      have hans : (mkHardGraph L π C).answer q = dummyAnswer L u v π q := by
        cases q with
        | degree w =>
            simp only [GraphInput.answer_degree, dummyAnswer]
            exact mkHardGraph_deg L π C w
        | adjList w i =>
            simp only [GraphInput.answer_adjList, dummyAnswer]
            dsimp only at hslot_here
            cases hr : L.role w with
            | inA a =>
                rw [hr] at hslot_here
                by_cases hi : i < L.nA + s
                · simp only [hi, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hslot_here
                  simp only [hi, hslot_here, ↓reduceDIte]
                  exact mkHardGraph_adjList_inA_black L π C hr hi hslot_here
                · simp only [hi, ↓reduceDIte]
                  exact mkHardGraph_adjList_inA_none L π C hr hi
            | inSa a j => exact mkHardGraph_adjList_inSa L π C hr i
            | inB b =>
                rw [hr] at hslot_here
                by_cases hi : i < t + 1
                · simp only [hi, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hslot_here
                  simp only [hi, hslot_here, ↓reduceDIte]
                  exact mkHardGraph_adjList_inB_black L π C hr hi hslot_here
                · simp only [hi, ↓reduceDIte]
                  exact mkHardGraph_adjList_inB_none L π C hr hi
            | inSb b j => exact mkHardGraph_adjList_inSb L π C hr i
            | iso => exact mkHardGraph_adjList_iso L π C hr i
        | adjMatrix x y =>
            classical
            simp only [GraphInput.answer_adjMatrix, dummyAnswer, mkHardGraph_adj]
            by_cases hspec : (x = L.vA u ∧ y = L.vA v) ∨ (x = L.vA v ∧ y = L.vA u) ∨
                L.isBlackEdge x y = true
            · rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hbl
              · have hc : C.isColoredEdge (L.vA u) (L.vA v) = true := by
                  simp only [ColoredConfig.isColoredEdge_vA, decide_eq_true_eq]
                  rcases hred with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1.symm, h2⟩
                  · exact Or.inr ⟨h1.symm, h2⟩
                simp [hc]
              · have hc : C.isColoredEdge (L.vA v) (L.vA u) = true := by
                  simp only [ColoredConfig.isColoredEdge_vA, decide_eq_true_eq]
                  rcases hred with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr ⟨h1.symm, h2⟩
                  · exact Or.inl ⟨h1.symm, h2⟩
                simp [hc]
              · simp [hbl]
            · have hmat' : C.isColoredEdge x y = false := by
                simp only [hitsColoredMatrix, matProbesDummy, hspec, ↓reduceIte, List.any_cons,
                  Bool.or_eq_false_iff] at hmat
                exact hmat.1
              push Not at hspec
              rcases hspec with ⟨huv1, huv2, hbl⟩
              have hblf : L.isBlackEdge x y = false := Bool.eq_false_iff.mpr hbl
              have hdec : decide ((x = L.vA u ∧ y = L.vA v) ∨ (x = L.vA v ∧ y = L.vA u)) =
                  false :=
                decide_eq_false (not_or.mpr ⟨not_and.mpr huv1, not_and.mpr huv2⟩)
              simp [hblf, hmat', hdec]
      have hmat_rest : hitsColoredMatrix L u v π C (next (dummyAnswer L u v π q)) = false := by
        cases q with
        | adjMatrix x y =>
            simp only [hitsColoredMatrix, matProbesDummy] at hmat ⊢
            split_ifs at hmat
            · exact hmat
            · exact (Bool.or_eq_false_iff.mp (by simpa [List.any_cons] using hmat)).2
        | adjList _ _ => exact hmat
        | degree _ => exact hmat
      simp only [ProbeTree.eval_probe, evalDummy, hans]
      exact eval_eq_evalDummy_of_no_hit L π C hred _ hslot_rest hmat_rest

/-! ### Part 3: Bounding `Pr_π[hitsColoredSlot]` via product `PartialBlack` fibers -/

private structure ProdPartial {n s t : ℕ} (L : HardLayout n s t) where
  fA : Fin L.nA → PartialBlack (L.nA + s) s
  fB : Fin L.nB → PartialBlack (t + 1) 1

private def ProdPartial.empty {n s t : ℕ} (L : HardLayout n s t) : ProdPartial L where
  fA _ := PartialBlack.empty (L.nA + s) s
  fB _ := PartialBlack.empty (t + 1) 1

private def ProdPartial.totalDom {n s t : ℕ} {L : HardLayout n s t} (F : ProdPartial L) : ℕ :=
  (∑ a : Fin L.nA, (F.fA a).dom.card) + (∑ b : Fin L.nB, (F.fB b).dom.card)

private def ProdPartial.fiber {n s t : ℕ} {L : HardLayout n s t} (F : ProdPartial L) :
    Finset (PermSpace L) :=
  (Fintype.piFinset fun a ↦ (F.fA a).fiber) ×ˢ (Fintype.piFinset fun b ↦ (F.fB b).fiber)

private theorem ProdPartial.fiber_empty {n s t : ℕ} (L : HardLayout n s t) :
    (ProdPartial.empty L).fiber = Finset.univ := by
  ext ⟨πA, πB⟩
  simp [ProdPartial.fiber, ProdPartial.empty, PartialBlack.fiber_empty]

private theorem ProdPartial.totalDom_empty {n s t : ℕ} (L : HardLayout n s t) :
    (ProdPartial.empty L).totalDom = 0 := by
  simp [ProdPartial.totalDom, ProdPartial.empty, PartialBlack.dom_empty]

private theorem ProdPartial.card_fiber {n s t : ℕ} {L : HardLayout n s t} (F : ProdPartial L) :
    F.fiber.card = (∏ a : Fin L.nA, (F.fA a).fiber.card) *
      (∏ b : Fin L.nB, (F.fB b).fiber.card) := by
  simp [ProdPartial.fiber, Finset.card_product, Fintype.card_piFinset]

private theorem ProdPartial.card_fiber_pos {n s t : ℕ} {L : HardLayout n s t} (F : ProdPartial L) :
    0 < F.fiber.card := by
  rw [F.card_fiber]
  refine Nat.mul_pos (Finset.prod_pos fun a _ ↦ ?_) (Finset.prod_pos fun b _ ↦ ?_)
  · rw [PartialBlack.card_fiber_eq_factorial]; exact Nat.factorial_pos _
  · rw [PartialBlack.card_fiber_eq_factorial]; exact Nat.factorial_pos _

private theorem ProdPartial.card_filter_coordA {n s t : ℕ} {L : HardLayout n s t}
    (F : ProdPartial L) (a : Fin L.nA) (P : Equiv.Perm (Fin (L.nA + s)) → Prop) [DecidablePred P] :
    (F.fiber.filter fun π ↦ P (π.1 a)).card * (F.fA a).fiber.card =
      ((F.fA a).fiber.filter P).card * F.fiber.card := by
  let restCard := (∏ a' ∈ Finset.univ.erase a, (F.fA a').fiber.card) *
    (∏ b : Fin L.nB, (F.fB b).fiber.card)
  have hFcard : F.fiber.card = (F.fA a).fiber.card * restCard := by
    rw [F.card_fiber, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]; ring
  let fA' : Fin L.nA → Finset (Equiv.Perm (Fin (L.nA + s))) :=
    Function.update (fun a' ↦ (F.fA a').fiber) a ((F.fA a).fiber.filter P)
  have hset : (F.fiber.filter fun π ↦ P (π.1 a)) =
      (Fintype.piFinset fA') ×ˢ (Fintype.piFinset fun b ↦ (F.fB b).fiber) := by
    ext ⟨πA, πB⟩
    simp only [ProdPartial.fiber, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, fA']
    constructor
    · rintro ⟨⟨hA, hB⟩, hP⟩
      refine ⟨fun a' ↦ ?_, hB⟩
      by_cases ha' : a' = a
      · subst ha'; simp [Function.update, hA a', hP]
      · simp [Function.update, ha', hA a']
    · rintro ⟨hA, hB⟩
      have ha_mem := hA a
      simp only [Function.update_self, Finset.mem_filter] at ha_mem
      refine ⟨⟨fun a' ↦ ?_, hB⟩, ha_mem.2⟩
      by_cases ha' : a' = a
      · subst ha'; exact ha_mem.1
      · have := hA a'; simp only [Function.update, ha', ↓reduceDIte] at this; exact this
  have hfilt : (F.fiber.filter fun π ↦ P (π.1 a)).card =
      ((F.fA a).fiber.filter P).card * restCard := by
    rw [hset, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have hprod : ∏ x ∈ Finset.univ.erase a, (fA' x).card =
        ∏ x ∈ Finset.univ.erase a, (F.fA x).fiber.card :=
      Finset.prod_congr rfl fun x hx ↦ by
        simp [fA', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    simp only [fA', Function.update_self, hprod, restCard]; ring
  rw [hfilt, hFcard]; ring

private theorem ProdPartial.card_filter_coordB {n s t : ℕ} {L : HardLayout n s t}
    (F : ProdPartial L) (b : Fin L.nB) (P : Equiv.Perm (Fin (t + 1)) → Prop) [DecidablePred P] :
    (F.fiber.filter fun π ↦ P (π.2 b)).card * (F.fB b).fiber.card =
      ((F.fB b).fiber.filter P).card * F.fiber.card := by
  let restCard := (∏ a : Fin L.nA, (F.fA a).fiber.card) *
    (∏ b' ∈ Finset.univ.erase b, (F.fB b').fiber.card)
  have hFcard : F.fiber.card = (F.fB b).fiber.card * restCard := by
    rw [F.card_fiber, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]; ring
  let fB' : Fin L.nB → Finset (Equiv.Perm (Fin (t + 1))) :=
    Function.update (fun b' ↦ (F.fB b').fiber) b ((F.fB b).fiber.filter P)
  have hset : (F.fiber.filter fun π ↦ P (π.2 b)) =
      (Fintype.piFinset fun a ↦ (F.fA a).fiber) ×ˢ (Fintype.piFinset fB') := by
    ext ⟨πA, πB⟩
    simp only [ProdPartial.fiber, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, fB']
    constructor
    · rintro ⟨⟨hA, hB⟩, hP⟩
      refine ⟨hA, fun b' ↦ ?_⟩
      by_cases hb' : b' = b
      · subst hb'; simp [Function.update, hB b', hP]
      · simp [Function.update, hb', hB b']
    · rintro ⟨hA, hB⟩
      have hb_mem := hB b
      simp only [Function.update_self, Finset.mem_filter] at hb_mem
      refine ⟨⟨hA, fun b' ↦ ?_⟩, hb_mem.2⟩
      by_cases hb' : b' = b
      · subst hb'; exact hb_mem.1
      · have := hB b'; simp only [Function.update, hb', ↓reduceDIte] at this; exact this
  have hfilt : (F.fiber.filter fun π ↦ P (π.2 b)).card =
      ((F.fB b).fiber.filter P).card * restCard := by
    rw [hset, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    have hprod : ∏ x ∈ Finset.univ.erase b, (fB' x).card =
        ∏ x ∈ Finset.univ.erase b, (F.fB x).fiber.card :=
      Finset.prod_congr rfl fun x hx ↦ by
        simp [fB', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    simp only [fB', Function.update_self, hprod, restCard]; ring
  rw [hfilt, hFcard]; ring

private def ProdPartial.updateA {n s t : ℕ} {L : HardLayout n s t}
    (F : ProdPartial L) (a : Fin L.nA) (idx y : Fin (L.nA + s))
    (hfix : (F.fA a).val idx = none) (hy_black : y.1 < L.nA + s - s)
    (hy_fresh : y ∉ (F.fA a).img) : ProdPartial L where
  fA := Function.update F.fA a ((F.fA a).extend idx y hfix hy_black hy_fresh)
  fB := F.fB

private theorem ProdPartial.fiber_updateA {n s t : ℕ} {L : HardLayout n s t}
    (F : ProdPartial L) (a : Fin L.nA) (idx y : Fin (L.nA + s))
    (hfix : (F.fA a).val idx = none) (hy_black : y.1 < L.nA + s - s)
    (hy_fresh : y ∉ (F.fA a).img) :
    (F.updateA a idx y hfix hy_black hy_fresh).fiber = (F.fiber.filter fun π ↦ π.1 a idx = y) ∧
    (F.updateA a idx y hfix hy_black hy_fresh).totalDom = F.totalDom + 1 := by
  refine ⟨?_, ?_⟩
  · ext ⟨πA, πB⟩
    simp only [ProdPartial.fiber, ProdPartial.updateA, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_filter]
    constructor
    · rintro ⟨hA, hB⟩
      have ha_mem := hA a
      simp only [Function.update_self, PartialBlack.mem_fiber_iff,
        PartialBlack.val_extend] at ha_mem
      refine ⟨⟨fun a' ↦ ?_, hB⟩, ha_mem idx y (by simp)⟩
      by_cases ha' : a' = a
      · subst ha'
        refine PartialBlack.mem_fiber_iff.mpr fun j z hj ↦ ?_
        have hjne : j ≠ idx := fun h ↦ by rw [h, hfix] at hj; simp at hj
        exact ha_mem j z (by simp [hjne, hj])
      · have := hA a'; simp only [Function.update, ha', ↓reduceDIte] at this; exact this
    · rintro ⟨⟨hA, hB⟩, hEq⟩
      refine ⟨fun a' ↦ ?_, hB⟩
      by_cases ha' : a' = a
      · subst ha'
        simp only [Function.update_self, PartialBlack.mem_fiber_iff, PartialBlack.val_extend]
        intro j z hj
        split_ifs at hj with hj'
        · subst hj'; exact hEq.trans (Option.some.inj hj)
        · exact (PartialBlack.mem_fiber_iff.mp (hA a')) j z hj
      · simp [Function.update, ha', hA a']
  · unfold ProdPartial.totalDom
    have hsumA : ∑ a' : Fin L.nA, ((F.updateA a idx y hfix hy_black hy_fresh).fA a').dom.card =
        (∑ a' : Fin L.nA, (F.fA a').dom.card) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ
          (fun a' ↦ ((F.updateA a idx y hfix hy_black hy_fresh).fA a').dom.card)
          (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ (fun a' ↦ (F.fA a').dom.card) (Finset.mem_univ a)]
      have hrest : ∑ x ∈ Finset.univ.erase a,
            ((F.updateA a idx y hfix hy_black hy_fresh).fA x).dom.card =
          ∑ x ∈ Finset.univ.erase a, (F.fA x).dom.card :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [ProdPartial.updateA, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]
      simp only [ProdPartial.updateA, Function.update_self, PartialBlack.card_dom_extend]; omega
    simp only [ProdPartial.updateA] at hsumA ⊢
    omega

private def ProdPartial.updateB {n s t : ℕ} {L : HardLayout n s t}
    (F : ProdPartial L) (b : Fin L.nB) (idx y : Fin (t + 1))
    (hfix : (F.fB b).val idx = none) (hy_black : y.1 < t + 1 - 1)
    (hy_fresh : y ∉ (F.fB b).img) : ProdPartial L where
  fA := F.fA
  fB := Function.update F.fB b ((F.fB b).extend idx y hfix hy_black hy_fresh)

private theorem ProdPartial.fiber_updateB {n s t : ℕ} {L : HardLayout n s t}
    (F : ProdPartial L) (b : Fin L.nB) (idx y : Fin (t + 1))
    (hfix : (F.fB b).val idx = none) (hy_black : y.1 < t + 1 - 1)
    (hy_fresh : y ∉ (F.fB b).img) :
    (F.updateB b idx y hfix hy_black hy_fresh).fiber = (F.fiber.filter fun π ↦ π.2 b idx = y) ∧
    (F.updateB b idx y hfix hy_black hy_fresh).totalDom = F.totalDom + 1 := by
  refine ⟨?_, ?_⟩
  · ext ⟨πA, πB⟩
    simp only [ProdPartial.fiber, ProdPartial.updateB, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_filter]
    constructor
    · rintro ⟨hA, hB⟩
      have hb_mem := hB b
      simp only [Function.update_self, PartialBlack.mem_fiber_iff,
        PartialBlack.val_extend] at hb_mem
      refine ⟨⟨hA, fun b' ↦ ?_⟩, hb_mem idx y (by simp)⟩
      by_cases hb' : b' = b
      · subst hb'
        refine PartialBlack.mem_fiber_iff.mpr fun j z hj ↦ ?_
        have hjne : j ≠ idx := fun h ↦ by rw [h, hfix] at hj; simp at hj
        exact hb_mem j z (by simp [hjne, hj])
      · have := hB b'; simp only [Function.update, hb', ↓reduceDIte] at this; exact this
    · rintro ⟨⟨hA, hB⟩, hEq⟩
      refine ⟨hA, fun b' ↦ ?_⟩
      by_cases hb' : b' = b
      · subst hb'
        simp only [Function.update_self, PartialBlack.mem_fiber_iff, PartialBlack.val_extend]
        intro j z hj
        split_ifs at hj with hj'
        · subst hj'; exact hEq.trans (Option.some.inj hj)
        · exact (PartialBlack.mem_fiber_iff.mp (hB b')) j z hj
      · simp [Function.update, hb', hB b']
  · unfold ProdPartial.totalDom
    have hsumB : ∑ b' : Fin L.nB, ((F.updateB b idx y hfix hy_black hy_fresh).fB b').dom.card =
        (∑ b' : Fin L.nB, (F.fB b').dom.card) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ
          (fun b' ↦ ((F.updateB b idx y hfix hy_black hy_fresh).fB b').dom.card)
          (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ (fun b' ↦ (F.fB b').dom.card) (Finset.mem_univ b)]
      have hrest : ∑ x ∈ Finset.univ.erase b,
            ((F.updateB b idx y hfix hy_black hy_fresh).fB x).dom.card =
          ∑ x ∈ Finset.univ.erase b, (F.fB x).dom.card :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [ProdPartial.updateB, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]
      simp only [ProdPartial.updateB, Function.update_self, PartialBlack.card_dom_extend]; omega
    simp only [ProdPartial.updateB] at hsumB ⊢
    omega

private theorem card_hitsColoredSlot_combine {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {t k : ℕ} {S T hitSet : Finset α} {vals : Finset γ} {proj : α → γ}
    {branch : γ → Finset α}
    (hsub : T ⊆ hitSet ∪ vals.biUnion branch)
    (hhit : t * hitSet.card ≤ 2 * S.card)
    (hbranch : ∀ y ∈ vals, t * (branch y).card ≤ 2 * k * (S.filter fun x ↦ proj x = y).card) :
    t * T.card ≤ 2 * (k + 1) * S.card := by
  have hsum_proj : ∑ y ∈ vals, (S.filter fun x ↦ proj x = y).card ≤ S.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨_, _, hm⟩
        exact (Finset.mem_filter.mp hm).1
    · intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc t * T.card
      ≤ t * (hitSet.card + ∑ y ∈ vals, (branch y).card) :=
          Nat.mul_le_mul_left t ((Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))
    _ = t * hitSet.card + ∑ y ∈ vals, t * (branch y).card := by rw [Nat.mul_add, Finset.mul_sum]
    _ ≤ 2 * S.card + ∑ y ∈ vals, 2 * k * (S.filter fun x ↦ proj x = y).card :=
          Nat.add_le_add hhit (Finset.sum_le_sum hbranch)
    _ = 2 * S.card + 2 * k * ∑ y ∈ vals, (S.filter fun x ↦ proj x = y).card := by
          rw [Finset.mul_sum]
    _ ≤ 2 * S.card + 2 * k * S.card := Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_proj) _
    _ = 2 * (k + 1) * S.card := by ring

/-- **Claim C**: for any `ProbeTree` of dummy-oracle depth `≤ k` on `F.fiber` with
`2 * (F.totalDom + k) ≤ t`, at most a `2 k / t` fraction of `π ∈ F.fiber` hit a colored slot. -/
private theorem card_hitsColoredSlot_le {n s t : ℕ} {β : Type*} (L : HardLayout n s t)
    (u v : Fin L.nA) :
    ∀ (k : ℕ) (T : ProbeTree n β) (F : ProdPartial L),
      (∀ π ∈ F.fiber, probeCountDummy L u v π T ≤ k) →
      2 * (F.totalDom + k) ≤ t →
      t * (F.fiber.filter fun π ↦ hitsColoredSlot L u v π T = true).card ≤
        2 * k * F.fiber.card
  | _, .ret _, _, _, _ => by simp [hitsColoredSlot]
  | 0, .probe q next, F, hk, _ => by
      exfalso
      obtain ⟨π, hπ⟩ := Finset.card_pos.mp F.card_fiber_pos
      have := hk π hπ
      simp [probeCountDummy] at this
  | k + 1, .probe q next, F, hk, htot => by
      have hdet : ∀ (ans : ProbeAnswer q),
          (∀ π ∈ F.fiber, dummyAnswer L u v π q = ans) →
          (∀ π ∈ F.fiber, hitsColoredSlot L u v π (.probe q next) =
            hitsColoredSlot L u v π (next ans)) →
          t * (F.fiber.filter fun π ↦ hitsColoredSlot L u v π (.probe q next) = true).card ≤
            2 * (k + 1) * F.fiber.card := by
        intro ans hans hhit
        have heq : (F.fiber.filter fun π ↦ hitsColoredSlot L u v π (.probe q next) = true) =
            (F.fiber.filter fun π ↦ hitsColoredSlot L u v π (next ans) = true) :=
          Finset.filter_congr fun π hπ ↦ by rw [hhit π hπ]
        rw [heq]
        have hk' : ∀ π ∈ F.fiber, probeCountDummy L u v π (next ans) ≤ k := by
          intro π hπ; have h := hk π hπ; simp only [probeCountDummy, hans π hπ] at h; omega
        exact (card_hitsColoredSlot_le L u v k (next ans) F hk' (by omega)).trans
          (Nat.mul_le_mul_right _ (by omega))
      cases q with
      | degree w => exact hdet (L.fixedDeg w) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      | adjMatrix x y =>
          exact hdet (decide ((x = L.vA u ∧ y = L.vA v) ∨ (x = L.vA v ∧ y = L.vA u)) ||
            L.isBlackEdge x y) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      | adjList w i =>
          cases hr : L.role w with
          | iso =>
              exact hdet none (fun _ _ ↦ by simp [dummyAnswer, hr])
                (fun _ _ ↦ by simp [hitsColoredSlot, dummyAnswer, hr])
          | inSa a j =>
              exact hdet (if i = 0 then some (L.vA a) else none)
                (fun _ _ ↦ by simp [dummyAnswer, hr])
                (fun _ _ ↦ by simp [hitsColoredSlot, dummyAnswer, hr])
          | inSb b j =>
              exact hdet (if i = 0 then some (L.vB b) else none)
                (fun _ _ ↦ by simp [dummyAnswer, hr])
                (fun _ _ ↦ by simp [hitsColoredSlot, dummyAnswer, hr])
          | inA a =>
              by_cases hi : i < L.nA + s
              · let idx : Fin (L.nA + s) := ⟨i, hi⟩
                cases hfix : (F.fA a).val idx with
                | some y =>
                    have hy_lt : y.1 < L.nA := by have := (F.fA a).lt_black idx y hfix; omega
                    exact hdet (some (L.vSa a ⟨y.1, hy_lt⟩))
                      (fun π hπ ↦ by
                        have hπa : π.1 a ∈ (F.fA a).fiber :=
                          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hπ).1) a
                        have hπy : π.1 a idx = y := (PartialBlack.mem_fiber_iff.mp hπa) idx y hfix
                        simp [dummyAnswer, hr, hi, idx, hπy, hy_lt])
                      (fun π hπ ↦ by
                        have hπa : π.1 a ∈ (F.fA a).fiber :=
                          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hπ).1) a
                        have hπy : π.1 a idx = y := (PartialBlack.mem_fiber_iff.mp hπa) idx y hfix
                        have hnot : ¬ L.nA ≤ y.1 := by omega
                        simp [hitsColoredSlot, dummyAnswer, hr, hi, idx, hπy, hy_lt, hnot])
                | none =>
                    classical
                    let hitSet := F.fiber.filter fun π ↦ L.nA ≤ (π.1 a idx).1
                    let blackVals := Finset.univ.filter fun y : Fin (L.nA + s) ↦
                      y.1 < L.nA ∧ y ∉ (F.fA a).img
                    have hsub : (F.fiber.filter fun π ↦
                          hitsColoredSlot L u v π (.probe (.adjList w i) next) = true) ⊆
                        hitSet ∪ blackVals.biUnion fun y ↦
                          F.fiber.filter fun π ↦ π.1 a idx = y ∧
                            hitsColoredSlot L u v π (next (if hy : y.1 < L.nA then
                              some (L.vSa a ⟨y.1, hy⟩) else none)) = true := by
                      intro π hπ
                      rcases Finset.mem_filter.mp hπ with ⟨hπF, hhit⟩
                      rw [Finset.mem_union]
                      by_cases hge : L.nA ≤ (π.1 a idx).1
                      · exact Or.inl (Finset.mem_filter.mpr ⟨hπF, hge⟩)
                      · right
                        have hlt : (π.1 a idx).1 < L.nA := by omega
                        have hnot_img : π.1 a idx ∉ (F.fA a).img := by
                          intro hmem
                          rcases PartialBlack.mem_img_iff.mp hmem with ⟨j, hj⟩
                          have hπa := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hπF).1) a
                          have heq : j = idx :=
                            (π.1 a).injective ((PartialBlack.mem_fiber_iff.mp hπa) j _ hj)
                          rw [heq, hfix] at hj; simp at hj
                        refine Finset.mem_biUnion.mpr ⟨π.1 a idx,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnot_img⟩,
                          Finset.mem_filter.mpr ⟨hπF, rfl, ?_⟩⟩
                        simp only [hitsColoredSlot, dummyAnswer, hr, hi, idx, hge, hlt,
                          decide_false, Bool.false_or, ↓reduceDIte] at hhit ⊢
                        exact hhit
                    have hhit_card : (L.nA + s - (F.fA a).dom.card) * hitSet.card =
                        s * F.fiber.card := by
                      have hcf := F.card_filter_coordA a (fun σ ↦ L.nA ≤ (σ idx).1)
                      have hbase := (F.fA a).card_fiber_colored_at (show s ≤ L.nA + s by omega) hfix
                      have hsub_eq : L.nA + s - s = L.nA := by omega
                      rw [hsub_eq] at hbase
                      have hpos : 0 < (F.fA a).fiber.card := by
                        rw [PartialBlack.card_fiber_eq_factorial]; exact Nat.factorial_pos _
                      apply Nat.eq_of_mul_eq_mul_right hpos
                      calc (L.nA + s - (F.fA a).dom.card) * hitSet.card * (F.fA a).fiber.card
                          = (L.nA + s - (F.fA a).dom.card) *
                              (hitSet.card * (F.fA a).fiber.card) := by ring
                        _ = (L.nA + s - (F.fA a).dom.card) *
                              (((F.fA a).fiber.filter fun σ ↦ L.nA ≤ (σ idx).1).card *
                                F.fiber.card) := by rw [hcf]
                        _ = ((L.nA + s - (F.fA a).dom.card) *
                              ((F.fA a).fiber.filter fun σ ↦ L.nA ≤ (σ idx).1).card) *
                              F.fiber.card := by ring
                        _ = (s * (F.fA a).fiber.card) * F.fiber.card := by rw [hbase]
                        _ = s * F.fiber.card * (F.fA a).fiber.card := by ring
                    have hhit_bound : t * hitSet.card ≤ 2 * F.fiber.card := by
                      have hdom_le : (F.fA a).dom.card ≤ F.totalDom :=
                        (Finset.single_le_sum (f := fun a' ↦ (F.fA a').dom.card)
                          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans
                          (Nat.le_add_right _ _)
                      have hdenom : s * t ≤ 2 * (L.nA + s - (F.fA a).dom.card) := by
                        change s * t ≤ 2 * (s * t + s - (F.fA a).dom.card)
                        have hlt : (F.fA a).dom.card ≤ s * t + s := by
                          have := L.hs; have := L.ht; nlinarith
                        zify [hlt]; have := L.hs; have := L.ht; nlinarith
                      have hmul : s * (t * hitSet.card) ≤ s * (2 * F.fiber.card) := by
                        calc s * (t * hitSet.card) = (s * t) * hitSet.card := by ring
                          _ ≤ 2 * (L.nA + s - (F.fA a).dom.card) * hitSet.card :=
                              Nat.mul_le_mul_right _ hdenom
                          _ = 2 * ((L.nA + s - (F.fA a).dom.card) * hitSet.card) := by ring
                          _ = 2 * (s * F.fiber.card) := by rw [hhit_card]
                          _ = s * (2 * F.fiber.card) := by ring
                      exact Nat.le_of_mul_le_mul_left hmul (by have := L.hs; omega)
                    have hbranch : ∀ y ∈ blackVals,
                        t * (F.fiber.filter fun π ↦ π.1 a idx = y ∧
                          hitsColoredSlot L u v π (next (if hy : y.1 < L.nA then
                            some (L.vSa a ⟨y.1, hy⟩) else none)) = true).card ≤
                        2 * k * (F.fiber.filter fun π ↦ π.1 a idx = y).card := by
                      intro y hy
                      rcases (Finset.mem_filter.mp hy).2 with ⟨hylt, hy_fresh⟩
                      have hy_black : y.1 < L.nA + s - s := by omega
                      let F' := F.updateA a idx y hfix hy_black hy_fresh
                      obtain ⟨hF'_fiber, htot'⟩ := F.fiber_updateA a idx y hfix hy_black hy_fresh
                      have hk' : ∀ π ∈ F'.fiber,
                          probeCountDummy L u v π (next (some (L.vSa a ⟨y.1, hylt⟩))) ≤ k := by
                        intro π hπ
                        rw [hF'_fiber, Finset.mem_filter] at hπ
                        have h := hk π hπ.1
                        simp only [probeCountDummy, dummyAnswer, hr, hi, idx, hπ.2, hylt,
                          ↓reduceDIte] at h
                        omega
                      have hih := card_hitsColoredSlot_le L u v k
                        (next (some (L.vSa a ⟨y.1, hylt⟩))) F' hk'
                        (by rw [htot']; omega)
                      rw [hF'_fiber] at hih
                      have hfilt_eq :
                          (F.fiber.filter fun π ↦ π.1 a idx = y ∧
                            hitsColoredSlot L u v π (next (if hy : y.1 < L.nA then
                              some (L.vSa a ⟨y.1, hy⟩) else none)) = true) =
                          ((F.fiber.filter fun π ↦ π.1 a idx = y).filter fun π ↦
                            hitsColoredSlot L u v π
                              (next (some (L.vSa a ⟨y.1, hylt⟩))) = true) := by
                        ext π; simp only [Finset.mem_filter, hylt, ↓reduceDIte]; tauto
                      rw [hfilt_eq]; exact hih
                    exact card_hitsColoredSlot_combine (proj := fun π ↦ π.1 a idx) hsub hhit_bound
                      hbranch
              · exact hdet none (fun _ _ ↦ by simp [dummyAnswer, hr, hi])
                  (fun _ _ ↦ by simp [hitsColoredSlot, dummyAnswer, hr, hi])
          | inB b =>
              by_cases hi : i < t + 1
              · let idx : Fin (t + 1) := ⟨i, hi⟩
                cases hfix : (F.fB b).val idx with
                | some y =>
                    have hy_lt : y.1 < t := by have := (F.fB b).lt_black idx y hfix; omega
                    exact hdet (some (L.vSb b ⟨y.1, hy_lt⟩))
                      (fun π hπ ↦ by
                        have hπb : π.2 b ∈ (F.fB b).fiber :=
                          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hπ).2) b
                        have hπy : π.2 b idx = y := (PartialBlack.mem_fiber_iff.mp hπb) idx y hfix
                        simp [dummyAnswer, hr, hi, idx, hπy, hy_lt])
                      (fun π hπ ↦ by
                        have hπb : π.2 b ∈ (F.fB b).fiber :=
                          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hπ).2) b
                        have hπy : π.2 b idx = y := (PartialBlack.mem_fiber_iff.mp hπb) idx y hfix
                        have hnot : ¬ t ≤ y.1 := by omega
                        simp [hitsColoredSlot, dummyAnswer, hr, hi, idx, hπy, hy_lt, hnot])
                | none =>
                    classical
                    let hitSet := F.fiber.filter fun π ↦ t ≤ (π.2 b idx).1
                    let blackVals := Finset.univ.filter fun y : Fin (t + 1) ↦
                      y.1 < t ∧ y ∉ (F.fB b).img
                    have hsub : (F.fiber.filter fun π ↦
                          hitsColoredSlot L u v π (.probe (.adjList w i) next) = true) ⊆
                        hitSet ∪ blackVals.biUnion fun y ↦
                          F.fiber.filter fun π ↦ π.2 b idx = y ∧
                            hitsColoredSlot L u v π (next (if hy : y.1 < t then
                              some (L.vSb b ⟨y.1, hy⟩) else none)) = true := by
                      intro π hπ
                      rcases Finset.mem_filter.mp hπ with ⟨hπF, hhit⟩
                      rw [Finset.mem_union]
                      by_cases hge : t ≤ (π.2 b idx).1
                      · exact Or.inl (Finset.mem_filter.mpr ⟨hπF, hge⟩)
                      · right
                        have hlt : (π.2 b idx).1 < t := by omega
                        have hnot_img : π.2 b idx ∉ (F.fB b).img := by
                          intro hmem
                          rcases PartialBlack.mem_img_iff.mp hmem with ⟨j, hj⟩
                          have hπb := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hπF).2) b
                          have heq : j = idx :=
                            (π.2 b).injective ((PartialBlack.mem_fiber_iff.mp hπb) j _ hj)
                          rw [heq, hfix] at hj; simp at hj
                        refine Finset.mem_biUnion.mpr ⟨π.2 b idx,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnot_img⟩,
                          Finset.mem_filter.mpr ⟨hπF, rfl, ?_⟩⟩
                        simp only [hitsColoredSlot, dummyAnswer, hr, hi, idx, hge, hlt,
                          decide_false, Bool.false_or, ↓reduceDIte] at hhit ⊢
                        exact hhit
                    have hhit_card : (t + 1 - (F.fB b).dom.card) * hitSet.card =
                        1 * F.fiber.card := by
                      have hcf := F.card_filter_coordB b (fun σ ↦ t ≤ (σ idx).1)
                      have hbase := (F.fB b).card_fiber_colored_at (show 1 ≤ t + 1 by omega) hfix
                      have hsub_eq : t + 1 - 1 = t := by omega
                      rw [hsub_eq] at hbase
                      have hpos : 0 < (F.fB b).fiber.card := by
                        rw [PartialBlack.card_fiber_eq_factorial]; exact Nat.factorial_pos _
                      apply Nat.eq_of_mul_eq_mul_right hpos
                      calc (t + 1 - (F.fB b).dom.card) * hitSet.card * (F.fB b).fiber.card
                          = (t + 1 - (F.fB b).dom.card) *
                              (hitSet.card * (F.fB b).fiber.card) := by ring
                        _ = (t + 1 - (F.fB b).dom.card) *
                              (((F.fB b).fiber.filter fun σ ↦ t ≤ (σ idx).1).card *
                                F.fiber.card) := by rw [hcf]
                        _ = ((t + 1 - (F.fB b).dom.card) *
                              ((F.fB b).fiber.filter fun σ ↦ t ≤ (σ idx).1).card) *
                              F.fiber.card := by ring
                        _ = (1 * (F.fB b).fiber.card) * F.fiber.card := by rw [hbase]
                        _ = 1 * F.fiber.card * (F.fB b).fiber.card := by ring
                    have hhit_bound : t * hitSet.card ≤ 2 * F.fiber.card := by
                      have hdom_le : (F.fB b).dom.card ≤ F.totalDom :=
                        (Finset.single_le_sum (f := fun b' ↦ (F.fB b').dom.card)
                          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)).trans (Nat.le_add_left _ _)
                      have hdenom : t ≤ 2 * (t + 1 - (F.fB b).dom.card) := by omega
                      calc t * hitSet.card
                          ≤ 2 * (t + 1 - (F.fB b).dom.card) * hitSet.card :=
                            Nat.mul_le_mul_right _ hdenom
                        _ = 2 * ((t + 1 - (F.fB b).dom.card) * hitSet.card) := by ring
                        _ = 2 * (1 * F.fiber.card) := by rw [hhit_card]
                        _ = 2 * F.fiber.card := by ring
                    have hbranch : ∀ y ∈ blackVals,
                        t * (F.fiber.filter fun π ↦ π.2 b idx = y ∧
                          hitsColoredSlot L u v π (next (if hy : y.1 < t then
                            some (L.vSb b ⟨y.1, hy⟩) else none)) = true).card ≤
                        2 * k * (F.fiber.filter fun π ↦ π.2 b idx = y).card := by
                      intro y hy
                      rcases (Finset.mem_filter.mp hy).2 with ⟨hylt, hy_fresh⟩
                      have hy_black : y.1 < t + 1 - 1 := by omega
                      let F' := F.updateB b idx y hfix hy_black hy_fresh
                      obtain ⟨hF'_fiber, htot'⟩ := F.fiber_updateB b idx y hfix hy_black hy_fresh
                      have hk' : ∀ π ∈ F'.fiber,
                          probeCountDummy L u v π (next (some (L.vSb b ⟨y.1, hylt⟩))) ≤ k := by
                        intro π hπ
                        rw [hF'_fiber, Finset.mem_filter] at hπ
                        have h := hk π hπ.1
                        simp only [probeCountDummy, dummyAnswer, hr, hi, idx, hπ.2, hylt,
                          ↓reduceDIte] at h
                        omega
                      have hih := card_hitsColoredSlot_le L u v k
                        (next (some (L.vSb b ⟨y.1, hylt⟩))) F' hk'
                        (by rw [htot']; omega)
                      rw [hF'_fiber] at hih
                      have hfilt_eq :
                          (F.fiber.filter fun π ↦ π.2 b idx = y ∧
                            hitsColoredSlot L u v π (next (if hy : y.1 < t then
                              some (L.vSb b ⟨y.1, hy⟩) else none)) = true) =
                          ((F.fiber.filter fun π ↦ π.2 b idx = y).filter fun π ↦
                            hitsColoredSlot L u v π
                              (next (some (L.vSb b ⟨y.1, hylt⟩))) = true) := by
                        ext π; simp only [Finset.mem_filter, hylt, ↓reduceDIte]; tauto
                      rw [hfilt_eq]; exact hih
                    exact card_hitsColoredSlot_combine (proj := fun π ↦ π.2 b idx) hsub hhit_bound
                      hbranch
              · exact hdet none (fun _ _ ↦ by simp [dummyAnswer, hr, hi])
                  (fun _ _ ↦ by simp [hitsColoredSlot, dummyAnswer, hr, hi])

/-! ### Part 4: Red-edge orientation count and deterministic contradiction -/

private theorem card_hitsColoredMatrix_le {n s t : ℕ} {β : Type*} (L : HardLayout n s t)
    {u v : Fin L.nA} (huv : u ≠ v) (π : PermSpace L) (T : ProbeTree n β) {f : ℕ}
    (hf : probeCountDummy L u v π T ≤ f) :
    t * ((redEdgeConfigs L u v).filter fun C ↦ hitsColoredMatrix L u v π C T = true).card ≤
      f * (redEdgeConfigs L u v).card := by
  let Lst := matProbesDummy L u v π T
  have hlen : Lst.length ≤ f := (length_matProbesDummy_le L u v π T).trans hf
  have hlist_bound : ∀ (l : List (Fin n × Fin n)),
      (∀ p ∈ l, ¬ (p.1 = L.vA u ∧ p.2 = L.vA v) ∧ ¬ (p.1 = L.vA v ∧ p.2 = L.vA u)) →
      t * ((redEdgeConfigs L u v).filter fun C ↦
        l.any (fun p ↦ C.isColoredEdge p.1 p.2) = true).card ≤
          l.length * (redEdgeConfigs L u v).card := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p tl ih =>
        intro hp
        have hsub : ((redEdgeConfigs L u v).filter fun C ↦
              (p :: tl).any (fun q ↦ C.isColoredEdge q.1 q.2) = true) ⊆
            ((redEdgeConfigs L u v).filter fun C ↦ C.isColoredEdge p.1 p.2 = true) ∪
            ((redEdgeConfigs L u v).filter fun C ↦
              tl.any (fun q ↦ C.isColoredEdge q.1 q.2) = true) := by
          intro C hC
          rcases Finset.mem_filter.mp hC with ⟨hCr, hany⟩
          simp only [List.any_cons, Bool.or_eq_true] at hany
          rw [Finset.mem_union]
          rcases hany with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨hCr, h1⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hCr, h2⟩)
        have h1 := card_redEdgeConfigs_isColoredEdge_le L huv p.1 p.2
          (hp p (List.mem_cons_self ..)).1 (hp p (List.mem_cons_self ..)).2
        have h2 := ih fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
        calc t * ((redEdgeConfigs L u v).filter fun C ↦
                (p :: tl).any (fun q ↦ C.isColoredEdge q.1 q.2) = true).card
            ≤ t * (((redEdgeConfigs L u v).filter fun C ↦ C.isColoredEdge p.1 p.2 = true).card +
                ((redEdgeConfigs L u v).filter fun C ↦
                  tl.any (fun q ↦ C.isColoredEdge q.1 q.2) = true).card) :=
              Nat.mul_le_mul_left t ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
          _ = t * ((redEdgeConfigs L u v).filter fun C ↦ C.isColoredEdge p.1 p.2 = true).card +
                t * ((redEdgeConfigs L u v).filter fun C ↦
                  tl.any (fun q ↦ C.isColoredEdge q.1 q.2) = true).card := Nat.mul_add _ _ _
          _ ≤ (redEdgeConfigs L u v).card + tl.length * (redEdgeConfigs L u v).card :=
              Nat.add_le_add h1 h2
          _ = (p :: tl).length * (redEdgeConfigs L u v).card := by simp; ring
  have h1 := hlist_bound Lst fun p hp ↦ mem_matProbesDummy_ne L u v π T hp
  exact h1.trans (Nat.mul_le_mul_right _ hlen)

/-- On any fixed ordered pair `u < v` in `A`, a deterministic `f`-probe tree with `9 f ≤ t`
orients `{vA u, vA v}` away from `a₀` on at least a `1 / 6` fraction of all `(π, C)` where
`{u, v}` is a red edge. -/
private theorem card_away_from_a0_ge {n s t : ℕ} (L : HardLayout n s t)
    {u v : Fin L.nA} (huv : u < v) (T : ProbeTree n EdgeDir) {f : ℕ}
    (hprobes : ∀ G : GraphInput n, T.probeCount G ≤ f) (hf : 9 * f ≤ t) :
    let E := (Finset.univ : Finset (PermSpace L)) ×ˢ redEdgeConfigs L u v
    let Away := E.filter fun x ↦
      (x.2.a0 = u ∧ T.eval (mkHardGraph L x.1 x.2) = .forward) ∨
      (x.2.a0 = v ∧ T.eval (mkHardGraph L x.1 x.2) = .backward)
    E.card ≤ 6 * Away.card := by
  intro E Away
  let T' := T.truncate f .forward
  have heval_eq : ∀ G : GraphInput n, T'.eval G = T.eval G := fun G ↦
    ProbeTree.eval_truncate_of_le G .forward f T (hprobes G)
  have hdum_le : ∀ π : PermSpace L, probeCountDummy L u v π T' ≤ f := fun π ↦
    probeCountDummy_truncate_le L u v π .forward f T
  let GoodSlot : Finset (PermSpace L) :=
    Finset.univ.filter fun π ↦ hitsColoredSlot L u v π T' = false
  let BadSlot : Finset (PermSpace L) :=
    Finset.univ.filter fun π ↦ hitsColoredSlot L u v π T' = true
  have hslot_part : Fintype.card (PermSpace L) = GoodSlot.card + BadSlot.card := by
    rw [← Finset.card_univ]
    have hun : (Finset.univ : Finset (PermSpace L)) = GoodSlot ∪ BadSlot := by
      ext π; simp [GoodSlot, BadSlot]
    have hdisj : Disjoint GoodSlot BadSlot := Finset.disjoint_left.mpr fun π h1 h2 ↦ by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      simp [a] at b
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hbad_slot : t * BadSlot.card ≤ 2 * f * Fintype.card (PermSpace L) := by
    have h := card_hitsColoredSlot_le L u v f T' (ProdPartial.empty L)
      (fun π _ ↦ hdum_le π) (by rw [ProdPartial.totalDom_empty]; omega)
    simpa only [ProdPartial.fiber_empty, Finset.card_univ, BadSlot] using h
  have hhalf := card_redEdgeConfigs_center_half L (ne_of_lt huv)
  let R := (redEdgeConfigs L u v).card
  let P := Fintype.card (PermSpace L)
  have hper_pi : ∀ π ∈ GoodSlot,
      t * R ≤ 2 * t * ((redEdgeConfigs L u v).filter fun C ↦
        (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
        (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward)).card + 2 * f * R := by
    intro π hπ
    have hslot_f : hitsColoredSlot L u v π T' = false := (Finset.mem_filter.mp hπ).2
    let BadMat := (redEdgeConfigs L u v).filter fun C ↦ hitsColoredMatrix L u v π C T' = true
    have hbm : t * BadMat.card ≤ f * R :=
      card_hitsColoredMatrix_le L (ne_of_lt huv) π T' (hdum_le π)
    let AwayPi := (redEdgeConfigs L u v).filter fun C ↦
      (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
      (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward)
    have hstep : ∀ (c : Fin L.nA) (S : Finset (ColoredConfig L)),
        2 * S.card = R →
        (∀ C ∈ S, C ∈ redEdgeConfigs L u v ∧
          (hitsColoredMatrix L u v π C T' = false →
            (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
            (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward))) →
        t * R ≤ 2 * t * AwayPi.card + 2 * f * R := by
      intro _ S hScard hSmem
      have hsub : S ⊆ AwayPi ∪ BadMat := by
        intro C hC
        obtain ⟨hCr, himp⟩ := hSmem C hC
        rw [Finset.mem_union]
        cases hmat : hitsColoredMatrix L u v π C T'
        · exact Or.inl (Finset.mem_filter.mpr ⟨hCr, himp hmat⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hCr, hmat⟩)
      have hcard_le : S.card ≤ AwayPi.card + BadMat.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc t * R = t * (2 * S.card) := by rw [hScard]
        _ = 2 * t * S.card := by ring
        _ ≤ 2 * t * (AwayPi.card + BadMat.card) := Nat.mul_le_mul_left _ hcard_le
        _ = 2 * t * AwayPi.card + 2 * (t * BadMat.card) := by ring
        _ ≤ 2 * t * AwayPi.card + 2 * (f * R) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hbm) _
        _ = 2 * t * AwayPi.card + 2 * f * R := by ring
    cases hans : evalDummy L u v π T' with
    | forward =>
        refine hstep u ((redEdgeConfigs L u v).filter fun C ↦ C.a0 = u) hhalf.1 fun C hC ↦ ?_
        rcases Finset.mem_filter.mp hC with ⟨hCr, ha0⟩
        refine ⟨hCr, fun hmat ↦ Or.inl ⟨ha0, ?_⟩⟩
        rw [← heval_eq,
          eval_eq_evalDummy_of_no_hit L π C (mem_redEdgeConfigs_iff.mp hCr) T' hslot_f hmat, hans]
    | backward =>
        refine hstep v ((redEdgeConfigs L u v).filter fun C ↦ C.a0 = v) hhalf.2 fun C hC ↦ ?_
        rcases Finset.mem_filter.mp hC with ⟨hCr, ha0⟩
        refine ⟨hCr, fun hmat ↦ Or.inr ⟨ha0, ?_⟩⟩
        rw [← heval_eq,
          eval_eq_evalDummy_of_no_hit L π C (mem_redEdgeConfigs_iff.mp hCr) T' hslot_f hmat, hans]
  have haway_sum : ∑ π ∈ GoodSlot,
      ((redEdgeConfigs L u v).filter fun C ↦
        (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
        (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward)).card ≤ Away.card := by
    have hsum_all : Away.card = ∑ π : PermSpace L,
        ((redEdgeConfigs L u v).filter fun C ↦
          (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
          (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward)).card := by
      simp only [Away, E, Finset.card_filter, Finset.sum_product]
    rw [hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum_good : GoodSlot.card * (t * R) ≤ 2 * t * Away.card + 2 * f * (P * R) := by
    calc GoodSlot.card * (t * R)
        = ∑ _π ∈ GoodSlot, (t * R) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ π ∈ GoodSlot,
            (2 * t * ((redEdgeConfigs L u v).filter fun C ↦
              (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
              (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward)).card + 2 * f * R) :=
            Finset.sum_le_sum hper_pi
      _ = 2 * t * (∑ π ∈ GoodSlot,
            ((redEdgeConfigs L u v).filter fun C ↦
              (C.a0 = u ∧ T.eval (mkHardGraph L π C) = .forward) ∨
              (C.a0 = v ∧ T.eval (mkHardGraph L π C) = .backward)).card) +
            GoodSlot.card * (2 * f * R) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * t * Away.card + P * (2 * f * R) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ haway_sum)
              (Nat.mul_le_mul_right _ (by omega))
      _ = 2 * t * Away.card + 2 * f * (P * R) := by ring
  have hEcard : E.card = P * R := by simp [E, P, R, Finset.card_product]
  have hPeq : P = GoodSlot.card + BadSlot.card := hslot_part
  have hcomb : t * (P * R) ≤ 2 * t * Away.card + 4 * f * (P * R) := by
    calc t * (P * R)
        = GoodSlot.card * (t * R) + (t * BadSlot.card) * R := by rw [hPeq]; ring
      _ ≤ (2 * t * Away.card + 2 * f * (P * R)) + (2 * f * P) * R :=
            Nat.add_le_add hsum_good (Nat.mul_le_mul_right R hbad_slot)
      _ = 2 * t * Away.card + 4 * f * (P * R) := by ring
  have ht_pos : 0 < t := by have := L.ht; omega
  have hmul : t * (P * R) ≤ t * (6 * Away.card) := by nlinarith
  rw [hEcard]
  exact Nat.le_of_mul_le_mul_left hmul ht_pos

/-- Predicate that ordered pair `(u, v)` (`u < v`) is oriented away from `C.a0` by `A`. -/
private def redEdgeAway {n s t : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (L : HardLayout n s t) (π : PermSpace L) (C : ColoredConfig L) (u v : Fin L.nA) : Prop :=
  ∃ h : u < v,
    (C.a0 = u ∧ A.eval (mkHardGraph L π C) ⟨L.vA u, L.vA v, L.vA_lt_vA h⟩ = .forward) ∨
    (C.a0 = v ∧ A.eval (mkHardGraph L π C) ⟨L.vA u, L.vA v, L.vA_lt_vA h⟩ = .backward)

/-- Number of red edges incident to `a₀` oriented away from `a₀` by `A`. -/
private noncomputable def redOutDeg {n s t : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (L : HardLayout n s t) (π : PermSpace L) (C : ColoredConfig L) : ℕ := by
  classical
  exact (C.redSet.filter fun a ↦
    redEdgeAway A L π C C.a0 a ∨ redEdgeAway A L π C a C.a0).card

private theorem redOutDeg_le_s {n s t : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (L : HardLayout n s t) (π : PermSpace L) (C : ColoredConfig L) :
    redOutDeg A L π C ≤ s := by
  classical
  calc redOutDeg A L π C ≤ C.redSet.card := Finset.card_filter_le _ _
    _ = s := C.redSet_card

private theorem redOutDeg_le_outDegree {n s t : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (L : HardLayout n s t) (π : PermSpace L) (C : ColoredConfig L) :
    redOutDeg A L π C ≤ outDegree (A.toOrientation (mkHardGraph L π C)) (L.vA C.a0) := by
  classical
  rw [A.outDegree_toOrientation (mkHardGraph L π C) (L.vA C.a0)]
  unfold redOutDeg
  refine Finset.card_le_card_of_injOn L.vA ?_ (fun _ _ _ _ h ↦ L.vA_inj h)
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨hared, hdir⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hadj : (mkHardGraph L π C).graph.Adj (L.vA C.a0) (L.vA a) := by
    rw [mkHardGraph_adj]; right
    simp [ColoredConfig.isColoredEdge_vA, hared]
  refine ⟨hadj, ?_⟩
  rcases hdir with ⟨hlt, ⟨-, hfw⟩ | ⟨hEq, -⟩⟩ | ⟨hgt, ⟨hEq, -⟩ | ⟨-, hbw⟩⟩
  · left; refine ⟨L.vA_lt_vA hlt, ?_⟩; rw [EdgeQuery.ofNe_of_lt (L.vA_lt_vA hlt)]; exact hfw
  · exact absurd hEq (ne_of_lt hlt)
  · exact absurd hEq (ne_of_gt hgt)
  · right; refine ⟨L.vA_lt_vA hgt, ?_⟩
    rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt (L.vA_lt_vA hgt)]; exact hbw

/-- **Core deterministic lower bound**: no deterministic LCA `A` with worst-case probe complexity
`f` satisfying `9 * f ≤ t` can produce an `r`-orientation (`⌊r⌋ = r₀`, `s = 24 * r₀`) on at least
`9 / 10` of all hard forests `mkHardGraph L π C`. -/
private theorem det_lca_hard_forest_fail {n r₀ t : ℕ} {r : ℝ}
    (hr₀ : 1 ≤ r₀) (hr : r < (r₀ : ℝ) + 1)
    (L : HardLayout n (24 * r₀) t)
    (A : DetLCA n (EdgeQuery n) EdgeDir) {f : ℕ}
    [DecidablePred fun x : PermSpace L × ColoredConfig L ↦
      ¬ A.IsROrientationOn (mkHardGraph L x.1 x.2) r]
    (hprobes : ∀ G q, A.probeCount G q ≤ f) (hf : 9 * f ≤ t) :
    let Ω := PermSpace L × ColoredConfig L
    Fintype.card Ω <
      10 * (Finset.univ.filter fun x : Ω ↦
        ¬ A.IsROrientationOn (mkHardGraph L x.1 x.2) r).card := by
  classical
  intro Ω
  let Bad : Finset Ω :=
    Finset.univ.filter fun x : Ω ↦ ¬ A.IsROrientationOn (mkHardGraph L x.1 x.2) r
  let Pairs : Finset (Fin L.nA × Fin L.nA) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hsum_eq : ∑ x : Ω, redOutDeg A L x.1 x.2 =
      ∑ p ∈ Pairs, (((Finset.univ : Finset (PermSpace L)) ×ˢ redEdgeConfigs L p.1 p.2).filter
        fun x ↦ redEdgeAway A L x.1 x.2 p.1 p.2).card := by
    have hinner : ∀ x : Ω, redOutDeg A L x.1 x.2 =
        ∑ p ∈ Pairs, if x.2 ∈ redEdgeConfigs L p.1 p.2 ∧
          redEdgeAway A L x.1 x.2 p.1 p.2 then 1 else 0 := by
      intro ⟨π, C⟩
      rw [← Finset.card_filter]
      unfold redOutDeg
      refine Finset.card_bij
        (fun a _ ↦ if C.a0 < a then (C.a0, a) else (a, C.a0)) ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨hared, ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩⟩
        · simp only [hlt, ↓reduceIte, Finset.mem_filter, Pairs, Finset.mem_univ, true_and,
            mem_redEdgeConfigs_iff]
          exact ⟨Or.inl hared, ⟨hlt, hdir⟩⟩
        · have hnot : ¬ C.a0 < a := not_lt.mpr (le_of_lt hgt)
          simp only [hnot, ↓reduceIte, Finset.mem_filter, Pairs, Finset.mem_univ, true_and,
            mem_redEdgeConfigs_iff]
          exact ⟨hgt, Or.inr hared, ⟨hgt, hdir⟩⟩
      · intro a₁ ha₁ a₂ ha₂ hEq
        have hne1 : a₁ ≠ C.a0 := fun h ↦ C.a0_notMem (h ▸ (Finset.mem_filter.mp ha₁).1)
        have hne2 : a₂ ≠ C.a0 := fun h ↦ C.a0_notMem (h ▸ (Finset.mem_filter.mp ha₂).1)
        by_cases h1 : C.a0 < a₁ <;> by_cases h2 : C.a0 < a₂ <;>
          simp only [h1, h2, ↓reduceIte] at hEq
        · exact congrArg Prod.snd hEq
        · exact absurd (congrArg Prod.fst hEq).symm hne2
        · exact absurd (congrArg Prod.fst hEq) hne1
        · exact congrArg Prod.fst hEq
      · intro ⟨u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hred, ⟨huv, ⟨ha0, hfw⟩ | ⟨ha0, hbw⟩⟩⟩
        · dsimp only at huv ha0 hfw hred
          have hv : v ∈ C.redSet := by
            rcases mem_redEdgeConfigs_iff.mp hred with ⟨-, h⟩ | ⟨hEq, -⟩
            · exact h
            · exact absurd (ha0.symm.trans hEq) (ne_of_lt huv)
          have hlt : C.a0 < v := ha0 ▸ huv
          refine ⟨v, Finset.mem_filter.mpr ⟨hv, Or.inl ⟨hlt, Or.inl ⟨rfl, ?_⟩⟩⟩, ?_⟩
          · subst ha0; exact hfw
          · simp only [ha0, huv, ↓reduceIte]
        · dsimp only at huv ha0 hbw hred
          have hu : u ∈ C.redSet := by
            rcases mem_redEdgeConfigs_iff.mp hred with ⟨hEq, -⟩ | ⟨-, h⟩
            · exact absurd (ha0.symm.trans hEq) (ne_of_gt huv)
            · exact h
          have hgt : u < C.a0 := ha0 ▸ huv
          refine ⟨u, Finset.mem_filter.mpr ⟨hu, Or.inr ⟨hgt, Or.inr ⟨rfl, ?_⟩⟩⟩, ?_⟩
          · subst ha0; exact hbw
          · simp only [ha0, not_lt.mpr (le_of_lt huv), ↓reduceIte]
    calc ∑ x : Ω, redOutDeg A L x.1 x.2
        = ∑ x : Ω, ∑ p ∈ Pairs, if x.2 ∈ redEdgeConfigs L p.1 p.2 ∧
            redEdgeAway A L x.1 x.2 p.1 p.2 then 1 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ hinner x
      _ = ∑ p ∈ Pairs, ∑ x : Ω, if x.2 ∈ redEdgeConfigs L p.1 p.2 ∧
            redEdgeAway A L x.1 x.2 p.1 p.2 then 1 else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [(Finset.mem_product.mp hx).2]
          · intro x _ hx
            have hnot : x.2 ∉ redEdgeConfigs L p.1 p.2 := fun h ↦
              hx (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hnot]
  have hsum_pairs : ∑ p ∈ Pairs,
      ((Finset.univ : Finset (PermSpace L)) ×ˢ redEdgeConfigs L p.1 p.2).card =
      (24 * r₀) * Fintype.card Ω := by
    have hcount_C : ∀ C : ColoredConfig L,
        (Pairs.filter fun p ↦ C ∈ redEdgeConfigs L p.1 p.2).card = 24 * r₀ := by
      intro C
      refine Eq.trans ?_ C.redSet_card
      refine (Finset.card_bij (fun a _ ↦ if C.a0 < a then (C.a0, a) else (a, C.a0)) ?_ ?_ ?_).symm
      · intro a ha
        have hne : a ≠ C.a0 := fun h ↦ C.a0_notMem (h ▸ ha)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ C.a0 < a := not_lt.mpr (le_of_lt hlt)
          simp [hnot, Pairs, hlt, ha]
        · simp [hgt, Pairs, ha]
      · intro a₁ ha₁ a₂ ha₂ hEq
        have hne1 : a₁ ≠ C.a0 := fun h ↦ C.a0_notMem (h ▸ ha₁)
        have hne2 : a₂ ≠ C.a0 := fun h ↦ C.a0_notMem (h ▸ ha₂)
        by_cases h1 : C.a0 < a₁ <;> by_cases h2 : C.a0 < a₂ <;>
          simp only [h1, h2, ↓reduceIte] at hEq
        · exact congrArg Prod.snd hEq
        · exact absurd (congrArg Prod.fst hEq).symm hne2
        · exact absurd (congrArg Prod.fst hEq) hne1
        · exact congrArg Prod.fst hEq
      · intro ⟨u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hred⟩
        have huv : u < v := (Finset.mem_filter.mp hpP).2
        rcases mem_redEdgeConfigs_iff.mp hred with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact ⟨v, hv, by simp [hu, huv]⟩
        · exact ⟨u, hu, by simp only [hv, not_lt.mpr (le_of_lt huv), ↓reduceIte]⟩
    calc ∑ p ∈ Pairs, ((Finset.univ : Finset (PermSpace L)) ×ˢ redEdgeConfigs L p.1 p.2).card
        = ∑ p ∈ Pairs, Fintype.card (PermSpace L) * (redEdgeConfigs L p.1 p.2).card := by
            refine Finset.sum_congr rfl fun p _ ↦ by simp [Finset.card_product]
      _ = Fintype.card (PermSpace L) * ∑ p ∈ Pairs, (redEdgeConfigs L p.1 p.2).card := by
            rw [← Finset.mul_sum]
      _ = Fintype.card (PermSpace L) *
            ∑ C : ColoredConfig L, (Pairs.filter fun p ↦ C ∈ redEdgeConfigs L p.1 p.2).card := by
            congr 1; simp only [Finset.card_filter]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.card_filter]; congr 1; ext C; simp
      _ = Fintype.card (PermSpace L) * (Fintype.card (ColoredConfig L) * (24 * r₀)) := by
            rw [Finset.sum_congr rfl fun C _ ↦ hcount_C C, Finset.sum_const, Finset.card_univ,
              smul_eq_mul]
      _ = (24 * r₀) * Fintype.card Ω := by
            rw [show Fintype.card Ω =
              Fintype.card (PermSpace L) * Fintype.card (ColoredConfig L) from
                Fintype.card_prod _ _]
            ring
  have hlower : (24 * r₀) * Fintype.card Ω ≤ 6 * ∑ x : Ω, redOutDeg A L x.1 x.2 := by
    rw [← hsum_pairs, hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have huv : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    cases hA : A with
    | mk tA =>
        have hfilt : (((Finset.univ : Finset (PermSpace L)) ×ˢ redEdgeConfigs L p.1 p.2).filter
              fun x ↦ redEdgeAway ⟨tA⟩ L x.1 x.2 p.1 p.2) =
            (((Finset.univ : Finset (PermSpace L)) ×ˢ redEdgeConfigs L p.1 p.2).filter fun x ↦
              (x.2.a0 = p.1 ∧ (tA ⟨L.vA p.1, L.vA p.2, L.vA_lt_vA huv⟩).eval
                (mkHardGraph L x.1 x.2) = .forward) ∨
              (x.2.a0 = p.2 ∧ (tA ⟨L.vA p.1, L.vA p.2, L.vA_lt_vA huv⟩).eval
                (mkHardGraph L x.1 x.2) = .backward)) := by
          ext x
          simp only [Finset.mem_filter, redEdgeAway, DetLCA.eval_mk]
          exact ⟨fun ⟨hx, ⟨_, hdir⟩⟩ ↦ ⟨hx, hdir⟩, fun ⟨hx, hdir⟩ ↦ ⟨hx, ⟨huv, hdir⟩⟩⟩
        rw [hfilt]
        exact card_away_from_a0_ge L huv (tA ⟨L.vA p.1, L.vA p.2, L.vA_lt_vA huv⟩)
          (fun G ↦ by simpa [hA] using hprobes G ⟨L.vA p.1, L.vA p.2, L.vA_lt_vA huv⟩) hf
  have hsum_ge : 4 * r₀ * Fintype.card Ω ≤ ∑ x : Ω, redOutDeg A L x.1 x.2 := by nlinarith
  have hgood_bound : ∀ x : Ω, x ∉ Bad → redOutDeg A L x.1 x.2 ≤ r₀ := by
    intro x hx
    have hok : A.IsROrientationOn (mkHardGraph L x.1 x.2) r := by
      by_contra hbad
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
    have hdeg_le : (outDegree (A.toOrientation (mkHardGraph L x.1 x.2)) (L.vA x.2.a0) : ℝ) ≤ r :=
      hok.outDegree_le (L.vA x.2.a0)
    have hred_le : (redOutDeg A L x.1 x.2 : ℝ) ≤ r :=
      (Nat.cast_le.mpr (redOutDeg_le_outDegree A L x.1 x.2)).trans hdeg_le
    have hlt : (redOutDeg A L x.1 x.2 : ℝ) < (r₀ : ℝ) + 1 := hred_le.trans_lt hr
    have hlt_nat : redOutDeg A L x.1 x.2 < r₀ + 1 := by exact_mod_cast hlt
    omega
  have hupper : ∑ x : Ω, redOutDeg A L x.1 x.2 ≤
      (Fintype.card Ω - Bad.card) * r₀ + Bad.card * (24 * r₀) := by
    have hpart : (Finset.univ : Finset Ω) = (Finset.univ \ Bad) ∪ Bad := by
      ext x; simp
    rw [hpart, Finset.sum_union Finset.sdiff_disjoint]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ x ∈ Finset.univ \ Bad, redOutDeg A L x.1 x.2
          ≤ ∑ _x ∈ Finset.univ \ Bad, r₀ :=
            Finset.sum_le_sum fun x hx ↦ hgood_bound x (Finset.mem_sdiff.mp hx).2
        _ = (Fintype.card Ω - Bad.card) * r₀ := by
            rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, smul_eq_mul]
    · calc ∑ x ∈ Bad, redOutDeg A L x.1 x.2
          ≤ ∑ _x ∈ Bad, (24 * r₀) := Finset.sum_le_sum fun x _ ↦ redOutDeg_le_s A L x.1 x.2
        _ = Bad.card * (24 * r₀) := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_pos : 0 < Fintype.card Ω := by
    have : Nonempty (PermSpace L) := ⟨(fun _ ↦ Equiv.refl _, fun _ ↦ Equiv.refl _)⟩
    exact Fintype.card_pos
  have hbad_le : Bad.card ≤ Fintype.card Ω := by
    simpa [Finset.card_univ] using Finset.card_le_univ Bad
  by_contra hle
  push Not at hle
  have hle_bad : 10 * Bad.card ≤ Fintype.card Ω := hle
  have h10 : 10 * ∑ x : Ω, redOutDeg A L x.1 x.2 ≤ 33 * Fintype.card Ω * r₀ := by
    zify [hbad_le] at hupper hle_bad ⊢
    nlinarith
  have h40 : 40 * Fintype.card Ω * r₀ ≤ 10 * ∑ x : Ω, redOutDeg A L x.1 x.2 := by nlinarith
  nlinarith

/-! ### Part 5: Main lower bound theorems (`prop:lower-bound`, `thm:lower-bound-arb`) -/

private theorem no_lt_one_orientation_single_edge {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r < 1) :
    ∃ G : GraphInput n, G.graph.IsAcyclic ∧ ∀ D : DetLCA n (EdgeQuery n) EdgeDir,
      ¬ D.IsROrientationOn G r := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hlt : v0 < v1 := by change (0 : ℕ) < 1; omega
  let G0 : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ (x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact h01 h
        · exact h01 h.symm⟩ }
  have hacyc : G0.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin n ↦ x.1) ?_
    intro v u₁ u₂ h1 h2 hl1 hl2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [v0, v1] at hl1
    · rcases h2 with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h h01.symm
      · rfl
  let G := GraphInput.ofSimpleGraph G0
  refine ⟨G, by simpa [G] using hacyc, fun D hok ↦ ?_⟩
  have hadj : G.graph.Adj v0 v1 := by
    rw [GraphInput.ofSimpleGraph_graph]; exact Or.inl ⟨rfl, rfl⟩
  cases hdir : D.eval G ⟨v0, v1, hlt⟩ with
  | forward =>
      have hdeg : 1 ≤ outDegree (D.toOrientation G) v0 := by
        rw [D.outDegree_toOrientation G v0]
        refine Finset.card_pos.mpr ⟨v1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadj, Or.inl ⟨hlt, ?_⟩⟩⟩
        rw [EdgeQuery.ofNe_of_lt hlt]; exact hdir
      have hle : (outDegree (D.toOrientation G) v0 : ℝ) ≤ r := hok.outDegree_le v0
      have h1 : (1 : ℝ) ≤ outDegree (D.toOrientation G) v0 := by exact_mod_cast hdeg
      linarith
  | backward =>
      have hdeg : 1 ≤ outDegree (D.toOrientation G) v1 := by
        rw [D.outDegree_toOrientation G v1]
        refine Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadj.symm, Or.inr ⟨hlt, ?_⟩⟩⟩
        rw [← EdgeQuery.ofNe_symm hadj.symm.ne, EdgeQuery.ofNe_of_lt hlt]; exact hdir
      have hle : (outDegree (D.toOrientation G) v1 : ℝ) ≤ r := hok.outDegree_le v1
      have h1 : (1 : ℝ) ≤ outDegree (D.toOrientation G) v1 := by exact_mod_cast hdeg
      linarith

/-- **Unbounded-degree orientation lower bound** (`arXiv:2501.02136`, Theorem 3.1,
): any randomized LCA (even with adjacency-list, adjacency-matrix, and
degree probes) that `r`-orients every `n`-vertex forest with probability at least `9 / 10` uses
worst-case probe complexity at least `√n / (864 r)` whenever `0 < r ≤ √n / 2000`. -/
theorem prop_lower_bound {n f : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr_pos : 0 < r)
    (hr_le : r ≤ Real.sqrt n / 2000)
    (A : RandLCA n (EdgeQuery n) EdgeDir)
    (hprobes : ∀ D ∈ A.support, ∀ G q, D.probeCount G q ≤ f)
    (hsucc : ∀ G : GraphInput n, G.graph.IsAcyclic →
      (9 / 10 : ℝ) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal) :
    Real.sqrt n / (864 * r) ≤ (f : ℝ) := by
  by_cases hr1 : r < 1
  · exfalso
    obtain ⟨G, hacyc, hnone⟩ := no_lt_one_orientation_single_edge hn hr1
    have hge := hsucc G hacyc
    have hempty : {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r} = ∅ := by
      ext D; simp [hnone D]
    rw [hempty] at hge
    simp at hge; linarith
  · push Not at hr1
    let r₀ : ℕ := Nat.floor r
    have hr₀_pos : 1 ≤ r₀ := Nat.le_floor (by norm_cast)
    have hr₀_le : (r₀ : ℝ) ≤ r := Nat.floor_le (by linarith)
    have hr_lt : r < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one r
    let s : ℕ := 24 * r₀
    have hs : 24 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    let t : ℕ := Nat.floor (Real.sqrt n / (4 * (s : ℝ)))
    have ht_real : (20 : ℝ) ≤ Real.sqrt n / (4 * (s : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hs_le : (s : ℝ) ≤ 24 * r := by
        simp only [s, Nat.cast_mul, Nat.cast_ofNat]; linarith
      linarith
    have ht : 10 ≤ t := by
      have : 20 ≤ t := Nat.le_floor ht_real
      omega
    have h4st_le : (4 * (s : ℝ) * (t : ℝ)) ≤ Real.sqrt n := by
      have ht_le : (t : ℝ) ≤ Real.sqrt n / (4 * (s : ℝ)) := Nat.floor_le (by positivity)
      have := (le_div_iff₀ (show (0 : ℝ) < 4 * (s : ℝ) by positivity)).mp ht_le
      linarith
    have hn_fit : (s * t + 1) * (s * t) + (t + 1) * (s * s * t - 2 * s) ≤ n := by
      have hsq : (4 * (s : ℝ) * (t : ℝ)) ^ 2 ≤ (n : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) h4st_le 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h1
      have h16 : 16 * s * s * t * t ≤ n := by
        have hcast : ((16 * s * s * t * t : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
        exact_mod_cast hcast
      have hsub : 2 * s ≤ s * s * t := by nlinarith
      have hle4 : (s * t + 1) * (s * t) + (t + 1) * (s * s * t - 2 * s) ≤ 4 * s * s * t * t := by
        zify [hsub]; nlinarith
      nlinarith
    let L : HardLayout n s t := ⟨hs, ht, hn_fit⟩
    let Ω := PermSpace L × ColoredConfig L
    have : Nonempty Ω := ⟨((fun _ ↦ Equiv.refl _, fun _ ↦ Equiv.refl _), Classical.arbitrary _)⟩
    let D_in : PMF (GraphInput n) :=
      (Cslib.Probability.PMF.uniformOfFintype Ω).map fun x ↦ mkHardGraph L x.1 x.2
    have hsupp : ∀ G ∈ D_in.support,
        (9 / 10 : ℝ) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal := by
      intro G hG
      rcases (PMF.mem_support_map_iff _ _ _).mp hG with ⟨x, -, rfl⟩
      exact hsucc _ (mkHardGraph_isAcyclic L x.1 x.2)
    obtain ⟨D, _, hDprobes, hDsucc⟩ := yao_minimax A hprobes D_in hsupp
    classical
    let Bad : Finset Ω :=
      Finset.univ.filter fun x : Ω ↦ ¬ D.IsROrientationOn (mkHardGraph L x.1 x.2) r
    have hprob_eq : (D_in.toOuterMeasure {G | D.IsROrientationOn G r}).toReal =
        ((Fintype.card Ω - Bad.card : ℕ) : ℝ) / (Fintype.card Ω : ℝ) := by
      have hmap : D_in.toOuterMeasure {G | D.IsROrientationOn G r} =
          (Cslib.Probability.PMF.uniformOfFintype Ω).toOuterMeasure
            {x : Ω | D.IsROrientationOn (mkHardGraph L x.1 x.2) r} := by
        rw [PMF.toOuterMeasure_map_apply]; rfl
      rw [hmap, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      congr 1
      have hcompl : (Finset.univ.filter fun x : Ω ↦
            D.IsROrientationOn (mkHardGraph L x.1 x.2) r).card + Bad.card = Fintype.card Ω := by
        rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
        · congr 1; ext x; simp [Bad, em]
        · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsub_eq : (Finset.univ.filter fun x : Ω ↦
            x ∈ {x : Ω | D.IsROrientationOn (mkHardGraph L x.1 x.2) r}).card =
          Fintype.card Ω - Bad.card := by simpa only [Set.mem_ofPred_eq] using (by omega :
        (Finset.univ.filter fun x : Ω ↦ D.IsROrientationOn (mkHardGraph L x.1 x.2) r).card =
          Fintype.card Ω - Bad.card)
      rw [hsub_eq]
    have hbad_le : Bad.card ≤ Fintype.card Ω := by
      simpa [Finset.card_univ] using Finset.card_le_univ Bad
    have h10bad : 10 * Bad.card ≤ Fintype.card Ω := by
      rw [hprob_eq] at hDsucc
      have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [le_div_iff₀ hNpos] at hDsucc
      have hcast : ((10 * Bad.card : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        rw [Nat.cast_sub hbad_le] at hDsucc
        push_cast; linarith
      exact_mod_cast hcast
    have hnot_le : ¬ 9 * f ≤ t := fun hle ↦ by
      have hlt := det_lca_hard_forest_fail hr₀_pos hr_lt L D hDprobes hle
      exact not_lt.mpr h10bad hlt
    have ht_lt : (t : ℝ) + 1 ≤ 9 * (f : ℝ) := by exact_mod_cast (show t + 1 ≤ 9 * f by omega)
    have hdiv_lt : Real.sqrt n / (4 * (s : ℝ)) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : Real.sqrt n / (36 * (s : ℝ)) ≤ (f : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (show (0 : ℝ) < 4 * (s : ℝ) by positivity)).mp
        (hdiv_lt.trans_le ht_lt)
      linarith
    have hs_le : 36 * (s : ℝ) ≤ 864 * r := by
      simp only [s, Nat.cast_mul, Nat.cast_ofNat]; linarith
    calc Real.sqrt n / (864 * r)
        ≤ Real.sqrt n / (36 * (s : ℝ)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hs_le
      _ ≤ (f : ℝ) := h1

/-- **Lower bound for orientation in unbounded-degree graphs** (`arXiv:2501.02136`, Theorem 1.1,
): for any `n ≥ 2` and `r > 0`, any randomized LCA that `r`-orients
every `n`-vertex forest with probability at least `0.9` requires `Ω(n^{1/2} / r)` worst-case probes
per query (specifically `√n / (864 r) ≤ f` whenever `r ≤ √n / 2000`, and `√n / (2000 r) ≤ max f 1`
for all `r > 0`). -/
theorem thm_lower_bound_arb {n f : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr_pos : 0 < r)
    (A : RandLCA n (EdgeQuery n) EdgeDir)
    (hprobes : ∀ D ∈ A.support, ∀ G q, D.probeCount G q ≤ f)
    (hsucc : ∀ G : GraphInput n, HasArboricityLe G.graph 1 →
      (9 / 10 : ℝ) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal) :
    (r ≤ Real.sqrt n / 2000 → Real.sqrt n / (864 * r) ≤ (f : ℝ)) ∧
    Real.sqrt n / (2000 * r) ≤ max (f : ℝ) 1 := by
  have hsucc' : ∀ G : GraphInput n, G.graph.IsAcyclic →
      (9 / 10 : ℝ) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal := fun G h ↦
    hsucc G (hasArboricityLe_one_iff.mpr h)
  refine ⟨fun hr_le ↦ prop_lower_bound hn hr_pos hr_le A hprobes hsucc', ?_⟩
  by_cases hr_le : r ≤ Real.sqrt n / 2000
  · have h := prop_lower_bound hn hr_pos hr_le A hprobes hsucc'
    have hcmp : Real.sqrt n / (2000 * r) ≤ Real.sqrt n / (864 * r) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
    exact (hcmp.trans h).trans (le_max_left _ _)
  · push Not at hr_le
    have hlt : Real.sqrt n / (2000 * r) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact hlt.trans (le_max_right _ _)

end Papers.arxiv_2501_02136
