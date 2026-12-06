module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerry Seekamp, "Orbits of toric promotion
   on bridge sums", arXiv:2512.00692, https://arxiv.org/abs/2512.00692v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.Basic
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import Papers.arxiv_2512_00692.Basics
import Papers.arxiv_2512_00692.BridgeIndependence
import Papers.arxiv_2512_00692.CompleteSumOrder
import Papers.arxiv_2512_00692.Corona

/-!
# Iterative Bridge-Sum Conjecture and Counterexamples for Source Discrepancies

This module formalizes Seekamp's iterative bridge-sum conjecture (`arXiv:2512.00692`) together
with its unconditionally proved all-trees specialization and concrete, machine-checked
counterexamples on canonical `SimpleGraph` carriers documenting the boundary and dependency
omissions in the literal source statements, all verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_00692.IsTreeOrComplete`,
  `Papers.arxiv_2512_00692.IsLinearBridgeChainAt`,
  `Papers.arxiv_2512_00692.IsLinearBridgeChain`,
  `Papers.arxiv_2512_00692.IsIteratedBridgeChain`: predicates for nonempty tree-or-complete
  factors, sequential `q`-component bridge chains, and general `q`-component iterated bridge
  assemblies.
- `Papers.arxiv_2512_00692.IterativeTreeCompleteBridgeConjecture`: statement that every
  sequential `q`-component bridge chain (`q ≥ 2`) of nonempty trees and complete graphs on `N`
  total vertices has toric promotion orbit length `N * (N - 1)`.
- `Papers.arxiv_2512_00692.IsIteratedTreeBridge`,
  `Papers.arxiv_2512_00692.all_trees_iterated_bridge_orbitLength`: unconditional proof of the
  all-trees special case (`q ≥ 2`) via `bridgeJoin_isTree` and `defant_tree_orbit_length`.
- `Papers.arxiv_2512_00692.single_component_complete_three_counterexample`: `q = 1` boundary
  witness on `K_3` (`3 ≠ 6`), showing why `q ≥ 2` (`≥ 1` bridge sum) is essential.
- `Papers.arxiv_2512_00692.counterexample_tree_order_one`: `m = 1` boundary witness on the
  one-vertex tree `(⊤ : SimpleGraph Unit)` (`1 ≠ 0`).
- `Papers.arxiv_2512_00692.counterexample_simple_bridge_attachment_tree`,
  `Papers.arxiv_2512_00692.counterexample_simple_bridge_attachment_complete`,
  `Papers.arxiv_2512_00692.counterexample_simple_bridge_attachment_order_three`,
  `Papers.arxiv_2512_00692.counterexample_cycle_bridge_active_label`: witnesses on
  `SimpleGraph.cycleGraph 5` bridged with trees and complete graphs showing that orbit lengths
  genuinely depend on both the attachment vertex `s₀ ∈ V_S` (`60 ≠ 90` for `m = n = 1` and
  `112 ≠ 168` for `m = n = 3`) and the active label `i` (`112 ≠ 168` on the same graph and
  labeling).

## Source correspondence

Corresponds to `OrbitsOfToricPromotionOnBridgeSums.tex`:
- Section 4.1 (`OrbitsOfToricPromotionOnBridgeSums.tex:643-655`) and Conjecture 16
  (`OrbitsOfToricPromotionOnBridgeSums.tex:649-652`): `IsTreeOrComplete`, `IsLinearBridgeChain`,
  `IsIteratedBridgeChain`, `IterativeTreeCompleteBridgeConjecture`,
  `all_trees_iterated_bridge_orbitLength`, `single_component_complete_three_counterexample`.

## Formalization Notes

- Theorem 2 (`OrbitsOfToricPromotionOnBridgeSums.tex:130-132`): for the `1`-vertex tree (`m = 1`),
  the orbit length is `1` rather than `1 * (1 - 1) = 0` (`counterexample_tree_order_one`).
- Theorem 5 (`OrbitsOfToricPromotionOnBridgeSums.tex:158-161`) and Theorem 6
  (`OrbitsOfToricPromotionOnBridgeSums.tex:163-166`): the prose omits the attachment vertex
  `s₀ ∈ V_S` and active label `i`; varying `s₀` on `cycleGraph 5` while keeping `(S, m, ϕ, i)`
  fixed changes the orbit length from `60` to `90` (`m = n = 1`) and from `112` to `168`
  (`m = n = 3`), and varying `i` on a fixed graph and labeling changes the orbit length from `112`
  to `168`.
- Section 4.2 (`OrbitsOfToricPromotionOnBridgeSums.tex:656-670`): the prose defines `V'` as the
  vertex set of `K` or `T` instead of `V_C`, indexes `n + 1` vertices `ω(0), …, ω(n)` in an
  `n`-element set, leaves `k` unbound in `∑_{\ell = k}^{n - 2} R_\ell = w_\sigma (m + n - 1)`,
  and writes `w_\sigma` as a function of the labeling `σ` alone whereas
  `counterexample_cycle_bridge_active_label` shows the cycle-bridge multiplier `w ∈ {2, 3}` depends
  on the active label `i` and attachment vertex `s₀` as well.
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

universe u

/-! ### 1. Iterative Bridge Sums of Trees and Complete Graphs -/

section IterativeBridgeConjecture

/-- A simple graph on a nonempty vertex type is a tree-or-complete building block when it is
either a tree or the complete graph `⊤`. -/
def IsTreeOrComplete {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ (G.IsTree ∨ G = ⊤)

/-- Definitional expansion of `IsTreeOrComplete`. -/
theorem isTreeOrComplete_def {V : Type*} (G : SimpleGraph V) :
    IsTreeOrComplete G = (Nonempty V ∧ (G.IsTree ∨ G = ⊤)) := by
  rfl

/-- Logical characterization of `IsTreeOrComplete`. -/
@[simp] theorem isTreeOrComplete_iff {V : Type*} (G : SimpleGraph V) :
    IsTreeOrComplete G ↔ Nonempty V ∧ (G.IsTree ∨ G = ⊤) := by
  rfl

/-- Every tree satisfies `IsTreeOrComplete`. -/
theorem isTreeOrComplete_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    IsTreeOrComplete G :=
  ⟨hG.nonempty, Or.inl hG⟩

/-- Every complete graph on a nonempty vertex type satisfies `IsTreeOrComplete`. -/
theorem isTreeOrComplete_top (V : Type*) [Nonempty V] :
    IsTreeOrComplete (⊤ : SimpleGraph V) :=
  ⟨‹Nonempty V›, Or.inr rfl⟩

/-- Every `IsTreeOrComplete` graph has a nonempty vertex set. -/
theorem IsTreeOrComplete.nonempty {V : Type*} {G : SimpleGraph V} (h : IsTreeOrComplete G) :
    Nonempty V :=
  h.1

/-- Every `IsTreeOrComplete` graph is connected. -/
theorem IsTreeOrComplete.connected {V : Type*} {G : SimpleGraph V} (h : IsTreeOrComplete G) :
    G.Connected := by
  have hne : Nonempty V := h.1
  rcases h.2 with hT | rfl
  · exact hT.connected
  · refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; rfl
    · exact Adj.reachable ((top_adj u v).mpr huv)

/-- Inductive witness that `G : SimpleGraph V` is constructed by sequentially bridge-summing `q`
tree-or-complete graphs `G₁, …, G_q`, where `ι : V_last → V` embeds the vertex set of the most
recently attached factor `G_q` into `V` so the next factor attaches at a vertex `ι u` of `G_q`. -/
inductive IsLinearBridgeChainAt :
    ℕ → ∀ {V V_last : Type u}, (V_last → V) → SimpleGraph V → Prop
  | one {V₁ : Type u} {G₁ : SimpleGraph V₁} :
      IsTreeOrComplete G₁ → IsLinearBridgeChainAt 1 id G₁
  | step {q : ℕ} {V V_last V_next : Type u} {ι : V_last → V}
      {G : SimpleGraph V} {G_next : SimpleGraph V_next} (u : V_last) (v : V_next) :
      IsLinearBridgeChainAt q ι G → IsTreeOrComplete G_next →
      IsLinearBridgeChainAt (q + 1) Sum.inr (bridgeJoin G G_next (ι u) v)

/-- Predicate stating that `G : SimpleGraph V` is constructed by sequentially bridge-summing `q`
nonempty tree-or-complete graphs `G₁, …, G_q` (`G₁` with `G₂`, `G₂` with `G₃`, and so on up to
`G_q`) at arbitrary vertices. -/
def IsLinearBridgeChain (q : ℕ) {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (V_last : Type u) (ι : V_last → V), IsLinearBridgeChainAt q ι G

/-- Definitional expansion of `IsLinearBridgeChain`. -/
theorem isLinearBridgeChain_def (q : ℕ) {V : Type u} (G : SimpleGraph V) :
    IsLinearBridgeChain q G =
      ∃ (V_last : Type u) (ι : V_last → V), IsLinearBridgeChainAt q ι G := by
  rfl

/-- Logical characterization of `IsLinearBridgeChain`. -/
@[simp] theorem isLinearBridgeChain_iff (q : ℕ) {V : Type u} (G : SimpleGraph V) :
    IsLinearBridgeChain q G ↔
      ∃ (V_last : Type u) (ι : V_last → V), IsLinearBridgeChainAt q ι G := by
  rfl

/-- Inductive family of graphs obtained from `q ≥ 1` nonempty tree-or-complete factors by `q - 1`
iterated `bridgeJoin` operations at arbitrary vertices of the accumulated graph. -/
inductive IsIteratedBridgeChain : ℕ → ∀ {V : Type u}, SimpleGraph V → Prop
  | one {V : Type u} {G : SimpleGraph V} :
      IsTreeOrComplete G → IsIteratedBridgeChain 1 G
  | step {q : ℕ} {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      (v₁ : V₁) (v₂ : V₂) :
      IsIteratedBridgeChain q G₁ → IsTreeOrComplete G₂ →
      IsIteratedBridgeChain (q + 1) (bridgeJoin G₁ G₂ v₁ v₂)

/-- Every sequential `q`-component bridge chain is an iterated `q`-component bridge assembly. -/
theorem IsLinearBridgeChain.isIteratedBridgeChain {q : ℕ} {V : Type u} {G : SimpleGraph V}
    (h : IsLinearBridgeChain q G) : IsIteratedBridgeChain q G := by
  rcases h with ⟨_, _, hAt⟩
  induction hAt with
  | one h₁ => exact .one h₁
  | @step _ _ _ _ ι _ _ u v _ hnext ih => exact .step (ι u) v ih hnext

/-- For a single bridge sum (`q = 2`), sequential chains and general iterated bridge sums coincide
exactly. -/
theorem isLinearBridgeChain_two_iff_isIteratedBridgeChain {V : Type u} (G : SimpleGraph V) :
    IsLinearBridgeChain 2 G ↔ IsIteratedBridgeChain 2 G := by
  refine ⟨IsLinearBridgeChain.isIteratedBridgeChain, fun h ↦ ?_⟩
  cases h with
  | step v₁ v₂ h₁ h₂ =>
    cases h₁ with
    | one h₀ => exact ⟨_, Sum.inr, .step v₁ v₂ (.one h₀) h₂⟩
    | step _ _ h₀ _ => cases h₀

/-- Every `IsIteratedBridgeChain` has at least `q ≥ 1` component. -/
theorem IsIteratedBridgeChain.pos {q : ℕ} {V : Type u} {G : SimpleGraph V}
    (h : IsIteratedBridgeChain q G) : 1 ≤ q := by
  cases h <;> omega

/-- For `q ≥ 2`, every finite graph in `IsIteratedBridgeChain q G` has at least `2` vertices. -/
theorem IsIteratedBridgeChain.two_le_card {q : ℕ} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (h : IsIteratedBridgeChain q G) (hq : 2 ≤ q) : 2 ≤ Fintype.card V := by
  cases h with
  | one _ => omega
  | step v₁ v₂ _ _ =>
    exact Fintype.one_lt_card_iff.mpr ⟨.inl v₁, .inr v₂, by simp⟩

/-- Seekamp's iterative bridge-sum conjecture: for every finite graph `G` constructed as a
sequential bridge chain of `q ≥ 2` nonempty trees and complete graphs on `N` total vertices, every
orbit of toric promotion on `G` has length `N * (N - 1)`. -/
def IterativeTreeCompleteBridgeConjecture : Prop :=
  ∀ ⦃q : ℕ⦄, 2 ≤ q →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsLinearBridgeChain q G →
        ∀ x : ToricState V,
          G.toricOrbitLength x = Fintype.card V * (Fintype.card V - 1)

/-- Definitional expansion of `IterativeTreeCompleteBridgeConjecture`. -/
theorem iterativeTreeCompleteBridgeConjecture_def :
    IterativeTreeCompleteBridgeConjecture.{u} =
      (∀ ⦃q : ℕ⦄, 2 ≤ q →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          IsLinearBridgeChain q G →
            ∀ x : ToricState V,
              G.toricOrbitLength x = Fintype.card V * (Fintype.card V - 1)) := by
  rfl

/-- Logical characterization of `IterativeTreeCompleteBridgeConjecture`. -/
@[simp] theorem iterativeTreeCompleteBridgeConjecture_iff :
    IterativeTreeCompleteBridgeConjecture.{u} ↔
      ∀ ⦃q : ℕ⦄, 2 ≤ q →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          IsLinearBridgeChain q G →
            ∀ x : ToricState V,
              G.toricOrbitLength x = Fintype.card V * (Fintype.card V - 1) := by
  rfl

/-- Inductive family of graphs obtained from `q ≥ 1` trees by `q - 1` iterated `bridgeJoin`
operations at arbitrary vertices. -/
inductive IsIteratedTreeBridge : ℕ → ∀ {V : Type u}, SimpleGraph V → Prop
  | one {V : Type u} {T : SimpleGraph V} :
      T.IsTree → IsIteratedTreeBridge 1 T
  | step {q : ℕ} {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
      (v₁ : V₁) (v₂ : V₂) :
      IsIteratedTreeBridge q G₁ → T₂.IsTree →
      IsIteratedTreeBridge (q + 1) (bridgeJoin G₁ T₂ v₁ v₂)

/-- Every iterated tree bridge sum belongs to `IsIteratedBridgeChain`. -/
theorem IsIteratedTreeBridge.isIteratedBridgeChain {q : ℕ} {V : Type u} {G : SimpleGraph V}
    (h : IsIteratedTreeBridge q G) : IsIteratedBridgeChain q G := by
  induction h with
  | one hT => exact .one (isTreeOrComplete_of_isTree hT)
  | step v₁ v₂ _ hT₂ ih => exact .step v₁ v₂ ih (isTreeOrComplete_of_isTree hT₂)

/-- Every iterated bridge sum of trees is itself a tree. -/
theorem IsIteratedTreeBridge.isTree {q : ℕ} {V : Type u} {G : SimpleGraph V}
    (h : IsIteratedTreeBridge q G) : G.IsTree := by
  induction h with
  | one hT => exact hT
  | step v₁ v₂ _ hT₂ ih => exact bridgeJoin_isTree ih hT₂ v₁ v₂

/-- Unconditional all-trees special case of the iterative bridge-sum conjecture: every iterated
bridge sum of `q ≥ 2` trees on `N` total vertices is a tree of order `N ≥ 2` and therefore has
toric promotion orbit length `N * (N - 1)`. -/
theorem all_trees_iterated_bridge_orbitLength {q : ℕ} (hq : 2 ≤ q) {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsIteratedTreeBridge q G) (x : ToricState V) :
    G.toricOrbitLength x = Fintype.card V * (Fintype.card V - 1) :=
  defant_tree_orbit_length hG.isTree (hG.isIteratedBridgeChain.two_le_card hq) x

/-- Complete unconditional verification of the `q = 2` case (a single bridge sum of any combination
of nonempty trees and complete graphs) of `IterativeTreeCompleteBridgeConjecture`: every orbit of
toric promotion on `G` has length `N * (N - 1)`. -/
theorem single_bridge_tree_complete_orbitLength {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsLinearBridgeChain 2 G) (x : ToricState V) :
    G.toricOrbitLength x = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hIt := hG.isIteratedBridgeChain
  cases hIt with
  | @step _ V₁ V₂ G₁ G₂ v₁ v₂ h₁ h₂ =>
    cases h₁ with
    | one h₀ =>
      let inst₀ : Fintype (V₁ ⊕ V₂) := inferInstance
      let inst₁ : Fintype V₁ := Fintype.ofInjective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
      let inst₂ : Fintype V₂ := Fintype.ofInjective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
      let instS : Fintype (V₁ ⊕ V₂) := @instFintypeSum V₁ V₂ inst₁ inst₂
      have hcard_eq : @Fintype.card (V₁ ⊕ V₂) inst₀ = @Fintype.card (V₁ ⊕ V₂) instS :=
        @Fintype.card_congr _ _ inst₀ instS (Equiv.refl _)
      rw [← @Iso.toricOrbitLength_eq (V₁ ⊕ V₂) (V₁ ⊕ V₂) inst₀ instS
        (bridgeJoin G₁ G₂ v₁ v₂) (bridgeJoin G₁ G₂ v₁ v₂) _ _ Iso.refl x, hcard_eq]
      set x' : @ToricState (V₁ ⊕ V₂) instS :=
        @ToricState.mapEquiv _ _ inst₀ instS (Iso.refl (G := bridgeJoin G₁ G₂ v₁ v₂)).toEquiv x
      have hcard_sum : @Fintype.card (V₁ ⊕ V₂) instS =
          @Fintype.card V₁ inst₁ + @Fintype.card V₂ inst₂ :=
        @Fintype.card_sum V₁ V₂ inst₁ inst₂
      rcases h₀.2 with hT₁ | rfl <;> rcases h₂.2 with hT₂ | rfl
      · exact @defant_tree_orbit_length (V₁ ⊕ V₂) instS _ _
          (bridgeJoin_isTree hT₁ hT₂ v₁ v₂)
          (@Fintype.one_lt_card_iff (V₁ ⊕ V₂) instS |>.mpr ⟨.inl v₁, .inr v₂, by simp⟩) x'
      · rw [@tree_bridge_complete_orbitLength V₁ V₂ inst₁ inst₂ G₁ v₁ v₂ _ hT₁ x', hcard_sum]
      · let instSymm : DecidableRel (bridgeJoin G₂ (⊤ : SimpleGraph V₁) v₂ v₁).Adj :=
          Classical.decRel _
        let e : bridgeJoin (⊤ : SimpleGraph V₁) G₂ v₁ v₂ ≃g
            bridgeJoin G₂ (⊤ : SimpleGraph V₁) v₂ v₁ :=
          bridgeJoinSymmIso (⊤ : SimpleGraph V₁) G₂ v₁ v₂
        rw [← @Iso.toricOrbitLength_eq _ _ instS (@instFintypeSum V₂ V₁ inst₂ inst₁) _ _ _
            instSymm e x',
          @tree_bridge_complete_orbitLength V₂ V₁ inst₂ inst₁ G₂ v₂ v₁ instSymm hT₂,
          hcard_sum, add_comm (@Fintype.card V₂ inst₂)]
      · rw [@complete_bridge_complete_orbitLength V₁ V₂ inst₁ inst₂ v₁ v₂ _ x', hcard_sum,
          add_comm (@Fintype.card V₂ inst₂)]
    | step _ _ h₀ _ => cases h₀

/-- Single-component boundary witness (`q = 1`): `K_3` satisfies `IsLinearBridgeChain 1`, yet its
toric promotion orbit length is `3` rather than `3 * (3 - 1) = 6`, confirming that `q ≥ 2` (at
least one bridge sum) is essential in `IterativeTreeCompleteBridgeConjecture`. -/
theorem single_component_complete_three_counterexample :
    let G := (⊤ : SimpleGraph (Fin 3))
    let s : ToricState (Fin 3) := ⟨Equiv.refl (Fin 3), 0⟩
    IsLinearBridgeChain 1 G ∧
    G.toricOrbitLength s = 3 ∧
    Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) = 6 ∧
    G.toricOrbitLength s ≠ Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) := by
  refine ⟨⟨Fin 3, id, .one (isTreeOrComplete_top (Fin 3))⟩, ?_, by decide, ?_⟩
  · exact (complete_graph_orbit_length _).trans (Fintype.card_fin 3)
  · rw [(complete_graph_orbit_length _).trans (Fintype.card_fin 3)]
    decide

end IterativeBridgeConjecture

/-! ### 2. Fast Verified Orbit-Length Computation via Flat List Simulation -/

section ListSimulation

private def findPos (val : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x = val then 0 else findPos val xs + 1

private lemma findPos_ofFn {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) (i : Fin n) :
    findPos (f i) (List.ofFn f) = i.1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ ?_ i
    · simp [findPos]
    · intro j
      have hne : f 0 ≠ f j.succ := fun h ↦ Fin.succ_ne_zero j (hf h).symm
      simp only [findPos, hne, ↓reduceIte]
      have hcomp : Function.Injective (fun k : Fin n ↦ f k.succ) :=
        fun a b hab ↦ Fin.succ_injective _ (hf hab)
      rw [ih hcomp j, Fin.val_succ]

private def setAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | k + 1, v, x :: xs => x :: setAt k v xs

private lemma setAt_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (v : ℕ) :
    setAt i.1 v (List.ofFn f) = List.ofFn (fun j : Fin n ↦ if j = i then v else f j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    refine Fin.cases ?_ ?_ i
    · simp [setAt, Fin.succ_ne_zero]
    · intro k
      change f 0 :: setAt k.1 v (List.ofFn fun j : Fin n ↦ f j.succ) =
        (if (0 : Fin (n + 1)) = k.succ then v else f 0) ::
          List.ofFn fun j : Fin n ↦ if j.succ = k.succ then v else f j.succ
      rw [ih (fun j ↦ f j.succ) k,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero k)]
      congr 1
      ext j
      simp [Fin.succ_inj]

private lemma ofFn_injective {n : ℕ} {f g : Fin n → ℕ} (h : List.ofFn f = List.ofFn g) :
    f = g := by
  induction n with
  | zero =>
    ext i
    exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.cons.injEq] at h
    have htail := ih h.2
    ext i
    refine Fin.cases h.1 (fun j ↦ congrFun htail j) i

private def toricStepList (adj : ℕ → ℕ → Bool) (n : ℕ) (st : List ℕ × ℕ) : List ℕ × ℕ :=
  let lbl := st.2
  let nl := (lbl + 1) % n
  let u := findPos lbl st.1
  let v := findPos nl st.1
  if adj u v then (st.1, nl) else (setAt v lbl (setAt u nl st.1), nl)

private def encodeState {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n) (s : ToricState V) :
    List ℕ × ℕ :=
  (List.ofFn (fun i : Fin n ↦ (s.labeling (e.symm i)).1), s.label.1)

private lemma encodeState_injective {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n) :
    Function.Injective (encodeState e) := by
  intro s₁ s₂ h
  rw [encodeState, encodeState, Prod.mk.injEq] at h
  have hfn := ofFn_injective h.1
  apply ToricState.ext
  · ext v
    simpa using congrFun hfn (e v)
  · exact Fin.ext h.2

private lemma encodeState_toricPromotion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ i j : Fin n, adj i.1 j.1 = decide (G.Adj (e.symm i) (e.symm j)))
    (s : ToricState V) :
    encodeState e (G.toricPromotion s) = toricStepList adj n (encodeState e s) := by
  have hnz : NeZero (Fintype.card V) := s.neZeroCard
  have hcard : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hnl : s.nextLabel.1 = (s.label.1 + 1) % n := by
    rw [← s.finRotate_label, ← hcard]
    simpa using finRotate_iterate_val s.label 1
  let f : Fin n → ℕ := fun i ↦ (s.labeling (e.symm i)).1
  have hf_inj : Function.Injective f := fun i j hij ↦
    e.symm.injective (s.labeling.injective (Fin.ext hij))
  have hfc : f (e s.coin) = s.label.1 := by
    dsimp only [f]
    rw [e.symm_apply_apply, s.labeling_coin]
  have hfnc : f (e s.nextCoin) = (s.label.1 + 1) % n := by
    dsimp only [f]
    rw [e.symm_apply_apply, s.labeling_nextCoin, hnl]
  have hu : findPos s.label.1 (List.ofFn f) = (e s.coin).1 := by
    rw [← hfc, findPos_ofFn hf_inj]
  have hv : findPos ((s.label.1 + 1) % n) (List.ofFn f) = (e s.nextCoin).1 := by
    rw [← hfnc, findPos_ofFn hf_inj]
  have hadj_coin : adj (e s.coin).1 (e s.nextCoin).1 = decide (G.Adj s.coin s.nextCoin) := by
    rw [hadj]
    simp
  rw [encodeState, toricStepList]
  change _ = (if adj (findPos s.label.1 (List.ofFn f))
      (findPos ((s.label.1 + 1) % n) (List.ofFn f)) then
      (List.ofFn f, (s.label.1 + 1) % n)
    else
      (setAt (findPos ((s.label.1 + 1) % n) (List.ofFn f)) s.label.1
        (setAt (findPos s.label.1 (List.ofFn f)) ((s.label.1 + 1) % n) (List.ofFn f)),
        (s.label.1 + 1) % n))
  rw [hu, hv, hadj_coin]
  by_cases h : G.Adj s.coin s.nextCoin
  · rw [toricPromotion_eq_of_adj G s h]
    simp only [decide_eq_true_eq, h, ↓reduceIte, ToricState.advanceLabel_labeling,
      ToricState.advanceLabel_label, hnl, f]
  · have hsw_nl : (s.swapVertices s.coin s.nextCoin).nextLabel = s.nextLabel := by
      rw [← (s.swapVertices s.coin s.nextCoin).finRotate_label, ToricState.swapVertices_label,
        s.finRotate_label]
    rw [tpro_eq_swapVertices_of_not_adj G s h]
    simp only [decide_eq_true_eq, h, ↓reduceIte, ToricState.advanceLabel_labeling,
      ToricState.advanceLabel_label, hsw_nl, hnl, setAt_ofFn, Prod.mk.injEq, and_true]
    congr 1
    ext j
    by_cases hjnc : j = e s.nextCoin
    · subst hjnc
      simp [ToricState.swapVertices_labeling_apply_right, s.labeling_coin]
    · by_cases hjc : j = e s.coin
      · subst hjc
        simp only [hjnc, ↓reduceIte, e.symm_apply_apply]
        rw [ToricState.swapVertices_labeling_apply_left, s.labeling_nextCoin, hnl]
      · have hne1 : e.symm j ≠ s.coin := fun hc ↦ hjc (by rw [← hc, e.apply_symm_apply])
        have hne2 : e.symm j ≠ s.nextCoin := fun hc ↦ hjnc (by rw [← hc, e.apply_symm_apply])
        simp [hjnc, hjc, ToricState.swapVertices_labeling_apply_of_ne s hne1 hne2, f]

private lemma encodeState_iterate {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ i j : Fin n, adj i.1 j.1 = decide (G.Adj (e.symm i) (e.symm j)))
    (s : ToricState V) (t : ℕ) :
    encodeState e (G.toricPromotion^[t] s) = (toricStepList adj n)^[t] (encodeState e s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      encodeState_toricPromotion G e adj hadj s]

private def allNeAndEndEq {α : Type*} [DecidableEq α] (step : α → α) (x₀ : α) :
    ℕ → α → Bool
  | 0, cur => cur == x₀
  | m + 1, cur => (cur != x₀) && allNeAndEndEq step x₀ m (step cur)

private lemma allNeAndEndEq_iff {α : Type*} [DecidableEq α] (step : α → α) (x₀ : α)
    (m : ℕ) (cur : α) :
    allNeAndEndEq step x₀ m cur = true ↔
      step^[m] cur = x₀ ∧ ∀ j < m, step^[j] cur ≠ x₀ := by
  induction m generalizing cur with
  | zero =>
    simp [allNeAndEndEq]
  | succ m ih =>
    simp only [allNeAndEndEq, Bool.and_eq_true, bne_iff_ne, ne_eq, ih,
      Function.iterate_succ_apply]
    refine ⟨fun ⟨hne, hret, hall⟩ ↦ ⟨hret, fun j hj ↦ ?_⟩,
      fun ⟨hret, hall⟩ ↦ ⟨hall 0 (Nat.succ_pos m), hret, fun j hj ↦ ?_⟩⟩
    · rcases j with _ | j
      · exact hne
      · simpa [Function.iterate_succ_apply] using hall j (Nat.lt_of_succ_lt_succ hj)
    · simpa [Function.iterate_succ_apply] using hall (j + 1) (Nat.succ_lt_succ hj)

private lemma toricOrbitLength_eq_of_list_check {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ i j : Fin n, adj i.1 j.1 = decide (G.Adj (e.symm i) (e.symm j)))
    (s : ToricState V) (m : ℕ)
    (hchk : allNeAndEndEq (toricStepList adj n) (encodeState e s) m
      (toricStepList adj n (encodeState e s)) = true) :
    G.toricOrbitLength s = m + 1 := by
  obtain ⟨hretL, hallL⟩ := (allNeAndEndEq_iff _ _ m _).mp hchk
  rw [← Function.iterate_succ_apply (toricStepList adj n) m] at hretL
  refine G.toricOrbitLength_eq_of_first_return (Nat.succ_pos m) ?_ fun r hr_pos hr_lt ↦ ?_
  · apply encodeState_injective e
    rw [encodeState_iterate G e adj hadj s (m + 1), hretL]
  · intro heq
    rcases r with _ | r
    · omega
    · have henc := congrArg (encodeState e) heq
      rw [encodeState_iterate G e adj hadj s (r + 1), Function.iterate_succ_apply] at henc
      exact hallL r (Nat.lt_of_succ_lt_succ hr_lt) henc

end ListSimulation

/-! ### 3. Counterexamples Documenting Source Discrepancies -/

section DiscrepancyCounterexamples

private lemma isTree_unit_top : (⊤ : SimpleGraph Unit).IsTree :=
  ⟨⟨fun ⟨⟩ ⟨⟩ ↦ Reachable.refl ()⟩, fun _ c hc ↦ absurd (c.adj_snd hc.not_nil) (by simp)⟩

/-- Order-one tree boundary witness: `(⊤ : SimpleGraph Unit)` is a `1`-vertex tree (`m = 1`), yet
its toric promotion orbit length is `1` rather than `1 * (1 - 1) = 0`. -/
theorem counterexample_tree_order_one :
    let T := (⊤ : SimpleGraph Unit)
    let s : ToricState Unit := ⟨Fintype.equivFin Unit, ⟨0, Fintype.card_pos⟩⟩
    T.IsTree ∧
    Fintype.card Unit = 1 ∧
    T.toricOrbitLength s = 1 ∧
    Fintype.card Unit * (Fintype.card Unit - 1) = 0 ∧
    T.toricOrbitLength s ≠ Fintype.card Unit * (Fintype.card Unit - 1) := by
  refine ⟨isTree_unit_top, Fintype.card_unique, ?_, by simp, ?_⟩
  · exact (complete_graph_orbit_length _).trans Fintype.card_unique
  · rw [(complete_graph_orbit_length _).trans Fintype.card_unique]
    simp

private def unitBridgeToFin : Fin 5 ⊕ Unit → Fin 6
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 2
  | .inl 3 => 3
  | .inl 4 => 4
  | .inr () => 5

private def unitBridgeFromFin : Fin 6 → Fin 5 ⊕ Unit
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inl 2
  | 3 => .inl 3
  | 4 => .inl 4
  | 5 => .inr ()

private def unitBridgeEquiv6 : (Fin 5 ⊕ Unit) ≃ Fin 6 where
  toFun := unitBridgeToFin
  invFun := unitBridgeFromFin
  left_inv := by decide
  right_inv := by decide

private def attachUnitToFin : Fin 5 ⊕ Unit → Fin 6
  | .inl 0 => 0
  | .inl 1 => 2
  | .inl 2 => 1
  | .inl 3 => 3
  | .inl 4 => 4
  | .inr () => 5

private def attachUnitFromFin : Fin 6 → Fin 5 ⊕ Unit
  | 0 => .inl 0
  | 1 => .inl 2
  | 2 => .inl 1
  | 3 => .inl 3
  | 4 => .inl 4
  | 5 => .inr ()

private def attachUnitLabelEquiv : (Fin 5 ⊕ Unit) ≃ Fin 6 where
  toFun := attachUnitToFin
  invFun := attachUnitFromFin
  left_inv := by decide
  right_inv := by decide

private lemma card_fin5_sum_unit : 6 = Fintype.card (Fin 5 ⊕ Unit) := by decide

/-- Shared initial state on `Fin 5 ⊕ Unit` (`σ = (0, 2, 1, 3, 4, 5)`, active label `5`) used to
compare bridge attachment at vertex `0` versus vertex `1` of `cycleGraph 5`. -/
def attachUnitState : ToricState (Fin 5 ⊕ Unit) where
  labeling := attachUnitLabelEquiv.trans (finCongr card_fin5_sum_unit)
  label := finCongr card_fin5_sum_unit 5

/-- Active label value of `attachUnitState`. -/
@[simp] theorem attachUnitState_label_val : attachUnitState.label.1 = 5 := by rfl

private def adjC5Unit (s₀ : ℕ) (u v : ℕ) : Bool :=
  if u < 5 && v < 5 then
    ((u + 5 - v) % 5 == 1) || ((v + 5 - u) % 5 == 1)
  else
    (u == s₀ && v == 5) || (u == 5 && v == s₀)

private lemma decide_bridgeJoin_c5_unit_adj (s₀ : Fin 5) (x y : Fin 5 ⊕ Unit) :
    decide ((bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) s₀ ()).Adj x y) =
      match x, y with
      | .inl u, .inl v => decide ((u - v).val = 1 ∨ (v - u).val = 1)
      | .inr _, .inr _ => false
      | .inl u, .inr _ => decide (u = s₀)
      | .inr _, .inl v => decide (v = s₀) := by
  rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩
  · simp [bridgeJoin_adj_inl_inl, cycleGraph_adj']
  · simp [bridgeJoin_adj_inl_inr]
  · simp [bridgeJoin_adj_inr_inl]
  · simp

private lemma adjC5Unit_zero_spec (i j : Fin 6) :
    adjC5Unit 0 i.1 j.1 = decide ((bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 0 ()).Adj
      (unitBridgeEquiv6.symm i) (unitBridgeEquiv6.symm j)) := by
  rw [decide_bridgeJoin_c5_unit_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma adjC5Unit_one_spec (i j : Fin 6) :
    adjC5Unit 1 i.1 j.1 = decide ((bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 1 ()).Adj
      (unitBridgeEquiv6.symm i) (unitBridgeEquiv6.symm j)) := by
  rw [decide_bridgeJoin_c5_unit_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma orbitLength_c5_unit_zero :
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 0 ()).toricOrbitLength attachUnitState =
      60 :=
  toricOrbitLength_eq_of_list_check _ unitBridgeEquiv6 (adjC5Unit 0) adjC5Unit_zero_spec
    attachUnitState 59 (by decide)

private lemma orbitLength_c5_unit_one :
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 1 ()).toricOrbitLength attachUnitState =
      90 :=
  toricOrbitLength_eq_of_list_check _ unitBridgeEquiv6 (adjC5Unit 1) adjC5Unit_one_spec
    attachUnitState 89 (by decide)

/-- Attachment-vertex counterexample for a connected simple graph bridged with a tree (`m = 1`):
fixing `S = cycleGraph 5`, `T = (⊤ : SimpleGraph Unit)`, the labeling `attachUnitState.labeling`
(hence identical restriction `ϕ` to `S`), and active label `5`, attaching the bridge at vertex `0`
yields orbit length `60` whereas attaching at vertex `1` yields orbit length `90`. -/
theorem counterexample_simple_bridge_attachment_tree :
    (cycleGraph 5).Connected ∧
    (⊤ : SimpleGraph Unit).IsTree ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 0 ()).toricOrbitLength attachUnitState = 60 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 1 ()).toricOrbitLength attachUnitState = 90 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 0 ()).toricOrbitLength attachUnitState ≠
      (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 1 ()).toricOrbitLength attachUnitState := by
  refine ⟨connected_cycleGraph_add_one, isTree_unit_top, orbitLength_c5_unit_zero,
    orbitLength_c5_unit_one, ?_⟩
  rw [orbitLength_c5_unit_zero, orbitLength_c5_unit_one]
  decide

/-- Attachment-vertex counterexample for a connected simple graph bridged with a complete graph
(`n = 1`): for the same `S = cycleGraph 5`, `K = (⊤ : SimpleGraph Unit)`, labeling restriction
`ϕ`, and active label `5`, attaching at vertex `0` yields orbit length `60` whereas attaching at
vertex `1` yields orbit length `90`. -/
theorem counterexample_simple_bridge_attachment_complete :
    (cycleGraph 5).Connected ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 0 ()).toricOrbitLength attachUnitState = 60 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 1 ()).toricOrbitLength attachUnitState = 90 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 0 ()).toricOrbitLength attachUnitState ≠
      (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph Unit) 1 ()).toricOrbitLength attachUnitState := by
  refine ⟨connected_cycleGraph_add_one, orbitLength_c5_unit_zero, orbitLength_c5_unit_one, ?_⟩
  rw [orbitLength_c5_unit_zero, orbitLength_c5_unit_one]
  decide

private def threeBridgeToFin : Fin 5 ⊕ Fin 3 → Fin 8
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 2
  | .inl 3 => 3
  | .inl 4 => 4
  | .inr 0 => 5
  | .inr 1 => 6
  | .inr 2 => 7

private def threeBridgeFromFin : Fin 8 → Fin 5 ⊕ Fin 3
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inl 2
  | 3 => .inl 3
  | 4 => .inl 4
  | 5 => .inr 0
  | 6 => .inr 1
  | 7 => .inr 2

private def threeBridgeEquiv8 : (Fin 5 ⊕ Fin 3) ≃ Fin 8 where
  toFun := threeBridgeToFin
  invFun := threeBridgeFromFin
  left_inv := by decide
  right_inv := by decide

private def attachThreeToFin : Fin 5 ⊕ Fin 3 → Fin 8
  | .inl 0 => 0
  | .inl 1 => 2
  | .inl 2 => 1
  | .inl 3 => 3
  | .inl 4 => 4
  | .inr 0 => 5
  | .inr 1 => 6
  | .inr 2 => 7

private def attachThreeFromFin : Fin 8 → Fin 5 ⊕ Fin 3
  | 0 => .inl 0
  | 1 => .inl 2
  | 2 => .inl 1
  | 3 => .inl 3
  | 4 => .inl 4
  | 5 => .inr 0
  | 6 => .inr 1
  | 7 => .inr 2

private def attachThreeLabelEquiv : (Fin 5 ⊕ Fin 3) ≃ Fin 8 where
  toFun := attachThreeToFin
  invFun := attachThreeFromFin
  left_inv := by decide
  right_inv := by decide

private lemma card_fin5_sum_fin3 : 8 = Fintype.card (Fin 5 ⊕ Fin 3) := by decide

/-- Shared initial state on `Fin 5 ⊕ Fin 3` (`σ = (0, 2, 1, 3, 4, 5, 6, 7)`, active label `5`)
for non-degenerate `m = n = 3` tree (`pathGraph 3`) and complete-graph (`K_3`) bridge sums with
`cycleGraph 5`. -/
def attachThreeState : ToricState (Fin 5 ⊕ Fin 3) where
  labeling := attachThreeLabelEquiv.trans (finCongr card_fin5_sum_fin3)
  label := finCongr card_fin5_sum_fin3 5

/-- Active label value of `attachThreeState`. -/
@[simp] theorem attachThreeState_label_val : attachThreeState.label.1 = 5 := by rfl

/-- Companion state on `Fin 5 ⊕ Fin 3` with the identical labeling `attachThreeState.labeling`
and active label `1`. -/
def attachThreeAltLabelState : ToricState (Fin 5 ⊕ Fin 3) where
  labeling := attachThreeState.labeling
  label := finCongr card_fin5_sum_fin3 1

/-- Active label value of `attachThreeAltLabelState`. -/
@[simp] theorem attachThreeAltLabelState_label_val : attachThreeAltLabelState.label.1 = 1 := by
  rfl

/-- `attachThreeAltLabelState` shares the exact same vertex labeling as `attachThreeState`. -/
@[simp] theorem attachThreeAltLabelState_labeling :
    attachThreeAltLabelState.labeling = attachThreeState.labeling := by
  rfl

private def adjC5P3 (s₀ : ℕ) (u v : ℕ) : Bool :=
  if u < 5 && v < 5 then
    ((u + 5 - v) % 5 == 1) || ((v + 5 - u) % 5 == 1)
  else if 5 ≤ u && 5 ≤ v then
    (u + 1 == v) || (v + 1 == u)
  else
    (u == s₀ && v == 5) || (u == 5 && v == s₀)

private def adjC5K3 (s₀ : ℕ) (u v : ℕ) : Bool :=
  if u < 5 && v < 5 then
    ((u + 5 - v) % 5 == 1) || ((v + 5 - u) % 5 == 1)
  else if 5 ≤ u && 5 ≤ v then
    u != v
  else
    (u == s₀ && v == 5) || (u == 5 && v == s₀)

private lemma decide_bridgeJoin_c5_p3_adj (s₀ : Fin 5) (x y : Fin 5 ⊕ Fin 3) :
    decide ((bridgeJoin (cycleGraph 5) (pathGraph 3) s₀ 0).Adj x y) =
      match x, y with
      | .inl u, .inl v => decide ((u - v).val = 1 ∨ (v - u).val = 1)
      | .inr u, .inr v => decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
      | .inl u, .inr v => decide (u = s₀ ∧ v = 0)
      | .inr u, .inl v => decide (v = s₀ ∧ u = 0) := by
  rcases x with u | u <;> rcases y with v | v
  · simp [bridgeJoin_adj_inl_inl, cycleGraph_adj']
  · simp [bridgeJoin_adj_inl_inr]
  · simp [bridgeJoin_adj_inr_inl]
  · simp [bridgeJoin_adj_inr_inr, pathGraph_adj]

private lemma decide_bridgeJoin_c5_k3_adj (s₀ : Fin 5) (x y : Fin 5 ⊕ Fin 3) :
    decide ((bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) s₀ 0).Adj x y) =
      match x, y with
      | .inl u, .inl v => decide ((u - v).val = 1 ∨ (v - u).val = 1)
      | .inr u, .inr v => decide (u ≠ v)
      | .inl u, .inr v => decide (u = s₀ ∧ v = 0)
      | .inr u, .inl v => decide (v = s₀ ∧ u = 0) := by
  rcases x with u | u <;> rcases y with v | v
  · simp [bridgeJoin_adj_inl_inl, cycleGraph_adj']
  · simp [bridgeJoin_adj_inl_inr]
  · simp [bridgeJoin_adj_inr_inl]
  · simp [bridgeJoin_adj_inr_inr]

private lemma adjC5P3_zero_spec (i j : Fin 8) :
    adjC5P3 0 i.1 j.1 = decide ((bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).Adj
      (threeBridgeEquiv8.symm i) (threeBridgeEquiv8.symm j)) := by
  rw [decide_bridgeJoin_c5_p3_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma adjC5P3_one_spec (i j : Fin 8) :
    adjC5P3 1 i.1 j.1 = decide ((bridgeJoin (cycleGraph 5) (pathGraph 3) 1 0).Adj
      (threeBridgeEquiv8.symm i) (threeBridgeEquiv8.symm j)) := by
  rw [decide_bridgeJoin_c5_p3_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma adjC5K3_zero_spec (i j : Fin 8) :
    adjC5K3 0 i.1 j.1 = decide ((bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).Adj
      (threeBridgeEquiv8.symm i) (threeBridgeEquiv8.symm j)) := by
  rw [decide_bridgeJoin_c5_k3_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma adjC5K3_one_spec (i j : Fin 8) :
    adjC5K3 1 i.1 j.1 = decide ((bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 1 0).Adj
      (threeBridgeEquiv8.symm i) (threeBridgeEquiv8.symm j)) := by
  rw [decide_bridgeJoin_c5_k3_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma orbitLength_c5_p3_zero :
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeState = 112 :=
  toricOrbitLength_eq_of_list_check _ threeBridgeEquiv8 (adjC5P3 0) adjC5P3_zero_spec
    attachThreeState 111 (by decide)

private lemma orbitLength_c5_p3_one :
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 1 0).toricOrbitLength attachThreeState = 168 :=
  toricOrbitLength_eq_of_list_check _ threeBridgeEquiv8 (adjC5P3 1) adjC5P3_one_spec
    attachThreeState 167 (by decide)

private lemma orbitLength_c5_k3_zero :
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength attachThreeState =
      112 :=
  toricOrbitLength_eq_of_list_check _ threeBridgeEquiv8 (adjC5K3 0) adjC5K3_zero_spec
    attachThreeState 111 (by decide)

private lemma orbitLength_c5_k3_one :
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 1 0).toricOrbitLength attachThreeState =
      168 :=
  toricOrbitLength_eq_of_list_check _ threeBridgeEquiv8 (adjC5K3 1) adjC5K3_one_spec
    attachThreeState 167 (by decide)

/-- Non-degenerate `m = n = 3` attachment-vertex counterexample on `cycleGraph 5` bridged with
`pathGraph 3` (a `3`-vertex tree) and with `(⊤ : SimpleGraph (Fin 3))` (`K_3`): for the identical
labeling `attachThreeState.labeling` and active label `5`, attaching at cycle vertex `0` gives
orbit length `112` whereas attaching at cycle vertex `1` gives orbit length `168`. -/
theorem counterexample_simple_bridge_attachment_order_three :
    (cycleGraph 5).Connected ∧
    (pathGraph 3).IsTree ∧
    Fintype.card (Fin 3) = 3 ∧
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeState = 112 ∧
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 1 0).toricOrbitLength attachThreeState = 168 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength attachThreeState =
      112 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 1 0).toricOrbitLength attachThreeState =
      168 ∧
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeState ≠
      (bridgeJoin (cycleGraph 5) (pathGraph 3) 1 0).toricOrbitLength attachThreeState ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength attachThreeState ≠
      (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 1 0).toricOrbitLength
        attachThreeState := by
  refine ⟨connected_cycleGraph_add_one, isTree_pathGraph.mpr (by decide), Fintype.card_fin 3,
    orbitLength_c5_p3_zero, orbitLength_c5_p3_one, orbitLength_c5_k3_zero,
    orbitLength_c5_k3_one, ?_, ?_⟩
  · rw [orbitLength_c5_p3_zero, orbitLength_c5_p3_one]
    decide
  · rw [orbitLength_c5_k3_zero, orbitLength_c5_k3_one]
    decide

private lemma orbitLength_c5_p3_zero_alt :
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeAltLabelState =
      168 :=
  toricOrbitLength_eq_of_list_check _ threeBridgeEquiv8 (adjC5P3 0) adjC5P3_zero_spec
    attachThreeAltLabelState 167 (by decide)

private lemma orbitLength_c5_k3_zero_alt :
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength
      attachThreeAltLabelState = 168 :=
  toricOrbitLength_eq_of_list_check _ threeBridgeEquiv8 (adjC5K3 0) adjC5K3_zero_spec
    attachThreeAltLabelState 167 (by decide)

/-- Active-label dependence witness on fixed cycle-bridge graphs (`cycleGraph 5` bridged at `0`
with `pathGraph 3` and with `K_3`): `attachThreeState` and `attachThreeAltLabelState` have the
identical vertex labeling `σ`, yet changing the active label from `5` to `1` changes the orbit
length from `112 = 2 * 56` to `168 = 3 * 56`. -/
theorem counterexample_cycle_bridge_active_label :
    attachThreeAltLabelState.labeling = attachThreeState.labeling ∧
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeState = 2 * 56 ∧
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeAltLabelState =
      3 * 56 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength attachThreeState =
      2 * 56 ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength
      attachThreeAltLabelState = 3 * 56 ∧
    (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeState ≠
      (bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0).toricOrbitLength attachThreeAltLabelState ∧
    (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength attachThreeState ≠
      (bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0).toricOrbitLength
        attachThreeAltLabelState := by
  refine ⟨rfl, orbitLength_c5_p3_zero, orbitLength_c5_p3_zero_alt, orbitLength_c5_k3_zero,
    orbitLength_c5_k3_zero_alt, ?_, ?_⟩
  · rw [orbitLength_c5_p3_zero, orbitLength_c5_p3_zero_alt]
    decide
  · rw [orbitLength_c5_k3_zero, orbitLength_c5_k3_zero_alt]
    decide

end DiscrepancyCounterexamples

end Papers.arxiv_2512_00692
