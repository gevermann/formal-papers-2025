module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Papers.arxiv_2505_08020.CorrespondenceExamples

import Mathlib.Tactic.FinCases

/-!
# Möbius-Kantor `K_4` Correspondence Cover: Source Erratum and Cyclic-Shift Repair

Formalizes Subsection "Correspondence Colouring" (Section 5, lines 1593-1643) of
`arXiv:2505.08020`, analyzing both the literal correspondence covers stated in the text and Figure 3
(`fig:thirdexample_MobiusKantor`) and the repaired cyclic-shift cover isomorphic to the
Möbius-Kantor graph `GP(8, 3)`, under standard Lean axioms only.

## Main declarations

- `mobiusKantorPaperCover`, `mobiusKantorTikzCover`: the literal `4`-fold covers of `K_4` defined
  by `arXiv-version.tex` line 1597 and TikZ `fig:thirdexample_MobiusKantor` (lines 1617-1630).
  Proves both have `41` colourings (`mobiusKantorPaperCover_card`, `mobiusKantorTikzCover_card`),
  contain a `K_3` triangle (`mobiusKantorPaperCover_has_triangle`,
  `mobiusKantorTikzCover_has_triangle`), and have **connected** reconfiguration graphs
  (`mobiusKantorPaperCover_connected`, `mobiusKantorTikzCover_connected`).
- `mobiusKantorRepairedCover`: cyclic `+1 (mod 4)` shift cover around the triangle
  `0 → 1 → 2 → 0` with straight matchings incident to `3`. Proves it is isomorphic to the
  Möbius-Kantor graph `GP(8, 3)` (`mobiusKantorRepairedCover_iso_mobiusKantor`), has `48`
  colourings (`mobiusKantorRepairedCover_card`), zero frozen colourings
  (`mobiusKantorRepairedCover_not_isIsolated`), and two connected components of `24` colourings
  each (`mobiusKantorRepairedCover_two_components`,
  `mobiusKantorRepairedCover_unfrozen_two_components`,
  `mobiusKantorRepairedCover_component_card`).

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
lines 1593-1643 and Figure `\label{fig:thirdexample_MobiusKantor}`).

## Formalization Notes

See `README.md#formalization-notes`: both the five twisted edges on line 1597 and Figure 3
(`fig:thirdexample_MobiusKantor`, lines 1617-1630) leave straight triangles of length `3` and yield
a connected reconfiguration graph on `41` colourings rather than two components of `24`. Twisting
the entire triangle `0 → 1 → 2 → 0` by `+1 (mod 4)` gives the Möbius-Kantor cover with `48`
unfrozen colourings split into two `24`-element components.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section MobiusKantorCovers

private def paperPermVal : Fin 4 → Fin 4 → Fin 4 → Fin 4
  | 0, 1, k => match k with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
  | 1, 0, k => match k with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
  | 1, 2, k => match k with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0
  | 2, 1, k => match k with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2
  | _, _, k => k

private lemma paperPerm_symm_aux (u v k : Fin 4) :
    paperPermVal v u (paperPermVal u v k) = k := by
  fin_cases u <;> fin_cases v <;> fin_cases k <;> rfl

private def paperPerm (u v : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := paperPermVal u v
  invFun := paperPermVal v u
  left_inv k := paperPerm_symm_aux u v k
  right_inv k := paperPerm_symm_aux v u k

private lemma paperPerm_symm (u v : Fin 4) : (paperPerm v u) = (paperPerm u v).symm := by
  ext k; rfl

/-- Literal `4`-fold cover of `K_4` described in `arXiv:2505.08020` lines 1596-1598:
edges `(v₁,0)-(v₂,1)`, `(v₁,1)-(v₂,0)`, `(v₂,0)-(v₃,2)`, `(v₂,2)-(v₃,3)`, `(v₂,3)-(v₃,0)`
with straight matchings elsewhere. -/
def mobiusKantorPaperCover : (⊤ : SimpleGraph (Fin 4)).DPCover (fun _ ↦ 4) :=
  coverOfPerm (⊤ : SimpleGraph (Fin 4)) paperPerm paperPerm_symm

private def tikzPermVal : Fin 4 → Fin 4 → Fin 4 → Fin 4
  | 0, 1, k => match k with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  | 1, 0, k => match k with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  | 1, 2, k => match k with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1
  | 2, 1, k => match k with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0
  | _, _, k => k

private lemma tikzPerm_symm_aux (u v k : Fin 4) :
    tikzPermVal v u (tikzPermVal u v k) = k := by
  fin_cases u <;> fin_cases v <;> fin_cases k <;> rfl

private def tikzPerm (u v : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := tikzPermVal u v
  invFun := tikzPermVal v u
  left_inv k := tikzPerm_symm_aux u v k
  right_inv k := tikzPerm_symm_aux v u k

private lemma tikzPerm_symm (u v : Fin 4) : (tikzPerm v u) = (tikzPerm u v).symm := by
  ext k; rfl

/-- Literal `4`-fold cover of `K_4` drawn in Figure 3 (`fig:thirdexample_MobiusKantor`,
`arXiv:2505.08020` lines 1605-1643). -/
def mobiusKantorTikzCover : (⊤ : SimpleGraph (Fin 4)).DPCover (fun _ ↦ 4) :=
  coverOfPerm (⊤ : SimpleGraph (Fin 4)) tikzPerm tikzPerm_symm

private def repPermVal : Fin 4 → Fin 4 → Fin 4 → Fin 4
  | 0, 1, k => k + 1
  | 1, 2, k => k + 1
  | 2, 0, k => k + 1
  | 1, 0, k => k + 3
  | 2, 1, k => k + 3
  | 0, 2, k => k + 3
  | _, _, k => k

private lemma repPerm_symm_aux (u v k : Fin 4) :
    repPermVal v u (repPermVal u v k) = k := by
  fin_cases u <;> fin_cases v <;> fin_cases k <;> rfl

private def repPerm (u v : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := repPermVal u v
  invFun := repPermVal v u
  left_inv k := repPerm_symm_aux u v k
  right_inv k := repPerm_symm_aux v u k

private lemma repPerm_symm (u v : Fin 4) : (repPerm v u) = (repPerm u v).symm := by
  ext k; rfl

/-- Repaired `4`-fold correspondence cover of `K_4`: cyclic `+1 (mod 4)` shift along
`0 → 1 → 2 → 0` and straight matchings incident to `3`. Removing the four fiber cliques yields
the Möbius-Kantor graph `GP(8, 3)`. -/
def mobiusKantorRepairedCover : (⊤ : SimpleGraph (Fin 4)).DPCover (fun _ ↦ 4) :=
  coverOfPerm (⊤ : SimpleGraph (Fin 4)) repPerm repPerm_symm

private abbrev Col4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def col4Fun (x : Col4) (v : Fin 4) : Fin 4 :=
  match v with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2

private def funOfCol4 (f : Fin 4 → Fin 4) : Col4 := (f 0, f 1, f 2, f 3)

private lemma col4Fun_funOfCol4 (f : Fin 4 → Fin 4) : col4Fun (funOfCol4 f) = f := by
  funext v; fin_cases v <;> rfl

private lemma funOfCol4_col4Fun (x : Col4) : funOfCol4 (col4Fun x) = x := by
  rcases x with ⟨a, b, c, d⟩; rfl

private def isValidTuple (p : Fin 4 → Fin 4 → Fin 4 → Fin 4) (x : Col4) : Bool :=
  (List.finRange 4).all fun u ↦
    (List.finRange 4).all fun v ↦
      u == v || !(p u v (col4Fun x u) == col4Fun x v)

private lemma isValidTuple_iff {p : Fin 4 → Fin 4 → Fin 4 → Fin 4} {x : Col4} :
    isValidTuple p x = true ↔
      ∀ u v : Fin 4, u ≠ v → p u v (col4Fun x u) ≠ col4Fun x v := by
  simp only [isValidTuple, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, List.mem_finRange, true_implies]
  constructor
  · intro h u v huv heq
    rcases h u v with rfl | hne
    · exact huv rfl
    · exact absurd (beq_iff_eq.mpr heq) (Bool.eq_false_iff.mp hne)
  · intro h u v
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (Bool.eq_false_iff.mpr fun hbeq ↦ h u v huv (beq_iff_eq.mp hbeq))

private def allCol4 : List Col4 :=
  (List.finRange 4).flatMap fun a ↦
    (List.finRange 4).flatMap fun b ↦
      (List.finRange 4).flatMap fun c ↦
        (List.finRange 4).map fun d ↦ (a, b, c, d)

private lemma mem_allCol4 (x : Col4) : x ∈ allCol4 := by
  rcases x with ⟨a, b, c, d⟩
  simp only [allCol4, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨a, b, c, d, rfl⟩

private lemma nodup_allCol4 : allCol4.Nodup := by
  have h1 : ∀ c : Fin 4, ∀ b : Fin 4, ∀ a : Fin 4,
      ((List.finRange 4).map fun d ↦ (a, b, c, d)).Nodup := fun c b a ↦
    (List.nodup_finRange 4).map fun _ _ h ↦ congrArg (fun z : Col4 ↦ z.2.2.2) h
  have h2 : ∀ b : Fin 4, ∀ a : Fin 4,
      ((List.finRange 4).flatMap fun c ↦
        (List.finRange 4).map fun d ↦ (a, b, c, d)).Nodup := fun b a ↦
    List.nodup_flatMap.mpr ⟨fun c _ ↦ h1 c b a, (List.nodup_finRange 4).pairwise_of_forall_ne
      fun c₁ _ c₂ _ hc ↦ by
        simp only [List.disjoint_left, List.mem_map]
        rintro x ⟨d₁, _, rfl⟩ ⟨d₂, _, h⟩; exact hc (congrArg (fun z : Col4 ↦ z.2.2.1) h).symm⟩
  have h3 : ∀ a : Fin 4,
      ((List.finRange 4).flatMap fun b ↦ (List.finRange 4).flatMap fun c ↦
        (List.finRange 4).map fun d ↦ (a, b, c, d)).Nodup := fun a ↦
    List.nodup_flatMap.mpr ⟨fun b _ ↦ h2 b a, (List.nodup_finRange 4).pairwise_of_forall_ne
      fun b₁ _ b₂ _ hb ↦ by
        simp only [List.disjoint_left, List.mem_flatMap, List.mem_map]
        rintro x ⟨c₁, _, d₁, _, rfl⟩ ⟨c₂, _, d₂, _, h⟩
        exact hb (congrArg (fun z : Col4 ↦ z.2.1) h).symm⟩
  exact List.nodup_flatMap.mpr ⟨fun a _ ↦ h3 a, (List.nodup_finRange 4).pairwise_of_forall_ne
    fun a₁ _ a₂ _ ha ↦ by
      simp only [List.disjoint_left, List.mem_flatMap, List.mem_map]
      rintro x ⟨b₁, _, c₁, _, d₁, _, rfl⟩ ⟨b₂, _, c₂, _, d₂, _, h⟩
      exact ha (congrArg (fun z : Col4 ↦ z.1) h).symm⟩

private def adjCol4 (x y : Col4) : Bool :=
  (col4Fun x 0 != col4Fun y 0 && col4Fun x 1 == col4Fun y 1 &&
    col4Fun x 2 == col4Fun y 2 && col4Fun x 3 == col4Fun y 3) ||
  (col4Fun x 0 == col4Fun y 0 && col4Fun x 1 != col4Fun y 1 &&
    col4Fun x 2 == col4Fun y 2 && col4Fun x 3 == col4Fun y 3) ||
  (col4Fun x 0 == col4Fun y 0 && col4Fun x 1 == col4Fun y 1 &&
    col4Fun x 2 != col4Fun y 2 && col4Fun x 3 == col4Fun y 3) ||
  (col4Fun x 0 == col4Fun y 0 && col4Fun x 1 == col4Fun y 1 &&
    col4Fun x 2 == col4Fun y 2 && col4Fun x 3 != col4Fun y 3)

private lemma adjCol4_iff {x y : Col4} :
    adjCol4 x y = true ↔ col4Fun x ≠ col4Fun y ∧ ∃ v : Fin 4, ∀ w : Fin 4, w ≠ v →
      col4Fun x w = col4Fun y w := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  constructor
  · intro h
    simp only [adjCol4, col4Fun, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at h
    rcases h with ((⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
        ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    · refine ⟨fun heq ↦ h0 (congrFun heq 0), 0, fun w hw ↦ ?_⟩
      fin_cases w <;> simp_all [col4Fun]
    · refine ⟨fun heq ↦ h1 (congrFun heq 1), 1, fun w hw ↦ ?_⟩
      fin_cases w <;> simp_all [col4Fun]
    · refine ⟨fun heq ↦ h2 (congrFun heq 2), 2, fun w hw ↦ ?_⟩
      fin_cases w <;> simp_all [col4Fun]
    · refine ⟨fun heq ↦ h3 (congrFun heq 3), 3, fun w hw ↦ ?_⟩
      fin_cases w <;> simp_all [col4Fun]
  · rintro ⟨hne, v, hv⟩
    have hv0 : ∀ i : Fin 4, i ≠ v → col4Fun (a0, a1, a2, a3) i = col4Fun (b0, b1, b2, b3) i := hv
    fin_cases v
    · have h0 : a0 ≠ b0 := fun h ↦ hne (funext fun w ↦ by
        fin_cases w <;> first | exact h | exact hv0 _ (by decide))
      simp only [adjCol4, col4Fun, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact Or.inl (Or.inl (Or.inl
        ⟨⟨⟨h0, hv0 1 (by decide)⟩, hv0 2 (by decide)⟩, hv0 3 (by decide)⟩))
    · have h1 : a1 ≠ b1 := fun h ↦ hne (funext fun w ↦ by
        fin_cases w <;> first | exact h | exact hv0 _ (by decide))
      simp only [adjCol4, col4Fun, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact Or.inl (Or.inl (Or.inr
        ⟨⟨⟨hv0 0 (by decide), h1⟩, hv0 2 (by decide)⟩, hv0 3 (by decide)⟩))
    · have h2 : a2 ≠ b2 := fun h ↦ hne (funext fun w ↦ by
        fin_cases w <;> first | exact h | exact hv0 _ (by decide))
      simp only [adjCol4, col4Fun, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact Or.inl (Or.inr
        ⟨⟨⟨hv0 0 (by decide), hv0 1 (by decide)⟩, h2⟩, hv0 3 (by decide)⟩)
    · have h3 : a3 ≠ b3 := fun h ↦ hne (funext fun w ↦ by
        fin_cases w <;> first | exact h | exact hv0 _ (by decide))
      simp only [adjCol4, col4Fun, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact Or.inr ⟨⟨⟨hv0 0 (by decide), hv0 1 (by decide)⟩, hv0 2 (by decide)⟩, h3⟩

private def validCol4 (p : Fin 4 → Fin 4 → Fin 4 → Fin 4) : List Col4 :=
  allCol4.filter (isValidTuple p)

private lemma nodup_validCol4 (p : Fin 4 → Fin 4 → Fin 4 → Fin 4) : (validCol4 p).Nodup :=
  nodup_allCol4.filter _

private lemma mem_validCol4_iff {p : Fin 4 → Fin 4 → Fin 4 → Fin 4} {x : Col4} :
    x ∈ validCol4 p ↔ isValidTuple p x = true := by
  simp [validCol4, mem_allCol4]

private def permColoringEquiv {p : Fin 4 → Fin 4 → Fin 4 → Fin 4}
    (perm : ∀ _ _ : Fin 4, Equiv.Perm (Fin 4))
    (hsym : ∀ u v : Fin 4, perm v u = (perm u v).symm)
    (hp : ∀ u v k, perm u v k = p u v k) :
    (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring ≃
      {x : Col4 // x ∈ validCol4 p} where
  toFun c := ⟨funOfCol4 c.toFun, mem_validCol4_iff.mpr <| isValidTuple_iff.mpr fun u v huv heq ↦
    c.valid huv ((coverOfPerm_graph_adj (⊤ : SimpleGraph (Fin 4)) perm hsym).mpr
      ((coverAdjOfPerm_iff (⊤ : SimpleGraph (Fin 4)) perm ⟨u, c.toFun u⟩
        ⟨v, c.toFun v⟩).mpr ⟨huv, by rw [hp]; simpa [col4Fun_funOfCol4] using heq⟩))⟩
  invFun x :=
    { toFun := col4Fun x.1
      valid := fun {u v} huv hadj ↦ by
        have hv := isValidTuple_iff.mp (mem_validCol4_iff.mp x.2) u v huv
        have hadj' := (coverAdjOfPerm_iff (⊤ : SimpleGraph (Fin 4)) perm
          ⟨u, col4Fun x.1 u⟩ ⟨v, col4Fun x.1 v⟩).mp
          ((coverOfPerm_graph_adj (⊤ : SimpleGraph (Fin 4)) perm hsym).mp hadj)
        exact hv (by rw [← hp]; exact hadj'.2) }
  left_inv c := DPCover.Coloring.ext (col4Fun_funOfCol4 c.toFun)
  right_inv x := Subtype.ext (funOfCol4_col4Fun x.1)

private lemma recoloringGraph_adj_iff_adjCol4
    {perm : ∀ _ _ : Fin 4, Equiv.Perm (Fin 4)}
    {hsym : ∀ u v : Fin 4, perm v u = (perm u v).symm}
    {c₁ c₂ : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring} :
    (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Adj c₁ c₂ ↔
      adjCol4 (funOfCol4 c₁.toFun) (funOfCol4 c₂.toFun) = true := by
  rw [DPCover.recoloringGraph_adj, adjCol4_iff, col4Fun_funOfCol4, col4Fun_funOfCol4]
  constructor
  · rintro ⟨hne, v, hv⟩
    exact ⟨fun heq ↦ hne (DPCover.Coloring.ext heq), v, hv⟩
  · rintro ⟨hne, v, hv⟩
    exact ⟨fun heq ↦ hne (congrArg DPCover.Coloring.toFun heq), v, hv⟩

private def reachStep (p : Fin 4 → Fin 4 → Fin 4 → Fin 4) (s : List Col4) : List Col4 :=
  allCol4.filter fun y ↦ isValidTuple p y && (y ∈ s || s.any fun x ↦ adjCol4 x y)

private def reachIter (p : Fin 4 → Fin 4 → Fin 4 → Fin 4) : ℕ → List Col4 → List Col4
  | 0, s => s
  | k + 1, s => reachIter p k (reachStep p s)

private lemma reachStep_spec {p : Fin 4 → Fin 4 → Fin 4 → Fin 4}
    {perm : ∀ _ _ : Fin 4, Equiv.Perm (Fin 4)}
    {hsym : ∀ u v : Fin 4, perm v u = (perm u v).symm}
    (hp : ∀ u v k, perm u v k = p u v k)
    {s : List Col4} {c₀ : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring}
    (hs : ∀ x ∈ s, ∃ c : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring,
      funOfCol4 c.toFun = x ∧
        (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Reachable c₀ c) :
    ∀ y ∈ reachStep p s, ∃ d : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring,
      funOfCol4 d.toFun = y ∧
        (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Reachable c₀ d := by
  intro y hy
  simp only [reachStep, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true] at hy
  rcases hy with ⟨_, hy_valid, hys | ⟨x, hxs, hxy⟩⟩
  · exact hs y hys
  · obtain ⟨cx, rfl, hreach_x⟩ := hs x hxs
    let dy : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring :=
      (permColoringEquiv perm hsym hp).symm ⟨y, mem_validCol4_iff.mpr hy_valid⟩
    have hfun : funOfCol4 dy.toFun = y := funOfCol4_col4Fun y
    have hadj : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Adj cx dy := by
      rw [recoloringGraph_adj_iff_adjCol4 (perm := perm) (hsym := hsym), hfun]
      exact hxy
    exact ⟨dy, hfun, hreach_x.trans (Adj.reachable hadj)⟩

private lemma reachIter_spec {p : Fin 4 → Fin 4 → Fin 4 → Fin 4}
    {perm : ∀ _ _ : Fin 4, Equiv.Perm (Fin 4)}
    {hsym : ∀ u v : Fin 4, perm v u = (perm u v).symm}
    (hp : ∀ u v k, perm u v k = p u v k)
    {c₀ : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring} :
    ∀ (k : ℕ) (s : List Col4),
      (∀ x ∈ s, ∃ c : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring,
        funOfCol4 c.toFun = x ∧
          (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Reachable c₀ c) →
      ∀ y ∈ reachIter p k s,
        ∃ d : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring,
          funOfCol4 d.toFun = y ∧
            (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Reachable c₀ d := by
  intro k
  induction k with
  | zero => intro s hs y hy; exact hs y hy
  | succ k ih =>
    intro s hs y hy
    exact ih (reachStep p s) (reachStep_spec hp hs) y hy

private lemma reachable_of_mem_reachIter {p : Fin 4 → Fin 4 → Fin 4 → Fin 4}
    {perm : ∀ _ _ : Fin 4, Equiv.Perm (Fin 4)}
    {hsym : ∀ u v : Fin 4, perm v u = (perm u v).symm}
    (hp : ∀ u v k, perm u v k = p u v k)
    (c₀ : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring)
    {k : ℕ} {c : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring}
    (hmem : funOfCol4 c.toFun ∈ reachIter p k [funOfCol4 c₀.toFun]) :
    (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Reachable c₀ c := by
  have hs0 : ∀ x ∈ [funOfCol4 c₀.toFun],
      ∃ d : (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).Coloring,
        funOfCol4 d.toFun = x ∧
          (coverOfPerm (⊤ : SimpleGraph (Fin 4)) perm hsym).recoloringGraph.Reachable c₀ d := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨c₀, rfl, Reachable.refl c₀⟩
  obtain ⟨d, hd, hreach⟩ := reachIter_spec hp k [funOfCol4 c₀.toFun] hs0 _ hmem
  have hcd : d = c := DPCover.Coloring.ext (by
    rw [← col4Fun_funOfCol4 d.toFun, ← col4Fun_funOfCol4 c.toFun, hd])
  exact hcd ▸ hreach

private def tupleCol_paper : (mobiusKantorPaperCover).Coloring :=
  (permColoringEquiv paperPerm paperPerm_symm (fun _ _ _ ↦ rfl)).symm
    ⟨(0, 0, 1, 2), by decide⟩

private def tupleCol_tikz : (mobiusKantorTikzCover).Coloring :=
  (permColoringEquiv tikzPerm tikzPerm_symm (fun _ _ _ ↦ rfl)).symm
    ⟨(0, 1, 1, 2), by decide⟩

private lemma paper_all_reach :
    (validCol4 paperPermVal).all (fun y ↦ y ∈ reachIter paperPermVal 7 [(0, 0, 1, 2)]) = true := by
  decide

private lemma tikz_all_reach :
    (validCol4 tikzPermVal).all (fun y ↦ y ∈ reachIter tikzPermVal 6 [(0, 1, 1, 2)]) = true := by
  decide

private lemma card_subtype_mem_list {X : Type*}
    {L : List X} (hnodup : L.Nodup) :
    Nat.card {x : X // x ∈ L} = L.length := by
  classical
  have : Fintype {x : X // x ∈ L} :=
    Fintype.ofFinite {x : X // x ∈ L}
  have : DecidableEq X := Classical.decEq X
  have heq : {x : X // x ∈ L} ≃ {x : X // x ∈ L.toFinset} :=
    ⟨fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩,
     fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hnodup]

/-- Literal cover `mobiusKantorPaperCover` has `41` proper colourings (not `48`). -/
theorem mobiusKantorPaperCover_card :
    Nat.card mobiusKantorPaperCover.Coloring = 41 := by
  have heq : Nat.card mobiusKantorPaperCover.Coloring =
      Nat.card {x : Col4 // x ∈ validCol4 paperPermVal} :=
    Nat.card_congr (permColoringEquiv paperPerm paperPerm_symm (fun _ _ _ ↦ rfl))
  rw [heq, card_subtype_mem_list (nodup_validCol4 paperPermVal)]
  decide

/-- Literal cover `mobiusKantorPaperCover` contains a `K_3` triangle on `{(0, 2), (2, 2), (3, 2)}`
(which prevents it from embedding only the bipartite Möbius-Kantor graph). -/
theorem mobiusKantorPaperCover_has_triangle :
    ∃ a b c : Σ _ : Fin 4, Fin 4,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      mobiusKantorPaperCover.graph.Adj a b ∧
      mobiusKantorPaperCover.graph.Adj b c ∧
      mobiusKantorPaperCover.graph.Adj a c :=
  ⟨⟨0, 2⟩, ⟨2, 2⟩, ⟨3, 2⟩, by decide, by decide, by decide,
    (coverOfPerm_graph_adj _ paperPerm paperPerm_symm).mpr
      ((coverAdjOfPerm_iff _ paperPerm ⟨0, 2⟩ ⟨2, 2⟩).mpr ⟨by decide, rfl⟩),
    (coverOfPerm_graph_adj _ paperPerm paperPerm_symm).mpr
      ((coverAdjOfPerm_iff _ paperPerm ⟨2, 2⟩ ⟨3, 2⟩).mpr ⟨by decide, rfl⟩),
    (coverOfPerm_graph_adj _ paperPerm paperPerm_symm).mpr
      ((coverAdjOfPerm_iff _ paperPerm ⟨0, 2⟩ ⟨3, 2⟩).mpr ⟨by decide, rfl⟩)⟩

/-- Literal cover `mobiusKantorPaperCover` has a **connected** reconfiguration graph (on all `41`
proper colourings), contradicting the claim in Section 5 lines 1596-1599 that it has two
non-singleton components of `24` colourings. -/
theorem mobiusKantorPaperCover_connected :
    mobiusKantorPaperCover.recoloringGraph.Connected := by
  have hne : Nonempty mobiusKantorPaperCover.Coloring := ⟨tupleCol_paper⟩
  refine Connected.mk (fun c₁ c₂ ↦ ?_)
  have hmem : ∀ c : mobiusKantorPaperCover.Coloring,
      funOfCol4 c.toFun ∈ reachIter paperPermVal 7 [(0, 0, 1, 2)] := fun c ↦ by
    have hall := List.all_eq_true.mp paper_all_reach
    exact of_decide_eq_true (hall _ ((permColoringEquiv paperPerm paperPerm_symm
      (fun _ _ _ ↦ rfl)) c).2)
  have h1 : mobiusKantorPaperCover.recoloringGraph.Reachable tupleCol_paper c₁ :=
    reachable_of_mem_reachIter (p := paperPermVal) (perm := paperPerm)
      (hsym := paperPerm_symm) (fun _ _ _ ↦ rfl) tupleCol_paper (hmem c₁)
  have h2 : mobiusKantorPaperCover.recoloringGraph.Reachable tupleCol_paper c₂ :=
    reachable_of_mem_reachIter (p := paperPermVal) (perm := paperPerm)
      (hsym := paperPerm_symm) (fun _ _ _ ↦ rfl) tupleCol_paper (hmem c₂)
  exact h1.symm.trans h2

/-- Literal cover `mobiusKantorTikzCover` (Figure 3) has `41` proper colourings. -/
theorem mobiusKantorTikzCover_card :
    Nat.card mobiusKantorTikzCover.Coloring = 41 := by
  have heq : Nat.card mobiusKantorTikzCover.Coloring =
      Nat.card {x : Col4 // x ∈ validCol4 tikzPermVal} :=
    Nat.card_congr (permColoringEquiv tikzPerm tikzPerm_symm (fun _ _ _ ↦ rfl))
  rw [heq, card_subtype_mem_list (nodup_validCol4 tikzPermVal)]
  decide

/-- Literal cover `mobiusKantorTikzCover` (Figure 3) contains a `K_3` triangle on
`{(0, 0), (1, 0), (3, 0)}`. -/
theorem mobiusKantorTikzCover_has_triangle :
    ∃ a b c : Σ _ : Fin 4, Fin 4,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      mobiusKantorTikzCover.graph.Adj a b ∧
      mobiusKantorTikzCover.graph.Adj b c ∧
      mobiusKantorTikzCover.graph.Adj a c :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, by decide, by decide, by decide,
    (coverOfPerm_graph_adj _ tikzPerm tikzPerm_symm).mpr
      ((coverAdjOfPerm_iff _ tikzPerm ⟨0, 0⟩ ⟨1, 0⟩).mpr ⟨by decide, rfl⟩),
    (coverOfPerm_graph_adj _ tikzPerm tikzPerm_symm).mpr
      ((coverAdjOfPerm_iff _ tikzPerm ⟨1, 0⟩ ⟨3, 0⟩).mpr ⟨by decide, rfl⟩),
    (coverOfPerm_graph_adj _ tikzPerm tikzPerm_symm).mpr
      ((coverAdjOfPerm_iff _ tikzPerm ⟨0, 0⟩ ⟨3, 0⟩).mpr ⟨by decide, rfl⟩)⟩

/-- Literal cover `mobiusKantorTikzCover` (Figure 3) has a **connected** reconfiguration graph. -/
theorem mobiusKantorTikzCover_connected :
    mobiusKantorTikzCover.recoloringGraph.Connected := by
  have hne : Nonempty mobiusKantorTikzCover.Coloring := ⟨tupleCol_tikz⟩
  refine Connected.mk (fun c₁ c₂ ↦ ?_)
  have hmem : ∀ c : mobiusKantorTikzCover.Coloring,
      funOfCol4 c.toFun ∈ reachIter tikzPermVal 6 [(0, 1, 1, 2)] := fun c ↦ by
    have hall := List.all_eq_true.mp tikz_all_reach
    exact of_decide_eq_true (hall _ ((permColoringEquiv tikzPerm tikzPerm_symm
      (fun _ _ _ ↦ rfl)) c).2)
  have h1 : mobiusKantorTikzCover.recoloringGraph.Reachable tupleCol_tikz c₁ :=
    reachable_of_mem_reachIter (p := tikzPermVal) (perm := tikzPerm)
      (hsym := tikzPerm_symm) (fun _ _ _ ↦ rfl) tupleCol_tikz (hmem c₁)
  have h2 : mobiusKantorTikzCover.recoloringGraph.Reachable tupleCol_tikz c₂ :=
    reachable_of_mem_reachIter (p := tikzPermVal) (perm := tikzPerm)
      (hsym := tikzPerm_symm) (fun _ _ _ ↦ rfl) tupleCol_tikz (hmem c₂)
  exact h1.symm.trans h2

/-! ### Repaired Cyclic-Shift Cover and Isomorphism to `GP(8, 3)` -/

private def mkCrossGraph : SimpleGraph (Σ _ : Fin 4, Fin 4) where
  Adj p q := p.1 ≠ q.1 ∧ mobiusKantorRepairedCover.graph.Adj p q
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private def mkToGP : (Σ _ : Fin 4, Fin 4) → ZMod 8 ⊕ ZMod 8
  | ⟨0, 0⟩ => .inl 0 | ⟨0, 1⟩ => .inr 2 | ⟨0, 2⟩ => .inl 4 | ⟨0, 3⟩ => .inr 6
  | ⟨1, 0⟩ => .inl 6 | ⟨1, 1⟩ => .inr 0 | ⟨1, 2⟩ => .inl 2 | ⟨1, 3⟩ => .inr 4
  | ⟨2, 0⟩ => .inr 7 | ⟨2, 1⟩ => .inl 5 | ⟨2, 2⟩ => .inr 3 | ⟨2, 3⟩ => .inl 1
  | ⟨3, 0⟩ => .inl 7 | ⟨3, 1⟩ => .inr 5 | ⟨3, 2⟩ => .inl 3 | ⟨3, 3⟩ => .inr 1

private def gpToMK : ZMod 8 ⊕ ZMod 8 → Σ _ : Fin 4, Fin 4
  | .inl 0 => ⟨0, 0⟩ | .inr 2 => ⟨0, 1⟩ | .inl 4 => ⟨0, 2⟩ | .inr 6 => ⟨0, 3⟩
  | .inl 6 => ⟨1, 0⟩ | .inr 0 => ⟨1, 1⟩ | .inl 2 => ⟨1, 2⟩ | .inr 4 => ⟨1, 3⟩
  | .inr 7 => ⟨2, 0⟩ | .inl 5 => ⟨2, 1⟩ | .inr 3 => ⟨2, 2⟩ | .inl 1 => ⟨2, 3⟩
  | .inl 7 => ⟨3, 0⟩ | .inr 5 => ⟨3, 1⟩ | .inl 3 => ⟨3, 2⟩ | .inr 1 => ⟨3, 3⟩

private lemma mkToGP_left_inv (x : Σ _ : Fin 4, Fin 4) : gpToMK (mkToGP x) = x := by
  rcases x with ⟨u, k⟩
  fin_cases u <;> fin_cases k <;> rfl

private lemma mkToGP_right_inv (y : ZMod 8 ⊕ ZMod 8) : mkToGP (gpToMK y) = y := by
  rcases y with i | i <;> fin_cases i <;> rfl

private lemma mkCrossGraph_adj_iff (p q : Σ _ : Fin 4, Fin 4) :
    mkCrossGraph.Adj p q ↔ (p.1 ≠ q.1 ∧ repPermVal p.1 q.1 p.2 = q.2) :=
  and_congr_right fun hpq ↦ by
    change (coverOfPerm (⊤ : SimpleGraph (Fin 4)) repPerm repPerm_symm).graph.Adj p q ↔ _
    rw [coverOfPerm_graph_adj, coverAdjOfPerm_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpq, h⟩⟩

private def mkAdjBool (p q : Σ _ : Fin 4, Fin 4) : Bool :=
  (p.1 != q.1) && (repPermVal p.1 q.1 p.2 == q.2)

private def gpAdjBool (x y : ZMod 8 ⊕ ZMod 8) : Bool :=
  match x, y with
  | .inl i, .inl j => (i != j) && (j == i + 1 || i == j + 1)
  | .inr i, .inr j => (i != j) && (j == i + ((3 : ℕ) : ZMod 8) || i == j + ((3 : ℕ) : ZMod 8))
  | .inl i, .inr j => i == j
  | .inr i, .inl j => i == j

private lemma mkAdjBool_all :
    ((List.finRange 4).all fun u ↦ (List.finRange 4).all fun k ↦
      (List.finRange 4).all fun v ↦ (List.finRange 4).all fun l ↦
        mkAdjBool ⟨u, k⟩ ⟨v, l⟩ == gpAdjBool (mkToGP ⟨u, k⟩) (mkToGP ⟨v, l⟩)) = true := by
  decide

private lemma mkToGP_map_adj {p q : Σ _ : Fin 4, Fin 4} :
    mkCrossGraph.Adj p q ↔
      (SimpleGraph.generalizedPetersenGraph 8 3).Adj (mkToGP p) (mkToGP q) := by
  rw [mkCrossGraph_adj_iff, generalizedPetersenGraph_adj_def]
  rcases p with ⟨u, k⟩
  rcases q with ⟨v, l⟩
  have heq : mkAdjBool ⟨u, k⟩ ⟨v, l⟩ = gpAdjBool (mkToGP ⟨u, k⟩) (mkToGP ⟨v, l⟩) := by
    have h1 := List.all_eq_true.mp mkAdjBool_all u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 k (List.mem_finRange k)
    have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
    exact of_decide_eq_true (List.all_eq_true.mp h3 l (List.mem_finRange l))
  have hL : (u ≠ v ∧ repPermVal u v k = l) ↔ mkAdjBool ⟨u, k⟩ ⟨v, l⟩ = true := by
    simp [mkAdjBool]
  rw [hL, heq]
  cases mkToGP ⟨u, k⟩ <;> cases mkToGP ⟨v, l⟩ <;> simp [gpAdjBool]

/-- Explicit graph isomorphism showing that the cross-fiber cover graph of
`mobiusKantorRepairedCover` is the Möbius-Kantor graph `GP(8, 3)`. -/
def mobiusKantorRepairedCover_iso_mobiusKantor :
    { Adj := fun p q : Σ _ : Fin 4, Fin 4 ↦
        p.1 ≠ q.1 ∧ mobiusKantorRepairedCover.graph.Adj p q
      symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ : SimpleGraph (Σ _ : Fin 4, Fin 4)} ≃g
      SimpleGraph.generalizedPetersenGraph 8 3 where
  toFun := mkToGP
  invFun := gpToMK
  left_inv := mkToGP_left_inv
  right_inv := mkToGP_right_inv
  map_rel_iff' := mkToGP_map_adj.symm

private lemma rep_comp0_length :
    ((validCol4 repPermVal).filter
      (fun y ↦ decide (y ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]))).length = 24 := by
  decide

private lemma rep_comp1_length :
    ((validCol4 repPermVal).filter
      (fun y ↦ decide (y ∈ reachIter repPermVal 5 [(0, 3, 1, 2)]))).length = 24 := by
  decide

private lemma rep_partition_all :
    (validCol4 repPermVal).all (fun y ↦
      (y ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) !=
      (y ∈ reachIter repPermVal 5 [(0, 3, 1, 2)])) = true := by
  decide

private lemma rep_comp0_no_cross :
    ((reachIter repPermVal 4 [(0, 0, 0, 1)]).all fun x ↦
      (reachIter repPermVal 5 [(0, 3, 1, 2)]).all fun y ↦ !adjCol4 x y) = true := by
  decide

private lemma rep_all_not_isolated :
    (validCol4 repPermVal).all (fun x ↦
      (validCol4 repPermVal).any fun y ↦ adjCol4 x y) = true := by
  decide

private def repSeed0 : mobiusKantorRepairedCover.Coloring :=
  (permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl)).symm
    ⟨(0, 0, 0, 1), by decide⟩

private def repSeed1 : mobiusKantorRepairedCover.Coloring :=
  (permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl)).symm
    ⟨(0, 3, 1, 2), by decide⟩

private lemma rep_mem_comp0_or_comp1 (c : mobiusKantorRepairedCover.Coloring) :
    (funOfCol4 c.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) ↔
      (funOfCol4 c.toFun ∉ reachIter repPermVal 5 [(0, 3, 1, 2)]) := by
  have hall := List.all_eq_true.mp rep_partition_all
  have hc := ((permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl)) c).2
  have hxor :
      ((funOfCol4 c.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) !=
        (funOfCol4 c.toFun ∈ reachIter repPermVal 5 [(0, 3, 1, 2)])) = true :=
    hall _ hc
  cases h0 : decide (funOfCol4 c.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) <;>
    cases h1 : decide (funOfCol4 c.toFun ∈ reachIter repPermVal 5 [(0, 3, 1, 2)]) <;>
    simp_all

private lemma rep_in_comp0_adj_invariant {a b : mobiusKantorRepairedCover.Coloring}
    (hab : mobiusKantorRepairedCover.recoloringGraph.Adj a b) :
    decide (funOfCol4 a.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) =
      decide (funOfCol4 b.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) := by
  have hadj : adjCol4 (funOfCol4 a.toFun) (funOfCol4 b.toFun) = true :=
    (recoloringGraph_adj_iff_adjCol4 (perm := repPerm) (hsym := repPerm_symm)).mp hab
  have hnc := List.all_eq_true.mp rep_comp0_no_cross
  by_cases ha : funOfCol4 a.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)] <;>
    by_cases hb : funOfCol4 b.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]
  · simp [ha, hb]
  · have hb1 : funOfCol4 b.toFun ∈ reachIter repPermVal 5 [(0, 3, 1, 2)] :=
      not_not.mp ((rep_mem_comp0_or_comp1 b).not.mp hb)
    have hfalse := List.all_eq_true.mp (hnc _ ha) _ hb1
    simp [hadj] at hfalse
  · have ha1 : funOfCol4 a.toFun ∈ reachIter repPermVal 5 [(0, 3, 1, 2)] :=
      not_not.mp ((rep_mem_comp0_or_comp1 a).not.mp ha)
    have hadj' : adjCol4 (funOfCol4 b.toFun) (funOfCol4 a.toFun) = true :=
      (recoloringGraph_adj_iff_adjCol4 (perm := repPerm) (hsym := repPerm_symm)).mp hab.symm
    have hfalse := List.all_eq_true.mp (hnc _ hb) _ ha1
    simp [hadj'] at hfalse
  · simp [ha, hb]

private lemma rep_in_comp0_walk_invariant {a b : mobiusKantorRepairedCover.Coloring}
    (p : mobiusKantorRepairedCover.recoloringGraph.Walk a b) :
    decide (funOfCol4 a.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) =
      decide (funOfCol4 b.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]) := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (rep_in_comp0_adj_invariant h).trans ih

/-- Repaired Möbius-Kantor cover `mobiusKantorRepairedCover` has `48` proper colourings. -/
theorem mobiusKantorRepairedCover_card :
    Nat.card mobiusKantorRepairedCover.Coloring = 48 := by
  have heq : Nat.card mobiusKantorRepairedCover.Coloring =
      Nat.card {x : Col4 // x ∈ validCol4 repPermVal} :=
    Nat.card_congr (permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl))
  rw [heq, card_subtype_mem_list (nodup_validCol4 repPermVal)]
  decide

/-- No proper colouring of `mobiusKantorRepairedCover` is frozen (isolated). -/
theorem mobiusKantorRepairedCover_not_isIsolated (c : mobiusKantorRepairedCover.Coloring) :
    ¬ mobiusKantorRepairedCover.recoloringGraph.IsIsolated c := by
  intro hiso
  have hall := List.all_eq_true.mp rep_all_not_isolated
  have hc := ((permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl)) c).2
  obtain ⟨y, hy_valid, hy_adj⟩ := List.any_eq_true.mp (hall _ hc)
  let d : mobiusKantorRepairedCover.Coloring :=
    (permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl)).symm ⟨y, hy_valid⟩
  have hfun : funOfCol4 d.toFun = y := funOfCol4_col4Fun y
  exact hiso d ((recoloringGraph_adj_iff_adjCol4 (perm := repPerm) (hsym := repPerm_symm)).mpr
    (by rw [hfun]; exact hy_adj))

/-- Repaired Möbius-Kantor cover `mobiusKantorRepairedCover` has exactly two connected components
in `recoloringGraph`. -/
theorem mobiusKantorRepairedCover_two_components :
    Nat.card mobiusKantorRepairedCover.recoloringGraph.ConnectedComponent = 2 := by
  classical
  let q0 := mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk repSeed0
  let q1 := mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk repSeed1
  let toBool : mobiusKantorRepairedCover.recoloringGraph.ConnectedComponent → Bool :=
    ConnectedComponent.lift
      (fun c ↦ decide (funOfCol4 c.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]))
      fun _ _ hab _ ↦ rep_in_comp0_walk_invariant hab
  let e : mobiusKantorRepairedCover.recoloringGraph.ConnectedComponent ≃ Bool :=
    { toFun := toBool
      invFun := fun b ↦ if b then q0 else q1
      left_inv := fun q ↦ by
        induction q using ConnectedComponent.ind with
        | h c =>
          dsimp [toBool]
          by_cases hc0 : funOfCol4 c.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]
          · simp only [decide_eq_true_eq.mpr hc0, ↓reduceIte]
            have hr : mobiusKantorRepairedCover.recoloringGraph.Reachable repSeed0 c :=
              reachable_of_mem_reachIter (p := repPermVal) (perm := repPerm)
                (hsym := repPerm_symm) (fun _ _ _ ↦ rfl) repSeed0 hc0
            exact ConnectedComponent.eq.mpr hr
          · have hc1 : funOfCol4 c.toFun ∈ reachIter repPermVal 5 [(0, 3, 1, 2)] :=
              not_not.mp ((rep_mem_comp0_or_comp1 c).not.mp hc0)
            simp only [decide_eq_false_iff_not.mpr hc0, Bool.false_eq_true, ↓reduceIte]
            have hr : mobiusKantorRepairedCover.recoloringGraph.Reachable repSeed1 c :=
              reachable_of_mem_reachIter (p := repPermVal) (perm := repPerm)
                (hsym := repPerm_symm) (fun _ _ _ ↦ rfl) repSeed1 hc1
            exact ConnectedComponent.eq.mpr hr
      right_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, toBool, q1, ConnectedComponent.lift_mk,
            decide_eq_false_iff_not]
          decide
        · simp only [↓reduceIte, toBool, q0, ConnectedComponent.lift_mk, decide_eq_true_eq]
          decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Repaired Möbius-Kantor cover `mobiusKantorRepairedCover` has exactly two connected components
in `unfrozenRecoloringGraph` (matching the claim in Section 5 lines 1599-1600). -/
theorem mobiusKantorRepairedCover_unfrozen_two_components :
    Nat.card mobiusKantorRepairedCover.unfrozenRecoloringGraph.ConnectedComponent = 2 := by
  classical
  let eVert : {c : mobiusKantorRepairedCover.Coloring //
      ¬ mobiusKantorRepairedCover.recoloringGraph.IsIsolated c} ≃
      mobiusKantorRepairedCover.Coloring :=
    { toFun := Subtype.val
      invFun := fun c ↦ ⟨c, mobiusKantorRepairedCover_not_isIsolated c⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eGraph : mobiusKantorRepairedCover.unfrozenRecoloringGraph ≃g
      mobiusKantorRepairedCover.recoloringGraph :=
    { toEquiv := eVert
      map_rel_iff' := Iff.rfl }
  let eComp : mobiusKantorRepairedCover.unfrozenRecoloringGraph.ConnectedComponent ≃
      mobiusKantorRepairedCover.recoloringGraph.ConnectedComponent :=
    { toFun := ConnectedComponent.map eGraph.toHom
      invFun := ConnectedComponent.map eGraph.symm.toHom
      left_inv := fun q ↦ by
        induction q using ConnectedComponent.ind with
        | h c =>
          rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
          exact congrArg _ (eGraph.left_inv c)
      right_inv := fun q ↦ by
        induction q using ConnectedComponent.ind with
        | h c =>
          rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
          exact congrArg _ (eGraph.right_inv c) }
  rw [Nat.card_congr eComp, mobiusKantorRepairedCover_two_components]

/-- Each of the two connected components of `mobiusKantorRepairedCover.recoloringGraph` contains
exactly `24` proper colourings. -/
theorem mobiusKantorRepairedCover_component_card
    (q : mobiusKantorRepairedCover.recoloringGraph.ConnectedComponent) :
    Nat.card {d : mobiusKantorRepairedCover.Coloring //
      mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk d = q} = 24 := by
  classical
  let eCol := permColoringEquiv repPerm repPerm_symm (fun _ _ _ ↦ rfl)
  induction q using ConnectedComponent.ind with
  | h c =>
    by_cases hc0 : funOfCol4 c.toFun ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]
    · let L0 := (validCol4 repPermVal).filter
        (fun y ↦ decide (y ∈ reachIter repPermVal 4 [(0, 0, 0, 1)]))
      have hL0_nodup : L0.Nodup := (nodup_validCol4 repPermVal).filter _
      have hset : {d : mobiusKantorRepairedCover.Coloring //
          mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk d =
            mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk c} ≃
          {d : mobiusKantorRepairedCover.Coloring // funOfCol4 d.toFun ∈ L0} :=
        { toFun := fun d ↦ ⟨d.1, by
            obtain ⟨w⟩ := ConnectedComponent.eq.mp d.2
            have hinv := rep_in_comp0_walk_invariant w
            simp only [decide_eq_true_eq.mpr hc0] at hinv
            exact List.mem_filter.mpr
              ⟨(eCol d.1).2, decide_eq_true_eq.mpr (of_decide_eq_true hinv)⟩⟩
          invFun := fun d ↦ ⟨d.1, ConnectedComponent.eq.mpr (by
            have hd0 := decide_eq_true_eq.mp (List.mem_filter.mp d.2).2
            have h1 : mobiusKantorRepairedCover.recoloringGraph.Reachable repSeed0 d.1 :=
              reachable_of_mem_reachIter (p := repPermVal) (perm := repPerm)
                (hsym := repPerm_symm) (fun _ _ _ ↦ rfl) repSeed0 hd0
            have h2 : mobiusKantorRepairedCover.recoloringGraph.Reachable repSeed0 c :=
              reachable_of_mem_reachIter (p := repPermVal) (perm := repPerm)
                (hsym := repPerm_symm) (fun _ _ _ ↦ rfl) repSeed0 hc0
            exact h1.symm.trans h2)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let eSub : {d : mobiusKantorRepairedCover.Coloring // funOfCol4 d.toFun ∈ L0} ≃
          {y : Col4 // y ∈ L0} :=
        { toFun := fun d ↦ ⟨funOfCol4 d.1.toFun, d.2⟩
          invFun := fun y ↦ ⟨eCol.symm ⟨y.1, (List.mem_filter.mp y.2).1⟩, by
            have hy : funOfCol4 (eCol.symm ⟨y.1, (List.mem_filter.mp y.2).1⟩).toFun = y.1 :=
              funOfCol4_col4Fun y.1
            rw [hy]; exact y.2⟩
          left_inv := fun d ↦ Subtype.ext (DPCover.Coloring.ext (col4Fun_funOfCol4 d.1.toFun))
          right_inv := fun y ↦ Subtype.ext (funOfCol4_col4Fun y.1) }
      rw [Nat.card_congr hset, Nat.card_congr eSub, card_subtype_mem_list hL0_nodup]
      exact rep_comp0_length
    · have hc1 : funOfCol4 c.toFun ∈ reachIter repPermVal 5 [(0, 3, 1, 2)] :=
        not_not.mp ((rep_mem_comp0_or_comp1 c).not.mp hc0)
      let L1 := (validCol4 repPermVal).filter
        (fun y ↦ decide (y ∈ reachIter repPermVal 5 [(0, 3, 1, 2)]))
      have hL1_nodup : L1.Nodup := (nodup_validCol4 repPermVal).filter _
      have hset : {d : mobiusKantorRepairedCover.Coloring //
          mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk d =
            mobiusKantorRepairedCover.recoloringGraph.connectedComponentMk c} ≃
          {d : mobiusKantorRepairedCover.Coloring // funOfCol4 d.toFun ∈ L1} :=
        { toFun := fun d ↦ ⟨d.1, by
            obtain ⟨w⟩ := ConnectedComponent.eq.mp d.2
            have hinv := rep_in_comp0_walk_invariant w
            simp only [decide_eq_false_iff_not.mpr hc0] at hinv
            have hd0 : funOfCol4 d.1.toFun ∉ reachIter repPermVal 4 [(0, 0, 0, 1)] :=
              decide_eq_false_iff_not.mp hinv
            exact List.mem_filter.mpr ⟨(eCol d.1).2, decide_eq_true_eq.mpr
              (not_not.mp ((rep_mem_comp0_or_comp1 d.1).not.mp hd0))⟩⟩
          invFun := fun d ↦ ⟨d.1, ConnectedComponent.eq.mpr (by
            have hd1 := decide_eq_true_eq.mp (List.mem_filter.mp d.2).2
            have h1 : mobiusKantorRepairedCover.recoloringGraph.Reachable repSeed1 d.1 :=
              reachable_of_mem_reachIter (p := repPermVal) (perm := repPerm)
                (hsym := repPerm_symm) (fun _ _ _ ↦ rfl) repSeed1 hd1
            have h2 : mobiusKantorRepairedCover.recoloringGraph.Reachable repSeed1 c :=
              reachable_of_mem_reachIter (p := repPermVal) (perm := repPerm)
                (hsym := repPerm_symm) (fun _ _ _ ↦ rfl) repSeed1 hc1
            exact h1.symm.trans h2)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let eSub : {d : mobiusKantorRepairedCover.Coloring // funOfCol4 d.toFun ∈ L1} ≃
          {y : Col4 // y ∈ L1} :=
        { toFun := fun d ↦ ⟨funOfCol4 d.1.toFun, d.2⟩
          invFun := fun y ↦ ⟨eCol.symm ⟨y.1, (List.mem_filter.mp y.2).1⟩, by
            have hy : funOfCol4 (eCol.symm ⟨y.1, (List.mem_filter.mp y.2).1⟩).toFun = y.1 :=
              funOfCol4_col4Fun y.1
            rw [hy]; exact y.2⟩
          left_inv := fun d ↦ Subtype.ext (DPCover.Coloring.ext (col4Fun_funOfCol4 d.1.toFun))
          right_inv := fun y ↦ Subtype.ext (funOfCol4_col4Fun y.1) }
      rw [Nat.card_congr hset, Nat.card_congr eSub, card_subtype_mem_list hL1_nodup]
      exact rep_comp1_length

end MobiusKantorCovers

end Papers.arxiv_2505_08020
