module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.IntervalEqv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Edge-Colored Ordered Graph Subgraph Embeddings, Isolation Removal, and Quotients

Formalizes the edge-colored ordered matching core algorithm underlying Section 5 (Corollary 3,
`cor:colhomommFPT`) and Section 6 (Corollary 5) of Čertík, Feldmann, Nešetřil, and Rzążewski,
*On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main definitions

* `ColoredOrderedSubgraphEmb`, `HasColoredOrderedSubgraph`: color-preserving ordered subgraph
  embeddings.
* `ColoredOrderedGraph.removeIsolated`, `coloredEqvValid`, `coloredQuotientGraph`:
  color-preserving isolation removal, validity check, and interval-equivalence quotient.

## Main results

* `coloredOrderedCore_unique`: uniqueness of colored ordered cores.
* `ColoredOrderedGraph.hasColoredOrderedHom_removeIsolated_iff`: isolation removal preserves
  colored ordered homomorphisms whenever an edge exists.
* `coloredQuotientHom`, `coloredQuotientFactor`: universal quotient homomorphism and factoring for
  colored ordered graphs.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Colored ordered subgraph embeddings and basic colored core properties -/

/-- A color-preserving ordered subgraph embedding between `ColoredOrderedGraph`s. -/
@[ext]
structure ColoredOrderedSubgraphEmb (G H : ColoredOrderedGraph) where
  /-- Underlying vertex map. -/
  toFun : Fin G.numVertices → Fin H.numVertices
  /-- Strict monotonicity. -/
  strictMono' : StrictMono toFun
  /-- Edge-color preservation. -/
  map_color' : ∀ {u v : Fin G.numVertices} {c : ℕ},
    G.colorOpt u.val v.val = some c → H.colorOpt (toFun u).val (toFun v).val = some c

instance {G H : ColoredOrderedGraph} :
    DFunLike (ColoredOrderedSubgraphEmb G H) (Fin G.numVertices) (fun _ => Fin H.numVertices) where
  coe := ColoredOrderedSubgraphEmb.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- View a colored ordered subgraph embedding as a colored ordered homomorphism. -/
@[expose]
def ColoredOrderedSubgraphEmb.toColoredOrderedHom {G H : ColoredOrderedGraph}
    (f : ColoredOrderedSubgraphEmb G H) : ColoredOrderedHom G H where
  toFun := f.toFun
  monotone' := f.strictMono'.monotone
  map_color' := f.map_color'

/-- Existence of a colored ordered subgraph embedding `G ↪ₒ H`. -/
@[expose]
def HasColoredOrderedSubgraph (G H : ColoredOrderedGraph) : Prop :=
  Nonempty (ColoredOrderedSubgraphEmb G H)

/-- Identity colored ordered homomorphism. -/
@[expose, simps]
def ColoredOrderedHom.id (G : ColoredOrderedGraph) : ColoredOrderedHom G G where
  toFun := _root_.id
  monotone' := monotone_id
  map_color' h := h

/-- Composition of colored ordered homomorphisms. -/
@[expose, simps]
def ColoredOrderedHom.comp {G H K : ColoredOrderedGraph}
    (g : ColoredOrderedHom H K) (f : ColoredOrderedHom G H) : ColoredOrderedHom G K where
  toFun := g.toFun ∘ f.toFun
  monotone' := g.monotone'.comp f.monotone'
  map_color' h := g.map_color' (f.map_color' h)

/-- Every surjective colored ordered endomorphism is the identity. -/
theorem coloredOrderedHom_eq_id_of_surjective {G : ColoredOrderedGraph}
    (f : ColoredOrderedHom G G) (hsurj : Function.Surjective f) :
    f = ColoredOrderedHom.id G := by
  apply ColoredOrderedHom.ext
  funext v
  exact congrFun (monotone_eq_id_of_surjective f.monotone' hsurj) v

/-- Two homomorphically equivalent colored ordered cores are colored-ordered isomorphic. -/
theorem coloredOrderedCore_unique {C₁ C₂ : ColoredOrderedGraph}
    (h₁ : IsColoredOrderedCore C₁) (h₂ : IsColoredOrderedCore C₂)
    (h₁₂ : HasColoredOrderedHom C₁ C₂) (h₂₁ : HasColoredOrderedHom C₂ C₁) :
    HasColoredOrderedIso C₁ C₂ := by
  obtain ⟨f⟩ := h₁₂
  obtain ⟨g⟩ := h₂₁
  have hgf : g.comp f = ColoredOrderedHom.id C₁ :=
    coloredOrderedHom_eq_id_of_surjective (g.comp f) (h₁ (g.comp f))
  have hfg : f.comp g = ColoredOrderedHom.id C₂ :=
    coloredOrderedHom_eq_id_of_surjective (f.comp g) (h₂ (f.comp g))
  have hgf_pt : ∀ v, g (f v) = v := fun v => congrArg (fun h : ColoredOrderedHom C₁ C₁ => h v) hgf
  have hfg_pt : ∀ w, f (g w) = w := fun w => congrArg (fun h : ColoredOrderedHom C₂ C₂ => h w) hfg
  refine ⟨⟨⟨⟨f, g, hgf_pt, hfg_pt⟩, ?_⟩, ?_⟩⟩
  · intro u v
    exact ⟨fun h => by have h' : g (f u) ≤ g (f v) := g.monotone' h; simpa [hgf_pt] using h',
      fun h => f.monotone' h⟩
  · intro u v
    cases hc : C₁.colorOpt u.val v.val with
    | some c => exact f.map_color' hc
    | none =>
      cases hc2 : C₂.colorOpt (f u).val (f v).val with
      | none => rfl
      | some c =>
        have h' : C₁.colorOpt (g (f u)).val (g (f v)).val = some c := g.map_color' hc2
        rw [hgf_pt, hgf_pt, hc] at h'
        cases h'

/-- Unary-indexed compositional form of `ColoredOrderedGraph.computableInPolyTime_colorOpt`. -/
@[fun_prop]
theorem ColoredOrderedGraph.computableInPolyTime_colorOpt_unary {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → ColoredOrderedGraph} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encColoredOrderedGraph)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => (G x).colorOpt (u x) (v x)) enc (encOption encNat) :=
  ColoredOrderedGraph.computableInPolyTime_colorOpt.comp
    ((hG.prod (unary_to_binary.comp hu)).prod (unary_to_binary.comp hv))

/-! ### Helper for exact `colorOpt` lookup -/

private theorem colorOpt_eq_some_of_mem_of_unique {H : ColoredOrderedGraph}
    {i j : Fin H.numVertices} {c : ℕ} (hne : i ≠ j)
    (hmem : ∃ e ∈ H.edges, (e.1 = (i.val, j.val) ∨ e.1 = (j.val, i.val)) ∧ e.2 = c)
    (huniq : ∀ e ∈ H.edges, e.1 = (i.val, j.val) ∨ e.1 = (j.val, i.val) → e.2 = c) :
    H.colorOpt i.val j.val = some c := by
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rw [ColoredOrderedGraph.colorOpt_of_lt i.isLt j.isLt hne']
  let p : (ℕ × ℕ) × ℕ → Bool :=
    fun e => decide (e.1 = (i.val, j.val)) || decide (e.1 = (j.val, i.val))
  have hisSome : (H.edges.find? p).isSome = true := by
    rw [List.find?_isSome]
    obtain ⟨e, he, h1, _⟩ := hmem
    exact ⟨e, he, by simp [p, h1]⟩
  obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp hisSome
  have he₀_mem : e₀ ∈ H.edges := List.mem_of_find?_eq_some he₀
  have he₀_p : p e₀ = true := List.find?_some he₀
  simp only [p, Bool.or_eq_true, decide_eq_true_eq] at he₀_p
  rw [he₀, Option.map_some, huniq e₀ he₀_mem he₀_p]

private theorem colorOpt_eq_none_of_forall {H : ColoredOrderedGraph}
    {i j : Fin H.numVertices}
    (hnone : ∀ e ∈ H.edges, e.1 ≠ (i.val, j.val) ∧ e.1 ≠ (j.val, i.val)) :
    H.colorOpt i.val j.val = none := by
  by_cases hne : i.val = j.val
  · rw [hne, ColoredOrderedGraph.colorOpt_self]
  · rw [ColoredOrderedGraph.colorOpt_of_lt i.isLt j.isLt hne]
    simp only [Option.map_eq_none_iff, List.find?_eq_none, Bool.or_eq_true, decide_eq_true_eq]
    intro e he h
    rcases h with h1 | h2
    · exact (hnone e he).1 h1
    · exact (hnone e he).2 h2

/-! ### Colored isolation removal, validity, and quotient -/

/-- Induced `ColoredOrderedGraph` on the non-isolated vertices of `G`. -/
@[expose]
def ColoredOrderedGraph.removeIsolated (G : ColoredOrderedGraph) : ColoredOrderedGraph :=
  let vs := G.toOrderedGraph.nonIsolatedVertices
  ⟨vs.length, (List.range vs.length).flatMap fun i =>
    (List.range vs.length).flatMap fun j =>
      (G.colorOpt (vs.getD i 0) (vs.getD j 0)).elim [] fun c => [((i, j), c)]⟩

/-- `G.removeIsolated.numVertices` equals `G.toOrderedGraph.nonIsolatedVertices.length`. -/
theorem ColoredOrderedGraph.removeIsolated_numVertices (G : ColoredOrderedGraph) :
    G.removeIsolated.numVertices = G.toOrderedGraph.nonIsolatedVertices.length := rfl

/-- Edge colors of `G.removeIsolated` agree with `G` on non-isolated vertices. -/
theorem ColoredOrderedGraph.removeIsolated_colorOpt (G : ColoredOrderedGraph)
    (i j : Fin G.removeIsolated.numVertices) :
    G.removeIsolated.colorOpt i.val j.val =
      G.colorOpt G.toOrderedGraph.nonIsolatedVertices[i.val]
        G.toOrderedGraph.nonIsolatedVertices[j.val] := by
  by_cases hij : i = j
  · subst hij
    rw [ColoredOrderedGraph.colorOpt_self, ColoredOrderedGraph.colorOpt_self]
  · cases hc : G.colorOpt G.toOrderedGraph.nonIsolatedVertices[i.val]
        G.toOrderedGraph.nonIsolatedVertices[j.val] with
    | some c =>
      apply colorOpt_eq_some_of_mem_of_unique hij
      · refine ⟨((i.val, j.val), c), ?_, Or.inl rfl, rfl⟩
        simp only [removeIsolated, List.mem_flatMap, List.mem_range]
        refine ⟨i.val, i.isLt, j.val, j.isLt, ?_⟩
        have hc' : G.colorOpt (G.toOrderedGraph.nonIsolatedVertices.getD i.val 0)
            (G.toOrderedGraph.nonIsolatedVertices.getD j.val 0) = some c := by
          rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
          exact hc
        rw [hc']
        simp
      · intro e he hpair
        simp only [removeIsolated, List.mem_flatMap, List.mem_range] at he
        obtain ⟨a, ha, b, hb, hmem_e⟩ := he
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hmem_e
        cases hc' : G.colorOpt G.toOrderedGraph.nonIsolatedVertices[a]
            G.toOrderedGraph.nonIsolatedVertices[b] with
        | none => simp [hc'] at hmem_e
        | some c' =>
          simp only [hc', Option.elim_some, List.mem_singleton] at hmem_e
          subst hmem_e
          rcases hpair with h1 | h1
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            exact Option.some.inj (hc'.symm.trans hc)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            rw [G.colorOpt_symm] at hc'
            exact Option.some.inj (hc'.symm.trans hc)
    | none =>
      apply colorOpt_eq_none_of_forall
      intro e he
      simp only [removeIsolated, List.mem_flatMap, List.mem_range] at he
      obtain ⟨a, ha, b, hb, hmem_e⟩ := he
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hmem_e
      cases hc' : G.colorOpt G.toOrderedGraph.nonIsolatedVertices[a]
          G.toOrderedGraph.nonIsolatedVertices[b] with
      | none => simp [hc'] at hmem_e
      | some c' =>
        simp only [hc', Option.elim_some, List.mem_singleton] at hmem_e
        subst hmem_e
        constructor <;> intro h1 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        · simp [hc] at hc'
        · rw [G.colorOpt_symm, hc] at hc'; cases hc'

/-- Adjacency in `G.removeIsolated` agrees with `G` on non-isolated vertices. -/
theorem ColoredOrderedGraph.removeIsolated_toSimpleGraph_adj (G : ColoredOrderedGraph)
    (i j : Fin G.removeIsolated.numVertices) :
    G.removeIsolated.toSimpleGraph.Adj i j ↔
      G.toSimpleGraph.Adj
        ⟨G.toOrderedGraph.nonIsolatedVertices[i.val],
          (OrderedGraph.mem_nonIsolatedVertices_iff.mp (List.getElem_mem i.isLt)).1⟩
        ⟨G.toOrderedGraph.nonIsolatedVertices[j.val],
          (OrderedGraph.mem_nonIsolatedVertices_iff.mp (List.getElem_mem j.isLt)).1⟩ := by
  rw [← G.removeIsolated.colorOpt_isSome_iff, G.removeIsolated_colorOpt, ← G.colorOpt_isSome_iff]

/-- Canonical colored ordered subgraph embedding `G.removeIsolated ↪ₒ G`. -/
@[expose]
def ColoredOrderedGraph.removeIsolatedEmb (G : ColoredOrderedGraph) :
    ColoredOrderedSubgraphEmb G.removeIsolated G where
  toFun i := ⟨G.toOrderedGraph.nonIsolatedVertices[i.val],
    (OrderedGraph.mem_nonIsolatedVertices_iff.mp (List.getElem_mem i.isLt)).1⟩
  strictMono' a b hab :=
    List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter _) a.val b.val a.isLt b.isLt hab
  map_color' := fun {i j c} hc => by rwa [← G.removeIsolated_colorOpt i j]

/-- When `G.removeIsolated` is nonempty, `G → H` iff `G.removeIsolated → H` as colored graphs. -/
theorem ColoredOrderedGraph.hasColoredOrderedHom_removeIsolated_iff {G H : ColoredOrderedGraph}
    (hpos : 0 < G.removeIsolated.numVertices) :
    HasColoredOrderedHom G H ↔ HasColoredOrderedHom G.removeIsolated H := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.comp G.removeIsolatedEmb.toColoredOrderedHom⟩
  · rintro ⟨f₁⟩
    let vs := G.toOrderedGraph.nonIsolatedVertices
    have hsorted : vs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    let cnt : Fin G.numVertices → ℕ := fun u =>
      ((List.range vs.length).filter fun i => decide (vs.getD i 0 ≤ u.val)).length
    have hcnt_le : ∀ u : Fin G.numVertices, cnt u ≤ vs.length := fun u => by
      simpa [cnt] using (List.length_filter_le _ (List.range vs.length)).trans (by simp)
    have hcnt_mono : Monotone cnt := by
      intro u v huv
      apply list_filter_length_le_of_imp
      intro i _ h
      simp only [decide_eq_true_eq] at h ⊢
      exact le_trans h huv
    let idxFun : Fin G.numVertices → Fin vs.length := fun u =>
      if h0 : cnt u = 0 then ⟨0, hpos⟩ else ⟨cnt u - 1, by have := hcnt_le u; omega⟩
    have hidx_mono : Monotone idxFun := by
      intro u v huv
      have h := hcnt_mono huv
      simp only [idxFun, Fin.le_iff_val_le_val]
      split_ifs <;> dsimp <;> omega
    have hidx_eq : ∀ k : Fin vs.length,
        idxFun ⟨vs[k.val], (OrderedGraph.mem_nonIsolatedVertices_iff.mp
          (List.getElem_mem k.isLt)).1⟩ = k := by
      intro k
      have hfilt : (List.range vs.length).filter (fun i => decide (vs.getD i 0 ≤ vs[k.val])) =
          List.range (k.val + 1) := by
        apply list_eq_of_perm_of_pairwise_lt
        · rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range]
          intro i
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨hi, hle⟩
            rw [List.getD_eq_getElem _ _ hi] at hle
            by_contra hge
            have hlt : k.val < i := by omega
            have := List.pairwise_iff_getElem.mp hsorted k.val i k.isLt hi hlt
            omega
          · intro hi
            have hi' : i < vs.length := by omega
            refine ⟨hi', ?_⟩
            rw [List.getD_eq_getElem _ _ hi']
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hsorted i k.val hi' k.isLt hlt)
        · exact List.pairwise_lt_range.filter _
        · exact List.pairwise_lt_range
      have hcnt_k : cnt ⟨vs[k.val], (OrderedGraph.mem_nonIsolatedVertices_iff.mp
          (List.getElem_mem k.isLt)).1⟩ = k.val + 1 := by
        change ((List.range vs.length).filter fun i => decide (vs.getD i 0 ≤ vs[k.val])).length =
          k.val + 1
        rw [hfilt, List.length_range]
      simp [idxFun, hcnt_k]
    refine ⟨⟨fun u => f₁ (idxFun u), fun u v h => f₁.monotone' (hidx_mono h),
      fun {u v c} hc => ?_⟩⟩
    have huv : G.toSimpleGraph.Adj u v := (G.colorOpt_isSome_iff u v).mp (by rw [hc]; rfl)
    have hu_mem : u.val ∈ vs := OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨u.isLt, v, huv⟩
    have hv_mem : v.val ∈ vs := OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨v.isLt, u, huv.symm⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hu_mem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hv_mem
    have hu' : u = ⟨vs[i], (OrderedGraph.mem_nonIsolatedVertices_iff.mp (List.getElem_mem hi)).1⟩ :=
      Fin.ext hi_eq.symm
    have hv' : v = ⟨vs[j], (OrderedGraph.mem_nonIsolatedVertices_iff.mp (List.getElem_mem hj)).1⟩ :=
      Fin.ext hj_eq.symm
    rw [hu', hv', hidx_eq ⟨i, hi⟩, hidx_eq ⟨j, hj⟩]
    exact f₁.map_color' (by
      rw [G.removeIsolated_colorOpt ⟨i, hi⟩ ⟨j, hj⟩]
      dsimp only
      rwa [hi_eq, hj_eq])

/-- Check that `eqv` is independent on `G` and every `eqv`-class has uniform incident edge color. -/
@[expose]
def coloredEqvValid (G : ColoredOrderedGraph) (eqv : List Bool) : Bool :=
  let n := G.numVertices
  eqvIsIndependent G.toOrderedGraph eqv &&
    (List.range n).all fun u => (List.range n).all fun a =>
      (List.range n).all fun v => (List.range n).all fun b =>
        !eqvGet n eqv u a ||
          (G.colorOpt u v).elim true fun c₁ =>
            (G.colorOpt a b).elim true fun c₂ => decide (c₁ = c₂)

/-- Characterization of `coloredEqvValid G eqv = true`. -/
theorem coloredEqvValid_eq_true_iff (G : ColoredOrderedGraph) (eqv : List Bool) :
    coloredEqvValid G eqv = true ↔
      eqvIsIndependent G.toOrderedGraph eqv = true ∧
      ∀ u a v b : Fin G.numVertices, ∀ c₁ c₂ : ℕ,
        eqvGet G.numVertices eqv u.val a.val = true →
        G.colorOpt u.val v.val = some c₁ → G.colorOpt a.val b.val = some c₂ → c₁ = c₂ := by
  simp only [coloredEqvValid, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  refine and_congr_right fun _ => ?_
  constructor
  · intro h u a v b c₁ c₂ heq hc1 hc2
    have h' := h u.val u.isLt a.val a.isLt v.val v.isLt b.val b.isLt
    simp only [heq, Bool.true_eq_false, false_or, hc1, hc2, Option.elim_some,
      decide_eq_true_eq] at h'
    exact h'
  · intro h u hu a ha v hv b hb
    by_cases heq : eqvGet G.numVertices eqv u a = true
    · right
      cases hc1 : G.colorOpt u v with
      | none => simp
      | some c₁ =>
        cases hc2 : G.colorOpt a b with
        | none => simp
        | some c₂ =>
          simp only [Option.elim_some, decide_eq_true_eq]
          exact h ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ ⟨b, hb⟩ c₁ c₂ heq hc1 hc2
    · left; exact Bool.eq_false_iff.mpr heq

/-- Quotient of a `ColoredOrderedGraph` by an interval equivalence relation `eqv`. -/
@[expose]
def coloredQuotientGraph (G : ColoredOrderedGraph) (eqv : List Bool) : ColoredOrderedGraph :=
  let reps := eqvReps G.numVertices eqv
  ⟨reps.length, (List.range reps.length).flatMap fun i =>
    (List.range reps.length).flatMap fun j =>
      if i == j then [] else
        (List.range G.numVertices).flatMap fun u =>
          (List.range G.numVertices).flatMap fun v =>
            if eqvGet G.numVertices eqv u (reps.getD i 0) &&
                eqvGet G.numVertices eqv v (reps.getD j 0) then
              (G.colorOpt u v).elim [] fun c => [((i, j), c)]
            else []⟩

/-- Edge-color characterization of `coloredQuotientGraph G eqv`. -/
theorem coloredQuotientGraph_colorOpt_iff {G : ColoredOrderedGraph} {eqv : List Bool}
    (heqv : IsIntervalEqv G.numVertices eqv) (hvalid : coloredEqvValid G eqv = true)
    (i j : Fin (coloredQuotientGraph G eqv).numVertices) (c : ℕ) :
    (coloredQuotientGraph G eqv).colorOpt i.val j.val = some c ↔
      i ≠ j ∧ ∃ u v : Fin G.numVertices,
        repOf heqv u = i ∧ repOf heqv v = j ∧ G.colorOpt u.val v.val = some c := by
  have hcol := (coloredEqvValid_eq_true_iff G eqv).mp hvalid |>.2
  constructor
  · intro h
    have hne : i ≠ j := by
      intro heq; subst heq; rw [ColoredOrderedGraph.colorOpt_self] at h; cases h
    have hne' : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
    rw [ColoredOrderedGraph.colorOpt_of_lt i.isLt j.isLt hne', Option.map_eq_some_iff] at h
    obtain ⟨e, he_find, he_snd⟩ := h
    have he_mem := List.mem_of_find?_eq_some he_find
    have he_p := List.find?_some he_find
    simp only [Bool.or_eq_true, decide_eq_true_eq] at he_p
    simp only [coloredQuotientGraph, List.mem_flatMap, List.mem_range] at he_mem
    obtain ⟨a, ha, b, hb, hmem_ab⟩ := he_mem
    by_cases hab : (a == b) = true
    · simp [hab] at hmem_ab
    · have hab' : (a == b) = false := Bool.eq_false_iff.mpr hab
      simp only [hab', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range] at hmem_ab
      obtain ⟨u, hu, v, hv, hmem_uv⟩ := hmem_ab
      by_cases hcond : (eqvGet G.numVertices eqv u ((eqvReps G.numVertices eqv).getD a 0) &&
          eqvGet G.numVertices eqv v ((eqvReps G.numVertices eqv).getD b 0)) = true
      · simp only [hcond, ↓reduceIte] at hmem_uv
        cases hc' : G.colorOpt u v with
        | none => simp [hc'] at hmem_uv
        | some c' =>
          simp only [hc', Option.elim_some, List.mem_singleton] at hmem_uv
          subst hmem_uv
          dsimp at he_snd; subst he_snd
          simp only [Bool.and_eq_true] at hcond
          rw [List.getD_eq_getElem _ _ ha] at hcond
          rw [List.getD_eq_getElem _ _ hb] at hcond
          rcases he_p with h1 | h1
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            exact ⟨hne, ⟨u, hu⟩, ⟨v, hv⟩, repOf_eq_of_eqv heqv _ hcond.1,
              repOf_eq_of_eqv heqv _ hcond.2, hc'⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            exact ⟨hne, ⟨v, hv⟩, ⟨u, hu⟩, repOf_eq_of_eqv heqv _ hcond.2,
              repOf_eq_of_eqv heqv _ hcond.1, (G.colorOpt_symm v u).trans hc'⟩
      · have hcond' := Bool.eq_false_iff.mpr hcond
        rw [hcond'] at hmem_uv
        simp at hmem_uv
  · rintro ⟨hne, u, v, hu, hv, hc⟩
    apply colorOpt_eq_some_of_mem_of_unique hne
    · refine ⟨((i.val, j.val), c), ?_, Or.inl rfl, rfl⟩
      simp only [coloredQuotientGraph, List.mem_flatMap, List.mem_range]
      have hne_b : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (Fin.ext h))
      refine ⟨i.val, i.isLt, j.val, j.isLt, ?_⟩
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
      refine ⟨u.val, u.isLt, v.val, v.isLt, ?_⟩
      have h1 : eqvGet G.numVertices eqv u.val ((eqvReps G.numVertices eqv).getD i.val 0) =
        true := by
        rw [List.getD_eq_getElem _ _ i.isLt, ← hu]; exact repOf_eqv heqv u
      have h2 : eqvGet G.numVertices eqv v.val ((eqvReps G.numVertices eqv).getD j.val 0) =
        true := by
        rw [List.getD_eq_getElem _ _ j.isLt, ← hv]; exact repOf_eqv heqv v
      rw [h1, h2, hc]
      simp
    · intro e he hpair
      simp only [coloredQuotientGraph, List.mem_flatMap, List.mem_range] at he
      obtain ⟨a, ha, b, hb, hmem_ab⟩ := he
      by_cases hab : (a == b) = true
      · simp [hab] at hmem_ab
      · have hab' : (a == b) = false := Bool.eq_false_iff.mpr hab
        simp only [hab', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_range] at hmem_ab
        obtain ⟨u', hu', v', hv', hmem_uv⟩ := hmem_ab
        by_cases hcond : (eqvGet G.numVertices eqv u' ((eqvReps G.numVertices eqv).getD a 0) &&
            eqvGet G.numVertices eqv v' ((eqvReps G.numVertices eqv).getD b 0)) = true
        · simp only [hcond, ↓reduceIte] at hmem_uv
          cases hc' : G.colorOpt u' v' with
          | none => simp [hc'] at hmem_uv
          | some c' =>
            simp only [hc', Option.elim_some, List.mem_singleton] at hmem_uv
            subst hmem_uv
            simp only [Bool.and_eq_true] at hcond
            rw [List.getD_eq_getElem _ _ ha] at hcond
            rw [List.getD_eq_getElem _ _ hb] at hcond
            rcases hpair with h1 | h1
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              have hru : repOf heqv ⟨u', hu'⟩ = repOf heqv u :=
                (repOf_eq_of_eqv heqv _ hcond.1).trans hu.symm
              exact hcol ⟨u', hu'⟩ u ⟨v', hv'⟩ v c' c ((repOf_eq_iff heqv _ _).mp hru) hc' hc
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              have hrv : repOf heqv ⟨v', hv'⟩ = repOf heqv u :=
                (repOf_eq_of_eqv heqv _ hcond.2).trans hu.symm
              exact hcol ⟨v', hv'⟩ u ⟨u', hu'⟩ v c' c ((repOf_eq_iff heqv _ _).mp hrv)
                ((G.colorOpt_symm v' u').trans hc') hc
        · have hcond' := Bool.eq_false_iff.mpr hcond
          rw [hcond'] at hmem_uv
          simp at hmem_uv

/-- Adjacency of `coloredQuotientGraph G eqv` agrees with `quotientGraph G.toOrderedGraph eqv`. -/
theorem coloredQuotientGraph_adj_iff {G : ColoredOrderedGraph} {eqv : List Bool}
    (heqv : IsIntervalEqv G.numVertices eqv) (hvalid : coloredEqvValid G eqv = true)
    (i j : Fin (coloredQuotientGraph G eqv).numVertices) :
    (coloredQuotientGraph G eqv).toSimpleGraph.Adj i j ↔
      i ≠ j ∧ ∃ u v : Fin G.numVertices,
        repOf heqv u = i ∧ repOf heqv v = j ∧ G.toSimpleGraph.Adj u v := by
  rw [← (coloredQuotientGraph G eqv).colorOpt_isSome_iff, Option.isSome_iff_exists]
  simp only [coloredQuotientGraph_colorOpt_iff heqv hvalid]
  constructor
  · rintro ⟨c, hne, u, v, hu, hv, hc⟩
    exact ⟨hne, u, v, hu, hv, (G.colorOpt_isSome_iff u v).mp (by rw [hc]; rfl)⟩
  · rintro ⟨hne, u, v, hu, hv, huv⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((G.colorOpt_isSome_iff u v).mpr huv)
    exact ⟨c, hne, u, v, hu, hv, hc⟩

/-- Canonical surjective colored ordered homomorphism `G → coloredQuotientGraph G eqv`. -/
@[expose]
noncomputable def coloredQuotientHom {G : ColoredOrderedGraph} {eqv : List Bool}
    (heqv : IsIntervalEqv G.numVertices eqv) (hvalid : coloredEqvValid G eqv = true) :
    ColoredOrderedHom G (coloredQuotientGraph G eqv) where
  toFun := repOf heqv
  monotone' := repOf_monotone heqv
  map_color' := by
    intro u v c hc
    have hind := (coloredEqvValid_eq_true_iff G eqv).mp hvalid |>.1
    have huv := (G.colorOpt_isSome_iff u v).mp (by rw [hc]; rfl)
    have hneq : repOf heqv u ≠ repOf heqv v := fun heq => by
      have hfalse := (eqvIsIndependent_eq_true_iff G.toOrderedGraph eqv).mp hind u v huv
      have htrue := (repOf_eq_iff heqv u v).mp heq
      change eqvGet G.toOrderedGraph.numVertices eqv u.val v.val = true at htrue
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    exact (coloredQuotientGraph_colorOpt_iff heqv hvalid _ _ c).mpr ⟨hneq, u, v, rfl, rfl, hc⟩

/-- Universal factoring for colored ordered homomorphisms. -/
@[expose]
def coloredQuotientFactor {G H : ColoredOrderedGraph} {eqv : List Bool}
    (heqv : IsIntervalEqv G.numVertices eqv) (hvalid : coloredEqvValid G eqv = true)
    (f : ColoredOrderedHom G H)
    (hker : ∀ u v : Fin G.numVertices, eqvGet G.numVertices eqv u.val v.val = true → f u = f v) :
    ColoredOrderedHom (coloredQuotientGraph G eqv) H where
  toFun i := f ⟨(eqvReps G.numVertices eqv)[i.val], lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  monotone' i j hij := by
    apply f.monotone'
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp (pairwise_lt_eqvReps G.numVertices eqv)
        i.val j.val i.isLt j.isLt hlt)
  map_color' := by
    intro i j c hc
    obtain ⟨_, u, v, rfl, rfl, hcu⟩ := (coloredQuotientGraph_colorOpt_iff heqv hvalid i j c).mp hc
    have hu := (hker u ⟨(eqvReps G.numVertices eqv)[(repOf heqv u).val],
      lt_of_mem_eqvReps (List.getElem_mem (repOf heqv u).isLt)⟩ (repOf_eqv heqv u)).symm
    have hv := (hker v ⟨(eqvReps G.numVertices eqv)[(repOf heqv v).val],
      lt_of_mem_eqvReps (List.getElem_mem (repOf heqv v).isLt)⟩ (repOf_eqv heqv v)).symm
    rw [hu, hv]
    exact f.map_color' hcu

/-! ### Polynomial-time certificates for `ColoredMatchingCore` -/

/-- `ColoredOrderedGraph.removeIsolated` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_coloredRemoveIsolated :
    ComputableInPolyTime ColoredOrderedGraph.removeIsolated
      encColoredOrderedGraph encColoredOrderedGraph := by
  unfold ColoredOrderedGraph.removeIsolated
  have hpair : ComputableInPolyTime
      (fun G : ColoredOrderedGraph => (G, G.toOrderedGraph.nonIsolatedVertices))
      encColoredOrderedGraph (encPair encColoredOrderedGraph (encList encUnary)) :=
    id'.prod (computableInPolyTime_nonIsolatedVertices.comp
      ColoredOrderedGraph.computableInPolyTime_toOrderedGraph)
  have hbuild : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List ℕ =>
        (⟨p.2.length, (List.range p.2.length).flatMap fun i =>
          (List.range p.2.length).flatMap fun j =>
            (p.1.colorOpt (p.2.getD i 0) (p.2.getD j 0)).elim [] fun c =>
              [((i, j), c)]⟩ : ColoredOrderedGraph))
      (encPair encColoredOrderedGraph (encList encUnary)) encColoredOrderedGraph := by
    have hnum : ComputableInPolyTime (fun p : ColoredOrderedGraph × List ℕ => p.2.length)
        (encPair encColoredOrderedGraph (encList encUnary)) encUnary := by fun_prop
    have hedges : ComputableInPolyTime
        (fun p : ColoredOrderedGraph × List ℕ => (List.range p.2.length).flatMap fun i =>
          (List.range p.2.length).flatMap fun j =>
            (p.1.colorOpt (p.2.getD i 0) (p.2.getD j 0)).elim [] fun c => [((i, j), c)])
        (encPair encColoredOrderedGraph (encList encUnary))
        (encList (encPair (encPair encNat encNat) encNat)) := by
      refine flatMapWithInput (by fun_prop) (flatMapWithInput (by fun_prop)
        (optionElimWithInput
          (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
            (by fun_prop) (by fun_prop) (by fun_prop))
          (const []) ?_))
      exact (((unary_to_binary.comp (by fun_prop)).prod
        (unary_to_binary.comp (by fun_prop))).prod (snd _ _)).cons' (const [])
    exact encColoredOrderedGraph_mk_polyTime hnum hedges
  exact hbuild.comp hpair

/-- `coloredEqvValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_coloredEqvValid :
    ComputableInPolyTime (fun p : ColoredOrderedGraph × List Bool => coloredEqvValid p.1 p.2)
      (encPair encColoredOrderedGraph encBits) encBool := by
  unfold coloredEqvValid
  have hind : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool => eqvIsIndependent p.1.toOrderedGraph p.2)
      (encPair encColoredOrderedGraph encBits) encBool :=
    computableInPolyTime_eqvIsIndependent.comp
      ((ColoredOrderedGraph.computableInPolyTime_toOrderedGraph.comp (fst _ _)).prod (snd _ _))
  have hcol : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool =>
        (List.range p.1.numVertices).all fun u => (List.range p.1.numVertices).all fun a =>
          (List.range p.1.numVertices).all fun v => (List.range p.1.numVertices).all fun b =>
            !eqvGet p.1.numVertices p.2 u a ||
              (p.1.colorOpt u v).elim true fun c₁ =>
                (p.1.colorOpt a b).elim true fun c₂ => decide (c₁ = c₂))
      (encPair encColoredOrderedGraph encBits) encBool := by
    refine allWithInput (by fun_prop) (allWithInput (by fun_prop)
      (allWithInput (by fun_prop) (allWithInput (by fun_prop)
        (bool_or'
          (bool_not.comp (computableInPolyTime_eqvGet_comp
            (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
          (optionElimWithInput
            (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
              (by fun_prop) (by fun_prop) (by fun_prop))
            (const true)
            (optionElimWithInput
              (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
                (by fun_prop) (by fun_prop) (by fun_prop))
              (const true)
              ((((snd _ _).comp (fst _ _)).beq (snd _ _)).of_enc_eq
                fun _ => by simp [beq_eq_decide])))))))
  exact bool_and' hind hcol

/-- `coloredQuotientGraph` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_coloredQuotientGraph :
    ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool => coloredQuotientGraph p.1 p.2)
      (encPair encColoredOrderedGraph encBits) encColoredOrderedGraph := by
  unfold coloredQuotientGraph
  have hpair : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool => (p, eqvReps p.1.numVertices p.2))
      (encPair encColoredOrderedGraph encBits)
      (encPair (encPair encColoredOrderedGraph encBits) (encList encUnary)) :=
    id'.prod (computableInPolyTime_eqvReps.comp
      ((encColoredOrderedGraph_numVertices_polyTime (fst _ _)).prod (snd _ _)))
  have hbuild : ComputableInPolyTime
      (fun q : (ColoredOrderedGraph × List Bool) × List ℕ =>
        (⟨q.2.length, (List.range q.2.length).flatMap fun i =>
          (List.range q.2.length).flatMap fun j =>
            if i == j then [] else
              (List.range q.1.1.numVertices).flatMap fun u =>
                (List.range q.1.1.numVertices).flatMap fun v =>
                  if eqvGet q.1.1.numVertices q.1.2 u (q.2.getD i 0) &&
                      eqvGet q.1.1.numVertices q.1.2 v (q.2.getD j 0) then
                    (q.1.1.colorOpt u v).elim [] fun c => [((i, j), c)]
                  else []⟩ : ColoredOrderedGraph))
      (encPair (encPair encColoredOrderedGraph encBits) (encList encUnary))
      encColoredOrderedGraph := by
    refine encColoredOrderedGraph_mk_polyTime (by fun_prop) ?_
    refine flatMapWithInput (by fun_prop) (flatMapWithInput (by fun_prop)
      ((unary_beq (by fun_prop) (by fun_prop)).ite (const [])
        (flatMapWithInput (by fun_prop) (flatMapWithInput (by fun_prop)
          ((bool_and'
            (computableInPolyTime_eqvGet_comp
              (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
            (computableInPolyTime_eqvGet_comp
              (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))).ite
            (optionElimWithInput
              (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
                (by fun_prop) (by fun_prop) (by fun_prop))
              (const []) ?_)
            (const []))))))
    exact (((unary_to_binary.comp (by fun_prop)).prod
      (unary_to_binary.comp (by fun_prop))).prod (snd _ _)).cons' (const [])
  exact hbuild.comp hpair

end Papers.arxiv_2511_23093
