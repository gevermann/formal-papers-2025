module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek, "From Dynamic
   Programs to Greedy Algorithms", arXiv:2508.00776, https://arxiv.org/abs/2508.00776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2508_00776.ShortestPaths

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4.2: From Bellman Equations to Dijkstra's Greedy Algorithm

This file formalizes Section 4.2 (`sec:sssp:greed`) of Dieter van Melkebeek, *From Dynamic
Programs to Greedy Algorithms* (`arXiv:2508.00776`,
`main.tex`, lines 457–496):

- Recursive Bellman expansion `bellmanExpand` starting from a settled vertex set $T \ni s$
  (`main.tex:473-477`) and its invariance `bellmanExpand_eq_dist`.
- Exact decomposition of level $k \ge 1$ into Type (a), Type (b), and Type (c) terms
  (`bellmanExpand_eq_inf_abc`, `main.tex:478-483`).
- Pigeonhole non-simplicity of Type (c) paths of length $k \ge |V| - 1$ inside $\overline{T}$
  (`typeC_not_simple`, `main.tex:487`), elimination of Type (c) terms under nonnegative edge
  lengths (`dist_eq_inf_typeAB`, `main.tex:487`), and domination of Type (b) terms by Type (a)
  terms (`typeB_ge_typeA`, `main.tex:486`).
- Equation `\eqref{eq:sssp:greedy}` (`dijkstra_min_cut_eq`, `dijkstra_greedy_step`,
  `main.tex:489-493`) and equivalence with the priority-queue key $\lambda(v)$
  (`iInf_pqKey_eq_iInf_dist`, `main.tex:495`).
- Full iterative Dijkstra algorithm (`dijkstra`) computing exact distances `d(s, t)` and a
  prefix-consistent predecessor tree yielding simple shortest paths (`dijkstra_dist_eq`,
  `dijkstra_pred_spec`, `dijkstraWalk_spec`, `dijkstraWalk_prefix_consistent`,
  `main.tex:444-446, 462-495`), plus non-degenerate witnesses for both nonnegative and negative
  edge-length digraphs.
-/

public section

namespace Papers.arxiv_2508_00776

universe u

/-! ### Order isomorphism `x ↦ x + c` on `EReal` -/

private noncomputable def addCoeOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + (c : EReal)
  invFun x := x + ((-c : ℝ) : EReal)
  left_inv x := by
    induction x using EReal.rec with
    | bot => simp
    | top => simp
    | coe r =>
      dsimp only
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1; linarith
  right_inv x := by
    induction x using EReal.rec with
    | bot => simp
    | top => simp
    | coe r =>
      dsimp only
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1; linarith
  map_rel_iff' {a b} := by
    constructor
    · intro h
      change a + (c : EReal) ≤ b + (c : EReal) at h
      have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
      have ha : a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
        induction a using EReal.rec with
        | bot => simp
        | top => simp
        | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; linarith
      have hb : b + (c : EReal) + ((-c : ℝ) : EReal) = b := by
        induction b using EReal.rec with
        | bot => simp
        | top => simp
        | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; linarith
      rwa [ha, hb] at h'
    · intro h
      exact add_le_add h (le_refl (c : EReal))

private theorem sInf_add_coe (S : Set EReal) (c : ℝ) :
    sInf S + (c : EReal) = sInf ((fun x ↦ x + (c : EReal)) '' S) := by
  rw [sInf_image]
  exact (addCoeOrderIso c).map_sInf S

private theorem inf_add_coe (a b : EReal) (c : ℝ) :
    (a ⊓ b) + (c : EReal) = (a + (c : EReal)) ⊓ (b + (c : EReal)) :=
  (addCoeOrderIso c).map_inf a b

/-! ### Recursive Bellman expansion and Type (a)/(b)/(c) decomposition (`main.tex:473-488`) -/

/-- Level-`k` recursive Bellman expansion from `main.tex:473-477`: at level 0 each vertex `t`
holds `d(s, t)`, and each next level rewrites `d(s, v)` for `v ∉ T` via the Bellman equation
`\eqref{eq:sssp:bellman:d}` while leaving `u ∈ T` unexpanded. -/
noncomputable def bellmanExpand {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    (s : V) (T : Set V) : ℕ → V → EReal
  | 0, t => dist G ℓ s t
  | k + 1, t => by
    classical
    exact if t ∈ T then dist G ℓ s t
      else ⨅ (u : V) (_ : G.Adj u t), bellmanExpand G ℓ s T k u + (ℓ u t : EReal)

/-- Every level of `bellmanExpand` preserves the exact distances `d(s, t)` (`main.tex:475-477`). -/
theorem bellmanExpand_eq_dist {V : Type u} [Finite V] (G : Digraph V) (ℓ : V → V → ℝ)
    {s : V} {T : Set V} (hs : s ∈ T) (k : ℕ) (t : V) :
    bellmanExpand G ℓ s T k t = dist G ℓ s t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    classical
    unfold bellmanExpand
    split_ifs with ht
    · rfl
    · have hts : t ≠ s := fun h ↦ ht (h ▸ hs)
      simp_rw [ih]
      exact (dist_bellman G ℓ hts).symm

/-- Type (a) expansion terms (`main.tex:480`): `d(s, u) + ℓ(u, t)` for `u ∈ T` with `(u, t) ∈ E`. -/
def typeATerms {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ) (s : V) (T : Set V) (t : V) :
    Set EReal :=
  {x | ∃ u ∈ T, G.Adj u t ∧ x = dist G ℓ s u + (ℓ u t : EReal)}

/-- Type (b) expansion terms at level `k` (`main.tex:481`): `d(s, u) + ℓ(u, v) + ℓ(P)` for
`u ∈ T`, `v ∉ T`, `(u, v) ∈ E`, and a nontrivial walk `P : v ⇝ t` inside `Tᶜ` of length at
most `k - 1`. -/
def typeBTerms {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ) (s : V) (T : Set V)
    (k : ℕ) (t : V) : Set EReal :=
  {x | ∃ (u : V) (_ : u ∈ T) (v : V) (_ : v ∉ T) (_ : G.Adj u v) (P : DigraphWalk G v t),
    1 ≤ P.edgeCount ∧ P.edgeCount ≤ k - 1 ∧ (∀ y ∈ walkVertices P, y ∉ T) ∧
    x = dist G ℓ s u + (ℓ u v : EReal) + (walkLength ℓ P : EReal)}

/-- Type (c) expansion terms at level `k` (`main.tex:482`): `d(s, u) + ℓ(P)` for `u ∉ T` and a
walk `P : u ⇝ t` inside `Tᶜ` containing `k` edges. -/
def typeCTerms {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ) (s : V) (T : Set V)
    (k : ℕ) (t : V) : Set EReal :=
  {x | ∃ (u : V) (_ : u ∉ T) (P : DigraphWalk G u t),
    P.edgeCount = k ∧ (∀ y ∈ walkVertices P, y ∉ T) ∧
    x = dist G ℓ s u + (walkLength ℓ P : EReal)}

/-- Exact algebraic decomposition of `bellmanExpand` at every level `k ≥ 1` (`main.tex:478-483`):
for `t ∉ T`, level `k` equals the infimum of all Type (a), Type (b), and Type (c) terms. -/
theorem bellmanExpand_eq_inf_abc {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    (s : V) (T : Set V) :
    ∀ k : ℕ, 1 ≤ k → ∀ t : V, t ∉ T →
      bellmanExpand G ℓ s T k t =
        sInf (typeATerms G ℓ s T t) ⊓ sInf (typeBTerms G ℓ s T k t) ⊓
          sInf (typeCTerms G ℓ s T k t) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro t ht
    classical
    unfold bellmanExpand
    simp only [ht, ↓reduceIte]
    cases k with
    | zero =>
      -- Level `k = 1`: Type (b) is empty; `u ∈ T` gives Type (a), `u ∉ T` gives Type (c)
      have hb_empty : typeBTerms G ℓ s T 1 t = ∅ := by
        ext x
        simp only [typeBTerms, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, _, _, _, P, h1, h2, _⟩
        omega
      rw [hb_empty, sInf_empty, inf_top_eq]
      apply le_antisymm
      · refine le_inf (le_sInf ?_) (le_sInf ?_)
        · rintro _ ⟨u, huT, hut, rfl⟩
          exact iInf₂_le u hut
        · rintro _ ⟨u, huT, P, hlen, _, rfl⟩
          rcases DigraphWalk.eq_nil_or_snoc P with ⟨_, hnil⟩ | ⟨w, P', hwt, rfl⟩
          · rw [hnil] at hlen
            cases (show u = t by assumption)
            simp at hlen
          · rw [DigraphWalk.edgeCount_snoc] at hlen
            have hP'0 : P'.edgeCount = 0 := by omega
            rcases DigraphWalk.eq_nil_or_snoc P' with ⟨rfl, rfl⟩ | ⟨_, _, _, hsn⟩
            · rw [walkLength_snoc, walkLength_nil, zero_add]
              exact iInf₂_le u hwt
            · rw [hsn, DigraphWalk.edgeCount_snoc] at hP'0; omega
      · refine le_iInf fun u ↦ le_iInf fun hut ↦ ?_
        by_cases huT : u ∈ T
        · exact inf_le_of_left_le (sInf_le ⟨u, huT, hut, rfl⟩)
        · refine inf_le_of_right_le (sInf_le ⟨u, huT, DigraphWalk.single hut,
            DigraphWalk.edgeCount_single hut, ?_, ?_⟩)
          · intro y hy
            rw [walkVertices_single] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl <;> assumption
          · rw [walkLength_single]; rfl
    | succ m =>
      -- Level `m + 2`: expand via IH on `k = m + 1 ≥ 1`
      have hih := ih (Nat.succ_le_succ (Nat.zero_le m))
      apply le_antisymm
      · refine le_inf (le_inf (le_sInf ?_) (le_sInf ?_)) (le_sInf ?_)
        · -- Type (a)
          rintro _ ⟨u, huT, hut, rfl⟩
          have h1 : (⨅ (v : V) (_ : G.Adj v t),
              bellmanExpand G ℓ s T (m + 1) v + (ℓ v t : EReal)) ≤
              bellmanExpand G ℓ s T (m + 1) u + (ℓ u t : EReal) := iInf₂_le u hut
          have hu_eq : bellmanExpand G ℓ s T (m + 1) u = dist G ℓ s u := by
            unfold bellmanExpand; simp only [huT, ↓reduceIte]
          rwa [hu_eq] at h1
        · -- Type (b) of length `1 ≤ P.edgeCount ≤ m + 1`
          rintro _ ⟨u, huT, v, hvT, huv, P, h1, h2, hPout, rfl⟩
          rcases DigraphWalk.eq_nil_or_snoc P with ⟨rfl, rfl⟩ | ⟨w, P', hwt, rfl⟩
          · simp at h1
          · have hw_out : w ∉ T := hPout w (by
              rw [walkVertices_snoc, List.concat_eq_append]
              exact List.mem_append_left _ (end_mem_walkVertices P'))
            have hP'_out : ∀ y ∈ walkVertices P', y ∉ T := fun y hy ↦ hPout y (by
              rw [walkVertices_snoc, List.concat_eq_append]
              exact List.mem_append_left _ hy)
            have hstep : (⨅ (x : V) (_ : G.Adj x t),
                bellmanExpand G ℓ s T (m + 1) x + (ℓ x t : EReal)) ≤
                bellmanExpand G ℓ s T (m + 1) w + (ℓ w t : EReal) := iInf₂_le w hwt
            refine le_trans hstep ?_
            rw [hih w hw_out, walkLength_snoc, EReal.coe_add, ← add_assoc]
            refine add_le_add ?_ (le_refl _)
            by_cases hP'0 : P'.edgeCount = 0
            · rcases DigraphWalk.eq_nil_or_snoc P' with ⟨rfl, rfl⟩ | ⟨_, _, _, hsn⟩
              · rw [walkLength_nil, EReal.coe_zero, add_zero]
                exact inf_le_of_left_le (inf_le_of_left_le (sInf_le ⟨u, huT, huv, rfl⟩))
              · rw [hsn, DigraphWalk.edgeCount_snoc] at hP'0; omega
            · refine inf_le_of_left_le (inf_le_of_right_le
                (sInf_le ⟨u, huT, v, hvT, huv, P', by omega, by
                  rw [DigraphWalk.edgeCount_snoc] at h2; omega, hP'_out, rfl⟩))
        · -- Type (c) of length `m + 2`
          rintro _ ⟨u, huT, P, hlen, hPout, rfl⟩
          rcases DigraphWalk.eq_nil_or_snoc P with ⟨rfl, rfl⟩ | ⟨w, P', hwt, rfl⟩
          · simp at hlen
          · have hw_out : w ∉ T := hPout w (by
              rw [walkVertices_snoc, List.concat_eq_append]
              exact List.mem_append_left _ (end_mem_walkVertices P'))
            have hP'_out : ∀ y ∈ walkVertices P', y ∉ T := fun y hy ↦ hPout y (by
              rw [walkVertices_snoc, List.concat_eq_append]
              exact List.mem_append_left _ hy)
            have hstep : (⨅ (x : V) (_ : G.Adj x t),
                bellmanExpand G ℓ s T (m + 1) x + (ℓ x t : EReal)) ≤
                bellmanExpand G ℓ s T (m + 1) w + (ℓ w t : EReal) := iInf₂_le w hwt
            refine le_trans hstep ?_
            rw [hih w hw_out, walkLength_snoc, EReal.coe_add, ← add_assoc]
            refine add_le_add ?_ (le_refl _)
            rw [DigraphWalk.edgeCount_snoc] at hlen
            exact inf_le_of_right_le (sInf_le ⟨u, huT, P', by omega, hP'_out, rfl⟩)
      · -- Reverse direction: show the LHS infimum ≤ `bellmanExpand (m + 1) w + ℓ w t`
        refine le_iInf fun w ↦ le_iInf fun hwt ↦ ?_
        by_cases hwT : w ∈ T
        · have hw_eq : bellmanExpand G ℓ s T (m + 1) w = dist G ℓ s w := by
            unfold bellmanExpand; simp only [hwT, ↓reduceIte]
          rw [hw_eq]
          exact inf_le_of_left_le (inf_le_of_left_le (sInf_le ⟨w, hwT, hwt, rfl⟩))
        · rw [hih w hwT, inf_add_coe, inf_add_coe, sInf_add_coe, sInf_add_coe, sInf_add_coe]
          refine le_inf (le_inf ?_ ?_) ?_
          · -- Type (a) for `w` + `(w, t)` becomes Type (b) of length 1 for `t`
            refine inf_le_of_left_le (inf_le_of_right_le (le_sInf ?_))
            rintro _ ⟨_, ⟨u, huT, huw, rfl⟩, rfl⟩
            refine sInf_le ⟨u, huT, w, hwT, huw, DigraphWalk.single hwt,
              by simp, by simp, ?_, ?_⟩
            · intro y hy
              rw [walkVertices_single] at hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> assumption
            · rw [walkLength_single]
          · -- Type (b) for `w` + `(w, t)` becomes Type (b) of length `≤ m + 1` for `t`
            refine inf_le_of_left_le (inf_le_of_right_le (le_sInf ?_))
            rintro _ ⟨_, ⟨u, huT, v, hvT, huv, P', h1, h2, hP'out, rfl⟩, rfl⟩
            refine sInf_le ⟨u, huT, v, hvT, huv, P'.snoc hwt, by simp,
              by rw [DigraphWalk.edgeCount_snoc]; omega, ?_, ?_⟩
            · intro y hy
              rw [walkVertices_snoc, List.concat_eq_append, List.mem_append,
                List.mem_singleton] at hy
              rcases hy with hy | rfl
              · exact hP'out y hy
              · exact ht
            · dsimp only
              rw [walkLength_snoc, EReal.coe_add, add_assoc (dist G ℓ s u + (ℓ u v : EReal))]
          · -- Type (c) for `w` + `(w, t)` becomes Type (c) of length `m + 2` for `t`
            refine inf_le_of_right_le (le_sInf ?_)
            rintro _ ⟨_, ⟨u, huT, P', hlen, hP'out, rfl⟩, rfl⟩
            refine sInf_le ⟨u, huT, P'.snoc hwt, by rw [DigraphWalk.edgeCount_snoc]; omega, ?_, ?_⟩
            · intro y hy
              rw [walkVertices_snoc, List.concat_eq_append, List.mem_append,
                List.mem_singleton] at hy
              rcases hy with hy | rfl
              · exact hP'out y hy
              · exact ht
            · dsimp only
              rw [walkLength_snoc, EReal.coe_add, add_assoc]

/-! ### Elimination of Type (c) and domination of Type (b) (`main.tex:484-488`) -/

/-- Pigeonhole on Type (c) paths (`main.tex:487`): if `s ∈ T` and a walk `P` lies entirely in
`Tᶜ` with at least `|V| - 1` edges, then `P` contains a repeated vertex (`¬ IsSimpleWalk P`). -/
theorem typeC_not_simple {V : Type u} [Fintype V] {G : Digraph V} {s : V} {T : Set V}
    (hs : s ∈ T) {u t : V} {P : DigraphWalk G u t}
    (hPout : ∀ y ∈ walkVertices P, y ∉ T) (hlen : Fintype.card V - 1 ≤ P.edgeCount) :
    ¬ IsSimpleWalk P := by
  classical
  let S : Finset V := Finset.univ.erase s
  have hScard : S.card = Fintype.card V - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ s)]
  apply not_isSimpleWalk_of_subset_of_card_le (S := S)
  · intro y hy
    exact Finset.mem_erase.mpr ⟨fun h ↦ hPout y hy (h ▸ hs), Finset.mem_univ y⟩
  · omega

/-- Under nonnegative edge lengths, every Type (b) term for `t ∉ T` is at least a Type (a) term
for some `v ∉ T` (`main.tex:486`). -/
theorem typeB_ge_typeA {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s : V} {T : Set V} {k : ℕ} {t : V}
    {x : EReal} (hx : x ∈ typeBTerms G ℓ s T k t) :
    ∃ v : V, v ∉ T ∧ ∃ y ∈ typeATerms G ℓ s T v, y ≤ x := by
  rcases hx with ⟨u, huT, v, hvT, huv, P, _, _, _, rfl⟩
  refine ⟨v, hvT, dist G ℓ s u + (ℓ u v : EReal), ⟨u, huT, huv, rfl⟩, ?_⟩
  have hP0 : (0 : EReal) ≤ (walkLength ℓ P : EReal) := by
    exact_mod_cast walkLength_nonneg hℓ P
  calc
    dist G ℓ s u + (ℓ u v : EReal)
      = dist G ℓ s u + (ℓ u v : EReal) + 0 := (add_zero _).symm
    _ ≤ dist G ℓ s u + (ℓ u v : EReal) + (walkLength ℓ P : EReal) :=
        add_le_add (le_refl _) hP0

private theorem exists_last_in_T {V : Type u} {G : Digraph V} {s t : V} {T : Set V}
    (hs : s ∈ T) (ht : t ∉ T) (P : DigraphWalk G s t) :
    ∃ (u : V) (_ : u ∈ T) (v : V) (_ : v ∉ T) (huv : G.Adj u v)
      (P₁ : DigraphWalk G s u) (P₂ : DigraphWalk G v t),
      P = (P₁.snoc huv).comp P₂ ∧ ∀ y ∈ walkVertices P₂, y ∉ T := by
  induction P using DigraphWalk.induction with
  | nil => exact absurd hs ht
  | @snoc w x P' hwx ih =>
    by_cases hw : w ∈ T
    · exact ⟨w, hw, x, ht, hwx, P', DigraphWalk.nil x, by simp, fun y hy ↦ by
        rw [walkVertices_nil, List.mem_singleton] at hy; rwa [hy]⟩
    · obtain ⟨u, huT, v, hvT, huv, P₁, P₂, hP'eq, hP₂out⟩ := ih hw
      refine ⟨u, huT, v, hvT, huv, P₁, P₂.snoc hwx, ?_, ?_⟩
      · rw [DigraphWalk.comp_snoc, ← hP'eq]
      · intro y hy
        rw [walkVertices_snoc, List.concat_eq_append, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hP₂out y hy
        · exact ht

/-- Eliminating Type (c) terms (`main.tex:487`): under nonnegative edge lengths, for any
`s ∈ T` and any level `k ≥ |V| - 1`, every `t ∉ T` has `d(s, t)` equal to the infimum of
Type (a) and Type (b) terms alone. -/
theorem dist_eq_inf_typeAB {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s : V} {T : Set V} (hs : s ∈ T)
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) {t : V} (ht : t ∉ T) :
    dist G ℓ s t = sInf (typeATerms G ℓ s T t) ⊓ sInf (typeBTerms G ℓ s T k t) := by
  apply le_antisymm
  · refine le_inf (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨u, _, hut, rfl⟩
      exact dist_le_dist_add_edge G ℓ hut
    · rintro _ ⟨u, _, v, _, huv, P, _, _, _, rfl⟩
      exact le_trans (dist_le_dist_add_walk G ℓ P)
        (add_le_add (dist_le_dist_add_edge G ℓ huv) (le_refl _))
  · by_cases htop : dist G ℓ s t = ⊤
    · rw [htop]; exact le_top
    · have hnb : dist G ℓ s t ≠ ⊥ := dist_ne_bot_of_nonneg hℓ s t
      obtain ⟨P, hPsimp, _, hPlen⟩ := exists_simple_shortestWalk htop hnb
      obtain ⟨u, huT, v, hvT, huv, P₁, P₂, hPeq, hP₂out⟩ := exists_last_in_T hs ht P
      have hP₂_simp : IsSimpleWalk P₂ := isSimpleWalk_of_comp_right (hPeq ▸ hPsimp)
      have hP₂_lt : P₂.edgeCount < Fintype.card V - 1 := by
        by_contra hge
        exact typeC_not_simple hs hP₂out (not_lt.mp hge) hP₂_simp
      have hlen_split : (walkLength ℓ P : EReal) =
          (walkLength ℓ P₁ : EReal) + (ℓ u v : EReal) + (walkLength ℓ P₂ : EReal) := by
        rw [hPeq, walkLength_comp, walkLength_snoc, EReal.coe_add, EReal.coe_add]
      have hdist_u : dist G ℓ s u ≤ (walkLength ℓ P₁ : EReal) := dist_le_walkLength G ℓ P₁
      by_cases hP₂0 : P₂.edgeCount = 0
      · rcases DigraphWalk.eq_nil_or_snoc P₂ with ⟨rfl, rfl⟩ | ⟨_, _, _, hsn⟩
        · have hta : dist G ℓ s u + (ℓ u v : EReal) ∈ typeATerms G ℓ s T v :=
            ⟨u, huT, huv, rfl⟩
          refine inf_le_of_left_le (le_trans (sInf_le hta) ?_)
          rw [← hPlen, hlen_split, walkLength_nil, EReal.coe_zero, add_zero]
          exact add_le_add hdist_u (le_refl _)
        · rw [hsn, DigraphWalk.edgeCount_snoc] at hP₂0; omega
      · have htb : dist G ℓ s u + (ℓ u v : EReal) + (walkLength ℓ P₂ : EReal) ∈
            typeBTerms G ℓ s T k t :=
          ⟨u, huT, v, hvT, huv, P₂, by omega, by omega, hP₂out, rfl⟩
        refine inf_le_of_right_le (le_trans (sInf_le htb) ?_)
        rw [← hPlen, hlen_split]
        exact add_le_add (add_le_add hdist_u (le_refl _)) (le_refl _)

/-! ### Greedy cut equation `\eqref{eq:sssp:greedy}` & priority-queue key (`main.tex:489-495`) -/

/-- Equation `\eqref{eq:sssp:greedy}` (`main.tex:489-493`): under nonnegative edge lengths,
for any `T ⊆ V` with `s ∈ T`, the minimum distance to `Tᶜ` is achieved by a Type (a) cut edge
`(u, v) ∈ E ∩ (T × Tᶜ)`:
`⨅ t ∉ T, d(s, t) = ⨅ u ∈ T, ⨅ v ∉ T, ⨅ (_ : G.Adj u v), (d(s, u) + ℓ(u, v))`. -/
theorem dijkstra_min_cut_eq {V : Type u} [Finite V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s : V} {T : Set V} (hs : s ∈ T) :
    (⨅ (t : V) (_ : t ∉ T), dist G ℓ s t) =
      ⨅ (u : V) (_ : u ∈ T) (v : V) (_ : v ∉ T) (_ : G.Adj u v),
        dist G ℓ s u + (ℓ u v : EReal) := by
  have _ : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun v ↦ le_iInf fun hvT ↦ le_iInf fun huv ↦ ?_
    exact le_trans (iInf₂_le v hvT) (dist_le_dist_add_edge G ℓ huv)
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    rw [dist_eq_inf_typeAB hℓ hs (le_refl (Fintype.card V - 1)) ht]
    refine le_inf (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨u, huT, hut, rfl⟩
      exact iInf₂_le_of_le u huT (iInf₂_le_of_le t ht (iInf_le _ hut))
    · intro x hx
      obtain ⟨v, hvT, y, ⟨u, huT, huv, rfl⟩, hyx⟩ := typeB_ge_typeA hℓ hx
      exact le_trans (iInf₂_le_of_le u huT (iInf₂_le_of_le v hvT (iInf_le _ huv))) hyx

/-- Greedy step of Dijkstra's algorithm (`main.tex:490-493`): if `(u*, v*) ∈ E` with `v* ∉ T`
satisfies `d(s, u*) + ℓ(u*, v*) ≤ d(s, u) + ℓ(u, v)` for all cut edges `(u, v) ∈ E ∩ (T × Tᶜ)`
(in particular when `(u*, v*)` minimizes over `E ∩ (T × Tᶜ)`), then
`d(s, v*) = d(s, u*) + ℓ(u*, v*)`. -/
theorem dijkstra_greedy_step {V : Type u} [Finite V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s : V} {T : Set V} (hs : s ∈ T)
    {uStar vStar : V} (hv : vStar ∉ T) (hedge : G.Adj uStar vStar)
    (hmin : ∀ u ∈ T, ∀ v ∉ T, G.Adj u v →
      dist G ℓ s uStar + (ℓ uStar vStar : EReal) ≤ dist G ℓ s u + (ℓ u v : EReal)) :
    dist G ℓ s vStar = dist G ℓ s uStar + (ℓ uStar vStar : EReal) := by
  apply le_antisymm (dist_le_dist_add_edge G ℓ hedge)
  have hcut : dist G ℓ s uStar + (ℓ uStar vStar : EReal) ≤
      ⨅ (u : V) (_ : u ∈ T) (v : V) (_ : v ∉ T) (_ : G.Adj u v),
        dist G ℓ s u + (ℓ u v : EReal) :=
    le_iInf fun u ↦ le_iInf fun huT ↦ le_iInf fun v ↦ le_iInf fun hvT ↦ le_iInf fun huv ↦
      hmin u huT v hvT huv
  rw [← dijkstra_min_cut_eq hℓ hs] at hcut
  exact le_trans hcut (iInf₂_le vStar hv)

/-- Priority-queue key `λ(v) = inf ({∞} ∪ {d(s, u) + ℓ(u, v) : u ∈ T, (u, v) ∈ E})`
(`main.tex:495`). -/
noncomputable def pqKey {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    (s : V) (T : Set V) (v : V) : EReal :=
  ⨅ (u : V) (_ : u ∈ T) (_ : G.Adj u v), dist G ℓ s u + (ℓ u v : EReal)

/-- Priority-queue extraction equivalence (`main.tex:495`): minimizing $\lambda(v)$ over
$v \in \overline{T}$ equals minimizing $d(s, t)$ over $t \in \overline{T}$. -/
theorem iInf_pqKey_eq_iInf_dist {V : Type u} [Finite V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s : V} {T : Set V} (hs : s ∈ T) :
    (⨅ (v : V) (_ : v ∉ T), pqKey G ℓ s T v) = ⨅ (t : V) (_ : t ∉ T), dist G ℓ s t := by
  rw [dijkstra_min_cut_eq hℓ hs]
  apply le_antisymm
  · refine le_iInf fun u ↦ le_iInf fun huT ↦ le_iInf fun v ↦ le_iInf fun hvT ↦ le_iInf fun huv ↦ ?_
    exact iInf₂_le_of_le v hvT (iInf₂_le_of_le u huT (iInf_le _ huv))
  · refine le_iInf fun v ↦ le_iInf fun hvT ↦ le_iInf fun u ↦ le_iInf fun huT ↦ le_iInf fun huv ↦ ?_
    exact iInf₂_le_of_le u huT (iInf₂_le_of_le v hvT (iInf_le _ huv))

/-! ### Full iterative Dijkstra algorithm and shortest-path tree (`main.tex:446, 462-495`) -/

/-- State/output of Dijkstra's algorithm (`main.tex:467-494`): settled vertex set `settled`,
computed distances `distEst`, predecessor function `pred`, and settlement rank `order`. -/
@[ext]
structure DijkstraResult (V : Type u) where
  /-- Set `T` of vertices whose distances have been finalized. -/
  settled : Finset V
  /-- Computed distance estimates (`d(s, t)` on `settled`, `+∞` elsewhere). -/
  distEst : V → EReal
  /-- Predecessor pointer `p(v)` on the shortest-path tree (`none` for `s` and unreachable `v`). -/
  pred : V → Option V
  /-- Order in which vertices were added to `settled` (`s` gets rank `0`). -/
  order : V → ℕ

/-- One greedy step of Dijkstra's algorithm (`main.tex:490-493`): pick a cut edge
`(u*, v*) ∈ E ∩ (T × Tᶜ)` minimizing `distEst u + ℓ u v` (if any finite one exists), add `v*`
to `settled`, and record `distEst v*` and `pred v* = some u*`. -/
noncomputable def dijkstraStep {V : Type u} [Fintype V] (G : Digraph V) (ℓ : V → V → ℝ)
    (stepNum : ℕ) (st : DijkstraResult V) : DijkstraResult V := by
  classical
  let cutEdges : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun e ↦
      e.1 ∈ st.settled ∧ e.2 ∉ st.settled ∧ G.Adj e.1 e.2 ∧ st.distEst e.1 ≠ ⊤
  exact if h : cutEdges.Nonempty then
    let chosen :=
      (Finset.exists_min_image cutEdges (fun e ↦ st.distEst e.1 + (ℓ e.1 e.2 : EReal)) h).choose
    { settled := insert chosen.2 st.settled
      distEst := Function.update st.distEst chosen.2
        (st.distEst chosen.1 + (ℓ chosen.1 chosen.2 : EReal))
      pred := Function.update st.pred chosen.2 (some chosen.1)
      order := Function.update st.order chosen.2 stepNum }
  else st

/-- Run `k` steps of Dijkstra's algorithm starting from `T = {s}`, `d(s, s) = 0`. -/
noncomputable def dijkstraLoop {V : Type u} [Fintype V] (G : Digraph V) (ℓ : V → V → ℝ)
    (s : V) : ℕ → DijkstraResult V
  | 0 => by
    classical
    exact { settled := {s}
            distEst := fun t ↦ if t = s then 0 else ⊤
            pred := fun _ ↦ none
            order := fun _ ↦ 0 }
  | k + 1 => dijkstraStep G ℓ (k + 1) (dijkstraLoop G ℓ s k)

/-- Full execution of Dijkstra's algorithm on a finite digraph (`|V|` iterations,
`main.tex:471-495`). -/
noncomputable def dijkstra {V : Type u} [Fintype V] (G : Digraph V) (ℓ : V → V → ℝ)
    (s : V) : DijkstraResult V :=
  dijkstraLoop G ℓ s (Fintype.card V)

private structure DijkstraInv {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    (s : V) (k : ℕ) (st : DijkstraResult V) : Prop where
  source_mem : s ∈ st.settled
  settled_exact : ∀ v ∈ st.settled, st.distEst v = dist G ℓ s v ∧ dist G ℓ s v ≠ ⊤
  unsettled_top : ∀ v ∉ st.settled, st.distEst v = ⊤
  pred_source : st.pred s = none
  pred_unsettled : ∀ v ∉ st.settled, st.pred v = none
  pred_settled : ∀ v ∈ st.settled, v ≠ s →
    ∃ u ∈ st.settled, st.pred v = some u ∧ G.Adj u v ∧
      dist G ℓ s v = dist G ℓ s u + (ℓ u v : EReal) ∧ st.order u < st.order v
  order_bound : ∀ v ∈ st.settled, st.order v ≤ k
  progress : (∃ u ∈ st.settled, ∃ v ∉ st.settled, G.Adj u v) → k + 1 ≤ st.settled.card

private theorem dijkstraLoop_inv {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s : V) (k : ℕ) :
    DijkstraInv G ℓ s k (dijkstraLoop G ℓ s k) := by
  classical
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dijkstraLoop]
    · intro v hv
      simp only [dijkstraLoop, Finset.mem_singleton] at hv ⊢
      subst hv
      simp [dist_self_of_nonneg hℓ]
    · intro v hv
      simp only [dijkstraLoop, Finset.mem_singleton] at hv ⊢
      simp only [hv, ↓reduceIte]
    · simp [dijkstraLoop]
    · intro v _; simp [dijkstraLoop]
    · intro v hv hvs
      simp only [dijkstraLoop, Finset.mem_singleton] at hv
      exact absurd hv hvs
    · intro v _; simp [dijkstraLoop]
    · intro _; simp [dijkstraLoop]
  | succ k ih =>
    unfold dijkstraLoop dijkstraStep
    set st := dijkstraLoop G ℓ s k
    set cutEdges : Finset (V × V) :=
      (Finset.univ ×ˢ Finset.univ).filter fun e ↦
        e.1 ∈ st.settled ∧ e.2 ∉ st.settled ∧ G.Adj e.1 e.2 ∧ st.distEst e.1 ≠ ⊤
    dsimp only
    split_ifs with hne
    · set hex := Finset.exists_min_image cutEdges
        (fun e ↦ st.distEst e.1 + (ℓ e.1 e.2 : EReal)) hne
      set chosen := hex.choose
      have hspec := hex.choose_spec
      have hmem_cut : chosen ∈ cutEdges := hspec.1
      have hmin_cut : ∀ e ∈ cutEdges,
          st.distEst chosen.1 + (ℓ chosen.1 chosen.2 : EReal) ≤
            st.distEst e.1 + (ℓ e.1 e.2 : EReal) := hspec.2
      have hcut_props := (Finset.mem_filter.mp hmem_cut).2
      have hu_in : chosen.1 ∈ st.settled := hcut_props.1
      have hv_out : chosen.2 ∉ st.settled := hcut_props.2.1
      have huv_adj : G.Adj chosen.1 chosen.2 := hcut_props.2.2.1
      have hu_exact : st.distEst chosen.1 = dist G ℓ s chosen.1 := (ih.settled_exact _ hu_in).1
      have hu_ne_top : dist G ℓ s chosen.1 ≠ ⊤ := (ih.settled_exact _ hu_in).2
      have hv_ne_s : chosen.2 ≠ s := fun h ↦ hv_out (h ▸ ih.source_mem)
      -- Apply the Bellman-derived greedy step (`dijkstra_greedy_step`)!
      have hv_dist : dist G ℓ s chosen.2 = dist G ℓ s chosen.1 + (ℓ chosen.1 chosen.2 : EReal) := by
        apply dijkstra_greedy_step hℓ (T := (st.settled : Set V)) ih.source_mem hv_out huv_adj
        intro u huT v hvT huv
        have hu_mem : u ∈ st.settled := huT
        have hv_nmem : v ∉ st.settled := hvT
        have he_mem : (u, v) ∈ cutEdges := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hu_mem, hv_nmem, huv, ?_⟩
          rw [(ih.settled_exact u hu_mem).1]
          exact (ih.settled_exact u hu_mem).2
        have hle := hmin_cut (u, v) he_mem
        rwa [hu_exact, (ih.settled_exact u hu_mem).1] at hle
      have hv_ne_top : dist G ℓ s chosen.2 ≠ ⊤ := by
        rw [hv_dist]
        exact EReal.add_ne_top hu_ne_top (EReal.coe_ne_top _)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · exact Finset.mem_insert_of_mem ih.source_mem
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [Function.update_self, hu_exact, ← hv_dist]
          exact ⟨rfl, hv_ne_top⟩
        · have hne_v : v ≠ chosen.2 := fun h ↦ hv_out (h ▸ hv')
          rw [Function.update_of_ne hne_v]
          exact ih.settled_exact v hv'
      · intro v hv
        have hne_v : v ≠ chosen.2 := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
        have hv' : v ∉ st.settled := fun h ↦ hv (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hne_v]
        exact ih.unsettled_top v hv'
      · rw [Function.update_of_ne hv_ne_s.symm]
        exact ih.pred_source
      · intro v hv
        have hne_v : v ≠ chosen.2 := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
        have hv' : v ∉ st.settled := fun h ↦ hv (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hne_v]
        exact ih.pred_unsettled v hv'
      · intro v hv hvs
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have hne_u : chosen.1 ≠ chosen.2 := fun h ↦ hv_out (h ▸ hu_in)
          refine ⟨chosen.1, Finset.mem_insert_of_mem hu_in, Function.update_self _ _ _,
            huv_adj, hv_dist, ?_⟩
          rw [Function.update_of_ne hne_u, Function.update_self]
          exact Nat.lt_succ_of_le (ih.order_bound chosen.1 hu_in)
        · have hne_v : v ≠ chosen.2 := fun h ↦ hv_out (h ▸ hv')
          obtain ⟨u, huS, hpred, hadj, hdeq, hord⟩ := ih.pred_settled v hv' hvs
          have hne_u : u ≠ chosen.2 := fun h ↦ hv_out (h ▸ huS)
          refine ⟨u, Finset.mem_insert_of_mem huS, ?_, hadj, hdeq, ?_⟩
          · rw [Function.update_of_ne hne_v]; exact hpred
          · rw [Function.update_of_ne hne_u, Function.update_of_ne hne_v]; exact hord
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [Function.update_self]
        · have hne_v : v ≠ chosen.2 := fun h ↦ hv_out (h ▸ hv')
          rw [Function.update_of_ne hne_v]
          exact Nat.le_succ_of_le (ih.order_bound v hv')
      · intro _
        rw [Finset.card_insert_of_notMem hv_out]
        have hprev := ih.progress ⟨chosen.1, hu_in, chosen.2, hv_out, huv_adj⟩
        omega
    · -- No cut edge left: invariant holds trivially (and no future cut edges exist)
      have hno_cut : ¬ ∃ u ∈ st.settled, ∃ v ∉ st.settled, G.Adj u v := by
        rintro ⟨u, huS, v, hvS, huv⟩
        apply hne
        refine ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huS, hvS, huv, ?_⟩⟩
        rw [(ih.settled_exact u huS).1]
        exact (ih.settled_exact u huS).2
      refine ⟨ih.source_mem, ih.settled_exact, ih.unsettled_top, ih.pred_source,
        ih.pred_unsettled, ih.pred_settled,
        fun v hv ↦ Nat.le_succ_of_le (ih.order_bound v hv),
        fun h ↦ absurd h hno_cut⟩

/-- After `|V|` iterations of Dijkstra's algorithm, no directed edge crosses from `settled`
to `settledᶜ`, so `settled` is precisely the set of vertices reachable from `s`. -/
theorem dijkstra_settled_iff {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s t : V) :
    t ∈ (dijkstra G ℓ s).settled ↔ dist G ℓ s t ≠ ⊤ := by
  have hinv := dijkstraLoop_inv hℓ s (Fintype.card V)
  change t ∈ (dijkstraLoop G ℓ s (Fintype.card V)).settled ↔ _
  constructor
  · intro ht; exact (hinv.settled_exact t ht).2
  · intro hnt
    by_contra ht_out
    obtain ⟨P⟩ := dist_ne_top_iff.mp hnt
    obtain ⟨u, huT, v, hvT, huv, _, _, _, _⟩ :=
      exists_last_in_T (T := ((dijkstraLoop G ℓ s (Fintype.card V)).settled : Set V))
        hinv.source_mem ht_out P
    have hprog := hinv.progress ⟨u, huT, v, hvT, huv⟩
    have hcard : (dijkstraLoop G ℓ s (Fintype.card V)).settled.card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega

/-- Full distance correctness of Dijkstra's algorithm (`main.tex:467, 493`): for every `t ∈ V`,
`(dijkstra G ℓ s).distEst t = dist G ℓ s t`. -/
theorem dijkstra_dist_eq {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s t : V) :
    (dijkstra G ℓ s).distEst t = dist G ℓ s t := by
  have hinv := dijkstraLoop_inv hℓ s (Fintype.card V)
  unfold dijkstra
  by_cases ht : t ∈ (dijkstraLoop G ℓ s (Fintype.card V)).settled
  · exact (hinv.settled_exact t ht).1
  · rw [hinv.unsettled_top t ht]
    have htop : ¬ dist G ℓ s t ≠ ⊤ := fun h ↦ ht ((dijkstra_settled_iff hℓ s t).mpr h)
    push Not at htop
    exact htop.symm

/-- Predecessor correctness of Dijkstra's algorithm (`main.tex:446, 468, 493`): every reachable
vertex `t ≠ s` has a settled predecessor `u` with `(u, t) ∈ E`, strictly smaller settlement
order `order u < order t`, and `d(s, t) = d(s, u) + ℓ(u, t)`. -/
theorem dijkstra_pred_spec {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s t : V}
    (hts : t ≠ s) (hfin : dist G ℓ s t ≠ ⊤) :
    ∃ u : V, (dijkstra G ℓ s).pred t = some u ∧
      G.Adj u t ∧
      dist G ℓ s u ≠ ⊤ ∧
      dist G ℓ s t = dist G ℓ s u + (ℓ u t : EReal) ∧
      (dijkstra G ℓ s).order u < (dijkstra G ℓ s).order t := by
  have hinv := dijkstraLoop_inv hℓ s (Fintype.card V)
  have ht : t ∈ (dijkstra G ℓ s).settled := (dijkstra_settled_iff hℓ s t).mpr hfin
  obtain ⟨u, huS, hpred, hadj, hdeq, hord⟩ := hinv.pred_settled t ht hts
  exact ⟨u, hpred, hadj, (hinv.settled_exact u huS).2, hdeq, hord⟩

/-- Reconstruct the unique shortest path `s ⇝ t` in the Dijkstra predecessor tree by following
`pred` backwards until reaching `s` (`main.tex:446`). -/
noncomputable def dijkstraWalk {V : Type u} [Fintype V] (G : Digraph V) (ℓ : V → V → ℝ)
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s t : V) (hfin : dist G ℓ s t ≠ ⊤) :
    DigraphWalk G s t :=
  @dite (DigraphWalk G s t) (t = s) (Classical.propDecidable (t = s))
    (fun hts ↦ hts.symm ▸ DigraphWalk.nil s)
    (fun hts ↦
      let hex := dijkstra_pred_spec hℓ hts hfin
      (dijkstraWalk G ℓ hℓ s hex.choose hex.choose_spec.2.2.1).snoc hex.choose_spec.2.1)
termination_by (dijkstra G ℓ s).order t
decreasing_by
  exact hex.choose_spec.2.2.2.2

/-- Every vertex on `dijkstraWalk G ℓ hℓ s t hfin` has settlement order `≤ order t` (and
strictly `< order t` for all vertices before `t`). -/
private theorem dijkstraWalk_order_le {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s : V) :
    ∀ k : ℕ, ∀ (t : V) (hfin : dist G ℓ s t ≠ ⊤), (dijkstra G ℓ s).order t ≤ k →
      ∀ v ∈ walkVertices (dijkstraWalk G ℓ hℓ s t hfin),
        (dijkstra G ℓ s).order v ≤ (dijkstra G ℓ s).order t ∧
          (v ≠ t → (dijkstra G ℓ s).order v < (dijkstra G ℓ s).order t) := by
  classical
  intro k
  induction k with
  | zero =>
    intro t hfin hord v hv
    by_cases hts : t = s
    · subst hts
      rw [dijkstraWalk] at hv
      simp only [↓reduceDIte, walkVertices_nil, List.mem_singleton] at hv
      subst hv
      exact ⟨le_refl _, fun h ↦ absurd rfl h⟩
    · obtain ⟨u, _, _, _, _, hlt⟩ := dijkstra_pred_spec hℓ hts hfin
      omega
  | succ k ih =>
    intro t hfin hord v hv
    by_cases hts : t = s
    · subst hts
      rw [dijkstraWalk] at hv
      simp only [↓reduceDIte, walkVertices_nil, List.mem_singleton] at hv
      subst hv
      exact ⟨le_refl _, fun h ↦ absurd rfl h⟩
    · rw [dijkstraWalk] at hv
      simp only [hts, ↓reduceDIte] at hv
      set hex := dijkstra_pred_spec hℓ hts hfin
      set u := hex.choose
      have hspec := hex.choose_spec
      have hlt_u : (dijkstra G ℓ s).order u < (dijkstra G ℓ s).order t := hspec.2.2.2.2
      rw [walkVertices_snoc, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
      rcases hv with hvu | rfl
      · have hrec := ih u hspec.2.2.1 (by omega) v hvu
        have hlt : (dijkstra G ℓ s).order v < (dijkstra G ℓ s).order t :=
          lt_of_le_of_lt hrec.1 hlt_u
        exact ⟨le_of_lt hlt, fun _ ↦ hlt⟩
      · exact ⟨le_refl _, fun h ↦ absurd rfl h⟩

/-- Full optimality and simplicity of the reconstructed Dijkstra paths (`main.tex:444-446, 468`):
for every reachable `t`, `dijkstraWalk` is a **simple shortest path** from `s` to `t`. -/
theorem dijkstraWalk_spec {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s t : V) (hfin : dist G ℓ s t ≠ ⊤) :
    IsSimpleWalk (dijkstraWalk G ℓ hℓ s t hfin) ∧
      IsShortestWalk G ℓ (dijkstraWalk G ℓ hℓ s t hfin) ∧
      (walkLength ℓ (dijkstraWalk G ℓ hℓ s t hfin) : EReal) = dist G ℓ s t := by
  classical
  suffices h : ∀ k : ℕ, ∀ (t : V) (hfin : dist G ℓ s t ≠ ⊤), (dijkstra G ℓ s).order t ≤ k →
      IsSimpleWalk (dijkstraWalk G ℓ hℓ s t hfin) ∧
      (walkLength ℓ (dijkstraWalk G ℓ hℓ s t hfin) : EReal) = dist G ℓ s t by
    obtain ⟨hsimp, hlen⟩ := h ((dijkstra G ℓ s).order t) t hfin (le_refl _)
    exact ⟨hsimp, isShortestWalk_of_eq_dist hlen, hlen⟩
  intro k
  induction k with
  | zero =>
    intro t hfin hord
    by_cases hts : t = s
    · subst hts
      rw [dijkstraWalk]
      simp only [↓reduceDIte]
      exact ⟨isSimpleWalk_nil t, by simp [dist_self_of_nonneg hℓ]⟩
    · obtain ⟨u, _, _, _, _, hlt⟩ := dijkstra_pred_spec hℓ hts hfin
      omega
  | succ k ih =>
    intro t hfin hord
    by_cases hts : t = s
    · subst hts
      rw [dijkstraWalk]
      simp only [↓reduceDIte]
      exact ⟨isSimpleWalk_nil t, by simp [dist_self_of_nonneg hℓ]⟩
    · rw [dijkstraWalk]
      simp only [hts, ↓reduceDIte]
      set hex := dijkstra_pred_spec hℓ hts hfin
      set u := hex.choose
      have hspec := hex.choose_spec
      have hlt_u : (dijkstra G ℓ s).order u < (dijkstra G ℓ s).order t := hspec.2.2.2.2
      obtain ⟨hsimp_u, hlen_u⟩ := ih u hspec.2.2.1 (by omega)
      refine ⟨?_, ?_⟩
      · refine isSimpleWalk_snoc hsimp_u fun hmem ↦ ?_
        have hord_t :=
          (dijkstraWalk_order_le hℓ s ((dijkstra G ℓ s).order u) u hspec.2.2.1 (le_refl _)
            t hmem).1
        omega
      · rw [walkLength_snoc, EReal.coe_add, hlen_u, ← hspec.2.2.2.1]

/-- Prefix consistency (rooted shortest-path tree property, `main.tex:444-446`): for any
vertex `v` lying on the output path `dijkstraWalk G ℓ hℓ s t hfin`, `v` is reachable and the
output path for `v` is a prefix of the output path for `t`. -/
theorem dijkstraWalk_prefix_consistent {V : Type u} [Fintype V] {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {s t : V} (hfin : dist G ℓ s t ≠ ⊤)
    {v : V} (hv : v ∈ walkVertices (dijkstraWalk G ℓ hℓ s t hfin)) :
    ∃ (hv_fin : dist G ℓ s v ≠ ⊤) (q : DigraphWalk G v t),
      dijkstraWalk G ℓ hℓ s t hfin = (dijkstraWalk G ℓ hℓ s v hv_fin).comp q := by
  classical
  suffices h : ∀ k : ℕ, ∀ (t : V) (hfin : dist G ℓ s t ≠ ⊤), (dijkstra G ℓ s).order t ≤ k →
      ∀ v ∈ walkVertices (dijkstraWalk G ℓ hℓ s t hfin),
        ∃ (hv_fin : dist G ℓ s v ≠ ⊤) (q : DigraphWalk G v t),
          dijkstraWalk G ℓ hℓ s t hfin = (dijkstraWalk G ℓ hℓ s v hv_fin).comp q by
    exact h ((dijkstra G ℓ s).order t) t hfin (le_refl _) v hv
  intro k
  induction k with
  | zero =>
    intro t hfin hord v hv
    by_cases hts : t = s
    · subst hts
      rw [dijkstraWalk] at hv
      simp only [↓reduceDIte, walkVertices_nil, List.mem_singleton] at hv
      subst hv
      exact ⟨hfin, DigraphWalk.nil v, by simp⟩
    · obtain ⟨u, _, _, _, _, hlt⟩ := dijkstra_pred_spec hℓ hts hfin
      omega
  | succ k ih =>
    intro t hfin hord v hv
    by_cases hvt : v = t
    · subst hvt
      exact ⟨hfin, DigraphWalk.nil v, by simp⟩
    · by_cases hts : t = s
      · subst hts
        rw [dijkstraWalk] at hv
        simp only [↓reduceDIte, walkVertices_nil, List.mem_singleton] at hv
        exact absurd hv hvt
      · rw [dijkstraWalk] at hv ⊢
        simp only [hts, ↓reduceDIte] at hv ⊢
        set hex := dijkstra_pred_spec hℓ hts hfin
        set u := hex.choose
        have hspec := hex.choose_spec
        have hlt_u : (dijkstra G ℓ s).order u < (dijkstra G ℓ s).order t := hspec.2.2.2.2
        rw [walkVertices_snoc, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
        rcases hv with hvu | rfl
        · obtain ⟨hv_fin, q, hq⟩ := ih u hspec.2.2.1 (by omega) v hvu
          refine ⟨hv_fin, q.snoc hspec.2.1, ?_⟩
          rw [DigraphWalk.comp_snoc, ← hq]
        · exact absurd rfl hvt

/-! ### Non-vacuity witnesses (nonnegative Dijkstra + negative-edge / negative-cycle cases) -/

/-- Non-vacuity witness for Dijkstra's algorithm on a 4-vertex digraph with nonnegative edge
weights where the shortest path `0 → 2 → 1 → 3` has length `4` (beating direct `0 → 1` of
length `5` and `0 → 3` of length `10`). -/
theorem dijkstra_nonvacuity :
    ∃ (G : Digraph (Fin 4)) (ℓ : Fin 4 → Fin 4 → ℝ),
      (∀ ⦃a b : Fin 4⦄, G.Adj a b → 0 ≤ ℓ a b) ∧
      (dijkstra G ℓ 0).distEst 0 = 0 ∧
      (dijkstra G ℓ 0).distEst 2 = (1 : ℝ) ∧
      (dijkstra G ℓ 0).distEst 1 = (2 : ℝ) ∧
      (dijkstra G ℓ 0).distEst 3 = (4 : ℝ) := by
  let G : Digraph (Fin 4) :=
    ⟨fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3)⟩
  let ℓ : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if a = 0 ∧ b = 1 then 5
    else if a = 0 ∧ b = 2 then 1
    else if a = 0 ∧ b = 3 then 10
    else if a = 2 ∧ b = 1 then 1
    else if a = 1 ∧ b = 3 then 2
    else 0
  have hℓ : ∀ ⦃a b : Fin 4⦄, G.Adj a b → 0 ≤ ℓ a b := by
    intro a b _
    fin_cases a <;> fin_cases b <;> norm_num [ℓ]
  have hd0 : dist G ℓ 0 0 = 0 := dist_self_of_nonneg hℓ 0
  have hd2 : dist G ℓ 0 2 = (1 : ℝ) := by
    apply le_antisymm
    · have h02 : G.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have := dist_le_walkLength G ℓ (DigraphWalk.single h02)
      simpa [ℓ] using this
    · rw [dist_bellman G ℓ (by decide : (2 : Fin 4) ≠ 0)]
      refine le_iInf fun v ↦ le_iInf fun hv2 ↦ ?_
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hd0, zero_add]; norm_num [ℓ]
      · simp [G] at hv2
      · simp [G] at hv2
      · simp [G] at hv2
  have hd1 : dist G ℓ 0 1 = (2 : ℝ) := by
    apply le_antisymm
    · have h02 : G.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have h21 : G.Adj 2 1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have := dist_le_walkLength G ℓ ((DigraphWalk.single h02).snoc h21)
      have hlen : walkLength ℓ ((DigraphWalk.single h02).snoc h21) = 2 := by
        rw [walkLength_snoc, walkLength_single]; norm_num [ℓ]
      rwa [hlen] at this
    · rw [dist_bellman G ℓ (by decide : (1 : Fin 4) ≠ 0)]
      refine le_iInf fun v ↦ le_iInf fun hv1 ↦ ?_
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hd0, zero_add]; norm_num [ℓ]
      · simp [G] at hv1
      · rw [hd2, ← EReal.coe_add]; norm_num [ℓ]
      · simp [G] at hv1
  have hd3 : dist G ℓ 0 3 = (4 : ℝ) := by
    apply le_antisymm
    · have h02 : G.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have h21 : G.Adj 2 1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have h13 : G.Adj 1 3 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      have := dist_le_walkLength G ℓ (((DigraphWalk.single h02).snoc h21).snoc h13)
      have hlen : walkLength ℓ (((DigraphWalk.single h02).snoc h21).snoc h13) = 4 := by
        rw [walkLength_snoc, walkLength_snoc, walkLength_single]; norm_num [ℓ]
      rwa [hlen] at this
    · rw [dist_bellman G ℓ (by decide : (3 : Fin 4) ≠ 0)]
      refine le_iInf fun v ↦ le_iInf fun hv3 ↦ ?_
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hd0, zero_add]; norm_num [ℓ]
      · rw [hd1, ← EReal.coe_add]; norm_num [ℓ]
      · simp [G] at hv3
      · simp [G] at hv3
  refine ⟨G, ℓ, hℓ, ?_, ?_, ?_, ?_⟩
  · rw [dijkstra_dist_eq hℓ, hd0]
  · rw [dijkstra_dist_eq hℓ, hd2]
  · rw [dijkstra_dist_eq hℓ, hd1]
  · rw [dijkstra_dist_eq hℓ, hd3]

/-- Non-vacuity witness showing all three cases of Definition 1 (`main.tex:424-432`): finite
negative distance, `-∞` from a negative cycle, and `+∞` for an unreachable vertex. -/
theorem shortestPaths_three_cases_witness :
    ∃ (G : Digraph (Fin 4)) (ℓ : Fin 4 → Fin 4 → ℝ),
      dist G ℓ 0 1 = (-2 : ℝ) ∧ dist G ℓ 0 2 = ⊥ ∧ dist G ℓ 0 3 = ⊤ := by
  let G : Digraph (Fin 4) :=
    ⟨fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2)⟩
  let ℓ : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if a = 0 ∧ b = 1 then -2
    else if a = 2 ∧ b = 2 then -1
    else 0
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h22 : G.Adj 2 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hno_in_0 : ∀ v : Fin 4, ¬ G.Adj v 0 := by intro v hv; fin_cases v <;> simp [G] at hv
  have hno_in_3 : ∀ v : Fin 4, ¬ G.Adj v 3 := by intro v hv; fin_cases v <;> simp [G] at hv
  have hd0 : dist G ℓ 0 0 = 0 := by
    apply le_antisymm (by simpa using dist_le_walkLength G ℓ (DigraphWalk.nil (G := G) 0))
    rw [le_dist_iff]
    intro p
    rcases DigraphWalk.eq_nil_or_snoc p with ⟨_, rfl⟩ | ⟨v, _, hv0, _⟩
    · simp
    · exact absurd hv0 (hno_in_0 v)
  have hd1 : dist G ℓ 0 1 = (-2 : ℝ) := by
    apply le_antisymm
    · simpa [ℓ] using dist_le_walkLength G ℓ (DigraphWalk.single h01)
    · rw [dist_bellman G ℓ (by decide : (1 : Fin 4) ≠ 0)]
      refine le_iInf fun v ↦ le_iInf fun hv1 ↦ ?_
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hd0, zero_add]; norm_num [ℓ]
      · simp [G] at hv1
      · simp [G] at hv1
      · simp [G] at hv1
  have hd2 : dist G ℓ 0 2 = ⊥ := by
    apply dist_eq_bot_of_neg_cycle ((DigraphWalk.single h01).snoc h12)
      (DigraphWalk.single h22) (DigraphWalk.nil 2)
    rw [walkLength_single]; norm_num [ℓ]
  have hd3 : dist G ℓ 0 3 = ⊤ := by
    rw [dist_eq_top_iff]
    refine ⟨fun p ↦ ?_⟩
    rcases DigraphWalk.eq_nil_or_snoc p with ⟨heq, _⟩ | ⟨v, _, hv3, _⟩
    · exact absurd heq (by decide)
    · exact hno_in_3 v hv3
  exact ⟨G, ℓ, hd1, hd2, hd3⟩

end Papers.arxiv_2508_00776
