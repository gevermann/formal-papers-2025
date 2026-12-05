module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.Defs
public import Papers.arxiv_2507_04960.EulerGenus
public import Papers.arxiv_2507_04960.EulerGenusMinor
public import Papers.arxiv_2507_04960.EulerGenusBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# `K_{a, b}` Minor Exclusion and Asymptotic Dimension of `K_{2, p}`-Minor-Free Graphs

This module defines the complete bipartite graph `completeBipartite a b` (`K_{a, b}`), proves that
every graph of Euler genus at most `g` excludes `K_{3, 2 * g + 3}` as a minor (`main.tex:363`),
provides shared BFS parent-chain and component-coloring utilities, and proves that every finite
`K_{2, p}`-minor-free graph (`p ≥ 1`) has `H^R` `2`-colorable `(p * (8 * R + 7))`-bounded in `H`.
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph

public section

/-! ### 1. Complete bipartite graphs `K_{a, b}` and `K_{3, 2g+3}` minor exclusion -/

/-- The complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun x h => by cases x <;> simp at h⟩

/-- Adjacency characterization of `completeBipartite`. -/
theorem completeBipartite_adj {a b : ℕ} {u v : Fin a ⊕ Fin b} :
    (completeBipartite a b).Adj u v ↔
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
  Iff.rfl

private lemma completeBipartite_cliqueFree_three (a b : ℕ) :
    (completeBipartite a b).CliqueFree 3 := by
  intro s hs
  obtain ⟨hpair, hcard⟩ := hs
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  have hsub : ((s.erase u).erase v).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (s.erase u).card = s.card - 1 := Finset.card_erase_of_mem hu
    have hv' : v ∈ s.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have h2 : ((s.erase u).erase v).card = (s.erase u).card - 1 := Finset.card_erase_of_mem hv'
    omega
  obtain ⟨w, hw⟩ := hsub
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hws : w ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have h1 : (completeBipartite a b).Adj u v := hpair hu hv huv
  have h2 : (completeBipartite a b).Adj u w := hpair hu hws hwu.symm
  have h3 : (completeBipartite a b).Adj v w := hpair hv hws hwv.symm
  cases u <;> cases v <;> cases w <;> simp [completeBipartite_adj] at h1 h2 h3

private lemma completeBipartite_edgeFinset_card (a b : ℕ)
    [DecidableRel (completeBipartite a b).Adj] :
    (completeBipartite a b).edgeFinset.card = a * b := by
  classical
  let f : Fin a × Fin b → Sym2 (Fin a ⊕ Fin b) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)
  have himg : (Finset.univ : Finset (Fin a × Fin b)).image f =
    (completeBipartite a b).edgeFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, (completeBipartite a b).mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet]
      constructor
      · rintro ⟨⟨i, j⟩, h⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · intro hxy
        cases x with
        | inl i =>
          cases y with
          | inl _ => simp [completeBipartite_adj] at hxy
          | inr j => exact ⟨⟨i, j⟩, rfl⟩
        | inr j =>
          cases y with
          | inl i => exact ⟨⟨i, j⟩, Sym2.eq_swap⟩
          | inr _ => simp [completeBipartite_adj] at hxy
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- `K_{3, 2g + 3}` does not have Euler genus at most `g`. -/
theorem not_hasEulerGenusLe_completeBipartite3 (g : ℕ) :
    ¬ HasEulerGenusLe (completeBipartite 3 (2 * g + 3)) g := by
  classical
  intro hG
  have hV : Fintype.card (Fin 3 ⊕ Fin (2 * g + 3)) = 2 * g + 6 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hE : (completeBipartite 3 (2 * g + 3)).edgeFinset.card = 3 * (2 * g + 3) :=
    completeBipartite_edgeFinset_card 3 (2 * g + 3)
  have hbd := hasEulerGenusLe_triangleFree_edge_bound (by omega : 3 ≤ Fintype.card _)
    (completeBipartite_cliqueFree_three 3 (2 * g + 3)) hG
  omega

/-- Every finite graph of Euler genus at most `g` excludes `K_{3, 2g + 3}` as a minor
(`main.tex:363`). -/
theorem not_isMinorOf_completeBipartite3_of_hasEulerGenusLe {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} (hG : HasEulerGenusLe G g) :
    ¬ IsMinorOf (completeBipartite 3 (2 * g + 3)) G := fun hminor =>
  not_hasEulerGenusLe_completeBipartite3 g (hG.of_minor hminor)

/-! ### 2. BFS parent chains and connected-component coloring reduction -/

private lemma exists_bfsParent_asdim {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) (hv : v ≠ v₀) :
    ∃ u : V, G.Adj u v ∧ G.dist v₀ u + 1 = G.dist v₀ v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ v
  have hrev : p.reverse.length = G.dist v₀ v := by simpa using hp
  cases hq : p.reverse with
  | nil => exact absurd rfl hv
  | @cons _ u _ hadj q' =>
    have hlen : q'.length + 1 = G.dist v₀ v := by
      have := congrArg Walk.length hq
      simpa [hrev] using this.symm
    have hdu : G.dist v₀ u ≤ q'.length := by
      rw [G.dist_comm]; exact G.dist_le q'
    have htri : G.dist v₀ v ≤ G.dist v₀ u + 1 := by
      have h1 : G.dist u v ≤ 1 := G.dist_le (Walk.cons hadj.symm Walk.nil)
      have h2 := hconn.dist_triangle (u := v₀) (v := u) (w := v)
      omega
    exact ⟨u, hadj.symm, by omega⟩

/-- Chosen BFS parent of `v` with respect to root `v₀` in a connected graph `G`. -/
noncomputable def bfsPar {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) : V :=
  let _ := Classical.propDecidable
  if hv : v = v₀ then v₀ else Classical.choose (exists_bfsParent_asdim hconn v₀ v hv)

theorem bfsPar_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {v₀ v : V} (hv : v ≠ v₀) : G.Adj (bfsPar hconn v₀ v) v := by
  classical
  unfold bfsPar; rw [dite_eq_right_of_eq_false (eq_false hv)]
  exact (Classical.choose_spec (exists_bfsParent_asdim hconn v₀ v hv)).1

theorem bfsPar_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {v₀ v : V} (hv : v ≠ v₀) : G.dist v₀ (bfsPar hconn v₀ v) + 1 = G.dist v₀ v := by
  classical
  unfold bfsPar; rw [dite_eq_right_of_eq_false (eq_false hv)]
  exact (Classical.choose_spec (exists_bfsParent_asdim hconn v₀ v hv)).2

theorem bfsPar_iterate_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) :
    ∀ k ≤ G.dist v₀ v, G.dist v₀ ((bfsPar hconn v₀)^[k] v) + k = G.dist v₀ v := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hne : (bfsPar hconn v₀)^[k] v ≠ v₀ := by
      intro heq; rw [heq, G.dist_self] at hprev; omega
    rw [Function.iterate_succ_apply']
    have hstep := bfsPar_dist hconn hne
    omega

theorem bfsPar_iterate_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) :
    ∀ k ≤ G.dist v₀ v, G.dist v ((bfsPar hconn v₀)^[k] v) ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := bfsPar_iterate_dist hconn v₀ v k (by omega)
    have hne : (bfsPar hconn v₀)^[k] v ≠ v₀ := by
      intro heq; rw [heq, G.dist_self] at hprev; omega
    rw [Function.iterate_succ_apply']
    have h1 : G.dist ((bfsPar hconn v₀)^[k] v) (bfsPar hconn v₀ ((bfsPar hconn v₀)^[k] v)) ≤ 1 :=
      G.dist_le (Walk.cons (bfsPar_adj hconn hne).symm Walk.nil)
    have htri := hconn.dist_triangle (u := v) (v := (bfsPar hconn v₀)^[k] v)
      (w := bfsPar hconn v₀ ((bfsPar hconn v₀)^[k] v))
    have hih := ih (by omega)
    omega

theorem bfsBall_connected {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ : V) (b : ℕ) (hb : 0 < b) :
    let B : Finset V := Finset.univ.filter fun u => G.dist v₀ u < b
    B.Nonempty ∧ (G.induce (B : Set V)).Connected := by
  classical
  intro B
  have hv₀ : v₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [G.dist_self]; exact hb⟩
  refine ⟨⟨v₀, hv₀⟩, ?_⟩
  have hreach : ∀ (d : ℕ) (u : V) (hu : u ∈ B), G.dist v₀ u = d →
      (G.induce (B : Set V)).Reachable ⟨u, hu⟩ ⟨v₀, hv₀⟩ := by
    intro d
    induction d with
    | zero =>
      intro u hu hdu
      have heq : u = v₀ := ((hconn.dist_eq_zero_iff (u := v₀)).mp hdu).symm
      subst heq; exact Reachable.refl _
    | succ d ih =>
      intro u hu hdu
      have hne : u ≠ v₀ := by intro h; subst h; rw [G.dist_self] at hdu; omega
      have hpd : G.dist v₀ (bfsPar hconn v₀ u) = d := by
        have := bfsPar_dist hconn hne; omega
      have hpB : bfsPar hconn v₀ u ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hu).2; omega⟩
      have hadj : (G.induce (B : Set V)).Adj ⟨u, hu⟩ ⟨bfsPar hconn v₀ u, hpB⟩ :=
        (bfsPar_adj hconn hne).symm
      exact hadj.reachable.trans (ih _ hpB hpd)
  exact @Connected.mk _ _ (fun a b =>
    (hreach _ a.1 a.2 rfl).trans (hreach _ b.1 b.2 rfl).symm) ⟨⟨v₀, hv₀⟩⟩

private lemma walk_exists_dist_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) (d : ℕ) (hd : d ≤ G.dist u v) :
    ∃ x ∈ p.support, G.dist u x = d := by
  suffices h : ∀ {a b : V} (q : G.Walk a b), G.dist u a ≤ d → d ≤ G.dist u b →
      ∃ x ∈ q.support, G.dist u x = d by
    exact h p (by rw [G.dist_self]; exact Nat.zero_le _) hd
  intro a b q
  induction q with
  | nil =>
    intro h1 h2
    exact ⟨_, Walk.start_mem_support Walk.nil, by omega⟩
  | @cons x y z hxy q' ih =>
    intro hx hz
    by_cases hy : d ≤ G.dist u y
    · have h1 : G.dist x y ≤ 1 := G.dist_le (Walk.cons hxy Walk.nil)
      have htri := hconn.dist_triangle (u := u) (v := x) (w := y)
      by_cases hdx : G.dist u x = d
      · exact ⟨x, Walk.start_mem_support _, hdx⟩
      · have hdy : G.dist u y = d := by omega
        exact ⟨y, List.mem_cons_of_mem _ q'.start_mem_support, hdy⟩
    · obtain ⟨w, hw, hdw⟩ := ih (by omega) hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hdw⟩

private lemma edist_connectedComponent_eq {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) (a b : C.supp) :
    C.toSimpleGraph.edist a b = G.edist a.1 b.1 := by
  apply le_antisymm
  · rw [SimpleGraph.edist]
    refine le_iInf fun p => ?_
    suffices hlift : ∀ {x y : V} (q : G.Walk x y) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
        ∃ q' : C.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩, q'.length = q.length by
      obtain ⟨q', hq'⟩ := hlift p a.2 b.2
      exact hq' ▸ C.toSimpleGraph.edist_le q'
    intro x y q
    induction q with
    | nil => intro hx hy; exact ⟨Walk.nil, rfl⟩
    | @cons u v w huv q' ih =>
      intro hu hw
      have hv : v ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hu ⊢
        exact (ConnectedComponent.eq.mpr huv.symm.reachable).trans hu
      obtain ⟨r, hr⟩ := ih hv hw
      have hadj : C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact ⟨Walk.cons hadj r, by simp [hr]⟩
  · let emb : C.toSimpleGraph →g G := ⟨Subtype.val, fun h => h⟩
    exact emb.edist_le a b

/-- Coloring each connected component of `H` yields a coloring of `H` with the same parameters. -/
theorem isColorableBounded_of_components {V : Type*} {H : SimpleGraph V} {R k δ : ℕ}
    (hcomp : ∀ C : H.ConnectedComponent,
      IsColorableBounded (graphPower C.toSimpleGraph R) C.toSimpleGraph k δ) :
    IsColorableBounded (graphPower H R) H k δ := by
  classical
  have hcomp' : ∀ C : H.ConnectedComponent,
      ∃ c : C.supp → Fin k, ∀ (i : Fin k) (u v : {x : C.supp // c x = i}),
        ((graphPower C.toSimpleGraph R).induce {x : C.supp | c x = i}).Reachable u v →
          C.toSimpleGraph.edist u.1 v.1 ≤ (δ : ℕ∞) := fun C => isColorableBounded_iff.mp (hcomp C)
  choose colC hcolC using hcomp'
  rw [isColorableBounded_iff]
  refine ⟨fun v => colC (H.connectedComponentMk v) ⟨v, rfl⟩, fun i u v hreach => ?_⟩
  obtain ⟨p⟩ := hreach
  suffices h : ∀ {a b : {x : V // colC (H.connectedComponentMk x) ⟨x, rfl⟩ = i}}
      (q : ((graphPower H R).induce {x : V | colC (H.connectedComponentMk x) ⟨x, rfl⟩ = i}).Walk
        a b),
      H.connectedComponentMk a.1 = H.connectedComponentMk b.1 ∧
      ∀ (C : H.ConnectedComponent) (ha : a.1 ∈ C.supp) (hb : b.1 ∈ C.supp),
        ((graphPower C.toSimpleGraph R).induce {x : C.supp | colC C x = i}).Reachable
          ⟨⟨a.1, ha⟩, by
            have hC : C = H.connectedComponentMk a.1 := ha.symm
            subst hC; exact a.2⟩
          ⟨⟨b.1, hb⟩, by
            have hC : C = H.connectedComponentMk b.1 := hb.symm
            subst hC; exact b.2⟩ by
    have ⟨hcomp_uv, hCr⟩ := h p
    let C := H.connectedComponentMk u.1
    have hvC : v.1 ∈ C.supp := hcomp_uv.symm
    have hreachC := hCr C rfl hvC
    have hbd := hcolC C i _ _ hreachC
    rwa [edist_connectedComponent_eq C ⟨u.1, rfl⟩ ⟨v.1, hvC⟩] at hbd
  intro a b q
  induction q with
  | nil => exact ⟨rfl, fun _ _ _ => Reachable.refl _⟩
  | @cons x y z hxy _ ih =>
    have hxy' : x.1 ≠ y.1 ∧ H.edist x.1 y.1 ≤ (R : ℕ∞) := graphPower_adj.mp hxy
    have hreach_xy : H.Reachable x.1 y.1 :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hxy'.2)
    have hcomp_xy : H.connectedComponentMk x.1 = H.connectedComponentMk y.1 :=
      ConnectedComponent.eq.mpr hreach_xy
    refine ⟨hcomp_xy.trans ih.1, fun C hx hz => ?_⟩
    have hy : y.1 ∈ C.supp := hcomp_xy.symm.trans hx
    have hxcol : colC C ⟨x.1, hx⟩ = i := by
      have hC : C = H.connectedComponentMk x.1 := hx.symm; subst hC; exact x.2
    have hycol : colC C ⟨y.1, hy⟩ = i := by
      have hC : C = H.connectedComponentMk y.1 := hy.symm; subst hC; exact y.2
    have hadjC : ((graphPower C.toSimpleGraph R).induce {w : C.supp | colC C w = i}).Adj
        ⟨⟨x.1, hx⟩, hxcol⟩ ⟨⟨y.1, hy⟩, hycol⟩ := by
      change (graphPower C.toSimpleGraph R).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
      refine graphPower_adj.mpr ⟨fun heq => hxy'.1 (congrArg (fun p : C.supp => p.1) heq), ?_⟩
      rw [edist_connectedComponent_eq C ⟨x.1, hx⟩ ⟨y.1, hy⟩]
      exact hxy'.2
    exact hadjC.reachable.trans (ih.2 C hy hz)

/-- A minor of a connected component `C.toSimpleGraph` is a minor of `H`. -/
theorem isMinorOf_of_connectedComponent {W V : Type*}
    {K : SimpleGraph W} {H : SimpleGraph V} (C : H.ConnectedComponent)
    (hminor : IsMinorOf K C.toSimpleGraph) : IsMinorOf K H := by
  classical
  obtain ⟨branch, hconn, hdisj, hedge⟩ := isMinorOf_iff.mp hminor
  refine isMinorOf_iff.mpr ⟨fun w => (branch w).image Subtype.val, ?_, ?_, ?_⟩
  · intro w
    refine ⟨(hconn w).1.image Subtype.val, ?_⟩
    obtain ⟨x₀, hx₀⟩ := (hconn w).1
    refine @Connected.mk _ _ (fun a b => ?_)
      ⟨⟨x₀.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₀)⟩⟩
    obtain ⟨xa, hxa, ha_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp a.2)
    obtain ⟨xb, hxb, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp b.2)
    obtain ⟨q⟩ := (hconn w).2 ⟨xa, hxa⟩ ⟨xb, hxb⟩
    suffices hl : ∀ {y₁ y₂ : (branch w : Set C.supp)}
        (r : (C.toSimpleGraph.induce (branch w : Set C.supp)).Walk y₁ y₂),
        (H.induce (((branch w).image Subtype.val : Finset V) : Set V)).Reachable
          ⟨y₁.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y₁.2)⟩
          ⟨y₂.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y₂.2)⟩ by
      have hr := hl q
      have ha' : (⟨xa.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxa)⟩ :
          (((branch w).image Subtype.val : Finset V) : Set V)) = a := Subtype.ext ha_eq
      have hb' : (⟨xb.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxb)⟩ :
          (((branch w).image Subtype.val : Finset V) : Set V)) = b := Subtype.ext hb_eq
      rwa [ha', hb'] at hr
    intro y₁ y₂ r
    induction r with
    | nil => exact Reachable.refl _
    | @cons u₁ u₂ u₃ h12 _ ihr =>
      have hadj : (H.induce (((branch w).image Subtype.val : Finset V) : Set V)).Adj
          ⟨u₁.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ u₁.2)⟩
          ⟨u₂.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ u₂.2)⟩ := h12
      exact hadj.reachable.trans ihr
  · intro w₁ w₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hv2
    exact Finset.disjoint_left.mp (hdisj w₁ w₂ hne) hx₁ (Subtype.ext heq ▸ hx₂)
  · intro w₁ w₂ hadj
    obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := hedge w₁ w₂ hadj
    exact ⟨x₁.1, Finset.mem_image_of_mem _ hx₁, x₂.1, Finset.mem_image_of_mem _ hx₂, h12⟩

/-! ### 3. `K_{2, p}`-minor-free graphs have asymptotic dimension at most `1` -/

private lemma connected_K2p_minorFree_colorable {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) {p R : ℕ} (hp : 1 ≤ p) (hR : 1 ≤ R)
    (hfree : ¬ IsMinorOf (completeBipartite 2 p) H) :
    IsColorableBounded (graphPower H R) H 2 (p * (8 * R + 7)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := hconn.nonempty
  let W : ℕ := 2 * R + 2
  have hW_pos : 0 < W := by omega
  let c : V → Fin 2 := fun v => ⟨(H.dist v₀ v / W) % 2, Nat.mod_lt _ (by decide)⟩
  rw [isColorableBounded_iff]
  refine ⟨c, fun col u v hreach => ?_⟩
  obtain ⟨q⟩ := hreach
  have hquot_const : ∀ {a b : {x : V // c x = col}}
      (w : ((graphPower H R).induce {x : V | c x = col}).Walk a b),
      H.dist v₀ a.1 / W = H.dist v₀ b.1 / W ∧
      ∃ (pH : H.Walk a.1 b.1), ∀ z ∈ pH.support,
        (H.dist v₀ a.1 / W) * W - R ≤ H.dist v₀ z ∧
        H.dist v₀ z < (H.dist v₀ a.1 / W + 1) * W + R := by
    intro a b w
    induction w with
    | @nil a0 =>
      refine ⟨rfl, Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      have h1 : (H.dist v₀ a0.1 / W) * W ≤ H.dist v₀ a0.1 := Nat.div_mul_le_self _ _
      have h2 : H.dist v₀ a0.1 < (H.dist v₀ a0.1 / W + 1) * W := by
        have := Nat.div_add_mod (H.dist v₀ a0.1) W
        have := Nat.mod_lt (H.dist v₀ a0.1) hW_pos
        nlinarith
      exact ⟨Nat.sub_le_of_le_add (h1.trans (Nat.le_add_right _ _)),
        h2.trans_le (Nat.le_add_right _ _)⟩
    | @cons x y z hxy _ ih =>
      have hdist_xy : H.dist x.1 y.1 ≤ R := by
        have hed : H.edist x.1 y.1 ≤ (R : ℕ∞) := (graphPower_adj.mp hxy).2
        rw [← (hconn x.1 y.1).coe_dist_eq_edist, Nat.cast_le] at hed
        exact hed
      have htri1 := hconn.dist_triangle (u := v₀) (v := x.1) (w := y.1)
      have htri2 := hconn.dist_triangle (u := v₀) (v := y.1) (w := x.1)
      rw [H.dist_comm (u := y.1) (v := x.1)] at htri2
      have hpar : (H.dist v₀ x.1 / W) % 2 = (H.dist v₀ y.1 / W) % 2 := by
        have hcx := congrArg Fin.val x.2
        have hcy := congrArg Fin.val y.2
        exact hcx.trans hcy.symm
      have hq_eq : H.dist v₀ x.1 / W = H.dist v₀ y.1 / W := by
        have hx1 := Nat.div_add_mod (H.dist v₀ x.1) W
        have hx2 := Nat.mod_lt (H.dist v₀ x.1) hW_pos
        have hy1 := Nat.div_add_mod (H.dist v₀ y.1) W
        have hy2 := Nat.mod_lt (H.dist v₀ y.1) hW_pos
        have hW_eq : W = 2 * R + 2 := rfl
        set qx := H.dist v₀ x.1 / W
        set qy := H.dist v₀ y.1 / W
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hgap : qx + 2 ≤ qy := by omega
          have hmul : W * (qx + 2) ≤ W * qy := Nat.mul_le_mul_left W hgap
          have hmul' : W * (qx + 2) = W * qx + 2 * W := by ring
          omega
        · have hgap : qy + 2 ≤ qx := by omega
          have hmul : W * (qy + 2) ≤ W * qx := Nat.mul_le_mul_left W hgap
          have hmul' : W * (qy + 2) = W * qy + 2 * W := by ring
          omega
      obtain ⟨p_step, hp_step⟩ := hconn.exists_walk_length_eq_dist x.1 y.1
      obtain ⟨hih_q, p_rest, hp_rest⟩ := ih
      refine ⟨hq_eq.trans hih_q, p_step.append p_rest, fun s hs => ?_⟩
      rw [Walk.support_append] at hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · have hdist_xs : H.dist x.1 s ≤ R := by
          let htake := p_step.takeUntil s hs1
          have hle1 : H.dist x.1 s ≤ htake.length := H.dist_le htake
          have hle2 : htake.length ≤ p_step.length := Walk.length_takeUntil_le_length p_step hs1
          omega
        have ht1 := hconn.dist_triangle (u := v₀) (v := x.1) (w := s)
        have ht2 := hconn.dist_triangle (u := v₀) (v := s) (w := x.1)
        rw [H.dist_comm (u := s) (v := x.1)] at ht2
        have hx1 := Nat.div_add_mod (H.dist v₀ x.1) W
        have hx2 := Nat.mod_lt (H.dist v₀ x.1) hW_pos
        have hmul : (H.dist v₀ x.1 / W) * W = W * (H.dist v₀ x.1 / W) := mul_comm _ _
        have hmul2 : (H.dist v₀ x.1 / W + 1) * W = W * (H.dist v₀ x.1 / W) + W := by ring
        omega
      · have hs' : s ∈ p_rest.support := List.mem_of_mem_tail hs2
        have hb := hp_rest s hs'
        rwa [hq_eq]
  obtain ⟨hq_uv, pH, hpH⟩ := hquot_const q
  rw [← (hconn u.1 v.1).coe_dist_eq_edist, Nat.cast_le]
  set m := H.dist v₀ u.1 / W
  by_cases hm0 : m = 0
  · have hu_lt : H.dist v₀ u.1 < W := by
      have h1 := Nat.div_add_mod (H.dist v₀ u.1) W
      have h2 := Nat.mod_lt (H.dist v₀ u.1) hW_pos
      have hm0' : H.dist v₀ u.1 / W = 0 := hm0
      rw [hm0'] at h1; omega
    have hv_lt : H.dist v₀ v.1 < W := by
      have hqv : H.dist v₀ v.1 / W = 0 := hq_uv.symm.trans hm0
      have h1 := Nat.div_add_mod (H.dist v₀ v.1) W
      have h2 := Nat.mod_lt (H.dist v₀ v.1) hW_pos
      rw [hqv] at h1; omega
    have htri := hconn.dist_triangle (u := u.1) (v := v₀) (w := v.1)
    rw [H.dist_comm (u := u.1) (v := v₀)] at htri
    have hW_eq : W = 2 * R + 2 := rfl
    nlinarith
  · by_contra hgt_le
    have hgt : p * (8 * R + 7) < H.dist u.1 v.1 := Nat.lt_of_not_ge hgt_le
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hW_eq : W = 2 * R + 2 := rfl
    have hcut_pos : 0 < m * W - R - 1 := by
      have : 2 * R + 2 ≤ m * W := by rw [hW_eq]; nlinarith
      omega
    let Z₁ : Finset V := Finset.univ.filter fun z => H.dist v₀ z < m * W - R - 1
    have hZ₁_conn : Z₁.Nonempty ∧ (H.induce (Z₁ : Set V)).Connected :=
      bfsBall_connected hconn v₀ (m * W - R - 1) hcut_pos
    let Z₂ : Finset V := pH.support.toFinset
    have hZ₂_ne : Z₂.Nonempty := ⟨u.1, List.mem_toFinset.mpr (Walk.start_mem_support pH)⟩
    have hZ₂_conn : (H.induce (Z₂ : Set V)).Connected := by
      have hreach_u : ∀ {a b : V} (r : H.Walk a b),
          (∀ z ∈ r.support, z ∈ Z₂) →
          ∀ (ha : a ∈ Z₂) (hb : b ∈ Z₂),
            (H.induce (Z₂ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b r
        induction r with
        | nil => intro _ ha hb; exact Reachable.refl _
        | @cons x y z hxy r' ih =>
          intro hsub hx hz
          have hy : y ∈ Z₂ := hsub y (List.mem_cons_of_mem _ r'.start_mem_support)
          have hadj : (H.induce (Z₂ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          exact hadj.reachable.trans (ih (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) hy hz)
      have hto_u : ∀ x : (Z₂ : Set V),
          (H.induce (Z₂ : Set V)).Reachable ⟨u.1, List.mem_toFinset.mpr (Walk.start_mem_support pH)⟩
            x := by
        intro ⟨x, hx⟩
        have hx' : x ∈ pH.support := List.mem_toFinset.mp hx
        exact hreach_u (pH.takeUntil x hx')
          (fun z hz => List.mem_toFinset.mpr (Walk.support_takeUntil_subset_support pH hx' hz))
          (List.mem_toFinset.mpr (Walk.start_mem_support pH)) hx
      exact @Connected.mk _ _ (fun a b => (hto_u a).symm.trans (hto_u b))
        ⟨⟨u.1, List.mem_toFinset.mpr (Walk.start_mem_support pH)⟩⟩
    have hZ₁Z₂_disj : Disjoint Z₁ Z₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2
      have h2 := (hpH z (List.mem_toFinset.mp hz2)).1
      omega
    have hex_x : ∀ j : Fin p, ∃ x ∈ pH.support, H.dist u.1 x = j.1 * (8 * R + 7) := by
      intro j
      refine walk_exists_dist_eq hconn pH (j.1 * (8 * R + 7)) ?_
      have hj : j.1 + 1 ≤ p := j.2
      nlinarith
    let x : Fin p → V := fun j => Classical.choose (hex_x j)
    have hx_mem : ∀ j : Fin p, x j ∈ pH.support := fun j => (Classical.choose_spec (hex_x j)).1
    have hx_dist : ∀ j : Fin p, H.dist u.1 (x j) = j.1 * (8 * R + 7) :=
      fun j => (Classical.choose_spec (hex_x j)).2
    let cut : ℕ := m * W - R - 1
    let d_j : Fin p → ℕ := fun j => H.dist v₀ (x j) - cut
    have hcut_lt : ∀ j : Fin p, cut < H.dist v₀ (x j) := fun j => by
      have h1 := (hpH (x j) (hx_mem j)).1
      dsimp only [cut]; omega
    have hdj_pos : ∀ j : Fin p, 1 ≤ d_j j := fun j => by
      have := hcut_lt j; dsimp only [d_j]; omega
    have hdj_le : ∀ j : Fin p, d_j j ≤ 4 * R + 3 := fun j => by
      have h1 := (hpH (x j) (hx_mem j)).1
      have h2 := (hpH (x j) (hx_mem j)).2
      have hmul : (m + 1) * W = m * W + (2 * R + 2) := by rw [hW_eq]; ring
      dsimp only [d_j, cut]
      omega
    have hdj_le_dist : ∀ j : Fin p, d_j j ≤ H.dist v₀ (x j) := fun j => Nat.sub_le _ _
    let chain : Fin p → ℕ → V := fun j t => (bfsPar hconn v₀)^[t] (x j)
    have hchain_dist : ∀ (j : Fin p) (t : ℕ), t ≤ d_j j →
        H.dist v₀ (chain j t) = H.dist v₀ (x j) - t := fun j t ht => by
      have h := bfsPar_iterate_dist hconn v₀ (x j) t (ht.trans (hdj_le_dist j))
      change H.dist v₀ ((bfsPar hconn v₀)^[t] (x j)) = H.dist v₀ (x j) - t
      omega
    have hchain_ge_cut : ∀ (j : Fin p) (t : ℕ), t ≤ d_j j → cut ≤ H.dist v₀ (chain j t) := by
      intro j t ht
      have h1 := hchain_dist j t ht
      have h2 := hcut_lt j
      have h3 : d_j j = H.dist v₀ (x j) - cut := rfl
      omega
    have hchain_end_dist : ∀ j : Fin p, H.dist v₀ (chain j (d_j j)) = cut := fun j => by
      have h1 := hchain_dist j (d_j j) le_rfl
      have h2 := hcut_lt j
      have h3 : d_j j = H.dist v₀ (x j) - cut := rfl
      omega
    have hchain_end_notZ₂ : ∀ j : Fin p, chain j (d_j j) ∉ Z₂ := by
      intro j hmem
      have h1 := (hpH (chain j (d_j j)) (List.mem_toFinset.mp hmem)).1
      have h2 := hchain_end_dist j
      dsimp only [cut] at h2
      omega
    let S_j : Fin p → Finset ℕ := fun j =>
      (Finset.range (d_j j + 1)).filter fun t => chain j t ∈ Z₂
    have hSj_ne : ∀ j : Fin p, (S_j j).Nonempty := fun j =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        List.mem_toFinset.mpr (hx_mem j)⟩⟩
    let tLast : Fin p → ℕ := fun j => (S_j j).max' (hSj_ne j)
    have htLast_le : ∀ j : Fin p, tLast j ≤ d_j j := fun j => by
      have hmem := Finset.max'_mem (S_j j) (hSj_ne j)
      have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      change (S_j j).max' (hSj_ne j) ≤ d_j j
      omega
    have htLast_mem : ∀ j : Fin p, chain j (tLast j) ∈ Z₂ := fun j =>
      (Finset.mem_filter.mp (Finset.max'_mem (S_j j) (hSj_ne j))).2
    have htLast_lt : ∀ j : Fin p, tLast j < d_j j := fun j => by
      have hle := htLast_le j
      by_contra hge
      have heq : tLast j = d_j j := by omega
      exact hchain_end_notZ₂ j (heq ▸ htLast_mem j)
    have hgt_tLast_notZ₂ : ∀ (j : Fin p) (t : ℕ), tLast j < t → t ≤ d_j j → chain j t ∉ Z₂ := by
      intro j t hlt hle hmem
      have hmem' : t ∈ S_j j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
      have hle' : t ≤ tLast j := Finset.le_max' (S_j j) t hmem'
      omega
    let Y : Fin p → Finset V := fun j => (Finset.Icc (tLast j + 1) (d_j j)).image (chain j)
    have hY_ne : ∀ j : Fin p, (Y j).Nonempty := fun j =>
      ⟨chain j (d_j j), Finset.mem_image.mpr
        ⟨d_j j, Finset.mem_Icc.mpr ⟨htLast_lt j, le_rfl⟩, rfl⟩⟩
    have hY_conn : ∀ j : Fin p, (H.induce (Y j : Set V)).Connected := by
      intro j
      have hstep : ∀ t : ℕ, tLast j + 1 ≤ t → t < d_j j →
          H.Adj (chain j t) (chain j (t + 1)) := by
        intro t _ hlt
        have hdt := hchain_ge_cut j t (by omega)
        have hne : chain j t ≠ v₀ := by
          intro h; rw [h, H.dist_self] at hdt; dsimp only [cut] at hdt; omega
        have heq_next : chain j (t + 1) = bfsPar hconn v₀ (chain j t) :=
          Function.iterate_succ_apply' (bfsPar hconn v₀) t (x j)
        rw [heq_next]
        exact (bfsPar_adj hconn hne).symm
      have hreach_start : ∀ (k : ℕ) (hk : tLast j + 1 + k ≤ d_j j),
          (H.induce (Y j : Set V)).Reachable
            ⟨chain j (tLast j + 1), Finset.mem_image.mpr
              ⟨tLast j + 1, Finset.mem_Icc.mpr ⟨le_rfl, htLast_lt j⟩, rfl⟩⟩
            ⟨chain j (tLast j + 1 + k), Finset.mem_image.mpr
              ⟨tLast j + 1 + k, Finset.mem_Icc.mpr ⟨by omega, hk⟩, rfl⟩⟩ := by
        intro k
        induction k with
        | zero => intro _; exact Reachable.refl _
        | succ k ih =>
          intro hk
          have hadj : (H.induce (Y j : Set V)).Adj
              ⟨chain j (tLast j + 1 + k), Finset.mem_image.mpr
                ⟨tLast j + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
              ⟨chain j (tLast j + 1 + (k + 1)), Finset.mem_image.mpr
                ⟨tLast j + 1 + (k + 1), Finset.mem_Icc.mpr ⟨by omega, hk⟩, rfl⟩⟩ :=
            hstep (tLast j + 1 + k) (by omega) (by omega)
          exact (ih (by omega)).trans hadj.reachable
      have hto_base : ∀ a : (Y j : Set V),
          (H.induce (Y j : Set V)).Reachable
            ⟨chain j (tLast j + 1), Finset.mem_image.mpr
              ⟨tLast j + 1, Finset.mem_Icc.mpr ⟨le_rfl, htLast_lt j⟩, rfl⟩⟩ a := by
        intro ⟨a, ha⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have heq : tLast j + 1 + (t - (tLast j + 1)) = t := by omega
        have hr := hreach_start (t - (tLast j + 1)) (by omega)
        convert hr using 1
        exact Subtype.ext (congrArg (chain j) heq.symm)
      exact @Connected.mk _ _ (fun a b => (hto_base a).symm.trans (hto_base b))
        ⟨⟨chain j (tLast j + 1), Finset.mem_image.mpr
          ⟨tLast j + 1, Finset.mem_Icc.mpr ⟨le_rfl, htLast_lt j⟩, rfl⟩⟩⟩
    have hY_disj_Z₁ : ∀ j : Fin p, Disjoint (Y j) Z₁ := by
      intro j; rw [Finset.disjoint_left]
      intro z hzY hz1
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzY
      have hdt := hchain_ge_cut j t (Finset.mem_Icc.mp ht).2
      have h1 := (Finset.mem_filter.mp hz1).2
      dsimp only [cut] at hdt; omega
    have hY_disj_Z₂ : ∀ j : Fin p, Disjoint (Y j) Z₂ := by
      intro j; rw [Finset.disjoint_left]
      intro z hzY hz2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzY
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      exact hgt_tLast_notZ₂ j t (by omega) ht2 hz2
    have hY_disj_Y : ∀ i j : Fin p, i ≠ j → Disjoint (Y i) (Y j) := by
      intro i j hij; rw [Finset.disjoint_left]
      intro z hzi hzj
      obtain ⟨ti, hti, rfl⟩ := Finset.mem_image.mp hzi
      obtain ⟨tj, htj, heq⟩ := Finset.mem_image.mp hzj
      have hdi : H.dist (x i) (chain i ti) ≤ 4 * R + 3 :=
        (bfsPar_iterate_dist_le hconn v₀ (x i) ti
          ((Finset.mem_Icc.mp hti).2.trans (hdj_le_dist i))).trans
          ((Finset.mem_Icc.mp hti).2.trans (hdj_le i))
      have hdj : H.dist (x j) (chain i ti) ≤ 4 * R + 3 := by
        rw [← heq]
        exact (bfsPar_iterate_dist_le hconn v₀ (x j) tj
          ((Finset.mem_Icc.mp htj).2.trans (hdj_le_dist j))).trans
          ((Finset.mem_Icc.mp htj).2.trans (hdj_le j))
      have htri_ij := hconn.dist_triangle (u := x i) (v := chain i ti) (w := x j)
      rw [H.dist_comm (u := chain i ti) (v := x j)] at htri_ij
      have htri_u1 := hconn.dist_triangle (u := u.1) (v := x i) (w := x j)
      have htri_u2 := hconn.dist_triangle (u := u.1) (v := x j) (w := x i)
      rw [H.dist_comm (u := x j) (v := x i)] at htri_u2
      have hxi := hx_dist i
      have hxj := hx_dist j
      have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hlt
      · have h1 : i.1 + 1 ≤ j.1 := hlt
        nlinarith
      · have h1 : j.1 + 1 ≤ i.1 := hlt
        nlinarith
    let branch : Fin 2 ⊕ Fin p → Finset V := fun w =>
      match w with
      | Sum.inl ⟨0, _⟩ => Z₁
      | Sum.inl ⟨1, _⟩ => Z₂
      | Sum.inr j => Y j
    apply hfree
    refine isMinorOf_iff.mpr ⟨branch, ?_, ?_, ?_⟩
    · intro w
      cases w with
      | inl i =>
        fin_cases i
        · exact hZ₁_conn
        · exact ⟨hZ₂_ne, hZ₂_conn⟩
      | inr j => exact ⟨hY_ne j, hY_conn j⟩
    · intro w₁ w₂ hne
      cases w₁ with
      | inl i₁ =>
        fin_cases i₁
        · cases w₂ with
          | inl i₂ =>
            fin_cases i₂
            · exact absurd rfl hne
            · exact hZ₁Z₂_disj
          | inr j => exact (hY_disj_Z₁ j).symm
        · cases w₂ with
          | inl i₂ =>
            fin_cases i₂
            · exact hZ₁Z₂_disj.symm
            · exact absurd rfl hne
          | inr j => exact (hY_disj_Z₂ j).symm
      | inr j₁ =>
        cases w₂ with
        | inl i₂ =>
          fin_cases i₂
          · exact hY_disj_Z₁ j₁
          · exact hY_disj_Z₂ j₁
        | inr j₂ => exact hY_disj_Y j₁ j₂ (fun h => hne (congrArg Sum.inr h))
    · intro w₁ w₂ hadj
      have hEdge_Z₁_Y : ∀ j : Fin p, ∃ a ∈ Z₁, ∃ b ∈ Y j, H.Adj a b := by
        intro j
        have hdt := hchain_end_dist j
        have hne0 : chain j (d_j j) ≠ v₀ := by
          intro h; rw [h, H.dist_self] at hdt; dsimp only [cut] at hdt; omega
        have hpar_Z₁ : bfsPar hconn v₀ (chain j (d_j j)) ∈ Z₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := bfsPar_dist hconn hne0; dsimp only [cut] at hdt; omega
        exact ⟨bfsPar hconn v₀ (chain j (d_j j)), hpar_Z₁, chain j (d_j j),
          Finset.mem_image.mpr ⟨d_j j, Finset.mem_Icc.mpr ⟨htLast_lt j, le_rfl⟩, rfl⟩,
          bfsPar_adj hconn hne0⟩
      have hEdge_Z₂_Y : ∀ j : Fin p, ∃ a ∈ Z₂, ∃ b ∈ Y j, H.Adj a b := by
        intro j
        have hdt := hchain_ge_cut j (tLast j) (le_of_lt (htLast_lt j))
        have hne0 : chain j (tLast j) ≠ v₀ := by
          intro h; rw [h, H.dist_self] at hdt; dsimp only [cut] at hdt; omega
        have hAdj : H.Adj (chain j (tLast j)) (chain j (tLast j + 1)) := by
          have heq_next : chain j (tLast j + 1) = bfsPar hconn v₀ (chain j (tLast j)) :=
            Function.iterate_succ_apply' (bfsPar hconn v₀) (tLast j) (x j)
          rw [heq_next]
          exact (bfsPar_adj hconn hne0).symm
        exact ⟨chain j (tLast j), htLast_mem j, chain j (tLast j + 1),
          Finset.mem_image.mpr ⟨tLast j + 1, Finset.mem_Icc.mpr ⟨le_rfl, htLast_lt j⟩, rfl⟩, hAdj⟩
      cases w₁ with
      | inl i₁ =>
        cases w₂ with
        | inl _ => simp [completeBipartite_adj] at hadj
        | inr j =>
          fin_cases i₁
          · exact hEdge_Z₁_Y j
          · exact hEdge_Z₂_Y j
      | inr j =>
        cases w₂ with
        | inl i₂ =>
          fin_cases i₂
          · obtain ⟨a, ha, b, hb, hab⟩ := hEdge_Z₁_Y j
            exact ⟨b, hb, a, ha, hab.symm⟩
          · obtain ⟨a, ha, b, hb, hab⟩ := hEdge_Z₂_Y j
            exact ⟨b, hb, a, ha, hab.symm⟩
        | inr _ => simp [completeBipartite_adj] at hadj

/-- Every finite `K_{2, p}`-minor-free graph (`p ≥ 1`) has `H^R` `2`-colorable
`(p * (8 * R + 7))`-bounded in `H`. -/
theorem K2p_minorFree_colorable {V : Type*} [Finite V] {H : SimpleGraph V}
    {p R : ℕ} (hp : 1 ≤ p) (hR : 1 ≤ R)
    (hfree : ¬ IsMinorOf (completeBipartite 2 p) H) :
    IsColorableBounded (graphPower H R) H 2 (p * (8 * R + 7)) := by
  refine isColorableBounded_of_components fun C => ?_
  exact connected_K2p_minorFree_colorable C.connected_toSimpleGraph hp hR
    fun hminor => hfree (isMinorOf_of_connectedComponent C hminor)

end

end Papers.arxiv_2507_04960
