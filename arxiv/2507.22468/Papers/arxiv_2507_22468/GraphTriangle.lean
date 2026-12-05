module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2507_22468.GraphRigid

/-!
# Auxiliary Triangle Graph `G_f` and Two-Reference-Vertex Graphs

This module formalizes the auxiliary non-collinear triangle graph `G_f` (`\eqref{gf.def}`),
sufficient connectivity conditions for graph conjugate phase retrieval (Theorem 2.2
`\label{connect.pr.suff.thm1}`), and conjugate phase retrieval on two-reference-vertex graphs
(Theorem 2.4 `\label{thm.reference}`) from Section 2 of Cheng, Wu, and Xian (`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.Triangle` and
  `Papers.arxiv_2507_22468.nonCollinearTriangleGraph`: 3-cliques of `G` and the auxiliary graph
  `G_f` whose edges join distinct 3-cliques sharing a non-collinear edge of `f`.
* `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_triangle_cover_reachable`,
  `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_preconnected_nonCollinearTriangleGraph`, and
  `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_connected_nonCollinearTriangleGraph`:
  connectivity sufficiency for graph conjugate phase retrieval.
* `Papers.arxiv_2507_22468.twoReferenceGraph`,
  `Papers.arxiv_2507_22468.preconnected_nonCollinearTriangleGraph_twoReferenceGraph`,
  `Papers.arxiv_2507_22468.connected_nonCollinearTriangleGraph_twoReferenceGraph`,
  `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_twoReferenceGraph`, and
  `Papers.arxiv_2507_22468.not_connected_nonCollinearTriangleGraph_twoReferenceGraph_fin_two`:
  two-reference-vertex graphs and `|V| = 2` 3-clique nonemptiness sharpness check.

## Source correspondence

* Section 2, `\eqref{gf.def}`, Theorem 2.2, and Theorem 2.4 in
  `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_22468

/-! ### Auxiliary triangle graph `G_f` -/

/-- A triangle (3-clique) in a simple graph `G`. -/
abbrev Triangle {V : Type*} (G : SimpleGraph V) :=
  { t : Finset V // G.IsNClique 3 t }

/-- The auxiliary triangle graph `G_f` of a complex-valued signal `f : V → ℂ` on a simple graph
`G`: vertices are 3-cliques of `G`, and two distinct 3-cliques are adjacent when they share an edge
of `G` whose endpoints carry non-collinear values of `f`. -/
def nonCollinearTriangleGraph {V : Type*} (G : SimpleGraph V) (f : V → ℂ) :
    SimpleGraph (Triangle G) where
  Adj t₁ t₂ :=
    t₁ ≠ t₂ ∧
      ∃ u ∈ t₁.1, ∃ v ∈ t₁.1,
        u ∈ t₂.1 ∧ v ∈ t₂.1 ∧ G.Adj u v ∧ NonCollinear (f u) (f v)
  symm := ⟨fun _ _ ⟨hne, u, hu₁, v, hv₁, hu₂, hv₂, hadj, hnc⟩ ↦
    ⟨hne.symm, u, hu₂, v, hv₂, hu₁, hv₁, hadj, hnc⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem nonCollinearTriangleGraph_adj_def {V : Type*} (G : SimpleGraph V) (f : V → ℂ)
    (t₁ t₂ : Triangle G) :
    (nonCollinearTriangleGraph G f).Adj t₁ t₂ =
      (t₁ ≠ t₂ ∧
        ∃ u ∈ t₁.1, ∃ v ∈ t₁.1,
          u ∈ t₂.1 ∧ v ∈ t₂.1 ∧ G.Adj u v ∧ NonCollinear (f u) (f v)) := by rfl

@[simp, grind =]
theorem nonCollinearTriangleGraph_adj_iff {V : Type*} (G : SimpleGraph V) (f : V → ℂ)
    (t₁ t₂ : Triangle G) :
    (nonCollinearTriangleGraph G f).Adj t₁ t₂ ↔
      t₁ ≠ t₂ ∧
        ∃ u ∈ t₁.1, ∃ v ∈ t₁.1,
          u ∈ t₂.1 ∧ v ∈ t₂.1 ∧ G.Adj u v ∧ NonCollinear (f u) (f v) := by rfl

/-- The two-reference-vertex simple graph on `V` with reference vertices `k` and `l`: two distinct
vertices are adjacent if at least one of them is `k` or `l`. -/
def twoReferenceGraph {V : Type*} (k l : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u = k ∨ u = l ∨ v = k ∨ v = l)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rcases h with rfl | rfl | rfl | rfl <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem twoReferenceGraph_adj_def {V : Type*} (k l u v : V) :
    (twoReferenceGraph k l).Adj u v = (u ≠ v ∧ (u = k ∨ u = l ∨ v = k ∨ v = l)) := by rfl

@[simp, grind =]
theorem twoReferenceGraph_adj_iff {V : Type*} (k l u v : V) :
    (twoReferenceGraph k l).Adj u v ↔ u ≠ v ∧ (u = k ∨ u = l ∨ v = k ∨ v = l) := by rfl

/-! ### Propagation across non-collinear edges and Theorem 2.2 -/

private theorem eq_of_re_im_inner_eq {z w u v : ℂ} (hnc : NonCollinear u v)
    (hu : z.re * u.re + z.im * u.im = w.re * u.re + w.im * u.im)
    (hv : z.re * v.re + z.im * v.im = w.re * v.re + w.im * v.im) :
    z = w := by
  have hdet : u.re * v.im - v.re * u.im ≠ 0 := by
    rw [sub_ne_zero]
    exact (nonCollinear_iff_re_mul_im_ne u v).mp hnc
  have h1 : (z.re - w.re) * u.re + (z.im - w.im) * u.im = 0 := by linarith
  have h2 : (z.re - w.re) * v.re + (z.im - w.im) * v.im = 0 := by linarith
  have hre : (z.re - w.re) * (u.re * v.im - v.re * u.im) = 0 := by
    calc
      (z.re - w.re) * (u.re * v.im - v.re * u.im)
          = ((z.re - w.re) * u.re + (z.im - w.im) * u.im) * v.im -
            ((z.re - w.re) * v.re + (z.im - w.im) * v.im) * u.im := by ring
      _ = 0 := by rw [h1, h2]; ring
  have him : (z.im - w.im) * (u.re * v.im - v.re * u.im) = 0 := by
    calc
      (z.im - w.im) * (u.re * v.im - v.re * u.im)
          = ((z.re - w.re) * v.re + (z.im - w.im) * v.im) * u.re -
            ((z.re - w.re) * u.re + (z.im - w.im) * u.im) * v.re := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hre0 : z.re - w.re = 0 := (mul_eq_zero.mp hre).resolve_right hdet
  have him0 : z.im - w.im = 0 := (mul_eq_zero.mp him).resolve_right hdet
  apply Complex.ext <;> linarith

private theorem re_im_inner_eq_of_norm_sub {a b c d : ℂ}
    (ha : ‖a‖ = ‖c‖) (hb : ‖b‖ = ‖d‖) (hab : ‖a - b‖ = ‖c - d‖) :
    a.re * b.re + a.im * b.im = c.re * d.re + c.im * d.im := by
  have h1 : ‖a - b‖ ^ 2 = ‖toEuclidean2 a - toEuclidean2 b‖ ^ 2 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have h2 : ‖c - d‖ ^ 2 = ‖toEuclidean2 c - toEuclidean2 d‖ ^ 2 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hsq : ‖toEuclidean2 a‖ ^ 2 - 2 * ⟪toEuclidean2 a, toEuclidean2 b⟫_ℝ +
      ‖toEuclidean2 b‖ ^ 2 =
      ‖toEuclidean2 c‖ ^ 2 - 2 * ⟪toEuclidean2 c, toEuclidean2 d⟫_ℝ +
      ‖toEuclidean2 d‖ ^ 2 := by
    rw [← norm_sub_sq_real, ← norm_sub_sq_real, ← h1, ← h2, hab]
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ha, hb] at hsq
  have hin : ⟪toEuclidean2 a, toEuclidean2 b⟫_ℝ = ⟪toEuclidean2 c, toEuclidean2 d⟫_ℝ := by linarith
  simpa only [inner_toEuclidean2] using hin

private theorem eq_on_clique_of_eq_on_nonCollinear_pair {V : Type*} {G : SimpleGraph V}
    {f g : V → ℂ}
    (hnorm : ∀ n, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m}, G.Adj n m → ‖f n - f m‖ = ‖g n - g m‖)
    {s : Finset V} (hs : G.IsClique (s : Set V))
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) (hnc : NonCollinear (f u) (f v))
    (hfu : f u = g u) (hfv : f v = g v) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  by_cases hxu : x = u
  · subst hxu; exact hfu
  by_cases hxv : x = v
  · subst hxv; exact hfv
  have hiu := re_im_inner_eq_of_norm_sub (hnorm x) (hnorm u) (hdiff (hs hx hu hxu))
  have hiv := re_im_inner_eq_of_norm_sub (hnorm x) (hnorm v) (hdiff (hs hx hv hxv))
  rw [← hfu] at hiu; rw [← hfv] at hiv
  exact eq_of_re_im_inner_eq hnc hiu hiv

private theorem exists_conjugatePhaseEquiv_eq_on_pair {V : Type*} {f g : V → ℂ} {u v : V}
    (hnorm_u : ‖f u‖ = ‖g u‖) (hnorm_v : ‖f v‖ = ‖g v‖) (hdiff_uv : ‖f u - f v‖ = ‖g u - g v‖) :
    ∃ g' : V → ℂ, ConjugatePhaseEquiv g' g ∧ f u = g' u ∧ f v = g' v := by
  have h2 : ConjugatePhaseEquiv (fun i : Fin 2 ↦ if i = 0 then f u else f v)
      (fun i : Fin 2 ↦ if i = 0 then g u else g v) := by
    refine conjugatePhaseEquiv_of_complete ?_ ?_
    · intro i; fin_cases i <;> simpa using ‹_›
    · intro i j _; fin_cases i <;> fin_cases j <;> simp [hdiff_uv, norm_sub_rev]
  rw [conjugatePhaseEquiv_iff] at h2
  obtain ⟨α, h | h⟩ := h2
  · exact ⟨fun x ↦ Complex.exp (Complex.I * (α : ℂ)) * g x,
      (conjugatePhaseEquiv_iff _ _).mpr ⟨α, Or.inl fun _ ↦ rfl⟩,
      by simpa using h 0, by simpa using h 1⟩
  · exact ⟨fun x ↦ Complex.exp (Complex.I * (α : ℂ)) * star (g x),
      (conjugatePhaseEquiv_iff _ _).mpr ⟨α, Or.inr fun _ ↦ rfl⟩,
      by simpa using h 0, by simpa using h 1⟩

private theorem eq_on_triangle_of_walk {V : Type*} {G : SimpleGraph V} {f g : V → ℂ}
    (hnorm : ∀ n, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m}, G.Adj n m → ‖f n - f m‖ = ‖g n - g m‖)
    {t₁ t₂ : Triangle G} (w : (nonCollinearTriangleGraph G f).Walk t₁ t₂)
    (ht₁ : ∀ x ∈ t₁.1, f x = g x) :
    ∀ x ∈ t₂.1, f x = g x := by
  induction w with
  | nil => exact ht₁
  | @cons a b c hab _ ih =>
    apply ih
    obtain ⟨_, u, hu₁, v, hv₁, hu₂, hv₂, _, hnc⟩ := hab
    exact eq_on_clique_of_eq_on_nonCollinear_pair hnorm hdiff b.2.isClique hu₂ hv₂ hnc
      (ht₁ u hu₁) (ht₁ v hv₁)

/-- Walk-based conjugate phase retrieval from a single seeded non-collinear edge in a base
3-clique `t₀` reaching a triangle covering every vertex in `V`. -/
theorem conjugatePhaseEquiv_of_triangle_cover_reachable {V : Type*} {G : SimpleGraph V}
    {f g : V → ℂ} (t₀ : Triangle G) {u v : V} (hu : u ∈ t₀.1) (hv : v ∈ t₀.1)
    (hadj : G.Adj u v) (hnc : NonCollinear (f u) (f v))
    (hcover : ∀ n : V, ∃ t : Triangle G, n ∈ t.1 ∧ (nonCollinearTriangleGraph G f).Reachable t₀ t)
    (hnorm : ∀ n : V, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, G.Adj n m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g := by
  obtain ⟨g', hg'g, hfu, hfv⟩ :=
    exists_conjugatePhaseEquiv_eq_on_pair (hnorm u) (hnorm v) (hdiff hadj)
  have hnorm' : ∀ n, ‖f n‖ = ‖g' n‖ := fun n ↦ (hnorm n).trans (hg'g.norm_eq n).symm
  have hdiff' : ∀ {n m}, G.Adj n m → ‖f n - f m‖ = ‖g' n - g' m‖ := fun hadj' ↦
    (hdiff hadj').trans (hg'g.sub_norm_eq _ _).symm
  have ht₀ : ∀ x ∈ t₀.1, f x = g' x :=
    eq_on_clique_of_eq_on_nonCollinear_pair hnorm' hdiff' t₀.2.isClique hu hv hnc hfu hfv
  have hfg' : f = g' := funext fun n ↦ by
    obtain ⟨t, hn, hr⟩ := hcover n
    obtain ⟨wt⟩ := hr
    exact eq_on_triangle_of_walk hnorm' hdiff' wt ht₀ n hn
  exact hfg' ▸ hg'g

/-- Sufficient condition for conjugate phase retrieval on an arbitrary simple graph `G`
(preconnected triangle-graph formulation): if every vertex belongs to a 3-clique and the auxiliary
triangle graph `G_f` is preconnected, then `f` is determined up to a global unimodular constant and
conjugation by its vertex norms and edge difference norms. -/
theorem conjugatePhaseEquiv_of_preconnected_nonCollinearTriangleGraph {V : Type*}
    {G : SimpleGraph V} {f g : V → ℂ}
    (hcover : ∀ n : V, ∃ t : Triangle G, n ∈ t.1)
    (hconn : (nonCollinearTriangleGraph G f).Preconnected)
    (hnorm : ∀ n : V, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, G.Adj n m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g := by
  by_cases hsub : Subsingleton (Triangle G)
  · refine conjugatePhaseEquiv_of_complete hnorm fun {n m} hnm ↦ ?_
    obtain ⟨t₁, hn⟩ := hcover n
    obtain ⟨t₂, hm⟩ := hcover m
    have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
    subst ht
    exact hdiff (t₁.2.isClique hn hm hnm)
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨t₁, t₂, hne⟩ := hsub
    obtain ⟨w⟩ := hconn t₁ t₂
    cases w with
    | nil => exact (hne rfl).elim
    | @cons _ b _ hab _ =>
      obtain ⟨_, u, hu₁, v, hv₁, _, _, hadj, hnc⟩ := hab
      exact conjugatePhaseEquiv_of_triangle_cover_reachable t₁ hu₁ hv₁ hadj hnc
        (fun n ↦ let ⟨t, hn⟩ := hcover n; ⟨t, hn, hconn t₁ t⟩) hnorm hdiff

/-- Sufficient condition for conjugate phase retrieval on an arbitrary simple graph `G`: if every
vertex lies in a 3-clique and the auxiliary triangle graph `G_f` is connected, then `f` is
determined up to a global unimodular constant and conjugation by its vertex norms and edge
difference norms. -/
theorem conjugatePhaseEquiv_of_connected_nonCollinearTriangleGraph {V : Type*}
    {G : SimpleGraph V} {f g : V → ℂ}
    (hcover : ∀ n : V, ∃ t : Triangle G, n ∈ t.1)
    (hconn : (nonCollinearTriangleGraph G f).Connected)
    (hnorm : ∀ n : V, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, G.Adj n m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g :=
  conjugatePhaseEquiv_of_preconnected_nonCollinearTriangleGraph hcover hconn.preconnected
    hnorm hdiff

/-! ### Two-reference-vertex graph -/

private theorem twoReferenceGraph_mem_of_not_other {V : Type*} {k l a b c : V}
    (h1 : (twoReferenceGraph k l).Adj a b)
    (h2 : (twoReferenceGraph k l).Adj a c)
    (h3 : (twoReferenceGraph k l).Adj b c) :
    k = a ∨ k = b ∨ k = c := by
  by_contra hnk
  push Not at hnk
  obtain ⟨hak, hbk, hck⟩ := hnk
  have h1' : a = l ∨ b = l := by
    rcases h1.2 with h | h | h | h <;> [exact (hak h.symm).elim; exact Or.inl h;
      exact (hbk h.symm).elim; exact Or.inr h]
  have h2' : a = l ∨ c = l := by
    rcases h2.2 with h | h | h | h <;> [exact (hak h.symm).elim; exact Or.inl h;
      exact (hck h.symm).elim; exact Or.inr h]
  have h3' : b = l ∨ c = l := by
    rcases h3.2 with h | h | h | h <;> [exact (hbk h.symm).elim; exact Or.inl h;
      exact (hck h.symm).elim; exact Or.inr h]
  rcases h1' with rfl | rfl
  · rcases h3' with rfl | rfl
    · exact h1.1 rfl
    · exact h2.1 rfl
  · rcases h2' with rfl | rfl
    · exact h1.1 rfl
    · exact h3.1 rfl

private theorem twoReferenceGraph_triangle_contains_refs {V : Type*} {k l : V}
    {t : Triangle (twoReferenceGraph k l)} :
    k ∈ t.1 ∧ l ∈ t.1 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, ht⟩ := SimpleGraph.is3Clique_iff.mp t.2
  have hswap : twoReferenceGraph k l = twoReferenceGraph l k := by
    ext u v; simp only [twoReferenceGraph_adj_iff]; tauto
  have hk := twoReferenceGraph_mem_of_not_other hab hac hbc
  have hl := twoReferenceGraph_mem_of_not_other (hswap ▸ hab) (hswap ▸ hac) (hswap ▸ hbc)
  rw [ht]
  constructor
  · rcases hk with rfl | rfl | rfl <;> simp
  · rcases hl with rfl | rfl | rfl <;> simp

/-- For the two-reference-vertex graph with distinct reference vertices `k ≠ l` carrying
non-collinear values, the auxiliary triangle graph `G_f` is preconnected (in fact complete). -/
theorem preconnected_nonCollinearTriangleGraph_twoReferenceGraph {V : Type*} {k l : V}
    {f : V → ℂ} (hkl : k ≠ l) (hnc : NonCollinear (f k) (f l)) :
    (nonCollinearTriangleGraph (twoReferenceGraph k l) f).Preconnected := by
  intro t₁ t₂
  by_cases h : t₁ = t₂
  · subst h; exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    obtain ⟨hk₁, hl₁⟩ := twoReferenceGraph_triangle_contains_refs (t := t₁)
    obtain ⟨hk₂, hl₂⟩ := twoReferenceGraph_triangle_contains_refs (t := t₂)
    exact ⟨h, k, hk₁, l, hl₁, hk₂, hl₂, ⟨hkl, Or.inl rfl⟩, hnc⟩

/-- For the two-reference-vertex graph with distinct reference vertices `k ≠ l` carrying
non-collinear values and at least one third vertex `w ∉ {k, l}`, the auxiliary triangle graph
`G_f` is connected. -/
theorem connected_nonCollinearTriangleGraph_twoReferenceGraph {V : Type*} {k l : V}
    {f : V → ℂ} (hkl : k ≠ l) (hnc : NonCollinear (f k) (f l))
    (hthird : ∃ w : V, w ≠ k ∧ w ≠ l) :
    (nonCollinearTriangleGraph (twoReferenceGraph k l) f).Connected := by
  classical
  obtain ⟨w, hwk, hwl⟩ := hthird
  have hne : Nonempty (Triangle (twoReferenceGraph k l)) :=
    ⟨⟨{w, k, l}, SimpleGraph.is3Clique_triple_iff.mpr
      ⟨⟨hwk, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨hwl, Or.inr (Or.inr (Or.inr rfl))⟩,
        ⟨hkl, Or.inl rfl⟩⟩⟩⟩
  exact ⟨preconnected_nonCollinearTriangleGraph_twoReferenceGraph hkl hnc⟩

/-- Conjugate phase retrieval on the two-reference-vertex graph: if `k ≠ l` and `f k`, `f l` are
non-collinear, then `f` is determined up to global phase and conjugation by its vertex norms and
edge difference norms on `twoReferenceGraph k l`. -/
theorem conjugatePhaseEquiv_of_twoReferenceGraph {V : Type*} {k l : V} {f g : V → ℂ}
    (hkl : k ≠ l) (hnc : NonCollinear (f k) (f l))
    (hnorm : ∀ n : V, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, (twoReferenceGraph k l).Adj n m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g := by
  classical
  by_cases hthird : ∃ w : V, w ≠ k ∧ w ≠ l
  · refine conjugatePhaseEquiv_of_connected_nonCollinearTriangleGraph ?_
      (connected_nonCollinearTriangleGraph_twoReferenceGraph hkl hnc hthird) hnorm hdiff
    let mkTri : ∀ w : V, w ≠ k → w ≠ l → Triangle (twoReferenceGraph k l) :=
      fun w hwk hwl ↦ ⟨{w, k, l}, SimpleGraph.is3Clique_triple_iff.mpr
        ⟨⟨hwk, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨hwl, Or.inr (Or.inr (Or.inr rfl))⟩,
          ⟨hkl, Or.inl rfl⟩⟩⟩
    intro n
    by_cases hnk : n = k
    · obtain ⟨w, hwk, hwl⟩ := hthird; exact ⟨mkTri w hwk hwl, by simp [mkTri, hnk]⟩
    · by_cases hnl : n = l
      · obtain ⟨w, hwk, hwl⟩ := hthird; exact ⟨mkTri w hwk hwl, by simp [mkTri, hnl]⟩
      · exact ⟨mkTri n hnk hnl, by simp [mkTri]⟩
  · push Not at hthird
    refine conjugatePhaseEquiv_of_complete hnorm fun {n m} hnm ↦ ?_
    apply hdiff; refine ⟨hnm, ?_⟩
    by_cases hnk : n = k
    · exact Or.inl hnk
    · exact Or.inr (Or.inl (hthird n hnk))

/-- Hypothesis-sharpness check for 3-clique nonemptiness on two-reference graphs: on `Fin 2` with
`k = 0 ≠ 1 = l` and signal `![1, Complex.I]`, the edge `(0, 1)` is non-collinear, while
`twoReferenceGraph 0 1` contains no 3-cliques so `G_f` has empty vertex set and is not connected. -/
theorem not_connected_nonCollinearTriangleGraph_twoReferenceGraph_fin_two :
    let f : Fin 2 → ℂ := ![1, Complex.I]
    (0 : Fin 2) ≠ 1 ∧
    NonCollinear (f 0) (f 1) ∧
    ¬ (nonCollinearTriangleGraph (twoReferenceGraph (0 : Fin 2) 1) f).Connected := by
  intro f
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hnc : NonCollinear (f 0) (f 1) := by
    rw [nonCollinear_iff]
    intro h
    have him := congrArg Complex.im h
    simp [f] at him
    norm_num at him
  refine ⟨h01, hnc, fun hconn ↦ ?_⟩
  obtain ⟨t⟩ := hconn.nonempty
  have hcard : t.1.card = 3 := t.2.card_eq
  have hle : t.1.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  omega

end Papers.arxiv_2507_22468

end
