module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "Incidence Gain Graphs and
   Generalized Quadrangles", arXiv:2502.01805, https://arxiv.org/abs/2502.01805. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.SpectralGraph.GainSwitching
public import PaperLib.Geometry.GeneralizedPolygon.Basic
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Incidence Gain Graphs, Generalized Polygons, Linear Spaces, and Steiner Systems

Foundational definitions for incidence structures, Levi incidence gain graphs with backwards walk
gains, `SimpleGraph.GainGraph` equivalence, potential switching, non-thick generalized `n`-gons
and generalized quadrangles, ovoids, linear spaces, and arbitrary-cardinal Steiner systems.

## Main declarations

- `Papers.«arxiv-2502.01805».IsIncidenceStructure`, `IncidenceEdge`, `walkWord`, `walkGain`,
  `switchGainFun`, `conjElem`, `toGainGraph`, `ofGainGraph`, `gainGraphEquiv`.
- `Papers.«arxiv-2502.01805».IsWeakGeneralizedPolygon`, `IsWeakGeneralizedQuadrangle`, `IsFirm`,
  `IsThick`, `IsOvoid`, `IsLinearSpace`, `IsSteinerSystem`.

## Source correspondence

- `main.tex` (`arXiv:2502.01805v1`), §1.1 (`main.tex:38-86`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01805

universe u v w z

/-! ### Incidence structures, incidence edges, gain functions, and switching -/
/-- An incidence structure `(P, L)` has nonempty points, nonempty lines, and nonempty incidence. -/
class IsIncidenceStructure (P : Type u) (L : Type v) [Membership P L] : Prop where
  /-- The point set is nonempty. -/
  nonempty_points : Nonempty P
  /-- The line set is nonempty. -/
  nonempty_lines : Nonempty L
  /-- The incidence relation is nonempty. -/
  exists_mem : ∃ (p : P) (l : L), p ∈ l
/-- Explicit characterization of `IsIncidenceStructure`. -/
@[simp] lemma isIncidenceStructure_iff {P : Type u} {L : Type v} [Membership P L] :
    IsIncidenceStructure P L ↔ Nonempty P ∧ Nonempty L ∧ ∃ (p : P) (l : L), p ∈ l :=
  ⟨fun h ↦ ⟨h.nonempty_points, h.nonempty_lines, h.exists_mem⟩, fun ⟨hp, hl, hm⟩ ↦ ⟨hp, hl, hm⟩⟩
/-- Oriented edge set of `Configuration.leviGraph P L`, oriented from line `b` to point `p`. -/
abbrev IncidenceEdge (P : Type u) (L : Type v) [Membership P L] : Type (max u v) :=
  { x : L × P // x.2 ∈ x.1 }
/-- Construct an oriented line-to-point edge from `p ∈ b`. -/
@[simp] def incidenceEdge {P : Type u} {L : Type v} [Membership P L] {b : L} {p : P} (h : p ∈ b)
  : IncidenceEdge P L := ⟨(b, p), h⟩
/-- Backwards word in `FreeGroup (IncidenceEdge P L)` attached to a walk `w` in
`Configuration.leviGraph P L` (line-to-point `+1`, point-to-line `-1`, reversed order). -/
def walkWord {P : Type u} {L : Type v} [Membership P L] :
    ∀ {u v : P ⊕ L}, (Configuration.leviGraph P L).Walk u v → FreeGroup (IncidenceEdge P L)
  | _, _, .nil => 1
  | .inr b, _, .cons (v := .inl p) h w => walkWord w * FreeGroup.of ⟨(b, p), h⟩
  | .inl p, _, .cons (v := .inr b) h w => walkWord w * (FreeGroup.of ⟨(b, p), h⟩)⁻¹
  | .inl _, _, .cons (v := .inl _) h _ => False.elim h
  | .inr _, _, .cons (v := .inr _) h _ => False.elim h
/-- `walkWord` of the trivial walk is `1`. -/
@[simp] lemma walkWord_nil {P : Type u} {L : Type v} [Membership P L] (u : P ⊕ L) :
    walkWord (.nil : (Configuration.leviGraph P L).Walk u u) = 1 := rfl
/-- `walkWord` of a forward step from line `b` to point `p`. -/
@[simp] lemma walkWord_cons_inr_inl {P : Type u} {L : Type v} [Membership P L] {b : L} {p : P}
  {v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj (.inr b) (.inl p))
    (w : (Configuration.leviGraph P L).Walk (.inl p) v) :
    walkWord (.cons h w) = walkWord w * FreeGroup.of ⟨(b, p), h⟩ := rfl
/-- `walkWord` of a backward step from point `p` to line `b`. -/
@[simp] lemma walkWord_cons_inl_inr {P : Type u} {L : Type v} [Membership P L] {p : P} {b : L}
  {v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj (.inl p) (.inr b))
    (w : (Configuration.leviGraph P L).Walk (.inr b) v) :
    walkWord (.cons h w) = walkWord w * (FreeGroup.of ⟨(b, p), h⟩)⁻¹ := rfl
/-- `walkWord` reverses order on walk concatenation. -/
@[simp] lemma walkWord_append {P : Type u} {L : Type v} [Membership P L] {u v z : P ⊕ L}
    (w₁ : (Configuration.leviGraph P L).Walk u v) (w₂ : (Configuration.leviGraph P L).Walk v z) :
    walkWord (w₁.append w₂) = walkWord w₂ * walkWord w₁ := by
  induction w₁ with
  | nil => simp
  | @cons x y z' h w₁ ih =>
    rcases x with p | b <;> rcases y with q | b'
    · exact False.elim h
    · simp [SimpleGraph.Walk.cons_append, ih, mul_assoc]
    · simp [SimpleGraph.Walk.cons_append, ih, mul_assoc]
    · exact False.elim h
/-- Reversing a walk inverts its `walkWord`. -/
@[simp] lemma walkWord_reverse {P : Type u} {L : Type v} [Membership P L] {u v : P ⊕ L}
  (w : (Configuration.leviGraph P L).Walk u v) :
    walkWord w.reverse = (walkWord w)⁻¹ := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    rcases x with p | b <;> rcases y with q | b'
    · exact False.elim h
    · rw [SimpleGraph.Walk.reverse_cons, walkWord_append, ih]
      change (walkWord (.cons h.symm .nil)) * (walkWord w)⁻¹ =
        (walkWord w * (FreeGroup.of ⟨(b', p), h⟩)⁻¹)⁻¹
      simp [walkWord_cons_inr_inl, mul_inv_rev]
    · rw [SimpleGraph.Walk.reverse_cons, walkWord_append, ih]
      change (walkWord (.cons h.symm .nil)) * (walkWord w)⁻¹ =
        (walkWord w * FreeGroup.of ⟨(b, q), h⟩)⁻¹
      simp [walkWord_cons_inl_inr, mul_inv_rev]
    · exact False.elim h
/-- Backwards gain `φ_w` of a walk `w` in the incidence graph under gain homomorphism `φ`. -/
def walkGain {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {u v : P ⊕ L}
    (w : (Configuration.leviGraph P L).Walk u v) : G := φ (walkWord w)
/-- Definitional unfolding of `walkGain`. -/
lemma walkGain_def {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {u v : P ⊕ L}
    (w : (Configuration.leviGraph P L).Walk u v) : walkGain φ w = φ (walkWord w) := rfl
/-- `walkGain` of the trivial walk is `1`. -/
@[simp] lemma walkGain_nil {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
  (φ : FreeGroup (IncidenceEdge P L) →* G)
    (u : P ⊕ L) : walkGain φ (.nil : (Configuration.leviGraph P L).Walk u u) = 1 := by
  simp [walkGain_def]
/-- `walkGain` of a forward step from line `b` to point `p`. -/
@[simp] lemma walkGain_cons_inr_inl {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G] (φ : FreeGroup (IncidenceEdge P L) →* G)
    {b : L} {p : P} {v : P ⊕ L} (h : (Configuration.leviGraph P L).Adj (.inr b) (.inl p))
    (w : (Configuration.leviGraph P L).Walk (.inl p) v) :
    walkGain φ (.cons h w) = walkGain φ w * φ (FreeGroup.of ⟨(b, p), h⟩) := by simp [walkGain_def]
/-- `walkGain` of a backward step from point `p` to line `b`. -/
@[simp] lemma walkGain_cons_inl_inr {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G] (φ : FreeGroup (IncidenceEdge P L) →* G)
    {p : P} {b : L} {v : P ⊕ L} (h : (Configuration.leviGraph P L).Adj (.inl p) (.inr b))
    (w : (Configuration.leviGraph P L).Walk (.inr b) v) :
    walkGain φ (.cons h w) = walkGain φ w * (φ (FreeGroup.of ⟨(b, p), h⟩))⁻¹ := by
  simp [walkGain_def]
/-- `walkGain` reverses multiplication order on walk concatenation. -/
@[simp] lemma walkGain_append {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
  (φ : FreeGroup (IncidenceEdge P L) →* G)
    {u v z : P ⊕ L} (w₁ : (Configuration.leviGraph P L).Walk u v)
    (w₂ : (Configuration.leviGraph P L).Walk v z) :
    walkGain φ (w₁.append w₂) = walkGain φ w₂ * walkGain φ w₁ := by simp [walkGain_def]
/-- Reversing a walk inverts its `walkGain`. -/
@[simp] lemma walkGain_reverse {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
  (φ : FreeGroup (IncidenceEdge P L) →* G)
    {u v : P ⊕ L} (w : (Configuration.leviGraph P L).Walk u v) :
    walkGain φ w.reverse = (walkGain φ w)⁻¹ := by simp [walkGain_def]
/-- Switching `φ` by `f : P ⊕ L → G`, sending `e = bp` to `f (.inl p) * φ e * (f (.inr b))⁻¹`. -/
def switchGainFun {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (f : P ⊕ L → G) : FreeGroup (IncidenceEdge P L) →* G :=
  FreeGroup.lift fun e ↦ f (.inl e.1.2) * φ (FreeGroup.of e) * (f (.inr e.1.1))⁻¹
/-- Definitional unfolding of `switchGainFun`. -/
lemma switchGainFun_def {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) :
    switchGainFun φ f =
      FreeGroup.lift fun e ↦ f (.inl e.1.2) * φ (FreeGroup.of e) * (f (.inr e.1.1))⁻¹ := rfl
/-- Evaluation of `switchGainFun φ f` on an oriented line-to-point generator. -/
@[simp] lemma switchGainFun_apply_of {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) (e : IncidenceEdge P L) :
    switchGainFun φ f (FreeGroup.of e) =
      f (.inl e.1.2) * φ (FreeGroup.of e) * (f (.inr e.1.1))⁻¹ := FreeGroup.lift_apply_of
/-- Walk gain under switching satisfies `walkGain (switchGainFun φ f) w = f v * walkGain φ w *
(f u)⁻¹`. -/
theorem walkGain_switchGainFun {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (f : P ⊕ L → G) {u v : P ⊕ L} (w : (Configuration.leviGraph P L).Walk u v) :
    walkGain (switchGainFun φ f) w = f v * walkGain φ w * (f u)⁻¹ := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    rcases x with p | b <;> rcases y with q | b'
    · exact False.elim h
    · simp only [walkGain_cons_inl_inr, ih, switchGainFun_apply_of, mul_inv_rev, inv_inv]; group
    · simp only [walkGain_cons_inr_inl, ih, switchGainFun_apply_of]; group
    · exact False.elim h
/-- View `φ : FreeGroup (IncidenceEdge P L) →* G` as a canonical `SimpleGraph.GainGraph` on
`Configuration.leviGraph P L`. -/
@[reducible] def toGainGraph {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
  (φ : FreeGroup (IncidenceEdge P L) →* G) :
    SimpleGraph.GainGraph (P ⊕ L) G where
  graph := Configuration.leviGraph P L
  gain
    | ⟨(.inr b, .inl p), h⟩ => φ (FreeGroup.of ⟨(b, p), h⟩)
    | ⟨(.inl p, .inr b), h⟩ => (φ (FreeGroup.of ⟨(b, p), h⟩))⁻¹
    | ⟨(.inl _, .inl _), h⟩ => False.elim h
    | ⟨(.inr _, .inr _), h⟩ => False.elim h
  gain_symm := by
    rintro ⟨⟨x, y⟩, h⟩
    rcases x with p | b <;> rcases y with q | b'
    · exact False.elim h
    · simp [inv_inv]
    · rfl
    · exact False.elim h
/-- Recover a gain homomorphism from a `SimpleGraph.GainGraph` on `Configuration.leviGraph P L`. -/
def ofGainGraph {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
    (Γ : SimpleGraph.GainGraph (P ⊕ L) G)
    (hgraph : Γ.graph = Configuration.leviGraph P L) : FreeGroup (IncidenceEdge P L) →* G :=
  FreeGroup.lift fun e ↦ Γ.gain ⟨(.inr e.1.1, .inl e.1.2), hgraph ▸ e.2⟩
/-- Underlying graph of `toGainGraph φ` is `Configuration.leviGraph P L`. -/
@[simp] lemma toGainGraph_graph {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
  (φ : FreeGroup (IncidenceEdge P L) →* G) :
    (toGainGraph φ).graph = Configuration.leviGraph P L := rfl
/-- Gain assigned by `toGainGraph φ` to a line-to-point dart. -/
@[simp] lemma toGainGraph_gain_inr_inl {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {b : L} {p : P}
    (h : (Configuration.leviGraph P L).Adj (.inr b) (.inl p)) :
    (toGainGraph φ).gain ⟨(.inr b, .inl p), h⟩ = φ (FreeGroup.of ⟨(b, p), h⟩) := rfl
/-- Gain assigned by `toGainGraph φ` to a point-to-line dart. -/
@[simp] lemma toGainGraph_gain_inl_inr {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {p : P} {b : L}
    (h : (Configuration.leviGraph P L).Adj (.inl p) (.inr b)) :
    (toGainGraph φ).gain ⟨(.inl p, .inr b), h⟩ = (φ (FreeGroup.of ⟨(b, p), h⟩))⁻¹ := rfl
/-- Evaluation of `ofGainGraph Γ hgraph` on a line-to-point generator. -/
@[simp] lemma ofGainGraph_apply_of {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G]
  (Γ : SimpleGraph.GainGraph (P ⊕ L) G)
    (hgraph : Γ.graph = Configuration.leviGraph P L) (e : IncidenceEdge P L) :
    ofGainGraph Γ hgraph (FreeGroup.of e) =
      Γ.gain ⟨(.inr e.1.1, .inl e.1.2), hgraph ▸ e.2⟩ := FreeGroup.lift_apply_of
/-- Left inverse of `toGainGraph` via `ofGainGraph`. -/
@[simp] lemma ofGainGraph_toGainGraph {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ofGainGraph (toGainGraph φ) (toGainGraph_graph φ) = φ := by ext e; simp [ofGainGraph_apply_of]
/-- Right inverse of `ofGainGraph` via `toGainGraph`. -/
@[simp] lemma toGainGraph_ofGainGraph {P : Type u} {L : Type v} [Membership P L] {G : Type w}
  [Group G]
    (Γ : SimpleGraph.GainGraph (P ⊕ L) G) (hgraph : Γ.graph = Configuration.leviGraph P L) :
    toGainGraph (ofGainGraph Γ hgraph) = Γ := by
  apply SimpleGraph.GainGraph.ext hgraph.symm
  rintro ⟨⟨x, y⟩, h⟩
  rcases x with p | b <;> rcases y with q | b'
  · exact False.elim h
  · have h' : Γ.graph.Adj (.inl p) (.inr b') := hgraph.symm ▸ h
    have hs : (⟨(.inl p, .inr b'), h'⟩ : Γ.graph.Dart).symm =
        ⟨(.inr b', .inl p), hgraph ▸ (h : p ∈ b')⟩ := rfl
    rw [toGainGraph_gain_inl_inr, ofGainGraph_apply_of, ← hs, Γ.gain_symm_apply, inv_inv]
  · simp [ofGainGraph_apply_of]
  · exact False.elim h
/-- Canonical equivalence between gain homomorphisms on `IncidenceEdge P L` and
`SimpleGraph.GainGraph` structures over `Configuration.leviGraph P L`. -/
def gainGraphEquiv {P : Type u} {L : Type v} [Membership P L] {G : Type w} [Group G] :
    (FreeGroup (IncidenceEdge P L) →* G) ≃
      { Γ : SimpleGraph.GainGraph (P ⊕ L) G // Γ.graph = Configuration.leviGraph P L } where
  toFun φ := ⟨toGainGraph φ, toGainGraph_graph φ⟩
  invFun Γ := ofGainGraph Γ.1 Γ.2
  left_inv := ofGainGraph_toGainGraph
  right_inv Γ := Subtype.ext (toGainGraph_ofGainGraph Γ.1 Γ.2)
/-- Passing to `MulOpposite G` identifies backwards `walkGain φ w` with
`(toGainGraph _).walkGain w`. -/
theorem op_walkGain_eq_gainGraph_walkGain {P : Type u} {L : Type v} [Membership P L] {G : Type w}
    [Group G] (φ : FreeGroup (IncidenceEdge P L) →* G) {u v : P ⊕ L}
    (w : (Configuration.leviGraph P L).Walk u v) :
    MulOpposite.op (walkGain φ w) =
      (toGainGraph (FreeGroup.lift fun e ↦ MulOpposite.op (φ (FreeGroup.of e)))).walkGain w := by
  induction w with
  | nil => simp [SimpleGraph.GainGraph.walkGain_nil]
  | @cons x y z h w ih =>
    rcases x with p | b <;> rcases y with q | b'
    · exact False.elim h
    · simp [SimpleGraph.GainGraph.walkGain_cons, ih]
    · simp [SimpleGraph.GainGraph.walkGain_cons, ih]
    · exact False.elim h
/-- For abelian gain groups, `walkGain φ w` agrees directly with `(toGainGraph φ).walkGain w`. -/
theorem walkGain_eq_gainGraph_walkGain {P : Type u} {L : Type v} [Membership P L] {G : Type w}
    [CommGroup G] (φ : FreeGroup (IncidenceEdge P L) →* G) {u v : P ⊕ L}
    (w : (Configuration.leviGraph P L).Walk u v) :
    walkGain φ w = (toGainGraph φ).walkGain w := by
  induction w with
  | nil => simp [SimpleGraph.GainGraph.walkGain_nil]
  | @cons x y z h w ih =>
    rcases x with p | b <;> rcases y with q | b'
    · exact False.elim h
    · simp [SimpleGraph.GainGraph.walkGain_cons, ih, mul_comm]
    · simp [SimpleGraph.GainGraph.walkGain_cons, ih, mul_comm]
    · exact False.elim h
/-- Group conjugation `^h g = h * g * h⁻¹`. -/
def conjElem {G : Type u} [Group G] (h g : G) : G := h * g * h⁻¹
/-- Definitional unfolding of `conjElem`. -/
lemma conjElem_def {G : Type u} [Group G] (h g : G) : conjElem h g = h * g * h⁻¹ := rfl
/-- Characterization of left-action equation `(^h g) • lam = mu`. -/
@[simp] lemma conjElem_smul_eq_iff {G : Type u} {Λ : Type v} [Group G] [MulAction G Λ]
    (h g : G) (lam mu : Λ) : conjElem h g • lam = mu ↔ g • (h⁻¹ • lam) = h⁻¹ • mu := by
  rw [conjElem_def, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]
/-- Fixed-point invariance under conjugation: `lam` is fixed by `^h g` iff `h⁻¹ • lam` is fixed
by `g`. -/
lemma conjElem_smul_self_iff {G : Type u} {Λ : Type v} [Group G] [MulAction G Λ]
    (h g : G) (lam : Λ) : conjElem h g • lam = lam ↔ g • (h⁻¹ • lam) = h⁻¹ • lam :=
  conjElem_smul_eq_iff h g lam lam
/-! ### Generalized n-gons (non-thick), firmness/thickness, ovoids, linear spaces, Steiner -/
/-- An incidence structure `(P, L)` is a (not necessarily thick) *generalized `n`-gon* (`n ≥ 3`)
if every pair of vertices has distance at most `n` in `Configuration.leviGraph P L` and every pair
at distance `k < n` is joined by a unique walk of length `k`. -/
class IsWeakGeneralizedPolygon (P : Type u) (L : Type v) [Membership P L] (n : ℕ) : Prop extends
    IsIncidenceStructure P L where
  /-- Gonality `n` is at least `3`. -/
  three_le_gonality : 3 ≤ n
  /-- Every pair of vertices lies at distance at most `n`. -/
  edist_le : ∀ u v : P ⊕ L, (Configuration.leviGraph P L).edist u v ≤ n
  /-- Any two vertices at distance `k < n` admit a unique `k`-chain between them. -/
  existsUnique_walk_of_edist_eq : ∀ ⦃u v : P ⊕ L⦄ ⦃k : ℕ⦄,
    k < n → (Configuration.leviGraph P L).edist u v = k →
      ∃! w : (Configuration.leviGraph P L).Walk u v, w.length = k
/-- Explicit characterization of `IsWeakGeneralizedPolygon`. -/
@[simp] lemma isWeakGeneralizedPolygon_iff {P : Type u} {L : Type v} [Membership P L] {n : ℕ} :
    IsWeakGeneralizedPolygon P L n ↔ IsIncidenceStructure P L ∧ 3 ≤ n ∧
      (∀ u v : P ⊕ L, (Configuration.leviGraph P L).edist u v ≤ n) ∧
      (∀ ⦃u v : P ⊕ L⦄ ⦃k : ℕ⦄, k < n → (Configuration.leviGraph P L).edist u v = k →
        ∃! w : (Configuration.leviGraph P L).Walk u v, w.length = k) :=
  ⟨fun h ↦ ⟨h.toIsIncidenceStructure, h.three_le_gonality, h.edist_le,
    h.existsUnique_walk_of_edist_eq⟩,
   fun ⟨hI, h3, hd, hu⟩ ↦
     { toIsIncidenceStructure := hI, three_le_gonality := h3, edist_le := hd,
       existsUnique_walk_of_edist_eq := hu }⟩
/-- A (not necessarily thick) *generalized quadrangle* is a weak generalized `4`-gon. -/
abbrev IsWeakGeneralizedQuadrangle (P : Type u) (L : Type v) [Membership P L] : Prop :=
  IsWeakGeneralizedPolygon P L 4
/-- Unfold `IsWeakGeneralizedQuadrangle` to `IsWeakGeneralizedPolygon P L 4`. -/
lemma IsWeakGeneralizedQuadrangle.toIsWeakGeneralizedPolygon {P : Type u} {L : Type v}
    [Membership P L] [hQ : IsWeakGeneralizedQuadrangle P L] : IsWeakGeneralizedPolygon P L 4 := hQ
/-- An incidence configuration is *firm* if every element is incident with at least two others. -/
def IsFirm (P : Type u) (L : Type v) [Membership P L] : Prop :=
  ∀ u : P ⊕ L, ∃ v₁ v₂ : P ⊕ L, v₁ ≠ v₂ ∧
    (Configuration.leviGraph P L).Adj u v₁ ∧ (Configuration.leviGraph P L).Adj u v₂
/-- Definitional unfolding of `IsFirm`. -/
lemma isFirm_def {P : Type u} {L : Type v} [Membership P L] :
    IsFirm P L = ∀ u : P ⊕ L, ∃ v₁ v₂ : P ⊕ L, v₁ ≠ v₂ ∧
      (Configuration.leviGraph P L).Adj u v₁ ∧ (Configuration.leviGraph P L).Adj u v₂ := rfl
/-- An incidence configuration is *thick* if every element is incident with at least three
others. -/
def IsThick (P : Type u) (L : Type v) [Membership P L] : Prop :=
  ∀ u : P ⊕ L, ∃ v₁ v₂ v₃ : P ⊕ L, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    (Configuration.leviGraph P L).Adj u v₁ ∧ (Configuration.leviGraph P L).Adj u v₂ ∧
    (Configuration.leviGraph P L).Adj u v₃
/-- Definitional unfolding of `IsThick`. -/
lemma isThick_def {P : Type u} {L : Type v} [Membership P L] :
    IsThick P L = ∀ u : P ⊕ L, ∃ v₁ v₂ v₃ : P ⊕ L, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (Configuration.leviGraph P L).Adj u v₁ ∧ (Configuration.leviGraph P L).Adj u v₂ ∧
      (Configuration.leviGraph P L).Adj u v₃ := rfl
/-- Any configuration with at least `3` points per line and `3` lines per point is `IsThick`. -/
lemma IsThick.of_three_le {P : Type u} {L : Type v} [Membership P L]
    (hpts : ∀ l : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃)
    (hlns : ∀ p : P, ∃ l₁ l₂ l₃ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) :
    IsThick P L := by
  rintro (p | l)
  · obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hlns p
    exact ⟨.inr l₁, .inr l₂, .inr l₃, fun h ↦ h₁₂ (Sum.inr.inj h),
      fun h ↦ h₁₃ (Sum.inr.inj h), fun h ↦ h₂₃ (Sum.inr.inj h),
      Configuration.leviGraph_adj_inl_inr.mpr h₁, Configuration.leviGraph_adj_inl_inr.mpr h₂,
      Configuration.leviGraph_adj_inl_inr.mpr h₃⟩
  · obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hpts l
    exact ⟨.inl p₁, .inl p₂, .inl p₃, fun h ↦ h₁₂ (Sum.inl.inj h),
      fun h ↦ h₁₃ (Sum.inl.inj h), fun h ↦ h₂₃ (Sum.inl.inj h),
      Configuration.leviGraph_adj_inr_inl.mpr h₁, Configuration.leviGraph_adj_inr_inl.mpr h₂,
      Configuration.leviGraph_adj_inr_inl.mpr h₃⟩
/-- Every generalized quadrangle is `IsThick`. -/
lemma Configuration.IsGeneralizedQuadrangle.toIsThick {P : Type u} {L : Type v} [Membership P L]
    [hQ : Configuration.IsGeneralizedQuadrangle P L] : IsThick P L :=
  IsThick.of_three_le hQ.three_le_pointsOn hQ.three_le_linesThrough
/-- Every generalized polygon is `IsThick`. -/
lemma Configuration.IsGeneralizedPolygon.toIsThick {P : Type u} {L : Type v} [Membership P L]
    {n : ℕ} [hG : Configuration.IsGeneralizedPolygon P L n] : IsThick P L :=
  IsThick.of_three_le hG.three_le_pointsOn hG.three_le_linesThrough
private lemma walk_map_symm_map_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {u v : V₂} (w : G₂.Walk u v) : ((w.map e.symm.toHom).map e.toHom).copy
      (e.apply_symm_apply u) (e.apply_symm_apply v) = w := by
  have hcopy : ∀ {u₁ u₂ v₁ v₂ : V₂} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : G₂.Walk u₁ v₁),
      (p.copy hu hv).darts = p.darts := by rintro _ _ _ _ rfl rfl _; rfl
  apply SimpleGraph.Walk.darts_injective
  rw [hcopy, SimpleGraph.Walk.darts_map, SimpleGraph.Walk.darts_map, List.map_map]
  simpa using List.map_congr_left (g := id) (l := w.darts) fun d _ ↦ by
    ext <;> simp [e.apply_symm_apply]
/-- An incidence isomorphism transports `IsIncidenceStructure`. -/
lemma Iso.isIncidenceStructure {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Configuration.Iso P₁ L₁ P₂ L₂) [h : IsIncidenceStructure P₁ L₁] :
    IsIncidenceStructure P₂ L₂ where
  nonempty_points := let ⟨p⟩ := h.nonempty_points; ⟨e.pointEquiv p⟩
  nonempty_lines := let ⟨l⟩ := h.nonempty_lines; ⟨e.lineEquiv l⟩
  exists_mem := by
    obtain ⟨p, l, hmem⟩ := h.exists_mem
    exact ⟨e.pointEquiv p, e.lineEquiv l, e.mem_iff.mpr hmem⟩
/-- An incidence isomorphism transports `IsWeakGeneralizedPolygon`. -/
lemma Iso.isWeakGeneralizedPolygon {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {n : ℕ} (e : Configuration.Iso P₁ L₁ P₂ L₂) [h : IsWeakGeneralizedPolygon P₁ L₁ n] :
    IsWeakGeneralizedPolygon P₂ L₂ n where
  toIsIncidenceStructure := @Iso.isIncidenceStructure _ _ _ _ _ _ e h.toIsIncidenceStructure
  three_le_gonality := h.three_le_gonality
  edist_le u v := by
    have heq := e.leviGraphIso.edist_eq (e.leviGraphIso.symm u) (e.leviGraphIso.symm v)
    rw [e.leviGraphIso.apply_symm_apply, e.leviGraphIso.apply_symm_apply] at heq
    rw [heq]
    exact h.edist_le (e.leviGraphIso.symm u) (e.leviGraphIso.symm v)
  existsUnique_walk_of_edist_eq {u v k} hk hed := by
    have heq := e.leviGraphIso.edist_eq (e.leviGraphIso.symm u) (e.leviGraphIso.symm v)
    rw [e.leviGraphIso.apply_symm_apply, e.leviGraphIso.apply_symm_apply] at heq
    have hed' : (Configuration.leviGraph P₁ L₁).edist
        (e.leviGraphIso.symm u) (e.leviGraphIso.symm v) = k := heq.symm.trans hed
    obtain ⟨w, hw, huniq⟩ := h.existsUnique_walk_of_edist_eq hk hed'
    refine ⟨(w.map e.leviGraphIso.toHom).copy
      (e.leviGraphIso.apply_symm_apply u) (e.leviGraphIso.apply_symm_apply v),
      by simp [hw], fun w' hw' ↦ ?_⟩
    have hw'' : (w'.map e.leviGraphIso.symm.toHom).copy rfl rfl = w :=
      huniq ((w'.map e.leviGraphIso.symm.toHom).copy rfl rfl) (by simp [hw'])
    have hmap := congrArg (fun p ↦ (p.map e.leviGraphIso.toHom).copy
      (e.leviGraphIso.apply_symm_apply u) (e.leviGraphIso.apply_symm_apply v)) hw''
    exact (walk_map_symm_map_eq e.leviGraphIso w').symm.trans hmap
/-- Invariance of `IsWeakGeneralizedPolygon` under incidence isomorphism. -/
lemma Iso.isWeakGeneralizedPolygon_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] {n : ℕ} (e : Configuration.Iso P₁ L₁ P₂ L₂) :
    IsWeakGeneralizedPolygon P₁ L₁ n ↔ IsWeakGeneralizedPolygon P₂ L₂ n :=
  ⟨fun h ↦ @Iso.isWeakGeneralizedPolygon _ _ _ _ _ _ _ e h,
   fun h ↦ @Iso.isWeakGeneralizedPolygon _ _ _ _ _ _ _ e.symm h⟩
/-- Every weak generalized quadrangle is `Configuration.PartialLinear`. -/
lemma IsWeakGeneralizedQuadrangle.toPartialLinear {P : Type u} {L : Type v} [Membership P L]
    [hQ : IsWeakGeneralizedQuadrangle P L] :
    Configuration.PartialLinear P L := by
  rw [Configuration.partialLinear_iff]
  intro p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
  by_contra hnot; push Not at hnot; obtain ⟨hp, hl⟩ := hnot
  let G := Configuration.leviGraph P L
  let w₁ : G.Walk (.inl p₁) (.inl p₂) := .cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₁)
      (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₁) .nil)
  let w₂ : G.Walk (.inl p₁) (.inl p₂) := .cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₂)
      (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₂) .nil)
  have hreach : G.Reachable (.inl p₁) (.inl p₂) := ⟨w₁⟩
  obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_inl_inl
    (hreach.exists_walk_length_eq_dist).choose
  have hdist_le : G.dist (.inl p₁) (.inl p₂) ≤ 2 := by
    have := G.dist_le w₁; simpa [w₁] using this
  have hdist_pos : 0 < G.dist (.inl p₁) (.inl p₂) := hreach.pos_dist_of_ne (by simp [hp])
  have hw0 := (hreach.exists_walk_length_eq_dist).choose_spec
  have hdist2 : G.dist (.inl p₁) (.inl p₂) = 2 := by omega
  have hed : G.edist (.inl p₁) (.inl p₂) = 2 := by rw [← hreach.coe_dist_eq_edist, hdist2]; rfl
  obtain ⟨_, _, huniq⟩ := hQ.existsUnique_walk_of_edist_eq (k := 2) (by decide) hed
  have heq : w₁ = w₂ := (huniq w₁ rfl).trans (huniq w₂ rfl).symm
  exact hl (by simpa [w₁, w₂] using congrArg (fun w : G.Walk (.inl p₁) (.inl p₂) ↦ w.getVert 1) heq)
/-- Every thick weak generalized quadrangle satisfies `Configuration.IsGeneralizedQuadrangle`. -/
theorem IsWeakGeneralizedQuadrangle.toIsGeneralizedQuadrangle {P : Type u} {L : Type v}
    [Membership P L] [hQ : IsWeakGeneralizedQuadrangle P L]
    (hpts : ∀ l : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃)
    (hlns : ∀ p : P, ∃ l₁ l₂ l₃ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) :
    Configuration.IsGeneralizedQuadrangle P L where
  toPartialLinear := IsWeakGeneralizedQuadrangle.toPartialLinear
  nonempty_points := hQ.toIsIncidenceStructure.nonempty_points
  three_le_pointsOn := hpts
  three_le_linesThrough := hlns
  existsUnique_proj {p l} hpl := by
    let G := Configuration.leviGraph P L
    have hed_le : G.edist (.inl p) (.inr l) ≤ 4 := hQ.edist_le (.inl p) (.inr l)
    have hreach : G.Reachable (.inl p) (.inr l) :=
      SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt hed_le (by decide)).ne
    obtain ⟨w₀, hw₀⟩ := hreach.exists_walk_length_eq_edist
    have hodd : Odd w₀.length := Configuration.odd_length_walk_leviGraph_inl_inr w₀
    have hne1 : w₀.length ≠ 1 := fun h1 ↦ hpl (w₀.adj_of_length_eq_one h1)
    have hle4 : w₀.length ≤ 4 := Nat.cast_le.mp (hw₀ ▸ hed_le)
    have hlen3 : w₀.length = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    have hed3 : G.edist (.inl p) (.inr l) = 3 := by rw [← hw₀, hlen3]; rfl
    obtain ⟨w, hwl, huniq⟩ := hQ.existsUnique_walk_of_edist_eq (k := 3) (by decide) hed3
    rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> simp at hwl
    rename_i v₁ v₂
    rcases v₁ with _ | m
    · exact False.elim ha
    rcases v₂ with q | _
    swap
    · exact False.elim hb
    refine ⟨q, ⟨hc, m, ha, hb⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦ ?_⟩
    let w' : G.Walk (.inl p) (.inr l) := .cons (Configuration.leviGraph_adj_inl_inr.mpr hpm')
        (.cons (Configuration.leviGraph_adj_inr_inl.mpr hq'm')
          (.cons (Configuration.leviGraph_adj_inl_inr.mpr hq'l) .nil))
    have heq := huniq w' rfl
    simpa [w'] using congrArg (fun u : G.Walk (.inl p) (.inr l) ↦ u.getVert 2) heq
/-- Every thick weak generalized quadrangle is a `Configuration.IsGeneralizedPolygon P L 4`. -/
theorem IsWeakGeneralizedQuadrangle.toIsGeneralizedPolygon {P : Type u} {L : Type v}
    [Membership P L] [hQ : IsWeakGeneralizedQuadrangle P L]
    (hpts : ∀ l : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃)
    (hlns : ∀ p : P, ∃ l₁ l₂ l₃ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) :
    Configuration.IsGeneralizedPolygon P L 4 :=
  Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
    (hQ := hQ.toIsGeneralizedQuadrangle hpts hlns)
private lemma walk_unique_of_isGeneralizedPolygon_four {P : Type u} {L : Type v} [Membership P L]
    [hG : Configuration.IsGeneralizedPolygon P L 4] {u v : P ⊕ L} {k : ℕ}
    (hk : k < 4) (hed : (Configuration.leviGraph P L).edist u v = k)
    (w₀ w : (Configuration.leviGraph P L).Walk u v) (hw₀ : w₀.length = k) (hw : w.length = k) :
    w = w₀ := by
  have hPL : Configuration.PartialLinear P L := hG.instPartialLinear
  have hGQ : Configuration.IsGeneralizedQuadrangle P L := hG.isGeneralizedQuadrangle
  interval_cases k
  · rcases w with _ | _ <;> simp at hw; rcases w₀ with _ | _ <;> simp at hw₀; rfl
  · rcases w with _ | ⟨a, _ | _⟩ <;> simp at hw; rcases w₀ with _ | ⟨a₀, _ | _⟩ <;> simp at hw₀; rfl
  · rcases w with _ | @⟨_, m, _, a, _ | ⟨b, _ | _⟩⟩ <;> simp at hw
    rcases w₀ with _ | @⟨_, m₀, _, a₀, _ | ⟨b₀, _ | _⟩⟩ <;> simp at hw₀
    have huv : u ≠ v := fun h ↦ by subst h; simp at hed
    rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
    · rcases m with _ | l; · exact False.elim a
      rcases m₀ with _ | l'
      · exact False.elim a₀
      obtain rfl := Configuration.PartialLinear.eq_of_ne_point
        (fun h ↦ huv (congrArg Sum.inl h)) a b a₀ b₀
      rfl
    · exact absurd (Configuration.odd_length_walk_inl_inr (.cons a (.cons b .nil))) (by simp)
    · exact absurd (Configuration.odd_length_walk_inr_inl (.cons a (.cons b .nil))) (by simp)
    · rcases m with p | _; swap; · exact False.elim a
      rcases m₀ with p' | _
      swap
      · exact False.elim a₀
      obtain rfl := Configuration.PartialLinear.eq_of_ne_line
        (fun h ↦ huv (congrArg Sum.inr h)) a a₀ b b₀
      rfl
  · rcases w with _ | @⟨_, x₁, _, a, _ | @⟨_, y₁, _, b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hw
    rcases w₀ with _ | @⟨_, x₂, _, a₀, _ | @⟨_, y₂, _, b₀, _ | ⟨c₀, _ | _⟩⟩⟩ <;> simp at hw₀
    have hnad : ¬ (Configuration.leviGraph P L).Adj u v := fun hadj ↦ by
      have hle : (Configuration.leviGraph P L).edist u v ≤ 1 := by
        simpa using (Configuration.leviGraph P L).edist_le hadj.toWalk
      rw [hed] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
    rcases u with p | l <;> rcases v with q | l₂
    · have hev : Even 3 := Configuration.even_length_walk_inl_inl (.cons a (.cons b (.cons c .nil)))
      exact absurd hev (by decide)
    · rcases x₁ with _ | m₁; · exact False.elim a
      rcases y₁ with q₁ | _
      swap
      · exact False.elim b
      rcases x₂ with _ | m₂
      · exact False.elim a₀
      rcases y₂ with q₂ | _
      swap
      · exact False.elim b₀
      obtain ⟨_, _, huniq⟩ := hGQ.existsUnique_proj (p := p) (l := l₂) hnad
      obtain rfl : q₁ = q₂ := (huniq q₁ ⟨c, m₁, a, b⟩).trans (huniq q₂ ⟨c₀, m₂, a₀, b₀⟩).symm
      obtain rfl := Configuration.PartialLinear.eq_of_ne_point
        (fun h : p = q₁ ↦ hnad (h ▸ c)) a b a₀ b₀
      rfl
    · rcases x₁ with p₁ | _; swap; · exact False.elim a
      rcases y₁ with _ | m₁
      · exact False.elim b
      rcases x₂ with p₂ | _
      swap
      · exact False.elim a₀
      rcases y₂ with _ | m₂
      · exact False.elim b₀
      have hGQd : Configuration.IsGeneralizedQuadrangle (Configuration.Dual L)
          (Configuration.Dual P) := (Configuration.Dual.instIsGeneralizedPolygon (P := P) (L := L)
          (n := 4)).isGeneralizedQuadrangle
      obtain ⟨_, _, huniq⟩ := hGQd.existsUnique_proj
        (p := Configuration.Dual.toDual l) (l := Configuration.Dual.toDual q) hnad
      have hm : Configuration.Dual.toDual m₁ = Configuration.Dual.toDual m₂ :=
        (huniq (Configuration.Dual.toDual m₁) ⟨c, Configuration.Dual.toDual p₁, a, b⟩).trans
          (huniq (Configuration.Dual.toDual m₂) ⟨c₀, Configuration.Dual.toDual p₂, a₀, b₀⟩).symm
      obtain rfl : m₁ = m₂ := Configuration.Dual.toDual.injective hm
      obtain rfl := Configuration.PartialLinear.eq_of_ne_line
        (fun h : l = m₁ ↦ hnad (h ▸ c)) a a₀ b b₀
      rfl
    · have hev : Even 3 := Configuration.even_length_walk_inr_inr (.cons a (.cons b (.cons c .nil)))
      exact absurd hev (by decide)
/-- Every `Configuration.IsGeneralizedPolygon P L 4` is a `IsWeakGeneralizedPolygon P L 4`. -/
theorem Configuration.IsGeneralizedPolygon.toIsWeakGeneralizedPolygonFour {P : Type u} {L : Type v}
    [Membership P L]
    [hG : Configuration.IsGeneralizedPolygon P L 4] : IsWeakGeneralizedPolygon P L 4 where
  nonempty_points := hG.nonempty_points
  nonempty_lines := hG.nonempty_lines
  exists_mem := by
    obtain ⟨l⟩ := hG.nonempty_lines
    obtain ⟨p, _, _, hp, _⟩ := hG.three_le_pointsOn l
    exact ⟨p, l, hp⟩
  three_le_gonality := by decide
  edist_le u v := hG.ediam_leviGraph ▸ SimpleGraph.edist_le_ediam
  existsUnique_walk_of_edist_eq {u v k} hk hed := by
    have hreach : (Configuration.leviGraph P L).Reachable u v :=
      SimpleGraph.reachable_of_edist_ne_top (hed ▸ ENat.natCast_ne_top k)
    obtain ⟨w₀, hw₀⟩ := hreach.exists_walk_length_eq_dist
    have hd : (Configuration.leviGraph P L).dist u v = k :=
      Nat.cast_injective (hreach.coe_dist_eq_edist.trans hed)
    rw [hd] at hw₀
    exact ⟨w₀, hw₀, fun w hw ↦ walk_unique_of_isGeneralizedPolygon_four hk hed w₀ w hw₀ hw⟩
/-- An *ovoid* in `(P, L)` is a point set `O : Set P` meeting every line in a unique point. -/
def IsOvoid (P : Type u) (L : Type v) [Membership P L] (O : Set P) : Prop :=
  ∀ l : L, ∃! p : P, p ∈ O ∧ p ∈ l
/-- Explicit characterization of `IsOvoid`. -/
@[simp] lemma isOvoid_iff {P : Type u} {L : Type v} [Membership P L] (O : Set P) : IsOvoid P L O ↔
  ∀ l : L, ∃! p : P, p ∈ O ∧ p ∈ l := Iff.rfl
/-- A *linear space* is an incidence structure in which any two distinct points lie on a unique
common line, every line contains at least two points, and there exist a non-incident pair. -/
class IsLinearSpace (P : Type u) (L : Type v) [Membership P L] : Prop where
  /-- Any two distinct points are incident with a unique common line. -/
  existsUnique_line : ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l
  /-- Every line is incident with at least two distinct points. -/
  two_le_pointsOn : ∀ l : L, ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l
  /-- There exists a non-incident point-line pair. -/
  exists_not_mem : ∃ (p : P) (l : L), p ∉ l
/-- Explicit characterization of `IsLinearSpace`. -/
@[simp] lemma isLinearSpace_iff {P : Type u} {L : Type v} [Membership P L] :
    IsLinearSpace P L ↔
      (∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∀ l : L, ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∃ (p : P) (l : L), p ∉ l) :=
  ⟨fun h ↦ ⟨h.existsUnique_line, h.two_le_pointsOn, h.exists_not_mem⟩,
   fun ⟨hl, hpts, hnm⟩ ↦ ⟨hl, hpts, hnm⟩⟩
namespace IsLinearSpace
variable {P : Type u} {L : Type v} [Membership P L] [hLS : IsLinearSpace P L]
/-- Every linear space is `Configuration.PartialLinear`. -/
instance instPartialLinear : Configuration.PartialLinear P L where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    rcases eq_or_ne p₁ p₂ with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ((hLS.existsUnique_line hne).unique ⟨h₁₁, h₂₁⟩ ⟨h₁₂, h₂₂⟩)
/-- Every linear space is `Configuration.Nondegenerate`. -/
instance instNondegenerate : Configuration.Nondegenerate P L where
  exists_point l := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p₀, l₀, hp₀l₀⟩ := hLS.exists_not_mem
    have hll₀ : l ≠ l₀ := fun h ↦ hp₀l₀ (h ▸ hnot p₀)
    obtain ⟨q₁, q₂, hq, hq₁, hq₂⟩ := hLS.two_le_pointsOn l₀
    exact hll₀ ((hLS.existsUnique_line hq).unique ⟨hnot q₁, hnot q₂⟩ ⟨hq₁, hq₂⟩)
  exists_line p := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p₀, l₀, hp₀l₀⟩ := hLS.exists_not_mem
    have hpp₀ : p ≠ p₀ := fun h ↦ hp₀l₀ (h ▸ hnot l₀)
    obtain ⟨q₁, q₂, hq, hq₁, hq₂⟩ := hLS.two_le_pointsOn l₀
    have hp₀q₁ : p₀ ≠ q₁ := fun h ↦ hp₀l₀ (h ▸ hq₁)
    have hp₀q₂ : p₀ ≠ q₂ := fun h ↦ hp₀l₀ (h ▸ hq₂)
    obtain ⟨l₁, ⟨hp₀₁, hq₁₁⟩, -⟩ := hLS.existsUnique_line hp₀q₁
    obtain ⟨l₂, ⟨hp₀₂, hq₂₂⟩, -⟩ := hLS.existsUnique_line hp₀q₂
    have hl₁₂ : l₁ ≠ l₂ := fun h ↦ by
      have h' := h ▸ hq₂₂
      exact (fun e : l₁ = l₀ ↦ hp₀l₀ (e ▸ hp₀₁))
        ((hLS.existsUnique_line hq).unique ⟨hq₁₁, h'⟩ ⟨hq₁, hq₂⟩)
    exact hl₁₂ ((hLS.existsUnique_line hpp₀).unique ⟨hnot l₁, hp₀₁⟩ ⟨hnot l₂, hp₀₂⟩)
  eq_or_eq := Configuration.PartialLinear.eq_or_eq
/-- Every linear space is an `IsIncidenceStructure`. -/
instance instIsIncidenceStructure : IsIncidenceStructure P L where
  nonempty_points := let ⟨p, _, _⟩ := hLS.exists_not_mem; ⟨p⟩
  nonempty_lines := let ⟨_, l, _⟩ := hLS.exists_not_mem; ⟨l⟩
  exists_mem := by
    obtain ⟨_, l₀, _⟩ := hLS.exists_not_mem
    obtain ⟨p₁, _, _, hp₁, _⟩ := hLS.two_le_pointsOn l₀
    exact ⟨p₁, l₀, hp₁⟩
/-- Unique line passing through two distinct points `p₁ ≠ p₂` in a linear space. -/
noncomputable def lineThrough {p₁ p₂ : P} (hne : p₁ ≠ p₂) : L := (hLS.existsUnique_line hne).choose
/-- Definitional unfolding of `IsLinearSpace.lineThrough`. -/
lemma lineThrough_def {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    lineThrough hne = (hLS.existsUnique_line hne).choose := rfl
/-- The first point lies on `IsLinearSpace.lineThrough`. -/
@[simp] lemma mem_lineThrough_left {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    p₁ ∈ lineThrough (L := L) hne := (hLS.existsUnique_line hne).choose_spec.1.1
/-- The second point lies on `IsLinearSpace.lineThrough`. -/
@[simp] lemma mem_lineThrough_right {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    p₂ ∈ lineThrough (L := L) hne := (hLS.existsUnique_line hne).choose_spec.1.2
/-- Uniqueness characterization of `IsLinearSpace.lineThrough`. -/
lemma lineThrough_eq {p₁ p₂ : P} (hne : p₁ ≠ p₂) {l : L} (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    l = lineThrough hne := (hLS.existsUnique_line hne).choose_spec.2 l ⟨h₁, h₂⟩
/-- Distinct lines in a linear space have distinct point sets. -/
theorem lineSet_injective : Function.Injective (fun l : L ↦ {p : P | p ∈ l}) := by
  intro l₁ l₂ h
  obtain ⟨p₁, p₂, hne, hp₁, hp₂⟩ := hLS.two_le_pointsOn l₁
  exact Configuration.PartialLinear.eq_of_ne_point hne hp₁ hp₂
    ((Set.ext_iff.mp h p₁).mp hp₁) ((Set.ext_iff.mp h p₂).mp hp₂)
end IsLinearSpace
/-- A linear space with finitely many points has finitely many lines. -/
theorem IsLinearSpace.finite_lines_of_finite_points (P : Type u) (L : Type v) [Membership P L]
    [IsLinearSpace P L] [Finite P] : Finite L :=
  Finite.of_injective _ (IsLinearSpace.lineSet_injective (P := P) (L := L))
/-- Every finite linear space has at least `3` points. -/
theorem IsLinearSpace.three_le_natCard_points (P : Type u) (L : Type v) [Membership P L]
    [hLS : IsLinearSpace P L] [Finite P] : 3 ≤ Nat.card P := by
  classical
  cases nonempty_fintype P
  obtain ⟨p₀, l₀, hp₀⟩ := hLS.exists_not_mem
  obtain ⟨q₁, q₂, hq₁₂, hq₁, hq₂⟩ := hLS.two_le_pointsOn l₀
  have hpq₁ : p₀ ≠ q₁ := fun h ↦ hp₀ (h ▸ hq₁)
  have hpq₂ : p₀ ≠ q₂ := fun h ↦ hp₀ (h ▸ hq₂)
  have hle : ({p₀, q₁, q₂} : Finset P).card ≤ Fintype.card P := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem, Finset.card_pair hq₁₂] at hle
  · rwa [Nat.card_eq_fintype_card]
  · simp [hpq₁, hpq₂]
/-- An arbitrary-cardinal *Steiner system* `S(2, v, k)` is a linear space on `P` (`#P = v`) in
which every line has cardinality `k` (`Cardinal`). -/
class IsSteinerSystem (P : Type u) (L : Type v) [Membership P L] (v k : Cardinal.{u}) : Prop where
  /-- The underlying incidence structure is a linear space. -/
  isLinearSpace : IsLinearSpace P L
  /-- The point carrier has cardinality `v`. -/
  card_points : Cardinal.mk P = v
  /-- Every line is incident with `k` points. -/
  card_pointsOn : ∀ b : L, Cardinal.mk {p : P // p ∈ b} = k
/-- Explicit characterization of `IsSteinerSystem`. -/
@[simp] lemma isSteinerSystem_iff {P : Type u} {L : Type v} [Membership P L] {v k : Cardinal.{u}} :
    IsSteinerSystem P L v k ↔
      IsLinearSpace P L ∧ Cardinal.mk P = v ∧ ∀ b : L, Cardinal.mk {p : P // p ∈ b} = k :=
  ⟨fun h ↦ ⟨h.isLinearSpace, h.card_points, h.card_pointsOn⟩, fun ⟨hls, hp, hpts⟩ ↦ ⟨hls, hp, hpts⟩⟩
/-- When a finite linear space has constant line size `k`, it is a
`Configuration.IsSteinerTwoDesign` of block size `k`. -/
lemma IsLinearSpace.toIsSteinerTwoDesign {P : Type u} {L : Type v} [Membership P L] [Finite P]
    [IsLinearSpace P L] {k : ℕ} (hpts : ∀ b : L, Configuration.pointCount P b = k) :
    Configuration.IsSteinerTwoDesign P L k := by
  classical
  cases nonempty_fintype P
  refine Configuration.isSteinerTwoDesign_iff.mpr ⟨hpts, ?_, ?_⟩
  · intro p₁ p₂ hne
    rw [Configuration.pairLineCount_def, Nat.card_eq_one_iff_exists]
    obtain ⟨l, hl, huniq⟩ := IsLinearSpace.existsUnique_line (P := P) (L := L) hne
    exact ⟨⟨l, hl⟩, fun l' ↦ Subtype.ext (huniq l'.1 l'.2)⟩
  · obtain ⟨_, l₀, _⟩ := IsLinearSpace.exists_not_mem (P := P) (L := L)
    obtain ⟨q₁, q₂, hq₁₂, hq₁, hq₂⟩ := IsLinearSpace.two_le_pointsOn (P := P) l₀
    rw [← hpts l₀, Configuration.pointCount, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, Subtype.coe_ne_coe.mp hq₁₂⟩

end Papers.arxiv_2502_01805

end
