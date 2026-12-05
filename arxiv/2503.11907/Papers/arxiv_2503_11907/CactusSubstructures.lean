module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import Papers.arxiv_2503_11907.OddReplacements
import PaperLib.Combinatorics.SimpleGraph.TreeGluing
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Double-Odd Replacements on Subdivided Trees, Cactus Class `𝒞`, and Cactus Substructures

Formalization of Definition 5.1 (`\label{def:cC}`, `main.tex:738-760`) of `arXiv:2503.11907v1`
(*Criticality for Maker-Breaker domination games with predomination* by Csilla Bujtás, Pakanun
Dokyeesun, Sandi Klavžar, and Miloš Stojaković), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».edgeBlackEnd`, `Papers.«arxiv-2503.11907».edgeWhiteEnd`,
  `Papers.«arxiv-2503.11907».doubleOddReplaceFamily`,
  `Papers.«arxiv-2503.11907».doubleOddReplaceFamilyBlack`
- `Papers.«arxiv-2503.11907».InClassC`, `Papers.«arxiv-2503.11907».InClassS.inClassC`,
  `Papers.«arxiv-2503.11907».InClassC.inClassA`, `Papers.«arxiv-2503.11907».InClassC.isCactus`,
  `Papers.«arxiv-2503.11907».IsCactusSubstructure`

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`, `\label{def:cC}`, `main.tex:738-760`).
-/

public section
namespace Papers.arxiv_2503_11907
open SimpleGraph Hypergraph

/-! ### 1. Simultaneous Double-Odd Replacement on Subdivided Trees `F ∈ 𝒮` -/
section DoubleOddReplacement
variable {V : Type*}

private lemma exists_bw {F : SimpleGraph V} {X : Set V} (hBip : F.IsBipartiteWith X Xᶜ)
    (e : F.edgeSet) : ∃ a b : V, a ∈ X ∧ b ∉ X ∧ (e : Sym2 V) = s(a, b) := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
  exact (hBip.2 (F.mem_edgeSet.mp hs)).elim
    (fun ⟨hx, hy⟩ ↦ ⟨x, y, hx, hy, rfl⟩) (fun ⟨hx, hy⟩ ↦ ⟨y, x, hy, hx, Sym2.eq_swap⟩)

/-- The unique black (`∈ X`) endpoint of an edge `e : F.edgeSet` for `(F, X) ∈ 𝒮`. -/
noncomputable def edgeBlackEnd {F : SimpleGraph V} {X : Set V} (hF : InClassS F X)
    (e : F.edgeSet) : V := (exists_bw hF.nonempty_and_bipartite_and_deg_two.2.1 e).choose

/-- The unique white (`∉ X`) endpoint of an edge `e : F.edgeSet` for `(F, X) ∈ 𝒮`. -/
noncomputable def edgeWhiteEnd {F : SimpleGraph V} {X : Set V} (hF : InClassS F X)
    (e : F.edgeSet) : V :=
  (exists_bw hF.nonempty_and_bipartite_and_deg_two.2.1 e).choose_spec.choose

theorem edgeBlackEnd_mem {F : SimpleGraph V} {X : Set V} (hF : InClassS F X) (e : F.edgeSet) :
    edgeBlackEnd hF e ∈ X :=
  (exists_bw hF.nonempty_and_bipartite_and_deg_two.2.1 e).choose_spec.choose_spec.1
theorem edgeWhiteEnd_notMem {F : SimpleGraph V} {X : Set V} (hF : InClassS F X) (e : F.edgeSet) :
    edgeWhiteEnd hF e ∉ X :=
  (exists_bw hF.nonempty_and_bipartite_and_deg_two.2.1 e).choose_spec.choose_spec.2.1
theorem edge_eq_mk_edgeBlackEnd_edgeWhiteEnd {F : SimpleGraph V} {X : Set V} (hF : InClassS F X)
    (e : F.edgeSet) : (e : Sym2 V) = s(edgeBlackEnd hF e, edgeWhiteEnd hF e) :=
  (exists_bw hF.nonempty_and_bipartite_and_deg_two.2.1 e).choose_spec.choose_spec.2.2
theorem adj_edgeBlackEnd_edgeWhiteEnd {F : SimpleGraph V} {X : Set V} (hF : InClassS F X)
    (e : F.edgeSet) : F.Adj (edgeBlackEnd hF e) (edgeWhiteEnd hF e) :=
  F.mem_edgeSet.mp ((edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e) ▸ e.2)
theorem edgeBlackEnd_ne_edgeWhiteEnd {F : SimpleGraph V} {X : Set V} (hF : InClassS F X)
    (e : F.edgeSet) : edgeBlackEnd hF e ≠ edgeWhiteEnd hF e :=
  fun hEq ↦ edgeWhiteEnd_notMem hF e (hEq ▸ edgeBlackEnd_mem hF e)
theorem eq_edgeBlackEnd_edgeWhiteEnd_of_eq {F : SimpleGraph V} {X : Set V} (hF : InClassS F X)
    {e : F.edgeSet} {a b : V} (hb : b ∉ X) (he : (e : Sym2 V) = s(a, b)) :
    a = edgeBlackEnd hF e ∧ b = edgeWhiteEnd hF e :=
  (Sym2.eq_iff.mp (he.symm.trans (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e))).elim id
    fun h ↦ False.elim (hb (h.2 ▸ edgeBlackEnd_mem hF e))

private abbrev DoubleOddV {V : Type*} (F : SimpleGraph V) (r : F.edgeSet → Fin 2 → ℕ) :=
  V ⊕ Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)

/-- Simultaneous double-odd replacement on `F ∈ 𝒮` parameterized by `r : F.edgeSet → Fin 2 → ℕ`.
When `r e = ![0, 0]`, edge `e` is kept; when `0 < r e 0 ∨ 0 < r e 1`, `e` is replaced by two
internally disjoint `u, v`-paths of odd lengths `2 * r e 0 + 1` and `2 * r e 1 + 1`. -/
def doubleOddReplaceFamily (F : SimpleGraph V) {X : Set V} (hF : InClassS F X)
    (r : F.edgeSet → Fin 2 → ℕ) :
    SimpleGraph (V ⊕ Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)) where
  Adj a b := match a, b with
    | .inl x, .inl y =>
      F.Adj x y ∧ ∀ e : F.edgeSet, (e : Sym2 V) = s(x, y) → r e 0 = 0 ∨ r e 1 = 0
    | .inl x, .inr p | .inr p, .inl x => (x = edgeBlackEnd hF p.1 ∧ p.2.2.1 = 0) ∨
        (x = edgeWhiteEnd hF p.1 ∧ p.2.2.1 + 1 = 2 * r p.1 p.2.1)
    | .inr p₁, .inr p₂ =>
      p₁.1 = p₂.1 ∧ p₁.2.1 = p₂.2.1 ∧ (p₁.2.2.1 + 1 = p₂.2.2.1 ∨ p₂.2.2.1 + 1 = p₁.2.2.1)
  symm := ⟨by rintro (x | p₁) (y | p₂) h <;> first
    | exact ⟨h.1.symm, fun e he ↦ h.2 e (he.trans Sym2.eq_swap)⟩
    | exact h | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by rintro (x | p) h <;> first | exact F.loopless.irrefl x h.1 | (dsimp at h; omega)⟩

@[simp] theorem doubleOddReplaceFamily_adj_inl_inl (F : SimpleGraph V) {X : Set V}
    (hF : InClassS F X) (r : F.edgeSet → Fin 2 → ℕ) (x y : V) :
    (doubleOddReplaceFamily F hF r).Adj (.inl x) (.inl y) ↔ F.Adj x y ∧
      ∀ e : F.edgeSet, (e : Sym2 V) = s(x, y) → r e 0 = 0 ∨ r e 1 = 0 := by rfl
@[simp] theorem doubleOddReplaceFamily_adj_inl_inr (F : SimpleGraph V) {X : Set V}
    (hF : InClassS F X) (r : F.edgeSet → Fin 2 → ℕ) (x : V)
    (p : Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)) :
    (doubleOddReplaceFamily F hF r).Adj (.inl x) (.inr p) ↔ (x = edgeBlackEnd hF p.1 ∧
      p.2.2.1 = 0) ∨ (x = edgeWhiteEnd hF p.1 ∧ p.2.2.1 + 1 = 2 * r p.1 p.2.1) := by rfl
@[simp] theorem doubleOddReplaceFamily_adj_inr_inl (F : SimpleGraph V) {X : Set V}
    (hF : InClassS F X) (r : F.edgeSet → Fin 2 → ℕ)
    (p : Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)) (x : V) :
    (doubleOddReplaceFamily F hF r).Adj (.inr p) (.inl x) ↔ (x = edgeBlackEnd hF p.1 ∧
      p.2.2.1 = 0) ∨ (x = edgeWhiteEnd hF p.1 ∧ p.2.2.1 + 1 = 2 * r p.1 p.2.1) := by rfl
@[simp] theorem doubleOddReplaceFamily_adj_inr_inr (F : SimpleGraph V) {X : Set V}
    (hF : InClassS F X) (r : F.edgeSet → Fin 2 → ℕ)
    (p₁ p₂ : Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)) :
    (doubleOddReplaceFamily F hF r).Adj (.inr p₁) (.inr p₂) ↔ p₁.1 = p₂.1 ∧
      p₁.2.1 = p₂.2.1 ∧ (p₁.2.2.1 + 1 = p₂.2.2.1 ∨ p₂.2.2.1 + 1 = p₁.2.2.1) := by rfl

/-- The fixed-degree (black) vertex set of `doubleOddReplaceFamily F hF r`. -/
def doubleOddReplaceFamilyBlack {F : SimpleGraph V} (X : Set V) (r : F.edgeSet → Fin 2 → ℕ) :
    Set (V ⊕ Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)) :=
  {z | match z with | .inl x => x ∈ X | .inr ⟨_, _, j⟩ => Odd j.1}

lemma doubleOddReplaceFamilyBlack_def {F : SimpleGraph V} (X : Set V) (r : F.edgeSet → Fin 2 → ℕ) :
    doubleOddReplaceFamilyBlack (F := F) X r =
      {z | match z with | .inl x => x ∈ X | .inr ⟨_, _, j⟩ => Odd j.1} := by rfl
@[simp] theorem mem_doubleOddReplaceFamilyBlack_inl {F : SimpleGraph V} (X : Set V)
    (r : F.edgeSet → Fin 2 → ℕ) (x : V) :
    Sum.inl x ∈ doubleOddReplaceFamilyBlack (F := F) X r ↔ x ∈ X := by rfl
@[simp] theorem mem_doubleOddReplaceFamilyBlack_inr {F : SimpleGraph V} (X : Set V)
    (r : F.edgeSet → Fin 2 → ℕ) (p : Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)) :
    Sum.inr p ∈ doubleOddReplaceFamilyBlack (F := F) X r ↔ Odd p.2.2.1 := by
  rcases p with ⟨_, _, _⟩; rfl

end DoubleOddReplacement

/-! ### 2. The Cactus Class `𝒞`, `𝒮 ⊆ 𝒞 ⊆ 𝒜`, and Structural Properties -/
section ClassC
universe u

/-- A graph `H` with black vertex set `X` belongs to the `F`-cactus class `𝒞`
(`main.tex:738-750`) if it is isomorphic (preserving black vertices) to a finitely supported
simultaneous double-odd replacement of some `(F, XF) ∈ 𝒮`. -/
def InClassC {U : Type u} (H : SimpleGraph U) (X : Set U) : Prop :=
  ∃ (W : Type u) (F : SimpleGraph W) (XF : Set W) (hF : InClassS F XF)
    (r : F.edgeSet → Fin 2 → ℕ), Set.Finite {e : F.edgeSet | r e 0 ≠ 0 ∨ r e 1 ≠ 0} ∧
      ∃ (eIso : doubleOddReplaceFamily F hF r ≃g H), eIso '' doubleOddReplaceFamilyBlack XF r = X

lemma inClassC_def {U : Type u} (H : SimpleGraph U) (X : Set U) : InClassC H X ↔
    ∃ (W : Type u) (F : SimpleGraph W) (XF : Set W) (hF : InClassS F XF)
      (r : F.edgeSet → Fin 2 → ℕ), Set.Finite {e : F.edgeSet | r e 0 ≠ 0 ∨ r e 1 ≠ 0} ∧
        ∃ (eIso : doubleOddReplaceFamily F hF r ≃g H),
          eIso '' doubleOddReplaceFamilyBlack XF r = X := by rfl
@[simp, grind =] theorem inClassC_iff {U : Type u} {H : SimpleGraph U} {X : Set U} : InClassC H X ↔
    ∃ (W : Type u) (F : SimpleGraph W) (XF : Set W) (hF : InClassS F XF)
      (r : F.edgeSet → Fin 2 → ℕ), Set.Finite {e : F.edgeSet | r e 0 ≠ 0 ∨ r e 1 ≠ 0} ∧
        ∃ (eIso : doubleOddReplaceFamily F hF r ≃g H),
          eIso '' doubleOddReplaceFamilyBlack XF r = X := by rfl

theorem inClassC_doubleOddReplaceFamily {W : Type u} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ)
    (hr : Set.Finite {e : F.edgeSet | r e 0 ≠ 0 ∨ r e 1 ≠ 0}) :
    InClassC (doubleOddReplaceFamily F hF r) (doubleOddReplaceFamilyBlack XF r) :=
  ⟨W, F, XF, hF, r, hr, SimpleGraph.Iso.refl, by simp⟩
theorem InClassC.of_doubleOddReplaceFamily {W : Type u} [Finite W] {F : SimpleGraph W}
    {XF : Set W} (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) :
    InClassC (doubleOddReplaceFamily F hF r) (doubleOddReplaceFamilyBlack XF r) :=
  inClassC_doubleOddReplaceFamily hF r (Set.toFinite _)

/-- On a finite graph `H`, the finite-support hypothesis in `InClassC` is automatic. -/
theorem inClassC_iff_of_finite {U : Type u} [Finite U] {H : SimpleGraph U} {X : Set U} :
    InClassC H X ↔ ∃ (W : Type u) (F : SimpleGraph W) (XF : Set W) (hF : InClassS F XF)
      (r : F.edgeSet → Fin 2 → ℕ) (eIso : doubleOddReplaceFamily F hF r ≃g H),
      eIso '' doubleOddReplaceFamilyBlack XF r = X := by
  refine ⟨fun ⟨W, F, XF, hF, r, _, h⟩ ↦ ⟨W, F, XF, hF, r, h⟩, fun ⟨W, F, XF, hF, r, eIso, hX⟩ ↦ ?_⟩
  have := Finite.of_equiv U eIso.toEquiv.symm
  have : Finite W := Finite.of_injective (Sum.inl : W → DoubleOddV F r) Sum.inl_injective
  exact ⟨W, F, XF, hF, r, Set.toFinite _, eIso, hX⟩

/-- Graph isomorphisms preserve and reflect membership in `𝒞`. -/
theorem inClassC_iso_iff {U U' : Type u} {H : SimpleGraph U} {H' : SimpleGraph U'}
    (e : H ≃g H') (X : Set U) : InClassC H' (e '' X) ↔ InClassC H X := by
  have hMap : ∀ {A B : Type u} {GA : SimpleGraph A} {GB : SimpleGraph B} {XA : Set A}
      (φ : GA ≃g GB), InClassC GA XA → InClassC GB (φ '' XA) :=
    fun φ ⟨W, F, XF, hF, r, hr, eIso, hX⟩ ↦ ⟨W, F, XF, hF, r, hr, eIso.trans φ,
      by change (φ ∘ eIso) '' _ = _; rw [Set.image_comp, hX]⟩
  exact ⟨fun h ↦ by simpa [Set.image_image] using hMap e.symm h, hMap e⟩

private lemma mem_iso_image {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) {S : Set α} {z : β} : z ∈ φ '' S ↔ φ.symm z ∈ S :=
  ⟨fun ⟨w, hw, h⟩ ↦ by subst h; simpa using hw, fun h ↦ ⟨_, h, by simp⟩⟩
private lemma absurd_fin_double {r : Fin 2 → ℕ} (hr : r 0 = 0 ∧ r 1 = 0) {i : Fin 2}
    (j : Fin (2 * r i)) : False := by have := j.2; fin_cases i <;> simp_all

private def doubleOddReplaceZeroIso {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (hr : ∀ e, r e 0 = 0 ∧ r e 1 = 0) :
    doubleOddReplaceFamily F hF r ≃g F where
  toFun z := match z with | .inl x => x | .inr ⟨e, _, j⟩ => (absurd_fin_double (hr e) j).elim
  invFun := Sum.inl
  left_inv z := by rcases z with _ | ⟨e, _, j⟩; exacts [rfl, (absurd_fin_double (hr e) j).elim]
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with _ | ⟨e, _, j⟩ <;> rcases b with _ | ⟨e', _, j'⟩ <;> dsimp <;> first
      | exact ⟨fun h ↦ ⟨h, fun e _ ↦ Or.inl (hr e).1⟩, And.left⟩
      | exact (absurd_fin_double (hr e) j).elim | exact (absurd_fin_double (hr e') j').elim

private lemma symm_image_doubleOddReplaceZeroIso {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (hr : ∀ e, r e 0 = 0 ∧ r e 1 = 0) :
    (doubleOddReplaceZeroIso hF r hr).symm '' XF = doubleOddReplaceFamilyBlack XF r := by
  ext (x | ⟨e, _, j⟩) <;> first
    | (rw [mem_iso_image]; rfl) | exact (absurd_fin_double (hr e) j).elim

/-- Every `(F, X) ∈ 𝒮` belongs to `𝒞` (`𝒮 ⊆ 𝒞`). -/
theorem InClassS.inClassC {U : Type u} {F : SimpleGraph U} {X : Set U} (hF : InClassS F X) :
    InClassC F X := by
  let r : F.edgeSet → Fin 2 → ℕ := fun _ _ ↦ 0
  have hr : ∀ e, r e 0 = 0 ∧ r e 1 = 0 := fun _ ↦ ⟨rfl, rfl⟩
  exact ⟨U, F, X, hF, r, Set.finite_empty.subset fun e he ↦ by simp [r] at he,
    doubleOddReplaceZeroIso hF r hr, by ext x; rw [mem_iso_image]; rfl⟩

private noncomputable def kOddReplaceDoubleOddIso {W : Type*} {F : SimpleGraph W} {XF : Set W}
    [DecidableEq F.edgeSet] (hF : InClassS F XF) (r' r : F.edgeSet → Fin 2 → ℕ) (e₀ : F.edgeSet)
    (hr₀ : r' e₀ 0 = 0 ∧ r' e₀ 1 = 0) (hrEq : ∀ e, e ≠ e₀ → r e = r' e) :
    kOddReplace (doubleOddReplaceFamily F hF r')
      (.inl (edgeBlackEnd hF e₀)) (.inl (edgeWhiteEnd hF e₀)) (r e₀) ≃g
      doubleOddReplaceFamily F hF r where
  toFun z := match z with
    | .inl (.inl x) => .inl x
    | .inl (.inr ⟨e, i, j⟩) =>
      .inr ⟨e, i, ⟨j.1, by rw [hrEq e (fun h ↦ absurd_fin_double (h ▸ hr₀) j)]; exact j.2⟩⟩
    | .inr ⟨i, j⟩ => .inr ⟨e₀, i, j⟩
  invFun z := match z with
    | .inl x => .inl (.inl x)
    | .inr ⟨e, i, j⟩ => if he : e = e₀ then .inr ⟨i, ⟨j.1, he ▸ j.2⟩⟩
      else .inl (.inr ⟨e, i, ⟨j.1, by rw [← hrEq e he]; exact j.2⟩⟩)
  left_inv z := by
    rcases z with (x | ⟨e, _, j⟩) | ⟨_, _⟩
    · rfl
    · exact (fun hne : e ≠ e₀ ↦ by simp [hne]) (fun h ↦ absurd_fin_double (h ▸ hr₀) j)
    · simp
  right_inv z := by
    rcases z with _ | ⟨e, _, _⟩
    · rfl
    · by_cases he : e = e₀ <;> [(subst he; simp); simp [he]]
  map_rel_iff' {a b} := by
    classical
    let u₀ : DoubleOddV F r' := .inl (edgeBlackEnd hF e₀)
    let v₀ : DoubleOddV F r' := .inl (edgeWhiteEnd hF e₀)
    have hNe : ∀ {e i}, Fin (2 * r' e i) → e ≠ e₀ := fun j h ↦ absurd_fin_double (h ▸ hr₀) j
    have hEP : ∀ x y : W, s((Sum.inl x : DoubleOddV F r'), .inl y) = s(u₀, v₀) ↔
        s(x, y) = (e₀ : Sym2 W) := fun x y ↦ by
      rw [edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e₀]; simp [u₀, v₀]
    rcases a with (x | ⟨e₁, i₁, j₁⟩) | ⟨i₁, j₁⟩ <;>
      rcases b with (y | ⟨e₂, i₂, j₂⟩) | ⟨i₂, j₂⟩ <;> dsimp
    · simp only [doubleOddReplaceFamily_adj_inl_inl, kOddReplace_adj_inl_inl]
      refine ⟨fun ⟨hxy, h⟩ ↦ ⟨⟨hxy, fun e he ↦ if heq : e = e₀ then heq ▸ Or.inl hr₀.1 else
          (hrEq e heq).symm ▸ h e he⟩, ?_⟩, fun ⟨⟨hxy, h1⟩, h2⟩ ↦ ⟨hxy, fun e he ↦ ?_⟩⟩
      · by_cases hs : s((Sum.inl x : DoubleOddV F r'), .inl y) = s(u₀, v₀)
        · exact Or.inr ((h e₀ ((hEP x y).mp hs).symm).elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩))
        · exact Or.inl hs
      · by_cases heq : e = e₀
        · subst heq; exact h2.elim (fun hs ↦ False.elim (hs ((hEP x y).mpr he.symm)))
            fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
        · exact hrEq e heq ▸ h1 e he
    · simp [kOddReplace_adj_inl_inl, hrEq e₂ (hNe j₂)]
    · simp [kOddReplace_adj_inl_inr]
    · simp [kOddReplace_adj_inl_inl, hrEq e₁ (hNe j₁)]
    · simp [kOddReplace_adj_inl_inl]
    · exact ⟨fun h ↦ (hNe j₁ ((doubleOddReplaceFamily_adj_inr_inr _ _ _ _ _).mp h).1).elim,
        fun h ↦ by simp only [kOddReplace_adj_inl_inr] at h; rcases h with ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩⟩
    · simp [kOddReplace_adj_inr_inl]
    · exact ⟨fun h ↦ (hNe j₂ ((doubleOddReplaceFamily_adj_inr_inr _ _ _ _ _).mp h).1.symm).elim,
        fun h ↦ by simp only [kOddReplace_adj_inr_inl] at h; rcases h with ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩⟩
    · simp [kOddReplace_adj_inr_inr]

private lemma image_kOddReplaceDoubleOddIso {W : Type*} {F : SimpleGraph W} {XF : Set W}
    [DecidableEq F.edgeSet] (hF : InClassS F XF) (r' r : F.edgeSet → Fin 2 → ℕ) (e₀ : F.edgeSet)
    (hr₀ : r' e₀ 0 = 0 ∧ r' e₀ 1 = 0) (hrEq : ∀ e, e ≠ e₀ → r e = r' e) :
    kOddReplaceDoubleOddIso hF r' r e₀ hr₀ hrEq ''
      kOddReplaceBlack (doubleOddReplaceFamilyBlack XF r')
        (.inl (edgeBlackEnd hF e₀)) (.inl (edgeWhiteEnd hF e₀)) (r e₀) =
      doubleOddReplaceFamilyBlack XF r := by
  ext (x | ⟨e, i, j⟩) <;> rw [mem_iso_image] <;> dsimp [kOddReplaceDoubleOddIso]
  · simp
  · by_cases he : e = e₀ <;> [(subst he; simp [edgeBlackEnd_mem hF]); simp [he]]

private def kOddReplaceMapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (u v : V₁) {k : ℕ} (r : Fin k → ℕ) :
    kOddReplace G₁ u v r ≃g kOddReplace G₂ (e u) (e v) r where
  toFun := Sum.map e id; invFun := Sum.map e.symm id
  left_inv z := by rcases z with _ | _ <;> simp
  right_inv z := by rcases z with _ | _ <;> simp
  map_rel_iff' {a b} := by
    rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩ <;>
      simp [e.map_rel_iff, e.apply_eq_iff_eq]

private lemma image_kOddReplaceMapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (X : Set V₁) (u v : V₁) {k : ℕ} (r : Fin k → ℕ) :
    kOddReplaceMapIso e u v r '' kOddReplaceBlack X u v r =
      kOddReplaceBlack (e '' X) (e u) (e v) r := by
  ext (x | ⟨i, j⟩) <;> rw [mem_iso_image] <;> dsimp [kOddReplaceMapIso]
  · simp [← mem_iso_image e]
  · simp [e.injective.mem_set_image]

/-- Performing a `2`-odd replacement on an edge of `(F, XF) ∈ 𝒮` stays in `𝒞`. -/
theorem InClassS.inClassC_kOddReplace {W : Type u} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) {u v : W} (huv : F.Adj u v) (r₀ : Fin 2 → ℕ) :
    InClassC (kOddReplace F u v r₀) (kOddReplaceBlack XF u v r₀) := by
  classical
  have hΦ : ∀ (u' v' : W), F.Adj u' v' → u' ∈ XF → v' ∉ XF →
      InClassC (kOddReplace F u' v' r₀) (kOddReplaceBlack XF u' v' r₀) := by
    intro u' v' huv' _ hv'; let e₀ : F.edgeSet := ⟨s(u', v'), F.mem_edgeSet.mpr huv'⟩
    obtain ⟨huEq, hvEq⟩ := eq_edgeBlackEnd_edgeWhiteEnd_of_eq hF (e := e₀) hv' rfl
    let r' : F.edgeSet → Fin 2 → ℕ := fun _ _ ↦ 0
    let r : F.edgeSet → Fin 2 → ℕ := fun e ↦ if e = e₀ then r₀ else 0
    have hr₀ : ∀ e, r' e 0 = 0 ∧ r' e 1 = 0 := fun _ ↦ ⟨rfl, rfl⟩
    let e0 := (doubleOddReplaceZeroIso hF r' hr₀).symm
    have hrEq : ∀ e, e ≠ e₀ → r e = r' e := fun e h ↦ by ext i; simp [r, r', h]
    have h2 := (inClassC_iso_iff (kOddReplaceDoubleOddIso hF r' r e₀ (hr₀ e₀) hrEq) _).mp
      (image_kOddReplaceDoubleOddIso hF r' r e₀ (hr₀ e₀) hrEq ▸
        inClassC_doubleOddReplaceFamily hF r ((Set.finite_singleton e₀).subset
          fun e he ↦ by by_contra hne; simp [r, Set.mem_singleton_iff.not.mp hne] at he))
    rw [← huEq, ← hvEq, show r e₀ = r₀ by simp [r]] at h2
    change InClassC (kOddReplace _ (e0 u') (e0 v') r₀)
      (kOddReplaceBlack (doubleOddReplaceFamilyBlack XF r') (e0 u') (e0 v') r₀) at h2
    rw [← symm_image_doubleOddReplaceZeroIso hF r' hr₀,
      ← image_kOddReplaceMapIso e0 XF u' v' r₀] at h2
    exact (inClassC_iso_iff (kOddReplaceMapIso e0 u' v' r₀) _).mp h2
  rcases hF.nonempty_and_bipartite_and_deg_two.2.1.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hΦ u v huv hu hv
  · rw [← image_kOddReplaceSwapIso_kOddReplaceBlack
      hF.nonempty_and_bipartite_and_deg_two.2.1 huv.symm r₀]
    exact (inClassC_iso_iff (kOddReplaceSwapIso F v u r₀) _).mpr (hΦ v u huv.symm hv hu)

/-- Every `(H, X) ∈ 𝒞` belongs to `𝒜` (`𝒞 ⊆ 𝒜`). -/
theorem InClassC.inClassA {U : Type u} {H : SimpleGraph U} {X : Set U} (hC : InClassC H X) :
    InClassA H X := by
  classical
  obtain ⟨W, F, XF, hF, r, hrFin, eIso, hX⟩ := hC
  suffices hGen : ∀ (S : Finset F.edgeSet) (r₁ : F.edgeSet → Fin 2 → ℕ),
      (∀ e, (r₁ e 0 ≠ 0 ∨ r₁ e 1 ≠ 0) → e ∈ S) →
      InClassA (doubleOddReplaceFamily F hF r₁) (doubleOddReplaceFamilyBlack XF r₁) from
    hX ▸ InClassA.iso (hGen hrFin.toFinset r (fun _ he ↦ hrFin.mem_toFinset.mpr he)) eIso
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro r₁ hr₁
    have hrZ : ∀ e, r₁ e 0 = 0 ∧ r₁ e 1 = 0 := fun e ↦
      by_contra fun hNot ↦ Finset.notMem_empty e (hr₁ e (by push Not at hNot; tauto))
    exact symm_image_doubleOddReplaceZeroIso hF r₁ hrZ ▸
      InClassA.iso (InClassA.of_inClassS hF) (doubleOddReplaceZeroIso hF r₁ hrZ).symm
  | @insert e₀ S _ ih =>
    intro r₁ hr₁; by_cases he₀Z : r₁ e₀ 0 ≠ 0 ∨ r₁ e₀ 1 ≠ 0
    · let r' : F.edgeSet → Fin 2 → ℕ := fun e ↦ if e = e₀ then 0 else r₁ e
      have hA' := ih r' fun e he ↦ by
        by_cases heq : e = e₀
        · subst heq; simp [r'] at he
        · exact (Finset.mem_insert.mp (hr₁ e (by simpa [r', heq] using he))).resolve_left heq
      have huv₀ : (doubleOddReplaceFamily F hF r').Adj
          (.inl (edgeBlackEnd hF e₀)) (.inl (edgeWhiteEnd hF e₀)) := by
        refine ⟨adj_edgeBlackEnd_edgeWhiteEnd hF e₀, fun e he ↦ ?_⟩
        obtain rfl : e = e₀ :=
          Subtype.ext (he.trans (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e₀).symm)
        simp [r']
      have hOne : ∀ i j : Fin 2, r₁ e₀ i = 0 → r₁ e₀ j = 0 → i = j := fun i j _ _ ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      exact (image_kOddReplaceDoubleOddIso hF r' r₁ e₀ (by simp [r']) fun e h ↦ by simp [r', h])
        ▸ InClassA.iso (InClassA.kOddReplace hA' huv₀ le_rfl hOne)
            (kOddReplaceDoubleOddIso hF r' r₁ e₀ (by simp [r']) fun e h ↦ by simp [r', h])
    · exact ih r₁ fun e he ↦
        (Finset.mem_insert.mp (hr₁ e he)).resolve_left (fun hEq ↦ he₀Z (hEq ▸ he))

theorem InClassC.isBipartiteWith {U : Type u} {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) : H.IsBipartiteWith X Xᶜ := hC.inClassA.isBipartiteWith
theorem InClassC.isIndepSet_black {U : Type u} {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) : H.IsIndepSet X := hC.inClassA.isIndepSet_black
theorem InClassC.connected {U : Type u} {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) : H.Connected := hC.inClassA.connected
theorem InClassC.x_nonempty {U : Type u} {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) : X.Nonempty := hC.inClassA.x_nonempty
theorem InClassC.deg_ge_two_white {U : Type u} {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) : ∀ w ∈ Xᶜ, 2 ≤ (H.neighborSet w).ncard := hC.inClassA.deg_ge_two_white
theorem InClassC.dominatorWins_insert {U : Type u} [Finite U] {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) {x : U} (hx : x ∈ X) : DominatorWins H (insert x Xᶜ) :=
  hC.inClassA.dominatorWins_insert hx

end ClassC

/-! ### 3. Every `F`-Cactus Graph Is a Cactus Graph (`InClassC.isCactus`) -/
section CactusMembership
universe u

private lemma connected_doubleOddReplaceFamily {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) :
    (doubleOddReplaceFamily F hF r).Connected := by
  let G := doubleOddReplaceFamily F hF r; have hT := hF.isTree; obtain ⟨w₀⟩ := hT.connected.nonempty
  have hReachInr : ∀ (e : F.edgeSet) (i : Fin 2) (m : ℕ) (hm : m < 2 * r e i),
      G.Reachable (.inl (edgeBlackEnd hF e)) (.inr ⟨e, i, ⟨m, hm⟩⟩) := fun e i m ↦ by
    induction m with
    | zero => exact fun _ ↦ Adj.reachable (by simp [G])
    | succ _ ih => exact fun hm ↦ (ih (by omega)).trans (Adj.reachable (by simp [G]))
  have hReachEdge : ∀ e : F.edgeSet,
      G.Reachable (.inl (edgeBlackEnd hF e)) (.inl (edgeWhiteEnd hF e)) := fun e ↦ by
    by_cases h0 : r e 0 = 0
    · exact Adj.reachable ⟨adj_edgeBlackEnd_edgeWhiteEnd hF e, fun e' he' ↦
        Or.inl ((Subtype.ext (he'.trans (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e).symm)) ▸ h0)⟩
    · exact (hReachInr e 0 (2 * r e 0 - 1) (by omega)).trans (Adj.reachable
        ((doubleOddReplaceFamily_adj_inr_inl F hF r _ _).mpr (Or.inr ⟨rfl, by dsimp only; omega⟩)))
  have hReachInl : ∀ {a b : W}, F.Reachable a b → G.Reachable (.inl a) (.inl b) := by
    intro a b ⟨p⟩; induction p with
    | nil => exact Reachable.refl _
    | @cons x y _ hxy _ ih =>
      let e : F.edgeSet := ⟨s(x, y), F.mem_edgeSet.mpr hxy⟩
      rcases Sym2.eq_iff.mp (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [(h1 ▸ h2 ▸ hReachEdge e).trans ih, (h1 ▸ h2 ▸ (hReachEdge e).symm).trans ih]
  have hFromRoot : ∀ z : DoubleOddV F r, G.Reachable (.inl w₀) z := fun z ↦ match z with
    | .inl w => hReachInl (hT.connected w₀ w)
    | .inr ⟨e, i, j⟩ =>
      (hReachInl (hT.connected w₀ (edgeBlackEnd hF e))).trans (hReachInr e i j.1 j.2)
  exact @SimpleGraph.Connected.mk _ G (fun a b ↦ (hFromRoot a).symm.trans (hFromRoot b)) ⟨.inl w₀⟩

private noncomputable def doubleOddProj {W : Type*} {F : SimpleGraph W} {XF : Set W}
    [DecidableEq F.edgeSet] (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ)
    (e : F.edgeSet) (v₀ : W) : DoubleOddV F r → W
  | .inl x => x | .inr ⟨e', _, _⟩ => if e' = e then v₀ else edgeBlackEnd hF e'

private lemma splitSide_of_doubleOdd_walk {W : Type*} {F : SimpleGraph W} {XF : Set W}
    [DecidableEq F.edgeSet] (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (e : F.edgeSet)
    {u₀ v₀ : W} (huv₀ : F.Adj u₀ v₀) (hEdge : (e : Sym2 W) = s(u₀, v₀))
    (H : SimpleGraph (DoubleOddV F r))
    (hSub : ∀ {a b}, H.Adj a b → (doubleOddReplaceFamily F hF r).Adj a b)
    (hNoDirect : ¬ H.Adj (.inl u₀) (.inl v₀))
    (hNoEdgeU : ∀ i (j : Fin (2 * r e i)), ¬ H.Adj (.inl u₀) (.inr ⟨e, i, j⟩))
    {a b : DoubleOddV F r} (q : H.Walk a b) :
    doubleOddProj hF r e v₀ a ∈ hF.isTree.splitSide u₀ v₀ →
      doubleOddProj hF r e v₀ b ∈ hF.isTree.splitSide u₀ v₀ := by
  let hT := hF.isTree; let S := hT.splitSide u₀ v₀
  have hEnd : ∀ {p q : W}, F.Adj p q → s(p, q) ≠ s(u₀, v₀) → p ∈ S → q ∈ S :=
    fun {p q} hpq hne hp ↦ by_contra fun hq ↦ by
      obtain ⟨a1, a2⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv₀ hpq hp
        (hT.compl_splitSide huv₀ ▸ (hq : q ∈ Sᶜ)); exact hne (by rw [a1, a2])
  have hInlInr : ∀ {x : W} {p' : Σ (e' : F.edgeSet) (i : Fin 2), Fin (2 * r e' i)},
      H.Adj (.inl x) (.inr p') → (x ∈ S ↔ doubleOddProj hF r e v₀ (.inr p') ∈ S) := by
    intro x ⟨e', i, j⟩ hH
    have hadj := (doubleOddReplaceFamily_adj_inl_inr F hF r _ _).mp (hSub hH)
    by_cases he' : e' = e
    · subst he'; have hxE : x ∈ s(u₀, v₀) := by
        rw [← hEdge, edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e', Sym2.mem_iff]
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
      exact (Sym2.mem_iff.mp hxE).elim (fun h ↦ False.elim (hNoEdgeU i j (h ▸ hH)))
        fun h ↦ by subst h; simp [doubleOddProj]
    · simp only [doubleOddProj, he', ↓reduceIte]
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · have hNe : (e' : Sym2 W) ≠ s(u₀, v₀) := fun h ↦ he' (Subtype.ext (h.trans hEdge.symm))
        exact ⟨hEnd (adj_edgeBlackEnd_edgeWhiteEnd hF e').symm
            (by rw [← Sym2.eq_swap, ← edge_eq_mk_edgeBlackEnd_edgeWhiteEnd]; exact hNe),
          hEnd (adj_edgeBlackEnd_edgeWhiteEnd hF e')
            (by rw [← edge_eq_mk_edgeBlackEnd_edgeWhiteEnd]; exact hNe)⟩
  have hStep : ∀ {a b : DoubleOddV F r}, H.Adj a b →
      doubleOddProj hF r e v₀ a ∈ S → doubleOddProj hF r e v₀ b ∈ S := fun {a b} hH haS ↦ by
    rcases a with x | ⟨_, _, _⟩ <;> rcases b with y | ⟨_, _, _⟩
    · exact by_contra fun hbS ↦ by
        obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv₀ (hSub hH).1 haS
          (hT.compl_splitSide huv₀ ▸ (hbS : y ∈ Sᶜ)); exact hNoDirect hH
    · exact (hInlInr hH).mp haS
    · exact (hInlInr hH.symm).mpr haS
    · obtain ⟨hEq, _⟩ := (doubleOddReplaceFamily_adj_inr_inr F hF r _ _).mp (hSub hH)
      simp only at hEq; simpa [doubleOddProj, hEq] using haS
  induction q with | nil => exact id | cons h _ ih => exact fun ha ↦ ih (hStep h ha)

private lemma isEdgeBlock_doubleOddReplaceFamily {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (e : F.edgeSet)
    (hZero : r e 0 = 0 ∧ r e 1 = 0) :
    (doubleOddReplaceFamily F hF r).IsEdgeBlock
      {.inl (edgeBlackEnd hF e), .inl (edgeWhiteEnd hF e)} := by
  classical
  let G := doubleOddReplaceFamily F hF r; let u := edgeBlackEnd hF e; let v := edgeWhiteEnd hF e
  have huv := adj_edgeBlackEnd_edgeWhiteEnd hF e
  refine ⟨IsBridge.isBlock_pair (isBridge_iff.mpr fun ⟨p⟩ ↦ ?_) ⟨huv, fun e' he' ↦
    Or.inl ((Subtype.ext (he'.trans (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e).symm)) ▸ hZero.1)⟩,
    Set.ncard_pair fun hEq ↦ edgeBlackEnd_ne_edgeWhiteEnd hF e (Sum.inl.inj hEq)⟩
  let E₀ : Set (Sym2 (DoubleOddV F r)) := {s(.inl u, .inl v)}
  exact hF.isTree.notMem_splitSide_of_adj huv (splitSide_of_doubleOdd_walk hF r e huv
    (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e) (G.deleteEdges E₀)
    (fun h ↦ (deleteEdges_adj.mp h).1) (fun h ↦ (deleteEdges_adj.mp h).2 (Set.mem_singleton _))
    (fun _ j _ ↦ absurd_fin_double hZero j) (q := p) (hF.isTree.self_mem_splitSide u v))

private lemma cycleGraph_adj_iff_of_four_le {m : ℕ} (hm : 4 ≤ m) (k₁ k₂ : Fin m) :
    (cycleGraph m).Adj k₁ k₂ ↔ k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1 ∨
      (k₁.1 = 0 ∧ k₂.1 + 1 = m) ∨ (k₂.1 = 0 ∧ k₁.1 + 1 = m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩; rw [SimpleGraph.cycleGraph_adj]
  have hSub : ∀ a b : Fin (n + 2), a - b = 1 ↔ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 + 1 = n + 2) :=
    fun a b ↦ by
      rw [sub_eq_iff_eq_add, add_comm (1 : Fin (n + 2)), Fin.ext_iff, Fin.val_add, Fin.val_one]
      have := a.2; have := b.2
      by_cases hEq : b.1 + 1 = n + 2
      · rw [show (b.1 + 1) % (n + 2) = 0 by rw [hEq, Nat.mod_self]]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hSub k₁ k₂, hSub k₂ k₁]; tauto

private noncomputable def cycleBlockSet {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (e : F.edgeSet) : Set (DoubleOddV F r) :=
  {.inl (edgeBlackEnd hF e), .inl (edgeWhiteEnd hF e)} ∪
    {z | ∃ (i : Fin 2) (j : Fin (2 * r e i)), z = .inr ⟨e, i, j⟩}

private lemma mem_cycleBlockSet_inr_eq {W : Type*} {F : SimpleGraph W} {XF : Set W}
    {hF : InClassS F XF} {r : F.edgeSet → Fin 2 → ℕ} {e e' : F.edgeSet} {i : Fin 2}
    {j : Fin (2 * r e' i)} (hz : Sum.inr ⟨e', i, j⟩ ∈ cycleBlockSet hF r e) : e' = e :=
  hz.elim (fun h ↦ h.elim (fun h1 ↦ by cases h1) (fun h2 ↦ by cases h2))
    fun ⟨_, _, hEq⟩ ↦ congrArg Sigma.fst (Sum.inr.inj hEq)

private lemma cycleBlock_iso_cycleGraph {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (e : F.edgeSet)
    (hPos : 0 < r e 0 ∨ 0 < r e 1) :
    Nonempty (((doubleOddReplaceFamily F hF r).induce (cycleBlockSet hF r e)) ≃g
      cycleGraph (2 * r e 0 + 2 * r e 1 + 2)) := by
  classical
  let G := doubleOddReplaceFamily F hF r; let C := cycleBlockSet hF r e
  let u := edgeBlackEnd hF e; let v := edgeWhiteEnd hF e
  let a := 2 * r e 0; let b := 2 * r e 1; let m := a + b + 2
  have hm4 : 4 ≤ m := by dsimp [m, a, b]; omega
  have huvNe : u ≠ v := edgeBlackEnd_ne_edgeWhiteEnd hF e
  have hJ : ∀ {e' i} (j : Fin (2 * r e' i)), Sum.inr ⟨e', i, j⟩ ∈ C → j.1 < 2 * r e i :=
    fun j h ↦ Nat.lt_of_lt_of_eq j.2 (congrArg (2 * r · _) (mem_cycleBlockSet_inr_eq h))
  let ofIdx : Fin m → C := fun k ↦
    if h0 : k.1 = 0 then ⟨.inl u, Or.inl (Set.mem_insert _ _)⟩
    else if ha : k.1 ≤ a then ⟨.inr ⟨e, 0, ⟨k.1 - 1, by omega⟩⟩, Or.inr ⟨0, _, rfl⟩⟩
    else if hv : k.1 = a + 1 then ⟨.inl v, Or.inl (Set.mem_insert_of_mem _ rfl)⟩
    else ⟨.inr ⟨e, 1, ⟨m - 1 - k.1, by dsimp [m] at *; omega⟩⟩, Or.inr ⟨1, _, rfl⟩⟩
  let toIdx : C → Fin m := fun ⟨z, hz⟩ ↦ match z with
    | .inl x => if x = u then ⟨0, by omega⟩ else ⟨a + 1, by omega⟩
    | .inr ⟨_, 0, j⟩ => ⟨j.1 + 1, by have := hJ j hz; dsimp [m, a, b]; omega⟩
    | .inr ⟨_, 1, j⟩ => ⟨m - 1 - j.1, by have := hJ j hz; dsimp [m, a, b]; omega⟩
  have hLeft : ∀ k : Fin m, toIdx (ofIdx k) = k := fun k ↦ by
    ext; dsimp only [ofIdx]; split_ifs <;> dsimp only [toIdx] <;> try split_ifs
    all_goals first
      | exact absurd rfl ‹_›
      | exact absurd ‹_› huvNe.symm
      | (have := k.2; dsimp [m, a, b] at *; omega)
  have hRight : ∀ z : C, ofIdx (toIdx z) = z := fun ⟨z, hz⟩ ↦ by
    ext; rcases z with x | ⟨e', i, j⟩
    · rcases hz with (hEq | hEq) | ⟨_, _, hBad⟩
      exacts [by obtain rfl := Sum.inl.inj hEq; simp [ofIdx, toIdx, u],
        by obtain rfl := Sum.inl.inj hEq; simp [ofIdx, toIdx, u, v, huvNe.symm], by cases hBad]
    · obtain rfl := mem_cycleBlockSet_inr_eq hz; have := j.2; dsimp only [ofIdx]
      match i with
      | 0 => rw [dite_eq_right_of_eq_false (eq_false (by dsimp [toIdx]; omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp [toIdx, a]; omega))]; simp [toIdx]
      | 1 => iterate 3 rw [dite_eq_right_of_eq_false (eq_false (by dsimp [toIdx, m, a, b]; omega))]
             simp only [toIdx, Sum.inr.injEq, Sigma.ext_iff, heq_eq_eq, Fin.ext_iff, true_and]
             dsimp [m, a, b] at *; omega
  have hAdjLT : ∀ {k₁ k₂ : Fin m}, k₁.1 < k₂.1 →
      (G.Adj (ofIdx k₁).1 (ofIdx k₂).1 ↔ (cycleGraph m).Adj k₁ k₂) := fun {k₁ k₂} hlt ↦ by
    rw [cycleGraph_adj_iff_of_four_le hm4]
    simp only [show ¬ k₂.1 + 1 = k₁.1 by omega, show ¬ (k₂.1 = 0 ∧ k₁.1 + 1 = m) by omega,
      false_or, or_false]
    have hGuv : G.Adj (.inl u) (.inl v) ↔ a = 0 ∨ b = 0 :=
      ⟨fun h ↦ by have := h.2 e (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e); dsimp [a, b]; omega,
       fun h ↦ ⟨adj_edgeBlackEnd_edgeWhiteEnd hF e, fun e' he' ↦ by
         obtain rfl : e' = e :=
           Subtype.ext (he'.trans (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e).symm)
         dsimp [a, b] at h; omega⟩⟩
    dsimp [ofIdx]; split_ifs <;> try omega
    all_goals dsimp only [G, u, v, m, a, b] at *; have := k₁.2; have := k₂.2
    all_goals first
      | (rw [hGuv]; omega)
      | (rw [doubleOddReplaceFamily_adj_inl_inr]
         first | (simp only [huvNe, true_and, false_and, or_false]; omega)
               | (simp only [huvNe.symm, true_and, false_and, false_or]; omega))
      | (rw [doubleOddReplaceFamily_adj_inr_inl]
         simp only [huvNe.symm, true_and, false_and, false_or]; omega)
      | (rw [doubleOddReplaceFamily_adj_inr_inr]; simp only [true_and]; omega)
  refine ⟨{ toEquiv := ⟨toIdx, ofIdx, hRight, hLeft⟩, map_rel_iff' := fun {z₁ z₂} ↦ ?_ }⟩
  have hMap : ∀ {k₁ k₂ : Fin m}, G.Adj (ofIdx k₁).1 (ofIdx k₂).1 ↔ (cycleGraph m).Adj k₁ k₂ :=
    fun {k₁ k₂} ↦ lt_trichotomy k₁.1 k₂.1 |>.elim hAdjLT
      (·.elim (fun heq ↦ by obtain rfl : k₁ = k₂ := Fin.ext heq; simp)
        fun hgt ↦ by rw [SimpleGraph.adj_comm, (cycleGraph m).adj_comm]; exact hAdjLT hgt)
  simpa [hRight z₁, hRight z₂] using (hMap (k₁ := toIdx z₁) (k₂ := toIdx z₂)).symm

private lemma isCycleBlock_doubleOddReplaceFamily {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) (e : F.edgeSet)
    (hPos : 0 < r e 0 ∨ 0 < r e 1) :
    (doubleOddReplaceFamily F hF r).IsCycleBlock (cycleBlockSet hF r e) := by
  classical
  let G := doubleOddReplaceFamily F hF r; let C := cycleBlockSet hF r e
  let u := edgeBlackEnd hF e; let v := edgeWhiteEnd hF e; let m := 2 * r e 0 + 2 * r e 1 + 2
  obtain ⟨φ⟩ := cycleBlock_iso_cycleGraph hF r e hPos
  refine ⟨isBlock_iff.mpr ⟨φ.symm.connected_iff.mp connected_cycleGraph_add_one,
    fun z ↦ (φ.isCutVertex_iff (v := z)).not.mp (not_isCutVertex_cycleGraph (by omega) (φ z)),
    fun D hDConn hDNoCut hCD ↦ by_contra fun hNe ↦ ?_⟩, m, by omega, ⟨φ⟩⟩
  obtain ⟨w, hwD, hwC⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hCD, hNe⟩)
  have huv := adj_edgeBlackEnd_edgeWhiteEnd hF e
  have heEq := edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e
  have hAvoid : ∀ {u₀ v₀ : W}, F.Adj u₀ v₀ → (e : Sym2 W) = s(u₀, v₀) →
      Sum.inl u₀ ∈ C → Sum.inl v₀ ∈ C →
      doubleOddProj hF r e v₀ w ∈ hF.isTree.splitSide u₀ v₀ → False := by
    intro u₀ v₀ huv₀ hE hu₀M hv₀M hwSide
    obtain ⟨p, hp⟩ : ∃ p : (G.induce D).Walk ⟨w, hwD⟩ ⟨.inl v₀, hCD hv₀M⟩,
        ⟨.inl u₀, hCD hu₀M⟩ ∉ p.support :=
      SimpleGraph.Reachable.exists_walk_notMem_support_of_not_isCutVertex (hDConn _ _) (hDNoCut _)
        (fun hEq ↦ hwC ((show w = .inl u₀ from Subtype.ext_iff.mp hEq) ▸ hu₀M))
        (fun hEq ↦ huv₀.ne (Sum.inl.inj (congrArg Subtype.val hEq)).symm)
    let H : SimpleGraph (DoubleOddV F r) :=
      { Adj a b := G.Adj a b ∧ a ≠ .inl u₀ ∧ b ≠ .inl u₀
        symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩ }
    have liftWalk : ∀ {x y : D} (q : (G.induce D).Walk x y),
        ⟨.inl u₀, hCD hu₀M⟩ ∉ q.support → H.Walk x.1 y.1 := by
      intro _ _ q; induction q with
      | nil => exact fun _ ↦ .nil
      | @cons a b _ hab q' ih =>
        intro hn
        exact .cons ⟨hab, fun h ↦ hn ((Subtype.ext h : a = ⟨.inl u₀, hCD hu₀M⟩) ▸
          List.Mem.head _), fun h ↦ hn (List.Mem.tail _ ((Subtype.ext h :
          b = ⟨.inl u₀, hCD hu₀M⟩) ▸ q'.start_mem_support))⟩ (ih (hn ∘ List.Mem.tail _))
    exact hF.isTree.notMem_splitSide_of_adj huv₀ (splitSide_of_doubleOdd_walk hF r e huv₀ hE H
      (fun h ↦ h.1) (fun h ↦ h.2.1 rfl) (fun _ _ h ↦ h.2.1 rfl) (liftWalk p hp) hwSide)
  have hNotEq : doubleOddProj hF r e v w = doubleOddProj hF r e u w := match w with
    | .inl _ => rfl
    | .inr ⟨e', i, j⟩ => by
      simp [doubleOddProj, show e' ≠ e from fun hEq ↦ hwC (hEq ▸ Or.inr ⟨i, j, rfl⟩)]
  by_cases hx : doubleOddProj hF r e v w ∈ hF.isTree.splitSide u v
  · exact hAvoid huv heEq (Or.inl (Set.mem_insert _ _)) (Or.inl (Set.mem_insert_of_mem _ rfl)) hx
  · exact hAvoid huv.symm (heEq.trans Sym2.eq_swap) (Or.inl (Set.mem_insert_of_mem _ rfl))
      (Or.inl (Set.mem_insert _ _)) (by rw [← hNotEq, ← hF.isTree.compl_splitSide huv]; exact hx)

/-- Every simultaneous double-odd replacement `doubleOddReplaceFamily F hF r` of a tree
`F ∈ 𝒮` is a cactus graph. -/
theorem isCactus_doubleOddReplaceFamily {W : Type*} {F : SimpleGraph W} {XF : Set W}
    (hF : InClassS F XF) (r : F.edgeSet → Fin 2 → ℕ) :
    (doubleOddReplaceFamily F hF r).IsCactus := by
  let G := doubleOddReplaceFamily F hF r
  refine ⟨connected_doubleOddReplaceFamily hF r, fun B hB ↦ ?_⟩
  by_cases hSub : B.Subsingleton
  · exact Or.inl hSub
  · obtain ⟨a, haB, c, hcB, hac⟩ := Set.not_subsingleton_iff.mp hSub
    obtain ⟨b, hbB, hab⟩ := hB.exists_adj_of_mem_of_ne haB hcB hac
    have hCycMem : ∀ e : F.edgeSet, a ∈ cycleBlockSet hF r e → b ∈ cycleBlockSet hF r e →
        0 < r e 0 ∨ 0 < r e 1 → G.IsCycleBlock B := fun e haC hbC hPos ↦ by
      have hCyc := isCycleBlock_doubleOddReplaceFamily hF r e hPos
      exact (hB.eq_of_adj_mem hCyc.1 hab haB hbB haC hbC) ▸ hCyc
    have hPos : ∀ {e : F.edgeSet} {i : Fin 2}, Fin (2 * r e i) → 0 < r e 0 ∨ 0 < r e 1 :=
      fun {e i} j ↦ by fin_cases i <;> [left; right] <;>
        exact Nat.pos_of_ne_zero fun h ↦ absurd j.2 (by simp [h])
    rcases a with x | ⟨e₁, i₁, j₁⟩ <;> rcases b with y | ⟨e₂, i₂, j₂⟩
    · obtain ⟨hxy, _⟩ := (doubleOddReplaceFamily_adj_inl_inl F hF r x y).mp hab
      let e : F.edgeSet := ⟨s(x, y), F.mem_edgeSet.mpr hxy⟩
      let E : Set (DoubleOddV F r) := {.inl (edgeBlackEnd hF e), .inl (edgeWhiteEnd hF e)}
      have hxMem : Sum.inl x ∈ E ∧ Sum.inl y ∈ E := by
        rcases Sym2.eq_iff.mp (edge_eq_mk_edgeBlackEnd_edgeWhiteEnd hF e) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [E, h1, h2]
      by_cases hp : 0 < r e 0 ∨ 0 < r e 1
      · exact Or.inr (Or.inr (hCycMem e (Or.inl hxMem.1) (Or.inl hxMem.2) hp))
      · have hEB := isEdgeBlock_doubleOddReplaceFamily hF r e ⟨by omega, by omega⟩
        exact Or.inr (Or.inl ((hB.eq_of_adj_mem hEB.1 hab haB hbB hxMem.1 hxMem.2) ▸ hEB))
    · rw [doubleOddReplaceFamily_adj_inl_inr] at hab
      exact Or.inr (Or.inr (hCycMem e₂ (by rcases hab with h | h <;> simp [cycleBlockSet, h.1])
        (Or.inr ⟨i₂, j₂, rfl⟩) (hPos j₂)))
    · rw [doubleOddReplaceFamily_adj_inr_inl] at hab
      exact Or.inr (Or.inr (hCycMem e₁ (Or.inr ⟨i₁, j₁, rfl⟩)
        (by rcases hab with h | h <;> simp [cycleBlockSet, h.1]) (hPos j₁)))
    · obtain ⟨rfl, _⟩ := (doubleOddReplaceFamily_adj_inr_inr F hF r _ _).mp hab
      exact Or.inr (Or.inr (hCycMem e₁ (Or.inr ⟨i₁, j₁, rfl⟩) (Or.inr ⟨i₂, j₂, rfl⟩) (hPos j₁)))

/-- Every graph `H` in `𝒞` (`InClassC H X`) is a cactus graph. -/
theorem InClassC.isCactus {U : Type u} {H : SimpleGraph U} {X : Set U} (hC : InClassC H X) :
    H.IsCactus := by
  obtain ⟨W, F, XF, hF, r, _, eIso, _⟩ := hC
  exact (eIso.isCactus_iff).mpr (isCactus_doubleOddReplaceFamily hF r)

end CactusMembership

/-! ### 4. Cactus Substructures in Host Graphs -/
section CactusSubstructures
variable {V : Type*}

/-- A subgraph `H` of `G` with designated fixed-degree (black) vertex set `X` is a
*cactus substructure* (`H ∈ 𝒞` in `G`) if `X ⊆ H.verts`, `(H.coe, X) ∈ 𝒞`, and every `v ∈ X` has
the same neighborhood cardinality in `G` and `H` (`deg_G(v) = deg_H(v)`). -/
def IsCactusSubstructure (G : SimpleGraph V) (H : G.Subgraph) (X : Set V) : Prop :=
  X ⊆ H.verts ∧ InClassC H.coe {u : H.verts | u.1 ∈ X} ∧
    ∀ v ∈ X, (G.neighborSet v).ncard = (H.neighborSet v).ncard

lemma isCactusSubstructure_def (G : SimpleGraph V) (H : G.Subgraph) (X : Set V) :
    IsCactusSubstructure G H X ↔ X ⊆ H.verts ∧ InClassC H.coe {u : H.verts | u.1 ∈ X} ∧
      ∀ v ∈ X, (G.neighborSet v).ncard = (H.neighborSet v).ncard := by rfl
@[simp, grind =] theorem isCactusSubstructure_iff {G : SimpleGraph V} {H : G.Subgraph}
    {X : Set V} : IsCactusSubstructure G H X ↔ X ⊆ H.verts ∧
      InClassC H.coe {u : H.verts | u.1 ∈ X} ∧
        ∀ v ∈ X, (G.neighborSet v).ncard = (H.neighborSet v).ncard := by rfl

theorem IsCactusSubstructure.inClassC {G : SimpleGraph V} {H : G.Subgraph} {X : Set V}
    (h : IsCactusSubstructure G H X) : InClassC H.coe {u : H.verts | u.1 ∈ X} :=
  (isCactusSubstructure_iff.mp h).2.1
theorem IsCactusSubstructure.inClassA {G : SimpleGraph V} {H : G.Subgraph} {X : Set V}
    (h : IsCactusSubstructure G H X) : InClassA H.coe {u : H.verts | u.1 ∈ X} :=
  h.inClassC.inClassA
theorem IsCactusSubstructure.isCactus {G : SimpleGraph V} {H : G.Subgraph} {X : Set V}
    (h : IsCactusSubstructure G H X) : H.coe.IsCactus := h.inClassC.isCactus
theorem IsTreeSubstructure.isCactusSubstructure {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (h : IsTreeSubstructure G F X) : IsCactusSubstructure G F X := by
  rw [isTreeSubstructure_iff] at h; exact ⟨h.1, h.2.1.inClassC, h.2.2⟩
theorem IsCactusSubstructure.neighborSet_eq [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {X : Set V} (h : IsCactusSubstructure G H X) {v : V} (hv : v ∈ X) :
    H.neighborSet v = G.neighborSet v :=
  Set.eq_of_subset_of_ncard_le (H.neighborSet_subset v)
    ((isCactusSubstructure_iff.mp h).2.2 v hv).le (Set.toFinite _)

theorem IsCactusSubstructure.closedNeighborSet_eq [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {X : Set V} (h : IsCactusSubstructure G H X) {v : V} (hv : v ∈ X) :
    Subtype.val '' H.coe.closedNeighborSet ⟨v, (isCactusSubstructure_iff.mp h).1 hv⟩ =
      G.closedNeighborSet v := by
  have hN := h.neighborSet_eq hv; ext w
  simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, Subgraph.coe_adj]
  refine ⟨fun ⟨⟨_, _⟩, h, rfl⟩ ↦ h.elim (Or.inl ∘ congrArg Subtype.val)
    (Or.inr ∘ Subgraph.Adj.adj_sub), ?_⟩
  rintro (rfl | hadj)
  · exact ⟨⟨w, (isCactusSubstructure_iff.mp h).1 hv⟩, Or.inl rfl, rfl⟩
  · have hwH : H.Adj v w := (SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp (hN ▸ hadj)
    exact ⟨⟨w, H.edge_vert hwH.symm⟩, Or.inr hwH, rfl⟩

theorem IsCactusSubstructure.verts_eq_biUnion_closedNeighborSet [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} {X : Set V} (h : IsCactusSubstructure G H X) :
    H.verts = ⋃ x ∈ X, G.closedNeighborSet x := by
  have hBip := h.inClassC.isBipartiteWith; have hDeg2 := h.inClassC.deg_ge_two_white
  ext v; simp only [Set.mem_iUnion]; refine ⟨fun hvH ↦ ?_, fun ⟨x, hxX, hvN⟩ ↦ ?_⟩
  · by_cases hvX : v ∈ X
    · exact ⟨v, hvX, G.self_mem_closedNeighborSet v⟩
    · have hDeg := hDeg2 ⟨v, hvH⟩ hvX
      obtain ⟨⟨x, _⟩, hadj⟩ : (H.coe.neighborSet ⟨v, hvH⟩).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hE ↦ by rw [hE, Set.ncard_empty] at hDeg; omega
      exact ⟨x, (hBip.2 hadj).elim (fun h1 ↦ False.elim (hvX h1.1)) And.right,
        Or.inr hadj.adj_sub.symm⟩
  · rw [← h.closedNeighborSet_eq hxX] at hvN; obtain ⟨⟨u, huH⟩, _, rfl⟩ := hvN; exact huH

end CactusSubstructures
end Papers.arxiv_2503_11907
