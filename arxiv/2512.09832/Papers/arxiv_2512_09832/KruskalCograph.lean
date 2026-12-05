module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WellQuasiOrder
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

import Mathlib.Data.Fintype.Card

/-!
# Higman's Lemma, Kruskal's Tree Theorem, and WQO of Labeled Finite Cographs

This module proves unconditionally under standard Lean axioms the well-quasi-ordering result for
labeled finite `P₄`-free graphs (Damaschke 1990 / Ding 1992, cited as `[Theorem 2]{labelledwqo}` in
Section 3 of arXiv:2512.09832):

- `ListEmb` and `wellQuasiOrdered_listEmb`: Higman's lemma for finite lists over a WQO, proved via
  Nash-Williams's minimal bad sequence argument.
- `LabelCotree`, `LabelCotree.Emb`, and `wellQuasiOrdered_labelCotree`: Kruskal's tree theorem for
  labeled finite cotrees over a WQO.
- `LabeledGraph`, `LabeledEmbedding`, and `wellQuasiOrdered_labeledFinCograph`: finite `W`-labeled
  cographs form a WQO under labeled induced-subgraph embeddability whenever `W` is a WQO.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2512_09832

/-! ### 1. Higman's Lemma via Nash-Williams minimal bad sequences -/

section Higman

/-- Subsequence embedding on lists relative to a relation `r`: `ListEmb r xs ys` holds when `xs`
embeds order-preservingly into `ys` with each element `r`-below its image. -/
inductive ListEmb {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  | nil (ys : List α) : ListEmb r [] ys
  | skip {x : α} {xs ys : List α} (y : α) : ListEmb r (x :: xs) ys → ListEmb r (x :: xs) (y :: ys)
  | cons {x y : α} {xs ys : List α} : r x y → ListEmb r xs ys → ListEmb r (x :: xs) (y :: ys)

theorem ListEmb.refl {α : Type*} {r : α → α → Prop} [Std.Refl r] :
    ∀ xs : List α, ListEmb r xs xs
  | [] => .nil []
  | x :: xs => .cons (_root_.refl x) (ListEmb.refl xs)

theorem ListEmb.skip_any {α : Type*} {r : α → α → Prop} {xs ys : List α} (y : α)
    (h : ListEmb r xs ys) : ListEmb r xs (y :: ys) := by
  cases xs with
  | nil => exact .nil _
  | cons _ _ => exact .skip y h

theorem ListEmb.trans {α : Type*} {r : α → α → Prop} [IsTrans α r]
    {xs ys zs : List α} (h₁ : ListEmb r xs ys) (h₂ : ListEmb r ys zs) : ListEmb r xs zs := by
  induction h₂ generalizing xs with
  | nil _ =>
    cases h₁
    exact .nil _
  | skip y _ ih => exact (ih h₁).skip_any y
  | cons hr₂ _ ih =>
    cases h₁ with
    | nil _ => exact .nil _
    | skip _ h₁' => exact (ih h₁').skip_any _
    | cons hr₁ h₁' => exact .cons (IsTrans.trans _ _ _ hr₁ hr₂) (ih h₁')

/-- A sequence `f : ℕ → β` is *bad* for a relation `s` if `¬ s (f i) (f j)` for all `i < j`. -/
def IsBadSeq {β : Type*} (s : β → β → Prop) (f : ℕ → β) : Prop :=
  ∀ i j : ℕ, i < j → ¬ s (f i) (f j)

/-- Helper: Nash-Williams minimal bad sequence construction for any size function `sz : β → ℕ`. -/
private theorem exists_minimal_bad_seq {β : Type*} {s : β → β → Prop} (sz : β → ℕ)
    (hbad : ∃ f : ℕ → β, IsBadSeq s f) :
    ∃ g : ℕ → β, IsBadSeq s g ∧
      ∀ n : ℕ, ∀ h : ℕ → β, (∀ k < n, h k = g k) → sz (h n) < sz (g n) → ¬ IsBadSeq s h := by
  classical
  let BadExt (p : List β) : Prop :=
    ∃ f : ℕ → β, IsBadSeq s f ∧ ∀ k (hk : k < p.length), f k = p[k]
  have hnil : BadExt [] := by
    obtain ⟨f, hf⟩ := hbad
    exact ⟨f, hf, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  have hstep : ∀ p : List β, BadExt p →
      ∃ x : β, BadExt (p ++ [x]) ∧ ∀ y : β, BadExt (p ++ [y]) → sz x ≤ sz y := by
    intro p hp
    let P : ℕ → Prop := fun m => ∃ x : β, sz x = m ∧ BadExt (p ++ [x])
    have hP : ∃ m, P m := by
      obtain ⟨f, hf, hfp⟩ := hp
      refine ⟨sz (f p.length), f p.length, rfl, f, hf, fun k hk => ?_⟩
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < p.length
      · rw [List.getElem_append_left hlt]; exact hfp k hlt
      · have hk_eq : k = p.length := by omega
        subst hk_eq
        rw [List.getElem_append_right le_rfl]
        simp
    let m := Nat.find hP
    obtain ⟨x, hxsz, hxext⟩ := Nat.find_spec hP
    refine ⟨x, hxext, fun y hy => ?_⟩
    rw [hxsz]
    exact Nat.find_min' hP ⟨y, rfl, hy⟩
  let build : ∀ n : ℕ, {p : List β // BadExt p ∧ p.length = n} :=
    Nat.rec ⟨[], hnil, rfl⟩ fun n prev =>
      let hchoose := hstep prev.1 prev.2.1
      ⟨prev.1 ++ [Classical.choose hchoose], (Classical.choose_spec hchoose).1, by
        simp [prev.2.2]⟩
  have hbuild_succ : ∀ n : ℕ, (build (n + 1)).1 =
      (build n).1 ++ [Classical.choose (hstep (build n).1 (build n).2.1)] := fun _ => rfl
  have hbuild_eq : ∀ n m (h : n ≤ m) (k : ℕ) (hk : k < n),
      (build n).1[k]'(by rw [(build n).2.2]; exact hk) =
      (build m).1[k]'(by rw [(build m).2.2]; omega) := by
    intro n m h
    induction h with
    | refl => intro _ _; rfl
    | @step m' hnm' ih =>
      intro k hk
      have hkm' : k < m' := lt_of_lt_of_le hk hnm'
      rw [ih k hk]
      have hlen' : k < (build m').1.length := by rw [(build m').2.2]; exact hkm'
      have hlen1 : k < (build (m' + 1)).1.length := by rw [(build (m' + 1)).2.2]; omega
      have h1 : (build (m' + 1)).1[k]'hlen1 =
          ((build m').1 ++ [Classical.choose (hstep (build m').1 (build m').2.1)])[k]'(by
            simp [(build m').2.2]; omega) := by
        simp only [hbuild_succ]
      rw [h1, List.getElem_append_left hlen']
  let g : ℕ → β := fun n => (build (n + 1)).1[n]'(by rw [(build (n + 1)).2.2]; omega)
  have hg_prefix : ∀ n k (hk : k < n),
      (build n).1[k]'(by rw [(build n).2.2]; exact hk) = g k := fun n k hk =>
    (hbuild_eq (k + 1) n (by omega) k (by omega)).symm
  refine ⟨g, ?_, ?_⟩
  · intro i j hij
    obtain ⟨f, hf, hfp⟩ := (build (j + 1)).2.1
    have hi : f i = g i := by
      rw [hfp i (by rw [(build (j + 1)).2.2]; omega)]
      exact hg_prefix (j + 1) i (by omega)
    have hj : f j = g j := hfp j (by rw [(build (j + 1)).2.2]; omega)
    rw [← hi, ← hj]
    exact hf i j hij
  · intro n h hagree hlt hbadh
    have hext : BadExt ((build n).1 ++ [h n]) := by
      refine ⟨h, hbadh, fun k hk => ?_⟩
      simp only [List.length_append, List.length_singleton, (build n).2.2] at hk
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by rw [(build n).2.2]; exact hkn),
            hg_prefix n k hkn, hagree k hkn]
      · have hkeq : k = n := by omega
        subst k
        rw [List.getElem_append_right (by rw [(build n).2.2])]
        simp [(build n).2.2]
    have hmin := (Classical.choose_spec (hstep (build n).1 (build n).2.1)).2 (h n) hext
    have hgn : g n = Classical.choose (hstep (build n).1 (build n).2.1) := by
      have h1 : g n = ((build n).1 ++ [Classical.choose (hstep (build n).1 (build n).2.1)])[n]'(by
          simp [(build n).2.2]) := by
        simp only [g, hbuild_succ]
      rw [h1, List.getElem_append_right (by rw [(build n).2.2])]
      simp [(build n).2.2]
    rw [← hgn] at hmin
    omega

/-- **Higman's Lemma**: if `r` is a well-quasi-order on `α`, then `ListEmb r` is a
well-quasi-order on `List α`. -/
theorem wellQuasiOrdered_listEmb {α : Type*} {r : α → α → Prop} [IsPreorder α r]
    (hr : WellQuasiOrdered r) : WellQuasiOrdered (ListEmb r) := by
  by_contra hnot
  unfold WellQuasiOrdered at hnot
  push Not at hnot
  obtain ⟨g, hg_bad, hg_min⟩ := exists_minimal_bad_seq List.length hnot
  have hne : ∀ n, g n ≠ [] := by
    intro n hnil
    exact hg_bad n (n + 1) (Nat.lt_succ_self n) (hnil ▸ ListEmb.nil (g (n + 1)))
  let a : ℕ → α := fun n => (g n).head (hne n)
  let t : ℕ → List α := fun n => (g n).tail
  have hg_cons : ∀ n, g n = a n :: t n := fun n => (List.cons_head_tail (hne n)).symm
  obtain ⟨φ, hφ⟩ := hr.exists_monotone_subseq a
  let h : ℕ → List α := fun k => if k < φ 0 then g k else t (φ (k - φ 0))
  have hlt : (h (φ 0)).length < (g (φ 0)).length := by
    simp only [h, lt_irrefl, ↓reduceIte, Nat.sub_self]
    rw [hg_cons (φ 0)]
    simp
  have hnotbad := hg_min (φ 0) h (fun k hk => by simp [h, hk]) hlt
  unfold IsBadSeq at hnotbad
  push Not at hnotbad
  obtain ⟨p, q, hpq, hemb⟩ := hnotbad
  by_cases hq : q < φ 0
  · have hp : p < φ 0 := lt_trans hpq hq
    simp only [h, hp, hq, ↓reduceIte] at hemb
    exact hg_bad p q hpq hemb
  · by_cases hp : p < φ 0
    · simp only [h, hp, hq, ↓reduceIte] at hemb
      have hsub : ListEmb r (g p) (g (φ (q - φ 0))) := by
        rw [hg_cons (φ (q - φ 0))]
        exact hemb.skip_any (a (φ (q - φ 0)))
      have hplt : p < φ (q - φ 0) := lt_of_lt_of_le hp (φ.monotone (Nat.zero_le _))
      exact hg_bad p (φ (q - φ 0)) hplt hsub
    · simp only [h, hp, hq, ↓reduceIte] at hemb
      have hle : p - φ 0 < q - φ 0 := by omega
      have h1 : r (a (φ (p - φ 0))) (a (φ (q - φ 0))) := hφ (p - φ 0) (q - φ 0) (le_of_lt hle)
      have hsub : ListEmb r (g (φ (p - φ 0))) (g (φ (q - φ 0))) := by
        rw [hg_cons (φ (p - φ 0)), hg_cons (φ (q - φ 0))]
        exact .cons h1 hemb
      exact hg_bad (φ (p - φ 0)) (φ (q - φ 0)) (φ.strictMono hle) hsub

end Higman

/-! ### 2. Kruskal's Tree Theorem for labeled finite cotrees -/

section Kruskal

/-- A finite rooted tree with leaves labeled in `W` and internal nodes labeled by `Bool`
(`false` = disjoint union, `true` = complete join). -/
inductive LabelCotree (W : Type*) : Type _
  | leaf (w : W) : LabelCotree W
  | node (b : Bool) (children : List (LabelCotree W)) : LabelCotree W

namespace LabelCotree

/-- The number of nodes in a `LabelCotree`. -/
def size {W : Type*} : LabelCotree W → ℕ
  | leaf _ => 1
  | node _ cs => 1 + sizeList cs
where
  sizeList : List (LabelCotree W) → ℕ
    | [] => 0
    | c :: cs => size c + sizeList cs

theorem size_lt_node {W : Type*} {b : Bool} {cs : List (LabelCotree W)} {c : LabelCotree W}
    (hc : c ∈ cs) : size c < size (node b cs) := by
  suffices h : size c ≤ size.sizeList cs by simp only [size]; omega
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    simp only [size.sizeList]
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Helper inductive list embedding for defining `LabelCotree.Emb` cleanly by structural
recursion on the target tree's size. -/
def Emb {W : Type*} (r : W → W → Prop) : LabelCotree W → LabelCotree W → Prop
  | leaf w₁, leaf w₂ => r w₁ w₂
  | leaf w₁, node _ cs₂ => ∃ c : {x // x ∈ cs₂}, Emb r (leaf w₁) c.1
  | node _ _, leaf _ => False
  | node b₁ cs₁, node b₂ cs₂ =>
    (∃ c : {x // x ∈ cs₂}, Emb r (node b₁ cs₁) c.1) ∨
      (b₁ = b₂ ∧ ListEmb (fun x y => ∃ _ : y ∈ cs₂, Emb r x y) cs₁ cs₂)
termination_by _ t₂ => size t₂
decreasing_by
  · exact size_lt_node c.2
  · exact size_lt_node c.2
  · exact size_lt_node ‹_›

theorem emb_leaf_leaf {W : Type*} {r : W → W → Prop} (w₁ w₂ : W) :
    Emb r (leaf w₁) (leaf w₂) ↔ r w₁ w₂ := by
  rw [Emb]

theorem emb_leaf_node {W : Type*} {r : W → W → Prop} (w₁ : W) (b₂ : Bool)
    (cs₂ : List (LabelCotree W)) :
    Emb r (leaf w₁) (node b₂ cs₂) ↔ ∃ c ∈ cs₂, Emb r (leaf w₁) c := by
  rw [Emb]
  exact ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

theorem emb_node_leaf {W : Type*} {r : W → W → Prop} (b₁ : Bool)
    (cs₁ : List (LabelCotree W)) (w₂ : W) :
    Emb r (node b₁ cs₁) (leaf w₂) ↔ False := by
  rw [Emb]

private theorem listEmb_congr_right {α : Type*} {r₁ r₂ : α → α → Prop} {xs ys : List α}
    (h : ∀ x y, y ∈ ys → (r₁ x y ↔ r₂ x y)) : ListEmb r₁ xs ys ↔ ListEmb r₂ xs ys := by
  constructor
  · intro hL
    induction hL with
    | nil zs => exact .nil zs
    | skip y _ ih => exact .skip y (ih fun a b hb => h a b (List.mem_cons_of_mem y hb))
    | cons hxy _ ih =>
      exact .cons ((h _ _ (List.mem_cons_self ..)).mp hxy)
        (ih fun a b hb => h a b (List.mem_cons_of_mem _ hb))
  · intro hL
    induction hL with
    | nil zs => exact .nil zs
    | skip y _ ih => exact .skip y (ih fun a b hb => h a b (List.mem_cons_of_mem y hb))
    | cons hxy _ ih =>
      exact .cons ((h _ _ (List.mem_cons_self ..)).mpr hxy)
        (ih fun a b hb => h a b (List.mem_cons_of_mem _ hb))

theorem emb_node_node {W : Type*} {r : W → W → Prop} (b₁ : Bool)
    (cs₁ : List (LabelCotree W)) (b₂ : Bool) (cs₂ : List (LabelCotree W)) :
    Emb r (node b₁ cs₁) (node b₂ cs₂) ↔
      (∃ c ∈ cs₂, Emb r (node b₁ cs₁) c) ∨ (b₁ = b₂ ∧ ListEmb (Emb r) cs₁ cs₂) := by
  conv_lhs => rw [Emb]
  refine or_congr ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩
    (and_congr_right fun _ => ?_)
  exact listEmb_congr_right fun x y hy => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩

theorem Emb.refl {W : Type*} {r : W → W → Prop} [Std.Refl r] :
    ∀ t : LabelCotree W, Emb r t t := by
  intro t
  induction hsz : size t using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases t with
    | leaf w =>
      rw [emb_leaf_leaf]
      exact _root_.refl w
    | node b cs =>
      rw [emb_node_node]
      right
      refine ⟨rfl, ?_⟩
      have hall : ∀ c ∈ cs, Emb r c c := fun c hc =>
        ih (size c) (hsz ▸ size_lt_node hc) c rfl
      clear hsz ih
      induction cs with
      | nil => exact .nil []
      | cons c xs ihxs =>
        exact .cons (hall c (List.mem_cons_self ..))
          (ihxs fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem Emb.of_mem {W : Type*} {r : W → W → Prop} {t₁ c : LabelCotree W} {b₂ : Bool}
    {cs₂ : List (LabelCotree W)} (hc : c ∈ cs₂) (h : Emb r t₁ c) :
    Emb r t₁ (node b₂ cs₂) := by
  cases t₁ with
  | leaf w₁ => exact (emb_leaf_node w₁ b₂ cs₂).mpr ⟨c, hc, h⟩
  | node b₁ cs₁ => exact (emb_node_node b₁ cs₁ b₂ cs₂).mpr (.inl ⟨c, hc, h⟩)

theorem Emb.trans {W : Type*} {r : W → W → Prop} [IsTrans W r] :
    ∀ {t₁ t₂ t₃ : LabelCotree W}, Emb r t₁ t₂ → Emb r t₂ t₃ → Emb r t₁ t₃ := by
  intro t₁ t₂ t₃
  induction hsz : size t₁ + size t₂ + size t₃ using Nat.strong_induction_on
      generalizing t₁ t₂ t₃ with
  | ind n ih =>
    intro h12 h23
    cases t₃ with
    | leaf w₃ =>
      cases t₂ with
      | node b₂ cs₂ => exact ((emb_node_leaf b₂ cs₂ w₃).mp h23).elim
      | leaf w₂ =>
        cases t₁ with
        | node b₁ cs₁ => exact ((emb_node_leaf b₁ cs₁ w₂).mp h12).elim
        | leaf w₁ =>
          rw [emb_leaf_leaf] at h12 h23 ⊢
          exact IsTrans.trans _ _ _ h12 h23
    | node b₃ cs₃ =>
      cases t₂ with
      | leaf w₂ =>
        cases t₁ with
        | node b₁ cs₁ => exact ((emb_node_leaf b₁ cs₁ w₂).mp h12).elim
        | leaf w₁ =>
          obtain ⟨c, hc, h2c⟩ := (emb_leaf_node w₂ b₃ cs₃).mp h23
          have hsz' : size (leaf w₁) + size (leaf w₂) + size c < n := by
            have := size_lt_node (b := b₃) hc; omega
          exact Emb.of_mem hc (ih _ hsz' rfl h12 h2c)
      | node b₂ cs₂ =>
        rcases (emb_node_node b₂ cs₂ b₃ cs₃).mp h23 with ⟨c, hc, h2c⟩ | ⟨rfl, hlist23⟩
        · have hsz' : size t₁ + size (node b₂ cs₂) + size c < n := by
            have := size_lt_node (b := b₃) hc; omega
          exact Emb.of_mem hc (ih _ hsz' rfl h12 h2c)
        · have hmem : ∀ {xs ys : List (LabelCotree W)}, ListEmb (Emb r) xs ys →
              ∀ c ∈ xs, ∃ d ∈ ys, Emb r c d := by
            intro xs ys hL
            induction hL with
            | nil _ => intro _ hc; cases hc
            | skip y _ ihL =>
              intro c hc
              obtain ⟨d, hd, hcd⟩ := ihL c hc
              exact ⟨d, List.mem_cons_of_mem y hd, hcd⟩
            | cons hxy _ ihL =>
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hmem'
              · exact ⟨_, List.mem_cons_self .., hxy⟩
              · obtain ⟨d, hd, hcd⟩ := ihL c hmem'
                exact ⟨d, List.mem_cons_of_mem _ hd, hcd⟩
          cases t₁ with
          | leaf w₁ =>
            obtain ⟨c, hc, h1c⟩ := (emb_leaf_node w₁ b₂ cs₂).mp h12
            obtain ⟨d, hd, hcd⟩ := hmem hlist23 c hc
            have hsz' : size (leaf w₁) + size c + size d < n := by
              have h1 := size_lt_node (b := b₂) hc
              have h2 := size_lt_node (b := b₂) hd
              omega
            exact Emb.of_mem hd (ih _ hsz' rfl h1c hcd)
          | node b₁ cs₁ =>
            rcases (emb_node_node b₁ cs₁ b₂ cs₂).mp h12 with ⟨c, hc, h1c⟩ | ⟨rfl, hlist12⟩
            · obtain ⟨d, hd, hcd⟩ := hmem hlist23 c hc
              have hsz' : size (node b₁ cs₁) + size c + size d < n := by
                have h1 := size_lt_node (b := b₂) hc
                have h2 := size_lt_node (b := b₂) hd
                omega
              exact Emb.of_mem hd (ih _ hsz' rfl h1c hcd)
            · rw [emb_node_node]
              right
              refine ⟨rfl, ?_⟩
              have hlist_trans : ∀ {xs ys zs : List (LabelCotree W)},
                  (∀ x ∈ xs, size x < size (node b₁ cs₁)) →
                  (∀ y ∈ ys, size y < size (node b₁ cs₂)) →
                  (∀ z ∈ zs, size z < size (node b₁ cs₃)) →
                  ListEmb (Emb r) xs ys → ListEmb (Emb r) ys zs → ListEmb (Emb r) xs zs := by
                intro xs ys zs hxs hys hzs hL1 hL2
                induction hL2 generalizing xs with
                | nil _ =>
                  cases hL1
                  exact .nil _
                | @skip y ys' zs' z hL2' ihL2 =>
                  exact (ihL2 hxs hys
                    (fun w hw => hzs w (List.mem_cons_of_mem z hw)) hL1).skip_any z
                | @cons y z ys' zs' hyz hL2' ihL2 =>
                  cases hL1 with
                  | nil _ => exact .nil _
                  | @skip x xs' _ _ hL1' =>
                    exact (ihL2 hxs (fun w hw => hys w (List.mem_cons_of_mem y hw))
                      (fun w hw => hzs w (List.mem_cons_of_mem z hw)) hL1').skip_any z
                  | @cons x _ xs' _ hxy hL1' =>
                    have hsz' : size x + size y + size z < n := by
                      have hx := hxs x (List.mem_cons_self ..)
                      have hy := hys y (List.mem_cons_self ..)
                      have hz := hzs z (List.mem_cons_self ..)
                      omega
                    exact .cons (ih _ hsz' rfl hxy hyz)
                      (ihL2 (fun w hw => hxs w (List.mem_cons_of_mem x hw))
                        (fun w hw => hys w (List.mem_cons_of_mem y hw))
                        (fun w hw => hzs w (List.mem_cons_of_mem z hw)) hL1')
              exact hlist_trans (fun _ h => size_lt_node h) (fun _ h => size_lt_node h)
                (fun _ h => size_lt_node h) hlist12 hlist23

instance {W : Type*} {r : W → W → Prop} [IsPreorder W r] :
    IsPreorder (LabelCotree W) (Emb r) where
  refl := Emb.refl
  trans _ _ _ := Emb.trans

end LabelCotree

/-- **Kruskal's Tree Theorem** for `LabelCotree W`: if `r` is a well-quasi-order on `W`, then
`LabelCotree.Emb r` is a well-quasi-order on `LabelCotree W`. -/
theorem wellQuasiOrdered_labelCotree {W : Type*} {r : W → W → Prop} [IsPreorder W r]
    (hr : WellQuasiOrdered r) : WellQuasiOrdered (LabelCotree.Emb r) := by
  classical
  by_contra hnot
  unfold WellQuasiOrdered at hnot
  push Not at hnot
  obtain ⟨g, hg_bad, hg_min⟩ := exists_minimal_bad_seq LabelCotree.size hnot
  let IsChild (n : ℕ) (c : LabelCotree W) : Prop :=
    ∃ b cs, g n = .node b cs ∧ c ∈ cs
  let S := {c : LabelCotree W // ∃ n, IsChild n c}
  let rS : S → S → Prop := fun x y => LabelCotree.Emb r x.1 y.1
  have : IsPreorder S rS :=
    { refl x := LabelCotree.Emb.refl x.1
      trans _ _ _ := LabelCotree.Emb.trans }
  have hS_wqo : WellQuasiOrdered rS := by
    by_contra hSnot
    unfold WellQuasiOrdered at hSnot
    push Not at hSnot
    obtain ⟨f, hf_bad⟩ := hSnot
    let idx : ℕ → ℕ := fun k => Nat.find (f k).2
    have hidx : ∀ k, IsChild (idx k) (f k).1 := fun k => Nat.find_spec (f k).2
    let P : ℕ → Prop := fun m => ∃ k, idx k = m
    have hP : ∃ m, P m := ⟨idx 0, 0, rfl⟩
    let n₀ := Nat.find hP
    obtain ⟨k₀, hk₀⟩ := Nat.find_spec hP
    have hmin_idx : ∀ k, n₀ ≤ idx k := fun k => Nat.find_min' hP ⟨k, rfl⟩
    let h : ℕ → LabelCotree W := fun m => if m < n₀ then g m else (f (k₀ + (m - n₀))).1
    have hlt : LabelCotree.size (h n₀) < LabelCotree.size (g n₀) := by
      simp only [h, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.add_zero]
      obtain ⟨b, cs, hgn, hmem⟩ := hk₀ ▸ hidx k₀
      rw [hgn]
      exact LabelCotree.size_lt_node hmem
    have hnotbad := hg_min n₀ h (fun k hk => by simp [h, hk]) hlt
    unfold IsBadSeq at hnotbad
    push Not at hnotbad
    obtain ⟨p, q, hpq, hemb⟩ := hnotbad
    by_cases hq : q < n₀
    · have hp : p < n₀ := lt_trans hpq hq
      simp only [h, hp, hq, ↓reduceIte] at hemb
      exact hg_bad p q hpq hemb
    · by_cases hp : p < n₀
      · simp only [h, hp, hq, ↓reduceIte] at hemb
        let j := k₀ + (q - n₀)
        obtain ⟨b, cs, hgj, hmem⟩ := hidx j
        have hgp : LabelCotree.Emb r (g p) (g (idx j)) := by
          rw [hgj]
          exact LabelCotree.Emb.of_mem hmem hemb
        exact hg_bad p (idx j) (lt_of_lt_of_le hp (hmin_idx j)) hgp
      · simp only [h, hp, hq, ↓reduceIte] at hemb
        exact hf_bad (k₀ + (p - n₀)) (k₀ + (q - n₀)) (by omega) hemb
  let tag : ℕ → Fin 3 := fun n =>
    match g n with
    | .leaf _ => 0
    | .node false _ => 1
    | .node true _ => 2
  have hinf : ∃ c : Fin 3, {n : ℕ | tag n = c}.Infinite := by
    by_contra hall
    push Not at hall
    have hfin : (Set.univ : Set ℕ).Finite := by
      have huniv : (Set.univ : Set ℕ) = ⋃ c : Fin 3, {n : ℕ | tag n = c} := by
        ext n; simp
      rw [huniv]
      exact Set.finite_iUnion hall
    exact Set.infinite_univ hfin
  obtain ⟨c, hc_inf⟩ := hinf
  have hstep_inf : ∀ m : ℕ, ∃ n > m, tag n = c := fun m => by
    obtain ⟨n, hn_mem, hn_gt⟩ := hc_inf.exists_gt m
    exact ⟨n, hn_gt, hn_mem⟩
  let φ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hstep_inf 0)) fun _ prev => Classical.choose (hstep_inf prev)
  have hφ_tag : ∀ k, tag (φ k) = c := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hstep_inf 0)).2
    | succ k => exact (Classical.choose_spec (hstep_inf (φ k))).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hstep_inf (φ k))).1
  fin_cases c
  · have hleaf : ∀ k, ∃ w : W, g (φ k) = .leaf w := fun k => by
      have ht := hφ_tag k
      cases hgk : g (φ k) with
      | leaf w => exact ⟨w, rfl⟩
      | node b cs => cases b <;> simp [tag, hgk] at ht
    choose w hw using hleaf
    obtain ⟨i, j, hij, hwij⟩ := hr w
    refine hg_bad (φ i) (φ j) (hφ_mono hij) ?_
    rw [hw i, hw j, LabelCotree.emb_leaf_leaf]
    exact hwij
  · have hnode : ∀ k, ∃ cs : List (LabelCotree W), g (φ k) = .node false cs := fun k => by
      have ht := hφ_tag k
      cases hgk : g (φ k) with
      | leaf _ => simp [tag, hgk] at ht
      | node b cs => cases b with
        | false => exact ⟨cs, rfl⟩
        | true => simp [tag, hgk] at ht
    choose cs hcs using hnode
    let liftList : ∀ k, List S := fun k =>
      (cs k).attach.map fun ⟨x, hx⟩ => ⟨x, φ k, false, cs k, hcs k, hx⟩
    have hmap_val : ∀ k, (liftList k).map Subtype.val = cs k := fun k => by
      simp [liftList]
    obtain ⟨i, j, hij, hL⟩ := wellQuasiOrdered_listEmb hS_wqo liftList
    have hL' : ListEmb (LabelCotree.Emb r) (cs i) (cs j) := by
      rw [← hmap_val i, ← hmap_val j]
      generalize liftList i = l₁ at hL
      generalize liftList j = l₂ at hL
      induction hL with
      | nil ys => exact .nil _
      | skip y _ ih => exact .skip y.1 ih
      | cons hxy _ ih => exact .cons hxy ih
    refine hg_bad (φ i) (φ j) (hφ_mono hij) ?_
    rw [hcs i, hcs j, LabelCotree.emb_node_node]
    exact .inr ⟨rfl, hL'⟩
  · have hnode : ∀ k, ∃ cs : List (LabelCotree W), g (φ k) = .node true cs := fun k => by
      have ht := hφ_tag k
      cases hgk : g (φ k) with
      | leaf _ => simp [tag, hgk] at ht
      | node b cs => cases b with
        | false => simp [tag, hgk] at ht
        | true => exact ⟨cs, rfl⟩
    choose cs hcs using hnode
    let liftList : ∀ k, List S := fun k =>
      (cs k).attach.map fun ⟨x, hx⟩ => ⟨x, φ k, true, cs k, hcs k, hx⟩
    have hmap_val : ∀ k, (liftList k).map Subtype.val = cs k := fun k => by
      simp [liftList]
    obtain ⟨i, j, hij, hL⟩ := wellQuasiOrdered_listEmb hS_wqo liftList
    have hL' : ListEmb (LabelCotree.Emb r) (cs i) (cs j) := by
      rw [← hmap_val i, ← hmap_val j]
      generalize liftList i = l₁ at hL
      generalize liftList j = l₂ at hL
      induction hL with
      | nil ys => exact .nil _
      | skip y _ ih => exact .skip y.1 ih
      | cons hxy _ ih => exact .cons hxy ih
    refine hg_bad (φ i) (φ j) (hφ_mono hij) ?_
    rw [hcs i, hcs j, LabelCotree.emb_node_node]
    exact .inr ⟨rfl, hL'⟩

end Kruskal

/-! ### 3. WQO of labeled finite cographs (Damaschke–Ding) -/

section LabeledCographs

/-- A `W`-labeled simple graph on vertex type `V`. -/
structure LabeledGraph (W : Type*) (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The vertex labeling into `W`. -/
  label : V → W

/-- A labeled induced-subgraph embedding from `G₁` into `G₂` relative to a quasi-order `r` on
`W`: an induced-subgraph embedding `f : G₁.graph ↪g G₂.graph` with `r (G₁.label v) (G₂.label (f v))`
for all `v`. -/
structure LabeledEmbedding {W V₁ V₂ : Type*} (r : W → W → Prop)
    (G₁ : LabeledGraph W V₁) (G₂ : LabeledGraph W V₂) where
  /-- The underlying induced-subgraph embedding. -/
  toEmb : G₁.graph ↪g G₂.graph
  /-- Monotonicity of labels along the embedding. -/
  label_rel : ∀ v : V₁, r (G₁.label v) (G₂.label (toEmb v))

/-- Composition of labeled embeddings. -/
def LabeledEmbedding.comp {W V₁ V₂ V₃ : Type*} {r : W → W → Prop} [IsTrans W r]
    {G₁ : LabeledGraph W V₁} {G₂ : LabeledGraph W V₂} {G₃ : LabeledGraph W V₃}
    (g : LabeledEmbedding r G₂ G₃) (f : LabeledEmbedding r G₁ G₂) :
    LabeledEmbedding r G₁ G₃ where
  toEmb := g.toEmb.comp f.toEmb
  label_rel v := IsTrans.trans _ _ _ (f.label_rel v) (g.label_rel (f.toEmb v))

/-- A label-preserving graph isomorphism between `W`-labeled graphs. -/
structure LabeledIso {W V₁ V₂ : Type*} (G₁ : LabeledGraph W V₁) (G₂ : LabeledGraph W V₂) where
  /-- The underlying graph isomorphism. -/
  toIso : G₁.graph ≃g G₂.graph
  /-- Label preservation. -/
  label_eq : ∀ v : V₁, G₂.label (toIso v) = G₁.label v

/-- A label-preserving isomorphism induces a labeled embedding for any reflexive relation `r`. -/
def LabeledIso.toLabeledEmbedding {W V₁ V₂ : Type*} {r : W → W → Prop} [Std.Refl r]
    {G₁ : LabeledGraph W V₁} {G₂ : LabeledGraph W V₂} (e : LabeledIso G₁ G₂) :
    LabeledEmbedding r G₁ G₂ where
  toEmb := e.toIso.toEmbedding
  label_rel v := by
    change r (G₁.label v) (G₂.label (e.toIso v))
    rw [e.label_eq v]
    exact refl _

/-- Symmetric inverse of a `LabeledIso`. -/
def LabeledIso.symm {W V₁ V₂ : Type*} {G₁ : LabeledGraph W V₁} {G₂ : LabeledGraph W V₂}
    (e : LabeledIso G₁ G₂) : LabeledIso G₂ G₁ where
  toIso := e.toIso.symm
  label_eq v := by
    have h := e.label_eq (e.toIso.symm v)
    simpa using h.symm

namespace LabelCotree

mutual
/-- The vertex type (leaves) of a `LabelCotree`. -/
@[expose] def Vert {W : Type*} : LabelCotree W → Type
  | leaf _ => Unit
  | node _ cs => VertList cs

/-- The vertex type of a list of `LabelCotree` children. -/
@[expose] def VertList {W : Type*} : List (LabelCotree W) → Type
  | [] => Empty
  | c :: cs => Vert c ⊕ VertList cs
end

mutual
/-- The labeled graph represented by a `LabelCotree`. -/
@[expose] def toGraph {W : Type*} : (t : LabelCotree W) → LabeledGraph W (Vert t)
  | leaf w => ⟨⊥, fun _ => w⟩
  | node b cs => toGraphList b cs

/-- The labeled graph represented by a list of `LabelCotree` children. -/
@[expose] def toGraphList {W : Type*} (b : Bool) :
    (cs : List (LabelCotree W)) → LabeledGraph W (VertList cs)
  | [] => ⟨⊥, Empty.elim⟩
  | c :: cs =>
    let G₁ := toGraph c
    let G₂ := toGraphList b cs
    ⟨if b then G₁.graph.join G₂.graph else G₁.graph ⊕g G₂.graph,
      Sum.elim G₁.label G₂.label⟩
end

/-- Auxiliary embedding of a child's graph into the list graph `toGraphList`. -/
private noncomputable def memChildEmb {W : Type*} {r : W → W → Prop} [Std.Refl r] (b : Bool) :
    ∀ {c : LabelCotree W} {cs : List (LabelCotree W)}, c ∈ cs →
      LabeledEmbedding r (toGraph c) (toGraphList b cs)
  | _, [], hc => nomatch hc
  | c, x :: xs, hc => by
    classical
    by_cases hcx : c = x
    · subst hcx
      cases b with
      | false =>
        exact ⟨⟨⟨Sum.inl, Sum.inl_injective⟩, fun {u v} => Iff.rfl⟩, fun v => refl _⟩
      | true =>
        exact ⟨SimpleGraph.Embedding.joinInl (G := (toGraph c).graph)
          (H := (toGraphList true xs).graph), fun v => refl _⟩
    · have hmem : c ∈ xs := (List.mem_cons.mp hc).resolve_left hcx
      let eSub := memChildEmb (r := r) b hmem
      cases b with
      | false =>
        let inrEmb : (toGraphList false xs).graph ↪g
            ((toGraph x).graph ⊕g (toGraphList false xs).graph) :=
          ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {u v} => Iff.rfl⟩
        exact ⟨inrEmb.comp eSub.toEmb, fun v => eSub.label_rel v⟩
      | true =>
        exact ⟨(SimpleGraph.Embedding.joinInr (G := (toGraph x).graph)
          (H := (toGraphList true xs).graph)).comp eSub.toEmb, fun v => eSub.label_rel v⟩

/-- A Kruskal tree embedding `Emb r t₁ t₂` induces a labeled induced-subgraph embedding
`toGraph t₁ → toGraph t₂`. -/
theorem emb_to_labeledEmbedding {W : Type*} {r : W → W → Prop} [IsPreorder W r] :
    ∀ {t₁ t₂ : LabelCotree W}, Emb r t₁ t₂ →
      Nonempty (LabeledEmbedding r (toGraph t₁) (toGraph t₂)) := by
  intro t₁ t₂
  induction hsz : size t₂ using Nat.strong_induction_on generalizing t₁ t₂ with
  | ind n ih =>
    intro hemb
    cases t₂ with
    | leaf w₂ =>
      cases t₁ with
      | node b₁ cs₁ => exact ((emb_node_leaf b₁ cs₁ w₂).mp hemb).elim
      | leaf w₁ =>
        rw [emb_leaf_leaf] at hemb
        exact ⟨⟨⟨⟨id, Function.injective_id⟩, fun {_ _} => Iff.rfl⟩, fun _ => hemb⟩⟩
    | node b₂ cs₂ =>
      have hchild : ∀ {c : LabelCotree W}, c ∈ cs₂ → Emb r t₁ c →
          Nonempty (LabeledEmbedding r (toGraph t₁) (toGraph (node b₂ cs₂))) := by
        intro c hc htc
        obtain ⟨e⟩ := ih (size c) (hsz ▸ size_lt_node hc) rfl htc
        exact ⟨(memChildEmb b₂ hc).comp e⟩
      cases t₁ with
      | leaf w₁ =>
        obtain ⟨c, hc, htc⟩ := (emb_leaf_node w₁ b₂ cs₂).mp hemb
        exact hchild hc htc
      | node b₁ cs₁ =>
        rcases (emb_node_node b₁ cs₁ b₂ cs₂).mp hemb with ⟨c, hc, htc⟩ | ⟨rfl, hL⟩
        · exact hchild hc htc
        · suffices hlist : ∀ {xs ys : List (LabelCotree W)},
              (∀ y ∈ ys, size y < n) →
              ListEmb (Emb r) xs ys →
              Nonempty (LabeledEmbedding r (toGraphList b₁ xs)
                (toGraphList b₁ ys)) from
            hlist (fun y hy => hsz ▸ size_lt_node hy) hL
          intro xs ys hys hList
          induction hList with
          | nil zs =>
            exact ⟨⟨⟨⟨Empty.elim, fun a => a.elim⟩, fun {a} => a.elim⟩, fun a => a.elim⟩⟩
          | @skip x xs' ys' y hL' ihL =>
            obtain ⟨e⟩ := ihL (fun w hw => hys w (List.mem_cons_of_mem y hw))
            cases b₁ with
            | false =>
              let inrEmb : (toGraphList false ys').graph ↪g
                  ((toGraph y).graph ⊕g (toGraphList false ys').graph) :=
                ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {u v} => Iff.rfl⟩
              exact ⟨⟨inrEmb.comp e.toEmb, fun v => e.label_rel v⟩⟩
            | true =>
              let inrEmb := SimpleGraph.Embedding.joinInr (G := (toGraph y).graph)
                (H := (toGraphList true ys').graph)
              exact ⟨⟨inrEmb.comp e.toEmb, fun v => e.label_rel v⟩⟩
          | @cons x y xs' ys' hxy hL' ihL =>
            obtain ⟨ex⟩ := ih (size y) (hys y (List.mem_cons_self ..)) rfl hxy
            obtain ⟨exs⟩ := ihL (fun w hw => hys w (List.mem_cons_of_mem y hw))
            cases b₁ with
            | false =>
              refine ⟨⟨⟨⟨Sum.map ex.toEmb exs.toEmb,
                  Sum.map_injective.mpr ⟨ex.toEmb.injective, exs.toEmb.injective⟩⟩,
                  fun {u v} => ?_⟩, fun v => ?_⟩⟩
              · cases u <;> cases v
                · exact ex.toEmb.map_rel_iff
                · exact ⟨fun h => False.elim (by cases h), fun h => False.elim (by cases h)⟩
                · exact ⟨fun h => False.elim (by cases h), fun h => False.elim (by cases h)⟩
                · exact exs.toEmb.map_rel_iff
              · cases v with
                | inl u => exact ex.label_rel u
                | inr u => exact exs.label_rel u
            | true =>
              refine ⟨⟨⟨⟨Sum.map ex.toEmb exs.toEmb,
                  Sum.map_injective.mpr ⟨ex.toEmb.injective, exs.toEmb.injective⟩⟩,
                  fun {u v} => ?_⟩, fun v => ?_⟩⟩
              · cases u <;> cases v
                · exact ex.toEmb.map_rel_iff
                · exact ⟨fun _ => trivial, fun _ => trivial⟩
                · exact ⟨fun _ => trivial, fun _ => trivial⟩
                · exact exs.toEmb.map_rel_iff
              · cases v with
                | inl u => exact ex.label_rel u
                | inr u => exact exs.label_rel u

/-- Every finite `W`-labeled cograph is label-isomorphic to `toGraph t` for some
`t : LabelCotree W`. -/
theorem exists_labelCotree_of_isCograph.{u, v} {W : Type v} {V : Type u} [Finite V]
    (G : LabeledGraph W V) (hG : G.graph.IsCograph) :
    ∃ t : LabelCotree W, Nonempty (LabeledIso G (toGraph t)) := by
  classical
  have hcot : G.graph.IsCotree := SimpleGraph.isCograph_iff_isCotree.mp hG
  suffices h : ∀ {U : Type u} {H : SimpleGraph U}, H.IsCotree →
      ∀ (ℓ : U → W), ∃ t : LabelCotree W, Nonempty (LabeledIso ⟨H, ℓ⟩ (toGraph t)) from
    h hcot G.label
  intro U H hcot
  induction hcot with
  | @of_subsingleton U' H' hsub =>
    intro ℓ
    by_cases hne : Nonempty U'
    · obtain ⟨u₀⟩ := hne
      refine ⟨.leaf (ℓ u₀), ⟨⟨⟨⟨fun _ => (), fun _ => u₀, fun _ => Subsingleton.elim _ _,
          fun _ => rfl⟩, fun {a b} => by simp [Subsingleton.elim a b]⟩,
          fun v => by simp [toGraph, Subsingleton.elim v u₀]⟩⟩⟩
    · have : IsEmpty U' := not_nonempty_iff.mp hne
      refine ⟨.node false [], ⟨⟨⟨⟨isEmptyElim, Empty.elim, fun a => isEmptyElim a,
          fun a => a.elim⟩, fun {a} => isEmptyElim a⟩, fun a => isEmptyElim a⟩⟩⟩
  | @sum U₁ U₂ H₁ H₂ _ _ ih₁ ih₂ =>
    intro ℓ
    obtain ⟨t₁, ⟨e₁⟩⟩ := ih₁ (ℓ ∘ Sum.inl)
    obtain ⟨t₂, ⟨e₂⟩⟩ := ih₂ (ℓ ∘ Sum.inr)
    refine ⟨.node false [t₁, t₂], ⟨?_⟩⟩
    let equiv : (U₁ ⊕ U₂) ≃ Vert (.node false [t₁, t₂]) :=
      { toFun := fun
          | .inl u => .inl (e₁.toIso u)
          | .inr v => .inr (.inl (e₂.toIso v))
        invFun := fun
          | .inl u => .inl (e₁.toIso.symm u)
          | .inr (.inl v) => .inr (e₂.toIso.symm v)
          | .inr (.inr e) => e.elim
        left_inv := fun
          | .inl u => congrArg Sum.inl (e₁.toIso.symm_apply_apply u)
          | .inr v => congrArg Sum.inr (e₂.toIso.symm_apply_apply v)
        right_inv := fun
          | .inl u => congrArg Sum.inl (e₁.toIso.apply_symm_apply u)
          | .inr (.inl v) => congrArg (Sum.inr ∘ Sum.inl) (e₂.toIso.apply_symm_apply v)
          | .inr (.inr e) => e.elim }
    refine ⟨⟨equiv, fun {a b} => ?_⟩, fun v => ?_⟩
    · cases a <;> cases b
      · exact e₁.toIso.map_rel_iff
      · exact ⟨fun h => False.elim (by cases h), fun h => False.elim (by cases h)⟩
      · exact ⟨fun h => False.elim (by cases h), fun h => False.elim (by cases h)⟩
      · exact e₂.toIso.map_rel_iff
    · cases v with
      | inl u => exact e₁.label_eq u
      | inr v => exact e₂.label_eq v
  | @join U₁ U₂ H₁ H₂ _ _ ih₁ ih₂ =>
    intro ℓ
    obtain ⟨t₁, ⟨e₁⟩⟩ := ih₁ (ℓ ∘ Sum.inl)
    obtain ⟨t₂, ⟨e₂⟩⟩ := ih₂ (ℓ ∘ Sum.inr)
    refine ⟨.node true [t₁, t₂], ⟨?_⟩⟩
    let equiv : (U₁ ⊕ U₂) ≃ Vert (.node true [t₁, t₂]) :=
      { toFun := fun
          | .inl u => .inl (e₁.toIso u)
          | .inr v => .inr (.inl (e₂.toIso v))
        invFun := fun
          | .inl u => .inl (e₁.toIso.symm u)
          | .inr (.inl v) => .inr (e₂.toIso.symm v)
          | .inr (.inr e) => e.elim
        left_inv := fun
          | .inl u => congrArg Sum.inl (e₁.toIso.symm_apply_apply u)
          | .inr v => congrArg Sum.inr (e₂.toIso.symm_apply_apply v)
        right_inv := fun
          | .inl u => congrArg Sum.inl (e₁.toIso.apply_symm_apply u)
          | .inr (.inl v) => congrArg (Sum.inr ∘ Sum.inl) (e₂.toIso.apply_symm_apply v)
          | .inr (.inr e) => e.elim }
    refine ⟨⟨equiv, fun {a b} => ?_⟩, fun v => ?_⟩
    · cases a <;> cases b
      · exact e₁.toIso.map_rel_iff
      · exact ⟨fun _ => trivial, fun _ => trivial⟩
      · exact ⟨fun _ => trivial, fun _ => trivial⟩
      · exact e₂.toIso.map_rel_iff
    · cases v with
      | inl u => exact e₁.label_eq u
      | inr v => exact e₂.label_eq v
  | @of_iso U₁ U₂ H₁ H₂ e _ ih =>
    intro ℓ
    obtain ⟨t, ⟨et⟩⟩ := ih (ℓ ∘ e)
    refine ⟨t, ⟨⟨et.toIso.comp e.symm, fun v => ?_⟩⟩⟩
    have h1 := et.label_eq (e.symm v)
    simpa using h1

end LabelCotree

/-- The type of finite `W`-labeled cographs on canonical `Fin n` vertex sets. -/
abbrev LabeledFinCograph (W : Type*) : Type _ :=
  Σ n : ℕ, {G : LabeledGraph W (Fin n) // G.graph.IsCograph}

/-- **Damaschke–Ding Theorem** (`[Theorem 2]{labelledwqo}`, used in Theorem 3.5): finite `W`-labeled
`P₄`-free graphs form a well-quasi-order under the labeled induced-subgraph relation whenever `W` is
a well-quasi-order. -/
theorem wellQuasiOrdered_labeledFinCograph {W : Type*} {r : W → W → Prop} [IsPreorder W r]
    (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (fun G₁ G₂ : LabeledFinCograph W =>
      Nonempty (LabeledEmbedding r G₁.2.1 G₂.2.1)) := by
  intro f
  have hrep : ∀ k : ℕ, ∃ t : LabelCotree W,
      Nonempty (LabeledIso (f k).2.1 (LabelCotree.toGraph t)) :=
    fun k => LabelCotree.exists_labelCotree_of_isCograph (f k).2.1 (f k).2.2
  choose t ht using hrep
  obtain ⟨i, j, hij, hemb⟩ := wellQuasiOrdered_labelCotree hr t
  obtain ⟨eij⟩ := LabelCotree.emb_to_labeledEmbedding hemb
  obtain ⟨ei⟩ := ht i
  obtain ⟨ej⟩ := ht j
  exact ⟨i, j, hij, ⟨ej.symm.toLabeledEmbedding.comp (eij.comp ei.toLabeledEmbedding)⟩⟩

end LabeledCographs

end Papers.arxiv_2512_09832
