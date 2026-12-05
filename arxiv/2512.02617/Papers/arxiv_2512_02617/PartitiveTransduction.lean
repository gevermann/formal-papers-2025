module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.PartitiveTree
import Mathlib.Tactic

/-!
# MSO-Transduction for Weakly-Partitive Trees (`cor:partitive`)

This module formalizes Corollary `\label{cor:partitive}` (`main.tex:216-218, 560-568`): a
non-deterministic `MSO`-transduction (using zero counting quantifiers) that, given any finite
weakly-partitive set system `(U, 𝒮)` modelled as a `{SET}`-structure, outputs its weakly-partitive
tree `(T, λ, <)`. It also provides a parametric overlay transduction
`partitiveOverlayWithLeaderTransduction Ω` that preserves an arbitrary extra vocabulary `Ω` on `U`
and exposes `(T, λ, <)` and `repLeaf` for weakly-bipartitive and graph-decomposition transductions.

## Main definitions

- `strongSetFormula`, `addStrongSetInterp`: MSO-interpretation adding `SET!` for strong sets
  (`main.tex:564`).
- `partitiveOverlayWithLeaderTransduction`: parametric `MSO`-transduction from `setVocab + Ω` to
  `(setVocab + Ω) + partitiveTreeLeaderVocab`.
- `partitiveTransduction`: `MSO`-transduction from `setVocab` to `partitiveTreeVocab`.

## Main results

- `partitiveOverlayWithLeader_spec`: exact correctness of the parametric overlay transduction on
  any `(setVocab + Ω)`-structure whose left `{SET}`-reduct is a weakly-partitive system.
- `cor_partitive` (`\label{cor:partitive}`, `main.tex:216-218`).
-/

public section

namespace Papers.arxiv_2512_02617

open WeaklyPartitiveSystem (partitiveTreeVocab partitiveTreeLeaderVocab)

universe u

/-! ### Helper Utilities for Top-Domain Interpretations and Laminar Transport -/

private theorem p_realize_congr_vec {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) :
    φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

private theorem p_snoc_lt {α : Type u} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin (n + 1))
    (hi : i.1 < n) {b : α} (hb : f ⟨i.1, hi⟩ = b) : Fin.snoc (α := fun _ ↦ α) f a i = b := by
  conv_lhs => rw [show i = (⟨i.1, hi⟩ : Fin n).castSucc from Fin.ext rfl]
  rw [Fin.snoc_castSucc (α := fun _ ↦ α)]; exact hb

private theorem p_snoc_last {α : Type u} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin (n + 1))
    (hi : i.1 = n) : Fin.snoc (α := fun _ ↦ α) f a i = a := by
  have h : i = Fin.last n := Fin.ext hi
  rw [h, Fin.snoc_last (α := fun _ ↦ α)]

private def p_subtypeTopEquiv {L L' : ExtVocab} (A : ExtStructure.{u} L)
    (I : MSOInterpretation L L') (hdom : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun a := ⟨a, by rw [hdom]; exact (MSOFormula.realize_top A ![a] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem p_coe_map_eq_iff {L L' : ExtVocab} (A : ExtStructure.{u} L)
    (I : MSOInterpretation L L') (hdom : I.domain = .top)
    (P : Finset A.Univ → Prop) (X : Set (I.apply A).Univ) :
    (∃ G, P G ∧ (G : Set A.Univ) = Subtype.val '' X) ↔
      ∃ F, (∃ G, P G ∧ G.map (p_subtypeTopEquiv A I hdom).toEmbedding = F) ∧
        (F : Set (I.apply A).Univ) = X := by
  let e := p_subtypeTopEquiv A I hdom
  constructor
  · rintro ⟨G, hG, hGX⟩
    refine ⟨G.map e.toEmbedding, ⟨G, hG, rfl⟩, ?_⟩
    ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, hu, hux⟩
      rcases (hGX ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' X) with ⟨y, hy, hyu⟩
      exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
    · intro hx
      exact ⟨x.1, Finset.mem_coe.1 (hGX.symm ▸ ⟨x, hx, rfl⟩), rfl⟩
  · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
    refine ⟨G, hG, ?_⟩
    ext u; simp only [Finset.mem_coe, Finset.coe_map, Equiv.coe_toEmbedding]
    exact ⟨fun hu ↦ ⟨e u, ⟨u, hu, rfl⟩, rfl⟩, fun ⟨_, ⟨v, hv, rfl⟩, huv⟩ ↦ huv ▸ hv⟩

/-! ### Step 1: Adding the Strong-Set Predicate `SET!` (`main.tex:564`) -/

/-- Formula over `setVocab + Ω` with `1` free set variable `X` asserting that `X` is a strong
set (`SET(X)` and `X` overlaps no `Y` with `SET(Y)`). -/
def strongSetFormula (Ω : ExtVocab) : MSOFormula (setVocab.sum Ω) 0 1 :=
  .and (.setPred (Sum.inl .set) ![0])
    (.allSet (.imp (.setPred (Sum.inl .set) ![1])
      (.not (.and (.and
        (.ex (.and (.mem 0 0) (.mem 0 1)))
        (.ex (.and (.mem 0 0) (.not (.mem 0 1)))))
        (.ex (.and (.mem 0 1) (.not (.mem 0 0))))))))

/-- `MSO`-interpretation adding `SET!` (strong sets) in the left component while preserving
`setVocab + Ω` in the right component (`main.tex:564`). -/
def addStrongSetInterp (Ω : ExtVocab) :
    MSOInterpretation (setVocab.sum Ω) (setVocab.sum (setVocab.sum Ω)) where
  domain := .top
  relFormula
    | Sum.inl R => nomatch R
    | Sum.inr (Sum.inl R) => nomatch R
    | Sum.inr (Sum.inr R) => .rel (Sum.inr R) _root_.id
  setPredFormula
    | Sum.inl .set => strongSetFormula Ω
    | Sum.inr (Sum.inl .set) => .setPred (Sum.inl .set) ![0]
    | Sum.inr (Sum.inr P) => .setPred (Sum.inr P) _root_.id

private theorem realize_strongSetFormula {Ω : ExtVocab}
    (A : ExtStructure.{u} (setVocab.sum Ω)) [DecidableEq A.Univ]
    (S : WeaklyPartitiveSystem A.Univ)
    (hS : ∀ X : Set A.Univ, A.setPredMap (Sum.inl .set) ![X] ↔
      ∃ F ∈ S.family, (F : Set A.Univ) = X)
    (X : Set A.Univ) :
    (strongSetFormula Ω).Realize A Fin.elim0 ![X] ↔
      ∃ F ∈ S.strongLaminar.family, (F : Set A.Univ) = X := by
  simp only [strongSetFormula, MSOFormula.realize_and,
    MSOFormula.realize_allSet, MSOFormula.realize_imp, MSOFormula.realize_not,
    MSOFormula.realize_ex, MSOFormula.realize_mem]
  change (A.setPredMap (Sum.inl .set) (![X] ∘ ![0]) ∧
      ∀ Y : Set A.Univ, A.setPredMap (Sum.inl .set)
          (Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y ∘ ![1]) → _) ↔ _
  have hV0 : (![X] : Fin 1 → Set A.Univ) ∘ ![0] = ![X] := by funext i; fin_cases i; rfl
  have hV1 : ∀ Y : Set A.Univ,
      (Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y ∘ ![1]) = ![Y] := fun Y ↦ by
    funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Set A.Univ) Y ![X]
  have hmem0 : ∀ (Y : Set A.Univ) (a : A.Univ),
      (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a 0 ∈
        Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y 0) ↔ a ∈ X := fun Y a ↦ by
    rw [p_snoc_last Fin.elim0 a 0 rfl, p_snoc_lt ![X] Y 0 (by decide) rfl]
    rfl
  have hmem1 : ∀ (Y : Set A.Univ) (a : A.Univ),
      (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a 0 ∈
        Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y 1) ↔ a ∈ Y := fun Y a ↦ by
    rw [p_snoc_last Fin.elim0 a 0 rfl, p_snoc_last ![X] Y 1 rfl]
  simp only [hV0, hV1, hmem0, hmem1, hS]
  constructor
  · rintro ⟨⟨F, hFF, rfl⟩, hall⟩
    refine ⟨F, S.mem_strongLaminar_iff.2 (S.isStrong_iff.2 ⟨hFF, fun G hGF hov ↦ ?_⟩), rfl⟩
    have hov' := overlaps_iff.1 hov
    apply hall (G : Set A.Univ) ⟨G, hGF, rfl⟩
    rcases hov'.1 with ⟨a, ha⟩
    rcases hov'.2.1 with ⟨b, hb⟩
    rcases hov'.2.2 with ⟨c, hc⟩
    exact ⟨⟨⟨a, (Finset.mem_inter.1 ha).1, (Finset.mem_inter.1 ha).2⟩,
      ⟨b, (Finset.mem_sdiff.1 hb).1, (Finset.mem_sdiff.1 hb).2⟩⟩,
      ⟨c, (Finset.mem_sdiff.1 hc).1, (Finset.mem_sdiff.1 hc).2⟩⟩
  · rintro ⟨F, hFstr, rfl⟩
    rcases S.isStrong_iff.1 (S.mem_strongLaminar_iff.1 hFstr) with ⟨hFF, hnov⟩
    refine ⟨⟨F, hFF, rfl⟩, ?_⟩
    rintro Y ⟨G, hGF, rfl⟩ ⟨⟨⟨a, haF, haG⟩, ⟨b, hbF, hbG⟩⟩, ⟨c, hcG, hcF⟩⟩
    exact hnov G hGF (overlaps_iff.2
      ⟨⟨a, Finset.mem_inter.2 ⟨haF, haG⟩⟩,
       ⟨b, Finset.mem_sdiff.2 ⟨hbF, hbG⟩⟩,
       ⟨c, Finset.mem_sdiff.2 ⟨hcG, hcF⟩⟩⟩)

/-! ### Steps 2–4: Labelling, Linear-Endpoint Filtering, and Order Formulas on the Overlay -/

/-- Vocabulary of the intermediate overlay structure produced by
`laminarOverlayWithLeaderTransduction (setVocab.sum Ω)`. -/
abbrev partitiveMidVocab (Ω : ExtVocab) : ExtVocab :=
  (setVocab.sum (setVocab.sum Ω)).sum treeLeaderVocab

/-- Formula on `partitiveMidVocab Ω` asserting that `x` is a leaf of the strong laminar tree. -/
private def pLeafF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 1 0 :=
  .all (.imp (.rel (Sum.inr .desc) ![1, 0]) (.eq 1 0))

/-- Formula on `partitiveMidVocab Ω` asserting that `x` is an inner node. -/
private def pInnerF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 1 0 :=
  .not (pLeafF Ω)

/-- Formula on `partitiveMidVocab Ω` asserting that `c` (var 0) is a child of `v` (var 1). -/
private def pChildF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 2 0 :=
  .and (.and (.not (.eq 0 1)) (.rel (Sum.inr .desc) ![0, 1]))
    (.all (.imp (.and (.rel (Sum.inr .desc) ![0, 2]) (.rel (Sum.inr .desc) ![2, 1]))
      (.or (.eq 2 0) (.eq 2 1))))

/-- Formula on `partitiveMidVocab Ω` with free vars `(c₁, c₂)` asserting that the union of leaves
under `c₁` and `c₂` belongs to `SET` (the original weakly-partitive family `S.family`). -/
private def pPairInSF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 2 0 :=
  .exSet (.and
    (.all (.iff (.mem 2 0)
      (.and ((pLeafF Ω).rename ![2] Fin.elim0)
        (.or (.rel (Sum.inr .desc) ![2, 0]) (.rel (Sum.inr .desc) ![2, 1])))))
    (.setPred (Sum.inl (Sum.inr (Sum.inl .set))) ![0]))

/-- Formula on `partitiveMidVocab Ω` asserting that `v` is a `Complete` inner node. -/
private def pCompleteF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 1 0 :=
  .and (pInnerF Ω)
    (.all (.all (.imp
      (.and (.and ((pChildF Ω).rename ![1, 0] Fin.elim0) ((pChildF Ω).rename ![2, 0] Fin.elim0))
        (.not (.eq 1 2)))
      ((pPairInSF Ω).rename ![1, 2] Fin.elim0))))

/-- Formula on `partitiveMidVocab Ω` asserting that `v` is a `Prime` inner node. -/
private def pPrimeF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 1 0 :=
  .and (pInnerF Ω)
    (.all (.all (.imp
      (.and (.and ((pChildF Ω).rename ![1, 0] Fin.elim0) ((pChildF Ω).rename ![2, 0] Fin.elim0))
        (.not (.eq 1 2)))
      (.not ((pPairInSF Ω).rename ![1, 2] Fin.elim0)))))

/-- Formula on `partitiveMidVocab Ω` asserting that `v` is a `Linear` inner node. -/
private def pLinearF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 1 0 :=
  .and (.and (pInnerF Ω) (.not (pCompleteF Ω))) (.not (pPrimeF Ω))

/-- Formula on `partitiveMidVocab Ω` with free vars `(e₀, v)` asserting that `v` is a `Linear`
inner node and `e₀` is one of the two path endpoints among its children. -/
private def pLinearEndpointF (Ω : ExtVocab) : MSOFormula (partitiveMidVocab Ω) 2 0 :=
  .and (.and ((pLinearF Ω).rename ![1] Fin.elim0) (pChildF Ω))
    (.ex (.and
      (.and (.and ((pChildF Ω).rename ![2, 1] Fin.elim0) (.not (.eq 2 0)))
        ((pPairInSF Ω).rename ![0, 2] Fin.elim0))
      (.all (.imp
        (.and (.and ((pChildF Ω).rename ![3, 1] Fin.elim0) (.not (.eq 3 0)))
          ((pPairInSF Ω).rename ![0, 3] Fin.elim0))
        (.eq 3 2)))))

/-- Filtering sentence over `(partitiveMidVocab Ω).addColors 1`: colour `0` selects exactly one
endpoint child of every Linear inner node (and nothing else). -/
def filterPartitiveEndpointsSentence (Ω : ExtVocab) :
    MSOSentence ((partitiveMidVocab Ω).addColors 1) :=
  let lift := VocabHom.toAddColors (partitiveMidVocab Ω) 1
  .and
    (.all (.imp ((pLinearF Ω).mapVocab lift)
      (.ex (.and (.and (.rel (.col 0) ![1])
          (((pLinearEndpointF Ω).mapVocab lift).rename ![1, 0] Fin.elim0))
        (.all (.imp (.and (.rel (.col 0) ![2])
            (((pChildF Ω).mapVocab lift).rename ![2, 0] Fin.elim0))
          (.eq 2 1)))))))
    (.all (.imp (.rel (.col 0) ![0])
      (.ex (((pLinearEndpointF Ω).mapVocab lift).rename ![0, 1] Fin.elim0))))

/-- Formula over `(partitiveMidVocab Ω).addColors 1` with free vars `(a, b)` defining the strict
sibling linear order `a < b` on children of Linear inner nodes from colour `0`. -/
private def pLinearOrderF (Ω : ExtVocab) :
    MSOFormula ((partitiveMidVocab Ω).addColors 1) 2 0 :=
  let lift := VocabHom.toAddColors (partitiveMidVocab Ω) 1
  .and (.not (.eq 0 1))
    (.ex (.ex (.and
      (.and (.and (.and
        (((pLinearF Ω).mapVocab lift).rename ![2] Fin.elim0)
        (((pChildF Ω).mapVocab lift).rename ![0, 2] Fin.elim0))
        (((pChildF Ω).mapVocab lift).rename ![1, 2] Fin.elim0))
        (.and (.rel (.col 0) ![3]) (((pChildF Ω).mapVocab lift).rename ![3, 2] Fin.elim0)))
      (.exSet (.and (.and (.and (.and
        (.setPred (Sum.inl (Sum.inr (Sum.inl .set))) ![0])
        (.all (.imp (.and (((pLeafF Ω).mapVocab lift).rename ![4] Fin.elim0)
            (.rel (.old (Sum.inr .desc)) ![4, 3]))
          (.mem 4 0))))
        (.all (.imp (.and (((pLeafF Ω).mapVocab lift).rename ![4] Fin.elim0)
            (.rel (.old (Sum.inr .desc)) ![4, 0]))
          (.mem 4 0))))
        (.all (.imp (.mem 4 0)
          (.and (((pLeafF Ω).mapVocab lift).rename ![4] Fin.elim0)
            (.rel (.old (Sum.inr .desc)) ![4, 2])))))
        (.all (.imp (.and (((pLeafF Ω).mapVocab lift).rename ![4] Fin.elim0)
            (.rel (.old (Sum.inr .desc)) ![4, 1]))
          (.not (.mem 4 0)))))))))

/-- Final `MSO`-interpretation producing `(setVocab + Ω) + partitiveTreeLeaderVocab` from the
1-coloured overlay. -/
def partitiveOverlayInterp (Ω : ExtVocab) :
    MSOInterpretation ((partitiveMidVocab Ω).addColors 1)
      ((setVocab.sum Ω).sum partitiveTreeLeaderVocab) where
  domain := .top
  relFormula
    | Sum.inl (Sum.inl R) => nomatch R
    | Sum.inl (Sum.inr R) => .rel (.old (Sum.inl (Sum.inr (Sum.inr R)))) _root_.id
    | Sum.inr .desc => .rel (.old (Sum.inr .desc)) _root_.id
    | Sum.inr .isComplete => (pCompleteF Ω).mapVocab (VocabHom.toAddColors _ 1)
    | Sum.inr .isLinear => (pLinearF Ω).mapVocab (VocabHom.toAddColors _ 1)
    | Sum.inr .isPrime => (pPrimeF Ω).mapVocab (VocabHom.toAddColors _ 1)
    | Sum.inr .lt => pLinearOrderF Ω
    | Sum.inr .repLeaf => .rel (.old (Sum.inr .repLeaf)) _root_.id
  setPredFormula
    | Sum.inl (Sum.inl .set) => .setPred (Sum.inl (Sum.inr (Sum.inl .set))) ![0]
    | Sum.inl (Sum.inr P) => .setPred (Sum.inl (Sum.inr (Sum.inr P))) _root_.id
    | Sum.inr P => nomatch P

/-- Parametric `MSO`-transduction from `setVocab + Ω` to
`(setVocab + Ω) + partitiveTreeLeaderVocab`, overlaying the weakly-partitive tree
`(T, λ, <, repLeaf)` onto any `(setVocab + Ω)`-structure whose left `{SET}`-reduct is a
weakly-partitive set system (`main.tex:562-567`). -/
def partitiveOverlayWithLeaderTransduction (Ω : ExtVocab) :
    MSOTransduction (setVocab.sum Ω) ((setVocab.sum Ω).sum partitiveTreeLeaderVocab) :=
  (MSOTransduction.single (.interpretation (addStrongSetInterp Ω))).comp
    ((laminarOverlayWithLeaderTransduction (setVocab.sum Ω)).comp
      (.cons (.colouring (partitiveMidVocab Ω) 1)
        (.cons (.filtering (filterPartitiveEndpointsSentence Ω))
          (.single (.interpretation (partitiveOverlayInterp Ω))))))

/-! ### Semantic Correctness of the Overlay Formulas -/

private theorem realize_pLeafF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ) (lead : S.strongLaminar.Node → A₁.Univ)
    (v : S.strongLaminar.Node) :
    (pLeafF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![v] Fin.elim0 ↔
      S.strongLaminar.laminarTree.IsLeaf v := by
  simp only [pLeafF, MSOFormula.realize_all, MSOFormula.realize_imp,
    MSOFormula.realize_eq, RootedTree.isLeaf_iff]
  change (∀ z : S.strongLaminar.Node,
      S.strongLaminar.laminarTree.desc
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] z 1)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] z 0) →
      Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] z 1 =
        Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] z 0) ↔ _
  have h0 : ∀ z : S.strongLaminar.Node,
      Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] z 0 = v :=
    fun z ↦ p_snoc_lt ![v] z 0 (by decide) rfl
  have h1 : ∀ z : S.strongLaminar.Node,
      Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] z 1 = z :=
    fun z ↦ Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) z ![v]
  simp only [h0, h1]

private theorem realize_pChildF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ) (lead : S.strongLaminar.Node → A₁.Univ)
    (c v : S.strongLaminar.Node) :
    (pChildF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![c, v] Fin.elim0 ↔
      S.strongLaminar.laminarTree.IsChild c v := by
  simp only [pChildF, MSOFormula.realize_and, MSOFormula.realize_not, MSOFormula.realize_eq,
    MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_or]
  change ((¬ c = v ∧ S.strongLaminar.laminarTree.desc c v) ∧
      ∀ z : S.strongLaminar.Node,
        S.strongLaminar.laminarTree.desc
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 0)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 2) ∧
        S.strongLaminar.laminarTree.desc
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 2)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 1) →
        Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 2 =
          Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 0 ∨
        Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 2 =
          Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 1) ↔
    S.strongLaminar.laminarTree.IsChild c v
  have h0 : ∀ z, Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 0 = c :=
    fun z ↦ p_snoc_lt ![c, v] z 0 (by decide) rfl
  have h1 : ∀ z, Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 1 = v :=
    fun z ↦ p_snoc_lt ![c, v] z 1 (by decide) rfl
  have h2 : ∀ z, Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c, v] z 2 = z :=
    fun z ↦ Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) z ![c, v]
  simp only [h0, h1, h2, RootedTree.isChild_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun z hz1 hz2 ↦ h3 z ⟨hz1, hz2⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun z ⟨hz1, hz2⟩ ↦ h3 z hz1 hz2⟩⟩

private theorem realize_pPairInSF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ)
    (hS : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S.family, (F : Set A₁.Univ) = X)
    (lead : S.strongLaminar.Node → A₁.Univ)
    (c₁ c₂ : S.strongLaminar.Node) :
    (pPairInSF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![c₁, c₂] Fin.elim0 ↔
      c₁.1 ∪ c₂.1 ∈ S.family := by
  let M := A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb
  simp only [pPairInSF, MSOFormula.realize_exSet, MSOFormula.realize_and, MSOFormula.realize_all,
    MSOFormula.realize_iff, MSOFormula.realize_mem, MSOFormula.realize_rename,
    MSOFormula.realize_or]
  have hspecX : ∀ X : Set S.strongLaminar.Node,
      (∀ z : S.strongLaminar.Node,
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 2 ∈
          Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X 0) ↔
        (pLeafF Ω).Realize M
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2])
          (Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X ∘ Fin.elim0) ∧
        (M.relMap (Sum.inr .desc)
            (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2, 0]) ∨
         M.relMap (Sum.inr .desc)
            (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2, 1]))) ↔
      X = S.strongLaminar.leafEmb '' ((c₁.1 ∪ c₂.1 : Finset A₁.Univ) : Set A₁.Univ) := by
    intro X
    have h0 : ∀ z, Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 0 = c₁ :=
      fun z ↦ p_snoc_lt ![c₁, c₂] z 0 (by decide) rfl
    have h1 : ∀ z, Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 1 = c₂ :=
      fun z ↦ p_snoc_lt ![c₁, c₂] z 1 (by decide) rfl
    have h2 : ∀ z, Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 2 = z :=
      fun z ↦ Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) z ![c₁, c₂]
    have hX0 : Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X 0 = X :=
      Fin.snoc_last (α := fun _ ↦ Set S.strongLaminar.Node) X Fin.elim0
    have hleafz : ∀ z : S.strongLaminar.Node,
        (pLeafF Ω).Realize M
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2])
          (Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X ∘ Fin.elim0) ↔
        S.strongLaminar.laminarTree.IsLeaf z := fun z ↦ by
      have hv : (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2]) = ![z] := by
        funext i; fin_cases i; exact h2 z
      have hV : (Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X ∘
          (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 := by funext i; exact i.elim0
      exact (p_realize_congr_vec M (pLeafF Ω) hv hV).trans (realize_pLeafF A₁ S lead z)
    have hdesc0 : ∀ z : S.strongLaminar.Node,
        M.relMap (Sum.inr .desc)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2, 0]) ↔
        S.strongLaminar.laminarTree.desc z c₁ := fun z ↦ by
      change S.strongLaminar.laminarTree.desc
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 2)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 0) ↔ _
      rw [h2 z, h0 z]
    have hdesc1 : ∀ z : S.strongLaminar.Node,
        M.relMap (Sum.inr .desc)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z ∘ ![2, 1]) ↔
        S.strongLaminar.laminarTree.desc z c₂ := fun z ↦ by
      change S.strongLaminar.laminarTree.desc
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 2)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![c₁, c₂] z 1) ↔ _
      rw [h2 z, h1 z]
    have hrhs : ∀ z : S.strongLaminar.Node,
        (S.strongLaminar.laminarTree.IsLeaf z ∧
          (S.strongLaminar.laminarTree.desc z c₁ ∨ S.strongLaminar.laminarTree.desc z c₂)) ↔
        z ∈ S.strongLaminar.leafEmb '' ((c₁.1 ∪ c₂.1 : Finset A₁.Univ) : Set A₁.Univ) := fun z ↦ by
      constructor
      · rintro ⟨hzl, hz⟩
        rcases (S.strongLaminar.isLeaf_laminarTree_iff z).1 hzl with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_coe.2 (hz.elim
          (fun h ↦ Finset.mem_union_left _ ((S.strongLaminar.desc_leafEmb_iff u c₁).1 h))
          (fun h ↦ Finset.mem_union_right _ ((S.strongLaminar.desc_leafEmb_iff u c₂).1 h))), rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨S.strongLaminar.isLeaf_leafEmb u,
          (Finset.mem_union.1 (Finset.mem_coe.1 hu)).imp
            (S.strongLaminar.desc_leafEmb_iff u c₁).2 (S.strongLaminar.desc_leafEmb_iff u c₂).2⟩
    exact (forall_congr' fun z ↦ iff_congr (by rw [h2 z, hX0])
      ((and_congr (hleafz z) (or_congr (hdesc0 z) (hdesc1 z))).trans (hrhs z))).trans
      Set.ext_iff.symm
  have hsetP : ∀ X : Set S.strongLaminar.Node,
      M.setPredMap (Sum.inl (Sum.inr (Sum.inl .set)))
          (Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X ∘ ![0]) ↔
        ∃ F ∈ S.family, S.strongLaminar.leafEmb '' (F : Set A₁.Univ) = X := by
    intro X
    change (∃ Ys : Fin 1 → Set A₁.Univ,
        (∀ i, S.strongLaminar.leafEmb '' Ys i =
          (Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X ∘ ![0]) i) ∧
        A₁.setPredMap (Sum.inr (Sum.inl .set)) Ys) ↔ _
    have hX0 : (Fin.snoc (α := fun _ ↦ Set S.strongLaminar.Node) Fin.elim0 X ∘ ![0]) 0 = X :=
      Fin.snoc_last (α := fun _ ↦ Set S.strongLaminar.Node) X Fin.elim0
    constructor
    · rintro ⟨Ys, hYs, hA⟩
      have hYs_eq : Ys = ![Ys 0] := by funext i; fin_cases i; rfl
      rw [hYs_eq, hS] at hA
      rcases hA with ⟨F, hFF, hFY⟩
      refine ⟨F, hFF, ?_⟩
      have h0 := hYs 0
      rw [hX0] at h0
      rwa [hFY]
    · rintro ⟨F, hFF, hFX⟩
      refine ⟨![(F : Set A₁.Univ)], fun i ↦ ?_, (hS _).2 ⟨F, hFF, rfl⟩⟩
      fin_cases i; exact hFX.trans hX0.symm
  change (∃ X : Set S.strongLaminar.Node, _) ↔ _
  constructor
  · rintro ⟨X, hXeq, hXmem⟩
    have hEq := (hspecX X).1 hXeq
    rcases (hsetP X).1 hXmem with ⟨F, hFF, hFX⟩
    have hF_eq : (F : Set A₁.Univ) = ((c₁.1 ∪ c₂.1 : Finset A₁.Univ) : Set A₁.Univ) :=
      Set.image_injective.2 S.strongLaminar.leafEmb.injective (hFX.trans hEq)
    exact (Finset.coe_injective hF_eq) ▸ hFF
  · intro hmem
    refine ⟨S.strongLaminar.leafEmb '' ((c₁.1 ∪ c₂.1 : Finset A₁.Univ) : Set A₁.Univ),
      (hspecX _).2 rfl, (hsetP _).2 ⟨c₁.1 ∪ c₂.1, hmem, rfl⟩⟩

private theorem realize_pAllChildPairs {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ)
    (hS : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S.family, (F : Set A₁.Univ) = X)
    (lead : S.strongLaminar.Node → A₁.Univ) (v : S.strongLaminar.Node) (neg : Bool) :
    let M := A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb
    (∀ c₁ c₂ : S.strongLaminar.Node,
      ((pChildF Ω).Realize M
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![1, 0])
          (Fin.elim0 ∘ Fin.elim0) ∧
       (pChildF Ω).Realize M
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![2, 0])
          (Fin.elim0 ∘ Fin.elim0)) ∧
      ¬ Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ 1 =
        Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ 2 →
      if neg then ¬ (pPairInSF Ω).Realize M
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![1, 2])
        (Fin.elim0 ∘ Fin.elim0)
      else (pPairInSF Ω).Realize M
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![1, 2])
        (Fin.elim0 ∘ Fin.elim0)) ↔
    ∀ c₁ c₂ : S.strongLaminar.Node,
      S.strongLaminar.laminarTree.IsChild c₁ v →
      S.strongLaminar.laminarTree.IsChild c₂ v →
      c₁ ≠ c₂ → if neg then c₁.1 ∪ c₂.1 ∉ S.family else c₁.1 ∪ c₂.1 ∈ S.family := by
  intro M
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ ?_
  have hw0 : Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
      (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ 0 = v :=
    p_snoc_lt _ c₂ 0 (by decide) (p_snoc_lt ![v] c₁ 0 (by decide) rfl)
  have hw1 : Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
      (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ 1 = c₁ :=
    p_snoc_lt _ c₂ 1 (by decide) (Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) c₁ ![v])
  have hw2 : Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
      (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ 2 = c₂ :=
    Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) c₂ _
  have hV : ((Fin.elim0 : Fin 0 → Set S.strongLaminar.Node) ∘ Fin.elim0) = Fin.elim0 := by
    funext i; exact i.elim0
  have hch1 : (pChildF Ω).Realize M
      (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![1, 0])
      (Fin.elim0 ∘ Fin.elim0) ↔ S.strongLaminar.laminarTree.IsChild c₁ v :=
    (p_realize_congr_vec M (pChildF Ω) (by funext i; fin_cases i <;> assumption) hV).trans
      (realize_pChildF A₁ S lead c₁ v)
  have hch2 : (pChildF Ω).Realize M
      (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![2, 0])
      (Fin.elim0 ∘ Fin.elim0) ↔ S.strongLaminar.laminarTree.IsChild c₂ v :=
    (p_realize_congr_vec M (pChildF Ω) (by funext i; fin_cases i <;> assumption) hV).trans
      (realize_pChildF A₁ S lead c₂ v)
  have hpair : (pPairInSF Ω).Realize M
      (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![v] c₁) c₂ ∘ ![1, 2])
      (Fin.elim0 ∘ Fin.elim0) ↔ c₁.1 ∪ c₂.1 ∈ S.family :=
    (p_realize_congr_vec M (pPairInSF Ω) (by funext i; fin_cases i <;> assumption) hV).trans
      (realize_pPairInSF A₁ S hS lead c₁ c₂)
  rw [hch1, hch2, hpair, hw1, hw2]
  exact ⟨fun h h1 h2 hne ↦ h ⟨⟨h1, h2⟩, hne⟩, fun h ⟨⟨h1, h2⟩, hne⟩ ↦ h h1 h2 hne⟩

private theorem realize_pCompleteF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ)
    (hS : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S.family, (F : Set A₁.Univ) = X)
    (lead : S.strongLaminar.Node → A₁.Univ) (v : S.strongLaminar.Node) :
    (pCompleteF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![v] Fin.elim0 ↔
      ∃ hv : S.strongLaminar.laminarTree.IsInner v, (S.quotSystem v hv).IsComplete := by
  let M := A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb
  simp only [pCompleteF, pInnerF, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_rename,
    MSOFormula.realize_eq]
  have hall := realize_pAllChildPairs A₁ S hS lead v false
  simp only [Bool.false_eq_true, ↓reduceIte] at hall
  refine (and_congr ((not_congr (realize_pLeafF A₁ S lead v)).trans
    (S.strongLaminar.laminarTree.isInner_iff).symm) hall).trans ?_
  constructor
  · rintro ⟨hv, hall⟩
    refine ⟨hv, ((S.quotSystem v hv).isComplete_iff_forall_pair
      (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv)).2 fun c₁ c₂ hne ↦ ?_⟩
    rw [S.mem_quotSystem_iff hv, S.childUnion_pair]
    exact ⟨Finset.insert_nonempty _ _, hall c₁.1 c₂.1 (S.childType_isChild c₁)
      (S.childType_isChild c₂) (fun h ↦ hne (Subtype.ext h))⟩
  · rintro ⟨hv, hcomp⟩
    refine ⟨hv, fun c₁ c₂ h1 h2 hne ↦ ?_⟩
    let c₁' : S.ChildType v := ⟨c₁, S.strongLaminar.laminarTree.mem_children.2 h1⟩
    let c₂' : S.ChildType v := ⟨c₂, S.strongLaminar.laminarTree.mem_children.2 h2⟩
    have hmem := ((S.quotSystem v hv).isComplete_iff_forall_pair
      (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv)).1 hcomp c₁' c₂'
      (fun h ↦ hne (congrArg Subtype.val h))
    exact S.childUnion_pair c₁' c₂' ▸ ((S.mem_quotSystem_iff hv _).1 hmem).2

private theorem realize_pPrimeF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ)
    (hS : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S.family, (F : Set A₁.Univ) = X)
    (lead : S.strongLaminar.Node → A₁.Univ) (v : S.strongLaminar.Node) :
    (pPrimeF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![v] Fin.elim0 ↔
      ∃ hv : S.strongLaminar.laminarTree.IsInner v, (S.quotSystem v hv).IsPrime := by
  let M := A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb
  simp only [pPrimeF, pInnerF, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_rename,
    MSOFormula.realize_eq]
  have hall := realize_pAllChildPairs A₁ S hS lead v true
  simp only [↓reduceIte] at hall
  refine (and_congr ((not_congr (realize_pLeafF A₁ S lead v)).trans
    (S.strongLaminar.laminarTree.isInner_iff).symm) hall).trans ?_
  constructor
  · rintro ⟨hv, hno⟩
    refine ⟨hv, ((S.quotSystem v hv).isPrime_iff_no_pair
      (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv)).2 fun c₁ c₂ hne hm ↦ ?_⟩
    exact hno c₁.1 c₂.1 (S.childType_isChild c₁) (S.childType_isChild c₂)
      (fun h ↦ hne (Subtype.ext h)) (S.childUnion_pair c₁ c₂ ▸ ((S.mem_quotSystem_iff hv _).1 hm).2)
  · rintro ⟨hv, hpr⟩
    refine ⟨hv, fun c₁ c₂ h1 h2 hne hm ↦ ?_⟩
    let c₁' : S.ChildType v := ⟨c₁, S.strongLaminar.laminarTree.mem_children.2 h1⟩
    let c₂' : S.ChildType v := ⟨c₂, S.strongLaminar.laminarTree.mem_children.2 h2⟩
    refine ((S.quotSystem v hv).isPrime_iff_no_pair
      (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv)).1 hpr c₁' c₂'
      (fun h ↦ hne (congrArg Subtype.val h)) ?_
    rw [S.mem_quotSystem_iff hv, S.childUnion_pair]
    exact ⟨Finset.insert_nonempty _ _, hm⟩

private theorem realize_pLinearF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ)
    (hS : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S.family, (F : Set A₁.Univ) = X)
    (lead : S.strongLaminar.Node → A₁.Univ) (v : S.strongLaminar.Node) :
    (pLinearF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![v] Fin.elim0 ↔
      ∃ hv : S.strongLaminar.laminarTree.IsInner v, (S.quotSystem v hv).IsLinear := by
  simp only [pLinearF, pInnerF, MSOFormula.realize_and, MSOFormula.realize_not]
  rw [realize_pLeafF A₁ S lead v, ← RootedTree.isInner_iff,
    realize_pCompleteF A₁ S hS lead v, realize_pPrimeF A₁ S hS lead v]
  constructor
  · rintro ⟨⟨hv, hnc⟩, hnp⟩
    rcases (S.quotSystem v hv).thm_chein_habib_maurer
      (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv) with hc | hl | hp
    · exact (hnc ⟨hv, hc⟩).elim
    · exact ⟨hv, hl⟩
    · exact (hnp ⟨hv, hp⟩).elim
  · rintro ⟨hv, hl⟩
    refine ⟨⟨hv, ?_⟩, ?_⟩
    · rintro ⟨_, hc⟩
      exact ((S.quotSystem v hv).isLinear_iff.1 hl).1 hc
    · rintro ⟨_, hp⟩
      have hsome := ((S.quotSystem v hv).isLinear_iff_some_and_not_all_pair
        (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv)).1 hl |>.1
      rcases hsome with ⟨x, y, hxy, hm⟩
      exact ((S.quotSystem v hv).isPrime_iff_no_pair
        (S.card_childType_ge_two hv) (S.quotSystem_isPrimitive hv)).1 hp x y hxy hm

private theorem realize_pLinearEndpointF {Ω : ExtVocab}
    (A₁ : ExtStructure.{u} (setVocab.sum (setVocab.sum Ω))) [DecidableEq A₁.Univ]
    (S : WeaklyPartitiveSystem A₁.Univ)
    (hS : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S.family, (F : Set A₁.Univ) = X)
    (lead : S.strongLaminar.Node → A₁.Univ) (e₀ v : S.strongLaminar.Node) :
    (pLinearEndpointF Ω).Realize
        (A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb)
        ![e₀, v] Fin.elim0 ↔
      ∃ (hv : S.strongLaminar.laminarTree.IsInner v),
        (S.quotSystem v hv).IsLinear ∧
        ∃ he₀ : e₀ ∈ S.strongLaminar.laminarTree.children v,
          ∃! c : S.ChildType v, c ≠ ⟨e₀, he₀⟩ ∧ e₀.1 ∪ c.1.1 ∈ S.family := by
  let M := A₁.overlay (laminarTreeWithLeaderStruct S.strongLaminar lead) S.strongLaminar.leafEmb
  simp only [pLinearEndpointF, MSOFormula.realize_and, MSOFormula.realize_rename,
    MSOFormula.realize_ex, MSOFormula.realize_not, MSOFormula.realize_eq, MSOFormula.realize_all,
    MSOFormula.realize_imp]
  have hV : ((Fin.elim0 : Fin 0 → Set S.strongLaminar.Node) ∘ Fin.elim0) = Fin.elim0 := by
    funext i; exact i.elim0
  have hlin : (pLinearF Ω).Realize M (![e₀, v] ∘ ![1]) (Fin.elim0 ∘ Fin.elim0) ↔
      ∃ hv : S.strongLaminar.laminarTree.IsInner v, (S.quotSystem v hv).IsLinear :=
    (p_realize_congr_vec M (pLinearF Ω) (by funext i; fin_cases i; rfl) hV).trans
      (realize_pLinearF A₁ S hS lead v)
  have hch_e₀ : (pChildF Ω).Realize M ![e₀, v] Fin.elim0 ↔
      S.strongLaminar.laminarTree.IsChild e₀ v := realize_pChildF A₁ S lead e₀ v
  have hvec3 : ∀ c : S.strongLaminar.Node,
      let w := Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c
      w 0 = e₀ ∧ w 1 = v ∧ w 2 = c := fun c ↦
    ⟨p_snoc_lt ![e₀, v] c 0 (by decide) rfl, p_snoc_lt ![e₀, v] c 1 (by decide) rfl,
      Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) c ![e₀, v]⟩
  have hvec4 : ∀ c c' : S.strongLaminar.Node,
      let w := Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
        (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c'
      w 0 = e₀ ∧ w 1 = v ∧ w 2 = c ∧ w 3 = c' := fun c c' ↦ by
    obtain ⟨h0, h1, h2⟩ := hvec3 c
    exact ⟨p_snoc_lt _ c' 0 (by decide) h0, p_snoc_lt _ c' 1 (by decide) h1,
      p_snoc_lt _ c' 2 (by decide) h2, Fin.snoc_last (α := fun _ ↦ S.strongLaminar.Node) c' _⟩
  have hex_iff : (∃ c : S.strongLaminar.Node,
      (((pChildF Ω).Realize M (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c ∘ ![2, 1])
            (Fin.elim0 ∘ Fin.elim0) ∧
          ¬ Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c 2 =
            Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c 0) ∧
        (pPairInSF Ω).Realize M (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c ∘ ![0, 2])
          (Fin.elim0 ∘ Fin.elim0)) ∧
      ∀ c' : S.strongLaminar.Node,
        (((pChildF Ω).Realize M (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' ∘ ![3, 1])
            (Fin.elim0 ∘ Fin.elim0) ∧
          ¬ Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' 3 =
            Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' 0) ∧
          (pPairInSF Ω).Realize M (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' ∘ ![0, 3])
            (Fin.elim0 ∘ Fin.elim0)) →
          Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' 3 =
            Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' 2) ↔
      ∃ c : S.strongLaminar.Node,
        (S.strongLaminar.laminarTree.IsChild c v ∧ c ≠ e₀ ∧ e₀.1 ∪ c.1 ∈ S.family) ∧
        ∀ c' : S.strongLaminar.Node,
          S.strongLaminar.laminarTree.IsChild c' v ∧ c' ≠ e₀ ∧ e₀.1 ∪ c'.1 ∈ S.family →
          c' = c := by
    refine exists_congr fun c ↦ ?_
    obtain ⟨h0, h1, h2⟩ := hvec3 c
    have hchc := (p_realize_congr_vec M (pChildF Ω)
      (v₁ := Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c ∘ ![2, 1]) (v₂ := ![c, v])
      (by funext i; fin_cases i <;> assumption) hV).trans (realize_pChildF A₁ S lead c v)
    have hpc := (p_realize_congr_vec M (pPairInSF Ω)
      (v₁ := Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c ∘ ![0, 2]) (v₂ := ![e₀, c])
      (by funext i; fin_cases i <;> assumption) hV).trans (realize_pPairInSF A₁ S hS lead e₀ c)
    refine and_congr ?_ (forall_congr' fun c' ↦ ?_)
    · exact (and_congr (and_congr hchc (by rw [h0, h2])) hpc).trans
        ⟨fun ⟨⟨a, b⟩, d⟩ ↦ ⟨a, b, d⟩, fun ⟨a, b, d⟩ ↦ ⟨⟨a, b⟩, d⟩⟩
    · obtain ⟨h0', h1', h2', h3'⟩ := hvec4 c c'
      have hchc' := (p_realize_congr_vec M (pChildF Ω)
        (v₁ := Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' ∘ ![3, 1]) (v₂ := ![c', v])
        (by funext i; fin_cases i <;> assumption) hV).trans (realize_pChildF A₁ S lead c' v)
      have hpc' := (p_realize_congr_vec M (pPairInSF Ω)
        (v₁ := Fin.snoc (α := fun _ ↦ S.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S.strongLaminar.Node) ![e₀, v] c) c' ∘ ![0, 3]) (v₂ := ![e₀, c'])
        (by funext i; fin_cases i <;> assumption) hV).trans (realize_pPairInSF A₁ S hS lead e₀ c')
      exact imp_congr ((and_congr (and_congr hchc' (by rw [h0', h3'])) hpc').trans
        ⟨fun ⟨⟨a, b⟩, d⟩ ↦ ⟨a, b, d⟩, fun ⟨a, b, d⟩ ↦ ⟨⟨a, b⟩, d⟩⟩) (by rw [h2', h3'])
  refine (and_congr (and_congr hlin hch_e₀) hex_iff).trans ?_
  constructor
  · rintro ⟨⟨⟨hv, hlv⟩, hche₀⟩, c, ⟨hchc, hcne, hcmem⟩, huniq⟩
    have he₀m : e₀ ∈ S.strongLaminar.laminarTree.children v :=
      S.strongLaminar.laminarTree.mem_children.2 hche₀
    refine ⟨hv, hlv, he₀m, ⟨c, S.strongLaminar.laminarTree.mem_children.2 hchc⟩,
      ⟨fun h ↦ hcne (congrArg Subtype.val h), hcmem⟩, ?_⟩
    rintro ⟨c', hc'm⟩ ⟨hc'ne, hc'mem⟩
    apply Subtype.ext
    exact huniq c' ⟨S.strongLaminar.laminarTree.mem_children.1 hc'm,
      fun h ↦ hc'ne (Subtype.ext h), hc'mem⟩
  · rintro ⟨hv, hlv, he₀m, ⟨c, hcm⟩, ⟨hcne, hcmem⟩, huniq⟩
    refine ⟨⟨⟨hv, hlv⟩, S.strongLaminar.laminarTree.mem_children.1 he₀m⟩, c,
      ⟨S.strongLaminar.laminarTree.mem_children.1 hcm, fun h ↦ hcne (Subtype.ext h), hcmem⟩, ?_⟩
    intro c' ⟨hchc', hc'ne, hc'mem⟩
    exact congrArg Subtype.val (huniq ⟨c', S.strongLaminar.laminarTree.mem_children.2 hchc'⟩
      ⟨fun h ↦ hc'ne (congrArg Subtype.val h), hc'mem⟩)

/-! ### Main Parametric Correctness Theorem and Corollary `cor:partitive` -/

/-- Exact correctness of `partitiveOverlayWithLeaderTransduction Ω` on any `(setVocab + Ω)`-
structure `A` whose left `{SET}`-reduct is a weakly-partitive system `S`:
1. At least one output structure exists.
2. Every output `B` is isomorphic to
   `A.overlay (S.partitiveTreeWithLeaderStruct lt lead) S.strongLaminar.leafEmb`
   for some valid sibling ordering `lt` (`S.IsValidPartitiveOrder lt`) and some leader map `lead`
   satisfying `lead F ∈ F` and `lead (leafEmb u) = u`. -/
theorem partitiveOverlayWithLeader_spec {Ω : ExtVocab}
    (A : ExtStructure.{u} (setVocab.sum Ω))
    [hdec : DecidableEq A.Univ] (S : WeaklyPartitiveSystem A.Univ)
    (hS : ∀ X : Set A.Univ, A.setPredMap (Sum.inl .set) ![X] ↔
      ∃ F ∈ S.family, (F : Set A.Univ) = X) :
    (∃ B, (partitiveOverlayWithLeaderTransduction Ω).Relates A B) ∧
    (∀ B, (partitiveOverlayWithLeaderTransduction Ω).Relates A B →
      ∃ (lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop)
        (lead : S.strongLaminar.Node → A.Univ),
        S.IsValidPartitiveOrder lt ∧
        (∀ F : S.strongLaminar.Node, lead F ∈ F.1) ∧
        (∀ u : A.Univ, lead (S.strongLaminar.leafEmb u) = u) ∧
        Nonempty (ExtIso
          (A.overlay (S.partitiveTreeWithLeaderStruct lt lead) S.strongLaminar.leafEmb) B)) := by
  classical
  -- Step 1 structure `A₁ := (addStrongSetInterp Ω).apply A` and transport `e₁ : A.Univ ≃ A₁.Univ`.
  let A₁ := (addStrongSetInterp Ω).apply A
  let e₁ : A.Univ ≃ A₁.Univ := p_subtypeTopEquiv A (addStrongSetInterp Ω) rfl
  let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
  let S₁ : WeaklyPartitiveSystem A₁.Univ := S.mapEquiv e₁
  have hS₁_orig : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inr (Sum.inl .set)) ![X] ↔
      ∃ F ∈ S₁.family, (F : Set A₁.Univ) = X := by
    intro X
    change A.setPredMap (Sum.inl .set) ((fun i ↦ Subtype.val '' (![X] i)) ∘ ![0]) ↔ _
    have hcomp : ((fun i : Fin 1 ↦ Subtype.val '' (![X] i)) ∘ ![0]) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    rw [hcomp, hS, p_coe_map_eq_iff A (addStrongSetInterp Ω) rfl (· ∈ S.family) X]
    exact exists_congr fun F ↦ and_congr_left' (S.mem_mapEquiv_iff e₁ F).symm
  have hS₁_strong : ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inl .set) ![X] ↔
      ∃ F ∈ S₁.strongLaminar.family, (F : Set A₁.Univ) = X := by
    intro X
    change (strongSetFormula Ω).Realize A Fin.elim0 (fun i ↦ Subtype.val '' (![X] i)) ↔ _
    have hvec : (fun i : Fin 1 ↦ Subtype.val '' (![X] i)) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    rw [(p_realize_congr_vec A (strongSetFormula Ω) rfl hvec).trans
      (realize_strongSetFormula A S hS (Subtype.val '' X)),
      p_coe_map_eq_iff A (addStrongSetInterp Ω) rfl (· ∈ S.strongLaminar.family) X]
    refine exists_congr fun F ↦ and_congr_left' ?_
    constructor
    · rintro ⟨G, hG, rfl⟩; exact (S.map_mem_strongLaminar_mapEquiv_iff e₁ G).2 hG
    · intro hF
      have hFF : F ∈ S₁.family := (S₁.isStrong_iff.1 (S₁.mem_strongLaminar_iff.1 hF)).1
      rcases (S.mem_mapEquiv_iff e₁ F).1 hFF with ⟨G, _, rfl⟩
      exact ⟨G, (S.map_mem_strongLaminar_mapEquiv_iff e₁ G).1 hF, rfl⟩
  have hspecL := laminarOverlayWithLeader_spec A₁ S₁.strongLaminar hS₁_strong
  -- Helper: given `M = A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁) leafEmb`
  -- and colour `E` satisfying `filterPartitiveEndpointsSentence Ω`, `pLinearOrderF Ω` defines a
  -- valid order on `S₁`!
  have hfilter_iff : ∀ (lead₁ : S₁.strongLaminar.Node → A₁.Univ) (E : Set S₁.strongLaminar.Node),
      (filterPartitiveEndpointsSentence Ω).Models
        ((A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁)
          S₁.strongLaminar.leafEmb).withColors ![E]) ↔
      (∀ (v : S₁.strongLaminar.Node) (hv : S₁.strongLaminar.laminarTree.IsInner v),
        (S₁.quotSystem v hv).IsLinear →
        ∃ e₀ : S₁.ChildType v,
          (e₀.1 ∈ E ∧ ∃! c : S₁.ChildType v, c ≠ e₀ ∧ e₀.1.1 ∪ c.1.1 ∈ S₁.family) ∧
          ∀ e' : S₁.ChildType v, e'.1 ∈ E → e' = e₀) ∧
      (∀ e₀ ∈ E, ∃ (v : S₁.strongLaminar.Node) (hv : S₁.strongLaminar.laminarTree.IsInner v),
        (S₁.quotSystem v hv).IsLinear ∧
        ∃ he₀ : e₀ ∈ S₁.strongLaminar.laminarTree.children v,
          ∃! c : S₁.ChildType v, c ≠ ⟨e₀, he₀⟩ ∧ e₀.1 ∪ c.1.1 ∈ S₁.family) := by
    intro lead₁ E
    let M := A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁)
      S₁.strongLaminar.leafEmb
    let MC := M.withColors ![E]
    have hV : ((Fin.elim0 : Fin 0 → Set S₁.strongLaminar.Node) ∘ Fin.elim0) = Fin.elim0 := by
      funext i; exact i.elim0
    simp only [MSOFormula.models_iff_realize, filterPartitiveEndpointsSentence,
      MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_imp,
      MSOFormula.realize_ex, MSOFormula.realize_rename, MSOFormula.realize_eq]
    have h1 : ∀ v : S₁.strongLaminar.Node,
        ((pLinearF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize MC
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) Fin.elim0 ↔
        ∃ hv : S₁.strongLaminar.laminarTree.IsInner v, (S₁.quotSystem v hv).IsLinear := fun v ↦ by
      have hv : Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v = ![v] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ S₁.strongLaminar.Node) v Fin.elim0
      exact (realize_mapVocab_toAddColors M ![E] (pLinearF Ω) _ _).trans
        ((p_realize_congr_vec M (pLinearF Ω) hv rfl).trans
          (realize_pLinearF A₁ S₁ hS₁_orig lead₁ v))
    have hEP : ∀ (vec : Fin 2 → S₁.strongLaminar.Node) (e₀ v : S₁.strongLaminar.Node),
        vec = ![e₀, v] →
        ((((pLinearEndpointF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize MC vec
          (Fin.elim0 ∘ Fin.elim0)) ↔
        ∃ (hv : S₁.strongLaminar.laminarTree.IsInner v), (S₁.quotSystem v hv).IsLinear ∧
          ∃ he₀ : e₀ ∈ S₁.strongLaminar.laminarTree.children v,
            ∃! c : S₁.ChildType v, c ≠ ⟨e₀, he₀⟩ ∧ e₀.1 ∪ c.1.1 ∈ S₁.family) := fun vec e₀ v hvec ↦
      (realize_mapVocab_toAddColors M ![E] (pLinearEndpointF Ω) _ _).trans
        ((p_realize_congr_vec M (pLinearEndpointF Ω) hvec hV).trans
          (realize_pLinearEndpointF A₁ S₁ hS₁_orig lead₁ e₀ v))
    have h2 : ∀ (v e₀ : S₁.strongLaminar.Node),
        (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) e₀ ∘ ![1, 0]) = ![e₀, v] :=
      fun v e₀ ↦ by
        funext i; fin_cases i
        · exact p_snoc_last _ e₀ 1 rfl
        · exact p_snoc_lt _ e₀ 0 (by decide) (p_snoc_last Fin.elim0 v 0 rfl)
    have h3 : ∀ (e₀ v : S₁.strongLaminar.Node),
        (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 e₀) v ∘ ![0, 1]) = ![e₀, v] :=
      fun e₀ v ↦ by
        funext i; fin_cases i
        · exact p_snoc_lt _ v 0 (by decide) (p_snoc_last Fin.elim0 e₀ 0 rfl)
        · exact p_snoc_last _ v 1 rfl
    have h1' : ∀ (v e₀ e' : S₁.strongLaminar.Node),
        Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) e₀) e' 1 = e₀ :=
      fun v e₀ e' ↦ p_snoc_lt _ e' 1 (by decide) (p_snoc_last _ e₀ 1 rfl)
    have hch : ∀ (v e₀ e' : S₁.strongLaminar.Node),
        (((pChildF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize MC
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) e₀) e' ∘ ![2, 0])
          (Fin.elim0 ∘ Fin.elim0)) ↔ S₁.strongLaminar.laminarTree.IsChild e' v := fun v e₀ e' ↦ by
      have hv : (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) e₀) e' ∘ ![2, 0]) =
          ![e', v] := by
        funext i; fin_cases i
        · exact p_snoc_last _ e' 2 rfl
        · exact p_snoc_lt _ e' 0 (by decide) (p_snoc_lt _ e₀ 0 (by decide)
            (p_snoc_last Fin.elim0 v 0 rfl))
      exact (realize_mapVocab_toAddColors M ![E] (pChildF Ω) _ _).trans
        ((p_realize_congr_vec M (pChildF Ω) hv hV).trans (realize_pChildF A₁ S₁ lead₁ e' v))
    have hE1 : ∀ (v e₀ : S₁.strongLaminar.Node),
        Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) e₀ 1 = e₀ :=
      fun v e₀ ↦ p_snoc_last _ e₀ 1 rfl
    have hE2 : ∀ (v e₀ e' : S₁.strongLaminar.Node),
        Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 v) e₀) e' 2 = e' :=
      fun v e₀ e' ↦ p_snoc_last _ e' 2 rfl
    refine and_congr ?_ ?_
    · constructor
      · intro hall v hv hlin
        rcases hall v ((h1 v).2 ⟨hv, hlin⟩) with ⟨e₀, ⟨he₀E, he₀ep⟩, huniq⟩
        have he₀E' : e₀ ∈ E := (hE1 v e₀) ▸ (he₀E : _ ∈ E)
        rcases (hEP _ e₀ v (h2 v e₀)).1 he₀ep with ⟨_, _, he₀ch, hce⟩
        refine ⟨⟨e₀, he₀ch⟩, ⟨he₀E', hce⟩, ?_⟩
        rintro ⟨e', he'ch⟩ he'E
        apply Subtype.ext
        have hEq := huniq e' ⟨(hE2 v e₀ e').symm ▸ he'E,
          (hch v e₀ e').2 (S₁.strongLaminar.laminarTree.mem_children.1 he'ch)⟩
        exact (hE2 v e₀ e').symm.trans (hEq.trans (h1' v e₀ e'))
      · intro hall v hlin'
        rcases (h1 v).1 hlin' with ⟨hv, hlin⟩
        rcases hall v hv hlin with ⟨⟨e₀, he₀ch⟩, ⟨he₀E, hce⟩, huniq⟩
        refine ⟨e₀, ⟨(hE1 v e₀).symm ▸ he₀E,
          (hEP _ e₀ v (h2 v e₀)).2 ⟨hv, hlin, he₀ch, hce⟩⟩, ?_⟩
        intro e' ⟨he'E, he'ch⟩
        have he'E' : e' ∈ E := (hE2 v e₀ e') ▸ (he'E : _ ∈ E)
        have hEq : e' = e₀ := congrArg Subtype.val
          (huniq ⟨e', S₁.strongLaminar.laminarTree.mem_children.2 ((hch v e₀ e').1 he'ch)⟩ he'E')
        exact (hE2 v e₀ e').trans (hEq.trans (h1' v e₀ e').symm)
    · constructor
      · intro hall e₀ he₀E
        have he₀E' : MC.relMap (.col 0)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) Fin.elim0 e₀ ∘ ![0]) :=
          (p_snoc_last (α := S₁.strongLaminar.Node) Fin.elim0 e₀ 0 rfl).symm ▸ he₀E
        rcases hall e₀ he₀E' with ⟨v, hv⟩
        exact ⟨v, (hEP _ e₀ v (h3 e₀ v)).1 hv⟩
      · intro hall e₀ he₀E'
        have he₀E : e₀ ∈ E :=
          (p_snoc_last (α := S₁.strongLaminar.Node) Fin.elim0 e₀ 0 rfl) ▸ (he₀E' : _ ∈ E)
        rcases hall e₀ he₀E with ⟨v, hv⟩
        exact ⟨v, (hEP _ e₀ v (h3 e₀ v)).2 hv⟩
  -- Helper: exact characterization of `pLinearOrderF Ω` on `M.withColors ![E]`.
  have horder_iff : ∀ (lead₁ : S₁.strongLaminar.Node → A₁.Univ) (E : Set S₁.strongLaminar.Node)
      (a b : S₁.strongLaminar.Node),
      (pLinearOrderF Ω).Realize
        ((A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁)
          S₁.strongLaminar.leafEmb).withColors ![E]) ![a, b] Fin.elim0 ↔
      a ≠ b ∧ ∃ (v : S₁.strongLaminar.Node) (hv : S₁.strongLaminar.laminarTree.IsInner v),
        (S₁.quotSystem v hv).IsLinear ∧
        S₁.strongLaminar.laminarTree.IsChild a v ∧ S₁.strongLaminar.laminarTree.IsChild b v ∧
        ∃ e₀ : S₁.strongLaminar.Node, e₀ ∈ E ∧ S₁.strongLaminar.laminarTree.IsChild e₀ v ∧
          ∃ F ∈ S₁.family, e₀.1 ⊆ F ∧ a.1 ⊆ F ∧ F ⊆ v.1 ∧ Disjoint b.1 F := by
    intro lead₁ E a b
    let M := A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁)
      S₁.strongLaminar.leafEmb
    let MC := M.withColors ![E]
    have hV : ((Fin.elim0 : Fin 0 → Set S₁.strongLaminar.Node) ∘ Fin.elim0) = Fin.elim0 := by
      funext i; exact i.elim0
    simp only [pLinearOrderF, MSOFormula.realize_and, MSOFormula.realize_not, MSOFormula.realize_eq,
      MSOFormula.realize_ex, MSOFormula.realize_rename,
      MSOFormula.realize_exSet, MSOFormula.realize_all,
      MSOFormula.realize_imp, MSOFormula.realize_mem]
    refine and_congr Iff.rfl ?_
    have hvec4 : ∀ v e₀ : S₁.strongLaminar.Node,
        let w := Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀
        w 0 = a ∧ w 1 = b ∧ w 2 = v ∧ w 3 = e₀ := fun v e₀ ↦
      ⟨p_snoc_lt _ e₀ 0 (by decide) (p_snoc_lt ![a, b] v 0 (by decide) rfl),
       p_snoc_lt _ e₀ 1 (by decide) (p_snoc_lt ![a, b] v 1 (by decide) rfl),
       p_snoc_lt _ e₀ 2 (by decide) (Fin.snoc_last (α := fun _ ↦ S₁.strongLaminar.Node) v _),
       Fin.snoc_last (α := fun _ ↦ S₁.strongLaminar.Node) e₀ _⟩
    have hvec5 : ∀ v e₀ u : S₁.strongLaminar.Node,
        let w := Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀) u
        w 0 = a ∧ w 1 = b ∧ w 2 = v ∧ w 3 = e₀ ∧ w 4 = u := fun v e₀ u ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hvec4 v e₀
      exact ⟨p_snoc_lt _ u 0 (by decide) h0, p_snoc_lt _ u 1 (by decide) h1,
        p_snoc_lt _ u 2 (by decide) h2, p_snoc_lt _ u 3 (by decide) h3,
        Fin.snoc_last (α := fun _ ↦ S₁.strongLaminar.Node) u _⟩
    have hleaf5 : ∀ (v e₀ : S₁.strongLaminar.Node) (X : Set S₁.strongLaminar.Node)
        (u : S₁.strongLaminar.Node),
        ((pLeafF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize MC
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀) u ∘ ![4])
          (Fin.snoc (α := fun _ ↦ Set S₁.strongLaminar.Node) Fin.elim0 X ∘ Fin.elim0) ↔
        S₁.strongLaminar.laminarTree.IsLeaf u := fun v e₀ X u ↦ by
      obtain ⟨_, _, _, _, u4⟩ := hvec5 v e₀ u
      exact (realize_mapVocab_toAddColors M ![E] (pLeafF Ω) _ _).trans
        ((p_realize_congr_vec M (pLeafF Ω) (by funext i; fin_cases i; exact u4)
          (by funext i; exact i.elim0)).trans (realize_pLeafF A₁ S₁ lead₁ u))
    have hdesc5 : ∀ (v e₀ u : S₁.strongLaminar.Node) (k : Fin 5) (tgt : S₁.strongLaminar.Node),
        Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀) u k = tgt →
        (MC.relMap (.old (Sum.inr .desc))
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
              (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀) u ∘ ![4, k]) ↔
        S₁.strongLaminar.laminarTree.desc u tgt) := fun v e₀ u k tgt hk ↦ by
      obtain ⟨_, _, _, _, u4⟩ := hvec5 v e₀ u
      change S₁.strongLaminar.laminarTree.desc
        (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) _ u 4)
        (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) _ u k) ↔ _
      rw [u4, hk]
    have hmem5 : ∀ (v e₀ : S₁.strongLaminar.Node) (X : Set S₁.strongLaminar.Node)
        (u : S₁.strongLaminar.Node),
        (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀) u 4 ∈
          Fin.snoc (α := fun _ ↦ Set S₁.strongLaminar.Node) Fin.elim0 X 0) ↔
        u ∈ X := fun v e₀ X u ↦ by
      obtain ⟨_, _, _, _, u4⟩ := hvec5 v e₀ u
      rw [u4, p_snoc_last (α := Set S₁.strongLaminar.Node) Fin.elim0 X 0 rfl]
    have hch4 : ∀ (v e₀ c : S₁.strongLaminar.Node) (k : Fin 4),
        Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀ k = c →
        (((pChildF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize MC
          (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node)
            (Fin.snoc (α := fun _ ↦ S₁.strongLaminar.Node) ![a, b] v) e₀ ∘ ![k, 2])
          (Fin.elim0 ∘ Fin.elim0) ↔
        S₁.strongLaminar.laminarTree.IsChild c v) := fun v e₀ c k hk ↦ by
      obtain ⟨_, _, w2, _⟩ := hvec4 v e₀
      exact (realize_mapVocab_toAddColors M ![E] (pChildF Ω) _ _).trans
        ((p_realize_congr_vec M (pChildF Ω)
          (by funext i; fin_cases i <;> assumption) hV).trans (realize_pChildF A₁ S₁ lead₁ c v))
    constructor
    · rintro ⟨v, e₀, ⟨⟨⟨⟨hlinv, hcha⟩, hchb⟩, he₀E, hche₀⟩,
        ⟨X, ⟨⟨⟨⟨hXset, hXe₀⟩, hXa⟩, hXv⟩, hXb⟩⟩⟩⟩
      obtain ⟨w0, w1, w2, w3⟩ := hvec4 v e₀
      rcases (realize_pLinearF A₁ S₁ hS₁_orig lead₁ v).1
        ((p_realize_congr_vec M (pLinearF Ω) (by funext i; fin_cases i; exact w2) hV).1
          ((realize_mapVocab_toAddColors M ![E] (pLinearF Ω) _ _).1 hlinv)) with ⟨hv, hlv⟩
      have hX0 : (Fin.snoc (α := fun _ ↦ Set S₁.strongLaminar.Node) Fin.elim0 X ∘ ![0]) 0 = X :=
        Fin.snoc_last (α := fun _ ↦ Set S₁.strongLaminar.Node) X Fin.elim0
      rcases hXset with ⟨Ys, hYs, hA₁set⟩
      have hYs_eq : Ys = ![Ys 0] := by funext i; fin_cases i; rfl
      rw [hYs_eq, hS₁_orig] at hA₁set
      rcases hA₁set with ⟨F, hFF, hFY⟩
      have hFX : S₁.strongLaminar.leafEmb '' (F : Set A₁.Univ) = X :=
        (congrArg (S₁.strongLaminar.leafEmb '' ·) hFY).trans ((hYs 0).trans hX0)
      refine ⟨v, hv, hlv, (hch4 v e₀ a 0 w0).1 hcha, (hch4 v e₀ b 1 w1).1 hchb, e₀,
        w3 ▸ (he₀E : _ ∈ E), (hch4 v e₀ e₀ 3 w3).1 hche₀, F, hFF, ?_, ?_, ?_, ?_⟩
      · intro x hx
        let u := S₁.strongLaminar.leafEmb x
        obtain ⟨_, _, _, u3, _⟩ := hvec5 v e₀ u
        have hmem := (hmem5 v e₀ X u).1 (hXe₀ u
          ⟨(hleaf5 v e₀ X u).2 (S₁.strongLaminar.isLeaf_leafEmb x),
           (hdesc5 v e₀ u 3 e₀ u3).2 ((S₁.strongLaminar.desc_leafEmb_iff x e₀).2 hx)⟩)
        rcases hFX.symm ▸ hmem with ⟨y, hyF, hyx⟩
        exact (S₁.strongLaminar.leafEmb.injective hyx) ▸ hyF
      · intro x hx
        let u := S₁.strongLaminar.leafEmb x
        obtain ⟨u0, _, _, _, _⟩ := hvec5 v e₀ u
        have hmem := (hmem5 v e₀ X u).1 (hXa u
          ⟨(hleaf5 v e₀ X u).2 (S₁.strongLaminar.isLeaf_leafEmb x),
           (hdesc5 v e₀ u 0 a u0).2 ((S₁.strongLaminar.desc_leafEmb_iff x a).2 hx)⟩)
        rcases hFX.symm ▸ hmem with ⟨y, hyF, hyx⟩
        exact (S₁.strongLaminar.leafEmb.injective hyx) ▸ hyF
      · intro x hx
        let u := S₁.strongLaminar.leafEmb x
        obtain ⟨_, _, u2, _, _⟩ := hvec5 v e₀ u
        have hdu := (hdesc5 v e₀ u 2 v u2).1 (hXv u ((hmem5 v e₀ X u).2 (hFX ▸ ⟨x, hx, rfl⟩))).2
        exact (S₁.strongLaminar.desc_leafEmb_iff x v).1 hdu
      · rw [Finset.disjoint_left]
        intro x hxb hxF
        let u := S₁.strongLaminar.leafEmb x
        obtain ⟨_, u1, _, _, _⟩ := hvec5 v e₀ u
        exact hXb u ⟨(hleaf5 v e₀ X u).2 (S₁.strongLaminar.isLeaf_leafEmb x),
          (hdesc5 v e₀ u 1 b u1).2 ((S₁.strongLaminar.desc_leafEmb_iff x b).2 hxb)⟩
          ((hmem5 v e₀ X u).2 (hFX ▸ ⟨x, hxF, rfl⟩))
    · rintro ⟨v, hv, hlv, hcha, hchb, e₀, he₀E, hche₀, F, hFF, he₀F, haF, hFv, hdisj⟩
      obtain ⟨w0, w1, w2, w3⟩ := hvec4 v e₀
      refine ⟨v, e₀, ⟨⟨⟨⟨?_, (hch4 v e₀ a 0 w0).2 hcha⟩, (hch4 v e₀ b 1 w1).2 hchb⟩,
        w3.symm ▸ he₀E, (hch4 v e₀ e₀ 3 w3).2 hche₀⟩, ?_⟩⟩
      · exact (realize_mapVocab_toAddColors M ![E] (pLinearF Ω) _ _).2
          ((p_realize_congr_vec M (pLinearF Ω) (by funext i; fin_cases i; exact w2) hV).2
            ((realize_pLinearF A₁ S₁ hS₁_orig lead₁ v).2 ⟨hv, hlv⟩))
      · let X := S₁.strongLaminar.leafEmb '' (F : Set A₁.Univ)
        refine ⟨X, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · refine ⟨![(F : Set A₁.Univ)], fun i ↦ ?_, (hS₁_orig _).2 ⟨F, hFF, rfl⟩⟩
          fin_cases i
          exact (p_snoc_last (α := Set S₁.strongLaminar.Node) Fin.elim0 X 0 rfl).symm
        · intro u ⟨hlu, hdu⟩
          obtain ⟨_, _, _, u3, _⟩ := hvec5 v e₀ u
          rcases (S₁.strongLaminar.isLeaf_laminarTree_iff u).1 ((hleaf5 v e₀ X u).1 hlu) with
            ⟨x, rfl⟩
          exact (hmem5 v e₀ X _).2 ⟨x, he₀F ((S₁.strongLaminar.desc_leafEmb_iff x e₀).1
            ((hdesc5 v e₀ _ 3 e₀ u3).1 hdu)), rfl⟩
        · intro u ⟨hlu, hdu⟩
          obtain ⟨u0, _, _, _, _⟩ := hvec5 v e₀ u
          rcases (S₁.strongLaminar.isLeaf_laminarTree_iff u).1 ((hleaf5 v e₀ X u).1 hlu) with
            ⟨x, rfl⟩
          exact (hmem5 v e₀ X _).2 ⟨x, haF ((S₁.strongLaminar.desc_leafEmb_iff x a).1
            ((hdesc5 v e₀ _ 0 a u0).1 hdu)), rfl⟩
        · intro u hmem
          obtain ⟨_, _, u2, _, _⟩ := hvec5 v e₀ u
          rcases (hmem5 v e₀ X u).1 hmem with ⟨x, hxF, rfl⟩
          exact ⟨(hleaf5 v e₀ X _).2 (S₁.strongLaminar.isLeaf_leafEmb x),
            (hdesc5 v e₀ _ 2 v u2).2 ((S₁.strongLaminar.desc_leafEmb_iff x v).2 (hFv hxF))⟩
        · intro u ⟨hlu, hdu⟩ hmem
          obtain ⟨_, u1, _, _, _⟩ := hvec5 v e₀ u
          rcases (S₁.strongLaminar.isLeaf_laminarTree_iff u).1 ((hleaf5 v e₀ X u).1 hlu) with
            ⟨x, rfl⟩
          rcases (hmem5 v e₀ X _).1 hmem with ⟨y, hyF, hyx⟩
          exact Finset.disjoint_left.1 hdisj
            ((S₁.strongLaminar.desc_leafEmb_iff x b).1 ((hdesc5 v e₀ _ 1 b u1).1 hdu))
            ((S₁.strongLaminar.leafEmb.injective hyx) ▸ hyF)
  -- Helper: lift an `ExtIso M B₁` to `ExtIso (M.withColors ![E]) (B₁.withColors ![e '' E])`.
  have liftIsoColor : ∀ {M B₁ : ExtStructure.{u} (partitiveMidVocab Ω)} (e : ExtIso M B₁)
      (E : Set M.Univ), ExtIso (M.withColors ![E]) (B₁.withColors ![e.toEquiv '' E]) :=
    fun e E ↦
    { toEquiv := e.toEquiv
      map_rel := fun R xs ↦ by
        cases R with
        | old R => exact e.map_rel R xs
        | col c =>
          fin_cases c
          change e.toEquiv (xs 0) ∈ e.toEquiv '' E ↔ xs 0 ∈ E
          exact e.toEquiv.injective.mem_set_image
      map_setPred := fun P Xs ↦ e.map_setPred P Xs }
  constructor
  · -- Existence: pick one endpoint per Linear inner node.
    rcases hspecL.1 with ⟨B₁, hB₁⟩
    rcases hspecL.2 B₁ hB₁ with ⟨lead₁, _, _, ⟨eIso⟩⟩
    let M := A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁)
      S₁.strongLaminar.leafEmb
    let ep : ∀ (v : S₁.strongLaminar.Node) (hv : S₁.strongLaminar.laminarTree.IsInner v),
        (S₁.quotSystem v hv).IsLinear → S₁.ChildType v :=
      fun v hv hlin ↦ (S₁.linear_endpoints_spec hv hlin).1.choose
    let E : Set S₁.strongLaminar.Node :=
      {x | ∃ (v : S₁.strongLaminar.Node) (hv : S₁.strongLaminar.laminarTree.IsInner v)
        (hlin : (S₁.quotSystem v hv).IsLinear), x = (ep v hv hlin).1}
    have hM_filt : (filterPartitiveEndpointsSentence Ω).Models (M.withColors ![E]) := by
      refine (hfilter_iff lead₁ E).2 ⟨?_, ?_⟩
      · intro v hv hlin
        refine ⟨ep v hv hlin, ⟨⟨v, hv, hlin, rfl⟩,
          (S₁.linear_endpoints_spec hv hlin).1.choose_spec⟩, ?_⟩
        rintro e' ⟨v', hv', hlin', hEq⟩
        have hvv' : v' = v := S₁.strongLaminar.laminarTree.isChild_unique_parent
          (hEq ▸ S₁.childType_isChild (ep v' hv' hlin')) (S₁.childType_isChild e')
        subst hvv'
        exact Subtype.ext hEq
      · rintro e₀ ⟨v, hv, hlin, rfl⟩
        exact ⟨v, hv, hlin, (ep v hv hlin).2, (S₁.linear_endpoints_spec hv hlin).1.choose_spec⟩
    have hB₁_filt : (filterPartitiveEndpointsSentence Ω).Models
        (B₁.withColors ![eIso.toEquiv '' E]) :=
      (MSOFormula.models_iff_of_iso (liftIsoColor eIso E) _).2 hM_filt
    refine ⟨(partitiveOverlayInterp Ω).apply (B₁.withColors ![eIso.toEquiv '' E]), ?_⟩
    rw [partitiveOverlayWithLeaderTransduction, MSOTransduction.relates_comp]
    refine ⟨A₁, (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl), ?_⟩
    rw [MSOTransduction.relates_comp]
    refine ⟨B₁, hB₁, ?_⟩
    simp only [MSOTransduction.relates_cons, MSOTransduction.relates_single,
      AtomicTransduction.relates_colouring, AtomicTransduction.relates_filtering,
      AtomicTransduction.relates_interpretation]
    exact ⟨B₁.withColors ![eIso.toEquiv '' E], ⟨![eIso.toEquiv '' E], rfl⟩,
      B₁.withColors ![eIso.toEquiv '' E], ⟨hB₁_filt, rfl⟩, rfl⟩
  · -- Soundness: unpack any output `B` and build the `ExtIso` back to `A.overlay ...`.
    intro B hrel
    rw [partitiveOverlayWithLeaderTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨A₁', hA₁', hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA₁'
    subst hA₁'
    rw [MSOTransduction.relates_comp] at hrest
    rcases hrest with ⟨B₁, hB₁, htail⟩
    simp only [MSOTransduction.relates_cons, MSOTransduction.relates_single,
      AtomicTransduction.relates_colouring, AtomicTransduction.relates_filtering,
      AtomicTransduction.relates_interpretation] at htail
    rcases htail with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, rfl⟩
    rcases hspecL.2 B₁ hB₁ with ⟨lead₁, hlead₁_mem, hlead₁_leaf, ⟨eIso⟩⟩
    let M := A₁.overlay (laminarTreeWithLeaderStruct S₁.strongLaminar lead₁)
      S₁.strongLaminar.leafEmb
    let E : Set S₁.strongLaminar.Node := eIso.toEquiv.symm '' cs 0
    have hcs_eq : ![eIso.toEquiv '' E] = cs := by
      funext i; fin_cases i; ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hy; exact ⟨eIso.toEquiv.symm y, ⟨y, hy, rfl⟩, by simp⟩
    let isoC : ExtIso (M.withColors ![E]) (B₁.withColors cs) :=
      hcs_eq ▸ liftIsoColor eIso E
    have hM_filt : (filterPartitiveEndpointsSentence Ω).Models (M.withColors ![E]) :=
      (MSOFormula.models_iff_of_iso isoC _).1 hfilt
    rcases (hfilter_iff lead₁ E).1 hM_filt with ⟨hfilt_ex, _⟩
    let lt₁ : S₁.strongLaminar.Node → S₁.strongLaminar.Node → Prop :=
      fun a b ↦ (pLinearOrderF Ω).Realize (M.withColors ![E]) ![a, b] Fin.elim0
    have hlt₁_valid : S₁.IsValidPartitiveOrder lt₁ := by
      rw [S₁.isValidPartitiveOrder_iff]
      refine ⟨?_, ?_⟩
      · intro x y hxy
        rcases (horder_iff lead₁ E x y).1 hxy with ⟨_, v, hv, hlin, hchx, hchy, _⟩
        exact ⟨v, hv, hlin, hchx, hchy⟩
      · intro v hv hlin
        rcases hfilt_ex v hv hlin with ⟨e₀, ⟨he₀E, he₀_uniq⟩, hE_uniq⟩
        rcases (S₁.linear_endpoints_spec hv hlin).2 e₀ he₀_uniq with ⟨e, he_lin, _, he_ord⟩
        refine ⟨e, he_lin, fun a b ↦ ?_⟩
        rw [he_ord a b]
        change (pLinearOrderF Ω).Realize (M.withColors ![E]) ![a.1, b.1] Fin.elim0 ↔ _
        rw [horder_iff lead₁ E a.1 b.1]
        constructor
        · rintro ⟨hab, v', hv', hlin', hcha', hchb', e₀', he₀'E, hche₀', F, hFF, he₀'F, haF, hFv',
            hdisj⟩
          have hvv' : v' = v := S₁.strongLaminar.laminarTree.isChild_unique_parent hcha'
            (S₁.childType_isChild a)
          subst hvv'
          have he₀eq : e₀' = e₀.1 := congrArg Subtype.val
            (hE_uniq ⟨e₀', S₁.strongLaminar.laminarTree.mem_children.2 hche₀'⟩ he₀'E)
          subst he₀eq
          exact ⟨fun h ↦ hab (congrArg Subtype.val h), F, hFF, he₀'F, haF, hFv', hdisj⟩
        · rintro ⟨hab, F, hFF, he₀F, haF, hFv, hdisj⟩
          exact ⟨fun h ↦ hab (Subtype.ext h), v, hv, hlin, S₁.childType_isChild a,
            S₁.childType_isChild b, e₀.1, he₀E, S₁.childType_isChild e₀, F, hFF, he₀F, haF, hFv,
            hdisj⟩
    -- Pull `lt₁` and `lead₁` back along `S.mapEquivNode e₁` and `e₁`.
    let nodeEquiv : S.strongLaminar.Node ≃ S₁.strongLaminar.Node := S.mapEquivNode e₁
    let lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop :=
      fun x y ↦ lt₁ (nodeEquiv x) (nodeEquiv y)
    let lead : S.strongLaminar.Node → A.Univ := fun F ↦ e₁.symm (lead₁ (nodeEquiv F))
    have hlt_valid : S.IsValidPartitiveOrder lt := S.mapEquiv_isValidPartitiveOrder e₁ hlt₁_valid
    have hleaf_comm : ∀ u : A.Univ,
        nodeEquiv (S.strongLaminar.leafEmb u) = S₁.strongLaminar.leafEmb (e₁ u) :=
      S.mapEquiv_leafEmb e₁
    have hlead_mem : ∀ F : S.strongLaminar.Node, lead F ∈ F.1 := fun F ↦ by
      have hm := hlead₁_mem (nodeEquiv F)
      rw [S.mapEquivNode_val e₁ F] at hm
      rcases Finset.mem_map.1 hm with ⟨u, huF, huEq⟩
      have : lead F = u := by dsimp [lead]; rw [← huEq]; exact e₁.symm_apply_apply u
      exact this ▸ huF
    have hlead_leaf : ∀ u : A.Univ, lead (S.strongLaminar.leafEmb u) = u := fun u ↦ by
      dsimp [lead]; rw [hleaf_comm u, hlead₁_leaf (e₁ u), e₁.symm_apply_apply]
    let eTop := p_subtypeTopEquiv (B₁.withColors cs) (partitiveOverlayInterp Ω) rfl
    let eFull : S.strongLaminar.Node ≃
        ((partitiveOverlayInterp Ω).apply (B₁.withColors cs)).Univ :=
      (nodeEquiv.trans isoC.toEquiv).trans eTop
    refine ⟨lt, lead, hlt_valid, hlead_mem, hlead_leaf, ⟨{
      toEquiv := eFull
      map_rel := fun R xs ↦ by
        cases R with
        | inl R =>
          cases R with
          | inl R => exact nomatch R
          | inr R =>
            change (B₁.withColors cs).relMap (.old (Sum.inl (Sum.inr (Sum.inr R))))
                (fun i ↦ isoC.toEquiv (nodeEquiv (xs i))) ↔ _
            refine (isoC.map_rel (.old (Sum.inl (Sum.inr (Sum.inr R))))
              (fun i ↦ nodeEquiv (xs i))).trans ?_
            change (∃ ys : Fin _ → A₁.Univ,
                S₁.strongLaminar.leafEmb ∘ ys = (fun i ↦ nodeEquiv (xs i)) ∧
                A.relMap (Sum.inr R) (fun i ↦ (ys i).1)) ↔
              (∃ ys : Fin _ → A.Univ, S.strongLaminar.leafEmb ∘ ys = xs ∧ A.relMap (Sum.inr R) ys)
            constructor
            · rintro ⟨ys, hys, hA⟩
              refine ⟨fun i ↦ (ys i).1, ?_, hA⟩
              funext i
              apply nodeEquiv.injective
              dsimp only [Function.comp_apply]
              rw [hleaf_comm]
              exact congr_fun hys i
            · rintro ⟨ys, hys, hA⟩
              refine ⟨fun i ↦ e₁ (ys i), ?_, hA⟩
              funext i
              change S₁.strongLaminar.leafEmb (e₁ (ys i)) = nodeEquiv (xs i)
              rw [← hleaf_comm (ys i), ← congr_fun hys i]
              rfl
        | inr R =>
          have hLift1 : ∀ (φ : MSOFormula (partitiveMidVocab Ω) 1 0)
              (ys : Fin 1 → S.strongLaminar.Node),
              (φ.mapVocab (VocabHom.toAddColors _ 1)).Realize (B₁.withColors cs)
                (isoC.toEquiv ∘ (fun i ↦ nodeEquiv (ys i))) Fin.elim0 ↔
              φ.Realize M ![nodeEquiv (ys 0)] Fin.elim0 := fun φ ys ↦
            have hV0 : (fun i : Fin 0 ↦ isoC.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
              funext i; exact i.elim0
            have hvec1 : (fun i : Fin 1 ↦ nodeEquiv (ys i)) = ![nodeEquiv (ys 0)] := by
              funext i; fin_cases i; rfl
            (p_realize_congr_vec (B₁.withColors cs) _ rfl hV0.symm).trans
              ((MSOFormula.realize_iff_of_iso isoC (φ.mapVocab (VocabHom.toAddColors _ 1))
                (fun i ↦ nodeEquiv (ys i)) Fin.elim0).trans
                ((realize_mapVocab_toAddColors M ![E] φ _ _).trans
                  (p_realize_congr_vec M φ hvec1 rfl)))
          cases R with
          | desc =>
            change (B₁.withColors cs).relMap (.old (Sum.inr .desc))
                (fun i ↦ isoC.toEquiv (nodeEquiv (xs i))) ↔
              S.strongLaminar.laminarTree.desc (xs 0) (xs 1)
            exact (isoC.map_rel (.old (Sum.inr .desc)) (fun i ↦ nodeEquiv (xs i))).trans
              (S.mapEquiv_desc_iff e₁ (xs 0) (xs 1))
          | isComplete =>
            change ((pCompleteF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize (B₁.withColors cs)
                (isoC.toEquiv ∘ (fun i ↦ nodeEquiv (xs i))) Fin.elim0 ↔ _
            refine (hLift1 (pCompleteF Ω) xs).trans
              ((realize_pCompleteF A₁ S₁ hS₁_orig lead₁ (nodeEquiv (xs 0))).trans ?_)
            exact ⟨fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).1 hv,
                (S.mapEquiv_isComplete_iff e₁ _ ((S.mapEquiv_isInner_iff e₁ _).1 hv)).1 hc⟩,
              fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).2 hv,
                (S.mapEquiv_isComplete_iff e₁ _ hv).2 hc⟩⟩
          | isLinear =>
            change ((pLinearF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize (B₁.withColors cs)
                (isoC.toEquiv ∘ (fun i ↦ nodeEquiv (xs i))) Fin.elim0 ↔ _
            refine (hLift1 (pLinearF Ω) xs).trans
              ((realize_pLinearF A₁ S₁ hS₁_orig lead₁ (nodeEquiv (xs 0))).trans ?_)
            exact ⟨fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).1 hv,
                (S.mapEquiv_isLinear_iff e₁ _ ((S.mapEquiv_isInner_iff e₁ _).1 hv)).1 hl⟩,
              fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).2 hv,
                (S.mapEquiv_isLinear_iff e₁ _ hv).2 hl⟩⟩
          | isPrime =>
            change ((pPrimeF Ω).mapVocab (VocabHom.toAddColors _ 1)).Realize (B₁.withColors cs)
                (isoC.toEquiv ∘ (fun i ↦ nodeEquiv (xs i))) Fin.elim0 ↔ _
            refine (hLift1 (pPrimeF Ω) xs).trans
              ((realize_pPrimeF A₁ S₁ hS₁_orig lead₁ (nodeEquiv (xs 0))).trans ?_)
            exact ⟨fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).1 hv,
                (S.mapEquiv_isPrime_iff e₁ _ ((S.mapEquiv_isInner_iff e₁ _).1 hv)).1 hp⟩,
              fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).2 hv,
                (S.mapEquiv_isPrime_iff e₁ _ hv).2 hp⟩⟩
          | lt =>
            change (pLinearOrderF Ω).Realize (B₁.withColors cs)
                (isoC.toEquiv ∘ (fun i ↦ nodeEquiv (xs i))) Fin.elim0 ↔
              lt₁ (nodeEquiv (xs 0)) (nodeEquiv (xs 1))
            have h1 := MSOFormula.realize_iff_of_iso isoC (pLinearOrderF Ω)
              (fun i ↦ nodeEquiv (xs i)) Fin.elim0
            have hV0 : (fun i : Fin 0 ↦ isoC.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
              funext i; exact i.elim0
            have hvec2 : (fun i : Fin 2 ↦ nodeEquiv (xs i)) =
                ![nodeEquiv (xs 0), nodeEquiv (xs 1)] := by
              funext i; fin_cases i <;> rfl
            exact (p_realize_congr_vec (B₁.withColors cs) _ rfl hV0.symm).trans
              (h1.trans (p_realize_congr_vec (M.withColors ![E]) (pLinearOrderF Ω) hvec2 rfl))
          | repLeaf =>
            change (B₁.withColors cs).relMap (.old (Sum.inr .repLeaf))
                (fun i ↦ isoC.toEquiv (nodeEquiv (xs i))) ↔
              xs 0 = S.strongLaminar.leafEmb (lead (xs 1))
            refine (isoC.map_rel (.old (Sum.inr .repLeaf)) (fun i ↦ nodeEquiv (xs i))).trans ?_
            change nodeEquiv (xs 0) = S₁.strongLaminar.leafEmb (lead₁ (nodeEquiv (xs 1))) ↔ _
            have hrew : S₁.strongLaminar.leafEmb (lead₁ (nodeEquiv (xs 1))) =
                nodeEquiv (S.strongLaminar.leafEmb (lead (xs 1))) := by
              rw [hleaf_comm]; dsimp [lead]; rw [e₁.apply_symm_apply]
            rw [hrew]; exact nodeEquiv.injective.eq_iff
      map_setPred := fun P Xs ↦ by
        cases P with
        | inl P =>
          have h1 : ∀ Q : (setVocab.sum Ω).SetPred _,
              (B₁.withColors cs).setPredMap (Sum.inl (Sum.inr Q))
                  (fun i ↦ Subtype.val '' (eFull '' Xs i)) ↔
                (M.withColors ![E]).setPredMap (Sum.inl (Sum.inr Q))
                  (fun i ↦ nodeEquiv '' Xs i) := fun Q ↦ by
            have himg : (fun i ↦ Subtype.val '' (eFull '' Xs i)) =
                (fun i ↦ isoC.toEquiv '' (nodeEquiv '' Xs i)) := by
              funext i; ext b; constructor
              · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩; exact ⟨nodeEquiv F, ⟨F, hF, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩; exact ⟨eFull F, ⟨F, hF, rfl⟩, rfl⟩
            rw [himg]; exact isoC.map_setPred (Sum.inl (Sum.inr Q)) (fun i ↦ nodeEquiv '' Xs i)
          have hbridge : ∀ Q : (setVocab.sum Ω).SetPred _,
              (∃ Ys : Fin _ → Set A₁.Univ,
                (∀ i, S₁.strongLaminar.leafEmb '' Ys i = nodeEquiv '' Xs i) ∧
                A.setPredMap Q (fun i ↦ Subtype.val '' Ys i)) ↔
              (∃ Ys : Fin _ → Set A.Univ,
                (∀ i, S.strongLaminar.leafEmb '' Ys i = Xs i) ∧ A.setPredMap Q Ys) := fun Q ↦ by
            constructor
            · rintro ⟨Ys, hYs, hA⟩
              refine ⟨fun i ↦ Subtype.val '' Ys i, fun i ↦ ?_, hA⟩
              apply Set.image_injective.2 nodeEquiv.injective
              rw [← hYs i]; ext N; constructor
              · rintro ⟨_, ⟨u, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
                exact ⟨x, hx, (hleaf_comm x.1).symm⟩
              · rintro ⟨x, hx, rfl⟩
                exact ⟨S.strongLaminar.leafEmb x.1, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, hleaf_comm x.1⟩
            · rintro ⟨Ys, hYs, hA⟩
              refine ⟨fun i ↦ e₁ '' Ys i, fun i ↦ ?_, ?_⟩
              · rw [← hYs i]; ext N; constructor
                · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                  exact ⟨S.strongLaminar.leafEmb u, ⟨u, hu, rfl⟩, hleaf_comm u⟩
                · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                  exact ⟨e₁ u, ⟨u, hu, rfl⟩, (hleaf_comm u).symm⟩
              · have hval : (fun i ↦ Subtype.val '' (e₁ '' Ys i)) = Ys := by
                  funext i; ext u; constructor
                  · rintro ⟨_, ⟨v, hv, rfl⟩, hvu⟩; exact hvu ▸ hv
                  · intro hu; exact ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩
                exact hval.symm ▸ hA
          cases P with
          | inl P =>
            cases P
            change (B₁.withColors cs).setPredMap (Sum.inl (Sum.inr (Sum.inl .set)))
                ((fun i ↦ Subtype.val '' (eFull '' Xs i)) ∘ ![0]) ↔ _
            have hcomp : ((fun i : Fin 1 ↦ Subtype.val '' (eFull '' Xs i)) ∘ ![0]) =
                (fun i ↦ Subtype.val '' (eFull '' Xs i)) := by funext i; fin_cases i; rfl
            rw [hcomp]
            refine (h1 (Sum.inl .set)).trans ?_
            change (∃ Ys : Fin 1 → Set A₁.Univ,
                (∀ i, S₁.strongLaminar.leafEmb '' Ys i = nodeEquiv '' Xs i) ∧
                A.setPredMap (Sum.inl .set) ((fun i ↦ Subtype.val '' Ys i) ∘ ![0])) ↔ _
            have hcomp2 : ∀ Ys : Fin 1 → Set A₁.Univ,
                ((fun i : Fin 1 ↦ Subtype.val '' Ys i) ∘ ![0]) = (fun i ↦ Subtype.val '' Ys i) :=
              fun _ ↦ by funext i; fin_cases i; rfl
            simp only [hcomp2]
            exact hbridge (Sum.inl .set)
          | inr P =>
            change (B₁.withColors cs).setPredMap (Sum.inl (Sum.inr (Sum.inr P)))
                (fun i ↦ Subtype.val '' (eFull '' Xs i)) ↔ _
            exact (h1 (Sum.inr P)).trans (hbridge (Sum.inr P))
        | inr P => exact nomatch P }⟩⟩

/-! ### Specialization to `{SET}` → `partitiveTreeVocab` -/

private def addEmptyInterpP : MSOInterpretation setVocab (setVocab.sum emptyVocab) where
  domain := .top
  relFormula
    | Sum.inl R => nomatch R
    | Sum.inr R => nomatch R
  setPredFormula
    | Sum.inl .set => .setPred .set ![0]
    | Sum.inr P => nomatch P

private def projectToPartitiveTreeInterp :
    MSOInterpretation ((setVocab.sum emptyVocab).sum partitiveTreeLeaderVocab)
      partitiveTreeVocab where
  domain := .top
  relFormula
    | .desc => .rel (Sum.inr .desc) _root_.id
    | .isComplete => .rel (Sum.inr .isComplete) _root_.id
    | .isLinear => .rel (Sum.inr .isLinear) _root_.id
    | .isPrime => .rel (Sum.inr .isPrime) _root_.id
    | .lt => .rel (Sum.inr .lt) _root_.id
  setPredFormula P := nomatch P

/-- Non-deterministic `MSO`-transduction from `{SET}` to `{desc, isComplete, isLinear, isPrime, lt}`
mapping any finite weakly-partitive set system `(U, 𝒮)` to its weakly-partitive tree `(T, λ, <)`
(`\label{cor:partitive}`, `main.tex:216-218`). -/
def partitiveTransduction : MSOTransduction setVocab partitiveTreeVocab :=
  (MSOTransduction.single (.interpretation addEmptyInterpP)).comp
    ((partitiveOverlayWithLeaderTransduction emptyVocab).comp
      (.single (.interpretation projectToPartitiveTreeInterp)))

/-- **Corollary** (`\label{cor:partitive}`, `main.tex:216-218`):
there exists an `MSO`-transduction `partitiveTransduction` (using no counting quantifiers) such
that for every finite weakly-partitive set system `(U, 𝒮)`, `partitiveTransduction(U, 𝒮)` is
nonempty and every output is isomorphic to the weakly-partitive tree `(T, λ, <)` of `(U, 𝒮)`
for a valid sibling ordering `<` (which completely recovers `𝒮` via
`WeaklyPartitiveSystem.mem_family_iff_of_tree`). -/
theorem cor_partitive {U : Type u} [Fintype U] [DecidableEq U] (S : WeaklyPartitiveSystem U) :
    (∃ B, partitiveTransduction.Relates S.toExtStructure B) ∧
    (∀ B, partitiveTransduction.Relates S.toExtStructure B →
      ∃ lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop,
        S.IsValidPartitiveOrder lt ∧
        Nonempty (ExtIso (S.partitiveTreeStruct lt) B)) := by
  classical
  let A' := addEmptyInterpP.apply S.toExtStructure
  let eA : U ≃ A'.Univ := p_subtypeTopEquiv S.toExtStructure addEmptyInterpP rfl
  let _ : DecidableEq A'.Univ := eA.symm.decidableEq
  let S' : WeaklyPartitiveSystem A'.Univ := S.mapEquiv eA
  have hS' : ∀ X : Set A'.Univ, A'.setPredMap (Sum.inl .set) ![X] ↔
      ∃ F ∈ S'.family, (F : Set A'.Univ) = X := fun X ↦
    (p_coe_map_eq_iff S.toExtStructure addEmptyInterpP rfl (· ∈ S.family) X).trans
      (exists_congr fun F ↦ and_congr_left' (S.mem_mapEquiv_iff eA F).symm)
  have hspec := partitiveOverlayWithLeader_spec A' S' hS'
  constructor
  · rcases hspec.1 with ⟨B₁, hB₁⟩
    refine ⟨projectToPartitiveTreeInterp.apply B₁, ?_⟩
    rw [partitiveTransduction, MSOTransduction.relates_comp]
    refine ⟨A', (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl), ?_⟩
    rw [MSOTransduction.relates_comp]
    exact ⟨B₁, hB₁, (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl)⟩
  · intro B hrel
    rw [partitiveTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨A₁, hA₁, hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA₁
    subst hA₁
    rw [MSOTransduction.relates_comp] at hrest
    rcases hrest with ⟨B₁, hB₁, hB⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hB
    subst hB
    rcases hspec.2 B₁ hB₁ with ⟨lt', _, hlt'_valid, _, _, ⟨eIso⟩⟩
    let nodeEquiv : S.strongLaminar.Node ≃ S'.strongLaminar.Node := S.mapEquivNode eA
    let lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop :=
      fun x y ↦ lt' (nodeEquiv x) (nodeEquiv y)
    let eTop := p_subtypeTopEquiv B₁ projectToPartitiveTreeInterp rfl
    refine ⟨lt, S.mapEquiv_isValidPartitiveOrder eA hlt'_valid, ⟨{
      toEquiv := (nodeEquiv.trans eIso.toEquiv).trans eTop
      map_rel := fun R xs ↦ by
        cases R with
        | desc =>
          exact (eIso.map_rel (Sum.inr .desc) (fun i ↦ nodeEquiv (xs i))).trans
            (S.mapEquiv_desc_iff eA (xs 0) (xs 1))
        | isComplete =>
          refine (eIso.map_rel (Sum.inr .isComplete) (fun i ↦ nodeEquiv (xs i))).trans ?_
          exact ⟨fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).1 hv,
              (S.mapEquiv_isComplete_iff eA _ ((S.mapEquiv_isInner_iff eA _).1 hv)).1 hc⟩,
            fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).2 hv,
              (S.mapEquiv_isComplete_iff eA _ hv).2 hc⟩⟩
        | isLinear =>
          refine (eIso.map_rel (Sum.inr .isLinear) (fun i ↦ nodeEquiv (xs i))).trans ?_
          exact ⟨fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).1 hv,
              (S.mapEquiv_isLinear_iff eA _ ((S.mapEquiv_isInner_iff eA _).1 hv)).1 hl⟩,
            fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).2 hv,
              (S.mapEquiv_isLinear_iff eA _ hv).2 hl⟩⟩
        | isPrime =>
          refine (eIso.map_rel (Sum.inr .isPrime) (fun i ↦ nodeEquiv (xs i))).trans ?_
          exact ⟨fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).1 hv,
              (S.mapEquiv_isPrime_iff eA _ ((S.mapEquiv_isInner_iff eA _).1 hv)).1 hp⟩,
            fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).2 hv,
              (S.mapEquiv_isPrime_iff eA _ hv).2 hp⟩⟩
        | lt => exact eIso.map_rel (Sum.inr .lt) (fun i ↦ nodeEquiv (xs i))
      map_setPred := fun P _ ↦ nomatch P }⟩⟩

end Papers.arxiv_2512_02617
