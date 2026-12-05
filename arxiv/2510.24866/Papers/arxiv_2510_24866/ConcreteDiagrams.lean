module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.TreeGraphs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.FunLike.Fintype

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Concrete Tree-Level Feynman Diagrams, Non-Isomorphism, and Automorphisms (Sections 2 & 3.3)

Formalization of Sections 2 (Fig. 1–2 examples), 3.2 (Fig. 5 concrete gluing), and 3.3
(Fig. 3 & Fig. 7 non-isomorphism and automorphism group orders) of Mohammad Alminawi,
*Covariance of Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- `diagramAutGroup`, `instFintypeSimpleGraphIso`, `diagramAut_maps_inl`, `diagramAut_maps_inr`:
  automorphism group of a tree Feynman diagram and preservation of leaves/internal vertices.
- `star4`, `star4AutEquiv`, `card_aut_star4`: 4-point contact star diagram with `|Aut| = 24 = 4!`
  and channel count `1` (`counting.tex:239`).
- `cubicPair4`, `glueStar3Star3IsoCubicPair4`, `cubicPair4AutEquiv`, `card_aut_cubicPair4`:
  4-point s-channel diagram (obtained by gluing two `star3` trees, Fig. 5) with `|Aut| = 8`
  and channel count `3` (`counting.tex:239, 493-560`).
- `star53`, `star44`, `isEmpty_iso_star53_star44`: Fig. 3 non-isomorphic `5+3` vs `4+4` 6-point
  diagrams (`counting.tex:340-401`).
- `snowflake6`, `caterpillar6`, `isEmpty_iso_snowflake6_caterpillar6`, `snowflake6AutEquiv`,
  `card_aut_snowflake6`, `caterpillar6AutEquiv`, `card_aut_caterpillar6`: Fig. 7 6-point diagrams,
  non-isomorphism proof via internal neighbor counts (`counting.tex:894`), and exact automorphism
  orders `48` (`6!/48 = 15`) and `8` (`6!/8 = 90`) (`counting.tex:821-890, 944`).
-/

public section

namespace Papers.arxiv_2510_24866

open SimpleGraph

/-! ### Diagram Automorphisms and Concrete Examples (Sections 2 & 3.3) -/

/-- Automorphism group of a tree-level Feynman diagram `T` as graph self-isomorphisms
`T.1 ≃g T.1`. -/
abbrev diagramAutGroup {n k : ℕ} (T : TreeFeynmanGraph n k) : Type := T.1 ≃g T.1

/-- Scoped `Fintype` instance on graph isomorphisms `G ≃g H` between finite vertex types. -/
noncomputable scoped instance instFintypeSimpleGraphIso {V W : Type*} [DecidableEq V]
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} : Fintype (G ≃g H) :=
  FunLike.fintype (G ≃g H)

/-- Any diagram automorphism maps external leaves to external leaves. -/
theorem diagramAut_maps_inl {n k : ℕ} (T : TreeFeynmanGraph n k) (φ : diagramAutGroup T)
    (i : Fin n) : ∃ j : Fin n, φ (.inl i) = .inl j := T.iso_maps_inl T φ i

/-- Any diagram automorphism maps internal vertices to internal vertices. -/
theorem diagramAut_maps_inr {n k : ℕ} (T : TreeFeynmanGraph n k) (φ : diagramAutGroup T)
    (u : Fin k) : ∃ v : Fin k, φ (.inr u) = .inr v := T.iso_maps_inr T φ u

/-- The 4-point contact diagram (`TreeFeynmanGraph 4 1`) of Fig. 1 and Fig. 2
(`counting.tex:239`). -/
def star4 : TreeFeynmanGraph 4 1 := starGraphFeynman 4 (by decide)

@[simp]
private lemma star4_adj_iff (x y : Fin 4 ⊕ Fin 1) :
    star4.1.Adj x y ↔ (x.isLeft ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y.isLeft) :=
  starGraphFeynman_adj_iff 4 (by decide) x y

private def star4FromPerm (σ : Equiv.Perm (Fin 4)) : star4.1 ≃g star4.1 where
  toFun := fun | .inl i => .inl (σ i) | .inr u => .inr u
  invFun := fun | .inl i => .inl (σ.symm i) | .inr u => .inr u
  left_inv := fun | .inl _ => by simp | .inr _ => rfl
  right_inv := fun | .inl _ => by simp | .inr _ => rfl
  map_rel_iff' := by
    rintro (i | u) (j | v)
    · simp [star4_adj_iff]
    · obtain rfl := Fin.eq_zero v; simp [star4_adj_iff]
    · obtain rfl := Fin.eq_zero u; simp [star4_adj_iff]
    · rw [Fin.eq_zero u, Fin.eq_zero v]; simp

/-- Explicit equivalence `(star4.1 ≃g star4.1) ≃ Equiv.Perm (Fin 4)`. -/
noncomputable def star4AutEquiv : (star4.1 ≃g star4.1) ≃ Equiv.Perm (Fin 4) where
  toFun φ :=
    { toFun := fun i ↦ (star4.iso_maps_inl star4 φ i).choose
      invFun := fun i ↦ (star4.iso_maps_inl star4 φ.symm i).choose
      left_inv := fun i ↦ Sum.inl.inj
        ((star4.iso_maps_inl star4 φ.symm _).choose_spec.symm.trans
          (by rw [← (star4.iso_maps_inl star4 φ i).choose_spec, φ.symm_apply_apply]))
      right_inv := fun i ↦ Sum.inl.inj
        ((star4.iso_maps_inl star4 φ _).choose_spec.symm.trans
          (by rw [← (star4.iso_maps_inl star4 φ.symm i).choose_spec, φ.apply_symm_apply])) }
  invFun := star4FromPerm
  left_inv φ := by
    ext (i | u)
    · exact (star4.iso_maps_inl star4 φ i).choose_spec.symm
    · obtain ⟨v, hv⟩ := star4.iso_maps_inr star4 φ u
      simpa [star4FromPerm, Subsingleton.elim v u] using hv.symm
  right_inv σ := Equiv.ext fun i ↦ by
    have h := (star4.iso_maps_inl star4 (star4FromPerm σ) i).choose_spec
    change (Sum.inl (σ i) : Fin 4 ⊕ Fin 1) = Sum.inl _ at h; exact (Sum.inl.inj h).symm

/-- `|Aut(star4)| = 24 = 4!` and `4! / |Aut(star4)| = 1` (`counting.tex:239`). -/
theorem card_aut_star4 :
    Fintype.card (star4.1 ≃g star4.1) = 24 ∧
      Nat.factorial 4 / Fintype.card (star4.1 ≃g star4.1) = 1 := by
  have hcard : Fintype.card (star4.1 ≃g star4.1) = 24 := by
    rw [Fintype.card_congr star4AutEquiv, Fintype.card_perm, Fintype.card_fin]; decide
  exact ⟨hcard, by rw [hcard]; decide⟩

private def doubleBroomEquiv (m k₁ : ℕ) :
    Fin (m + k₁) ⊕ Fin 2 ≃ Option (Fin m) ⊕ Option (Fin k₁) where
  toFun
    | .inl i =>
      if h : i.val < m then .inl (some ⟨i.val, h⟩) else .inr (some ⟨i.val - m, by omega⟩)
    | .inr 0 => .inl none | .inr 1 => .inr none
  invFun
    | .inl none => .inr 0 | .inr none => .inr 1
    | .inl (some i) => .inl ⟨i.val, by omega⟩ | .inr (some j) => .inl ⟨m + j.val, by omega⟩
  left_inv
    | .inl i => by
      dsimp only
      split_ifs <;> [exact congrArg Sum.inl (Fin.ext rfl);
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))]
    | .inr 0 | .inr 1 => rfl
  right_inv
    | .inl none | .inr none => rfl
    | .inl (some i) => by simp [i.isLt]
    | .inr (some j) => by simp [show ¬ m + j.val < m by omega]

private def doubleBroomGraph (m k₁ : ℕ) : SimpleGraph (Fin (m + k₁) ⊕ Fin 2) :=
  (SimpleGraph.doubleStar m k₁).comap (doubleBroomEquiv m k₁)

private lemma doubleBroomGraph_adj_inl_inl {m k₁ : ℕ} (i j : Fin (m + k₁)) :
    ¬ (doubleBroomGraph m k₁).Adj (.inl i) (.inl j) := by
  simp only [doubleBroomGraph, SimpleGraph.comap_adj, doubleBroomEquiv, Equiv.coe_fn_mk]
  split_ifs <;> simp

private lemma doubleBroomGraph_adj_inl_inr {m k₁ : ℕ} (i : Fin (m + k₁)) (u : Fin 2) :
    (doubleBroomGraph m k₁).Adj (.inl i) (.inr u) ↔
      (u = 0 ∧ i.val < m) ∨ (u = 1 ∧ m ≤ i.val) := by
  fin_cases u <;>
    (simp only [doubleBroomGraph, SimpleGraph.comap_adj, doubleBroomEquiv, Equiv.coe_fn_mk];
      split_ifs <;> simp <;> omega)

private lemma doubleBroomGraph_adj_inr_inr {m k₁ : ℕ} (u v : Fin 2) :
    (doubleBroomGraph m k₁).Adj (.inr u) (.inr v) ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [doubleBroomGraph, doubleBroomEquiv]

private lemma ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  rw [← φ.image_neighborSet (v := v), Set.ncard_image_of_injective _ φ.injective]

private def doubleBroom (m k₁ : ℕ) (hm : 2 ≤ m) (hk₁ : 2 ≤ k₁) :
    TreeFeynmanGraph (m + k₁) 2 :=
  ⟨doubleBroomGraph m k₁, by
    let hiso := SimpleGraph.Iso.comap (doubleBroomEquiv m k₁) (SimpleGraph.doubleStar m k₁)
    rw [isSeriesReduced_def]
    refine ⟨hiso.isTree_iff.mpr (SimpleGraph.isTree_doubleStar m k₁), fun i ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [doubleBroomGraph]
      rw [ncard_neighborSet_iso hiso (.inl i), SimpleGraph.ncard_neighborSet]
      by_cases hi : i.val < m
      · have hmap : hiso (.inl i) = .inl (some ⟨i.val, hi⟩) := by
          change doubleBroomEquiv m k₁ (.inl i) = _
          simp [doubleBroomEquiv, hi]
        rw [hmap]
        exact SimpleGraph.degree_doubleStar_inl_some m k₁ _
      · have hmap : hiso (.inl i) = .inr (some ⟨i.val - m, by omega⟩) := by
          change doubleBroomEquiv m k₁ (.inl i) = _
          simp [doubleBroomEquiv, hi]
        rw [hmap]
        exact SimpleGraph.degree_doubleStar_inr_some m k₁ _
    · dsimp only [doubleBroomGraph]
      rw [ncard_neighborSet_iso hiso (.inr u), SimpleGraph.ncard_neighborSet]
      fin_cases u
      · change 3 ≤ (SimpleGraph.doubleStar m k₁).degree (.inl none)
        rw [SimpleGraph.degree_doubleStar_inl_none]; omega
      · change 3 ≤ (SimpleGraph.doubleStar m k₁).degree (.inr none)
        rw [SimpleGraph.degree_doubleStar_inr_none]; omega⟩

/-- The 4-point s-channel tree diagram (`TreeFeynmanGraph 4 2`) of Fig. 2 & Fig. 5
(`counting.tex:239, 493-560`). -/
def cubicPair4 : TreeFeynmanGraph 4 2 := doubleBroom 2 2 (by decide) (by decide)

private lemma glueVertVal_star3 (x : Fin 4 ⊕ Fin 2) :
    glueVertVal 3 1 2 3 1 0 x =
      match x with
      | .inl 0 => .inl (.inl 0) | .inl 1 => .inl (.inl 1)
      | .inl 2 => .inr (.inl 1) | .inl 3 => .inr (.inl 2)
      | .inr 0 => .inl (.inr 0) | .inr 1 => .inr (.inr 0) := by
  rcases x with i | u
  · rw [@glueVertVal_inl 3 1 2 3 1 0 i]; fin_cases i <;> decide
  · rw [@glueVertVal_inr 3 1 2 3 1 0 u]; fin_cases u <;> decide

/-- Fig. 5 concrete gluing (`counting.tex:493-560`): gluing two 3-point stars (`star3`) along
leaves `2` and `0` produces a `4`-point `2`-cubic-vertex diagram isomorphic to `cubicPair4`. -/
noncomputable def glueStar3Star3IsoCubicPair4 :
    (glueTreeFeynmanGraph star3 2 star3 0 (by decide) (by decide)).1 ≃g cubicPair4.1 where
  toEquiv := Equiv.refl _
  map_rel_iff' {x y} := by
    rw [glueTreeFeynmanGraph_adj_iff, glueVertVal_star3, glueVertVal_star3]
    simp only [Equiv.refl_apply, star3_leafAnchor]
    rcases x with i | u <;> rcases y with j | v
    · simp only [show (cubicPair4.1).Adj (.inl i) (.inl j) ↔ False from
        iff_false_intro (doubleBroomGraph_adj_inl_inl i j), false_iff]
      fin_cases i <;> fin_cases j <;> simp [star3_adj_iff]
    · change (doubleBroomGraph 2 2).Adj (.inl i) (.inr v) ↔ _
      rw [doubleBroomGraph_adj_inl_inr]
      fin_cases i <;> fin_cases v <;> simp [star3_adj_iff]
    · change (doubleBroomGraph 2 2).Adj (.inr u) (.inl j) ↔ _
      rw [SimpleGraph.adj_comm, doubleBroomGraph_adj_inl_inr]
      fin_cases u <;> fin_cases j <;> simp [star3_adj_iff]
    · change (doubleBroomGraph 2 2).Adj (.inr u) (.inr v) ↔ _
      rw [doubleBroomGraph_adj_inr_inr]
      fin_cases u <;> fin_cases v <;> simp

private lemma pair_aut_eq {α β : Type*} [DecidableEq β]
    {f : α → β} (hinj : Function.Injective f) {x₀ x₁ : α} (hx : x₀ ≠ x₁)
    {y₀ y₁ : β} (hy : y₀ ≠ y₁) (h₀ : f x₀ = y₀ ∨ f x₀ = y₁) (h₁ : f x₁ = y₀ ∨ f x₁ = y₁) :
    let b := decide (f x₀ = y₁)
    f x₀ = (if b then y₁ else y₀) ∧ f x₁ = (if b then y₀ else y₁) := by
  intro b; have hne : f x₁ ≠ f x₀ := fun h ↦ hx (hinj h.symm)
  rcases h₀ with ha | ha <;> rcases h₁ with hb | hb
  · exact absurd (hb.trans ha.symm) hne
  · simp only [b, decide_eq_false (ha ▸ hy), Bool.false_eq_true, ↓reduceIte]; exact ⟨ha, hb⟩
  · simp only [b, decide_eq_true ha, ↓reduceIte]; exact ⟨ha, hb⟩
  · exact absurd (hb.trans ha.symm) hne

private lemma pair_aut_inl {α γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {f : α → γ ⊕ δ} (hinj : Function.Injective f) {x₀ x₁ : α} (hx : x₀ ≠ x₁)
    {y₀ y₁ : γ} (hy : y₀ ≠ y₁) (h₀ : f x₀ = .inl y₀ ∨ f x₀ = .inl y₁)
    (h₁ : f x₁ = .inl y₀ ∨ f x₁ = .inl y₁) :
    let b := decide (f x₀ = .inl y₁)
    f x₀ = .inl (if b then y₁ else y₀) ∧ f x₁ = .inl (if b then y₀ else y₁) := by
  simpa [apply_ite Sum.inl] using pair_aut_eq hinj hx (Sum.inl_injective.ne hy) h₀ h₁

private def cubicAdjBool : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2 → Bool
  | .inl i, .inr u | .inr u, .inl i => (u == 0 && i.val < 2) || (u == 1 && 2 ≤ i.val)
  | .inr u, .inr v => u != v
  | .inl _, .inl _ => false

private lemma cubicPair4_adj_iff (x y : Fin 4 ⊕ Fin 2) :
    cubicPair4.1.Adj x y ↔ cubicAdjBool x y = true := by
  change (doubleBroomGraph 2 2).Adj x y ↔ _
  rcases x with i | u <;> rcases y with j | v
  · exact iff_of_false (doubleBroomGraph_adj_inl_inl (m := 2) (k₁ := 2) i j)
      (by simp [cubicAdjBool])
  · rw [doubleBroomGraph_adj_inl_inr]; fin_cases v <;> fin_cases i <;> decide
  · rw [SimpleGraph.adj_comm, doubleBroomGraph_adj_inl_inr]
    fin_cases u <;> fin_cases j <;> decide
  · rw [doubleBroomGraph_adj_inr_inr]; fin_cases u <;> fin_cases v <;> decide

private def cubicPair4Map (b₀ b₁ b₂ : Bool) : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2
  | .inr 0 => .inr (if b₀ then 1 else 0) | .inr 1 => .inr (if b₀ then 0 else 1)
  | .inl 0 => .inl (if b₀ then (if b₁ then 2 else 3) else (if b₁ then 1 else 0))
  | .inl 1 => .inl (if b₀ then (if b₁ then 3 else 2) else (if b₁ then 0 else 1))
  | .inl 2 => .inl (if b₀ then (if b₂ then 0 else 1) else (if b₂ then 3 else 2))
  | .inl 3 => .inl (if b₀ then (if b₂ then 1 else 0) else (if b₂ then 2 else 3))

private def cubicPair4FromBool (b₀ b₁ b₂ : Bool) : cubicPair4.1 ≃g cubicPair4.1 where
  toFun := cubicPair4Map b₀ b₁ b₂
  invFun := cubicPair4Map b₀ (if b₀ then b₂ else b₁) (if b₀ then b₁ else b₂)
  left_inv := fun x ↦ by revert b₀ b₁ b₂ x; decide
  right_inv := fun x ↦ by revert b₀ b₁ b₂ x; decide
  map_rel_iff' {x y} := by
    change cubicPair4.1.Adj (cubicPair4Map b₀ b₁ b₂ x) (cubicPair4Map b₀ b₁ b₂ y) ↔
      cubicPair4.1.Adj x y
    rw [cubicPair4_adj_iff, cubicPair4_adj_iff]; revert b₀ b₁ b₂ x y; decide

private lemma cubicPair4_leaf_or (φ : cubicPair4.1 ≃g cubicPair4.1)
    {u v : Fin 2} (hv : φ (.inr u) = .inr v)
    {i : Fin 4} (hadj : cubicPair4.1.Adj (.inl i) (.inr u)) :
    (v = 0 → φ (.inl i) = .inl 0 ∨ φ (.inl i) = .inl 1) ∧
      (v = 1 → φ (.inl i) = .inl 2 ∨ φ (.inl i) = .inl 3) := by
  obtain ⟨j, hj⟩ := cubicPair4.iso_maps_inl cubicPair4 φ i
  have hm := φ.map_adj_iff.mpr hadj; rw [hj, hv, cubicPair4_adj_iff] at hm
  have := j.isLt; constructor <;> rintro rfl <;> simp [cubicAdjBool] at hm <;>
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h <;>
    first
      | omega
      | exact Or.inl (hj.trans (congrArg Sum.inl (Fin.ext h)))
      | exact Or.inr (hj.trans (congrArg Sum.inl (Fin.ext h)))

private lemma cubicPair4_aut_eq_fromBool (φ : cubicPair4.1 ≃g cubicPair4.1) :
    let b₀ := decide (φ (.inr 0) = .inr 1)
    let b₁ := decide (φ (.inl 0) = if b₀ then .inl 2 else .inl 1)
    let b₂ := decide (φ (.inl 2) = if b₀ then .inl 0 else .inl 3)
    φ = cubicPair4FromBool b₀ b₁ b₂ := by
  intro b₀ b₁ b₂
  have hinr_or : ∀ u : Fin 2, φ (.inr u) = .inr 0 ∨ φ (.inr u) = .inr 1 := fun u ↦ by
    obtain ⟨v, hv⟩ := cubicPair4.iso_maps_inr cubicPair4 φ u; fin_cases v <;> simp [hv]
  have hpair := pair_aut_eq φ.injective (by decide : (.inr 0 : Fin 4 ⊕ Fin 2) ≠ .inr 1)
    (by decide) (hinr_or 0) (hinr_or 1)
  change (φ (.inr 0) = if b₀ then .inr 1 else .inr 0) ∧
    (φ (.inr 1) = if b₀ then .inr 0 else .inr 1) at hpair
  ext x; change _ = cubicPair4FromBool b₀ b₁ b₂ x
  cases hb0 : b₀ <;> rw [hb0] at hpair
  · have hb1 : decide (φ (.inl 0) = .inl 1) = b₁ := by simp [b₁, hb0]
    have hb2 : decide (φ (.inl 2) = .inl 3) = b₂ := by simp [b₂, hb0]
    have h01 := pair_aut_inl φ.injective (by decide : (.inl 0 : Fin 4 ⊕ Fin 2) ≠ .inl 1)
      (by decide)
      ((cubicPair4_leaf_or φ hpair.1 ((cubicPair4_adj_iff (.inl 0) (.inr 0)).mpr rfl)).1 rfl)
      ((cubicPair4_leaf_or φ hpair.1 ((cubicPair4_adj_iff (.inl 1) (.inr 0)).mpr rfl)).1 rfl)
    have h23 := pair_aut_inl φ.injective (by decide : (.inl 2 : Fin 4 ⊕ Fin 2) ≠ .inl 3)
      (by decide)
      ((cubicPair4_leaf_or φ hpair.2 ((cubicPair4_adj_iff (.inl 2) (.inr 1)).mpr rfl)).2 rfl)
      ((cubicPair4_leaf_or φ hpair.2 ((cubicPair4_adj_iff (.inl 3) (.inr 1)).mpr rfl)).2 rfl)
    rw [hb1] at h01; rw [hb2] at h23
    rcases x with i | u
    · fin_cases i
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h01.1
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h01.2
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h23.1
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h23.2
    · fin_cases u <;> simp [cubicPair4FromBool, cubicPair4Map, hpair.1, hpair.2]
  · have hb1 : decide (φ (.inl 0) = .inl 2) = b₁ := by simp [b₁, hb0]
    have hb2 : decide (φ (.inl 2) = .inl 0) = b₂ := by simp [b₂, hb0]
    have h01 := pair_aut_inl φ.injective (by decide : (.inl 0 : Fin 4 ⊕ Fin 2) ≠ .inl 1)
      (by decide)
      ((cubicPair4_leaf_or φ hpair.1 ((cubicPair4_adj_iff (.inl 0) (.inr 0)).mpr rfl)).2 rfl).symm
      ((cubicPair4_leaf_or φ hpair.1 ((cubicPair4_adj_iff (.inl 1) (.inr 0)).mpr rfl)).2 rfl).symm
    have h23 := pair_aut_inl φ.injective (by decide : (.inl 2 : Fin 4 ⊕ Fin 2) ≠ .inl 3)
      (by decide)
      ((cubicPair4_leaf_or φ hpair.2 ((cubicPair4_adj_iff (.inl 2) (.inr 1)).mpr rfl)).1 rfl).symm
      ((cubicPair4_leaf_or φ hpair.2 ((cubicPair4_adj_iff (.inl 3) (.inr 1)).mpr rfl)).1 rfl).symm
    rw [hb1] at h01; rw [hb2] at h23
    rcases x with i | u
    · fin_cases i
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h01.1
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h01.2
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h23.1
      · simpa [cubicPair4FromBool, cubicPair4Map, hb0] using h23.2
    · fin_cases u <;> simp [cubicPair4FromBool, cubicPair4Map, hpair.1, hpair.2]

/-- Explicit equivalence `(cubicPair4.1 ≃g cubicPair4.1) ≃ Bool × Bool × Bool`. -/
noncomputable def cubicPair4AutEquiv :
    (cubicPair4.1 ≃g cubicPair4.1) ≃ Bool × Bool × Bool where
  toFun φ :=
    let b₀ := decide (φ (.inr 0) = .inr 1)
    (b₀, decide (φ (.inl 0) = if b₀ then .inl 2 else .inl 1),
      decide (φ (.inl 2) = if b₀ then .inl 0 else .inl 3))
  invFun s := cubicPair4FromBool s.1 s.2.1 s.2.2
  left_inv φ := (cubicPair4_aut_eq_fromBool φ).symm
  right_inv | ⟨b₀, b₁, b₂⟩ => by cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- `|Aut(cubicPair4)| = 8` and `4! / |Aut(cubicPair4)| = 3` (`counting.tex:239`). -/
theorem card_aut_cubicPair4 :
    Fintype.card (cubicPair4.1 ≃g cubicPair4.1) = 8 ∧
      Nat.factorial 4 / Fintype.card (cubicPair4.1 ≃g cubicPair4.1) = 3 := by
  have hcard : Fintype.card (cubicPair4.1 ≃g cubicPair4.1) = 8 := by
    rw [Fintype.card_congr cubicPair4AutEquiv]; decide
  exact ⟨hcard, by rw [hcard]; decide⟩

/-- The `5 + 3` 6-point tree diagram of Fig. 3 (`TreeFeynmanGraph 6 2`, `counting.tex:340-401`).
-/
def star53 : TreeFeynmanGraph 6 2 := doubleBroom 4 2 (by decide) (by decide)

/-- The `4 + 4` 6-point tree diagram of Fig. 3 (`TreeFeynmanGraph 6 2`, `counting.tex:340-401`).
-/
def star44 : TreeFeynmanGraph 6 2 := doubleBroom 3 3 (by decide) (by decide)

/-- Fig. 3 non-isomorphism (`counting.tex:340-401`): the `5+3` and `4+4` 6-point diagrams are not
isomorphic. -/
theorem isEmpty_iso_star53_star44 : IsEmpty (star53.1 ≃g star44.1) := by
  refine ⟨fun φ ↦ ?_⟩; classical
  have h5 : (star53.1.neighborSet (.inr 0)).ncard = 5 := by
    let heq := SimpleGraph.Iso.comap (doubleBroomEquiv 4 2) (SimpleGraph.doubleStar 4 2)
    change ((doubleBroomGraph 4 2).neighborSet (.inr 0)).ncard = 5
    dsimp only [doubleBroomGraph]
    rw [ncard_neighborSet_iso heq (.inr 0), SimpleGraph.ncard_neighborSet]
    exact SimpleGraph.degree_doubleStar_inl_none 4 2
  have hdeg : (star44.1.neighborSet (φ (.inr 0))).ncard = 5 := by
    rw [← ncard_neighborSet_iso φ (.inr 0), h5]
  rcases h : φ (.inr 0) with j | v
  · rw [h, SimpleGraph.ncard_neighborSet, star44.degree_inl] at hdeg; omega
  · let heq := SimpleGraph.Iso.comap (doubleBroomEquiv 3 3) (SimpleGraph.doubleStar 3 3)
    have hvn := ncard_neighborSet_iso heq (.inr v)
    rw [h] at hdeg
    change ((doubleBroomGraph 3 3).neighborSet (.inr v)).ncard = 5 at hdeg
    dsimp only [doubleBroomGraph] at hdeg
    rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet] at hvn
    rw [SimpleGraph.ncard_neighborSet] at hdeg
    rw [hvn] at hdeg
    rcases v with ⟨_ | _ | k, hv⟩
    · rw [show heq (.inr ⟨0, hv⟩) = .inl none from rfl,
        SimpleGraph.degree_doubleStar_inl_none] at hdeg; omega
    · rw [show heq (.inr ⟨1, hv⟩) = .inr none from rfl,
        SimpleGraph.degree_doubleStar_inr_none] at hdeg; omega
    · omega

private lemma isTree_of_connected_of_sum_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hsum : ∑ v : V, G.degree v = 2 * (Fintype.card V - 1)) : G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  have hhand := G.sum_degrees_eq_twice_card_edges; rw [hsum] at hhand
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := by omega
  simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] using hedge

private def swapFin2 (b : Bool) (t : Fin 2) : Fin 2 := if b then 1 - t else t
private lemma swapFin2_involutive (b : Bool) (t : Fin 2) : swapFin2 b (swapFin2 b t) = t := by
  cases b <;> fin_cases t <;> rfl

private def snowBranch (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩
private def snowBit (i : Fin 6) : Fin 2 := ⟨i.val % 2, by omega⟩
private def snowLeaf (b : Fin 3) (t : Fin 2) : Fin 6 := ⟨2 * b.val + t.val, by omega⟩

private lemma snowBranch_snowLeaf (b : Fin 3) (t : Fin 2) : snowBranch (snowLeaf b t) = b :=
  Fin.ext (by simp [snowBranch, snowLeaf]; omega)
private lemma snowBit_snowLeaf (b : Fin 3) (t : Fin 2) : snowBit (snowLeaf b t) = t :=
  Fin.ext (by simp [snowBit, snowLeaf]; omega)
private lemma snowLeaf_eta (i : Fin 6) : snowLeaf (snowBranch i) (snowBit i) = i :=
  Fin.ext (by simp [snowLeaf, snowBranch, snowBit]; omega)

private def snowflakeAdj : Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4 → Prop
  | .inl i, .inr u | .inr u, .inl i => u.val = (snowBranch i).val + 1
  | .inr u, .inr v => (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)
  | .inl _, .inl _ => False

private def snowflakeGraph : SimpleGraph (Fin 6 ⊕ Fin 4) where
  Adj := snowflakeAdj
  symm := ⟨fun x y h ↦ by
    rcases x with i | u <;> rcases y with j | v <;> simp_all [snowflakeAdj]; tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | u
    · exact h
    · rcases h with ⟨rfl, hn⟩ | ⟨hn, rfl⟩ <;> exact hn rfl⟩

private lemma snowflakeAdj_comm (x y : Fin 6 ⊕ Fin 4) : snowflakeAdj x y ↔ snowflakeAdj y x :=
  snowflakeGraph.adj_comm x y

@[instance_reducible]
private local instance instDecidableRelSnowflakeGraphAdj : DecidableRel snowflakeGraph.Adj
  | .inl i, .inr u | .inr u, .inl i =>
      inferInstanceAs (Decidable (u.val = (snowBranch i).val + 1))
  | .inr u, .inr v => inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)

private lemma snowflakeGraph_isTree : snowflakeGraph.IsTree := by
  have hreach : ∀ x : Fin 6 ⊕ Fin 4, snowflakeGraph.Reachable x (.inr 0) := by
    rintro (i | u)
    · have h1 : snowflakeGraph.Adj (.inl i) (.inr ⟨(snowBranch i).val + 1, by omega⟩) := rfl
      have h2 : snowflakeGraph.Adj (.inr ⟨(snowBranch i).val + 1, by omega⟩) (.inr 0) :=
        Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, rfl⟩
      exact h1.reachable.trans h2.reachable
    · by_cases hu : u = 0
      · subst hu; exact Reachable.refl _
      · exact Adj.reachable (Or.inr ⟨hu, rfl⟩)
  exact isTree_of_connected_of_sum_deg ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩ (by decide)

/-- The 6-point 4-cubic-vertex snowflake diagram (`TreeFeynmanGraph 6 4`, Fig. 7 left,
`counting.tex:821-854, 944`), with central internal vertex `.inr 0` joined to `.inr 1, .inr 2,
.inr 3`, each holding two leaves. -/
def snowflake6 : TreeFeynmanGraph 6 4 :=
  ⟨snowflakeGraph, by
    rw [isSeriesReduced_iff]; refine ⟨snowflakeGraph_isTree, fun i ↦ ?_, fun u ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases u <;> decide⟩

private lemma snowflake6_adj_iff (x y : Fin 6 ⊕ Fin 4) :
    snowflake6.1.Adj x y ↔ snowflakeAdj x y := Iff.rfl

private lemma snowflake6_internalNeighborCount (w : Fin 6 ⊕ Fin 4) :
    snowflake6.internalNeighborCount w =
      (Finset.univ.filter fun u : Fin 4 ↦ snowflakeGraph.Adj w (.inr u)).card :=
  @TreeFeynmanGraph.internalNeighborCount_eq 6 4 snowflake6 instDecidableRelSnowflakeGraphAdj w

private def caterpillarBranch (i : Fin 6) : Fin 4 :=
  match i with | 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 | 5 => 3

private def caterpillarAdj : Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4 → Prop
  | .inl i, .inr u | .inr u, .inl i => u = caterpillarBranch i
  | .inr u, .inr v => u.val + 1 = v.val ∨ v.val + 1 = u.val
  | .inl _, .inl _ => False

private def caterpillarGraph : SimpleGraph (Fin 6 ⊕ Fin 4) where
  Adj := caterpillarAdj
  symm := ⟨fun x y h ↦ by
    rcases x with i | u <;> rcases y with j | v <;> [exact h; exact h; exact h; exact h.symm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | u
    · exact h
    · simp only [caterpillarAdj] at h; omega⟩

@[instance_reducible]
private local instance instDecidableRelCaterpillarGraphAdj : DecidableRel caterpillarGraph.Adj
  | .inl i, .inr u | .inr u, .inl i => inferInstanceAs (Decidable (u = caterpillarBranch i))
  | .inr u, .inr v => inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)

private lemma caterpillarGraph_isTree : caterpillarGraph.IsTree := by
  have h10 : caterpillarGraph.Reachable (.inr 1) (.inr 0) := Adj.reachable (Or.inr rfl)
  have h21 : caterpillarGraph.Reachable (.inr 2) (.inr 1) := Adj.reachable (Or.inr rfl)
  have h32 : caterpillarGraph.Reachable (.inr 3) (.inr 2) := Adj.reachable (Or.inr rfl)
  have hreach_inr : ∀ u : Fin 4, caterpillarGraph.Reachable (.inr u) (.inr 0) := fun u ↦ by
    fin_cases u <;>
      [exact Reachable.refl _; exact h10; exact h21.trans h10; exact h32.trans (h21.trans h10)]
  have hreach : ∀ x : Fin 6 ⊕ Fin 4, caterpillarGraph.Reachable x (.inr 0) := fun
    | .inl i => (Adj.reachable (rfl : caterpillarGraph.Adj (.inl i)
        (.inr (caterpillarBranch i)))).trans (hreach_inr _)
    | .inr u => hreach_inr u
  exact isTree_of_connected_of_sum_deg ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩ (by decide)

/-- The 6-point 4-cubic-vertex caterpillar diagram (`TreeFeynmanGraph 6 4`, Fig. 7 right,
`counting.tex:856-890, 944`), with internal path `0 - 1 - 2 - 3` holding `2, 1, 1, 2` leaves. -/
def caterpillar6 : TreeFeynmanGraph 6 4 :=
  ⟨caterpillarGraph, by
    rw [isSeriesReduced_iff]; refine ⟨caterpillarGraph_isTree, fun i ↦ ?_, fun u ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases u <;> decide⟩

private lemma caterpillar6_adj_iff (x y : Fin 6 ⊕ Fin 4) :
    caterpillar6.1.Adj x y ↔ caterpillarAdj x y := Iff.rfl

private lemma caterpillar6_internalNeighborCount (w : Fin 6 ⊕ Fin 4) :
    caterpillar6.internalNeighborCount w =
      (Finset.univ.filter fun u : Fin 4 ↦ caterpillarGraph.Adj w (.inr u)).card :=
  @TreeFeynmanGraph.internalNeighborCount_eq 6 4 caterpillar6
    instDecidableRelCaterpillarGraphAdj w

/-- Fig. 7 non-isomorphism (`counting.tex:894`): `snowflake6` and `caterpillar6` are not
isomorphic, because the center `.inr 0` of `snowflake6` has `3` internal neighbors whereas every
vertex of `caterpillar6` has at most `2` internal neighbors. -/
theorem isEmpty_iso_snowflake6_caterpillar6 : IsEmpty (snowflake6.1 ≃g caterpillar6.1) := by
  refine ⟨fun φ ↦ ?_⟩
  have hsnow : snowflake6.internalNeighborCount (.inr 0) = 3 := by
    rw [snowflake6_internalNeighborCount]; decide
  have hcat : ∀ w : Fin 6 ⊕ Fin 4, caterpillar6.internalNeighborCount w ≤ 2 := fun w ↦ by
    rw [caterpillar6_internalNeighborCount]; revert w; decide
  have heq := TreeFeynmanGraph.iso_internalNeighborCount_eq snowflake6 caterpillar6 φ (.inr 0)
  have hle := hcat (φ (.inr 0)); omega

private def permFin4 (σ : Equiv.Perm (Fin 3)) : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => ⟨(σ ⟨k, by omega⟩).val + 1, by omega⟩

private lemma permFin4_symm_apply (σ : Equiv.Perm (Fin 3)) (u : Fin 4) :
    permFin4 σ.symm (permFin4 σ u) = u := by
  rcases u with ⟨_ | k, hk⟩ <;> [rfl; exact Fin.ext (by simp [permFin4])]

private lemma permFin4_eq_zero (σ : Equiv.Perm (Fin 3)) (u : Fin 4) :
    permFin4 σ u = 0 ↔ u = 0 := by
  rcases u with ⟨_ | k, hk⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only [permFin4] at hv; omega,
      fun h ↦ by cases h⟩

private def snowflakeMap (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → Bool) :
    Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4
  | .inr u => .inr (permFin4 σ u)
  | .inl i => .inl (snowLeaf (σ (snowBranch i)) (swapFin2 (τ (snowBranch i)) (snowBit i)))

private lemma snowflakeMap_adj_inl_inr (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → Bool)
    (i : Fin 6) (v : Fin 4) :
    snowflakeAdj (snowflakeMap σ τ (.inl i)) (snowflakeMap σ τ (.inr v)) ↔
      snowflakeAdj (.inl i) (.inr v) := by
  rcases v with ⟨_ | k, hv⟩
  · simp [snowflakeMap, permFin4, snowflakeAdj]
  · simp only [snowflakeMap, permFin4, snowflakeAdj, snowBranch_snowLeaf]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hinj := congrArg Fin.val (σ.injective (Fin.ext (by omega :
        (σ ⟨k, by omega⟩).val = (σ (snowBranch i)).val)))
      dsimp only at hinj ⊢; omega
    · rw [show (⟨k, by omega⟩ : Fin 3) = snowBranch i from
        Fin.ext (by dsimp only at h ⊢; omega)]

private def snowflakeFromPair (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :
    snowflake6.1 ≃g snowflake6.1 where
  toFun := snowflakeMap p.1 p.2
  invFun := snowflakeMap p.1.symm (fun b ↦ p.2 (p.1.symm b))
  left_inv
    | .inl i => by
      dsimp only [snowflakeMap]
      rw [snowBranch_snowLeaf, snowBit_snowLeaf, p.1.symm_apply_apply, swapFin2_involutive,
        snowLeaf_eta]
    | .inr u => congrArg Sum.inr (permFin4_symm_apply p.1 u)
  right_inv
    | .inl i => by
      dsimp only [snowflakeMap]
      rw [snowBranch_snowLeaf, snowBit_snowLeaf, p.1.apply_symm_apply, swapFin2_involutive,
        snowLeaf_eta]
    | .inr u => congrArg Sum.inr (permFin4_symm_apply p.1.symm u)
  map_rel_iff' {x y} := by
    change snowflakeAdj (snowflakeMap p.1 p.2 x) (snowflakeMap p.1 p.2 y) ↔ snowflakeAdj x y
    rcases x with i | u <;> rcases y with j | v
    · exact Iff.rfl
    · exact snowflakeMap_adj_inl_inr p.1 p.2 i v
    · exact (snowflakeAdj_comm _ _).trans <|
        (snowflakeMap_adj_inl_inr p.1 p.2 j u).trans (snowflakeAdj_comm _ _)
    · simp only [snowflakeMap, snowflakeAdj, ne_eq, permFin4_eq_zero]

private lemma snowflake6_aut_fix_zero (φ : snowflake6.1 ≃g snowflake6.1) :
    φ (.inr 0) = .inr 0 := by
  have heq := TreeFeynmanGraph.iso_internalNeighborCount_eq snowflake6 snowflake6 φ (.inr 0)
  have h0 : snowflake6.internalNeighborCount (.inr 0) = 3 := by
    rw [snowflake6_internalNeighborCount]; decide
  have hother : ∀ w : Fin 6 ⊕ Fin 4, w ≠ .inr 0 → snowflake6.internalNeighborCount w ≤ 1 :=
    fun w hw ↦ by rw [snowflake6_internalNeighborCount]; revert w hw; decide
  by_contra hne; have := hother (φ (.inr 0)) hne; omega

private noncomputable def snowflakeBranchFun (φ : snowflake6.1 ≃g snowflake6.1) (b : Fin 3) :
    Fin 3 :=
  ⟨(snowflake6.iso_maps_inr snowflake6 φ ⟨b.val + 1, by omega⟩).choose.val - 1, by omega⟩

private lemma snowflakeBranchFun_spec (φ : snowflake6.1 ≃g snowflake6.1) (b : Fin 3) :
    φ (.inr ⟨b.val + 1, by omega⟩) = .inr ⟨(snowflakeBranchFun φ b).val + 1, by omega⟩ := by
  have hspec := (snowflake6.iso_maps_inr snowflake6 φ ⟨b.val + 1, by omega⟩).choose_spec
  set v := (snowflake6.iso_maps_inr snowflake6 φ ⟨b.val + 1, by omega⟩).choose
  have hne : v ≠ 0 := fun hv ↦ by
    rw [hv] at hspec
    have h0 := congrArg Fin.val (Sum.inr.inj (φ.injective (hspec.trans
      (snowflake6_aut_fix_zero φ).symm)))
    dsimp only at h0; omega
  rw [hspec]; congr 1; exact Fin.ext (by simp only [snowflakeBranchFun]; omega)

private lemma snowflakeBranchFun_inv (φ : snowflake6.1 ≃g snowflake6.1) (b : Fin 3) :
    snowflakeBranchFun φ.symm (snowflakeBranchFun φ b) = b := by
  have h2 := snowflakeBranchFun_spec φ.symm (snowflakeBranchFun φ b)
  rw [← snowflakeBranchFun_spec φ b, φ.symm_apply_apply] at h2
  exact Fin.ext (by have := congrArg Fin.val (Sum.inr.inj h2); dsimp only at this; omega)

private lemma swapFin2_eq_of_ne {t t0 tj : Fin 2} (ht0 : t.val = 0 → tj = t0)
    (ht1 : t.val = 1 → tj ≠ t0) : swapFin2 (decide (t0 = 1)) t = tj := by
  fin_cases t <;> fin_cases t0 <;> fin_cases tj <;> simp_all [swapFin2]

/-- Explicit equivalence
`(snowflake6.1 ≃g snowflake6.1) ≃ Equiv.Perm (Fin 3) × (Fin 3 → Bool)`. -/
noncomputable def snowflake6AutEquiv :
    (snowflake6.1 ≃g snowflake6.1) ≃ Equiv.Perm (Fin 3) × (Fin 3 → Bool) where
  toFun φ :=
    ( { toFun := snowflakeBranchFun φ, invFun := snowflakeBranchFun φ.symm
        left_inv := snowflakeBranchFun_inv φ, right_inv := snowflakeBranchFun_inv φ.symm },
      fun b ↦ decide (snowBit (snowflake6.iso_maps_inl snowflake6 φ (snowLeaf b 0)).choose = 1) )
  invFun := snowflakeFromPair
  left_inv φ := by
    ext x
    have hsb : ∀ i : Fin 6, snowBranch (snowflake6.iso_maps_inl snowflake6 φ i).choose =
        snowflakeBranchFun φ (snowBranch i) := fun i ↦ by
      have hm := φ.map_adj_iff.mpr ((snowflake6_adj_iff (.inl i)
        (.inr ⟨(snowBranch i).val + 1, by omega⟩)).mpr rfl)
      rw [(snowflake6.iso_maps_inl snowflake6 φ i).choose_spec, snowflakeBranchFun_spec,
        snowflake6_adj_iff] at hm
      change (snowflakeBranchFun φ (snowBranch i)).val + 1 = _ at hm; exact Fin.ext (by omega)
    rcases x with i | u
    · change snowflakeMap _ _ (.inl i) = φ (.inl i)
      rw [(snowflake6.iso_maps_inl snowflake6 φ i).choose_spec]
      dsimp only [snowflakeMap]
      set b := snowBranch i
      set ji := (snowflake6.iso_maps_inl snowflake6 φ i).choose
      set j0 := (snowflake6.iso_maps_inl snowflake6 φ (snowLeaf b 0)).choose
      change Sum.inl (snowLeaf (snowflakeBranchFun φ b) _) = Sum.inl ji
      rw [← hsb i]; congr 1; conv_rhs => rw [← snowLeaf_eta ji]
      congr 1; apply swapFin2_eq_of_ne
      · intro ht0
        have hi0 : i = snowLeaf b 0 := by rw [← snowLeaf_eta i]; congr 1; exact Fin.ext ht0
        rw [show ji = j0 from by simp only [ji, j0, hi0]]
      · intro ht1 hne
        have hi1 : i = snowLeaf b 1 := by rw [← snowLeaf_eta i]; congr 1; exact Fin.ext ht1
        have hs0 : snowBranch j0 = snowflakeBranchFun φ b := by
          simpa [snowBranch_snowLeaf] using hsb (snowLeaf b 0)
        have hji_eq : ji = j0 := by rw [← snowLeaf_eta ji, ← snowLeaf_eta j0, hsb i, hs0, hne]
        have hinv := φ.injective ((snowflake6.iso_maps_inl snowflake6 φ i).choose_spec.trans
          ((congrArg Sum.inl hji_eq).trans
            (snowflake6.iso_maps_inl snowflake6 φ (snowLeaf b 0)).choose_spec.symm))
        have hv := congrArg Fin.val (Sum.inl.inj hinv); rw [hi1] at hv; simp [snowLeaf] at hv
    · rcases u with ⟨_ | k, hk⟩
      · exact (snowflake6_aut_fix_zero φ).symm
      · exact (snowflakeBranchFun_spec φ ⟨k, by omega⟩).symm
  right_inv := fun ⟨σ, τ⟩ ↦ Prod.ext
    (Equiv.ext fun b ↦ by
      dsimp only
      have hspec := snowflakeBranchFun_spec (snowflakeFromPair (σ, τ)) b
      change Sum.inr ⟨(σ b).val + 1, _⟩ =
        (Sum.inr ⟨(snowflakeBranchFun (snowflakeFromPair (σ, τ)) b).val + 1, _⟩ :
          Fin 6 ⊕ Fin 4) at hspec
      change snowflakeBranchFun (snowflakeFromPair (σ, τ)) b = σ b
      exact Fin.ext (by have hv := congrArg Fin.val (Sum.inr.inj hspec); dsimp only at hv; omega))
    (funext fun b ↦ by
      dsimp only
      have hspec := (snowflake6.iso_maps_inl snowflake6 (snowflakeFromPair (σ, τ))
        (snowLeaf b 0)).choose_spec
      change Sum.inl (snowLeaf (σ (snowBranch (snowLeaf b 0))) _) =
        (Sum.inl _ : Fin 6 ⊕ Fin 4) at hspec
      rw [← Sum.inl.inj hspec, snowBit_snowLeaf, snowBit_snowLeaf, snowBranch_snowLeaf]
      cases htb : τ b <;> simp [swapFin2, htb])

/-- `|Aut(snowflake6)| = 48` and `6! / |Aut(snowflake6)| = 15` (`counting.tex:821-854, 944`). -/
theorem card_aut_snowflake6 :
    Fintype.card (snowflake6.1 ≃g snowflake6.1) = 48 ∧
      Nat.factorial 6 / Fintype.card (snowflake6.1 ≃g snowflake6.1) = 15 := by
  have hcard : Fintype.card (snowflake6.1 ≃g snowflake6.1) = 48 := by
    rw [Fintype.card_congr snowflake6AutEquiv, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_pi, Fintype.card_fin, Fintype.card_bool]; decide
  exact ⟨hcard, by rw [hcard]; decide⟩

private def catMap (b₀ b₁ b₂ : Bool) : Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4
  | .inr u => .inr (if b₀ then ⟨3 - u.val, by omega⟩ else u)
  | .inl i => .inl (match i with
    | 0 => if b₀ then (if b₁ then 4 else 5) else (if b₁ then 1 else 0)
    | 1 => if b₀ then (if b₁ then 5 else 4) else (if b₁ then 0 else 1)
    | 2 => if b₀ then 3 else 2 | 3 => if b₀ then 2 else 3
    | 4 => if b₀ then (if b₂ then 0 else 1) else (if b₂ then 5 else 4)
    | 5 => if b₀ then (if b₂ then 1 else 0) else (if b₂ then 4 else 5))

private lemma catMap_inv (b₀ b₁ b₂ : Bool) (x : Fin 6 ⊕ Fin 4) :
    catMap b₀ (if b₀ then b₂ else b₁) (if b₀ then b₁ else b₂) (catMap b₀ b₁ b₂ x) = x := by
  revert b₀ b₁ b₂ x; decide

private lemma catMap_adj (b₀ b₁ b₂ : Bool) (x y : Fin 6 ⊕ Fin 4) :
    caterpillarGraph.Adj (catMap b₀ b₁ b₂ x) (catMap b₀ b₁ b₂ y) ↔
      caterpillarGraph.Adj x y := by
  rcases x with i | u <;> rcases y with j | v
  · exact Iff.rfl
  · revert b₀ b₁ b₂ i v; decide
  · revert b₀ b₁ b₂ u j; decide
  · revert b₀ b₁ b₂ u v; decide

private def caterpillar6FromBool (b₀ b₁ b₂ : Bool) : caterpillar6.1 ≃g caterpillar6.1 where
  toFun := catMap b₀ b₁ b₂
  invFun := catMap b₀ (if b₀ then b₂ else b₁) (if b₀ then b₁ else b₂)
  left_inv := catMap_inv b₀ b₁ b₂
  right_inv := fun x ↦ by
    have h := catMap_inv b₀ (if b₀ then b₂ else b₁) (if b₀ then b₁ else b₂) x
    cases b₀ <;> simpa using h
  map_rel_iff' {x y} := catMap_adj b₀ b₁ b₂ x y

private lemma caterpillar6_internal_count (u : Fin 4) :
    caterpillar6.internalNeighborCount (.inr u) = if u = 1 ∨ u = 2 then 2 else 1 := by
  rw [caterpillar6_internalNeighborCount]; revert u; decide

private lemma cat_end_inr (φ : caterpillar6.1 ≃g caterpillar6.1) {u u₁ u₂ v₁ v₂ v₀ : Fin 4}
    (hadj : caterpillarGraph.Adj (.inr u) (.inr u₁)) (hne : u ≠ u₂)
    (h1 : φ (.inr u₁) = .inr v₁) (h2 : φ (.inr u₂) = .inr v₂)
    (huniq : ∀ v : Fin 4, caterpillarGraph.Adj (.inr v) (.inr v₁) → v ≠ v₂ → v = v₀) :
    φ (.inr u) = .inr v₀ := by
  obtain ⟨v, hv⟩ := caterpillar6.iso_maps_inr caterpillar6 φ u
  have hm := φ.map_adj_iff.mpr ((caterpillar6_adj_iff (.inr u) (.inr u₁)).mpr hadj)
  rw [hv, h1, caterpillar6_adj_iff] at hm
  have hne' : v ≠ v₂ := fun h ↦ hne (Sum.inr.inj (φ.injective (hv.trans (h ▸ h2.symm))))
  rw [hv, huniq v hm hne']

private lemma cat_leaf_or (φ : caterpillar6.1 ≃g caterpillar6.1) (i : Fin 6) {u' : Fin 4}
    (hu : φ (.inr (caterpillarBranch i)) = .inr u') (y₀ y₁ : Fin 6)
    (hp : ∀ j : Fin 6, caterpillarBranch j = u' → j = y₀ ∨ j = y₁) :
    φ (.inl i) = .inl y₀ ∨ φ (.inl i) = .inl y₁ := by
  obtain ⟨j, hj⟩ := caterpillar6.iso_maps_inl caterpillar6 φ i
  obtain ⟨v, hv⟩ := caterpillar6.iso_maps_inr caterpillar6 φ (caterpillarBranch i)
  have hm := φ.map_adj_iff.mpr
    ((caterpillar6_adj_iff (.inl i) (.inr (caterpillarBranch i))).mpr rfl)
  rw [hj, hv, caterpillar6_adj_iff] at hm; rw [hu] at hv
  exact (hp j (Sum.inr.inj hv.symm ▸ hm.symm)).imp
    (fun e ↦ hj.trans (congrArg Sum.inl e)) (fun e ↦ hj.trans (congrArg Sum.inl e))

private lemma caterpillar6_aut_eq_fromBool (φ : caterpillar6.1 ≃g caterpillar6.1) :
    let b₀ := decide (φ (.inr 1) = .inr 2)
    let b₁ := decide (φ (.inl 0) = if b₀ then .inl 4 else .inl 1)
    let b₂ := decide (φ (.inl 4) = if b₀ then .inl 0 else .inl 5)
    φ = caterpillar6FromBool b₀ b₁ b₂ := by
  intro b₀ b₁ b₂
  have hmid : ∀ u : Fin 4, u = 1 ∨ u = 2 → φ (.inr u) = .inr 1 ∨ φ (.inr u) = .inr 2 :=
    fun u hu ↦ by
      obtain ⟨v, hv⟩ := caterpillar6.iso_maps_inr caterpillar6 φ u
      have hc :=
        TreeFeynmanGraph.iso_internalNeighborCount_eq caterpillar6 caterpillar6 φ (.inr u)
      rw [caterpillar6_internal_count u, hv, caterpillar6_internal_count v] at hc
      simp only [hu, ↓reduceIte] at hc; fin_cases v <;> simp at hc <;> simp [hv]
  have hpair := pair_aut_eq φ.injective (by decide : (.inr 1 : Fin 6 ⊕ Fin 4) ≠ .inr 2)
    (by decide) (hmid 1 (Or.inl rfl)) (hmid 2 (Or.inr rfl))
  change (φ (.inr 1) = if b₀ then .inr 2 else .inr 1) ∧
    (φ (.inr 2) = if b₀ then .inr 1 else .inr 2) at hpair
  have h0123 : (b₀ = false → φ (.inr 0) = .inr 0 ∧ φ (.inr 1) = .inr 1 ∧
      φ (.inr 2) = .inr 2 ∧ φ (.inr 3) = .inr 3) ∧
      (b₀ = true → φ (.inr 0) = .inr 3 ∧ φ (.inr 1) = .inr 2 ∧
        φ (.inr 2) = .inr 1 ∧ φ (.inr 3) = .inr 0) := by
    constructor <;> intro hb <;> rw [hb] at hpair <;>
      exact ⟨cat_end_inr φ (Or.inl rfl) (by decide) hpair.1 hpair.2 (by decide), hpair.1,
        hpair.2, cat_end_inr φ (Or.inr rfl) (by decide) hpair.2 hpair.1 (by decide)⟩
  ext x; change _ = caterpillar6FromBool b₀ b₁ b₂ x
  rcases x with i | u
  · cases hb : b₀
    · obtain ⟨h0, h1, h2, h3⟩ := h0123.1 hb
      have hb1 : decide (φ (.inl 0) = .inl 1) = b₁ := by simp [b₁, hb]
      have hb2 : decide (φ (.inl 4) = .inl 5) = b₂ := by simp [b₂, hb]
      have h01 := pair_aut_inl φ.injective (by decide : (.inl 0 : Fin 6 ⊕ Fin 4) ≠ .inl 1)
        (by decide) (cat_leaf_or φ 0 h0 0 1 (by decide)) (cat_leaf_or φ 1 h0 0 1 (by decide))
      have h45 := pair_aut_inl φ.injective (by decide : (.inl 4 : Fin 6 ⊕ Fin 4) ≠ .inl 5)
        (by decide) (cat_leaf_or φ 4 h3 4 5 (by decide)) (cat_leaf_or φ 5 h3 4 5 (by decide))
      rw [hb1] at h01; rw [hb2] at h45; fin_cases i
      · simpa [caterpillar6FromBool, catMap, hb] using h01.1
      · simpa [caterpillar6FromBool, catMap, hb] using h01.2
      · simpa [caterpillar6FromBool, catMap, hb] using cat_leaf_or φ 2 h1 2 2 (by decide)
      · simpa [caterpillar6FromBool, catMap, hb] using cat_leaf_or φ 3 h2 3 3 (by decide)
      · simpa [caterpillar6FromBool, catMap, hb] using h45.1
      · simpa [caterpillar6FromBool, catMap, hb] using h45.2
    · obtain ⟨h0, h1, h2, h3⟩ := h0123.2 hb
      have hb1 : decide (φ (.inl 0) = .inl 4) = b₁ := by simp [b₁, hb]
      have hb2 : decide (φ (.inl 4) = .inl 0) = b₂ := by simp [b₂, hb]
      have h01 := pair_aut_inl φ.injective (by decide : (.inl 0 : Fin 6 ⊕ Fin 4) ≠ .inl 1)
        (by decide) (cat_leaf_or φ 0 h0 4 5 (by decide)).symm
        (cat_leaf_or φ 1 h0 4 5 (by decide)).symm
      have h45 := pair_aut_inl φ.injective (by decide : (.inl 4 : Fin 6 ⊕ Fin 4) ≠ .inl 5)
        (by decide) (cat_leaf_or φ 4 h3 0 1 (by decide)).symm
        (cat_leaf_or φ 5 h3 0 1 (by decide)).symm
      rw [hb1] at h01; rw [hb2] at h45; fin_cases i
      · simpa [caterpillar6FromBool, catMap, hb] using h01.1
      · simpa [caterpillar6FromBool, catMap, hb] using h01.2
      · simpa [caterpillar6FromBool, catMap, hb] using cat_leaf_or φ 2 h1 3 3 (by decide)
      · simpa [caterpillar6FromBool, catMap, hb] using cat_leaf_or φ 3 h2 2 2 (by decide)
      · simpa [caterpillar6FromBool, catMap, hb] using h45.1
      · simpa [caterpillar6FromBool, catMap, hb] using h45.2
  · cases hb : b₀ <;>
      [obtain ⟨h0, h1, h2, h3⟩ := h0123.1 hb; obtain ⟨h0, h1, h2, h3⟩ := h0123.2 hb] <;>
      fin_cases u <;> simp [caterpillar6FromBool, catMap, h0, h1, h2, h3]

/-- Explicit equivalence `(caterpillar6.1 ≃g caterpillar6.1) ≃ Bool × Bool × Bool`. -/
noncomputable def caterpillar6AutEquiv :
    (caterpillar6.1 ≃g caterpillar6.1) ≃ Bool × Bool × Bool where
  toFun φ :=
    let b₀ := decide (φ (.inr 1) = .inr 2)
    (b₀, decide (φ (.inl 0) = if b₀ then .inl 4 else .inl 1),
      decide (φ (.inl 4) = if b₀ then .inl 0 else .inl 5))
  invFun s := caterpillar6FromBool s.1 s.2.1 s.2.2
  left_inv φ := (caterpillar6_aut_eq_fromBool φ).symm
  right_inv := fun ⟨b₀, b₁, b₂⟩ ↦ by cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- `|Aut(caterpillar6)| = 8` and `6! / |Aut(caterpillar6)| = 90` (`counting.tex:856-890, 944`).
-/
theorem card_aut_caterpillar6 :
    Fintype.card (caterpillar6.1 ≃g caterpillar6.1) = 8 ∧
      Nat.factorial 6 / Fintype.card (caterpillar6.1 ≃g caterpillar6.1) = 90 := by
  have hcard : Fintype.card (caterpillar6.1 ≃g caterpillar6.1) = 8 := by
    rw [Fintype.card_congr caterpillar6AutEquiv]; decide
  exact ⟨hcard, by rw [hcard]; decide⟩

end Papers.arxiv_2510_24866
