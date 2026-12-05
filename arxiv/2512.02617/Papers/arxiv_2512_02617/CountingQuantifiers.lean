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

public import Papers.arxiv_2512_02617.MainTransduction
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Counting Quantifiers on Bounded Down-Degree Trees and Laminar Systems

This module formalizes the positive counting-quantifier simulation theorems of Section 4
(`thm:simulateCounting`, `main.tex:578-623`) and Section 1 (`bounded_d_counting`,
`main.tex:200-204`) of `arXiv:2512.02617`.

## Main definitions

- `iterEx`: `ℓ`-fold existential quantification over element variables.
- `rootTreeFormula`, `childTreeFormula`, `exactChildrenInFormula`, `oddChildrenInFormula`,
  `evenLeafFormula`: `{desc}`-formulas simulating `EVEN` on bounded down-degree rooted trees.
- `UnaryRelSym`, `unaryVocab`, `evenLaminarFormula`: `{SET}`-formula simulating `EVEN` on
  bounded down-degree laminar set systems via `laminarOverlayWithLeaderTransduction`.

## Main results

- `thm_simulateCounting` (`\label{thm:simulateCounting}`, `main.tex:578-623`): `evenLeafFormula k`
  defines even leaf-subset cardinality on all rooted trees of down-degree at most `k`.
- `thm_bounded_d_counting` (`\label{bounded_d_counting}`, `main.tex:200-204`):
  `evenLaminarFormula k` defines even subset cardinality on all laminar set systems of
  down-degree at most `k`.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Iterated Existential Quantifiers and Tree Formulas over `{desc}` -/

/-- `ℓ`-fold existential element quantification. -/
def iterEx {L : ExtVocab} {m n : ℕ} : (ℓ : ℕ) → MSOFormula L (m + ℓ) n → MSOFormula L m n
  | 0, φ => φ
  | ℓ + 1, φ => iterEx ℓ (.ex φ)

private theorem append_snoc_fin {α : Type*} {m ℓ : ℕ}
    (v : Fin m → α) (w : Fin ℓ → α) (a : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.append v w) a =
      Fin.append v (Fin.snoc (α := fun _ ↦ α) w a) := by
  funext i
  by_cases hlt : i.1 < m
  · have hi1 : i = (Fin.castAdd ℓ ⟨i.1, hlt⟩).castSucc := by ext; rfl
    have hi2 : i = Fin.castAdd (ℓ + 1) ⟨i.1, hlt⟩ := by ext; rfl
    conv_lhs => rw [hi1, Fin.snoc_castSucc (α := fun _ ↦ α), Fin.append_left]
    conv_rhs => rw [hi2, Fin.append_left]
  · by_cases hlt2 : i.1 < m + ℓ
    · have hi1 : i = (Fin.natAdd m (⟨i.1 - m, by omega⟩ : Fin ℓ)).castSucc := by
        ext; simp; omega
      have hi2 : i = Fin.natAdd m (⟨i.1 - m, by omega⟩ : Fin ℓ).castSucc := by
        ext; simp; omega
      conv_lhs => rw [hi1, Fin.snoc_castSucc (α := fun _ ↦ α), Fin.append_right]
      conv_rhs => rw [hi2, Fin.append_right, Fin.snoc_castSucc (α := fun _ ↦ α)]
    · have hi1 : i = Fin.last (m + ℓ) := by ext; simp; omega
      have hi2 : i = Fin.natAdd m (Fin.last ℓ) := by ext; simp; omega
      conv_lhs => rw [hi1, Fin.snoc_last (α := fun _ ↦ α)]
      conv_rhs => rw [hi2, Fin.append_right, Fin.snoc_last (α := fun _ ↦ α)]

/-- Exact semantics of `iterEx`. -/
theorem realize_iterEx {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ} (ℓ : ℕ)
    (φ : MSOFormula L (m + ℓ) n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (iterEx ℓ φ).Realize A v V ↔ ∃ w : Fin ℓ → A.Univ, φ.Realize A (Fin.append v w) V := by
  induction ℓ with
  | zero =>
    change φ.Realize A v V ↔ ∃ w : Fin 0 → A.Univ, φ.Realize A (Fin.append v w) V
    have happ : ∀ w : Fin 0 → A.Univ, Fin.append v w = v := by
      intro w; funext i
      have hi : i = Fin.castAdd 0 i := by ext; rfl
      conv_lhs => rw [hi, Fin.append_left]
    exact ⟨fun h ↦ ⟨Fin.elim0, by rw [happ]; exact h⟩, fun ⟨w, hw⟩ ↦ by rwa [happ] at hw⟩
  | succ ℓ ih =>
    simp only [iterEx, ih, MSOFormula.realize_ex]
    constructor
    · rintro ⟨w, a, hφ⟩
      refine ⟨Fin.snoc (α := fun _ ↦ A.Univ) w a, ?_⟩
      rwa [← append_snoc_fin]
    · rintro ⟨w, hφ⟩
      refine ⟨Fin.init w, w (Fin.last ℓ), ?_⟩
      rw [append_snoc_fin, Fin.snoc_init_self]
      exact hφ

/-- `{desc}`-formula asserting that `x` is the root (`∀ y, desc(y, x)`; `main.tex:590`). -/
def rootTreeFormula : MSOFormula descVocab 1 0 :=
  .all (.rel .desc ![1, 0])

/-- `{desc}`-formula asserting that `x` is a child of `y` (`main.tex:592`, with `x ≠ y`). -/
def childTreeFormula : MSOFormula descVocab 2 0 :=
  .and (.and (.rel .desc ![0, 1]) (.not (.eq 0 1)))
    (.all (.imp (.and (.rel .desc ![0, 2]) (.rel .desc ![2, 1])) (.or (.eq 2 0) (.eq 2 1))))

/-- `{desc}`-formula with free variables `(v, Y)` asserting that `v` has exactly `ℓ` children in
`Y` (`main.tex:594-605`). -/
def exactChildrenInFormula (ℓ : ℕ) : MSOFormula descVocab 1 1 :=
  let memClauses : List (MSOFormula descVocab (1 + ℓ) 1) :=
    (List.finRange ℓ).map fun a ↦
      .and (childTreeFormula.rename ![Fin.natAdd 1 a, 0] Fin.elim0) (.mem (Fin.natAdd 1 a) 0)
  let neClauses : List (MSOFormula descVocab (1 + ℓ) 1) :=
    (List.finRange ℓ).flatMap fun a ↦
      ((List.finRange ℓ).filter fun b ↦ a.1 < b.1).map fun b ↦
        .not (.eq (Fin.natAdd 1 a) (Fin.natAdd 1 b))
  let allClause : MSOFormula descVocab (1 + ℓ) 1 :=
    .all (.imp
      (.and (childTreeFormula.rename ![Fin.last (1 + ℓ), 0] Fin.elim0)
        (.mem (Fin.last (1 + ℓ)) 0))
      (.bigOr ((List.finRange ℓ).map fun a ↦
        .eq (Fin.last (1 + ℓ)) (Fin.natAdd 1 a).castSucc)))
  iterEx ℓ (.and (.and (.bigAnd memClauses) (.bigAnd neClauses)) allClause)

/-- `{desc}`-formula with free variables `(v, Y)` asserting that `v` has an odd number `≤ k` of
children in `Y` (`main.tex:606-607`). -/
def oddChildrenInFormula (k : ℕ) : MSOFormula descVocab 1 1 :=
  .bigOr (((List.range (k + 1)).filter fun ℓ ↦ ℓ % 2 = 1).map exactChildrenInFormula)

/-- `{desc}`-formula `φ_even(X)` (`main.tex:612-620`) defining even cardinality of leaf subsets `X`
on rooted trees of down-degree at most `k`. -/
def evenLeafFormula (k : ℕ) : MSOFormula descVocab 0 1 :=
  let leafClause : MSOFormula descVocab 0 2 :=
    .all (.imp (leafTreeFormula.rename ![0] Fin.elim0) (.iff (.mem 0 1) (.mem 0 0)))
  let innerClause : MSOFormula descVocab 0 2 :=
    .all (.imp (.not (leafTreeFormula.rename ![0] Fin.elim0))
      (.iff (.mem 0 1) ((oddChildrenInFormula k).rename ![0] ![1])))
  let rootClause : MSOFormula descVocab 0 2 :=
    .all (.imp (rootTreeFormula.rename ![0] Fin.elim0) (.not (.mem 0 1)))
  .exSet (.and (.and leafClause innerClause) rootClause)

/-! ### Proof of Theorem `thm:simulateCounting` (`main.tex:578-623`) -/

private theorem realize_rootTreeFormula {V : Type u} [Fintype V] (T : RootedTree V) (x : V) :
    rootTreeFormula.Realize T.toExtStructure ![x] Fin.elim0 ↔ x = T.root := by
  simp only [rootTreeFormula, MSOFormula.realize_all]
  change (∀ y : V, T.desc (Fin.snoc (α := fun _ ↦ V) ![x] y 1)
      (Fin.snoc (α := fun _ ↦ V) ![x] y 0)) ↔ x = T.root
  have h0 : ∀ y : V, Fin.snoc (α := fun _ ↦ V) ![x] y 0 = x := fun y ↦ by
    change Fin.snoc (α := fun _ ↦ V) ![x] y (0 : Fin 1).castSucc = x
    rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; rfl
  have h1 : ∀ y : V, Fin.snoc (α := fun _ ↦ V) ![x] y 1 = y :=
    fun y ↦ Fin.snoc_last (α := fun _ ↦ V) y ![x]
  simp only [h0, h1]
  constructor
  · intro h; exact T.desc_antisymm (T.desc_root x) (h T.root)
  · rintro rfl y; exact T.desc_root y

private theorem realize_congr_vec {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) :
    φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

private theorem realize_childTreeFormula {V : Type u} [Fintype V] (T : RootedTree V) (c p : V) :
    childTreeFormula.Realize T.toExtStructure ![c, p] Fin.elim0 ↔ T.IsChild c p := by
  simp only [childTreeFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_eq, MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_or]
  change ((T.desc c p ∧ ¬ c = p) ∧ ∀ z : V,
      T.desc (Fin.snoc (α := fun _ ↦ V) ![c, p] z 0) (Fin.snoc (α := fun _ ↦ V) ![c, p] z 2) ∧
      T.desc (Fin.snoc (α := fun _ ↦ V) ![c, p] z 2) (Fin.snoc (α := fun _ ↦ V) ![c, p] z 1) →
      Fin.snoc (α := fun _ ↦ V) ![c, p] z 2 = Fin.snoc (α := fun _ ↦ V) ![c, p] z 0 ∨
      Fin.snoc (α := fun _ ↦ V) ![c, p] z 2 = Fin.snoc (α := fun _ ↦ V) ![c, p] z 1) ↔
    T.IsChild c p
  have h0 : ∀ z : V, Fin.snoc (α := fun _ ↦ V) ![c, p] z 0 = c := fun z ↦ by
    change Fin.snoc (α := fun _ ↦ V) ![c, p] z (0 : Fin 2).castSucc = c
    rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; rfl
  have h1 : ∀ z : V, Fin.snoc (α := fun _ ↦ V) ![c, p] z 1 = p := fun z ↦ by
    change Fin.snoc (α := fun _ ↦ V) ![c, p] z (1 : Fin 2).castSucc = p
    rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; rfl
  have h2 : ∀ z : V, Fin.snoc (α := fun _ ↦ V) ![c, p] z 2 = z :=
    fun z ↦ Fin.snoc_last (α := fun _ ↦ V) z ![c, p]
  simp only [h0, h1, h2, T.isChild_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, fun z hz1 hz2 ↦ h3 z ⟨hz1, hz2⟩⟩,
    fun ⟨h2, h1, h3⟩ ↦ ⟨⟨h1, h2⟩, fun z ⟨hz1, hz2⟩ ↦ h3 z hz1 hz2⟩⟩

private theorem realize_exactChildrenInFormula {V : Type u} [Fintype V] (T : RootedTree V)
    (ℓ : ℕ) (v : V) (Y : Set V) :
    (exactChildrenInFormula ℓ).Realize T.toExtStructure ![v] ![Y] ↔
      ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard = ℓ := by
  classical
  unfold exactChildrenInFormula
  rw [realize_iterEx]
  simp only [MSOFormula.realize_and, MSOFormula.realize_bigAnd, MSOFormula.realize_all,
    MSOFormula.realize_imp, MSOFormula.realize_bigOr, MSOFormula.realize_mem,
    MSOFormula.realize_rename, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  have hv0 : ∀ (w : Fin ℓ → V), Fin.append ![v] w 0 = v := fun w ↦ by
    change Fin.append ![v] w (Fin.castAdd ℓ 0) = v
    rw [Fin.append_left]; rfl
  have hwa : ∀ (w : Fin ℓ → V) (a : Fin ℓ), Fin.append ![v] w (Fin.natAdd 1 a) = w a :=
    fun w a ↦ Fin.append_right ![v] w a
  let S : Set V := {u : V | T.IsChild u v ∧ u ∈ Y}
  have hiff_bij : (∃ w : Fin ℓ → V, Function.Injective w ∧ Set.range w = S) ↔ S.ncard = ℓ := by
    constructor
    · rintro ⟨w, hinj, hrange⟩
      rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
    · intro hcard
      have hcard' : S.toFinset.card = ℓ := by
        simpa [Set.ncard_eq_toFinset_card'] using hcard
      obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card S.toFinset = ℓ by
        simpa using hcard')
      refine ⟨fun a ↦ (e.symm a).1, ?_, ?_⟩
      · intro a b hab
        exact e.symm.injective (Subtype.ext hab)
      · ext x
        simp only [Set.mem_range, S]
        constructor
        · rintro ⟨a, rfl⟩
          exact (Set.mem_toFinset.1 (e.symm a).2)
        · intro hx
          refine ⟨e ⟨x, Set.mem_toFinset.2 hx⟩, ?_⟩
          simp
  rw [← hiff_bij]
  constructor
  · rintro ⟨w, ⟨hmem, hne⟩, hall⟩
    let w' : Fin ℓ → V := w
    refine ⟨w', ?_, ?_⟩
    · intro a b hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · have h := hne _ ⟨a, b, hlt, rfl⟩
        simp only [MSOFormula.realize_not, MSOFormula.realize_eq] at h
        have hwa1 : Fin.append ![v] w' (Fin.natAdd 1 a) = w' a := hwa w' a
        have hwb1 : Fin.append ![v] w' (Fin.natAdd 1 b) = w' b := hwa w' b
        exact h (by change Fin.append ![v] w' (Fin.natAdd 1 a) =
          Fin.append ![v] w' (Fin.natAdd 1 b); rw [hwa1, hwb1]; exact hab)
      · have h := hne _ ⟨b, a, hgt, rfl⟩
        simp only [MSOFormula.realize_not, MSOFormula.realize_eq] at h
        have hwa1 : Fin.append ![v] w' (Fin.natAdd 1 a) = w' a := hwa w' a
        have hwb1 : Fin.append ![v] w' (Fin.natAdd 1 b) = w' b := hwa w' b
        exact h (by change Fin.append ![v] w' (Fin.natAdd 1 b) =
          Fin.append ![v] w' (Fin.natAdd 1 a); rw [hwa1, hwb1]; exact hab.symm)
    · ext x
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, rfl⟩
        have hm := hmem _ ⟨a, rfl⟩
        simp only [MSOFormula.realize_and, MSOFormula.realize_rename, MSOFormula.realize_mem] at hm
        have hv : (Fin.append ![v] w' ∘ ![Fin.natAdd 1 a, 0]) = ![w' a, v] := by
          funext i; fin_cases i
          · exact hwa w' a
          · exact hv0 w'
        have hV : ((![Y] : Fin 1 → Set V) ∘ (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 := by
          funext i; exact i.elim0
        have hch : childTreeFormula.Realize T.toExtStructure ![w' a, v] Fin.elim0 :=
          (realize_congr_vec T.toExtStructure childTreeFormula hv hV).1 hm.1
        have hmemY : w' a ∈ Y := by
          have hm2 : Fin.append ![v] w' (Fin.natAdd 1 a) ∈ Y := hm.2
          rwa [hwa w' a] at hm2
        exact ⟨(realize_childTreeFormula T (w' a) v).1 hch, hmemY⟩
      · rintro ⟨hch, hxY⟩
        have hv : (Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w') x ∘ ![Fin.last (1 + ℓ), 0]) =
            ![x, v] := by
          funext i; fin_cases i
          · exact Fin.snoc_last (α := fun _ ↦ V) x (Fin.append ![v] w')
          · change Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w') x (0 : Fin (1 + ℓ)).castSucc = v
            rw [Fin.snoc_castSucc (α := fun _ ↦ V)]
            exact hv0 w'
        have hV : ((![Y] : Fin 1 → Set V) ∘ (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 := by
          funext i; exact i.elim0
        have hch' : childTreeFormula.Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w') x ∘ ![Fin.last (1 + ℓ), 0])
            ((![Y] : Fin 1 → Set V) ∘ Fin.elim0) :=
          (realize_congr_vec T.toExtStructure childTreeFormula hv hV).2
            ((realize_childTreeFormula T x v).2 hch)
        have hxY' : Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w') x (Fin.last (1 + ℓ)) ∈ Y := by
          rwa [Fin.snoc_last (α := fun _ ↦ V)]
        rcases hall x ⟨hch', hxY'⟩ with ⟨_, ⟨a, rfl⟩, heq⟩
        simp only [MSOFormula.realize_eq] at heq
        refine ⟨a, ?_⟩
        change Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w') x (Fin.last (1 + ℓ)) =
          Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w') x (Fin.natAdd 1 a).castSucc at heq
        rw [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V), hwa w' a] at heq
        exact heq.symm
  · rintro ⟨w, hinj, hrange⟩
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩
      simp only [MSOFormula.realize_and, MSOFormula.realize_rename, MSOFormula.realize_mem]
      have hwaS : w a ∈ S := hrange ▸ ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · have hv : (Fin.append ![v] w ∘ ![Fin.natAdd 1 a, 0]) = ![w a, v] := by
          funext i; fin_cases i
          · exact hwa w a
          · exact hv0 w
        have hV : ((![Y] : Fin 1 → Set V) ∘ (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 := by
          funext i; exact i.elim0
        exact (realize_congr_vec T.toExtStructure childTreeFormula hv hV).2
          ((realize_childTreeFormula T (w a) v).2 hwaS.1)
      · change Fin.append ![v] w (Fin.natAdd 1 a) ∈ Y
        rw [hwa w a]; exact hwaS.2
    · rintro _ ⟨a, b, hlt, rfl⟩
      simp only [MSOFormula.realize_not, MSOFormula.realize_eq]
      intro hab
      change Fin.append ![v] w (Fin.natAdd 1 a) = Fin.append ![v] w (Fin.natAdd 1 b) at hab
      rw [hwa w a, hwa w b] at hab
      exact Nat.ne_of_lt hlt (congrArg Fin.val (hinj hab))
    · intro x ⟨hch, hxY⟩
      let x' : V := x
      have hv : (Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w) x' ∘ ![Fin.last (1 + ℓ), 0]) =
          ![x', v] := by
        funext i; fin_cases i
        · exact Fin.snoc_last (α := fun _ ↦ V) x' (Fin.append ![v] w)
        · change Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w) x' (0 : Fin (1 + ℓ)).castSucc = v
          rw [Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact hv0 w
      have hV : ((![Y] : Fin 1 → Set V) ∘ (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 := by
        funext i; exact i.elim0
      have hch' : T.IsChild x' v :=
        (realize_childTreeFormula T x' v).1
          ((realize_congr_vec T.toExtStructure childTreeFormula hv hV).1 hch)
      have hxY' : x' ∈ Y := by
        have h1 : Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w) x' (Fin.last (1 + ℓ)) ∈ Y := hxY
        rwa [Fin.snoc_last (α := fun _ ↦ V)] at h1
      have hxS : x' ∈ Set.range w := hrange.symm ▸ ⟨hch', hxY'⟩
      rcases hxS with ⟨a, ha⟩
      refine ⟨.eq (Fin.last (1 + ℓ)) (Fin.natAdd 1 a).castSucc, ⟨a, rfl⟩, ?_⟩
      simp only [MSOFormula.realize_eq]
      change Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w) x' (Fin.last (1 + ℓ)) =
        Fin.snoc (α := fun _ ↦ V) (Fin.append ![v] w) x' (Fin.natAdd 1 a).castSucc
      rw [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V), hwa w a, ha]

private theorem realize_oddChildrenInFormula {V : Type u} [Fintype V] (T : RootedTree V)
    {k : ℕ} (hdeg : T.HasBoundedDownDegree k) (v : V) (Y : Set V) :
    (oddChildrenInFormula k).Realize T.toExtStructure ![v] ![Y] ↔
      Odd ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard := by
  classical
  simp only [oddChildrenInFormula, MSOFormula.realize_bigOr, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  have hle : ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard ≤ k := by
    have hsub : ({w : V | T.IsChild w v ∧ w ∈ Y}).toFinset ⊆ T.children v := by
      intro w hw
      rw [T.mem_children]
      exact (Set.mem_toFinset.1 hw).1
    calc ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard
        = ({w : V | T.IsChild w v ∧ w ∈ Y}).toFinset.card := Set.ncard_eq_toFinset_card' _
      _ ≤ (T.children v).card := Finset.card_le_card hsub
      _ = T.downDegree v := (T.downDegree_eq_card_children v).symm
      _ ≤ k := (T.hasBoundedDownDegree_iff.1 hdeg) v
  constructor
  · rintro ⟨_, ⟨ℓ, ⟨_, hodd⟩, rfl⟩, hcard⟩
    rw [realize_exactChildrenInFormula] at hcard
    rw [hcard]
    exact Nat.odd_iff.2 hodd
  · intro hodd
    refine ⟨exactChildrenInFormula ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard,
      ⟨_, ⟨Nat.lt_succ_of_le hle, Nat.odd_iff.1 hodd⟩, rfl⟩,
      (realize_exactChildrenInFormula T _ v Y).2 rfl⟩

private theorem odd_sum_iff_odd_card_filter {α : Type*}
    (s : Finset α) (f : α → ℕ) :
    Odd (∑ x ∈ s, f x) ↔ Odd (s.filter fun x ↦ Odd (f x)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    have hih : (∑ x ∈ s, f x) % 2 = 1 ↔ (s.filter fun x ↦ Odd (f x)).card % 2 = 1 := by
      simpa only [Nat.odd_iff] using ih
    by_cases hfa : Odd (f a)
    · have hfa' : f a % 2 = 1 := Nat.odd_iff.1 hfa
      have hnotmem : a ∉ s.filter (fun x ↦ Odd (f x)) := fun hm ↦ ha (Finset.mem_filter.1 hm).1
      simp only [hfa, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnotmem, Nat.odd_iff, Nat.odd_iff]
      omega
    · have hfa' : f a % 2 = 0 := by
        have hne : f a % 2 ≠ 1 := fun h ↦ hfa (Nat.odd_iff.2 h)
        omega
      simp only [hfa, ↓reduceIte]
      rw [Nat.odd_iff, Nat.odd_iff]
      omega

/-- **Theorem** (`\label{thm:simulateCounting}`, `main.tex:578-623`):
for every `k : ℕ`, the `MSO`-formula `evenLeafFormula k` over `{desc}` defines even cardinality
of leaf subsets `X` on all finite rooted trees `T` of down-degree at most `k`. -/
theorem thm_simulateCounting (k : ℕ) {V : Type u} [Fintype V] (T : RootedTree V)
    (hdeg : T.HasBoundedDownDegree k) (X : Set V) (hX : ∀ x ∈ X, T.IsLeaf x) :
    (evenLeafFormula k).Realize T.toExtStructure Fin.elim0 ![X] ↔ Even X.ncard := by
  classical
  let subLeaves : V → Set V := fun v ↦ {u : V | T.IsLeaf u ∧ T.desc u v ∧ u ∈ X}
  let Y₀ : Set V := {v : V | Odd (subLeaves v).ncard}
  have hsub_leaf : ∀ v : V, T.IsLeaf v → (Odd (subLeaves v).ncard ↔ v ∈ X) := by
    intro v hv
    by_cases hvX : v ∈ X
    · have heq : subLeaves v = {v} := by
        ext u
        simp only [subLeaves, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ hv.eq_of_desc h.2.1, fun h ↦ by subst h; exact ⟨hv, T.desc_refl u, hvX⟩⟩
      simp [heq, hvX]
    · have heq : subLeaves v = ∅ := by
        ext u
        simp only [subLeaves, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hvX (hv.eq_of_desc h.2.1 ▸ h.2.2)
      simp [heq, hvX]
  have hsub_inner : ∀ v : V, T.IsInner v →
      (Odd (subLeaves v).ncard ↔ Odd ({w : V | T.IsChild w v ∧ w ∈ Y₀}).ncard) := by
    intro v hv
    have hdisj : Set.Pairwise (T.children v : Set V) fun w₁ w₂ ↦
        Disjoint (subLeaves w₁).toFinset (subLeaves w₂).toFinset := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have hu₁' := Set.mem_toFinset.1 hu₁
      have hu₂' := Set.mem_toFinset.1 hu₂
      exact T.not_desc_of_isChild_ne (T.mem_children.1 hw₁) (T.mem_children.1 hw₂) hne hu₁'.2.1
        hu₂'.2.1
    have hunion : (subLeaves v).toFinset =
        (T.children v).biUnion fun w ↦ (subLeaves w).toFinset := by
      ext u
      simp only [Set.mem_toFinset, Finset.mem_biUnion, T.mem_children, subLeaves, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨huleaf, huv, huX⟩
        have hne : u ≠ v := fun heq ↦ hv.not_isLeaf (heq ▸ huleaf)
        rcases T.exists_unique_child_of_properDesc (T.properDesc_iff.2 ⟨huv, hne⟩) with
          ⟨w, ⟨hwv, huw⟩, _⟩
        exact ⟨w, hwv, huleaf, huw, huX⟩
      · rintro ⟨w, hwv, huleaf, huw, huX⟩
        exact ⟨huleaf, T.desc_trans huw hwv.desc, huX⟩
    have hcard : (subLeaves v).ncard = ∑ w ∈ T.children v, (subLeaves w).ncard := by
      rw [Set.ncard_eq_toFinset_card', hunion, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun w _ ↦ (Set.ncard_eq_toFinset_card' _).symm
    rw [hcard, odd_sum_iff_odd_card_filter]
    have hfilt : (T.children v).filter (fun w ↦ Odd (subLeaves w).ncard) =
        ({w : V | T.IsChild w v ∧ w ∈ Y₀}).toFinset := by
      ext w
      simp [Finset.mem_filter, T.mem_children, Y₀]
    rw [hfilt, ← Set.ncard_eq_toFinset_card']
  have hroot_sub : subLeaves T.root = X := by
    ext u
    simp only [subLeaves, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2.2, fun hu ↦ ⟨hX u hu, T.desc_root u, hu⟩⟩
  simp only [evenLeafFormula, MSOFormula.realize_exSet, MSOFormula.realize_and,
    MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_iff,
    MSOFormula.realize_not, MSOFormula.realize_mem, MSOFormula.realize_rename]
  have hsimp_clause : ∀ (Y : Set V),
      (∀ v : V, leafTreeFormula.Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
        (v ∈ Y ↔ v ∈ X)) ∧
      (∀ v : V, ¬leafTreeFormula.Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
        (v ∈ Y ↔ (oddChildrenInFormula k).Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ ![1]))) ↔
      (∀ v : V, T.IsLeaf v → (v ∈ Y ↔ v ∈ X)) ∧
      (∀ v : V, T.IsInner v → (v ∈ Y ↔ Odd ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard)) := by
    intro Y
    have hleafv : ∀ v : V, leafTreeFormula.Realize T.toExtStructure
        (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
        (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) ↔ T.IsLeaf v := by
      intro v
      have hv : (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0]) = ![v] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ V) v Fin.elim0
      have hV : (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ (Fin.elim0 : Fin 0 → Fin 2)) =
          Fin.elim0 := by funext i; exact i.elim0
      exact (realize_congr_vec T.toExtStructure leafTreeFormula hv hV).trans
        (realize_leafTreeFormula T v)
    have hoddv : ∀ v : V, (oddChildrenInFormula k).Realize T.toExtStructure
        (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
        (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ ![1]) ↔
        Odd ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard := by
      intro v
      have hv : (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0]) = ![v] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ V) v Fin.elim0
      have hV : (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ ![1]) = ![Y] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Set V) Y ![X]
      exact (realize_congr_vec T.toExtStructure (oddChildrenInFormula k) hv hV).trans
        (realize_oddChildrenInFormula T hdeg v Y)
    simp only [hleafv, hoddv, T.isInner_iff]
  have hroot_clause : ∀ (Y : Set V),
      (∀ r : V, rootTreeFormula.Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 r ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) → r ∉ Y) ↔
      T.root ∉ Y := by
    intro Y
    have hr : ∀ r : V, rootTreeFormula.Realize T.toExtStructure
        (Fin.snoc (α := fun _ ↦ V) Fin.elim0 r ∘ ![0])
        (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) ↔ r = T.root := by
      intro r
      have hv : (Fin.snoc (α := fun _ ↦ V) Fin.elim0 r ∘ ![0]) = ![r] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ V) r Fin.elim0
      have hV : (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ (Fin.elim0 : Fin 0 → Fin 2)) =
          Fin.elim0 := by funext i; exact i.elim0
      exact (realize_congr_vec T.toExtStructure rootTreeFormula hv hV).trans
        (realize_rootTreeFormula T r)
    constructor
    · intro h; exact h T.root ((hr T.root).2 rfl)
    · intro h r hrt; exact (hr r).1 hrt ▸ h
  have hmem0 : ∀ (Y : Set V) (v : V),
      (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 0) ↔
        v ∈ X := by
    intro Y v
    have hv : Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 = v :=
      Fin.snoc_last (α := fun _ ↦ V) v Fin.elim0
    have hV : Fin.snoc (α := fun _ ↦ Set V) ![X] Y 0 = X := by
      change Fin.snoc (α := fun _ ↦ Set V) ![X] Y (0 : Fin 1).castSucc = X
      rw [Fin.snoc_castSucc (α := fun _ ↦ Set V)]; rfl
    rw [hv, hV]
  have hmem1 : ∀ (Y : Set V) (v : V),
      (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1) ↔
        v ∈ Y := by
    intro Y v
    have hv : Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 = v :=
      Fin.snoc_last (α := fun _ ↦ V) v Fin.elim0
    have hV : Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1 = Y :=
      Fin.snoc_last (α := fun _ ↦ Set V) Y ![X]
    rw [hv, hV]
  have hbody : (∃ Y : Set V,
      ((∀ v : V, leafTreeFormula.Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
        (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1 ↔
          Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 0)) ∧
      (∀ v : V, ¬leafTreeFormula.Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
        (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1 ↔
          (oddChildrenInFormula k).Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
            (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ ![1])))) ∧
      (∀ r : V, rootTreeFormula.Realize T.toExtStructure
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 r ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
        Fin.snoc (α := fun _ ↦ V) Fin.elim0 r 0 ∉ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1)) ↔
      (∃ Y : Set V,
        ((∀ v : V, T.IsLeaf v → (v ∈ Y ↔ v ∈ X)) ∧
         (∀ v : V, T.IsInner v → (v ∈ Y ↔ Odd ({w : V | T.IsChild w v ∧ w ∈ Y}).ncard))) ∧
        T.root ∉ Y) := by
    refine exists_congr fun Y ↦ ?_
    refine and_congr ?_ ?_
    · have h1 : (∀ v : V, leafTreeFormula.Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
            (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1 ↔
            Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 0)) ∧
        (∀ v : V, ¬leafTreeFormula.Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
            (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
          (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v 0 ∈ Fin.snoc (α := fun _ ↦ Set V) ![X] Y 1 ↔
            (oddChildrenInFormula k).Realize T.toExtStructure
              (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
              (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ ![1]))) ↔
        (∀ v : V, leafTreeFormula.Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
            (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
          (v ∈ Y ↔ v ∈ X)) ∧
        (∀ v : V, ¬leafTreeFormula.Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
            (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ Fin.elim0) →
          (v ∈ Y ↔ (oddChildrenInFormula k).Realize T.toExtStructure
            (Fin.snoc (α := fun _ ↦ V) Fin.elim0 v ∘ ![0])
            (Fin.snoc (α := fun _ ↦ Set V) ![X] Y ∘ ![1]))) :=
        and_congr
          (forall_congr' fun v ↦ imp_congr_right fun _ ↦ iff_congr (hmem1 Y v) (hmem0 Y v))
          (forall_congr' fun v ↦ imp_congr_right fun _ ↦ iff_congr (hmem1 Y v) Iff.rfl)
      exact h1.trans (hsimp_clause Y)
    · exact (forall_congr' fun r ↦ imp_congr_right fun _ ↦ not_congr (hmem1 Y r)).trans
        (hroot_clause Y)
  refine hbody.trans ?_
  constructor
  · rintro ⟨Y, ⟨hleafY, hinnerY⟩, hrootY⟩
    have hYeq : ∀ v : V, v ∈ Y ↔ v ∈ Y₀ := by
      refine T.induction_children (P := fun v ↦ v ∈ Y ↔ v ∈ Y₀) ?_
      intro v ih
      by_cases hv : T.IsLeaf v
      · exact (hleafY v hv).trans (hsub_leaf v hv).symm
      · have hvi : T.IsInner v := T.isInner_iff.2 hv
        rw [hinnerY v hvi]
        have hset : {w : V | T.IsChild w v ∧ w ∈ Y} = {w : V | T.IsChild w v ∧ w ∈ Y₀} := by
          ext w
          simp only [Set.mem_ofPred_eq]
          exact and_congr_right fun hcw ↦ ih w hcw
        rw [hset]
        exact (hsub_inner v hvi).symm
    have hnotOdd : ¬ Odd X.ncard := by
      intro hodd
      apply hrootY
      rw [hYeq T.root]
      change Odd (subLeaves T.root).ncard
      rwa [hroot_sub]
    exact Nat.not_odd_iff_even.1 hnotOdd
  · intro heven
    refine ⟨Y₀, ⟨fun v hv ↦ hsub_leaf v hv, fun v hv ↦ hsub_inner v hv⟩, ?_⟩
    change ¬ Odd (subLeaves T.root).ncard
    rw [hroot_sub]
    exact Nat.not_odd_iff_even.2 heven

/-! ### Bounded Down-Degree Laminar Systems (`\label{bounded_d_counting}`, `main.tex:200-204`) -/

/-- A single unary relation symbol `mark` encoding a subset `X ⊆ U` inside a sum vocabulary. -/
inductive UnaryRelSym : ℕ → Type
  | mark : UnaryRelSym 1

/-- Vocabulary `{mark}` with one unary relation symbol and no set predicates. -/
@[expose] def unaryVocab : ExtVocab where
  Rel := UnaryRelSym
  SetPred _ := Empty

/-- Convert a formula over `setVocab.sum unaryVocab` into a `{SET}`-formula with an extra free
set variable `0` representing the unary relation `mark`. -/
def markToSetVar :
    {m n : ℕ} → MSOFormula (setVocab.sum unaryVocab) m n → MSOFormula setVocab m (n + 1)
  | _, _, .eq x y => .eq x y
  | _, _, .mem x X => .mem x X.succ
  | _, _, .rel (Sum.inl R) _ => nomatch R
  | _, _, .rel (Sum.inr .mark) xs => .mem (xs 0) 0
  | _, _, .setPred (Sum.inl P) Xs => .setPred P (Fin.succ ∘ Xs)
  | _, _, .setPred (Sum.inr P) _ => nomatch P
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (markToSetVar φ) (markToSetVar ψ)
  | _, _, .ex φ => .ex (markToSetVar φ)
  | _, _, .exSet φ => .exSet (markToSetVar φ)

/-- Augment a `{SET}`-structure `A` with a unary predicate `X : Set A.Univ`. -/
@[expose] def withMark (A : ExtStructure.{u} setVocab) (X : Set A.Univ) :
    ExtStructure.{u} (setVocab.sum unaryVocab) where
  Univ := A.Univ
  fintypeUniv := A.fintypeUniv
  relMap
    | Sum.inl R, _ => nomatch R
    | Sum.inr .mark, xs => xs 0 ∈ X
  setPredMap
    | Sum.inl P, Xs => A.setPredMap P Xs
    | Sum.inr P, _ => nomatch P

private theorem cons_snoc_eq {α : Type*} {n : ℕ} (x : α) (V : Fin n → α) (S : α) :
    Fin.cons (α := fun _ ↦ α) x (Fin.snoc (α := fun _ ↦ α) V S) =
      Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) x V) S := by
  funext j
  refine Fin.cases ?_ ?_ j
  · change x =
      Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) x V) S (0 : Fin (n + 1)).castSucc
    rw [Fin.snoc_castSucc (α := fun _ ↦ α), Fin.cons_zero]
  · intro i
    rw [Fin.cons_succ]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last (α := fun _ ↦ α)]
      change S = Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) x V) S (Fin.last (n + 1))
      rw [Fin.snoc_last (α := fun _ ↦ α)]
    · intro k
      rw [Fin.snoc_castSucc (α := fun _ ↦ α)]
      have hsucc : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hsucc, Fin.snoc_castSucc (α := fun _ ↦ α), Fin.cons_succ]

private theorem realize_markToSetVar (A : ExtStructure.{u} setVocab) (X : Set A.Univ)
    {m n : ℕ} (φ : MSOFormula (setVocab.sum unaryVocab) m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (markToSetVar φ).Realize A v (Fin.cons (α := fun _ ↦ Set A.Univ) X V) ↔
      φ.Realize (withMark A X) v V := by
  induction φ with
  | eq x y => rfl
  | mem x Y =>
    change v x ∈ Fin.cons (α := fun _ ↦ Set A.Univ) X V Y.succ ↔ v x ∈ V Y
    rw [Fin.cons_succ]
  | rel R xs =>
    cases R with
    | inl R => exact nomatch R
    | inr R =>
      cases R
      change v (xs 0) ∈ Fin.cons (α := fun _ ↦ Set A.Univ) X V 0 ↔ v (xs 0) ∈ X
      rw [Fin.cons_zero]
  | setPred P Xs =>
    cases P with
    | inl P =>
      change A.setPredMap P (Fin.cons (α := fun _ ↦ Set A.Univ) X V ∘ (Fin.succ ∘ Xs)) ↔
        A.setPredMap P (V ∘ Xs)
      have h : Fin.cons (α := fun _ ↦ Set A.Univ) X V ∘ (Fin.succ ∘ Xs) = V ∘ Xs := by
        funext i; exact Fin.cons_succ (α := fun _ ↦ Set A.Univ) X V (Xs i)
      rw [h]
    | inr P => exact nomatch P
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex φ ih => exact exists_congr fun a ↦ ih (Fin.snoc v a) V
  | exSet φ ih =>
    simp only [markToSetVar, MSOFormula.realize_exSet]
    refine exists_congr fun S ↦ ?_
    have h := ih v (Fin.snoc V S)
    rwa [cons_snoc_eq] at h

/-- Vocabulary homomorphism lifting `{desc}` into `(setVocab + unaryVocab) + treeLeaderVocab`. -/
private def liftDescHom : VocabHom descVocab ((setVocab.sum unaryVocab).sum treeLeaderVocab) where
  rel
    | .desc => Sum.inr .desc
  setPred P := nomatch P

/-- Sentence over `(setVocab.sum unaryVocab).sum treeLeaderVocab` asserting that the marked
subset `X` satisfies `evenLeafFormula k` in the overlaid laminar tree. -/
def evenOnOverlaySentence (k : ℕ) :
    MSOSentence ((setVocab.sum unaryVocab).sum treeLeaderVocab) :=
  .exSet (.and
    (.all (.iff (.mem 0 0) (.rel (Sum.inl (Sum.inr .mark)) ![0])))
    ((evenLeafFormula k).mapVocab liftDescHom))

private theorem realize_liftDesc_overlay {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (X : Set U) (lead : L.Node → U)
    {m n : ℕ} (φ : MSOFormula descVocab m n)
    (v : Fin m → L.Node) (V : Fin n → Set L.Node) :
    (φ.mapVocab liftDescHom).Realize
        ((withMark L.toExtStructure X).overlay (laminarTreeWithLeaderStruct L lead) L.leafEmb)
        v V ↔
      φ.Realize L.laminarTree.toExtStructure v V := by
  induction φ with
  | eq x y => rfl
  | mem x Y => rfl
  | rel R xs => cases R; rfl
  | setPred P _ => exact nomatch P
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex φ ih => exact exists_congr fun a ↦ ih (Fin.snoc v a) V
  | exSet φ ih => exact exists_congr fun S ↦ ih v (Fin.snoc V S)

/-- `{SET}`-formula defining even subset cardinality on all laminar set systems whose laminar
tree has down-degree at most `k` (`\label{bounded_d_counting}`, `main.tex:200-204`). -/
def evenLaminarFormula (k : ℕ) : MSOFormula setVocab 0 1 :=
  markToSetVar
    ((laminarOverlayWithLeaderTransduction unaryVocab).backwardsTranslate
      (evenOnOverlaySentence k))

/-- **Theorem** (`\label{bounded_d_counting}`, `main.tex:200-204`):
for every `k : ℕ`, there exists an `MSO`-formula `φ` over `{SET}` (namely `evenLaminarFormula k`)
such that for every finite laminar set system `(U, ℱ)` whose laminar tree `T(ℱ)` has down-degree
at most `k`, and every `X ⊆ U`, `φ(X)` holds iff `|X|` is even. -/
theorem thm_bounded_d_counting (k : ℕ) :
    ∃ φ : MSOFormula setVocab 0 1,
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (L : LaminarSystem U),
        L.laminarTree.HasBoundedDownDegree k →
        ∀ X : Set U, φ.Realize L.toExtStructure Fin.elim0 ![X] ↔ Even X.ncard := by
  refine ⟨evenLaminarFormula k, fun {U} _ _ L hdeg X ↦ ?_⟩
  have hbt := (laminarOverlayWithLeaderTransduction unaryVocab).models_backwardsTranslate_iff
    (evenOnOverlaySentence k) (withMark L.toExtStructure X)
  have hcons : (![X] : Fin 1 → Set U) =
      Fin.cons (α := fun _ ↦ Set U) X (Fin.elim0 : Fin 0 → Set U) := by
    funext i; fin_cases i; rfl
  have hmark : (evenLaminarFormula k).Realize L.toExtStructure Fin.elim0 ![X] ↔
      ((laminarOverlayWithLeaderTransduction unaryVocab).backwardsTranslate
        (evenOnOverlaySentence k)).Models (withMark L.toExtStructure X) :=
    (realize_congr_vec L.toExtStructure (evenLaminarFormula k) rfl hcons).trans
      (realize_markToSetVar L.toExtStructure X _ Fin.elim0 Fin.elim0)
  rw [hmark, hbt]
  let _ : DecidableEq (withMark L.toExtStructure X).Univ := ‹DecidableEq U›
  have hspec := laminarOverlayWithLeader_spec (withMark L.toExtStructure X) L (fun _ ↦ Iff.rfl)
  have hov_models : ∀ (lead : L.Node → U),
      (evenOnOverlaySentence k).Models
        ((withMark L.toExtStructure X).overlay (laminarTreeWithLeaderStruct L lead) L.leafEmb) ↔
      Even X.ncard := by
    intro lead
    simp only [MSOFormula.models_iff_realize, evenOnOverlaySentence, MSOFormula.realize_exSet,
      MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_iff,
      MSOFormula.realize_mem]
    have hmark_rel : ∀ (Y : Set L.Node),
        (∀ x : L.Node,
          (Fin.snoc (α := fun _ ↦ L.Node) Fin.elim0 x 0 ∈
            Fin.snoc (α := fun _ ↦ Set L.Node) Fin.elim0 Y 0) ↔
          ((withMark L.toExtStructure X).overlay (laminarTreeWithLeaderStruct L lead)
            L.leafEmb).relMap (Sum.inl (Sum.inr .mark))
            (Fin.snoc (α := fun _ ↦ L.Node) Fin.elim0 x ∘ ![0])) ↔
        Y = L.leafEmb '' X := by
      intro Y
      have hv0 : ∀ x : L.Node, Fin.snoc (α := fun _ ↦ L.Node) Fin.elim0 x 0 = x :=
        fun x ↦ Fin.snoc_last (α := fun _ ↦ L.Node) x Fin.elim0
      have hY0 : Fin.snoc (α := fun _ ↦ Set L.Node) Fin.elim0 Y 0 = Y :=
        Fin.snoc_last (α := fun _ ↦ Set L.Node) Y Fin.elim0
      simp only [hv0, hY0]
      constructor
      · intro hall
        ext x
        rw [hall x]
        change (∃ ys : Fin 1 → U, L.leafEmb ∘ ys =
          (Fin.snoc (α := fun _ ↦ L.Node) Fin.elim0 x ∘ ![0]) ∧ ys 0 ∈ X) ↔ x ∈ L.leafEmb '' X
        constructor
        · rintro ⟨ys, hys, hmem⟩
          have h0 : L.leafEmb (ys 0) = x := by
            have := congr_fun hys 0
            simpa [hv0] using this
          exact ⟨ys 0, hmem, h0⟩
        · rintro ⟨u, huX, rfl⟩
          refine ⟨![u], ?_, huX⟩
          funext i; fin_cases i; simp [hv0]
      · rintro rfl x
        change x ∈ L.leafEmb '' X ↔ ∃ ys : Fin 1 → U, L.leafEmb ∘ ys =
          (Fin.snoc (α := fun _ ↦ L.Node) Fin.elim0 x ∘ ![0]) ∧ ys 0 ∈ X
        constructor
        · rintro ⟨u, huX, rfl⟩
          refine ⟨![u], ?_, huX⟩
          funext i; fin_cases i; simp [hv0]
        · rintro ⟨ys, hys, hmem⟩
          have h0 : L.leafEmb (ys 0) = x := by
            have := congr_fun hys 0
            simpa [hv0] using this
          exact ⟨ys 0, hmem, h0⟩
    change (∃ Y : Set L.Node, _) ↔ Even X.ncard
    constructor
    · rintro ⟨Y, hYmark, hYeven⟩
      have hYeq : Y = L.leafEmb '' X := (hmark_rel Y).1 hYmark
      subst hYeq
      have hYeven' := (realize_liftDesc_overlay L X lead (evenLeafFormula k) Fin.elim0
        (Fin.snoc (α := fun _ ↦ Set L.Node) Fin.elim0 (L.leafEmb '' X))).1 hYeven
      have hvec : Fin.snoc (α := fun _ ↦ Set L.Node) Fin.elim0 (L.leafEmb '' X) =
          ![L.leafEmb '' X] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Set L.Node) _ Fin.elim0
      rw [hvec] at hYeven'
      have hev := (thm_simulateCounting k L.laminarTree hdeg (L.leafEmb '' X)
        (by rintro _ ⟨u, _, rfl⟩; exact L.isLeaf_leafEmb u)).1 hYeven'
      rwa [Set.ncard_image_of_injective X L.leafEmb.injective] at hev
    · intro hev
      refine ⟨L.leafEmb '' X, (hmark_rel (L.leafEmb '' X)).2 rfl, ?_⟩
      refine (realize_liftDesc_overlay L X lead (evenLeafFormula k) Fin.elim0 _).2 ?_
      have hvec : Fin.snoc (α := fun _ ↦ Set L.Node) Fin.elim0 (L.leafEmb '' X) =
          ![L.leafEmb '' X] := by
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Set L.Node) _ Fin.elim0
      refine (realize_congr_vec L.laminarTree.toExtStructure (evenLeafFormula k) rfl hvec).2 ?_
      refine (thm_simulateCounting k L.laminarTree hdeg (L.leafEmb '' X)
        (by rintro _ ⟨u, _, rfl⟩; exact L.isLeaf_leafEmb u)).2 ?_
      rwa [Set.ncard_image_of_injective X L.leafEmb.injective]
  constructor
  · rintro ⟨B, hrel, hmod⟩
    rcases hspec.2 B hrel with ⟨lead, _, _, ⟨e⟩⟩
    exact (hov_models lead).1 ((MSOFormula.models_iff_of_iso e _).1 hmod)
  · intro hev
    rcases hspec.1 with ⟨B, hrel⟩
    rcases hspec.2 B hrel with ⟨lead, _, _, ⟨e⟩⟩
    exact ⟨B, hrel, (MSOFormula.models_iff_of_iso e _).2 ((hov_models lead).2 hev)⟩

end Papers.arxiv_2512_02617
