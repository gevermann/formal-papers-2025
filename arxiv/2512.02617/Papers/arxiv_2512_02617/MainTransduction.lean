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

public import Papers.arxiv_2512_02617.LeaderFormulas
import Mathlib.Tactic

/-!
# The Main Laminar-Tree MSO-Transduction (`thm:main`)

This module formalizes Section 3.3 (`thm:main`, `main.tex:527-555`) and the Section 1 main theorem
(`main.tex:186-188`) of `arXiv:2512.02617`, together with a parametric overlay lift
`laminarOverlayWithLeaderTransduction Ω` that preserves an arbitrary extra vocabulary `Ω` on the
ground universe `U` and exposes the binary leader relation `repLeaf(u, v)` ("`u` is the leaf
leader chosen for tree node `v`").

## Main definitions

- `emptyVocab`: the empty extended vocabulary.
- `TreeLeaderRelSym`, `treeLeaderVocab`: vocabulary `{desc, repLeaf}` augmenting `{desc}` with
  the binary leader relation.
- `reductLeft`: extracting the left reduct of a sum-vocabulary structure.
- `filterLeaderSentence`: the filtering sentence `χ` (`main.tex:539`).
- `restrictToCopy0`: relativizing any `L`-formula to layer `0` of `A.copy k`.
- `laminarOverlayWithLeaderTransduction`: parametric 4-step overlay `MSO`-transduction carrying
  `Ω` and `{desc, repLeaf}`.
- `mainOverlayTransduction`: `{SET}`-to-`{SET, desc}` overlay `MSO`-transduction (`main.tex:527`).
- `mainTransduction`: `{SET}`-to-`{desc}` `MSO`-transduction (`main.tex:186`).

## Main results

- `realize_restrictToCopy0`: exact semantics of layer-`0` relativization.
- `laminarOverlayWithLeader_spec`, `laminarOverlayWithLeader_isOverlay`: correctness, existence,
  and overlay property of the parametric transduction.
- `thm_main_overlay` (`\label{thm:main}`, §3.3 `main.tex:527-555`).
- `thm_main` (`\label{thm:main}`, §1 `main.tex:186-188`).
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Auxiliary Vocabularies, Reducts, and Layer-0 Relativization -/

/-- The empty extended relational vocabulary. -/
@[expose] def emptyVocab : ExtVocab where
  Rel _ := Empty
  SetPred _ := Empty

/-- Relation symbols `{desc, repLeaf}` for the laminar tree together with its chosen leaf-leader
relation (`repLeaf(u, v)` means `u` is the leaf leader of node `v`). -/
inductive TreeLeaderRelSym : ℕ → Type
  | desc : TreeLeaderRelSym 2
  | repLeaf : TreeLeaderRelSym 2

/-- Vocabulary `{desc, repLeaf}`. -/
@[expose] def treeLeaderVocab : ExtVocab where
  Rel := TreeLeaderRelSym
  SetPred _ := Empty

/-- Extract the `L₁`-reduct of an `(L₁.sum L₂)`-structure. -/
@[expose] def reductLeft {L₁ L₂ : ExtVocab} (A : ExtStructure.{u} (L₁.sum L₂)) :
    ExtStructure.{u} L₁ where
  Univ := A.Univ
  fintypeUniv := A.fintypeUniv
  relMap R xs := A.relMap (Sum.inl R) xs
  setPredMap P Xs := A.setPredMap (Sum.inl P) Xs

/-- Extract the `L₂`-reduct of an `(L₁.sum L₂)`-structure. -/
@[expose] def reductRight {L₁ L₂ : ExtVocab} (A : ExtStructure.{u} (L₁.sum L₂)) :
    ExtStructure.{u} L₂ where
  Univ := A.Univ
  fintypeUniv := A.fintypeUniv
  relMap R xs := A.relMap (Sum.inr R) xs
  setPredMap P Xs := A.setPredMap (Sum.inr P) Xs

/-- Formula asserting that every element of set variable `X` lies in copy layer `0`. -/
def inLayer0Formula {L : ExtVocab} (k : ℕ) {m n : ℕ} (X : Fin n) :
    MSOFormula (L.addCopies k) m n :=
  .all (.imp (.mem (Fin.last m) X) (.rel (.copy 0) ![Fin.last m, Fin.last m]))

/-- Relativize an `L`-formula `φ` to copy layer `0` of `L.addCopies k`. -/
def restrictToCopy0 {L : ExtVocab} (k : ℕ) :
    {m n : ℕ} → MSOFormula L m n → MSOFormula (L.addCopies k) m n
  | _, _, .eq x y => .eq x y
  | _, _, .mem x X => .mem x X
  | _, _, .rel R xs => .rel (.old R) xs
  | _, _, .setPred P Xs => .setPred P Xs
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (restrictToCopy0 k φ) (restrictToCopy0 k ψ)
  | m, _, .ex φ =>
      .ex (.and (.rel (.copy 0) ![Fin.last m, Fin.last m]) (restrictToCopy0 k φ))
  | _, n, .exSet φ =>
      .exSet (.and (inLayer0Formula k (Fin.last n)) (restrictToCopy0 k φ))

private theorem snoc_elim0_0 {α : Type*} (x : α) :
    Fin.snoc (α := fun _ ↦ α) Fin.elim0 x 0 = x :=
  Fin.snoc_last (α := fun _ ↦ α) x Fin.elim0

private theorem snoc2_0 {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x) y 0 = x := by
  change Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x) y (0 : Fin 1).castSucc = x
  rw [Fin.snoc_castSucc (α := fun _ ↦ α)]
  exact snoc_elim0_0 x

private theorem snoc2_1 {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x) y 1 = y :=
  Fin.snoc_last (α := fun _ ↦ α) y (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x)

private theorem snoc_vec1_0 {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) ![x] y 0 = x := by
  change Fin.snoc (α := fun _ ↦ α) ![x] y (0 : Fin 1).castSucc = x
  rw [Fin.snoc_castSucc (α := fun _ ↦ α)]
  rfl

private theorem snoc_vec1_1 {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) ![x] y 1 = y :=
  Fin.snoc_last (α := fun _ ↦ α) y ![x]

/-- Exact semantics of `inLayer0Formula`: set `V X` is contained in copy layer `0`. -/
theorem realize_inLayer0Formula {L : ExtVocab} (A : ExtStructure.{u} L) (k : ℕ)
    {m n : ℕ} (X : Fin n) (v : Fin m → (A.copy k).Univ)
    (V : Fin n → Set (A.copy k).Univ) :
    (inLayer0Formula k X).Realize (A.copy k) v V ↔ ∀ p ∈ V X, p.2 = 0 := by
  simp only [inLayer0Formula, MSOFormula.realize_all, MSOFormula.realize_imp,
    MSOFormula.realize_mem]
  refine forall_congr' fun p ↦ ?_
  rw [Fin.snoc_last (α := fun _ ↦ (A.copy k).Univ)]
  refine imp_congr_right fun _ ↦ ?_
  change (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) v p (Fin.last m)).2 = 0 ∧
      (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) v p (Fin.last m)).2 = 0 ∧
      (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) v p (Fin.last m)).1 =
        (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) v p (Fin.last m)).1 ↔ p.2 = 0
  rw [Fin.snoc_last (α := fun _ ↦ (A.copy k).Univ)]
  simp

/-- Exact semantics of `restrictToCopy0`: evaluating `restrictToCopy0 k φ` on layer-`0` elements
and layer-`0` subsets in `A.copy k` is equivalent to evaluating `φ` in `A`. -/
theorem realize_restrictToCopy0 {L : ExtVocab} (A : ExtStructure.{u} L) (k : ℕ)
    {m n : ℕ} (φ : MSOFormula L m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (restrictToCopy0 k φ).Realize (A.copy k)
        (fun i ↦ ((v i, (0 : Fin (k + 1))) : (A.copy k).Univ))
        (fun j ↦ (fun a ↦ ((a, (0 : Fin (k + 1))) : (A.copy k).Univ)) '' V j) ↔
      φ.Realize A v V := by
  induction φ with
  | eq x y =>
    change ((v x, (0 : Fin (k + 1))) = (v y, (0 : Fin (k + 1)))) ↔ v x = v y
    simp
  | mem x X =>
    change (v x, (0 : Fin (k + 1))) ∈ (fun a ↦ (a, (0 : Fin (k + 1)))) '' V X ↔ v x ∈ V X
    simp
  | rel R xs =>
    change ((∀ j, (v (xs j), (0 : Fin (k + 1))).2 = 0) ∧
      A.relMap R (fun j ↦ (v (xs j), (0 : Fin (k + 1))).1)) ↔ A.relMap R (v ∘ xs)
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ rfl, h⟩⟩
  | setPred P Xs =>
    change ((∀ j, ∀ p ∈ (fun a ↦ (a, (0 : Fin (k + 1)))) '' V (Xs j), p.2 = 0) ∧
      A.setPredMap P (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈
        (fun a ↦ (a, (0 : Fin (k + 1)))) '' V (Xs j)})) ↔ A.setPredMap P (V ∘ Xs)
    have h1 : ∀ j, ∀ p ∈ (fun a ↦ (a, (0 : Fin (k + 1)))) '' V (Xs j), p.2 = 0 := by
      rintro j _ ⟨a, _, rfl⟩; rfl
    have h2 : (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈
        (fun a ↦ (a, (0 : Fin (k + 1)))) '' V (Xs j)}) = V ∘ Xs := by
      funext j; ext a; simp [Function.comp]
    rw [h2]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h1, h⟩⟩
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ v V) (ih₂ v V)
  | @ex m' n' φ ih =>
    let emb : A.Univ → (A.copy k).Univ := fun a ↦ (a, (0 : Fin (k + 1)))
    have hv_eq : (fun i ↦ ((v i, (0 : Fin (k + 1))) : (A.copy k).Univ)) = emb ∘ v := rfl
    change (MSOFormula.ex (.and (.rel (AddCopiesRel.copy 0) ![Fin.last m', Fin.last m'])
        (restrictToCopy0 k φ))).Realize (A.copy k) (emb ∘ v) (fun j ↦ emb '' V j) ↔ _
    rw [MSOFormula.realize_ex]
    constructor
    · rintro ⟨p, hp⟩
      rcases (MSOFormula.realize_and (A.copy k) _ _ _ _).1 hp with ⟨hp0, hφ⟩
      let p' : A.Univ × Fin (k + 1) := p
      have hp2 : p'.2 = 0 := by
        have hlast := Fin.snoc_last (α := fun _ ↦ (A.copy k).Univ) p (emb ∘ v)
        change (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) p (Fin.last m')).2 = 0 ∧ _ at hp0
        rw [hlast] at hp0
        exact hp0.1
      have hpeq : p = emb p'.1 := Prod.ext rfl hp2
      refine ⟨p'.1, (ih (Fin.snoc (α := fun _ ↦ A.Univ) v p'.1) V).1 ?_⟩
      have hvec : emb ∘ Fin.snoc (α := fun _ ↦ A.Univ) v p'.1 =
          Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) p := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · dsimp only [Function.comp]
          rw [Fin.snoc_last (α := fun _ ↦ (A.copy k).Univ),
              Fin.snoc_last (α := fun _ ↦ A.Univ)]
          exact hpeq.symm
        · intro j
          dsimp only [Function.comp]
          rw [Fin.snoc_castSucc (α := fun _ ↦ (A.copy k).Univ),
              Fin.snoc_castSucc (α := fun _ ↦ A.Univ)]
          rfl
      change (restrictToCopy0 k φ).Realize (A.copy k)
        (emb ∘ Fin.snoc (α := fun _ ↦ A.Univ) v p'.1) (fun j ↦ emb '' V j)
      rwa [hvec]
    · rintro ⟨a, hφ⟩
      refine ⟨emb a, (MSOFormula.realize_and (A.copy k) _ _ _ _).2 ⟨?_, ?_⟩⟩
      · have hlast := Fin.snoc_last (α := fun _ ↦ (A.copy k).Univ) (emb a) (emb ∘ v)
        change (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) (emb a) (Fin.last m')).2 = 0 ∧
            (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) (emb a) (Fin.last m')).2 = 0 ∧
            (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) (emb a) (Fin.last m')).1 =
              (Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) (emb a) (Fin.last m')).1
        rw [hlast]
        exact ⟨rfl, rfl, rfl⟩
      · have hvec : Fin.snoc (α := fun _ ↦ (A.copy k).Univ) (emb ∘ v) (emb a) =
            emb ∘ Fin.snoc (α := fun _ ↦ A.Univ) v a := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · dsimp only [Function.comp]
            rw [Fin.snoc_last (α := fun _ ↦ (A.copy k).Univ),
                Fin.snoc_last (α := fun _ ↦ A.Univ)]
          · intro j
            dsimp only [Function.comp]
            rw [Fin.snoc_castSucc (α := fun _ ↦ (A.copy k).Univ),
                Fin.snoc_castSucc (α := fun _ ↦ A.Univ)]
            rfl
        rw [hvec]
        exact (ih (Fin.snoc (α := fun _ ↦ A.Univ) v a) V).2 hφ
  | @exSet m' n' φ ih =>
    let emb : A.Univ → (A.copy k).Univ := fun a ↦ (a, (0 : Fin (k + 1)))
    change (MSOFormula.exSet (.and (inLayer0Formula k (Fin.last n'))
        (restrictToCopy0 k φ))).Realize (A.copy k) (emb ∘ v) (fun j ↦ emb '' V j) ↔ _
    rw [MSOFormula.realize_exSet]
    constructor
    · rintro ⟨S, hS⟩
      rcases (MSOFormula.realize_and (A.copy k) _ _ _ _).1 hS with ⟨hS0, hφ⟩
      have hS0' : ∀ p ∈ S, p.2 = 0 := by
        have h := (realize_inLayer0Formula A k (Fin.last n') _ _).1 hS0
        rwa [Fin.snoc_last (α := fun _ ↦ Set (A.copy k).Univ)] at h
      let S₀ : Set A.Univ := {a : A.Univ | emb a ∈ S}
      have hSeq : S = emb '' S₀ := by
        ext ⟨a, i⟩
        constructor
        · intro hmem
          have hi : i = 0 := hS0' (a, i) hmem
          subst hi
          exact ⟨a, hmem, rfl⟩
        · rintro ⟨b, hb, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact hb
      refine ⟨S₀, (ih v (Fin.snoc (α := fun _ ↦ Set A.Univ) V S₀)).1 ?_⟩
      have hvec : Fin.snoc (α := fun _ ↦ Set (A.copy k).Univ) (fun j ↦ emb '' V j) S =
          fun j ↦ emb '' Fin.snoc (α := fun _ ↦ Set A.Univ) V S₀ j := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.snoc_last (α := fun _ ↦ Set (A.copy k).Univ),
              Fin.snoc_last (α := fun _ ↦ Set A.Univ)]
          exact hSeq
        · intro i
          rw [Fin.snoc_castSucc (α := fun _ ↦ Set (A.copy k).Univ),
              Fin.snoc_castSucc (α := fun _ ↦ Set A.Univ)]
      rwa [← hvec]
    · rintro ⟨S₀, hφ⟩
      refine ⟨emb '' S₀, (MSOFormula.realize_and (A.copy k) _ _ _ _).2 ⟨?_, ?_⟩⟩
      · refine (realize_inLayer0Formula A k (Fin.last n') _ _).2 ?_
        intro p hmem
        rw [Fin.snoc_last (α := fun _ ↦ Set (A.copy k).Univ)] at hmem
        rcases hmem with ⟨a, _, rfl⟩
        rfl
      · have hvec : Fin.snoc (α := fun _ ↦ Set (A.copy k).Univ) (fun j ↦ emb '' V j) (emb '' S₀) =
            fun j ↦ emb '' Fin.snoc (α := fun _ ↦ Set A.Univ) V S₀ j := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last (α := fun _ ↦ Set (A.copy k).Univ),
                Fin.snoc_last (α := fun _ ↦ Set A.Univ)]
          · intro i
            rw [Fin.snoc_castSucc (α := fun _ ↦ Set (A.copy k).Univ),
                Fin.snoc_castSucc (α := fun _ ↦ Set A.Univ)]
        rw [hvec]
        exact (ih v (Fin.snoc (α := fun _ ↦ Set A.Univ) V S₀)).2 hφ

/-! ### Filtering Sentence `χ` and Parametric Overlay Transduction (`main.tex:537-552`) -/

/-- Filtering sentence `χ` over `setColorVocab` ensuring that the structure is laminar and the
32-colouring assigns a unique `(i, r)` to every `X ∈ ℱ` with pairwise distinct leaders per `i`
(`main.tex:539`). -/
def filterLeaderSentence : MSOSentence setColorVocab :=
  let existsLeader : MSOFormula setColorVocab 0 1 :=
    .ex (.bigOr ((List.finRange 17).map fun i ↦ leaderFormula i))
  let uniqueLeader : MSOFormula setColorVocab 0 1 :=
    .all (.all (.bigAnd ((List.finRange 17).flatMap fun i ↦
      (List.finRange 17).map fun j ↦
        .imp (.and ((leaderFormula i).rename ![0] ![0]) ((leaderFormula j).rename ![1] ![0]))
          (if i = j then .eq 0 1 else .falsum))))
  let distinctLeaders : MSOSentence setColorVocab :=
    .allSet (.allSet (.imp
      (.and (.and (liftToSetColor (setMemFormula 0)) (liftToSetColor (setMemFormula 1)))
        (.not (.eqSet 0 1)))
      (.all (.bigAnd ((List.finRange 17).map fun i ↦
        .not (.and ((leaderFormula i).rename ![0] ![0]) ((leaderFormula i).rename ![0] ![1])))))))
  .and (.and (liftToSetColor isLaminarFormula)
    (.allSet (.imp (liftToSetColor (setMemFormula 0)) (.and existsLeader uniqueLeader))))
    distinctLeaders

/-- Lift a formula over `setColorVocab` into `(setVocab.sum Ω).addColors 32`. -/
def liftSetColorToSum (Ω : ExtVocab) {m n : ℕ} (φ : MSOFormula setColorVocab m n) :
    MSOFormula ((setVocab.sum Ω).addColors 32) m n :=
  φ.mapVocab
    { rel := fun {k} (R : AddColorsRel setVocab 32 k) ↦
        match R with
        | .old R => nomatch R
        | .col i => AddColorsRel.col i
      setPred := fun P ↦ Sum.inl P }

/-- Realization formula `real(x, X)` over the 16-copy vocabulary (`main.tex:546`):
`X` is a layer-`0` set and `x` is the `i`-th copy of the leader `r` of `X`. -/
def realizationFormula (Ω : ExtVocab) :
    MSOFormula (((setVocab.sum Ω).addColors 32).addCopies 16) 1 1 :=
  .and (inLayer0Formula 16 0)
    (.ex (.bigOr ((List.finRange 17).map fun i ↦
      .and
        ((restrictToCopy0 16 (liftSetColorToSum Ω (leaderFormula i))).rename ![1] ![0])
        (.rel (.copy i) ![0, 1]))))

/-- Step 4 interpretation for the parametric overlay transduction from
`((setVocab.sum Ω).addColors 32).addCopies 16` to `(setVocab.sum Ω).sum treeLeaderVocab`. -/
def parametricOverlayInterp (Ω : ExtVocab) :
    MSOInterpretation (((setVocab.sum Ω).addColors 32).addCopies 16)
      ((setVocab.sum Ω).sum treeLeaderVocab) where
  domain := .exSet (realizationFormula Ω)
  relFormula
    | Sum.inl R => .rel (AddCopiesRel.old (AddColorsRel.old R)) _root_.id
    | Sum.inr .desc =>
      .exSet (.exSet (.and
        (.and ((realizationFormula Ω).rename ![0] ![0])
          ((realizationFormula Ω).rename ![1] ![1]))
        (.subset 0 1)))
    | Sum.inr .repLeaf =>
      .bigOr ((List.finRange 17).map fun i ↦ .rel (.copy i) ![1, 0])
  setPredFormula
    | Sum.inl P => .setPred P _root_.id
    | Sum.inr P => nomatch P

/-- Parametric 4-step overlay `MSO`-transduction (`main.tex:537-552`) carrying an arbitrary extra
vocabulary `Ω` on `U` together with `{desc, repLeaf}` on the laminar tree `T`. -/
def laminarOverlayWithLeaderTransduction (Ω : ExtVocab) :
    MSOTransduction (setVocab.sum Ω) ((setVocab.sum Ω).sum treeLeaderVocab) :=
  .cons (.colouring (setVocab.sum Ω) 32)
    (.cons (.filtering (liftSetColorToSum Ω filterLeaderSentence))
      (.cons (.copying ((setVocab.sum Ω).addColors 32) 16)
        (.single (.interpretation (parametricOverlayInterp Ω)))))

/-- Laminar tree `{desc, repLeaf}` structure for a given leader function `lead : L.Node → U`. -/
@[expose] def laminarTreeWithLeaderStruct {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (lead : L.Node → U) : ExtStructure.{u} treeLeaderVocab where
  Univ := L.Node
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => L.laminarTree.desc (xs 0) (xs 1)
    | .repLeaf, xs => xs 0 = L.leafEmb (lead (xs 1))
  setPredMap P := nomatch P

/-! ### Exact Semantics of `liftSetColorToSum`, `filterLeaderSentence`, and `realizationFormula` -/

private theorem realize_liftSetColorToSum {Ω : ExtVocab}
    (A : ExtStructure.{u} (setVocab.sum Ω)) (cs : Fin 32 → Set A.Univ)
    {m n : ℕ} (φ : MSOFormula setColorVocab m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (liftSetColorToSum Ω φ).Realize (A.withColors cs) v V ↔
      φ.Realize ((reductLeft A).withColors cs) v V := by
  induction φ with
  | eq x y => rfl
  | mem x X => rfl
  | rel R xs =>
    cases R with
    | old R => exact nomatch R
    | col i => rfl
  | setPred P Xs => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex φ ih => exact exists_congr fun a ↦ ih (Fin.snoc v a) V
  | exSet φ ih => exact exists_congr fun S ↦ ih v (Fin.snoc V S)

private def extIsoWithColorsOfSetPredEq (A : ExtStructure.{u} setVocab)
    [DecidableEq A.Univ] (L : LaminarSystem A.Univ)
    (hL : ∀ X : Set A.Univ, A.setPredMap .set ![X] ↔ ∃ F ∈ L.family, (F : Set A.Univ) = X)
    (cs : Fin 32 → Set A.Univ) :
    ExtIso (A.withColors cs) (L.toExtStructure.withColors cs) where
  toEquiv := Equiv.refl A.Univ
  map_rel R xs := by
    cases R with
    | old R => exact nomatch R
    | col i => rfl
  map_setPred P Xs := by
    cases P
    have hXs : (fun i : Fin 1 ↦ (Equiv.refl A.Univ) '' Xs i) = ![Xs 0] := by
      funext i; fin_cases i; exact Set.image_id _
    have hXs2 : Xs = ![Xs 0] := by funext i; fin_cases i; rfl
    change (∃ F ∈ L.family, (F : Set A.Univ) = (fun i ↦ Equiv.refl A.Univ '' Xs i) 0) ↔
      A.setPredMap .set Xs
    rw [hXs, hXs2]
    exact (hL (Xs 0)).symm

private theorem realize_vec_iff' {L : ExtVocab} {A : ExtStructure.{u} L} {m n : ℕ}
    {φ : MSOFormula L m n} {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) :
    φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv hV; rfl

private theorem realize_of_setPred_iff (A : ExtStructure.{u} setVocab)
    [DecidableEq A.Univ] (L : LaminarSystem A.Univ)
    (hL : ∀ X : Set A.Univ, A.setPredMap .set ![X] ↔ ∃ F ∈ L.family, (F : Set A.Univ) = X)
    (cs : Fin 32 → Set A.Univ) {m n : ℕ} (φ : MSOFormula setColorVocab m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    φ.Realize (A.withColors cs) v V ↔ φ.Realize (L.toExtStructure.withColors cs) v V := by
  have h := MSOFormula.realize_iff_of_iso (extIsoWithColorsOfSetPredEq A L hL cs) φ v V
  have hv : (extIsoWithColorsOfSetPredEq A L hL cs).toEquiv ∘ v = v := rfl
  have hV : (fun j ↦ (extIsoWithColorsOfSetPredEq A L hL cs).toEquiv '' V j) = V := by
    funext j; exact Set.image_id _
  exact h.symm.trans (realize_vec_iff' hv hV)

/-- Exact semantics of `filterLeaderSentence` on a coloured `{SET}`-structure. -/
theorem models_filterLeaderSentence_iff (A : ExtStructure.{u} setVocab)
    (cs : Fin 32 → Set A.Univ) :
    filterLeaderSentence.Models (A.withColors cs) ↔
      ∃ (_ : DecidableEq A.Univ) (L : LaminarSystem A.Univ),
        (∀ X : Set A.Univ, A.setPredMap .set ![X] ↔ ∃ F ∈ L.family, (F : Set A.Univ) = X) ∧
        (∀ F : L.Node, ∃! p : Fin 17 × A.Univ,
          (leaderFormula p.1).Realize (L.toExtStructure.withColors cs)
            ![p.2] ![(F.1 : Set A.Univ)]) ∧
        (∀ (i : Fin 17) (F₁ F₂ : L.Node) (r : A.Univ),
          (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![(F₁.1 : Set A.Univ)] →
          (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![(F₂.1 : Set A.Univ)] →
          F₁ = F₂) := by
  simp only [MSOFormula.models_iff_realize, filterLeaderSentence, MSOFormula.realize_and,
    MSOFormula.realize_allSet, MSOFormula.realize_all, MSOFormula.realize_ex,
    MSOFormula.realize_imp, MSOFormula.realize_not, MSOFormula.realize_eqSet,
    MSOFormula.realize_bigOr, MSOFormula.realize_bigAnd,
    List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  have hlam : (liftToSetColor isLaminarFormula).Realize (A.withColors cs) Fin.elim0 Fin.elim0 ↔
      isLaminarFormula.Models A :=
    realize_liftToSetColor A cs isLaminarFormula Fin.elim0 Fin.elim0
  have hmem1 : ∀ (X : Set A.Univ),
      (liftToSetColor (setMemFormula 0)).Realize (A.withColors cs) Fin.elim0
          (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 X) ↔
        A.setPredMap .set ![X] := by
    intro X
    refine (realize_liftToSetColor A cs (setMemFormula 0) Fin.elim0 _).trans ?_
    rw [realize_setMem, snoc_elim0_0]
  have hmem20 : ∀ (X₁ X₂ : Set A.Univ),
      (liftToSetColor (setMemFormula 0)).Realize (A.withColors cs) Fin.elim0
          (Fin.snoc (α := fun _ ↦ Set A.Univ)
            (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 X₁) X₂) ↔
        A.setPredMap .set ![X₁] := by
    intro X₁ X₂
    refine (realize_liftToSetColor A cs (setMemFormula 0) Fin.elim0 _).trans ?_
    rw [realize_setMem, snoc2_0]
  have hmem21 : ∀ (X₁ X₂ : Set A.Univ),
      (liftToSetColor (setMemFormula 1)).Realize (A.withColors cs) Fin.elim0
          (Fin.snoc (α := fun _ ↦ Set A.Univ)
            (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 X₁) X₂) ↔
        A.setPredMap .set ![X₂] := by
    intro X₁ X₂
    refine (realize_liftToSetColor A cs (setMemFormula 1) Fin.elim0 _).trans ?_
    rw [realize_setMem, snoc2_1]
  constructor
  · rintro ⟨⟨hlamA, huniqA⟩, hdistA⟩
    rw [hlam, models_isLaminarFormula_iff] at hlamA
    rcases hlamA with ⟨hdec, L, hL⟩
    let _ : DecidableEq A.Univ := hdec
    refine ⟨hdec, L, hL, ?_, ?_⟩
    · intro F
      have hFmem : (liftToSetColor (setMemFormula 0)).Realize (A.withColors cs) Fin.elim0
          (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 (F.1 : Set A.Univ)) :=
        (hmem1 _).2 ((hL _).2 ⟨F.1, F.2, rfl⟩)
      rcases huniqA (F.1 : Set A.Univ) hFmem with ⟨⟨r, _, ⟨i, rfl⟩, hlead⟩, hunq⟩
      have hlead' : (leaderFormula i).Realize (L.toExtStructure.withColors cs)
          ![r] ![(F.1 : Set A.Univ)] :=
        (realize_of_setPred_iff A L hL cs _ _ _).1
          ((realize_vec_iff' (by funext j; fin_cases j; exact snoc_elim0_0 r)
            (by funext j; fin_cases j; exact snoc_elim0_0 _)).1 hlead)
      refine ⟨(i, r), hlead', ?_⟩
      rintro ⟨j, r'⟩ hj
      have hjA : (leaderFormula j).Realize (A.withColors cs) ![r'] ![(F.1 : Set A.Univ)] :=
        (realize_of_setPred_iff A L hL cs _ _ _).2 hj
      have hiA : (leaderFormula i).Realize (A.withColors cs) ![r] ![(F.1 : Set A.Univ)] :=
        (realize_of_setPred_iff A L hL cs _ _ _).2 hlead'
      have hcond := hunq r' r
        (.imp (.and ((leaderFormula j).rename ![0] ![0]) ((leaderFormula i).rename ![1] ![0]))
          (if j = i then .eq 0 1 else .falsum))
        ⟨j, i, rfl⟩
      simp only [MSOFormula.realize_imp, MSOFormula.realize_and, MSOFormula.realize_rename] at hcond
      have h1 : (leaderFormula j).Realize (A.withColors cs)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r') r ∘ ![0])
          (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 (F.1 : Set A.Univ) ∘ ![0]) :=
        (realize_vec_iff'
          (by funext a; fin_cases a; exact snoc2_0 r' r)
          (by funext a; fin_cases a; exact snoc_elim0_0 _)).2 hjA
      have h2 : (leaderFormula i).Realize (A.withColors cs)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r') r ∘ ![1])
          (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 (F.1 : Set A.Univ) ∘ ![0]) :=
        (realize_vec_iff'
          (by funext a; fin_cases a; exact snoc2_1 r' r)
          (by funext a; fin_cases a; exact snoc_elim0_0 _)).2 hiA
      have hres := hcond ⟨h1, h2⟩
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, MSOFormula.realize_eq] at hres
        exact Prod.ext hji hres
      · simp only [hji, ↓reduceIte, MSOFormula.realize_falsum] at hres
    · intro i F₁ F₂ r h1 h2
      by_contra hne
      have hXne : ¬ ((F₁.1 : Set A.Univ) = (F₂.1 : Set A.Univ)) :=
        fun heq ↦ hne (Subtype.ext (Finset.coe_injective heq))
      have hm1 := (hmem20 (F₁.1 : Set A.Univ) (F₂.1 : Set A.Univ)).2 ((hL _).2 ⟨F₁.1, F₁.2, rfl⟩)
      have hm2 := (hmem21 (F₁.1 : Set A.Univ) (F₂.1 : Set A.Univ)).2 ((hL _).2 ⟨F₂.1, F₂.2, rfl⟩)
      have hfor := hdistA (F₁.1 : Set A.Univ) (F₂.1 : Set A.Univ) ⟨⟨hm1, hm2⟩, hXne⟩ r
        (.not (.and ((leaderFormula i).rename ![0] ![0]) ((leaderFormula i).rename ![0] ![1])))
        ⟨i, rfl⟩
      simp only [MSOFormula.realize_not, MSOFormula.realize_and, MSOFormula.realize_rename] at hfor
      apply hfor
      refine ⟨(realize_vec_iff'
          (by funext a; fin_cases a; exact snoc_elim0_0 r)
          (by funext a; fin_cases a; exact snoc2_0 _ _)).2
            ((realize_of_setPred_iff A L hL cs _ _ _).2 h1),
        (realize_vec_iff'
          (by funext a; fin_cases a; exact snoc_elim0_0 r)
          (by funext a; fin_cases a; exact snoc2_1 _ _)).2
            ((realize_of_setPred_iff A L hL cs _ _ _).2 h2)⟩
  · rintro ⟨hdec, L, hL, huniq, hdist⟩
    let _ : DecidableEq A.Univ := hdec
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact hlam.2 ((models_isLaminarFormula_iff A).2 ⟨hdec, L, hL⟩)
    · intro X hXmem
      rcases (hL X).1 ((hmem1 X).1 hXmem) with ⟨F, hFmem, rfl⟩
      let N : L.Node := ⟨F, hFmem⟩
      rcases huniq N with ⟨⟨i₀, r₀⟩, hlead₀, hunq₀⟩
      refine ⟨?_, ?_⟩
      · refine ⟨r₀, leaderFormula i₀, ⟨i₀, rfl⟩, ?_⟩
        exact (realize_vec_iff'
          (by funext a; fin_cases a; exact snoc_elim0_0 r₀)
          (by funext a; fin_cases a; exact snoc_elim0_0 _)).2
            ((realize_of_setPred_iff A L hL cs _ _ _).2 hlead₀)
      · rintro r₁ r₂ _ ⟨i, j, rfl⟩
        simp only [MSOFormula.realize_imp, MSOFormula.realize_and, MSOFormula.realize_rename]
        rintro ⟨h1, h2⟩
        have h1L : (leaderFormula i).Realize (L.toExtStructure.withColors cs)
            ![r₁] ![(N.1 : Set A.Univ)] :=
          (realize_of_setPred_iff A L hL cs _ _ _).1
            ((realize_vec_iff'
              (by funext a; fin_cases a; exact snoc2_0 r₁ r₂)
              (by funext a; fin_cases a; exact snoc_elim0_0 _)).1 h1)
        have h2L : (leaderFormula j).Realize (L.toExtStructure.withColors cs)
            ![r₂] ![(N.1 : Set A.Univ)] :=
          (realize_of_setPred_iff A L hL cs _ _ _).1
            ((realize_vec_iff'
              (by funext a; fin_cases a; exact snoc2_1 r₁ r₂)
              (by funext a; fin_cases a; exact snoc_elim0_0 _)).1 h2)
        have heq1 : (i, r₁) = (i₀, r₀) := hunq₀ (i, r₁) h1L
        have heq2 : (j, r₂) = (i₀, r₀) := hunq₀ (j, r₂) h2L
        have hij : i = j := (congrArg Prod.fst heq1).trans (congrArg Prod.fst heq2).symm
        have hr12 : r₁ = r₂ := (congrArg Prod.snd heq1).trans (congrArg Prod.snd heq2).symm
        simp only [hij, ↓reduceIte, MSOFormula.realize_eq, snoc2_0, snoc2_1, hr12]
    · rintro X₁ X₂ ⟨⟨hm1, hm2⟩, hne⟩ r _ ⟨i, rfl⟩
      simp only [MSOFormula.realize_not, MSOFormula.realize_and, MSOFormula.realize_rename]
      rintro ⟨h1, h2⟩
      rcases (hL X₁).1 ((hmem20 X₁ X₂).1 hm1) with ⟨F₁, hF₁, rfl⟩
      rcases (hL X₂).1 ((hmem21 (F₁ : Set A.Univ) X₂).1 hm2) with ⟨F₂, hF₂, rfl⟩
      have h1L : (leaderFormula i).Realize (L.toExtStructure.withColors cs)
          ![r] ![(F₁ : Set A.Univ)] :=
        (realize_of_setPred_iff A L hL cs _ _ _).1
          ((realize_vec_iff'
            (by funext a; fin_cases a; exact snoc_elim0_0 r)
            (by funext a; fin_cases a; exact snoc2_0 _ _)).1 h1)
      have h2L : (leaderFormula i).Realize (L.toExtStructure.withColors cs)
          ![r] ![(F₂ : Set A.Univ)] :=
        (realize_of_setPred_iff A L hL cs _ _ _).1
          ((realize_vec_iff'
            (by funext a; fin_cases a; exact snoc_elim0_0 r)
            (by funext a; fin_cases a; exact snoc2_1 _ _)).1 h2)
      have hFeq : (⟨F₁, hF₁⟩ : L.Node) = ⟨F₂, hF₂⟩ := hdist i ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ r h1L h2L
      have hF12 : F₁ = F₂ := congrArg Subtype.val hFeq
      exact hne (congrArg (fun F : Finset A.Univ ↦ (F : Set A.Univ)) hF12)

private theorem realize_realizationFormula {Ω : ExtVocab}
    (A : ExtStructure.{u} (setVocab.sum Ω)) (cs : Fin 32 → Set A.Univ)
    (p : ((A.withColors cs).copy 16).Univ) (S : Set ((A.withColors cs).copy 16).Univ) :
    (realizationFormula Ω).Realize ((A.withColors cs).copy 16) ![p] ![S] ↔
      ∃ X : Set A.Univ, S = (fun a ↦ ((a, (0 : Fin 17)) : ((A.withColors cs).copy 16).Univ)) '' X ∧
        (leaderFormula p.2).Realize ((reductLeft A).withColors cs) ![p.1] ![X] := by
  simp only [realizationFormula, MSOFormula.realize_and, realize_inLayer0Formula,
    MSOFormula.realize_ex, MSOFormula.realize_bigOr, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨hS0, q, _, ⟨i, rfl⟩, hconj⟩
    simp only [MSOFormula.realize_and, MSOFormula.realize_rename] at hconj
    rcases hconj with ⟨hlead, hcopy⟩
    have hcopy' : p.2 = i ∧ q.2 = 0 ∧ p.1 = q.1 := by
      change (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q 0).2 = i ∧
        (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q 1).2 = 0 ∧
        (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q 0).1 =
          (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q 1).1 at hcopy
      rwa [snoc_vec1_0 p q, snoc_vec1_1 p q] at hcopy
    rcases hcopy' with ⟨rfl, hq2, hpq1⟩
    let X : Set A.Univ := {a : A.Univ | ((a, (0 : Fin 17)) : ((A.withColors cs).copy 16).Univ) ∈ S}
    have hSeq : S = (fun a ↦ ((a, (0 : Fin 17)) : ((A.withColors cs).copy 16).Univ)) '' X := by
      ext ⟨a, j⟩
      constructor
      · intro hmem
        have hj : j = 0 := hS0 (a, j) hmem
        subst hj; exact ⟨a, hmem, rfl⟩
      · rintro ⟨b, hb, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact hb
    refine ⟨X, hSeq, ?_⟩
    have hqeq : q = (p.1, 0) := Prod.ext hpq1.symm hq2
    have hlead1 : (restrictToCopy0 16 (liftSetColorToSum Ω (leaderFormula p.2))).Realize
        ((A.withColors cs).copy 16)
        (fun a ↦ ((![p.1] a, (0 : Fin 17)) : ((A.withColors cs).copy 16).Univ))
        (fun j ↦ (fun a ↦ ((a, (0 : Fin 17)) : ((A.withColors cs).copy 16).Univ)) '' ![X] j) :=
      (realize_vec_iff'
        (by funext a; fin_cases a; exact (snoc_vec1_1 p q).trans hqeq)
        (by funext j; fin_cases j; exact hSeq)).1 hlead
    exact (realize_liftSetColorToSum A cs (leaderFormula p.2) ![p.1] ![X]).1
      ((realize_restrictToCopy0 (A.withColors cs) 16 _ ![p.1] ![X]).1 hlead1)
  · rintro ⟨X, rfl, hlead⟩
    refine ⟨by rintro _ ⟨a, _, rfl⟩; rfl,
      ((p.1, (0 : Fin 17)) : ((A.withColors cs).copy 16).Univ), _, ⟨p.2, rfl⟩, ?_⟩
    simp only [MSOFormula.realize_and, MSOFormula.realize_rename]
    refine ⟨?_, ?_⟩
    · have h1 := (realize_restrictToCopy0 (A.withColors cs) 16
          (liftSetColorToSum Ω (leaderFormula p.2)) ![p.1] ![X]).2
        ((realize_liftSetColorToSum A cs (leaderFormula p.2) ![p.1] ![X]).2 hlead)
      exact (realize_vec_iff'
        (by funext a; fin_cases a; exact (snoc_vec1_1 p (p.1, 0)).symm)
        (by funext j; fin_cases j; rfl)).1 h1
    · let q₀ : ((A.withColors cs).copy 16).Univ := (p.1, 0)
      change (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q₀ 0).2 = p.2 ∧
        (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q₀ 1).2 = 0 ∧
        (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q₀ 0).1 =
          (Fin.snoc (α := fun _ ↦ ((A.withColors cs).copy 16).Univ) ![p] q₀ 1).1
      rw [snoc_vec1_0 p q₀, snoc_vec1_1 p q₀]
      exact ⟨rfl, rfl, rfl⟩

/-! ### Main Parametric Correctness, Overlay, and Specialization Theorems -/

/-- Exact characterization of `laminarOverlayWithLeaderTransduction Ω` on any structure whose
`{SET}`-reduct is a laminar set system `L`:
1. At least one output structure exists.
2. Every output `B` is isomorphic to `A.overlay (laminarTreeWithLeaderStruct L lead) L.leafEmb`
   for some leader function `lead : L.Node → A.Univ` satisfying `lead F ∈ F` and
   `lead (L.leafEmb u) = u`. -/
theorem laminarOverlayWithLeader_spec {Ω : ExtVocab}
    (A : ExtStructure.{u} (setVocab.sum Ω))
    [hdec : DecidableEq A.Univ] (L : LaminarSystem A.Univ)
    (hL : ∀ X : Set A.Univ, A.setPredMap (Sum.inl .set) ![X] ↔
      ∃ F ∈ L.family, (F : Set A.Univ) = X) :
    (∃ B, (laminarOverlayWithLeaderTransduction Ω).Relates A B) ∧
    (∀ B, (laminarOverlayWithLeaderTransduction Ω).Relates A B →
      ∃ lead : L.Node → A.Univ,
        (∀ F : L.Node, lead F ∈ F.1) ∧
        (∀ u : A.Univ, lead (L.leafEmb u) = u) ∧
        Nonempty (ExtIso (A.overlay (laminarTreeWithLeaderStruct L lead) L.leafEmb) B)) := by
  have hLred : ∀ X : Set A.Univ, (reductLeft A).setPredMap .set ![X] ↔
      ∃ F ∈ L.family, (F : Set A.Univ) = X := hL
  constructor
  · obtain ⟨P, cs, hid⟩ := exists_identifyingColouring L
    have hfilt : (liftSetColorToSum Ω filterLeaderSentence).Models (A.withColors cs) := by
      refine (realize_liftSetColorToSum A cs filterLeaderSentence Fin.elim0 Fin.elim0).2 ?_
      have hlm := lem_leaderFormula L hid
      refine (models_filterLeaderSentence_iff (reductLeft A) cs).2 ⟨‹DecidableEq A.Univ›, ?_⟩
      change ∃ L' : LaminarSystem A.Univ,
        (∀ X : Set A.Univ, (reductLeft A).setPredMap .set ![X] ↔
          ∃ F ∈ L'.family, (F : Set A.Univ) = X) ∧
        (∀ F : L'.Node, ∃! p : Fin 17 × A.Univ,
          (leaderFormula p.1).Realize (L'.toExtStructure.withColors cs)
            ![p.2] ![(F.1 : Set A.Univ)]) ∧
        (∀ (i : Fin 17) (F₁ F₂ : L'.Node) (r : A.Univ),
          (leaderFormula i).Realize (L'.toExtStructure.withColors cs) ![r] ![(F₁.1 : Set A.Univ)] →
          (leaderFormula i).Realize (L'.toExtStructure.withColors cs) ![r] ![(F₂.1 : Set A.Univ)] →
          F₁ = F₂)
      exact ⟨L, hLred, hlm.1, hlm.2⟩
    refine ⟨(parametricOverlayInterp Ω).apply ((A.withColors cs).copy 16), ?_⟩
    simp only [laminarOverlayWithLeaderTransduction, MSOTransduction.relates_cons,
      MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
      AtomicTransduction.relates_filtering, AtomicTransduction.relates_copying,
      AtomicTransduction.relates_interpretation]
    exact ⟨A.withColors cs, ⟨cs, rfl⟩, A.withColors cs, ⟨hfilt, rfl⟩,
      (A.withColors cs).copy 16, rfl, rfl⟩
  · intro B hrel
    simp only [laminarOverlayWithLeaderTransduction, MSOTransduction.relates_cons,
      MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
      AtomicTransduction.relates_filtering, AtomicTransduction.relates_copying,
      AtomicTransduction.relates_interpretation] at hrel
    rcases hrel with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, _, rfl, rfl⟩
    have hfilt' : filterLeaderSentence.Models ((reductLeft A).withColors cs) :=
      (realize_liftSetColorToSum A cs filterLeaderSentence Fin.elim0 Fin.elim0).1 hfilt
    rcases (models_filterLeaderSentence_iff (reductLeft A) cs).1 hfilt' with
      ⟨hdec', L', hL', huniq', hdist'⟩
    cases Subsingleton.elim hdec hdec'
    let _ : DecidableEq (reductLeft A).Univ := hdec
    have hfam : (L'.family : Finset (Finset A.Univ)) = L.family := by
      ext (F : Finset A.Univ)
      have h1 := (hL' (F : Set A.Univ)).symm.trans (hLred (F : Set A.Univ))
      constructor
      · intro hF
        rcases h1.1 ⟨F, hF, rfl⟩ with ⟨G, hG, hGF⟩
        exact (Finset.coe_injective hGF) ▸ hG
      · intro hF
        rcases h1.2 ⟨F, hF, rfl⟩ with ⟨G, hG, hGF⟩
        exact (Finset.coe_injective hGF) ▸ hG
    have hleadEq : ∀ (i : Fin 17) (r : A.Univ) (X : Set A.Univ),
        (leaderFormula i).Realize ((reductLeft A).withColors cs) ![r] ![X] ↔
          (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![X] :=
      fun i r X ↦ realize_of_setPred_iff (reductLeft A) L hLred cs (leaderFormula i) ![r] ![X]
    have hleadEq' : ∀ (i : Fin 17) (r : A.Univ) (X : Set A.Univ),
        (leaderFormula i).Realize ((reductLeft A).withColors cs) ![r] ![X] ↔
          (leaderFormula i).Realize (L'.toExtStructure.withColors cs) ![r] ![X] :=
      fun i r X ↦ realize_of_setPred_iff (reductLeft A) L' hL' cs (leaderFormula i) ![r] ![X]
    have huniq : ∀ F : L.Node, ∃! p : Fin 17 × A.Univ,
        (leaderFormula p.1).Realize (L.toExtStructure.withColors cs)
          ![p.2] ![(F.1 : Set A.Univ)] := by
      intro F
      have hF' : F.1 ∈ L'.family := hfam.symm ▸ F.2
      rcases huniq' ⟨F.1, hF'⟩ with ⟨p, hp, hpuniq⟩
      refine ⟨p, (hleadEq p.1 p.2 _).1 ((hleadEq' p.1 p.2 _).2 hp), fun q hq ↦ ?_⟩
      exact hpuniq q ((hleadEq' q.1 q.2 _).1 ((hleadEq q.1 q.2 _).2 hq))
    have hdist : ∀ (i : Fin 17) (F₁ F₂ : L.Node) (r : A.Univ),
        (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![(F₁.1 : Set A.Univ)] →
        (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![(F₂.1 : Set A.Univ)] →
        F₁ = F₂ := by
      intro i F₁ F₂ r h1 h2
      have h1' : (leaderFormula i).Realize (L'.toExtStructure.withColors cs)
          ![r] ![(F₁.1 : Set A.Univ)] := (hleadEq' i r _).1 ((hleadEq i r _).2 h1)
      have h2' : (leaderFormula i).Realize (L'.toExtStructure.withColors cs)
          ![r] ![(F₂.1 : Set A.Univ)] := (hleadEq' i r _).1 ((hleadEq i r _).2 h2)
      have heq : (⟨F₁.1, hfam.symm ▸ F₁.2⟩ : L'.Node) = ⟨F₂.1, hfam.symm ▸ F₂.2⟩ :=
        hdist' i ⟨F₁.1, hfam.symm ▸ F₁.2⟩ ⟨F₂.1, hfam.symm ▸ F₂.2⟩ r h1' h2'
      exact Subtype.ext (congrArg (fun N : L'.Node ↦ (N.1 : Finset A.Univ)) heq)
    -- Define the canonical leader pair `(idx F, lead F)` for each `F : L.Node`.
    let pairOf : L.Node → Fin 17 × A.Univ := fun F ↦ (huniq F).choose
    have hpairSpec : ∀ F : L.Node,
        (leaderFormula (pairOf F).1).Realize (L.toExtStructure.withColors cs)
          ![(pairOf F).2] ![(F.1 : Set A.Univ)] :=
      fun F ↦ (huniq F).choose_spec.1
    have hpairUniq : ∀ (F : L.Node) (p : Fin 17 × A.Univ),
        (leaderFormula p.1).Realize (L.toExtStructure.withColors cs) ![p.2] ![(F.1 : Set A.Univ)] →
        p = pairOf F :=
      fun F p hp ↦ (huniq F).choose_spec.2 p hp
    let lead : L.Node → A.Univ := fun F ↦ (pairOf F).2
    have hlead_mem : ∀ F : L.Node, lead F ∈ F.1 := fun F ↦
      (leaderFormula_mem_set L cs (pairOf F).1 (pairOf F).2 (F.1 : Set A.Univ) (hpairSpec F)).2
    have hpair_leaf : ∀ u : A.Univ, pairOf (L.leafEmb u) = (0, u) := by
      intro u
      have h0 : (leaderFormula 0).Realize (L.toExtStructure.withColors cs)
          ![u] ![((L.leafEmb u).1 : Set A.Univ)] :=
        (realize_leaderFormula_zero L cs u _).2 (Finset.coe_singleton u)
      exact (hpairUniq (L.leafEmb u) (0, u) h0).symm
    have hlead_leaf : ∀ u : A.Univ, lead (L.leafEmb u) = u :=
      fun u ↦ congrArg Prod.snd (hpair_leaf u)
    have hpair_idx0_iff : ∀ F : L.Node, (pairOf F).1 = 0 ↔ ∃ u : A.Univ, F = L.leafEmb u := by
      intro F
      constructor
      · intro h0
        have hspec := hpairSpec F
        rw [h0, realize_leaderFormula_zero] at hspec
        refine ⟨(pairOf F).2, Subtype.ext (Finset.coe_injective ?_)⟩
        exact hspec.trans (Finset.coe_singleton (pairOf F).2).symm
      · rintro ⟨u, rfl⟩
        exact congrArg Prod.fst (hpair_leaf u)
    -- Build the bijection `e : L.Node ≃ ((parametricOverlayInterp Ω).apply ...).Univ`.
    let outStruct := (parametricOverlayInterp Ω).apply ((A.withColors cs).copy 16)
    let emb0 : A.Univ → ((A.withColors cs).copy 16).Univ := fun a ↦ (a, (0 : Fin 17))
    have hdom_mem : ∀ F : L.Node,
        (parametricOverlayInterp Ω).domain.Realize ((A.withColors cs).copy 16)
          ![(((pairOf F).2, (pairOf F).1) : ((A.withColors cs).copy 16).Univ)] Fin.elim0 := by
      intro F
      simp only [parametricOverlayInterp, MSOFormula.realize_exSet]
      refine ⟨emb0 '' (F.1 : Set A.Univ), ?_⟩
      refine (realize_vec_iff' rfl
        (show Fin.snoc (α := fun _ ↦ Set ((A.withColors cs).copy 16).Univ)
            Fin.elim0 (emb0 '' (F.1 : Set A.Univ)) = ![emb0 '' (F.1 : Set A.Univ)] by
          funext j; fin_cases j; exact snoc_elim0_0 _)).2 ?_
      exact (realize_realizationFormula A cs (((pairOf F).2, (pairOf F).1))
        (emb0 '' (F.1 : Set A.Univ))).2
        ⟨(F.1 : Set A.Univ), rfl, (hleadEq _ _ _).2 (hpairSpec F)⟩
    have hreal_iff : ∀ (p : ((A.withColors cs).copy 16).Univ)
        (S : Set ((A.withColors cs).copy 16).Univ),
        (realizationFormula Ω).Realize ((A.withColors cs).copy 16) ![p] ![S] ↔
          ∃ F : L.Node, S = emb0 '' (F.1 : Set A.Univ) ∧
            p = (((pairOf F).2, (pairOf F).1) : ((A.withColors cs).copy 16).Univ) := by
      intro p S
      rw [realize_realizationFormula]
      constructor
      · rintro ⟨X, rfl, hleadA⟩
        have hleadL := (hleadEq p.2 p.1 X).1 hleadA
        rcases (leaderFormula_mem_set L cs p.2 p.1 X hleadL).1 with ⟨F, rfl⟩
        have hpeq : (p.2, p.1) = pairOf F := hpairUniq F (p.2, p.1) hleadL
        refine ⟨F, rfl, Prod.ext (congrArg Prod.snd hpeq) (congrArg Prod.fst hpeq)⟩
      · rintro ⟨F, rfl, rfl⟩
        exact ⟨(F.1 : Set A.Univ), rfl, (hleadEq _ _ _).2 (hpairSpec F)⟩
    let toOut : L.Node → outStruct.Univ :=
      fun F ↦ ⟨(((pairOf F).2, (pairOf F).1) : ((A.withColors cs).copy 16).Univ), hdom_mem F⟩
    have htoOut_inj : Function.Injective toOut := by
      intro F₁ F₂ heq
      have hpair : ((pairOf F₁).2, (pairOf F₁).1) = ((pairOf F₂).2, (pairOf F₂).1) :=
        congrArg Subtype.val heq
      have h1 : (pairOf F₁).1 = (pairOf F₂).1 := congrArg Prod.snd hpair
      have h2 : (pairOf F₁).2 = (pairOf F₂).2 := congrArg Prod.fst hpair
      exact hdist (pairOf F₁).1 F₁ F₂ (pairOf F₁).2 (hpairSpec F₁)
        (by rw [h1, h2]; exact hpairSpec F₂)
    have htoOut_surj : Function.Surjective toOut := by
      rintro ⟨p, hp⟩
      simp only [parametricOverlayInterp, MSOFormula.realize_exSet] at hp
      rcases hp with ⟨S, hS⟩
      have hS' := (realize_vec_iff' rfl
        (show Fin.snoc (α := fun _ ↦ Set ((A.withColors cs).copy 16).Univ) Fin.elim0 S = ![S] by
          funext j; fin_cases j; exact snoc_elim0_0 S)).1 hS
      rcases (hreal_iff p S).1 hS' with ⟨F, _, rfl⟩
      exact ⟨F, rfl⟩
    let eEquiv : L.Node ≃ outStruct.Univ := Equiv.ofBijective toOut ⟨htoOut_inj, htoOut_surj⟩
    refine ⟨lead, hlead_mem, hlead_leaf, ⟨{
      toEquiv := eEquiv
      map_rel := fun R xs ↦ by
        cases R with
        | inl R =>
          change ((∀ j, ((pairOf (xs j)).2, (pairOf (xs j)).1).2 = 0) ∧
              A.relMap R (fun j ↦ ((pairOf (xs j)).2, (pairOf (xs j)).1).1)) ↔
            ∃ ys : Fin _ → A.Univ, L.leafEmb ∘ ys = xs ∧ A.relMap R ys
          constructor
          · rintro ⟨h0, hA⟩
            refine ⟨fun j ↦ (pairOf (xs j)).2, ?_, hA⟩
            funext j
            rcases (hpair_idx0_iff (xs j)).1 (h0 j) with ⟨u, hu⟩
            simp [hu, hpair_leaf]
          · rintro ⟨ys, rfl, hA⟩
            have h0 : ∀ j, (pairOf (L.leafEmb (ys j))).1 = 0 :=
              fun j ↦ congrArg Prod.fst (hpair_leaf (ys j))
            have h1 : (fun j ↦ (pairOf (L.leafEmb (ys j))).2) = ys := by
              funext j; exact congrArg Prod.snd (hpair_leaf (ys j))
            exact ⟨h0, by simpa [h1] using hA⟩
        | inr R =>
          cases R with
          | desc =>
            change ((parametricOverlayInterp Ω).relFormula (Sum.inr .desc)).Realize
                ((A.withColors cs).copy 16) (fun j ↦ (eEquiv (xs j)).1) Fin.elim0 ↔
              L.laminarTree.desc (xs 0) (xs 1)
            simp only [parametricOverlayInterp, MSOFormula.realize_exSet, MSOFormula.realize_and,
              MSOFormula.realize_rename, MSOFormula.realize_subset, snoc2_0, snoc2_1]
            constructor
            · rintro ⟨S₁, S₂, ⟨hr1, hr2⟩, hsub⟩
              have hr1' := (hreal_iff (eEquiv (xs 0)).1 S₁).1
                ((realize_vec_iff' (by funext a; fin_cases a; rfl)
                  (by funext j; fin_cases j; exact snoc2_0 S₁ S₂)).1 hr1)
              have hr2' := (hreal_iff (eEquiv (xs 1)).1 S₂).1
                ((realize_vec_iff' (by funext a; fin_cases a; rfl)
                  (by funext j; fin_cases j; exact snoc2_1 S₁ S₂)).1 hr2)
              rcases hr1' with ⟨F₁, rfl, hpeq1⟩
              rcases hr2' with ⟨F₂, rfl, hpeq2⟩
              have hF1 : xs 0 = F₁ := htoOut_inj (Subtype.ext hpeq1)
              have hF2 : xs 1 = F₂ := htoOut_inj (Subtype.ext hpeq2)
              subst hF1 hF2
              intro u hu
              rcases hsub ⟨u, hu, rfl⟩ with ⟨v, hv, hpair⟩
              exact (Prod.mk.inj hpair).1 ▸ hv
            · intro hdesc
              refine ⟨emb0 '' ((xs 0).1 : Set A.Univ), emb0 '' ((xs 1).1 : Set A.Univ),
                ⟨?_, ?_⟩, Set.image_mono (Finset.coe_subset.2 hdesc)⟩
              · exact (realize_vec_iff' (by funext a; fin_cases a; rfl)
                  (by funext j; fin_cases j; exact snoc2_0 _ _)).2
                    ((hreal_iff _ _).2 ⟨xs 0, rfl, rfl⟩)
              · exact (realize_vec_iff' (by funext a; fin_cases a; rfl)
                  (by funext j; fin_cases j; exact snoc2_1 _ _)).2
                    ((hreal_iff _ _).2 ⟨xs 1, rfl, rfl⟩)
          | repLeaf =>
            change ((parametricOverlayInterp Ω).relFormula (Sum.inr .repLeaf)).Realize
                ((A.withColors cs).copy 16) (fun j ↦ (eEquiv (xs j)).1) Fin.elim0 ↔
              xs 0 = L.leafEmb (lead (xs 1))
            simp only [parametricOverlayInterp, MSOFormula.realize_bigOr, List.mem_map,
              List.mem_finRange, true_and]
            constructor
            · rintro ⟨_, ⟨i, rfl⟩, hcopy⟩
              change (pairOf (xs 1)).1 = i ∧ (pairOf (xs 0)).1 = 0 ∧
                (pairOf (xs 1)).2 = (pairOf (xs 0)).2 at hcopy
              rcases (hpair_idx0_iff (xs 0)).1 hcopy.2.1 with ⟨u, hu⟩
              have hu_eq : u = lead (xs 1) := by
                have := hcopy.2.2
                rw [hu, hpair_leaf] at this
                exact this.symm
              rw [hu, hu_eq]
            · intro hrep
              refine ⟨.rel (.copy (pairOf (xs 1)).1) ![1, 0], ⟨(pairOf (xs 1)).1, rfl⟩, ?_⟩
              change (pairOf (xs 1)).1 = (pairOf (xs 1)).1 ∧ (pairOf (xs 0)).1 = 0 ∧
                (pairOf (xs 1)).2 = (pairOf (xs 0)).2
              rw [hrep, hpair_leaf]
              exact ⟨rfl, rfl, rfl⟩
      map_setPred := fun P Xs ↦ by
        cases P with
        | inl P =>
          change ((∀ j, ∀ p ∈ Subtype.val '' (eEquiv '' Xs j), p.2 = 0) ∧
              A.setPredMap P (fun j ↦ {a : A.Univ | (a, (0 : Fin 17)) ∈
                Subtype.val '' (eEquiv '' Xs j)})) ↔
            ∃ Ys : Fin _ → Set A.Univ, (∀ j, L.leafEmb '' Ys j = Xs j) ∧ A.setPredMap P Ys
          constructor
          · rintro ⟨h0, hA⟩
            refine ⟨fun j ↦ {a : A.Univ | (a, (0 : Fin 17)) ∈
                Subtype.val '' (eEquiv '' Xs j)}, fun j ↦ ?_, hA⟩
            ext F
            constructor
            · rintro ⟨a, ⟨_, ⟨G, hG, rfl⟩, hpair⟩, rfl⟩
              have hGleaf : G = L.leafEmb a := by
                have hidx0 : (pairOf G).1 = 0 := congrArg Prod.snd hpair
                have hval : (pairOf G).2 = a := congrArg Prod.fst hpair
                rcases (hpair_idx0_iff G).1 hidx0 with ⟨u, rfl⟩
                rw [hpair_leaf] at hval
                exact congrArg L.leafEmb hval
              exact hGleaf ▸ hG
            · intro hF
              have hF0 : (pairOf F).1 = 0 := h0 j ((pairOf F).2, (pairOf F).1)
                ⟨eEquiv F, ⟨F, hF, rfl⟩, rfl⟩
              rcases (hpair_idx0_iff F).1 hF0 with ⟨u, rfl⟩
              refine ⟨u, ⟨eEquiv (L.leafEmb u), ⟨L.leafEmb u, hF, rfl⟩, ?_⟩, rfl⟩
              change ((pairOf (L.leafEmb u)).2, (pairOf (L.leafEmb u)).1) = (u, 0)
              rw [hpair_leaf]
          · rintro ⟨Ys, hYs, hA⟩
            refine ⟨?_, ?_⟩
            · rintro j _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
              rw [← hYs j] at hF
              rcases hF with ⟨u, _, rfl⟩
              exact congrArg Prod.fst (hpair_leaf u)
            · have heq : (fun j ↦ {a : A.Univ | (a, (0 : Fin 17)) ∈
                  Subtype.val '' (eEquiv '' Xs j)}) = Ys := by
                funext j; ext a
                constructor
                · rintro ⟨_, ⟨F, hF, rfl⟩, hpair⟩
                  rw [← hYs j] at hF
                  rcases hF with ⟨u, hu, rfl⟩
                  have hpa : ((pairOf (L.leafEmb u)).2, (pairOf (L.leafEmb u)).1) = (a, 0) := hpair
                  rw [hpair_leaf] at hpa
                  exact (Prod.mk.inj hpa).1 ▸ hu
                · intro ha
                  refine ⟨eEquiv (L.leafEmb a), ⟨L.leafEmb a, ?_, rfl⟩, ?_⟩
                  · rw [← hYs j]; exact ⟨a, ha, rfl⟩
                  · change ((pairOf (L.leafEmb a)).2, (pairOf (L.leafEmb a)).1) = (a, 0)
                    rw [hpair_leaf]
              rwa [heq]
        | inr P => exact nomatch P }⟩⟩

/-- `laminarOverlayWithLeaderTransduction Ω` is an overlay `MSO`-transduction on all finite
`(setVocab.sum Ω)`-structures (`main.tex:527`). -/
theorem laminarOverlayWithLeader_isOverlay (Ω : ExtVocab) :
    (laminarOverlayWithLeaderTransduction Ω).IsOverlay.{u}
      (VocabHom.inl (setVocab.sum Ω) treeLeaderVocab) := by
  refine (MSOTransduction.isOverlay_iff.{u}).2 fun A B hrel ↦ ?_
  have hrel' := hrel
  simp only [laminarOverlayWithLeaderTransduction, MSOTransduction.relates_cons,
    MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
    AtomicTransduction.relates_filtering, AtomicTransduction.relates_copying,
    AtomicTransduction.relates_interpretation] at hrel'
  rcases hrel' with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, _, rfl, hBeq⟩
  have hfilt' : filterLeaderSentence.Models ((reductLeft A).withColors cs) :=
    (realize_liftSetColorToSum A cs filterLeaderSentence Fin.elim0 Fin.elim0).1 hfilt
  rcases (models_filterLeaderSentence_iff (reductLeft A) cs).1 hfilt' with
    ⟨hdec, L, hL, _, _⟩
  let _ : DecidableEq A.Univ := hdec
  rcases (laminarOverlayWithLeader_spec A L hL).2 B hrel with ⟨lead, _, _, ⟨e⟩⟩
  exact (isSubstructureOf_overlay A (laminarTreeWithLeaderStruct L lead) L.leafEmb).of_iso e

/-- `laminarOverlayWithLeaderTransduction Ω` produces no output on non-laminar structures. -/
theorem laminarOverlayWithLeader_rejects_nonLaminar {Ω : ExtVocab}
    (A : ExtStructure.{u} (setVocab.sum Ω)) (hnot : ¬ isLaminarFormula.Models (reductLeft A)) :
    ∀ B, ¬ (laminarOverlayWithLeaderTransduction Ω).Relates A B := by
  intro B hrel
  simp only [laminarOverlayWithLeaderTransduction, MSOTransduction.relates_cons,
    MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
    AtomicTransduction.relates_filtering, AtomicTransduction.relates_copying,
    AtomicTransduction.relates_interpretation] at hrel
  rcases hrel with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, _, rfl, rfl⟩
  have hfilt' := (realize_liftSetColorToSum A cs filterLeaderSentence Fin.elim0 Fin.elim0).1 hfilt
  rcases (models_filterLeaderSentence_iff (reductLeft A) cs).1 hfilt' with ⟨hdec, L, hL, _, _⟩
  exact hnot ((models_isLaminarFormula_iff (reductLeft A)).2 ⟨hdec, L, hL⟩)

/-! ### Specializations: `thm_main_overlay` (§3.3) and `thm_main` (§1) -/

/-- Interpretation adding the empty vocabulary to `{SET}`. -/
def addEmptyToSetInterp : MSOInterpretation setVocab (setVocab.sum emptyVocab) where
  domain := .top
  relFormula
    | Sum.inl R => nomatch R
    | Sum.inr R => nomatch R
  setPredFormula
    | Sum.inl P => .setPred P _root_.id
    | Sum.inr P => nomatch P

/-- Interpretation projecting `((setVocab.sum emptyVocab).sum treeLeaderVocab)` to `{SET, desc}`. -/
def projectToSetDescInterp :
    MSOInterpretation ((setVocab.sum emptyVocab).sum treeLeaderVocab) setDescVocab where
  domain := .top
  relFormula
    | Sum.inl R => nomatch R
    | Sum.inr .desc => .rel (Sum.inr .desc) _root_.id
  setPredFormula
    | Sum.inl P => .setPred (Sum.inl (Sum.inl P)) _root_.id
    | Sum.inr P => nomatch P

/-- Interpretation forgetting `{SET}` from `{SET, desc}` to `{desc}`. -/
def projectToDescInterp : MSOInterpretation setDescVocab descVocab where
  domain := .top
  relFormula
    | .desc => .rel (Sum.inr .desc) _root_.id
  setPredFormula P := nomatch P

/-- The `{SET}`-to-`{SET, desc}` overlay `MSO`-transduction of `thm:main` (§3.3, `main.tex:527`). -/
def mainOverlayTransduction : MSOTransduction setVocab setDescVocab :=
  (MSOTransduction.single (.interpretation addEmptyToSetInterp)).comp
    ((laminarOverlayWithLeaderTransduction emptyVocab).comp
      (MSOTransduction.single (.interpretation projectToSetDescInterp)))

/-- The `{SET}`-to-`{desc}` `MSO`-transduction of `thm:main` (§1, `main.tex:186`). -/
def mainTransduction : MSOTransduction setVocab descVocab :=
  mainOverlayTransduction.comp (MSOTransduction.single (.interpretation projectToDescInterp))

private def subtypeTopEquiv {L L' : ExtVocab} (A : ExtStructure.{u} L)
    (I : MSOInterpretation L L') (htop : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun a := ⟨a, by rw [htop]; exact (MSOFormula.realize_top A ![a] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mainOverlay_spec_aux (A : ExtStructure.{u} setVocab)
    [DecidableEq A.Univ] (L : LaminarSystem A.Univ)
    (hL : ∀ X : Set A.Univ, A.setPredMap .set ![X] ↔ ∃ F ∈ L.family, (F : Set A.Univ) = X) :
    (∃ B, mainOverlayTransduction.Relates A B) ∧
    (∀ B, mainOverlayTransduction.Relates A B →
      Nonempty (ExtIso (A.overlay L.laminarTree.toExtStructure L.leafEmb) B)) := by
  let A' := addEmptyToSetInterp.apply A
  let hA'e : A.Univ ≃ A'.Univ := subtypeTopEquiv A addEmptyToSetInterp rfl
  let _ : DecidableEq A'.Univ := Equiv.decidableEq hA'e.symm
  let mapF : Finset A.Univ ↪ Finset A'.Univ :=
    ⟨fun F ↦ F.map hA'e.toEmbedding, by
      intro F₁ F₂ h
      apply Finset.ext; intro u
      have hu := Finset.ext_iff.1 h (hA'e u)
      simpa using hu⟩
  have hmapF_app : ∀ (F : Finset A.Univ), mapF F = F.map hA'e.toEmbedding := fun _ ↦ rfl
  let L' : LaminarSystem A'.Univ :=
    { family := L.family.map mapF
      univ_mem := by
        refine Finset.mem_map.2 ⟨Finset.univ, L.univ_mem, ?_⟩
        rw [hmapF_app]
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
        exact ⟨hA'e.symm x, hA'e.apply_symm_apply x⟩
      nonempty_of_mem := by
        intro F hF
        rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
        rw [hmapF_app]
        rcases L.nonempty_of_mem G hG with ⟨u, hu⟩
        exact ⟨hA'e u, Finset.mem_map.2 ⟨u, hu, rfl⟩⟩
      singleton_mem := fun x ↦ by
        refine Finset.mem_map.2 ⟨{hA'e.symm x}, L.singleton_mem _, ?_⟩
        rw [hmapF_app]
        ext y
        simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, exists_eq_left]
        exact ⟨fun h ↦ by rw [← h, hA'e.apply_symm_apply], fun h ↦ by rw [h, hA'e.apply_symm_apply]⟩
      laminar := fun F₁ hF₁ F₂ hF₂ ↦ by
        rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
        rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
        rw [hmapF_app, hmapF_app, Finset.nestedOrDisjoint_def]
        rcases Finset.nestedOrDisjoint_def.1 (L.laminar G₁ hG₁ G₂ hG₂) with h | h | h
        · exact Or.inl (Finset.map_subset_map.2 h)
        · exact Or.inr (Or.inl (Finset.map_subset_map.2 h))
        · exact Or.inr (Or.inr (Finset.disjoint_map _ |>.2 h)) }
  have hL' : ∀ X : Set A'.Univ, A'.setPredMap (Sum.inl .set) ![X] ↔
      ∃ F ∈ L'.family, (F : Set A'.Univ) = X := by
    intro X
    change A.setPredMap .set ((fun i ↦ Subtype.val '' (![X] i)) ∘ _root_.id) ↔ _
    have hcomp : ((fun i : Fin 1 ↦ Subtype.val '' (![X] i)) ∘ _root_.id) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    rw [hcomp, hL]
    constructor
    · rintro ⟨G, hG, hGX⟩
      refine ⟨mapF G, Finset.mem_map.2 ⟨G, hG, rfl⟩, ?_⟩
      rw [hmapF_app]
      ext x
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have : u ∈ Subtype.val '' X := hGX ▸ hu
        rcases this with ⟨y, hy, hyu⟩
        have hxy : y = hA'e u := Subtype.ext hyu
        exact hxy ▸ hy
      · intro hx
        have : x.1 ∈ (G : Set A.Univ) := hGX.symm ▸ ⟨x, hx, rfl⟩
        exact ⟨x.1, this, rfl⟩
    · rintro ⟨F, hF, rfl⟩
      rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
      rw [hmapF_app]
      refine ⟨G, hG, ?_⟩
      ext u
      simp only [Finset.mem_coe, Finset.coe_map, Equiv.coe_toEmbedding]
      constructor
      · intro hu; exact ⟨hA'e u, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨v, hv, rfl⟩, huv⟩
        have : v = u := huv
        exact this ▸ hv
  have hspec := laminarOverlayWithLeader_spec A' L' hL'
  constructor
  · rcases hspec.1 with ⟨B₁, hB₁⟩
    refine ⟨projectToSetDescInterp.apply B₁, ?_⟩
    rw [mainOverlayTransduction, MSOTransduction.relates_comp]
    refine ⟨A', ?_, ?_⟩
    · simp [MSOTransduction.relates_single, A']
    · rw [MSOTransduction.relates_comp]
      exact ⟨B₁, hB₁, by simp [MSOTransduction.relates_single]⟩
  · intro B hrel
    rw [mainOverlayTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨A₁, hA₁, hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA₁
    subst hA₁
    rw [MSOTransduction.relates_comp] at hrest
    rcases hrest with ⟨B₁, hB₁, hB⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hB
    subst hB
    rcases hspec.2 B₁ hB₁ with ⟨lead, _, _, ⟨e₁⟩⟩
    let nodeEquiv : L.Node ≃ L'.Node :=
      { toFun := fun F ↦ ⟨mapF F.1, Finset.mem_map.2 ⟨F.1, F.2, rfl⟩⟩
        invFun := fun F ↦ ⟨F.1.map hA'e.symm.toEmbedding, by
          rcases Finset.mem_map.1 F.2 with ⟨G, hG, hGF⟩
          have heq : F.1.map hA'e.symm.toEmbedding = G := by
            rw [← hGF, hmapF_app]
            ext u
            simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨_, ⟨v, hv, rfl⟩, hvu⟩
              have : v = u := by simpa using hvu
              exact this ▸ hv
            · intro hu
              exact ⟨hA'e u, ⟨u, hu, rfl⟩, hA'e.symm_apply_apply u⟩
          exact heq.symm ▸ hG⟩
        left_inv := fun F ↦ by
          apply Subtype.ext
          change (mapF F.1).map hA'e.symm.toEmbedding = F.1
          rw [hmapF_app]
          ext u
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨v, hv, rfl⟩, hvu⟩
            have : v = u := by simpa using hvu
            exact this ▸ hv
          · intro hu
            exact ⟨hA'e u, ⟨u, hu, rfl⟩, hA'e.symm_apply_apply u⟩
        right_inv := fun F ↦ by
          apply Subtype.ext
          change mapF (F.1.map hA'e.symm.toEmbedding) = F.1
          rw [hmapF_app]
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
            have : y = x := by simpa using hyx
            exact this ▸ hy
          · intro hx
            exact ⟨hA'e.symm x, ⟨x, hx, rfl⟩, hA'e.apply_symm_apply x⟩ }
    let eTop := subtypeTopEquiv B₁ projectToSetDescInterp rfl
    let eFull : L.Node ≃ (projectToSetDescInterp.apply B₁).Univ :=
      (nodeEquiv.trans e₁.toEquiv).trans eTop
    refine ⟨{
      toEquiv := eFull
      map_rel := fun R xs ↦ by
        cases R with
        | inl R => exact nomatch R
        | inr R =>
          cases R with
          | desc =>
            change B₁.relMap (Sum.inr .desc) (e₁.toEquiv ∘ fun i ↦ nodeEquiv (xs i)) ↔
              L.laminarTree.desc (xs 0) (xs 1)
            refine (e₁.map_rel (Sum.inr .desc) (fun i ↦ nodeEquiv (xs i))).trans ?_
            change (xs 0).1.map hA'e.toEmbedding ⊆ (xs 1).1.map hA'e.toEmbedding ↔
              (xs 0).1 ⊆ (xs 1).1
            exact Finset.map_subset_map
      map_setPred := fun P Xs ↦ by
        cases P with
        | inl P =>
          cases P
          have h1 : (projectToSetDescInterp.apply B₁).setPredMap (Sum.inl .set)
              (fun i ↦ eFull '' Xs i) ↔
              B₁.setPredMap (Sum.inl (Sum.inl .set))
                (fun i ↦ e₁.toEquiv '' (nodeEquiv '' Xs i)) := by
            change B₁.setPredMap (Sum.inl (Sum.inl .set))
                (fun i ↦ Subtype.val '' (eFull '' Xs i)) ↔ _
            have himg : (fun i ↦ Subtype.val '' (eFull '' Xs i)) =
                (fun i ↦ e₁.toEquiv '' (nodeEquiv '' Xs i)) := by
              funext i; ext b
              constructor
              · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
                exact ⟨nodeEquiv F, ⟨F, hF, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
                exact ⟨eFull F, ⟨F, hF, rfl⟩, rfl⟩
            rw [himg]
          refine h1.trans ((e₁.map_setPred (Sum.inl (Sum.inl .set))
            (fun i ↦ nodeEquiv '' Xs i)).trans ?_)
          change (∃ Ys : Fin 1 → Set A'.Univ,
              (∀ i, L'.leafEmb '' Ys i = nodeEquiv '' Xs i) ∧
              A'.setPredMap (Sum.inl .set) Ys) ↔
            ∃ Ys : Fin 1 → Set A.Univ, (∀ i, L.leafEmb '' Ys i = Xs i) ∧ A.setPredMap .set Ys
          have hleaf_comm : ∀ u : A.Univ, nodeEquiv (L.leafEmb u) = L'.leafEmb (hA'e u) := by
            intro u; apply Subtype.ext
            change mapF {u} = {hA'e u}
            rw [hmapF_app]; simp
          constructor
          · rintro ⟨Ys, hYs, hA'⟩
            refine ⟨fun i ↦ Subtype.val '' Ys i, fun i ↦ ?_, ?_⟩
            · apply Set.image_injective.2 nodeEquiv.injective
              rw [← hYs i]
              ext N
              constructor
              · rintro ⟨_, ⟨u, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
                exact ⟨x, hx, (hleaf_comm x.1).symm⟩
              · rintro ⟨x, hx, rfl⟩
                exact ⟨L.leafEmb x.1, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, hleaf_comm x.1⟩
            · exact hA'
          · rintro ⟨Ys, hYs, hA⟩
            refine ⟨fun i ↦ hA'e '' Ys i, fun i ↦ ?_, ?_⟩
            · rw [← hYs i]
              ext N
              constructor
              · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                exact ⟨L.leafEmb u, ⟨u, hu, rfl⟩, hleaf_comm u⟩
              · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                exact ⟨hA'e u, ⟨u, hu, rfl⟩, (hleaf_comm u).symm⟩
            · change A.setPredMap .set (fun i ↦ Subtype.val '' (hA'e '' Ys i))
              have hval : (fun i ↦ Subtype.val '' (hA'e '' Ys i)) = Ys := by
                funext i; ext u
                constructor
                · rintro ⟨_, ⟨v, hv, rfl⟩, hvu⟩; exact hvu ▸ hv
                · intro hu; exact ⟨hA'e u, ⟨u, hu, rfl⟩, rfl⟩
              rwa [hval]
        | inr P => exact nomatch P }⟩

/-- **Theorem** (`\label{thm:main}`, §3.3 overlay version, `main.tex:527-555`):
there exists a `{SET}`-to-`{SET, desc}` overlay `MSO`-transduction `mainOverlayTransduction`
such that:
1. It is an overlay transduction on all finite `{SET}`-structures.
2. For every laminar set system `(U, ℱ)`, `mainOverlayTransduction(U, ℱ)` is nonempty and every
   output is isomorphic to the overlay `(U, ℱ) ⊔ T(ℱ)`.
3. It rejects every non-laminar `{SET}`-structure. -/
theorem thm_main_overlay :
    mainOverlayTransduction.IsOverlay.{u} (VocabHom.inl setVocab descVocab) ∧
    (∀ (U : Type u) [Fintype U] [DecidableEq U] (L : LaminarSystem U),
      (∃ B, mainOverlayTransduction.Relates L.toExtStructure B) ∧
      (∀ B, mainOverlayTransduction.Relates L.toExtStructure B →
        Nonempty (ExtIso L.overlayStruct B))) ∧
    (∀ (A : ExtStructure.{u} setVocab), ¬ isLaminarFormula.Models A →
      ∀ B, ¬ mainOverlayTransduction.Relates A B) := by
  have hAddEmptyIso : ∀ (A : ExtStructure.{u} setVocab),
      ExtIso A (reductLeft (addEmptyToSetInterp.apply A)) := fun A ↦
    { toEquiv := subtypeTopEquiv A addEmptyToSetInterp rfl
      map_rel := fun R _ ↦ nomatch R
      map_setPred := fun P Xs ↦ by
        cases P
        change A.setPredMap .set
          (fun i ↦ Subtype.val '' ((subtypeTopEquiv A addEmptyToSetInterp rfl) '' Xs i)) ↔
          A.setPredMap .set Xs
        have h : (fun i ↦ Subtype.val ''
            ((subtypeTopEquiv A addEmptyToSetInterp rfl) '' Xs i)) = Xs := by
          funext i; ext u
          constructor
          · rintro ⟨_, ⟨v, hv, rfl⟩, hvu⟩; exact hvu ▸ hv
          · intro hu; exact ⟨subtypeTopEquiv A addEmptyToSetInterp rfl u, ⟨u, hu, rfl⟩, rfl⟩
        rw [h] }
  refine ⟨?_, ?_, ?_⟩
  · refine (MSOTransduction.isOverlay_iff.{u}).2 fun A B hrel ↦ ?_
    have hrel' : mainOverlayTransduction.Relates A B := hrel
    rcases (MSOTransduction.relates_comp _ _ A B).1 hrel' with ⟨A₁, hA₁, hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA₁
    subst hA₁
    rcases (MSOTransduction.relates_comp _ _ _ B).1 hrest with ⟨B₁, hB₁, hB⟩
    have hBeq : B = projectToSetDescInterp.apply B₁ :=
      (AtomicTransduction.relates_interpretation _ _ _).1
        ((MSOTransduction.relates_single _ B₁ B).1 hB)
    subst hBeq
    have hlamA : isLaminarFormula.Models A := by
      by_contra hnot
      have hnot' : ¬ isLaminarFormula.Models (reductLeft (addEmptyToSetInterp.apply A)) :=
        fun hmod ↦ hnot ((MSOFormula.models_iff_of_iso (hAddEmptyIso A) isLaminarFormula).1 hmod)
      exact laminarOverlayWithLeader_rejects_nonLaminar _ hnot' B₁ hB₁
    rcases (models_isLaminarFormula_iff A).1 hlamA with ⟨hdec, L, hL⟩
    let _ : DecidableEq A.Univ := hdec
    rcases (mainOverlay_spec_aux A L hL).2 (projectToSetDescInterp.apply B₁) hrel with ⟨e⟩
    exact (isSubstructureOf_overlay A L.laminarTree.toExtStructure L.leafEmb).of_iso e
  · intro U _ _ L
    let _ : DecidableEq L.toExtStructure.Univ := ‹DecidableEq U›
    exact mainOverlay_spec_aux L.toExtStructure L (fun _ ↦ Iff.rfl)
  · intro A hnot B hrel
    rw [mainOverlayTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨A₁, hA₁, hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA₁
    subst hA₁
    rw [MSOTransduction.relates_comp] at hrest
    rcases hrest with ⟨B₁, hB₁, _⟩
    have hnot' : ¬ isLaminarFormula.Models (reductLeft (addEmptyToSetInterp.apply A)) :=
      fun hmod ↦ hnot ((MSOFormula.models_iff_of_iso (hAddEmptyIso A) isLaminarFormula).1 hmod)
    exact laminarOverlayWithLeader_rejects_nonLaminar _ hnot' B₁ hB₁

/-- **Theorem** (`\label{thm:main}`, §1 `main.tex:186-188`):
there exists a `{SET}`-to-`{desc}` `MSO`-transduction `mainTransduction` such that for every
laminar set system `(U, ℱ)`, `mainTransduction(U, ℱ)` is nonempty and every output is isomorphic
to the laminar tree `T(ℱ)` (and non-laminar structures are rejected). -/
theorem thm_main :
    (∀ (U : Type u) [Fintype U] [DecidableEq U] (L : LaminarSystem U),
      (∃ B, mainTransduction.Relates L.toExtStructure B) ∧
      (∀ B, mainTransduction.Relates L.toExtStructure B →
        Nonempty (ExtIso L.laminarTree.toExtStructure B))) ∧
    (∀ (A : ExtStructure.{u} setVocab), ¬ isLaminarFormula.Models A →
      ∀ B, ¬ mainTransduction.Relates A B) := by
  refine ⟨?_, ?_⟩
  · intro U _ _ L
    have hov := (thm_main_overlay.{u}).2.1 U L
    constructor
    · rcases hov.1 with ⟨B₀, hB₀⟩
      refine ⟨projectToDescInterp.apply B₀, ?_⟩
      rw [mainTransduction, MSOTransduction.relates_comp]
      exact ⟨B₀, hB₀, by simp [MSOTransduction.relates_single]⟩
    · intro B hrel
      rw [mainTransduction, MSOTransduction.relates_comp] at hrel
      rcases hrel with ⟨B₀, hB₀, hB⟩
      simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hB
      subst hB
      rcases hov.2 B₀ hB₀ with ⟨e₀⟩
      let eTop := subtypeTopEquiv B₀ projectToDescInterp rfl
      refine ⟨{
        toEquiv := e₀.toEquiv.trans eTop
        map_rel := fun R xs ↦ by
          cases R
          change B₀.relMap (Sum.inr .desc) (fun i ↦ e₀.toEquiv (xs i)) ↔
            L.laminarTree.desc (xs 0) (xs 1)
          exact e₀.map_rel (Sum.inr .desc) xs
        map_setPred := fun P _ ↦ nomatch P }⟩
  · intro A hnot B hrel
    rw [mainTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨B₀, hB₀, _⟩
    exact (thm_main_overlay.{u}).2.2 A hnot B₀ hB₀

end Papers.arxiv_2512_02617
