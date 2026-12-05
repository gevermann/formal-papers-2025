module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 Literal-Leftmost Tie-Breaking Disproofs (`main.tex:391-394, 524-529`)

This module proves that under literal leftmost tie-breaking (`uhaLeft`), strict-future-masked
UHATs with finite-image positional embeddings (and in particular strict-future-masked NoPE-UHATs)
cannot recognize all star-free (`FO[<]`) or `FO[Mon]`-definable languages:

- `lastNonOneZeroLang`: the witness language over `Fin 3` asserting that the last non-`1` symbol
  in a word exists and equals `0`.
- `lastNonOneZeroLang_foDefinable`, `lastNonOneZeroLang_isStarFree`,
  `lastNonOneZeroLang_foMonDefinable`: `lastNonOneZeroLang` is star-free, `FO[<]`-definable, and
  `FO[Mon]`-definable.
- `not_lastNonOneZeroLang_mem_leftMaskedUHAT_finitePE` and
  `not_lastNonOneZeroLang_mem_leftMaskedNoPE_UHAT`: no strict-future-masked leftmost UHAT with
  finite-image PEs (or NoPE) recognizes `lastNonOneZeroLang`.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Logic.WordMSO PiecewiseLinear

/-- Witness language over `Fin 3` (`0, 1, 2`): the last non-`1` symbol in `w` exists and is `0`.
This language is star-free, `FO[<]`-definable, and `FO[Mon]`-definable, yet cannot be recognized
by any strict-future-masked leftmost (`uhaLeft`) UHAT with finite-image PEs (or NoPE). -/
@[expose]
def lastNonOneZeroLang : Language (Fin 3) :=
  { w | ∃ i : Fin w.length, w[i] = 0 ∧ ∀ j : Fin w.length, i < j → w[j] = 1 }

/-- `lastNonOneZeroLang` is first-order definable (`FODefinable`). -/
theorem lastNonOneZeroLang_foDefinable : FODefinable lastNonOneZeroLang := by
  let sent : Sentence (Fin 3) :=
    .ex (.and (.letter (0 : Fin 3) 0)
      (.all (.imp (.lt 0 1) (.letter (1 : Fin 3) 1))))
  refine ⟨sent, by simp [sent], ?_⟩
  ext w
  change sent.Realize w.get Fin.elim0 Fin.elim0 ↔
    ∃ i : Fin w.length, w[i] = 0 ∧ ∀ j : Fin w.length, i < j → w[j] = 1
  simp only [sent, Formula.realize_ex, Formula.realize_and, Formula.realize_letter,
    Formula.realize_all, Formula.realize_imp, Formula.realize_lt, List.get_eq_getElem]
  rfl

/-- `lastNonOneZeroLang` is star-free (`Cslib.Language.IsStarFree`). -/
theorem lastNonOneZeroLang_isStarFree : Cslib.Language.IsStarFree lastNonOneZeroLang :=
  foDefinable_iff_isStarFree.mp lastNonOneZeroLang_foDefinable

/-- `lastNonOneZeroLang` is `FO[Mon]`-definable (`FOMonDefinable`). -/
theorem lastNonOneZeroLang_foMonDefinable : FOMonDefinable lastNonOneZeroLang :=
  foDefinable_imp_foMonDefinable lastNonOneZeroLang_foDefinable

private def firstOccs {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j : Fin n, j < i → f j ≠ f i

private theorem card_firstOccs_le {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β)
    {S : Finset β} (hS : ∀ i, f i ∈ S) : (firstOccs f).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn f (fun i _ => hS i) fun i hi j hj hij => ?_
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj' i hlt hij
  · exact hi' j hgt hij.symm

private theorem exists_lt_of_not_mem_firstOccs {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β)
    {x y : Fin n} (hfree : ∀ k : Fin n, x ≤ k → k ≤ y → k ∉ firstOccs f)
    {k : Fin n} (hxk : x ≤ k) (hky : k ≤ y) : ∃ j : Fin n, j < x ∧ f j = f k := by
  have hall : ∀ (m : ℕ) (hm : m < n), x.val ≤ m → m ≤ y.val →
      ∃ j : Fin n, j < x ∧ f j = f ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hxm hmy
      have hnot : (⟨m, hm⟩ : Fin n) ∉ firstOccs f :=
        hfree ⟨m, hm⟩ (Fin.le_def.mpr hxm) (Fin.le_def.mpr hmy)
      simp only [firstOccs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_ne_iff] at hnot
      obtain ⟨j, hjm, hfj⟩ := hnot
      have hjv : j.val < m := Fin.lt_def.mp hjm
      by_cases hjx : j.val < x.val
      · exact ⟨j, Fin.lt_def.mpr hjx, hfj⟩
      · obtain ⟨j', hj'x, hfj'⟩ := ih j.val hjv j.isLt (by omega) (by omega)
        exact ⟨j', hj'x, hfj'.trans hfj⟩
  exact hall k.val k.isLt (Fin.le_def.mp hxk) (Fin.le_def.mp hky)

private def stackStateBound (M : ℕ) : {d r : ℕ} → LayerStack d r → ℕ
  | _, _, .nil _ => 4 * M
  | _, _, .snoc prev _ _ => stackStateBound M prev * (stackStateBound M prev + 1)

private def stackHotBound (M : ℕ) : {d r : ℕ} → LayerStack d r → ℕ
  | _, _, .nil _ => 4 * M
  | _, _, .snoc prev _ _ => stackHotBound M prev + stackStateBound M prev

private noncomputable def stackReachable {d : ℕ} (tokEm : Option (Fin 3) → Fin d → ℝ)
    (R : Finset (Fin d → ℝ)) : {r : ℕ} → LayerStack d r → Finset (Fin r → ℝ)
  | _, .nil _ => by
    classical
    exact (Finset.univ ×ˢ R).image (fun p : Option (Fin 3) × (Fin d → ℝ) =>
      fun c => tokEm p.1 c + p.2 c)
  | _, .snoc prev lay _ => by
    classical
    let S := stackReachable tokEm R prev
    exact (S ×ˢ (insert none (S.image some))).image
      (fun p => lay.C.eval (appendVec p.1 (p.2.elim 0 id)))

private theorem card_stackReachable_le {d r : ℕ} (tokEm : Option (Fin 3) → Fin d → ℝ)
    (R : Finset (Fin d → ℝ)) (st : LayerStack d r) :
    (stackReachable tokEm R st).card ≤ stackStateBound R.card st := by
  classical
  induction st with
  | nil =>
    simp only [stackReachable, stackStateBound]
    calc ((Finset.univ ×ˢ R).image _).card
        ≤ (Finset.univ ×ˢ R).card := Finset.card_image_le
      _ = 4 * R.card := by simp [Finset.card_product]
  | snoc prev lay mode ih =>
    simp only [stackReachable, stackStateBound]
    let S := stackReachable tokEm R prev
    have h1 : (insert (none : Option (Fin _ → ℝ)) (S.image some)).card ≤ S.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    calc ((S ×ˢ insert none (S.image some)).image _).card
        ≤ (S ×ˢ insert none (S.image some)).card := Finset.card_image_le
      _ = S.card * (insert none (S.image some)).card := Finset.card_product _ _
      _ ≤ stackStateBound R.card prev * (stackStateBound R.card prev + 1) :=
          Nat.mul_le_mul ih (h1.trans (Nat.add_le_add_right ih 1))

private theorem eval_mem_stackReachable {d r : ℕ} (tokEm : Option (Fin 3) → Fin d → ℝ)
    (pe : PositionEmbedding d) (R : Finset (Fin d → ℝ)) (hR : ∀ i N, pe i N ∈ R)
    (st : LayerStack d r) (hmode : st.AllMode .futureMasked) (w : List (Fin 3))
    (i : Fin (w.length + 1)) :
    st.eval uhaLeft (fun j =>
      let tok : Option (Fin 3) := if h : j.val < w.length then some (w[j.val]'h) else none
      fun c => tokEm tok c + pe j.val (w.length + 1) c) i ∈ stackReachable tokEm R st := by
  classical
  induction st generalizing i with
  | nil =>
    simp only [LayerStack.eval_nil, stackReachable, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and]
    exact ⟨(_, pe i.val (w.length + 1)), hR i.val (w.length + 1), rfl⟩
  | snoc prev lay mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    rcases hmode with ⟨hp, rfl⟩
    simp only [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked, stackReachable,
      Finset.mem_image, Finset.mem_product]
    let x := prev.eval uhaLeft (fun j : Fin (w.length + 1) =>
      let tok : Option (Fin 3) := if h : j.val < w.length then some (w[j.val]'h) else none
      fun c => tokEm tok c + pe j.val (w.length + 1) c)
    by_cases hi0 : i.val = 0
    · refine ⟨(x i, none), ⟨ih hp i, Finset.mem_insert_self _ _⟩, ?_⟩
      simp only [Option.elim]
      congr 1; congr 1; funext c
      exact (Finset.sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim).symm
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      let sc : Fin i.val → ℝ := fun j => lay.score (x i) (x ⟨j.val, j.isLt.trans i.isLt⟩)
      obtain ⟨j₀, ⟨hmax, hleft⟩, _⟩ := existsUnique_leftmost_max hipos sc
      have hsum := sum_uhaLeft_smul sc (fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩)
        j₀ hmax hleft
      refine ⟨(x i, some (x ⟨j₀.val, j₀.isLt.trans i.isLt⟩)),
        ⟨ih hp i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ih hp _))⟩, ?_⟩
      simp only [Option.elim]
      change lay.C.eval (appendVec (x i) (x ⟨j₀.val, j₀.isLt.trans i.isLt⟩)) =
        lay.C.eval (appendVec (x i) (fun c => ∑ j : Fin i.val, uhaLeft sc j *
          x ⟨j.val, j.isLt.trans i.isLt⟩ c))
      rw [hsum]

private noncomputable def stackHotSet {d : ℕ} (tokEm : Option (Fin 3) → Fin d → ℝ)
    (pe : PositionEmbedding d) (w : List (Fin 3)) :
    {r : ℕ} → LayerStack d r → Finset (Fin (w.length + 1))
  | _, .nil _ => by
    classical
    exact firstOccs (fun j : Fin (w.length + 1) =>
      let tok : Option (Fin 3) := if h : j.val < w.length then some (w[j.val]'h) else none
      fun c => tokEm tok c + pe j.val (w.length + 1) c)
  | _, .snoc prev _ _ => by
    classical
    exact stackHotSet tokEm pe w prev ∪
      firstOccs (prev.eval uhaLeft (fun j : Fin (w.length + 1) =>
        let tok : Option (Fin 3) := if h : j.val < w.length then some (w[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (w.length + 1) c))

private theorem card_stackHotSet_le {d r : ℕ} (tokEm : Option (Fin 3) → Fin d → ℝ)
    (pe : PositionEmbedding d) (R : Finset (Fin d → ℝ)) (hR : ∀ i N, pe i N ∈ R)
    (st : LayerStack d r) (hmode : st.AllMode .futureMasked) (w : List (Fin 3)) :
    (stackHotSet tokEm pe w st).card ≤ stackHotBound R.card st := by
  classical
  induction st with
  | nil =>
    simp only [stackHotSet, stackHotBound]
    have hcard := card_stackReachable_le tokEm R (.nil d)
    simp only [stackStateBound] at hcard
    exact (card_firstOccs_le _ fun i =>
      eval_mem_stackReachable tokEm pe R hR (.nil d) (by simp [LayerStack.allMode_nil]) w i).trans
      hcard
  | snoc prev lay mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    rcases hmode with ⟨hp, rfl⟩
    simp only [stackHotSet, stackHotBound]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (ih hp) ?_)
    exact (card_firstOccs_le _ fun i =>
      eval_mem_stackReachable tokEm pe R hR prev hp w i).trans
      (card_stackReachable_le tokEm R prev)

private theorem uhaLeft_swap_ind {d r N : ℕ} (tokEm : Option (Fin 3) → Fin d → ℝ)
    (pe : PositionEmbedding d) (st : LayerStack d r) (hmode : st.AllMode .futureMasked)
    (wAll w1 w2 : List (Fin 3)) (hNall : wAll.length = N) (hN1 : w1.length = N)
    (hN2 : w2.length = N) (x y : Fin (N + 1)) (hxy : x < y)
    (hfree : ∀ k : Fin (N + 1), x ≤ k → k ≤ y →
      Fin.cast (congrArg (· + 1) hNall.symm) k ∉ stackHotSet tokEm pe wAll st)
    (h1_le : ∀ k : Fin (N + 1), k ≤ y →
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < w1.length then some (w1[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k =
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < wAll.length then some (wAll[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k)
    (h2_lt : ∀ k : Fin (N + 1), k < x →
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < w2.length then some (w2[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k =
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < wAll.length then some (wAll[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k)
    (h2_gt : ∀ k : Fin (N + 1), y < k →
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < w2.length then some (w2[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k =
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < w1.length then some (w1[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k)
    (h2_mid : ∀ k : Fin (N + 1), x ≤ k → k ≤ y →
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < w2.length then some (w2[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c) k =
      (fun j : Fin (N + 1) => let tok : Option (Fin 3) :=
          if h : j.val < wAll.length then some (wAll[j.val]'h) else none
        fun c => tokEm tok c + pe j.val (N + 1) c)
        (if k = x then y else if k = y then x else k)) :
    let inOf (w : List (Fin 3)) : Fin (N + 1) → Fin d → ℝ := fun j =>
      let tok : Option (Fin 3) := if h : j.val < w.length then some (w[j.val]'h) else none
      fun c => tokEm tok c + pe j.val (N + 1) c
    let fAll := st.eval uhaLeft (inOf wAll)
    let f1 := st.eval uhaLeft (inOf w1)
    let f2 := st.eval uhaLeft (inOf w2)
    (∀ k : Fin (N + 1), k ≤ y → f1 k = fAll k) ∧
    (∀ k : Fin (N + 1), k < x → f2 k = fAll k) ∧
    (∀ k : Fin (N + 1), x ≤ k → k ≤ y →
      f2 k = fAll (if k = x then y else if k = y then x else k)) ∧
    (∀ k : Fin (N + 1), y < k → f2 k = f1 k) := by
  classical
  subst hNall
  intro inOf
  induction st with
  | nil => exact ⟨h1_le, h2_lt, h2_mid, h2_gt⟩
  | snoc prev lay mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    rcases hmode with ⟨hp, rfl⟩
    have hfree_prev : ∀ k : Fin (wAll.length + 1), x ≤ k → k ≤ y →
        k ∉ stackHotSet tokEm pe wAll prev := fun k hxk hky hmem =>
      hfree k hxk hky (Finset.mem_union_left _ hmem)
    have hfree_fo : ∀ k : Fin (wAll.length + 1), x ≤ k → k ≤ y →
        k ∉ firstOccs (prev.eval uhaLeft (inOf wAll)) := fun k hxk hky hmem =>
      hfree k hxk hky (Finset.mem_union_right _ hmem)
    obtain ⟨ih1_le, ih2_lt, ih2_mid, ih2_gt⟩ := ih hp hfree_prev
    let fAll := prev.eval uhaLeft (inOf wAll)
    let f1 := prev.eval uhaLeft (inOf w1)
    let f2 := prev.eval uhaLeft (inOf w2)
    change ∀ k ≤ y, f1 k = fAll k at ih1_le
    change ∀ k < x, f2 k = fAll k at ih2_lt
    change ∀ k, x ≤ k → k ≤ y →
      f2 k = fAll (if k = x then y else if k = y then x else k) at ih2_mid
    change ∀ k, y < k → f2 k = f1 k at ih2_gt
    have hdup : ∀ k : Fin (wAll.length + 1), x ≤ k → k ≤ y →
        ∃ j : Fin (wAll.length + 1), j < x ∧ fAll j = fAll k :=
      fun k hxk hky => exists_lt_of_not_mem_firstOccs fAll hfree_fo hxk hky
    have hswap_in : ∀ k : Fin (wAll.length + 1), x ≤ k → k ≤ y →
        x ≤ (if k = x then y else if k = y then x else k) ∧
        (if k = x then y else if k = y then x else k) ≤ y := by
      intro k hxk hky; split_ifs <;> exact ⟨by omega, by omega⟩
    have hkey_mid : ∀ (q : Fin _ → ℝ) (k : Fin (wAll.length + 1)) (hxk : x ≤ k) (hky : k ≤ y)
        (f : Fin (wAll.length + 1) → Fin _ → ℝ),
        (∀ j, j < x → f j = fAll j) →
        (∀ j, x ≤ j → j < k → ∃ j' < x, fAll j' = f j) →
        (fun c => ∑ j : Fin k.val,
          uhaLeft (fun j' : Fin k.val => lay.score q (f ⟨j'.val, j'.isLt.trans k.isLt⟩)) j *
            f ⟨j.val, j.isLt.trans k.isLt⟩ c) =
        (fun c => ∑ j : Fin x.val,
          uhaLeft (fun j' : Fin x.val => lay.score q (fAll ⟨j'.val, j'.isLt.trans x.isLt⟩)) j *
            fAll ⟨j.val, j.isLt.trans x.isLt⟩ c) := by
      intro q k hxk hky f hlt hrep
      by_cases hx0 : x.val = 0
      · have hne : x ≠ x := by
          obtain ⟨j, hj, _⟩ := hdup x le_rfl (le_of_lt hxy)
          have := Fin.lt_def.mp hj; omega
        exact (hne rfl).elim
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero hx0
        have hkpos : 0 < k.val := lt_of_lt_of_le hxpos (Fin.le_def.mp hxk)
        let scX : Fin x.val → ℝ := fun j => lay.score q (fAll ⟨j.val, j.isLt.trans x.isLt⟩)
        let scK : Fin k.val → ℝ := fun j => lay.score q (f ⟨j.val, j.isLt.trans k.isLt⟩)
        obtain ⟨j₀, ⟨hmaxX, hleftX⟩, _⟩ := existsUnique_leftmost_max hxpos scX
        let j₀K : Fin k.val := ⟨j₀.val, lt_of_lt_of_le j₀.isLt (Fin.le_def.mp hxk)⟩
        have hval0 : f ⟨j₀K.val, j₀K.isLt.trans k.isLt⟩ = fAll ⟨j₀.val, j₀.isLt.trans x.isLt⟩ :=
          hlt _ (Fin.lt_def.mpr j₀.isLt)
        have hmaxK : ∀ j : Fin k.val, scK j ≤ scK j₀K := by
          intro j
          dsimp only [scK]
          rw [hval0]
          by_cases hjx : j.val < x.val
          · rw [hlt _ (Fin.lt_def.mpr hjx)]; exact hmaxX ⟨j.val, hjx⟩
          · obtain ⟨j', hj'x, hfj'⟩ := hrep ⟨j.val, j.isLt.trans k.isLt⟩
              (Fin.le_def.mpr (show x.val ≤ j.val by omega)) (Fin.lt_def.mpr j.isLt)
            rw [← hfj']; exact hmaxX ⟨j'.val, Fin.lt_def.mp hj'x⟩
        have hleftK : ∀ j : Fin k.val, j < j₀K → scK j < scK j₀K := by
          intro j hj
          have hjx : j.val < x.val := lt_trans (Fin.lt_def.mp hj) j₀.isLt
          dsimp only [scK]
          rw [hval0, hlt _ (Fin.lt_def.mpr hjx)]
          exact hleftX ⟨j.val, hjx⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hj))
        rw [sum_uhaLeft_smul scK _ j₀K hmaxK hleftK, sum_uhaLeft_smul scX _ j₀ hmaxX hleftX, hval0]
    refine ⟨fun k hky => ?_, fun k hkx => ?_, fun k hxk hky => ?_, fun k hyk => ?_⟩
    · simp only [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked]
      have h1k : f1 k = fAll k := ih1_le k hky
      have h1j : ∀ j : Fin k.val,
          f1 ⟨j.val, j.isLt.trans k.isLt⟩ = fAll ⟨j.val, j.isLt.trans k.isLt⟩ := fun j =>
        ih1_le _ (le_trans (le_of_lt (Fin.lt_def.mpr j.isLt)) hky)
      simp only [f1, fAll] at h1k h1j
      simp [h1k, h1j]
    · simp only [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked]
      have h2k : f2 k = fAll k := ih2_lt k hkx
      have h2j : ∀ j : Fin k.val,
          f2 ⟨j.val, j.isLt.trans k.isLt⟩ = fAll ⟨j.val, j.isLt.trans k.isLt⟩ := fun j =>
        ih2_lt _ (lt_trans (Fin.lt_def.mpr j.isLt) hkx)
      simp only [f2, fAll] at h2k h2j
      simp [h2k, h2j]
    · let sk := if k = x then y else if k = y then x else k
      have hsk := hswap_in k hxk hky
      have hk_eq : f2 k = fAll sk := ih2_mid k hxk hky
      have hv2 := hkey_mid (fAll sk) k hxk hky f2 ih2_lt fun j hxj hjk => by
        have hjy : j ≤ y := le_trans (le_of_lt hjk) hky
        have hjs := hswap_in j hxj hjy
        obtain ⟨j', hj'x, hfj'⟩ := hdup _ hjs.1 hjs.2
        exact ⟨j', hj'x, hfj'.trans (ih2_mid j hxj hjy).symm⟩
      have hvAll := hkey_mid (fAll sk) sk hsk.1 hsk.2 fAll (fun _ _ => rfl) fun j hxj hjsk =>
        hdup j hxj (le_trans (le_of_lt hjsk) hsk.2)
      simp only [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked]
      change lay.C.eval (appendVec (f2 k) (fun c => ∑ j : Fin k.val,
          uhaLeft (fun j' : Fin k.val => lay.score (f2 k) (f2 ⟨j'.val, j'.isLt.trans k.isLt⟩)) j *
            f2 ⟨j.val, j.isLt.trans k.isLt⟩ c)) =
        lay.C.eval (appendVec (fAll sk) (fun c => ∑ j : Fin sk.val,
          uhaLeft (fun j' : Fin sk.val =>
            lay.score (fAll sk) (fAll ⟨j'.val, j'.isLt.trans sk.isLt⟩)) j *
            fAll ⟨j.val, j.isLt.trans sk.isLt⟩ c))
      rw [hk_eq, hv2, hvAll]
    · have hkx : x < k := lt_trans hxy hyk
      have hx0 : 0 < x.val := by
        obtain ⟨j, hj, _⟩ := hdup x le_rfl (le_of_lt hxy)
        exact lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hj)
      have hkpos : 0 < k.val := lt_trans hx0 (Fin.lt_def.mp hkx)
      have hfk : f2 k = f1 k := ih2_gt k hyk
      let q := f1 k
      let sc1 : Fin k.val → ℝ := fun j => lay.score q (f1 ⟨j.val, j.isLt.trans k.isLt⟩)
      let sc2 : Fin k.val → ℝ := fun j => lay.score q (f2 ⟨j.val, j.isLt.trans k.isLt⟩)
      obtain ⟨j₀, ⟨hmax1, hleft1⟩, _⟩ := existsUnique_leftmost_max hkpos sc1
      have hj₀_not_mid : ¬ (x.val ≤ j₀.val ∧ j₀.val ≤ y.val) := by
        rintro ⟨hxj, hjy⟩
        let j₀f : Fin (wAll.length + 1) := ⟨j₀.val, j₀.isLt.trans k.isLt⟩
        obtain ⟨j', hj'x, hfj'⟩ := hdup j₀f (Fin.le_def.mpr hxj) (Fin.le_def.mpr hjy)
        have hj'lt : j'.val < k.val := lt_trans (Fin.lt_def.mp hj'x) (Fin.lt_def.mp hkx)
        have hj'j0 : j'.val < j₀.val := lt_of_lt_of_le (Fin.lt_def.mp hj'x) hxj
        have hlt := hleft1 ⟨j'.val, hj'lt⟩ (Fin.lt_def.mpr hj'j0)
        have heq1 : f1 j' = f1 j₀f := by
          rw [ih1_le j' (le_of_lt (lt_trans hj'x hxy)), ih1_le j₀f (Fin.le_def.mpr hjy), hfj']
        dsimp only [sc1] at hlt
        change lay.score q (f1 j') < lay.score q (f1 j₀f) at hlt
        rw [heq1] at hlt; exact lt_irrefl _ hlt
      have hval0 : f2 ⟨j₀.val, j₀.isLt.trans k.isLt⟩ = f1 ⟨j₀.val, j₀.isLt.trans k.isLt⟩ := by
        by_cases hlt : j₀.val < x.val
        · rw [ih2_lt _ (Fin.lt_def.mpr hlt),
            ih1_le _ (le_of_lt (lt_trans (Fin.lt_def.mpr hlt) hxy))]
        · exact ih2_gt _ (Fin.lt_def.mpr (show y.val < j₀.val by omega))
      have hmax2 : ∀ j : Fin k.val, sc2 j ≤ sc2 j₀ := by
        intro j
        dsimp only [sc2]; rw [hval0]
        let jf : Fin (wAll.length + 1) := ⟨j.val, j.isLt.trans k.isLt⟩
        by_cases hjx : j.val < x.val
        · rw [ih2_lt jf (Fin.lt_def.mpr hjx),
            ← ih1_le jf (le_of_lt (lt_trans (Fin.lt_def.mpr hjx) hxy))]
          exact hmax1 j
        · by_cases hjy : j.val ≤ y.val
          · have hjs := hswap_in jf (Fin.le_def.mpr (show x.val ≤ j.val by omega))
              (Fin.le_def.mpr hjy)
            obtain ⟨j', hj'x, hfj'⟩ := hdup _ hjs.1 hjs.2
            have hj'k : j'.val < k.val := lt_trans (Fin.lt_def.mp hj'x) (Fin.lt_def.mp hkx)
            rw [ih2_mid jf (Fin.le_def.mpr (show x.val ≤ j.val by omega)) (Fin.le_def.mpr hjy),
              ← hfj', ← ih1_le j' (le_of_lt (lt_trans hj'x hxy))]
            exact hmax1 ⟨j'.val, hj'k⟩
          · rw [ih2_gt ⟨j.val, j.isLt.trans k.isLt⟩ (Fin.lt_def.mpr (show y.val < j.val by omega))]
            exact hmax1 j
      have hleft2 : ∀ j : Fin k.val, j < j₀ → sc2 j < sc2 j₀ := by
        intro j hjj₀
        dsimp only [sc2]; rw [hval0]
        let jf : Fin (wAll.length + 1) := ⟨j.val, j.isLt.trans k.isLt⟩
        by_cases hjx : j.val < x.val
        · rw [ih2_lt jf (Fin.lt_def.mpr hjx),
            ← ih1_le jf (le_of_lt (lt_trans (Fin.lt_def.mpr hjx) hxy))]
          exact hleft1 j hjj₀
        · by_cases hjy : j.val ≤ y.val
          · have hjs := hswap_in jf (Fin.le_def.mpr (show x.val ≤ j.val by omega))
              (Fin.le_def.mpr hjy)
            obtain ⟨j', hj'x, hfj'⟩ := hdup _ hjs.1 hjs.2
            have hj'lt : j'.val < j₀.val := by
              have := Fin.lt_def.mp hjj₀; have := Fin.lt_def.mp hj'x; omega
            have hj'k : j'.val < k.val := lt_trans hj'lt j₀.isLt
            rw [ih2_mid jf (Fin.le_def.mpr (show x.val ≤ j.val by omega)) (Fin.le_def.mpr hjy),
              ← hfj', ← ih1_le j' (le_of_lt (lt_trans hj'x hxy))]
            exact hleft1 ⟨j'.val, hj'k⟩ (Fin.lt_def.mpr hj'lt)
          · rw [ih2_gt ⟨j.val, j.isLt.trans k.isLt⟩ (Fin.lt_def.mpr (show y.val < j.val by omega))]
            exact hleft1 j hjj₀
      simp only [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked]
      change lay.C.eval (appendVec (f2 k) (fun c => ∑ j : Fin k.val,
          uhaLeft (fun j' : Fin k.val => lay.score (f2 k) (f2 ⟨j'.val, j'.isLt.trans k.isLt⟩)) j *
            f2 ⟨j.val, j.isLt.trans k.isLt⟩ c)) =
        lay.C.eval (appendVec (f1 k) (fun c => ∑ j : Fin k.val,
          uhaLeft (fun j' : Fin k.val => lay.score (f1 k) (f1 ⟨j'.val, j'.isLt.trans k.isLt⟩)) j *
            f1 ⟨j.val, j.isLt.trans k.isLt⟩ c))
      rw [hfk]
      have hs1 := sum_uhaLeft_smul sc1 (fun j : Fin k.val => f1 ⟨j.val, j.isLt.trans k.isLt⟩)
        j₀ hmax1 hleft1
      have hs2 := sum_uhaLeft_smul sc2 (fun j : Fin k.val => f2 ⟨j.val, j.isLt.trans k.isLt⟩)
        j₀ hmax2 hleft2
      change lay.C.eval (appendVec q (fun c => ∑ j : Fin k.val, uhaLeft sc2 j *
          f2 ⟨j.val, j.isLt.trans k.isLt⟩ c)) =
        lay.C.eval (appendVec q (fun c => ∑ j : Fin k.val, uhaLeft sc1 j *
          f1 ⟨j.val, j.isLt.trans k.isLt⟩ c))
      rw [hs1, hs2, hval0]

private theorem transformer_eval_last_of_len {α : Type*} {d s N : ℕ} (T : Transformer α d s)
    (wt : WeightNormalizer) (w : List α) (hN : w.length = N) :
    T.eval wt w (Fin.last w.length) =
      T.layers.eval wt (fun j : Fin (N + 1) =>
        let tok : Option α := if h : j.val < w.length then some (w[j.val]'h) else none
        fun c => T.tokenEm tok c + T.pe j.val (N + 1) c) (Fin.last N) := by
  cases hN; rfl

/-- **Theorem 2 literal-leftmost disproof (`main.tex:391-394, 524-529`)**: no strict-future-masked
UHAT with literal leftmost tie-breaking (`uhaLeft`) and finite-image PEs recognizes the star-free
(`FO[<]` and `FO[Mon]`) language `lastNonOneZeroLang` over `Fin 3`. -/
theorem not_lastNonOneZeroLang_mem_leftMaskedUHAT_finitePE :
    ¬ InLeftMaskedUHAT_FinitePE lastNonOneZeroLang := by
  classical
  rintro ⟨d, s, T, hmode, hfin, hacc⟩
  let R : Finset (Fin d → ℝ) := hfin.toFinset
  have hR : ∀ i N, T.pe i N ∈ R := fun i N =>
    hfin.mem_toFinset.mpr ⟨(i, N), rfl⟩
  have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨T.pe 0 1, hR 0 1⟩
  let H := stackHotBound R.card T.layers
  let K := 2 * (H + 2)
  let N := R.card * K + 1
  have hex_fiber : ∃ p ∈ R,
      K ≤ (Finset.univ.filter (fun i : Fin N => T.pe i.val (N + 1) = p)).card := by
    by_contra hall
    push Not at hall
    have hsum :
        ∑ p ∈ R, (Finset.univ.filter (fun i : Fin N => T.pe i.val (N + 1) = p)).card = N := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin N => T.pe i.val (N + 1))
        (s := (Finset.univ : Finset (Fin N))) (t := R) (fun i _ => hR i.val (N + 1))
      simpa using h1.symm
    have hle : ∑ p ∈ R, (Finset.univ.filter (fun i : Fin N => T.pe i.val (N + 1) = p)).card ≤
        R.card * (K - 1) := by
      calc ∑ p ∈ R, (Finset.univ.filter (fun i : Fin N => T.pe i.val (N + 1) = p)).card
          ≤ ∑ _p ∈ R, (K - 1) := Finset.sum_le_sum fun p hp => Nat.le_sub_one_of_lt (hall p hp)
        _ = R.card * (K - 1) := by simp
    have hKpos : 1 ≤ K := by omega
    have : R.card * (K - 1) < N := by
      have : R.card * (K - 1) + R.card = R.card * K := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hKpos]
      omega
    omega
  obtain ⟨pStar, _, hpCard⟩ := hex_fiber
  let fiber : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => T.pe i.val (N + 1) = pStar)
  let fibList : List (Fin N) := fiber.sort (· ≤ ·)
  have hfibLen : K ≤ fibList.length := by simpa [fibList] using hpCard
  have hfibSorted : fibList.Pairwise (· < ·) :=
    ((Finset.pairwise_sort fiber (· ≤ ·)).and (Finset.sort_nodup fiber (· ≤ ·))).imp fun h =>
      lt_of_le_of_ne h.1 h.2
  have hfib_lt : ∀ {a b : ℕ} (ha : a < fibList.length) (hb : b < fibList.length),
      a < b → fibList[a] < fibList[b] := fun ha hb hab =>
    List.pairwise_iff_getElem.mp hfibSorted _ _ ha hb hab
  have hfib_pe : ∀ {a : ℕ} (ha : a < fibList.length),
      T.pe (fibList[a]).val (N + 1) = pStar := fun ha =>
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha))).2
  let idx (m : ℕ) (hm : m < K) : Fin N := fibList[m]'(lt_of_lt_of_le hm hfibLen)
  let wAll : List (Fin 3) := List.ofFn fun j : Fin N =>
    if ∃ t : Fin (H + 2), idx (2 * t.val) (by omega) = j then (0 : Fin 3)
    else if ∃ t : Fin (H + 2), idx (2 * t.val + 1) (by omega) = j then (2 : Fin 3)
    else (1 : Fin 3)
  have hwAll_len : wAll.length = N := List.length_ofFn
  let Hot := stackHotSet T.tokenEm T.pe wAll T.layers
  have hHot_card : Hot.card ≤ H := card_stackHotSet_le T.tokenEm T.pe R hR T.layers hmode wAll
  have hex_good : ∃ t : Fin (H + 1),
      ∀ k : Fin (N + 1),
        (idx (2 * (t.val + 1)) (by omega)).val ≤ k.val →
        k.val ≤ (idx (2 * (t.val + 1) + 1) (by omega)).val →
        Fin.cast (congrArg (· + 1) hwAll_len.symm) k ∉ Hot := by
    by_contra hall
    push Not at hall
    choose hit hge hle hmem using hall
    have hinj : Function.Injective (fun t : Fin (H + 1) =>
        Fin.cast (congrArg (· + 1) hwAll_len.symm) (hit t)) := by
      intro t₁ t₂ heq
      have hval : (hit t₁).val = (hit t₂).val := by simpa using congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : t₁.val ≠ t₂.val) with hlt | hgt
      · have h1 : idx (2 * (t₁.val + 1) + 1) (by omega) < idx (2 * (t₂.val + 1)) (by omega) :=
          hfib_lt _ _ (by omega)
        have := Fin.lt_def.mp h1; have := hle t₁; have := hge t₂; omega
      · have h1 : idx (2 * (t₂.val + 1) + 1) (by omega) < idx (2 * (t₁.val + 1)) (by omega) :=
          hfib_lt _ _ (by omega)
        have := Fin.lt_def.mp h1; have := hle t₂; have := hge t₁; omega
    have hcard_le : H + 1 ≤ Hot.card := by
      have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (H + 1))))
        (fun t : Fin (H + 1) => Fin.cast (congrArg (· + 1) hwAll_len.symm) (hit t))
        (fun t _ => hmem t) (fun _ _ _ _ h => hinj h)
      simpa using hle
    omega
  obtain ⟨tStar, htStar⟩ := hex_good
  let xN : Fin N := idx (2 * (tStar.val + 1)) (by omega)
  let yN : Fin N := idx (2 * (tStar.val + 1) + 1) (by omega)
  have hxyN : xN < yN := hfib_lt _ _ (by omega)
  let x : Fin (N + 1) := ⟨xN.val, Nat.lt_succ_of_lt xN.isLt⟩
  let y : Fin (N + 1) := ⟨yN.val, Nat.lt_succ_of_lt yN.isLt⟩
  have hxy : x < y := Fin.lt_def.mpr (Fin.lt_def.mp hxyN)
  have hpe_xy : T.pe xN.val (N + 1) = T.pe yN.val (N + 1) := by
    rw [hfib_pe _, hfib_pe _]
  have hwAll_x : wAll[xN.val]'(by rw [hwAll_len]; exact xN.isLt) = 0 := by
    have hpos : ∃ t : Fin (H + 2), idx (2 * t.val) (by omega) = xN :=
      ⟨⟨tStar.val + 1, by omega⟩, rfl⟩
    simp only [wAll, List.getElem_ofFn, hpos, ↓reduceIte]
  have hwAll_y : wAll[yN.val]'(by rw [hwAll_len]; exact yN.isLt) = 2 := by
    have hnot0 : ¬ ∃ t : Fin (H + 2), idx (2 * t.val) (by omega) = yN := by
      rintro ⟨t, ht⟩
      rcases lt_or_gt_of_ne (show 2 * t.val ≠ 2 * (tStar.val + 1) + 1 by omega) with hlt | hgt
      · exact ne_of_lt (hfib_lt _ _ hlt) ht
      · exact ne_of_gt (hfib_lt _ _ hgt) ht
    have hpos2 : ∃ t : Fin (H + 2), idx (2 * t.val + 1) (by omega) = yN :=
      ⟨⟨tStar.val + 1, by omega⟩, rfl⟩
    simp only [wAll, List.getElem_ofFn, hnot0, hpos2, ↓reduceIte]
  let w1 : List (Fin 3) := List.ofFn fun j : Fin N =>
    if j.val ≤ yN.val then wAll[j.val]'(by rw [hwAll_len]; exact j.isLt) else (1 : Fin 3)
  let w2 : List (Fin 3) := List.ofFn fun j : Fin N =>
    if j = xN then (2 : Fin 3)
    else if j = yN then (0 : Fin 3)
    else if j.val ≤ yN.val then wAll[j.val]'(by rw [hwAll_len]; exact j.isLt) else (1 : Fin 3)
  have hw1_len : w1.length = N := List.length_ofFn
  have hw2_len : w2.length = N := List.length_ofFn
  have hw1_get : ∀ (j : ℕ) (hj : j < w1.length),
      w1[j]'hj = if j ≤ yN.val then wAll[j]'(by omega) else (1 : Fin 3) := fun j hj =>
    List.getElem_ofFn (h := hj)
  have hw2_get : ∀ (j : ℕ) (hj : j < w2.length),
      w2[j]'hj =
        if (⟨j, by omega⟩ : Fin N) = xN then (2 : Fin 3)
        else if (⟨j, by omega⟩ : Fin N) = yN then (0 : Fin 3)
        else if j ≤ yN.val then wAll[j]'(by omega) else (1 : Fin 3) := fun j hj =>
    List.getElem_ofFn (h := hj)
  have hswap := uhaLeft_swap_ind T.tokenEm T.pe T.layers hmode wAll w1 w2 hwAll_len hw1_len hw2_len
    x y hxy (fun k hxk hky => htStar k (Fin.le_def.mp hxk) (Fin.le_def.mp hky))
    (fun k hky => by
      dsimp only
      have hky' : k.val ≤ yN.val := Fin.le_def.mp hky
      have hk1 : k.val < w1.length := by rw [hw1_len]; exact lt_of_le_of_lt hky' yN.isLt
      have hkA : k.val < wAll.length := by rw [hwAll_len]; exact lt_of_le_of_lt hky' yN.isLt
      simp only [hk1, hkA, ↓reduceDIte, hw1_get k.val hk1, hky', ↓reduceIte])
    (fun k hkx => by
      dsimp only
      have hkx' : k.val < xN.val := Fin.lt_def.mp hkx
      have hky' : k.val ≤ yN.val := le_of_lt (lt_trans hkx' (Fin.lt_def.mp hxyN))
      have hklt : k.val < N := lt_of_le_of_lt hky' yN.isLt
      have hk2 : k.val < w2.length := by omega
      have hkA : k.val < wAll.length := by omega
      have hneX : (⟨k.val, hklt⟩ : Fin N) ≠ xN := fun h => by
        have hv : k.val = xN.val := congrArg Fin.val h; omega
      have hneY : (⟨k.val, hklt⟩ : Fin N) ≠ yN := fun h => by
        have hv : k.val = yN.val := congrArg Fin.val h; omega
      simp only [hk2, hkA, ↓reduceDIte, hw2_get k.val hk2, hneX, hneY, hky', ↓reduceIte])
    (fun k hyk => by
      dsimp only
      by_cases hklt : k.val < N
      · have hgt : yN.val < k.val := Fin.lt_def.mp hyk
        have hk1 : k.val < w1.length := by omega
        have hk2 : k.val < w2.length := by omega
        have hneX : (⟨k.val, hklt⟩ : Fin N) ≠ xN := fun h => by
          have hv : k.val = xN.val := congrArg Fin.val h
          have hlt := Fin.lt_def.mp hxyN; omega
        have hneY : (⟨k.val, hklt⟩ : Fin N) ≠ yN := fun h => by
          have hv : k.val = yN.val := congrArg Fin.val h; omega
        have hnotle : ¬ k.val ≤ yN.val := by omega
        simp only [hk1, hk2, ↓reduceDIte, hw1_get k.val hk1, hw2_get k.val hk2,
          hneX, hneY, hnotle, ↓reduceIte]
      · have hk1 : ¬ k.val < w1.length := by omega
        have hk2 : ¬ k.val < w2.length := by omega
        simp only [hk1, hk2, ↓reduceDIte])
    (fun k hxk hky => by
      dsimp only
      have hky' : k.val ≤ yN.val := Fin.le_def.mp hky
      have hklt : k.val < N := lt_of_le_of_lt hky' yN.isLt
      have hk2 : k.val < w2.length := by omega
      by_cases hkeqx : k = x
      · subst hkeqx
        have h1 : (⟨x.val, hklt⟩ : Fin N) = xN := Fin.ext rfl
        have hyA : y.val < wAll.length := by rw [hwAll_len]; exact yN.isLt
        simp only [hk2, hyA, ↓reduceDIte, hw2_get x.val hk2, h1, ↓reduceIte]
        funext c
        change T.tokenEm (some 2) c + T.pe xN.val (N + 1) c =
          T.tokenEm (some (wAll[yN.val]'hyA)) c + T.pe yN.val (N + 1) c
        rw [hwAll_y, hpe_xy]
      · by_cases hkeqy : k = y
        · subst hkeqy
          have hne : yN ≠ xN := ne_of_gt hxyN
          have h2 : (⟨y.val, hklt⟩ : Fin N) = yN := Fin.ext rfl
          have hxA : x.val < wAll.length := by rw [hwAll_len]; exact xN.isLt
          simp only [hk2, hxA, ↓reduceDIte, hw2_get y.val hk2, h2, hne, hkeqx, ↓reduceIte]
          funext c
          change T.tokenEm (some 0) c + T.pe yN.val (N + 1) c =
            T.tokenEm (some (wAll[xN.val]'hxA)) c + T.pe xN.val (N + 1) c
          rw [hwAll_x, hpe_xy]
        · have hneX : (⟨k.val, hklt⟩ : Fin N) ≠ xN := fun h =>
            hkeqx (Fin.ext (by simpa [x] using congrArg Fin.val h))
          have hneY : (⟨k.val, hklt⟩ : Fin N) ≠ yN := fun h =>
            hkeqy (Fin.ext (by simpa [y] using congrArg Fin.val h))
          have hkA : k.val < wAll.length := by omega
          simp only [hk2, hkA, ↓reduceDIte, hw2_get k.val hk2, hneX, hneY, hkeqx, hkeqy, hky',
            ↓reduceIte])
  have heq_last :
      T.eval uhaLeft w2 (Fin.last w2.length) = T.eval uhaLeft w1 (Fin.last w1.length) := by
    have h4 := hswap.2.2.2 (Fin.last N) (Fin.lt_def.mpr yN.isLt)
    rw [transformer_eval_last_of_len T uhaLeft w1 hw1_len,
      transformer_eval_last_of_len T uhaLeft w2 hw2_len]
    exact h4
  have hw2_mem : w2 ∈ lastNonOneZeroLang := by
    have hy2 : yN.val < w2.length := by rw [hw2_len]; exact yN.isLt
    refine ⟨⟨yN.val, hy2⟩, ?_, fun j hj => ?_⟩
    · have hne : yN ≠ xN := ne_of_gt hxyN
      change w2[yN.val]'hy2 = 0
      rw [hw2_get yN.val hy2]
      have hyN_eq : (⟨yN.val, by omega⟩ : Fin N) = yN := Fin.ext rfl
      simp only [hyN_eq, hne, ↓reduceIte]
    · have hgt : yN.val < j.val := Fin.lt_def.mp hj
      have hjlt : j.val < N := by rw [← hw2_len]; exact j.isLt
      have hneX : (⟨j.val, hjlt⟩ : Fin N) ≠ xN := fun h => by
        have hv : j.val = xN.val := congrArg Fin.val h
        have hlt := Fin.lt_def.mp hxyN; omega
      have hneY : (⟨j.val, hjlt⟩ : Fin N) ≠ yN := fun h => by
        have hv : j.val = yN.val := congrArg Fin.val h; omega
      have hnotle : ¬ j.val ≤ yN.val := by omega
      change w2[j.val]'j.isLt = 1
      rw [hw2_get j.val j.isLt]
      simp only [hneX, hneY, hnotle, ↓reduceIte]
  have hw1_notMem : w1 ∉ lastNonOneZeroLang := by
    rintro ⟨i, hi0, hall⟩
    have hilt : i.val < N := by rw [← hw1_len]; exact i.isLt
    have hiy : i.val < yN.val := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have hval : w1[i] = 2 := by
          change w1[i.val]'i.isLt = 2
          rw [hw1_get i.val i.isLt]
          have hle : i.val ≤ yN.val := by omega
          simp only [hle, ↓reduceIte]
          convert hwAll_y using 2
          exact heq.symm
        rw [hval] at hi0; exact absurd hi0 (by decide)
      · have hnotle : ¬ i.val ≤ yN.val := by omega
        have hval : w1[i] = 1 := by
          change w1[i.val]'i.isLt = 1
          rw [hw1_get i.val i.isLt]
          simp only [hnotle, ↓reduceIte]
        rw [hval] at hi0; exact absurd hi0 (by decide)
    have hy1 : yN.val < w1.length := by rw [hw1_len]; exact yN.isLt
    have h1 : w1[yN.val]'hy1 = 1 := hall ⟨yN.val, hy1⟩ (Fin.lt_def.mpr hiy)
    have h2 : w1[yN.val]'hy1 = 2 := by
      rw [hw1_get yN.val hy1]
      simp only [le_refl, ↓reduceIte]
      exact hwAll_y
    rw [h2] at h1; exact absurd h1 (by decide)
  have hmem1 : w1 ∈ T.accepts uhaLeft ↔ w2 ∈ T.accepts uhaLeft := by
    change 0 < dot T.acceptVec (T.eval uhaLeft w1 (Fin.last w1.length)) ↔
      0 < dot T.acceptVec (T.eval uhaLeft w2 (Fin.last w2.length))
    rw [heq_last]
  rw [hacc] at hmem1
  exact hw1_notMem (hmem1.mpr hw2_mem)

/-- **Theorem 2 literal-leftmost NoPE disproof (`main.tex:391-394, 524-529`)**: no
strict-future-masked NoPE-UHAT with literal leftmost tie-breaking (`uhaLeft`) recognizes the
star-free (`FO[<]`) language `lastNonOneZeroLang` over `Fin 3`. -/
theorem not_lastNonOneZeroLang_mem_leftMaskedNoPE_UHAT :
    ¬ InLeftMaskedNoPE_UHAT lastNonOneZeroLang := by
  rintro ⟨d, s, T, hmode, hnope, hacc⟩
  have hfin : T.pe.HasFiniteImage := by
    rw [hnope]
    refine (Set.finite_singleton (0 : Fin d → ℝ)).subset ?_
    rintro v ⟨⟨_, _⟩, rfl⟩; rfl
  exact not_lastNonOneZeroLang_mem_leftMaskedUHAT_finitePE ⟨d, s, T, hmode, hfin, hacc⟩

end Papers.arxiv_2509_24024
