module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barred Permutations, Anchored Barred Permutations, and the First D.I.E. Proof

Formalizes Section 1.1 of Konvalinka and Petersen, *The Eulerian numbers can D.I.E.*
(`arXiv:2511.19076`, `sec:p-partitions`):
- Barred permutations `BarredPerm n k` and their bijection with ball-in-box placements
  `Fin n → Fin (k + 1)` (`barredPermEquivBoxPlacement`, `card_barredPerm`, `des_le_of_barredPerm`,
  corresponding to Observations `obs1` and `obs2`).
- Anchored barred permutations `AnchoredBarredPerm n k` with float bars, unnecessary bars, and
  anchor bars (`card_anchoredBarredPerm_pureAnchor`, `card_anchoredBarredPermWithFloats`,
  corresponding to Observations `obs3` and `obs4`).
- The leftmost non-anchor toggle involution `iota1`, its permutation-fiber evaluation
  (`sum_sign_anchoredBarredPermOfPerm`, Observation `obs:perm`), and the alternating-sum
  identity `\eqref{eq1}` (`eulerianNumber_eq_alternating_sum`).

## Main declarations

- `Papers.«arxiv-2511.19076».BarredPerm`,
  `Papers.«arxiv-2511.19076».barredPermEquivBoxPlacement`,
  `Papers.«arxiv-2511.19076».card_barredPerm`,
  `Papers.«arxiv-2511.19076».des_le_of_barredPerm`: barred permutations and ball-in-box count.
- `Papers.«arxiv-2511.19076».AnchoredBarredPerm`,
  `Papers.«arxiv-2511.19076».card_anchoredBarredPerm_pureAnchor`,
  `Papers.«arxiv-2511.19076».card_anchoredBarredPermWithFloats`: anchored barred permutations
  and float-count slices.
- `Papers.«arxiv-2511.19076».iota1`,
  `Papers.«arxiv-2511.19076».sum_sign_anchoredBarredPermOfPerm`,
  `Papers.«arxiv-2511.19076».eulerianNumber_eq_alternating_sum`: the involution $\iota_1$,
  permutation-fiber identity, and Equation `\eqref{eq1}`.

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`):
- Observation `obs1` (lines 198–200): `barredPermEquivBoxPlacement`, `card_barredPerm`.
- Observation `obs2` (lines 204–206): `des_le_of_barredPerm`.
- Observation `obs3` (lines 222–224): `anchoredBarredPermPureAnchorEquiv`,
  `card_anchoredBarredPerm_pureAnchor`.
- Observation `obs4` (lines 228–230): `anchoredBarredPermWithFloatsEquiv`,
  `card_anchoredBarredPermWithFloats`.
- Involution $\iota_1$ and Equation `\eqref{eq1}` (lines 237–260): `iota1`, `iota1_involutive`,
  `iota1_sign_of_ne`, `iota1_fixed_iff`, `eulerianNumber_eq_alternating_sum`.
- Observation `obs:perm` (lines 268–275): `sum_sign_anchoredBarredPermOfPerm`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-! ### 1. Barred Permutations and Ball-in-Box Placements -/

section BarredPerm

/-- A barred permutation of `n` elements with `k` bars, specified by its underlying permutation
`perm : Equiv.Perm (Fin n)` (listing elements within each box in increasing order) and the number
`unnecessary g` of non-anchor bars in each gap `g : Fin (n + 1)` such that the total bar count
`des perm + ∑ g, unnecessary g` equals `k`. -/
@[ext]
structure BarredPerm (n k : ℕ) where
  /-- The underlying permutation obtained by reading the elements from left to right. -/
  perm : Equiv.Perm (Fin n)
  /-- The number of non-anchor bars in each of the `n + 1` gaps `0, 1, ..., n`. -/
  unnecessary : Fin (n + 1) → ℕ
  /-- The total number of anchor and non-anchor bars equals `k`. -/
  bar_count : des perm + ∑ g : Fin (n + 1), unnecessary g = k

noncomputable instance instFintypeBarredPerm (n k : ℕ) : Fintype (BarredPerm n k) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _)
    { toFun := fun p :
          {p : Equiv.Perm (Fin n) × (Fin (n + 1) → Fin (k + 1)) //
            des p.1 + ∑ g : Fin (n + 1), (p.2 g : ℕ) = k} ↦
        { perm := p.1.1
          unnecessary := fun g ↦ (p.1.2 g : ℕ)
          bar_count := p.2 }
      invFun := fun β ↦
        ⟨(β.perm, fun g ↦ ⟨β.unnecessary g, by
          have hle : β.unnecessary g ≤ ∑ g' : Fin (n + 1), β.unnecessary g' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)
          have := β.bar_count
          omega⟩), β.bar_count⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun β ↦ by ext <;> rfl }

/-- Observation `obs2`: if `β` is a barred permutation of `n` elements with `k` bars, then its
underlying permutation has at most `k` descents (`des β.perm ≤ k`). -/
theorem des_le_of_barredPerm {n k : ℕ} (β : BarredPerm n k) : des β.perm ≤ k := by
  have := β.bar_count
  omega

/-- The box index `0 ≤ boxPos β a ≤ k` of the ball at position `a : Fin n` in `β : BarredPerm n k`,
counting all non-anchor and anchor bars strictly to the left of position `a`. -/
def BarredPerm.boxPos {n k : ℕ} (β : BarredPerm n k) (a : Fin n) : Fin (k + 1) :=
  ⟨(∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ a), β.unnecessary g) +
      #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < a), by
    have h1 : (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ a), β.unnecessary g) ≤
        ∑ g : Fin (n + 1), β.unnecessary g :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < a) ≤ des β.perm :=
      Finset.card_filter_le _ _
    have := β.bar_count
    omega⟩

private lemma barredPerm_boxPos_step {n k : ℕ} (β : BarredPerm n k) (i : Fin (n - 1)) :
    (β.boxPos (posRight i) : ℕ) =
      (β.boxPos (posLeft i) : ℕ) + β.unnecessary ⟨i + 1, by omega⟩ +
        if i ∈ descents β.perm then 1 else 0 := by
  classical
  have hL : (β.boxPos (posLeft i) : ℕ) =
      (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i), β.unnecessary g) +
        #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i) := by
    simp only [BarredPerm.boxPos, val_posLeft]
    congr 1
  have hR : (β.boxPos (posRight i) : ℕ) =
      (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i + 1), β.unnecessary g) +
        #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i + 1) := by
    simp only [BarredPerm.boxPos, val_posRight]
    congr 1
  have hsum :
      (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i + 1), β.unnecessary g) =
        (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i), β.unnecessary g) +
          β.unnecessary ⟨i + 1, by omega⟩ := by
    have hfilt :
        Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i + 1) =
          insert (⟨i + 1, by omega⟩ : Fin (n + 1))
            (Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨i + 1, by omega⟩ : Fin (n + 1)) ∉
        Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ i) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hcard :
      #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i + 1) =
        #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i) +
          if i ∈ descents β.perm then 1 else 0 := by
    have hfilt :
        (descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i + 1) =
          (descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i) ∪
            (descents β.perm |>.filter fun r : Fin (n - 1) ↦ r = i) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hr, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl ⟨hr, hlt'⟩
        · exact Or.inr ⟨hr, Fin.ext heq⟩
      · rcases h with ⟨hr, hlt⟩ | ⟨hr, rfl⟩
        · exact ⟨hr, Nat.lt_succ_of_lt hlt⟩
        · exact ⟨hr, Nat.lt_succ_self _⟩
    have hdisj :
        Disjoint (descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < i)
          (descents β.perm |>.filter fun r : Fin (n - 1) ↦ r = i) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by subst h2; omega
    have hsing :
        #(descents β.perm |>.filter fun r : Fin (n - 1) ↦ r = i) =
          if i ∈ descents β.perm then 1 else 0 := by
      by_cases hi : i ∈ descents β.perm
      · have heq : (descents β.perm |>.filter fun r : Fin (n - 1) ↦ r = i) = {i} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hi, rfl⟩⟩
        rw [heq, Finset.card_singleton, ite_eq_left hi]
      · have hemp : (descents β.perm |>.filter fun r : Fin (n - 1) ↦ r = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr hri
          exact hi (hri ▸ hr)
        rw [hemp, Finset.card_empty, ite_eq_right hi]
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hsing]
  rw [hR, hL, hsum, hcard]
  ring

private lemma barredPerm_boxPos_mono {n k : ℕ} (β : BarredPerm n k) :
    Monotone (fun a : Fin n ↦ (β.boxPos a : ℕ)) := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing a b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have ha1 : (a : ℕ) + 1 < n := by omega
    let a' : Fin n := ⟨a + 1, ha1⟩
    have hstep := barredPerm_boxPos_step β ⟨a, by omega⟩
    have hle1 : (β.boxPos a : ℕ) ≤ (β.boxPos a' : ℕ) := by
      change (β.boxPos (posLeft ⟨a, by omega⟩) : ℕ) ≤ (β.boxPos (posRight ⟨a, by omega⟩) : ℕ)
      omega
    exact hle1.trans (ih (Fin.le_def.mpr (by dsimp [a']; omega)) (by dsimp [a']; omega))

private lemma barredPerm_perm_strictMono_of_boxPos_eq {n k : ℕ} (β : BarredPerm n k)
    {a b : Fin n} (hab : a < b) (hbox : β.boxPos a = β.boxPos b) :
    β.perm a < β.perm b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
  induction d generalizing a b with
  | zero =>
    let i : Fin (n - 1) := ⟨a, by omega⟩
    have hstep := barredPerm_boxPos_step β i
    have ha : posLeft i = a := rfl
    have hb : posRight i = b := Fin.ext (by rw [val_posRight]; dsimp [i]; omega)
    rw [ha, hb, hbox] at hstep
    have hnot_des : i ∉ descents β.perm := by
      intro hdes
      rw [ite_eq_left hdes] at hstep
      omega
    rw [mem_descents_iff, not_lt, ha, hb] at hnot_des
    exact lt_of_le_of_ne hnot_des (β.perm.injective.ne hab.ne)
  | succ d ih =>
    have ha1 : (a : ℕ) + 1 < n := by omega
    let a' : Fin n := ⟨a + 1, ha1⟩
    have hle1 : (β.boxPos a : ℕ) ≤ (β.boxPos a' : ℕ) :=
      barredPerm_boxPos_mono β (Fin.le_def.mpr (by dsimp [a']; omega))
    have hle2 : (β.boxPos a' : ℕ) ≤ (β.boxPos b : ℕ) :=
      barredPerm_boxPos_mono β (Fin.le_def.mpr (by dsimp [a']; omega))
    have heq_a' : β.boxPos a = β.boxPos a' :=
      Fin.ext (by have := congrArg Fin.val hbox; omega)
    have hlt1 : β.perm a < β.perm a' := by
      let i : Fin (n - 1) := ⟨a, by omega⟩
      have hstep := barredPerm_boxPos_step β i
      have ha : posLeft i = a := rfl
      have ha' : posRight i = a' := Fin.ext (by rw [val_posRight])
      rw [ha, ha', heq_a'] at hstep
      have hnot_des : i ∉ descents β.perm := by
        intro hdes; rw [ite_eq_left hdes] at hstep; omega
      rw [mem_descents_iff, not_lt, ha, ha'] at hnot_des
      exact lt_of_le_of_ne hnot_des
        (β.perm.injective.ne (Fin.lt_def.mpr (by dsimp [a']; omega)).ne)
    exact hlt1.trans (ih (Fin.lt_def.mpr (by dsimp [a']; omega)) (heq_a'.symm.trans hbox)
      (by dsimp [a']; omega))

/-- Maps `β : BarredPerm n k` to the ball-in-box placement `f : Fin n → Fin (k + 1)` sending
each ball `x : Fin n` to the box index of its position `β.perm.symm x`. -/
def BarredPerm.toBoxPlacement {n k : ℕ} (β : BarredPerm n k) : Fin n → Fin (k + 1) :=
  fun x ↦ β.boxPos (β.perm.symm x)

/-- Lexicographic sorting key `(f x, x)` placing balls in weakly increasing box order with
ties broken by increasing ball label. -/
def boxSortKey {n k : ℕ} (f : Fin n → Fin (k + 1)) (x : Fin n) : Fin (k + 1) ×ₗ Fin n :=
  toLex (f x, x)

private lemma boxSortKey_injective {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    Function.Injective (boxSortKey f) := by
  intro x y h
  exact (Prod.mk.inj (toLex.injective h)).2

lemma sortPermOfBox_card {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    (Finset.univ.image (boxSortKey f)).card = n := by
  rw [Finset.card_image_of_injective _ (boxSortKey_injective f),
    Finset.card_univ, Fintype.card_fin]

lemma sortPermOfBox_hmem {n k : ℕ} (f : Fin n → Fin (k + 1)) (a : Fin n) :
    ∃ x : Fin n,
      boxSortKey f x =
        (((Finset.univ.image (boxSortKey f)).orderIsoOfFin (sortPermOfBox_card f)) a).1 := by
  rcases Finset.mem_image.mp
      (((Finset.univ.image (boxSortKey f)).orderIsoOfFin (sortPermOfBox_card f)) a).2 with
    ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- The canonical sorting permutation `sortPermOfBox f : Equiv.Perm (Fin n)` of a ball-in-box
placement `f : Fin n → Fin (k + 1)`. -/
noncomputable def sortPermOfBox {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    Equiv.Perm (Fin n) :=
  let iso : Fin n ≃o (Finset.univ.image (boxSortKey f)) :=
    (Finset.univ.image (boxSortKey f)).orderIsoOfFin (sortPermOfBox_card f)
  let toF : Fin n → Fin n := fun a ↦ Classical.choose (sortPermOfBox_hmem f a)
  have hspec : ∀ a : Fin n, boxSortKey f (toF a) = (iso a).1 :=
    fun a ↦ Classical.choose_spec (sortPermOfBox_hmem f a)
  have hinj : Function.Injective toF := fun a b h ↦ by
    apply iso.injective
    apply Subtype.ext
    rw [← hspec a, ← hspec b, h]
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩)

private lemma sortPermOfBox_apply_key {n k : ℕ} (f : Fin n → Fin (k + 1)) (a : Fin n)
    (hs : (Finset.univ.image (boxSortKey f)).card = n := sortPermOfBox_card f) :
    boxSortKey f (sortPermOfBox f a) =
      (((Finset.univ.image (boxSortKey f)).orderIsoOfFin hs) a).1 := by
  dsimp only [sortPermOfBox, Equiv.ofBijective_apply]
  exact (Classical.choose_spec (sortPermOfBox_hmem f a)).trans (by congr)

private lemma boxSortKey_sortPermOfBox_strictMono {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    StrictMono (fun a : Fin n ↦ boxSortKey f (sortPermOfBox f a)) := by
  intro a b hab
  dsimp only
  rw [sortPermOfBox_apply_key f a, sortPermOfBox_apply_key f b]
  exact ((Finset.univ.image (boxSortKey f)).orderIsoOfFin (sortPermOfBox_card f)).strictMono hab

private lemma sortPermOfBox_le_of_lt {n k : ℕ} (f : Fin n → Fin (k + 1)) {a b : Fin n}
    (hab : a < b) :
    (f (sortPermOfBox f a) : ℕ) ≤ (f (sortPermOfBox f b) : ℕ) := by
  have hlt : boxSortKey f (sortPermOfBox f a) < boxSortKey f (sortPermOfBox f b) :=
    boxSortKey_sortPermOfBox_strictMono f hab
  rcases Prod.Lex.lt_iff.mp hlt with hf | ⟨hf, _⟩
  · exact (Fin.lt_def.mp hf).le
  · exact (congrArg Fin.val hf).le

private lemma sortPermOfBox_unique {n k : ℕ} (f : Fin n → Fin (k + 1)) (π : Equiv.Perm (Fin n))
    (hmono : StrictMono (fun a : Fin n ↦ boxSortKey f (π a))) :
    π = sortPermOfBox f := by
  let s : Finset (Fin (k + 1) ×ₗ Fin n) := Finset.univ.image (boxSortKey f)
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ (boxSortKey_injective f),
      Finset.card_univ, Fintype.card_fin]
  let g : Fin n ↪ s :=
    ⟨fun a ↦ ⟨boxSortKey f (π a), Finset.mem_image.mpr ⟨π a, Finset.mem_univ _, rfl⟩⟩,
      fun a b h ↦ hmono.injective (Subtype.mk.inj h)⟩
  let iso₁ : Fin n ≃o s :=
    RelIso.ofSurjective ⟨g, fun {a b} ↦ hmono.le_iff_le⟩ fun y ↦ by
      rcases Finset.mem_image.mp y.2 with ⟨x, _, hx⟩
      refine ⟨π.symm x, Subtype.ext ?_⟩
      change boxSortKey f (π (π.symm x)) = y.1
      rw [Equiv.apply_symm_apply, hx]
  have heq : iso₁ = s.orderIsoOfFin hs := Subsingleton.elim _ _
  ext a
  have h1 : boxSortKey f (π a) = ((s.orderIsoOfFin hs) a).1 :=
    congrArg Subtype.val (congrFun (congrArg DFunLike.coe heq) a)
  have h2 := sortPermOfBox_apply_key f a hs
  exact congrArg Fin.val (boxSortKey_injective f (h1.trans h2.symm))

private lemma sortPermOfBox_descent_lt {n k : ℕ} (f : Fin n → Fin (k + 1)) (i : Fin (n - 1))
    (hi : i ∈ descents (sortPermOfBox f)) :
    (f (sortPermOfBox f (posLeft i)) : ℕ) + 1 ≤ (f (sortPermOfBox f (posRight i)) : ℕ) := by
  have hlt : boxSortKey f (sortPermOfBox f (posLeft i)) <
      boxSortKey f (sortPermOfBox f (posRight i)) :=
    boxSortKey_sortPermOfBox_strictMono f (Fin.lt_def.mpr (by simp))
  have hdesc := mem_descents_iff.mp hi
  rcases Prod.Lex.lt_iff.mp hlt with hf | ⟨_, hx⟩
  · exact Nat.succ_le_of_lt (Fin.lt_def.mp hf)
  · have h1 : (sortPermOfBox f (posRight i) : ℕ) < (sortPermOfBox f (posLeft i) : ℕ) :=
      Fin.lt_def.mp hdesc
    have h2 : (sortPermOfBox f (posLeft i) : ℕ) < (sortPermOfBox f (posRight i) : ℕ) :=
      Fin.lt_def.mp hx
    omega

private lemma telescope_sortPermOfBox {k : ℕ} (m : ℕ) (f : Fin (m + 1) → Fin (k + 1)) :
    (∑ i : Fin m,
      ((f (sortPermOfBox f (posRight i)) : ℕ) - (f (sortPermOfBox f (posLeft i)) : ℕ))) =
      (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) - (f (sortPermOfBox f ⟨0, by omega⟩) : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast :
        (f (sortPermOfBox f (posRight (Fin.last m))) : ℕ) -
          (f (sortPermOfBox f (posLeft (Fin.last m))) : ℕ) =
          (f (sortPermOfBox f ⟨m + 1, by omega⟩) : ℕ) -
            (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) := rfl
    let f' : Fin (m + 1) → Fin (k + 1) := fun j ↦ f (sortPermOfBox f j.castSucc)
    have hsub_perm : sortPermOfBox f' = Equiv.refl (Fin (m + 1)) := by
      symm
      refine sortPermOfBox_unique f' (Equiv.refl (Fin (m + 1))) fun a b hab ↦ ?_
      dsimp only [boxSortKey, f', Equiv.refl_apply]
      rw [Prod.Lex.lt_iff]
      have hle := sortPermOfBox_le_of_lt f
        (Fin.lt_def.mpr (Fin.lt_def.mp hab) : a.castSucc < b.castSucc)
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · right; exact ⟨Fin.ext heq, hab⟩
      · left; exact Fin.lt_def.mpr hlt
    have ih' := ih f'
    simp only [hsub_perm, Equiv.refl_apply, f'] at ih'
    have h0 : (⟨0, by omega⟩ : Fin (m + 1)).castSucc = (⟨0, by omega⟩ : Fin (m + 1 + 1)) := rfl
    have hm : (⟨m, by omega⟩ : Fin (m + 1)).castSucc = (⟨m, by omega⟩ : Fin (m + 1 + 1)) := rfl
    rw [h0, hm] at ih'
    have hstep_eq :
        (∑ i : Fin m,
          ((f (sortPermOfBox f (posRight i.castSucc)) : ℕ) -
            (f (sortPermOfBox f (posLeft i.castSucc)) : ℕ))) =
          (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) -
            (f (sortPermOfBox f ⟨0, by omega⟩) : ℕ) := ih'
    rw [hlast, hstep_eq]
    have hle1 : (f (sortPermOfBox f ⟨0, by omega⟩) : ℕ) ≤
        (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact le_rfl
      · exact sortPermOfBox_le_of_lt f (Fin.lt_def.mpr hm0)
    have hle2 : (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) ≤
        (f (sortPermOfBox f ⟨m + 1, by omega⟩) : ℕ) :=
      sortPermOfBox_le_of_lt f (Fin.lt_def.mpr (by dsimp; omega))
    omega

/-- Constructs a barred permutation `BarredPerm n k` from a ball-in-box placement
`f : Fin n → Fin (k + 1)`. -/
noncomputable def BarredPerm.ofBoxPlacement {n k : ℕ} (f : Fin n → Fin (k + 1)) : BarredPerm n k :=
  let u : Fin (n + 1) → ℕ := fun g ↦
    if hg0 : (g : ℕ) = 0 then
      if hn : 0 < n then (f (sortPermOfBox f ⟨0, hn⟩) : ℕ) else k
    else if hgn : (g : ℕ) = n then
      if hn : 0 < n then k - (f (sortPermOfBox f ⟨n - 1, by omega⟩) : ℕ) else 0
    else
      let i : Fin (n - 1) := ⟨(g : ℕ) - 1, by omega⟩
      (f (sortPermOfBox f (posRight i)) : ℕ) - (f (sortPermOfBox f (posLeft i)) : ℕ) -
        (if i ∈ descents (sortPermOfBox f) then 1 else 0)
  { perm := sortPermOfBox f
    unnecessary := u
    bar_count := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hdes : des (sortPermOfBox f) = 0 := by simp [des_def, descents_def]
        have hsum : ∑ g : Fin 1, u g = k := by simp [u]
        rw [hdes, zero_add]
        exact hsum
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hsplit :
            (∑ g : Fin (m + 1 + 1), u g) =
              u ⟨0, by omega⟩ + u ⟨m + 1, by omega⟩ +
                ∑ i : Fin m, u ⟨(i : ℕ) + 1, by omega⟩ := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have h0 : (0 : Fin (m + 1 + 1)) = ⟨0, by omega⟩ := rfl
          have hlast : (Fin.last m).succ = (⟨m + 1, by omega⟩ : Fin (m + 1 + 1)) := rfl
          have hcast :
              ∀ i : Fin m, i.castSucc.succ = (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1 + 1)) :=
            fun _ ↦ rfl
          simp_rw [h0, hlast, hcast]
          ring
        have hinner :
            (∑ i : Fin m, u ⟨(i : ℕ) + 1, by omega⟩) + des (sortPermOfBox f) =
              ∑ i : Fin m,
                ((f (sortPermOfBox f (posRight (i : Fin (m + 1 - 1)))) : ℕ) -
                  (f (sortPermOfBox f (posLeft (i : Fin (m + 1 - 1)))) : ℕ)) := by
          have hdes_eq : des (sortPermOfBox f) =
              ∑ i : Fin m, if i ∈ descents (sortPermOfBox f) then 1 else 0 := by
            simp [des_def, descents_def]
          rw [hdes_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          let i' : Fin (m + 1 - 1) := ⟨(i : ℕ), by omega⟩
          have hi_eq : (i : Fin (m + 1 - 1)) = i' := Fin.ext rfl
          have hu_i : u ⟨(i : ℕ) + 1, by omega⟩ =
              (f (sortPermOfBox f (posRight i')) : ℕ) -
                (f (sortPermOfBox f (posLeft i')) : ℕ) -
                (if i' ∈ descents (sortPermOfBox f) then 1 else 0) := by
            dsimp only [u]
            rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
            rfl
          rw [hu_i, hi_eq]
          by_cases hi : i' ∈ descents (sortPermOfBox f)
          · have hstep := sortPermOfBox_descent_lt f i' hi
            rw [ite_eq_left hi]
            omega
          · have hle := sortPermOfBox_le_of_lt f
              (Fin.lt_def.mpr (by rw [val_posLeft, val_posRight]; omega) :
                posLeft i' < posRight i')
            rw [ite_eq_right hi]
            omega
        have htele :
            (∑ i : Fin m,
              ((f (sortPermOfBox f (posRight (i : Fin (m + 1 - 1)))) : ℕ) -
                (f (sortPermOfBox f (posLeft (i : Fin (m + 1 - 1)))) : ℕ))) =
              (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) - (f (sortPermOfBox f ⟨0, by omega⟩) : ℕ) :=
          telescope_sortPermOfBox m f
        have hu0 : u ⟨0, by omega⟩ = (f (sortPermOfBox f ⟨0, by omega⟩) : ℕ) := by simp [u]
        have hum : u ⟨m + 1, by omega⟩ = k - (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) := by
          dsimp only [u]
          rw [dite_eq_right (by simp), dite_eq_left rfl, dite_eq_left hn]
          rfl
        have hle0m : (f (sortPermOfBox f ⟨0, by omega⟩) : ℕ) ≤
            (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact le_rfl
          · exact sortPermOfBox_le_of_lt f (Fin.lt_def.mpr hm)
        have hlemk : (f (sortPermOfBox f ⟨m, by omega⟩) : ℕ) ≤ k :=
          Nat.le_of_lt_succ (f (sortPermOfBox f ⟨m, by omega⟩)).isLt
        omega }

/-- Observation `obs1` (bijective form): barred permutations of `n` elements with `k` bars are in
canonical bijection with ball-in-box placements `Fin n → Fin (k + 1)`. -/
noncomputable def barredPermEquivBoxPlacement (n k : ℕ) :
    BarredPerm n k ≃ (Fin n → Fin (k + 1)) where
  toFun := BarredPerm.toBoxPlacement
  invFun := BarredPerm.ofBoxPlacement
  left_inv β := by
    have hmono : StrictMono (fun a : Fin n ↦ boxSortKey β.toBoxPlacement (β.perm a)) := by
      intro a b hab
      have hbox_a : β.toBoxPlacement (β.perm a) = β.boxPos a := by
        simp [BarredPerm.toBoxPlacement]
      have hbox_b : β.toBoxPlacement (β.perm b) = β.boxPos b := by
        simp [BarredPerm.toBoxPlacement]
      dsimp only [boxSortKey]
      rw [hbox_a, hbox_b, Prod.Lex.lt_iff]
      have hle : (β.boxPos a : ℕ) ≤ (β.boxPos b : ℕ) := barredPerm_boxPos_mono β hab.le
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · right
        dsimp only [ofLex_toLex]
        exact ⟨Fin.ext heq, barredPerm_perm_strictMono_of_boxPos_eq β hab (Fin.ext heq)⟩
      · left
        exact Fin.lt_def.mpr hlt
    have hperm : β.perm = sortPermOfBox β.toBoxPlacement := sortPermOfBox_unique _ _ hmono
    refine BarredPerm.ext hperm.symm (funext fun g ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hg0 : g = 0 := Fin.ext (by omega)
      subst hg0
      have hu0 : β.unnecessary 0 = k := by
        have := β.bar_count
        have hdes : des β.perm = 0 := by simp [des_def, descents_def]
        simp at this
        omega
      simp [BarredPerm.ofBoxPlacement, hu0]
    · dsimp only [BarredPerm.ofBoxPlacement]
      rw [← hperm]
      by_cases hg0 : (g : ℕ) = 0
      · rw [dite_eq_left hg0, dite_eq_left hn]
        have hg_eq : g = 0 := Fin.ext hg0
        rw [hg_eq]
        simp [BarredPerm.toBoxPlacement, BarredPerm.boxPos, Finset.filter_eq']
      · rw [dite_eq_right hg0]
        by_cases hgn : (g : ℕ) = n
        · rw [dite_eq_left hgn, dite_eq_left hn]
          have hg_eq : g = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hgn
          have hbox_last :
              (β.toBoxPlacement (β.perm ⟨n - 1, by omega⟩) : ℕ) =
                (∑ g' ∈ Finset.univ.filter (fun g' : Fin (n + 1) ↦ (g' : ℕ) ≤ n - 1),
                  β.unnecessary g') + des β.perm := by
            simp only [BarredPerm.toBoxPlacement, Equiv.symm_apply_apply, BarredPerm.boxPos]
            congr 1
            have hfilt :
                (descents β.perm |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < n - 1) =
                  descents β.perm := by
              ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact r.isLt
            rw [hfilt, des_def]
          have hsum_split :
              (∑ g' : Fin (n + 1), β.unnecessary g') =
                (∑ g' ∈ Finset.univ.filter (fun g' : Fin (n + 1) ↦ (g' : ℕ) ≤ n - 1),
                  β.unnecessary g') + β.unnecessary ⟨n, Nat.lt_succ_self n⟩ := by
            have hfilt :
                (Finset.univ : Finset (Fin (n + 1))) =
                  insert (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
                    (Finset.univ.filter (fun g' : Fin (n + 1) ↦ (g' : ℕ) ≤ n - 1)) := by
              ext g'; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
                true_and, Fin.ext_iff, true_iff]; omega
            have hnot : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉
                Finset.univ.filter (fun g' : Fin (n + 1) ↦ (g' : ℕ) ≤ n - 1) := by simp; omega
            conv_lhs => rw [hfilt, Finset.sum_insert hnot]
            ring
          rw [hg_eq]
          have := β.bar_count
          omega
        · rw [dite_eq_right hgn]
          let i : Fin (n - 1) := ⟨(g : ℕ) - 1, by omega⟩
          have hg_eq : ⟨(i : ℕ) + 1, by omega⟩ = g := Fin.ext (by dsimp [i]; omega)
          have hstep := barredPerm_boxPos_step β i
          have hL : (β.toBoxPlacement (β.perm (posLeft i)) : ℕ) =
              (β.boxPos (posLeft i) : ℕ) := by
            simp [BarredPerm.toBoxPlacement]
          have hR : (β.toBoxPlacement (β.perm (posRight i)) : ℕ) =
              (β.boxPos (posRight i) : ℕ) := by
            simp [BarredPerm.toBoxPlacement]
          rw [hL, hR, hstep, hg_eq]
          change ((↑(β.boxPos (posLeft i)) + β.unnecessary g +
              if i ∈ descents β.perm then 1 else 0) -
            ↑(β.boxPos (posLeft i)) -
              if i ∈ descents β.perm then 1 else 0) = β.unnecessary g
          omega
  right_inv f := by
    ext x
    let β := BarredPerm.ofBoxPlacement f
    let π := sortPermOfBox f
    suffices h : ∀ a : Fin n, (β.toBoxPlacement (π a) : ℕ) = (f (π a) : ℕ) by
      simpa using h (π.symm x)
    intro a
    obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = m := ⟨a, rfl⟩
    induction m generalizing a with
    | zero =>
      have hn : 0 < n := a.pos
      have ha0 : a = ⟨0, hn⟩ := Fin.ext hm
      rw [ha0]
      have hfilt_g :
          Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ 0) = {⟨0, by omega⟩} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hfilt_d : (descents π |>.filter fun r : Fin (n - 1) ↦ (r : ℕ) < 0) = ∅ := by
        ext r; simp
      have hperm_eq : β.perm = π := rfl
      simp only [BarredPerm.toBoxPlacement, hperm_eq, Equiv.symm_apply_apply, BarredPerm.boxPos,
        hfilt_g, Finset.sum_singleton, hfilt_d, Finset.card_empty, add_zero]
      change β.unnecessary ⟨0, by omega⟩ = (f (π ⟨0, hn⟩) : ℕ)
      simp [β, BarredPerm.ofBoxPlacement, π, hn]
    | succ m ih =>
      have hm_lt : m < n - 1 := by omega
      let i : Fin (n - 1) := ⟨m, hm_lt⟩
      have ha_eq : a = posRight i := Fin.ext (by simp [i, hm])
      have hleft_eq : (posLeft i : ℕ) = m := rfl
      have hperm_eq : β.perm = π := rfl
      have hstep := barredPerm_boxPos_step β i
      rw [hperm_eq] at hstep
      have hprev : (β.boxPos (posLeft i) : ℕ) = (f (π (posLeft i)) : ℕ) := by
        have := ih (posLeft i) hleft_eq
        simpa [BarredPerm.toBoxPlacement, hperm_eq] using this
      have hu_i : β.unnecessary ⟨(i : ℕ) + 1, by omega⟩ =
          (f (π (posRight i)) : ℕ) - (f (π (posLeft i)) : ℕ) -
            (if i ∈ descents π then 1 else 0) := by
        dsimp only [β, BarredPerm.ofBoxPlacement]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rfl
      have hle : (f (π (posLeft i)) : ℕ) + (if i ∈ descents π then 1 else 0) ≤
          (f (π (posRight i)) : ℕ) := by
        by_cases hi : i ∈ descents π
        · rw [ite_eq_left hi]; exact sortPermOfBox_descent_lt f i hi
        · rw [ite_eq_right hi]
          have hle0 := sortPermOfBox_le_of_lt f (Fin.lt_def.mpr (by simp) : posLeft i < posRight i)
          omega
      simp only [BarredPerm.toBoxPlacement, hperm_eq, Equiv.symm_apply_apply, ha_eq]
      rw [hstep, hprev, hu_i]
      omega

/-- Observation `obs1`: the number of barred permutations of `n` elements with `k` bars is
`(k + 1) ^ n`. -/
theorem card_barredPerm (n k : ℕ) : Fintype.card (BarredPerm n k) = (k + 1) ^ n := by
  rw [Fintype.card_congr (barredPermEquivBoxPlacement n k), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end BarredPerm

/-! ### 2. Anchored Barred Permutations and the Involution `iota1` -/

section AnchoredBarredPerm

/-- An anchored barred permutation of `n` elements with `k` bars, specified by its underlying
permutation `perm : Equiv.Perm (Fin n)` (whose descent gaps hold one anchor bar each), its set
`floats : Finset (Fin (n + 1))` of gaps holding a float bar, and its count `unnecessary g` of
unnecessary bars in each gap `g : Fin (n + 1)` such that
`des perm + floats.card + ∑ g, unnecessary g = k`. -/
@[ext]
structure AnchoredBarredPerm (n k : ℕ) where
  /-- The underlying permutation. -/
  perm : Equiv.Perm (Fin n)
  /-- The subset of gaps `0, 1, ..., n` containing a float bar (at most one per gap). -/
  floats : Finset (Fin (n + 1))
  /-- The number of unnecessary bars in each gap `0, 1, ..., n`. -/
  unnecessary : Fin (n + 1) → ℕ
  /-- The total number of anchor, float, and unnecessary bars equals `k`. -/
  bar_count : des perm + floats.card + ∑ g : Fin (n + 1), unnecessary g = k

/-- The number of float bars of an anchored barred permutation `β`. -/
def AnchoredBarredPerm.floatCount {n k : ℕ} (β : AnchoredBarredPerm n k) : ℕ :=
  β.floats.card

/-- The sign `(-1) ^ (# float bars)` of an anchored barred permutation `β`. -/
def AnchoredBarredPerm.sign {n k : ℕ} (β : AnchoredBarredPerm n k) : ℤ :=
  (-1 : ℤ) ^ β.floatCount

/-- Forgetting float bars maps `β : AnchoredBarredPerm n k` to `BarredPerm n (k - β.floatCount)`. -/
def AnchoredBarredPerm.forgetFloats {n k : ℕ} (β : AnchoredBarredPerm n k) :
    BarredPerm n (k - β.floatCount) where
  perm := β.perm
  unnecessary := β.unnecessary
  bar_count := by
    have := β.bar_count
    dsimp only [AnchoredBarredPerm.floatCount]
    omega

noncomputable instance instFintypeAnchoredBarredPerm (n k : ℕ) : Fintype (AnchoredBarredPerm n k) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _)
    { toFun := fun p :
          {p : Equiv.Perm (Fin n) × Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (k + 1)) //
            des p.1 + p.2.1.card + ∑ g : Fin (n + 1), (p.2.2 g : ℕ) = k} ↦
        { perm := p.1.1
          floats := p.1.2.1
          unnecessary := fun g ↦ (p.1.2.2 g : ℕ)
          bar_count := p.2 }
      invFun := fun β ↦
        ⟨(β.perm, β.floats, fun g ↦ ⟨β.unnecessary g, by
          have hle : β.unnecessary g ≤ ∑ g' : Fin (n + 1), β.unnecessary g' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)
          have := β.bar_count
          omega⟩), β.bar_count⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun β ↦ by ext <;> rfl }

/-- Anchored barred permutations of `n` elements with `k` bars and `i` float bars (`B_{n, k}^i`). -/
abbrev AnchoredBarredPermWithFloats (n k i : ℕ) :=
  {β : AnchoredBarredPerm n k // β.floatCount = i}

/-- Observation `obs4` (bijective form): for `i ≤ k`, anchored barred permutations with `k` bars
and `i` floats decompose as a choice of `i` float gaps in `Fin (n + 1)` together with a barred
permutation in `BarredPerm n (k - i)`. -/
def anchoredBarredPermWithFloatsEquiv (n k i : ℕ) (hik : i ≤ k) :
    AnchoredBarredPermWithFloats n k i ≃
      {F : Finset (Fin (n + 1)) // F.card = i} × BarredPerm n (k - i) where
  toFun β :=
    (⟨β.1.floats, β.2⟩,
      { perm := β.1.perm
        unnecessary := β.1.unnecessary
        bar_count := by
          have h1 := β.1.bar_count
          have h2 : β.1.floats.card = i := β.2
          omega })
  invFun p :=
    ⟨{ perm := p.2.perm
       floats := p.1.1
       unnecessary := p.2.unnecessary
       bar_count := by
         have h1 := p.2.bar_count
         have h2 := p.1.2
         omega }, p.1.2⟩
  left_inv β := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Observation `obs4`: for `i ≤ k`, `|B_{n, k}^i| = \binom{n + 1}{i} (k + 1 - i)^n` and every
element has sign `(-1) ^ i`. -/
theorem card_anchoredBarredPermWithFloats (n k i : ℕ) (hik : i ≤ k) :
    Fintype.card (AnchoredBarredPermWithFloats n k i) =
      (n + 1).choose i * (k + 1 - i) ^ n := by
  rw [Fintype.card_congr (anchoredBarredPermWithFloatsEquiv n k i hik),
    Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, card_barredPerm,
    show k - i + 1 = k + 1 - i by omega]

/-- Every element of `B_{n, k}^i` has sign `(-1) ^ i`. -/
theorem sign_eq_of_mem_anchoredBarredPermWithFloats {n k i : ℕ}
    (β : AnchoredBarredPermWithFloats n k i) : β.1.sign = (-1 : ℤ) ^ i := by
  rw [AnchoredBarredPerm.sign, β.2]

/-- Observation `obs3` (bijective form): anchored barred permutations of size `n` with `k` anchors
and no float or unnecessary bars are in bijection with permutations of `Fin n` having `k`
descents. -/
def anchoredBarredPermPureAnchorEquiv (n k : ℕ) :
    {β : AnchoredBarredPerm n k // β.floats = ∅ ∧ β.unnecessary = 0} ≃
      {π : Equiv.Perm (Fin n) // des π = k} where
  toFun β :=
    ⟨β.1.perm, by
      have h1 := β.1.bar_count
      rcases β.2 with ⟨hF, hu⟩
      rw [hF, hu] at h1
      simpa using h1⟩
  invFun π :=
    ⟨{ perm := π.1
       floats := ∅
       unnecessary := 0
       bar_count := by simp [π.2] }, ⟨rfl, rfl⟩⟩
  left_inv β := Subtype.ext (AnchoredBarredPerm.ext rfl β.2.1.symm β.2.2.symm)
  right_inv π := by ext; rfl

/-- Observation `obs3`: the number of anchored barred permutations of size `n` with `k` anchors and
no float or unnecessary bars equals the Eulerian number
$\langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle$. -/
theorem card_anchoredBarredPerm_pureAnchor (n k : ℕ) :
    Fintype.card {β : AnchoredBarredPerm n k // β.floats = ∅ ∧ β.unnecessary = 0} =
      eulerianNumber n k := by
  rw [Fintype.card_congr (anchoredBarredPermPureAnchorEquiv n k), eulerianNumber_def,
    Fintype.card_subtype]

/-- The set of gaps `g : Fin (n + 1)` in `β : AnchoredBarredPerm n k` that contain at least one
non-anchor bar (either a float bar or an unnecessary bar). -/
def AnchoredBarredPerm.nonAnchorGaps {n k : ℕ} (β : AnchoredBarredPerm n k) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun g : Fin (n + 1) ↦ g ∈ β.floats ∨ 0 < β.unnecessary g

/-- The leftmost gap containing a non-anchor bar when `β.nonAnchorGaps` is nonempty. -/
def AnchoredBarredPerm.firstNonAnchorGap {n k : ℕ} (β : AnchoredBarredPerm n k)
    (hne : β.nonAnchorGaps.Nonempty) : Fin (n + 1) :=
  β.nonAnchorGaps.min' hne

lemma firstNonAnchorGap_prop {n k : ℕ} (β : AnchoredBarredPerm n k)
    (hne : β.nonAnchorGaps.Nonempty) :
    β.firstNonAnchorGap hne ∈ β.floats ∨ 0 < β.unnecessary (β.firstNonAnchorGap hne) :=
  (Finset.mem_filter.mp (Finset.min'_mem β.nonAnchorGaps hne)).2

/-- The sign-reversing involution `ι₁ : AnchoredBarredPerm n k → AnchoredBarredPerm n k` that
toggles the leftmost non-anchor bar between a float bar and an unnecessary bar, leaving pure-anchor
configurations fixed. -/
def iota1 {n k : ℕ} (β : AnchoredBarredPerm n k) : AnchoredBarredPerm n k :=
  if hne : β.nonAnchorGaps.Nonempty then
    let g := β.firstNonAnchorGap hne
    have hg_mem : g ∈ β.floats ∨ 0 < β.unnecessary g := firstNonAnchorGap_prop β hne
    if hgf : g ∈ β.floats then
      { perm := β.perm
        floats := β.floats.erase g
        unnecessary := Function.update β.unnecessary g (β.unnecessary g + 1)
        bar_count := by
          have hcard : (β.floats.erase g).card + 1 = β.floats.card :=
            Finset.card_erase_add_one hgf
          have hsum :
              (∑ g' : Fin (n + 1), Function.update β.unnecessary g (β.unnecessary g + 1) g') =
                (∑ g' : Fin (n + 1), β.unnecessary g') + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
            simp only [Function.update_self]
            have hrest :
                (∑ g' ∈ Finset.univ.erase g,
                  Function.update β.unnecessary g (β.unnecessary g + 1) g') =
                  ∑ g' ∈ Finset.univ.erase g, β.unnecessary g' := by
              refine Finset.sum_congr rfl fun g' hg' ↦ ?_
              exact Function.update_of_ne (Finset.ne_of_mem_erase hg') _ _
            rw [hrest]
            ring
          have := β.bar_count
          omega }
    else
      have hgu : 0 < β.unnecessary g := hg_mem.resolve_left hgf
      { perm := β.perm
        floats := insert g β.floats
        unnecessary := Function.update β.unnecessary g (β.unnecessary g - 1)
        bar_count := by
          have hcard : (insert g β.floats).card = β.floats.card + 1 :=
            Finset.card_insert_of_notMem hgf
          have hsum :
              (∑ g' : Fin (n + 1), Function.update β.unnecessary g (β.unnecessary g - 1) g') + 1 =
                ∑ g' : Fin (n + 1), β.unnecessary g' := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
            simp only [Function.update_self]
            have hrest :
                (∑ g' ∈ Finset.univ.erase g,
                  Function.update β.unnecessary g (β.unnecessary g - 1) g') =
                  ∑ g' ∈ Finset.univ.erase g, β.unnecessary g' := by
              refine Finset.sum_congr rfl fun g' hg' ↦ ?_
              exact Function.update_of_ne (Finset.ne_of_mem_erase hg') _ _
            rw [hrest]
            omega
          have := β.bar_count
          omega }
  else
    β

/-- `iota1` preserves the underlying permutation. -/
@[simp, grind =]
theorem iota1_perm {n k : ℕ} (β : AnchoredBarredPerm n k) : (iota1 β).perm = β.perm := by
  dsimp only [iota1]
  split_ifs <;> rfl

private lemma iota1_of_not_nonempty {n k : ℕ} {β : AnchoredBarredPerm n k}
    (hne : ¬ β.nonAnchorGaps.Nonempty) : iota1 β = β := by
  dsimp only [iota1]
  exact dite_eq_right hne

private lemma iota1_floats_of_mem {n k : ℕ} {β : AnchoredBarredPerm n k}
    (hne : β.nonAnchorGaps.Nonempty) (hgf : β.firstNonAnchorGap hne ∈ β.floats) :
    (iota1 β).floats = β.floats.erase (β.firstNonAnchorGap hne) := by
  dsimp only [iota1]
  rw [dite_eq_left hne, dite_eq_left hgf]

private lemma iota1_floats_of_notMem {n k : ℕ} {β : AnchoredBarredPerm n k}
    (hne : β.nonAnchorGaps.Nonempty) (hgf : β.firstNonAnchorGap hne ∉ β.floats) :
    (iota1 β).floats = insert (β.firstNonAnchorGap hne) β.floats := by
  dsimp only [iota1]
  rw [dite_eq_left hne, dite_eq_right hgf]

private lemma iota1_unnecessary_of_mem {n k : ℕ} {β : AnchoredBarredPerm n k}
    (hne : β.nonAnchorGaps.Nonempty) (hgf : β.firstNonAnchorGap hne ∈ β.floats) :
    (iota1 β).unnecessary =
      Function.update β.unnecessary (β.firstNonAnchorGap hne)
        (β.unnecessary (β.firstNonAnchorGap hne) + 1) := by
  dsimp only [iota1]
  rw [dite_eq_left hne, dite_eq_left hgf]

private lemma iota1_unnecessary_of_notMem {n k : ℕ} {β : AnchoredBarredPerm n k}
    (hne : β.nonAnchorGaps.Nonempty) (hgf : β.firstNonAnchorGap hne ∉ β.floats) :
    (iota1 β).unnecessary =
      Function.update β.unnecessary (β.firstNonAnchorGap hne)
        (β.unnecessary (β.firstNonAnchorGap hne) - 1) := by
  dsimp only [iota1]
  rw [dite_eq_left hne, dite_eq_right hgf]

private lemma iota1_nonAnchorGaps {n k : ℕ} (β : AnchoredBarredPerm n k) :
    (iota1 β).nonAnchorGaps = β.nonAnchorGaps := by
  by_cases hne : β.nonAnchorGaps.Nonempty
  · set g := β.firstNonAnchorGap hne
    by_cases hgf : g ∈ β.floats
    · have hf := iota1_floats_of_mem hne hgf
      have hu := iota1_unnecessary_of_mem hne hgf
      change (iota1 β).floats = β.floats.erase g at hf
      change (iota1 β).unnecessary = Function.update β.unnecessary g (β.unnecessary g + 1) at hu
      ext g'
      simp only [AnchoredBarredPerm.nonAnchorGaps, Finset.mem_filter, Finset.mem_univ, true_and,
        hf, hu]
      by_cases hgg' : g' = g
      · rw [hgg']; simp [hgf]
      · simp [Finset.mem_erase, hgg']
    · have hf := iota1_floats_of_notMem hne hgf
      have hu := iota1_unnecessary_of_notMem hne hgf
      change (iota1 β).floats = insert g β.floats at hf
      change (iota1 β).unnecessary = Function.update β.unnecessary g (β.unnecessary g - 1) at hu
      ext g'
      simp only [AnchoredBarredPerm.nonAnchorGaps, Finset.mem_filter, Finset.mem_univ, true_and,
        hf, hu]
      by_cases hgg' : g' = g
      · rw [hgg']
        exact ⟨fun _ ↦ firstNonAnchorGap_prop β hne,
          fun _ ↦ Or.inl (Finset.mem_insert_self g β.floats)⟩
      · simp [Finset.mem_insert, hgg']
  · rw [iota1_of_not_nonempty hne]

/-- `iota1` is an involution on `AnchoredBarredPerm n k`. -/
theorem iota1_involutive (n k : ℕ) : Function.Involutive (iota1 (n := n) (k := k)) := by
  intro β
  by_cases hne : β.nonAnchorGaps.Nonempty
  · have hne' : (iota1 β).nonAnchorGaps.Nonempty := (iota1_nonAnchorGaps β).symm ▸ hne
    have hmin_eq : (iota1 β).firstNonAnchorGap hne' = β.firstNonAnchorGap hne := by
      dsimp only [AnchoredBarredPerm.firstNonAnchorGap]
      congr 1
      exact iota1_nonAnchorGaps β
    set g := β.firstNonAnchorGap hne
    have hg_mem : g ∈ β.floats ∨ 0 < β.unnecessary g := firstNonAnchorGap_prop β hne
    by_cases hgf : g ∈ β.floats
    · have hf1 := iota1_floats_of_mem hne hgf
      have hu1 := iota1_unnecessary_of_mem hne hgf
      change (iota1 β).floats = β.floats.erase g at hf1
      change (iota1 β).unnecessary = Function.update β.unnecessary g (β.unnecessary g + 1) at hu1
      have hgf' : (iota1 β).firstNonAnchorGap hne' ∉ (iota1 β).floats := by
        rw [hmin_eq, hf1]
        exact Finset.notMem_erase g β.floats
      have hf2 := iota1_floats_of_notMem hne' hgf'
      have hu2 := iota1_unnecessary_of_notMem hne' hgf'
      rw [hmin_eq, hf1] at hf2
      rw [hmin_eq, hu1] at hu2
      refine AnchoredBarredPerm.ext (by simp) (hf2.trans (Finset.insert_erase hgf))
        (funext fun x ↦ ?_)
      rw [hu2]
      by_cases hxg : x = g
      · subst hxg; simp
      · simp [hxg]
    · have hgu : 0 < β.unnecessary g := hg_mem.resolve_left hgf
      have hf1 := iota1_floats_of_notMem hne hgf
      have hu1 := iota1_unnecessary_of_notMem hne hgf
      change (iota1 β).floats = insert g β.floats at hf1
      change (iota1 β).unnecessary = Function.update β.unnecessary g (β.unnecessary g - 1) at hu1
      have hgf' : (iota1 β).firstNonAnchorGap hne' ∈ (iota1 β).floats := by
        rw [hmin_eq, hf1]
        exact Finset.mem_insert_self g β.floats
      have hf2 := iota1_floats_of_mem hne' hgf'
      have hu2 := iota1_unnecessary_of_mem hne' hgf'
      rw [hmin_eq, hf1] at hf2
      rw [hmin_eq, hu1] at hu2
      refine AnchoredBarredPerm.ext (by simp) (hf2.trans (Finset.erase_insert hgf))
        (funext fun x ↦ ?_)
      rw [hu2]
      by_cases hxg : x = g
      · subst hxg
        simp only [Function.update_self]
        omega
      · simp [hxg]
  · rw [iota1_of_not_nonempty hne, iota1_of_not_nonempty hne]

/-- Characterization of the fixed points (exceptions) of `iota1`: `iota1 β = β` if and only if
`β` has no float bars and no unnecessary bars. -/
theorem iota1_fixed_iff {n k : ℕ} (β : AnchoredBarredPerm n k) :
    iota1 β = β ↔ β.floats = ∅ ∧ β.unnecessary = 0 := by
  have hemp_iff : ¬ β.nonAnchorGaps.Nonempty ↔ β.floats = ∅ ∧ β.unnecessary = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem]
    simp only [AnchoredBarredPerm.nonAnchorGaps, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt, Nat.le_zero]
    exact ⟨fun h ↦ ⟨Finset.eq_empty_of_forall_notMem fun g ↦ (h g).1, funext fun g ↦ (h g).2⟩,
      fun ⟨hF, hu⟩ g ↦ by simp [hF, hu]⟩
  rw [← hemp_iff]
  constructor
  · intro hfix hne
    set g := β.firstNonAnchorGap hne
    by_cases hgf : g ∈ β.floats
    · have hnot : g ∉ (iota1 β).floats := by
        have hf := iota1_floats_of_mem hne hgf
        change (iota1 β).floats = β.floats.erase g at hf
        rw [hf]
        exact Finset.notMem_erase g β.floats
      rw [hfix] at hnot
      exact hnot hgf
    · have hmem : g ∈ (iota1 β).floats := by
        have hf := iota1_floats_of_notMem hne hgf
        change (iota1 β).floats = insert g β.floats at hf
        rw [hf]
        exact Finset.mem_insert_self g β.floats
      rw [hfix] at hmem
      exact hgf hmem
  · exact iota1_of_not_nonempty

/-- On every non-fixed anchored barred permutation, `iota1` changes the float count by `±1` and
therefore reverses the sign. -/
theorem iota1_sign_of_ne {n k : ℕ} (β : AnchoredBarredPerm n k) (hne_fix : iota1 β ≠ β) :
    (iota1 β).sign = -β.sign := by
  have hne : β.nonAnchorGaps.Nonempty := by
    by_contra hemp
    exact hne_fix (iota1_of_not_nonempty hemp)
  set g := β.firstNonAnchorGap hne
  by_cases hgf : g ∈ β.floats
  · have hcard : (iota1 β).floatCount + 1 = β.floatCount := by
      dsimp only [AnchoredBarredPerm.floatCount]
      have hf := iota1_floats_of_mem hne hgf
      change (iota1 β).floats = β.floats.erase g at hf
      rw [hf]
      exact Finset.card_erase_add_one hgf
    rw [AnchoredBarredPerm.sign, AnchoredBarredPerm.sign, ← hcard, pow_succ]
    ring
  · have hcard : (iota1 β).floatCount = β.floatCount + 1 := by
      dsimp only [AnchoredBarredPerm.floatCount]
      have hf := iota1_floats_of_notMem hne hgf
      change (iota1 β).floats = insert g β.floats at hf
      rw [hf]
      exact Finset.card_insert_of_notMem hgf
    rw [AnchoredBarredPerm.sign, AnchoredBarredPerm.sign, hcard, pow_succ]
    ring

/-- The fiber `\mathcal{B}_{\pi, k}` of anchored barred permutations with underlying permutation `π`
and `k` bars. -/
abbrev AnchoredBarredPermOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :=
  {β : AnchoredBarredPerm n k // β.perm = π}

/-- Observation `obs:perm`: for any permutation `π : Equiv.Perm (Fin n)` and `k : ℕ`, the signed
sum over `\mathcal{B}_{\pi, k}` equals `1` if `des π = k` and `0` otherwise. -/
theorem sum_sign_anchoredBarredPermOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    ∑ β : AnchoredBarredPermOfPerm π k, β.1.sign = if des π = k then 1 else 0 := by
  classical
  let ι_π : AnchoredBarredPermOfPerm π k → AnchoredBarredPermOfPerm π k :=
    fun β ↦ ⟨iota1 β.1, (iota1_perm β.1).trans β.2⟩
  have hinv : Function.Involutive ι_π := fun β ↦ Subtype.ext (iota1_involutive n k β.1)
  have hneg : ∀ β : AnchoredBarredPermOfPerm π k, ι_π β ≠ β → (ι_π β).1.sign = -β.1.sign :=
    fun β hne ↦ iota1_sign_of_ne β.1 (fun h ↦ hne (Subtype.ext h))
  rw [die_sum_eq_fixed (fun β : AnchoredBarredPermOfPerm π k ↦ β.1.sign) ι_π hinv hneg]
  by_cases hdes : des π = k
  · rw [ite_eq_left hdes]
    let β₀ : AnchoredBarredPermOfPerm π k :=
      ⟨{ perm := π, floats := ∅, unnecessary := 0, bar_count := by simp [hdes] }, rfl⟩
    have hfilt :
        (Finset.univ.filter fun β : AnchoredBarredPermOfPerm π k ↦ ι_π β = β) = {β₀} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff, ι_π, iota1_fixed_iff]
      refine ⟨fun ⟨hF, hu⟩ ↦ AnchoredBarredPerm.ext β.2 hF hu, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]
    simp [β₀, AnchoredBarredPerm.sign, AnchoredBarredPerm.floatCount]
  · rw [ite_eq_right hdes]
    have hfilt :
        (Finset.univ.filter fun β : AnchoredBarredPermOfPerm π k ↦ ι_π β = β) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro β _ hfix
      rcases (iota1_fixed_iff β.1).mp (congrArg Subtype.val hfix) with ⟨hF, hu⟩
      have hbc := β.1.bar_count
      rw [β.2, hF, hu] at hbc
      simp only [Finset.card_empty, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hbc
      exact hdes hbc
    rw [hfilt, Finset.sum_empty]

/-- **Equation `\eqref{eq1}`**: first D.I.E. alternating sum identity for Eulerian numbers:
$$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle =
  \sum_{i = 0}^{k} (-1)^i \binom{n + 1}{i} (k + 1 - i)^n.$$ -/
theorem eulerianNumber_eq_alternating_sum (n k : ℕ) :
    (eulerianNumber n k : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * ((n + 1).choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ n := by
  classical
  have hslice :
      (∑ β : AnchoredBarredPerm n k, β.sign) =
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * ((n + 1).choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1))
      (g := fun β : AnchoredBarredPerm n k ↦ β.floatCount)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hconst : ∀ β ∈ Finset.univ.filter (fun β : AnchoredBarredPerm n k ↦ β.floatCount = i),
          β.sign = (-1 : ℤ) ^ i := fun β hβ ↦ by
        rw [AnchoredBarredPerm.sign, (Finset.mem_filter.mp hβ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype, card_anchoredBarredPermWithFloats n k i hik]
      push_cast
      ring
    · intro β _
      have := β.bar_count
      dsimp only [AnchoredBarredPerm.floatCount]
      exact Finset.mem_range.mpr (by omega)
  have hdie : (∑ β : AnchoredBarredPerm n k, β.sign) = (eulerianNumber n k : ℤ) := by
    rw [die_sum_eq_fixed AnchoredBarredPerm.sign iota1 (iota1_involutive n k) iota1_sign_of_ne]
    have hconst : ∀ β ∈ Finset.univ.filter (fun β : AnchoredBarredPerm n k ↦ iota1 β = β),
        β.sign = 1 := fun β hβ ↦ by
      rcases (iota1_fixed_iff β).mp (Finset.mem_filter.mp hβ).2 with ⟨hF, _⟩
      simp [AnchoredBarredPerm.sign, AnchoredBarredPerm.floatCount, hF]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_eq :
        #(Finset.univ.filter fun β : AnchoredBarredPerm n k ↦ iota1 β = β) =
          Fintype.card {β : AnchoredBarredPerm n k // β.floats = ∅ ∧ β.unnecessary = 0} := by
      rw [Fintype.card_subtype]
      congr 1
      ext β
      simp [iota1_fixed_iff]
    rw [hcard_eq, card_anchoredBarredPerm_pureAnchor]
  exact hdie.symm.trans hslice

end AnchoredBarredPerm

end Papers.arxiv_2511_19076
