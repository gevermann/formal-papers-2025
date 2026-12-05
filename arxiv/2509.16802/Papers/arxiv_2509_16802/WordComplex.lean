module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.SemiSimplicial
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Bounded-Multiplicity Word Complex and Universal Acyclicity

Defines the bounded-multiplicity word semi-simplicial set `wordSimplicialSet G N r` of
length-`(q + 1)` words over a finite additive group `G` (`q ≤ N`) in which every letter occurs at
most `r` times, equipped with its free translation action `wordFreeGAction G N r`.

Proves the universal cycle-level acyclicity theorem (`wordComplex_exact`): for every frozen set
`F ⊆ G`, every capacity profile `cap : G → ℕ`, and every degree `d < ∑ g, cap g`, every relative
`∂_F`-cycle is a `∂_F`-boundary. In particular, whenever `N + 1 ≤ |G| * r`, the augmented chain
complex of `wordSimplicialSet G N r` is exact in all degrees `< N`
(`wordSimplicialSet_exact_zero`, `wordSimplicialSet_exact_succ`).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Relative Bounded-Multiplicity Word Complex -/

/-- A word of length `d` over `G` whose letter multiplicities equal `cap g` on the frozen set
`F` and are at most `cap g` outside `F`. -/
@[ext]
structure WordCell (G : Type*) [DecidableEq G] (F : Finset G) (cap : G → ℕ) (d : ℕ) where
  /-- The underlying word `Fin d → G`. -/
  word : Fin d → G
  /-- Exact multiplicity on frozen letters `g ∈ F`. -/
  eq_on_frozen : ∀ g ∈ F, (Finset.univ.filter fun i ↦ word i = g).card = cap g
  /-- Upper multiplicity bound on non-frozen letters `g ∉ F`. -/
  le_on_free : ∀ g ∉ F, (Finset.univ.filter fun i ↦ word i = g).card ≤ cap g

/-- Multiplicity count of letter `g` in a word `w : Fin d → G`. -/
@[expose]
def letterCount {G : Type*} [DecidableEq G] {d : ℕ} (w : Fin d → G) (g : G) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = g).card

/-- Deleting position `i` from a word `w : Fin (d + 1) → G` decreases the count of `w i` by `1`
and leaves all other letter counts unchanged. -/
private theorem letterCount_comp_succAbove {G : Type*} [DecidableEq G] {d : ℕ}
    (w : Fin (d + 1) → G) (i : Fin (d + 1)) (g : G) :
    letterCount (w ∘ i.succAbove) g + (if w i = g then 1 else 0) = letterCount w g := by
  unfold letterCount
  have hpart : Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g) =
      (Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g ∧ j ≠ i)) ∪
      (Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g ∧ j = i)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = i <;> simp [hj]
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g ∧ j ≠ i))
      (Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g ∧ j = i)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun k _ ↦ i.succAbove k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      exact ⟨hk, Fin.succAbove_ne i k⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.succAbove_right_injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.2
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
  · by_cases hwi : w i = g
    · rw [ite_eq_left hwi]
      have hsing : Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g ∧ j = i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hwi, h⟩⟩
      rw [hsing, Finset.card_singleton]
    · rw [ite_eq_right hwi]
      have hemp : Finset.univ.filter (fun j : Fin (d + 1) ↦ w j = g ∧ j = i) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hw hj; exact hwi (hj ▸ hw)
      rw [hemp, Finset.card_empty]

/-- Deleting a non-frozen position from a `WordCell G F cap (d + 1)` yields a
`WordCell G F cap d`. -/
def WordCell.deletePos {G : Type*} [DecidableEq G] {F : Finset G} {cap : G → ℕ} {d : ℕ}
    (w : WordCell G F cap (d + 1)) (i : Fin (d + 1)) (hi : w.word i ∉ F) :
    WordCell G F cap d where
  word := w.word ∘ i.succAbove
  eq_on_frozen g hg := by
    have hne : w.word i ≠ g := fun h ↦ hi (h ▸ hg)
    have hc := letterCount_comp_succAbove w.word i g
    rw [ite_eq_right hne, add_zero] at hc
    exact hc.trans (w.eq_on_frozen g hg)
  le_on_free g hg := by
    have hc := letterCount_comp_succAbove w.word i g
    have hle := w.le_on_free g hg
    unfold letterCount at hc
    omega

/-- Relative boundary of a single `WordCell` deleting only non-frozen positions. -/
noncomputable def wordBdryCell {G : Type*} [DecidableEq G] (F : Finset G) (cap : G → ℕ)
    (R : Type*) [CommRing R] {d : ℕ} (w : WordCell G F cap (d + 1)) :
    WordCell G F cap d →₀ R :=
  ∑ i : Fin (d + 1),
    if hi : w.word i ∉ F then
      Finsupp.single (w.deletePos i hi) ((-1 : R) ^ i.val)
    else 0

/-- Relative boundary operator `∂_F` on `WordCell G F cap (d + 1) →₀ R`. -/
noncomputable def wordBdry {G : Type*} [DecidableEq G] (F : Finset G) (cap : G → ℕ)
    (R : Type*) [CommRing R] {d : ℕ} (c : WordCell G F cap (d + 1) →₀ R) :
    WordCell G F cap d →₀ R :=
  c.sum fun w r ↦ r • wordBdryCell F cap R w

private theorem wordBdry_add {G : Type*} [DecidableEq G] {F : Finset G} {cap : G → ℕ}
    {R : Type*} [CommRing R] {d : ℕ} (c₁ c₂ : WordCell G F cap (d + 1) →₀ R) :
    wordBdry F cap R (c₁ + c₂) = wordBdry F cap R c₁ + wordBdry F cap R c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem finset_sum_finsupp_apply {ι α R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → α →₀ R) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem wordBdry_single {G : Type*} [DecidableEq G] {F : Finset G} {cap : G → ℕ}
    {R : Type*} [CommRing R] {d : ℕ} (w : WordCell G F cap (d + 1)) (r : R) :
    wordBdry F cap R (Finsupp.single w r) = r • wordBdryCell F cap R w :=
  Finsupp.sum_single_index (zero_smul R _)

private theorem wordBdry_smul {G : Type*} [DecidableEq G] {F : Finset G} {cap : G → ℕ}
    {R : Type*} [CommRing R] {d : ℕ} (a : R) (c : WordCell G F cap (d + 1) →₀ R) :
    wordBdry F cap R (a • c) = a • wordBdry F cap R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp [wordBdry]
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, wordBdry_add, wordBdry_add, smul_add, h₁, h₂]
  · intro w r
    rw [Finsupp.smul_single, smul_eq_mul, wordBdry_single, wordBdry_single, mul_smul]

private theorem wordBdry_sub {G : Type*} [DecidableEq G] {F : Finset G} {cap : G → ℕ}
    {R : Type*} [CommRing R] {d : ℕ} (c₁ c₂ : WordCell G F cap (d + 1) →₀ R) :
    wordBdry F cap R (c₁ - c₂) = wordBdry F cap R c₁ - wordBdry F cap R c₂ := by
  rw [sub_eq_add_neg, wordBdry_add]
  have hneg : wordBdry F cap R (-c₂) = -wordBdry F cap R c₂ := by
    simpa using wordBdry_smul (-1 : R) c₂
  rw [hneg, ← sub_eq_add_neg]

/-- `∂_F ∘ ∂_F = 0` on `WordCell`. -/
private theorem wordBdry_wordBdry {G : Type*} [DecidableEq G] (F : Finset G) (cap : G → ℕ)
    (R : Type*) [CommRing R] {d : ℕ} (c : WordCell G F cap (d + 2) →₀ R) :
    wordBdry F cap R (wordBdry F cap R c) = 0 := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp [wordBdry]
  · intro c₁ c₂ h₁ h₂
    rw [wordBdry_add, wordBdry_add, h₁, h₂, add_zero]
  · intro w r
    rw [wordBdry_single, wordBdry_smul]
    suffices h : wordBdry F cap R (wordBdryCell F cap R w) = 0 by rw [h, smul_zero]
    unfold wordBdryCell
    have hsum : ∀ (s : Finset (Fin (d + 2))) (f : Fin (d + 2) → WordCell G F cap (d + 1) →₀ R),
        wordBdry F cap R (∑ j ∈ s, f j) = ∑ j ∈ s, wordBdry F cap R (f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [wordBdry]
      | insert a s ha ih => rw [Finset.sum_insert ha, wordBdry_add, ih, Finset.sum_insert ha]
    rw [hsum]
    ext τ
    classical
    simp only [finset_sum_finsupp_apply, Finsupp.zero_apply]
    have hterm : ∀ j : Fin (d + 2),
        (wordBdry F cap R (if hj : w.word j ∉ F then
          Finsupp.single (w.deletePos j hj) ((-1 : R) ^ j.val) else 0)) τ =
        ∑ i : Fin (d + 1), (-1 : R) ^ i.val * (-1 : R) ^ j.val *
          (if w.word j ∉ F ∧ w.word (j.succAbove i) ∉ F ∧
            (w.word ∘ j.succAbove) ∘ i.succAbove = τ.word then (1 : R) else 0) := by
      intro j
      by_cases hj : w.word j ∉ F
      · rw [dite_eq_left hj, wordBdry_single, Finsupp.smul_apply, smul_eq_mul,
          wordBdryCell, finset_sum_finsupp_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (w.deletePos j hj).word i ∉ F
        · rw [dite_eq_left hi, Finsupp.single_apply]
          have hi' : w.word (j.succAbove i) ∉ F := hi
          by_cases heq : (w.deletePos j hj).deletePos i hi = τ
          · have hweq : (w.word ∘ j.succAbove) ∘ i.succAbove = τ.word := congrArg WordCell.word heq
            simp [heq, hj, hi', hweq, mul_comm]
          · have hweq : (w.word ∘ j.succAbove) ∘ i.succAbove ≠ τ.word := fun h ↦
              heq (WordCell.ext h)
            simp [heq, hweq]
        · rw [dite_eq_right hi]
          have hi' : ¬ w.word (j.succAbove i) ∉ F := hi
          simp [hi']
      · rw [dite_eq_right hj]
        simp [wordBdry, hj]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    cases d with
    | zero =>
      rw [Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul]
      have h0 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
      have h1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
      have hfun0 : (w.word ∘ (0 : Fin 2).succAbove) ∘ (0 : Fin 1).succAbove = τ.word :=
        funext fun x ↦ Fin.elim0 x
      have hfun1 : (w.word ∘ (1 : Fin 2).succAbove) ∘ (0 : Fin 1).succAbove = τ.word :=
        funext fun x ↦ Fin.elim0 x
      rw [h0, h1, hfun0, hfun1]
      by_cases h0F : w.word 0 ∉ F <;> by_cases h1F : w.word 1 ∉ F <;> simp [h0F, h1F]
    | succ d' =>
      refine sum_fin_succ_alternating_cancel
        (fun (i : Fin (d' + 2)) (j : Fin (d' + 3)) ↦
          if w.word j ∉ F ∧ w.word (j.succAbove i) ∉ F ∧
            (w.word ∘ j.succAbove) ∘ i.succAbove = τ.word then (1 : R) else 0)
        ?_
      intro i j hij
      have h1 : j.succ.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by
        change i.val < j.val + 1; exact Nat.lt_succ_of_le hij)
      have h2 : i.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ (by
        change i.val ≤ j.val; exact hij)
      have hcomp : (w.word ∘ j.succ.succAbove) ∘ i.succAbove =
          (w.word ∘ i.castSucc.succAbove) ∘ j.succAbove := by
        funext k
        simp only [Function.comp_apply]
        congr 1
        exact succAbove_succAbove_of_le hij k
      rw [h1, h2, hcomp]
      by_cases ha : w.word j.succ ∉ F <;> by_cases hb : w.word i.castSucc ∉ F <;> simp [ha, hb]

/-- Cycle predicate on `WordCell G F cap d`: trivial at `d = 0`, and `∂_F z = 0` at `d + 1`. -/
@[expose]
def IsWordCycle {G : Type*} [DecidableEq G] (F : Finset G) (cap : G → ℕ)
    (R : Type*) [CommRing R] : ∀ {d : ℕ}, (WordCell G F cap d →₀ R) → Prop
  | 0, _ => True
  | _ + 1, z => wordBdry F cap R z = 0

/-- Prepending a non-frozen letter `g₀` to a `WordCell` with `< cap g₀` copies of `g₀`. -/
private def WordCell.consFree {G : Type*} [DecidableEq G] {F : Finset G} {cap : G → ℕ} {d : ℕ}
    (g₀ : G) (hg₀F : g₀ ∉ F) (w : WordCell G F cap d)
    (hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀) :
    WordCell G F cap (d + 1) where
  word := Fin.cons g₀ w.word
  eq_on_frozen g hg := by
    have hne : g₀ ≠ g := fun h ↦ hg₀F (h ▸ hg)
    have hc := letterCount_comp_succAbove (Fin.cons g₀ w.word) 0 g
    have h0 : (Fin.cons g₀ w.word : Fin (d + 1) → G) 0 = g₀ := rfl
    have htail : Fin.cons g₀ w.word ∘ (0 : Fin (d + 1)).succAbove = w.word := by
      funext k; simp [Fin.succAbove_zero]
    rw [h0, htail, ite_eq_right hne, add_zero] at hc
    exact hc.symm.trans (w.eq_on_frozen g hg)
  le_on_free g hg := by
    have hc := letterCount_comp_succAbove (Fin.cons g₀ w.word) 0 g
    have h0 : (Fin.cons g₀ w.word : Fin (d + 1) → G) 0 = g₀ := rfl
    have htail : Fin.cons g₀ w.word ∘ (0 : Fin (d + 1)).succAbove = w.word := by
      funext k; simp [Fin.succAbove_zero]
    rw [h0, htail] at hc
    unfold letterCount at hc
    by_cases hgg : g₀ = g
    · subst hgg
      rw [ite_eq_left rfl] at hc
      omega
    · rw [ite_eq_right hgg, add_zero] at hc
      have hle := w.le_on_free g hg
      omega

/-- **Universal acyclicity of the bounded-multiplicity word complex**: for every frozen set
`F ⊆ G`, every capacity profile `cap : G → ℕ`, and every degree `d < ∑ g, cap g`, every
`∂_F`-cycle of degree `d` is a `∂_F`-boundary. -/
theorem wordComplex_exact {G : Type*} [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    (F : Finset G) (cap : G → ℕ) {d : ℕ} (hd : d < ∑ g : G, cap g)
    (z : WordCell G F cap d →₀ R) (hz : IsWordCycle F cap R z) :
    ∃ b : WordCell G F cap (d + 1) →₀ R, wordBdry F cap R b = z := by
  classical
  suffices h : ∀ (k : ℕ) (F : Finset G), (Finset.univ \ F).card = k →
      ∀ (z : WordCell G F cap d →₀ R), IsWordCycle F cap R z →
        ∃ b : WordCell G F cap (d + 1) →₀ R, wordBdry F cap R b = z from
    h (Finset.univ \ F).card F rfl z hz
  intro k
  induction k with
  | zero =>
    intro F hcard z _
    have hF : F = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm (Finset.subset_univ F) hcard
    have hempty : IsEmpty (WordCell G F cap d) := by
      refine ⟨fun w ↦ ?_⟩
      have hlen : d = ∑ g : G, (Finset.univ.filter fun i : Fin d ↦ w.word i = g).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := w.word)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
      have hsum : ∑ g : G, (Finset.univ.filter fun i : Fin d ↦ w.word i = g).card =
          ∑ g : G, cap g := by
        apply Finset.sum_congr rfl
        intro g _
        exact w.eq_on_frozen g (hF.symm ▸ Finset.mem_univ g)
      omega
    refine ⟨0, ?_⟩
    ext w
    exact hempty.elim w
  | succ k ih =>
    intro F hcard z hz
    have hne : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g₀, hg₀mem⟩ := hne
    have hg₀F : g₀ ∉ F := (Finset.mem_sdiff.mp hg₀mem).2
    let F' : Finset G := insert g₀ F
    have hcard' : (Finset.univ \ F').card = k := by
      have hsdiff : Finset.univ \ F' = (Finset.univ \ F).erase g₀ := by
        ext x; simp [F', Finset.mem_sdiff, Finset.mem_erase]
      rw [hsdiff, Finset.card_erase_of_mem hg₀mem, hcard]
      omega
    let incl : ∀ {m : ℕ}, WordCell G F' cap m → WordCell G F cap m := fun w ↦
      { word := w.word
        eq_on_frozen := fun g hg ↦ w.eq_on_frozen g (Finset.mem_insert_of_mem hg)
        le_on_free := fun g hg ↦ by
          by_cases hgg : g = g₀
          · subst hgg; exact (w.eq_on_frozen g (Finset.mem_insert_self g F)).le
          · exact w.le_on_free g (by simp [F', hgg, hg]) }
    let proj : ∀ {m : ℕ}, (WordCell G F cap m →₀ R) → (WordCell G F' cap m →₀ R) :=
      fun c ↦ c.sum fun w r ↦
        if hfull : (Finset.univ.filter fun i ↦ w.word i = g₀).card = cap g₀ then
          Finsupp.single
            { word := w.word
              eq_on_frozen := fun g hg ↦ by
                rcases Finset.mem_insert.mp hg with rfl | hgF
                · exact hfull
                · exact w.eq_on_frozen g hgF
              le_on_free := fun g hg ↦ w.le_on_free g (fun h ↦ hg (Finset.mem_insert_of_mem h)) } r
        else 0
    let lift : ∀ {m : ℕ}, (WordCell G F' cap m →₀ R) → (WordCell G F cap m →₀ R) :=
      fun c ↦ c.sum fun w r ↦ Finsupp.single (incl w) r
    have hproj_add : ∀ {m : ℕ} (c₁ c₂ : WordCell G F cap m →₀ R),
        proj (c₁ + c₂) = proj c₁ + proj c₂ := by
      intro m c₁ c₂
      refine Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by
        split_ifs <;> simp [Finsupp.single_add])
    have hproj_single_full : ∀ {m : ℕ} (w : WordCell G F' cap m) (r : R),
        proj (Finsupp.single (incl w) r) = Finsupp.single w r := by
      intro m w r
      dsimp only [proj]
      rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
      have hfull : (Finset.univ.filter fun i ↦ (incl w).word i = g₀).card = cap g₀ :=
        w.eq_on_frozen g₀ (Finset.mem_insert_self g₀ F)
      rw [dite_eq_left hfull]
    have hproj_smul : ∀ {m : ℕ} (a : R) (x : WordCell G F cap m →₀ R),
        proj (a • x) = a • proj x := by
      intro m a x
      refine Finsupp.induction_linear x ?_ ?_ ?_
      · simp [proj]
      · intro c₁ c₂ h₁ h₂
        rw [smul_add, hproj_add, hproj_add, smul_add, h₁, h₂]
      · intro u r
        dsimp only [proj]
        rw [Finsupp.smul_single, smul_eq_mul,
          Finsupp.sum_single_index (by split_ifs <;> simp),
          Finsupp.sum_single_index (by split_ifs <;> simp)]
        split_ifs
        · rw [Finsupp.smul_single, smul_eq_mul]
        · rw [smul_zero]
    have hproj_lift : ∀ {m : ℕ} (c : WordCell G F' cap m →₀ R), proj (lift c) = c := by
      intro m c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp [lift, proj]
      · intro c₁ c₂ h₁ h₂
        have hl : lift (c₁ + c₂) = lift c₁ + lift c₂ :=
          Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _)
            (fun _ _ _ ↦ Finsupp.single_add _ _ _)
        rw [hl, hproj_add, h₁, h₂]
      · intro w r
        dsimp only [lift]
        rw [Finsupp.sum_single_index (Finsupp.single_zero _), hproj_single_full]
    have hproj_bdry : ∀ {m : ℕ} (c : WordCell G F cap (m + 1) →₀ R),
        proj (wordBdry F cap R c) = wordBdry F' cap R (proj c) := by
      intro m c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp [proj, wordBdry]
      · intro c₁ c₂ h₁ h₂
        rw [wordBdry_add, hproj_add, hproj_add, wordBdry_add, h₁, h₂]
      · intro w r
        rw [wordBdry_single, hproj_smul]
        by_cases hfull : (Finset.univ.filter fun i ↦ w.word i = g₀).card = cap g₀
        · let w' : WordCell G F' cap (m + 1) :=
            { word := w.word
              eq_on_frozen := fun g hg ↦ by
                rcases Finset.mem_insert.mp hg with rfl | hgF
                · exact hfull
                · exact w.eq_on_frozen g hgF
              le_on_free := fun g hg ↦ w.le_on_free g (fun h ↦ hg (Finset.mem_insert_of_mem h)) }
          have hpw : proj (Finsupp.single w r) = Finsupp.single w' r := by
            dsimp only [proj]
            rw [Finsupp.sum_single_index (by split_ifs; simp), dite_eq_left hfull]
          rw [hpw, wordBdry_single]
          congr 1
          unfold wordBdryCell
          have hsum_proj : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → WordCell G F cap m →₀ R),
              proj (∑ i ∈ s, f i) = ∑ i ∈ s, proj (f i) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp [proj]
            | insert a s ha ihs => rw [Finset.sum_insert ha, hproj_add, ihs, Finset.sum_insert ha]
          rw [hsum_proj]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hiF : w.word i ∉ F
          · rw [dite_eq_left hiF]
            by_cases hig : w.word i = g₀
            · have hiF' : ¬ w'.word i ∉ F' := by simp [w', F', hig]
              rw [dite_eq_right hiF']
              dsimp only [proj]
              rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
              have hnotfull : (Finset.univ.filter fun j ↦ (w.deletePos i hiF).word j = g₀).card ≠
                  cap g₀ := by
                have hc := letterCount_comp_succAbove w.word i g₀
                rw [ite_eq_left hig] at hc
                unfold letterCount at hc
                change (Finset.univ.filter fun j ↦ (w.word ∘ i.succAbove) j = g₀).card ≠ cap g₀
                omega
              rw [dite_eq_right hnotfull]
            · have hiF' : w'.word i ∉ F' := by simp [w', F', hig, hiF]
              rw [dite_eq_left hiF']
              have hdel_eq : w.deletePos i hiF = incl (w'.deletePos i hiF') := WordCell.ext rfl
              rw [hdel_eq, hproj_single_full]
          · have hiF' : ¬ w'.word i ∉ F' := fun h ↦ hiF (fun h' ↦ h (Finset.mem_insert_of_mem h'))
            rw [dite_eq_right hiF, dite_eq_right hiF']
            simp [proj]
        · have hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀ :=
            lt_of_le_of_ne (w.le_on_free g₀ hg₀F) hfull
          have hpw : proj (Finsupp.single w r) = 0 := by
            dsimp only [proj]
            rw [Finsupp.sum_single_index (by split_ifs; rfl), dite_eq_right hfull]
          rw [hpw]
          simp only [wordBdry, Finsupp.sum_zero_index]
          suffices h0 : proj (wordBdryCell F cap R w) = 0 by rw [h0, smul_zero]
          unfold wordBdryCell
          have hsum_proj : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → WordCell G F cap m →₀ R),
              proj (∑ i ∈ s, f i) = ∑ i ∈ s, proj (f i) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp [proj]
            | insert a s ha ihs => rw [Finset.sum_insert ha, hproj_add, ihs, Finset.sum_insert ha]
          rw [hsum_proj]
          apply Finset.sum_eq_zero
          intro i _
          by_cases hiF : w.word i ∉ F
          · rw [dite_eq_left hiF]
            dsimp only [proj]
            rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
            have hnotfull : (Finset.univ.filter fun j ↦ (w.deletePos i hiF).word j = g₀).card ≠
                cap g₀ := by
              have hc := letterCount_comp_succAbove w.word i g₀
              unfold letterCount at hc
              change (Finset.univ.filter fun j ↦ (w.word ∘ i.succAbove) j = g₀).card ≠ cap g₀
              omega
            rw [dite_eq_right hnotfull]
          · rw [dite_eq_right hiF]; simp [proj]
    have hproj_cyc : IsWordCycle F' cap R (proj z) := by
      cases d with
      | zero => trivial
      | succ d' =>
        change wordBdry F' cap R (proj z) = 0
        rw [← hproj_bdry z, hz]
        simp [proj]
    obtain ⟨bBar, hbBar⟩ := ih F' hcard' (proj z) hproj_cyc
    let z' : WordCell G F cap d →₀ R := z - wordBdry F cap R (lift bBar)
    have hproj_z' : proj z' = 0 := by
      have hproj_sub : proj z' = proj z - proj (wordBdry F cap R (lift bBar)) := by
        have hneg : ∀ x : WordCell G F cap d →₀ R, proj (-x) = -proj x := by
          intro x
          have := hproj_smul (-1 : R) x
          simpa using this
        dsimp only [z']
        rw [sub_eq_add_neg, hproj_add, hneg, ← sub_eq_add_neg]
      rw [hproj_sub, hproj_bdry, hproj_lift, hbBar, sub_self]
    have hz'_lt : ∀ w ∈ z'.support,
        (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀ := by
      intro w hw
      have hle := w.le_on_free g₀ hg₀F
      refine lt_of_le_of_ne hle fun hfull ↦ ?_
      let w' : WordCell G F' cap d :=
        { word := w.word
          eq_on_frozen := fun g hg ↦ by
            rcases Finset.mem_insert.mp hg with rfl | hgF
            · exact hfull
            · exact w.eq_on_frozen g hgF
          le_on_free := fun g hg ↦ w.le_on_free g (fun h ↦ hg (Finset.mem_insert_of_mem h)) }
      have hcoeff : (proj z') w' = z' w := by
        dsimp only [proj]
        rw [Finsupp.sum_apply, Finsupp.sum]
        rw [Finset.sum_eq_single w]
        · rw [dite_eq_left hfull, Finsupp.single_eq_same]
        · intro u _ huw
          by_cases hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card = cap g₀
          · rw [dite_eq_left hu, Finsupp.single_eq_of_ne]
            intro heq
            exact huw (WordCell.ext (congrArg WordCell.word heq).symm)
          · rw [dite_eq_right hu]; rfl
        · intro hw'; exact absurd hw hw'
      rw [hproj_z', Finsupp.zero_apply] at hcoeff
      exact (Finsupp.mem_support_iff.mp hw) hcoeff.symm
    let sG0 : (WordCell G F cap d →₀ R) → (WordCell G F cap (d + 1) →₀ R) :=
      fun c ↦ c.sum fun w r ↦
        if hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀ then
          Finsupp.single (w.consFree g₀ hg₀F hlt) r
        else 0
    have hsG0_bdry_cell : ∀ (w : WordCell G F cap d)
        (hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀),
        wordBdryCell F cap R (w.consFree g₀ hg₀F hlt) =
          Finsupp.single w 1 -
          match d, w, hlt with
          | 0, _, _ => 0
          | _ + 1, w, _ =>
            (wordBdryCell F cap R w).sum fun u r ↦
              if hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card < cap g₀ then
                Finsupp.single (u.consFree g₀ hg₀F hu) r
              else 0 := by
      intro w hlt
      cases d with
      | zero =>
        unfold wordBdryCell
        rw [Fin.sum_univ_one]
        have h0 : (w.consFree g₀ hg₀F hlt).word 0 = g₀ := rfl
        rw [dite_eq_left (h0.symm ▸ hg₀F)]
        have hdel : (w.consFree g₀ hg₀F hlt).deletePos 0 (h0.symm ▸ hg₀F) = w :=
          WordCell.ext (funext fun x ↦ Fin.elim0 x)
        simp [hdel]
      | succ d' =>
        unfold wordBdryCell
        rw [Fin.sum_univ_succ]
        have h0 : (w.consFree g₀ hg₀F hlt).word 0 = g₀ := rfl
        rw [dite_eq_left (h0.symm ▸ hg₀F)]
        have hdel0 : (w.consFree g₀ hg₀F hlt).deletePos 0 (h0.symm ▸ hg₀F) = w := by
          ext k; simp [WordCell.deletePos, WordCell.consFree, Fin.succAbove_zero]
        rw [hdel0, Fin.val_zero, pow_zero]
        have hsum_tail :
            (∑ i : Fin (d' + 1), if hi : (w.consFree g₀ hg₀F hlt).word i.succ ∉ F then
              Finsupp.single ((w.consFree g₀ hg₀F hlt).deletePos i.succ hi) ((-1 : R) ^ i.succ.val)
            else 0) =
            -((∑ i : Fin (d' + 1), if hi : w.word i ∉ F then
              Finsupp.single (w.deletePos i hi) ((-1 : R) ^ i.val) else 0).sum fun u r ↦
                if hu : (Finset.univ.filter fun k ↦ u.word k = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) := by
          have hsum_distr : ∀ (s : Finset (Fin (d' + 1)))
              (f : Fin (d' + 1) → WordCell G F cap d' →₀ R),
              (∑ i ∈ s, f i).sum (fun u r ↦
                if hu : (Finset.univ.filter fun k ↦ u.word k = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) =
              ∑ i ∈ s, (f i).sum (fun u r ↦
                if hu : (Finset.univ.filter fun k ↦ u.word k = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
                (fun _ _ _ ↦ by split_ifs <;> simp [Finsupp.single_add]), ihs, Finset.sum_insert ha]
          rw [hsum_distr, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have hwi : (w.consFree g₀ hg₀F hlt).word i.succ = w.word i := rfl
          by_cases hi : w.word i ∉ F
          · rw [dite_eq_left (hwi.symm ▸ hi), dite_eq_left hi,
              Finsupp.sum_single_index (by split_ifs <;> simp)]
            have hu : (Finset.univ.filter fun k ↦
                (w.deletePos i hi).word k = g₀).card < cap g₀ := by
              have hc := letterCount_comp_succAbove w.word i g₀
              unfold letterCount at hc
              change (Finset.univ.filter fun k ↦ (w.word ∘ i.succAbove) k = g₀).card < cap g₀
              omega
            rw [dite_eq_left hu]
            have hcell : (w.consFree g₀ hg₀F hlt).deletePos i.succ (hwi.symm ▸ hi) =
                (w.deletePos i hi).consFree g₀ hg₀F hu := by
              ext k
              refine Fin.cases ?_ ?_ k
              · simp [WordCell.deletePos, WordCell.consFree]
              · intro k'
                have hidx : i.succ.succAbove k'.succ = (i.succAbove k').succ := by
                  apply Fin.ext
                  simp only [Fin.succAbove]
                  split_ifs <;>
                    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
                change (Fin.cons g₀ w.word : Fin (d' + 2) → G) (i.succ.succAbove k'.succ) =
                  (Fin.cons g₀ (w.word ∘ i.succAbove) : Fin (d' + 1) → G) k'.succ
                rw [hidx]
                rfl
            rw [hcell, Fin.val_succ, pow_succ, ← Finsupp.single_neg]
            congr 1; ring
          · rw [dite_eq_right (hwi.symm ▸ hi), dite_eq_right hi]
            simp
        rw [hsum_tail, sub_eq_add_neg]
    have hbdry_sG0_z' : wordBdry F cap R (sG0 z') = z' := by
      have h1 : wordBdry F cap R (sG0 z') =
          z'.sum (fun w r ↦ if hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀ then
            r • wordBdryCell F cap R (w.consFree g₀ hg₀F hlt) else 0) := by
        dsimp only [sG0]
        rw [Finsupp.sum]
        have hsum_bdry : ∀ (s : Finset (WordCell G F cap d))
            (f : WordCell G F cap d → WordCell G F cap (d + 1) →₀ R),
            wordBdry F cap R (∑ w ∈ s, f w) = ∑ w ∈ s, wordBdry F cap R (f w) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [wordBdry]
          | insert a s ha ihs => rw [Finset.sum_insert ha, wordBdry_add, ihs, Finset.sum_insert ha]
        rw [hsum_bdry, Finsupp.sum]
        apply Finset.sum_congr rfl
        intro w _
        split_ifs
        · exact wordBdry_single _ _
        · simp [wordBdry]
      rw [h1]
      cases d with
      | zero =>
        rw [Finsupp.sum]
        have hsum : (∑ w ∈ z'.support,
            if hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀ then
              z' w • wordBdryCell F cap R (w.consFree g₀ hg₀F hlt)
            else 0) = ∑ w ∈ z'.support, Finsupp.single w (z' w) := by
          apply Finset.sum_congr rfl
          intro w hw
          have hlt := hz'_lt w hw
          rw [dite_eq_left hlt, hsG0_bdry_cell w hlt, sub_zero, Finsupp.smul_single, smul_eq_mul,
            mul_one]
        rw [hsum]
        exact Finsupp.sum_single z'
      | succ d' =>
        have hz'_cyc : wordBdry F cap R z' = 0 := by
          dsimp only [z']
          rw [wordBdry_sub, hz, wordBdry_wordBdry, sub_zero]
        rw [Finsupp.sum]
        have hsum : (∑ w ∈ z'.support,
            if hlt : (Finset.univ.filter fun i ↦ w.word i = g₀).card < cap g₀ then
              z' w • wordBdryCell F cap R (w.consFree g₀ hg₀F hlt)
            else 0) =
            (∑ w ∈ z'.support, Finsupp.single w (z' w)) -
            (wordBdry F cap R z').sum (fun u r ↦
              if hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card < cap g₀ then
                Finsupp.single (u.consFree g₀ hg₀F hu) r
              else 0) := by
          have hdist : ∀ (s : Finset (WordCell G F cap (d' + 1)))
              (f : WordCell G F cap (d' + 1) → WordCell G F cap d' →₀ R),
              (∑ w ∈ s, f w).sum (fun u r ↦
                if hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) =
              ∑ w ∈ s, (f w).sum (fun u r ↦
                if hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
                (fun _ _ _ ↦ by split_ifs <;> simp [Finsupp.single_add]), ihs, Finset.sum_insert ha]
          have hsmul_lift : ∀ (a : R) (x : WordCell G F cap d' →₀ R),
              (a • x).sum (fun u r ↦
                if hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) =
              a • x.sum (fun u r ↦
                if hu : (Finset.univ.filter fun i ↦ u.word i = g₀).card < cap g₀ then
                  Finsupp.single (u.consFree g₀ hg₀F hu) r
                else 0) := by
            intro a x
            refine Finsupp.induction_linear x ?_ ?_ ?_
            · simp
            · intro c₁ c₂ h₁ h₂
              rw [smul_add,
                Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
                  (fun _ _ _ ↦ by split_ifs <;> simp [Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
                  (fun _ _ _ ↦ by split_ifs <;> simp [Finsupp.single_add]),
                smul_add, h₁, h₂]
            · intro u r
              rw [Finsupp.smul_single, smul_eq_mul,
                Finsupp.sum_single_index (by split_ifs <;> simp),
                Finsupp.sum_single_index (by split_ifs <;> simp)]
              split_ifs
              · rw [Finsupp.smul_single, smul_eq_mul]
              · rw [smul_zero]
          have hbd : wordBdry F cap R z' = ∑ w ∈ z'.support, z' w • wordBdryCell F cap R w := rfl
          rw [hbd, hdist, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro w hw
          have hlt := hz'_lt w hw
          rw [dite_eq_left hlt, hsG0_bdry_cell w hlt, smul_sub, Finsupp.smul_single, smul_eq_mul,
            mul_one]
          congr 1
          exact (hsmul_lift (z' w) (wordBdryCell F cap R w)).symm
        rw [hsum, hz'_cyc, Finsupp.sum_zero_index, sub_zero]
        exact Finsupp.sum_single z'
    refine ⟨lift bBar + sG0 z', ?_⟩
    rw [wordBdry_add, hbdry_sG0_z']
    dsimp only [z']
    abel

/-! ### 2. Bounded-Multiplicity Word Semi-Simplicial Set `wordSimplicialSet` -/

/-- A `q`-simplex of the bounded-multiplicity word complex `wordSimplicialSet G N r`:
a word `Fin (q + 1) → G` with `q ≤ N` in which every `g : G` occurs at most `r` times. -/
@[ext]
structure BoundedWord (G : Type*) [DecidableEq G] (N r q : ℕ) where
  /-- Length bound `q ≤ N`. -/
  le_dim : q ≤ N
  /-- The word of length `q + 1`. -/
  word : Fin (q + 1) → G
  /-- Each letter occurs at most `r` times. -/
  count_le : ∀ g : G, (Finset.univ.filter fun i ↦ word i = g).card ≤ r

/-- The bounded-multiplicity word semi-simplicial set `W(G, N + 1, r)` of dimension `N`. -/
@[expose]
def wordSimplicialSet (G : Type) [DecidableEq G] (N r : ℕ) : SemiSimplicialSet where
  Simplex q := BoundedWord G N r q
  map {p q} α σ :=
    { le_dim := le_trans (Nat.le_of_lt_succ (by
        have hcard := Fintype.card_le_of_injective α α.injective
        simp only [Fintype.card_fin] at hcard
        omega)) σ.le_dim
      word := σ.word ∘ α
      count_le := fun g ↦ le_trans (by
        refine Finset.card_le_card_of_injOn α ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.comp_apply] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h
          exact α.injective h) (σ.count_le g) }
  map_id _ := BoundedWord.ext rfl
  map_comp _ _ _ := BoundedWord.ext rfl

/-- Free `G`-action on `wordSimplicialSet G N r` by uniform letter translation `w ↦ g + w`. -/
@[expose]
def wordFreeGAction (G : Type) [AddCommGroup G] [DecidableEq G] (N r : ℕ) :
    FreeGAction G (wordSimplicialSet G N r) where
  act g σ :=
    { le_dim := σ.le_dim
      word := fun i ↦ g + σ.word i
      count_le := fun h ↦ by
        have heq : (Finset.univ.filter fun i ↦ g + σ.word i = h) =
            (Finset.univ.filter fun i ↦ σ.word i = h - g) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun he ↦ eq_sub_of_add_eq' he, fun he ↦ by rw [he, add_sub_cancel]⟩
        rw [heq]
        exact σ.count_le (h - g) }
  act_zero _ := BoundedWord.ext (funext fun _ ↦ zero_add _)
  act_add g h _ := BoundedWord.ext (funext fun _ ↦ add_assoc g h _)
  act_map _ _ _ := BoundedWord.ext rfl
  act_free {q g σ} heq := by
    have h0 : g + σ.word 0 = σ.word 0 := congrFun (congrArg BoundedWord.word heq) 0
    have h1 := congrArg (· - σ.word 0) h0
    simpa using h1

/-- Equivalence between `(wordSimplicialSet G N r).Simplex q` (when `q ≤ N`) and
`WordCell G ∅ (fun _ ↦ r) (q + 1)`. -/
private def boundedWordEquivCell {G : Type} [DecidableEq G] {N r q : ℕ} (hq : q ≤ N) :
    (wordSimplicialSet G N r).Simplex q ≃ WordCell G ∅ (fun _ ↦ r) (q + 1) where
  toFun σ :=
    { word := σ.word
      eq_on_frozen := fun _ h ↦ absurd h (Finset.notMem_empty _)
      le_on_free := fun g _ ↦ σ.count_le g }
  invFun w :=
    { le_dim := hq
      word := w.word
      count_le := fun g ↦ w.le_on_free g (Finset.notMem_empty _) }
  left_inv _ := BoundedWord.ext rfl
  right_inv _ := WordCell.ext rfl

private theorem mapDomain_finset_sum {ι α β R : Type*} [AddCommMonoid R]
    (s : Finset ι) (g : α → β) (f : ι → α →₀ R) :
    Finsupp.mapDomain g (∑ i ∈ s, f i) = ∑ i ∈ s, Finsupp.mapDomain g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]

/-- Exactness of `wordSimplicialSet G N r` at degree `0` (augmented cycles) when `1 ≤ N` and
`N + 1 ≤ |G| * r`. -/
theorem wordSimplicialSet_exact_zero {G : Type} [Fintype G] [DecidableEq G]
    {R : Type*} [CommRing R] {N r : ℕ} (hN : 1 ≤ N) (hcap : N + 1 ≤ Fintype.card G * r)
    (z : SChain (wordSimplicialSet G N r) R 0) (hz : sAug _ R z = 0) :
    ∃ b : SChain (wordSimplicialSet G N r) R 1, sBdry _ R b = z := by
  classical
  let e0 := boundedWordEquivCell (G := G) (N := N) (r := r) (Nat.zero_le N)
  let e1 := boundedWordEquivCell (G := G) (N := N) (r := r) hN
  let z' : WordCell G ∅ (fun _ ↦ r) 1 →₀ R := z.mapDomain e0
  have hz'_cyc : IsWordCycle (∅ : Finset G) (fun _ ↦ r) R z' := by
    change wordBdry ∅ (fun _ ↦ r) R z' = 0
    ext w0
    have hw0_uniq : ∀ u : WordCell G ∅ (fun _ ↦ r) 0, u = w0 := fun u ↦
      WordCell.ext (funext fun x ↦ Fin.elim0 x)
    have hcoeff : ∀ c : (wordSimplicialSet G N r).Simplex 0 →₀ R,
        (wordBdry ∅ (fun _ ↦ r) R (c.mapDomain e0)) w0 = sAug _ R c := by
      intro c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp [wordBdry]
      · intro c₁ c₂ h₁ h₂
        simp only [Finsupp.mapDomain_add, wordBdry_add, Finsupp.add_apply, sAug_add]
        rw [h₁, h₂]
      · intro σ a
        simp only [Finsupp.mapDomain_single, wordBdry_single, Finsupp.smul_apply, smul_eq_mul,
          sAug_single]
        unfold wordBdryCell
        rw [Fin.sum_univ_one]
        rw [dite_eq_left (Finset.notMem_empty _),
          hw0_uniq ((e0 σ).deletePos 0 (Finset.notMem_empty _)), Finsupp.single_eq_same]
        simp
    rw [hcoeff z, hz, Finsupp.zero_apply]
  have hd : 1 < ∑ _g : G, r := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  obtain ⟨b', hb'⟩ := wordComplex_exact (∅ : Finset G) (fun _ ↦ r) hd z' hz'_cyc
  refine ⟨b'.mapDomain e1.symm, ?_⟩
  have hmap_bdry : ∀ c : WordCell G ∅ (fun _ ↦ r) 2 →₀ R,
      (sBdry (wordSimplicialSet G N r) R (c.mapDomain e1.symm)).mapDomain e0 =
      wordBdry ∅ (fun _ ↦ r) R c := by
    intro c
    refine Finsupp.induction_linear c ?_ ?_ ?_
    · change (sBdry (wordSimplicialSet G N r) R (Finsupp.mapDomain e1.symm 0)).mapDomain e0 =
        wordBdry ∅ (fun _ ↦ r) R 0
      rw [Finsupp.mapDomain_zero, sBdry_zero, Finsupp.mapDomain_zero]
      simp [wordBdry]
    · intro c₁ c₂ h₁ h₂
      rw [Finsupp.mapDomain_add, sBdry_add, Finsupp.mapDomain_add, wordBdry_add, h₁, h₂]
    · intro w a
      change (sBdry (wordSimplicialSet G N r) R
          ((Finsupp.single w a).mapDomain e1.symm)).mapDomain e0 = _
      rw [Finsupp.mapDomain_single, sBdry_single, wordBdry_single, Finsupp.mapDomain_smul]
      congr 1
      rw [sBdryCell_eq]
      unfold wordBdryCell
      rw [mapDomain_finset_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [dite_eq_left (Finset.notMem_empty _), Finsupp.mapDomain_single]
      congr 1
  have hinj := hmap_bdry b'
  rw [hb'] at hinj
  exact Finsupp.mapDomain_injective e0.injective hinj

/-- Exactness of `wordSimplicialSet G N r` at degree `q + 1 < N` when `N + 1 ≤ |G| * r`. -/
theorem wordSimplicialSet_exact_succ {G : Type} [Fintype G] [DecidableEq G]
    {R : Type*} [CommRing R] {N r q : ℕ} (hq : q + 1 < N) (hcap : N + 1 ≤ Fintype.card G * r)
    (z : SChain (wordSimplicialSet G N r) R (q + 1)) (hz : sBdry _ R z = 0) :
    ∃ b : SChain (wordSimplicialSet G N r) R (q + 2), sBdry _ R b = z := by
  classical
  let e1 := boundedWordEquivCell (G := G) (N := N) (r := r) (by omega : q + 1 ≤ N)
  let e2 := boundedWordEquivCell (G := G) (N := N) (r := r) (by omega : q + 2 ≤ N)
  have hcomm_bdry : ∀ (m : ℕ) (hm : m + 1 ≤ N)
      (c : (wordSimplicialSet G N r).Simplex (m + 1) →₀ R),
      (sBdry (wordSimplicialSet G N r) R c).mapDomain
          (boundedWordEquivCell (G := G) (N := N) (r := r) (by omega : m ≤ N)) =
      wordBdry ∅ (fun _ ↦ r) R
        (c.mapDomain (boundedWordEquivCell (G := G) (N := N) (r := r) hm)) := by
    intro m hm c
    refine Finsupp.induction_linear c ?_ ?_ ?_
    · change (sBdry (wordSimplicialSet G N r) R 0).mapDomain _ = _
      rw [sBdry_zero, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]
      simp [wordBdry]
    · intro c₁ c₂ h₁ h₂
      change (sBdry (wordSimplicialSet G N r) R (c₁ + c₂)).mapDomain _ = _
      rw [sBdry_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, wordBdry_add, h₁, h₂]
    · intro σ a
      change (sBdry (wordSimplicialSet G N r) R (Finsupp.single σ a)).mapDomain _ = _
      rw [sBdry_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, wordBdry_single]
      congr 1
      rw [sBdryCell_eq]
      unfold wordBdryCell
      rw [mapDomain_finset_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [dite_eq_left (Finset.notMem_empty _), Finsupp.mapDomain_single]
      congr 1
  let z' : WordCell G ∅ (fun _ ↦ r) (q + 2) →₀ R := z.mapDomain e1
  have hz'_cyc : IsWordCycle (∅ : Finset G) (fun _ ↦ r) R z' := by
    change wordBdry ∅ (fun _ ↦ r) R z' = 0
    have h0 := hcomm_bdry q (by omega) z
    rw [hz] at h0
    change Finsupp.mapDomain _ (0 : (wordSimplicialSet G N r).Simplex q →₀ R) = _ at h0
    rw [Finsupp.mapDomain_zero] at h0
    exact h0.symm
  have hd : q + 2 < ∑ _g : G, r := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  obtain ⟨b', hb'⟩ := wordComplex_exact (∅ : Finset G) (fun _ ↦ r) hd z' hz'_cyc
  refine ⟨b'.mapDomain e2.symm, ?_⟩
  have h2 := hcomm_bdry (q + 1) (by omega) (b'.mapDomain e2.symm)
  have hcomp : (b'.mapDomain e2.symm).mapDomain e2 = b' := by
    rw [← Finsupp.mapDomain_comp]
    have hid : (⇑e2 ∘ ⇑e2.symm) = id := funext fun x ↦ e2.apply_symm_apply x
    rw [hid, Finsupp.mapDomain_id]
  change (sBdry (wordSimplicialSet G N r) R (b'.mapDomain e2.symm)).mapDomain e1 =
      wordBdry ∅ (fun _ ↦ r) R ((b'.mapDomain e2.symm).mapDomain e2) at h2
  rw [hcomp, hb'] at h2
  exact Finsupp.mapDomain_injective e1.injective h2

end Papers.arxiv_2509_16802
