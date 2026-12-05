module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.FencePosetPolynomials

import Mathlib.Tactic.FinCases

/-!
# Left Circular Fence Poset `\overline{F}^\flat(a)` and Admissible Ideals (Appendix A, Part 3)

Defines the left circular fence poset `CircularFenceVert a` (`\overline{F}^\flat(a)`) and
admissible lower ideals `IsAdmissibleIdeal a`, constructs the cardinality-preserving bijection
`LowerSet (FenceVert (stepsF a) true) ⊕ LowerSet (FPrimeVert a) ≃ {I // IsAdmissibleIdeal a I}`,
and proves `admissibleGenFun a = X * posCFNumFlat a + posCFDenFlat a.dropLast`.

## Main declarations

* `valleyIdx`, `CircularFenceVert`, `CircularFenceVert.zero`, `CircularFenceVert.ofFence`,
  `prevLastVert`, `lastVert`, `whitePrev`, `whiteValley`, `IsAdmissibleIdeal`, `admissibleGenFun`.
* `admissibleIdealEquiv`, `admissibleIdealEquiv_card_inl`, `admissibleIdealEquiv_card_inr`,
  `admissibleGenFun_eq`.

## Source correspondence

* Appendix A, Definitions 6.1 and 6.3 and Proposition `\ref{generative_function}`
  (`quantized_symmetriesv4.tex`, `arXiv:2503.02122v2`, lines 1672–1752): Definition of
  `\overline{F}^\flat`, admissible ideals, and generating-function bijection.
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix

/-! ### 1. Left Circular Fence Poset `\overline{F}^\flat(a)` and Admissible Ideals -/

/-- Index of the rightmost valley vertex in `stepsF a`. -/
def valleyIdx (a : List ℤ) : ℕ :=
  (stepsFPrefix a.dropLast).length

theorem valleyIdx_def (a : List ℤ) : valleyIdx a = (stepsFPrefix a.dropLast).length := by rfl

/-- Vertex type of the left circular fence poset `\overline{F}^\flat(a)`, adjoining vertex `0`
(`none`) below vertex `0` and vertex `valleyIdx a + 1` of `F^\flat(a)`. -/
@[ext]
structure CircularFenceVert (a : List ℤ) : Type where
  /-- Underlying `Option` encoding either `none` (bottom vertex `0`) or `some v` (`F^\flat(a)`). -/
  toOption : Option (FenceVert (stepsF a ++ [true]) false)
  deriving DecidableEq

/-- Distinguished bottom-closure vertex `0` of `\overline{F}^\flat(a)`. -/
def CircularFenceVert.zero (a : List ℤ) : CircularFenceVert a := ⟨none⟩

/-- Embedding of a vertex of `F^\flat(a)` into `\overline{F}^\flat(a)`. -/
def CircularFenceVert.ofFence {a : List ℤ} (v : FenceVert (stepsF a ++ [true]) false) :
    CircularFenceVert a := ⟨some v⟩

theorem CircularFenceVert.zero_def (a : List ℤ) : CircularFenceVert.zero a = ⟨none⟩ := by rfl

theorem CircularFenceVert.ofFence_def {a : List ℤ}
    (v : FenceVert (stepsF a ++ [true]) false) :
    CircularFenceVert.ofFence v = ⟨some v⟩ := by rfl

/-- Equivalence between `CircularFenceVert a` and
`Option (FenceVert (stepsF a ++ [true]) false)`. -/
def CircularFenceVert.equivOption (a : List ℤ) :
    CircularFenceVert a ≃ Option (FenceVert (stepsF a ++ [true]) false) where
  toFun := CircularFenceVert.toOption
  invFun := CircularFenceVert.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCircularFenceVert (a : List ℤ) : Fintype (CircularFenceVert a) :=
  Fintype.ofEquiv _ (CircularFenceVert.equivOption a).symm

/-- Reachability from vertex `valleyIdx a + 1` of `F^\flat(a)` when
`valleyIdx a + 1 ≤ (stepsF a ++ [true]).length`. -/
def valleyTargetLE (a : List ℤ) (v : FenceVert (stepsF a ++ [true]) false) : Prop :=
  ∃ _ : valleyIdx a + 1 ≤ (stepsF a ++ [true]).length,
    (⟨valleyIdx a + 1, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v

theorem valleyTargetLE_def (a : List ℤ) (v : FenceVert (stepsF a ++ [true]) false) :
    valleyTargetLE a v ↔
      ∃ _ : valleyIdx a + 1 ≤ (stepsF a ++ [true]).length,
        (⟨valleyIdx a + 1, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v := Iff.rfl

instance instDecidableValleyTargetLE (a : List ℤ)
    (v : FenceVert (stepsF a ++ [true]) false) : Decidable (valleyTargetLE a v) :=
  decidable_of_iff
    (if h : valleyIdx a + 1 ≤ (stepsF a ++ [true]).length then
      (⟨valleyIdx a + 1, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v
    else False)
    (by
      by_cases h : valleyIdx a + 1 ≤ (stepsF a ++ [true]).length <;>
        simp [valleyTargetLE_def])

/-- Order relation on `CircularFenceVert a`. -/
def circFenceLE (a : List ℤ) (x y : CircularFenceVert a) : Prop :=
  match x.toOption, y.toOption with
  | none, none => True
  | none, some v =>
    (⟨0, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v ∨ valleyTargetLE a v
  | some u, some v => u ≤ v
  | some _, none => False

theorem circFenceLE_def (a : List ℤ) (x y : CircularFenceVert a) :
    circFenceLE a x y ↔
      match x.toOption, y.toOption with
      | none, none => True
      | none, some v =>
        (⟨0, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v ∨ valleyTargetLE a v
      | some u, some v => u ≤ v
      | some _, none => False := Iff.rfl

instance instPreorderCircularFenceVert (a : List ℤ) : Preorder (CircularFenceVert a) where
  le := circFenceLE a
  le_refl x := by rcases x with ⟨_ | v⟩ <;> simp [circFenceLE]
  le_trans x y z hxy hyz := by
    rcases x with ⟨_ | u⟩ <;> rcases y with ⟨_ | v⟩ <;> rcases z with ⟨_ | w⟩
    · trivial
    · exact hyz
    · exact absurd hyz (by simp [circFenceLE])
    · simp only [circFenceLE] at hxy hyz ⊢
      exact hxy.elim (fun h ↦ Or.inl (h.trans hyz)) (fun ⟨hv, h⟩ ↦ Or.inr ⟨hv, h.trans hyz⟩)
    · exact absurd hxy (by simp [circFenceLE])
    · exact absurd hxy (by simp [circFenceLE])
    · exact absurd hyz (by simp [circFenceLE])
    · exact le_trans (α := FenceVert (stepsF a ++ [true]) false) hxy hyz

theorem circularFenceVert_zero_le_zero (a : List ℤ) :
    CircularFenceVert.zero a ≤ CircularFenceVert.zero a := le_rfl

@[simp]
theorem circularFenceVert_zero_le_ofFence (a : List ℤ)
    (v : FenceVert (stepsF a ++ [true]) false) :
    CircularFenceVert.zero a ≤ CircularFenceVert.ofFence v ↔
      (⟨0, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v ∨ valleyTargetLE a v := by
  change circFenceLE a ⟨none⟩ ⟨some v⟩ ↔ _; simp [circFenceLE]

@[simp]
theorem circularFenceVert_ofFence_le_ofFence (a : List ℤ)
    (u v : FenceVert (stepsF a ++ [true]) false) :
    CircularFenceVert.ofFence u ≤ CircularFenceVert.ofFence v ↔ u ≤ v := by
  change circFenceLE a ⟨some u⟩ ⟨some v⟩ ↔ _; simp [circFenceLE]

@[simp]
theorem not_circularFenceVert_ofFence_le_zero (a : List ℤ)
    (u : FenceVert (stepsF a ++ [true]) false) :
    ¬(CircularFenceVert.ofFence u ≤ CircularFenceVert.zero a) := by
  change ¬circFenceLE a ⟨some u⟩ ⟨none⟩; simp [circFenceLE]

instance instDecidableLECircularFenceVert (a : List ℤ) :
    DecidableRel (· ≤ · : CircularFenceVert a → CircularFenceVert a → Prop) :=
  fun ⟨x⟩ ⟨y⟩ ↦ match x, y with
  | none, none => isTrue (by change circFenceLE a ⟨none⟩ ⟨none⟩; simp [circFenceLE])
  | none, some v => decidable_of_iff
      ((⟨0, by omega⟩ : FenceVert (stepsF a ++ [true]) false) ≤ v ∨ valleyTargetLE a v)
      (by rw [← CircularFenceVert.zero_def, ← CircularFenceVert.ofFence_def]
          exact (circularFenceVert_zero_le_ofFence a v).symm)
  | some u, some v => decidable_of_iff (u ≤ v)
      (by rw [← CircularFenceVert.ofFence_def, ← CircularFenceVert.ofFence_def]
          exact (circularFenceVert_ofFence_le_ofFence a u v).symm)
  | some u, none => isFalse (by
      rw [← CircularFenceVert.ofFence_def, ← CircularFenceVert.zero_def]
      exact not_circularFenceVert_ofFence_le_zero a u)

/-- Second-to-last vertex `v_{N-1}` (`val = (stepsF a).length`) in `\overline{F}^\flat(a)`. -/
def prevLastVert (a : List ℤ) : CircularFenceVert a :=
  CircularFenceVert.ofFence ⟨(stepsF a).length, by simp⟩

/-- Last vertex `v_N` (`val = (stepsF a).length + 1`) in `\overline{F}^\flat(a)`. -/
def lastVert (a : List ℤ) : CircularFenceVert a :=
  CircularFenceVert.ofFence ⟨(stepsF a).length + 1, by simp⟩

theorem prevLastVert_def (a : List ℤ) :
    prevLastVert a = CircularFenceVert.ofFence ⟨(stepsF a).length, by simp⟩ := by rfl

theorem lastVert_def (a : List ℤ) :
    lastVert a = CircularFenceVert.ofFence ⟨(stepsF a).length + 1, by simp⟩ := by rfl

/-- First white vertex (`valleyIdx a - 1`) in `\overline{F}^\flat(a)`. -/
def whitePrev (a : List ℤ) : CircularFenceVert a :=
  CircularFenceVert.ofFence ⟨min (valleyIdx a - 1) (stepsF a).length, by simp⟩

/-- Second (valley) white vertex (`valleyIdx a`) in `\overline{F}^\flat(a)`. -/
def whiteValley (a : List ℤ) : CircularFenceVert a :=
  CircularFenceVert.ofFence ⟨min (valleyIdx a) (stepsF a).length, by simp⟩

theorem whitePrev_def (a : List ℤ) : whitePrev a =
    CircularFenceVert.ofFence ⟨min (valleyIdx a - 1) (stepsF a).length, by simp⟩ := by
  rfl

theorem whiteValley_def (a : List ℤ) : whiteValley a =
    CircularFenceVert.ofFence ⟨min (valleyIdx a) (stepsF a).length, by simp⟩ := by
  rfl

/-- Admissibility predicate on lower ideals `I` of `\overline{F}^\flat(a)`:
(ii) if `v_0 ∈ I`, then `v_N ∈ I ↔ v_{N-1} ∈ I`;
(iii) if `v_0 ∉ I`, then `v_{N-a_{2m+1}-1} ∈ I ↔ v_{N-a_{2m+1}} ∈ I`. -/
def IsAdmissibleIdeal (a : List ℤ) (I : LowerSet (CircularFenceVert a)) : Prop :=
  (CircularFenceVert.zero a ∈ I → (lastVert a ∈ I ↔ prevLastVert a ∈ I)) ∧
  (CircularFenceVert.zero a ∉ I → (whitePrev a ∈ I ↔ whiteValley a ∈ I))

theorem isAdmissibleIdeal_def (a : List ℤ) (I : LowerSet (CircularFenceVert a)) :
    IsAdmissibleIdeal a I ↔
      (CircularFenceVert.zero a ∈ I → (lastVert a ∈ I ↔ prevLastVert a ∈ I)) ∧
      (CircularFenceVert.zero a ∉ I → (whitePrev a ∈ I ↔ whiteValley a ∈ I)) := Iff.rfl

/-- Generating polynomial `∑_{I admissible} X ^ |I|` of admissible ideals of
`\overline{F}^\flat(a)`. -/
noncomputable def admissibleGenFun (a : List ℤ) : ℤ[X] :=
  lowerSetGenFun (filterIdeals (IsAdmissibleIdeal a))

theorem admissibleGenFun_def (a : List ℤ) :
    admissibleGenFun a = lowerSetGenFun (filterIdeals (IsAdmissibleIdeal a)) := by rfl

/-! ### 2. Structural Step Lemmas and Cardinality-Preserving Bijection -/

private lemma valleyIdx_le_length {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length) :
    valleyIdx a ≤ (stepsF a).length := by
  rw [valleyIdx_def, stepsF_eq_stepsFPrefix_append hlen hodd, List.length_append]; omega

private lemma valleyIdx_succ_le_length {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length) :
    valleyIdx a + 1 ≤ (stepsF a ++ [true]).length := by
  have hle := valleyIdx_le_length hlen hodd
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private lemma head_sub_one_lt_valleyIdx {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) : (a.headD 1).toNat - 1 + 1 ≤ valleyIdx a := by
  rw [valleyIdx_def]
  by_cases hne : fPrimeNonEmpty a = true
  · rw [stepsFPrefix_decomp_nonEmpty hlen hodd hpos hne]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  · rw [stepsFPrefix_decomp_empty hlen hodd hpos (Bool.eq_false_iff.mpr hne)]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

private lemma stepsFPrefix_split_head {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    ∃ s, stepsFPrefix a.dropLast = List.replicate ((a.headD 1).toNat - 1) true ++ [false] ++ s := by
  by_cases hne : fPrimeNonEmpty a = true
  · refine ⟨stepsFPrime a.tail.dropLast ++ [false], ?_⟩
    rw [stepsFPrefix_decomp_nonEmpty hlen hodd hpos hne, List.append_assoc]
  · refine ⟨[], ?_⟩
    rw [stepsFPrefix_decomp_empty hlen hodd hpos (Bool.eq_false_iff.mpr hne), List.append_nil]

private lemma stepsF_head_true {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) {k : ℕ} (hk : k < (a.headD 1).toNat - 1) :
    (stepsF a)[k]? = some true := by
  obtain ⟨s, hs⟩ := stepsFPrefix_split_head hlen hodd hpos
  rw [stepsF_eq_stepsFPrefix_append hlen hodd, hs, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by simp only [List.length_replicate]; exact hk),
    List.getElem?_replicate]
  simp only [hk, ↓reduceIte]

private lemma stepsF_head_false {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) : (stepsF a)[(a.headD 1).toNat - 1]? = some false := by
  obtain ⟨s, hs⟩ := stepsFPrefix_split_head hlen hodd hpos
  rw [stepsF_eq_stepsFPrefix_append hlen hodd, hs, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp only [List.length_replicate]; rfl),
    List.length_replicate, Nat.sub_self]
  rfl

private lemma stepsF_valley_false {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) : (stepsF a)[valleyIdx a - 1]? = some false := by
  have hlt := head_sub_one_lt_valleyIdx hlen hodd hpos
  rw [valleyIdx_def] at hlt ⊢
  rw [stepsF_eq_stepsFPrefix_append hlen hodd, List.getElem?_append_left (by omega)]
  by_cases hne : fPrimeNonEmpty a = true
  · rw [stepsFPrefix_decomp_nonEmpty hlen hodd hpos hne, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  · rw [stepsFPrefix_decomp_empty hlen hodd hpos (Bool.eq_false_iff.mpr hne), List.length_append,
      List.length_cons, List.length_nil, Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private lemma stepsF_tail_true {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    {k : ℕ} (hk1 : valleyIdx a ≤ k) (hk2 : k < (stepsF a).length) :
    (stepsF a)[k]? = some true := by
  rw [stepsF_eq_stepsFPrefix_append hlen hodd] at hk2 ⊢
  rw [valleyIdx_def] at hk1
  rw [List.getElem?_append_right hk1, List.getElem?_replicate]
  simp only [List.length_append, List.length_replicate] at hk2
  simp only [show k - (stepsFPrefix a.dropLast).length < (a.getLastD 1).toNat - 1 by omega,
    ↓reduceIte]

private lemma stepsF_append_tail_true {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    {k : ℕ} (hk1 : valleyIdx a ≤ k) (hk2 : k < (stepsF a ++ [true]).length) :
    (stepsF a ++ [true])[k]? = some true := by
  simp only [List.length_append, List.length_cons, List.length_nil] at hk2
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk2) with hk_lt | rfl
  · rw [List.getElem?_append_left hk_lt]
    exact stepsF_tail_true hlen hodd hk1 hk_lt
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private lemma valleyIdx_nonEmpty_eq {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hne : fPrimeNonEmpty a = true) :
    valleyIdx a = ((a.headD 1).toNat - 1) + 1 + (stepsFPrime a.tail.dropLast).length + 1 := by
  rw [valleyIdx_def, stepsFPrefix_decomp_nonEmpty hlen hodd hpos hne]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]

private lemma stepsF_shift_eq {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hne : fPrimeNonEmpty a = true)
    {t : ℕ} (ht : t < (stepsFPrime a.tail.dropLast).length) :
    (stepsF a)[((a.headD 1).toNat - 1) + 1 + t]? = (stepsFPrime a.tail.dropLast)[t]? := by
  set h₀ := (a.headD 1).toNat - 1
  set s' := stepsFPrime a.tail.dropLast
  rw [stepsF_eq_stepsFPrefix_append hlen hodd, stepsFPrefix_decomp_nonEmpty hlen hodd hpos hne]
  have hassoc :
      List.replicate h₀ true ++ [false] ++ s' ++ [false] ++
          List.replicate ((a.getLastD 1).toNat - 1) true =
        (List.replicate h₀ true ++ [false]) ++
          (s' ++ ([false] ++ List.replicate ((a.getLastD 1).toNat - 1) true)) := by
    simp only [List.append_assoc]
  have hlen_pre : (List.replicate h₀ true ++ [false]).length = h₀ + 1 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [hassoc, List.getElem?_append_right (by rw [hlen_pre]; omega), hlen_pre,
    Nat.add_sub_cancel_left, List.getElem?_append_left ht]

private lemma stepsF_append_head_false {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (stepsF a ++ [true])[(a.headD 1).toNat - 1]? = some false := by
  have hlt := head_sub_one_lt_valleyIdx hlen hodd hpos
  have hle := valleyIdx_le_length hlen hodd
  rw [List.getElem?_append_left (by omega)]
  exact stepsF_head_false hlen hodd hpos

private lemma stepsF_append_valley_false {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (stepsF a ++ [true])[valleyIdx a - 1]? = some false := by
  have hlt := head_sub_one_lt_valleyIdx hlen hodd hpos
  have hle := valleyIdx_le_length hlen hodd
  rw [List.getElem?_append_left (by omega)]
  exact stepsF_valley_false hlen hodd hpos

private lemma stepsF_append_shift_eq {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hne : fPrimeNonEmpty a = true)
    {t : ℕ} (ht : t < (stepsFPrime a.tail.dropLast).length) :
    (stepsF a ++ [true])[((a.headD 1).toNat - 1) + 1 + t]? =
      (stepsFPrime a.tail.dropLast)[t]? := by
  have hval := valleyIdx_nonEmpty_eq hlen hodd hpos hne
  have hle := valleyIdx_le_length hlen hodd
  rw [List.getElem?_append_left (by omega)]
  exact stepsF_shift_eq hlen hodd hpos hne ht

private lemma zero_le_of_le_h0 {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) {v : FenceVert (stepsF a ++ [true]) false}
    (hv : v.val ≤ (a.headD 1).toNat - 1) :
    CircularFenceVert.zero a ≤ CircularFenceVert.ofFence v := by
  rw [circularFenceVert_zero_le_ofFence]; left
  have hlt := head_sub_one_lt_valleyIdx hlen hodd hpos
  have hle := valleyIdx_le_length hlen hodd
  rw [fenceVert_false_le_iff, fenceChainLE_def]
  left; refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  rcases Finset.mem_Ico.mp hk with ⟨_, hkv⟩
  rw [List.getElem?_append_left (by omega)]
  exact stepsF_head_true hlen hodd hpos (by omega)

private lemma zero_le_of_ge_valleySucc {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    {v : FenceVert (stepsF a ++ [true]) false} (hv : valleyIdx a + 1 ≤ v.val) :
    CircularFenceVert.zero a ≤ CircularFenceVert.ofFence v := by
  rw [circularFenceVert_zero_le_ofFence]; right
  have hlenF := valleyIdx_succ_le_length hlen hodd
  refine ⟨hlenF, ?_⟩
  rw [fenceVert_false_le_iff, fenceChainLE_def]
  left; refine ⟨hv, fun k hk ↦ ?_⟩
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
  have hv_le := fenceVert_false_val_le v
  change valleyIdx a + 1 ≤ k at hk1
  exact stepsF_append_tail_true hlen hodd (by omega) (lt_of_lt_of_le hk2 hv_le)

private def shiftVert {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (k : FPrimeVert a) : FenceVert (stepsF a ++ [true]) false :=
  ⟨((a.headD 1).toNat - 1) + 1 + k.toFence.val, by
    have hk := k.toFence.isLt
    have hval := valleyIdx_nonEmpty_eq hlen hodd hpos k.nonEmpty
    have hle := valleyIdx_le_length hlen hodd
    simp only [Bool.toNat_true, Bool.toNat_false, List.length_append, List.length_cons,
      List.length_nil] at hk ⊢
    omega⟩

private lemma shiftVert_val {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (k : FPrimeVert a) :
    (shiftVert hlen hodd hpos k).val = (a.headD 1).toNat - 1 + 1 + k.toFence.val := rfl

private lemma shiftVert_le_valleyIdx {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (k : FPrimeVert a) :
    (shiftVert hlen hodd hpos k).val ≤ valleyIdx a := by
  have hval := valleyIdx_nonEmpty_eq hlen hodd hpos k.nonEmpty
  have hk := k.toFence.isLt; simp only [Bool.toNat_true] at hk
  rw [shiftVert_val]; omega

private lemma shiftVert_inj {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) : Function.Injective (shiftVert hlen hodd hpos (a := a)) := by
  intro k₁ k₂ h
  have hv := congrArg FenceVert.val h
  rw [shiftVert_val, shiftVert_val] at hv
  exact FPrimeVert.ext (FenceVert.ext (by omega))

private lemma whitePrev_eq_shift {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hne : fPrimeNonEmpty a = true) :
    whitePrev a = CircularFenceVert.ofFence
      (shiftVert hlen hodd hpos ⟨⟨(stepsFPrime a.tail.dropLast).length, by omega⟩, hne⟩) := by
  have hle := valleyIdx_le_length hlen hodd
  have hval := valleyIdx_nonEmpty_eq hlen hodd hpos hne
  rw [whitePrev_def]
  refine congrArg CircularFenceVert.ofFence (FenceVert.ext ?_)
  rw [shiftVert_val]
  simp only [min_eq_left (by omega : valleyIdx a - 1 ≤ (stepsF a).length)]
  omega

private lemma whiteValley_eq_shift {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hne : fPrimeNonEmpty a = true) :
    whiteValley a = CircularFenceVert.ofFence
      (shiftVert hlen hodd hpos ⟨⟨(stepsFPrime a.tail.dropLast).length + 1, by simp⟩, hne⟩) := by
  have hle := valleyIdx_le_length hlen hodd
  have hval := valleyIdx_nonEmpty_eq hlen hodd hpos hne
  rw [whiteValley_def]
  refine congrArg CircularFenceVert.ofFence (FenceVert.ext ?_)
  rw [shiftVert_val]
  simp only [min_eq_left (by omega : valleyIdx a ≤ (stepsF a).length)]
  omega

private lemma not_zero_le_shiftVert {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (k : FPrimeVert a) :
    ¬(CircularFenceVert.zero a ≤ CircularFenceVert.ofFence (shiftVert hlen hodd hpos k)) := by
  have hs_le := shiftVert_le_valleyIdx hlen hodd hpos k
  have hs_ge : (a.headD 1).toNat - 1 + 1 ≤ (shiftVert hlen hodd hpos k).val := by
    rw [shiftVert_val]; omega
  have hlenF := valleyIdx_succ_le_length hlen hodd
  rw [circularFenceVert_zero_le_ofFence]; rintro (h0 | ⟨_, hval⟩)
  · rw [fenceVert_false_le_iff] at h0
    exact fenceChainLE_not_of_false (stepsF a ++ [true]) (Nat.zero_le _) (by omega)
      (stepsF_append_head_false hlen hodd hpos) h0
  · rw [fenceVert_false_le_iff] at hval
    exact fenceChainLE_not_of_true (stepsF a ++ [true]) (by omega) (Nat.lt_succ_self _)
      (stepsF_append_tail_true hlen hodd le_rfl hlenF) hval

private lemma shiftVert_le_of_fence {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) {k₁ k₂ : FPrimeVert a}
    (hk₂ : k₂.toFence.val ≤ (stepsFPrime a.tail.dropLast).length) (hle : k₁ ≤ k₂) :
    shiftVert hlen hodd hpos k₁ ≤ shiftVert hlen hodd hpos k₂ := by
  have hval := valleyIdx_nonEmpty_eq hlen hodd hpos k₁.nonEmpty
  have hk₁_lt := k₁.toFence.isLt; simp only [Bool.toNat_true] at hk₁_lt
  rw [fenceVert_false_le_iff, shiftVert_val, shiftVert_val]
  rw [fPrimeVert_le_iff, fenceVert_le_iff, min_eq_left hk₂] at hle
  rcases le_or_gt k₁.toFence.val (stepsFPrime a.tail.dropLast).length with hk₁ | hk₁
  · rw [min_eq_left hk₁] at hle
    exact (fenceChainLE_shift (d := (a.headD 1).toNat - 1 + 1) hk₁ hk₂ fun t ht ↦
      stepsF_append_shift_eq hlen hodd hpos k₁.nonEmpty ht).mpr hle
  · have hk₁_eq : k₁.toFence.val = (stepsFPrime a.tail.dropLast).length + 1 := by omega
    rw [min_eq_right (by omega : (stepsFPrime a.tail.dropLast).length ≤ k₁.toFence.val),
      fenceChainLE_def] at hle
    rw [hk₁_eq, show (a.headD 1).toNat - 1 + 1 +
      ((stepsFPrime a.tail.dropLast).length + 1) = valleyIdx a by omega]
    rcases hle with ⟨hle_len, _⟩ | ⟨_, hdn⟩
    · have hk₂_eq : k₂.toFence.val = (stepsFPrime a.tail.dropLast).length := by omega
      rw [hk₂_eq, show (a.headD 1).toNat - 1 + 1 + (stepsFPrime a.tail.dropLast).length =
        valleyIdx a - 1 by omega, fenceChainLE_def]
      right; refine ⟨by omega, fun m hm ↦ ?_⟩
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
      rw [show m = valleyIdx a - 1 by omega]; exact stepsF_append_valley_false hlen hodd hpos
    · rw [fenceChainLE_def]; right; refine ⟨by omega, fun m hm ↦ ?_⟩
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
      by_cases hm_eq : m = valleyIdx a - 1
      · rw [hm_eq]; exact stepsF_append_valley_false hlen hodd hpos
      · have hm_lt : m - ((a.headD 1).toNat - 1 + 1) < (stepsFPrime a.tail.dropLast).length := by
          omega
        rw [show m = (a.headD 1).toNat - 1 + 1 + (m - ((a.headD 1).toNat - 1 + 1)) by omega,
          stepsF_append_shift_eq hlen hodd hpos k₁.nonEmpty hm_lt]
        exact hdn (m - ((a.headD 1).toNat - 1 + 1)) (Finset.mem_Ico.mpr ⟨by omega, hm_lt⟩)

private lemma fence_le_of_shiftVert {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) {k₁ k₂ : FPrimeVert a}
    (hle : shiftVert hlen hodd hpos k₁ ≤ shiftVert hlen hodd hpos k₂) : k₁ ≤ k₂ := by
  have hval := valleyIdx_nonEmpty_eq hlen hodd hpos k₁.nonEmpty
  have hk₁_lt := k₁.toFence.isLt; have hk₂_lt := k₂.toFence.isLt
  simp only [Bool.toNat_true] at hk₁_lt hk₂_lt
  rw [fenceVert_false_le_iff, shiftVert_val, shiftVert_val] at hle
  rcases le_or_gt k₂.toFence.val (stepsFPrime a.tail.dropLast).length with hk₂ | hk₂
  · rw [fPrimeVert_le_iff, fenceVert_le_iff, min_eq_left hk₂]
    rcases le_or_gt k₁.toFence.val (stepsFPrime a.tail.dropLast).length with hk₁ | hk₁
    · rw [min_eq_left hk₁]
      exact (fenceChainLE_shift (d := (a.headD 1).toNat - 1 + 1) hk₁ hk₂ fun t ht ↦
        stepsF_append_shift_eq hlen hodd hpos k₁.nonEmpty ht).mp hle
    · have hk₁_eq : k₁.toFence.val = (stepsFPrime a.tail.dropLast).length + 1 := by omega
      rw [min_eq_right (by omega : (stepsFPrime a.tail.dropLast).length ≤ k₁.toFence.val)]
      rw [hk₁_eq, fenceChainLE_def] at hle
      rcases hle with ⟨_, _⟩ | ⟨_, hdn⟩
      · omega
      · rw [fenceChainLE_def]; right; refine ⟨hk₂, fun t ht ↦ ?_⟩
        rcases Finset.mem_Ico.mp ht with ⟨_, ht2⟩
        rw [← stepsF_append_shift_eq hlen hodd hpos k₁.nonEmpty ht2]
        exact hdn ((a.headD 1).toNat - 1 + 1 + t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · have hk₂_eq : k₂.toFence.val = (stepsFPrime a.tail.dropLast).length + 1 := by omega
    rcases le_or_gt k₁.toFence.val (stepsFPrime a.tail.dropLast).length with hk₁ | hk₁
    · exfalso; rw [hk₂_eq] at hle
      exact fenceChainLE_not_of_false (stepsF a ++ [true]) (m := valleyIdx a - 1)
        (by omega) (by omega) (stepsF_append_valley_false hlen hodd hpos) hle
    · have : k₁ = k₂ := FPrimeVert.ext (FenceVert.ext (by omega)); subst this; exact le_rfl

private lemma shiftVert_preimage_le {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) {w : FenceVert (stepsF a ++ [true]) false} {k : FPrimeVert a}
    (hw : w ≤ shiftVert hlen hodd hpos k) :
    (a.headD 1).toNat - 1 + 1 ≤ w.val ∧ w.val ≤ valleyIdx a := by
  have hs_le := shiftVert_le_valleyIdx hlen hodd hpos k
  have hs_ge : (a.headD 1).toNat - 1 + 1 ≤ (shiftVert hlen hodd hpos k).val := by
    rw [shiftVert_val]; omega
  have hlenF := valleyIdx_succ_le_length hlen hodd
  constructor
  · by_contra hle
    have hw_le : w.val ≤ (a.headD 1).toNat - 1 := by omega
    rw [fenceVert_false_le_iff] at hw
    exact fenceChainLE_not_of_false (stepsF a ++ [true]) hw_le (by omega)
      (stepsF_append_head_false hlen hodd hpos) hw
  · by_contra hgt
    have hw_ge : valleyIdx a + 1 ≤ w.val := by omega
    rw [fenceVert_false_le_iff] at hw
    exact fenceChainLE_not_of_true (stepsF a ++ [true]) (by omega) (by omega)
      (stepsF_append_tail_true hlen hodd le_rfl hlenF) hw

private lemma ofFence_inj (a : List ℤ) :
    Function.Injective (CircularFenceVert.ofFence (a := a)) :=
  fun _ _ h ↦ Option.some.inj (congrArg CircularFenceVert.toOption h)

private lemma zero_ne_ofFence {a : List ℤ} {v : FenceVert (stepsF a ++ [true]) false} :
    CircularFenceVert.zero a ≠ CircularFenceVert.ofFence v := by
  intro h
  have := congrArg CircularFenceVert.toOption h
  simp [CircularFenceVert.zero_def, CircularFenceVert.ofFence_def] at this

private def toCircFence (a : List ℤ) (u : FenceVert (stepsF a) true) :
    FenceVert (stepsF a ++ [true]) false :=
  ⟨u.val, by
    have := u.isLt
    simp only [Bool.toNat_true, Bool.toNat_false, List.length_append, List.length_cons,
      List.length_nil] at this ⊢
    omega⟩

private def ofCircFence (a : List ℤ) (v : FenceVert (stepsF a ++ [true]) false) :
    FenceVert (stepsF a) true :=
  ⟨v.val, by
    have := v.isLt
    simp only [Bool.toNat_true, Bool.toNat_false, List.length_append, List.length_cons,
      List.length_nil] at this ⊢
    omega⟩

private lemma toCircFence_inj (a : List ℤ) : Function.Injective (toCircFence a) :=
  fun _ _ h ↦
    FenceVert.ext (congrArg (FenceVert.val : FenceVert (stepsF a ++ [true]) false → ℕ) h)

private lemma ofCircFence_toCircFence (a : List ℤ) (u : FenceVert (stepsF a) true) :
    ofCircFence a (toCircFence a u) = u := rfl

private lemma toCircFence_ofCircFence (a : List ℤ) (v : FenceVert (stepsF a ++ [true]) false) :
    toCircFence a (ofCircFence a v) = v := rfl

private lemma ofCircFence_le_of_le {a : List ℤ} {u v : FenceVert (stepsF a ++ [true]) false}
    (huv : u ≤ v) : ofCircFence a u ≤ ofCircFence a v := by
  rw [fenceVert_false_le_iff, fenceChainLE_def] at huv
  rw [fenceVert_le_iff, fenceChainLE_def]
  have hu := fenceVert_false_val_le u
  have hv := fenceVert_false_val_le v
  simp only [List.length_append, List.length_cons, List.length_nil] at hu hv
  have huval : (ofCircFence a u).val = u.val := rfl
  have hvval : (ofCircFence a v).val = v.val := rfl
  rcases huv with ⟨hle, hup⟩ | ⟨hle, hdn⟩
  · left
    refine ⟨min_le_min hle le_rfl, fun k hk ↦ ?_⟩
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    rw [huval] at hk1; rw [hvval] at hk2
    have hkn : k < (stepsF a).length := lt_of_lt_of_le hk2 (min_le_right _ _)
    have hkv : k < v.val := lt_of_lt_of_le hk2 (min_le_left _ _)
    have hku : u.val ≤ k := by omega
    have hmem := hup k (Finset.mem_Ico.mpr ⟨hku, hkv⟩)
    rwa [List.getElem?_append_left hkn] at hmem
  · by_cases hu_top : u.val = (stepsF a).length + 1
    · by_cases hv_top : v.val = (stepsF a).length + 1
      · left; simp [ofCircFence, hu_top, hv_top]
      · exfalso
        have hmem := hdn (stepsF a).length (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hmem
        simp at hmem
    · right
      have hu' : u.val ≤ (stepsF a).length := by omega
      have hv' : v.val ≤ (stepsF a).length := by omega
      rw [huval, hvval, min_eq_left hu', min_eq_left hv']
      refine ⟨hle, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
      have hmem := hdn k (Finset.mem_Ico.mpr ⟨hk1, hk2⟩)
      rwa [List.getElem?_append_left (by omega)] at hmem

private lemma toCircFence_le_of_le_of_le {a : List ℤ} {u v : FenceVert (stepsF a) true}
    (hu : u.val ≤ (stepsF a).length) (hv : v.val ≤ (stepsF a).length) (huv : u ≤ v) :
    toCircFence a u ≤ toCircFence a v := by
  rw [fenceVert_true_le_iff_of_le _ _ _ hu hv, fenceChainLE_def] at huv
  rw [fenceVert_false_le_iff, fenceChainLE_def]
  rcases huv with ⟨hle, hup⟩ | ⟨hle, hdn⟩
  · left
    refine ⟨hle, fun k hk ↦ ?_⟩
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    change u.val ≤ k at hk1
    change k < v.val at hk2
    rw [List.getElem?_append_left (by omega)]
    exact hup k (Finset.mem_Ico.mpr ⟨hk1, hk2⟩)
  · right
    refine ⟨hle, fun k hk ↦ ?_⟩
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    change v.val ≤ k at hk1
    change k < u.val at hk2
    rw [List.getElem?_append_left (by omega)]
    exact hdn k (Finset.mem_Ico.mpr ⟨hk1, hk2⟩)

private def memZeroEquiv (a : List ℤ) :
    LowerSet (FenceVert (stepsF a) true) ≃
      {Ibar : LowerSet (CircularFenceVert a) //
        IsAdmissibleIdeal a Ibar ∧ CircularFenceVert.zero a ∈ Ibar} where
  toFun I :=
    let emb : FenceVert (stepsF a) true → CircularFenceVert a :=
      fun u ↦ CircularFenceVert.ofFence (toCircFence a u)
    have hemb : Function.Injective emb := (ofFence_inj a).comp (toCircFence_inj a)
    ⟨{ carrier := insert (CircularFenceVert.zero a) (emb '' (I : Set _))
       lower' := by
         rintro ⟨_ | u⟩ ⟨_ | v⟩ hxy hx
         · exact Or.inl rfl
         · exact absurd hxy (not_circularFenceVert_ofFence_le_zero a v)
         · exact Or.inl rfl
         · rcases hx with hnone | ⟨w, hw, heq⟩
           · exact absurd hnone zero_ne_ofFence.symm
           · have hvu : v ≤ u := (circularFenceVert_ofFence_le_ofFence a v u).mp hxy
             have huw : toCircFence a w = u := ofFence_inj a heq
             have hwv : ofCircFence a v ≤ w := by
               rw [← ofCircFence_toCircFence a w, huw]
               exact ofCircFence_le_of_le hvu
             exact Or.inr ⟨ofCircFence a v, I.lower hwv hw, rfl⟩ },
     ⟨⟨fun _ ↦ by
         let uPrev : FenceVert (stepsF a) true := ⟨(stepsF a).length, by simp⟩
         let uLast : FenceVert (stepsF a) true := ⟨(stepsF a).length + 1, by simp⟩
         have hl : lastVert a = emb uLast := rfl
         have hp : prevLastVert a = emb uPrev := rfl
         have hzero : ∀ u, emb u ≠ CircularFenceVert.zero a := fun u ↦ zero_ne_ofFence.symm
         have hPL : uPrev ≤ uLast := by
           rw [fenceVert_le_iff]; simp [uPrev, uLast, fenceChainLE_refl]
         have hLP : uLast ≤ uPrev := by
           rw [fenceVert_le_iff]; simp [uPrev, uLast, fenceChainLE_refl]
         change lastVert a ∈ insert (CircularFenceVert.zero a) (emb '' (I : Set _)) ↔
           prevLastVert a ∈ insert (CircularFenceVert.zero a) (emb '' (I : Set _))
         rw [hl, hp, Set.mem_insert_iff, Set.mem_insert_iff,
           or_iff_right (hzero uLast), or_iff_right (hzero uPrev),
           hemb.mem_set_image, hemb.mem_set_image]
         exact ⟨fun h ↦ I.lower hPL h, fun h ↦ I.lower hLP h⟩,
       fun h ↦ absurd (Or.inl rfl) h⟩,
      Or.inl rfl⟩⟩
  invFun Ibar :=
    { carrier := {u | CircularFenceVert.ofFence (toCircFence a u) ∈ Ibar.1}
      lower' := fun u v hvu hu ↦ by
        have hlast_iff : lastVert a ∈ Ibar.1 ↔ prevLastVert a ∈ Ibar.1 := Ibar.2.1.1 Ibar.2.2
        have hu_lt := u.isLt; have hv_lt := v.isLt
        simp only [Bool.toNat_true] at hu_lt hv_lt
        let uPrev : FenceVert (stepsF a) true := ⟨(stepsF a).length, by simp⟩
        let uLast : FenceVert (stepsF a) true := ⟨(stepsF a).length + 1, by simp⟩
        have hPL : uPrev ≤ uLast := by
          rw [fenceVert_le_iff]; simp [uPrev, uLast, fenceChainLE_refl]
        have hLP : uLast ≤ uPrev := by
          rw [fenceVert_le_iff]; simp [uPrev, uLast, fenceChainLE_refl]
        rcases le_or_gt u.val (stepsF a).length with hu_le | hu_gt
        · rcases le_or_gt v.val (stepsF a).length with hv_le | hv_gt
          · exact Ibar.1.lower ((circularFenceVert_ofFence_le_ofFence a _ _).mpr
              (toCircFence_le_of_le_of_le hv_le hu_le hvu)) hu
          · have hv_eq : v = uLast := FenceVert.ext (by simp [uLast]; omega)
            have hlu : uPrev ≤ u := hPL.trans (hv_eq ▸ hvu)
            have hprev : prevLastVert a ∈ Ibar.1 :=
              Ibar.1.lower ((circularFenceVert_ofFence_le_ofFence a _ _).mpr
                (toCircFence_le_of_le_of_le le_rfl hu_le hlu)) hu
            have hlast : lastVert a ∈ Ibar.1 := hlast_iff.mpr hprev
            simpa [hv_eq, lastVert_def, toCircFence, uLast] using hlast
        · have hu_eq : u = uLast := FenceVert.ext (by simp [uLast]; omega)
          have hlast : lastVert a ∈ Ibar.1 := by
            simpa [hu_eq, lastVert_def, toCircFence, uLast] using hu
          have hprev : prevLastVert a ∈ Ibar.1 := hlast_iff.mp hlast
          rcases le_or_gt v.val (stepsF a).length with hv_le | hv_gt
          · have hvl : v ≤ uPrev := (hu_eq ▸ hvu).trans hLP
            exact Ibar.1.lower ((circularFenceVert_ofFence_le_ofFence a _ _).mpr
              (toCircFence_le_of_le_of_le hv_le le_rfl hvl)) hprev
          · have hv_eq : v = uLast := FenceVert.ext (by simp [uLast]; omega)
            rwa [hv_eq, ← hu_eq] }
  left_inv I := by
    ext u
    change CircularFenceVert.ofFence (toCircFence a u) ∈
      insert (CircularFenceVert.zero a)
        ((fun w ↦ CircularFenceVert.ofFence (toCircFence a w)) '' (I : Set _)) ↔ u ∈ I
    refine ⟨fun h ↦ ?_, fun hu ↦ Or.inr ⟨u, hu, rfl⟩⟩
    rcases h with h | ⟨w, hw, heq⟩
    · exact absurd h zero_ne_ofFence.symm
    · rwa [← (ofFence_inj a).comp (toCircFence_inj a) heq]
  right_inv := fun ⟨Ibar, _, hmem⟩ ↦ by
    ext ⟨_ | v⟩
    · change (⟨none⟩ : CircularFenceVert a) ∈ insert (CircularFenceVert.zero a) _ ↔ _
      rw [← CircularFenceVert.zero_def]; exact ⟨fun _ ↦ hmem, fun _ ↦ Or.inl rfl⟩
    · change (⟨some v⟩ : CircularFenceVert a) ∈ insert (CircularFenceVert.zero a) _ ↔ _
      refine ⟨fun h ↦ ?_, fun hv ↦ Or.inr ⟨ofCircFence a v, hv, rfl⟩⟩
      rcases h with h | ⟨w, hw, heq⟩
      · exact absurd h zero_ne_ofFence.symm
      · change CircularFenceVert.ofFence (toCircFence a w) ∈ Ibar at hw
        dsimp only at heq
        rwa [heq] at hw

private lemma memZeroEquiv_card (a : List ℤ) (I : LowerSet (FenceVert (stepsF a) true)) :
    Nat.card ((memZeroEquiv a I).1 : Set (CircularFenceVert a)) =
      Nat.card (I : Set (FenceVert (stepsF a) true)) + 1 := by
  let emb : FenceVert (stepsF a) true → CircularFenceVert a :=
    fun u ↦ CircularFenceVert.ofFence (toCircFence a u)
  have hemb : Function.Injective emb := (ofFence_inj a).comp (toCircFence_inj a)
  have hnot : CircularFenceVert.zero a ∉ emb '' (I : Set _) := by
    rintro ⟨v, _, hv⟩; exact zero_ne_ofFence hv.symm
  have hset : ((memZeroEquiv a I).1 : Set (CircularFenceVert a)) =
      insert (CircularFenceVert.zero a) (emb '' (I : Set _)) := rfl
  rw [hset, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    ← Nat.card_coe_set_eq, Nat.card_image_of_injective hemb]

private def liftFPrime {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (I' : LowerSet (FPrimeVert a)) :
    LowerSet (CircularFenceVert a) where
  carrier := {x | ∃ k : FPrimeVert a, k ∈ I' ∧
    x = CircularFenceVert.ofFence (shiftVert hlen hodd hpos k)}
  lower' := by
    rintro x y hyx ⟨k, hk, rfl⟩
    rcases y with ⟨_ | w⟩
    · exact absurd hyx (not_zero_le_shiftVert hlen hodd hpos k)
    · have hw : w ≤ shiftVert hlen hodd hpos k :=
        (circularFenceVert_ofFence_le_ofFence a w _).mp hyx
      obtain ⟨hw1, hw2⟩ := shiftVert_preimage_le hlen hodd hpos hw
      have hval := valleyIdx_nonEmpty_eq hlen hodd hpos k.nonEmpty
      let k' : FPrimeVert a :=
        ⟨⟨w.val - ((a.headD 1).toNat - 1 + 1), by simp only [Bool.toNat_true]; omega⟩, k.nonEmpty⟩
      have hsw : shiftVert hlen hodd hpos k' = w := by
        ext; rw [shiftVert_val]; dsimp only [k']; omega
      refine ⟨k', I'.lower (fence_le_of_shiftVert hlen hodd hpos (by rwa [hsw])) hk, ?_⟩
      rw [CircularFenceVert.ofFence_def, hsw]

private def notMemZeroEquiv {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    LowerSet (FPrimeVert a) ≃
      {Ibar : LowerSet (CircularFenceVert a) //
        IsAdmissibleIdeal a Ibar ∧ CircularFenceVert.zero a ∉ Ibar} where
  toFun I' :=
    ⟨liftFPrime hlen hodd hpos I',
     ⟨⟨fun hmem ↦ by
         exfalso; rcases hmem with ⟨k, _, hk⟩; exact zero_ne_ofFence hk,
       fun _ ↦ by
         by_cases hne : fPrimeNonEmpty a = true
         · rw [whitePrev_eq_shift hlen hodd hpos hne,
             whiteValley_eq_shift hlen hodd hpos hne]
           let kL : FPrimeVert a := ⟨⟨(stepsFPrime a.tail.dropLast).length, by omega⟩, hne⟩
           let kT : FPrimeVert a := ⟨⟨(stepsFPrime a.tail.dropLast).length + 1, by simp⟩, hne⟩
           have hLT : kL ≤ kT := by
             rw [fPrimeVert_le_iff, fenceVert_le_iff]; simp [kL, kT, fenceChainLE_refl]
           have hTL : kT ≤ kL := by
             rw [fPrimeVert_le_iff, fenceVert_le_iff]; simp [kL, kT, fenceChainLE_refl]
           constructor
           · rintro ⟨k, hk, hkq⟩
             have hkk : k = kL := shiftVert_inj hlen hodd hpos (ofFence_inj a hkq).symm
             subst hkk; exact ⟨kT, I'.lower hTL hk, rfl⟩
           · rintro ⟨k, hk, hkq⟩
             have hkk : k = kT := shiftVert_inj hlen hodd hpos (ofFence_inj a hkq).symm
             subst hkk; exact ⟨kL, I'.lower hLT hk, rfl⟩
         · have hfalse : ∀ x : CircularFenceVert a,
               x ∉ liftFPrime hlen hodd hpos I' := by
             rintro x ⟨k, _, _⟩; exact absurd k.nonEmpty hne
           simp [hfalse (whitePrev a), hfalse (whiteValley a)]⟩,
      by rintro ⟨k, _, hk⟩; exact zero_ne_ofFence hk⟩⟩
  invFun Ibar :=
    { carrier := {k : FPrimeVert a |
        CircularFenceVert.ofFence (shiftVert hlen hodd hpos k) ∈ Ibar.1}
      lower' := fun k₂ k₁ hle hk₂ ↦ by
        have hk₁_lt := k₁.toFence.isLt; have hk₂_lt := k₂.toFence.isLt
        simp only [Bool.toNat_true] at hk₁_lt hk₂_lt
        rcases le_or_gt k₂.toFence.val (stepsFPrime a.tail.dropLast).length with h2 | h2
        · exact Ibar.1.lower ((circularFenceVert_ofFence_le_ofFence a _ _).mpr
            (shiftVert_le_of_fence hlen hodd hpos h2 hle)) hk₂
        · have hk₂_is : k₂.toFence.val = (stepsFPrime a.tail.dropLast).length + 1 := by omega
          rcases le_or_gt k₁.toFence.val (stepsFPrime a.tail.dropLast).length with h1 | h1
          · have hk₂_val : CircularFenceVert.ofFence (shiftVert hlen hodd hpos k₂) =
                whiteValley a := by
              rw [whiteValley_eq_shift hlen hodd hpos k₂.nonEmpty]
              congr 2; exact FPrimeVert.ext (FenceVert.ext hk₂_is)
            have hwp : whitePrev a ∈ Ibar.1 := (Ibar.2.1.2 Ibar.2.2).mpr (hk₂_val ▸ hk₂)
            rw [whitePrev_eq_shift hlen hodd hpos k₂.nonEmpty] at hwp
            let kL : FPrimeVert a :=
              ⟨⟨(stepsFPrime a.tail.dropLast).length, by omega⟩, k₂.nonEmpty⟩
            have h1L : k₁ ≤ kL := by
              have hTL : k₂ ≤ kL := by
                rw [fPrimeVert_le_iff, fenceVert_le_iff, min_eq_right (by omega),
                  min_eq_left le_rfl]
                exact fenceChainLE_refl _ _
              exact hle.trans hTL
            exact Ibar.1.lower ((circularFenceVert_ofFence_le_ofFence a _ _).mpr
              (shiftVert_le_of_fence hlen hodd hpos le_rfl h1L)) hwp
          · have hk₁_is : k₁.toFence.val = (stepsFPrime a.tail.dropLast).length + 1 := by omega
            have hkk : k₁ = k₂ := FPrimeVert.ext (FenceVert.ext (by omega)); rwa [hkk] }
  left_inv I' := by
    ext k; refine ⟨?_, fun hk ↦ ⟨k, hk, rfl⟩⟩
    rintro ⟨k', hk', hkk'⟩
    rwa [shiftVert_inj hlen hodd hpos (ofFence_inj a hkk')]
  right_inv := fun ⟨Ibar, hadm, hnot⟩ ↦ by
    ext x; constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hx; rcases x with ⟨_ | w⟩
      · exact absurd hx hnot
      · by_cases hw0 : w.val ≤ (a.headD 1).toNat - 1
        · exact absurd (Ibar.lower (zero_le_of_le_h0 hlen hodd hpos hw0) hx) hnot
        · by_cases hwv : valleyIdx a + 1 ≤ w.val
          · exact absurd (Ibar.lower (zero_le_of_ge_valleySucc hlen hodd hwv) hx) hnot
          · have hw_range :
                (a.headD 1).toNat - 1 + 1 ≤ w.val ∧ w.val ≤ valleyIdx a := by omega
            by_cases hne : fPrimeNonEmpty a = true
            · have hval := valleyIdx_nonEmpty_eq hlen hodd hpos hne
              let k : FPrimeVert a :=
                ⟨⟨w.val - ((a.headD 1).toNat - 1 + 1),
                  by simp only [Bool.toNat_true]; omega⟩, hne⟩
              have hsw : shiftVert hlen hodd hpos k = w := by
                ext; rw [shiftVert_val]; dsimp only [k]; omega
              exact ⟨k, by simpa [CircularFenceVert.ofFence_def, hsw] using hx,
                by rw [CircularFenceVert.ofFence_def, hsw]⟩
            · have hemp : fPrimeNonEmpty a = false := Bool.eq_false_iff.mpr hne
              have hval : valleyIdx a = (a.headD 1).toNat - 1 + 1 := by
                rw [valleyIdx_def, stepsFPrefix_decomp_empty hlen hodd hpos hemp]
                simp only [List.length_append, List.length_replicate, List.length_cons,
                  List.length_nil]
              have hw_eq : w.val = valleyIdx a := by omega
              have hle := valleyIdx_le_length hlen hodd
              have hwv : CircularFenceVert.ofFence w = whiteValley a := by
                rw [whiteValley_def]; congr 1; ext
                simp only [hw_eq, min_eq_left (by omega : valleyIdx a ≤ (stepsF a).length)]
              have hwp : whitePrev a ∈ Ibar := (hadm.2 hnot).mpr (hwv ▸ hx)
              have hwp_le : CircularFenceVert.zero a ≤ whitePrev a := by
                rw [whitePrev_def]
                exact zero_le_of_le_h0 hlen hodd hpos
                  (by simp only [hval, Nat.add_sub_cancel, min_le_iff]; left; exact le_rfl)
              exact absurd (Ibar.lower hwp_le hwp) hnot

private lemma notMemZeroEquiv_card {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (I' : LowerSet (FPrimeVert a)) :
    Nat.card ((notMemZeroEquiv hlen hodd hpos I').1 : Set (CircularFenceVert a)) =
      Nat.card (I' : Set (FPrimeVert a)) := by
  have hinj : Function.Injective (fun k : FPrimeVert a ↦
      CircularFenceVert.ofFence (shiftVert hlen hodd hpos k)) :=
    (ofFence_inj a).comp (shiftVert_inj hlen hodd hpos)
  have hset : ((notMemZeroEquiv hlen hodd hpos I').1 : Set (CircularFenceVert a)) =
      (fun k : FPrimeVert a ↦ CircularFenceVert.ofFence (shiftVert hlen hodd hpos k)) ''
        (I' : Set (FPrimeVert a)) := by
    ext x
    change (∃ k, k ∈ I' ∧ x = CircularFenceVert.ofFence (shiftVert hlen hodd hpos k)) ↔
      ∃ k ∈ (I' : Set (FPrimeVert a)), CircularFenceVert.ofFence (shiftVert hlen hodd hpos k) = x
    exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx.symm⟩, fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx.symm⟩⟩
  rw [hset, Nat.card_image_of_injective hinj]

/-- Explicit cardinality-preserving equivalence between `LowerSet F(a) ⊕ LowerSet F'(a)` and
admissible lower ideals of `\overline{F}^\flat(a)` (`+1` size shift on `inl`, `+0` on `inr`). -/
noncomputable def admissibleIdealEquiv {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    LowerSet (FenceVert (stepsF a) true) ⊕ LowerSet (FPrimeVert a) ≃
      {I : LowerSet (CircularFenceVert a) // IsAdmissibleIdeal a I} where
  toFun
    | .inl I => ⟨(memZeroEquiv a I).1, (memZeroEquiv a I).2.1⟩
    | .inr I' => ⟨(notMemZeroEquiv hlen hodd hpos I').1,
        (notMemZeroEquiv hlen hodd hpos I').2.1⟩
  invFun Ibar := by
    classical
    exact if h : CircularFenceVert.zero a ∈ Ibar.1 then
      .inl ((memZeroEquiv a).symm ⟨Ibar.1, Ibar.2, h⟩)
    else .inr ((notMemZeroEquiv hlen hodd hpos).symm ⟨Ibar.1, Ibar.2, h⟩)
  left_inv x := by
    classical
    rcases x with I | I'
    · dsimp only; split_ifs with h
      · exact congrArg Sum.inl ((memZeroEquiv a).symm_apply_apply I)
      · exact absurd (memZeroEquiv a I).2.2 h
    · dsimp only; split_ifs with h
      · exact absurd h (notMemZeroEquiv hlen hodd hpos I').2.2
      · exact congrArg Sum.inr ((notMemZeroEquiv hlen hodd hpos).symm_apply_apply I')
  right_inv := fun ⟨Ibar, hadm⟩ ↦ by
    classical
    dsimp only; split_ifs with h
    · exact Subtype.ext (congrArg (fun x ↦ (x.1 : LowerSet (CircularFenceVert a)))
        ((memZeroEquiv a).apply_symm_apply ⟨Ibar, hadm, h⟩))
    · exact Subtype.ext (congrArg (fun x ↦ (x.1 : LowerSet (CircularFenceVert a)))
        ((notMemZeroEquiv hlen hodd hpos).apply_symm_apply ⟨Ibar, hadm, h⟩))

theorem admissibleIdealEquiv_card_inl {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (I : LowerSet (FenceVert (stepsF a) true)) :
    Nat.card ((admissibleIdealEquiv hlen hodd hpos (.inl I)).1 : Set (CircularFenceVert a)) =
      Nat.card (I : Set (FenceVert (stepsF a) true)) + 1 := memZeroEquiv_card a I

theorem admissibleIdealEquiv_card_inr {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (I' : LowerSet (FPrimeVert a)) :
    Nat.card ((admissibleIdealEquiv hlen hodd hpos (.inr I')).1 : Set (CircularFenceVert a)) =
      Nat.card (I' : Set (FPrimeVert a)) := notMemZeroEquiv_card hlen hodd hpos I'

/-- Generating function of admissible ideals of `\overline{F}^\flat(a)`:
`∑_{I admissible} X ^ |I| = X * posCFNumFlat a + posCFDenFlat a.dropLast`. -/
theorem admissibleGenFun_eq {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    admissibleGenFun a = X * posCFNumFlat a + posCFDenFlat a.dropLast := by
  have hsplit :
      admissibleGenFun a =
        lowerSetGenFun (filterIdeals fun I : LowerSet (CircularFenceVert a) ↦
          IsAdmissibleIdeal a I ∧ CircularFenceVert.zero a ∈ I) +
        lowerSetGenFun (filterIdeals fun I : LowerSet (CircularFenceVert a) ↦
          IsAdmissibleIdeal a I ∧ CircularFenceVert.zero a ∉ I) := by
    classical
    simp only [admissibleGenFun_def, lowerSetGenFun_def, filterIdeals_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (IsAdmissibleIdeal a))
      (fun I : LowerSet (CircularFenceVert a) ↦ CircularFenceVert.zero a ∈ I)]
    simp only [Finset.filter_filter]
  have h1 :
      lowerSetGenFun (filterIdeals fun I : LowerSet (CircularFenceVert a) ↦
          IsAdmissibleIdeal a I ∧ CircularFenceVert.zero a ∈ I) =
        X * lowerIdealGenFun (FenceVert (stepsF a) true) := by
    have heq := lowerSetGenFun_filterIdeals_equiv
      (p := fun _ : LowerSet (FenceVert (stepsF a) true) ↦ True)
      (q := fun I : LowerSet (CircularFenceVert a) ↦
        IsAdmissibleIdeal a I ∧ CircularFenceVert.zero a ∈ I)
      ((Equiv.subtypeUnivEquiv (fun _ ↦ trivial)).trans (memZeroEquiv a)) 1
      fun ⟨I, _⟩ ↦ memZeroEquiv_card a I
    rw [heq, pow_one, lowerIdealGenFun_def, filterIdeals_true]
  have h2 :
      lowerSetGenFun (filterIdeals fun I : LowerSet (CircularFenceVert a) ↦
          IsAdmissibleIdeal a I ∧ CircularFenceVert.zero a ∉ I) =
        lowerIdealGenFun (FPrimeVert a) := by
    have heq := lowerSetGenFun_filterIdeals_equiv
      (p := fun _ : LowerSet (FPrimeVert a) ↦ True)
      (q := fun I : LowerSet (CircularFenceVert a) ↦
        IsAdmissibleIdeal a I ∧ CircularFenceVert.zero a ∉ I)
      ((Equiv.subtypeUnivEquiv (fun _ ↦ trivial)).trans (notMemZeroEquiv hlen hodd hpos)) 0
      fun ⟨I', _⟩ ↦ notMemZeroEquiv_card hlen hodd hpos I'
    rw [heq, pow_zero, one_mul, lowerIdealGenFun_def, filterIdeals_true]
  rw [hsplit, h1, h2, lowerIdealGenFun_fenceF hlen hodd hpos,
    lowerIdealGenFun_fenceFPrime hlen hodd hpos]

end Papers.arxiv_2503_02122
