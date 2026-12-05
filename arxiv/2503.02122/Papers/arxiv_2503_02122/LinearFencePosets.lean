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

public import Papers.arxiv_2503_02122.PositiveCFShapes
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases

/-!
# Linear and Twin Fence Posets and Transfer-Matrix Generating Functions

Formalizes the linear and terminal-twin fence posets `FenceVert steps twin`, the ideal
generating polynomials `lowerSetGenFun` and `lowerIdealGenFun`, and the transfer-matrix
recurrence `fenceVec` / `fenceMat` for linear and terminal-twin fences.

## Main declarations

* `fenceChainLE`, `FenceVert`, `instPreorderFenceVert`, `instFintypeFenceVert`,
  `instDecidableLEFenceVert`.
* `lowerSetGenFun`, `lowerIdealGenFun`, `lowerIdealGenFun_orderIso`, `lowerIdealGenFun_empty`.
* `fenceVec`, `stepMat`, `fenceMat`, `lowerIdealGenFun_fenceVert_false`,
  `lowerIdealGenFun_fenceVert_true`, `fenceVec_nil`, `fenceVec_append_singleton`,
  `fenceVec_append`.

## Source correspondence

* Appendix A (lines 1667–1765): Linear fence posets and generating functions of
  `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix

/-! ### 1. Linear & Twin Fence Posets and Ideal Generating Functions -/

/-- Reachability preorder on `{0, ..., steps.length}` for a linear fence `steps : List Bool`
(`true` = UP `i ≤ i + 1`, `false` = DOWN `i + 1 ≤ i`). -/
def fenceChainLE (steps : List Bool) (i j : ℕ) : Prop :=
  (i ≤ j ∧ ∀ k ∈ Finset.Ico i j, steps[k]? = some true) ∨
  (j ≤ i ∧ ∀ k ∈ Finset.Ico j i, steps[k]? = some false)

theorem fenceChainLE_def (steps : List Bool) (i j : ℕ) :
    fenceChainLE steps i j ↔
      (i ≤ j ∧ ∀ k ∈ Finset.Ico i j, steps[k]? = some true) ∨
      (j ≤ i ∧ ∀ k ∈ Finset.Ico j i, steps[k]? = some false) := Iff.rfl

theorem fenceChainLE_refl (steps : List Bool) (i : ℕ) : fenceChainLE steps i i :=
  Or.inl ⟨le_rfl, fun _ hk ↦ by simp at hk⟩

theorem fenceChainLE_trans (steps : List Bool) {a b c : ℕ}
    (hab : fenceChainLE steps a b) (hbc : fenceChainLE steps b c) :
    fenceChainLE steps a c := by
  rcases hab with ⟨hab, hup₁⟩ | ⟨hba, hdn₁⟩
  · rcases hbc with ⟨hbc, hup₂⟩ | ⟨hcb, hdn₂⟩
    · refine Or.inl ⟨hab.trans hbc, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hak, hkc⟩
      by_cases hkb : k < b
      · exact hup₁ k (Finset.mem_Ico.mpr ⟨hak, hkb⟩)
      · exact hup₂ k (Finset.mem_Ico.mpr ⟨by omega, hkc⟩)
    · by_cases hlt : max a c < b
      · have h1 := hup₁ (max a c) (Finset.mem_Ico.mpr ⟨le_max_left a c, hlt⟩)
        have h2 := hdn₂ (max a c) (Finset.mem_Ico.mpr ⟨le_max_right a c, hlt⟩)
        rw [h1] at h2; cases h2
      · rcases show a = b ∨ c = b by omega with rfl | rfl
        · exact Or.inr ⟨hcb, hdn₂⟩
        · exact Or.inl ⟨hab, hup₁⟩
  · rcases hbc with ⟨hbc, hup₂⟩ | ⟨hcb, hdn₂⟩
    · by_cases hlt : b < min a c
      · have h1 := hdn₁ b (Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le hlt (min_le_left a c)⟩)
        have h2 := hup₂ b (Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le hlt (min_le_right a c)⟩)
        rw [h1] at h2; cases h2
      · rcases show a = b ∨ c = b by omega with rfl | rfl
        · exact Or.inl ⟨hbc, hup₂⟩
        · exact Or.inr ⟨hba, hdn₁⟩
    · refine Or.inr ⟨hcb.trans hba, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hck, hka⟩
      by_cases hkb : k < b
      · exact hdn₂ k (Finset.mem_Ico.mpr ⟨hck, hkb⟩)
      · exact hdn₁ k (Finset.mem_Ico.mpr ⟨by omega, hka⟩)

theorem fenceChainLE_not_of_false (steps : List Bool) {i j m : ℕ}
    (him : i ≤ m) (hmj : m < j) (hm : steps[m]? = some false) :
    ¬ fenceChainLE steps i j := by
  rintro (⟨_, hup⟩ | ⟨hji, _⟩)
  · have h := hup m (Finset.mem_Ico.mpr ⟨him, hmj⟩)
    rw [hm] at h; cases h
  · omega

theorem fenceChainLE_not_of_true (steps : List Bool) {i j m : ℕ}
    (hjm : j ≤ m) (hmi : m < i) (hm : steps[m]? = some true) :
    ¬ fenceChainLE steps i j := by
  rintro (⟨hij, _⟩ | ⟨_, hdn⟩)
  · omega
  · have h := hdn m (Finset.mem_Ico.mpr ⟨hjm, hmi⟩)
    rw [hm] at h; cases h

theorem fenceChainLE_shift {steps steps' : List Bool} {d n i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n)
    (hmatch : ∀ t < n, steps'[d + t]? = steps[t]?) :
    fenceChainLE steps' (d + i) (d + j) ↔ fenceChainLE steps i j := by
  constructor
  · rintro (⟨h, hup⟩ | ⟨h, hdn⟩)
    · refine Or.inl ⟨by omega, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hik, hkj⟩
      rw [← hmatch k (by omega)]
      exact hup (d + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · refine Or.inr ⟨by omega, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hjk, hki⟩
      rw [← hmatch k (by omega)]
      exact hdn (d + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · rintro (⟨h, hup⟩ | ⟨h, hdn⟩)
    · refine Or.inl ⟨by omega, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hik, hkj⟩
      have hkd : k - d < n := by omega
      rw [show k = d + (k - d) by omega, hmatch (k - d) hkd]
      exact hup (k - d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · refine Or.inr ⟨by omega, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨hjk, hki⟩
      have hkd : k - d < n := by omega
      rw [show k = d + (k - d) by omega, hmatch (k - d) hkd]
      exact hdn (k - d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

instance instDecidableFenceChainLE (steps : List Bool) (i j : ℕ) :
    Decidable (fenceChainLE steps i j) :=
  decidable_of_iff
    ((i ≤ j ∧ ∀ k ∈ Finset.Ico i j, steps[k]? = some true) ∨
     (j ≤ i ∧ ∀ k ∈ Finset.Ico j i, steps[k]? = some false))
    (fenceChainLE_def steps i j).symm

/-- Vertex type of a linear fence on `steps : List Bool` with an optional terminal twin vertex
equivalent to `steps.length` when `twin = true`. -/
@[ext]
structure FenceVert (steps : List Bool) (twin : Bool) : Type where
  /-- 0-based index of the vertex along the fence chain (with `steps.length + 1` as twin). -/
  val : ℕ
  isLt : val < steps.length + 1 + twin.toNat
  deriving DecidableEq

/-- Equivalence between `FenceVert steps twin` and `Fin (steps.length + 1 + twin.toNat)`. -/
def FenceVert.equivFin (steps : List Bool) (twin : Bool) :
    FenceVert steps twin ≃ Fin (steps.length + 1 + twin.toNat) where
  toFun u := ⟨u.val, u.isLt⟩
  invFun i := ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeFenceVert (steps : List Bool) (twin : Bool) :
    Fintype (FenceVert steps twin) :=
  Fintype.ofEquiv _ (FenceVert.equivFin steps twin).symm

instance instPreorderFenceVert (steps : List Bool) (twin : Bool) :
    Preorder (FenceVert steps twin) where
  le u v := fenceChainLE steps (min u.val steps.length) (min v.val steps.length)
  le_refl u := fenceChainLE_refl steps _
  le_trans _ _ _ := fenceChainLE_trans steps

@[simp]
theorem fenceVert_le_iff (steps : List Bool) (twin : Bool) (u v : FenceVert steps twin) :
    u ≤ v ↔ fenceChainLE steps (min u.val steps.length) (min v.val steps.length) := Iff.rfl

instance instDecidableLEFenceVert (steps : List Bool) (twin : Bool) :
    DecidableRel (· ≤ · : FenceVert steps twin → FenceVert steps twin → Prop) :=
  fun u v ↦ decidable_of_iff' _ (fenceVert_le_iff steps twin u v)

/-- Initial vertex `0` of `FenceVert steps twin`. -/
def FenceVert.zero (steps : List Bool) (twin : Bool) : FenceVert steps twin :=
  ⟨0, by omega⟩

/-- Rightmost main vertex `steps.length` of `FenceVert steps twin`. -/
def FenceVert.last (steps : List Bool) (twin : Bool) : FenceVert steps twin :=
  ⟨steps.length, by omega⟩

/-- Terminal twin vertex `steps.length + 1` when `twin = true`. -/
def FenceVert.twinVert (steps : List Bool) : FenceVert steps true :=
  ⟨steps.length + 1, by simp⟩

theorem fenceVert_last_le_twinVert (steps : List Bool) :
    FenceVert.last steps true ≤ FenceVert.twinVert steps := by
  simp [FenceVert.last, FenceVert.twinVert, fenceChainLE_refl]

theorem fenceVert_twinVert_le_last (steps : List Bool) :
    FenceVert.twinVert steps ≤ FenceVert.last steps true := by
  simp [FenceVert.last, FenceVert.twinVert, fenceChainLE_refl]

theorem fenceVert_false_val_le {steps : List Bool} (u : FenceVert steps false) :
    u.val ≤ steps.length := by
  have := u.isLt; simp at this; omega

theorem fenceVert_false_le_iff (steps : List Bool) (u v : FenceVert steps false) :
    u ≤ v ↔ fenceChainLE steps u.val v.val := by
  rw [fenceVert_le_iff, min_eq_left (fenceVert_false_val_le u),
    min_eq_left (fenceVert_false_val_le v)]

theorem fenceVert_true_le_iff_of_le (steps : List Bool) (u v : FenceVert steps true)
    (hu : u.val ≤ steps.length) (hv : v.val ≤ steps.length) :
    u ≤ v ↔ fenceChainLE steps u.val v.val := by
  rw [fenceVert_le_iff, min_eq_left hu, min_eq_left hv]

/-- Cardinality generating polynomial `∑ I ∈ P, X ^ |I|` for a finset `P` of lower sets. -/
noncomputable def lowerSetGenFun {α : Type*} [LE α] (P : Finset (LowerSet α)) : ℤ[X] :=
  ∑ I ∈ P, (X : ℤ[X]) ^ Nat.card (I : Set α)

theorem lowerSetGenFun_def {α : Type*} [LE α] (P : Finset (LowerSet α)) :
    lowerSetGenFun P = ∑ I ∈ P, (X : ℤ[X]) ^ Nat.card (I : Set α) := by rfl

/-- Generating polynomial `∑ I : LowerSet α, X ^ |I|` of all lower ideals of a finite poset `α`. -/
noncomputable def lowerIdealGenFun (α : Type*) [Fintype α] [LE α] : ℤ[X] :=
  lowerSetGenFun (Finset.univ : Finset (LowerSet α))

theorem lowerIdealGenFun_def (α : Type*) [Fintype α] [LE α] :
    lowerIdealGenFun α = lowerSetGenFun (Finset.univ : Finset (LowerSet α)) := by rfl

private lemma natCard_insert_of_notMem {α : Type*} [Finite α] {x : α} {s : Set α}
    (hx : x ∉ s) : Nat.card (insert x s : Set α) = Nat.card s + 1 := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hx (Set.toFinite s)]

/-- Classical predicate filter on `Finset.univ : Finset (LowerSet α)`. -/
noncomputable def filterIdeals {α : Type*} [Fintype α] [LE α]
    (p : LowerSet α → Prop) : Finset (LowerSet α) :=
  @Finset.filter _ p (Classical.decPred p) Finset.univ

theorem filterIdeals_eq {α : Type*} [Fintype α] [LE α] (p : LowerSet α → Prop)
    [DecidablePred p] : filterIdeals p = Finset.univ.filter p := by
  ext; simp [filterIdeals]

theorem filterIdeals_true {α : Type*} [Fintype α] [LE α] :
    filterIdeals (fun _ : LowerSet α ↦ True) = Finset.univ := by
  ext; simp [filterIdeals]

theorem lowerIdealGenFun_eq_add_filter {α : Type*} [Fintype α] [LE α]
    (p : LowerSet α → Prop) :
    lowerIdealGenFun α =
      lowerSetGenFun (filterIdeals p) + lowerSetGenFun (filterIdeals fun I ↦ ¬p I) := by
  classical
  simp only [lowerIdealGenFun_def, lowerSetGenFun_def, filterIdeals_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]

theorem lowerSetGenFun_congr_shift {α β : Type*} [LE α] [LE β]
    (P : Finset (LowerSet α)) (Q : Finset (LowerSet β))
    (e : {I : LowerSet α // I ∈ P} ≃ {J : LowerSet β // J ∈ Q}) (c : ℕ)
    (hcard : ∀ x : {I : LowerSet α // I ∈ P},
      Nat.card ((e x).1 : Set β) = Nat.card (x.1 : Set α) + c) :
    lowerSetGenFun Q = X ^ c * lowerSetGenFun P := by
  simp only [lowerSetGenFun_def, Finset.mul_sum]
  rw [← Finset.sum_attach P, ← Finset.sum_attach Q]
  refine Finset.sum_bij (fun x _ ↦ e.symm x) (fun x _ ↦ Finset.mem_attach _ _)
    (fun x y _ _ h ↦ e.symm.injective h)
    (fun y _ ↦ ⟨e y, Finset.mem_attach _ _, e.symm_apply_apply y⟩) (fun x _ ↦ ?_)
  have h1 := hcard (e.symm x)
  rw [e.apply_symm_apply] at h1
  rw [h1, add_comm, pow_add]

theorem lowerSetGenFun_filterIdeals_equiv {α β : Type*} [Fintype α] [Fintype β]
    [LE α] [LE β] {p : LowerSet α → Prop} {q : LowerSet β → Prop}
    (e : {I : LowerSet α // p I} ≃ {J : LowerSet β // q J}) (c : ℕ)
    (hcard : ∀ x, Nat.card ((e x).1 : Set β) = Nat.card (x.1 : Set α) + c) :
    lowerSetGenFun (filterIdeals q) = X ^ c * lowerSetGenFun (filterIdeals p) := by
  classical
  rw [filterIdeals_eq, filterIdeals_eq]
  let e' : {I : LowerSet α // I ∈ Finset.univ.filter p} ≃
      {J : LowerSet β // J ∈ Finset.univ.filter q} :=
    (Equiv.subtypeEquivRight (by simp)).trans (e.trans (Equiv.subtypeEquivRight (by simp)))
  exact lowerSetGenFun_congr_shift _ _ e' c fun x ↦ hcard ⟨x.1, (Finset.mem_filter.mp x.2).2⟩

theorem lowerIdealGenFun_orderIso {α β : Type*} [Fintype α] [Fintype β] [Preorder α]
    [Preorder β] (e : α ≃o β) : lowerIdealGenFun α = lowerIdealGenFun β := by
  simp only [lowerIdealGenFun_def, lowerSetGenFun_def]
  refine Finset.sum_equiv (LowerSet.map e).toEquiv (by simp) fun I _ ↦ ?_
  simp [Nat.card_image_of_injective e.injective]

theorem lowerIdealGenFun_empty : lowerIdealGenFun Empty = 1 := by
  have huniv : (Finset.univ : Finset (LowerSet Empty)) = {⊥} := by
    ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext x; exact x.elim
  rw [lowerIdealGenFun_def, lowerSetGenFun_def, huniv, Finset.sum_singleton]
  simp

/-! ### 2. Transfer-Matrix Formula for Linear & Twin Fences -/

/-- Generating-function pair `(last ∉ I, last ∈ I)` for lower sets of `FenceVert steps false`. -/
noncomputable def fenceVec (steps : List Bool) : ℤ[X] × ℤ[X] :=
  (lowerSetGenFun (filterIdeals fun I : LowerSet (FenceVert steps false) ↦
     FenceVert.last steps false ∉ I),
   lowerSetGenFun (filterIdeals fun I : LowerSet (FenceVert steps false) ↦
     FenceVert.last steps false ∈ I))

/-- Transfer matrix `!![1, 1; 0, X]` (`true` = UP) or `!![1, 0; X, X]` (`false` = DOWN). -/
noncomputable def stepMat (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  if b then !![1, 1; 0, X] else !![1, 0; X, X]

/-- Product transfer matrix for `steps : List Bool` acting on the left on `![A, B]`. -/
noncomputable def fenceMat (steps : List Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  (steps.reverse.map stepMat).prod

theorem fenceMat_nil : fenceMat [] = 1 := by simp [fenceMat]

theorem fenceMat_append (s₁ s₂ : List Bool) :
    fenceMat (s₁ ++ s₂) = fenceMat s₂ * fenceMat s₁ := by
  simp [fenceMat, List.reverse_append]

private lemma stepMat_true_pow (c : ℕ) :
    (stepMat true) ^ c = !![1, polyQRight c; 0, X ^ c] := by
  induction c with
  | zero => refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ', ih, stepMat]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, polyQRight_succ, pow_succ'] <;> ring

private lemma stepMat_false_pow (c : ℕ) :
    (stepMat false) ^ c = !![1, 0; X * polyQRight c, X ^ c] := by
  induction c with
  | zero => refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ', ih, stepMat]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, polyQRight_succ', pow_succ'] <;> ring

theorem fenceMat_replicate_true (c : ℕ) :
    fenceMat (List.replicate c true) = !![1, polyQRight c; 0, X ^ c] := by
  simp [fenceMat, List.reverse_replicate, stepMat_true_pow]

theorem fenceMat_replicate_false (c : ℕ) :
    fenceMat (List.replicate c false) = !![1, 0; X * polyQRight c, X ^ c] := by
  simp [fenceMat, List.reverse_replicate, stepMat_false_pow]

theorem lowerIdealGenFun_fenceVert_false (steps : List Bool) :
    lowerIdealGenFun (FenceVert steps false) = (fenceVec steps).1 + (fenceVec steps).2 := by
  rw [fenceVec, lowerIdealGenFun_eq_add_filter (fun I : LowerSet (FenceVert steps false) ↦
    FenceVert.last steps false ∉ I),
    show filterIdeals (fun I : LowerSet (FenceVert steps false) ↦
      ¬(FenceVert.last steps false ∉ I)) =
      filterIdeals (fun I : LowerSet (FenceVert steps false) ↦
        FenceVert.last steps false ∈ I) by classical simp [filterIdeals_eq]]

private def twinIncl (steps : List Bool) (u : FenceVert steps false) : FenceVert steps true :=
  ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩

private def twinProj (steps : List Bool) (v : FenceVert steps true) : FenceVert steps false :=
  ⟨min v.val steps.length, by omega⟩

private lemma twinProj_le_iff (steps : List Bool) (u v : FenceVert steps true) :
    twinProj steps u ≤ twinProj steps v ↔ u ≤ v := by
  simp [twinProj, fenceVert_le_iff]

private lemma twinProj_twinIncl (steps : List Bool) (u : FenceVert steps false) :
    twinProj steps (twinIncl steps u) = u := by
  ext; exact min_eq_left (fenceVert_false_val_le u)

private def restrictTwin (steps : List Bool) (I : LowerSet (FenceVert steps true)) :
    LowerSet (FenceVert steps false) where
  carrier := {u | twinIncl steps u ∈ I}
  lower' u v huv hu := by
    refine I.lower ?_ hu
    rw [fenceVert_false_le_iff] at huv
    exact (fenceVert_true_le_iff_of_le steps _ _
      (fenceVert_false_val_le v) (fenceVert_false_val_le u)).mpr huv

private def extendTwin (steps : List Bool) (J : LowerSet (FenceVert steps false)) :
    LowerSet (FenceVert steps true) where
  carrier := {v | twinProj steps v ∈ J}
  lower' _ _ huv hu := J.lower ((twinProj_le_iff steps _ _).mpr huv) hu

private lemma twinProj_of_le {steps : List Bool} {v : FenceVert steps true}
    (hv : v.val ≤ steps.length) : twinProj steps v = ⟨v.val, by simp; omega⟩ := by
  ext; exact min_eq_left hv

private lemma extendTwin_card_notMem (steps : List Bool) {J : LowerSet (FenceVert steps false)}
    (hJ : FenceVert.last steps false ∉ J) :
    Nat.card (extendTwin steps J : Set (FenceVert steps true)) =
      Nat.card (J : Set (FenceVert steps false)) := by
  have hinj : Function.Injective (twinIncl steps) :=
    fun _ _ h ↦ FenceVert.ext (congrArg (fun z : FenceVert steps true ↦ z.val) h)
  have hset : (extendTwin steps J : Set (FenceVert steps true)) =
      twinIncl steps '' (J : Set _) := by
    ext v; constructor
    · intro hv
      rcases lt_or_eq_of_le (show v.val ≤ steps.length + 1 by
          have := v.isLt; simp at this; omega) with hlt | heq
      · refine ⟨⟨v.val, by simp; omega⟩, ?_, by ext; rfl⟩
        change twinProj steps v ∈ J at hv; rwa [twinProj_of_le (by omega)] at hv
      · have hv' : FenceVert.last steps false ∈ J := by
          change twinProj steps v ∈ J at hv; simpa [twinProj, heq, FenceVert.last] using hv
        exact absurd hv' hJ
    · rintro ⟨u, _, rfl⟩; change twinProj steps (twinIncl steps u) ∈ J; rwa [twinProj_twinIncl]
  rw [hset, Nat.card_image_of_injective hinj]

private lemma extendTwin_card_mem (steps : List Bool) {J : LowerSet (FenceVert steps false)}
    (hJ : FenceVert.last steps false ∈ J) :
    Nat.card (extendTwin steps J : Set (FenceVert steps true)) =
      Nat.card (J : Set (FenceVert steps false)) + 1 := by
  have hinj : Function.Injective (twinIncl steps) :=
    fun _ _ h ↦ FenceVert.ext (congrArg (fun z : FenceVert steps true ↦ z.val) h)
  have hnot_twin : FenceVert.twinVert steps ∉ twinIncl steps '' (J : Set _) := by
    rintro ⟨u, _, hu⟩
    have := congrArg (fun z : FenceVert steps true ↦ z.val) hu
    have hlt := fenceVert_false_val_le u
    simp [twinIncl, FenceVert.twinVert] at this; omega
  have hset : (extendTwin steps J : Set (FenceVert steps true)) =
      insert (FenceVert.twinVert steps) (twinIncl steps '' (J : Set _)) := by
    ext v; constructor
    · intro hv
      rcases lt_or_eq_of_le (show v.val ≤ steps.length + 1 by
          have := v.isLt; simp at this; omega) with hlt | heq
      · refine Or.inr ⟨⟨v.val, by simp; omega⟩, ?_, by ext; rfl⟩
        change twinProj steps v ∈ J at hv; rwa [twinProj_of_le (by omega)] at hv
      · exact Or.inl (by ext; exact heq)
    · rintro (rfl | ⟨u, _, rfl⟩)
      · change twinProj steps (FenceVert.twinVert steps) ∈ J
        simpa [twinProj, FenceVert.twinVert, FenceVert.last] using hJ
      · change twinProj steps (twinIncl steps u) ∈ J; rwa [twinProj_twinIncl]
  rw [hset, natCard_insert_of_notMem hnot_twin, Nat.card_image_of_injective hinj]

private def twinIdealEquiv (steps : List Bool) :
    LowerSet (FenceVert steps false) ≃ LowerSet (FenceVert steps true) where
  toFun := extendTwin steps
  invFun := restrictTwin steps
  left_inv J := by
    ext u; change twinProj steps (twinIncl steps u) ∈ J ↔ u ∈ J; rw [twinProj_twinIncl]
  right_inv I := by
    ext v
    rcases lt_or_eq_of_le (show v.val ≤ steps.length + 1 by
        have := v.isLt; simp at this; omega) with hlt | heq
    · have hv : twinIncl steps (twinProj steps v) = v := by ext; exact min_eq_left (by omega)
      change twinIncl steps (twinProj steps v) ∈ I ↔ v ∈ I; rw [hv]
    · have hv : v = FenceVert.twinVert steps := by ext; exact heq
      subst hv
      have hlast : twinIncl steps (twinProj steps (FenceVert.twinVert steps)) =
          FenceVert.last steps true := by
        ext; simp [twinIncl, twinProj, FenceVert.twinVert, FenceVert.last]
      change twinIncl steps (twinProj steps (FenceVert.twinVert steps)) ∈ I ↔
        FenceVert.twinVert steps ∈ I
      rw [hlast]
      exact ⟨fun h ↦ I.lower (fenceVert_twinVert_le_last steps) h,
        fun h ↦ I.lower (fenceVert_last_le_twinVert steps) h⟩

theorem lowerIdealGenFun_fenceVert_true (steps : List Bool) :
    lowerIdealGenFun (FenceVert steps true) = (fenceVec steps).1 + X * (fenceVec steps).2 := by
  have hsplit := lowerIdealGenFun_eq_add_filter
    (fun I : LowerSet (FenceVert steps true) ↦ FenceVert.last steps true ∉ I)
  have hlast : ∀ J : LowerSet (FenceVert steps false),
      FenceVert.last steps false ∈ J ↔ FenceVert.last steps true ∈ extendTwin steps J :=
    fun J ↦ by simp [extendTwin, twinProj, FenceVert.last]
  have hnot :
      lowerSetGenFun (filterIdeals fun I : LowerSet (FenceVert steps true) ↦
          FenceVert.last steps true ∉ I) = (fenceVec steps).1 := by
    refine (lowerSetGenFun_filterIdeals_equiv
      (p := fun J ↦ FenceVert.last steps false ∉ J)
      (q := fun I ↦ FenceVert.last steps true ∉ I)
      (Equiv.subtypeEquiv (twinIdealEquiv steps) fun J ↦ not_congr (hlast J)) 0
      fun ⟨J, hJ⟩ ↦ extendTwin_card_notMem steps hJ).trans (by simp [fenceVec])
  have hmem :
      lowerSetGenFun (filterIdeals fun I : LowerSet (FenceVert steps true) ↦
          ¬(FenceVert.last steps true ∉ I)) = X * (fenceVec steps).2 := by
    refine (lowerSetGenFun_filterIdeals_equiv
      (p := fun J ↦ FenceVert.last steps false ∈ J)
      (q := fun I ↦ ¬(FenceVert.last steps true ∉ I))
      (Equiv.subtypeEquiv (twinIdealEquiv steps) fun J ↦
        (hlast J).trans not_not.symm) 1
      fun ⟨J, hJ⟩ ↦ extendTwin_card_mem steps hJ).trans (by simp [fenceVec])
  rw [hsplit, hnot, hmem]

theorem fenceVec_nil : fenceVec [] = (1, X) := by
  classical
  let v0 : FenceVert [] false := FenceVert.last [] false
  have hx_eq : ∀ x : FenceVert [] false, x = v0 := fun x ↦ by
    ext; have := fenceVert_false_val_le x; simp [v0, FenceVert.last] at *; omega
  have hnf : (Finset.univ.filter fun I : LowerSet (FenceVert [] false) ↦ v0 ∉ I) = {⊥} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by ext x; rw [hx_eq x]; simp [h], fun h ↦ by simp [h]⟩
  have hf : (Finset.univ.filter fun I : LowerSet (FenceVert [] false) ↦ v0 ∈ I) = {⊤} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by ext x; rw [hx_eq x]; simp [h], fun h ↦ by simp [h]⟩
  have hcard : Nat.card ((⊤ : LowerSet (FenceVert [] false)) : Set (FenceVert [] false)) = 1 := by
    rw [LowerSet.coe_top, Nat.card_univ, Nat.card_eq_fintype_card,
      Fintype.card_congr (FenceVert.equivFin [] false)]
    simp
  have hbot : Nat.card ((⊥ : LowerSet (FenceVert [] false)) : Set (FenceVert [] false)) = 0 := by
    rw [LowerSet.coe_bot]; exact Nat.card_of_isEmpty
  rw [fenceVec, filterIdeals_eq, filterIdeals_eq]
  change (lowerSetGenFun (Finset.univ.filter fun I : LowerSet (FenceVert [] false) ↦ v0 ∉ I),
    lowerSetGenFun (Finset.univ.filter fun I : LowerSet (FenceVert [] false) ↦ v0 ∈ I)) = (1, X)
  rw [hnf, hf, lowerSetGenFun_def, lowerSetGenFun_def, Finset.sum_singleton, Finset.sum_singleton,
    hbot, hcard, pow_zero, pow_one]

private def embedInit (steps : List Bool) (b : Bool) (u : FenceVert steps false) :
    FenceVert (steps ++ [b]) false :=
  ⟨u.val, by have := fenceVert_false_val_le u; simp; omega⟩

private lemma embedInit_inj (steps : List Bool) (b : Bool) :
    Function.Injective (embedInit steps b) := fun _ _ h ↦
  FenceVert.ext (congrArg (fun z : FenceVert (steps ++ [b]) false ↦ z.val) h)

private lemma embedInit_le_iff (steps : List Bool) (b : Bool) (u v : FenceVert steps false) :
    embedInit steps b u ≤ embedInit steps b v ↔ u ≤ v := by
  rw [fenceVert_false_le_iff, fenceVert_false_le_iff]
  have hu := fenceVert_false_val_le u
  have hv := fenceVert_false_val_le v
  simpa [embedInit] using (fenceChainLE_shift (d := 0) hu hv fun t ht ↦ by
    simp [List.getElem?_append_left (by omega : t < steps.length)]).symm

private lemma not_last_le_embedInit_true (steps : List Bool) (u : FenceVert steps false) :
    ¬(FenceVert.last (steps ++ [true]) false ≤ embedInit steps true u) := by
  rw [fenceVert_false_le_iff]
  exact fenceChainLE_not_of_true (steps ++ [true]) (fenceVert_false_val_le u)
    (by simp [FenceVert.last]) (by rw [List.getElem?_append_right le_rfl]; simp)

private lemma not_embedInit_le_last_false (steps : List Bool) (u : FenceVert steps false) :
    ¬(embedInit steps false u ≤ FenceVert.last (steps ++ [false]) false) := by
  rw [fenceVert_false_le_iff]
  exact fenceChainLE_not_of_false (steps ++ [false]) (fenceVert_false_val_le u)
    (by simp [FenceVert.last]) (by rw [List.getElem?_append_right le_rfl]; simp)

private lemma embedInit_le_last_true_iff (steps : List Bool) (u : FenceVert steps false) :
    embedInit steps true u ≤ FenceVert.last (steps ++ [true]) false ↔
      u ≤ FenceVert.last steps false := by
  rw [fenceVert_false_le_iff, fenceVert_false_le_iff]
  have hu := fenceVert_false_val_le u
  constructor
  · rintro (⟨_, hup⟩ | ⟨h, _⟩)
    · refine Or.inl ⟨hu, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨huk, hk_len⟩
      simp only [FenceVert.last] at hk_len
      rw [← List.getElem?_append_left hk_len]
      exact hup k (Finset.mem_Ico.mpr ⟨by simp [embedInit]; omega, by simp [FenceVert.last]; omega⟩)
    · have : u = FenceVert.last steps false := by
        ext; simp [FenceVert.last, embedInit] at h ⊢; omega
      subst this; exact fenceChainLE_refl steps _
  · rintro (⟨_, hup⟩ | ⟨h, _⟩)
    · refine Or.inl ⟨by simp [embedInit, FenceVert.last]; omega, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨huk, hkc⟩
      simp only [embedInit, FenceVert.last, List.length_append, List.length_singleton] at huk hkc
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkc) with hlt | rfl
      · rw [List.getElem?_append_left hlt]; exact hup k (Finset.mem_Ico.mpr ⟨huk, hlt⟩)
      · rw [List.getElem?_append_right le_rfl]; simp
    · have : u = FenceVert.last steps false := by ext; simp [FenceVert.last] at h ⊢; omega
      subst this; refine Or.inl ⟨by simp [embedInit, FenceVert.last], fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      simp only [embedInit, FenceVert.last, List.length_append, List.length_singleton] at h1 h2
      rw [show k = steps.length by omega, List.getElem?_append_right le_rfl]; simp

private lemma last_le_embedInit_false_iff (steps : List Bool) (u : FenceVert steps false) :
    FenceVert.last (steps ++ [false]) false ≤ embedInit steps false u ↔
      FenceVert.last steps false ≤ u := by
  rw [fenceVert_false_le_iff, fenceVert_false_le_iff]
  have hu := fenceVert_false_val_le u
  constructor
  · rintro (⟨h, _⟩ | ⟨_, hdn⟩)
    · have : u = FenceVert.last steps false := by
        ext; simp [FenceVert.last, embedInit] at h ⊢; omega
      subst this; exact fenceChainLE_refl steps _
    · refine Or.inr ⟨hu, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨huk, hk_len⟩
      simp only [FenceVert.last] at hk_len
      rw [← List.getElem?_append_left hk_len]
      exact hdn k (Finset.mem_Ico.mpr ⟨by simp [embedInit]; omega, by simp [FenceVert.last]; omega⟩)
  · rintro (⟨h, _⟩ | ⟨_, hdn⟩)
    · have : u = FenceVert.last steps false := by ext; simp [FenceVert.last] at h ⊢; omega
      subst this; refine Or.inr ⟨by simp [embedInit, FenceVert.last], fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      simp only [embedInit, FenceVert.last, List.length_append, List.length_singleton] at h1 h2
      rw [show k = steps.length by omega, List.getElem?_append_right le_rfl]; simp
    · refine Or.inr ⟨by simp [embedInit, FenceVert.last]; omega, fun k hk ↦ ?_⟩
      rcases Finset.mem_Ico.mp hk with ⟨huk, hkc⟩
      simp only [embedInit, FenceVert.last, List.length_append, List.length_singleton] at huk hkc
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkc) with hlt | rfl
      · rw [List.getElem?_append_left hlt]; exact hdn k (Finset.mem_Ico.mpr ⟨huk, hlt⟩)
      · rw [List.getElem?_append_right le_rfl]; simp

private lemma not_last_mem_image_embedInit (steps : List Bool) (b : Bool)
    (s : Set (FenceVert steps false)) :
    FenceVert.last (steps ++ [b]) false ∉ embedInit steps b '' s := by
  rintro ⟨u, _, hu⟩
  have := congrArg (fun z : FenceVert (steps ++ [b]) false ↦ z.val) hu
  have hlt := fenceVert_false_val_le u
  simp [embedInit, FenceVert.last] at this; omega

private def restrictStep (steps : List Bool) (b : Bool)
    (I : LowerSet (FenceVert (steps ++ [b]) false)) : LowerSet (FenceVert steps false) where
  carrier := {u | embedInit steps b u ∈ I}
  lower' _ _ h hv := I.lower ((embedInit_le_iff steps b _ _).mpr h) hv

private def liftStepWithout (steps : List Bool) (b : Bool)
    (J : LowerSet (FenceVert steps false))
    (hclosed : b = false → FenceVert.last steps false ∉ J) :
    LowerSet (FenceVert (steps ++ [b]) false) where
  carrier := embedInit steps b '' (J : Set (FenceVert steps false))
  lower' _ y hyx hx := by
    rcases hx with ⟨u, hu, rfl⟩
    have hy_lt : y.val ≤ steps.length := by
      rcases lt_or_eq_of_le (show y.val ≤ steps.length + 1 by
          have := fenceVert_false_val_le y; simp at this; omega) with hlt | heq
      · omega
      · have hy_last : y = FenceVert.last (steps ++ [b]) false := by
          ext; simpa [FenceVert.last] using heq
        subst hy_last
        cases b
        · exact absurd (J.lower ((last_le_embedInit_false_iff steps u).mp hyx) hu) (hclosed rfl)
        · exact absurd hyx (not_last_le_embedInit_true steps u)
    refine ⟨⟨y.val, by simp; omega⟩, J.lower ?_ hu, by ext; rfl⟩
    exact (embedInit_le_iff steps b _ u).mp (by simpa [embedInit] using hyx)

private def liftStepWith (steps : List Bool) (b : Bool)
    (J : LowerSet (FenceVert steps false))
    (hclosed : b = true → FenceVert.last steps false ∈ J) :
    LowerSet (FenceVert (steps ++ [b]) false) where
  carrier := insert (FenceVert.last (steps ++ [b]) false)
    (embedInit steps b '' (J : Set (FenceVert steps false)))
  lower' _ y hyx hx := by
    rcases lt_or_eq_of_le (show y.val ≤ steps.length + 1 by
        have := fenceVert_false_val_le y; simp at this; omega) with hlt | heq
    · rcases hx with rfl | ⟨u, hu, rfl⟩
      · cases b
        · exact absurd (by simpa [embedInit] using hyx)
            (not_embedInit_le_last_false steps ⟨y.val, by simp; omega⟩)
        · refine Or.inr ⟨⟨y.val, by simp; omega⟩, ?_, by ext; rfl⟩
          exact J.lower ((embedInit_le_last_true_iff steps _).mp
            (by simpa [embedInit] using hyx)) (hclosed rfl)
      · refine Or.inr ⟨⟨y.val, by simp; omega⟩, J.lower ?_ hu, by ext; rfl⟩
        exact (embedInit_le_iff steps b _ u).mp (by simpa [embedInit] using hyx)
    · exact Or.inl (by ext; simpa [FenceVert.last] using heq)

private def stepWithoutEquiv (steps : List Bool) (b : Bool) :
    {J : LowerSet (FenceVert steps false) // b = false → FenceVert.last steps false ∉ J} ≃
      {I : LowerSet (FenceVert (steps ++ [b]) false) //
        FenceVert.last (steps ++ [b]) false ∉ I} where
  toFun := fun ⟨J, hJ⟩ ↦
    ⟨liftStepWithout steps b J hJ, not_last_mem_image_embedInit steps b J⟩
  invFun := fun ⟨I, hI⟩ ↦ ⟨restrictStep steps b I, by
    rintro rfl hmem
    exact hI (I.lower ((last_le_embedInit_false_iff steps _).mpr le_rfl) hmem)⟩
  left_inv := fun ⟨J, _⟩ ↦ by
    ext u; simp only [restrictStep, liftStepWithout, SetLike.mem_coe, LowerSet.mem_mk]
    exact (embedInit_inj steps b).mem_set_image
  right_inv := fun ⟨I, hI⟩ ↦ by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      rcases lt_or_eq_of_le (show x.val ≤ steps.length + 1 by
          have := fenceVert_false_val_le x; simp at this; omega) with hlt | heq
      · exact ⟨⟨x.val, by simp; omega⟩, hx, by ext; rfl⟩
      · exact absurd (show FenceVert.last (steps ++ [b]) false ∈ I from by
          rwa [show FenceVert.last (steps ++ [b]) false = x from
            by ext; simp [FenceVert.last, heq]]) hI

private def stepWithEquiv (steps : List Bool) (b : Bool) :
    {J : LowerSet (FenceVert steps false) // b = true → FenceVert.last steps false ∈ J} ≃
      {I : LowerSet (FenceVert (steps ++ [b]) false) //
        FenceVert.last (steps ++ [b]) false ∈ I} where
  toFun := fun ⟨J, hJ⟩ ↦ ⟨liftStepWith steps b J hJ, Or.inl rfl⟩
  invFun := fun ⟨I, hI⟩ ↦ ⟨restrictStep steps b I, by
    rintro rfl; exact I.lower ((embedInit_le_last_true_iff steps _).mpr le_rfl) hI⟩
  left_inv := fun ⟨J, _⟩ ↦ by
    ext u; simp only [restrictStep, liftStepWith, SetLike.mem_coe, LowerSet.mem_mk]
    refine ⟨?_, fun hu ↦ Or.inr ⟨u, hu, rfl⟩⟩
    rintro (h | ⟨v, _, heq⟩)
    · exact False.elim (not_last_mem_image_embedInit steps b {u} ⟨u, rfl, h⟩)
    · rwa [← embedInit_inj steps b heq]
  right_inv := fun ⟨I, hI⟩ ↦ by
    ext x; constructor
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact hI
      · exact hu
    · intro hx
      rcases lt_or_eq_of_le (show x.val ≤ steps.length + 1 by
          have := fenceVert_false_val_le x; simp at this; omega) with hlt | heq
      · exact Or.inr ⟨⟨x.val, by simp; omega⟩, hx, by ext; rfl⟩
      · left; ext; simp [FenceVert.last, heq]

theorem fenceVec_append_singleton (steps : List Bool) (b : Bool) :
    fenceVec (steps ++ [b]) =
      if b then ((fenceVec steps).1 + (fenceVec steps).2, X * (fenceVec steps).2)
      else ((fenceVec steps).1, X * ((fenceVec steps).1 + (fenceVec steps).2)) := by
  have h0 : lowerSetGenFun (filterIdeals fun I : LowerSet (FenceVert (steps ++ [b]) false) ↦
        FenceVert.last (steps ++ [b]) false ∉ I) =
      lowerSetGenFun (filterIdeals fun J : LowerSet (FenceVert steps false) ↦
        b = false → FenceVert.last steps false ∉ J) := by
    refine (lowerSetGenFun_filterIdeals_equiv (stepWithoutEquiv steps b) 0
      fun ⟨J, _⟩ ↦ Nat.card_image_of_injective (embedInit_inj steps b) J).trans (by simp)
  have h1 : lowerSetGenFun (filterIdeals fun I : LowerSet (FenceVert (steps ++ [b]) false) ↦
        FenceVert.last (steps ++ [b]) false ∈ I) =
      X * lowerSetGenFun (filterIdeals fun J : LowerSet (FenceVert steps false) ↦
        b = true → FenceVert.last steps false ∈ J) := by
    refine (lowerSetGenFun_filterIdeals_equiv (stepWithEquiv steps b) 1
      fun ⟨J, hJ⟩ ↦ ?_).trans (by simp)
    change Nat.card (liftStepWith steps b J hJ : Set (FenceVert (steps ++ [b]) false)) =
      Nat.card (J : Set (FenceVert steps false)) + 1
    have hcoe : (liftStepWith steps b J hJ : Set (FenceVert (steps ++ [b]) false)) =
        insert (FenceVert.last (steps ++ [b]) false)
          (embedInit steps b '' (J : Set (FenceVert steps false))) := rfl
    rw [hcoe, natCard_insert_of_notMem (not_last_mem_image_embedInit steps b J),
      Nat.card_image_of_injective (embedInit_inj steps b) J]
  rw [fenceVec]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h0, h1, show filterIdeals (fun J : LowerSet (FenceVert steps false) ↦
        false = false → FenceVert.last steps false ∉ J) =
        filterIdeals (fun J ↦ FenceVert.last steps false ∉ J) by simp,
      show filterIdeals (fun J : LowerSet (FenceVert steps false) ↦
        false = true → FenceVert.last steps false ∈ J) = Finset.univ by
        simpa using filterIdeals_true,
      ← lowerIdealGenFun_def, lowerIdealGenFun_fenceVert_false, fenceVec]
  · simp only [↓reduceIte]
    rw [h0, h1, show filterIdeals (fun J : LowerSet (FenceVert steps false) ↦
        true = false → FenceVert.last steps false ∉ J) = Finset.univ by
        simpa using filterIdeals_true,
      show filterIdeals (fun J : LowerSet (FenceVert steps false) ↦
        true = true → FenceVert.last steps false ∈ J) =
        filterIdeals (fun J ↦ FenceVert.last steps false ∈ J) by simp,
      ← lowerIdealGenFun_def, lowerIdealGenFun_fenceVert_false, fenceVec]

theorem fenceVec_append (s₁ s₂ : List Bool) :
    ![(fenceVec (s₁ ++ s₂)).1, (fenceVec (s₁ ++ s₂)).2] =
      fenceMat s₂ *ᵥ ![(fenceVec s₁).1, (fenceVec s₁).2] := by
  induction s₂ using List.reverseRecOn with
  | nil => simp [fenceMat_nil]
  | append_singleton s₂ b ih =>
    rw [← List.append_assoc, fenceVec_append_singleton, fenceMat_append,
      show fenceMat [b] = stepMat b by simp [fenceMat], ← Matrix.mulVec_mulVec, ← ih]
    refine funext fun i ↦ ?_
    cases b <;> fin_cases i
    · simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2503_02122
