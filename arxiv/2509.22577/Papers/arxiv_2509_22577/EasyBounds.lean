module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   "Exponential anticoncentration of the permanent", arXiv:2509.22577,
   https://arxiv.org/abs/2509.22577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22577.MatrixEnsemble
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Choose.Basic

/-!
# Minor Events, Easy Anticoncentration Bound, Markov Bound, and Bipartite Pruning

Row splitting (`splitMatEquiv`, `joinRows`, `joinMatEquiv`), good minor events `eventGoodZ`,
single-row/averaged easy bounds (`lem:easy-bound`), `prop:easy` (`1 ≤ n`) and `n = 0`
counterexample, Markov minor-count bound (`lem:markov`), and `lem:set-family-new`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_22577

/-! ### 1. Row-Splitting Measure Equivalence and Minor Events `eventGoodZ` -/

section RowSplit

/-- Reassemble a random matrix from its first `n - s` rows `top`, its `(n - s)`-th row `mid`,
and its trailing `s - 1` rows `bot`. -/
def joinRows {n T : ℕ} (s : ℕ)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) : Fin n → Fin (n + T) → ℝ :=
  fun r ↦ if hr1 : r.1 < n - s then top ⟨r.1, hr1⟩
    else if hr2 : r.1 = n - s then mid else bot ⟨r.1 - (n - s + 1), by omega⟩

/-- Definitional unfolding of `joinRows`. -/
theorem joinRows_def {n T : ℕ} (s : ℕ)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) :
    joinRows s top mid bot = fun r ↦ if hr1 : r.1 < n - s then top ⟨r.1, hr1⟩
      else if hr2 : r.1 = n - s then mid else bot ⟨r.1 - (n - s + 1), by omega⟩ := by rfl

/-- Evaluating `joinRows` on `i : Fin (n - s)` yields `top i`. -/
@[simp] theorem joinRows_top {n T : ℕ} (s : ℕ)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) (i : Fin (n - s)) (h : i.1 < n) :
    joinRows s top mid bot ⟨i.1, h⟩ = top i := by simp [joinRows, i.isLt]

/-- Evaluating `joinRows` at row `n - s` yields `mid`. -/
@[simp] theorem joinRows_mid {n T : ℕ} (s : ℕ)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) (h : n - s < n) :
    joinRows s top mid bot ⟨n - s, h⟩ = mid := by simp [joinRows]

/-- Evaluating `joinRows` at `n - s + 1 + k` yields `bot k`. -/
@[simp] theorem joinRows_bot {n T : ℕ} (s : ℕ)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) (k : Fin (s - 1)) (h : n - s + 1 + k.1 < n) :
    joinRows s top mid bot ⟨n - s + 1 + k.1, h⟩ = bot k := by
  simp only [joinRows, show ¬ n - s + 1 + k.1 < n - s by omega,
    show n - s + 1 + k.1 ≠ n - s by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega

/-- Rows strictly above `n - s` in `joinRows` match `top`. -/
theorem joinRows_rows_lt {n T : ℕ} {s : ℕ}
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) {r : Fin n} (hr : r.1 < n - s) :
    joinRows s top mid bot r = top ⟨r.1, hr⟩ := by simp [joinRows, hr]

/-- Updating the middle row of `joinRows` replaces `mid` directly. -/
theorem update_joinRows_mid {n T : ℕ} {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (mid mid' : Fin (n + T) → ℝ)
    (bot : Fin (s - 1) → Fin (n + T) → ℝ) :
    Function.update (joinRows s top mid bot) ⟨n - s, by omega⟩ mid' =
      joinRows s top mid' bot := by
  ext r c; by_cases hr : r = ⟨n - s, by omega⟩; · simp [hr]
  rw [Function.update_of_ne hr]
  by_cases h1 : r.1 < n - s <;> simp [joinRows, h1, mt Fin.ext hr]

/-- Measurable equivalence splitting an `n`-row matrix at row `n - s` into `(top, mid, bot)`. -/
def splitMatEquiv {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    (Fin n → Fin (n + T) → ℝ) ≃ᵐ ((Fin (n - s) → Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) ×
      (Fin (s - 1) → Fin (n + T) → ℝ)) where
  toFun Arand := (fun i : Fin (n - s) ↦ Arand ⟨i.1, by omega⟩, Arand ⟨n - s, by omega⟩,
    fun k : Fin (s - 1) ↦ Arand ⟨n - s + 1 + k.1, by omega⟩)
  invFun x := joinRows s x.1 x.2.1 x.2.2
  left_inv A := by ext r c; dsimp only; rw [joinRows_def]; dsimp only; split_ifs with h1 h2 <;>
    [rfl; exact congrFun (congrArg A (Fin.ext h2.symm)) c;
      exact congrFun (congrArg A (Fin.ext (by dsimp; omega))) c]
  right_inv := by rintro ⟨top, mid, bot⟩; ext <;> simp
  measurable_toFun := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  measurable_invFun := Measurable.of_eval fun r ↦ by
    change Measurable fun x : _ × _ × _ ↦ joinRows s x.1 x.2.1 x.2.2 r
    simp only [joinRows_def]; split_ifs <;> [exact (measurable_pi_apply _).comp measurable_fst;
      exact measurable_fst.comp measurable_snd;
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)]

/-- Applying `splitMatEquiv` extracts `(top, mid, bot)`. -/
@[simp] theorem splitMatEquiv_apply {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (Arand : Fin n → Fin (n + T) → ℝ) :
    splitMatEquiv s hs hsn Arand =
      (fun i : Fin (n - s) ↦ Arand ⟨i.1, by omega⟩, Arand ⟨n - s, by omega⟩,
        fun k : Fin (s - 1) ↦ Arand ⟨n - s + 1 + k.1, by omega⟩) := by rfl

/-- Applying `(splitMatEquiv s hs hsn).symm` reassembles `(top, mid, bot)` via `joinRows`. -/
@[simp] theorem splitMatEquiv_symm_apply {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (x : (Fin (n - s) → Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) ×
      (Fin (s - 1) → Fin (n + T) → ℝ)) :
    (splitMatEquiv s hs hsn).symm x = joinRows s x.1 x.2.1 x.2.2 := by rfl

/-- Inverse measurable equivalence reassembling `(top, mid, bot)` into an `n`-row matrix. -/
def joinMatEquiv {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    ((Fin (n - s) → Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) ×
      (Fin (s - 1) → Fin (n + T) → ℝ)) ≃ᵐ (Fin n → Fin (n + T) → ℝ) :=
  (splitMatEquiv s hs hsn).symm

/-- Definitional unfolding of `joinMatEquiv`. -/
theorem joinMatEquiv_def {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    joinMatEquiv (n := n) (T := T) s hs hsn = (splitMatEquiv s hs hsn).symm := by rfl

/-- Applying `joinMatEquiv` evaluates via `joinRows`. -/
@[simp] theorem joinMatEquiv_apply {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (x : (Fin (n - s) → Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) ×
      (Fin (s - 1) → Fin (n + T) → ℝ)) :
    joinMatEquiv (n := n) (T := T) s hs hsn x = joinRows s x.1 x.2.1 x.2.2 := by rfl

/-- Pushing `matLaw μ` forward along `splitMatEquiv` factors it as the product measure on
`(top, mid, bot)`. -/
theorem map_splitMatEquiv_matLaw {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (μ : Fin n → Fin (n + T) → Measure ℝ) (hprob : ∀ i j, IsProbabilityMeasure (μ i j)) :
    (matLaw μ).map (splitMatEquiv s hs hsn) =
      (Measure.pi fun i : Fin (n - s) ↦ Measure.pi fun j ↦ μ ⟨i.1, by omega⟩ j).prod
        ((Measure.pi fun j ↦ μ ⟨n - s, by omega⟩ j).prod
          (Measure.pi fun k : Fin (s - 1) ↦
            Measure.pi fun j ↦ μ ⟨n - s + 1 + k.1, by omega⟩ j)) := by
  have := isProbabilityMeasure_matLaw_of_forall hprob
  let Ptop := Measure.pi fun i : Fin (n - s) ↦ Measure.pi fun j ↦ μ ⟨i.1, by omega⟩ j
  let Pmid := Measure.pi fun j ↦ μ ⟨n - s, by omega⟩ j
  let Pbot :=
    Measure.pi fun k : Fin (s - 1) ↦ Measure.pi fun j ↦ μ ⟨n - s + 1 + k.1, by omega⟩ j
  let eIdx : Fin (n - s) ⊕ Unit ⊕ Fin (s - 1) ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (Sum.elim (fun _ ↦ ⟨n - s, by omega⟩)
        fun k ↦ ⟨n - s + 1 + k.1, by omega⟩)
      invFun r := if h1 : r.1 < n - s then .inl ⟨r.1, h1⟩ else if _ : r.1 = n - s then
        .inr (.inl ()) else .inr (.inr ⟨r.1 - (n - s + 1), by omega⟩)
      left_inv := by rintro (i | _ | k) <;> dsimp <;> split_ifs <;> first | (simp; done) | omega
      right_inv r := by dsimp; split_ifs with h1 h2 <;>
        [rfl; exact Fin.ext h2.symm; exact Fin.ext (by dsimp; omega)] }
  have hsymm : (Ptop.prod (Pmid.prod Pbot)).map (splitMatEquiv s hs hsn).symm = matLaw μ := by
    rw [matLaw_def]; refine (Measure.pi_eq fun S _ ↦ ?_).symm; rw [MeasurableEquiv.map_apply,
      show (splitMatEquiv s hs hsn).symm ⁻¹' (Set.univ.pi S) =
        (Set.univ.pi fun i : Fin (n - s) ↦ S ⟨i.1, by omega⟩) ×ˢ (S ⟨n - s, by omega⟩ ×ˢ
          Set.univ.pi fun k : Fin (s - 1) ↦ S ⟨n - s + 1 + k.1, by omega⟩) from by
        ext ⟨t, m, b⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, splitMatEquiv_symm_apply]
        refine ⟨fun h ↦ ⟨fun i ↦ by have hi := h ⟨i.1, by omega⟩; rwa [joinRows_top] at hi,
          by have hm := h ⟨n - s, by omega⟩; rwa [joinRows_mid] at hm,
          fun k ↦ by have hk := h ⟨n - s + 1 + k.1, by omega⟩; rwa [joinRows_bot] at hk⟩, ?_⟩
        rintro ⟨ht, hm, hb⟩ r
        obtain ⟨i | _ | k, rfl⟩ := eIdx.surjective r <;> simp [eIdx, ht, hm, hb],
      Measure.prod_prod, Measure.prod_prod]; simp only [Ptop, Pmid, Pbot, Measure.pi_pi]
    rw [← Fintype.prod_equiv eIdx _ (fun r ↦ (Measure.pi fun j ↦ μ r j) (S r)) fun _ ↦ rfl]
    simp [Fintype.prod_sum_type, eIdx]
  rw [← hsymm, Measure.map_map (splitMatEquiv s hs hsn).measurable
    (splitMatEquiv s hs hsn).symm.measurable]; simp; rfl

/-- `minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I` depends only on
rows `< n - I.card`. -/
theorem minorMat_colSubset_eq_of_rows_lt {n T : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) {Arand₁ Arand₂ : Fin n → Fin (n + T) → ℝ}
    {I : Finset (Fin n)} (h : ∀ r : Fin n, r.1 < n - I.card → Arand₁ r = Arand₂ r) :
    minorMat_colSubset (concatMat Afix (Matrix.of Arand₁)) I =
      minorMat_colSubset (concatMat Afix (Matrix.of Arand₂)) I := by
  rw [minorMat_colSubset_def, minorMat_colSubset_def]
  refine minorMat_eq_of_rows_lt fun r c hr ↦ ?_
  rw [Finset.card_map] at hr; rw [concatMat_def, concatMat_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> [rfl; exact congr_fun (h ⟨r.1 - T, by omega⟩ (by dsimp; omega)) c]

/-- `minorMat_colSubset` of `joinRows top mid bot` ignores `bot` when `s - 1 ≤ I.card`. -/
theorem minorMat_colSubset_joinRows_ge_sub_one {n T : ℕ} {s : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    (mid : Fin (n + T) → ℝ) (bot₁ bot₂ : Fin (s - 1) → Fin (n + T) → ℝ)
    {I : Finset (Fin n)} (hI : s - 1 ≤ I.card) :
    minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top mid bot₁))) I =
      minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top mid bot₂))) I :=
  minorMat_colSubset_eq_of_rows_lt Afix fun r hr ↦ by
    by_cases h1 : r.1 < n - s <;> [rw [joinRows_rows_lt _ _ _ h1, joinRows_rows_lt _ _ _ h1];
      simp [show r = ⟨n - s, by omega⟩ from Fin.ext (by dsimp; omega)]]

/-- `minorMat_colSubset` of `joinRows top mid bot` ignores `mid` and `bot` when `s ≤ I.card`. -/
theorem minorMat_colSubset_joinRows_ge {n T : ℕ} {s : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    (mid₁ mid₂ : Fin (n + T) → ℝ) (bot₁ bot₂ : Fin (s - 1) → Fin (n + T) → ℝ)
    {I : Finset (Fin n)} (hI : s ≤ I.card) :
    minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top mid₁ bot₁))) I =
      minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top mid₂ bot₂))) I :=
  minorMat_colSubset_eq_of_rows_lt Afix fun r hr ↦ by
    rw [joinRows_rows_lt top mid₁ bot₁ (by omega), joinRows_rows_lt top mid₂ bot₂ (by omega)]

/-- Continuity of `(minorMat_colSubset (concatMat Afix (Matrix.of ·)) I).permanent`. -/
theorem continuous_minorMat_colSubset_permanent {n T : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (I : Finset (Fin n)) :
    Continuous (fun Arand : Fin n → Fin (n + T) → ℝ ↦
      (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent) := by
  simp only [Matrix.permanent]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
  simp only [minorMat_colSubset_def, minorMat_apply, concatMat_def, Matrix.of_apply]
  split_ifs <;> [exact continuous_const; exact (continuous_apply _).comp (continuous_apply _)]

/-- Measurability of `(minorMat_colSubset (concatMat Afix (Matrix.of ·)) I).permanent`. -/
theorem measurable_minorMat_colSubset_permanent {n T : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (I : Finset (Fin n)) :
    Measurable (fun Arand : Fin n → Fin (n + T) → ℝ ↦
      (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent) :=
  (continuous_minorMat_colSubset_permanent Afix I).measurable

/-- Event `\mathcal{E}_z(s, α)` that `> α * n.choose s` size-`s` minors satisfy `≠ z`. -/
def eventGoodZ {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (z : ℝ) (s : ℕ) (α : ℝ) :
    Set (Fin n → Fin (n + T) → ℝ) :=
  {Arand | α * (n.choose s : ℝ) <
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun I ↦
      (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent ≠ z).card}

/-- Definitional unfolding of `eventGoodZ`. -/
theorem eventGoodZ_def {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (z : ℝ) (s : ℕ) (α : ℝ) :
    eventGoodZ Afix z s α = {Arand | α * (n.choose s : ℝ) <
      (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun I ↦
        (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent ≠ z).card} := by rfl

/-- Membership characterization for `eventGoodZ`. -/
@[simp] theorem mem_eventGoodZ_iff {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (z : ℝ) (s : ℕ) (α : ℝ) (Arand : Fin n → Fin (n + T) → ℝ) :
    Arand ∈ eventGoodZ Afix z s α ↔ α * (n.choose s : ℝ) <
      (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun I ↦
        (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent ≠ z).card := by rfl

/-- `eventGoodZ Afix z s α` is measurable. -/
theorem measurableSet_eventGoodZ {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (z : ℝ) (s : ℕ) (α : ℝ) : MeasurableSet (eventGoodZ Afix z s α) := by
  refine measurableSet_lt measurable_const ?_
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_sum _ fun I _ ↦ Measurable.ite
    (measurable_minorMat_colSubset_permanent Afix I (measurableSet_singleton z)).compl
    measurable_const measurable_const

/-- `eventGoodZ Afix z 0 0` holds iff `(concatMat Afix (Matrix.of Arand)).permanent ≠ z`. -/
theorem eventGoodZ_zero_zero_iff {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (z : ℝ) (Arand : Fin n → Fin (n + T) → ℝ) :
    Arand ∈ eventGoodZ Afix z 0 0 ↔ (concatMat Afix (Matrix.of Arand)).permanent ≠ z := by
  rw [mem_eventGoodZ_iff, zero_mul, Nat.cast_pos, Finset.card_pos, Finset.powersetCard_zero,
    Finset.filter_singleton]
  split_ifs with h <;> rw [minorMat_colSubset_empty_permanent] at h <;> simp [h]

/-- When `hasTrailingNonzeroPerm Afix`, `eventGoodZ Afix 0 n 0` holds deterministically. -/
theorem eventGoodZ_top_eq_univ {n T : ℕ} {Afix : Matrix (Fin T) (Fin (n + T)) ℝ}
    (hA : hasTrailingNonzeroPerm Afix) : eventGoodZ Afix 0 n 0 = Set.univ := by
  ext Arand; simp only [mem_eventGoodZ_iff, zero_mul, Nat.cast_pos, Finset.card_pos, mem_univ,
    iff_true]
  refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
  rw [minorMat_colSubset_univ_permanent]; exact (hasTrailingNonzeroPerm_iff Afix).mp hA

/-- `eventGoodZ Afix z s α` is antitone in `α`. -/
theorem eventGoodZ_mono_alpha {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (z : ℝ) (s : ℕ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    eventGoodZ Afix z s α₂ ⊆ eventGoodZ Afix z s α₁ := fun _ hArand ↦
  (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans_lt hArand

/-- `eventGoodZ Afix z s α` depends only on rows `< n - s`. -/
theorem eventGoodZ_indep_of_ge {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (z : ℝ) (s : ℕ) (α : ℝ) {Arand₁ Arand₂ : Fin n → Fin (n + T) → ℝ}
    (h : ∀ r : Fin n, r.1 < n - s → Arand₁ r = Arand₂ r) :
    Arand₁ ∈ eventGoodZ Afix z s α ↔ Arand₂ ∈ eventGoodZ Afix z s α := by
  simp only [mem_eventGoodZ_iff]; rw [Finset.filter_congr (s := (Finset.univ : Finset
    (Fin n)).powersetCard s) fun I hI ↦ by rw [minorMat_colSubset_eq_of_rows_lt Afix
      fun r hr ↦ h r ((Finset.mem_powersetCard.mp hI).2 ▸ hr)]]

end RowSplit

/-! ### 2. Single-Row and Averaged Easy Bound (`lem:easy-bound`) -/

section EasyBound

private lemma minorMat_colSubset_erase_expansion {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (Arand₀ : Fin n → Fin (n + T) → ℝ)
    {I : Finset (Fin n)} (hI : I ∈ (Finset.univ : Finset (Fin n)).powersetCard s)
    {i : Fin n} (hi : i ∈ I) (ξ : Fin (n + T) → ℝ) :
    (minorMat_colSubset (concatMat Afix
      (Matrix.of (Function.update Arand₀ ⟨n - s, by omega⟩ ξ))) (I.erase i)).permanent =
      ξ (Fin.castAddEmb T i) *
        (minorMat_colSubset (concatMat Afix (Matrix.of Arand₀)) I).permanent +
      ∑ col ∈ Finset.univ \ (I.map (Fin.castAddEmb T)),
        ξ col * (minorMat (concatMat Afix (Matrix.of Arand₀))
          (insert col ((I.erase i).map (Fin.castAddEmb T)))).permanent := by
  let row : Fin n := ⟨n - s, by omega⟩; let A₀ := concatMat Afix (Matrix.of Arand₀)
  let Aξ := concatMat Afix (Matrix.of (Function.update Arand₀ row ξ))
  let J := (I.erase i).map (Fin.castAddEmb T)
  have hIc : (I.erase i).card = s - 1 := by
    rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hI).2]
  have hsum : ∑ col ∈ Finset.univ \ J, Aξ ⟨T + (n - (I.erase i).card - 1), by omega⟩ col *
        (minorMat Aξ (insert col J)).permanent =
      ∑ col ∈ Finset.univ \ J, ξ col * (minorMat A₀ (insert col J)).permanent :=
    Finset.sum_congr rfl fun col hcol ↦ by
      congr 1
      · rw [show (⟨T + (n - (I.erase i).card - 1), by omega⟩ : Fin (n + T)) =
          ⟨T + row.1, by omega⟩ from Fin.ext (by dsimp [row]; omega)]
        exact (concatMat_randRow Afix (Matrix.of _) row col).trans (by simp)
      · refine congrArg Matrix.permanent (minorMat_eq_of_rows_lt fun r c hr ↦ ?_)
        have hr' : r.1 < n + T - s := by rw [Finset.card_insert_of_notMem
          (Finset.mem_sdiff.mp hcol).2, Finset.card_map, hIc] at hr; omega
        simp only [Aξ, A₀, concatMat_def, Matrix.of_apply]; split_ifs with hT; · rfl
        exact congr_fun (Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [row]; omega) :
          (⟨r.1 - T, by omega⟩ : Fin n) ≠ row) ξ Arand₀) c
  rw [minorMat_colSubset_expansion Aξ (by omega), hsum, ← Finset.add_sum_erase _ _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ (Finset.mem_map.mp hm).elim fun j hj ↦
      (Finset.mem_erase.mp hj.1).1 ((Fin.castAddEmb T).injective hj.2)⟩)]
  congr 1 <;> [rw [← Finset.map_insert, Finset.insert_erase hi, ← minorMat_colSubset_def];
    rw [← Finset.sdiff_insert, ← Finset.map_insert, Finset.insert_erase hi]]

/-- Single-row easy bound (`lem:easy-bound`, `main.tex:517-540`): if rows `< n - s` satisfy
`eventGoodZ Afix 0 s 0`, row `n - s` fails `eventGoodZ Afix z (s - 1) 0` with prob `≤ p ^ s`. -/
theorem easy_bound_row {p : ℝ} {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (z : ℝ)
    {Arand₀ : Fin n → Fin (n + T) → ℝ} (hArand : Arand₀ ∈ eventGoodZ Afix 0 s 0)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ) :
    (Measure.pi fun j ↦ μ ⟨n - s, by omega⟩ j).real
      {ξ | Function.update Arand₀ ⟨n - s, by omega⟩ ξ ∉ eventGoodZ Afix z (s - 1) 0} ≤
      p ^ s := by
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ
  have hp₀ : 0 ≤ p := (ProbabilityTheory.levyConc_nonneg id
    (μ ⟨0, by omega⟩ ⟨0, by omega⟩) 0).trans (hvalid.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  rw [mem_eventGoodZ_iff, zero_mul, Nat.cast_pos, Finset.card_pos] at hArand
  rcases hArand with ⟨I, hI_filt⟩; rcases Finset.mem_filter.mp hI_filt with ⟨hI_mem, hc_ne⟩
  have hI_card : I.card = s := (Finset.mem_powersetCard.mp hI_mem).2
  let A₀ := concatMat Afix (Matrix.of Arand₀); let c := (minorMat_colSubset A₀ I).permanent
  let S := I.map (Fin.castAddEmb T); let ν := fun j ↦ μ ⟨n - s, by omega⟩ j
  have (j : Fin (n + T)) : IsProbabilityMeasure (ν j) := hvalid.1 ⟨n - s, by omega⟩ j
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + T) ↦ ℝ) (fun j ↦ j ∈ S)
  let E : Set (Fin (n + T) → ℝ) :=
    {ξ | Function.update Arand₀ ⟨n - s, by omega⟩ ξ ∉ eventGoodZ Afix z (s - 1) 0}
  let idxOf (j : {j : Fin (n + T) // j ∈ S}) : Fin n :=
    ⟨j.1.1, by rcases Finset.mem_map.mp j.2 with ⟨i, _, hi⟩; rw [← hi]; simp⟩
  have hidx_mem (j : {j : Fin (n + T) // j ∈ S}) : idxOf j ∈ I := by
    rcases Finset.mem_map.mp j.2 with ⟨i, hi, hij⟩
    exact (Fin.ext (by simp [idxOf, ← hij]) : idxOf j = i) ▸ hi
  let target (ξ_out : {j : Fin (n + T) // j ∉ S} → ℝ) (j : {j : Fin (n + T) // j ∈ S}) : ℝ :=
    (z - ∑ col ∈ Finset.univ \ S, (if h : col ∈ S then 0 else ξ_out ⟨col, h⟩) *
      (minorMat A₀ (insert col ((I.erase (idxOf j)).map (Fin.castAddEmb T)))).permanent) / c
  have hsec_le (ξ_out : {j : Fin (n + T) // j ∉ S} → ℝ) :
      (Measure.pi fun j : {j : Fin (n + T) // j ∈ S} ↦ ν j.1)
        ((fun ξ_in ↦ (ξ_in, ξ_out)) ⁻¹' (e.symm ⁻¹' E)) ≤ ENNReal.ofReal (p ^ s) := by
    have hsub : (fun ξ_in ↦ (ξ_in, ξ_out)) ⁻¹' (e.symm ⁻¹' E) ⊆
        Set.univ.pi fun j ↦ {target ξ_out j} := fun ξ_in hξ j _ ↦ by
      simp only [E, mem_preimage, mem_ofPred_eq, mem_eventGoodZ_iff, zero_mul, Nat.cast_pos,
        Finset.card_pos, Finset.Nonempty, not_exists] at hξ
      have hperm : (minorMat_colSubset (concatMat Afix (Matrix.of (Function.update Arand₀
          ⟨n - s, by omega⟩ (e.symm (ξ_in, ξ_out))))) (I.erase (idxOf j))).permanent = z :=
        by_contra fun hne ↦ hξ _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (hidx_mem j), hI_card]⟩, hne⟩)
      have hexp := minorMat_colSubset_erase_expansion hs hsn Afix Arand₀ hI_mem (hidx_mem j)
        (e.symm (ξ_in, ξ_out))
      rw [hperm, show Fin.castAddEmb T (idxOf j) = j.1 from Fin.ext rfl,
        show e.symm (ξ_in, ξ_out) j.1 = ξ_in j by simp [e, j.2],
        Finset.sum_congr rfl fun col hc ↦ by
          have hcs : col ∉ S := (Finset.mem_sdiff.mp hc).2
          rw [show e.symm (ξ_in, ξ_out) col = if h : col ∈ S then 0 else ξ_out ⟨col, h⟩ by
            simp [e, hcs]]] at hexp; exact eq_div_of_mul_eq hc_ne (by linarith)
    refine (measure_mono hsub).trans ?_; rw [Measure.pi_pi]
    refine (Finset.prod_le_prod fun j _ ↦ ?_).trans_eq (by rw [Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_map, hI_card, ← ENNReal.ofReal_pow hp₀])
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν j.1) _), ← measureReal_def,
      show {target ξ_out j} = {x : ℝ | |id x - target ξ_out j| ≤ 0} by ext; simp [sub_eq_zero]]
    exact ENNReal.ofReal_le_ofReal ((ProbabilityTheory.measureReal_abs_sub_le_levyConc
      id (ν j.1) 0 (target ξ_out j)).trans (hvalid.2 ⟨n - s, by omega⟩ j.1))
  have hE_meas : MeasurableSet (e.symm ⁻¹' E) := ((measurableSet_eventGoodZ Afix z (s - 1)
    0).compl.preimage (Measurable.of_eval fun r ↦ by by_cases hr : r = ⟨n - s, by omega⟩ <;>
      simp [hr, measurable_id', measurable_const])).preimage e.symm.measurable
  rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg hp₀ s) ?_
  rw [show Measure.pi ν E = ((Measure.pi ν).map e) (e.symm ⁻¹' E) from by
      rw [MeasurableEquiv.map_apply]; congr 1; ext ξ; simp,
    (MeasureTheory.measurePreserving_piEquivPiSubtypeProd ν (fun j ↦ j ∈ S)).map_eq,
    Measure.prod_apply_symm hE_meas,
    Subsingleton.elim (Subtype.fintype fun j ↦ j ∈ S) (Finset.Subtype.fintype S)]
  exact (lintegral_mono hsec_le).trans_eq (by simp)

/-- Averaged `lem:easy-bound` for `G ⊆ eventGoodZ Afix 0 s 0` depending only on rows `< n - s`:
`(matLaw μ).real ((eventGoodZ Afix z (s - 1) 0)ᶜ ∩ G) ≤ p ^ s * (matLaw μ).real G`. -/
theorem easy_bound_inter {p : ℝ} {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (z : ℝ)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    {G : Set (Fin n → Fin (n + T) → ℝ)} (hGm : MeasurableSet G)
    (hG_sub : G ⊆ eventGoodZ Afix 0 s 0)
    (hG_indep : ∀ Arand₁ Arand₂ : Fin n → Fin (n + T) → ℝ,
      (∀ r : Fin n, r.1 < n - s → Arand₁ r = Arand₂ r) → (Arand₁ ∈ G ↔ Arand₂ ∈ G)) :
    (matLaw μ).real ((eventGoodZ Afix z (s - 1) 0)ᶜ ∩ G) ≤ p ^ s * (matLaw μ).real G := by
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ; have (r : Fin n) (j) := hvalid.1 r j
  have hp₀ : 0 ≤ p := (ProbabilityTheory.levyConc_nonneg id
    (μ ⟨0, by omega⟩ ⟨0, by omega⟩) 0).trans (hvalid.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  let Gtop : Set (Fin (n - s) → Fin (n + T) → ℝ) := {top | joinRows s top 0 0 ∈ G}
  let E : Set (Fin n → Fin (n + T) → ℝ) := (eventGoodZ Afix z (s - 1) 0)ᶜ ∩ G
  have hG_mem (t m b) : joinRows s t m b ∈ G ↔ t ∈ Gtop := hG_indep _ _ fun r hr ↦ by
    rw [joinRows_rows_lt t m b hr, joinRows_rows_lt _ 0 0 hr]
  have hmap_pre (S : Set (Fin n → Fin (n + T) → ℝ)) : (matLaw μ) S = ((matLaw μ).map
      (splitMatEquiv s hs hsn)) ((splitMatEquiv s hs hsn).symm ⁻¹' S) := by
    rw [MeasurableEquiv.map_apply]; congr 1; ext x
    simp only [mem_preimage, MeasurableEquiv.symm_apply_apply]
  have hsec_le (top : Fin (n - s) → Fin (n + T) → ℝ) :
      ((Measure.pi fun j ↦ μ ⟨n - s, by omega⟩ j).prod (Measure.pi fun k : Fin (s - 1) ↦
        Measure.pi fun j ↦ μ ⟨n - s + 1 + k.1, by omega⟩ j))
        (Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E)) ≤
        Gtop.indicator (fun _ ↦ ENNReal.ofReal (p ^ s)) top := by
    by_cases htop : top ∈ Gtop
    · rw [Set.indicator_of_mem htop, show Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E) =
          {ξ | Function.update (joinRows s top 0 0) ⟨n - s, by omega⟩ ξ ∉
            eventGoodZ Afix z (s - 1) 0} ×ˢ Set.univ from by
          ext ⟨mid, bot⟩; simp only [mem_preimage, splitMatEquiv_symm_apply, E, mem_inter_iff,
            mem_compl_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
          have hupd : joinRows s top mid bot ∈ eventGoodZ Afix z (s - 1) 0 ↔
              Function.update (joinRows s top 0 0) ⟨n - s, by omega⟩ mid ∈
                eventGoodZ Afix z (s - 1) 0 := update_joinRows_mid hs hsn top 0 mid 0 ▸
            eventGoodZ_indep_of_ge Afix z (s - 1) 0 fun r hr ↦ by
              by_cases h1 : r.1 < n - s <;>
                [rw [joinRows_rows_lt _ _ _ h1, joinRows_rows_lt _ _ _ h1];
                  simp [show r = ⟨n - s, by omega⟩ from Fin.ext (by dsimp; omega)]]
          exact ⟨fun ⟨hn, _⟩ ↦ hupd.not.mp hn, fun hn ↦ ⟨hupd.not.mpr hn,
            (hG_mem top _ _).mpr htop⟩⟩,
        Measure.prod_prod, measure_univ, mul_one, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (easy_bound_row hs hsn z (hG_sub htop) hμ)
    · rw [Set.indicator_of_notMem htop,
        show Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E) = ∅ from by
          ext ⟨m, b⟩; simp only [mem_preimage, splitMatEquiv_symm_apply, E, mem_inter_iff,
            mem_empty_iff_false, iff_false, not_and]
          exact fun _ hG_in ↦ htop ((hG_mem top m b).mp hG_in), measure_empty]
  have hGtop_m : MeasurableSet Gtop := hGm.preimage ((splitMatEquiv s hs hsn).symm.measurable.comp
    (measurable_id.prodMk (measurable_const (a := ((0 : Fin (n + T) → ℝ),
      (0 : Fin (s - 1) → Fin (n + T) → ℝ))))))
  have := isProbabilityMeasure_matLaw hμ
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (pow_nonneg hp₀ s),
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
  rw [hmap_pre E, hmap_pre G, map_splitMatEquiv_matLaw s hs hsn μ hvalid.1,
    Measure.prod_apply (((measurableSet_eventGoodZ Afix z (s - 1) 0).compl.inter hGm).preimage
      (splitMatEquiv s hs hsn).symm.measurable),
    show (splitMatEquiv s hs hsn).symm ⁻¹' G = Gtop ×ˢ Set.univ from by
      ext ⟨t, m, b⟩; exact (hG_mem t m b).trans (by simp),
    Measure.prod_prod, measure_univ, mul_one]
  exact (lintegral_mono hsec_le).trans_eq (by simp [hGtop_m])

/-- Complementary form of `easy_bound_inter`:
`(1 - p ^ s) * (matLaw μ).real G ≤ (matLaw μ).real (eventGoodZ Afix z (s - 1) 0 ∩ G)`. -/
theorem easy_bound_inter_good {p : ℝ} {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (z : ℝ)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    {G : Set (Fin n → Fin (n + T) → ℝ)} (hGm : MeasurableSet G)
    (hG_sub : G ⊆ eventGoodZ Afix 0 s 0)
    (hG_indep : ∀ Arand₁ Arand₂ : Fin n → Fin (n + T) → ℝ,
      (∀ r : Fin n, r.1 < n - s → Arand₁ r = Arand₂ r) → (Arand₁ ∈ G ↔ Arand₂ ∈ G)) :
    (1 - p ^ s) * (matLaw μ).real G ≤ (matLaw μ).real (eventGoodZ Afix z (s - 1) 0 ∩ G) := by
  have := isProbabilityMeasure_matLaw hμ
  have hcompl := easy_bound_inter hs hsn z hμ hGm hG_sub hG_indep
  have hadd := measureReal_inter_add_sdiff (μ := matLaw μ) (s := G)
    (measurableSet_eventGoodZ Afix z (s - 1) 0)
  rw [Set.inter_comm G (eventGoodZ Afix z (s - 1) 0), Set.sdiff_eq_compl_inter] at hadd; linarith

end EasyBound

/-! ### 3. Base Anticoncentration Bound (`prop:easy`) and `n = 0` Counterexample -/

section PropEasy

/-- Base anticoncentration bound (`prop:easy`) for `1 ≤ n`:
`permMaxConc p n ≤ 1 - ∏ s ∈ Finset.range n, (1 - p ^ (s + 1))`. -/
theorem prop_easy {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    permMaxConc p n ≤ 1 - ∏ s ∈ Finset.range n, (1 - p ^ (s + 1)) := by
  have hb : 0 ≤ 1 - ∏ s ∈ Finset.range n, (1 - p ^ (s + 1)) := sub_nonneg.mpr <|
    Finset.prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le))
      fun _ _ ↦ sub_le_self 1 (pow_nonneg hp₀.le _)
  refine permMaxConc_le_of_forall_trailing hb fun T Afix μ hA hμ ↦ ?_
  have := isProbabilityMeasure_matLaw hμ
  refine ProbabilityTheory.levyConc_le_of_forall fun z ↦ ?_
  let goodTail (k : ℕ) := ⋂ j ∈ Finset.Icc k n, eventGoodZ Afix 0 j 0
  have hgood_meas (k : ℕ) : MeasurableSet (goodTail k) :=
    Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_eventGoodZ Afix 0 j 0
  have hgood_indep (k : ℕ) (A₁ A₂ : Fin n → Fin (n + T) → ℝ)
      (h : ∀ r : Fin n, r.1 < n - k → A₁ r = A₂ r) : A₁ ∈ goodTail k ↔ A₂ ∈ goodTail k := by
    simp only [goodTail, mem_iInter]; exact forall₂_congr fun j hj ↦ eventGoodZ_indep_of_ge
      Afix 0 j 0 fun r hr ↦ h r (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hstep (m : ℕ) (hm : m < n) :
      ∏ k ∈ Finset.range m, (1 - p ^ (n - k)) ≤ (matLaw μ).real (goodTail (n - m)) := by
    induction m with
    | zero =>
      rw [Finset.prod_range_zero, show goodTail (n - 0) = Set.univ from by
        ext x; simp only [goodTail, Nat.sub_zero, mem_iInter, Finset.mem_Icc, mem_univ, iff_true]
        intro j hj; rw [show j = n by omega, eventGoodZ_top_eq_univ hA]; trivial, probReal_univ]
    | succ m ih =>
      have ih' := ih (Nat.lt_of_succ_lt hm); let s : ℕ := n - m
      have hbound := easy_bound_inter_good (by omega : 1 ≤ s) (Nat.sub_le n m) 0 hμ
        (hgood_meas s) (fun x hx ↦ mem_iInter₂.mp hx s (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
        (hgood_indep s)
      rw [show eventGoodZ Afix 0 (s - 1) 0 ∩ goodTail s = goodTail (s - 1) from by
        ext x; simp only [goodTail, mem_inter_iff, mem_iInter, Finset.mem_Icc]
        exact ⟨fun ⟨h0, hs⟩ j ⟨hj1, hj2⟩ ↦ (eq_or_lt_of_le hj1).elim (· ▸ h0)
          fun h ↦ hs j ⟨by omega, hj2⟩, fun h ↦ ⟨h (s - 1) ⟨le_rfl, by omega⟩,
          fun j ⟨hj1, hj2⟩ ↦ h j ⟨by omega, hj2⟩⟩⟩] at hbound
      rw [Finset.prod_range_succ, mul_comm, show n - (m + 1) = s - 1 by omega]
      exact (mul_le_mul_of_nonneg_left ih'
        (by linarith [(pow_le_one₀ hp₀.le hp₁.le : p ^ s ≤ 1)])).trans hbound
  have hm_one := hstep (n - 1) (by omega); rw [show n - (n - 1) = 1 by omega] at hm_one
  have hlast := easy_bound_inter_good (s := 1) le_rfl hn z hμ (hgood_meas 1)
    (fun x hx ↦ mem_iInter₂.mp hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)) (hgood_indep 1)
  have hgoodz :
      ∏ s ∈ Finset.range n, (1 - p ^ (s + 1)) ≤ (matLaw μ).real (eventGoodZ Afix z 0 0) := by
    rw [show ∏ s ∈ Finset.range n, (1 - p ^ (s + 1)) =
        (1 - p ^ 1) * ∏ k ∈ Finset.range (n - 1), (1 - p ^ (n - k)) from by
      rw [← Finset.prod_range_reflect (fun k ↦ 1 - p ^ (k + 1)) n,
        Finset.prod_congr rfl fun j hj ↦ by
          rw [show n - 1 - j + 1 = n - j by have := Finset.mem_range.mp hj; omega],
        show n = (n - 1) + 1 by omega, Finset.prod_range_succ,
        show n - 1 + 1 - (n - 1) = 1 by omega, mul_comm]; rfl]
    exact (mul_le_mul_of_nonneg_left hm_one (by linarith)).trans
      (hlast.trans (measureReal_mono inter_subset_left))
  rw [show {Arand : Fin n → Fin (n + T) → ℝ |
      |(concatMat Afix (Matrix.of Arand)).permanent - z| ≤ 0} = (eventGoodZ Afix z 0 0)ᶜ from by
      ext A; simp only [mem_ofPred_eq, mem_compl_iff, eventGoodZ_zero_zero_iff, abs_nonpos_iff,
        sub_eq_zero, not_not],
    measureReal_compl (measurableSet_eventGoodZ Afix z 0 0), probReal_univ]; linarith

/-- Corollary of `prop_easy`: `permMaxConc p n ≤ tau p` for `0 < p < 1` and `1 ≤ n`. -/
theorem prop_easy_le_tau {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    permMaxConc p n ≤ tau p := (prop_easy hp₀ hp₁ hn).trans (one_sub_prod_le_tau hp₀ hp₁ n)

/-- Corollary of `prop_easy`: `permMaxConc p n < 1` for `0 < p < 1` and `1 ≤ n`. -/
theorem prop_easy_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    permMaxConc p n < 1 := (prop_easy_le_tau hp₀ hp₁ hn).trans_lt (tau_lt_one hp₀ hp₁)

/-- Explicit `n = 0` counterexample to literal `prop:easy`: `permMaxConc p 0 = 1`, strictly
exceeding both `1 - ∏ s ∈ Finset.range 0, (1 - p ^ (s + 1)) = 0` and `tau p < 1`. -/
theorem prop_easy_counterexample_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    permMaxConc p 0 = 1 ∧ 1 - ∏ s ∈ Finset.range 0, (1 - p ^ (s + 1)) < permMaxConc p 0 ∧
      tau p < permMaxConc p 0 :=
  ⟨permMaxConc_zero p, by rw [permMaxConc_zero]; simp,
    (permMaxConc_zero p).symm ▸ tau_lt_one hp₀ hp₁⟩

end PropEasy

/-! ### 4. Markov Minor-Count Bound (`lem:markov`) -/

section MarkovBound

private lemma permanent_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (M : Matrix β β R) (e : α ≃ β) :
    (M.submatrix e e).permanent = M.permanent := by
  simp only [Matrix.permanent]; refine Finset.sum_bijective
    (fun σ : Equiv.Perm α ↦ e.symm.trans (σ.trans e))
    ⟨fun _ _ h ↦ by ext a; exact e.injective (by simpa using Equiv.congr_fun h (e a)),
      fun τ ↦ ⟨e.trans (τ.trans e.symm), by ext b; simp⟩⟩
    (fun _ ↦ by simp) fun σ _ ↦ Fintype.prod_equiv e _ _ fun a ↦ by simp

private lemma pi_map_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [MeasurableSpace α] (ν : κ → Measure α) [∀ k, IsProbabilityMeasure (ν k)]
    {f : ι → κ} (hf : Function.Injective f) :
    (Measure.pi ν).map (fun (x : κ → α) i ↦ x (f i)) = Measure.pi (fun i ↦ ν (f i)) := by
  classical
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  let S' : κ → Set α := fun k ↦ if hk : ∃ i, f i = k then S hk.choose else Set.univ
  have hS'_eq (i : ι) : S' (f i) = S i := by
    have hex : ∃ i', f i' = f i := ⟨i, rfl⟩; simp only [S', hex, ↓reduceDIte, hf hex.choose_spec]
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (f i))
      (MeasurableSet.pi Set.countable_univ fun i _ ↦ hS i),
    show (fun (x : κ → α) i ↦ x (f i)) ⁻¹' (Set.univ.pi S) = Set.univ.pi S' from by
      ext x; simp only [mem_preimage, mem_univ_pi]; refine ⟨fun h k ↦ ?_, fun h i ↦ by
        simpa [hS'_eq i] using h (f i)⟩
      by_cases hk : ∃ i, f i = k <;> [exact hk.choose_spec ▸ hS'_eq hk.choose ▸ h hk.choose;
        simp [S', hk]],
    Measure.pi_pi, ← Finset.prod_mul_prod_compl (Finset.univ.image f),
    Finset.prod_eq_one (s := (Finset.univ.image f)ᶜ) (fun k hk ↦ by simp [S',
      show ¬ ∃ i, f i = k from fun ⟨i, hi⟩ ↦ (Finset.mem_compl.mp hk)
        (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)), measure_univ]),
    mul_one, Finset.prod_image fun _ _ _ _ h ↦ hf h]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hS'_eq i]

/-- For every size-`s` subset `I ⊆ Fin n`, `(minorMat_colSubset (concatMat Afix Arand) I)` has
point concentration at `z` bounded by `permMaxConc p (n - s)`. -/
theorem minorMat_colSubset_measureReal_eq_le {p : ℝ} {n T s : ℕ} (hsn : s ≤ n)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (hA : hasTrailingNonzeroPerm Afix)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    {I : Finset (Fin n)} (hI : I.card = s) (z : ℝ) :
    (matLaw μ).real
      {Arand | (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent = z} ≤
      permMaxConc p (n - s) := by
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ; have := isProbabilityMeasure_matLaw hμ
  let S := I.map (Fin.castAddEmb T)
  have heq : n + T - S.card = (n - s) + T := by simp [S, hI]; omega
  let e : Fin ((n - s) + T) ≃ Fin (n + T - S.card) := (Fin.castOrderIso heq.symm).toEquiv
  let colI : Fin (n - s) ↪o Fin n := (Finset.univ \ I).orderEmbOfFin
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hI])
  let col' : Fin ((n - s) + T) → Fin (n + T) := fun j ↦ if hj : j.1 < n - s then
    Fin.castAddEmb T (colI ⟨j.1, hj⟩) else Fin.natAdd n ⟨j.1 - (n - s), by omega⟩
  have hcol'_strict : StrictMono col' := fun j₁ j₂ hj ↦ by
    by_cases h1 : j₁.1 < n - s <;> by_cases h2 : j₂.1 < n - s <;>
      simp only [col', h1, h2, ↓reduceDIte, Fin.lt_def] <;>
      [exact colI.strictMono (Fin.mk_lt_mk.mpr hj);
        exact (colI ⟨j₁.1, h1⟩).isLt.trans_le (by simp); omega; (dsimp; omega)]
  have hcol'_mem (j : Fin ((n - s) + T)) : col' j ∈ Finset.univ \ S := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_map]
    rintro ⟨i, hi, hij⟩; by_cases hj : j.1 < n - s <;> simp only [col', hj, ↓reduceDIte] at hij
    · exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ _ ⟨j.1, hj⟩)).2
        ((Fin.castAddEmb T).injective hij ▸ hi)
    · have := congr_arg Fin.val hij; simp at this; omega
  have hScard : (Finset.univ \ S).card = n + T - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  have hcol_eq : (fun r : Fin (n + T - S.card) ↦ col' (e.symm r)) =
      (Finset.univ \ S).orderEmbOfFin hScard :=
    Finset.orderEmbOfFin_unique hScard (fun r ↦ hcol'_mem (e.symm r))
      fun _ _ hr ↦ hcol'_strict ((Fin.castOrderIso heq.symm).symm.strictMono hr)
  let Afix' : Matrix (Fin T) (Fin ((n - s) + T)) ℝ := Matrix.of fun i c ↦ Afix i (col' c)
  have hAfix' : hasTrailingNonzeroPerm Afix' := (hasTrailingNonzeroPerm_iff Afix').mpr <| by
    rw [show Afix'.submatrix id (Fin.natAdd (n - s)) = Afix.submatrix id (Fin.natAdd n) from by
      ext i k; simp [Afix', col']; rfl]; exact (hasTrailingNonzeroPerm_iff Afix).mp hA
  let proj : (Fin n → Fin (n + T) → ℝ) → (Fin (n - s) → Fin ((n - s) + T) → ℝ) :=
    fun Arand i c ↦ Arand ⟨i.1, by omega⟩ (col' c)
  have hperm_eq (Arand : Fin n → Fin (n + T) → ℝ) :
      (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent =
        (concatMat Afix' (Matrix.of (proj Arand))).permanent := by
    rw [← permanent_submatrix_equiv (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I) e]
    refine congrArg Matrix.permanent ?_; ext r c
    rw [Matrix.submatrix_apply, minorMat_colSubset_def, minorMat_apply,
      show (Finset.univ \ S).orderEmbOfFin hScard (e c) = col' c from by
        simpa using (congr_fun hcol_eq (e c)).symm, concatMat_def, concatMat_def,
      Matrix.of_apply, Matrix.of_apply]
    have hT' : (Fin.castLE (Nat.sub_le (n + T) S.card) (e r)).1 < T ↔ r.1 < T := Iff.rfl
    simp only [hT', Afix', proj, Matrix.of_apply]; split_ifs <;> rfl
  let μ' : Fin (n - s) → Fin ((n - s) + T) → Measure ℝ := fun i c ↦ μ ⟨i.1, by omega⟩ (col' c)
  have hμ' : IsValidEntryLaws p μ' := (isValidEntryLaws_iff p μ').mpr
    ⟨fun i c ↦ hvalid.1 ⟨i.1, by omega⟩ (col' c), fun i c ↦ hvalid.2 ⟨i.1, by omega⟩ (col' c)⟩
  have hmap : (matLaw μ).map proj = matLaw μ' := by
    let πC : (Fin (n + T) → ℝ) → (Fin ((n - s) + T) → ℝ) := fun row c ↦ row (col' c)
    have hC : Measurable πC := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hg : Measurable (fun (M : Fin (n - s) → Fin (n + T) → ℝ) i ↦ πC (M i)) :=
      Measurable.of_eval fun i ↦ hC.comp (measurable_pi_apply i)
    have := hvalid.1
    rw [show proj = (fun M i ↦ πC (M i)) ∘ (fun A i ↦ A ⟨i.1, by omega⟩) from rfl,
      ← Measure.map_map hg (Measurable.of_eval fun _ ↦ measurable_pi_apply _), matLaw_def,
      pi_map_comp_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
      Measure.pi_map_pi fun _ ↦ hC.aemeasurable, matLaw_def]
    congr 1; funext i; exact pi_map_comp_injective _ hcol'_strict.injective
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ Measurable.of_eval fun c ↦
    (measurable_pi_apply (col' c)).comp (measurable_pi_apply (⟨i.1, by omega⟩ : Fin n))
  let B : Set (Fin (n - s) → Fin ((n - s) + T) → ℝ) :=
    {Arand' | |(concatMat Afix' (Matrix.of Arand')).permanent - z| ≤ 0}
  have hBm : MeasurableSet B := measurableSet_le (continuous_abs.measurable.comp
    ((measurable_concatMat_permanent Afix').sub_const z)) measurable_const
  rw [show {Arand | (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent = z} =
      proj ⁻¹' B from by ext A; simp only [mem_ofPred_eq, mem_preimage, B, hperm_eq A,
        abs_nonpos_iff, sub_eq_zero],
    measureReal_def, ← Measure.map_apply hproj hBm, hmap, ← measureReal_def]
  have := isProbabilityMeasure_matLaw hμ'
  exact (ProbabilityTheory.measureReal_abs_sub_le_levyConc _ (matLaw μ') 0 z).trans
    (le_permMaxConc_of_trailing hAfix' hμ')

/-- Markov minor-count bound (`lem:markov`) for `s ≤ n` and `0 < α < 1 / 2`: upper bounds on
`(matLaw μ).real (eventGoodZ Afix 0 s α)ᶜ` via `permMaxConc p (n - s)`. -/
theorem markov_bound {p : ℝ} {n T s : ℕ} (hsn : s ≤ n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (hA : hasTrailingNonzeroPerm Afix)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ) :
    (matLaw μ).real (eventGoodZ Afix 0 s α)ᶜ ≤ permMaxConc p (n - s) / (1 - α) ∧
      (matLaw μ).real (eventGoodZ Afix 0 s α)ᶜ ≤ (1 + 2 * α) * permMaxConc p (n - s) := by
  have := isProbabilityMeasure_matLaw hμ; have h1α : 0 < 1 - α := by linarith
  let U := (Finset.univ : Finset (Fin n)).powersetCard s; let Ebad := (eventGoodZ Afix 0 s α)ᶜ
  let F (I : Finset (Fin n)) : Set (Fin n → Fin (n + T) → ℝ) :=
    {Arand | (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent = 0}
  have hU : U.card = n.choose s := by simp [U]
  have hEm : MeasurableSet Ebad := (measurableSet_eventGoodZ Afix 0 s α).compl
  have hFm (I) : MeasurableSet (F I) :=
    (measurable_minorMat_colSubset_permanent Afix I) (measurableSet_singleton 0)
  have hpw (Arand : Fin n → Fin (n + T) → ℝ) :
      ENNReal.ofReal ((1 - α) * (n.choose s : ℝ)) * Ebad.indicator (fun _ ↦ 1) Arand ≤
        ∑ I ∈ U, (F I).indicator (fun _ ↦ 1) Arand := by
    by_cases hAr : Arand ∈ Ebad; swap; · simp [hAr]
    rw [Set.indicator_of_mem hAr, mul_one]
    let nz (I : Finset (Fin n)) :=
      (minorMat_colSubset (concatMat Afix (Matrix.of Arand)) I).permanent ≠ 0
    have hc : ((U.filter nz).card : ℝ) + ((U.filter fun I ↦ ¬ nz I).card : ℝ) = n.choose s := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := U) nz).trans hU
    have : ((U.filter nz).card : ℝ) ≤ α * (n.choose s : ℝ) := not_lt.mp hAr
    rw [show ∑ I ∈ U, (F I).indicator (fun _ ↦ (1 : ENNReal)) Arand =
        ((U.filter fun I ↦ ¬ nz I).card : ENNReal) from by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases h : Arand ∈ F I <;> simp [F, nz] at h ⊢ <;> simp [h]]
    exact (ENNReal.ofReal_le_ofReal (q := ((U.filter fun I ↦ ¬ nz I).card : ℝ))
      (by linarith)).trans_eq (by simp)
  have hlint := lintegral_mono hpw (μ := matLaw μ)
  rw [lintegral_const_mul _ (measurable_const.indicator hEm), lintegral_indicator hEm,
    setLIntegral_one, lintegral_finsetSum U fun I _ ↦ measurable_const.indicator (hFm I)]
    at hlint
  have hsum_le : (∑ I ∈ U, ∫⁻ A, (F I).indicator (fun _ ↦ (1 : ENNReal)) A ∂(matLaw μ)) ≤
      (n.choose s : ENNReal) * ENNReal.ofReal (permMaxConc p (n - s)) := by
    simp_rw [lintegral_indicator (hFm _), setLIntegral_one]
    refine (Finset.sum_le_card_nsmul U _ _ fun I hI ↦ ?_).trans_eq (by rw [hU, nsmul_eq_mul])
    rw [← ENNReal.ofReal_toReal (measure_ne_top (matLaw μ) (F I)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal
      (minorMat_colSubset_measureReal_eq_le hsn hA hμ (Finset.mem_powersetCard.mp hI).2 0)
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) (hlint.trans hsum_le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (permMaxConc_nonneg p (n - s)),
    ← measureReal_def] at hto
  have hdiv : (matLaw μ).real Ebad ≤ permMaxConc p (n - s) / (1 - α) := (le_div_iff₀ h1α).mpr
    (le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.mpr (Nat.choose_pos hsn) : (0 : ℝ) < _))
  exact ⟨hdiv, hdiv.trans ((div_le_iff₀ h1α).mpr (by
    nlinarith [permMaxConc_nonneg p (n - s), show 1 ≤ (1 + 2 * α) * (1 - α) by nlinarith]))⟩

end MarkovBound

/-! ### 5. Bipartite Edge-Pruning Lemma (`lem:set-family-new`) -/

section SetFamily

/-- Bipartite pruning lemma (`lem:set-family-new`): from a family `F` of `≥ α * n.choose s`
size-`s` subsets of `Fin n`, extract `H` of `(F', G)` (`F' ∈ F`, `G ⊆ F'`, `G.card = s - 1`) with
`H.card ≥ (α / 2) * s * n.choose s` and each `G` in `H` of degree `≥ (α / 2) * (n - s + 1)`. -/
theorem dense_set_family_pairs {n s : ℕ} (hs₁ : 1 ≤ s) (hsn : s ≤ n) {α : ℝ} (hα : 0 < α)
    {F : Finset (Finset (Fin n))}
    (hF_sub : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard s)
    (hF_card : α * (n.choose s : ℝ) ≤ (F.card : ℝ)) :
    ∃ H : Finset (Finset (Fin n) × Finset (Fin n)),
      (∀ p ∈ H, p.1 ∈ F ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1) ∧
      (α / 2) * (s : ℝ) * (n.choose s : ℝ) ≤ (H.card : ℝ) ∧
      ∀ p ∈ H, (α / 2) * ((n - s + 1 : ℕ) : ℝ) ≤
        ((F.filter fun F' ↦ (F', p.2) ∈ H).card : ℝ) := by
  classical
  let Usub := (Finset.univ : Finset (Fin n)).powersetCard (s - 1)
  let Eall := (F ×ˢ Usub).filter fun p ↦ p.2 ⊆ p.1
  let deg (G : Finset (Fin n)) : ℕ := (F.filter fun A ↦ G ⊆ A).card
  let H := Eall.filter fun p ↦ (α / 2) * ((n - s + 1 : ℕ) : ℝ) < (deg p.2 : ℝ)
  have hEall_mem (p) : p ∈ Eall ↔ p.1 ∈ F ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1 := by
    simp only [Eall, Usub, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]; tauto
  have hH_mem (p : Finset (Fin n) × Finset (Fin n)) : p ∈ H ↔ p.1 ∈ F ∧ p.2 ⊆ p.1 ∧
      p.2.card = s - 1 ∧ (α / 2) * ((n - s + 1 : ℕ) : ℝ) < deg p.2 := by
    simp only [H, Finset.mem_filter, hEall_mem]; tauto
  have hEall_card : Eall.card = s * F.card := by
    rw [show Eall = F.biUnion fun A ↦ (A.powersetCard (s - 1)).map
        ⟨fun B ↦ (A, B), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ from by
        ext ⟨A, B⟩; simp only [hEall_mem, Finset.mem_biUnion, Finset.mem_map,
          Finset.mem_powersetCard, Prod.ext_iff]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨A, h1, B, ⟨h2, h3⟩, rfl, rfl⟩,
          fun ⟨_, h1, _, ⟨h2, h3⟩, rfl, rfl⟩ ↦ ⟨h1, h2, h3⟩⟩,
      Finset.card_biUnion fun A₁ _ A₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_map, Prod.ext_iff] at h1 h2
        rcases h1 with ⟨_, _, h1, _⟩; rcases h2 with ⟨_, _, h2, _⟩; exact hne (h1.trans h2.symm),
      Finset.sum_eq_card_nsmul (b := s) fun A hA ↦ by
        rw [Finset.card_map, Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hF_sub hA)).2]
        simpa [show (s - 1) + 1 = s by omega] using Nat.choose_succ_self_right (s - 1),
      smul_eq_mul, mul_comm]
  have hbad_card : ((Eall \ H).card : ℝ) ≤ (α / 2) * (s : ℝ) * (n.choose s : ℝ) := by
    let Bbad := Usub.filter fun G ↦ (deg G : ℝ) ≤ (α / 2) * ((n - s + 1 : ℕ) : ℝ)
    have hchoose : (n.choose (s - 1) : ℝ) * ((n - s + 1 : ℕ) : ℝ) = (s : ℝ) * n.choose s := by
      have h := Nat.choose_succ_right_eq n (s - 1); rw [show s - 1 + 1 = s by omega,
        show n - (s - 1) = n - s + 1 by omega, mul_comm _ s] at h; exact_mod_cast h.symm
    have hBbad : (Bbad.card : ℝ) ≤ n.choose (s - 1) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Usub])
    refine (by exact_mod_cast (Finset.card_le_card (fun ⟨A, G⟩ hAG ↦ by
      rcases Finset.mem_sdiff.mp hAG with ⟨hE, hnotH⟩
      rcases (hEall_mem (A, G)).mp hE with ⟨hA, hGA, hGc⟩
      exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hGc⟩, not_lt.mp fun h ↦ hnotH (Finset.mem_filter.mpr ⟨hE, h⟩)⟩,
        Finset.mem_map.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hGA⟩, rfl⟩⟩ :
        Eall \ H ⊆ Bbad.biUnion fun G ↦ (F.filter fun A ↦ G ⊆ A).map ⟨fun A ↦ (A, G),
          fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩)).trans (Finset.card_biUnion_le.trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _)) :
      ((Eall \ H).card : ℝ) ≤ ∑ G ∈ Bbad, (deg G : ℝ)).trans <|
      (Finset.sum_le_sum fun G hG ↦ (Finset.mem_filter.mp hG).2).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc (α / 2), ← hchoose]
        exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  refine ⟨H, fun p hp ↦ ⟨((hH_mem p).mp hp).1, ((hH_mem p).mp hp).2.1,
      ((hH_mem p).mp hp).2.2.1⟩, ?_, fun p hp ↦ ?_⟩
  · have hsplit : ((Eall \ H).card : ℝ) + (H.card : ℝ) = s * F.card := by exact_mod_cast
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans hEall_card
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · have hp_mem := (hH_mem p).mp hp
    rw [Finset.filter_congr (s := F) (q := fun F' ↦ p.2 ⊆ F') fun F' hF' ↦ by
      rw [hH_mem]; exact ⟨fun h ↦ h.2.1, fun hs ↦ ⟨hF', hs, hp_mem.2.2.1, hp_mem.2.2.2⟩⟩]
    exact hp_mem.2.2.2.le

end SetFamily

end Papers.arxiv_2509_22577
