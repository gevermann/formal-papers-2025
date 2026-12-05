module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.RotatedSurfaceCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-L Rotated Surface Code Stabilizer Decoupling and `|0_L⟩` Preparation (Section 3)

This module proves the exact Pauli decoupling of `rscEvenDecoupleCircuit m` (`main.tex:166-195`):
1. General `CXLayer` step-by-step action helpers (`cxLayerXAction_flatten_ofFn_single`,
   `cxLayerZAction_seqXor_pair`) and the commutation-based `Z`-decoupling criterion
   (`commute_pauliXAt_pauliZPow_iff`, `conj_commute`).
2. Exact single-qubit decoupling of every `X`-stabilizer (`rscEvenDecouple_conj_xHam`) to
   `rscEvenXSites m = {(2r, y) : 0 ≤ r ≤ m, y ≠ m}` and restriction of every `Z`-stabilizer
   (`rscEvenDecoupleCX_zAction_of_commute`) to `(rscEvenXSites m)ᶜ`.
3. Strict disjoint-qubit Manhattan-distance-1 preparation of the logical ground state `|0_L⟩`
   (`rscEvenZeroLogicalCircuit`, `rscEvenZeroLogical_props`) in depth `≤ 3 * m + 4`.

## Main definitions

* `Papers.arxiv_2511_10839.rscEvenBulkXSite`, `rscEvenLeftXSite`, `rscEvenRightXSite`:
  bijective assignment of `X`-stabilizers to `rscEvenXSites m`.
* `Papers.arxiv_2511_10839.rscEvenZeroLogicalCircuit`: depth `≤ 3 * m + 4` `|0_L⟩` preparation.

## Main results

* `Papers.arxiv_2511_10839.rscEvenDecouple_conj_xHam`: `X`-stabilizer decoupling to single sites.
* `Papers.arxiv_2511_10839.rscEvenDecoupleCX_zAction_of_commute`: `Z`-stabilizer restriction.
* `Papers.arxiv_2511_10839.rscEvenZeroLogical_props`: exact `+1` eigenstate of all stabilizers.
* `Papers.arxiv_2511_10839.bool_single_eq_false`: indicator-vector lookup helper for `Bool`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section GenericStepHelpers

theorem bool_single_eq_false {Q : Type*} [DecidableEq Q] {a b : Q} (h : b ≠ a) :
    (Pi.single a true : Q → Bool) b = false := by
  rw [Pi.single_eq_of_ne h]; rfl

theorem bool_add_self (b : Bool) : b + b = false := by
  cases b <;> decide

theorem cxLayerXAction_flatten_ofFn_single {Q : Type*} [DecidableEq Q] {n : ℕ}
    (steps : Fin n → CXLayer Q) (k₀ : Fin n) (a b : Q → Bool)
    (hbefore : ∀ k : Fin n, k.1 < k₀.1 → ∀ p ∈ steps k, a p.1 = false)
    (hat : cxLayerXAction (steps k₀) a = b)
    (hafter : ∀ k : Fin n, k₀.1 < k.1 → ∀ p ∈ steps k, b p.1 = false) :
    cxLayerXAction ((List.ofFn steps).flatten) a = b := by
  have hgen : ∀ j : ℕ, (hj : j ≤ n) →
      cxLayerXAction ((List.ofFn fun k : Fin j ↦ steps ⟨k.1, by omega⟩).flatten) a =
        if j ≤ k₀.1 then a else b := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ihj =>
      intro hj
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        cxLayerXAction_append]
      have hcast : (List.ofFn fun k : Fin j ↦ steps ⟨(Fin.castSucc k).1, by omega⟩) =
          List.ofFn fun k : Fin j ↦ steps ⟨k.1, by omega⟩ := rfl
      rw [hcast, ihj (by omega)]
      simp only [Fin.val_last]
      by_cases hlt : j < k₀.1
      · have h1 : j ≤ k₀.1 := by omega
        have h2 : j + 1 ≤ k₀.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact cxLayerXAction_of_ctrl_false (hbefore ⟨j, by omega⟩ hlt)
      · by_cases heq : j = k₀.1
        · have h1 : j ≤ k₀.1 := by omega
          have h2 : ¬ (j + 1 ≤ k₀.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hfin : (⟨j, by omega⟩ : Fin n) = k₀ := Fin.ext heq
          rw [hfin, hat]
        · have h1 : ¬ (j ≤ k₀.1) := by omega
          have h2 : ¬ (j + 1 ≤ k₀.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hgt : k₀.1 < (⟨j, by omega⟩ : Fin n).1 := by dsimp; omega
          exact cxLayerXAction_of_ctrl_false (hafter ⟨j, by omega⟩ hgt)
  have h := hgen n le_rfl
  have hnot : ¬ (n ≤ k₀.1) := by omega
  simpa [hnot] using h

theorem cxLayerZAction_seqXor_pair {Q : Type*} [DecidableEq Q] {n : ℕ}
    (f : Fin (n + 1) ↪ Q) (k : Fin n) (b : Q → Bool)
    (hsupp : ∀ i : Fin (n + 1), b (f i) = decide (i.1 = k.1 ∨ i.1 = k.1 + 1)) :
    cxLayerZAction
      (List.ofFn fun j : Fin n ↦ (f ⟨j.1 + 1, by omega⟩, f ⟨j.1, by omega⟩)) b =
      fun q ↦ if q = f ⟨k.1 + 1, by omega⟩ then false else b q := by
  let step : Fin n → Q × Q := fun j ↦ (f ⟨j.1 + 1, by omega⟩, f ⟨j.1, by omega⟩)
  have hgen : ∀ r : ℕ, (hr : r ≤ n) →
      cxLayerZAction (List.ofFn fun j : Fin r ↦ step ⟨j.1, by omega⟩) b =
        if r ≤ k.1 then b else fun q ↦ if q = f ⟨k.1 + 1, by omega⟩ then false else b q := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      rw [List.ofFn_succ', List.concat_eq_append, cxLayerZAction_append]
      have hcast : (List.ofFn fun j : Fin r ↦ step ⟨(Fin.castSucc j).1, by omega⟩) =
          List.ofFn fun j : Fin r ↦ step ⟨j.1, by omega⟩ := rfl
      rw [hcast, ihr (by omega)]
      simp only [Fin.val_last]
      have hne : (step ⟨r, by omega⟩).1 ≠ (step ⟨r, by omega⟩).2 := fun h ↦ by
        have := congr_arg Fin.val (f.injective h); dsimp at this; omega
      by_cases hlt : r < k.1
      · have h1 : r ≤ k.1 := by omega
        have h2 : r + 1 ≤ k.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        refine cxLayerZAction_of_tgt_false fun p hp ↦ ?_
        rw [List.mem_singleton] at hp; subst hp
        dsimp [step]; rw [hsupp ⟨r, by omega⟩]; simp only [decide_eq_false_iff_not]; omega
      · by_cases heq : r = k.1
        · have h1 : r ≤ k.1 := by omega
          have h2 : ¬ (r + 1 ≤ k.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [cxLayerZAction_cons, dite_eq_left hne, cxLayerZAction_nil]
          funext q; rw [cxPerm_apply]
          have hidx1 : (⟨(⟨r, by omega⟩ : Fin n).1 + 1, by omega⟩ : Fin (n + 1)) =
              ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨(⟨r, by omega⟩ : Fin n).1, by omega⟩ : Fin (n + 1)) =
              ⟨k.1, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp only [step]
          rw [hidx1, hidx2]
          by_cases hq : q = f ⟨k.1 + 1, by omega⟩
          · rw [hq, Function.update_self, hsupp ⟨k.1 + 1, by omega⟩, hsupp ⟨k.1, by omega⟩]
            simp
          · rw [Function.update_of_ne hq, ite_eq_right_of_eq_false _ _ (eq_false hq)]
        · have h1 : ¬ (r ≤ k.1) := by omega
          have h2 : ¬ (r + 1 ≤ k.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          refine cxLayerZAction_of_tgt_false fun p hp ↦ ?_
          rw [List.mem_singleton] at hp; subst hp
          dsimp [step]
          by_cases hrk : r = k.1 + 1
          · have heqf : f ⟨r, by omega⟩ = f ⟨k.1 + 1, by omega⟩ := by
              congr 1; ext; dsimp; omega
            exact ite_eq_left_of_eq_true _ _ (eq_true heqf)
          · have hnef : f ⟨r, by omega⟩ ≠ f ⟨k.1 + 1, by omega⟩ := fun h ↦ hrk (by
              have := congr_arg Fin.val (f.injective h); dsimp at this; omega)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnef), hsupp ⟨r, by omega⟩]
            simp only [decide_eq_false_iff_not]; omega
  have h := hgen n le_rfl
  have hnot : ¬ (n ≤ k.1) := by omega
  simpa [hnot] using h

theorem commute_pauliXAt_pauliZPow_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (q : Q) (b : Q → Bool) :
    Commute (pauliXAt q) (pauliZPow b) ↔ b q = false := by
  rw [pauliXAt_eq_pauliXPow, Commute, SemiconjBy, pauliZPow_mul_pauliXPow]
  have hdot : Pi.single q true ⬝ᵥ b = b q := by
    rw [dotProduct, Finset.sum_eq_single q
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp only [Pi.single_eq_same]
    cases b q <;> decide
  rw [hdot]
  constructor
  · intro h
    cases hbq : b q
    · rfl
    · rw [hbq, signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
      have hzero : pauliXPow (Pi.single q true) * pauliZPow b = 0 := by
        have h2 : (2 : ℂ) • (pauliXPow (Pi.single q true) * pauliZPow b) = 0 := by
          rw [two_smul]
          nth_rw 1 [h]
          exact neg_add_cancel _
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hentry := congr_fun (congr_fun hzero (Pi.single q true)) 0
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hentry
      rw [Finset.sum_eq_single (0 : Q → Bool)
        (fun w _ hw ↦ by simp [pauliZPow_apply, hw]) (by simp)] at hentry
      have hs : Pi.single q true + Pi.single q true = (0 : Q → Bool) :=
        funext fun j ↦ bool_add_self _
      rw [pauliXPow_apply, pauliZPow_apply, hs,
        ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        dotProduct_zero, show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one,
        one_mul] at hentry
      exact (one_ne_zero hentry).elim
  · intro hbq; rw [hbq, signVal_false, Complex.ofReal_one, one_smul]

theorem conj_commute {Q : Type*} [Fintype Q] [DecidableEq Q]
    {U A B : Matrix (Q → Bool) (Q → Bool) ℂ} (hU : U ∈ Matrix.unitaryGroup (Q → Bool) ℂ)
    (hAB : Commute A B) : Commute (U * A * Uᴴ) (U * B * Uᴴ) := by
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [Commute, SemiconjBy] at hAB ⊢
  calc (U * A * Uᴴ) * (U * B * Uᴴ)
      = U * A * (Uᴴ * U) * B * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [hUU]; simp [Matrix.mul_assoc]
    _ = U * (B * A) * Uᴴ := by rw [hAB]
    _ = U * B * (Uᴴ * U) * A * Uᴴ := by rw [hUU]; simp [Matrix.mul_assoc]
    _ = (U * B * Uᴴ) * (U * A * Uᴴ) := by simp [Matrix.mul_assoc]

theorem cxLayerMatrix_conj_sum {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) {ι : Type*} (s : Finset ι) (f : ι → Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (∑ i ∈ s, f i) * (cxLayerMatrix L)ᴴ =
      ∑ i ∈ s, cxLayerMatrix L * f i * (cxLayerMatrix L)ᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

theorem cxLayerMatrix_conj_neg {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) (A : Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (-A) * (cxLayerMatrix L)ᴴ = -(cxLayerMatrix L * A * (cxLayerMatrix L)ᴴ) := by
  rw [Matrix.mul_neg, Matrix.neg_mul]

theorem cxLayerMatrix_conj_add {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) (A B : Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (A + B) * (cxLayerMatrix L)ᴴ =
      cxLayerMatrix L * A * (cxLayerMatrix L)ᴴ + cxLayerMatrix L * B * (cxLayerMatrix L)ᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul]

theorem cxLayerMatrix_conj_sub {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) (A B : Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (A - B) * (cxLayerMatrix L)ᴴ =
      cxLayerMatrix L * A * (cxLayerMatrix L)ᴴ - cxLayerMatrix L * B * (cxLayerMatrix L)ᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

end GenericStepHelpers

section EvenDecouplingAction

/-- Target `X`-site of bulk `X`-plaquette `(x, y)` under `rscEvenDecoupleCX m`. -/
def rscEvenBulkXSite (m : ℕ) (p : Fin (2 * m) × Fin (2 * m)) : RscQubit (2 * m) :=
  (if p.1.1 % 2 = 0 then ⟨p.1.1, by omega⟩ else ⟨p.1.1 + 1, by omega⟩,
   if p.2.1 < m then ⟨p.2.1, by omega⟩ else ⟨p.2.1 + 1, by omega⟩)

/-- Target `X`-site of left-boundary `X`-edge `y` under `rscEvenDecoupleCX m`. -/
def rscEvenLeftXSite (m : ℕ) (y : Fin (2 * m)) : RscQubit (2 * m) :=
  (0, if y.1 < m then ⟨y.1, by omega⟩ else ⟨y.1 + 1, by omega⟩)

theorem rscEvenLeftXSite_eq (m : ℕ) (y : Fin (2 * m)) :
    rscEvenLeftXSite m y = (0, if y.1 < m then ⟨y.1, by omega⟩ else ⟨y.1 + 1, by omega⟩) := by
  rfl

/-- Target `X`-site of right-boundary `X`-edge `y` under `rscEvenDecoupleCX m`. -/
def rscEvenRightXSite (m : ℕ) (y : Fin (2 * m)) : RscQubit (2 * m) :=
  (Fin.last (2 * m), if y.1 < m then ⟨y.1, by omega⟩ else ⟨y.1 + 1, by omega⟩)

/-- Unified single-row action of `rscRowStarsCX` on a bulk `X`-plaquette `sqMask x y` spanning
rows `{yc, yt}`. -/
private theorem rscRowStarsCX_xAction_sq (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (rb : Bool) (x y : Fin (2 * m))
    (hypair : (yc.1 = y.1 ∧ yt.1 = y.1 + 1) ∨ (yc.1 = y.1 + 1 ∧ yt.1 = y.1))
    (hrb : rb = decide (x.1 % 2 = 0)) :
    cxLayerXAction (rscRowStarsCX m yc yt rb) (sqMask x y) =
      Pi.single (if x.1 % 2 = 0 then ⟨x.1, by omega⟩ else ⟨x.1 + 1, by omega⟩, yc) true := by
  have hyc_in : yc.1 = y.1 ∨ yc.1 = y.1 + 1 := by rcases hypair with h | h <;> omega
  have hyt_in : yt.1 = y.1 ∨ yt.1 = y.1 + 1 := by rcases hypair with h | h <;> omega
  funext q
  rw [rscRowStarsCX_xAction_apply m yc yt hy rb (sqMask x y) q]
  by_cases hxe : x.1 % 2 = 0
  · have hrbT : rb = true := by rw [hrb]; simp [hxe]
    simp only [hxe, ↓reduceIte, hrbT]
    by_cases h1 : q.2 = yc ∧ q.1.1 % 2 = 1
    · rw [dite_eq_left h1]
      have hqne : q ≠ (⟨x.1, by omega⟩, yc) := fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
      rw [bool_single_eq_false hqne, sqMask_apply, sqMask_apply]
      have hq2 : q.2.1 = yc.1 := congr_arg Fin.val h1.1
      have hq_in : q.2.1 = y.1 ∨ q.2.1 = y.1 + 1 := by rw [hq2]; exact hyc_in
      have heq_b : decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) =
          decide ((q.1.1 - 1 = x.1 ∨ q.1.1 - 1 = x.1 + 1) ∧ (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := by
        apply decide_eq_decide.mpr
        constructor <;> intro ⟨hx, _⟩ <;> exact ⟨by omega, by assumption⟩
      rw [heq_b, bool_add_self]
    · rw [dite_eq_right h1]
      by_cases h2 : q.2 = yt
      · simp only [h2, ↓reduceIte]
        have hqne : q ≠ (⟨x.1, by omega⟩, yc) := fun h ↦
          hy (h2.symm.trans (congr_arg Prod.snd h)).symm
        rw [bool_single_eq_false hqne, sqMask_apply, sqMask_apply]
        have hq2 : q.2.1 = yt.1 := congr_arg Fin.val h2
        have hq_in : q.2.1 = y.1 ∨ q.2.1 = y.1 + 1 := by rw [hq2]; exact hyt_in
        have heq_b : decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) =
            decide ((2 * (q.1.1 / 2) = x.1 ∨ 2 * (q.1.1 / 2) = x.1 + 1) ∧
              (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := by
          apply decide_eq_decide.mpr
          constructor <;> intro ⟨hx, _⟩ <;> exact ⟨by omega, by assumption⟩
        rw [heq_b, bool_add_self]
      · simp only [h2, ↓reduceIte, sqMask_apply]
        by_cases hqeq : q = (⟨x.1, by omega⟩, yc)
        · rw [hqeq, Pi.single_eq_same]; simp [hyc_in]
        · rw [bool_single_eq_false hqeq, decide_eq_false_iff_not]
          rintro ⟨hx, hy2⟩
          have hqyc : q.2 = yc := by
            have hqne_yt : q.2.1 ≠ yt.1 := fun h ↦ h2 (Fin.ext h)
            ext; rcases hypair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
          have hqx : q.1.1 = x.1 := by
            rcases hx with hx | hx
            · exact hx
            · exact absurd ⟨hqyc, by omega⟩ h1
          exact hqeq (Prod.ext (Fin.ext hqx) hqyc)
  · have hrbF : rb = false := by rw [hrb]; simp [hxe]
    simp only [hxe, ↓reduceIte, hrbF, Bool.false_eq_true]
    by_cases h1 : q.2 = yc ∧ q.1.1 % 2 = 1
    · rw [dite_eq_left h1]
      have hqne : q ≠ (⟨x.1 + 1, by omega⟩, yc) := fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
      rw [bool_single_eq_false hqne, sqMask_apply, sqMask_apply]
      have hq2 : q.2.1 = yc.1 := congr_arg Fin.val h1.1
      have hq_in : q.2.1 = y.1 ∨ q.2.1 = y.1 + 1 := by rw [hq2]; exact hyc_in
      have heq_b : decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) =
          decide ((q.1.1 + 1 = x.1 ∨ q.1.1 + 1 = x.1 + 1) ∧ (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := by
        apply decide_eq_decide.mpr
        constructor <;> intro ⟨hx, _⟩ <;> exact ⟨by omega, by assumption⟩
      rw [heq_b, bool_add_self]
    · rw [dite_eq_right h1]
      by_cases h2 : q.2 = yt
      · simp only [h2, ↓reduceIte]
        have hqne : q ≠ (⟨x.1 + 1, by omega⟩, yc) := fun h ↦
          hy (h2.symm.trans (congr_arg Prod.snd h)).symm
        rw [bool_single_eq_false hqne, sqMask_apply, sqMask_apply]
        have hq2 : q.2.1 = yt.1 := congr_arg Fin.val h2
        have hq_in : q.2.1 = y.1 ∨ q.2.1 = y.1 + 1 := by rw [hq2]; exact hyt_in
        by_cases hq0 : q.1.1 = 0
        · simp only [hq0, ↓reduceIte]
          have h1f : ¬ ((0 = x.1 ∨ 0 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := by omega
          have h2f : ¬ ((0 = x.1 ∨ 0 = x.1 + 1) ∧ (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := by omega
          rw [decide_eq_false h1f, decide_eq_false h2f]; rfl
        · simp only [hq0, ↓reduceIte]
          have heq_b : decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) =
              decide ((2 * ((q.1.1 + 1) / 2) = x.1 ∨ 2 * ((q.1.1 + 1) / 2) = x.1 + 1) ∧
                (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := by
            apply decide_eq_decide.mpr
            constructor <;> intro ⟨hx, _⟩ <;> exact ⟨by omega, by assumption⟩
          rw [heq_b, bool_add_self]
      · simp only [h2, ↓reduceIte, sqMask_apply]
        by_cases hqeq : q = (⟨x.1 + 1, by omega⟩, yc)
        · rw [hqeq, Pi.single_eq_same]; simp [hyc_in]
        · rw [bool_single_eq_false hqeq, decide_eq_false_iff_not]
          rintro ⟨hx, hy2⟩
          have hqyc : q.2 = yc := by
            have hqne_yt : q.2.1 ≠ yt.1 := fun h ↦ h2 (Fin.ext h)
            ext; rcases hypair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
          have hqx : q.1.1 = x.1 + 1 := by
            rcases hx with hx | hx
            · exact absurd ⟨hqyc, by omega⟩ h1
            · exact hx
          exact hqeq (Prod.ext (Fin.ext hqx) hqyc)

/-- Unified single-row action of `rscRowStarsCX` on a left-boundary `X`-edge `vEdgeMask 0 y`. -/
private theorem rscRowStarsCX_xAction_left (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (y : Fin (2 * m))
    (hypair : (yc.1 = y.1 ∧ yt.1 = y.1 + 1) ∨ (yc.1 = y.1 + 1 ∧ yt.1 = y.1)) :
    cxLayerXAction (rscRowStarsCX m yc yt false) (vEdgeMask 0 y) = Pi.single (0, yc) true := by
  have hyc_in : yc.1 = y.1 ∨ yc.1 = y.1 + 1 := by rcases hypair with h | h <;> omega
  have hyt_in : yt.1 = y.1 ∨ yt.1 = y.1 + 1 := by rcases hypair with h | h <;> omega
  funext q
  rw [rscRowStarsCX_xAction_apply m yc yt hy false (vEdgeMask 0 y) q]
  by_cases h1 : q.2 = yc ∧ q.1.1 % 2 = 1
  · rw [dite_eq_left h1]
    have hqne : q ≠ (0, yc) := fun h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
    rw [bool_single_eq_false hqne, vEdgeMask_apply, vEdgeMask_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1f : ¬ (q.1 = 0 ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦ by
      have := congr_arg Fin.val h0; dsimp at this; omega
    have h2f : ¬ ((⟨q.1.1 + 1, by have := h1.2; omega⟩ : Fin (2 * m + 1)) = 0 ∧
        (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦ by
      have := congr_arg Fin.val h0; dsimp at this; omega
    rw [decide_eq_false h1f, decide_eq_false h2f]; rfl
  · rw [dite_eq_right h1]
    by_cases h2 : q.2 = yt
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hqne : q ≠ (0, yc) := fun h ↦ hy (h2.symm.trans (congr_arg Prod.snd h)).symm
      rw [bool_single_eq_false hqne, vEdgeMask_apply, vEdgeMask_apply]
      have hq2 : q.2.1 = yt.1 := congr_arg Fin.val h2
      have hq_in : q.2.1 = y.1 ∨ q.2.1 = y.1 + 1 := by rw [hq2]; exact hyt_in
      by_cases hq0 : q.1.1 = 0
      · simp only [hq0, ↓reduceIte]
        have hq10 : q.1 = 0 := Fin.ext hq0
        have h00 : (⟨0, by omega⟩ : Fin (2 * m + 1)) = 0 := rfl
        rw [decide_eq_true ⟨hq10, hq_in⟩, decide_eq_true ⟨h00, hyc_in⟩]; rfl
      · simp only [hq0, ↓reduceIte]
        have h1f : ¬ (q.1 = 0 ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦
          hq0 (congr_arg Fin.val h0)
        have h2f : ¬ ((⟨2 * ((q.1.1 + 1) / 2), by omega⟩ : Fin (2 * m + 1)) = 0 ∧
            (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦ by
          have := congr_arg Fin.val h0; dsimp at this; omega
        rw [decide_eq_false h1f, decide_eq_false h2f]; rfl
    · simp only [h2, ↓reduceIte, vEdgeMask_apply]
      by_cases hqeq : q = (0, yc)
      · rw [hqeq, Pi.single_eq_same]; simp [hyc_in]
      · rw [bool_single_eq_false hqeq, decide_eq_false_iff_not]
        rintro ⟨hx, hy2⟩
        have hqyc : q.2 = yc := by
          have hqne_yt : q.2.1 ≠ yt.1 := fun h ↦ h2 (Fin.ext h)
          ext; rcases hypair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        exact hqeq (Prod.ext hx hqyc)

/-- Unified single-row action of `rscRowStarsCX` on a right-boundary `X`-edge
`vEdgeMask (Fin.last (2 * m)) y`. -/
private theorem rscRowStarsCX_xAction_right (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (y : Fin (2 * m))
    (hypair : (yc.1 = y.1 ∧ yt.1 = y.1 + 1) ∨ (yc.1 = y.1 + 1 ∧ yt.1 = y.1)) :
    cxLayerXAction (rscRowStarsCX m yc yt true) (vEdgeMask (Fin.last (2 * m)) y) =
      Pi.single (Fin.last (2 * m), yc) true := by
  have hyc_in : yc.1 = y.1 ∨ yc.1 = y.1 + 1 := by rcases hypair with h | h <;> omega
  have hyt_in : yt.1 = y.1 ∨ yt.1 = y.1 + 1 := by rcases hypair with h | h <;> omega
  funext q
  rw [rscRowStarsCX_xAction_apply m yc yt hy true (vEdgeMask (Fin.last (2 * m)) y) q]
  by_cases h1 : q.2 = yc ∧ q.1.1 % 2 = 1
  · rw [dite_eq_left h1]
    have hqne : q ≠ (Fin.last (2 * m), yc) := fun h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
    rw [bool_single_eq_false hqne, vEdgeMask_apply, vEdgeMask_apply]
    simp only [↓reduceIte]
    have h1f : ¬ (q.1 = Fin.last (2 * m) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦ by
      have := congr_arg Fin.val h0; dsimp at this; omega
    have h2f : ¬ ((⟨q.1.1 - 1, by omega⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) ∧
        (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦ by
      have := congr_arg Fin.val h0; dsimp at this; omega
    rw [decide_eq_false h1f, decide_eq_false h2f]; rfl
  · rw [dite_eq_right h1]
    by_cases h2 : q.2 = yt
    · simp only [h2, ↓reduceIte]
      have hqne : q ≠ (Fin.last (2 * m), yc) := fun h ↦
        hy (h2.symm.trans (congr_arg Prod.snd h)).symm
      rw [bool_single_eq_false hqne, vEdgeMask_apply, vEdgeMask_apply]
      have hq2 : q.2.1 = yt.1 := congr_arg Fin.val h2
      have hq_in : q.2.1 = y.1 ∨ q.2.1 = y.1 + 1 := by rw [hq2]; exact hyt_in
      by_cases hqM : q.1.1 = 2 * m
      · have hq1 : q.1 = Fin.last (2 * m) := Fin.ext hqM
        have h2e : (⟨2 * (q.1.1 / 2), by omega⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) :=
          Fin.ext (by dsimp; omega)
        rw [decide_eq_true ⟨hq1, hq_in⟩, decide_eq_true ⟨h2e, hyc_in⟩]; rfl
      · have h1f : ¬ (q.1 = Fin.last (2 * m) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦
          hqM (congr_arg Fin.val h0)
        have h2f : ¬ ((⟨2 * (q.1.1 / 2), by omega⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) ∧
            (yc.1 = y.1 ∨ yc.1 = y.1 + 1)) := fun ⟨h0, _⟩ ↦ by
          have := congr_arg Fin.val h0; dsimp at this; omega
        rw [decide_eq_false h1f, decide_eq_false h2f]; rfl
    · simp only [h2, ↓reduceIte, vEdgeMask_apply]
      by_cases hqeq : q = (Fin.last (2 * m), yc)
      · rw [hqeq, Pi.single_eq_same]; simp [hyc_in]
      · rw [bool_single_eq_false hqeq, decide_eq_false_iff_not]
        rintro ⟨hx, hy2⟩
        have hqyc : q.2 = yc := by
          have hqne_yt : q.2.1 ≠ yt.1 := fun h ↦ h2 (Fin.ext h)
          ext; rcases hypair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        exact hqeq (Prod.ext hx hqyc)

private theorem rscEvenStepCX_ctrl_row (m : ℕ) (k : Fin m)
    {q : RscQubit (2 * m) × RscQubit (2 * m)} (hq : q ∈ rscEvenStepCX m k.1 k.2) :
    q.1.2.1 = k.1 ∨ q.1.2.1 = 2 * m - k.1 := by
  rw [rscEvenStepCX_eq, List.mem_append] at hq
  rcases hq with h | h
  · exact Or.inl (congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ h).2)
  · exact Or.inr (congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ h).2)

private theorem rscEvenDecoupleCX_xAction_of_step (m : ℕ) (k₀ : Fin m)
    (a : RscQubit (2 * m) → Bool) (q₀ : RscQubit (2 * m))
    (hsupp : ∀ q : RscQubit (2 * m), a q = true → k₀.1 ≤ q.2.1 ∧ q.2.1 ≤ 2 * m - k₀.1)
    (hstep : cxLayerXAction (rscEvenStepCX m k₀.1 k₀.2) a = Pi.single q₀ true)
    (hqrow : q₀.2.1 = k₀.1 ∨ q₀.2.1 = 2 * m - k₀.1) :
    cxLayerXAction (rscEvenDecoupleCX m) a = Pi.single q₀ true := by
  rw [rscEvenDecoupleCX_eq]
  refine cxLayerXAction_flatten_ofFn_single (fun k : Fin m ↦ rscEvenStepCX m k.1 k.2) k₀ a
    (Pi.single q₀ true) (fun k hk q hq ↦ ?_) hstep (fun k hk q hq ↦ ?_)
  · by_contra hne
    have htrue : a q.1 = true := by cases h : a q.1 <;> simp_all
    have ⟨hlo, hhi⟩ := hsupp q.1 htrue
    rcases rscEvenStepCX_ctrl_row m k hq with h | h <;> omega
  · refine bool_single_eq_false fun heq ↦ ?_
    have hy1 := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
    rcases rscEvenStepCX_ctrl_row m k hq with h | h <;> rcases hqrow with h' | h' <;> omega

theorem rscEvenDecoupleCX_xAction_bulk (m : ℕ) {p : Fin (2 * m) × Fin (2 * m)}
    (hp : p ∈ rscBulkXIdx (2 * m)) :
    cxLayerXAction (rscEvenDecoupleCX m) (sqMask p.1 p.2) =
      Pi.single (rscEvenBulkXSite m p) true := by
  have hpar : (p.1.1 + p.2.1) % 2 = 0 := mem_rscBulkXIdx.mp hp
  by_cases hlt : p.2.1 < m
  · let k₀ : Fin m := ⟨p.2.1, hlt⟩
    refine rscEvenDecoupleCX_xAction_of_step m k₀ _ _ (fun q hq ↦ ?_) ?_ ?_
    · rw [sqMask_apply, decide_eq_true_eq] at hq; dsimp [k₀]; omega
    · rw [rscEvenStepCX_eq, cxLayerXAction_append]
      have hbot := rscRowStarsCX_xAction_sq m ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega)
        (decide (k₀.1 % 2 = 0)) p.1 p.2 (Or.inl ⟨rfl, rfl⟩)
        (by dsimp [k₀]; exact decide_eq_decide.mpr (by omega))
      have hsite : (if p.1.1 % 2 = 0 then (⟨p.1.1, by omega⟩ : Fin (2 * m + 1))
            else ⟨p.1.1 + 1, by omega⟩, (⟨k₀.1, by omega⟩ : Fin (2 * m + 1))) =
          rscEvenBulkXSite m p := by
        simp [rscEvenBulkXSite, hlt, k₀]
      rw [hbot, hsite]
      refine cxLayerXAction_of_ctrl_false fun q hq ↦ bool_single_eq_false fun heq ↦ ?_
      have hc := congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ hq).2
      have hy1 := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
      simp only [rscEvenBulkXSite, hlt, ↓reduceIte] at hy1; dsimp [k₀] at hc; omega
    · left; simp [rscEvenBulkXSite, hlt, k₀]
  · let k₀ : Fin m := ⟨2 * m - 1 - p.2.1, by omega⟩
    refine rscEvenDecoupleCX_xAction_of_step m k₀ _ _ (fun q hq ↦ ?_) ?_ ?_
    · rw [sqMask_apply, decide_eq_true_eq] at hq; dsimp [k₀]; omega
    · rw [rscEvenStepCX_eq, cxLayerXAction_append]
      have hbot : cxLayerXAction
          (rscRowStarsCX m ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩ (decide (k₀.1 % 2 = 0)))
          (sqMask p.1 p.2) = sqMask p.1 p.2 := by
        refine cxLayerXAction_of_ctrl_false fun q hq ↦ ?_
        have hc := congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ hq).2
        rw [sqMask_apply, decide_eq_false_iff_not]; dsimp [k₀] at hc; omega
      rw [hbot]
      have htop := rscRowStarsCX_xAction_sq m ⟨2 * m - k₀.1, by omega⟩ ⟨2 * m - 1 - k₀.1, by omega⟩
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega)
        (decide (k₀.1 % 2 ≠ 0)) p.1 p.2 (Or.inr ⟨by dsimp [k₀]; omega, by dsimp [k₀]; omega⟩)
        (by dsimp [k₀]; exact decide_eq_decide.mpr (by omega))
      rw [htop]; congr 1
      ext
      · simp [rscEvenBulkXSite]
      · simp only [rscEvenBulkXSite, hlt, ↓reduceIte, k₀]; omega
    · right; simp only [rscEvenBulkXSite, hlt, ↓reduceIte, k₀]; omega

theorem rscEvenDecoupleCX_xAction_left (m : ℕ) {y : Fin (2 * m)}
    (hy : y ∈ rscLeftXIdx (2 * m)) :
    cxLayerXAction (rscEvenDecoupleCX m) (vEdgeMask 0 y) =
      Pi.single (rscEvenLeftXSite m y) true := by
  have hodd : y.1 % 2 = 1 := mem_rscLeftXIdx.mp hy
  by_cases hlt : y.1 < m
  · let k₀ : Fin m := ⟨y.1, hlt⟩
    refine rscEvenDecoupleCX_xAction_of_step m k₀ _ _ (fun q hq ↦ ?_) ?_ ?_
    · rw [vEdgeMask_apply, decide_eq_true_eq] at hq; dsimp [k₀]; omega
    · rw [rscEvenStepCX_eq, cxLayerXAction_append]
      have hrb : decide (k₀.1 % 2 = 0) = false := by dsimp [k₀]; simp; omega
      rw [hrb, rscRowStarsCX_xAction_left m ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega) y (Or.inl ⟨rfl, rfl⟩)]
      have hsite : ((0, ⟨k₀.1, by omega⟩) : RscQubit (2 * m)) = rscEvenLeftXSite m y := by
        simp [rscEvenLeftXSite, hlt, k₀]
      rw [hsite]
      refine cxLayerXAction_of_ctrl_false fun q hq ↦ bool_single_eq_false fun heq ↦ ?_
      have hc := congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ hq).2
      have hy1 := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
      simp only [rscEvenLeftXSite, hlt, ↓reduceIte] at hy1; dsimp [k₀] at hc; omega
    · left; simp [rscEvenLeftXSite, hlt, k₀]
  · let k₀ : Fin m := ⟨2 * m - 1 - y.1, by omega⟩
    refine rscEvenDecoupleCX_xAction_of_step m k₀ _ _ (fun q hq ↦ ?_) ?_ ?_
    · rw [vEdgeMask_apply, decide_eq_true_eq] at hq; dsimp [k₀]; omega
    · rw [rscEvenStepCX_eq, cxLayerXAction_append]
      have hbot : cxLayerXAction
          (rscRowStarsCX m ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩ (decide (k₀.1 % 2 = 0)))
          (vEdgeMask 0 y) = vEdgeMask 0 y := by
        refine cxLayerXAction_of_ctrl_false fun q hq ↦ ?_
        have hc := congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ hq).2
        rw [vEdgeMask_apply, decide_eq_false_iff_not]; dsimp [k₀] at hc; omega
      have hrb : decide (k₀.1 % 2 ≠ 0) = false := by dsimp [k₀]; simp; omega
      rw [hbot, hrb, rscRowStarsCX_xAction_left m ⟨2 * m - k₀.1, by omega⟩
        ⟨2 * m - 1 - k₀.1, by omega⟩
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega) y
        (Or.inr ⟨by dsimp [k₀]; omega, by dsimp [k₀]; omega⟩)]
      congr 1; ext
      · simp [rscEvenLeftXSite]
      · simp only [rscEvenLeftXSite, hlt, ↓reduceIte, k₀]; omega
    · right; simp only [rscEvenLeftXSite, hlt, ↓reduceIte, k₀]; omega

theorem rscEvenDecoupleCX_xAction_right (m : ℕ) {y : Fin (2 * m)}
    (hy : y ∈ rscRightXIdx (2 * m)) :
    cxLayerXAction (rscEvenDecoupleCX m) (vEdgeMask (Fin.last (2 * m)) y) =
      Pi.single (rscEvenRightXSite m y) true := by
  have heven : y.1 % 2 = 0 := by have := mem_rscRightXIdx.mp hy; omega
  by_cases hlt : y.1 < m
  · let k₀ : Fin m := ⟨y.1, hlt⟩
    refine rscEvenDecoupleCX_xAction_of_step m k₀ _ _ (fun q hq ↦ ?_) ?_ ?_
    · rw [vEdgeMask_apply, decide_eq_true_eq] at hq; dsimp [k₀]; omega
    · rw [rscEvenStepCX_eq, cxLayerXAction_append]
      have hrb : decide (k₀.1 % 2 = 0) = true := by dsimp [k₀]; simp [heven]
      rw [hrb, rscRowStarsCX_xAction_right m ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega) y (Or.inl ⟨rfl, rfl⟩)]
      have hsite : ((Fin.last (2 * m), ⟨k₀.1, by omega⟩) : RscQubit (2 * m)) =
          rscEvenRightXSite m y := by
        simp [rscEvenRightXSite, hlt, k₀]
      rw [hsite]
      refine cxLayerXAction_of_ctrl_false fun q hq ↦ bool_single_eq_false fun heq ↦ ?_
      have hc := congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ hq).2
      have hy1 := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
      simp only [rscEvenRightXSite, hlt, ↓reduceIte] at hy1; dsimp [k₀] at hc; omega
    · left; simp [rscEvenRightXSite, hlt, k₀]
  · let k₀ : Fin m := ⟨2 * m - 1 - y.1, by omega⟩
    refine rscEvenDecoupleCX_xAction_of_step m k₀ _ _ (fun q hq ↦ ?_) ?_ ?_
    · rw [vEdgeMask_apply, decide_eq_true_eq] at hq; dsimp [k₀]; omega
    · rw [rscEvenStepCX_eq, cxLayerXAction_append]
      have hbot : cxLayerXAction
          (rscRowStarsCX m ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩ (decide (k₀.1 % 2 = 0)))
          (vEdgeMask (Fin.last (2 * m)) y) = vEdgeMask (Fin.last (2 * m)) y := by
        refine cxLayerXAction_of_ctrl_false fun q hq ↦ ?_
        have hc := congr_arg Fin.val (rscRowStarsCX_mem_ctrl m _ _ _ hq).2
        rw [vEdgeMask_apply, decide_eq_false_iff_not]; dsimp [k₀] at hc; omega
      have hrb : decide (k₀.1 % 2 ≠ 0) = true := by dsimp [k₀]; simp; omega
      rw [hbot, hrb, rscRowStarsCX_xAction_right m ⟨2 * m - k₀.1, by omega⟩
        ⟨2 * m - 1 - k₀.1, by omega⟩
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega) y
        (Or.inr ⟨by dsimp [k₀]; omega, by dsimp [k₀]; omega⟩)]
      congr 1; ext
      · simp [rscEvenRightXSite]
      · simp only [rscEvenRightXSite, hlt, ↓reduceIte, k₀]; omega
    · right; simp only [rscEvenRightXSite, hlt, ↓reduceIte, k₀]; omega

/-- Every site in `rscEvenXSites m` is the image of a unique `X`-stabilizer under
`rscEvenDecoupleCX m`, so conjugating `rscXHam (2 * m)` yields `- ∑ q ∈ rscEvenXSites m, X_q`. -/
theorem rscEvenDecouple_conj_xHam (m : ℕ) :
    cxLayerMatrix (rscEvenDecoupleCX m) * rscXHam (2 * m) *
      (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ =
      - ∑ q ∈ rscEvenXSites m, pauliXAt q := by
  rw [rscXHam_eq, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum]
  congr 1
  have hB : ∑ p ∈ rscBulkXIdx (2 * m),
      cxLayerMatrix (rscEvenDecoupleCX m) * pauliXPow (sqMask p.1 p.2) *
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ =
      ∑ p ∈ rscBulkXIdx (2 * m), pauliXAt (rscEvenBulkXSite m p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_bulk m hp, pauliXAt_eq_pauliXPow]
  have hL : ∑ y ∈ rscLeftXIdx (2 * m),
      cxLayerMatrix (rscEvenDecoupleCX m) * pauliXPow (vEdgeMask 0 y) *
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ =
      ∑ y ∈ rscLeftXIdx (2 * m), pauliXAt (rscEvenLeftXSite m y) :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_left m hy, pauliXAt_eq_pauliXPow]
  have hR : ∑ y ∈ rscRightXIdx (2 * m),
      cxLayerMatrix (rscEvenDecoupleCX m) * pauliXPow (vEdgeMask (Fin.last (2 * m)) y) *
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ =
      ∑ y ∈ rscRightXIdx (2 * m), pauliXAt (rscEvenRightXSite m y) :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_right m hy, pauliXAt_eq_pauliXPow]
  rw [hB, hL, hR]
  let sB := (rscBulkXIdx (2 * m)).image (rscEvenBulkXSite m)
  let sL := (rscLeftXIdx (2 * m)).image (rscEvenLeftXSite m)
  let sR := (rscRightXIdx (2 * m)).image (rscEvenRightXSite m)
  have hinjB : Set.InjOn (rscEvenBulkXSite m) (rscBulkXIdx (2 * m)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := mem_rscBulkXIdx.mp hp₁; have h2 := mem_rscBulkXIdx.mp hp₂
    have hx := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) heq
    have hy := congr_arg (fun q : RscQubit (2 * m) ↦ q.2.1) heq
    simp only [rscEvenBulkXSite] at hx hy
    split_ifs at hx hy <;> (dsimp at hx hy; ext <;> omega)
  have hinjL : Set.InjOn (rscEvenLeftXSite m) (rscLeftXIdx (2 * m)) := by
    intro y₁ _ y₂ _ heq
    have hy := congr_arg (fun q : RscQubit (2 * m) ↦ q.2.1) heq
    simp only [rscEvenLeftXSite] at hy
    split_ifs at hy <;> (dsimp at hy; ext; omega)
  have hinjR : Set.InjOn (rscEvenRightXSite m) (rscRightXIdx (2 * m)) := by
    intro y₁ _ y₂ _ heq
    have hy := congr_arg (fun q : RscQubit (2 * m) ↦ q.2.1) heq
    simp only [rscEvenRightXSite] at hy
    split_ifs at hy <;> (dsimp at hy; ext; omega)
  rw [← Finset.sum_image (f := pauliXAt) hinjB, ← Finset.sum_image (f := pauliXAt) hinjL,
    ← Finset.sum_image (f := pauliXAt) hinjR]
  have hdisjBL : Disjoint sB sL := by
    rw [Finset.disjoint_left]; intro q hqB hqL
    rcases Finset.mem_image.mp hqB with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hqL with ⟨y, hy, heq⟩
    have hpar := mem_rscBulkXIdx.mp hp; have hodd := mem_rscLeftXIdx.mp hy
    have hx := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
    have hyc := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
    simp only [rscEvenBulkXSite, rscEvenLeftXSite] at hx hyc
    split_ifs at hx hyc <;> (simp only [Fin.val_zero] at hx; dsimp at hx hyc; omega)
  have hdisjBR : Disjoint sB sR := by
    rw [Finset.disjoint_left]; intro q hqB hqR
    rcases Finset.mem_image.mp hqB with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hqR with ⟨y, hy, heq⟩
    have hpar := mem_rscBulkXIdx.mp hp; have hodd := mem_rscRightXIdx.mp hy
    have hx := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
    have hyc := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
    simp only [rscEvenBulkXSite, rscEvenRightXSite] at hx hyc
    split_ifs at hx hyc <;> (simp only [Fin.val_last] at hx; dsimp at hx hyc; omega)
  have hdisjLR : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro q hqL hqR
    rcases Finset.mem_image.mp hqL with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hqR with ⟨y₂, hy₂, heq⟩
    have h1 := mem_rscLeftXIdx.mp hy₁; have h2 := mem_rscRightXIdx.mp hy₂
    have hx := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
    have hyc := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq
    simp only [rscEvenLeftXSite, rscEvenRightXSite] at hx hyc
    split_ifs at hyc <;> (simp only [Fin.val_zero, Fin.val_last] at hx; dsimp at hyc; omega)
  rw [← Finset.sum_union hdisjBL,
    ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjBR, hdisjLR⟩)]
  congr 1; ext q
  simp only [Finset.mem_union, sB, sL, sR, Finset.mem_image, mem_rscEvenXSites]
  constructor
  · rintro ((⟨p, hp, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · have := mem_rscBulkXIdx.mp hp
      simp only [rscEvenBulkXSite]; split_ifs <;> (dsimp; omega)
    · simp only [rscEvenLeftXSite, Fin.val_zero]
      exact ⟨trivial, by split_ifs <;> (dsimp; omega)⟩
    · simp only [rscEvenRightXSite, Fin.val_last]
      exact ⟨by omega, by split_ifs <;> (dsimp; omega)⟩
  · rintro ⟨hqx, hqy⟩
    let y' : Fin (2 * m) := if h : q.2.1 < m then ⟨q.2.1, by omega⟩ else ⟨q.2.1 - 1, by omega⟩
    have hy'eq : (if y'.1 < m then (⟨y'.1, by omega⟩ : Fin (2 * m + 1)) else ⟨y'.1 + 1, by omega⟩) =
        q.2 := by
      by_cases hlt : q.2.1 < m
      · simp only [y', hlt, ↓reduceDIte, ↓reduceIte]
      · have hnot : ¬ (q.2.1 - 1 < m) := by omega
        simp only [y', hlt, ↓reduceDIte, hnot, ↓reduceIte]; ext; dsimp; omega
    by_cases hy'even : y'.1 % 2 = 0
    · by_cases hqM : q.1.1 = 2 * m
      · refine Or.inr ⟨y', mem_rscRightXIdx.mpr (by omega), ?_⟩
        exact Prod.ext (Fin.ext (by simp [rscEvenRightXSite, hqM])) hy'eq
      · refine Or.inl (Or.inl ⟨(⟨q.1.1, by omega⟩, y'), mem_rscBulkXIdx.mpr (by dsimp; omega), ?_⟩)
        exact Prod.ext (by simp [rscEvenBulkXSite, hqx]) hy'eq
    · by_cases hq0 : q.1.1 = 0
      · refine Or.inl (Or.inr ⟨y', mem_rscLeftXIdx.mpr (by omega), ?_⟩)
        exact Prod.ext (Fin.ext (by simp [rscEvenLeftXSite, hq0])) hy'eq
      · refine Or.inl (Or.inl ⟨(⟨q.1.1 - 1, by omega⟩, y'),
          mem_rscBulkXIdx.mpr (by dsimp; omega), ?_⟩)
        have hodd : (q.1.1 - 1) % 2 ≠ 0 := by omega
        exact Prod.ext (Fin.ext (by simp only [rscEvenBulkXSite, hodd, ↓reduceIte]; omega))
          hy'eq

/-- Universal `Z`-decoupling theorem for `rscEvenDecoupleCX m`: any `Z`-mask `b` commuting with
all `X`-stabilizers of `rscHamiltonian (2 * m)` is restricted by `rscEvenDecoupleCX m` to
`(rscEvenXSites m)ᶜ`. -/
theorem rscEvenDecoupleCX_zAction_of_commute (m : ℕ) (b : RscQubit (2 * m) → Bool)
    (hB : ∀ p ∈ rscBulkXIdx (2 * m), Commute (pauliXPow (sqMask p.1 p.2)) (pauliZPow b))
    (hL : ∀ y ∈ rscLeftXIdx (2 * m), Commute (pauliXPow (vEdgeMask 0 y)) (pauliZPow b))
    (hR : ∀ y ∈ rscRightXIdx (2 * m),
      Commute (pauliXPow (vEdgeMask (Fin.last (2 * m)) y)) (pauliZPow b)) :
    cxLayerZAction (rscEvenDecoupleCX m) b =
      fun q ↦ if q ∈ rscEvenXSites m then false else b q := by
  funext q
  by_cases hq : q ∈ rscEvenXSites m
  · simp only [hq, ↓reduceIte]
    have ⟨hqx, hqy⟩ := mem_rscEvenXSites.mp hq
    let y' : Fin (2 * m) := if h : q.2.1 < m then ⟨q.2.1, by omega⟩ else ⟨q.2.1 - 1, by omega⟩
    have hy'eq : (if y'.1 < m then (⟨y'.1, by omega⟩ : Fin (2 * m + 1)) else ⟨y'.1 + 1, by omega⟩) =
        q.2 := by
      by_cases hlt : q.2.1 < m
      · simp only [y', hlt, ↓reduceDIte, ↓reduceIte]
      · have hnot : ¬ (q.2.1 - 1 < m) := by omega
        simp only [y', hlt, ↓reduceDIte, hnot, ↓reduceIte]; ext; dsimp; omega
    have hcomm_q : Commute (pauliXAt q) (pauliZPow (cxLayerZAction (rscEvenDecoupleCX m) b)) := by
      have hU := cxLayerMatrix_mem_unitaryGroup (rscEvenDecoupleCX m)
      rw [← cxLayerMatrix_conj_pauliZPow (rscEvenDecoupleCX m) b]
      by_cases hy'even : y'.1 % 2 = 0
      · by_cases hqM : q.1.1 = 2 * m
        · have hyR : y' ∈ rscRightXIdx (2 * m) := mem_rscRightXIdx.mpr (by omega)
          have hsite : rscEvenRightXSite m y' = q :=
            Prod.ext (Fin.ext (by simp [rscEvenRightXSite, hqM])) hy'eq
          have hX : cxLayerMatrix (rscEvenDecoupleCX m) *
              pauliXPow (vEdgeMask (Fin.last (2 * m)) y') *
              (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ = pauliXAt q := by
            rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_right m hyR, hsite,
              pauliXAt_eq_pauliXPow]
          rw [← hX]; exact conj_commute hU (hR y' hyR)
        · have hpB : (⟨q.1.1, by omega⟩, y') ∈ rscBulkXIdx (2 * m) :=
            mem_rscBulkXIdx.mpr (by dsimp; omega)
          have hsite : rscEvenBulkXSite m (⟨q.1.1, by omega⟩, y') = q :=
            Prod.ext (by simp [rscEvenBulkXSite, hqx]) hy'eq
          have hX : cxLayerMatrix (rscEvenDecoupleCX m) *
              pauliXPow (sqMask ⟨q.1.1, by omega⟩ y') *
              (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ = pauliXAt q := by
            rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_bulk m hpB, hsite,
              pauliXAt_eq_pauliXPow]
          rw [← hX]; exact conj_commute hU (hB _ hpB)
      · by_cases hq0 : q.1.1 = 0
        · have hyL : y' ∈ rscLeftXIdx (2 * m) := mem_rscLeftXIdx.mpr (by omega)
          have hsite : rscEvenLeftXSite m y' = q :=
            Prod.ext (Fin.ext (by simp [rscEvenLeftXSite, hq0])) hy'eq
          have hX : cxLayerMatrix (rscEvenDecoupleCX m) * pauliXPow (vEdgeMask 0 y') *
              (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ = pauliXAt q := by
            rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_left m hyL, hsite,
              pauliXAt_eq_pauliXPow]
          rw [← hX]; exact conj_commute hU (hL y' hyL)
        · have hpB : (⟨q.1.1 - 1, by omega⟩, y') ∈ rscBulkXIdx (2 * m) :=
            mem_rscBulkXIdx.mpr (by dsimp; omega)
          have hodd : (q.1.1 - 1) % 2 ≠ 0 := by omega
          have hsite : rscEvenBulkXSite m (⟨q.1.1 - 1, by omega⟩, y') = q :=
            Prod.ext (Fin.ext (by simp only [rscEvenBulkXSite, hodd, ↓reduceIte]; omega))
              hy'eq
          have hX : cxLayerMatrix (rscEvenDecoupleCX m) *
              pauliXPow (sqMask ⟨q.1.1 - 1, by omega⟩ y') *
              (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ = pauliXAt q := by
            rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_bulk m hpB, hsite,
              pauliXAt_eq_pauliXPow]
          rw [← hX]; exact conj_commute hU (hB _ hpB)
    exact (commute_pauliXAt_pauliZPow_iff q _).mp hcomm_q
  · simp only [hq, ↓reduceIte]
    exact cxLayerZAction_apply_of_not_ctrl (fun p hp heq ↦ hq (by
      rw [rscEvenDecoupleCX_eq, List.mem_flatten] at hp
      obtain ⟨seg, hseg, hp⟩ := hp
      rw [List.mem_ofFn] at hseg; obtain ⟨k, rfl⟩ := hseg
      rw [rscEvenStepCX_eq, List.mem_append] at hp
      rw [mem_rscEvenXSites]
      rcases hp with h | h <;>
      · have hc := rscRowStarsCX_mem_ctrl m _ _ _ h
        rw [heq] at hc
        exact ⟨hc.1, by have := congr_arg Fin.val hc.2; dsimp at this; omega⟩)) b

/-- Ground-state (`|0_L⟩`) preparation circuit for even `L = 2 * m` (`main.tex:166-195`):
apply `H` on `rscEvenXSites m`, then `(rscEvenDecoupleCircuit m).adjoint`. It has strict
disjoint-qubit Manhattan-distance-1 depth `≤ 3 * m + 4`. -/
noncomputable def rscEvenZeroLogicalCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m)) :=
  [hadamardLayerOfList (rscEvenXSites m).toList] ++ (rscEvenDecoupleCircuit m).adjoint

/-- The logical state `|0_L⟩ := (rscEvenZeroLogicalCircuit m).matrix *ᵥ (zeroState _).ofLp` is a
`+1` eigenstate of every bulk `X`- and `Z`-stabilizer of `rscHamiltonian (2 * m)`. -/
theorem rscEvenZeroLogical_props (m : ℕ) :
    IsValidLayeredCircuit (rscEvenZeroLogicalCircuit m) ∧
    (rscEvenZeroLogicalCircuit m).depth ≤ 3 * m + 4 ∧
    IsLocalLayeredCircuit rscDist 1 (rscEvenZeroLogicalCircuit m) ∧
    (∀ p ∈ rscBulkXIdx (2 * m),
      pauliXPow (sqMask p.1 p.2) *ᵥ
          ((rscEvenZeroLogicalCircuit m).matrix *ᵥ (zeroState (RscQubit (2 * m))).ofLp) =
        (rscEvenZeroLogicalCircuit m).matrix *ᵥ (zeroState (RscQubit (2 * m))).ofLp) ∧
    (∀ p ∈ rscBulkZIdx (2 * m),
      pauliZPow (sqMask p.1 p.2) *ᵥ
          ((rscEvenZeroLogicalCircuit m).matrix *ᵥ (zeroState (RscQubit (2 * m))).ofLp) =
        (rscEvenZeroLogicalCircuit m).matrix *ᵥ (zeroState (RscQubit (2 * m))).ofLp) := by
  obtain ⟨hvD, hdD, hlD, hmD⟩ := rscEvenDecoupleCircuit_props m
  have hvH : IsValidLayeredCircuit [hadamardLayerOfList (rscEvenXSites m).toList] := by
    rw [isValidLayeredCircuit_iff]; intro L hL
    rw [List.mem_singleton] at hL; subst hL
    exact isDisjointLayer_hadamardLayerOfList (Finset.nodup_toList _)
  have hlH : IsLocalLayeredCircuit rscDist 1 [hadamardLayerOfList (rscEvenXSites m).toList] :=
    isLocalLayeredCircuit_hadamardLayerOfList _
  have hZ_zero : ∀ b : RscQubit (2 * m) → Bool,
      pauliZPow b *ᵥ (zeroState (RscQubit (2 * m))).ofLp = (zeroState (RscQubit (2 * m))).ofLp := by
    intro b; ext x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ ↦ false)
      (fun w _ hw ↦ by rw [zeroState_apply, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
      (by simp)]
    rw [zeroState_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, pauliZPow_apply,
      zeroState_apply]
    have hdot0 : b ⬝ᵥ (fun _ ↦ false) = false := by
      change b ⬝ᵥ 0 = 0; exact dotProduct_zero b
    rw [hdot0, signVal_false, Complex.ofReal_one]
  refine ⟨IsValidLayeredCircuit.append hvH hvD.adjoint, ?_,
    IsLocalLayeredCircuit.append hlH hlD.adjoint, ?_, ?_⟩
  · rw [rscEvenZeroLogicalCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_adjoint]
    simp only [LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]; omega
  · intro p hp
    have hU := cxLayerMatrix_mem_unitaryGroup (rscEvenDecoupleCX m)
    have hUHU :
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * cxLayerMatrix (rscEvenDecoupleCX m) = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hMat : (rscEvenZeroLogicalCircuit m).matrix =
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrix := by
      simp [rscEvenZeroLogicalCircuit, LayeredCircuit.matrix_adjoint, hmD]
    have hconj : cxLayerMatrix (rscEvenDecoupleCX m) * pauliXPow (sqMask p.1 p.2) *
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ = pauliXAt (rscEvenBulkXSite m p) := by
      rw [cxLayerMatrix_conj_pauliXPow, rscEvenDecoupleCX_xAction_bulk m hp, pauliXAt_eq_pauliXPow]
    have hXmul : pauliXPow (sqMask p.1 p.2) * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ =
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * pauliXAt (rscEvenBulkXSite m p) := by
      calc pauliXPow (sqMask p.1 p.2) * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ
          = 1 * pauliXPow (sqMask p.1 p.2) * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ := by simp
        _ = (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ *
              (cxLayerMatrix (rscEvenDecoupleCX m) * pauliXPow (sqMask p.1 p.2) *
                (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ) := by rw [← hUHU]; simp [Matrix.mul_assoc]
        _ = (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * pauliXAt (rscEvenBulkXSite m p) := by
            rw [hconj]
    have hsite_mem : rscEvenBulkXSite m p ∈ (rscEvenXSites m).toList := by
      rw [Finset.mem_toList, mem_rscEvenXSites]
      have := mem_rscBulkXIdx.mp hp
      simp only [rscEvenBulkXSite]; split_ifs <;> (dsimp; omega)
    have hH_unit := (hadamardLayerOfList (rscEvenXSites m).toList).matrix_mem_unitaryGroup
    have hHH : (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ *
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hH_unit
    have hHX : (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
        pauliXAt (rscEvenBulkXSite m p) *
        (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ =
          pauliZAt (rscEvenBulkXSite m p) := by
      rw [pauliXAt_eq_pauliXPow, pauliZAt_eq_pauliZPow]
      refine hadamardLayerOfList_conj_pauliXPow (Finset.nodup_toList _) fun q hq ↦ ?_
      by_cases hqe : q = rscEvenBulkXSite m p
      · exact hqe ▸ hsite_mem
      · rw [bool_single_eq_false hqe] at hq; cases hq
    have hH_self := hadamardLayerOfList_conjTranspose (rscEvenXSites m).toList
    have hXH : pauliXAt (rscEvenBulkXSite m p) *
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix =
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
          pauliZAt (rscEvenBulkXSite m p) := by
      have hHH' : (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrix = 1 := by
        nth_rw 1 [← hH_self]; exact hHH
      calc pauliXAt (rscEvenBulkXSite m p) *
            (hadamardLayerOfList (rscEvenXSites m).toList).matrix
          = (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
              ((hadamardLayerOfList (rscEvenXSites m).toList).matrix *
                pauliXAt (rscEvenBulkXSite m p) *
                (hadamardLayerOfList (rscEvenXSites m).toList).matrix) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHH', Matrix.one_mul]
        _ = (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
              pauliZAt (rscEvenBulkXSite m p) := by
            nth_rw 3 [← hH_self]; rw [hHX]
    rw [hMat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hXmul, Matrix.mul_assoc, hXH,
      ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, pauliZAt_eq_pauliZPow, hZ_zero]
  · intro p hp
    have hU := cxLayerMatrix_mem_unitaryGroup (rscEvenDecoupleCX m)
    have hUHU :
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * cxLayerMatrix (rscEvenDecoupleCX m) = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hMat : (rscEvenZeroLogicalCircuit m).matrix =
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrix := by
      simp [rscEvenZeroLogicalCircuit, LayeredCircuit.matrix_adjoint, hmD]
    have hcomm := rsc_stabilizers_commute (2 * m)
    have hz := rscEvenDecoupleCX_zAction_of_commute m (sqMask p.1 p.2)
      (fun p₁ hp₁ ↦ hcomm.1 p₁ hp₁ p hp)
      (fun y hy ↦ hcomm.2.2.2.1 y hy p hp)
      (fun y hy ↦ hcomm.2.2.2.2.1 y hy p hp)
    let b' : RscQubit (2 * m) → Bool := fun q ↦
      if q ∈ rscEvenXSites m then false else sqMask p.1 p.2 q
    have hZmul : pauliZPow (sqMask p.1 p.2) * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ =
        (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * pauliZPow b' := by
      calc pauliZPow (sqMask p.1 p.2) * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ
          = 1 * pauliZPow (sqMask p.1 p.2) * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ := by simp
        _ = (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ *
              (cxLayerMatrix (rscEvenDecoupleCX m) * pauliZPow (sqMask p.1 p.2) *
                (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ) := by rw [← hUHU]; simp [Matrix.mul_assoc]
        _ = (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * pauliZPow b' := by
            rw [cxLayerMatrix_conj_pauliZPow, hz]
    have hH_unit := (hadamardLayerOfList (rscEvenXSites m).toList).matrix_mem_unitaryGroup
    have hHH : (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ *
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hH_unit
    have hHZ : (hadamardLayerOfList (rscEvenXSites m).toList).matrix * pauliZPow b' *
        (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ = pauliZPow b' :=
      hadamardLayerOfList_conj_pauliZPow_of_disjoint fun q hq ↦ by
        simp [b', Finset.mem_toList.mp hq]
    have hZH : pauliZPow b' * (hadamardLayerOfList (rscEvenXSites m).toList).matrix =
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix * pauliZPow b' := by
      have hHH' : (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hH_unit
      calc pauliZPow b' * (hadamardLayerOfList (rscEvenXSites m).toList).matrix
          = (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
              ((hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ * pauliZPow b' *
                (hadamardLayerOfList (rscEvenXSites m).toList).matrix) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHH', Matrix.one_mul]
        _ = (hadamardLayerOfList (rscEvenXSites m).toList).matrix * pauliZPow b' := by
            congr 1
            calc (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ * pauliZPow b' *
                  (hadamardLayerOfList (rscEvenXSites m).toList).matrix
                = (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ *
                    ((hadamardLayerOfList (rscEvenXSites m).toList).matrix * pauliZPow b' *
                      (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ) *
                    (hadamardLayerOfList (rscEvenXSites m).toList).matrix := by rw [hHZ]
              _ = pauliZPow b' := by
                    simp only [Matrix.mul_assoc]
                    rw [hHH, Matrix.mul_one, ← Matrix.mul_assoc, hHH, Matrix.one_mul]
    rw [hMat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZmul, Matrix.mul_assoc, hZH,
      ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hZ_zero]

end EvenDecouplingAction

end Papers.arxiv_2511_10839
