module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.ContractionGMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neighborly–Coneighborly $g$-Matrix Formula and Positivity

Formalization of Lemma `gjk-nbly` and Appendix A (`sec:proof-gjk-nbly`, `eq:g0k-nbly`,
`eq:gleqjk-nbly`, `eq:gjk-nbly`, and strict positivity) from Streltsova–Wagner
(`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `gMat_zero_of_forall_fCount_eq_zero_isPointed` (`eq:g0k-nbly`): for a $k$-coneighborly
  configuration $V$ and pointed configuration $W$, $g_{0,k}(V \to W) = \binom{k + r - 1}{k}$.
- `sum_gMat_of_forall_fCount_isExtremalSet`, `sum_range_gMat_of_forall_fCount_isExtremalSet`
  (`eq:gleqjk-nbly`): prefix sum identity
  $g_{\le j, k}(V \to W) = \binom{n - k - r + j}{j}\binom{k + r - 1 - j}{k}$.
- `gMat_of_forall_fCount_isExtremalSet`, `gMat_of_forall_fCount_isExtremalSet_of_pos`,
  `gMat_pos_of_forall_fCount_isExtremalSet`, `gMatReal_pos_of_forall_fCount_isExtremalSet`
  (`eq:gjk-nbly` & strict positivity): exact formula and positivity $g_{j,k}(V \to W) > 0$.
- `gMat_of_isConeighborly_isNeighborly`, `gMat_of_isConeighborly_isNeighborly_of_pos`,
  `gMat_pos_of_isConeighborly_isNeighborly`, `gMatReal_pos_of_isConeighborly_isNeighborly`:
  instantiation to `IsConeighborly V` and `IsNeighborly W`.
- `gMat_pos_cocyclicConfig_cyclicConfig`, `gMatReal_pos_cocyclicConfig_cyclicConfig`: explicit
  strict positivity witnesses for `cocyclicConfig (r := r) t₁` and `cyclicConfig (r := r) t₂`
  with `StrictMono t₁`, `StrictMono t₂`.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Appendix A (`eq:g0k-nbly`, L794–804): `gMat_zero_of_forall_fCount_eq_zero_isPointed`.
- Appendix A (`eq:gleqjk-nbly`, L806–843): `sum_gMat_of_forall_fCount_isExtremalSet`,
  `sum_range_gMat_of_forall_fCount_isExtremalSet`.
- Section 3.2 (`gjk-nbly`, L700–705) & Appendix A (`eq:gjk-nbly`, L845–853):
  `gMat_of_forall_fCount_isExtremalSet`, `gMat_pos_of_forall_fCount_isExtremalSet`,
  `gMat_pos_of_isConeighborly_isNeighborly`, `gMat_pos_cocyclicConfig_cyclicConfig`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Binomial Helpers -/

section BinomialHelpers

private lemma sub_mul_choose_succ_left (B k : ℕ) (hk : k ≤ B) :
    (B + 1 - k) * Nat.choose (B + 1) k = (B + 1) * Nat.choose B k := by
  have h1 := Nat.add_one_mul_choose_eq B (B - k)
  have h2 := Nat.choose_symm (by omega : B - k ≤ B)
  have h3 := Nat.choose_symm (by omega : k ≤ B + 1)
  have hsub1 : B - (B - k) = k := by omega
  have hsub2 : B + 1 - k = B - k + 1 := by omega
  rw [hsub1] at h2
  rw [hsub2] at h3
  rw [← h2, h3, ← hsub2] at h1
  linarith

end BinomialHelpers

/-! ### 2. Base Row `eq:g0k-nbly` ($j = 0$) -/

section BaseRowG0k

/-- Base row formula (`eq:g0k-nbly`): for `1 ≤ r ≤ n`, `2 * k + 1 ≤ n - r`, general-position
configurations `V, W` where `f_{s,t}(V) = 0` for `t ≤ k` (`k`-coneighborly) and `W` is pointed,
`g_{0,k}(V → W) = Nat.choose (k + r - 1) k`. -/
theorem gMat_zero_of_forall_fCount_eq_zero_isPointed {n r k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0) (hWp : IsPointed W) :
    gMat V W 0 ⟨k, by omega⟩ = (Nat.choose (k + r - 1) k : ℤ) := by
  induction k generalizing n with
  | zero =>
    have hn : 1 ≤ n := by omega
    have hfW : fCount W 0 0 = 1 := (isPointed_iff_fCount_zero_zero hn).mp hWp
    have hfV : fCount V 0 0 = 0 := hVk 0 0 (le_refl 0)
    have hfg := fCount_sub_eq_gMat hr hrn hV hW 0 0
    have hsum :
        (∑ j : Fin (r + 1), ∑ k' : Fin (n - r + 1),
          if k'.1 ≤ 0 ∧ j.1 + k'.1 ≤ 0 + 0 then
            (Nat.choose j.1 (0 - k'.1) : ℤ) *
              (Nat.choose (r - j.1) (0 + 0 - j.1 - k'.1) : ℤ) * gMat V W j k'
          else 0) = gMat V W 0 ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (n - r + 1))]
        · have hk0 : (⟨0, by omega⟩ : Fin (n - r + 1)) = 0 := Fin.ext rfl
          simp [hk0]
        · intro k' _ hk'0
          have hk'ne : k'.1 ≠ 0 := Fin.val_ne_of_ne hk'0
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro j' _ hj'0
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hj'ne : j'.1 ≠ 0 := Fin.val_ne_of_ne hj'0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum, hfW, hfV] at hfg
    simpa using hfg.symm
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hk' : 2 * k + 1 ≤ n' - r := by omega
      have hk_cur : 2 * k + 1 ≤ (n' + 1) - r := by omega
      let k₀ : Fin (n' - r + 1) := ⟨k, by omega⟩
      have hdel := sum_gMat_deleteConfig hr (by omega : r ≤ n') hV hW (0 : Fin (r + 1)) k₀
      have hsum_del :
          (∑ i : Fin (n' + 1),
            gMat (deleteConfig V i) (deleteConfig W i) 0 (k₀.cast (by omega))) =
          ((n' + 1 : ℕ) : ℤ) * (Nat.choose (k + r - 1) k : ℤ) := by
        have hcongr :
            ∑ i : Fin (n' + 1),
              gMat (deleteConfig V i) (deleteConfig W i) 0 (k₀.cast (by omega)) =
            ∑ _i : Fin (n' + 1), (Nat.choose (k + r - 1) k : ℤ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcast : (k₀.cast (by omega) : Fin (n' - r + 1)) = ⟨k, by omega⟩ := Fin.ext rfl
          rw [hcast]
          exact ih (by omega : r ≤ n') hk' (inGeneralPosition_deleteConfig hV i)
            (inGeneralPosition_deleteConfig hW i) (fCount_deleteConfig_eq_zero_of_le hVk i)
            (isPointed_deleteConfig hWp i)
        rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hcur := ih hrn hk_cur hV hW (fun s t ht ↦ hVk s t (by omega)) hWp
      have hcast1 : ((k₀.castSucc).cast (by omega) : Fin ((n' + 1) - r + 1)) =
          ⟨k, by omega⟩ := Fin.ext rfl
      have hcast2 : ((k₀.succ).cast (by omega) : Fin ((n' + 1) - r + 1)) =
          ⟨k + 1, by omega⟩ := Fin.ext rfl
      have hk₀_val : k₀.1 = k := rfl
      rw [hsum_del, hcast1, hcast2, hk₀_val, hcur] at hdel
      have hbin := Nat.add_one_mul_choose_eq (k + r - 1) k
      have hkr1 : k + r - 1 + 1 = k + r := by omega
      have hkr2 : k + 1 + r - 1 = k + r := by omega
      rw [hkr1] at hbin
      have hbinZ : ((k + r : ℕ) : ℤ) * (Nat.choose (k + r - 1) k : ℤ) =
          ((k : ℤ) + 1) * (Nat.choose (k + 1 + r - 1) (k + 1) : ℤ) := by
        rw [hkr2]
        exact_mod_cast (hbin.trans (mul_comm _ _))
      have hdiff : ((n' + 1 : ℕ) : ℤ) - ((n' + 1 - r - k : ℕ) : ℤ) = ((k + r : ℕ) : ℤ) := by
        omega
      have hmul : ((k : ℤ) + 1) * gMat V W 0 ⟨k + 1, by omega⟩ =
          ((k : ℤ) + 1) * (Nat.choose (k + 1 + r - 1) (k + 1) : ℤ) := by
        calc ((k : ℤ) + 1) * gMat V W 0 ⟨k + 1, by omega⟩
            = (((n' + 1 : ℕ) : ℤ) - ((n' + 1 - r - k : ℕ) : ℤ)) *
                (Nat.choose (k + r - 1) k : ℤ) := by linarith
          _ = ((k + r : ℕ) : ℤ) * (Nat.choose (k + r - 1) k : ℤ) := by rw [hdiff]
          _ = ((k : ℤ) + 1) * (Nat.choose (k + 1 + r - 1) (k + 1) : ℤ) := hbinZ
      exact mul_left_cancel₀ (by omega : ((k : ℤ) + 1) ≠ 0) hmul

end BaseRowG0k

/-! ### 3. Prefix Sum Formula `eq:gleqjk-nbly` -/

section PrefixSumGLeqJk

private lemma sum_contractConfig_prefix_sum_gMat {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : j + 1 ≤ r) (hk : k ≤ n - r) {V W : Fin (n + 1) → Fin (r + 1) → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W) :
    ∑ i : Fin (n + 1), ∑ l : Fin (j + 1),
      gMat (contractConfig V i) (contractConfig W i) ⟨l.1, by omega⟩ ⟨k, by omega⟩ =
    (r + 1 : ℤ) * (∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) +
    ((j : ℤ) + 1) * gMat V W ⟨j + 1, by omega⟩ ⟨k, by omega⟩ := by
  rw [Finset.sum_comm]
  let g : ℕ → ℤ := fun m ↦
    if hm : m < r + 2 then gMat V W ⟨m, hm⟩ ⟨k, by omega⟩ else 0
  have hg_lt : ∀ m (hm : m < r + 2), g m = gMat V W ⟨m, hm⟩ ⟨k, by omega⟩ := fun m hm ↦ by
    dsimp only [g]
    split_ifs
    rfl
  let k' : Fin (n - r + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hterm : ∀ l : Fin (j + 1),
      (∑ i : Fin (n + 1),
        gMat (contractConfig V i) (contractConfig W i) ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
      ((r + 1 : ℤ) - (l.1 : ℤ)) * g l.1 + ((l.1 : ℤ) + 1) * g (l.1 + 1) := fun l ↦ by
    let l' : Fin (r + 1) := ⟨l.1, by omega⟩
    have hc := sum_gMat_contractConfig hr hrn hV hW l' k'
    have hl1 : l'.cast (by rfl) = (⟨l.1, by omega⟩ : Fin (r + 1)) := Fin.ext rfl
    have hk1 : k'.cast (by rfl) = (⟨k, by omega⟩ : Fin (n - r + 1)) := Fin.ext rfl
    have hk2 : k'.cast (show n - r + 1 = (n + 1) - (r + 1) + 1 by omega) =
        (⟨k, by omega⟩ : Fin ((n + 1) - (r + 1) + 1)) := Fin.ext rfl
    have hl2 : l'.castSucc = ⟨l.1, by omega⟩ := Fin.ext rfl
    have hl3 : l'.succ = ⟨l.1 + 1, by omega⟩ := Fin.ext rfl
    rw [hl1, hk1, hk2, hl2, hl3] at hc
    rw [hc, hg_lt l.1 (by omega), hg_lt (l.1 + 1) (by omega)]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  have hsplit :
      (∑ l : Fin (j + 1), (((r + 1 : ℤ) - (l.1 : ℤ)) * g l.1 + ((l.1 : ℤ) + 1) * g (l.1 + 1))) =
      (∑ l : Fin (j + 1), (r + 1 : ℤ) * g l.1) -
      (∑ l : Fin (j + 1), (l.1 : ℤ) * g l.1) +
      (∑ l : Fin (j + 1), ((l.1 : ℤ) + 1) * g (l.1 + 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hS1 : (∑ l : Fin (j + 1), (r + 1 : ℤ) * g l.1) =
      (r + 1 : ℤ) * ∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩ := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ hg_lt l.1 (by omega)
  have hS2 : (∑ l : Fin (j + 1), (l.1 : ℤ) * g l.1) =
      ∑ l : Fin j, ((l.1 : ℤ) + 1) * g (l.1 + 1) := by
    rw [Fin.sum_univ_succ]
    simp
  have hS3 : (∑ l : Fin (j + 1), ((l.1 : ℤ) + 1) * g (l.1 + 1)) =
      (∑ l : Fin j, ((l.1 : ℤ) + 1) * g (l.1 + 1)) + ((j : ℤ) + 1) * g (j + 1) := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hsplit, hS1, hS2, hS3, hg_lt (j + 1) (by omega)]
  ring

/-- Prefix sum formula (`eq:gleqjk-nbly`): for `1 ≤ r ≤ n`, `2 * j + 1 ≤ r`, `2 * k + 1 ≤ n - r`,
and general-position configurations `V, W` where `f_{s,t}(V) = 0` for `t ≤ k` (`k`-coneighborly)
and every `j`-element subset of `W` is extremal (`j`-neighborly),
`∑ l ∈ [0..j], g_{l,k}(V → W) = Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k`. -/
theorem sum_gMat_of_forall_fCount_isExtremalSet {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0)
    (hWj : ∀ U : Finset (Fin n), U.card = j → IsExtremalSet W U) :
    ∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩ =
      ((Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k : ℕ) : ℤ) := by
  induction j generalizing n r with
  | zero =>
    have hn : 1 ≤ n := by omega
    have hWp : IsPointed W :=
      isPointed_of_forall_card_eq_isExtremalSet hrn hn hW hWj (Nat.zero_le n)
    have h0 : (∑ l : Fin 1, gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
        gMat V W 0 ⟨k, by omega⟩ := by
      rw [Fin.sum_univ_one]
      rfl
    rw [h0, gMat_zero_of_forall_fCount_eq_zero_isPointed hr hrn hk hV hW hVk hWp]
    simp
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r' =>
      cases n with
      | zero => omega
      | succ n' =>
        have hr' : 1 ≤ r' := by omega
        have hrn' : r' ≤ n' := by omega
        have hj' : 2 * j + 1 ≤ r' := by omega
        have hk' : 2 * k + 1 ≤ n' - r' := by omega
        have hj_cur : 2 * j + 1 ≤ r' + 1 := by omega
        have hWj_cur : ∀ U : Finset (Fin (n' + 1)), U.card = j → IsExtremalSet W U :=
          isExtremalSet_mono_card hrn hW hWj (by omega) (Nat.le_succ j)
        have hclaim := sum_contractConfig_prefix_sum_gMat hr' hrn'
          (by omega : j + 1 ≤ r') (by omega : k ≤ n' - r') hV hW
        have hsum_con :
            (∑ i : Fin (n' + 1), ∑ l : Fin (j + 1),
              gMat (contractConfig V i) (contractConfig W i) ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
            ((n' + 1 : ℕ) : ℤ) *
              ((Nat.choose (n' - k - r' + j) j * Nat.choose (k + r' - 1 - j) k : ℕ) : ℤ) := by
          have hcongr :
              (∑ i : Fin (n' + 1), ∑ l : Fin (j + 1),
                gMat (contractConfig V i) (contractConfig W i) ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
              ∑ _i : Fin (n' + 1),
                ((Nat.choose (n' - k - r' + j) j * Nat.choose (k + r' - 1 - j) k : ℕ) : ℤ) :=
            Finset.sum_congr rfl fun i _ ↦
              ih hr' hrn' hj' hk' (inGeneralPosition_contractConfig hV i)
                (inGeneralPosition_contractConfig hW i)
                (fCount_contractConfig_eq_zero_of_le hrn' hV hVk i)
                (isExtremalSet_contractConfig_of_card_eq hrn' hW hWj i)
          rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hcur := ih hr hrn hj_cur hk hV hW hVk hWj_cur
        have hcur_eq :
            ((Nat.choose ((n' + 1) - k - (r' + 1) + j) j *
              Nat.choose (k + (r' + 1) - 1 - j) k : ℕ) : ℤ) =
            ((Nat.choose (n' - k - r' + j) j * Nat.choose (k + r' - j) k : ℕ) : ℤ) := by
          congr 2
          · congr 1; omega
        rw [hcur_eq] at hcur
        have hsplit_sum :
            (∑ l : Fin (j + 2), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
            (∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) +
              gMat V W ⟨j + 1, by omega⟩ ⟨k, by omega⟩ := by
          rw [Fin.sum_univ_castSucc]
          rfl
        let C1 : ℕ := Nat.choose (n' - k - r' + j) j
        let C2 : ℕ := Nat.choose (k + r' - 1 - j) k
        let C3 : ℕ := Nat.choose (k + r' - j) k
        have hstep1 :
            ((j : ℤ) + 1) * (∑ l : Fin (j + 2), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
            ((n' + 1 : ℕ) : ℤ) * (C1 : ℤ) * (C2 : ℤ) -
              ((r' - j : ℕ) : ℤ) * (C1 : ℤ) * (C3 : ℤ) := by
          have hrj : ((r' + 1 : ℤ) - ((j : ℤ) + 1)) = ((r' - j : ℕ) : ℤ) := by omega
          calc ((j : ℤ) + 1) * (∑ l : Fin (j + 2), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩)
              = ((j : ℤ) + 1) * (∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) +
                  ((j : ℤ) + 1) * gMat V W ⟨j + 1, by omega⟩ ⟨k, by omega⟩ := by
                    rw [hsplit_sum]; ring
            _ = (∑ i : Fin (n' + 1), ∑ l : Fin (j + 1),
                    gMat (contractConfig V i) (contractConfig W i)
                      ⟨l.1, by omega⟩ ⟨k, by omega⟩) -
                  ((r' + 1 : ℤ) - ((j : ℤ) + 1)) *
                    (∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) := by
                    linarith
            _ = ((n' + 1 : ℕ) : ℤ) * (C1 : ℤ) * (C2 : ℤ) -
                  ((r' - j : ℕ) : ℤ) * (C1 : ℤ) * (C3 : ℤ) := by
                    rw [hsum_con, hcur, hrj]
                    simp only [C1, C2, C3, Nat.cast_mul]
                    ring
        have hbinA : (r' - j) * C3 = (k + r' - j) * C2 := by
          have hb := sub_mul_choose_succ_left (k + r' - 1 - j) k (by omega)
          have he1 : k + r' - 1 - j + 1 - k = r' - j := by omega
          have he2 : k + r' - 1 - j + 1 = k + r' - j := by omega
          rw [he1, he2] at hb
          exact hb
        have hbinB : (n' - k - r' + j + 1) * C1 =
            Nat.choose ((n' + 1) - k - (r' + 1) + (j + 1)) (j + 1) * (j + 1) := by
          have hb := Nat.add_one_mul_choose_eq (n' - k - r' + j) j
          have he : n' - k - r' + j + 1 = (n' + 1) - k - (r' + 1) + (j + 1) := by omega
          rw [← he]
          exact hb
        have hbinAZ : ((r' - j : ℕ) : ℤ) * (C3 : ℤ) = ((k + r' - j : ℕ) : ℤ) * (C2 : ℤ) := by
          exact_mod_cast hbinA
        have hbinBZ : ((n' - k - r' + j + 1 : ℕ) : ℤ) * (C1 : ℤ) =
            (Nat.choose ((n' + 1) - k - (r' + 1) + (j + 1)) (j + 1) : ℤ) * ((j : ℤ) + 1) := by
          exact_mod_cast hbinB
        have hkr_le : k + r' ≤ n' := by omega
        have hnk : k ≤ n' := by omega
        have hnkr : r' ≤ n' - k := by omega
        have hj_le : j ≤ k + r' := by omega
        have hdiff : ((n' + 1 : ℕ) : ℤ) - ((k + r' - j : ℕ) : ℤ) =
            ((n' - k - r' + j + 1 : ℕ) : ℤ) := by
          zify [hkr_le, hnk, hnkr, hj_le]
          ring
        have hC2_eq : C2 = Nat.choose (k + (r' + 1) - 1 - (j + 1)) k := by
          dsimp only [C2]
          congr 1
          omega
        have hmul :
            ((j : ℤ) + 1) * (∑ l : Fin (j + 2), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩) =
            ((j : ℤ) + 1) * ((Nat.choose ((n' + 1) - k - (r' + 1) + (j + 1)) (j + 1) *
              Nat.choose (k + (r' + 1) - 1 - (j + 1)) k : ℕ) : ℤ) := by
          calc ((j : ℤ) + 1) * (∑ l : Fin (j + 2), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩)
              = (C1 : ℤ) * (((n' + 1 : ℕ) : ℤ) * (C2 : ℤ) -
                  ((r' - j : ℕ) : ℤ) * (C3 : ℤ)) := by rw [hstep1]; ring
            _ = (C1 : ℤ) * ((((n' + 1 : ℕ) : ℤ) - ((k + r' - j : ℕ) : ℤ)) * (C2 : ℤ)) := by
                  rw [hbinAZ]; ring
            _ = ((n' - k - r' + j + 1 : ℕ) : ℤ) * (C1 : ℤ) * (C2 : ℤ) := by
                  rw [hdiff]; ring
            _ = (Nat.choose ((n' + 1) - k - (r' + 1) + (j + 1)) (j + 1) : ℤ) *
                  ((j : ℤ) + 1) * (C2 : ℤ) := by rw [hbinBZ]
            _ = ((j : ℤ) + 1) * ((Nat.choose ((n' + 1) - k - (r' + 1) + (j + 1)) (j + 1) *
                  Nat.choose (k + (r' + 1) - 1 - (j + 1)) k : ℕ) : ℤ) := by
                  rw [← hC2_eq, Nat.cast_mul]; ring
        exact mul_left_cancel₀ (by omega : ((j : ℤ) + 1) ≠ 0) hmul

/-- `Finset.range` variant of `sum_gMat_of_forall_fCount_isExtremalSet` (`eq:gleqjk-nbly`). -/
theorem sum_range_gMat_of_forall_fCount_isExtremalSet {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0)
    (hWj : ∀ U : Finset (Fin n), U.card = j → IsExtremalSet W U) :
    (∑ l ∈ Finset.range (j + 1),
      if hl : l < r + 1 then gMat V W ⟨l, hl⟩ ⟨k, by omega⟩ else 0) =
      ((Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k : ℕ) : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range, ← sum_gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW
    hVk hWj]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [show l.1 < r + 1 by omega]

end PrefixSumGLeqJk

/-! ### 4. Main Entry Formula `eq:gjk-nbly`, Positivity, and Cyclic/Cocyclic Witnesses -/

section EntryFormulaAndPositivity

/-- Exact $g$-matrix formula (`eq:gjk-nbly`, all `j` including `j = 0`): for `1 ≤ r ≤ n`,
`2 * j + 1 ≤ r`, `2 * k + 1 ≤ n - r`, and general-position configurations `V, W` where
`f_{s,t}(V) = 0` for `t ≤ k` and every `j`-element subset of `W` is extremal,
`g_{j,k}(V → W) = C(n - k - r + j, j) * C(k + r - 1 - j, k) -`
`(if j = 0 then 0 else C(n - k - r + j - 1, j - 1) * C(k + r - j, k))`. -/
theorem gMat_of_forall_fCount_isExtremalSet {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0)
    (hWj : ∀ U : Finset (Fin n), U.card = j → IsExtremalSet W U) :
    gMat V W ⟨j, by omega⟩ ⟨k, by omega⟩ =
      (Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k : ℤ) -
        (if j = 0 then 0 else
          (Nat.choose (n - k - r + j - 1) (j - 1) * Nat.choose (k + r - j) k : ℤ)) := by
  cases j with
  | zero =>
    have hn : 1 ≤ n := by omega
    have hWp : IsPointed W :=
      isPointed_of_forall_card_eq_isExtremalSet hrn hn hW hWj (Nat.zero_le n)
    have h0 : (⟨0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
    rw [h0, gMat_zero_of_forall_fCount_eq_zero_isPointed hr hrn hk hV hW hVk hWp]
    simp
  | succ j' =>
    have hj' : 2 * j' + 1 ≤ r := by omega
    have hWj' : ∀ U : Finset (Fin n), U.card = j' → IsExtremalSet W U :=
      isExtremalSet_mono_card hrn hW hWj (by omega) (Nat.le_succ j')
    have hs1 := sum_gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW hVk hWj
    have hs2 := sum_gMat_of_forall_fCount_isExtremalSet hr hrn hj' hk hV hW hVk hWj'
    rw [Fin.sum_univ_castSucc] at hs1
    have hcast :
        (∑ l : Fin (j' + 1), gMat V W ⟨l.castSucc.1, by omega⟩ ⟨k, by omega⟩) =
        ∑ l : Fin (j' + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩ := rfl
    have hlast : (⟨(Fin.last (j' + 1)).1, by omega⟩ : Fin (r + 1)) = ⟨j' + 1, by omega⟩ :=
      Fin.ext rfl
    rw [hcast, hlast, hs2] at hs1
    have hsub : gMat V W ⟨j' + 1, by omega⟩ ⟨k, by omega⟩ =
        ((Nat.choose (n - k - r + (j' + 1)) (j' + 1) *
          Nat.choose (k + r - 1 - (j' + 1)) k : ℕ) : ℤ) -
        ((Nat.choose (n - k - r + j') j' * Nat.choose (k + r - 1 - j') k : ℕ) : ℤ) :=
      eq_sub_of_add_eq' hs1
    have heq1 : n - k - r + (j' + 1) - 1 = n - k - r + j' := by omega
    have heq2 : k + r - 1 - j' = k + r - (j' + 1) := by omega
    rw [hsub, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j'), heq1, heq2]
    simp

/-- Exact $g$-matrix formula (`eq:gjk-nbly`) for `1 ≤ j`. -/
theorem gMat_of_forall_fCount_isExtremalSet_of_pos {n r j k : ℕ}
    (hjpos : 1 ≤ j) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0)
    (hWj : ∀ U : Finset (Fin n), U.card = j → IsExtremalSet W U) :
    gMat V W ⟨j, by omega⟩ ⟨k, by omega⟩ =
      (Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k : ℤ) -
        (Nat.choose (n - k - r + j - 1) (j - 1) * Nat.choose (k + r - j) k : ℤ) := by
  rw [gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW hVk hWj,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Strict positivity of `gMat V W ⟨j, _⟩ ⟨k, _⟩` (`gjk-nbly`): `0 < g_{j,k}(V → W)`. -/
theorem gMat_pos_of_forall_fCount_isExtremalSet {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0)
    (hWj : ∀ U : Finset (Fin n), U.card = j → IsExtremalSet W U) :
    0 < gMat V W ⟨j, by omega⟩ ⟨k, by omega⟩ := by
  rw [gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW hVk hWj]
  cases j with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.sub_zero, ↓reduceIte, sub_zero, Nat.cast_one, one_mul]
    exact Int.natCast_pos.mpr (Nat.choose_pos (by omega))
  | succ j' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    let A : ℕ := n - k - r + j'
    let B : ℕ := k + r - 1 - (j' + 1)
    let C : ℕ := r - (j' + 1)
    have hkr_le : k + r ≤ n := by omega
    have hC_pos : 0 < C := by omega
    have hA_pos : 0 < Nat.choose A j' := Nat.choose_pos (by omega)
    have hB_pos : 0 < Nat.choose B k := Nat.choose_pos (by omega)
    have hbin1 : (A + 1) * Nat.choose A j' = Nat.choose (A + 1) (j' + 1) * (j' + 1) :=
      Nat.add_one_mul_choose_eq A j'
    have hbin2 : C * Nat.choose (B + 1) k = (B + 1) * Nat.choose B k := by
      have hb := sub_mul_choose_succ_left B k (by omega)
      have hsub : B + 1 - k = C := by omega
      rwa [hsub] at hb
    have hineq_coeff : (j' + 1) * (B + 1) < (A + 1) * C := by
      have hltC : j' + 1 < C := by dsimp [C]; omega
      have hltk : k < n - r - k := by omega
      have h1 : (j' + 1) * k < C * (n - r - k) := by
        calc (j' + 1) * k
            ≤ C * k := Nat.mul_le_mul_right k (Nat.le_of_lt hltC)
          _ < C * (n - r - k) := Nat.mul_lt_mul_of_pos_left hltk hC_pos
      have hA1 : A + 1 = (n - r - k) + (j' + 1) := by
        dsimp [A]
        zify [show k ≤ n by omega, show r ≤ n - k by omega, show r ≤ n by omega,
          show k ≤ n - r by omega, show k + r ≤ n by omega]
        ring
      have hB1 : B + 1 = k + C := by dsimp [B, C]; omega
      rw [hA1, hB1]
      nlinarith
    have hprod_pos : 0 < Nat.choose A j' * Nat.choose B k := Nat.mul_pos hA_pos hB_pos
    have hmul_lt :
        (Nat.choose (n - k - r + (j' + 1) - 1) ((j' + 1) - 1) *
          Nat.choose (k + r - (j' + 1)) k) * ((j' + 1) * C) <
        (Nat.choose (n - k - r + (j' + 1)) (j' + 1) *
          Nat.choose (k + r - 1 - (j' + 1)) k) * ((j' + 1) * C) := by
      have heA0 : n - k - r + (j' + 1) - 1 = A := by omega
      have heA1 : n - k - r + (j' + 1) = A + 1 := by omega
      have heB0 : k + r - 1 - (j' + 1) = B := by omega
      have heB1 : k + r - (j' + 1) = B + 1 := by omega
      have hej : (j' + 1) - 1 = j' := rfl
      rw [heA0, heA1, heB0, heB1, hej]
      calc (Nat.choose A j' * Nat.choose (B + 1) k) * ((j' + 1) * C)
          = (j' + 1) * (C * Nat.choose (B + 1) k) * Nat.choose A j' := by ring
        _ = (j' + 1) * ((B + 1) * Nat.choose B k) * Nat.choose A j' := by rw [hbin2]
        _ = ((j' + 1) * (B + 1)) * (Nat.choose A j' * Nat.choose B k) := by ring
        _ < ((A + 1) * C) * (Nat.choose A j' * Nat.choose B k) :=
              Nat.mul_lt_mul_of_pos_right hineq_coeff hprod_pos
        _ = ((A + 1) * Nat.choose A j') * C * Nat.choose B k := by ring
        _ = (Nat.choose (A + 1) (j' + 1) * (j' + 1)) * C * Nat.choose B k := by rw [hbin1]
        _ = (Nat.choose (A + 1) (j' + 1) * Nat.choose B k) * ((j' + 1) * C) := by ring
    have hlt :
        Nat.choose (n - k - r + (j' + 1) - 1) ((j' + 1) - 1) * Nat.choose (k + r - (j' + 1)) k <
        Nat.choose (n - k - r + (j' + 1)) (j' + 1) * Nat.choose (k + r - 1 - (j' + 1)) k :=
      Nat.lt_of_mul_lt_mul_right hmul_lt
    omega

/-- Real-valued strict positivity of `gMatReal V W ⟨j, _⟩ ⟨k, _⟩` (`gjk-nbly`). -/
theorem gMatReal_pos_of_forall_fCount_isExtremalSet {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : ∀ s t : ℕ, t ≤ k → fCount V s t = 0)
    (hWj : ∀ U : Finset (Fin n), U.card = j → IsExtremalSet W U) :
    0 < gMatReal V W ⟨j, by omega⟩ ⟨k, by omega⟩ := by
  rw [gMatReal_apply]
  exact Int.cast_pos.mpr (gMat_pos_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW hVk hWj)

/-- Exact $g$-matrix entry formula (`gjk-nbly`) when `V` is coneighborly and `W` is neighborly. -/
theorem gMat_of_isConeighborly_isNeighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (hVc : IsConeighborly V) (hWn : IsNeighborly W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1))
    (hj : 2 * j.1 + 1 ≤ r) (hk : 2 * k.1 + 1 ≤ n - r) :
    gMat V W j k =
      (Nat.choose (n - k.1 - r + j.1) j.1 * Nat.choose (k.1 + r - 1 - j.1) k.1 : ℤ) -
        (if j.1 = 0 then 0 else
          (Nat.choose (n - k.1 - r + j.1 - 1) (j.1 - 1) * Nat.choose (k.1 + r - j.1) k.1 : ℤ)) := by
  have hVk : ∀ s t : ℕ, t ≤ k.1 → fCount V s t = 0 := fun s t ht ↦
    fCount_eq_zero_of_isConeighborly hrn hV hVc (by omega)
  have hWj : ∀ U : Finset (Fin n), U.card = j.1 → IsExtremalSet W U := fun U hU ↦
    isExtremalSet_of_isNeighborly hr hrn hW hWn (by omega)
  have hj_eq : (⟨j.1, by omega⟩ : Fin (r + 1)) = j := Fin.ext rfl
  have hk_eq : (⟨k.1, by omega⟩ : Fin (n - r + 1)) = k := Fin.ext rfl
  rw [← hj_eq, ← hk_eq]
  exact gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW hVk hWj

/-- Exact $g$-matrix entry formula (`gjk-nbly`) for `1 ≤ j.1` when `V` is coneighborly and `W`
is neighborly. -/
theorem gMat_of_isConeighborly_isNeighborly_of_pos {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (hVc : IsConeighborly V) (hWn : IsNeighborly W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1))
    (hjpos : 1 ≤ j.1) (hj : 2 * j.1 + 1 ≤ r) (hk : 2 * k.1 + 1 ≤ n - r) :
    gMat V W j k =
      (Nat.choose (n - k.1 - r + j.1) j.1 * Nat.choose (k.1 + r - 1 - j.1) k.1 : ℤ) -
        (Nat.choose (n - k - r + j.1 - 1) (j.1 - 1) * Nat.choose (k.1 + r - j.1) k.1 : ℤ) := by
  rw [gMat_of_isConeighborly_isNeighborly hr hrn hV hW hVc hWn j k hj hk,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Strict positivity of `gMat V W j k` (`gjk-nbly`) when `V` is coneighborly and `W` is
neighborly (`2 * j.1 + 1 ≤ r`, `2 * k.1 + 1 ≤ n - r`). -/
theorem gMat_pos_of_isConeighborly_isNeighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (hVc : IsConeighborly V) (hWn : IsNeighborly W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1))
    (hj : 2 * j.1 + 1 ≤ r) (hk : 2 * k.1 + 1 ≤ n - r) :
    0 < gMat V W j k := by
  have hVk : ∀ s t : ℕ, t ≤ k.1 → fCount V s t = 0 := fun s t ht ↦
    fCount_eq_zero_of_isConeighborly hrn hV hVc (by omega)
  have hWj : ∀ U : Finset (Fin n), U.card = j.1 → IsExtremalSet W U := fun U hU ↦
    isExtremalSet_of_isNeighborly hr hrn hW hWn (by omega)
  have hj_eq : (⟨j.1, by omega⟩ : Fin (r + 1)) = j := Fin.ext rfl
  have hk_eq : (⟨k.1, by omega⟩ : Fin (n - r + 1)) = k := Fin.ext rfl
  rw [← hj_eq, ← hk_eq]
  exact gMat_pos_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW hVk hWj

/-- Real-valued strict positivity of `gMatReal V W j k` (`gjk-nbly`) when `V` is coneighborly and
`W` is neighborly. -/
theorem gMatReal_pos_of_isConeighborly_isNeighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (hVc : IsConeighborly V) (hWn : IsNeighborly W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1))
    (hj : 2 * j.1 + 1 ≤ r) (hk : 2 * k.1 + 1 ≤ n - r) :
    0 < gMatReal V W j k := by
  rw [gMatReal_apply]
  exact Int.cast_pos.mpr
    (gMat_pos_of_isConeighborly_isNeighborly hr hrn hV hW hVc hWn j k hj hk)

/-- Strict positivity of `gMat (cocyclicConfig (r := r) t₁) (cyclicConfig (r := r) t₂) j k`
for strictly increasing parameter tuples `t₁, t₂ : Fin n → ℝ`. -/
theorem gMat_pos_cocyclicConfig_cyclicConfig {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (j : Fin (r + 1)) (k : Fin (n - r + 1))
    (hj : 2 * j.1 + 1 ≤ r) (hk : 2 * k.1 + 1 ≤ n - r) :
    0 < gMat (cocyclicConfig (r := r) t₁) (cyclicConfig (r := r) t₂) j k :=
  gMat_pos_of_isConeighborly_isNeighborly hr hrn
    (inGeneralPosition_cocyclicConfig r ht₁.injective)
    (inGeneralPosition_cyclicConfig r ht₂.injective)
    (isConeighborly_cocyclicConfig hrn ht₁)
    (isNeighborly_cyclicConfig hr ht₂)
    j k hj hk

/-- Real-valued strict positivity of
`gMatReal (cocyclicConfig (r := r) t₁) (cyclicConfig (r := r) t₂) j k` for strictly increasing
parameter tuples `t₁, t₂ : Fin n → ℝ`. -/
theorem gMatReal_pos_cocyclicConfig_cyclicConfig {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (j : Fin (r + 1)) (k : Fin (n - r + 1))
    (hj : 2 * j.1 + 1 ≤ r) (hk : 2 * k.1 + 1 ≤ n - r) :
    0 < gMatReal (cocyclicConfig (r := r) t₁) (cyclicConfig (r := r) t₂) j k := by
  rw [gMatReal_apply]
  exact Int.cast_pos.mpr
    (gMat_pos_cocyclicConfig_cyclicConfig hr hrn ht₁ ht₂ j k hj hk)

/-- Base row formula (`eq:g0k-nbly`) stated directly in terms of `IsKConeighborly` and
`IsPointed`. -/
theorem gMat_zero_of_isKConeighborly_isPointed {n r k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : IsKConeighborly V k) (hWp : IsPointed W) :
    gMat V W 0 ⟨k, by omega⟩ = (Nat.choose (k + r - 1) k : ℤ) :=
  gMat_zero_of_forall_fCount_eq_zero_isPointed hr hrn hk hV hW
    ((isKConeighborly_def V k).mp hVk) hWp

/-- Prefix-sum formula (`eq:gleqjk-nbly`) stated directly in terms of `IsKConeighborly` and
`IsJNeighborly`. -/
theorem sum_gMat_of_isKConeighborly_isJNeighborly {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : IsKConeighborly V k) (hWj : IsJNeighborly W j) :
    ∑ l : Fin (j + 1), gMat V W ⟨l.1, by omega⟩ ⟨k, by omega⟩ =
      ((Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k : ℕ) : ℤ) :=
  sum_gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW
    ((isKConeighborly_def V k).mp hVk) ((isJNeighborly_def W j).mp hWj)

/-- Exact entry formula (`gjk-nbly`, `eq:gjk-nbly`) stated directly in terms of `IsKConeighborly`
and `IsJNeighborly`. -/
theorem gMat_of_isKConeighborly_isJNeighborly {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : IsKConeighborly V k) (hWj : IsJNeighborly W j) :
    gMat V W ⟨j, by omega⟩ ⟨k, by omega⟩ =
      (Nat.choose (n - k - r + j) j * Nat.choose (k + r - 1 - j) k : ℤ) -
        (if j = 0 then 0 else
          (Nat.choose (n - k - r + j - 1) (j - 1) * Nat.choose (k + r - j) k : ℤ)) :=
  gMat_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW
    ((isKConeighborly_def V k).mp hVk) ((isJNeighborly_def W j).mp hWj)

/-- Strict positivity (`gjk-nbly`, `eq:gjk-nbly`) stated directly in terms of `IsKConeighborly`
and `IsJNeighborly`. -/
theorem gMat_pos_of_isKConeighborly_isJNeighborly {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hj : 2 * j + 1 ≤ r) (hk : 2 * k + 1 ≤ n - r) {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVk : IsKConeighborly V k) (hWj : IsJNeighborly W j) :
    0 < gMat V W ⟨j, by omega⟩ ⟨k, by omega⟩ :=
  gMat_pos_of_forall_fCount_isExtremalSet hr hrn hj hk hV hW
    ((isKConeighborly_def V k).mp hVk) ((isJNeighborly_def W j).mp hWj)

end EntryFormulaAndPositivity

end Papers.arxiv_2504_07752
