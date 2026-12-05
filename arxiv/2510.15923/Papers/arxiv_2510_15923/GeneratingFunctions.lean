module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2510_15923.ProbabilitySpaces

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Generating Functions and Exact Moments for `1^k`-Avoiding Words

This module derives the bivariate generating functions for `1^k`-avoiding binary words and
fixed-first-bit valid words $W_{n,k}$, proves the generating-function expectation and variance
moment identities, and establishes the explicit rational generating functions $A_k, B_k, C_k$ for
the exact mean and variance of $X_n$ and $K_n$ in Lean with standard axioms.

## Main declarations

- **Bivariate generating functions**: `AvoidsOnesRun`, `avoidingWordCount`, `fixedWordCount`,
  `avoidingGF`, `fixedFirstGF`, `DeltaBivar`, `avoidingGF_mul_denom_eq`,
  `toBivarLaurent_avoidingGF`, `fixedFirstGF_eq_one_sub_mul_avoidingGF_sub_one`,
  `toBivarLaurent_fixedFirstGF`, `fixedFirstGF_mul_denom_eq`.
- **Moment identities and exact mean and variance**: `evalYOne`, `derivY`,
  `expectation_and_variance_of_bivarGF`, `bivarRowProbMeasure`, `DeltaPoly`, `seriesAk`,
  `seriesBk`, `seriesCk`, `seriesAk_eq_div_delta`, `seriesAk_eq_div_trinom`,
  `seriesBk_closed_form`, `seriesCk_closed_form`, `exact_mean_and_variance`,
  `example_k2_n3_mean_variance`.

## Source correspondence

- Propositions 3.8, 3.9, 3.11: `avoidingGF_mul_denom_eq`, `toBivarLaurent_avoidingGF`,
  `fixedFirstGF_eq_one_sub_mul_avoidingGF_sub_one`, `toBivarLaurent_fixedFirstGF`,
  `expectation_and_variance_of_bivarGF`.
- Theorem 3.12: `seriesAk_eq_div_delta`, `seriesAk_eq_div_trinom`, `seriesBk_closed_form`,
  `seriesCk_closed_form`, `exact_mean_and_variance`.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

open scoped ENNReal NNReal

/-! ### 3. Bivariate Generating Functions for `1^k`-Avoiding Words -/

/-- Predicate that a binary word `w : Fin n → Fin 2` contains no substring `1^k`. -/
def AvoidsOnesRun {n : ℕ} (k : ℕ) (w : Fin n → Fin 2) : Prop :=
  ∀ (m : ℕ) (_ : m + k ≤ n), ¬ (∀ j : Fin k, w ⟨m + j.1, by have := j.2; omega⟩ = 1)

theorem avoidsOnesRun_iff {n k : ℕ} {w : Fin n → Fin 2} :
    AvoidsOnesRun k w ↔
      ∀ (m : ℕ) (_ : m + k ≤ n), ¬ (∀ j : Fin k, w ⟨m + j.1, by have := j.2; omega⟩ = 1) := by rfl

theorem isValidWord_iff_first_one_and_avoidsOnesRun {n k : ℕ} {w : Fin n → Fin 2} :
    IsValidWord k w ↔ (∃ h : 0 < n, w ⟨0, h⟩ = 1) ∧ AvoidsOnesRun k w := by
  rw [isValidWord_iff, avoidsOnesRun_iff]

/-- Number `a_{n,m}` of binary words of length `n` avoiding `1^k` that contain `m` ones. -/
def avoidingWordCount (k n m : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin 2 // AvoidsOnesRun k w ∧ ∑ i : Fin n, (w i).1 = m}

theorem avoidingWordCount_def (k n m : ℕ) :
    avoidingWordCount k n m =
      Nat.card {w : Fin n → Fin 2 // AvoidsOnesRun k w ∧ ∑ i : Fin n, (w i).1 = m} := by rfl

/-- Number `b_{n,m}` of valid binary words in `W_{n,k}` with `m` ones. -/
def fixedWordCount (k n m : ℕ) : ℕ := Nat.card {w : ValidWord n k // w.onesCount = m}

theorem fixedWordCount_def (k n m : ℕ) :
    fixedWordCount k n m = Nat.card {w : ValidWord n k // w.onesCount = m} := by rfl

private theorem nat_card_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 :=
  Nat.card_eq_zero.mpr (Or.inl h)

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; by_cases hp : p x <;> simp [hp]

@[simp] theorem avoidingWordCount_zero_len {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    avoidingWordCount k 0 m = if m = 0 then 1 else 0 := by
  rw [avoidingWordCount_def]
  by_cases hm : m = 0
  · subst hm; rw [ite_eq_left rfl]
    let _ : Unique {w : Fin 0 → Fin 2 // AvoidsOnesRun k w ∧ ∑ i : Fin 0, (w i).1 = 0} :=
      { default := ⟨Fin.elim0, ⟨fun _ h => by omega, by simp⟩⟩
        uniq := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
    exact Nat.card_unique
  · rw [ite_eq_right hm]
    exact nat_card_of_isEmpty ⟨fun x => hm (by simpa using x.2.2.symm)⟩

theorem avoidingWordCount_eq_zero_of_gt {k n m : ℕ} (hnm : n < m) :
    avoidingWordCount k n m = 0 := by
  rw [avoidingWordCount_def]; refine nat_card_of_isEmpty ⟨fun ⟨w, _, hw⟩ => ?_⟩
  have hle : ∑ i : Fin n, (w i).1 ≤ ∑ _i : Fin n, 1 :=
    Finset.sum_le_sum fun i _ => by have := (w i).2; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

@[simp] theorem fixedWordCount_zero_len (k m : ℕ) : fixedWordCount k 0 m = 0 := by
  rw [fixedWordCount_def]
  exact nat_card_of_isEmpty ⟨fun ⟨w, _⟩ => by obtain ⟨⟨h0, _⟩, _⟩ := isValidWord_iff.mp w.2; omega⟩

@[simp] theorem fixedWordCount_zero_ones (k n : ℕ) : fixedWordCount k n 0 = 0 := by
  rw [fixedWordCount_def]; refine nat_card_of_isEmpty ⟨fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨⟨h0, hw0⟩, _⟩ := isValidWord_iff.mp w.2; rw [ValidWord.onesCount_def] at hw
  let i0 : Fin n := ⟨0, h0⟩
  have hge := Finset.single_le_sum (f := fun i : Fin n => (w.1 i).1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  dsimp [i0] at hge; rw [hw0] at hge; change 1 ≤ _ at hge; omega

theorem fixedWordCount_eq_zero_of_gt {k n m : ℕ} (hnm : n < m) :
    fixedWordCount k n m = 0 := by
  rw [fixedWordCount_def]; refine nat_card_of_isEmpty ⟨fun ⟨w, hw⟩ => ?_⟩
  rw [ValidWord.onesCount_def] at hw
  have hle : ∑ i : Fin n, (w.1 i).1 ≤ ∑ _i : Fin n, 1 :=
    Finset.sum_le_sum fun i _ => by have := (w.1 i).2; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

theorem sum_fixedWordCount (k n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, fixedWordCount k n m = Fintype.card (ValidWord n k) := by
  classical
  have hterm : ∀ m, fixedWordCount k n m =
      (Finset.univ.filter fun w : ValidWord n k => w.onesCount = m).card := fun m => by
    rw [fixedWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hterm]
  rw [← Finset.card_biUnion
    (fun m₁ _ m₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
  have hunion : (Finset.Icc 1 n).biUnion
      (fun m => Finset.univ.filter fun w : ValidWord n k => w.onesCount = m) = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    refine ⟨w.onesCount, ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨⟨h0, hw0⟩, _⟩ := isValidWord_iff.mp w.2; rw [ValidWord.onesCount_def]
      let i0 : Fin n := ⟨0, h0⟩
      have hge := Finset.single_le_sum (f := fun i : Fin n => (w.1 i).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      dsimp [i0] at hge; rw [hw0] at hge; exact hge
    · rw [ValidWord.onesCount_def]
      have hle : ∑ i : Fin n, (w.1 i).1 ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by have := (w.1 i).2; omega
      simpa using hle
  rw [hunion, Finset.card_univ]

private def leadingOnes : {n : ℕ} → (Fin n → Fin 2) → ℕ
  | 0, _ => 0
  | _ + 1, w => if w 0 = 0 then 0 else 1 + leadingOnes (Fin.tail w)

private theorem leadingOnes_le : ∀ {n : ℕ} (w : Fin n → Fin 2), leadingOnes w ≤ n
  | 0, _ => le_rfl
  | _ + 1, w => by
    dsimp [leadingOnes]
    split_ifs
    · exact Nat.zero_le _
    · have := leadingOnes_le (Fin.tail w); omega

private theorem apply_eq_one_of_lt_leadingOnes :
    ∀ {n : ℕ} (w : Fin n → Fin 2) (i : Fin n), i.1 < leadingOnes w → w i = 1
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, w, i, hi => by
    dsimp [leadingOnes] at hi; split_ifs at hi with hw0
    · omega
    · cases i using Fin.cases with
      | zero => have := (w 0).2; exact Fin.ext (by omega)
      | succ j => exact apply_eq_one_of_lt_leadingOnes (Fin.tail w) j (by dsimp at hi; omega)

private theorem le_leadingOnes_of_forall_lt :
    ∀ {d n : ℕ}, d ≤ n → ∀ (w : Fin n → Fin 2), (∀ t : Fin n, t.1 < d → w t = 1) →
      d ≤ leadingOnes w
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, hdn, _, _ => by omega
  | d + 1, _ + 1, hdn, w, hw => by
    have hw0 : w 0 = 1 := hw 0 (Nat.succ_pos d)
    dsimp [leadingOnes]; rw [ite_eq_right (by rw [hw0]; decide)]
    have := le_leadingOnes_of_forall_lt (d := d) (by omega) (Fin.tail w) fun t ht =>
      hw t.succ (by dsimp; omega)
    omega

private theorem leadingOnes_lt_of_avoidsOnesRun {k n : ℕ} {w : Fin n → Fin 2}
    (hw : AvoidsOnesRun k w) : leadingOnes w < k := by
  by_contra hge
  have hkn : k ≤ n := le_trans (by omega) (leadingOnes_le w)
  refine hw 0 (by omega) fun j => apply_eq_one_of_lt_leadingOnes w _ ?_
  dsimp; have := j.2; omega

private theorem avoidsOnesRun_cons_iff {k n : ℕ} (b : Fin 2) (u : Fin n → Fin 2)
    (h0 : ∀ (hkn : k ≤ n + 1),
      ¬ (∀ j : Fin k,
        (Fin.cons (α := fun _ => Fin 2) b u) ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ = 1)) :
    AvoidsOnesRun k (Fin.cons b u) ↔ AvoidsOnesRun k u := by
  refine ⟨fun hw m hmk hall => hw (m + 1) (by omega) fun j => ?_, fun hu m hmk hall => ?_⟩
  · have hidx : (⟨m + 1 + j.1, by have := j.2; omega⟩ : Fin (n + 1)) =
        (⟨m + j.1, by have := j.2; omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
    rw [hidx, Fin.cons_succ]; exact hall j
  · by_cases hm0 : m = 0
    · subst hm0; exact h0 (by omega) fun j => by simpa using hall j
    · refine hu (m - 1) (by omega) fun j => ?_
      have hj := hall j
      have hidx : (⟨m + j.1, by have := j.2; omega⟩ : Fin (n + 1)) =
          (⟨m - 1 + j.1, by have := j.2; omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
      rwa [hidx, Fin.cons_succ] at hj

private theorem avoidsOnesRun_cons_zero_iff {k n : ℕ} (hk : 1 ≤ k) (u : Fin n → Fin 2) :
    AvoidsOnesRun k (Fin.cons 0 u) ↔ AvoidsOnesRun k u :=
  avoidsOnesRun_cons_iff 0 u fun _ hall => by
    have h0 := hall ⟨0, hk⟩
    have hidx : (⟨(⟨0, hk⟩ : Fin k).1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [hidx, Fin.cons_zero] at h0; exact absurd h0 (by decide)

private theorem avoidsOnesRun_cons_one_iff {k n : ℕ} (hk : 1 ≤ k) (u : Fin n → Fin 2)
    (hlead : leadingOnes u + 1 < k) :
    AvoidsOnesRun k (Fin.cons 1 u) ↔ AvoidsOnesRun k u :=
  avoidsOnesRun_cons_iff 1 u fun hkn hall => by
    have hle := le_leadingOnes_of_forall_lt (d := k - 1) (by omega) u fun t ht => by
      have hj := hall ⟨t.1 + 1, by omega⟩
      have hidx : (⟨t.1 + 1, by omega⟩ : Fin (n + 1)) = t.succ := Fin.ext rfl
      rwa [hidx, Fin.cons_succ] at hj
    omega

private theorem cons_tail_eq_of_zero {n : ℕ} (b : Fin 2) (w : Fin (n + 1) → Fin 2)
    (hb : w 0 = b) : Fin.cons b (Fin.tail w) = w := by
  ext i; cases i using Fin.cases with | zero => simp [hb] | succ _ => rfl

private def countWithLeading (k n m r : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin 2 // AvoidsOnesRun k w ∧ (∑ i : Fin n, (w i).1 = m) ∧ leadingOnes w = r}

private theorem countWithLeading_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r n m : ℕ), r < k → countWithLeading k n m r =
      (if n = r ∧ m = r then 1 else 0) +
        (if r + 1 ≤ n ∧ r ≤ m then avoidingWordCount k (n - (r + 1)) (m - r) else 0)
  | 0, 0, m, _ => by
    have h : countWithLeading k 0 m 0 = avoidingWordCount k 0 m := Nat.card_congr
      { toFun := fun w => ⟨w.1, w.2.1, w.2.2.1⟩, invFun := fun w => ⟨w.1, w.2.1, w.2.2, rfl⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h, avoidingWordCount_zero_len hk]; simp
  | 0, n + 1, m, _ => by
    have hw0_of : ∀ (w : Fin (n + 1) → Fin 2), leadingOnes w = 0 → w 0 = 0 := fun w hl => by
      dsimp [leadingOnes] at hl; split_ifs at hl with h0 <;> [exact h0; omega]
    have h : countWithLeading k (n + 1) m 0 = avoidingWordCount k n m := Nat.card_congr
      { toFun := fun w => ⟨Fin.tail w.1, by
          have hw0 := hw0_of w.1 w.2.2.2; have hc := cons_tail_eq_of_zero 0 w.1 hw0
          refine ⟨(avoidsOnesRun_cons_zero_iff hk _).mp (hc ▸ w.2.1), ?_⟩
          have hs := w.2.2.1; rw [Fin.sum_univ_succ, hw0] at hs; simpa [Fin.tail] using hs⟩
        invFun := fun u => ⟨Fin.cons 0 u.1, (avoidsOnesRun_cons_zero_iff hk u.1).mpr u.2.1,
          by rw [Fin.sum_univ_succ]; simpa using u.2.2, by simp [leadingOnes]⟩
        left_inv := fun w => Subtype.ext (cons_tail_eq_of_zero 0 w.1 (hw0_of w.1 w.2.2.2))
        right_inv := fun _ => Subtype.ext (by ext j; rfl) }
    rw [h]; simp
  | r + 1, 0, m, _ => by
    rw [countWithLeading,
      nat_card_of_isEmpty ⟨fun w => by have := w.2.2.2; simp [leadingOnes] at this⟩]; simp
  | r + 1, n + 1, 0, _ => by
    rw [countWithLeading, nat_card_of_isEmpty ⟨fun w => by
      have hl := w.2.2.2; dsimp [leadingOnes] at hl
      have hw0 : w.1 0 ≠ 0 := fun h0 => by simp [h0] at hl
      have hw1 : (w.1 0).1 = 1 := by have := (w.1 0).2; omega
      have hs := w.2.2.1; rw [Fin.sum_univ_succ, hw1] at hs; omega⟩]; simp
  | r + 1, n + 1, m + 1, hrk => by
    have hw1_of : ∀ (w : Fin (n + 1) → Fin 2), leadingOnes w = r + 1 →
        w 0 = 1 ∧ leadingOnes (Fin.tail w) = r := fun w hl => by
      dsimp [leadingOnes] at hl; have hw0 : w 0 ≠ 0 := fun h0 => by simp [h0] at hl
      exact ⟨by have := (w 0).2; exact Fin.ext (by omega), by simp [hw0] at hl; omega⟩
    have hstep : countWithLeading k (n + 1) (m + 1) (r + 1) = countWithLeading k n m r :=
      Nat.card_congr
        { toFun := fun w => ⟨Fin.tail w.1, by
            obtain ⟨hw1, htl⟩ := hw1_of w.1 w.2.2.2; have hc := cons_tail_eq_of_zero 1 w.1 hw1
            refine ⟨(avoidsOnesRun_cons_one_iff hk _ (by omega)).mp (hc ▸ w.2.1), ?_, htl⟩
            have hs := w.2.2.1; rw [Fin.sum_univ_succ, hw1] at hs
            change (1 : ℕ) + ∑ x : Fin n, (Fin.tail w.1 x).1 = m + 1 at hs; omega⟩
          invFun := fun u => ⟨Fin.cons 1 u.1,
            (avoidsOnesRun_cons_one_iff hk u.1 (by rw [u.2.2.2]; exact hrk)).mpr u.2.1,
            by rw [Fin.sum_univ_succ, Fin.cons_zero]
               change 1 + ∑ i : Fin n, (u.1 i).1 = m + 1; have := u.2.2.1; omega,
            by dsimp [leadingOnes, Fin.tail]
               change (if (1 : Fin 2) = 0 then 0 else 1 + leadingOnes u.1) = r + 1
               rw [ite_eq_right (by decide)]; have := u.2.2.2; omega⟩
          left_inv := fun w => Subtype.ext (cons_tail_eq_of_zero 1 w.1 (hw1_of w.1 w.2.2.2).1)
          right_inv := fun _ => Subtype.ext (by ext j; rfl) }
    rw [hstep, countWithLeading_eq hk r n m (by omega)]; congr 1
    · by_cases hnm : n = r ∧ m = r
      · simp [hnm.1, hnm.2]
      · rw [ite_eq_right hnm, ite_eq_right (by omega)]
    · by_cases hc : r + 1 ≤ n ∧ r ≤ m
      · rw [ite_eq_left (by omega : r + 1 + 1 ≤ n + 1 ∧ r + 1 ≤ m + 1), ite_eq_left hc]
        congr 1 <;> omega
      · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- Leading-ones-run decomposition of `avoidingWordCount`: every `1^k`-avoiding word is either
`1^n` (`n < k`) or `1^r 0 u` for a unique `0 ≤ r < k` and `1^k`-avoiding suffix `u`. -/
theorem avoidingWordCount_eq_run_decomp {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) :
    avoidingWordCount k n m =
      (if n < k ∧ m = n then 1 else 0) +
        ∑ r ∈ Finset.range k,
          if r + 1 ≤ n ∧ r ≤ m then avoidingWordCount k (n - (r + 1)) (m - r) else 0 := by
  classical
  have hsum : avoidingWordCount k n m = ∑ r ∈ Finset.range k, countWithLeading k n m r := by
    let S := Finset.univ.filter fun w : Fin n → Fin 2 =>
      AvoidsOnesRun k w ∧ ∑ i : Fin n, (w i).1 = m
    have hS : avoidingWordCount k n m = S.card := by
      rw [avoidingWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hterm : ∀ r, countWithLeading k n m r =
        (S.filter fun w => leadingOnes w = r).card := fun r => by
      rw [countWithLeading, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext w; simp [S, and_assoc]
    rw [hS]; simp_rw [hterm]
    rw [← Finset.card_biUnion
      (fun r₁ _ r₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
    congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hw => ⟨leadingOnes w,
      leadingOnes_lt_of_avoidsOnesRun (Finset.mem_filter.mp hw).2.1, hw, rfl⟩,
      fun ⟨_, _, hw, _⟩ => hw⟩
  rw [hsum, Finset.sum_congr rfl fun r hr => countWithLeading_eq hk r n m (Finset.mem_range.mp hr),
    Finset.sum_add_distrib]
  congr 1
  by_cases hnk : n < k ∧ m = n
  · rw [Finset.sum_eq_single n]
    · simp [hnk.1, hnk.2]
    · intro r _ hrn; simp [Ne.symm hrn, hnk.2]
    · intro hnot; exact absurd (Finset.mem_range.mpr hnk.1) hnot
  · simp only [hnk, ↓reduceIte]; refine Finset.sum_eq_zero fun r hr => ?_
    have := Finset.mem_range.mp hr; rw [ite_eq_right (by omega)]

/-- First-bit decomposition `a_{n+1,m} = a_{n,m} + b_{n+1,m}` (`1 ≤ k`). -/
theorem avoidingWordCount_succ_eq_add_fixedWordCount {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) :
    avoidingWordCount k (n + 1) m = avoidingWordCount k n m + fixedWordCount k (n + 1) m := by
  classical
  let S := Finset.univ.filter fun w : Fin (n + 1) → Fin 2 =>
    AvoidsOnesRun k w ∧ ∑ i : Fin (n + 1), (w i).1 = m
  have hS : avoidingWordCount k (n + 1) m = S.card := by
    rw [avoidingWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hS, ← card_filter_add_not S (fun w => w 0 = 0)]; congr 1
  · have h0a : (S.filter fun w => w 0 = 0).card =
        Nat.card {w : Fin (n + 1) → Fin 2 //
          (AvoidsOnesRun k w ∧ ∑ i : Fin (n + 1), (w i).1 = m) ∧ w 0 = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext w; simp [S]
    have h0b : Nat.card {w : Fin (n + 1) → Fin 2 //
          (AvoidsOnesRun k w ∧ ∑ i : Fin (n + 1), (w i).1 = m) ∧ w 0 = 0} =
        countWithLeading k (n + 1) m 0 := Nat.card_congr
      { toFun := fun w => ⟨w.1, w.2.1.1, w.2.1.2, by dsimp [leadingOnes]; simp [w.2.2]⟩
        invFun := fun w => ⟨w.1, ⟨w.2.1, w.2.2.1⟩, by
          have hl := w.2.2.2; dsimp [leadingOnes] at hl
          split_ifs at hl with hw0 <;> [exact hw0; omega]⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h0a, h0b, countWithLeading_eq hk 0 (n + 1) m hk]; simp
  · have h1 : (S.filter fun w => ¬ w 0 = 0).card =
        Nat.card {w : Fin (n + 1) → Fin 2 //
          (AvoidsOnesRun k w ∧ ∑ i : Fin (n + 1), (w i).1 = m) ∧ ¬ w 0 = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext w; simp [S]
    rw [h1, fixedWordCount_def]
    exact Nat.card_congr
      { toFun := fun w => ⟨⟨w.1, isValidWord_iff_first_one_and_avoidsOnesRun.mpr
          ⟨⟨Nat.succ_pos n, by
            have hlt : (w.1 0).1 < 2 := (w.1 0).2
            have hne : (w.1 0).1 ≠ 0 := fun h0 => w.2.2 (Fin.ext h0)
            exact Fin.ext (by change (w.1 0).1 = 1; omega)⟩, w.2.1.1⟩⟩,
          by rw [ValidWord.onesCount_def]; exact w.2.1.2⟩
        invFun := fun v => ⟨v.1.1, ⟨⟨(isValidWord_iff_first_one_and_avoidsOnesRun.mp v.1.2).2,
          by rw [← ValidWord.onesCount_def]; exact v.2⟩, by
            obtain ⟨h0, hv0⟩ := (isValidWord_iff_first_one_and_avoidsOnesRun.mp v.1.2).1
            change v.1.1 ⟨0, h0⟩ ≠ 0; rw [hv0]; decide⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Formal indeterminate `x` in the bivariate ring `(Polynomial ℝ)⟦X⟧`. -/
abbrev bivarX : PowerSeries (Polynomial ℝ) := PowerSeries.X

theorem bivarX_def : bivarX = PowerSeries.X := rfl

/-- Formal indeterminate `y` in the bivariate ring `(Polynomial ℝ)⟦X⟧`. -/
abbrev bivarY : PowerSeries (Polynomial ℝ) := PowerSeries.C Polynomial.X

theorem bivarY_def : bivarY = PowerSeries.C Polynomial.X := rfl

/-- Bivariate generating function `F_k(x, y)` for binary words avoiding `1^k`. -/
def avoidingGF (k : ℕ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (avoidingWordCount k n m : ℝ)

theorem avoidingGF_def (k : ℕ) : avoidingGF k = PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (avoidingWordCount k n m : ℝ) := by rfl

/-- Bivariate generating function `F_k^{\mathrm{fix}}(x, y)` for valid binary words in `W_{n,k}`. -/
def fixedFirstGF (k : ℕ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 1 n, Polynomial.monomial m (fixedWordCount k n m : ℝ)

theorem fixedFirstGF_def (k : ℕ) : fixedFirstGF k = PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 1 n, Polynomial.monomial m (fixedWordCount k n m : ℝ) := by rfl

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ih]

private theorem poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.eval_add, ih]

@[simp, grind =] theorem coeff_avoidingGF (k n m : ℕ) :
    (PowerSeries.coeff n (avoidingGF k)).coeff m = (avoidingWordCount k n m : ℝ) := by
  rw [avoidingGF_def, PowerSeries.coeff_mk, poly_coeff_sum]
  by_cases hmn : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [Polynomial.coeff_monomial, hjm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero, avoidingWordCount_eq_zero_of_gt (by omega), Nat.cast_zero]
    intro j hj; have := Finset.mem_range.mp hj
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]

@[simp, grind =] theorem coeff_fixedFirstGF (k n m : ℕ) :
    (PowerSeries.coeff n (fixedFirstGF k)).coeff m = (fixedWordCount k n m : ℝ) := by
  rw [fixedFirstGF_def, PowerSeries.coeff_mk, poly_coeff_sum]
  by_cases hmn : 1 ≤ m ∧ m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [Polynomial.coeff_monomial, hjm]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr hmn) hnot
  · rw [Finset.sum_eq_zero]
    · symm; by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [fixedWordCount_eq_zero_of_gt (by omega), Nat.cast_zero]
    · intro j hj; have := Finset.mem_Icc.mp hj
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]

/-- Bivariate characteristic factor `\Delta_k(x, y) = 1 - \sum_{j = 1}^k x^j y^{j - 1}`. -/
def DeltaBivar (k : ℕ) : PowerSeries (Polynomial ℝ) :=
  1 - ∑ j ∈ Finset.Icc 1 k, bivarX ^ j * bivarY ^ (j - 1)

theorem DeltaBivar_def (k : ℕ) :
    DeltaBivar k = 1 - ∑ j ∈ Finset.Icc 1 k, bivarX ^ j * bivarY ^ (j - 1) := by rfl

private theorem coeff_bivarX_pow_mul_bivarY_pow_mul (a b : ℕ) (F : PowerSeries (Polynomial ℝ))
    (n m : ℕ) : (PowerSeries.coeff n (bivarX ^ a * bivarY ^ b * F)).coeff m =
      if a ≤ n ∧ b ≤ m then (PowerSeries.coeff (n - a) F).coeff (m - b) else 0 := by
  have hy : bivarY ^ b = PowerSeries.C (Polynomial.X ^ b) := by rw [bivarY, ← map_pow]
  rw [mul_assoc, hy, PowerSeries.coeff_X_pow_mul']
  by_cases han : a ≤ n
  · simp only [han, true_and, ↓reduceIte, PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  · simp [han]

private theorem coeff_bivarX_pow_mul_bivarY_pow (a b n m : ℕ) :
    (PowerSeries.coeff n (bivarX ^ a * bivarY ^ b)).coeff m =
      if n = a ∧ m = b then 1 else 0 := by
  have h := coeff_bivarX_pow_mul_bivarY_pow_mul a b 1 n m; rw [mul_one] at h; rw [h]
  by_cases hab : a ≤ n ∧ b ≤ m
  · simp only [hab, and_self, ↓reduceIte, PowerSeries.coeff_one]
    by_cases hna : n - a = 0
    · have hna' : n = a := by omega
      rw [ite_eq_left hna]
      by_cases hmb : m - b = 0
      · have hmb' : m = b := by omega
        rw [hmb, AddMonoidAlgebra.coeff_one_zero]; simp [hna', hmb']
      · rw [Polynomial.coeff_one, ite_eq_right hmb, ite_eq_right (by omega)]
    · have hna' : n ≠ a := by omega
      simp [hna, hna']
  · have hne : ¬ (n = a ∧ m = b) := by omega
    simp [hab, hne]

private theorem geom_sum_one_sub {R : Type*} [CommRing R] (u : R) (k : ℕ) :
    (1 - u) * ∑ r ∈ Finset.range k, u ^ r = 1 - u ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem deltaBivar_eq_one_sub_mul_runSum (k : ℕ) :
    DeltaBivar k = 1 - bivarX * ∑ r ∈ Finset.range k, (bivarX * bivarY) ^ r := by
  rw [DeltaBivar_def, Finset.mul_sum]; congr 1
  refine Finset.sum_nbij' (· - 1) (· + 1)
    (fun j hj => by have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
    (fun r hr => by have := Finset.mem_range.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j hj => by have := Finset.mem_Icc.mp hj; omega) (fun _ _ => by omega) (fun j hj => by
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [mul_pow, ← mul_assoc, ← pow_succ', show j - 1 + 1 = j by omega])

/-- Fundamental functional equation `\Delta_k(x, y) F_k(x, y) = \sum_{r = 0}^{k - 1} (x y)^r`. -/
theorem deltaBivar_mul_avoidingGF {k : ℕ} (hk : 1 ≤ k) :
    DeltaBivar k * avoidingGF k = ∑ r ∈ Finset.range k, (bivarX * bivarY) ^ r := by
  set S := ∑ r ∈ Finset.range k, (bivarX * bivarY) ^ r
  suffices h : avoidingGF k = S + bivarX * S * avoidingGF k by
    rw [deltaBivar_eq_one_sub_mul_runSum]; change (1 - bivarX * S) * avoidingGF k = S
    calc
      (1 - bivarX * S) * avoidingGF k = avoidingGF k - bivarX * S * avoidingGF k := by ring
      _ = (S + bivarX * S * avoidingGF k) - bivarX * S * avoidingGF k := by
        conv_lhs => enter [1]; rw [h]
      _ = S := by ring
  ext n m; simp only [map_add, Polynomial.coeff_add, coeff_avoidingGF]
  have hS_coeff : (PowerSeries.coeff n S).coeff m = if n < k ∧ m = n then 1 else 0 := by
    dsimp [S]; rw [map_sum, poly_coeff_sum]
    rw [Finset.sum_congr rfl fun r _ => by rw [mul_pow, coeff_bivarX_pow_mul_bivarY_pow]]
    by_cases hnk : n < k ∧ m = n
    · rw [Finset.sum_eq_single n]
      · simp [hnk.1, hnk.2]
      · intro r _ hrn; simp [Ne.symm hrn, hnk.2]
      · intro hnot; exact absurd (Finset.mem_range.mpr hnk.1) hnot
    · simp only [hnk, ↓reduceIte]; refine Finset.sum_eq_zero fun r hr => ?_
      have := Finset.mem_range.mp hr; rw [ite_eq_right (by omega)]
  have hrec_coeff : (PowerSeries.coeff n (bivarX * S * avoidingGF k)).coeff m =
      ∑ r ∈ Finset.range k,
        if r + 1 ≤ n ∧ r ≤ m then (avoidingWordCount k (n - (r + 1)) (m - r) : ℝ) else 0 := by
    dsimp [S]; rw [Finset.mul_sum, Finset.sum_mul, map_sum, poly_coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← mul_assoc (bivarX : PowerSeries (Polynomial ℝ)), ← pow_succ',
      coeff_bivarX_pow_mul_bivarY_pow_mul]
    split_ifs <;> simp
  rw [hS_coeff, hrec_coeff, avoidingWordCount_eq_run_decomp hk n m]; push_cast; simp

/-- Reduced polynomial-denominator identity `(1 - (1 + y) x + y^k x^{k+1}) F_k(x, y) = 1 - (x y)^k`
(`2 ≤ k`). -/
theorem avoidingGF_mul_reducedDenom_eq {k : ℕ} (hk : 2 ≤ k) :
    (1 - (1 + bivarY) * bivarX + bivarY ^ k * bivarX ^ (k + 1)) * avoidingGF k =
      1 - (bivarX * bivarY) ^ k := by
  have h1 := deltaBivar_mul_avoidingGF (k := k) (by omega)
  have h2 := geom_sum_one_sub (bivarX * bivarY) k
  rw [deltaBivar_eq_one_sub_mul_runSum] at h1
  set S := ∑ r ∈ Finset.range k, (bivarX * bivarY) ^ r
  have h3 := congrArg ((1 - bivarX * bivarY) * ·) h1; rw [h2] at h3
  have hlhs : (1 - bivarX * bivarY) * (1 - bivarX * S) =
      1 - (1 + bivarY) * bivarX + bivarY ^ k * bivarX ^ (k + 1) := by
    calc
      (1 - bivarX * bivarY) * (1 - bivarX * S) =
          1 - bivarX * bivarY - bivarX * ((1 - bivarX * bivarY) * S) := by ring
      _ = 1 - bivarX * bivarY - bivarX * (1 - (bivarX * bivarY) ^ k) := by rw [h2]
      _ = _ := by rw [mul_pow, pow_succ]; ring
  rwa [← mul_assoc, hlhs] at h3

/-- Unreduced bivariate identity `(y - x y^2 - x y + (x y)^{k+1}) F_k(x, y) = y (1 - (x y)^k)` in
`(Polynomial ℝ)⟦X⟧` (`2 ≤ k`). -/
theorem avoidingGF_mul_denom_eq {k : ℕ} (hk : 2 ≤ k) :
    (bivarY - bivarX * bivarY ^ 2 - bivarX * bivarY + (bivarX * bivarY) ^ (k + 1)) *
        avoidingGF k = bivarY * (1 - (bivarX * bivarY) ^ k) := by
  have h := congrArg (bivarY * ·) (avoidingGF_mul_reducedDenom_eq hk)
  rw [← mul_assoc] at h; convert h using 2; rw [mul_pow, pow_succ, pow_succ]; ring

/-- Explicit unit-inverse formula for `avoidingGF k` in `(Polynomial ℝ)⟦X⟧` (`2 ≤ k`). -/
theorem avoidingGF_eq_mul_invOfUnit {k : ℕ} (hk : 2 ≤ k) :
    avoidingGF k = (1 - (bivarX * bivarY) ^ k) *
      PowerSeries.invOfUnit (1 - (1 + bivarY) * bivarX + bivarY ^ k * bivarX ^ (k + 1)) 1 := by
  set U := 1 - (1 + bivarY) * bivarX + bivarY ^ k * bivarX ^ (k + 1)
  have hinv := PowerSeries.mul_invOfUnit U 1 (by simp [U, pow_succ])
  calc
    avoidingGF k = avoidingGF k * (U * PowerSeries.invOfUnit U 1) := by rw [hinv, mul_one]
    _ = (U * avoidingGF k) * PowerSeries.invOfUnit U 1 := by ring
    _ = _ := by rw [avoidingGF_mul_reducedDenom_eq hk]

/-- Canonical ring embedding `(Polynomial ℝ)⟦X⟧ →+* LaurentSeries (RatFunc ℝ)`. -/
def toBivarLaurent : PowerSeries (Polynomial ℝ) →+* LaurentSeries (RatFunc ℝ) :=
  (HahnSeries.ofPowerSeries ℤ (RatFunc ℝ)).comp
    (PowerSeries.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)))

theorem toBivarLaurent_injective : Function.Injective toBivarLaurent := by
  intro f g hfg; ext n m
  have hn := congrArg (fun s : LaurentSeries (RatFunc ℝ) => s.coeff (n : ℤ)) hfg
  simp only [toBivarLaurent, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map] at hn
  exact congrArg (fun p => p.coeff m) (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ) hn)

/-- Indeterminate `x` in the bivariate Laurent field `LaurentSeries (RatFunc ℝ)`. -/
abbrev laurentX : LaurentSeries (RatFunc ℝ) := toBivarLaurent bivarX

/-- Indeterminate `y` in the bivariate Laurent field `LaurentSeries (RatFunc ℝ)`. -/
abbrev laurentY : LaurentSeries (RatFunc ℝ) := toBivarLaurent bivarY

theorem bivarLaurent_denom_ne_zero (k : ℕ) :
    laurentY - laurentX * laurentY ^ 2 - laurentX * laurentY +
      (laurentX * laurentY) ^ (k + 1) ≠ 0 := by
  have hmap : laurentY - laurentX * laurentY ^ 2 - laurentX * laurentY +
      (laurentX * laurentY) ^ (k + 1) = toBivarLaurent
        (bivarY - bivarX * bivarY ^ 2 - bivarX * bivarY + (bivarX * bivarY) ^ (k + 1)) := by
    simp [laurentX, laurentY]
  rw [hmap]; intro h0
  have hd0 := toBivarLaurent_injective (h0.trans (map_zero toBivarLaurent).symm)
  have hc := congrArg PowerSeries.constantCoeff hd0
  simp [bivarX, bivarY, pow_succ, Polynomial.X_ne_zero] at hc

/-- Closed rational form `F_k(x, y) = y (1 - (x y)^k) / (y - x y^2 - x y + (x y)^{k+1})` in
`LaurentSeries (RatFunc ℝ)` (`2 ≤ k`). -/
theorem toBivarLaurent_avoidingGF {k : ℕ} (hk : 2 ≤ k) :
    toBivarLaurent (avoidingGF k) =
      (laurentY * (1 - (laurentX * laurentY) ^ k)) /
        (laurentY - laurentX * laurentY ^ 2 - laurentX * laurentY +
          (laurentX * laurentY) ^ (k + 1)) := by
  rw [eq_div_iff (bivarLaurent_denom_ne_zero k), mul_comm]
  simpa [laurentX, laurentY] using congrArg toBivarLaurent (avoidingGF_mul_denom_eq hk)

/-- Relation `F_k^{\mathrm{fix}}(x, y) = (1 - x) F_k(x, y) - 1` (`1 ≤ k`). -/
theorem fixedFirstGF_eq_one_sub_mul_avoidingGF_sub_one {k : ℕ} (hk : 1 ≤ k) :
    fixedFirstGF k = (1 - bivarX) * avoidingGF k - 1 := by
  suffices h : avoidingGF k = 1 + bivarX * avoidingGF k + fixedFirstGF k by
    calc
      fixedFirstGF k = (1 + bivarX * avoidingGF k + fixedFirstGF k) - bivarX * avoidingGF k - 1 :=
        by ring
      _ = avoidingGF k - bivarX * avoidingGF k - 1 := by conv_lhs => enter [1, 1]; rw [← h]
      _ = (1 - bivarX) * avoidingGF k - 1 := by ring
  ext n m; simp only [map_add, Polynomial.coeff_add, coeff_avoidingGF, coeff_fixedFirstGF]
  cases n with
  | zero =>
    have hX0 : (PowerSeries.coeff 0 (bivarX * avoidingGF k)).coeff m = 0 := by
      rw [bivarX, PowerSeries.coeff_zero_X_mul, Polynomial.coeff_zero]
    rw [hX0, add_zero, fixedWordCount_zero_len, Nat.cast_zero, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one, Polynomial.coeff_one,
      avoidingWordCount_zero_len hk]
    split_ifs <;> simp
  | succ n =>
    have h1 : (PowerSeries.coeff (n + 1) (1 : PowerSeries (Polynomial ℝ))).coeff m = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), Polynomial.coeff_zero]
    have hX : (PowerSeries.coeff (n + 1) (bivarX * avoidingGF k)).coeff m =
        (avoidingWordCount k n m : ℝ) := by
      rw [bivarX, PowerSeries.coeff_succ_X_mul, coeff_avoidingGF]
    rw [h1, zero_add, hX, avoidingWordCount_succ_eq_add_fixedWordCount hk]; push_cast; rfl

/-- Closed rational form `F_k^{\mathrm{fix}}(x, y) = (1 - x) y (1 - (x y)^k) / (y - x y^2 - x y +
(x y)^{k+1}) - 1` in `LaurentSeries (RatFunc ℝ)` (`2 ≤ k`). -/
theorem toBivarLaurent_fixedFirstGF {k : ℕ} (hk : 2 ≤ k) :
    toBivarLaurent (fixedFirstGF k) =
      ((1 - laurentX) * laurentY * (1 - (laurentX * laurentY) ^ k)) /
        (laurentY - laurentX * laurentY ^ 2 - laurentX * laurentY +
          (laurentX * laurentY) ^ (k + 1)) - 1 := by
  rw [fixedFirstGF_eq_one_sub_mul_avoidingGF_sub_one (by omega), map_sub, map_mul, map_sub,
    map_one, toBivarLaurent_avoidingGF hk, mul_div_assoc']; ring

/-- Factored rational identity `F_k^{\mathrm{fix}}(x, y) ((1 - x y) \Delta_k(x, y)) = x y (1 -
(x y)^{k - 1})` in `(Polynomial ℝ)⟦X⟧` (`1 ≤ k`). -/
theorem fixedFirstGF_mul_denom_eq {k : ℕ} (hk : 1 ≤ k) :
    fixedFirstGF k * ((1 - bivarX * bivarY) * DeltaBivar k) =
      bivarX * bivarY * (1 - (bivarX * bivarY) ^ (k - 1)) := by
  have hd := deltaBivar_mul_avoidingGF hk
  set S := ∑ r ∈ Finset.range k, (bivarX * bivarY) ^ r
  have hfix : DeltaBivar k * fixedFirstGF k = S - 1 := by
    rw [fixedFirstGF_eq_one_sub_mul_avoidingGF_sub_one hk]
    calc
      DeltaBivar k * ((1 - bivarX) * avoidingGF k - 1) =
          (1 - bivarX) * (DeltaBivar k * avoidingGF k) - DeltaBivar k := by ring
      _ = (1 - bivarX) * S - (1 - bivarX * S) := by rw [hd, deltaBivar_eq_one_sub_mul_runSum]
      _ = S - 1 := by ring
  calc
    fixedFirstGF k * ((1 - bivarX * bivarY) * DeltaBivar k) =
        (1 - bivarX * bivarY) * (DeltaBivar k * fixedFirstGF k) := by ring
    _ = (1 - bivarX * bivarY) * S - (1 - bivarX * bivarY) := by rw [hfix]; ring
    _ = bivarX * bivarY - (bivarX * bivarY) ^ k := by
      rw [geom_sum_one_sub (bivarX * bivarY) k]; ring
    _ = bivarX * bivarY * (1 - (bivarX * bivarY) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      ring

/-! ### 4. Moment Identities and Exact Rational Mean and Variance -/

/-- Ring homomorphism `(Polynomial ℝ)⟦X⟧ →+* ℝ⟦X⟧` evaluating `y = 1` coefficientwise in `x`. -/
def evalYOne : PowerSeries (Polynomial ℝ) →+* PowerSeries ℝ :=
  PowerSeries.map (Polynomial.evalRingHom 1)

@[simp, grind =] theorem coeff_evalYOne (n : ℕ) (F : PowerSeries (Polynomial ℝ)) :
    PowerSeries.coeff n (evalYOne F) = (PowerSeries.coeff n F).eval 1 := by
  rw [evalYOne, PowerSeries.coeff_map]; rfl

@[simp] theorem constantCoeff_evalYOne (F : PowerSeries (Polynomial ℝ)) :
    PowerSeries.constantCoeff (evalYOne F) = (PowerSeries.constantCoeff F).eval 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evalYOne,
    PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] theorem evalYOne_bivarX : evalYOne bivarX = PowerSeries.X := by
  ext n; simp [bivarX, coeff_evalYOne, PowerSeries.coeff_X]; split_ifs <;> simp

@[simp] theorem evalYOne_bivarY : evalYOne bivarY = 1 := by
  ext n; simp [bivarY, coeff_evalYOne, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- Formal partial derivative `\partial_y` on `(Polynomial ℝ)⟦X⟧`, differentiating each `x^n`
coefficient polynomial with respect to `y`. -/
def derivY : PowerSeries (Polynomial ℝ) →ₗ[ℝ] PowerSeries (Polynomial ℝ) where
  toFun F := PowerSeries.mk fun n => Polynomial.derivative (PowerSeries.coeff n F)
  map_add' F G := by ext n m; simp [map_add]
  map_smul' c F := by ext n m; simp [PowerSeries.coeff_mk]

@[simp, grind =] theorem coeff_derivY (n : ℕ) (F : PowerSeries (Polynomial ℝ)) :
    PowerSeries.coeff n (derivY F) = Polynomial.derivative (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n (fun m => Polynomial.derivative (PowerSeries.coeff m F))

@[simp] theorem derivY_one : derivY 1 = 0 := by
  ext n m; rw [coeff_derivY, map_zero, PowerSeries.coeff_one]; split_ifs <;> simp

@[simp] theorem derivY_natCast (r : ℕ) : derivY (r : PowerSeries (Polynomial ℝ)) = 0 := by
  ext n m; rw [coeff_derivY, map_zero, ← map_natCast PowerSeries.C r, PowerSeries.coeff_C]
  split_ifs <;> simp

@[simp] theorem derivY_bivarX : derivY bivarX = 0 := by
  ext n m; rw [coeff_derivY, map_zero, bivarX, PowerSeries.coeff_X]; split_ifs <;> simp

@[simp] theorem derivY_bivarY : derivY bivarY = 1 := by
  ext n m; rw [coeff_derivY, bivarY, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

theorem derivY_mul (F G : PowerSeries (Polynomial ℝ)) :
    derivY (F * G) = derivY F * G + F * derivY G := by
  ext n m
  rw [coeff_derivY, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Polynomial.derivative_sum]
  simp only [Polynomial.derivative_mul, Finset.sum_add_distrib, coeff_derivY]

theorem derivY_pow (F : PowerSeries (Polynomial ℝ)) (m : ℕ) :
    derivY (F ^ m) = (m : PowerSeries (Polynomial ℝ)) * F ^ (m - 1) * derivY F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', derivY_mul, ih, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m' =>
      push_cast
      calc
        derivY F * F ^ (m' + 1) +
            F * ((((m' : PowerSeries (Polynomial ℝ)) + 1) * F ^ m') * derivY F) =
          derivY F * F ^ (m' + 1) +
            ((m' : PowerSeries (Polynomial ℝ)) + 1) * (F * F ^ m') * derivY F := by ring
        _ = ((m' : PowerSeries (Polynomial ℝ)) + 1 + 1) * F ^ (m' + 1) * derivY F := by
          rw [← pow_succ']; ring

@[simp] theorem derivY_bivarX_pow (m : ℕ) : derivY (bivarX ^ m) = 0 := by
  rw [derivY_pow, derivY_bivarX, mul_zero]

@[simp] theorem derivY_bivarY_pow (m : ℕ) :
    derivY (bivarY ^ m) = (m : PowerSeries (Polynomial ℝ)) * bivarY ^ (m - 1) := by
  rw [derivY_pow, derivY_bivarY, mul_one]

private theorem poly_eval_one_eq_sum (p : Polynomial ℝ) (M : ℕ) (hM : p.natDegree ≤ M) :
    p.eval 1 = ∑ m ∈ Finset.range (M + 1), p.coeff m := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hM)]; simp

private theorem poly_deriv_eval_one_eq_sum (p : Polynomial ℝ) (M : ℕ) (hM : p.natDegree ≤ M) :
    (Polynomial.derivative p).eval 1 = ∑ m ∈ Finset.range (M + 1), (m : ℝ) * p.coeff m := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ _ (M + 1) (Nat.lt_succ_of_le hM)]
  · exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]
  · intro m; simp

private theorem poly_second_moment_eval_one_eq_sum (p : Polynomial ℝ) :
    (Polynomial.derivative (Polynomial.derivative p) + Polynomial.derivative p).eval 1 =
      ∑ m ∈ Finset.range (p.natDegree + 1), (m : ℝ) ^ 2 * p.coeff m := by
  have h1 := poly_deriv_eval_one_eq_sum p p.natDegree le_rfl
  have h2 : (Polynomial.derivative (Polynomial.derivative p)).eval 1 =
      ∑ m ∈ Finset.range (p.natDegree + 1), (m : ℝ) * ((m : ℝ) - 1) * p.coeff m := by
    rw [poly_deriv_eval_one_eq_sum (Polynomial.derivative p) p.natDegree
      (le_trans (Polynomial.natDegree_derivative_le p) (Nat.sub_le _ _))]
    cases hd : p.natDegree with
    | zero => simp
    | succ d =>
      rw [Finset.sum_range_succ]
      have htop : (Polynomial.derivative p).coeff (d + 1) = 0 := by
        rw [Polynomial.coeff_derivative, p.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [htop, mul_zero, add_zero,
        Finset.sum_range_succ' (fun m => (m : ℝ) * ((m : ℝ) - 1) * p.coeff m)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative]; push_cast; ring
  rw [Polynomial.eval_add, h2, h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Expectation and variance identities for any probability space `(Ω, μ)` and measurable
`ℕ`-valued statistic `Y` whose distribution matches row `n` of a bivariate generating function
`F(x, y)`. -/
theorem expectation_and_variance_of_bivarGF {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (Y : Ω → ℕ) (hY : Measurable Y) (F : PowerSeries (Polynomial ℝ)) (n : ℕ)
    (hlaw : ∀ m : ℕ,
      μ.real {ω | Y ω = m} = (PowerSeries.coeff n F).coeff m / PowerSeries.coeff n (evalYOne F)) :
    (∫ ω, (Y ω : ℝ) ∂μ =
      PowerSeries.coeff n (evalYOne (derivY F)) / PowerSeries.coeff n (evalYOne F)) ∧
    (ProbabilityTheory.variance (fun ω => (Y ω : ℝ)) μ =
      PowerSeries.coeff n (evalYOne (derivY (derivY F) + derivY F)) /
        PowerSeries.coeff n (evalYOne F) -
      (∫ ω, (Y ω : ℝ) ∂μ) ^ 2) := by
  set p := PowerSeries.coeff n F; set M := p.natDegree
  have hcompl_zero : μ {ω | M < Y ω} = 0 := by
    have hunion : {ω | M < Y ω} = ⋃ m : {k : ℕ // M < k}, {ω | Y ω = m.1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun h => ⟨Y ω, h, rfl⟩, fun ⟨m, hm, heq⟩ => heq ▸ hm⟩
    rw [hunion]; refine MeasureTheory.measure_iUnion_null fun m => ?_
    rw [← MeasureTheory.measureReal_eq_zero_iff, hlaw m.1,
      p.coeff_eq_zero_of_natDegree_lt m.2, zero_div]
  have hae_g : ∀ (g : ℕ → ℝ), ∀ᵐ ω ∂μ, g (Y ω) =
      ∑ m ∈ Finset.range (M + 1), Set.indicator {x | Y x = m} (fun _ => g m) ω := fun g => by
    have hae_le : ∀ᵐ ω ∂μ, Y ω ≤ M := by
      rw [MeasureTheory.ae_iff]; refine MeasureTheory.measure_mono_null (fun ω h => ?_) hcompl_zero
      change ¬ Y ω ≤ M at h; change M < Y ω; omega
    filter_upwards [hae_le] with ω hle
    rw [Finset.sum_eq_single (Y ω)]
    · simp
    · intro m _ hm; simp [Set.indicator, Ne.symm hm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hmeas_eq : ∀ m : ℕ, MeasurableSet {ω : Ω | Y ω = m} :=
    fun m => hY (measurableSet_singleton m)
  have hint_range : ∀ (g : ℕ → ℝ) (K : ℕ),
      MeasureTheory.Integrable
        (fun ω => ∑ m ∈ Finset.range K, Set.indicator {x | Y x = m} (fun _ => g m) ω) μ ∧
      ∫ ω, (∑ m ∈ Finset.range K, Set.indicator {x | Y x = m} (fun _ => g m) ω) ∂μ =
        ∑ m ∈ Finset.range K, g m * μ.real {ω | Y ω = m} := by
    intro g K; induction K with
    | zero => simp
    | succ K ih =>
      have hiK := (MeasureTheory.integrable_const (μ := μ) (g K)).indicator (hmeas_eq K)
      refine ⟨?_, ?_⟩
      · have heq : (fun ω => ∑ m ∈ Finset.range (K + 1),
              Set.indicator {x | Y x = m} (fun _ => g m) ω) =
            (fun ω => ∑ m ∈ Finset.range K, Set.indicator {x | Y x = m} (fun _ => g m) ω) +
              Set.indicator {x | Y x = K} (fun _ => g K) := by ext ω; simp [Finset.sum_range_succ]
        rw [heq]; exact ih.1.add hiK
      · simp_rw [Finset.sum_range_succ]
        rw [MeasureTheory.integral_add ih.1 hiK, ih.2,
          MeasureTheory.integral_indicator_const _ (hmeas_eq K), smul_eq_mul, mul_comm]
  have hmean : ∫ ω, (Y ω : ℝ) ∂μ =
      PowerSeries.coeff n (evalYOne (derivY F)) / PowerSeries.coeff n (evalYOne F) := by
    rw [MeasureTheory.integral_congr_ae (hae_g fun m => (m : ℝ)), (hint_range _ _).2]
    simp_rw [hlaw, ← mul_div_assoc, ← Finset.sum_div]; congr 1
    rw [coeff_evalYOne, coeff_derivY, poly_deriv_eval_one_eq_sum p M le_rfl]
  have hmemLp : MeasureTheory.MemLp (fun ω => (Y ω : ℝ)) 2 μ := by
    refine MeasureTheory.MemLp.of_bound
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hY).aestronglyMeasurable (M : ℝ) ?_
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun ω hnot => ?_) hcompl_zero
    change ¬ ‖(Y ω : ℝ)‖ ≤ (M : ℝ) at hnot
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Y ω)), not_le] at hnot
    exact Nat.cast_lt.mp hnot
  refine ⟨hmean, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hmemLp]; congr 1
  change (∫ ω, (Y ω : ℝ) ^ 2 ∂μ) = _
  rw [MeasureTheory.integral_congr_ae (hae_g fun m => (m : ℝ) ^ 2), (hint_range _ _).2]
  simp_rw [hlaw, ← mul_div_assoc, ← Finset.sum_div]; congr 1
  rw [coeff_evalYOne, map_add, coeff_derivY, coeff_derivY, poly_second_moment_eval_one_eq_sum p]

/-- Canonical discrete probability measure on `ℕ` induced by nonnegative row `n` of a bivariate
generating function `F(x, y)` with positive row sum `[x^n] F(x, 1) > 0`. -/
def bivarRowProbMeasure (F : PowerSeries (Polynomial ℝ)) (n : ℕ)
    (hnonneg : ∀ m, 0 ≤ (PowerSeries.coeff n F).coeff m)
    (hpos : 0 < PowerSeries.coeff n (evalYOne F)) : MeasureTheory.Measure ℕ :=
  (PMF.ofFinset
    (fun m => ENNReal.ofReal ((PowerSeries.coeff n F).coeff m / PowerSeries.coeff n (evalYOne F)))
    (Finset.range ((PowerSeries.coeff n F).natDegree + 1))
    (by
      have hne : (PowerSeries.coeff n F).eval 1 ≠ 0 := by
        have := hpos.ne'; rwa [coeff_evalYOne] at this
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => div_nonneg (hnonneg m) hpos.le,
        ← Finset.sum_div, coeff_evalYOne, ← poly_eval_one_eq_sum _ _ le_rfl,
        div_self hne, ENNReal.ofReal_one])
    (fun m hm => by
      have hgt : (PowerSeries.coeff n F).natDegree < m := by rw [Finset.mem_range] at hm; omega
      rw [(PowerSeries.coeff n F).coeff_eq_zero_of_natDegree_lt hgt, zero_div,
        ENNReal.ofReal_zero])).toMeasure

instance instIsProbabilityMeasureBivarRowProbMeasure (F : PowerSeries (Polynomial ℝ)) (n : ℕ)
    (hnonneg : ∀ m, 0 ≤ (PowerSeries.coeff n F).coeff m)
    (hpos : 0 < PowerSeries.coeff n (evalYOne F)) :
    MeasureTheory.IsProbabilityMeasure (bivarRowProbMeasure F n hnonneg hpos) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp] theorem bivarRowProbMeasure_real_singleton (F : PowerSeries (Polynomial ℝ)) (n : ℕ)
    (hnonneg : ∀ m, 0 ≤ (PowerSeries.coeff n F).coeff m)
    (hpos : 0 < PowerSeries.coeff n (evalYOne F)) (m : ℕ) :
    (bivarRowProbMeasure F n hnonneg hpos).real {m} =
      (PowerSeries.coeff n F).coeff m / PowerSeries.coeff n (evalYOne F) := by
  rw [bivarRowProbMeasure, MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ m (measurableSet_singleton m), PMF.ofFinset_apply,
    ENNReal.toReal_ofReal (div_nonneg (hnonneg m) hpos.le)]

/-- Mean and variance of the canonical row distribution `bivarRowProbMeasure`. -/
theorem expectation_and_variance_bivarRowProbMeasure (F : PowerSeries (Polynomial ℝ)) (n : ℕ)
    (hnonneg : ∀ m, 0 ≤ (PowerSeries.coeff n F).coeff m)
    (hpos : 0 < PowerSeries.coeff n (evalYOne F)) :
    (∫ m : ℕ, (m : ℝ) ∂(bivarRowProbMeasure F n hnonneg hpos) =
      PowerSeries.coeff n (evalYOne (derivY F)) / PowerSeries.coeff n (evalYOne F)) ∧
    (ProbabilityTheory.variance (fun m : ℕ => (m : ℝ)) (bivarRowProbMeasure F n hnonneg hpos) =
      PowerSeries.coeff n (evalYOne (derivY (derivY F) + derivY F)) /
        PowerSeries.coeff n (evalYOne F) -
      (∫ m : ℕ, (m : ℝ) ∂(bivarRowProbMeasure F n hnonneg hpos)) ^ 2) :=
  expectation_and_variance_of_bivarGF (bivarRowProbMeasure F n hnonneg hpos) id measurable_id F n
    fun m => by simp

/-- Characteristic power series factor `\Delta_k(x) = 1 - \sum_{j = 1}^k x^j` in `ℝ⟦X⟧`. -/
def DeltaPoly (k : ℕ) : PowerSeries ℝ := 1 - ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j

theorem DeltaPoly_def (k : ℕ) :
    DeltaPoly k = 1 - ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j := by rfl

/-- Zeroth-moment specialization `A_k(x) = F_k^{\mathrm{fix}}(x, 1)` in `ℝ⟦X⟧`. -/
def seriesAk (k : ℕ) : PowerSeries ℝ := evalYOne (fixedFirstGF k)

theorem seriesAk_def (k : ℕ) : seriesAk k = evalYOne (fixedFirstGF k) := by rfl

/-- First-moment specialization `B_k(x) = \partial_y F_k^{\mathrm{fix}}(x, 1)` in `ℝ⟦X⟧`. -/
def seriesBk (k : ℕ) : PowerSeries ℝ := evalYOne (derivY (fixedFirstGF k))

theorem seriesBk_def (k : ℕ) : seriesBk k = evalYOne (derivY (fixedFirstGF k)) := by rfl

/-- Second-moment specialization `C_k(x) = (\partial_y^2 F_k^{\mathrm{fix}} + \partial_y
F_k^{\mathrm{fix}})(x, 1)` in `ℝ⟦X⟧`. -/
def seriesCk (k : ℕ) : PowerSeries ℝ :=
  evalYOne (derivY (derivY (fixedFirstGF k)) + derivY (fixedFirstGF k))

theorem seriesCk_def (k : ℕ) :
    seriesCk k = evalYOne (derivY (derivY (fixedFirstGF k)) + derivY (fixedFirstGF k)) := by rfl

@[simp] theorem evalYOne_deltaBivar (k : ℕ) : evalYOne (DeltaBivar k) = DeltaPoly k := by
  rw [DeltaBivar_def, DeltaPoly_def]; simp

theorem one_sub_X_mul_deltaPoly (k : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℝ)) * DeltaPoly k =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ (k + 1) := by
  let X : PowerSeries ℝ := PowerSeries.X
  rw [← evalYOne_deltaBivar, deltaBivar_eq_one_sub_mul_runSum]
  simp only [map_sub, map_one, map_mul, map_sum, map_pow, evalYOne_bivarX, evalYOne_bivarY, mul_one]
  change (1 - X) * (1 - X * ∑ r ∈ Finset.range k, X ^ r) = 1 - 2 * X + X ^ (k + 1)
  calc
    (1 - X) * (1 - X * ∑ r ∈ Finset.range k, X ^ r) =
        1 - X - X * ((1 - X) * ∑ r ∈ Finset.range k, X ^ r) := by ring
    _ = 1 - X - X * (1 - X ^ k) := by rw [geom_sum_one_sub X k]
    _ = 1 - 2 * X + X ^ (k + 1) := by rw [pow_succ]; ring

@[simp] theorem constantCoeff_deltaPoly (k : ℕ) :
    PowerSeries.constantCoeff (DeltaPoly k) = 1 := by
  rw [DeltaPoly_def, map_sub, map_one, map_sum]
  have hz : ∑ x ∈ Finset.Icc 1 k, PowerSeries.constantCoeff (PowerSeries.X ^ x : PowerSeries ℝ) =
      0 := Finset.sum_eq_zero fun j hj => by
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [show j = (j - 1) + 1 by omega, pow_succ, map_mul, PowerSeries.constantCoeff_X, mul_zero]
  rw [hz, sub_zero]

@[simp] theorem constantCoeff_one_sub_X_mul_deltaPoly (k : ℕ) :
    PowerSeries.constantCoeff ((1 - PowerSeries.X) * DeltaPoly k) = 1 := by simp

/-- Explicit rational closed form `A_k(x) = (x - x^k) ((1 - x) \Delta_k(x))⁻¹` in `ℝ⟦X⟧` (`2 ≤ k`).
-/
theorem seriesAk_eq_div_delta {k : ℕ} (hk : 2 ≤ k) :
    seriesAk k =
      (PowerSeries.X - PowerSeries.X ^ k) * ((1 - PowerSeries.X) * DeltaPoly k)⁻¹ := by
  have hne : PowerSeries.constantCoeff ((1 - PowerSeries.X) * DeltaPoly k) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hne, seriesAk_def]
  have h := congrArg evalYOne (fixedFirstGF_mul_denom_eq (k := k) (by omega))
  simp only [map_mul, map_sub, map_one, map_pow, evalYOne_bivarX, evalYOne_bivarY,
    evalYOne_deltaBivar, mul_one] at h
  rw [h]; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  ring

/-- Expanded rational closed form `A_k(x) = (x - x^k) (1 - 2x + x^{k+1})⁻¹` in `ℝ⟦X⟧` (`2 ≤ k`).
-/
theorem seriesAk_eq_div_trinom {k : ℕ} (hk : 2 ≤ k) :
    seriesAk k =
      (PowerSeries.X - PowerSeries.X ^ k) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ (k + 1))⁻¹ :=
  by rw [seriesAk_eq_div_delta hk, one_sub_X_mul_deltaPoly k]

/-- Literal field-quotient form of `A_k(x)` in `LaurentSeries ℝ` (`2 ≤ k`). -/
theorem ofPowerSeries_seriesAk_eq_div {k : ℕ} (hk : 2 ≤ k) :
    HahnSeries.ofPowerSeries ℤ ℝ (seriesAk k) =
      HahnSeries.ofPowerSeries ℤ ℝ (PowerSeries.X - PowerSeries.X ^ k) /
        HahnSeries.ofPowerSeries ℤ ℝ (1 - 2 * PowerSeries.X + PowerSeries.X ^ (k + 1)) := by
  set D : PowerSeries ℝ := 1 - 2 * PowerSeries.X + PowerSeries.X ^ (k + 1)
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simp [D, pow_succ]
  have hD_laur : HahnSeries.ofPowerSeries ℤ ℝ D ≠ 0 := fun h =>
    hD0 (by rw [HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)]; simp)
  rw [eq_div_iff hD_laur, ← map_mul, seriesAk_eq_div_trinom hk, mul_assoc,
    PowerSeries.inv_mul_cancel D hD0, mul_one]

private theorem evalYOne_derivY_deltaBivar {k : ℕ} :
    evalYOne (derivY (DeltaBivar k)) =
      -∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * PowerSeries.X ^ (r + 1) := by
  rw [DeltaBivar_def, map_sub, derivY_one, zero_sub, map_neg, map_sum, map_sum]; congr 1
  have hbij : ∑ j ∈ Finset.Icc 1 k, evalYOne (derivY (bivarX ^ j * bivarY ^ (j - 1))) =
      ∑ r ∈ Finset.range k, (r : PowerSeries ℝ) * PowerSeries.X ^ (r + 1) :=
    Finset.sum_nbij' (· - 1) (· + 1)
      (fun j hj => by have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
      (fun r hr => by have := Finset.mem_range.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j hj => by have := Finset.mem_Icc.mp hj; omega) (fun _ _ => by omega) (fun j hj => by
        have := (Finset.mem_Icc.mp hj).1
        rw [derivY_mul, derivY_bivarX_pow, zero_mul, zero_add, derivY_bivarY_pow]
        simp only [map_mul, map_pow, map_natCast, evalYOne_bivarX, evalYOne_bivarY, one_pow,
          mul_one, show j - 1 + 1 = j by omega]; ring)
  rw [hbij]; symm
  refine Finset.sum_subset (fun r hr => by
    have := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by omega)) fun r hr hnot => ?_
  have := Finset.mem_range.mp hr
  have hr0 : r = 0 := by rw [Finset.mem_Icc] at hnot; omega
  subst hr0; simp

private theorem evalYOne_derivY_derivY_deltaBivar {k : ℕ} :
    evalYOne (derivY (derivY (DeltaBivar k))) =
      -∑ r ∈ Finset.Icc 2 (k - 1),
          (r : PowerSeries ℝ) * ((r : PowerSeries ℝ) - 1) * PowerSeries.X ^ (r + 1) := by
  rw [DeltaBivar_def, map_sub, derivY_one, zero_sub, map_neg, map_neg, map_sum, map_sum, map_sum]
  congr 1
  have hbij : ∑ j ∈ Finset.Icc 1 k, evalYOne (derivY (derivY (bivarX ^ j * bivarY ^ (j - 1)))) =
      ∑ r ∈ Finset.range k,
        (r : PowerSeries ℝ) * ((r : PowerSeries ℝ) - 1) * PowerSeries.X ^ (r + 1) :=
    Finset.sum_nbij' (· - 1) (· + 1)
      (fun j hj => by have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
      (fun r hr => by have := Finset.mem_range.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j hj => by have := Finset.mem_Icc.mp hj; omega) (fun _ _ => by omega) (fun j hj => by
        have hj1 := (Finset.mem_Icc.mp hj).1
        by_cases hj2 : j ≤ 2
        · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp [derivY_mul]
        · rw [derivY_mul, derivY_bivarX_pow, zero_mul, zero_add, derivY_bivarY_pow]
          have hinner :
              bivarX ^ j * (((j - 1 : ℕ) : PowerSeries (Polynomial ℝ)) * bivarY ^ (j - 1 - 1)) =
                (((j - 1 : ℕ) : PowerSeries (Polynomial ℝ)) * bivarX ^ j) * bivarY ^ (j - 2) := by
            rw [show j - 1 - 1 = j - 2 by omega]; ring
          rw [hinner, derivY_mul, derivY_mul, derivY_natCast, zero_mul, derivY_bivarX_pow, mul_zero,
            add_zero, zero_mul, zero_add, derivY_bivarY_pow]
          simp only [map_mul, map_pow, map_natCast, evalYOne_bivarX, evalYOne_bivarY, one_pow,
            mul_one, show j - 1 + 1 = j by omega]
          have hsub : (((j - 2 : ℕ) : PowerSeries ℝ)) = ((j - 1 : ℕ) : PowerSeries ℝ) - 1 := by
            rw [show j - 1 = (j - 2) + 1 by omega, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          rw [hsub]; ring)
  rw [hbij]; symm
  refine Finset.sum_subset (fun r hr => by
    have := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by omega)) fun r hr hnot => ?_
  have := Finset.mem_range.mp hr; rw [Finset.mem_Icc] at hnot
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp

private theorem quotient_derivY_relations {F N V : PowerSeries (Polynomial ℝ)} (hFV : F * V = N) :
    (derivY F * V ^ 2 = derivY N * V - N * derivY V) ∧
    (derivY (derivY F) * V ^ 3 =
      derivY (derivY N) * V ^ 2 - N * derivY (derivY V) * V -
        2 * derivY N * V * derivY V + 2 * N * (derivY V) ^ 2) := by
  have hd1 : derivY F * V ^ 2 = derivY N * V - N * derivY V := by
    have hleib := congrArg derivY hFV; rw [derivY_mul] at hleib
    calc
      derivY F * V ^ 2 = (derivY F * V + F * derivY V) * V - (F * V) * derivY V := by ring
      _ = derivY N * V - N * derivY V := by rw [hleib, hFV]
  refine ⟨hd1, ?_⟩
  have hleib2 := congrArg derivY hd1
  have hV2 : derivY (V ^ 2) = 2 * V * derivY V := by rw [sq, derivY_mul]; ring
  rw [derivY_mul, hV2, map_sub, derivY_mul, derivY_mul] at hleib2
  calc
    derivY (derivY F) * V ^ 3 =
        (derivY (derivY F) * V ^ 2 + derivY F * (2 * V * derivY V)) * V -
          2 * (derivY F * V ^ 2) * derivY V := by ring
    _ = (derivY (derivY N) * V + derivY N * derivY V -
          (derivY N * derivY V + N * derivY (derivY V))) * V -
          2 * (derivY N * V - N * derivY V) * derivY V := by rw [hleib2, hd1]
    _ = _ := by ring

private def numBivar (k : ℕ) : PowerSeries (Polynomial ℝ) :=
  bivarX * bivarY - bivarX ^ k * bivarY ^ k
private def denBivar (k : ℕ) : PowerSeries (Polynomial ℝ) := (1 - bivarX * bivarY) * DeltaBivar k

private theorem fixedFirstGF_mul_denBivar {k : ℕ} (hk : 2 ≤ k) :
    fixedFirstGF k * denBivar k = numBivar k := by
  rw [denBivar, numBivar, fixedFirstGF_mul_denom_eq (by omega), mul_pow]
  conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ', pow_succ']
  ring

private theorem evalYOne_NV_derivs {k : ℕ} (hk : 2 ≤ k) :
    let X : PowerSeries ℝ := PowerSeries.X
    (evalYOne (numBivar k) = X - X ^ k) ∧
    (evalYOne (denBivar k) = (1 - X) * DeltaPoly k) ∧
    (evalYOne (derivY (numBivar k)) = X - (k : PowerSeries ℝ) * X ^ k) ∧
    (evalYOne (derivY (derivY (numBivar k))) =
      -(k : PowerSeries ℝ) * ((k : PowerSeries ℝ) - 1) * X ^ k) ∧
    (evalYOne (derivY (denBivar k)) =
      -X * DeltaPoly k - (1 - X) * ∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * X ^ (r + 1)) ∧
    (evalYOne (derivY (derivY (denBivar k))) =
      (1 - X) * (-∑ r ∈ Finset.Icc 2 (k - 1),
          (r : PowerSeries ℝ) * ((r : PowerSeries ℝ) - 1) * X ^ (r + 1)) +
        2 * X * ∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * X ^ (r + 1)) := by
  intro X
  have hdN_expr : derivY (numBivar k) =
      bivarX - ((k : PowerSeries (Polynomial ℝ)) * bivarX ^ k) * bivarY ^ (k - 1) := by
    rw [numBivar, map_sub, derivY_mul, derivY_bivarX, zero_mul, zero_add, derivY_bivarY, mul_one,
      derivY_mul, derivY_bivarX_pow, zero_mul, zero_add, derivY_bivarY_pow]; ring
  have hdV_expr : derivY (denBivar k) =
      -bivarX * DeltaBivar k + (1 - bivarX * bivarY) * derivY (DeltaBivar k) := by
    rw [denBivar, derivY_mul]; congr 2
    rw [map_sub, derivY_one, zero_sub, derivY_mul, derivY_bivarX, zero_mul, zero_add,
      derivY_bivarY, mul_one]
  refine ⟨by simp [numBivar, X], by simp [denBivar, X], by rw [hdN_expr]; simp [X], ?_, ?_, ?_⟩
  · rw [hdN_expr, map_sub, derivY_bivarX, zero_sub, map_neg, derivY_mul, derivY_mul,
      derivY_natCast, zero_mul, derivY_bivarX_pow, mul_zero, add_zero, zero_mul, zero_add,
      derivY_bivarY_pow, show k - 1 - 1 = k - 2 by omega]
    simp only [map_mul, map_pow, map_natCast, evalYOne_bivarX, evalYOne_bivarY, one_pow, mul_one, X]
    have hsub : (((k - 1 : ℕ) : PowerSeries ℝ)) = (k : PowerSeries ℝ) - 1 := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [hsub]; ring
  · rw [hdV_expr, map_add, map_mul, map_mul, evalYOne_deltaBivar, evalYOne_derivY_deltaBivar]
    simp only [map_neg, map_sub, map_one, map_mul, evalYOne_bivarX, evalYOne_bivarY, mul_one, X]
    ring
  · have hddV : derivY (derivY (denBivar k)) =
        (1 - bivarX * bivarY) * derivY (derivY (DeltaBivar k)) -
          2 * bivarX * derivY (DeltaBivar k) := by
      rw [hdV_expr, map_add, derivY_mul, derivY_mul]
      have h1 : derivY (-bivarX) = 0 := by rw [map_neg, derivY_bivarX, neg_zero]
      have h2 : derivY (1 - bivarX * bivarY) = -bivarX := by
        rw [map_sub, derivY_one, zero_sub, derivY_mul]; simp
      rw [h1, h2]; ring
    rw [hddV, map_sub, map_mul, map_mul, evalYOne_derivY_derivY_deltaBivar,
      evalYOne_derivY_deltaBivar]
    simp only [map_sub, map_one, map_mul, evalYOne_bivarX, evalYOne_bivarY, mul_one,
      show evalYOne 2 = 2 from map_ofNat evalYOne 2, X]
    ring

/-- Explicit closed form of `B_k(x)` in `ℝ⟦X⟧` (`2 ≤ k`). -/
theorem seriesBk_closed_form {k : ℕ} (hk : 2 ≤ k) :
    let X : PowerSeries ℝ := PowerSeries.X
    seriesBk k =
      (((1 - X) * DeltaPoly k) ^ 2)⁻¹ *
        ((X - (k : PowerSeries ℝ) * X ^ k) * (1 - X) * DeltaPoly k -
          (X - X ^ k) *
            (-X * DeltaPoly k -
              (1 - X) * ∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * X ^ (r + 1))) := by
  intro X
  obtain ⟨hd1, _⟩ := quotient_derivY_relations (fixedFirstGF_mul_denBivar hk)
  obtain ⟨hN1, hV1, hdN1, _, hdV1, _⟩ := evalYOne_NV_derivs hk
  have heval := congrArg evalYOne hd1; simp only [map_mul, map_pow, map_sub] at heval
  rw [← seriesBk_def, hV1, hdN1, hN1, hdV1] at heval
  have hne : PowerSeries.constantCoeff (((1 - X) * DeltaPoly k) ^ 2) ≠ 0 := by simp [X]
  rw [mul_comm ((((1 - X) * DeltaPoly k) ^ 2)⁻¹), PowerSeries.eq_mul_inv_iff_mul_eq hne]
  change seriesBk k * ((1 - PowerSeries.X) * DeltaPoly k) ^ 2 = _; rw [heval]; ring

/-- Explicit closed form of `C_k(x)` in `ℝ⟦X⟧` (`2 ≤ k`). -/
theorem seriesCk_closed_form {k : ℕ} (hk : 2 ≤ k) :
    let X : PowerSeries ℝ := PowerSeries.X
    seriesCk k =
      (((1 - X) * DeltaPoly k) ^ 3)⁻¹ *
        ((-(k : PowerSeries ℝ) * ((k : PowerSeries ℝ) - 1) * X ^ k) * ((1 - X) * DeltaPoly k) ^ 2 -
          (X - X ^ k) *
            ((1 - X) *
                (-∑ r ∈ Finset.Icc 2 (k - 1),
                    (r : PowerSeries ℝ) * ((r : PowerSeries ℝ) - 1) * X ^ (r + 1)) +
              2 * X * ∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * X ^ (r + 1)) *
            (1 - X) * DeltaPoly k -
          2 * (X - (k : PowerSeries ℝ) * X ^ k) * (1 - X) * DeltaPoly k *
            (-X * DeltaPoly k -
              (1 - X) * ∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * X ^ (r + 1)) +
          2 * (X - X ^ k) *
            (-X * DeltaPoly k -
              (1 - X) * ∑ r ∈ Finset.Icc 1 (k - 1), (r : PowerSeries ℝ) * X ^ (r + 1)) ^ 2) +
        seriesBk k := by
  intro X
  obtain ⟨_, hd2⟩ := quotient_derivY_relations (fixedFirstGF_mul_denBivar hk)
  obtain ⟨hN1, hV1, hdN1, hddN1, hdV1, hddV1⟩ := evalYOne_NV_derivs hk
  have heval := congrArg evalYOne hd2
  simp only [map_add, map_sub, map_mul, map_pow,
    show evalYOne 2 = 2 from map_ofNat evalYOne 2] at heval
  rw [hddN1, hdN1, hddV1, hdV1, hN1, hV1] at heval
  have hne : PowerSeries.constantCoeff (((1 - X) * DeltaPoly k) ^ 3) ≠ 0 := by simp [X]
  rw [seriesCk_def, map_add, ← seriesBk_def]; congr 1
  rw [mul_comm ((((1 - X) * DeltaPoly k) ^ 3)⁻¹), PowerSeries.eq_mul_inv_iff_mul_eq hne]
  change evalYOne (derivY (derivY (fixedFirstGF k))) * ((1 - PowerSeries.X) * DeltaPoly k) ^ 3 = _
  rw [heval]; ring

/-- Coefficient `[x^n] A_k(x)` equals the shell cardinality `|W_{n,k}| = x_{n+2} - x_{n+1}`. -/
@[simp] theorem coeff_seriesAk_eq_card (k n : ℕ) :
    PowerSeries.coeff n (seriesAk k) = (Fintype.card (ValidWord n k) : ℝ) := by
  rw [seriesAk_def, coeff_evalYOne, fixedFirstGF_def, PowerSeries.coeff_mk, poly_eval_sum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]
  exact_mod_cast sum_fixedWordCount k n

theorem coeff_seriesAk_eq_sub_kbonacciNat {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    PowerSeries.coeff n (seriesAk k) =
      (kbonacciNat k (n + 2) : ℝ) - (kbonacciNat k (n + 1) : ℝ) := by
  rw [coeff_seriesAk_eq_card, card_validWord hk hn,
    Nat.cast_sub (kbonacciNat_lt_succ_of_one_le hk hn).le]

theorem coeff_seriesAk_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    0 < PowerSeries.coeff n (seriesAk k) := by
  rw [coeff_seriesAk_eq_card, card_validWord hk hn]
  exact Nat.cast_pos.mpr (sub_kbonacciNat_pos hk hn)

/-- Exact expectation and variance formulas for `X_n` on `W_{n,k}` and `K_n` on `D_n \ D_{n-1}`
in terms of the generating series `A_k`, `B_k`, and `C_k` (`2 ≤ k`, `1 ≤ n`). -/
theorem exact_mean_and_variance {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∫ w, wordOnesRV n k w ∂(wordProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ∧
    (∫ v, shellSummandRV k hk n v ∂(shellProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ∧
    (ProbabilityTheory.variance (wordOnesRV n k) (wordProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) -
        (PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ^ 2) ∧
    (ProbabilityTheory.variance (shellSummandRV k hk n) (shellProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) -
        (PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ^ 2) := by
  have hmom := expectation_and_variance_of_bivarGF
    (wordProbMeasure k hk n hn) ValidWord.onesCount Measurable.of_discrete (fixedFirstGF k) n
    (fun m => by
      rw [wordProbMeasure_real_apply, coeff_fixedFirstGF, ← seriesAk_def,
        coeff_seriesAk_eq_card, fixedWordCount_def]; rfl)
  rw [← seriesAk_def, ← seriesBk_def, ← seriesCk_def] at hmom
  have hfun : wordOnesRV n k = fun w : ValidWord n k => (w.onesCount : ℝ) :=
    funext (wordOnesRV_apply n k)
  have hmX : ∫ w, wordOnesRV n k w ∂(wordProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k) := by
    simpa only [wordOnesRV_apply] using hmom.1
  have hvX : ProbabilityTheory.variance (wordOnesRV n k) (wordProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) -
        (PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ^ 2 := by
    have hv := hmom.2; rw [hmom.1] at hv; rwa [hfun]
  exact ⟨hmX, (integral_wordOnesRV_eq_shellSummandRV hk hn).symm.trans hmX,
    hvX, (variance_wordOnesRV_eq_shellSummandRV hk hn).symm.trans hvX⟩

theorem integral_wordOnesRV_eq_coeff_div {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∫ w, wordOnesRV n k w ∂(wordProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k) :=
  (exact_mean_and_variance hk hn).1

theorem integral_shellSummandRV_eq_coeff_div {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∫ v, shellSummandRV k hk n v ∂(shellProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k) :=
  (exact_mean_and_variance hk hn).2.1

theorem variance_wordOnesRV_eq_coeff_div {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ProbabilityTheory.variance (wordOnesRV n k) (wordProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) -
        (PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ^ 2 :=
  (exact_mean_and_variance hk hn).2.2.1

theorem variance_shellSummandRV_eq_coeff_div {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ProbabilityTheory.variance (shellSummandRV k hk n) (shellProbMeasure k hk n hn) =
      PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) -
        (PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ^ 2 :=
  (exact_mean_and_variance hk hn).2.2.2

/-- Sanity verification at `k = 2, n = 3`: `|W_{3,2}| = 2` (`{100, 101}`), `[x^3] A_2 = 2`,
`[x^3] B_2 = 3`, `[x^3] C_2 = 5`, mean `3 / 2`, and variance `1 / 4`. -/
theorem example_k2_n3_mean_variance :
    Fintype.card (ValidWord 3 2) = 2 ∧
    PowerSeries.coeff 3 (seriesAk 2) = 2 ∧
    PowerSeries.coeff 3 (seriesBk 2) = 3 ∧
    PowerSeries.coeff 3 (seriesCk 2) = 5 ∧
    ∫ w, wordOnesRV 3 2 w ∂(wordProbMeasure 2 le_rfl 3 (by decide)) = 3 / 2 ∧
    ∫ v, shellSummandRV 2 le_rfl 3 v ∂(shellProbMeasure 2 le_rfl 3 (by decide)) = 3 / 2 ∧
    ProbabilityTheory.variance (wordOnesRV 3 2) (wordProbMeasure 2 le_rfl 3 (by decide)) = 1 / 4 ∧
    ProbabilityTheory.variance (shellSummandRV 2 le_rfl 3)
      (shellProbMeasure 2 le_rfl 3 (by decide)) = 1 / 4 := by
  have hcard : Fintype.card (ValidWord 3 2) = 2 := by
    rw [card_validWord le_rfl (by decide), kbonacciNat_two_nat, kbonacciNat_two_nat]; decide
  have hr2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  have ha0 : ∀ m, avoidingWordCount 2 0 m = if m = 0 then 1 else 0 :=
    avoidingWordCount_zero_len (by decide)
  have ha1 : ∀ m, avoidingWordCount 2 1 m = if m = 0 ∨ m = 1 then 1 else 0 := fun m => by
    rw [avoidingWordCount_eq_run_decomp (by decide) 1 m, hr2]; simp [ha0]
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> simp [hm0, hm1]
  have ha2 : ∀ m, avoidingWordCount 2 2 m =
      if m = 0 then 1 else if m = 1 then 2 else 0 := fun m => by
    rw [avoidingWordCount_eq_run_decomp (by decide) 2 m, hr2]; simp [ha0, ha1]
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> by_cases hm2 : m = 2 <;>
      simp [hm0, hm1, hm2]; omega
  have ha3_1 : avoidingWordCount 2 3 1 = 3 := by
    rw [avoidingWordCount_eq_run_decomp (by decide) 3 1, hr2]; simp [ha1, ha2]
  have ha3_2 : avoidingWordCount 2 3 2 = 1 := by
    rw [avoidingWordCount_eq_run_decomp (by decide) 3 2, hr2]; simp [ha1, ha2]
  have ha3_3 : avoidingWordCount 2 3 3 = 0 := by
    rw [avoidingWordCount_eq_run_decomp (by decide) 3 3, hr2]; simp [ha1, ha2]
  have hb : fixedWordCount 2 3 1 = 1 ∧ fixedWordCount 2 3 2 = 1 ∧ fixedWordCount 2 3 3 = 0 := by
    have h1 := avoidingWordCount_succ_eq_add_fixedWordCount (k := 2) (by decide) 2 1
    have h2 := avoidingWordCount_succ_eq_add_fixedWordCount (k := 2) (by decide) 2 2
    have h3 := avoidingWordCount_succ_eq_add_fixedWordCount (k := 2) (by decide) 2 3
    change avoidingWordCount 2 3 1 = avoidingWordCount 2 2 1 + fixedWordCount 2 3 1 at h1
    change avoidingWordCount 2 3 2 = avoidingWordCount 2 2 2 + fixedWordCount 2 3 2 at h2
    change avoidingWordCount 2 3 3 = avoidingWordCount 2 2 3 + fixedWordCount 2 3 3 at h3
    have ha2_1 : avoidingWordCount 2 2 1 = 2 := by rw [ha2]; decide
    have ha2_2 : avoidingWordCount 2 2 2 = 0 := by rw [ha2]; decide
    have ha2_3 : avoidingWordCount 2 2 3 = 0 := by rw [ha2]; decide
    rw [ha3_1, ha2_1] at h1; rw [ha3_2, ha2_2] at h2; rw [ha3_3, ha2_3] at h3; omega
  have hp3 : PowerSeries.coeff 3 (fixedFirstGF 2) = Polynomial.X + Polynomial.X ^ 2 := by
    rw [fixedFirstGF_def, PowerSeries.coeff_mk,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hb.1, hb.2.1, hb.2.2,
      Nat.cast_one, Nat.cast_zero, Polynomial.monomial_zero_right, add_zero]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]; simp
  have hA3 : PowerSeries.coeff 3 (seriesAk 2) = 2 := by
    rw [coeff_seriesAk_eq_card, hcard]; norm_num
  have hB3 : PowerSeries.coeff 3 (seriesBk 2) = 3 := by
    rw [seriesBk_def, coeff_evalYOne, coeff_derivY, hp3]; simp; norm_num
  have hC3 : PowerSeries.coeff 3 (seriesCk 2) = 5 := by
    rw [seriesCk_def, coeff_evalYOne, map_add, coeff_derivY, coeff_derivY, hp3]; simp; norm_num
  obtain ⟨hmX, hmK, hvX, hvK⟩ := exact_mean_and_variance (k := 2) (n := 3) le_rfl (by decide)
  rw [hA3, hB3] at hmX hmK; rw [hA3, hB3, hC3] at hvX hvK
  refine ⟨hcard, hA3, hB3, hC3, ?_, ?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2510_15923

end
