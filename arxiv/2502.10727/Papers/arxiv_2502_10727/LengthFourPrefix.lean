module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Pan, Jeffrey Remmel, "Counting
   alternating permutations with restricted prefix and suffix", arXiv:2502.10727,
   https://arxiv.org/abs/2502.10727. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingPerm.AsymptoticsExt
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Papers.arxiv_2502_10727.Defs

import PaperLib.Combinatorics.AlternatingPerm.Circular
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Alternating Permutations with Restricted Prefix of Length 4

Enumeration, exponential generating series identities, prefix-equivalence theorem, and asymptotic
comparisons for up-down alternating permutations with restricted length-4 prefix, proved under
standard Lean axioms. Corresponds to Section 3 (`main.tex:368-550`, including Theorem 1 at
`main.tex:411-416`) of `main.tex` (`arXiv:2502.10727`), repairing
three source typos: $|A^{1324}(7)| = 64$ (`112` at `main.tex:406`), `1423` order (`main.tex:431`),
and $- 3n E_{n-1}$ in $|A^{1423}(n)| - |A^{3412}(n)|$ (`+ 3n E_{n-1}` at `main.tex:531, 541`).
-/

public section

namespace Papers.arxiv_2502_10727

open Equiv Filter PaperLib

private lemma ne_of_apply_val_ne {k : ℕ} {P Q : Perm (Fin k)} (i : Fin k)
    (h : (P i).val ≠ (Q i).val) : P ≠ Q := fun heq ↦ h (by rw [heq])
private lemma perm_apply_ne {m : ℕ} (τ : Perm (Fin m)) {i j : Fin m} (hij : i.val ≠ j.val) :
    τ i ≠ τ j := fun heq ↦ hij (congrArg Fin.val (τ.injective heq))
private lemma card_prefixAltSet_congr {k a b : ℕ} (P : Perm (Fin k)) (h : a = b) :
    (prefixAltSet P a).card = (prefixAltSet P b).card := by subst h; rfl
private lemma choose_two_of_mul {k c : ℕ} (h : 2 * c = k * (k - 1)) : k.choose 2 = c := by
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  rw [← Nat.choose_two_right] at h2; omega
private lemma card_filter_blockStandardize_eq {m k l : ℕ} (hm : k + l = m)
    (S : Finset (Perm (Fin k))) (T : Finset (Perm (Fin l))) :
    (Finset.univ.filter fun σ : Perm (Fin m) ↦ σ.blockStandardize 0 k (by omega) ∈ S ∧
      σ.blockStandardize k l (by omega) ∈ T).card = m.choose k * S.card * T.card := by
  subst hm; exact Perm.card_filter_blockStandardize_two S T
private lemma card_eq_of_mul_self {α : Type*} {A B : Finset (Perm α)} (s : Perm α)
    (hs : ∀ σ : Perm α, σ * s * s = σ) (hiff : ∀ σ, σ * s ∈ B ↔ σ ∈ A) : A.card = B.card :=
  Finset.card_bij (fun σ _ ↦ σ * s) (fun σ hσ ↦ (hiff σ).mpr hσ)
    (fun _ _ _ _ h ↦ mul_right_cancel h) fun τ hτ ↦ ⟨τ * s, (hiff (τ * s)).mp (by rwa [hs]), hs τ⟩
private lemma blockStandardize_zero_two_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (τ : Perm (Fin m)) :
    τ.blockStandardize 0 2 (by omega) = 1 ↔ τ ⟨0, by omega⟩ < τ ⟨1, by omega⟩ := by
  refine ⟨fun h ↦ ?_, fun h01 ↦ (Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_).symm⟩
  · have hlt := (Perm.blockStandardize_lt_iff τ 0 2 (by omega) 0 1).mp
    rw [h] at hlt; simpa using hlt (by decide)
  · have h01' : (τ ⟨0, by omega⟩).val < (τ ⟨1, by omega⟩).val := h01
    simp only [Perm.one_apply, Nat.zero_add]
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] <;> constructor <;> intro <;> omega
private lemma isUpDown_blockStandardize_two_iff {n : ℕ} (τ : Perm (Fin (n + 4))) :
    (τ.blockStandardize 2 (n + 2) (by omega)).IsUpDown ↔
      ∀ j : ℕ, 2 ≤ j → (hj : j + 1 < n + 4) →
        if Even j then τ ⟨j, by omega⟩ < τ ⟨j + 1, hj⟩ else τ ⟨j + 1, hj⟩ < τ ⟨j, by omega⟩ := by
  rw [Perm.isUpDown_iff]; refine ⟨fun h j hj2 hj ↦ ?_, fun h k hk ↦ ?_⟩
  · have h1 := h (j - 2) (by omega)
    rw [Perm.blockStandardize_lt_iff, Perm.blockStandardize_lt_iff,
      show (⟨2 + (j - 2), by omega⟩ : Fin (n + 4)) = ⟨j, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show (⟨2 + (j - 2 + 1), by omega⟩ : Fin (n + 4)) = ⟨j + 1, hj⟩ from
        Fin.ext (by dsimp only; omega)] at h1
    have hpar : Even (j - 2) ↔ Even j := by
      conv_rhs => rw [show j = j - 2 + 2 by omega]; simp [Nat.even_add]
    by_cases he : Even j <;> simpa [he, hpar] using h1
  · have h1 := h (2 + k) (by omega) (by omega)
    rw [Perm.blockStandardize_lt_iff, Perm.blockStandardize_lt_iff,
      show (⟨2 + (k + 1), by omega⟩ : Fin (n + 4)) = ⟨2 + k + 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
    by_cases he : Even k <;> simpa [he, Nat.even_add] using h1
private lemma isDownUp_blockStandardize_odd_iff (m s l : ℕ) (hsl : s + l = m) (hs : ¬ Even s)
    (τ : Perm (Fin m)) :
    (τ.blockStandardize s l (by omega)).IsDownUp ↔
      ∀ j : ℕ, s ≤ j → (hj : j + 1 < m) →
        if Even j then τ ⟨j, by omega⟩ < τ ⟨j + 1, hj⟩ else τ ⟨j + 1, hj⟩ < τ ⟨j, by omega⟩ := by
  rw [Perm.isDownUp_iff]; refine ⟨fun h j hjs hj ↦ ?_, fun h k hk ↦ ?_⟩
  · have h1 := h (j - s) (by omega)
    rw [Perm.blockStandardize_lt_iff, Perm.blockStandardize_lt_iff,
      show (⟨s + (j - s), by omega⟩ : Fin m) = ⟨j, by omega⟩ from Fin.ext (by dsimp only; omega),
      show (⟨s + (j - s + 1), by omega⟩ : Fin m) = ⟨j + 1, hj⟩ from
        Fin.ext (by dsimp only; omega)] at h1
    have hpar : Even (j - s) ↔ ¬ Even j := by
      conv_rhs => rw [show j = s + (j - s) by omega]; simp [Nat.even_add, hs]
    by_cases he : Even j <;> simpa [he, hpar] using h1
  · have h1 := h (s + k) (by omega) (by omega)
    have hpar : Even (s + k) ↔ ¬ Even k := by simp [Nat.even_add, hs]
    rw [Perm.blockStandardize_lt_iff, Perm.blockStandardize_lt_iff,
      show (⟨s + (k + 1), by omega⟩ : Fin m) = ⟨s + k + 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
    by_cases he : Even k <;> simpa [he, hpar] using h1
private lemma cstep (n' k' c : ℕ) {n k a : ℕ} (hn : n + 1 = n') (hk : k + 1 = k')
    (ha : Nat.choose n k = a) (hc : n' * a = c * k') : Nat.choose n' k' = c := by
  subst hn hk; exact Nat.mul_right_cancel k.succ_pos (by rw [← Nat.add_one_mul_choose_eq, ha, hc])
private lemma nsub (n k m : ℕ) (h : n - k = m) : n - k = m := h
private lemma eval_euler_seven_to_ten {E : ℕ → ℕ}
    (hrec : ∀ n, 1 ≤ n → 2 * E (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k))
    (h0 : E 0 = 1) (h1 : E 1 = 1) (h2 : E 2 = 1) (h3 : E 3 = 2)
    (h4 : E 4 = 5) (h5 : E 5 = 16) (h6 : E 6 = 61) :
    E 7 = 272 ∧ E 8 = 1385 ∧ E 9 = 7936 ∧ E 10 = 50521 := by
  have cs1 (n : ℕ) : n.choose 1 = n := Nat.choose_one_right n
  have c42 := cstep 4 2 6 rfl rfl (cs1 3) rfl; have c52 := cstep 5 2 10 rfl rfl (cs1 4) rfl
  have c62 := cstep 6 2 15 rfl rfl (cs1 5) rfl; have c72 := cstep 7 2 21 rfl rfl (cs1 6) rfl
  have c82 := cstep 8 2 28 rfl rfl (cs1 7) rfl; have c92 := cstep 9 2 36 rfl rfl (cs1 8) rfl
  have c53 := cstep 5 3 10 rfl rfl c42 rfl; have c63 := cstep 6 3 20 rfl rfl c52 rfl
  have c64 := cstep 6 4 15 rfl rfl c53 rfl; have c73 := cstep 7 3 35 rfl rfl c62 rfl
  have c74 := cstep 7 4 35 rfl rfl c63 rfl; have c75 := cstep 7 5 21 rfl rfl c64 rfl
  have c83 := cstep 8 3 56 rfl rfl c72 rfl; have c84 := cstep 8 4 70 rfl rfl c73 rfl
  have c85 := cstep 8 5 56 rfl rfl c74 rfl; have c86 := cstep 8 6 28 rfl rfl c75 rfl
  have c93 := cstep 9 3 84 rfl rfl c82 rfl; have c94 := cstep 9 4 126 rfl rfl c83 rfl
  have c95 := cstep 9 5 126 rfl rfl c84 rfl; have c96 := cstep 9 6 84 rfl rfl c85 rfl
  have c97 := cstep 9 7 36 rfl rfl c86 rfl
  have h7 : E 7 = 272 := by
    have h := hrec 6 (by decide); (repeat rw [Finset.sum_range_succ] at h); simp only
      [Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [show 6 + 1 = 7 from rfl, nsub 6 0 6 rfl, nsub 6 1 5 rfl, nsub 6 2 4 rfl, nsub 6 3 3 rfl,
      nsub 6 4 2 rfl, nsub 6 5 1 rfl, nsub 6 6 0 rfl, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, Nat.choose_succ_self_right, c62, c63, c64, h0, h1, h2, h3, h4, h5, h6] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) (h.trans rfl)
  have h8 : E 8 = 1385 := by
    have h := hrec 7 (by decide); (repeat rw [Finset.sum_range_succ] at h); simp only
      [Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [show 7 + 1 = 8 from rfl, nsub 7 0 7 rfl, nsub 7 1 6 rfl, nsub 7 2 5 rfl, nsub 7 3 4 rfl,
      nsub 7 4 3 rfl, nsub 7 5 2 rfl, nsub 7 6 1 rfl, nsub 7 7 0 rfl, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, show Nat.choose 7 6 = 7 from
        Nat.choose_succ_self_right 6, c72, c73, c74, c75, h0, h1, h2, h3, h4, h5, h6, h7] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) (h.trans rfl)
  have h9 : E 9 = 7936 := by
    have h := hrec 8 (by decide); (repeat rw [Finset.sum_range_succ] at h); simp only
      [Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [show 8 + 1 = 9 from rfl, nsub 8 0 8 rfl, nsub 8 1 7 rfl, nsub 8 2 6 rfl, nsub 8 3 5 rfl,
      nsub 8 4 4 rfl, nsub 8 5 3 rfl, nsub 8 6 2 rfl, nsub 8 7 1 rfl, nsub 8 8 0 rfl,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, show Nat.choose 8 7 = 8 from
        Nat.choose_succ_self_right 7, c82, c83, c84, c85, c86, h0, h1, h2, h3, h4, h5, h6, h7,
      h8] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) (h.trans rfl)
  have h10 : E 10 = 50521 := by
    have h := hrec 9 (by decide); (repeat rw [Finset.sum_range_succ] at h); simp only
      [Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [show 9 + 1 = 10 from rfl, nsub 9 0 9 rfl, nsub 9 1 8 rfl, nsub 9 2 7 rfl, nsub 9 3 6 rfl,
      nsub 9 4 5 rfl, nsub 9 5 4 rfl, nsub 9 6 3 rfl, nsub 9 7 2 rfl, nsub 9 8 1 rfl,
      nsub 9 9 0 rfl, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 9 8 = 9 from Nat.choose_succ_self_right 8, c92, c93, c94, c95, c96, c97,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) (h.trans rfl)
  exact ⟨h7, h8, h9, h10⟩
private lemma eulerZigzag_seven_to_ten :
    Nat.eulerZigzag 7 = 272 ∧ Nat.eulerZigzag 8 = 1385 ∧
      Nat.eulerZigzag 9 = 7936 ∧ Nat.eulerZigzag 10 = 50521 :=
  eval_euler_seven_to_ten (fun _ hn ↦ Nat.two_mul_eulerZigzag_succ hn)
    Nat.eulerZigzag_zero Nat.eulerZigzag_one Nat.eulerZigzag_two Nat.eulerZigzag_three
    Nat.eulerZigzag_four Nat.eulerZigzag_five Nat.eulerZigzag_six
private lemma ez2 : Nat.eulerZigzag 2 = 1 := Nat.eulerZigzag_two
private lemma ez3 : Nat.eulerZigzag 3 = 2 := Nat.eulerZigzag_three
private lemma ez4 : Nat.eulerZigzag 4 = 5 := Nat.eulerZigzag_four
private lemma ez5 : Nat.eulerZigzag 5 = 16 := Nat.eulerZigzag_five
private lemma ez6 : Nat.eulerZigzag 6 = 61 := Nat.eulerZigzag_six
private lemma ez7 : Nat.eulerZigzag 7 = 272 := eulerZigzag_seven_to_ten.1
private lemma ez8 : Nat.eulerZigzag 8 = 1385 := eulerZigzag_seven_to_ten.2.1
private lemma ez9 : Nat.eulerZigzag 9 = 7936 := eulerZigzag_seven_to_ten.2.2.1
private lemma ez10 : Nat.eulerZigzag 10 = 50521 := eulerZigzag_seven_to_ten.2.2.2
private lemma coeff_egf_real (n : ℕ) (a : ℕ → ℝ) :
    PowerSeries.coeff n (PowerSeries.egf a) = a n / (n.factorial : ℝ) := by
  rw [PowerSeries.coeff_egf]; simp [div_eq_inv_mul]
private lemma coeff_X_mul_eulerZigzagSeries (m : ℕ) :
    PowerSeries.coeff (m + 4) (PowerSeries.X ^ 2 * PowerSeries.eulerZigzagSeries ℝ) =
      (2 * ((m + 4).choose 2 : ℝ) * (Nat.eulerZigzag (m + 2) : ℝ)) / ((m + 4).factorial : ℝ) ∧
    PowerSeries.coeff (m + 4) (PowerSeries.X * PowerSeries.eulerZigzagSeries ℝ) =
      (((m + 4 : ℕ) : ℝ) * (Nat.eulerZigzag (m + 3) : ℝ)) / ((m + 4).factorial : ℝ) ∧
    PowerSeries.coeff (m + 4) (PowerSeries.eulerZigzagSeries ℝ) =
      (Nat.eulerZigzag (m + 4) : ℝ) / ((m + 4).factorial : ℝ) := by
  have hez (k : ℕ) : PowerSeries.coeff k (PowerSeries.eulerZigzagSeries ℝ) =
      (Nat.eulerZigzag k : ℝ) / k.factorial := by simp [PowerSeries.coeff_eulerZigzagSeries]
  have fne (k : ℕ) : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have ⟨h1, h2⟩ : 1 ≤ m + 4 ∧ 2 ≤ m + 4 := by omega
  refine ⟨?_, ?_, hez (m + 4)⟩
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd h2 h, hez,
      show m + 4 - 2 = m + 2 by omega]
    have hfac : (((m + 4).choose 2 : ℝ) * 2) * ((m + 2).factorial : ℝ) =
        ((m + 4).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (n := m + 4) (k := 2) (by omega)
    rw [div_eq_div_iff (fne _) (fne _), ← hfac]; ring
  · rw [show PowerSeries.X * PowerSeries.eulerZigzagSeries ℝ =
        PowerSeries.X ^ 1 * PowerSeries.eulerZigzagSeries ℝ by rw [pow_one],
      PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd h1 h, hez,
      show m + 4 - 1 = m + 3 by omega, Nat.factorial_succ (m + 3), Nat.cast_mul]
    rw [div_eq_div_iff (fne _) (mul_ne_zero (by positivity) (fne _))]; ring

/-! ### Section 3.1: Pattern `1324`, up-up-up-down permutations, and prefix equivalence -/

/-- Exact additive partition identity relating up-up-up-down and up-down permutations. -/
theorem card_upUpUpDownPerms_add_eulerZigzag (n : ℕ) :
    (upUpUpDownPerms (n + 4)).card + Nat.eulerZigzag (n + 4) =
      (n + 4).choose 2 * Nat.eulerZigzag (n + 2) := by
  let F := Finset.univ.filter fun τ : Perm (Fin (n + 4)) ↦
    τ.blockStandardize 0 2 (by omega) ∈ ({(1 : Perm (Fin 2))} : Finset (Perm (Fin 2))) ∧
      τ.blockStandardize 2 (n + 2) (by omega) ∈ Perm.upDownPerms (n + 2)
  have hF_card : F.card = (n + 4).choose 2 * Nat.eulerZigzag (n + 2) := by
    simpa [F, Nat.eulerZigzag_def] using card_filter_blockStandardize_eq (m := n + 4)
      (k := 2) (l := n + 2) (by omega) {(1 : Perm (Fin 2))} (Perm.upDownPerms (n + 2))
  have hdisj : Disjoint (upUpUpDownPerms (n + 4)) (Perm.upDownPerms (n + 4)) := by
    rw [Finset.disjoint_left]; intro τ h1 h2
    have a := (isUpUpUpDown_iff τ).mp (mem_upUpUpDownPerms_iff.mp h1) 1 (by omega)
    have b := (Perm.isUpDown_iff τ).mp (Perm.mem_upDownPerms_iff.mp h2) 1 (by omega)
    simp only [↓reduceIte, show ¬ Even 1 by decide] at a b; exact lt_asymm a b
  have hunion : upUpUpDownPerms (n + 4) ∪ Perm.upDownPerms (n + 4) = F := by
    ext τ; simp only [Finset.mem_union, mem_upUpUpDownPerms_iff, Perm.mem_upDownPerms_iff, F,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      blockStandardize_zero_two_eq_one_iff (m := n + 4) (by omega),
      isUpDown_blockStandardize_two_iff]
    refine ⟨?_, fun ⟨h01, htail⟩ ↦ ?_⟩
    · rintro (h | h)
      · rw [isUpUpUpDown_iff] at h
        exact ⟨by simpa using h 0 (by omega),
          fun j _ hj ↦ by simpa [show j ≠ 1 by omega] using h j hj⟩
      · rw [Perm.isUpDown_iff] at h
        exact ⟨by simpa using h 0 (by omega), fun j _ hj ↦ h j hj⟩
    · rcases lt_or_gt_of_ne (perm_apply_ne τ (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
          (by simp)) with h12 | h21
      · left; rw [isUpUpUpDown_iff]; intro j hj
        match j with
        | 0 => simpa using h01
        | 1 => simpa using h12
        | j + 2 => simpa using htail (j + 2) (by omega) hj
      · right; rw [Perm.isUpDown_iff]; intro j hj
        match j with
        | 0 => simpa using h01
        | 1 => simpa [show ¬ Even 1 by decide] using h21
        | j + 2 => exact htail (j + 2) (by omega) hj
  rw [← hF_card, ← hunion, Finset.card_union_of_disjoint hdisj, Nat.eulerZigzag_def]

/-- Exact count of up-up-up-down permutations in `Perm (Fin (n + 4))`. -/
theorem card_upUpUpDownPerms (n : ℕ) :
    (upUpUpDownPerms (n + 4)).card =
      (n + 4).choose 2 * Nat.eulerZigzag (n + 2) - Nat.eulerZigzag (n + 4) := by
  have := card_upUpUpDownPerms_add_eulerZigzag n; omega

/-- Swapping positions `1` and `2` bijects `prefixAltSet pat1324 (n + 4)` with
`upUpUpDownPerms (n + 4)`. -/
theorem card_prefixAltSet_pat1324_eq_card_upUpUpDownPerms (n : ℕ) :
    (prefixAltSet pat1324 (n + 4)).card = (upUpUpDownPerms (n + 4)).card := by
  let s : Perm (Fin (n + 4)) := Equiv.swap 1 ⟨2, by omega⟩
  have hs0 : s 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
  have hs1 : s 1 = ⟨2, by omega⟩ := Equiv.swap_apply_left _ _
  have hs2 : s ⟨2, by omega⟩ = 1 := Equiv.swap_apply_right _ _
  have hs_ge (j : ℕ) (hj : j + 3 < n + 4) : s ⟨j + 3, hj⟩ = ⟨j + 3, hj⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by dsimp only; omega))
  refine card_eq_of_mul_self s (fun _ ↦ by ext x; simp [s]) fun σ ↦ ?_
  rw [mem_upUpUpDownPerms_iff, isUpUpUpDown_iff, mem_prefixAltSet_iff_of_le (by omega),
    blockStandardize_zero_four_eq_pat1324_iff (by omega), Perm.isUpDown_iff]
  refine ⟨fun hτ ↦ ?_, fun ⟨hud, h02, h21, h13⟩ j hj ↦ ?_⟩
  · have h02 : σ 0 < σ ⟨2, by omega⟩ := by simpa [Perm.mul_apply, hs0, hs1] using hτ 0 (by omega)
    have h21 : σ ⟨2, by omega⟩ < σ 1 := by simpa [Perm.mul_apply, hs1, hs2] using hτ 1 (by omega)
    have h13 : σ 1 < σ ⟨3, by omega⟩ := by
      simpa [show (2 = 1 ∨ Even 2) by decide, Perm.mul_apply, hs2, hs_ge 0] using hτ 2 (by omega)
    refine ⟨fun j hj ↦ ?_, h02, h21, h13⟩
    match j with
    | 0 => simpa using h02.trans h21
    | 1 => simpa [show ¬ Even 1 by decide] using h21
    | 2 => simpa [show Even 2 by decide] using h21.trans h13
    | j + 3 => simpa [Perm.mul_apply, hs_ge j (by omega), hs_ge (j + 1) hj] using hτ (j + 3) hj
  · match j with
    | 0 => simpa [Perm.mul_apply, hs0, hs1] using (show σ 0 < σ ⟨2, by omega⟩ from h02)
    | 1 => simpa [Perm.mul_apply, hs1, hs2] using (show σ ⟨2, by omega⟩ < σ 1 from h21)
    | 2 => simpa [show (2 = 1 ∨ Even 2) by decide, Perm.mul_apply, hs2, hs_ge 0 hj] using
        (show σ 1 < σ ⟨3, by omega⟩ from h13)
    | j + 3 => simpa [Perm.mul_apply, hs_ge j (by omega), hs_ge (j + 1) hj] using hud (j + 3) hj
private lemma card_prefixAltSet_pat1324_add_eulerZigzag (n : ℕ) :
    (prefixAltSet pat1324 (n + 4)).card + Nat.eulerZigzag (n + 4) =
      (n + 4).choose 2 * Nat.eulerZigzag (n + 2) := by
  rw [card_prefixAltSet_pat1324_eq_card_upUpUpDownPerms]
  exact card_upUpUpDownPerms_add_eulerZigzag n

/-- Exact count `|A^{1324}(n + 4)| = binom(n + 4, 2) * E_{n + 2} - E_{n + 4}`. -/
theorem card_prefixAltSet_pat1324 (n : ℕ) :
    (prefixAltSet pat1324 (n + 4)).card =
      (n + 4).choose 2 * Nat.eulerZigzag (n + 2) - Nat.eulerZigzag (n + 4) := by
  rw [card_prefixAltSet_pat1324_eq_card_upUpUpDownPerms, card_upUpUpDownPerms]

/-- Exponential generating series coefficient identity for `prefixAltSet pat1324` (`n ≥ 4`). -/
theorem coeff_egf_prefixAltSet_pat1324 {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat1324 m).card : ℝ)) =
      PowerSeries.coeff n
        (((1 / 2 : ℝ) • (PowerSeries.X ^ 2 - 2)) * PowerSeries.eulerZigzagSeries ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rcases coeff_X_mul_eulerZigzagSeries m with ⟨hX2, _, hez⟩
  have := card_prefixAltSet_pat1324_add_eulerZigzag m
  rw [coeff_egf_real, card_prefixAltSet_pat1324, Nat.cast_sub (by omega), Nat.cast_mul,
    show (2 : PowerSeries ℝ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
  simp only [Algebra.smul_mul_assoc, sub_mul, map_smul, map_sub, smul_eq_mul,
    PowerSeries.coeff_C_mul, hX2, hez]; ring
private lemma eval_pat1324 (m c : ℕ) {k2 k e2 e4 v : ℕ} (hm2 : m + 2 = k2) (hk : m + 4 = k)
    (hc : 2 * c = k * (k - 1)) (h2 : Nat.eulerZigzag k2 = e2) (h4 : Nat.eulerZigzag k = e4)
    (hv : c * e2 - e4 = v) : (prefixAltSet pat1324 k).card = v := by
  subst hm2 hk; rw [card_prefixAltSet_pat1324, choose_two_of_mul hc, h2, h4, hv]

theorem card_prefixAltSet_pat1324_four : (prefixAltSet pat1324 4).card = 1 :=
  eval_pat1324 0 6 rfl rfl rfl ez2 ez4 rfl
theorem card_prefixAltSet_pat1324_five : (prefixAltSet pat1324 5).card = 4 :=
  eval_pat1324 1 10 rfl rfl rfl ez3 ez5 rfl
theorem card_prefixAltSet_pat1324_six : (prefixAltSet pat1324 6).card = 14 :=
  eval_pat1324 2 15 rfl rfl rfl ez4 ez6 rfl
theorem card_prefixAltSet_pat1324_seven : (prefixAltSet pat1324 7).card = 64 :=
  eval_pat1324 3 21 rfl rfl rfl ez5 ez7 rfl
theorem card_prefixAltSet_pat1324_eight : (prefixAltSet pat1324 8).card = 323 :=
  eval_pat1324 4 28 rfl rfl rfl ez6 ez8 rfl
theorem card_prefixAltSet_pat1324_nine : (prefixAltSet pat1324 9).card = 1856 :=
  eval_pat1324 5 36 rfl rfl rfl ez7 ez9 rfl

private def prefixPerm {k n : ℕ} (hkn : k ≤ n) (π : Perm (Fin k)) : Perm (Fin n) where
  toFun i := if hi : i.val < k then ⟨(π ⟨i.val, hi⟩).val, by omega⟩ else i
  invFun i := if hi : i.val < k then ⟨(π.symm ⟨i.val, hi⟩).val, by omega⟩ else i
  left_inv i := by
    dsimp only; split_ifs with hi h2
    exacts [Fin.ext (by simp), absurd (π ⟨i.val, hi⟩).isLt h2, rfl]
  right_inv i := by
    dsimp only; split_ifs with hi h2
    exacts [Fin.ext (by simp), absurd (π.symm ⟨i.val, hi⟩).isLt h2, rfl]
private lemma prefixPerm_apply_fin {k n : ℕ} (hkn : k ≤ n) (π : Perm (Fin k)) (a : Fin k) :
    prefixPerm hkn π ⟨a.val, by omega⟩ = ⟨(π a).val, by omega⟩ := by simp [prefixPerm, a.isLt]
private lemma prefixPerm_fix {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {π : Perm (Fin k)}
    (hlast : π ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩) {i : Fin n} (hi : k - 1 ≤ i.val) :
    prefixPerm hkn π i = i := by
  by_cases hlt : i.val < k
  · have heq : i = ⟨(⟨k - 1, by omega⟩ : Fin k).val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq, prefixPerm_apply_fin hkn π ⟨k - 1, by omega⟩]; exact Fin.ext (by simp [hlast])
  · simp [prefixPerm, hlt]
private lemma card_prefixAltSet_le_of_apply_last_eq {k : ℕ} (hk : 1 ≤ k) {P Q : Perm (Fin k)}
    (hQ : Q ∈ Perm.upDownPerms k) (hlast : P ⟨k - 1, by omega⟩ = Q ⟨k - 1, by omega⟩)
    {n : ℕ} (hkn : k ≤ n) : (prefixAltSet P n).card ≤ (prefixAltSet Q n).card := by
  let π : Perm (Fin k) := P⁻¹ * Q
  have hPπ (i : Fin k) : P (π i) = Q i := by simp [π, Perm.mul_apply]
  have hπ_last : π ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := P.injective (by rw [hPπ, hlast])
  refine Finset.card_le_card_of_injOn (fun σ ↦ σ * prefixPerm hkn π) ?_
    (fun _ _ _ _ h ↦ mul_right_cancel h)
  intro σ hσ; rw [Finset.mem_coe, mem_prefixAltSet_iff_of_le hkn] at hσ ⊢
  rcases hσ with ⟨hud, hstd⟩
  have hlt_prefix (a b : Fin k) :
      (σ * prefixPerm hkn π) ⟨a.val, by omega⟩ <
        (σ * prefixPerm hkn π) ⟨b.val, by omega⟩ ↔ Q a < Q b := by
    simp only [Perm.mul_apply, prefixPerm_apply_fin hkn π a, prefixPerm_apply_fin hkn π b]
    have hstd_lt := Perm.blockStandardize_lt_iff σ 0 k (by omega) (π a) (π b)
    simp only [hstd, Nat.zero_add, hPπ] at hstd_lt; exact hstd_lt.symm
  refine ⟨?_, (Perm.standardize_eq_of_isOrderIsomorphic _ fun a b ↦
    by simpa [Nat.zero_add] using (hlt_prefix a b).symm).symm⟩
  rw [Perm.isUpDown_iff] at hud ⊢; rw [Perm.mem_upDownPerms_iff, Perm.isUpDown_iff] at hQ
  intro j hj; by_cases hjk : j + 1 < k
  · have hQ_step := hQ j hjk
    have ha := hlt_prefix ⟨j, by omega⟩ ⟨j + 1, hjk⟩
    have hb := hlt_prefix ⟨j + 1, hjk⟩ ⟨j, by omega⟩
    dsimp only at ha hb; split_ifs with he
    · exact ha.mpr (by simpa [he] using hQ_step)
    · exact hb.mpr (by simpa [he] using hQ_step)
  · have hf1 := prefixPerm_fix hk hkn hπ_last (i := ⟨j, by omega⟩) (by dsimp only; omega)
    have hf2 := prefixPerm_fix hk hkn hπ_last (i := ⟨j + 1, hj⟩) (by dsimp only; omega)
    simpa [Perm.mul_apply, hf1, hf2] using hud j hj

/-- Prefix-equivalence theorem: if `P, Q ∈ upDownPerms k` (`k ≥ 1`) satisfy
`P (k - 1) = Q (k - 1)`, then `|A^P(n)| = |A^Q(n)|` for every `n`. -/
theorem card_prefixAltSet_eq_of_apply_last_eq {k : ℕ} (hk : 1 ≤ k) {P Q : Perm (Fin k)}
    (hP : P ∈ Perm.upDownPerms k) (hQ : Q ∈ Perm.upDownPerms k)
    (hlast : P ⟨k - 1, by omega⟩ = Q ⟨k - 1, by omega⟩) (n : ℕ) :
    (prefixAltSet P n).card = (prefixAltSet Q n).card := by
  by_cases hkn : k ≤ n
  · exact le_antisymm (card_prefixAltSet_le_of_apply_last_eq hk hQ hlast hkn)
      (card_prefixAltSet_le_of_apply_last_eq hk hP hlast.symm hkn)
  · rw [prefixAltSet_of_lt P (by omega), prefixAltSet_of_lt Q (by omega)]

/-- Exponential generating series form of prefix equivalence over any commutative `ℚ`-algebra. -/
theorem egf_prefixAltSet_eq_of_apply_last_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 1 ≤ k) {P Q : Perm (Fin k)} (hP : P ∈ Perm.upDownPerms k)
    (hQ : Q ∈ Perm.upDownPerms k) (hlast : P ⟨k - 1, by omega⟩ = Q ⟨k - 1, by omega⟩) :
    PowerSeries.egf (fun n ↦ ((prefixAltSet P n).card : R)) =
      PowerSeries.egf (fun n ↦ ((prefixAltSet Q n).card : R)) := by
  congr 1; ext n; exact congrArg Nat.cast (card_prefixAltSet_eq_of_apply_last_eq hk hP hQ hlast n)

/-- Prefix equivalence between `2314` and `1324`: `|A^{2314}(n)| = |A^{1324}(n)|` for all `n`. -/
theorem card_prefixAltSet_pat2314 (n : ℕ) :
    (prefixAltSet pat2314 n).card = (prefixAltSet pat1324 n).card :=
  card_prefixAltSet_eq_of_apply_last_eq (by omega) pat2314_mem_upDownPerms
    pat1324_mem_upDownPerms (Fin.ext (by simp)) n

/-- Equality of exponential generating series for prefix patterns `2314` and `1324`. -/
theorem egf_prefixAltSet_pat2314 :
    PowerSeries.egf (fun n ↦ ((prefixAltSet pat2314 n).card : ℝ)) =
      PowerSeries.egf (fun n ↦ ((prefixAltSet pat1324 n).card : ℝ)) :=
  egf_prefixAltSet_eq_of_apply_last_eq (by omega) pat2314_mem_upDownPerms
    pat1324_mem_upDownPerms (Fin.ext (by simp))

/-- Exponential generating series coefficient identity for `prefixAltSet pat2314` (`n ≥ 4`). -/
theorem coeff_egf_prefixAltSet_pat2314 {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat2314 m).card : ℝ)) =
      PowerSeries.coeff n
        (((1 / 2 : ℝ) • (PowerSeries.X ^ 2 - 2)) * PowerSeries.eulerZigzagSeries ℝ) := by
  rw [egf_prefixAltSet_pat2314, coeff_egf_prefixAltSet_pat1324 hn]

/-! ### Section 3.2: Patterns `1423` and `2413` -/

private lemma card_prefixAltSet_pat231_add_eulerZigzag (m : ℕ) :
    (prefixAltSet pat231 (m + 3)).card + Nat.eulerZigzag (m + 3) =
      (m + 3) * Nat.eulerZigzag (m + 2) := by
  let F := Finset.univ.filter fun τ : Perm (Fin (m + 3)) ↦
    τ.blockStandardize 0 1 (by omega) ∈ (Finset.univ : Finset (Perm (Fin 1))) ∧
      τ.blockStandardize 1 (m + 2) (by omega) ∈ Perm.downUpPerms (m + 2)
  have hF_card : F.card = (m + 3) * Nat.eulerZigzag (m + 2) := by
    simpa [F, Perm.card_downUpPerms_eq_card_upDownPerms, Nat.eulerZigzag_def] using
      card_filter_blockStandardize_eq (m := m + 3) (k := 1) (l := m + 2) (by omega)
        Finset.univ (Perm.downUpPerms (m + 2))
  let G := F.filter fun τ ↦ τ ⟨1, by omega⟩ < τ ⟨0, by omega⟩
  have hpart : G ∪ Perm.upDownPerms (m + 3) = F := by
    ext τ; simp only [G, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Perm.mem_downUpPerms_iff,
      isDownUp_blockStandardize_odd_iff (m + 3) 1 (m + 2) (by omega) (by decide),
      Perm.mem_upDownPerms_iff]
    refine ⟨by rintro (⟨htail, _⟩ | hud); · exact htail
               · rw [Perm.isUpDown_iff] at hud; exact fun j _ hj ↦ hud j hj, fun htail ↦ ?_⟩
    rcases lt_or_gt_of_ne (perm_apply_ne τ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by simp)) with h01 | h10
    · right; rw [Perm.isUpDown_iff]; intro j hj
      match j with | 0 => simpa using h01 | j + 1 => exact htail (j + 1) (by omega) hj
    · left; exact ⟨htail, h10⟩
  have hdisj : Disjoint G (Perm.upDownPerms (m + 3)) := by
    rw [Finset.disjoint_left]; intro τ hG hud
    exact lt_asymm (Finset.mem_filter.mp hG).2
      (by simpa using (Perm.isUpDown_iff τ).mp (Perm.mem_upDownPerms_iff.mp hud) 0 (by omega))
  have hbij : (prefixAltSet pat231 (m + 3)).card = G.card := by
    let s : Perm (Fin (m + 3)) := Equiv.swap 0 1
    have hs0 : s 0 = 1 := Equiv.swap_apply_left _ _
    have hs1 : s 1 = 0 := Equiv.swap_apply_right _ _
    have hs_ge (j : ℕ) (hj : j + 2 < m + 3) : s ⟨j + 2, hj⟩ = ⟨j + 2, hj⟩ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
    refine card_eq_of_mul_self s (fun _ ↦ by ext x; simp [s]) fun σ ↦ ?_
    simp only [G, F, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_downUpPerms_iff,
      isDownUp_blockStandardize_odd_iff (m + 3) 1 (m + 2) (by omega) (by decide),
      mem_prefixAltSet_iff_of_le (k := 3) (n := m + 3) (by omega),
      blockStandardize_zero_three_eq_pat231_iff (n := m + 3) (by omega), Perm.isUpDown_iff]
    refine ⟨fun ⟨htail, h10⟩ ↦ ?_, fun ⟨hud, h20, h01⟩ ↦ ?_⟩
    · have h01 : σ 0 < σ 1 := by simpa [Perm.mul_apply, hs0, hs1] using h10
      have h20 : σ ⟨2, by omega⟩ < σ 0 := by
        simpa [show ¬ Even 1 by decide, Perm.mul_apply, hs1, hs_ge 0] using
          htail 1 (by omega) (by omega)
      refine ⟨fun j hj ↦ ?_, h20, h01⟩
      match j with
      | 0 => simpa using h01
      | 1 => simpa [show ¬ Even 1 by decide] using h20.trans h01
      | j + 2 =>
        simpa [Perm.mul_apply, hs_ge j (by omega), hs_ge (j + 1) hj] using
          htail (j + 2) (by omega) hj
    · refine ⟨fun j _ hj ↦ ?_, ?_⟩
      · match j with
        | 0 => omega
        | 1 => simpa [show ¬ Even 1 by decide, Perm.mul_apply, hs1, hs_ge 0 hj] using
            (show σ ⟨2, by omega⟩ < σ 0 from h20)
        | j + 2 =>
          simpa [Perm.mul_apply, hs_ge j (by omega), hs_ge (j + 1) hj] using hud (j + 2) hj
      · change (σ * s) 1 < (σ * s) 0
        simpa [Perm.mul_apply, hs0, hs1] using (show σ 0 < σ 1 from h01)
  rw [hbij, Nat.eulerZigzag_def, ← Finset.card_union_of_disjoint hdisj, hpart, hF_card]
private lemma card_prefixAltSet_pat132_add_pat231 (m : ℕ) :
    (prefixAltSet pat132 (m + 3)).card + (prefixAltSet pat231 (m + 3)).card =
      Nat.eulerZigzag (m + 3) := by
  have hdisj : Disjoint (prefixAltSet pat132 (m + 3)) (prefixAltSet pat231 (m + 3)) := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    rw [mem_prefixAltSet_iff_of_le (by omega)] at h1 h2
    exact ne_of_apply_val_ne 0 (by simp) (h1.2.symm.trans h2.2)
  have hunion : prefixAltSet pat132 (m + 3) ∪ prefixAltSet pat231 (m + 3) =
      Perm.upDownPerms (m + 3) := by
    ext σ; simp only [Finset.mem_union,
      mem_prefixAltSet_iff_of_le (k := 3) (n := m + 3) (by omega),
      blockStandardize_zero_three_eq_pat132_iff (n := m + 3) (by omega),
      blockStandardize_zero_three_eq_pat231_iff (n := m + 3) (by omega), Perm.mem_upDownPerms_iff]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hud ↦ ?_⟩
    have hud' := (Perm.isUpDown_iff σ).mp hud
    rcases lt_or_gt_of_ne (perm_apply_ne σ (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩)
        (by simp)) with h02 | h20
    · left; exact ⟨hud, h02, by simpa [show ¬ Even 1 by decide] using hud' 1 (by omega)⟩
    · right; exact ⟨hud, h20, by simpa using hud' 0 (by omega)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.eulerZigzag_def]
private lemma card_prefixAltSet_pat132_add_mul_four (n : ℕ) :
    (prefixAltSet pat132 (n + 4)).card + (n + 4) * Nat.eulerZigzag (n + 3) =
      2 * Nat.eulerZigzag (n + 4) := by
  have h1 := card_prefixAltSet_pat231_add_eulerZigzag (n + 1)
  have h2 := card_prefixAltSet_pat132_add_pat231 (n + 1)
  rw [card_prefixAltSet_congr pat231 (by omega : n + 1 + 3 = n + 4)] at h1 h2
  rw [card_prefixAltSet_congr pat132 (by omega : n + 1 + 3 = n + 4)] at h2
  simp only [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega] at h1 h2; omega

/-- Decomposition `prefixAltSet pat132 n = prefixAltSet pat1324 n ∪ prefixAltSet pat1423 n`
for `n ≥ 4`. -/
theorem prefixAltSet_pat132_eq_union {n : ℕ} (hn : 4 ≤ n) :
    prefixAltSet pat132 n = prefixAltSet pat1324 n ∪ prefixAltSet pat1423 n := by
  ext σ; simp only [Finset.mem_union, mem_prefixAltSet_iff_of_le (k := 3) (n := n) (by omega),
    mem_prefixAltSet_iff_of_le hn, blockStandardize_zero_three_eq_pat132_iff (n := n) (by omega),
    blockStandardize_zero_four_eq_pat1324_iff hn, blockStandardize_zero_four_eq_pat1423_iff hn]
  refine ⟨fun ⟨hud, h02, h21⟩ ↦ ?_, ?_⟩
  · have h23 : σ ⟨2, by omega⟩ < σ ⟨3, by omega⟩ := by
      simpa [show Even 2 by decide] using (Perm.isUpDown_iff σ).mp hud 2 (by omega)
    rcases lt_or_gt_of_ne (perm_apply_ne σ (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩)
        (by simp)) with h13 | h31
    · left; exact ⟨hud, h02, h21, h13⟩
    · right; exact ⟨hud, h02, h23, h31⟩
  · rintro (⟨hud, h02, h21, _⟩ | ⟨hud, h02, h23, h31⟩)
    · exact ⟨hud, h02, h21⟩
    · exact ⟨hud, h02, h23.trans h31⟩

/-- `prefixAltSet pat1324 n` and `prefixAltSet pat1423 n` are disjoint for all `n`. -/
theorem disjoint_prefixAltSet_pat1324_pat1423 (n : ℕ) :
    Disjoint (prefixAltSet pat1324 n) (prefixAltSet pat1423 n) := by
  rw [Finset.disjoint_left]; intro σ h1 h2
  rcases mem_prefixAltSet_iff.mp h1 with ⟨_, _, eq1⟩
  rcases mem_prefixAltSet_iff.mp h2 with ⟨_, _, eq2⟩
  exact ne_of_apply_val_ne 1 (by simp) (eq1.symm.trans eq2)
private lemma card_prefixAltSet_pat1423_add_eulerZigzag (n : ℕ) :
    (prefixAltSet pat1423 (n + 4)).card + (n + 4) * Nat.eulerZigzag (n + 3) +
      (n + 4).choose 2 * Nat.eulerZigzag (n + 2) = 3 * Nat.eulerZigzag (n + 4) := by
  have hunion : (prefixAltSet pat132 (n + 4)).card =
      (prefixAltSet pat1324 (n + 4)).card + (prefixAltSet pat1423 (n + 4)).card := by
    rw [prefixAltSet_pat132_eq_union (by omega),
      Finset.card_union_of_disjoint (disjoint_prefixAltSet_pat1324_pat1423 (n + 4))]
  have := card_prefixAltSet_pat132_add_mul_four n
  have := card_prefixAltSet_pat1324_add_eulerZigzag n; omega

/-- Closed Euler-number formula for `|A^{1423}(n + 4)|`. -/
theorem card_prefixAltSet_pat1423 (n : ℕ) :
    (prefixAltSet pat1423 (n + 4)).card =
      3 * Nat.eulerZigzag (n + 4) - (n + 4) * Nat.eulerZigzag (n + 3) -
        (n + 4).choose 2 * Nat.eulerZigzag (n + 2) := by
  have := card_prefixAltSet_pat1423_add_eulerZigzag n; omega

/-- Inclusion-exclusion relation expressing `|A^{1423}(n + 4)|` via `|A^{231}(n + 3)|` and
`|A^{1324}(n + 4)|`. -/
theorem card_prefixAltSet_pat1423_eq_sub_pat231 (n : ℕ) :
    (prefixAltSet pat1423 (n + 4)).card =
      (n + 4) * (prefixAltSet pat231 (n + 3)).card - 3 * (prefixAltSet pat1324 (n + 4)).card := by
  have := card_prefixAltSet_pat1423_add_eulerZigzag n
  have := card_prefixAltSet_pat1324_add_eulerZigzag n
  have hmul : (n + 4) * (prefixAltSet pat231 (n + 3)).card +
      (n + 4) * Nat.eulerZigzag (n + 3) = (n + 4) * (n + 3) * Nat.eulerZigzag (n + 2) := by
    rw [← Nat.mul_add, card_prefixAltSet_pat231_add_eulerZigzag n, mul_assoc]
  have hchoose : 2 * (n + 4).choose 2 = (n + 4) * (n + 3) := by
    simpa [Nat.choose_two_right, Nat.add_sub_cancel] using
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 4)).two_dvd)
  have hchooseE : 2 * ((n + 4).choose 2 * Nat.eulerZigzag (n + 2)) =
      (n + 4) * (n + 3) * Nat.eulerZigzag (n + 2) := by rw [← mul_assoc, hchoose]
  omega

/-- Expanded inclusion-exclusion formula for `|A^{1423}(n + 4)|` via Euler numbers. -/
theorem card_prefixAltSet_pat1423_eq_sub_eulerZigzag (n : ℕ) :
    (prefixAltSet pat1423 (n + 4)).card =
      (n + 4) * ((n + 3) * Nat.eulerZigzag (n + 2) - Nat.eulerZigzag (n + 3)) -
        3 * (prefixAltSet pat1324 (n + 4)).card := by
  have h231 : (prefixAltSet pat231 (n + 3)).card =
      (n + 3) * Nat.eulerZigzag (n + 2) - Nat.eulerZigzag (n + 3) := by
    have := card_prefixAltSet_pat231_add_eulerZigzag n; omega
  rw [card_prefixAltSet_pat1423_eq_sub_pat231, h231]

/-- Exponential generating series coefficient identity for `prefixAltSet pat1423` (`n ≥ 4`). -/
theorem coeff_egf_prefixAltSet_pat1423 {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat1423 m).card : ℝ)) =
      PowerSeries.coeff n (((1 / 2 : ℝ) • (-PowerSeries.X ^ 2 - 2 * PowerSeries.X + 6)) *
        PowerSeries.eulerZigzagSeries ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rcases coeff_X_mul_eulerZigzagSeries m with ⟨hX2, hX, hez⟩
  have := card_prefixAltSet_pat1423_add_eulerZigzag m
  rw [coeff_egf_real, card_prefixAltSet_pat1423, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    show (2 : PowerSeries ℝ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    show (6 : PowerSeries ℝ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm]
  simp only [Algebra.smul_mul_assoc, add_mul, sub_mul, neg_mul, mul_assoc, map_smul, map_add,
    map_sub, map_neg, smul_eq_mul, PowerSeries.coeff_C_mul, hX2, hX, hez]
  push_cast; ring
private lemma eval_pat1423 (m c : ℕ) {k2 k3 k e2 e3 e4 v : ℕ}
    (hm2 : m + 2 = k2) (hm3 : m + 3 = k3) (hk : m + 4 = k) (hc : 2 * c = k * (k - 1))
    (h2 : Nat.eulerZigzag k2 = e2) (h3 : Nat.eulerZigzag k3 = e3) (h4 : Nat.eulerZigzag k = e4)
    (hv : 3 * e4 - k * e3 - c * e2 = v) : (prefixAltSet pat1423 k).card = v := by
  subst hm2 hm3 hk; rw [card_prefixAltSet_pat1423, choose_two_of_mul hc, h2, h3, h4, hv]

theorem card_prefixAltSet_pat1423_four : (prefixAltSet pat1423 4).card = 1 :=
  eval_pat1423 0 6 rfl rfl rfl rfl ez2 ez3 ez4 rfl
theorem card_prefixAltSet_pat1423_five : (prefixAltSet pat1423 5).card = 3 :=
  eval_pat1423 1 10 rfl rfl rfl rfl ez3 ez4 ez5 rfl
theorem card_prefixAltSet_pat1423_six : (prefixAltSet pat1423 6).card = 12 :=
  eval_pat1423 2 15 rfl rfl rfl rfl ez4 ez5 ez6 rfl
theorem card_prefixAltSet_pat1423_seven : (prefixAltSet pat1423 7).card = 53 :=
  eval_pat1423 3 21 rfl rfl rfl rfl ez5 ez6 ez7 rfl
theorem card_prefixAltSet_pat1423_eight : (prefixAltSet pat1423 8).card = 271 :=
  eval_pat1423 4 28 rfl rfl rfl rfl ez6 ez7 ez8 rfl
theorem card_prefixAltSet_pat1423_nine : (prefixAltSet pat1423 9).card = 1551 :=
  eval_pat1423 5 36 rfl rfl rfl rfl ez7 ez8 ez9 rfl

/-- Prefix equivalence between `2413` and `1423`: `|A^{2413}(n)| = |A^{1423}(n)|` for all `n`. -/
theorem card_prefixAltSet_pat2413 (n : ℕ) :
    (prefixAltSet pat2413 n).card = (prefixAltSet pat1423 n).card :=
  card_prefixAltSet_eq_of_apply_last_eq (by omega) pat2413_mem_upDownPerms
    pat1423_mem_upDownPerms (Fin.ext (by simp)) n

/-- Equality of exponential generating series for prefix patterns `2413` and `1423`. -/
theorem egf_prefixAltSet_pat2413 :
    PowerSeries.egf (fun n ↦ ((prefixAltSet pat2413 n).card : ℝ)) =
      PowerSeries.egf (fun n ↦ ((prefixAltSet pat1423 n).card : ℝ)) :=
  egf_prefixAltSet_eq_of_apply_last_eq (by omega) pat2413_mem_upDownPerms
    pat1423_mem_upDownPerms (Fin.ext (by simp))

/-- Exponential generating series coefficient identity for `prefixAltSet pat2413` (`n ≥ 4`). -/
theorem coeff_egf_prefixAltSet_pat2413 {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat2413 m).card : ℝ)) =
      PowerSeries.coeff n (((1 / 2 : ℝ) • (-PowerSeries.X ^ 2 - 2 * PowerSeries.X + 6)) *
        PowerSeries.eulerZigzagSeries ℝ) := by
  rw [egf_prefixAltSet_pat2413, coeff_egf_prefixAltSet_pat1423 hn]

/-! ### Section 3.3: Pattern `3412` and partition over `upDownPerms 4` -/

/-- Disjoint union decomposition of `upDownPerms n` over `P ∈ upDownPerms 4` (`n ≥ 4`). -/
theorem upDownPerms_eq_biUnion_prefixAltSet_four {n : ℕ} (hn : 4 ≤ n) :
    Perm.upDownPerms n = (Perm.upDownPerms 4).biUnion fun P ↦ prefixAltSet P n := by
  ext σ; simp only [Finset.mem_biUnion, Perm.mem_upDownPerms_iff, mem_prefixAltSet_iff_of_le hn]
  refine ⟨fun hud ↦ ⟨σ.blockStandardize 0 4 (by omega), ?_, hud, rfl⟩, fun ⟨_, _, hud, _⟩ ↦ hud⟩
  rw [Perm.isUpDown_iff] at hud ⊢; intro j hj
  rw [Perm.blockStandardize_lt_iff, Perm.blockStandardize_lt_iff]
  simpa [Nat.zero_add] using hud j (by omega)

/-- For `n ≥ 4`, the sizes of `prefixAltSet P n` over `P ∈ upDownPerms 4` sum to `E_n`. -/
theorem sum_card_prefixAltSet_four {n : ℕ} (hn : 4 ≤ n) :
    ∑ P ∈ Perm.upDownPerms 4, (prefixAltSet P n).card = Nat.eulerZigzag n := by
  rw [Nat.eulerZigzag_def, upDownPerms_eq_biUnion_prefixAltSet_four hn, Finset.card_biUnion]
  intro P _ Q _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro σ hP hQ
  rw [mem_prefixAltSet_iff_of_le hn] at hP hQ; exact hne (hP.2.symm.trans hQ.2)

/-- Explicit 5-pattern partition identity over `{1324, 1423, 2314, 2413, 3412}` (`n ≥ 4`). -/
theorem add_card_prefixAltSet_four {n : ℕ} (hn : 4 ≤ n) :
    (prefixAltSet pat1324 n).card + (prefixAltSet pat1423 n).card +
      (prefixAltSet pat2314 n).card + (prefixAltSet pat2413 n).card +
      (prefixAltSet pat3412 n).card = Nat.eulerZigzag n := by
  have h := sum_card_prefixAltSet_four hn
  rw [upDownPerms_four_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton] at h
  · omega
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exacts [ne_of_apply_val_ne 0 (by simp),
    ⟨ne_of_apply_val_ne 1 (by simp), ne_of_apply_val_ne 0 (by simp)⟩,
    ⟨ne_of_apply_val_ne 0 (by simp), ne_of_apply_val_ne 0 (by simp),
      ne_of_apply_val_ne 0 (by simp)⟩,
    ⟨ne_of_apply_val_ne 1 (by simp), ne_of_apply_val_ne 0 (by simp),
      ne_of_apply_val_ne 0 (by simp), ne_of_apply_val_ne 0 (by simp)⟩]
private lemma card_prefixAltSet_pat3412_add_eulerZigzag (n : ℕ) :
    (prefixAltSet pat3412 (n + 4)).card + 3 * Nat.eulerZigzag (n + 4) =
      2 * (n + 4) * Nat.eulerZigzag (n + 3) := by
  have hsum := add_card_prefixAltSet_four (n := n + 4) (by omega)
  rw [card_prefixAltSet_pat2314, card_prefixAltSet_pat2413] at hsum
  have hunion : (prefixAltSet pat132 (n + 4)).card =
      (prefixAltSet pat1324 (n + 4)).card + (prefixAltSet pat1423 (n + 4)).card := by
    rw [prefixAltSet_pat132_eq_union (by omega),
      Finset.card_union_of_disjoint (disjoint_prefixAltSet_pat1324_pat1423 (n + 4))]
  have := card_prefixAltSet_pat132_add_mul_four n; rw [mul_assoc]; omega

/-- Closed Euler-number formula `|A^{3412}(n + 4)| = 2 (n + 4) E_{n + 3} - 3 E_{n + 4}`. -/
theorem card_prefixAltSet_pat3412 (n : ℕ) :
    (prefixAltSet pat3412 (n + 4)).card =
      2 * (n + 4) * Nat.eulerZigzag (n + 3) - 3 * Nat.eulerZigzag (n + 4) := by
  have := card_prefixAltSet_pat3412_add_eulerZigzag n; omega
private lemma card_prefixAltSet_pat231_le_choose_three (n : ℕ) :
    (prefixAltSet pat231 (n + 4)).card ≤ (n + 4).choose 3 * Nat.eulerZigzag (n + 1) := by
  let F := Finset.univ.filter fun σ : Perm (Fin (n + 4)) ↦
    σ.blockStandardize 0 3 (by omega) ∈ ({pat231} : Finset (Perm (Fin 3))) ∧
      σ.blockStandardize 3 (n + 1) (by omega) ∈ Perm.downUpPerms (n + 1)
  have hF_card : F.card = (n + 4).choose 3 * Nat.eulerZigzag (n + 1) := by
    simpa [F, Perm.card_downUpPerms_eq_card_upDownPerms, Nat.eulerZigzag_def] using
      card_filter_blockStandardize_eq (m := n + 4) (k := 3) (l := n + 1) (by omega)
        {pat231} (Perm.downUpPerms (n + 1))
  rw [← hF_card]; refine Finset.card_le_card fun σ hσ ↦ ?_
  rw [mem_prefixAltSet_iff_of_le (by omega), Perm.isUpDown_iff] at hσ
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hσ.2,
    Perm.mem_downUpPerms_iff,
    isDownUp_blockStandardize_odd_iff (n + 4) 3 (n + 1) (by omega) (by decide)]
  exact fun j _ hj ↦ hσ.1 j hj

/-- Hasse-diagram inclusion-exclusion decomposition of `|A^{3412}(n + 4)|`. -/
theorem card_prefixAltSet_pat3412_eq_inclusion_exclusion (n : ℕ) :
    (prefixAltSet pat3412 (n + 4)).card =
      ((n + 4) * (n + 3).choose 2 * Nat.eulerZigzag (n + 1) -
          (n + 4) * Nat.eulerZigzag (n + 3)) -
        3 * ((n + 4).choose 3 * Nat.eulerZigzag (n + 1) -
          (prefixAltSet pat231 (n + 4)).card) := by
  have h3412 := card_prefixAltSet_pat3412_add_eulerZigzag n; rw [mul_assoc] at h3412
  have h231 := card_prefixAltSet_pat231_add_eulerZigzag (n + 1)
  rw [card_prefixAltSet_congr pat231 (by omega : n + 1 + 3 = n + 4)] at h231
  simp only [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega] at h231
  have := card_prefixAltSet_pat231_le_choose_three n
  have hle_min : Nat.eulerZigzag (n + 3) ≤ (n + 3).choose 2 * Nat.eulerZigzag (n + 1) := by
    rcases n with _ | m
    · simp only [Nat.zero_add, Nat.eulerZigzag_one, ez3,
        choose_two_of_mul (k := 3) (c := 3) rfl]; omega
    · have := card_upUpUpDownPerms_add_eulerZigzag m
      simp only [show m + 1 + 3 = m + 4 by omega, show m + 1 + 1 = m + 2 by omega]; omega
  have hchoose3 : (n + 4) * (n + 3).choose 2 = 3 * (n + 4).choose 3 := by
    linarith [Nat.add_one_mul_choose_eq (n + 3) 2]
  have hchoose3E : (n + 4) * (n + 3).choose 2 * Nat.eulerZigzag (n + 1) =
      3 * ((n + 4).choose 3 * Nat.eulerZigzag (n + 1)) := by rw [hchoose3, mul_assoc]
  have : (n + 4) * Nat.eulerZigzag (n + 3) ≤
      (n + 4) * (n + 3).choose 2 * Nat.eulerZigzag (n + 1) := by
    simpa [mul_assoc] using Nat.mul_le_mul_left (n + 4) hle_min
  rw [Nat.mul_sub, ← hchoose3E]; omega

/-- Exponential generating series coefficient identity for `prefixAltSet pat3412` (`n ≥ 4`). -/
theorem coeff_egf_prefixAltSet_pat3412 {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat3412 m).card : ℝ)) =
      PowerSeries.coeff n ((2 * PowerSeries.X - 3) * PowerSeries.eulerZigzagSeries ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rcases coeff_X_mul_eulerZigzagSeries m with ⟨_, hX, hez⟩
  have := card_prefixAltSet_pat3412_add_eulerZigzag m
  rw [coeff_egf_real, card_prefixAltSet_pat3412, Nat.cast_sub (by omega),
    show (2 : PowerSeries ℝ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    show (3 : PowerSeries ℝ) = PowerSeries.C 3 from (map_ofNat PowerSeries.C 3).symm]
  simp only [sub_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, hX, hez]; push_cast; ring
private lemma eval_pat3412 (m : ℕ) {k3 k e3 e4 v : ℕ} (hm3 : m + 3 = k3) (hk : m + 4 = k)
    (h3 : Nat.eulerZigzag k3 = e3) (h4 : Nat.eulerZigzag k = e4)
    (hv : 2 * k * e3 - 3 * e4 = v) : (prefixAltSet pat3412 k).card = v := by
  subst hm3 hk; rw [card_prefixAltSet_pat3412, h3, h4, hv]
theorem card_prefixAltSet_pat3412_four : (prefixAltSet pat3412 4).card = 1 :=
  eval_pat3412 0 rfl rfl ez3 ez4 rfl
theorem card_prefixAltSet_pat3412_five : (prefixAltSet pat3412 5).card = 2 :=
  eval_pat3412 1 rfl rfl ez4 ez5 rfl
theorem card_prefixAltSet_pat3412_six : (prefixAltSet pat3412 6).card = 9 :=
  eval_pat3412 2 rfl rfl ez5 ez6 rfl
theorem card_prefixAltSet_pat3412_seven : (prefixAltSet pat3412 7).card = 38 :=
  eval_pat3412 3 rfl rfl ez6 ez7 rfl
theorem card_prefixAltSet_pat3412_eight : (prefixAltSet pat3412 8).card = 197 :=
  eval_pat3412 4 rfl rfl ez7 ez8 rfl
theorem card_prefixAltSet_pat3412_nine : (prefixAltSet pat3412 9).card = 1122 :=
  eval_pat3412 5 rfl rfl ez8 ez9 rfl
theorem card_prefixAltSet_pat3412_ten : (prefixAltSet pat3412 10).card = 7157 :=
  eval_pat3412 6 rfl rfl ez9 ez10 rfl

/-! ### Section 3.4: Finite and asymptotic comparisons -/

private lemma cast_choose_two_real {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [← Nat.choose_two_right] at h
  have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hn, Nat.cast_one] at hreal; linarith

/-- Exact difference `|A^{1324}(n)| - |A^{1423}(n)|` (`n ≥ 4`) in terms of Euler numbers. -/
theorem sub_card_prefixAltSet_pat1324_pat1423 {n : ℕ} (hn : 4 ≤ n) :
    ((prefixAltSet pat1324 n).card : ℝ) - (prefixAltSet pat1423 n).card =
      (n : ℝ) * ((n : ℝ) - 1) * Nat.eulerZigzag (n - 2) +
        (n : ℝ) * Nat.eulerZigzag (n - 1) - 4 * Nat.eulerZigzag n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hc1 := congrArg (Nat.cast (R := ℝ)) (card_prefixAltSet_pat1324_add_eulerZigzag m)
  have hc2 := congrArg (Nat.cast (R := ℝ)) (card_prefixAltSet_pat1423_add_eulerZigzag m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    cast_choose_two_real (by omega : 1 ≤ m + 4)] at hc1 hc2
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega,
    Nat.cast_add, Nat.cast_ofNat] at hc1 hc2 ⊢; linarith

/-- Exact difference `|A^{1423}(n)| - |A^{3412}(n)|` (`n ≥ 4`) in terms of Euler numbers. -/
theorem sub_card_prefixAltSet_pat1423_pat3412 {n : ℕ} (hn : 4 ≤ n) :
    ((prefixAltSet pat1423 n).card : ℝ) - (prefixAltSet pat3412 n).card =
      6 * Nat.eulerZigzag n -
        (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Nat.eulerZigzag (n - 2) -
        3 * (n : ℝ) * Nat.eulerZigzag (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hc2 := congrArg (Nat.cast (R := ℝ)) (card_prefixAltSet_pat1423_add_eulerZigzag m)
  have hc3 := congrArg (Nat.cast (R := ℝ)) (card_prefixAltSet_pat3412_add_eulerZigzag m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    cast_choose_two_real (by omega : 1 ≤ m + 4)] at hc2 hc3
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega,
    Nat.cast_add, Nat.cast_ofNat] at hc2 hc3 ⊢; linarith

/-- Asymptotic ratio limit for `|A^{1324}(n)| - |A^{1423}(n)|` over `E_n`. -/
theorem tendsto_sub_card_pat1324_pat1423_div_eulerZigzag :
    Tendsto (fun n ↦ (((prefixAltSet pat1324 n).card : ℝ) - (prefixAltSet pat1423 n).card) /
      (Nat.eulerZigzag n : ℝ)) atTop (nhds ((Real.pi ^ 2 + 2 * Real.pi - 16) / 4)) := by
  have hcomb := (Nat.tendsto_mul_eulerZigzag_sub_two_div.add
    Nat.tendsto_mul_eulerZigzag_pred_div).sub (tendsto_const_nhds (x := (4 : ℝ)))
  rw [show (Real.pi / 2) ^ 2 + Real.pi / 2 - 4 = (Real.pi ^ 2 + 2 * Real.pi - 16) / 4 by ring]
    at hcomb
  refine hcomb.congr' ?_; filter_upwards [eventually_ge_atTop 4] with n hn
  rw [sub_card_prefixAltSet_pat1324_pat1423 hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have : (n.eulerZigzag : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.eulerZigzag_pos n).ne'; field_simp

/-- Asymptotic ratio limit for `|A^{1423}(n)| - |A^{3412}(n)|` over `E_n`. -/
theorem tendsto_sub_card_pat1423_pat3412_div_eulerZigzag :
    Tendsto (fun n ↦ (((prefixAltSet pat1423 n).card : ℝ) - (prefixAltSet pat3412 n).card) /
      (Nat.eulerZigzag n : ℝ)) atTop (nhds ((48 - Real.pi ^ 2 - 12 * Real.pi) / 8)) := by
  have hcomb := ((tendsto_const_nhds (x := (6 : ℝ))).sub
    (Nat.tendsto_mul_eulerZigzag_sub_two_div.const_mul (1 / 2 : ℝ))).sub
    (Nat.tendsto_mul_eulerZigzag_pred_div.const_mul (3 : ℝ))
  rw [show 6 - (1 / 2 : ℝ) * (Real.pi / 2) ^ 2 - 3 * (Real.pi / 2) =
      (48 - Real.pi ^ 2 - 12 * Real.pi) / 8 by ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards [eventually_ge_atTop 4] with n hn
  rw [sub_card_prefixAltSet_pat1423_pat3412 hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have : (n.eulerZigzag : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.eulerZigzag_pos n).ne'; field_simp

/-- Positivity of the normalized asymptotic gap `(π^2 + 2π - 16) / 4 > 0`. -/
theorem pat1324_sub_pat1423_limit_pos : 0 < (Real.pi ^ 2 + 2 * Real.pi - 16) / 4 := by
  have : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4; nlinarith
/-- Positivity of the normalized asymptotic gap `(48 - π^2 - 12π) / 8 > 0`. -/
theorem pat1423_sub_pat3412_limit_pos : 0 < (48 - Real.pi ^ 2 - 12 * Real.pi) / 8 := by
  have : 0 < Real.pi := Real.pi_pos; have : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4; nlinarith

/-- Eventual strict dominance `|A^{3412}(n)| < |A^{1423}(n)| < |A^{1324}(n)|` as `n → ∞`. -/
theorem eventually_card_prefixAltSet_pat1324_gt_pat1423_gt_pat3412 :
    ∀ᶠ n in Filter.atTop, (prefixAltSet pat1423 n).card < (prefixAltSet pat1324 n).card ∧
      (prefixAltSet pat3412 n).card < (prefixAltSet pat1423 n).card := by
  filter_upwards [tendsto_sub_card_pat1324_pat1423_div_eulerZigzag.eventually
      (lt_mem_nhds pat1324_sub_pat1423_limit_pos),
    tendsto_sub_card_pat1423_pat3412_div_eulerZigzag.eventually
      (lt_mem_nhds pat1423_sub_pat3412_limit_pos)] with n hn1 hn2
  have hEn : 0 < (Nat.eulerZigzag n : ℝ) := Nat.cast_pos.mpr (Nat.eulerZigzag_pos n)
  have hsub1 : 0 < ((prefixAltSet pat1324 n).card : ℝ) - (prefixAltSet pat1423 n).card := by
    have hm := mul_pos hn1 hEn; rwa [div_mul_cancel₀ _ hEn.ne'] at hm
  have hsub2 : 0 < ((prefixAltSet pat1423 n).card : ℝ) - (prefixAltSet pat3412 n).card := by
    have hm := mul_pos hn2 hEn; rwa [div_mul_cancel₀ _ hEn.ne'] at hm
  exact ⟨(Nat.cast_lt (α := ℝ)).mp (by linarith), (Nat.cast_lt (α := ℝ)).mp (by linarith)⟩

/-- Boundary case `n = 4`: all five length-4 prefix classes have size `1`. -/
theorem card_prefixAltSet_four_eq :
    (prefixAltSet pat1324 4).card = 1 ∧ (prefixAltSet pat2314 4).card = 1 ∧
      (prefixAltSet pat1423 4).card = 1 ∧ (prefixAltSet pat2413 4).card = 1 ∧
      (prefixAltSet pat3412 4).card = 1 :=
  ⟨card_prefixAltSet_pat1324_four,
    (card_prefixAltSet_pat2314 4).trans card_prefixAltSet_pat1324_four,
    card_prefixAltSet_pat1423_four,
    (card_prefixAltSet_pat2413 4).trans card_prefixAltSet_pat1423_four,
    card_prefixAltSet_pat3412_four⟩

/-- At `n = 5`, the strict dominance chain `2 < 3 < 4` already holds. -/
theorem card_prefixAltSet_five_strict_chain :
    (prefixAltSet pat3412 5).card < (prefixAltSet pat1423 5).card ∧
      (prefixAltSet pat1423 5).card < (prefixAltSet pat1324 5).card := by
  rw [card_prefixAltSet_pat3412_five, card_prefixAltSet_pat1423_five,
    card_prefixAltSet_pat1324_five]; omega

/-- For `n ∈ [5, 6, 7, 8, 9]`, the strict dominance chain
`|A^{3412}(n)| < |A^{1423}(n)| < |A^{1324}(n)|` holds. -/
theorem card_prefixAltSet_strict_chain_five_to_nine :
    ∀ n ∈ ([5, 6, 7, 8, 9] : List ℕ),
      (prefixAltSet pat3412 n).card < (prefixAltSet pat1423 n).card ∧
        (prefixAltSet pat1423 n).card < (prefixAltSet pat1324 n).card := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rw [card_prefixAltSet_pat3412_five, card_prefixAltSet_pat1423_five,
      card_prefixAltSet_pat1324_five]; omega
  · rw [card_prefixAltSet_pat3412_six, card_prefixAltSet_pat1423_six,
      card_prefixAltSet_pat1324_six]; omega
  · rw [card_prefixAltSet_pat3412_seven, card_prefixAltSet_pat1423_seven,
      card_prefixAltSet_pat1324_seven]; omega
  · rw [card_prefixAltSet_pat3412_eight, card_prefixAltSet_pat1423_eight,
      card_prefixAltSet_pat1324_eight]; omega
  · rw [card_prefixAltSet_pat3412_nine, card_prefixAltSet_pat1423_nine,
      card_prefixAltSet_pat1324_nine]; omega

end Papers.arxiv_2502_10727
