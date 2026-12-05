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

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_10727.Defs

import PaperLib.Combinatorics.AlternatingPerm.Circular
import PaperLib.Combinatorics.Enumerative.DerivativePolynomial.Andre
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alternating Permutations with Restricted Prefix of Length 3

Complete formalization of Section 2 (`main.tex:213-364`) of Ran Pan and Jeffrey Remmel,
*"Counting alternating permutations with restricted prefix and suffix"* (`arXiv:2502.10727`),
under standard Lean axioms:
* **Section 2.1**: Enumeration of $A^{231}(n + 3)$, equinumerosity with `upUpDownPerms`, formal
  and real-analytic EGFs, value-gap enumeration (`prefixGap231Set`), and initial terms.
* **Section 2.2**: Partition $A_n = A^{132}(n) \sqcup A^{231}(n)$ (`n ≥ 3`), enumeration of
  $A^{132}(n + 3)$, formal and real-analytic EGFs, `prefixGap132Set`, and initial terms.
* **Section 2.3**: Enumeration of $\sigma_2 > \max\{\sigma_1, \sigma_3\} + 1$ (`prefixMidGapMaxSet`)
  via `prefixMidGap132Set` and `prefixMidGap231Set`, $n = 3$ boundary, EGFs, and initial terms.
-/

public section

namespace Papers.arxiv_2502_10727

open Equiv MeasureTheory PaperLib
open scoped Nat

/-! ### Euler zigzag values `E_7 .. E_{12}` and structural permutation helpers -/

private lemma eulerZigzag_eval_from (E : ℕ → ℕ)
    (hrec : ∀ n, 1 ≤ n → 2 * E (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k))
    (h0 : E 0 = 1) (h1 : E 1 = 1) (h2 : E 2 = 1) (h3 : E 3 = 2) (h4 : E 4 = 5) (h5 : E 5 = 16)
    (h6 : E 6 = 61) :
    E 7 = 272 ∧ E 8 = 1385 ∧ E 9 = 7936 ∧ E 10 = 50521 ∧ E 11 = 353792 ∧ E 12 = 2702765 := by
  have hstep {n v : ℕ} (hn : 1 ≤ n)
      (hs : ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k) = 2 * v) : E (n + 1) = v := by
    have h := hrec n hn; omega
  refine ⟨hstep (n := 6) (by omega) (by norm_num [Finset.sum_range_succ,
      Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6]), ?_⟩
  have h7 : E 7 = 272 := hstep (n := 6) (by omega) (by norm_num [Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6])
  have h8 : E 8 = 1385 := hstep (n := 7) (by omega) (by norm_num [Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7])
  have h9 : E 9 = 7936 := hstep (n := 8) (by omega) (by norm_num [Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8])
  have h10 : E 10 = 50521 := hstep (n := 9) (by omega) (by norm_num [Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9])
  have h11 : E 11 = 353792 := hstep (n := 10) (by omega) (by norm_num [Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10])
  exact ⟨h8, h9, h10, h11, hstep (n := 11) (by omega) (by norm_num [Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11])⟩

private lemma eulerZigzag_seven_to_twelve :
    Nat.eulerZigzag 7 = 272 ∧ Nat.eulerZigzag 8 = 1385 ∧ Nat.eulerZigzag 9 = 7936 ∧
    Nat.eulerZigzag 10 = 50521 ∧ Nat.eulerZigzag 11 = 353792 ∧ Nat.eulerZigzag 12 = 2702765 :=
  eulerZigzag_eval_from Nat.eulerZigzag (fun _ hn ↦ Nat.two_mul_eulerZigzag_succ hn)
    Nat.eulerZigzag_zero Nat.eulerZigzag_one Nat.eulerZigzag_two Nat.eulerZigzag_three
    Nat.eulerZigzag_four Nat.eulerZigzag_five Nat.eulerZigzag_six

private lemma sub_cast_of_add {a b c : ℕ} (h : a + b = c) : (a : ℝ) = (c : ℝ) - (b : ℝ) := by
  have hq := congrArg (Nat.cast (R := ℝ)) h; push_cast at hq ⊢; linarith

private lemma mul_swap_zero_one_vals {m : ℕ} (σ : Perm (Fin (m + 3))) :
    let i0 : Fin (m + 3) := ⟨0, by omega⟩; let i1 : Fin (m + 3) := ⟨1, by omega⟩
    (σ * Equiv.swap i0 i1) ⟨0, by omega⟩ = σ i1 ∧ (σ * Equiv.swap i0 i1) ⟨1, by omega⟩ = σ i0 ∧
    ∀ j, 2 ≤ j → ∀ (hj : j < m + 3), (σ * Equiv.swap i0 i1) ⟨j, hj⟩ = σ ⟨j, hj⟩ := by
  refine ⟨by change σ (Equiv.swap _ _ _) = _; rw [Equiv.swap_apply_left],
    by change σ (Equiv.swap _ _ _) = _; rw [Equiv.swap_apply_right], fun j hj2 hj ↦ ?_⟩
  simp only [Perm.mul_apply]; rw [Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega)]

private lemma card_filter_blockStandardize_one (l : ℕ) (T : Finset (Perm (Fin l))) :
    (Finset.univ.filter fun τ : Perm (Fin (l + 1)) ↦
        τ.blockStandardize 1 l (by omega) ∈ T).card = (l + 1) * T.card := by
  let e : Perm (Fin (1 + l)) ≃ Perm (Fin (l + 1)) :=
    Equiv.permCongr (finCongr (Nat.add_comm 1 l))
  have hstd (σ : Perm (Fin (1 + l))) :
      (e σ).blockStandardize 1 l (by omega) = σ.blockStandardize 1 l le_rfl :=
    (Perm.standardize_eq_of_isOrderIsomorphic _ fun _ _ ↦ by
      rw [Perm.blockStandardize_lt_iff]; rfl).symm
  have hcard : (Finset.univ.filter fun τ : Perm (Fin (l + 1)) ↦
        τ.blockStandardize 1 l (by omega) ∈ T).card =
      (Finset.univ.filter fun σ : Perm (Fin (1 + l)) ↦
        σ.blockStandardize 0 1 (by omega) ∈ (Finset.univ : Finset (Perm (Fin 1))) ∧
          σ.blockStandardize 1 l le_rfl ∈ T).card := by
    symm; refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun τ hτ ↦ ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rwa [hstd]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      have h1 := hstd (e.symm τ); rw [e.apply_symm_apply] at h1; rwa [← h1]
  rw [hcard, Perm.card_filter_blockStandardize_two]; simp [Nat.add_comm 1 l]

private lemma blockStandardize_one_mem_perms_iff {l : ℕ} (τ : Perm (Fin (l + 1))) :
    (τ.blockStandardize 1 l (by omega) ∈ Perm.downUpPerms l ↔
      ∀ m : ℕ, (hm : m + 2 < l + 1) →
        if Even (m + 1) then τ ⟨m + 1, by omega⟩ < τ ⟨m + 2, hm⟩
        else τ ⟨m + 2, hm⟩ < τ ⟨m + 1, by omega⟩) ∧
    (τ.blockStandardize 1 l (by omega) ∈ Perm.upDownPerms l ↔
      ∀ m : ℕ, (hm : m + 2 < l + 1) →
        if ¬ Even (m + 1) then τ ⟨m + 1, by omega⟩ < τ ⟨m + 2, hm⟩
        else τ ⟨m + 2, hm⟩ < τ ⟨m + 1, by omega⟩) := by
  have hlt (m : ℕ) (hm : m + 2 < l + 1) :
      (τ.blockStandardize 1 l (by omega) ⟨m, by omega⟩ <
          τ.blockStandardize 1 l (by omega) ⟨m + 1, by omega⟩ ↔
        τ ⟨m + 1, by omega⟩ < τ ⟨m + 2, hm⟩) ∧
      (τ.blockStandardize 1 l (by omega) ⟨m + 1, by omega⟩ <
          τ.blockStandardize 1 l (by omega) ⟨m, by omega⟩ ↔
        τ ⟨m + 2, hm⟩ < τ ⟨m + 1, by omega⟩) := by
    simp only [Perm.blockStandardize_lt_iff]
    constructor <;> (refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (convert h using 2 <;> exact Fin.ext (by dsimp only; omega)))
  rw [Perm.mem_downUpPerms_iff, Perm.isDownUp_iff, Perm.mem_upDownPerms_iff, Perm.isUpDown_iff]
  constructor
  · refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
    · have hk := h m (by omega); rcases hlt m hm with ⟨h1, h2⟩; by_cases he : Even m
      · simp only [he, ↓reduceIte] at hk; simpa [Nat.even_add_one, he] using h2.mp hk
      · simp only [he, ↓reduceIte] at hk; simpa [Nat.even_add_one, he] using h1.mp hk
    · have hk := h m (by omega); rcases hlt m (by omega) with ⟨h1, h2⟩; by_cases he : Even m
      · simp only [Nat.even_add_one, he, not_true_eq_false, ↓reduceIte] at hk
        simpa [he] using h2.mpr hk
      · simp only [Nat.even_add_one, he, not_false_eq_true, ↓reduceIte] at hk
        simpa [he] using h1.mpr hk
  · refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
    · have hk := h m (by omega); rcases hlt m hm with ⟨h1, h2⟩; by_cases he : Even m
      · simp only [he, ↓reduceIte] at hk; simpa [Nat.even_add_one, he] using h1.mp hk
      · simp only [he, ↓reduceIte] at hk; simpa [Nat.even_add_one, he] using h2.mp hk
    · have hk := h m (by omega); rcases hlt m (by omega) with ⟨h1, h2⟩; by_cases he : Even m
      · simp only [Nat.even_add_one, he, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hk
        simpa [he] using h1.mpr hk
      · simp only [Nat.even_add_one, he, not_false_eq_true, not_true_eq_false, ↓reduceIte] at hk
        simpa [he] using h2.mpr hk

private lemma val_succAbove_cases {m : ℕ} (v : Fin (m + 2)) (w : Fin (m + 1)) :
    (w.val < v.val ∧ (v.succAbove w).val = w.val) ∨
      (v.val ≤ w.val ∧ (v.succAbove w).val = w.val + 1) := by
  by_cases h : w.castSucc < v
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact Or.inl ⟨by simpa [Fin.lt_def] using h, rfl⟩
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact Or.inr ⟨by simpa [Fin.lt_def] using h, rfl⟩

private lemma isUpDown_decomposeFin'Symm_iff {k : ℕ} (v : Fin (k + 3)) (τ : Perm (Fin (k + 2))) :
    (Perm.decomposeFin'Symm v τ).IsUpDown ↔
      v < v.succAbove (τ ⟨0, by omega⟩) ∧ τ ∈ Perm.downUpPerms (k + 2) := by
  rw [Perm.isUpDown_iff, Perm.mem_downUpPerms_iff, Perm.isDownUp_iff]
  refine ⟨fun h ↦ ⟨?_, fun m hm ↦ ?_⟩, fun ⟨h0, hdu⟩ j hj ↦ ?_⟩
  · have h0 := h 0 (by omega); simp only [Even.zero, ↓reduceIte] at h0; exact h0
  · have hm1 := h (m + 1) (by omega)
    change (if Even (m + 1) then v.succAbove (τ ⟨m, by omega⟩) < v.succAbove (τ ⟨m + 1, hm⟩)
      else v.succAbove (τ ⟨m + 1, hm⟩) < v.succAbove (τ ⟨m, by omega⟩)) at hm1
    by_cases he : Even m <;>
      simp only [Nat.even_add_one, he, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Fin.succAbove_lt_succAbove_iff] at hm1 <;> simpa [he] using hm1
  · rcases j with _ | m; · simp only [Even.zero, ↓reduceIte]; exact h0
    · have hm := hdu m (by omega)
      change (if Even (m + 1) then v.succAbove (τ ⟨m, by omega⟩) < v.succAbove (τ ⟨m + 1, _⟩)
        else v.succAbove (τ ⟨m + 1, _⟩) < v.succAbove (τ ⟨m, by omega⟩))
      by_cases he : Even m <;> simp only [he, ↓reduceIte] at hm <;>
        simpa [Nat.even_add_one, he] using hm

private lemma card_add_eulerZigzag_of_filter {k : ℕ}
    (G A : Finset (Perm (Fin (k + 3)))) (q : Perm (Fin (k + 3)) → Prop) [DecidablePred q]
    (hG : G = A.filter q) (g : Perm (Fin (k + 2)) → Fin (k + 3))
    (hfwd : ∀ τ ∈ Perm.downUpPerms (k + 2),
      Perm.decomposeFin'Symm (g τ) τ ∈ A ∧ ¬ q (Perm.decomposeFin'Symm (g τ) τ))
    (hbwd : ∀ (v : Fin (k + 3)) (τ : Perm (Fin (k + 2))),
      Perm.decomposeFin'Symm v τ ∈ A → ¬ q (Perm.decomposeFin'Symm v τ) →
        τ ∈ Perm.downUpPerms (k + 2) ∧ v = g τ) :
    G.card + Nat.eulerZigzag (k + 2) = A.card := by
  classical
  have hC : (Perm.downUpPerms (k + 2)).card = (A.filter fun σ ↦ ¬ q σ).card := by
    refine Finset.card_bij (fun τ _ ↦ Perm.decomposeFin'Symm (g τ) τ)
      (fun τ hτ ↦ Finset.mem_filter.mpr (hfwd τ hτ))
      (fun τ₁ _ τ₂ _ h ↦ ?_) (fun σ hσ ↦ ?_)
    · have h' := congrArg Perm.decomposeFin' h
      simp only [← Perm.decomposeFin'_symm, Equiv.apply_symm_apply, Prod.mk.injEq] at h'; exact h'.2
    · obtain ⟨⟨v, τ⟩, hdecomp⟩ : ∃ p, Perm.decomposeFin'.symm p = σ :=
        ⟨Perm.decomposeFin' σ, Perm.decomposeFin'.symm_apply_apply σ⟩
      rw [Perm.decomposeFin'_symm] at hdecomp; subst hdecomp
      rcases Finset.mem_filter.mp hσ with ⟨hA, hnq⟩
      rcases hbwd v τ hA hnq with ⟨hτ, hv⟩; exact ⟨τ, hτ, by rw [hv]⟩
  rw [hG, Nat.eulerZigzag_def, ← Perm.card_downUpPerms_eq_card_upDownPerms, hC,
    Finset.card_filter_add_card_filter_not]

private lemma coeff_egf_sub_eulerZigzag_div (a b : ℕ → ℕ) {n : ℕ} (hn : 3 ≤ n)
    (hadd : ∀ k, a (k + 3) + Nat.eulerZigzag (k + 2) = b (k + 3)) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ (a m : ℝ)) =
      PowerSeries.coeff n (PowerSeries.egf fun m ↦ (b m : ℝ)) -
        PowerSeries.coeff (n - 1) (PowerSeries.eulerZigzagSeries ℝ) / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf, show k + 3 - 1 = k + 2 from rfl,
    PowerSeries.coeff_eulerZigzagSeries, sub_cast_of_add (hadd k)]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Nat.factorial_succ (k + 2),
    Nat.cast_mul]
  have hk3 : ((k : ℝ) + 2 + 1) ≠ 0 := by positivity
  have hfac : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2))
  push_cast; field_simp [hk3, hfac]; ring

private lemma card_filter_eq_of_gap_add {α : Type*} (A G : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] {m : ℕ}
    (hG : G = A.filter p) (hnot : ∀ σ ∈ A, ¬ p σ ↔ q σ) (hadd : G.card + m = A.card) :
    (A.filter q).card = m := by
  have hq : A.filter q = A.filter fun σ ↦ ¬ p σ :=
    Finset.filter_congr fun σ hσ ↦ (hnot σ hσ).symm
  have hsplit : (A.filter p).card + (A.filter fun σ ↦ ¬ p σ).card = A.card :=
    Finset.card_filter_add_card_filter_not p
  rw [← hG, ← hq] at hsplit; omega

/-! ### Analytic integration helpers on `|x| < Real.pi / 2` -/

private lemma abs_mem_uIcc_le {x t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) x) : |t| ≤ |x| := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self x, neg_abs_le x],
      by linarith [le_abs_self x, neg_abs_le x]⟩

private lemma cos_pos_of_mem_uIcc {x t : ℝ} (hx : |x| < Real.pi / 2)
    (ht : t ∈ Set.uIcc (0 : ℝ) x) : 0 < Real.cos t := by
  have hlt : |t| < Real.pi / 2 := (abs_mem_uIcc_le ht).trans_lt hx
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hlt], by linarith [abs_lt.mp hlt]⟩

private lemma continuousOn_tan_add_inv_cos {x : ℝ} (hx : |x| < Real.pi / 2) :
    ContinuousOn (fun t ↦ Real.tan t + (Real.cos t)⁻¹) (Set.uIcc (0 : ℝ) x) := fun t ht ↦ by
  have hcos := (cos_pos_of_mem_uIcc hx ht).ne'
  exact ((Real.continuousAt_tan.mpr hcos).add
    (Real.continuous_cos.continuousAt.inv₀ hcos)).continuousWithinAt

/-- Definite integral of `tan t + (cos t)⁻¹` on `|x| < Real.pi / 2`. -/
theorem integral_tan_add_inv_cos {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∫ t in (0 : ℝ)..x, (Real.tan t + (Real.cos t)⁻¹)) = -Real.log (1 - Real.sin x) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s ↦ -Real.log (1 - Real.sin s)) (Real.tan t + (Real.cos t)⁻¹) t :=
    fun t ht ↦ by
      have hcos : 0 < Real.cos t := cos_pos_of_mem_uIcc hx ht
      have h1sin : 0 < 1 - Real.sin t := by
        nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_le_one t, sq_pos_of_pos hcos]
      have hd1 : HasDerivAt (fun s ↦ 1 - Real.sin s) (-Real.cos t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_sin t) using 1; ring
      refine (hd1.log h1sin.ne').neg.congr_deriv ?_; rw [Real.tan_eq_sin_div_cos]
      have hsq := Real.sin_sq_add_cos_sq t; field_simp [hcos.ne', h1sin.ne']; nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_tan_add_inv_cos hx).intervalIntegrable]; simp

private lemma hasSum_intervalIntegral_pow {x : ℝ} (c : ℕ → ℕ) (d : ℕ)
    (hB : Summable fun n ↦ (c n : ℝ) * |x| ^ (n + d) / (n + d).factorial) :
    HasSum (fun n ↦ (c n : ℝ) * x ^ (n + d + 1) / (n + d + 1).factorial)
      (∫ t in (0 : ℝ)..x, ∑' n, (c n : ℝ) * t ^ (n + d) / (n + d).factorial) := by
  let f : ℕ → C(ℝ, ℝ) := fun n ↦ ⟨fun t ↦ (c n : ℝ) * t ^ (n + d) / (n + d).factorial, by fun_prop⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 x, isCompact_uIcc⟩
  have hle (n : ℕ) (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) x) :
      |f n t| ≤ (c n : ℝ) * |x| ^ (n + d) / (n + d).factorial := by
    have htle := abs_mem_uIcc_le ht
    simp only [f, ContinuousMap.coe_mk, abs_div, abs_mul, abs_pow, Nat.abs_cast]; gcongr
  have hsum_norm : Summable fun n : ℕ ↦ ‖(f n).restrict K‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
      (ContinuousMap.norm_le _ (le_trans (abs_nonneg (f n 0))
        (hle n 0 Set.left_mem_uIcc))).mpr fun ⟨t, ht⟩ ↦ hle n t ht) hB
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := x) hsum_norm
  have hlhs : (fun n : ℕ ↦ ∫ t in (0 : ℝ)..x, f n t) =
      fun n ↦ (c n : ℝ) * x ^ (n + d + 1) / (n + d + 1).factorial := by
    ext n; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((hasDerivAt_pow (n + d + 1) t).const_mul (c n : ℝ)).div_const
        ((n + d + 1).factorial : ℝ)).congr_deriv (by
          simp only [f, ContinuousMap.coe_mk, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hn1 : ((n + d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1])) ((f n).continuous.intervalIntegrable _ _)]
    simp
  rwa [hlhs] at hint

private lemma hasSum_eulerZigzag_integrated_drop_two {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun n : ℕ ↦ (Nat.eulerZigzag (n + 2) : ℝ) * x ^ (n + 3) / (n + 3).factorial)
      (-Real.log (1 - Real.sin x) - (x + x ^ 2 / 2)) := by
  have hint := hasSum_intervalIntegral_pow (x := x) Nat.eulerZigzag 0
    (by simpa using Real.summable_eulerZigzag_egf (z := |x|) (by simpa using hx))
  simp only [Nat.add_zero] at hint
  rw [show (∫ t in (0 : ℝ)..x, ∑' n : ℕ, (Nat.eulerZigzag n : ℝ) * t ^ n / n.factorial) =
      -Real.log (1 - Real.sin x) from
    (intervalIntegral.integral_congr fun t ht ↦
      Real.tsum_eulerZigzag_egf ((abs_mem_uIcc_le ht).trans_lt hx)).trans
      (integral_tan_add_inv_cos hx)] at hint
  have h := (hasSum_nat_add_iff' 2).mpr hint
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.eulerZigzag_zero, Nat.eulerZigzag_one, Nat.factorial_one, pow_one] at h
  convert h using 1; push_cast; ring

private lemma hasSum_mul_eulerZigzag_integrated_drop_one {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun n : ℕ ↦
        (((n + 2) * Nat.eulerZigzag (n + 1) : ℕ) : ℝ) * x ^ (n + 3) / (n + 3).factorial)
      ((∫ t in (0 : ℝ)..x, t * (Real.tan t + (Real.cos t)⁻¹)) - x ^ 2 / 2) := by
  have hterm (n : ℕ) (s : ℝ) : (((n + 1) * Nat.eulerZigzag n : ℕ) : ℝ) * s ^ (n + 1) /
      (n + 1).factorial = s * ((Nat.eulerZigzag n : ℝ) * s ^ n / n.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfac]
  have hint := hasSum_intervalIntegral_pow (x := x) (fun n ↦ (n + 1) * Nat.eulerZigzag n) 1
    ((((Real.summable_eulerZigzag_egf (z := |x|)
      (by simpa using hx)).mul_left |x|)).congr fun n ↦ (hterm n |x|).symm)
  rw [show (∫ t in (0 : ℝ)..x,
        ∑' n : ℕ, (((n + 1) * Nat.eulerZigzag n : ℕ) : ℝ) * t ^ (n + 1) / (n + 1).factorial) =
      ∫ t in (0 : ℝ)..x, t * (Real.tan t + (Real.cos t)⁻¹) from
    intervalIntegral.integral_congr fun t ht ↦ by
      simp only [hterm _ t, tsum_mul_left,
        Real.tsum_eulerZigzag_egf ((abs_mem_uIcc_le ht).trans_lt hx)]] at hint
  have h := (hasSum_nat_add_iff' 1).mpr hint
  simp only [Finset.sum_range_one, Nat.eulerZigzag_zero, mul_one] at h
  convert h using 1; push_cast; ring

private lemma hasSum_eulerZigzag_egf_drop_three {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun n : ℕ ↦ (Nat.eulerZigzag (n + 3) : ℝ) * x ^ (n + 3) / (n + 3).factorial)
      (Real.tan x + (Real.cos x)⁻¹ - (1 + x + x ^ 2 / 2)) := by
  have h := (hasSum_nat_add_iff' 3).mpr (Real.hasSum_eulerZigzag_egf hx)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.eulerZigzag_zero, Nat.eulerZigzag_one, Nat.eulerZigzag_two, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one] at h
  convert h using 1; push_cast; ring

/-! ### Section 2.1: Pattern `231` as prefix, up-up-down permutations, and `σ₁ - σ₃ ≥ 2` -/

private lemma card_prefixAltSet_pat231_add_eulerZigzag (n : ℕ) :
    (prefixAltSet pat231 (n + 3)).card + Nat.eulerZigzag (n + 3) =
      (n + 3) * Nat.eulerZigzag (n + 2) := by
  classical
  let S := Finset.univ.filter fun τ : Perm (Fin (n + 3)) ↦
    τ.blockStandardize 1 (n + 2) (by omega) ∈ Perm.downUpPerms (n + 2)
  have hlt_eq : (S.filter fun τ ↦ ¬ τ ⟨1, by omega⟩ < τ ⟨0, by omega⟩) =
      Perm.upDownPerms (n + 3) := by
    ext τ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      (blockStandardize_one_mem_perms_iff τ).1, Perm.mem_upDownPerms_iff, Perm.isUpDown_iff]
    refine ⟨fun ⟨h1, h0⟩ j hj ↦ ?_, fun h ↦ ⟨fun m hm ↦ h (m + 1) hm,
      not_lt.mpr (le_of_lt (by simpa [Even.zero] using h 0 (by omega)))⟩⟩
    rcases j with _ | m
    · simp only [Even.zero, ↓reduceIte]
      have hne : τ ⟨0, by omega⟩ ≠ τ ⟨1, by omega⟩ :=
        fun he ↦ by have hv := congrArg Fin.val (τ.injective he); dsimp only at hv; omega
      exact lt_of_le_of_ne (not_lt.mp h0) hne
    · exact h1 m hj
  have hgt_card : (prefixAltSet pat231 (n + 3)).card =
      (S.filter fun τ ↦ τ ⟨1, by omega⟩ < τ ⟨0, by omega⟩).card := by
    let i0 : Fin (n + 3) := ⟨0, by omega⟩; let i1 : Fin (n + 3) := ⟨1, by omega⟩
    have hodd : ¬ Even 1 := by decide
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap i0 i1) ?_
      (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro σ hσ
      rcases mul_swap_zero_one_vals σ with ⟨hs0, hs1, hsge2⟩
      rw [mem_prefixAltSet_iff_of_le (by omega),
        blockStandardize_zero_three_eq_pat231_iff (by omega), Perm.isUpDown_iff] at hσ
      rcases hσ with ⟨hud, h20, h01_lt⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        (blockStandardize_one_mem_perms_iff _).1]
      refine ⟨fun m hm ↦ ?_, by rwa [hs1, hs0]⟩
      rcases m with _ | k; · simp only [hodd, ↓reduceIte]; rwa [hsge2 2 le_rfl hm, hs1]
      · rw [hsge2 (k + 2) (by omega) (by omega), hsge2 (k + 3) (by omega) hm]; exact hud (k + 2) hm
    · intro τ hτ
      rcases mul_swap_zero_one_vals τ with ⟨ht0, ht1, htge2⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        (blockStandardize_one_mem_perms_iff _).1] at hτ
      rcases hτ with ⟨hdu, h10⟩
      refine ⟨τ * Equiv.swap i0 i1, ?_, by simp [mul_assoc]⟩
      rw [mem_prefixAltSet_iff_of_le (by omega),
        blockStandardize_zero_three_eq_pat231_iff (by omega), Perm.isUpDown_iff]
      have h21 : τ ⟨2, by omega⟩ < τ ⟨1, by omega⟩ := by simpa [hodd] using hdu 0 (by omega)
      refine ⟨fun j hj ↦ ?_, by rwa [htge2 2 le_rfl (by omega), ht0], by rwa [ht0, ht1]⟩
      rcases j with _ | _ | k
      · simp only [Even.zero, ↓reduceIte]; rwa [ht0, ht1]
      · simp only [hodd, ↓reduceIte]; rw [htge2 2 le_rfl hj, ht1]; exact h21.trans h10
      · rw [htge2 (k + 2) (by omega) (by omega), htge2 (k + 3) (by omega) hj]; exact hdu (k + 1) hj
  rw [hgt_card, Nat.eulerZigzag_def, ← hlt_eq, Finset.card_filter_add_card_filter_not,
    card_filter_blockStandardize_one, Perm.card_downUpPerms_eq_card_upDownPerms,
    Nat.eulerZigzag_def]

/-- Cardinality of `A^{231}(n + 3)`: `(n + 3) * E_{n + 2} - E_{n + 3}`. -/
theorem card_prefixAltSet_pat231 (n : ℕ) :
    (prefixAltSet pat231 (n + 3)).card =
      (n + 3) * Nat.eulerZigzag (n + 2) - Nat.eulerZigzag (n + 3) :=
  Nat.eq_sub_of_add_eq (card_prefixAltSet_pat231_add_eulerZigzag n)

/-- Cardinality of `A^{231}(n)` for `3 ≤ n`: `n * E_{n - 1} - E_n`. -/
theorem card_prefixAltSet_pat231_of_ge {n : ℕ} (hn : 3 ≤ n) :
    (prefixAltSet pat231 n).card = n * Nat.eulerZigzag (n - 1) - Nat.eulerZigzag n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; simpa using card_prefixAltSet_pat231 m

private lemma card_upUpDownPerms_add_two_add_eulerZigzag (m : ℕ) :
    (upUpDownPerms (m + 2)).card + Nat.eulerZigzag (m + 2) =
      (m + 2) * Nat.eulerZigzag (m + 1) := by
  classical
  let S := Finset.univ.filter fun τ : Perm (Fin (m + 2)) ↦
    τ.blockStandardize 1 (m + 1) (by omega) ∈ Perm.upDownPerms (m + 1)
  have huud : S.filter (fun τ ↦ τ ⟨0, by omega⟩ < τ ⟨1, by omega⟩) = upUpDownPerms (m + 2) := by
    ext τ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      (blockStandardize_one_mem_perms_iff τ).2, mem_upUpDownPerms_iff, isUpUpDown_iff]
    refine ⟨fun ⟨h1, h0⟩ j hj ↦ ?_,
      fun h ↦ ⟨fun k hk ↦ by simpa [Nat.succ_ne_zero] using h (k + 1) hk,
        by simpa using h 0 (by omega)⟩⟩
    rcases j with _ | k; · simpa using h0
    · simpa [Nat.succ_ne_zero] using h1 k hj
  have hdu : S.filter (fun τ ↦ ¬ τ ⟨0, by omega⟩ < τ ⟨1, by omega⟩) =
      Perm.downUpPerms (m + 2) := by
    ext τ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      (blockStandardize_one_mem_perms_iff τ).2, Perm.mem_downUpPerms_iff, Perm.isDownUp_iff]
    refine ⟨fun ⟨h1, h0⟩ j hj ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_,
      not_lt.mpr (le_of_lt (by simpa [Even.zero] using h 0 (by omega)))⟩⟩
    · rcases j with _ | k
      · simp only [Even.zero, ↓reduceIte]
        have hne : τ ⟨0, by omega⟩ ≠ τ ⟨1, by omega⟩ :=
          fun he ↦ by have hv := congrArg Fin.val (τ.injective he); dsimp only at hv; omega
        exact lt_of_le_of_ne (not_lt.mp h0) (Ne.symm hne)
      · have hk := h1 k hj; by_cases he : Even (k + 1) <;> simpa [he] using hk
    · have hk := h (k + 1) hk; by_cases he : Even (k + 1) <;> simpa [he] using hk
  rw [← huud, Nat.eulerZigzag_def, ← Perm.card_downUpPerms_eq_card_upDownPerms, ← hdu,
    Finset.card_filter_add_card_filter_not, card_filter_blockStandardize_one, Nat.eulerZigzag_def]

/-- Cardinality of up-up-down permutations of length `n + 3`: `(n + 3) * E_{n + 2} - E_{n + 3}`. -/
theorem card_upUpDownPerms (n : ℕ) :
    (upUpDownPerms (n + 3)).card =
      (n + 3) * Nat.eulerZigzag (n + 2) - Nat.eulerZigzag (n + 3) :=
  Nat.eq_sub_of_add_eq (card_upUpDownPerms_add_two_add_eulerZigzag (n + 1))

/-- Equinumerosity between `A^{231}(n)` and up-up-down permutations of length `n` for `3 ≤ n`. -/
theorem card_prefixAltSet_pat231_eq_card_upUpDownPerms {n : ℕ} (hn : 3 ≤ n) :
    (prefixAltSet pat231 n).card = (upUpDownPerms n).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [card_prefixAltSet_pat231, card_upUpDownPerms]

/-- Formal exponential generating function coefficient identity for `A^{231}(n)` (`3 ≤ n`). -/
theorem egf_prefixAltSet_pat231 (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat231 m).card : ℝ)) =
      PowerSeries.coeff n ((PowerSeries.X - 1) * PowerSeries.eulerZigzagSeries ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [PowerSeries.coeff_egf, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_eulerZigzagSeries, PowerSeries.coeff_eulerZigzagSeries,
    sub_cast_of_add (card_prefixAltSet_pat231_add_eulerZigzag k)]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Nat.factorial_succ (k + 2),
    Nat.cast_mul]
  have hk3 : ((k : ℝ) + 2 + 1) ≠ 0 := by positivity
  have hfac : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2))
  push_cast; field_simp [hk3, hfac]; ring

private lemma hasSum_prefixAltSet_pat231 {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun n : ℕ ↦
        ((prefixAltSet pat231 (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial)
      ((x - 1) * (Real.tan x + (Real.cos x)⁻¹) - (-1 + x ^ 2 / 2)) := by
  have h2 := (hasSum_nat_add_iff' 2).mpr ((Real.hasSum_eulerZigzag_egf hx).mul_left x)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.eulerZigzag_zero, Nat.eulerZigzag_one, Nat.factorial_zero, Nat.factorial_one,
    pow_zero, pow_one] at h2
  convert h2.sub (hasSum_eulerZigzag_egf_drop_three hx) using 1
  · ext n
    rw [sub_cast_of_add (card_prefixAltSet_pat231_add_eulerZigzag n),
      show n + 3 = (n + 2) + 1 from rfl, Nat.factorial_succ (n + 2), Nat.cast_mul,
      pow_succ' x (n + 2)]
    have hn3 : ((n : ℝ) + 2 + 1) ≠ 0 := by positivity
    have hfac : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))
    push_cast; field_simp [hn3, hfac]
  · push_cast; ring

/-- Real-analytic exponential generating series of `A^{231}(n + 3)` on `|x| < Real.pi / 2`. -/
theorem tsum_prefixAltSet_pat231 {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixAltSet pat231 (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      (x - 1) * (Real.tan x + (Real.cos x)⁻¹) - (-1 + x ^ 2 / 2) :=
  (hasSum_prefixAltSet_pat231 hx).tsum_eq

/-- Initial values of `|A^{231}(n)|` for `n = 3..11`. -/
theorem card_prefixAltSet_pat231_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10, 11].map fun n ↦ (prefixAltSet pat231 n).card) =
      [1, 3, 9, 35, 155, 791, 4529, 28839, 201939] := by
  rcases eulerZigzag_seven_to_twelve with ⟨h7, h8, h9, h10, h11, _⟩
  norm_num [List.map, card_prefixAltSet_pat231_of_ge, Nat.eulerZigzag_two, Nat.eulerZigzag_three,
    Nat.eulerZigzag_four, Nat.eulerZigzag_five, Nat.eulerZigzag_six, h7, h8, h9, h10, h11]

private lemma card_prefixGap231Set_add_eulerZigzag {n : ℕ} (hn : 3 ≤ n) :
    (prefixGap231Set n).card + Nat.eulerZigzag (n - 1) = (prefixAltSet pat231 n).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine card_add_eulerZigzag_of_filter (prefixGap231Set (k + 3)) (prefixAltSet pat231 (k + 3))
    (fun σ ↦ (σ ⟨2, by omega⟩).val + 2 ≤ (σ ⟨0, by omega⟩).val) ?_
    (fun τ ↦ ⟨(τ ⟨1, by omega⟩).val + 1, by omega⟩) (fun τ hτ ↦ ?_) (fun v τ hA hnq ↦ ?_)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat231_iff (by omega), mem_prefixGap231Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, hgap⟩ ↦ ⟨⟨hud, by omega,
      by simpa [Even.zero] using (Perm.isUpDown_iff σ).mp hud 0 (by omega)⟩, hgap⟩,
      fun ⟨⟨hud, _, _⟩, hgap⟩ ↦ ⟨by omega, hud, hgap⟩⟩
  · have h10 : (τ ⟨1, by omega⟩).val < (τ ⟨0, by omega⟩).val := by
      simpa [Even.zero] using (Perm.isDownUp_iff τ).mp (Perm.mem_downUpPerms_iff.mp hτ) 0 (by omega)
    let u : Fin (k + 3) := ⟨(τ ⟨1, by omega⟩).val + 1, by omega⟩
    simp only [mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat231_iff (by omega), isUpDown_decomposeFin'Symm_iff,
      Fin.lt_def]
    change ((u.val < (u.succAbove (τ ⟨0, by omega⟩)).val ∧ _) ∧
      (u.succAbove (τ ⟨1, by omega⟩)).val < u.val ∧ u.val < (u.succAbove (τ ⟨0, by omega⟩)).val) ∧
      ¬ (u.succAbove (τ ⟨1, by omega⟩)).val + 2 ≤ u.val
    rcases val_succAbove_cases u (τ ⟨0, by omega⟩) with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
      rcases val_succAbove_cases u (τ ⟨1, by omega⟩) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      (rw [h0b, h1b]; dsimp only [u] at h0a h1a ⊢;
        exact ⟨⟨⟨by omega, hτ⟩, by omega, by omega⟩, by omega⟩)
  · simp only [mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat231_iff (by omega), isUpDown_decomposeFin'Symm_iff,
      Fin.lt_def] at hA
    have h20 : (v.succAbove (τ ⟨1, by omega⟩)).val < v.val := hA.2.1
    change ¬ (v.succAbove (τ ⟨1, by omega⟩)).val + 2 ≤ v.val at hnq
    rcases val_succAbove_cases v (τ ⟨1, by omega⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      exact ⟨hA.1.2, Fin.ext (by dsimp only; omega)⟩

/-- Cardinality of `A^{σ₁ - σ₃ ≥ 2}(n)` for `3 ≤ n`: `|A^{231}(n)| - E_{n - 1}`. -/
theorem card_prefixGap231Set (n : ℕ) (hn : 3 ≤ n) :
    (prefixGap231Set n).card = (prefixAltSet pat231 n).card - Nat.eulerZigzag (n - 1) :=
  Nat.eq_sub_of_add_eq (card_prefixGap231Set_add_eulerZigzag hn)

/-- Boundary count of `A^{231}(n)` with `σ₁ - σ₃ = 1` for `3 ≤ n`: `E_{n - 1}`. -/
theorem card_prefixGap231_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ((prefixAltSet pat231 n).filter fun σ ↦
      (σ ⟨0, by omega⟩).val = (σ ⟨2, by omega⟩).val + 1).card =
      Nat.eulerZigzag (n - 1) := by
  refine card_filter_eq_of_gap_add (prefixAltSet pat231 n) (prefixGap231Set n)
    (fun σ ↦ (σ ⟨2, by omega⟩).val + 2 ≤ (σ ⟨0, by omega⟩).val) _ ?_ (fun σ hσ ↦ ?_)
    (card_prefixGap231Set_add_eulerZigzag hn)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le hn,
      blockStandardize_zero_three_eq_pat231_iff hn, mem_prefixGap231Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, hgap⟩ ↦ ⟨⟨hud, by omega,
      by simpa [Even.zero] using (Perm.isUpDown_iff σ).mp hud 0 (by omega)⟩, hgap⟩,
      fun ⟨⟨hud, _, _⟩, hgap⟩ ↦ ⟨hn, hud, hgap⟩⟩
  · rw [mem_prefixAltSet_iff_of_le hn, blockStandardize_zero_three_eq_pat231_iff hn,
      Fin.lt_def] at hσ
    omega

/-- Formal exponential generating function coefficient relation for `prefixGap231Set` (`3 ≤ n`). -/
theorem coeff_egf_prefixGap231Set (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixGap231Set m).card : ℝ)) =
      PowerSeries.coeff n ((PowerSeries.X - 1) * PowerSeries.eulerZigzagSeries ℝ) -
        PowerSeries.coeff (n - 1) (PowerSeries.eulerZigzagSeries ℝ) / n := by
  rw [← egf_prefixAltSet_pat231 n hn]
  exact coeff_egf_sub_eulerZigzag_div (fun m ↦ (prefixGap231Set m).card)
    (fun m ↦ (prefixAltSet pat231 m).card) hn fun k ↦
      card_prefixGap231Set_add_eulerZigzag (n := k + 3) (by omega)

/-- Real-analytic exponential generating series of `prefixGap231Set (n + 3)` on
`|x| < Real.pi / 2`. -/
theorem tsum_prefixGap231Set {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixGap231Set (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      (x - 1) * (Real.tan x + (Real.cos x)⁻¹) + Real.log (1 - Real.sin x) - (-1 - x) := by
  refine HasSum.tsum_eq ?_
  convert (hasSum_prefixAltSet_pat231 hx).sub (hasSum_eulerZigzag_integrated_drop_two hx) using 1
  · ext n; have hadd := card_prefixGap231Set_add_eulerZigzag (n := n + 3) (by omega)
    rw [show n + 3 - 1 = n + 2 from rfl] at hadd; rw [sub_cast_of_add hadd, sub_mul, sub_div]
  · ring

/-- Initial values of `|A^{σ₁ - σ₃ ≥ 2}(n)|` for `n = 3..12`. -/
theorem card_prefixGap231Set_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun n ↦ (prefixGap231Set n).card) =
      [0, 1, 4, 19, 94, 519, 3144, 20903, 151418, 1188947] := by
  rcases eulerZigzag_seven_to_twelve with ⟨h7, h8, h9, h10, h11, h12⟩
  norm_num [List.map, card_prefixGap231Set, card_prefixAltSet_pat231_of_ge, Nat.eulerZigzag_two,
    Nat.eulerZigzag_three, Nat.eulerZigzag_four, Nat.eulerZigzag_five, Nat.eulerZigzag_six,
    h7, h8, h9, h10, h11, h12]

/-! ### Section 2.2: Pattern `132` as prefix and `σ₃ - σ₁ ≥ 2` -/

/-- For `3 ≤ n`, `upDownPerms n` partitions into `prefixAltSet pat132 n` and
`prefixAltSet pat231 n`. -/
theorem upDownPerms_eq_union_pat132_pat231 {n : ℕ} (hn : 3 ≤ n) :
    Perm.upDownPerms n = prefixAltSet pat132 n ∪ prefixAltSet pat231 n := by
  ext σ; simp only [Finset.mem_union, Perm.mem_upDownPerms_iff, mem_prefixAltSet_iff_of_le hn,
    blockStandardize_zero_three_eq_pat132_iff hn, blockStandardize_zero_three_eq_pat231_iff hn]
  refine ⟨fun hud ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have h01 : σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ := by
    simpa [Even.zero] using (Perm.isUpDown_iff σ).mp hud 0 (by omega)
  have h21 : σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩ := by
    simpa [Nat.not_even_one] using (Perm.isUpDown_iff σ).mp hud 1 (by omega)
  have h02 : σ ⟨0, by omega⟩ ≠ σ ⟨2, by omega⟩ :=
    fun h ↦ by have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
  exact (lt_or_gt_of_ne h02).elim (fun hlt ↦ Or.inl ⟨hud, hlt, h21⟩)
    (fun hgt ↦ Or.inr ⟨hud, hgt, h01⟩)

/-- `prefixAltSet pat132 n` and `prefixAltSet pat231 n` are disjoint for all `n`. -/
theorem disjoint_prefixAltSet_pat132_pat231 (n : ℕ) :
    Disjoint (prefixAltSet pat132 n) (prefixAltSet pat231 n) :=
  Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    rcases mem_prefixAltSet_iff.mp h1 with ⟨hn, _, hp1⟩
    rcases mem_prefixAltSet_iff.mp h2 with ⟨_, _, hp2⟩
    exact lt_asymm ((blockStandardize_zero_three_eq_pat132_iff hn σ).mp hp1).1
      ((blockStandardize_zero_three_eq_pat231_iff hn σ).mp hp2).1

/-- Partition sum `|A^{132}(n)| + |A^{231}(n)| = E_n` for `3 ≤ n`. -/
theorem card_prefixAltSet_pat132_add_pat231 {n : ℕ} (hn : 3 ≤ n) :
    (prefixAltSet pat132 n).card + (prefixAltSet pat231 n).card = Nat.eulerZigzag n := by
  rw [Nat.eulerZigzag_def, upDownPerms_eq_union_pat132_pat231 hn,
    Finset.card_union_of_disjoint (disjoint_prefixAltSet_pat132_pat231 n)]

/-- Cardinality of `A^{132}(n + 3)` via two-slot inclusion-exclusion:
`(n + 3) * E_{n + 2} - 2 * |A^{231}(n + 3)|`. -/
theorem card_prefixAltSet_pat132 (n : ℕ) :
    (prefixAltSet pat132 (n + 3)).card =
      (n + 3) * Nat.eulerZigzag (n + 2) - 2 * (prefixAltSet pat231 (n + 3)).card := by
  have h1 := card_prefixAltSet_pat132_add_pat231 (n := n + 3) (by omega)
  have h2 := card_prefixAltSet_pat231_add_eulerZigzag n; omega

/-- Closed-form cardinality of `A^{132}(n + 3)`: `2 * E_{n + 3} - (n + 3) * E_{n + 2}`. -/
theorem card_prefixAltSet_pat132_eq_two_mul_sub (n : ℕ) :
    (prefixAltSet pat132 (n + 3)).card =
      2 * Nat.eulerZigzag (n + 3) - (n + 3) * Nat.eulerZigzag (n + 2) := by
  have h1 := card_prefixAltSet_pat132_add_pat231 (n := n + 3) (by omega)
  have h2 := card_prefixAltSet_pat231_add_eulerZigzag n; omega

/-- Closed-form cardinality of `A^{132}(n)` for `3 ≤ n`: `2 * E_n - n * E_{n - 1}`. -/
theorem card_prefixAltSet_pat132_of_ge {n : ℕ} (hn : 3 ≤ n) :
    (prefixAltSet pat132 n).card = 2 * Nat.eulerZigzag n - n * Nat.eulerZigzag (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simpa using card_prefixAltSet_pat132_eq_two_mul_sub m

/-- Formal exponential generating function coefficient identity for `A^{132}(n)` (`3 ≤ n`). -/
theorem egf_prefixAltSet_pat132 (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixAltSet pat132 m).card : ℝ)) =
      PowerSeries.coeff n ((2 - PowerSeries.X) * PowerSeries.eulerZigzagSeries ℝ) := by
  have hring : (2 - (PowerSeries.X : PowerSeries ℝ)) * PowerSeries.eulerZigzagSeries ℝ =
      PowerSeries.eulerZigzagSeries ℝ -
        (PowerSeries.X - 1) * PowerSeries.eulerZigzagSeries ℝ := by ring
  rw [hring, map_sub, ← egf_prefixAltSet_pat231 n hn, PowerSeries.coeff_egf,
    PowerSeries.coeff_egf, PowerSeries.coeff_eulerZigzagSeries,
    sub_cast_of_add (card_prefixAltSet_pat132_add_pat231 hn)]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]; ring

private lemma hasSum_prefixAltSet_pat132 {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun n : ℕ ↦
        ((prefixAltSet pat132 (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial)
      ((2 - x) * (Real.tan x + (Real.cos x)⁻¹) - (2 + x)) := by
  convert (hasSum_eulerZigzag_egf_drop_three hx).sub (hasSum_prefixAltSet_pat231 hx) using 1
  · ext n
    rw [sub_cast_of_add (card_prefixAltSet_pat132_add_pat231 (n := n + 3) (by omega)), sub_mul,
      sub_div]
  · ring

/-- Real-analytic exponential generating series of `A^{132}(n + 3)` on `|x| < Real.pi / 2`. -/
theorem tsum_prefixAltSet_pat132 {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixAltSet pat132 (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      (2 - x) * (Real.tan x + (Real.cos x)⁻¹) - (2 + x) :=
  (hasSum_prefixAltSet_pat132 hx).tsum_eq

/-- Initial values of `|A^{132}(n)|` for `n = 3..10`. -/
theorem card_prefixAltSet_pat132_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10].map fun n ↦ (prefixAltSet pat132 n).card) =
      [1, 2, 7, 26, 117, 594, 3407, 21682] := by
  rcases eulerZigzag_seven_to_twelve with ⟨h7, h8, h9, h10, _, _⟩
  norm_num [List.map, card_prefixAltSet_pat132_of_ge, Nat.eulerZigzag_two, Nat.eulerZigzag_three,
    Nat.eulerZigzag_four, Nat.eulerZigzag_five, Nat.eulerZigzag_six, h7, h8, h9, h10]

private lemma card_prefixGap132Set_add_eulerZigzag {n : ℕ} (hn : 3 ≤ n) :
    (prefixGap132Set n).card + Nat.eulerZigzag (n - 1) = (prefixAltSet pat132 n).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine card_add_eulerZigzag_of_filter (prefixGap132Set (k + 3)) (prefixAltSet pat132 (k + 3))
    (fun σ ↦ (σ ⟨0, by omega⟩).val + 2 ≤ (σ ⟨2, by omega⟩).val) ?_
    (fun τ ↦ ⟨(τ ⟨1, by omega⟩).val, by omega⟩) (fun τ hτ ↦ ?_) (fun v τ hA hnq ↦ ?_)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat132_iff (by omega), mem_prefixGap132Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, hgap⟩ ↦ ⟨⟨hud, by omega,
      by simpa [Nat.not_even_one] using (Perm.isUpDown_iff σ).mp hud 1 (by omega)⟩, hgap⟩,
      fun ⟨⟨hud, _, _⟩, hgap⟩ ↦ ⟨by omega, hud, hgap⟩⟩
  · have h10 : (τ ⟨1, by omega⟩).val < (τ ⟨0, by omega⟩).val := by
      simpa [Even.zero] using (Perm.isDownUp_iff τ).mp (Perm.mem_downUpPerms_iff.mp hτ) 0 (by omega)
    let u : Fin (k + 3) := ⟨(τ ⟨1, by omega⟩).val, by omega⟩
    simp only [mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat132_iff (by omega), isUpDown_decomposeFin'Symm_iff,
      Fin.lt_def]
    change ((u.val < (u.succAbove (τ ⟨0, by omega⟩)).val ∧ _) ∧
      u.val < (u.succAbove (τ ⟨1, by omega⟩)).val ∧
      (u.succAbove (τ ⟨1, by omega⟩)).val < (u.succAbove (τ ⟨0, by omega⟩)).val) ∧
      ¬ u.val + 2 ≤ (u.succAbove (τ ⟨1, by omega⟩)).val
    rcases val_succAbove_cases u (τ ⟨0, by omega⟩) with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
      rcases val_succAbove_cases u (τ ⟨1, by omega⟩) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      (rw [h0b, h1b]; dsimp only [u] at h0a h1a ⊢;
        exact ⟨⟨⟨by omega, hτ⟩, by omega, by omega⟩, by omega⟩)
  · simp only [mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat132_iff (by omega), isUpDown_decomposeFin'Symm_iff,
      Fin.lt_def] at hA
    have h02 : v.val < (v.succAbove (τ ⟨1, by omega⟩)).val := hA.2.1
    change ¬ v.val + 2 ≤ (v.succAbove (τ ⟨1, by omega⟩)).val at hnq
    rcases val_succAbove_cases v (τ ⟨1, by omega⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      exact ⟨hA.1.2, Fin.ext (by dsimp only; omega)⟩

/-- Cardinality of `A^{σ₃ - σ₁ ≥ 2}(n)` for `3 ≤ n`: `|A^{132}(n)| - E_{n - 1}`. -/
theorem card_prefixGap132Set {n : ℕ} (hn : 3 ≤ n) :
    (prefixGap132Set n).card = (prefixAltSet pat132 n).card - Nat.eulerZigzag (n - 1) :=
  Nat.eq_sub_of_add_eq (card_prefixGap132Set_add_eulerZigzag hn)

/-- Boundary count of `A^{132}(n)` with `σ₃ - σ₁ = 1` for `3 ≤ n`: `E_{n - 1}`. -/
theorem card_prefixGap132_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ((prefixAltSet pat132 n).filter fun σ ↦
      (σ ⟨2, by omega⟩).val = (σ ⟨0, by omega⟩).val + 1).card =
      Nat.eulerZigzag (n - 1) := by
  refine card_filter_eq_of_gap_add (prefixAltSet pat132 n) (prefixGap132Set n)
    (fun σ ↦ (σ ⟨0, by omega⟩).val + 2 ≤ (σ ⟨2, by omega⟩).val) _ ?_ (fun σ hσ ↦ ?_)
    (card_prefixGap132Set_add_eulerZigzag hn)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le hn,
      blockStandardize_zero_three_eq_pat132_iff hn, mem_prefixGap132Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, hgap⟩ ↦ ⟨⟨hud, by omega,
      by simpa [Nat.not_even_one] using (Perm.isUpDown_iff σ).mp hud 1 (by omega)⟩, hgap⟩,
      fun ⟨⟨hud, _, _⟩, hgap⟩ ↦ ⟨hn, hud, hgap⟩⟩
  · rw [mem_prefixAltSet_iff_of_le hn, blockStandardize_zero_three_eq_pat132_iff hn,
      Fin.lt_def] at hσ
    omega

/-- Formal exponential generating function coefficient relation for `prefixGap132Set` (`3 ≤ n`). -/
theorem coeff_egf_prefixGap132Set (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixGap132Set m).card : ℝ)) =
      PowerSeries.coeff n ((2 - PowerSeries.X) * PowerSeries.eulerZigzagSeries ℝ) -
        PowerSeries.coeff (n - 1) (PowerSeries.eulerZigzagSeries ℝ) / n := by
  rw [← egf_prefixAltSet_pat132 n hn]
  exact coeff_egf_sub_eulerZigzag_div (fun m ↦ (prefixGap132Set m).card)
    (fun m ↦ (prefixAltSet pat132 m).card) hn fun k ↦
      card_prefixGap132Set_add_eulerZigzag (n := k + 3) (by omega)

/-- Real-analytic exponential generating series of `prefixGap132Set (n + 3)` on
`|x| < Real.pi / 2`. -/
theorem tsum_prefixGap132Set {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixGap132Set (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      (2 - x) * (Real.tan x + (Real.cos x)⁻¹) + Real.log (1 - Real.sin x) - (2 - x ^ 2 / 2) := by
  refine HasSum.tsum_eq ?_
  convert (hasSum_prefixAltSet_pat132 hx).sub (hasSum_eulerZigzag_integrated_drop_two hx) using 1
  · ext n; have hadd := card_prefixGap132Set_add_eulerZigzag (n := n + 3) (by omega)
    rw [show n + 3 - 1 = n + 2 from rfl] at hadd; rw [sub_cast_of_add hadd, sub_mul, sub_div]
  · ring

/-- Initial values of `|A^{σ₃ - σ₁ ≥ 2}(n)|` for `n = 3..12`. -/
theorem card_prefixGap132Set_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun n ↦ (prefixGap132Set n).card) =
      [0, 0, 2, 10, 56, 322, 2022, 13746, 101332, 806234] := by
  rcases eulerZigzag_seven_to_twelve with ⟨h7, h8, h9, h10, h11, h12⟩
  norm_num [List.map, card_prefixGap132Set, card_prefixAltSet_pat132_of_ge, Nat.eulerZigzag_two,
    Nat.eulerZigzag_three, Nat.eulerZigzag_four, Nat.eulerZigzag_five, Nat.eulerZigzag_six,
    h7, h8, h9, h10, h11, h12]

/-! ### Section 2.3: Prefix condition `σ₂ > max{σ₁, σ₃} + 1` -/

private lemma card_prefixMidGap132Set_add_upUpDownPerms {n : ℕ} (hn : 3 ≤ n) :
    (prefixMidGap132Set n).card + (upUpDownPerms (n - 1)).card =
      (prefixAltSet pat132 n).card := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let q : Perm (Fin (k + 3)) → Prop := fun σ ↦ (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
  have hG : prefixMidGap132Set (k + 3) = (prefixAltSet pat132 (k + 3)).filter q := by
    ext σ; simp only [q, Finset.mem_filter, mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat132_iff (by omega), mem_prefixMidGap132Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, h02, hgap⟩ ↦ ⟨⟨hud, by omega, by omega⟩, hgap⟩,
      fun ⟨⟨hud, h02, _⟩, hgap⟩ ↦ ⟨by omega, hud, by omega, hgap⟩⟩
  let i0 : Fin (k + 3) := ⟨0, by omega⟩; let i1 : Fin (k + 3) := ⟨1, by omega⟩
  have hC : (upUpDownPerms (k + 2)).card =
      ((prefixAltSet pat132 (k + 3)).filter fun σ ↦ ¬ q σ).card := by
    refine Finset.card_bij
      (fun τ _ ↦ Perm.decomposeFin'Symm ⟨(τ ⟨1, by omega⟩).val + 1, by omega⟩ τ *
        Equiv.swap i0 i1) ?_ ?_ ?_
    · intro τ hτ
      rw [mem_upUpDownPerms_iff, isUpUpDown_iff] at hτ
      have h01_τ : (τ ⟨0, by omega⟩).val < (τ ⟨1, by omega⟩).val := by simpa using hτ 0 (by omega)
      let v : Fin (k + 3) := ⟨(τ ⟨1, by omega⟩).val + 1, by omega⟩
      let ρ := Perm.decomposeFin'Symm v τ * Equiv.swap i0 i1
      rcases mul_swap_zero_one_vals (Perm.decomposeFin'Symm v τ) with ⟨h0, h1, hge2⟩
      have hρ0 : (ρ ⟨0, by omega⟩).val = (τ ⟨0, by omega⟩).val := by
        rw [show ρ ⟨0, by omega⟩ = v.succAbove (τ ⟨0, by omega⟩) from h0]
        rcases val_succAbove_cases v (τ ⟨0, by omega⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (dsimp only [v] at ha; omega)
      have hρ1 : (ρ ⟨1, by omega⟩).val = (τ ⟨1, by omega⟩).val + 1 := by
        rw [show ρ ⟨1, by omega⟩ = v from h1]
      have hρ2 : (ρ ⟨2, by omega⟩).val = (τ ⟨1, by omega⟩).val := by
        rw [show ρ ⟨2, by omega⟩ = v.succAbove (τ ⟨1, by omega⟩) from hge2 2 le_rfl (by omega)]
        rcases val_succAbove_cases v (τ ⟨1, by omega⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (dsimp only [v] at ha; omega)
      change ρ ∈ (prefixAltSet pat132 (k + 3)).filter fun σ ↦ ¬ q σ
      simp only [q, Finset.mem_filter, mem_prefixAltSet_iff_of_le (by omega),
        blockStandardize_zero_three_eq_pat132_iff (by omega), Perm.isUpDown_iff]
      refine ⟨⟨fun j hj ↦ ?_, Fin.lt_def.mpr (by change (ρ ⟨0, _⟩).val < (ρ ⟨2, _⟩).val; omega),
        Fin.lt_def.mpr (by change (ρ ⟨2, _⟩).val < (ρ ⟨1, _⟩).val; omega)⟩,
        by change ¬ (ρ ⟨2, _⟩).val + 1 < (ρ ⟨1, _⟩).val; omega⟩
      rcases j with _ | _ | m
      · simp only [Even.zero, ↓reduceIte]
        exact Fin.lt_def.mpr (by change (ρ ⟨0, _⟩).val < (ρ ⟨1, _⟩).val; omega)
      · have hodd : ¬ Even 1 := by decide
        simp only [hodd, ↓reduceIte]
        exact Fin.lt_def.mpr (by change (ρ ⟨2, _⟩).val < (ρ ⟨1, _⟩).val; omega)
      · have hm := hτ (m + 1) (by omega)
        change (if Even (m + 2) then ρ ⟨m + 2, _⟩ < ρ ⟨m + 3, _⟩ else ρ ⟨m + 3, _⟩ < ρ ⟨m + 2, _⟩)
        rw [show ρ ⟨m + 2, by omega⟩ = v.succAbove (τ ⟨m + 1, by omega⟩) from
          hge2 (m + 2) (by omega) (by omega),
          show ρ ⟨m + 3, hj⟩ = v.succAbove (τ ⟨m + 2, by omega⟩) from hge2 (m + 3) (by omega) hj]
        by_cases he : Even (m + 1) <;>
          simp only [Nat.succ_ne_zero, he, false_or, not_true_eq_false, not_false_eq_true,
            ↓reduceIte] at hm <;> simpa [Nat.even_add_one, he] using hm
    · intro τ₁ _ τ₂ _ h
      have h' := congrArg Perm.decomposeFin' (mul_right_cancel h)
      simp only [← Perm.decomposeFin'_symm, Equiv.apply_symm_apply, Prod.mk.injEq] at h'; exact h'.2
    · intro σ hσ
      obtain ⟨⟨v, τ⟩, hdecomp⟩ : ∃ p, Perm.decomposeFin'.symm p = σ * Equiv.swap i0 i1 :=
        ⟨Perm.decomposeFin' (σ * Equiv.swap i0 i1),
          Perm.decomposeFin'.symm_apply_apply (σ * Equiv.swap i0 i1)⟩
      rw [Perm.decomposeFin'_symm] at hdecomp
      have hσ_eq : Perm.decomposeFin'Symm v τ * Equiv.swap i0 i1 = σ := by
        rw [hdecomp, mul_assoc, Equiv.swap_mul_self, mul_one]
      subst hσ_eq; rcases mul_swap_zero_one_vals (Perm.decomposeFin'Symm v τ) with ⟨h0, h1, hge2⟩
      simp only [q, Finset.mem_filter, mem_prefixAltSet_iff_of_le (by omega),
        blockStandardize_zero_three_eq_pat132_iff (by omega), Perm.isUpDown_iff] at hσ
      rcases hσ with ⟨⟨hud, h02, h21⟩, hnq⟩
      have hτ : τ ∈ upUpDownPerms (k + 2) := by
        rw [mem_upUpDownPerms_iff, isUpUpDown_iff]; rintro (_ | m) hj
        · simp only [true_or, ↓reduceIte]
          have h02' : v.succAbove (τ ⟨0, by omega⟩) < v.succAbove (τ ⟨1, by omega⟩) := by
            convert h02 using 1; · exact h0.symm
            · exact (hge2 2 le_rfl (by omega)).symm
          exact (Fin.succAbove_lt_succAbove_iff (p := v)).mp h02'
        · have hj1 := hud (m + 2) (by omega)
          change (if Even (m + 2) then _ < _ else _ < _) at hj1
          rw [show (Perm.decomposeFin'Symm v τ * Equiv.swap i0 i1) ⟨m + 2, by omega⟩ =
              v.succAbove (τ ⟨m + 1, by omega⟩) from hge2 (m + 2) (by omega) (by omega),
            show (Perm.decomposeFin'Symm v τ * Equiv.swap i0 i1) ⟨m + 3, by omega⟩ =
              v.succAbove (τ ⟨m + 2, hj⟩) from hge2 (m + 3) (by omega) (by omega)] at hj1
          by_cases he : Even (m + 1) <;>
            simp only [Nat.even_add_one, he, not_true_eq_false, not_false_eq_true, ↓reduceIte,
              Fin.succAbove_lt_succAbove_iff] at hj1 <;> simpa [he] using hj1
      have h21v : (v.succAbove (τ ⟨1, by omega⟩)).val < v.val := by
        have hv21 := Fin.lt_def.mp h21
        rwa [h1, hge2 2 le_rfl (by omega)] at hv21
      have hnqv : ¬ (v.succAbove (τ ⟨1, by omega⟩)).val + 1 < v.val := by
        rwa [h1, hge2 2 le_rfl (by omega)] at hnq
      rcases val_succAbove_cases v (τ ⟨1, by omega⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨τ, hτ, by rw [show v = ⟨(τ ⟨1, by omega⟩).val + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega)]⟩
  rw [hG, show k + 3 - 1 = k + 2 from rfl, hC, Finset.card_filter_add_card_filter_not]

/-- Cardinality of `A^{σ₂ > σ₃ + 1 > σ₁ + 1}(n)` for `3 ≤ n` in terms of `upUpDownPerms (n - 1)`. -/
theorem card_prefixMidGap132Set {n : ℕ} (hn : 3 ≤ n) :
    (prefixMidGap132Set n).card =
      (prefixAltSet pat132 n).card - (upUpDownPerms (n - 1)).card :=
  Nat.eq_sub_of_add_eq (card_prefixMidGap132Set_add_upUpDownPerms hn)

/-- Boundary count of `A^{132}(n)` with `σ₂ = σ₃ + 1` for `3 ≤ n`:
`|upUpDownPerms (n - 1)|`. -/
theorem card_prefixMidGap132_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ((prefixAltSet pat132 n).filter fun σ ↦
      (σ ⟨1, by omega⟩).val = (σ ⟨2, by omega⟩).val + 1).card =
      (upUpDownPerms (n - 1)).card := by
  refine card_filter_eq_of_gap_add (prefixAltSet pat132 n) (prefixMidGap132Set n)
    (fun σ ↦ (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val) _ ?_ (fun σ hσ ↦ ?_)
    (card_prefixMidGap132Set_add_upUpDownPerms hn)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le hn,
      blockStandardize_zero_three_eq_pat132_iff hn, mem_prefixMidGap132Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, h02, hgap⟩ ↦ ⟨⟨hud, by omega, by omega⟩, hgap⟩,
      fun ⟨⟨hud, h02, _⟩, hgap⟩ ↦ ⟨hn, hud, by omega, hgap⟩⟩
  · rw [mem_prefixAltSet_iff_of_le hn, blockStandardize_zero_three_eq_pat132_iff hn,
      Fin.lt_def] at hσ
    omega

/-- Cardinality of `A^{σ₂ > σ₃ + 1 > σ₁ + 1}(n)` for `4 ≤ n` in terms of `A^{231}(n - 1)`. -/
theorem card_prefixMidGap132Set_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (prefixMidGap132Set n).card =
      (prefixAltSet pat132 n).card - (prefixAltSet pat231 (n - 1)).card := by
  rw [card_prefixMidGap132Set (by omega), card_prefixAltSet_pat231_eq_card_upUpDownPerms (by omega)]

private lemma card_upUpDownPerms_two : (upUpDownPerms 2).card = 1 := by
  have h := card_upUpDownPerms_add_two_add_eulerZigzag 0
  rw [show 0 + 2 = 2 from rfl, show 0 + 1 = 1 from rfl, Nat.eulerZigzag_one,
    Nat.eulerZigzag_two] at h; omega

/-- At `n = 3`, `|A^{231}(2)| = 0` whereas `|upUpDownPerms 2| = 1`, so
`|prefixMidGap132Set 3| = 0 ≠ |A^{132}(3)| - |A^{231}(2)|`. -/
theorem card_prefixMidGap132Set_three_ne :
    (prefixMidGap132Set 3).card ≠
      (prefixAltSet pat132 3).card - (prefixAltSet pat231 2).card := by
  have h1 : (prefixMidGap132Set 3).card = 0 := by
    rw [card_prefixMidGap132Set (by omega), card_prefixAltSet_pat132_of_ge (by omega),
      show 3 - 1 = 2 from rfl, card_upUpDownPerms_two, Nat.eulerZigzag_two, Nat.eulerZigzag_three]
  have h2 : (prefixAltSet pat132 3).card = 1 := by
    rw [card_prefixAltSet_pat132_of_ge (by omega), show 3 - 1 = 2 from rfl, Nat.eulerZigzag_two,
      Nat.eulerZigzag_three]
  have h3 : (prefixAltSet pat231 2).card = 0 := by simp
  omega

/-- Formal exponential generating function coefficient relation for `prefixMidGap132Set`
(`3 ≤ n`). -/
theorem coeff_egf_prefixMidGap132Set (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixMidGap132Set m).card : ℝ)) =
      PowerSeries.coeff n ((2 - PowerSeries.X) * PowerSeries.eulerZigzagSeries ℝ) -
        PowerSeries.coeff (n - 1) ((PowerSeries.X - 1) * PowerSeries.eulerZigzagSeries ℝ) / n := by
  rw [← egf_prefixAltSet_pat132 n hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hadd := card_prefixMidGap132Set_add_upUpDownPerms (n := k + 3) (by omega)
  rw [show k + 3 - 1 = k + 2 from rfl] at hadd
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf, show k + 3 - 1 = k + 2 from rfl, sub_mul,
    one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eulerZigzagSeries,
    PowerSeries.coeff_eulerZigzagSeries, sub_cast_of_add hadd,
    sub_cast_of_add (card_upUpDownPerms_add_two_add_eulerZigzag k)]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Nat.factorial_succ (k + 2),
    Nat.factorial_succ (k + 1), Nat.cast_mul]
  have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hk3 : ((k : ℝ) + 2 + 1) ≠ 0 := by positivity
  have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  push_cast; field_simp [hk2, hk3, hfac]; ring

/-- Real-analytic exponential generating series of `prefixMidGap132Set (n + 3)` on
`|x| < Real.pi / 2`. -/
theorem tsum_prefixMidGap132Set {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixMidGap132Set (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      (2 - x) * (Real.tan x + (Real.cos x)⁻¹) -
        (∫ t in (0 : ℝ)..x, (t - 1) * (Real.tan t + (Real.cos t)⁻¹)) - (2 + 2 * x) := by
  refine HasSum.tsum_eq ?_
  have hcont_f := continuousOn_tan_add_inv_cos hx
  have hcont_tf : ContinuousOn (fun t ↦ t * (Real.tan t + (Real.cos t)⁻¹)) (Set.uIcc 0 x) :=
    continuousOn_id.mul hcont_f
  have hint_split : (∫ t in (0 : ℝ)..x, (t - 1) * (Real.tan t + (Real.cos t)⁻¹)) =
      (∫ t in (0 : ℝ)..x, t * (Real.tan t + (Real.cos t)⁻¹)) - (-Real.log (1 - Real.sin x)) := by
    have hsub : (fun t ↦ (t - 1) * (Real.tan t + (Real.cos t)⁻¹)) =
        fun t ↦ t * (Real.tan t + (Real.cos t)⁻¹) - (Real.tan t + (Real.cos t)⁻¹) := by ext t; ring
    rw [hsub, intervalIntegral.integral_sub hcont_tf.intervalIntegrable
      hcont_f.intervalIntegrable, integral_tan_add_inv_cos hx]
  convert (hasSum_prefixAltSet_pat132 hx).sub
    ((hasSum_mul_eulerZigzag_integrated_drop_one hx).sub
      (hasSum_eulerZigzag_integrated_drop_two hx)) using 1
  · ext n; have hadd := card_prefixMidGap132Set_add_upUpDownPerms (n := n + 3) (by omega)
    rw [show n + 3 - 1 = n + 2 from rfl] at hadd
    rw [sub_cast_of_add hadd, sub_cast_of_add (card_upUpDownPerms_add_two_add_eulerZigzag n)]
    push_cast; ring
  · rw [hint_split]; ring

private lemma card_prefixMidGap231Set_add_eulerZigzag {n : ℕ} (hn : 3 ≤ n) :
    (prefixMidGap231Set n).card + Nat.eulerZigzag (n - 1) = (prefixAltSet pat231 n).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine card_add_eulerZigzag_of_filter (prefixMidGap231Set (k + 3)) (prefixAltSet pat231 (k + 3))
    (fun σ ↦ (σ ⟨0, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val) ?_
    (fun τ ↦ ⟨(τ ⟨0, by omega⟩).val, by omega⟩) (fun τ hτ ↦ ?_) (fun v τ hA hnq ↦ ?_)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat231_iff (by omega), mem_prefixMidGap231Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, h20, hgap⟩ ↦ ⟨⟨hud, by omega, by omega⟩, hgap⟩,
      fun ⟨⟨hud, h20, _⟩, hgap⟩ ↦ ⟨by omega, hud, by omega, hgap⟩⟩
  · have h10 : (τ ⟨1, by omega⟩).val < (τ ⟨0, by omega⟩).val := by
      simpa [Even.zero] using (Perm.isDownUp_iff τ).mp (Perm.mem_downUpPerms_iff.mp hτ) 0 (by omega)
    let u : Fin (k + 3) := ⟨(τ ⟨0, by omega⟩).val, by omega⟩
    simp only [mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat231_iff (by omega), isUpDown_decomposeFin'Symm_iff,
      Fin.lt_def]
    change ((u.val < (u.succAbove (τ ⟨0, by omega⟩)).val ∧ _) ∧
      (u.succAbove (τ ⟨1, by omega⟩)).val < u.val ∧ u.val < (u.succAbove (τ ⟨0, by omega⟩)).val) ∧
      ¬ u.val + 1 < (u.succAbove (τ ⟨0, by omega⟩)).val
    rcases val_succAbove_cases u (τ ⟨0, by omega⟩) with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
      rcases val_succAbove_cases u (τ ⟨1, by omega⟩) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      (rw [h0b, h1b]; dsimp only [u] at h0a h1a ⊢;
        exact ⟨⟨⟨by omega, hτ⟩, by omega, by omega⟩, by omega⟩)
  · simp only [mem_prefixAltSet_iff_of_le (by omega),
      blockStandardize_zero_three_eq_pat231_iff (by omega), isUpDown_decomposeFin'Symm_iff,
      Fin.lt_def] at hA
    have h01 : v.val < (v.succAbove (τ ⟨0, by omega⟩)).val := hA.2.2
    change ¬ v.val + 1 < (v.succAbove (τ ⟨0, by omega⟩)).val at hnq
    rcases val_succAbove_cases v (τ ⟨0, by omega⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      exact ⟨hA.1.2, Fin.ext (by dsimp only; omega)⟩

/-- Cardinality of `A^{σ₂ > σ₁ + 1 > σ₃ + 1}(n)` for `3 ≤ n`: `|A^{231}(n)| - E_{n - 1}`. -/
theorem card_prefixMidGap231Set {n : ℕ} (hn : 3 ≤ n) :
    (prefixMidGap231Set n).card = (prefixAltSet pat231 n).card - Nat.eulerZigzag (n - 1) :=
  Nat.eq_sub_of_add_eq (card_prefixMidGap231Set_add_eulerZigzag hn)

/-- Boundary count of `A^{231}(n)` with `σ₂ = σ₁ + 1` for `3 ≤ n`: `E_{n - 1}`. -/
theorem card_prefixMidGap231_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ((prefixAltSet pat231 n).filter fun σ ↦
      (σ ⟨1, by omega⟩).val = (σ ⟨0, by omega⟩).val + 1).card =
      Nat.eulerZigzag (n - 1) := by
  refine card_filter_eq_of_gap_add (prefixAltSet pat231 n) (prefixMidGap231Set n)
    (fun σ ↦ (σ ⟨0, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val) _ ?_ (fun σ hσ ↦ ?_)
    (card_prefixMidGap231Set_add_eulerZigzag hn)
  · ext σ; simp only [Finset.mem_filter, mem_prefixAltSet_iff_of_le hn,
      blockStandardize_zero_three_eq_pat231_iff hn, mem_prefixMidGap231Set_iff, Fin.lt_def]
    exact ⟨fun ⟨_, hud, h20, hgap⟩ ↦ ⟨⟨hud, by omega, by omega⟩, hgap⟩,
      fun ⟨⟨hud, h20, _⟩, hgap⟩ ↦ ⟨hn, hud, by omega, hgap⟩⟩
  · rw [mem_prefixAltSet_iff_of_le hn, blockStandardize_zero_three_eq_pat231_iff hn,
      Fin.lt_def] at hσ
    omega

/-- Equinumerosity between `prefixMidGap231Set n` and `prefixGap231Set n` for all `n`. -/
theorem card_prefixMidGap231Set_eq_card_prefixGap231Set (n : ℕ) :
    (prefixMidGap231Set n).card = (prefixGap231Set n).card := by
  by_cases hn : 3 ≤ n
  · rw [card_prefixMidGap231Set hn, card_prefixGap231Set n hn]
  · rw [prefixMidGap231Set_def, prefixGap231Set_def]; simp [hn]

/-- Real-analytic exponential generating series of `prefixMidGap231Set (n + 3)` on
`|x| < Real.pi / 2`. -/
theorem tsum_prefixMidGap231Set {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixMidGap231Set (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      (x - 1) * (Real.tan x + (Real.cos x)⁻¹) + Real.log (1 - Real.sin x) - (-1 - x) := by
  simp only [card_prefixMidGap231Set_eq_card_prefixGap231Set]; exact tsum_prefixGap231Set hx

/-- Additive split of `prefixMidGapMaxSet n` into the `132` and `231` cases. -/
theorem card_prefixMidGapMaxSet_eq_add (n : ℕ) :
    (prefixMidGapMaxSet n).card = (prefixMidGap132Set n).card + (prefixMidGap231Set n).card := by
  rw [prefixMidGapMaxSet_eq_union,
    Finset.card_union_of_disjoint (disjoint_prefixMidGap132Set_prefixMidGap231Set n)]

private lemma card_prefixMidGapMaxSet_add_mul {n : ℕ} (hn : 3 ≤ n) :
    (prefixMidGapMaxSet n).card + (n - 1) * Nat.eulerZigzag (n - 2) = Nat.eulerZigzag n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hsum := card_prefixMidGapMaxSet_eq_add (k + 3)
  have h1 := card_prefixMidGap132Set_add_upUpDownPerms (n := k + 3) (by omega)
  have h2 := card_prefixMidGap231Set_add_eulerZigzag (n := k + 3) (by omega)
  have h12 := card_prefixAltSet_pat132_add_pat231 (n := k + 3) (by omega)
  have huud := card_upUpDownPerms_add_two_add_eulerZigzag k
  rw [show k + 3 - 1 = k + 2 from rfl] at h1 h2 ⊢; rw [show k + 3 - 2 = k + 1 from rfl]; omega

/-- Closed-form cardinality of `A^{σ₂ > max{σ₁, σ₃} + 1}(n)` for `3 ≤ n`:
`E_n - (n - 1) * E_{n - 2}`. -/
theorem card_prefixMidGapMaxSet {n : ℕ} (hn : 3 ≤ n) :
    (prefixMidGapMaxSet n).card = Nat.eulerZigzag n - (n - 1) * Nat.eulerZigzag (n - 2) :=
  Nat.eq_sub_of_add_eq (card_prefixMidGapMaxSet_add_mul hn)

/-- Formal exponential generating function coefficient relation for `prefixMidGapMaxSet`
(`3 ≤ n`). -/
theorem coeff_egf_prefixMidGapMaxSet (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (PowerSeries.egf fun m ↦ ((prefixMidGapMaxSet m).card : ℝ)) =
      PowerSeries.coeff n (PowerSeries.eulerZigzagSeries ℝ) -
        PowerSeries.coeff (n - 1) (PowerSeries.X * PowerSeries.eulerZigzagSeries ℝ) / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hadd := card_prefixMidGapMaxSet_add_mul (n := k + 3) (by omega)
  rw [show k + 3 - 1 = k + 2 from rfl, show k + 3 - 2 = k + 1 from rfl] at hadd
  rw [PowerSeries.coeff_egf, show k + 3 - 1 = k + 2 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_eulerZigzagSeries, PowerSeries.coeff_eulerZigzagSeries,
    sub_cast_of_add hadd]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Nat.factorial_succ (k + 2),
    Nat.factorial_succ (k + 1), Nat.cast_mul]
  have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hk3 : ((k : ℝ) + 2 + 1) ≠ 0 := by positivity
  have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  push_cast; field_simp [hk2, hk3, hfac]; ring

/-- Real-analytic exponential generating series of `prefixMidGapMaxSet (n + 3)` on
`|x| < Real.pi / 2`. -/
theorem tsum_prefixMidGapMaxSet {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' n : ℕ, ((prefixMidGapMaxSet (n + 3)).card : ℝ) * x ^ (n + 3) / (n + 3).factorial) =
      Real.tan x + (Real.cos x)⁻¹ -
        (∫ t in (0 : ℝ)..x, t * (Real.tan t + (Real.cos t)⁻¹)) - (1 + x) := by
  refine HasSum.tsum_eq ?_
  convert (hasSum_eulerZigzag_egf_drop_three hx).sub
    (hasSum_mul_eulerZigzag_integrated_drop_one hx) using 1
  · ext n; have hadd := card_prefixMidGapMaxSet_add_mul (n := n + 3) (by omega)
    rw [show n + 3 - 1 = n + 2 from rfl, show n + 3 - 2 = n + 1 from rfl] at hadd
    rw [sub_cast_of_add hadd]; push_cast; ring
  · ring

/-- Initial values of `|A^{σ₂ > σ₃ + 1 > σ₁ + 1}(n)|` for `n = 3..10`. -/
theorem card_prefixMidGap132Set_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10].map fun n ↦ (prefixMidGap132Set n).card) =
      [0, 1, 4, 17, 82, 439, 2616, 17153] := by
  rcases eulerZigzag_seven_to_twelve with ⟨h7, h8, h9, h10, _, _⟩
  have hu2 := card_upUpDownPerms_two
  norm_num [List.map, card_prefixMidGap132Set, card_prefixAltSet_pat132_of_ge, hu2,
    card_upUpDownPerms, Nat.eulerZigzag_two, Nat.eulerZigzag_three, Nat.eulerZigzag_four,
    Nat.eulerZigzag_five, Nat.eulerZigzag_six, h7, h8, h9, h10]

/-- Initial values of `|A^{σ₂ > σ₁ + 1 > σ₃ + 1}(n)|` for `n = 3..12`. -/
theorem card_prefixMidGap231Set_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun n ↦ (prefixMidGap231Set n).card) =
      [0, 1, 4, 19, 94, 519, 3144, 20903, 151418, 1188947] := by
  simp only [card_prefixMidGap231Set_eq_card_prefixGap231Set]
  exact card_prefixGap231Set_initial

/-- Initial values of `|A^{σ₂ > max{σ₁, σ₃} + 1}(n)|` for `n = 3..10` (including `8` at `n = 5`). -/
theorem card_prefixMidGapMaxSet_initial :
    ([3, 4, 5, 6, 7, 8, 9, 10].map fun n ↦ (prefixMidGapMaxSet n).card) =
      [0, 2, 8, 36, 176, 958, 5760, 38056] := by
  rcases eulerZigzag_seven_to_twelve with ⟨h7, h8, h9, h10, _, _⟩
  norm_num [List.map, card_prefixMidGapMaxSet, Nat.eulerZigzag_one, Nat.eulerZigzag_two,
    Nat.eulerZigzag_three, Nat.eulerZigzag_four, Nat.eulerZigzag_five, Nat.eulerZigzag_six,
    h7, h8, h9, h10]

end Papers.arxiv_2502_10727
