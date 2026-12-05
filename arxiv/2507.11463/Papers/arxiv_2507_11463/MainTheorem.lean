module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajrudin Fejzić, "The
   Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes",
   arXiv:2507.11463, https://arxiv.org/abs/2507.11463. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11463.AlternatingRoots
public import Papers.arxiv_2507_11463.GeometricClassification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Main MZ Theorem for Symmetric Geometric Riemann Differences and Illustrative Examples

Formalizes the remaining-root lemma, the main Marcinkiewicz-Zygmund theorem for symmetric
geometric Riemann differences (`0 < q ≠ 1`), the negative-`q` counterexample and refutation, and
the two Section 5.2 illustrative examples of `arXiv:2507.11463`.

## Main declarations

* `Papers.arxiv_2507_11463.symmetric_poly_remaining_roots`,
  `Papers.arxiv_2507_11463.symmetric_poly_remaining_roots_swap`,
  `Papers.arxiv_2507_11463.symmetric_poly_roots_mem_Icc`: localization of remaining roots of
  alternating monic polynomials inside `(c 0, c (Fin.last m))`.
* `Papers.arxiv_2507_11463.theorem_5_7`,
  `Papers.arxiv_2507_11463.theorem_5_7_counterexample`,
  `Papers.arxiv_2507_11463.theorem_5_7_literal_false`: symmetric geometric Riemann-difference MZ
  theorem under `0 < q ≠ 1` and refutation of the unguarded negative-`q` statement (`q = -2`).
* `Papers.arxiv_2507_11463.example_5_6`: fourth-order five-node difference on `{-2, 1, 2, 4, 8}`.
* `Papers.arxiv_2507_11463.example_5_7`: order-`3` MZ failure on shifted forward nodes
  `{0, 1, 2, 3}`.

## Source correspondence

Corresponds to `Th8.tex:806-859` (`arXiv:2507.11463`):
* Lemma 5.6 (`\label{l99}`, `Th8.tex:806-818`): `symmetric_poly_remaining_roots`,
  `symmetric_poly_remaining_roots_swap`, `symmetric_poly_roots_mem_Icc`.
* Theorem 5.7 (`\label{t99}`, `Th8.tex:819-833`): `theorem_5_7`, `theorem_5_7_counterexample`,
  `theorem_5_7_literal_false`.
* Example 5.6 (`Th8.tex:839-852`): `example_5_6`.
* Example 5.7 (`Th8.tex:854-856`): `example_5_7`.

## Formalization Notes

* In Theorem 5.7 (`\label{t99}`, `Th8.tex:819-825`), the statement omits the positivity condition
  `0 < q`, retaining only the Section 4 assumption `q ∈ ℝ \ {0, ±1}`. At `q = -2`, `n = 3`,
  `l = 0`, `t = 2`, the nodes `{-1, 1, -2, 4}` satisfy all remaining hypotheses, yet `7` is a
  root of `r⁻` in `criticalAnnulus (-2) 3` and the MZ property fails. Formalized with `0 < q`
  and refuted literally in `theorem_5_7_literal_false`.
-/

public section

namespace Papers.arxiv_2507_11463

open Asymptotics Filter Topology
open scoped Nat Polynomial NNReal

/-! ### 1. Remaining Roots of Symmetric Polynomials (Lemma 5.6) -/

section SymmetricPolyRoots

private lemma card_filter_even (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ Even (i : ℕ)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at ih ⊢
    rcases Nat.even_or_odd n with hn | hn
    · have := Nat.even_iff.mp hn; simp only [hn, ↓reduceIte]; omega
    · have := Nat.odd_iff.mp hn; simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte]; omega

private lemma card_filter_odd (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ Odd (i : ℕ)).card = n / 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i ↦ Even (i : ℕ))
  simp only [Finset.card_univ, Fintype.card_fin, Nat.not_even_iff_odd, card_filter_even] at h; omega

private lemma exists_fin_split_parity {s : ℕ} (A B : Multiset ℂ)
    (hA : A.card = (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).card)
    (hB : B.card = (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).card) :
    ∃ x : Fin s → ℂ, (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map x = A ∧
      (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map x = B := by
  classical
  have hmap : ∀ S : Multiset ℂ, ∃ f : Fin S.card → ℂ, Finset.univ.val.map f = S := fun S ↦
    Quotient.inductionOn S fun l ↦ ⟨fun i ↦ l[i], by
      change ((List.finRange l.length).map (fun i : Fin l.length ↦ l[i]) : Multiset ℂ) = l
      congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp⟩
  obtain ⟨fA, hfA⟩ := hmap A; obtain ⟨fB, hfB⟩ := hmap B
  let eE := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hA] :
    Fintype.card {i : Fin s // Even (i : ℕ)} = A.card)
  let eO := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hB] :
    Fintype.card {i : Fin s // Odd (i : ℕ)} = B.card)
  have hfil : ∀ (P : Fin s → Prop) [DecidablePred P] {n} (e : {i // P i} ≃ Fin n)
      (g : Fin n → ℂ) (x : Fin s → ℂ), (∀ i hi, x i = g (e ⟨i, hi⟩)) →
      (Finset.univ.filter P).val.map x = Finset.univ.val.map g := fun P _ n e g x hx ↦ by
    rw [show (Finset.univ.filter P).val = Finset.univ.val.map (Subtype.val : {i // P i} → _) by
        rw [← Finset.image_val_of_injOn Subtype.coe_injective.injOn]; congr 1; ext; simp,
      Multiset.map_map, show x ∘ Subtype.val = g ∘ e from funext fun a ↦ hx a.1 a.2,
      ← Multiset.map_map, show Finset.univ.val.map e = (Finset.univ : Finset (Fin n)).val by
        rw [← Finset.image_val_of_injOn e.injective.injOn]; congr 1; ext; simp]
  let x : Fin s → ℂ := fun i ↦
    if h : Even (i : ℕ) then fA (eE ⟨i, h⟩) else fB (eO ⟨i, Nat.not_even_iff_odd.mp h⟩)
  exact ⟨x, hfA ▸ hfil _ eE fA x fun i hi ↦ by simp [x, hi],
    hfB ▸ hfil _ eO fB x fun i hi ↦ by simp [x, Nat.not_even_iff_odd.mpr hi]⟩

private lemma nodup_map_le_roots_of_eval {P : ℂ[X]} (hP : P ≠ 0) {n : ℕ}
    (Q : Fin n → Prop) [DecidablePred Q] {c : Fin n → ℝ} (hc : Function.Injective c)
    (hroot : ∀ i : Fin n, Q i → P.eval (c i : ℂ) = 0) :
    (Finset.univ.filter Q).val.map (fun i ↦ (c i : ℂ)) ≤ P.roots := by
  refine (Multiset.le_iff_subset
    ((Finset.nodup _).map (Complex.ofReal_injective.comp hc))).mpr fun z hz ↦ ?_
  obtain ⟨i, hiQ, rfl⟩ := Multiset.mem_map.mp hz
  exact (Polynomial.mem_roots hP).mpr (hroot i (Finset.mem_filter.mp (Finset.mem_val.mp hiQ)).2)

/-- If `rPlus` and `rMinus` are monic polynomials of degree `t ≥ 1` with
`(rPlus - rMinus).natDegree ≤ l`, `t + l = m` (`m ≥ 1`), and strictly increasing nodes
`c 0 < ⋯ < c m` alternating as roots of `rMinus` (even index) and `rPlus` (odd index), then all
remaining roots of `rPlus` and `rMinus` are real, jointly distinct, and lie strictly in
`(c 0, c (Fin.last m))`. -/
theorem symmetric_poly_remaining_roots {m t l : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (htl : t + l = m) {rPlus rMinus : ℂ[X]} (hrp_m : rPlus.Monic) (hrm_m : rMinus.Monic)
    (hrp_deg : rPlus.natDegree = t) (hrm_deg : rMinus.natDegree = t)
    (hdiff : (rPlus - rMinus).natDegree ≤ l) {c : Fin (m + 1) → ℝ} (hc : StrictMono c)
    (hEven : ∀ i : Fin (m + 1), Even (i : ℕ) → rMinus.eval (c i : ℂ) = 0)
    (hOdd : ∀ i : Fin (m + 1), Odd (i : ℕ) → rPlus.eval (c i : ℂ) = 0) :
    let mPlus :=
      (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (i : ℕ)).val.map fun i ↦ (c i : ℂ)
    let mMinus :=
      (Finset.univ.filter fun i : Fin (m + 1) ↦ Even (i : ℕ)).val.map fun i ↦ (c i : ℂ)
    mPlus ≤ rPlus.roots ∧ mMinus ≤ rMinus.roots ∧
      (rPlus.roots - mPlus + (rMinus.roots - mMinus)).Nodup ∧
      (∀ z ∈ rPlus.roots - mPlus, ∃ r ∈ Set.Ioo (c 0) (c (Fin.last m)), z = (r : ℂ)) ∧
      (∀ z ∈ rMinus.roots - mMinus, ∃ r ∈ Set.Ioo (c 0) (c (Fin.last m)), z = (r : ℂ)) := by
  intro mPlus mMinus
  have hmPlus_le := nodup_map_le_roots_of_eval
    (Polynomial.ne_zero_of_natDegree_gt (hrp_deg ▸ ht)) _ hc.injective hOdd
  have hmMinus_le := nodup_map_le_roots_of_eval hrm_m.ne_zero _ hc.injective hEven
  have hrp_card := (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits rPlus)).trans hrp_deg
  have hrm_card := (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits rMinus)).trans hrm_deg
  have hmPlus_c : mPlus.card = (m + 1) / 2 := by
    dsimp only [mPlus]; rw [Multiset.card_map, Finset.card_val, card_filter_odd]
  have hmMinus_c : mMinus.card = (m + 2) / 2 := by
    dsimp only [mMinus]; rw [Multiset.card_map, Finset.card_val, card_filter_even]
  have h2t : m + 1 ≤ 2 * t := by
    have := Multiset.card_le_card hmMinus_le; rw [hmMinus_c, hrm_card] at this; omega
  let s : ℕ := 2 * t - m - 1
  let remPlus := rPlus.roots - mPlus; let remMinus := rMinus.roots - mMinus
  obtain ⟨x, hx_even, hx_odd⟩ := exists_fin_split_parity remPlus remMinus
    (by rw [Multiset.card_sub hmPlus_le, hrp_card, hmPlus_c, card_filter_even s]; omega)
    (by rw [Multiset.card_sub hmMinus_le, hrm_card, hmMinus_c, card_filter_odd s]; omega)
  have hpow : ∀ j ∈ Finset.Icc 1 s,
      (rPlus.roots.map (· ^ j)).sum = (rMinus.roots.map (· ^ j)).sum :=
    powerSum_eq_of_coeff_eq_of_splits (IsAlgClosed.splits rPlus) (IsAlgClosed.splits rMinus)
      hrp_deg hrm_deg (by rw [hrp_m.leadingCoeff, hrm_m.leadingCoeff])
      (hrp_m.leadingCoeff ▸ one_ne_zero) fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        have h0 : (rPlus - rMinus).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rwa [Polynomial.coeff_sub, sub_eq_zero] at h0
  have hsum_par : ∀ {n : ℕ} (P : ℕ → Prop) [DecidablePred P] (f : Fin n → ℂ) (j : ℕ),
      (∑ i : Fin n, if P (i : ℕ) then f i ^ j else 0) =
        (((Finset.univ.filter fun i : Fin n ↦ P (i : ℕ)).val.map f).map (· ^ j)).sum :=
    fun {n} P _ f j ↦ by
      rw [← Finset.sum_filter (p := fun i : Fin n ↦ P (i : ℕ)), Multiset.map_map,
        Function.comp_def]; exact (Finset.sum_map_val _ _).symm
  have hx_sys : MomentSymmetrySystem (fun i ↦ (c i : ℂ)) x := by
    rw [momentSymmetrySystem_iff]; intro j hj; have hj_eq := hpow j hj
    rw [← add_tsub_cancel_of_le hmPlus_le, ← add_tsub_cancel_of_le hmMinus_le, Multiset.map_add,
      Multiset.map_add, Multiset.sum_add, Multiset.sum_add] at hj_eq
    simp only [hsum_par, hx_even, hx_odd]; linear_combination hj_eq
  obtain ⟨y, hy_mono, hy_mem, hy_even, hy_odd⟩ :=
    momentSymmetry_complex_unique_multiset hm (by omega : s + 2 * l = m - 1) hc hx_sys
  have hremP := hx_even.symm.trans hy_even; have hremM := hx_odd.symm.trans hy_odd
  have hnodup_sum : (remPlus + remMinus).Nodup := by
    rw [hremP, hremM, ← Multiset.map_add,
      show (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)) =
        Finset.univ.filter fun i : Fin s ↦ ¬ Even (i : ℕ) by ext i; simp [Nat.not_even_iff_odd],
      Finset.filter_val, Finset.filter_val, Multiset.filter_add_not _ Finset.univ.val]
    exact (Finset.nodup _).map (Complex.ofReal_injective.comp hy_mono.injective)
  refine ⟨hmPlus_le, hmMinus_le, hnodup_sum,
    fun z (hz : z ∈ remPlus) ↦ let ⟨i, _, hi⟩ := Multiset.mem_map.mp (hremP ▸ hz)
      ⟨y i, hy_mem i, hi.symm⟩,
    fun z (hz : z ∈ remMinus) ↦ let ⟨i, _, hi⟩ := Multiset.mem_map.mp (hremM ▸ hz)
      ⟨y i, hy_mem i, hi.symm⟩⟩

/-- Parity-swapped variant of `symmetric_poly_remaining_roots`, where even-indexed `c i` are roots
of `rPlus` and odd-indexed `c i` are roots of `rMinus`. -/
theorem symmetric_poly_remaining_roots_swap {m t l : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (htl : t + l = m) {rPlus rMinus : ℂ[X]} (hrp_m : rPlus.Monic) (hrm_m : rMinus.Monic)
    (hrp_deg : rPlus.natDegree = t) (hrm_deg : rMinus.natDegree = t)
    (hdiff : (rPlus - rMinus).natDegree ≤ l) {c : Fin (m + 1) → ℝ} (hc : StrictMono c)
    (hEven : ∀ i : Fin (m + 1), Even (i : ℕ) → rPlus.eval (c i : ℂ) = 0)
    (hOdd : ∀ i : Fin (m + 1), Odd (i : ℕ) → rMinus.eval (c i : ℂ) = 0) :
    let mEven :=
      (Finset.univ.filter fun i : Fin (m + 1) ↦ Even (i : ℕ)).val.map fun i ↦ (c i : ℂ)
    let mOdd :=
      (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (i : ℕ)).val.map fun i ↦ (c i : ℂ)
    mEven ≤ rPlus.roots ∧ mOdd ≤ rMinus.roots ∧
      (rPlus.roots - mEven + (rMinus.roots - mOdd)).Nodup ∧
      (∀ z ∈ rPlus.roots - mEven, ∃ r ∈ Set.Ioo (c 0) (c (Fin.last m)), z = (r : ℂ)) ∧
      (∀ z ∈ rMinus.roots - mOdd, ∃ r ∈ Set.Ioo (c 0) (c (Fin.last m)), z = (r : ℂ)) := by
  have hdiff' : (rMinus - rPlus).natDegree ≤ l := by rwa [← Polynomial.natDegree_neg, neg_sub]
  obtain ⟨h1, h2, h3, h4, h5⟩ := symmetric_poly_remaining_roots hm ht htl hrm_m hrp_m hrm_deg
    hrp_deg hdiff' hc hEven hOdd
  exact ⟨h2, h1, by rwa [add_comm], h5, h4⟩

/-- Root-interval corollary for alternating monic polynomials: under either parity alternation
convention, every complex root of `rPlus` and `rMinus` is real and lies in
`Set.Icc (c 0) (c (Fin.last m))`. -/
theorem symmetric_poly_roots_mem_Icc {m t l : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (htl : t + l = m) {rPlus rMinus : ℂ[X]} (hrp_m : rPlus.Monic) (hrm_m : rMinus.Monic)
    (hrp_deg : rPlus.natDegree = t) (hrm_deg : rMinus.natDegree = t)
    (hdiff : (rPlus - rMinus).natDegree ≤ l) {c : Fin (m + 1) → ℝ} (hc : StrictMono c)
    (halt :
      ((∀ i : Fin (m + 1), Even (i : ℕ) → rMinus.eval (c i : ℂ) = 0) ∧
        (∀ i : Fin (m + 1), Odd (i : ℕ) → rPlus.eval (c i : ℂ) = 0)) ∨
      ((∀ i : Fin (m + 1), Even (i : ℕ) → rPlus.eval (c i : ℂ) = 0) ∧
        (∀ i : Fin (m + 1), Odd (i : ℕ) → rMinus.eval (c i : ℂ) = 0))) :
    (∀ z : ℂ, rPlus.eval z = 0 → ∃ r ∈ Set.Icc (c 0) (c (Fin.last m)), z = (r : ℂ)) ∧
      (∀ z : ℂ, rMinus.eval z = 0 → ∃ r ∈ Set.Icc (c 0) (c (Fin.last m)), z = (r : ℂ)) := by
  have hmem : ∀ (P : ℂ[X]) (_ : P ≠ 0) {Q : Fin (m + 1) → Prop} [DecidablePred Q]
      (hM : (Finset.univ.filter Q).val.map (fun i ↦ (c i : ℂ)) ≤ P.roots)
      (hIoo : ∀ z ∈ P.roots - (Finset.univ.filter Q).val.map (fun i ↦ (c i : ℂ)),
        ∃ r ∈ Set.Ioo (c 0) (c (Fin.last m)), z = (r : ℂ)),
      ∀ z : ℂ, P.eval z = 0 → ∃ r ∈ Set.Icc (c 0) (c (Fin.last m)), z = (r : ℂ) :=
    fun P hP Q _ hM hIoo z hz ↦ (Multiset.mem_add.mp ((add_tsub_cancel_of_le hM).symm ▸
      (Polynomial.mem_roots hP).mpr hz)).elim
        (fun h1 ↦ let ⟨i, _, hi⟩ := Multiset.mem_map.mp h1
          ⟨c i, ⟨hc.monotone (Fin.zero_le i), hc.monotone (Fin.le_last i)⟩, hi.symm⟩)
        (fun h2 ↦ let ⟨r, hr, hr'⟩ := hIoo z h2; ⟨r, ⟨hr.1.le, hr.2.le⟩, hr'⟩)
  rcases halt with ⟨hEv, hOd⟩ | ⟨hEv, hOd⟩
  · obtain ⟨h1, h2, _, h4, h5⟩ := symmetric_poly_remaining_roots
      hm ht htl hrp_m hrm_m hrp_deg hrm_deg hdiff hc hEv hOd
    exact ⟨hmem rPlus hrp_m.ne_zero h1 h4, hmem rMinus hrm_m.ne_zero h2 h5⟩
  · obtain ⟨h1, h2, _, h4, h5⟩ := symmetric_poly_remaining_roots_swap
      hm ht htl hrp_m hrm_m hrp_deg hrm_deg hdiff hc hEv hOd
    exact ⟨hmem rPlus hrp_m.ne_zero h1 h4, hmem rMinus hrm_m.ne_zero h2 h5⟩

end SymmetricPolyRoots

/-! ### 2. Main MZ Theorem for Symmetric Geometric Riemann Differences (Theorem 5.7) -/

section Theorem57

private lemma hasMZProperty_of_diffOp_eq {ι₁ ι₂ : Type*} {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {a₁ : ι₁ → ℂ} {a₂ : ι₂ → ℂ} {b₁ : ι₁ → ℝ} {b₂ : ι₂ → ℝ} (n : ℕ)
    (heq : ∀ f h, diffOp s₁ a₁ b₁ f h = diffOp s₂ a₂ b₂ f h) :
    HasMZProperty s₁ a₁ b₁ n ↔ HasMZProperty s₂ a₂ b₂ n := by
  simp_rw [hasMZProperty_iff,
    show ∀ f, diffOp s₁ a₁ b₁ f = diffOp s₂ a₂ b₂ f from fun f ↦ funext (heq f)]

private lemma riemannWeights_eq_inv_prod {m : ℕ} (b : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    riemannWeights b k = (∏ j : Fin (m + 1), if j = k then 1 else b k - b j)⁻¹ := by
  rw [riemannWeights_apply]; congr 1
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]; simp only [↓reduceIte, mul_one]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Ring R] (c : ℕ → R) (m j : ℕ) :
    (∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * Polynomial.X ^ k).coeff j =
      if j ≤ m then c j else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  · exact Finset.sum_eq_zero fun _ hk ↦
      ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hk; omega

/-- Main Marcinkiewicz-Zygmund theorem for symmetric geometric Riemann differences (with positivity
guard `0 < q`): any `n`-th order Riemann difference supported on `n + 1` distinct nodes chosen from
`{-q^l, ..., -1, 0, 1, q, ..., q^t}` with `0 ≤ l < t`, `0 < q`, `q ≠ 1`, and node count
`n + 1 = l + t + (if hasZero then 3 else 2)` satisfies both the real and complex
Marcinkiewicz-Zygmund properties of order `n`. -/
theorem theorem_5_7 {n l t : ℕ} (hl_lt : l < t) {q : ℝ} (hq_pos : 0 < q) (hq_ne : q ≠ 1)
    {hasZero : Bool} (hcount : n + 1 = l + t + (if hasZero then 3 else 2))
    {b : Fin (n + 1) → ℝ} (hb_inj : Function.Injective b)
    (hb_mem : ∀ k : Fin (n + 1),
      (hasZero = true ∧ b k = 0) ∨ (∃ j ≤ l, b k = -(q ^ j)) ∨ (∃ j ≤ t, b k = q ^ j)) :
    HasRealMZProperty Finset.univ (riemannWeights b) b n ∧
      HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b n := by
  classical
  have hpow_inj : Function.Injective (fun j : ℕ ↦ q ^ j) := lt_or_gt_of_ne hq_ne |>.elim
    (fun h ↦ (pow_right_strictAnti₀ hq_pos h).injective) fun h ↦ (pow_right_strictMono₀ h).injective
  have hnpow_inj : Function.Injective (fun j : ℕ ↦ -(q ^ j)) := neg_injective.comp hpow_inj
  let S0 : Finset ℝ := if hasZero then {0} else ∅
  let SNeg : Finset ℝ := (Finset.range (l + 1)).image fun j ↦ -(q ^ j)
  let SPos : Finset ℝ := (Finset.range (t + 1)).image fun j ↦ q ^ j
  let S : Finset ℝ := S0 ∪ SNeg ∪ SPos
  have hdisj : Disjoint S0 SNeg ∧ Disjoint S0 SPos ∧ Disjoint SNeg SPos := by
    have h0 : ∀ {x}, x ∈ S0 → x = 0 := fun hx ↦ by cases hasZero <;> simp_all [S0]
    refine ⟨?_, ?_, ?_⟩ <;> refine Finset.disjoint_left.mpr fun _ ha hb ↦ ?_
    · obtain ⟨j, _, _⟩ := Finset.mem_image.mp hb; linarith [h0 ha, pow_pos hq_pos j]
    · obtain ⟨j, _, _⟩ := Finset.mem_image.mp hb; linarith [h0 ha, pow_pos hq_pos j]
    · obtain ⟨j, _, _⟩ := Finset.mem_image.mp ha; obtain ⟨k, _, _⟩ := Finset.mem_image.mp hb
      linarith [pow_pos hq_pos j, pow_pos hq_pos k]
  have hS_card : S.card = n + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩),
      Finset.card_union_of_disjoint hdisj.1, show S0.card = if hasZero then 1 else 0 from by
        cases hasZero <;> simp [S0], Finset.card_image_of_injective _ hnpow_inj,
      Finset.card_image_of_injective _ hpow_inj, Finset.card_range, Finset.card_range]
    split_ifs at hcount ⊢ <;> omega
  have himg_eq : Finset.univ.image b = S := Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rcases hb_mem k with ⟨hz, hk0⟩ | ⟨j, _, hkj⟩ | ⟨j, _, hkj⟩
    · simp [S, S0, hz, hk0]
    · exact Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hkj.symm⟩
    · exact Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hkj.symm⟩) (by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin, hS_card])
  have hsum_img : ∀ {α : Type} [AddCommMonoid α] (g : ℝ → α), (∑ k, g (b k)) = ∑ x ∈ S, g x :=
    fun g ↦ by rw [← himg_eq, Finset.sum_image fun _ _ _ _ hk ↦ hb_inj hk]
  let w : ℝ → ℝ := fun x ↦ if h : ∃ k, b k = x then riemannWeights b h.choose else 0
  have hw_node : ∀ k, w (b k) = riemannWeights b k := fun k ↦ by
    have h : ∃ k', b k' = b k := ⟨k, rfl⟩; simp only [w, h, ↓reduceDIte]; rw [hb_inj h.choose_spec]
  let pPos : ℂ[X] := ∑ j ∈ Finset.range (t + 1), Polynomial.C (w (q ^ j) : ℂ) * Polynomial.X ^ j
  let pNeg : ℂ[X] := ∑ j ∈ Finset.range (l + 1), Polynomial.C (w (-(q ^ j)) : ℂ) * Polynomial.X ^ j
  have hpPos_coeff := coeff_sum_C_mul_X_pow (fun j ↦ (w (q ^ j) : ℂ)) t
  have hpNeg_coeff := coeff_sum_C_mul_X_pow (fun j ↦ (w (-(q ^ j)) : ℂ)) l
  have hwt_ne : (w (q ^ t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
    have hqt_mem : q ^ t ∈ Finset.univ.image b := himg_eq.symm ▸ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hqt_mem
    rw [← hk, hw_node k]; exact riemannWeights_ne_zero hb_inj k
  have hpPos_deg : pPos.natDegree = t := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ _ ↦ by
      rw [hpPos_coeff, ite_eq_right_iff.mpr (by omega)])
    (by rw [hpPos_coeff, ite_eq_left_iff.mpr (by omega)]; exact hwt_ne)
  have hpNeg_deg : pNeg.natDegree ≤ l := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ _ ↦ by
    rw [hpNeg_coeff, ite_eq_right_iff.mpr (by omega)]
  have hmax_deg : max pPos.natDegree pNeg.natDegree = t :=
    (max_eq_left (by omega : pNeg.natDegree ≤ pPos.natDegree)).trans hpPos_deg
  have hn_ge2 : 2 ≤ n := by cases hasZero <;> simp at hcount <;> omega
  have hsum_w0 : ∑ x ∈ S, (w x : ℂ) = 0 := by
    exact_mod_cast (show ∑ x ∈ S, w x = 0 by
      rw [← hsum_img w]; simp_rw [hw_node]
      simpa only [pow_zero, mul_one] using riemannWeights_sum_pow_lt hb_inj (by omega : 0 < n))
  have hS_sum : ∀ (f : ℝ → ℂ) (h : ℝ), (∑ x ∈ S, (w x : ℂ) * f (x * h)) =
      (∑ x ∈ S0, (w x : ℂ)) * f 0 + ∑ j ∈ Finset.range (t + 1),
        (pPos.coeff j * f (q ^ j * h) + pNeg.coeff j * f (-(q ^ j) * h)) := fun f h ↦ by
    have hsum_rng : ∀ (m : ℕ) (g : ℕ → ℝ) (hg : Function.Injective g) (P : ℂ[X]), m ≤ t →
        (∀ j, P.coeff j = if j ≤ m then (w (g j) : ℂ) else 0) →
        ∑ x ∈ (Finset.range (m + 1)).image g, (w x : ℂ) * f (x * h) =
          ∑ j ∈ Finset.range (t + 1), P.coeff j * f (g j * h) := fun m g hg P hm hP ↦ by
      rw [Finset.sum_image fun _ _ _ _ hij ↦ hg hij, ← Finset.sum_subset (Finset.range_mono
        (by omega : m + 1 ≤ t + 1)) fun j _ hj ↦ by
          rw [hP, ite_eq_right_iff.mpr (by simp_all [Finset.mem_range]), zero_mul]]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hP, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hj; omega)]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩),
      Finset.sum_union hdisj.1, show ∑ x ∈ S0, (w x : ℂ) * f (x * h) = (∑ x ∈ S0, (w x : ℂ)) * f 0
        from by cases hasZero <;> simp [S0], hsum_rng t (q ^ ·) hpow_inj pPos le_rfl hpPos_coeff,
      hsum_rng l (fun j ↦ -(q ^ j)) hnpow_inj pNeg hl_lt.le hpNeg_coeff,
      Finset.sum_add_distrib, add_assoc]
    congr 1; exact add_comm _ _
  have heval1 : -(pPos.eval 1 + pNeg.eval 1) = ∑ x ∈ S0, (w x : ℂ) := by
    have h1 := hS_sum (fun _ ↦ 1) 1; simp only [mul_one, hsum_w0, Finset.sum_add_distrib] at h1
    have hev : ∀ P : ℂ[X], P.natDegree < t + 1 → ∑ j ∈ Finset.range (t + 1), P.coeff j = P.eval 1 :=
      fun P hP ↦ by simpa only [one_pow, mul_one] using (Polynomial.eval_eq_sum_range' hP 1).symm
    rw [hev pPos (by omega), hev pNeg (by omega)] at h1; linear_combination h1
  have hcpx_op_eq : ∀ f h, diffOp Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b f h =
      symmGeoDiffOp pPos pNeg q f h := fun f h ↦ by
    rw [diffOp_apply]; simp_rw [← hw_node]; rw [hsum_img (fun x ↦ (w x : ℂ) * f (x * h)),
      symmGeoDiffOp_apply, hmax_deg, heval1]; exact hS_sum f h
  have hord_symm : IsDifferenceOfOrder (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg)
      (symmGeoNodes q) n := by simpa only [isDifferenceOfOrder_iff, ← symmGeoDiffOp_eq_diffOp,
    ← hcpx_op_eq] using riemann_isDifferenceOfOrder hb_inj
  have hcoeff_t_ne : pPos.coeff t ≠ 0 := by rwa [hpPos_coeff, ite_eq_left_iff.mpr (by omega)]
  let cInv : ℂ := (pPos.coeff t)⁻¹
  let rPlus : ℂ[X] := Polynomial.C cInv * symmPlusPoly pPos pNeg
  let rMinus : ℂ[X] := Polynomial.C cInv * symmMinusPoly pPos pNeg
  have hneg_t0 : pNeg.coeff t = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hpNeg_deg.trans_lt hl_lt)
  have hlt_deg : pNeg.natDegree < pPos.natDegree := hpNeg_deg.trans_lt (hpPos_deg.symm ▸ hl_lt)
  have hmonic_deg : ∀ (Q : ℂ[X]), Q.natDegree = t → Q.coeff t = pPos.coeff t →
      (Polynomial.C cInv * Q).Monic ∧ (Polynomial.C cInv * Q).natDegree = t := fun _ hQ1 hQ2 ↦
    ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff, hQ1, hQ2]; exact inv_mul_cancel₀ hcoeff_t_ne,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero hcoeff_t_ne), hQ1]⟩
  obtain ⟨hrp_m, hrp_deg⟩ := hmonic_deg (symmPlusPoly pPos pNeg)
    (by rw [symmPlusPoly_def, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, hpPos_deg])
    (by rw [symmPlusPoly_def, Polynomial.coeff_add, hneg_t0, add_zero])
  obtain ⟨hrm_m, hrm_deg⟩ := hmonic_deg (symmMinusPoly pPos pNeg)
    (by rw [symmMinusPoly_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, hpPos_deg])
    (by rw [symmMinusPoly_def, Polynomial.coeff_sub, hneg_t0, sub_zero])
  have hdiff_deg : (rPlus - rMinus).natDegree ≤ l := by
    rw [show rPlus - rMinus = Polynomial.C (2 * cInv) * pNeg by
      dsimp only [rPlus, rMinus]
      rw [symmPlusPoly_def, symmMinusPoly_def, map_mul, map_ofNat]; ring]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hpNeg_deg
  have h_even_root : ∀ k : ℕ, (if hasZero then 1 else 0) ≤ k → k < n → Even k →
      rPlus.eval ((q ^ k : ℝ) : ℂ) = 0 := fun k hk_lo hk_hi ⟨j, hj⟩ ↦ by
    have hkj : k = 2 * j := by omega
    subst hkj; rw [Polynomial.eval_mul]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hhz : hasZero = false := by cases h : hasZero <;> simp_all
      rw [mul_zero, pow_zero, Complex.ofReal_one, (symmGeoDiffOp_zero_node_root_iff pPos pNeg).mpr
        (by rw [heval1]; simp [S0, hhz]), mul_zero]
    · rw [symmGeoDiffOp_even_roots hord_symm j (by omega) hk_hi, mul_zero]
  have h_odd_root : ∀ k : ℕ, k < n → Odd k → rMinus.eval ((q ^ k : ℝ) : ℂ) = 0 := fun k hk ⟨j, hj⟩ ↦
    by subst hj; rw [Polynomial.eval_mul, symmGeoDiffOp_odd_roots hord_symm j hk, mul_zero]
  let startExp : ℕ := if hasZero then 1 else 0; let m : ℕ := n - 1 - startExp
  have hm_eq : m = t + l := by cases hasZero <;> simp [m, startExp] at hcount ⊢ <;> omega
  have hno_annulus : (∀ z ∈ criticalAnnulus q n, (symmPlusPoly pPos pNeg).eval z ≠ 0) ∧
      (∀ z ∈ criticalAnnulus q n, (symmMinusPoly pPos pNeg).eval z ≠ 0) := by
    suffices h : ∃ c : Fin (m + 1) → ℝ, StrictMono c ∧
        (((∀ i : Fin (m + 1), Even (i : ℕ) → rMinus.eval (c i : ℂ) = 0) ∧
          (∀ i : Fin (m + 1), Odd (i : ℕ) → rPlus.eval (c i : ℂ) = 0)) ∨
         ((∀ i : Fin (m + 1), Even (i : ℕ) → rPlus.eval (c i : ℂ) = 0) ∧
          (∀ i : Fin (m + 1), Odd (i : ℕ) → rMinus.eval (c i : ℂ) = 0))) ∧
        (∀ r ∈ Set.Icc (c 0) (c (Fin.last m)), (r : ℂ) ∉ criticalAnnulus q n) by
      obtain ⟨c, hc, halt, hn⟩ := h
      have hIcc := symmetric_poly_roots_mem_Icc (by omega) (by omega) hm_eq.symm hrp_m hrm_m
        hrp_deg hrm_deg hdiff_deg hc halt
      exact ⟨fun z hz h0 ↦ let ⟨r, hr, hr'⟩ := hIcc.1 z (by simp [h0]); hn r hr (hr' ▸ hz),
             fun z hz h0 ↦ let ⟨r, hr, hr'⟩ := hIcc.2 z (by simp [h0]); hn r hr (hr' ▸ hz)⟩
    have hq_abs : |q| = q := abs_of_pos hq_pos
    rcases lt_or_gt_of_ne hq_ne with hq_lt1 | hq_gt1
    · let c : Fin (m + 1) → ℝ := fun i ↦ q ^ (n - 1 - (i : ℕ))
      refine ⟨c, fun i j hij ↦ (pow_right_strictAnti₀ hq_pos hq_lt1)
          (by change (i : ℕ) < (j : ℕ) at hij; omega), ?_, fun r hr hz ↦ ?_⟩
      · have hlo : ∀ i : Fin (m + 1), startExp ≤ n - 1 - (i : ℕ) ∧ n - 1 - (i : ℕ) < n :=
          fun i ↦ ⟨by have := i.isLt; omega, by omega⟩
        rcases Nat.even_or_odd (n - 1) with ⟨a, _⟩ | ⟨a, _⟩
        · exact Or.inr ⟨fun i ⟨b', _⟩ ↦ h_even_root _ (hlo i).1 (hlo i).2
            ⟨a - b', by have := i.isLt; omega⟩, fun i ⟨b', _⟩ ↦ h_odd_root _ (hlo i).2
              ⟨a - b' - 1, by have := i.isLt; omega⟩⟩
        · exact Or.inl ⟨fun i ⟨b', _⟩ ↦ h_odd_root _ (hlo i).2 ⟨a - b', by have := i.isLt; omega⟩,
            fun i ⟨b', _⟩ ↦ h_even_root _ (hlo i).1 (hlo i).2 ⟨a - b', by have := i.isLt; omega⟩⟩
      · rw [mem_criticalAnnulus_of_abs_lt_one (by rwa [hq_abs])] at hz
        have hr_ge : q ^ (n - 1) ≤ r := (show c 0 = q ^ (n - 1) by simp [c]) ▸ hr.1
        rw [Complex.norm_real, Real.norm_of_nonneg ((pow_nonneg hq_pos.le _).trans hr_ge)] at hz
        linarith [hz.2, hq_abs.symm ▸ hr_ge]
    · let c : Fin (m + 1) → ℝ := fun i ↦ q ^ (startExp + (i : ℕ))
      refine ⟨c, fun i j hij ↦ (pow_right_strictMono₀ hq_gt1)
          (by change (i : ℕ) < (j : ℕ) at hij; omega), ?_, fun r hr hz ↦ ?_⟩
      · have h_exp : ∀ i : Fin (m + 1), startExp ≤ startExp + (i : ℕ) ∧ startExp + (i : ℕ) < n :=
          fun i ↦ ⟨Nat.le_add_right _ _, by have := i.isLt; omega⟩
        cases hhz : hasZero
        · have hs0 : startExp = 0 := by simp [startExp, hhz]
          exact Or.inr ⟨fun i hi ↦ h_even_root _ (h_exp i).1 (h_exp i).2 (by rwa [hs0, zero_add]),
            fun i hi ↦ h_odd_root _ (h_exp i).2 (by rwa [hs0, zero_add])⟩
        · have hs1 : startExp = 1 := by simp [startExp, hhz]
          exact Or.inl ⟨fun i ⟨a, _⟩ ↦ h_odd_root _ (h_exp i).2 ⟨a, by omega⟩,
            fun i ⟨a, _⟩ ↦ h_even_root _ (h_exp i).1 (h_exp i).2 ⟨a + 1, by omega⟩⟩
      · rw [mem_criticalAnnulus_of_one_lt_abs (by rwa [hq_abs])] at hz
        have hr_le : r ≤ q ^ (n - 1) :=
          (show c (Fin.last m) = q ^ (n - 1) by simp [c]; congr 1; omega) ▸ hr.2
        rw [Complex.norm_real, Real.norm_of_nonneg ((pow_pos hq_pos _).le.trans hr.1)] at hz
        linarith [hz.1, hq_abs.symm ▸ hr_le]
  have hcpx_mz : HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b n :=
    (hasMZProperty_of_diffOp_eq n fun f h ↦ by rw [hcpx_op_eq f h, symmGeoDiffOp_eq_diffOp]).mpr
      ((symmGeoDiffOp_hasMZProperty_iff (by omega : 1 ≤ n) hq_pos.ne'
        (by rwa [abs_of_pos hq_pos]) pPos pNeg).mpr hno_annulus)
  exact ⟨hcpx_mz.hasRealMZProperty, hcpx_mz⟩

/-- Negative-`q` counterexample (`n = 3`, `l = 0`, `t = 2`, `q = -2`, nodes `{-1, 1, -2, 4}`):
all hypotheses of the symmetric geometric Riemann-difference theorem except `0 < q` hold, yet `7`
is a root of `r⁻` in `criticalAnnulus (-2) 3` and both real and complex MZ properties fail. -/
theorem theorem_5_7_counterexample :
    let b : Fin 4 → ℝ := ![-1, 1, -2, 4]
    let pPos : ℝ[X] :=
      Polynomial.C (1 / 90) * Polynomial.X ^ 2 - Polynomial.C (1 / 18) * Polynomial.X -
        Polynomial.C (1 / 18)
    let pNeg : ℝ[X] := Polynomial.C (1 / 10)
    (0 : ℕ) < 2 ∧ (-2 : ℝ) ≠ 0 ∧ |(-2 : ℝ)| ≠ 1 ∧ (3 : ℕ) + 1 = 0 + 2 + 2 ∧
      Function.Injective b ∧
      (∀ k : Fin 4, (false = true ∧ b k = 0) ∨ (∃ j ≤ 0, b k = -((-2 : ℝ) ^ j)) ∨
        (∃ j ≤ 2, b k = (-2 : ℝ) ^ j)) ∧
      ((7 : ℂ) ∈ criticalAnnulus (-2) 3) ∧
      ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval 7 = 0 ∧
      ¬ HasRealMZProperty Finset.univ (riemannWeights b) b 3 ∧
      ¬ HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b 3 := by
  intro b pPos pNeg
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [b] at hij <;> first | rfl | norm_num at hij
  have hb_mem : ∀ k : Fin 4, (false = true ∧ b k = 0) ∨
      (∃ j ≤ 0, b k = -((-2 : ℝ) ^ j)) ∨ (∃ j ≤ 2, b k = (-2 : ℝ) ^ j) := fun k ↦ by
    fin_cases k <;> [exact Or.inr (Or.inl ⟨0, le_rfl, by norm_num [b]⟩);
      exact Or.inr (Or.inr ⟨0, by norm_num, by norm_num [b]⟩);
      exact Or.inr (Or.inr ⟨1, by norm_num, by norm_num [b]⟩);
      exact Or.inr (Or.inr ⟨2, le_rfl, by norm_num [b]⟩)]
  have hw : ∀ k : Fin 4, riemannWeights b k = ![1 / 10, -1 / 18, -1 / 18, 1 / 90] k := fun k ↦ by
    fin_cases k <;> rw [riemannWeights_eq_inv_prod, Fin.prod_univ_four] <;> simp [b] <;> norm_num
  have h7_mem : (7 : ℂ) ∈ criticalAnnulus (-2) 3 := by
    rw [mem_criticalAnnulus_of_one_lt_abs (by norm_num : (1 : ℝ) < |(-2 : ℝ)|),
      show ‖(7 : ℂ)‖ = 7 by norm_num]; norm_num
  have h7_root : ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval 7 = 0 := by
    rw [symmMinusPolyReal_def, Polynomial.eval_map]; simp [pPos, pNeg]; norm_num
  have hdiff_eq : ∀ f h, realDiffOp Finset.univ (riemannWeights b) b f h =
      symmGeoDiffOpReal pPos pNeg (-2) f h := fun f h ↦ by
    rw [realDiffOp_apply, Fin.sum_univ_four, hw 0, hw 1, hw 2, hw 3, symmGeoDiffOpReal_apply,
      show pPos.natDegree = 2 by dsimp only [pPos]; compute_degree!, show pNeg.natDegree = 0 by
        dsimp only [pNeg]; compute_degree!, show max 2 0 = 2 by decide, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [pPos, pNeg, b]; norm_num; ring
  have hnot_real : ¬ HasRealMZProperty Finset.univ (riemannWeights b) b 3 := fun hmz ↦
    ((symmGeoDiffOpReal_hasRealMZProperty_iff (n := 3) (q := -2) (by norm_num) (by norm_num)
      (by norm_num) pPos pNeg).mp ((hasRealMZProperty_iff _ _ _ _).mpr fun f hf hDf ↦
        (hasRealMZProperty_iff _ _ _ _).mp hmz f hf (hDf.congr' (Eventually.of_forall fun h ↦ by
          rw [hdiff_eq, symmGeoDiffOpReal_eq_realDiffOp]; simp only [realDiffOp_apply]
          exact Finset.sum_congr rfl fun x _ ↦ by rcases x with _ | ⟨k, (_ | _)⟩ <;> rfl)
          EventuallyEq.rfl))).2 7 h7_mem h7_root
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hb_inj, hb_mem, h7_mem, h7_root,
    hnot_real, fun hmz ↦ hnot_real hmz.hasRealMZProperty⟩

/-- Formal refutation of the literal unguarded statement for symmetric geometric Riemann
differences omitting `0 < q`: witnessed at `n = 3`, `l = 0`, `t = 2`, `q = -2`,
`hasZero = false`, `b = ![-1, 1, -2, 4]`. -/
theorem theorem_5_7_literal_false :
    ¬ (∀ (n l t : ℕ), l < t → ∀ (q : ℝ), q ≠ 0 → |q| ≠ 1 →
      ∀ (hasZero : Bool), n + 1 = l + t + (if hasZero then 3 else 2) →
      ∀ (b : Fin (n + 1) → ℝ), Function.Injective b →
      (∀ k : Fin (n + 1),
        (hasZero = true ∧ b k = 0) ∨ (∃ j ≤ l, b k = -(q ^ j)) ∨
          (∃ j ≤ t, b k = q ^ j)) →
      HasRealMZProperty Finset.univ (riemannWeights b) b n ∧
        HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b n) := by
  intro hall
  obtain ⟨hl_lt, hq0, hq1, hcnt, hb_inj, hb_mem, _, _, hnot_real, _⟩ := theorem_5_7_counterexample
  exact hnot_real (hall 3 0 2 hl_lt (-2) hq0 hq1 false hcnt ![-1, 1, -2, 4] hb_inj hb_mem).1

end Theorem57

/-! ### 3. Asymmetrically Shifted Fourth-Order Example (Example 5.6) -/

section Example56

private lemma poly_cubic_factor (k a b c : ℝ) :
    Polynomial.C k * (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) =
      Polynomial.C k * Polynomial.X ^ 3 - Polynomial.C (k * (a + b + c)) * Polynomial.X ^ 2 +
        Polynomial.C (k * (a * b + b * c + a * c)) * Polynomial.X -
        Polynomial.C (k * (a * b * c)) := by simp only [map_mul, map_add]; ring

/-- The fourth-order five-node Riemann difference on `{-2, 1, 2, 4, 8}` (`q = 2`) has exact
weights `[1/720, -1/63, 1/48, -1/144, 1/1680]`, symmetric symbol polynomials with roots
`{1, 4, 20/3}` and `{5/3, 2, 8}` outside the critical annulus `(8, 16]`, and satisfies both the
real and complex MZ properties of order `4`. -/
theorem example_5_6 :
    let b : Fin 5 → ℝ := ![-2, 1, 2, 4, 8]
    let pPos : ℝ[X] :=
      Polynomial.C (1 / 1680) * Polynomial.X ^ 3 - Polynomial.C (1 / 144) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 48) * Polynomial.X - Polynomial.C (1 / 63)
    let pNeg : ℝ[X] := Polynomial.C (1 / 720) * Polynomial.X
    Function.Injective b ∧
      IsRealDifferenceOfOrder Finset.univ (riemannWeights b) b 4 ∧
      (∀ k : Fin 5, riemannWeights b k = ![1 / 720, -1 / 63, 1 / 48, -1 / 144, 1 / 1680] k) ∧
      (∀ f h, riemannDiff b f 0 h = symmGeoDiffOpReal pPos pNeg 2 f h) ∧
      symmPlusPolyReal pPos pNeg =
        Polynomial.C (1 / 1680) * (Polynomial.X - 1) * (Polynomial.X - 4) *
          (Polynomial.X - Polynomial.C (20 / 3)) ∧
      symmMinusPolyReal pPos pNeg =
        Polynomial.C (1 / 1680) * (Polynomial.X - Polynomial.C (5 / 3)) * (Polynomial.X - 2) *
          (Polynomial.X - 8) ∧
      (∀ z ∈ criticalAnnulus 2 4,
        ((symmPlusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0) ∧
      (∀ z ∈ criticalAnnulus 2 4,
        ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0) ∧
      HasRealMZProperty Finset.univ (riemannWeights b) b 4 ∧
      HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b 4 := by
  intro b pPos pNeg
  have hb_inj : Function.Injective b :=
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [b]).injective
  have hw : ∀ k : Fin 5,
      riemannWeights b k = ![1 / 720, -1 / 63, 1 / 48, -1 / 144, 1 / 1680] k := fun k ↦ by
    fin_cases k <;> rw [riemannWeights_eq_inv_prod, Fin.prod_univ_five] <;> simp [b] <;> norm_num
  have hdp : pPos.natDegree = 3 := by dsimp only [pPos]; compute_degree!
  have hdn : pNeg.natDegree = 1 := by dsimp only [pNeg]; compute_degree!
  have hdiff_eq : ∀ f h, riemannDiff b f 0 h = symmGeoDiffOpReal pPos pNeg 2 f h := fun f h ↦ by
    rw [riemannDiff_apply, Fin.sum_univ_five, hw 0, hw 1, hw 2, hw 3, hw 4, symmGeoDiffOpReal_apply,
      hdp, hdn, show max 3 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [pPos, pNeg, b]; norm_num; ring_nf
  have hcpx_eq : ∀ f h, diffOp Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b f h =
      symmGeoDiffOp (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom) 2 f h := fun f h ↦ by
    rw [diffOp_apply, Fin.sum_univ_five, hw 0, hw 1, hw 2, hw 3, hw 4, symmGeoDiffOp_apply,
      (Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _).trans hdp,
      (Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _).trans hdn,
      show max 3 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [pPos, pNeg, b]; norm_num; ring_nf
  have hfac_plus : symmPlusPolyReal pPos pNeg = Polynomial.C (1 / 1680) * (Polynomial.X - 1) *
      (Polynomial.X - 4) * (Polynomial.X - Polynomial.C (20 / 3)) := by
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, show (4 : ℝ[X]) = Polynomial.C 4 from rfl,
      poly_cubic_factor, symmPlusPolyReal_def]; dsimp only [pPos, pNeg]
    simp only [show (1 / 1680 : ℝ) * (1 + 4 + 20 / 3) = 1 / 144 by norm_num,
      show (1 / 1680 : ℝ) * (1 * 4 + 4 * (20 / 3) + 1 * (20 / 3)) = 1 / 48 + 1 / 720 by norm_num,
      show (1 / 1680 : ℝ) * (1 * 4 * (20 / 3)) = 1 / 63 by norm_num, map_add]; ring
  have hfac_minus : symmMinusPolyReal pPos pNeg = Polynomial.C (1 / 1680) *
      (Polynomial.X - Polynomial.C (5 / 3)) * (Polynomial.X - 2) * (Polynomial.X - 8) := by
    rw [show (2 : ℝ[X]) = Polynomial.C 2 from rfl, show (8 : ℝ[X]) = Polynomial.C 8 from rfl,
      poly_cubic_factor, symmMinusPolyReal_def]; dsimp only [pPos, pNeg]
    simp only [show (1 / 1680 : ℝ) * (5 / 3 + 2 + 8) = 1 / 144 by norm_num,
      show (1 / 1680 : ℝ) * (5 / 3 * 2 + 2 * 8 + 5 / 3 * 8) = 1 / 48 - 1 / 720 by norm_num,
      show (1 / 1680 : ℝ) * (5 / 3 * 2 * 8) = 1 / 63 by norm_num, map_sub]; ring
  have hnot : ∀ r : ℝ, 0 ≤ r → r ≤ 8 → ∀ z ∈ criticalAnnulus 2 4, z - (r : ℂ) ≠ 0 :=
    fun r hr0 _ z hz h0 ↦ by
      rw [mem_criticalAnnulus_of_one_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|)] at hz
      have : |(2 : ℝ)| ^ (4 - 1) = 8 := by norm_num
      linarith [hz.1, (sub_eq_zero.mp h0) ▸
        (show ‖(r : ℂ)‖ ≤ 8 by rwa [Complex.norm_real, Real.norm_of_nonneg hr0])]
  have hc0 : (1 / 1680 : ℂ) ≠ 0 := by norm_num
  have hplus_roots : ∀ z ∈ criticalAnnulus 2 4,
      ((symmPlusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0 := fun z hz ↦ by
    simpa [hfac_plus, Complex.ofRealHom] using mul_ne_zero (mul_ne_zero (mul_ne_zero hc0
      (hnot 1 (by norm_num) (by norm_num) z hz)) (hnot 4 (by norm_num) (by norm_num) z hz))
      (hnot (20 / 3) (by norm_num) (by norm_num) z hz)
  have hminus_roots : ∀ z ∈ criticalAnnulus 2 4,
      ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0 := fun z hz ↦ by
    simpa [hfac_minus, Complex.ofRealHom] using mul_ne_zero (mul_ne_zero (mul_ne_zero hc0
      (hnot (5 / 3) (by norm_num) (by norm_num) z hz)) (hnot 2 (by norm_num) (by norm_num) z hz))
      (hnot 8 (by norm_num) (by norm_num) z hz)
  have hcpx_mz : HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b 4 :=
    (hasMZProperty_of_diffOp_eq 4 fun f h ↦ by rw [hcpx_eq f h, symmGeoDiffOp_eq_diffOp]).mpr
      ((symmGeoDiffOp_hasMZProperty_iff (n := 4) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom)).mpr
        ⟨by rwa [symmPlusPoly_def, ← Polynomial.map_add, ← symmPlusPolyReal_def],
         by rwa [symmMinusPoly_def, ← Polynomial.map_sub, ← symmMinusPolyReal_def]⟩)
  exact ⟨hb_inj, riemann_isRealDifferenceOfOrder hb_inj, hw, hdiff_eq, hfac_plus, hfac_minus,
    hplus_roots, hminus_roots, hcpx_mz.hasRealMZProperty, hcpx_mz⟩

end Example56

/-! ### 4. Failure of Shifted Forward Difference `{0, 1, 2, 3}` (Example 5.7) -/

section Example57

private lemma mul_re_ofReal (z : ℂ) (r : ℝ) : (z * r).re = z.re * r := by simp [Complex.mul_re]
private lemma mul_im_ofReal (z : ℂ) (r : ℝ) : (z * r).im = z.im * r := by simp [Complex.mul_im]
private lemma re_im_ofReal_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp

private noncomputable def shiftZ0 : ℂ := ((2.86925 : ℝ) : ℂ) + ((15.21103 : ℝ) : ℂ) * Complex.I
private noncomputable def shiftMapT (z : ℂ) : ℂ :=
  ((Real.log 3 : ℂ) + Complex.log (1 - Complex.exp (z * (Real.log 2 : ℂ))) +
    ((5 * Real.pi : ℝ) : ℂ) * Complex.I) / (Real.log 3 : ℂ)

private lemma shiftBall_bounds {z : ℂ} (hz : z ∈ Metric.closedBall shiftZ0 (0.02 : ℝ)) :
    2.8 < z.re ∧ z.re ≤ 3 ∧ 1 < (1 - Complex.exp (z * (Real.log 2 : ℂ))).re ∧
      1 - Complex.exp (z * (Real.log 2 : ℂ)) ∈ Complex.slitPlane ∧
      ‖Complex.exp (z * (Real.log 2 : ℂ))‖ < ‖1 - Complex.exp (z * (Real.log 2 : ℂ))‖ := by
  have hd : ‖z - shiftZ0‖ ≤ 0.02 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hre := abs_le.mp (by simpa [shiftZ0] using
    (Complex.abs_re_le_norm (z - shiftZ0)).trans hd : |z.re - 2.86925| ≤ 0.02)
  have him := abs_le.mp (by simpa [shiftZ0] using
    (Complex.abs_im_le_norm (z - shiftZ0)).trans hd : |z.im - 15.21103| ≤ 0.02)
  have hlog2_lo := Real.log_two_gt_d9; have hlog2_hi := Real.log_two_lt_d9
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  set w := Complex.exp (z * (Real.log 2 : ℂ))
  have hexp_re : w.re < 0 := by
    rw [Complex.exp_re, mul_re_ofReal, mul_im_ofReal, show z.im * Real.log 2 =
      (z.im * Real.log 2 - 3 * Real.pi) + Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith⟩))
  have hnorm_lt : ‖w‖ < ‖1 - w‖ := by
    have hsq : ‖w‖ ^ 2 < ‖1 - w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg w, norm_nonneg (1 - w)]
  exact ⟨by linarith, by linarith, by simp only [Complex.sub_re, Complex.one_re]; linarith,
    Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith), hnorm_lt⟩

private lemma shiftMapT_lipschitz :
    LipschitzOnWith (2 / 3 : ℝ≥0) shiftMapT (Metric.closedBall shiftZ0 (0.02 : ℝ)) := by
  refine (convex_closedBall shiftZ0 0.02).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun z ↦ -((Real.log 2 : ℂ) * Complex.exp (z * (Real.log 2 : ℂ))) /
      ((1 - Complex.exp (z * (Real.log 2 : ℂ))) * (Real.log 3 : ℂ)))
    (fun z hz ↦ ?_) fun z hz ↦ ?_
  · have hexp : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (w * (Real.log 2 : ℂ)))
        (-((Real.log 2 : ℂ) * Complex.exp (z * (Real.log 2 : ℂ)))) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).mul_const (Real.log 2 : ℂ)).cexp.const_sub 1
    exact (((hexp.clog (shiftBall_bounds hz).2.2.2.1).const_add (Real.log 3 : ℂ)).add_const
      (((5 * Real.pi : ℝ) : ℂ) * Complex.I) |>.div_const _).hasDerivWithinAt.congr_deriv
      (div_div _ _ _)
  · have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hratio : Real.log 2 / Real.log 3 ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hlog3 (by norm_num)]; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat,
      norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog2.le, Real.norm_of_nonneg hlog3.le, show (Real.log 2 *
        ‖Complex.exp _‖) / (‖1 - Complex.exp _‖ * Real.log 3) = (Real.log 2 / Real.log 3) *
        (‖Complex.exp (z * (Real.log 2 : ℂ))‖ / ‖1 - Complex.exp (z * (Real.log 2 : ℂ))‖) by ring]
    exact (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (shiftBall_bounds hz).2.2.2.2.le
      (norm_nonneg _)) (by positivity)).trans (by simpa using hratio)

private noncomputable def s8 (z : ℂ) : ℂ := ∑ m ∈ Finset.range 8, z ^ m / (m ! : ℂ)
private def qMul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def qS8Step (z w : ℚ × ℚ) (k : ℕ) : ℚ × ℚ := let p := qMul z w; (1 + p.1 / k, p.2 / k)
private def qS8 (z : ℚ × ℚ) : ℚ × ℚ := qS8Step z (qS8Step z (qS8Step z
  (qS8Step z (qS8Step z (qS8Step z (qS8Step z (1, 0) 7) 6) 5) 4) 3) 2) 1
private noncomputable def qPairC (p : ℚ × ℚ) : ℂ := ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I

private lemma qPairC_step (z w : ℚ × ℚ) (k : ℕ) :
    1 + qPairC z * qPairC w / ((k : ℕ) : ℂ) = qPairC (qS8Step z w k) := by
  apply Complex.ext <;> simp [qPairC, qS8Step, qMul, Complex.mul_re, Complex.mul_im]

private lemma qPairC_s8 (z : ℚ × ℚ) : s8 (qPairC z) = qPairC (qS8 z) := by
  rw [show s8 (qPairC z) = 1 + qPairC z * (1 + qPairC z * (1 + qPairC z * (1 + qPairC z * (1 +
      qPairC z * (1 + qPairC z * (1 + qPairC z * qPairC (1, 0) / ((7 : ℕ) : ℂ)) / ((6 : ℕ) : ℂ)) /
        ((5 : ℕ) : ℂ)) / ((4 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ) by
    simp only [s8, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, qPairC]
    norm_num; ring]
  simp only [qS8, qPairC_step]

private lemma norm_exp_sub_s8_le {x y : ℂ} (hx : ‖x‖ ≤ 1.2) (hy : ‖y‖ ≤ 1.2) :
    ‖Complex.exp x - s8 y‖ ≤ 1 / 4000 + 4 * ‖x - y‖ := by
  have hexp' : ‖Complex.exp y - s8 y‖ ≤ 1 / 4000 := by
    refine (Complex.exp_bound' (x := y) (n := 8)
      ((div_le_div_of_nonneg_right hy (by norm_num)).trans (by norm_num))).trans ?_
    rw [show ((8 : ℕ)! : ℝ) = 40320 by rw [show (8 : ℕ)! = 40320 by decide]; norm_num]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hy 8) (by norm_num)) (by norm_num)).trans (by norm_num)
  have hexp_diff : ‖Complex.exp x - Complex.exp y‖ ≤ 4 * ‖x - y‖ := by
    have h15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have hp : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5 : ℝ) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.add_one_le_exp (-(1 / 5 : ℝ)), Real.exp_pos (1 / 5 : ℝ)]
    have hexp_12 : Real.exp (1.2 : ℝ) ≤ 4 := by
      rw [show (1.2 : ℝ) = (6 : ℕ) * (1 / 5 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h15 6).trans (by norm_num)
    refine (convex_closedBall (0 : ℂ) 1.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Complex.hasDerivAt_exp z).hasDerivWithinAt) (fun z hz ↦ ?_)
      (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr ((le_abs_self z.re).trans
      ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz)))).trans hexp_12
  rw [show Complex.exp x - s8 y = (Complex.exp x - Complex.exp y) + (Complex.exp y - s8 y) by ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma qPairC_norm_le {p : ℚ × ℚ} (B : ℚ) (hB : 0 ≤ B)
    (hsq : p.1 ^ 2 + p.2 ^ 2 ≤ B ^ 2) : ‖qPairC p‖ ≤ (B : ℝ) := by
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hsq' : ‖qPairC p‖ ^ 2 ≤ (B : ℝ) ^ 2 := by
    dsimp only [qPairC]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
      (re_im_ofReal_add_mul_I _ _).1, (re_im_ofReal_add_mul_I _ _).2]
    exact_mod_cast hsq
  nlinarith [norm_nonneg (qPairC p)]

private lemma s8_approx_sq_diff :
    let a0 : ℂ := qPairC (1243 / 1250, 11187 / 20000)
    let b0 : ℂ := qPairC (2567 / 2500, 10031 / 20000)
    ‖a0‖ ≤ 1.15 ∧ ‖b0‖ ≤ 1.15 ∧ ‖s8 a0‖ ≤ 2.85 ∧ ‖s8 b0‖ ≤ 2.85 ∧
      ‖1 + s8 a0 ^ 2 - s8 b0 ^ 2‖ ≤ 1 / 2000 := by
  intro a0 b0
  let aq : ℚ × ℚ := (1243 / 1250, 11187 / 20000); let bq : ℚ × ℚ := (2567 / 2500, 10031 / 20000)
  let sa := qMul (qS8 aq) (qS8 aq); let sb := qMul (qS8 bq) (qS8 bq)
  refine ⟨(qPairC_norm_le (23 / 20) (by norm_num) (by norm_num)).trans_eq (by norm_num),
    (qPairC_norm_le (23 / 20) (by norm_num) (by norm_num)).trans_eq (by norm_num),
    ((qPairC_s8 aq).symm ▸ qPairC_norm_le (57 / 20) (by norm_num)
      (by simp only [aq, qS8, qS8Step, qMul]; norm_num)).trans_eq (by norm_num),
    ((qPairC_s8 bq).symm ▸ qPairC_norm_le (57 / 20) (by norm_num)
      (by simp only [bq, qS8, qS8Step, qMul]; norm_num)).trans_eq (by norm_num), ?_⟩
  rw [show 1 + s8 a0 ^ 2 - s8 b0 ^ 2 = qPairC (1 + sa.1 - sb.1, sa.2 - sb.2) by
    change 1 + s8 (qPairC aq) ^ 2 - s8 (qPairC bq) ^ 2 = _; rw [qPairC_s8, qPairC_s8]
    apply Complex.ext <;> simp [sa, sb, qPairC, qMul, sq, Complex.mul_re, Complex.mul_im]]
  exact (qPairC_norm_le (1 / 2000) (by norm_num)
    (by simp only [sa, sb, aq, bq, qS8, qS8Step, qMul]; norm_num)).trans_eq (by norm_num)

private lemma shiftMapT_z0_dist : ‖shiftMapT shiftZ0 - shiftZ0‖ ≤ 0.005 := by
  let z2 : ℂ := shiftZ0 * (Real.log 2 : ℂ); let u0 : ℂ := 1 - Complex.exp z2
  let w0 : ℂ :=
    shiftZ0 * (Real.log 3 : ℂ) - (Real.log 3 : ℂ) - ((5 * Real.pi : ℝ) : ℂ) * Complex.I
  have hw0_eq : w0 = (((2.86925 - 1) * Real.log 3 : ℝ) : ℂ) +
      ((15.21103 * Real.log 3 - 5 * Real.pi : ℝ) : ℂ) * Complex.I := by
    dsimp only [w0, shiftZ0]; push_cast; ring
  have hw0_re : w0.re = (2.86925 - 1) * Real.log 3 := hw0_eq ▸ (re_im_ofReal_add_mul_I _ _).1
  have hw0_im : w0.im = 15.21103 * Real.log 3 - 5 * Real.pi :=
    hw0_eq ▸ (re_im_ofReal_add_mul_I _ _).2
  have hlog3_lo := Real.log_three_gt_d9; have hlog3_hi := Real.log_three_lt_d9
  have hlog2_lo := Real.log_two_gt_d9; have hlog2_hi := Real.log_two_lt_d9
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  have hexpw0_re : 1 ≤ (Complex.exp w0).re := by
    have h1 : 3 ≤ Real.exp w0.re := by
      linarith [Real.add_one_le_exp w0.re, show (2 : ℝ) ≤ w0.re by rw [hw0_re]; nlinarith]
    have h2 : 1 / 2 ≤ Real.cos w0.im := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by rw [hw0_im]; nlinarith)
        (by linarith only [Real.pi_pos]) (by rw [hw0_im]; nlinarith)
    rw [Complex.exp_re]; nlinarith
  have hlog_exp_w0 : Complex.log (Complex.exp w0) = w0 :=
    Complex.log_exp (by rw [hw0_im]; nlinarith) (by rw [hw0_im]; nlinarith)
  have hu_re : 1 ≤ u0.re := (shiftBall_bounds (Metric.mem_closedBall_self (by norm_num))).2.2.1.le
  have hS_conv : Convex ℝ ({z : ℂ | 1 ≤ z.re} : Set ℂ) := fun _ hx _ hy _ _ _ _ _ ↦ by
    change 1 ≤ _ + _; simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; change 1 ≤ _ at hx; change 1 ≤ _ at hy; nlinarith
  have hlog_diff : ‖Complex.log u0 - Complex.log (Complex.exp w0)‖ ≤ ‖u0 - Complex.exp w0‖ := by
    refine (hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.log)
      (f' := fun z : ℂ ↦ z⁻¹) (C := 1) (fun z hz ↦ ?_) (fun z hz ↦ ?_) hexpw0_re hu_re).trans_eq
      (one_mul _)
    · exact (Complex.hasDerivAt_log (Or.inl (by change 1 ≤ z.re at hz; linarith))).hasDerivWithinAt
    · change 1 ≤ z.re at hz; rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  let a : ℂ := (z2 - ((3 * Real.pi : ℝ) : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)
  let b : ℂ := w0 * ((1 / 2 : ℝ) : ℂ)
  have hexp_a_sq : Complex.exp z2 = -(Complex.exp a ^ 2) := by
    rw [show z2 = (a + a) + (Real.pi * Complex.I + 2 * Real.pi * Complex.I) by
      dsimp [a, z2]; push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]; ring
  have hexp_b_sq : Complex.exp w0 = Complex.exp b ^ 2 := by
    rw [show w0 = b + b by dsimp [b]; push_cast; ring, Complex.exp_add, sq]
  let a0 : ℂ := qPairC (1243 / 1250, 11187 / 20000)
  let b0 : ℂ := qPairC (2567 / 2500, 10031 / 20000)
  have hbox : ∀ {u : ℂ} {rx ry : ℝ} (x y : ℚ) (e₁ e₂ : ℝ),
      u = (rx : ℂ) + (ry : ℂ) * Complex.I → -e₁ ≤ rx - x → rx - x ≤ e₁ →
      -e₂ ≤ ry - y → ry - y ≤ e₂ → ‖u - qPairC (x, y)‖ ≤ e₁ + e₂ := by
    intro u rx ry x y e₁ e₂ hu h1 h2 h3 h4
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hu, Complex.sub_re, Complex.sub_im, (re_im_ofReal_add_mul_I _ _).1,
      (re_im_ofReal_add_mul_I _ _).2, qPairC, (re_im_ofReal_add_mul_I _ _).1,
      (re_im_ofReal_add_mul_I _ _).2]
    linarith [abs_le.mpr ⟨h1, h2⟩, abs_le.mpr ⟨h3, h4⟩]
  have ha_dist : ‖a - a0‖ ≤ 1 / 40000 := (hbox (1243 / 1250) (11187 / 20000) (1 / 80000) (1 / 80000)
    (show a = ((2.86925 * Real.log 2 / 2 : ℝ) : ℂ) + (((15.21103 * Real.log 2 - 3 * Real.pi) /
      2 : ℝ) : ℂ) * Complex.I by dsimp only [a, z2, shiftZ0]; push_cast; ring)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).trans (by norm_num)
  have hb_dist : ‖b - b0‖ ≤ 1 / 25000 := (hbox (2567 / 2500) (10031 / 20000) (1 / 80000) (1 / 40000)
    (show b = (((2.86925 - 1) * Real.log 3 / 2 : ℝ) : ℂ) + (((15.21103 * Real.log 3 - 5 *
      Real.pi) / 2 : ℝ) : ℂ) * Complex.I by dsimp only [b, w0, shiftZ0]; push_cast; ring)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).trans (by norm_num)
  obtain ⟨ha0_norm, hb0_norm, hs8_a0_norm, hs8_b0_norm, _⟩ := s8_approx_sq_diff
  have hsq_err : ∀ {u u0 : ℂ} {e : ℝ}, ‖u - u0‖ ≤ e → ‖u0‖ ≤ 1.15 → e ≤ 0.05 → ‖s8 u0‖ ≤ 2.85 →
      ‖Complex.exp u ^ 2 - s8 u0 ^ 2‖ ≤ (1 / 4000 + 4 * e) * (5.7 + (1 / 4000 + 4 * e)) := by
    intro u u0 e huu hu0 he hs
    have herr : ‖Complex.exp u - s8 u0‖ ≤ 1 / 4000 + 4 * e := (norm_exp_sub_s8_le
      ((show ‖u‖ = ‖(u - u0) + u0‖ by ring_nf) ▸ (norm_add_le _ _).trans
        (by linarith only [huu, hu0, he])) (by linarith only [hu0])).trans (by linarith only [huu])
    have hu : ‖Complex.exp u‖ ≤ 2.85 + (1 / 4000 + 4 * e) := (show ‖Complex.exp u‖ =
      ‖(Complex.exp u - s8 u0) + s8 u0‖ by ring_nf) ▸ (norm_add_le _ _).trans
      (by linarith only [herr, hs])
    rw [show Complex.exp u ^ 2 - s8 u0 ^ 2 = (Complex.exp u - s8 u0) * (Complex.exp u + s8 u0) by
      ring, norm_mul]
    exact mul_le_mul herr ((norm_add_le _ _).trans (by linarith only [hu, hs]))
      (norm_nonneg _) ((norm_nonneg _).trans herr)
  have hdiff_val : ‖u0 - Complex.exp w0‖ ≤ 0.005 := by
    rw [show u0 - Complex.exp w0 = (Complex.exp a ^ 2 - s8 a0 ^ 2) -
      (Complex.exp b ^ 2 - s8 b0 ^ 2) + (1 + s8 a0 ^ 2 - s8 b0 ^ 2) by
        dsimp only [u0]; rw [hexp_a_sq, hexp_b_sq]; ring]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans <|
      (add_le_add (add_le_add (hsq_err ha_dist ha0_norm (by norm_num) hs8_a0_norm)
        (hsq_err hb_dist hb0_norm (by norm_num) hs8_b0_norm)) ‹_›).trans (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hT_eq : shiftMapT shiftZ0 - shiftZ0 =
      (Complex.log u0 - Complex.log (Complex.exp w0)) / (Real.log 3 : ℂ) := by
    rw [hlog_exp_w0]; have h3 : (Real.log 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog3_pos.ne'
    dsimp only [shiftMapT, w0, u0, z2]; field_simp [h3]; ring
  rw [hT_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog3_pos.le]
  exact ((div_le_div_of_nonneg_right hlog_diff hlog3_pos.le).trans
    (div_le_div₀ (by norm_num) hdiff_val (by norm_num) (by linarith only [hlog3_lo]))).trans_eq
    (div_one _)

/-- The third-order Riemann difference with shifted forward nodes `{0, 1, 2, 3}` is a real
difference of order `3`, yet fails both the complex and real Marcinkiewicz-Zygmund properties of
order `3`. -/
theorem example_5_7 :
    let b : Fin 4 → ℝ := ![0, 1, 2, 3]
    Function.Injective b ∧ IsRealDifferenceOfOrder Finset.univ (riemannWeights b) b 3 ∧
      ¬ HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b 3 ∧
      ¬ HasRealMZProperty Finset.univ (riemannWeights b) b 3 := by
  intro b
  have hb_inj : Function.Injective b :=
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [b]).injective
  have hw : ∀ k : Fin 4, riemannWeights b k = ![-1 / 6, 1 / 2, -1 / 2, 1 / 6] k := fun k ↦ by
    fin_cases k <;> rw [riemannWeights_eq_inv_prod, Fin.prod_univ_four] <;> simp [b] <;> norm_num
  let s : Set ℂ := Metric.closedBall shiftZ0 (0.02 : ℝ)
  have hs_maps : Set.MapsTo shiftMapT s s := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle _ (shiftMapT shiftZ0) shiftZ0).trans <| (add_le_add
      ((shiftMapT_lipschitz.dist_le_mul z hz shiftZ0
        (Metric.mem_closedBall_self (by norm_num))).trans
        (mul_le_mul_of_nonneg_left hz (by norm_num)))
      ((dist_eq_norm _ _).trans_le shiftMapT_z0_dist)).trans (by norm_num)
  have hContr : ContractingWith (2 / 3 : ℝ≥0) (hs_maps.restrict shiftMapT s s) :=
    ⟨by norm_num, fun x y ↦ shiftMapT_lipschitz x.2 y.2⟩
  have : Nonempty s := ⟨⟨shiftZ0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  have : CompleteSpace s :=
    (Metric.isClosed_closedBall (x := shiftZ0) (ε := (0.02 : ℝ))).isComplete.completeSpace_coe
  let zSub : s := ContractingWith.fixedPoint (hs_maps.restrict shiftMapT s s) hContr
  let z : ℂ := zSub.1; have hz_bounds := shiftBall_bounds zSub.2
  have hz_fix : shiftMapT z = z := Subtype.ext_iff.mp hContr.fixedPoint_isFixedPt
  have hz_eq :
      Complex.exp (z * (Real.log 3 : ℂ)) - 3 * Complex.exp (z * (Real.log 2 : ℂ)) + 3 = 0 := by
    have h1 := congrArg (· * (Real.log 3 : ℂ)) hz_fix; dsimp only [shiftMapT] at h1
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne')] at h1
    have h5pi : Complex.exp (((5 * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [show ((5 * Real.pi : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + 2 * Real.pi * Complex.I
        + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_add,
        Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]; norm_num
    have hexp := congrArg Complex.exp h1.symm
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num),
      Complex.exp_log (Complex.slitPlane_ne_zero hz_bounds.2.2.2.1), h5pi] at hexp
    change Complex.exp (z * (Real.log 3 : ℂ)) =
      3 * (1 - Complex.exp (z * (Real.log 2 : ℂ))) * -1 at hexp; linear_combination hexp
  let fC : ℝ → ℂ := fun h ↦ if h = 0 then 0 else Complex.exp (z * (Real.log |h| : ℂ))
  have hfC_norm : ∀ h : ℝ, h ≠ 0 → ‖fC h‖ = |h| ^ z.re := fun h hh ↦ by
    simp only [fC, hh, ↓reduceIte, Complex.norm_exp, mul_re_ofReal, mul_comm z.re,
      Real.rpow_def_of_pos (abs_pos.mpr hh)]
  have hfC_o2 : fC =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ 2 := by
    rw [isLittleO_nhdsWithin_ne_pow_iff_tendsto]
    have hcomp := (Real.continuousAt_rpow_const 0 (z.re - 2)
      (Or.inr (by linarith [hz_bounds.1]))).tendsto.comp (by simpa only [abs_zero] using
        ((continuous_abs : Continuous (abs : ℝ → ℝ)).continuousWithinAt
          (s := ({0}ᶜ : Set ℝ)) (x := 0)).tendsto)
    rw [Real.zero_rpow (by linarith [hz_bounds.1])] at hcomp
    refine hcomp.congr' (Eventually.mono self_mem_nhdsWithin fun h (hh : h ≠ 0) ↦ ?_)
    dsimp only; rw [hfC_norm h hh, ← Real.rpow_natCast |h| 2, ← Real.rpow_sub (abs_pos.mpr hh)]
    norm_num
  have hfC_no3 : ¬ (fC =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ 3) := fun h3 ↦ by
    rw [isLittleO_nhdsWithin_ne_pow_iff_tendsto] at h3
    let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hseq : Tendsto u atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k ↦ ne_of_gt (by dsimp [u]; positivity)⟩
    have hge : ∀ k : ℕ, 1 ≤ ‖fC (u k)‖ / |u k| ^ 3 := fun k ↦ by
      have hk0 : 0 < u k := by dsimp [u]; positivity
      rw [hfC_norm _ hk0.ne', abs_of_pos hk0, ← Real.rpow_natCast (u k) 3, ← Real.rpow_sub hk0]
      simpa using Real.rpow_le_rpow_of_exponent_ge hk0 ((div_le_one
        (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith))
        (show z.re - 3 ≤ (0 : ℝ) by linarith [hz_bounds.2.1])
    linarith [ge_of_tendsto (h3.comp hseq) (Eventually.of_forall hge)]
  have hfC_ann : ∀ h : ℝ,
      diffOp Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b fC h = 0 := fun h ↦ by
    rw [diffOp_apply, Fin.sum_univ_four, hw 0, hw 1, hw 2, hw 3, show b 0 = 0 from rfl,
      show b 1 = 1 from rfl, show b 2 = 2 from rfl, show b 3 = 3 from rfl, zero_mul, one_mul]
    by_cases hh : h = 0
    · simp [hh, fC]
    · have hfC_mul : ∀ c : ℝ, 0 < c → fC (c * h) =
          Complex.exp (z * (Real.log c : ℂ)) * fC h := fun c hc ↦ by
        simp only [fC, mul_ne_zero hc.ne' hh, hh, ↓reduceIte]
        rw [abs_mul, abs_of_pos hc, Real.log_mul hc.ne' (abs_pos.mpr hh).ne', Complex.ofReal_add,
          mul_add, Complex.exp_add]
      rw [show fC 0 = 0 by simp [fC], hfC_mul 2 (by norm_num), hfC_mul 3 (by norm_num)]; push_cast
      rw [show (-1 / 6 : ℂ) * 0 + 1 / 2 * fC h + (-1 / 2) * (Complex.exp _ * fC h) + 1 / 6 *
        (Complex.exp _ * fC h) = (1 / 6 : ℂ) * (Complex.exp (z * (Real.log 3 : ℂ)) - 3 *
          Complex.exp (z * (Real.log 2 : ℂ)) + 3) * fC h by ring, hz_eq, mul_zero, zero_mul]
  have hnot_cpx : ¬ HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b 3 := fun hmz ↦
    hfC_no3 ((hasMZProperty_iff _ _ _ _).mp hmz fC hfC_o2 (by
      rw [show diffOp Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b fC = 0 from funext hfC_ann]
      exact isLittleO_zero _ _))
  have hnot_real : ¬ HasRealMZProperty Finset.univ (riemannWeights b) b 3 := fun hmz ↦ by
    have hparts := (isLittleO_nhdsWithin_ne_complex_iff fC 2).mp hfC_o2
    have hre : ∀ h, realDiffOp Finset.univ (riemannWeights b) b (fun t ↦ (fC t).re) h = 0 :=
      fun h ↦ by
        simpa only [diffOp_apply, realDiffOp_apply, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using
          congrArg Complex.re (hfC_ann h)
    have him : ∀ h, realDiffOp Finset.univ (riemannWeights b) b (fun t ↦ (fC t).im) h = 0 :=
      fun h ↦ by
        simpa only [diffOp_apply, realDiffOp_apply, Complex.im_sum, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] using
          congrArg Complex.im (hfC_ann h)
    exact hfC_no3 ((isLittleO_nhdsWithin_ne_complex_iff fC 3).mpr
      ⟨(hasRealMZProperty_iff _ _ _ _).mp hmz _ hparts.1 ((isLittleO_zero _ (𝓝[≠] 0)).congr_left
          fun h ↦ (hre h).symm),
        (hasRealMZProperty_iff _ _ _ _).mp hmz _ hparts.2 ((isLittleO_zero _ (𝓝[≠] 0)).congr_left
          fun h ↦ (him h).symm)⟩)
  exact ⟨hb_inj, riemann_isRealDifferenceOfOrder hb_inj, hnot_cpx, hnot_real⟩

end Example57

end Papers.arxiv_2507_11463
