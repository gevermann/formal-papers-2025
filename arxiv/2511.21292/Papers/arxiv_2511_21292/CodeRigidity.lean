module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_21292.CodePlaceX

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Lemmas

/-!
# Evaluation Uniqueness and Conformal Rigidity for Abdón–Torres Codes

Establishes Lemma 5.7 (`\label{lem:comparison}`, items `\label{item:unique}` and
`\label{item:conform}`) of `arXiv:2511.21292v1` under standard Lean axioms:

1. **Fiber-evaluation uniqueness (`eq_of_eval_add_eq_on_fibers`)**: If `a₁, a₂ : k` and
   `p₁, p₂ : k[X]` of degree `≤ 3` satisfy `a₁ * b₀ + p₁.eval a₀ = a₂ * b₀ + p₂.eval a₀` on all
   affine curve points `(a₀, b₀)` above a subset `J : Finset k` of size `≥ 4`, then `a₁ = a₂` and
   `p₁ = p₂` (generalizing the paper's stated hypothesis `deg pᵢ < 3` to `natDegree ≤ 3`).
2. **Conformal polynomial rigidity (`conform_rigidity_of_eval_abdonTorresPoly`)**: If `c ≠ 0`,
   `a, b : k`, and `s : k[X]` with `s.natDegree ≤ 3` satisfy `h(c * b₀ + s.eval a₀) = (a * a₀ + b) ^
   (2^n + 1)` on every affine point `(a₀, b₀)` of the Abdón–Torres curve over `𝔽_{(2^n)^2}`, then
   `c = 1`, `a ^ (2^n + 1) = 1`, and `s = C e + C (a * b^(2^n)) * X + C ((a * b^(2^n))^2) * X^2`
   for some `e : k` with `h(e) = b ^ (2^n + 1)` (strengthening the paper's lemma by omitting the
   redundant `a ≠ 0` hypothesis and also recording `a ^ (2^n + 1) = 1`).

## Main declarations

- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.eq_of_eval_add_eq_on_fibers`:
  Lemma `\label{lem:comparison}`(1).
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.conform_rigidity_of_eval_abdonTorresPoly`:
  Lemma `\label{lem:comparison}`(2), also recording `a ^ (2^n + 1) = 1`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5, Lemma `\label{lem:comparison}` (`L1086–1116`).

## Formalization Notes

- Lemma `\label{lem:comparison}`(1) (`L1088`): states `deg p₁, deg p₂ < 3`, whereas the proof
  (`L1108–1110`) and its application in Theorem `\label{thm:5.8}` (`L1174, L1198`) hold for
  `deg p₁, deg p₂ ≤ 3`. Our theorem assumes the strictly weaker `natDegree ≤ 3`.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

private abbrev conformIdx (n : ℕ) : Type :=
  Fin 5 ⊕ Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin (n - 1)

private def conformEmb {n : ℕ} (hn : 2 ≤ n) :
    conformIdx n → {p : ℕ × ℕ // p.2 < 2 ^ (n - 1) ∧
      p.1 * 2 ^ (n - 1) + p.2 * (2 ^ n + 1) ≤ 3 * (2 ^ (n - 1)) ^ 2}
  | Sum.inl 0 => ⟨(3 * 2 ^ (n - 1), 0), Nat.two_pow_pos _, by rw [zero_mul, add_zero]; ring_nf; rfl⟩
  | Sum.inl 1 => ⟨(2 ^ n + 1, 0), Nat.two_pow_pos _, by
      have h2n := two_pow_eq_two_mul_pred hn
      have hA2 := two_le_two_pow_pred hn
      rw [zero_mul, add_zero, h2n]; nlinarith⟩
  | Sum.inl 2 => ⟨(2 ^ n, 0), Nat.two_pow_pos _, by
      have h2n := two_pow_eq_two_mul_pred hn
      have hA2 := two_le_two_pow_pred hn
      rw [zero_mul, add_zero, h2n]; nlinarith⟩
  | Sum.inl 3 => ⟨(1, 0), Nat.two_pow_pos _, by
      have hA2 := two_le_two_pow_pred hn
      rw [zero_mul, add_zero, one_mul]; nlinarith⟩
  | Sum.inl 4 => ⟨(0, 0), Nat.two_pow_pos _, by simp⟩
  | Sum.inr (Sum.inl j) => ⟨(3 * 2 ^ j.1, 0), Nat.two_pow_pos _, by
      have hlt : 2 ^ j.1 ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by decide) (by have := j.2; omega)
      rw [zero_mul, add_zero]; dsimp only
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlt)) (by rw [sq, mul_assoc])⟩
  | Sum.inr (Sum.inr (Sum.inl j)) => ⟨(2 ^ (j.1 + 1), 0), Nat.two_pow_pos _, by
      have hlt : 2 ^ (j.1 + 1) ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by decide) (by have := j.2; omega)
      have hA2 := two_le_two_pow_pred hn
      rw [zero_mul, add_zero]; dsimp only; nlinarith⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => ⟨(0, 2 ^ j.1), Nat.pow_lt_pow_right (by decide) j.2, by
      have h2n := two_pow_eq_two_mul_pred hn
      have hA2 := two_le_two_pow_pred hn
      have hjle : 2 ^ j.1 ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by decide) (by have := j.2; omega)
      rw [zero_mul, zero_add, h2n]; dsimp only; nlinarith⟩

private lemma conformEmb_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (conformEmb hn) := by
  have hA2 : 2 ≤ 2 ^ (n - 1) := two_le_two_pow_pred hn
  have h4 : 4 ≤ 2 ^ n := two_pow_ge_four hn
  have h2n := two_pow_eq_two_mul_pred hn
  have hj_lt : ∀ j : Fin (n - 1), 2 ^ (j.1 + 1) < 2 ^ n := fun j ↦
    Nat.pow_lt_pow_right (by decide) (by have := j.2; omega)
  have hj_gt1 : ∀ j : Fin (n - 1), 1 < 2 ^ (j.1 + 1) := fun j ↦
    Nat.one_lt_two_pow (by omega)
  have hj_three_lt : ∀ j : Fin (n - 1), 3 * 2 ^ j.1 < 3 * 2 ^ (n - 1) := fun j ↦
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) j.2) (by decide)
  have hj_three_ge : ∀ j : Fin (n - 1), 3 ≤ 3 * 2 ^ j.1 := fun j ↦
    by have := Nat.two_pow_pos j.1; omega
  have hpow_ne_three_mul : ∀ m k : ℕ, 2 ^ m ≠ 3 * 2 ^ k := fun m k heq ↦ by
    have hdvd : 3 ∣ 2 ^ m := heq ▸ dvd_mul_right 3 _
    have hcop : Nat.Coprime 3 (2 ^ m) := Nat.Coprime.pow_right m (by decide)
    exact absurd (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd)))
      (by decide)
  have hthree_ne_succ : ∀ k : ℕ, 3 * 2 ^ k ≠ 2 ^ n + 1 := fun k heq ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · omega
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
      have hmul : 3 * 2 ^ (r + 1) = 2 * (3 * 2 ^ r) := by rw [pow_succ]; ring
      rw [h2n, hmul] at heq
      omega
  intro u v heq
  have hp := congrArg Subtype.val heq
  rcases u with i | (j | (j | j)) <;> rcases v with i' | (j' | (j' | j'))
  · fin_cases i <;> fin_cases i' <;> simp [conformEmb] at hp ⊢ <;> omega
  · have := hj_three_lt j'; have := hj_three_ge j'
    have := hpow_ne_three_mul n j'.1; have := hpow_ne_three_mul 0 j'.1
    have := hthree_ne_succ j'.1
    fin_cases i <;> simp [conformEmb] at hp <;> omega
  · have := hj_lt j'; have := hj_gt1 j'; have := hpow_ne_three_mul (j'.1 + 1) (n - 1)
    fin_cases i <;> simp [conformEmb] at hp <;> omega
  · have := Nat.two_pow_pos j'.1
    fin_cases i <;> simp [conformEmb] at hp; omega
  · have := hj_three_lt j; have := hj_three_ge j
    have := hpow_ne_three_mul n j.1; have := hpow_ne_three_mul 0 j.1
    have := hthree_ne_succ j.1
    fin_cases i' <;> simp [conformEmb] at hp <;> omega
  · simp only [conformEmb, Prod.mk.injEq, and_true] at hp
    exact congrArg (Sum.inr ∘ Sum.inl)
      (Fin.ext (Nat.pow_right_injective le_rfl (mul_left_cancel₀ (by decide) hp)))
  · exact absurd (hpow_ne_three_mul (j'.1 + 1) j.1) (by simpa [conformEmb] using hp.symm)
  · simp [conformEmb] at hp
  · have := hj_lt j; have := hj_gt1 j; have := hpow_ne_three_mul (j.1 + 1) (n - 1)
    fin_cases i' <;> simp [conformEmb] at hp <;> omega
  · exact absurd (hpow_ne_three_mul (j.1 + 1) j'.1) (by simpa [conformEmb] using hp)
  · simp only [conformEmb, Prod.mk.injEq, and_true] at hp
    exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
      (Fin.ext (Nat.succ.inj (Nat.pow_right_injective le_rfl hp)))
  · simp [conformEmb] at hp
  · fin_cases i' <;> simp [conformEmb] at hp
  · simp [conformEmb] at hp
  · simp [conformEmb] at hp
  · simp only [conformEmb, Prod.mk.injEq, true_and] at hp
    exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
      (Fin.ext (Nat.pow_right_injective le_rfl hp))

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

section Helpers

omit h in
private lemma coe_sum_integers {ι : Type*} (Q : Place k F) (s : Finset ι) (f : ι → Q.integers) :
    ((∑ i ∈ s, f i : Q.integers) : F) = ∑ i ∈ s, (f i : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih

private lemma riemannRochSpace_pow_mem {m r : ℕ} {z : F}
    (hz : z ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) :
    z ^ r ∈ riemannRochSpace (((r * m : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  induction r with
  | zero =>
      simp only [pow_zero, zero_mul, Nat.cast_zero, zero_smul]
      exact one_mem_riemannRochSpace_iff.mpr le_rfl
  | succ r ih =>
      rw [pow_succ, Nat.succ_mul]
      exact h.riemannRochSpace_mul_mem ih hz

private lemma riemannRochSpace_smul_mem {m : ℕ} (c : k) {z : F}
    (hz : z ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) :
    algebraMap k F c * z ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ c hz

private lemma aeval_mem_riemannRochSpace {D : ℕ} {p : k[X]} (hp : p.natDegree ≤ D) :
    Polynomial.aeval x p ∈
      riemannRochSpace (((D * 2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hx0 : x ∈ riemannRochSpace
      (((2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    simpa using h.x_sub_C_mem_rr 0
  refine Submodule.smul_mem _ (p.coeff i)
    (h.riemannRochSpace_zsmul_mono ?_ (h.riemannRochSpace_pow_mem hx0))
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private lemma eq_zero_of_mem_rr_of_card_zeros_gt {m : ℕ} {w : F}
    (hw : w ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace))
    {S : Finset (Place k F)} (hcard : m < S.card)
    (hS : ∀ Q ∈ S, Q.degree = 1 ∧ Q ≠ h.inftyPlace ∧ Q.valuation w < 1) : w = 0 := by
  classical
  by_contra hw0
  set u : Fˣ := Units.mk0 w hw0
  set D : Divisor k F :=
    Divisor.principal h.isFunctionField u + (m : ℤ) • WeilDivisor.ofPoint h.inftyPlace
  have hle : ∑ Q ∈ S, WeilDivisor.ofPoint Q ≤ D := by
    rw [WeilDivisor.le_iff]; intro R
    change (∑ Q ∈ S, WeilDivisor.ofPoint Q) R ≤ D.coeff R
    rw [Finsupp.finsetSum_apply]
    change (∑ Q ∈ S, (WeilDivisor.ofPoint Q).coeff R) ≤ D.coeff R
    by_cases hRS : R ∈ S
    · rw [Finset.sum_eq_single R (fun Q _ hQR ↦ WeilDivisor.coeff_ofPoint_of_ne hQR.symm)
          (fun hn ↦ absurd hRS hn), WeilDivisor.coeff_ofPoint_self R]
      rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (hS R hRS).2.1, mul_zero, add_zero]
      exact (R.valuation_lt_one_iff_ord_pos hw0).mp (hS R hRS).2.2
    · rw [Finset.sum_eq_zero fun Q hQ ↦ show (WeilDivisor.ofPoint Q).coeff R = 0 from
        WeilDivisor.coeff_ofPoint_of_ne fun heq ↦ hRS (heq.symm ▸ hQ)]
      exact WeilDivisor.coeff_nonneg ((mem_riemannRochSpace_units_iff h.isFunctionField).mp hw) R
  have hdeg_nn : 0 ≤ Divisor.degree (D - ∑ Q ∈ S, WeilDivisor.ofPoint Q) :=
    Divisor.degree_nonneg (sub_nonneg.mpr hle)
  have hdeg_D : Divisor.degree D = (m : ℤ) := by
    rw [Divisor.degree_add, Divisor.degree_principal, zero_add, Divisor.degree_zsmul,
      Divisor.degree_ofPoint, h.degree_inftyPlace, Nat.cast_one, mul_one]
  have hdeg_S : Divisor.degree (∑ Q ∈ S, WeilDivisor.ofPoint Q) = (S.card : ℤ) := by
    rw [map_sum, Finset.sum_congr rfl fun Q hQ ↦ by
        rw [Divisor.degree_ofPoint, (hS Q hQ).1, Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Divisor.degree_sub, hdeg_D, hdeg_S] at hdeg_nn
  omega

private noncomputable def affinePlaceFinset [Finite k] (J : Finset k) : Finset (Place k F) :=
  by
    classical
    exact J.biUnion fun a₀ ↦ (abdonTorresFiber k n (a₀ ^ (2 ^ n + 1))).attach.image
      fun b₀ ↦ h.affinePlace (mem_abdonTorresFiber.mp b₀.2)

private lemma mem_affinePlaceFinset [Finite k] {J : Finset k} {Q : Place k F} :
    Q ∈ h.affinePlaceFinset J ↔
      ∃ a₀ ∈ J, ∃ (b₀ : k) (hb₀ : (abdonTorresPoly k n).eval b₀ = a₀ ^ (2 ^ n + 1)),
        Q = h.affinePlace hb₀ := by
  classical
  simp only [affinePlaceFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    exact ⟨a₀, ha₀, b₀, mem_abdonTorresFiber.mp hb₀, rfl⟩
  · rintro ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    exact ⟨a₀, ha₀, b₀, mem_abdonTorresFiber.mpr hb₀, rfl⟩

private lemma card_affinePlaceFinset [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
    (J : Finset k) : (h.affinePlaceFinset J).card = J.card * 2 ^ (n - 1) := by
  classical
  have := h.char_two
  have hdisj : Set.PairwiseDisjoint (J : Set k) fun a₀ ↦
      (abdonTorresFiber k n (a₀ ^ (2 ^ n + 1))).attach.image fun b₀ ↦
        h.affinePlace (mem_abdonTorresFiber.mp b₀.2) := by
    intro a₀ _ a₀' _ haa'
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro Q hQ hQ'
    obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨b₀', -, heq⟩ := Finset.mem_image.mp hQ'
    exact haa' ((h.affinePlace_inj _ _).mp heq.symm).1
  rw [affinePlaceFinset, Finset.card_biUnion hdisj]
  have hterm : ∀ a₀ ∈ J,
      ((abdonTorresFiber k n (a₀ ^ (2 ^ n + 1))).attach.image fun b₀ ↦
        h.affinePlace (mem_abdonTorresFiber.mp b₀.2)).card = 2 ^ (n - 1) := fun a₀ _ ↦ by
    rw [Finset.card_image_of_injective _ fun b₁ b₂ heq ↦
        Subtype.ext ((h.affinePlace_inj _ _).mp heq).2,
      Finset.card_attach, card_abdonTorresFiber_pow h.one_le hk a₀]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

end Helpers

section ComparisonLemma

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

/-- **Lemma 5.7(1)**: If `a₁, a₂ : k` and polynomials `p₁, p₂ : k[X]` of
degree `≤ 3` satisfy `a₁ * b₀ + p₁.eval a₀ = a₂ * b₀ + p₂.eval a₀` on all affine points `(a₀, b₀)`
above a subset `J : Finset k` with `4 ≤ J.card`, then `a₁ = a₂` and `p₁ = p₂`. -/
theorem eq_of_eval_add_eq_on_fibers {a₁ a₂ : k} {p₁ p₂ : k[X]}
    (hp₁ : p₁.natDegree ≤ 3) (hp₂ : p₂.natDegree ≤ 3)
    {J : Finset k} (hJ : 4 ≤ J.card)
    (heval : ∀ a₀ ∈ J, ∀ b₀ : k,
      (abdonTorresPoly k n).eval b₀ = a₀ ^ (2 ^ n + 1) →
      a₁ * b₀ + p₁.eval a₀ = a₂ * b₀ + p₂.eval a₀) :
    a₁ = a₂ ∧ p₁ = p₂ := by
  classical
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hp_deg : (p₁ - p₂).natDegree ≤ 3 := (natDegree_sub_le p₁ p₂).trans (max_le hp₁ hp₂)
  set w : F := algebraMap k F (a₁ - a₂) * y + Polynomial.aeval x (p₁ - p₂)
  have hw_rr : w ∈ riemannRochSpace (((3 * A : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    have hy0 : y ∈ riemannRochSpace
        (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      simpa using h.y_sub_C_mem_rr 0
    have hy_le : 2 ^ n + 1 ≤ 3 * A := by rw [h2n]; omega
    exact add_mem
      (h.riemannRochSpace_smul_mem (a₁ - a₂) (h.riemannRochSpace_zsmul_mono hy_le hy0))
      (h.aeval_mem_riemannRochSpace hp_deg)
  have hS_lt : 3 * A < (h.affinePlaceFinset J).card := by
    rw [h.card_affinePlaceFinset hk J, show 2 ^ (n - 1) = A from rfl]; nlinarith
  have hw_zero : w = 0 := h.eq_zero_of_mem_rr_of_card_zeros_gt hw_rr hS_lt fun Q hQ ↦ by
    obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := (h.mem_affinePlaceFinset).mp hQ
    refine ⟨h.degree_affinePlace hk hb₀, h.affinePlace_ne_inftyPlace hb₀, ?_⟩
    set P := h.affinePlace hb₀
    have hw_int : w ∈ P.integers :=
      Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb₀), mul_zero])
        hw_rr
    have hxP := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb₀)
    have hyP := h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb₀)
    have hw_sub : (⟨w, hw_int⟩ : P.integers) =
        algebraMap k P.integers (a₁ - a₂) * ⟨y, hyP⟩ +
          ∑ i ∈ Finset.range 4, algebraMap k P.integers ((p₁ - p₂).coeff i) * ⟨x, hxP⟩ ^ i := by
      apply Subtype.ext
      change w = (algebraMap k P.integers (a₁ - a₂) : F) * y +
        ((∑ i ∈ Finset.range 4, algebraMap k P.integers ((p₁ - p₂).coeff i) * ⟨x, hxP⟩ ^ i :
          P.integers) : F)
      rw [P.coe_algebraMap_constants, coe_sum_integers,
        show w = algebraMap k F (a₁ - a₂) * y + Polynomial.aeval x (p₁ - p₂) from rfl,
        Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        change (p₁ - p₂).coeff i • x ^ i =
          (algebraMap k P.integers ((p₁ - p₂).coeff i) : F) * ((⟨x, hxP⟩ ^ i : P.integers) : F)
        rw [P.coe_algebraMap_constants, SubmonoidClass.coe_pow, Algebra.smul_def]
    have hev0 : P.evalAtRational (h.degree_affinePlace hk hb₀) ⟨w, hw_int⟩ = 0 := by
      rw [hw_sub, map_add, map_mul, Place.evalAtRational_algebraMap,
        h.evalAtRational_affinePlace_y hk hb₀, map_sum]
      have hsum_ev :
          (∑ i ∈ Finset.range 4, P.evalAtRational (h.degree_affinePlace hk hb₀)
            (algebraMap k P.integers ((p₁ - p₂).coeff i) * ⟨x, hxP⟩ ^ i)) =
          (p₁ - p₂).eval a₀ := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, map_pow, Place.evalAtRational_algebraMap,
            h.evalAtRational_affinePlace_x hk hb₀]
      rw [hsum_ev, eval_sub, sub_mul, ← add_sub_assoc, add_comm (a₁ * b₀ - a₂ * b₀),
        show p₁.eval a₀ + (a₁ * b₀ - a₂ * b₀) - p₂.eval a₀ =
          (a₁ * b₀ + p₁.eval a₀) - (a₂ * b₀ + p₂.eval a₀) by ring,
        heval a₀ ha₀ b₀ hb₀, sub_self]
    exact (P.evalAtRational_eq_zero_iff_valuation_lt_one
      (h.degree_affinePlace hk hb₀) ⟨w, hw_int⟩).mp hev0
  have hw_expand :
      algebraMap k F (a₁ - a₂) * y +
        ∑ i ∈ Finset.range 4, algebraMap k F ((p₁ - p₂).coeff i) * x ^ i = 0 := by
    have h0 := hw_zero
    dsimp only [w] at h0
    rwa [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp_deg),
      Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]] at h0
  let idx : Fin 5 → {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * (2 ^ n + 1) ≤ 3 * A}
    | 0 => ⟨(0, 1), by omega, by rw [h2n]; omega⟩
    | 1 => ⟨(0, 0), by omega, by simp⟩
    | 2 => ⟨(1, 0), by omega, by omega⟩
    | 3 => ⟨(2, 0), by omega, by omega⟩
    | 4 => ⟨(3, 0), by omega, by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro u v heq
    fin_cases u <;> fin_cases v <;> simp [idx] at heq ⊢
  have hlin := (h.hasWeightedMonomialBasis_inftyPlace.linearIndependent (3 * A)).comp idx hidx_inj
  let c : Fin 5 → k :=
    ![a₁ - a₂, (p₁ - p₂).coeff 0, (p₁ - p₂).coeff 1, (p₁ - p₂).coeff 2, (p₁ - p₂).coeff 3]
  have hsum_c : ∑ j : Fin 5, c j • (x ^ (idx j).1.1 * y ^ (idx j).1.2) = 0 := by
    rw [Fin.sum_univ_five]
    simp only [c, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, pow_zero, pow_one, one_mul, mul_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hw_expand
    linear_combination hw_expand
  have hc0 := Fintype.linearIndependent_iff.mp hlin c hsum_c
  refine ⟨sub_eq_zero.mp (hc0 0),
    sub_eq_zero.mp (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))⟩
  by_cases hi : i < 4
  · interval_cases i
    · exact hc0 1
    · exact hc0 2
    · exact hc0 3
    · exact hc0 4
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg (by omega))

omit [Finite k] hk in
private lemma eval_abdonTorresPoly_quadratic (s : k[X]) (hs : s.natDegree ≤ 3) :
    (abdonTorresPoly F n).eval (Polynomial.aeval x s) =
      algebraMap k F ((s.coeff 3) ^ (2 ^ (n - 1))) * x ^ (3 * 2 ^ (n - 1)) +
        algebraMap k F ((s.coeff 2) ^ (2 ^ (n - 1))) * x ^ (2 ^ n) +
        algebraMap k F (s.coeff 1) * x +
        algebraMap k F ((abdonTorresPoly k n).eval (s.coeff 0)) +
        (∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 3) ^ (2 ^ j)) * x ^ (3 * 2 ^ j)) +
        ∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 2) ^ (2 ^ j) + (s.coeff 1) ^ (2 ^ (j + 1))) *
            x ^ (2 ^ (j + 1)) := by
  have := h.char_two; have := h.charP_top
  have hs_eq : Polynomial.aeval x s =
      algebraMap k F (s.coeff 3) * x ^ 3 + algebraMap k F (s.coeff 2) * x ^ 2 +
        algebraMap k F (s.coeff 1) * x + algebraMap k F (s.coeff 0) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hs)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Algebra.smul_def, pow_zero,
      mul_one, pow_one]
    ring
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel h.one_le).symm
  have h3 : (abdonTorresPoly F n).eval (algebraMap k F (s.coeff 3) * x ^ 3) =
      (∑ j ∈ Finset.range (n - 1), algebraMap k F ((s.coeff 3) ^ (2 ^ j)) * x ^ (3 * 2 ^ j)) +
        algebraMap k F ((s.coeff 3) ^ (2 ^ (n - 1))) * x ^ (3 * 2 ^ (n - 1)) := by
    conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ]
    simp only [mul_pow, ← map_pow, ← pow_mul]
  have h2 : (abdonTorresPoly F n).eval (algebraMap k F (s.coeff 2) * x ^ 2) =
      (∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 2) ^ (2 ^ j)) * x ^ (2 ^ (j + 1))) +
        algebraMap k F ((s.coeff 2) ^ (2 ^ (n - 1))) * x ^ (2 ^ n) := by
    conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ]
    simp only [mul_pow, ← map_pow, ← pow_mul,
      show ∀ j : ℕ, 2 * 2 ^ j = 2 ^ (j + 1) from fun j ↦ by rw [pow_succ, mul_comm]]
    rw [show (n - 1) + 1 = n from hn_eq.symm]
  have h1 : (abdonTorresPoly F n).eval (algebraMap k F (s.coeff 1) * x) =
      algebraMap k F (s.coeff 1) * x +
        ∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 1) ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1)) := by
    conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ']
    rw [pow_zero, pow_one, add_comm]
    simp only [mul_pow, ← map_pow]
  have h0 : (abdonTorresPoly F n).eval (algebraMap k F (s.coeff 0)) =
      algebraMap k F ((abdonTorresPoly k n).eval (s.coeff 0)) := by
    rw [← map_abdonTorresPoly (algebraMap k F), eval_map_apply]
  have hsum21 :
      (∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 2) ^ (2 ^ j)) * x ^ (2 ^ (j + 1))) +
        (∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 1) ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1))) =
        ∑ j ∈ Finset.range (n - 1),
          algebraMap k F ((s.coeff 2) ^ (2 ^ j) + (s.coeff 1) ^ (2 ^ (j + 1))) *
            x ^ (2 ^ (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul]
  rw [hs_eq, eval_abdonTorresPoly_add, eval_abdonTorresPoly_add, eval_abdonTorresPoly_add,
    h3, h2, h1, h0]
  linear_combination hsum21

/-- **Lemma 5.7(2)**: If `c ≠ 0`, `a, b : k`, and `s : k[X]` with
`s.natDegree ≤ 3` satisfy `h(c * b₀ + s.eval a₀) = (a * a₀ + b) ^ (2^n + 1)` on every affine
rational point `(a₀, b₀)` of the Abdón–Torres curve over `𝔽_{(2^n)^2}`, then `c = 1`,
`a ^ (2^n + 1) = 1`, and `s = C e + C (a * b^(2^n)) * X + C ((a * b^(2^n))^2) * X^2` for some
`e : k` satisfying `h(e) = b ^ (2^n + 1)`. -/
theorem conform_rigidity_of_eval_abdonTorresPoly {c : k} (hc0 : c ≠ 0) (a b : k) {s : k[X]}
    (hs : s.natDegree ≤ 3)
    (heval : ∀ a₀ b₀ : k,
      (abdonTorresPoly k n).eval b₀ = a₀ ^ (2 ^ n + 1) →
      (abdonTorresPoly k n).eval (c * b₀ + s.eval a₀) = (a * a₀ + b) ^ (2 ^ n + 1)) :
    c = 1 ∧ a ^ (2 ^ n + 1) = 1 ∧
      ∃ e : k, (abdonTorresPoly k n).eval e = b ^ (2 ^ n + 1) ∧
        s = C e + C (a * b ^ (2 ^ n)) * X + C ((a * b ^ (2 ^ n)) ^ 2) * X ^ 2 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two; have := h.charP_top
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  set w : F :=
    (abdonTorresPoly F n).eval (algebraMap k F c * y + Polynomial.aeval x s) -
      (algebraMap k F a * x + algebraMap k F b) ^ (2 ^ n + 1)
  have hw_rr :
      w ∈ riemannRochSpace ((((2 ^ n) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    have hq_sq : (2 ^ n) ^ 2 = 4 * A ^ 2 := by rw [h2n]; ring
    have hy0 : y ∈ riemannRochSpace
        (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      simpa using h.y_sub_C_mem_rr 0
    have hx0 : x ∈ riemannRochSpace (((A : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      simpa [A] using h.x_sub_C_mem_rr 0
    have hcy_pow : ∀ j ∈ Finset.range n,
        (algebraMap k F c * y) ^ (2 ^ j) ∈
          riemannRochSpace ((((2 ^ n) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      intro j hj
      have hjle : 2 ^ j ≤ A :=
        Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
      refine h.riemannRochSpace_zsmul_mono ?_
        (h.riemannRochSpace_pow_mem (h.riemannRochSpace_smul_mem c hy0))
      rw [hq_sq, h2n]; nlinarith
    have hs_mem : Polynomial.aeval x s ∈
        riemannRochSpace (((3 * A : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      h.aeval_mem_riemannRochSpace hs
    have hs_pow : ∀ j ∈ Finset.range n,
        (Polynomial.aeval x s) ^ (2 ^ j) ∈
          riemannRochSpace ((((2 ^ n) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      intro j hj
      have hjle : 2 ^ j ≤ A :=
        Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
      refine h.riemannRochSpace_zsmul_mono ?_ (h.riemannRochSpace_pow_mem hs_mem)
      rw [hq_sq]; nlinarith
    have hh_mem :
        (abdonTorresPoly F n).eval (algebraMap k F c * y + Polynomial.aeval x s) ∈
          riemannRochSpace ((((2 ^ n) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      rw [eval_abdonTorresPoly_add, eval_abdonTorresPoly, eval_abdonTorresPoly]
      exact add_mem (Submodule.sum_mem _ hcy_pow) (Submodule.sum_mem _ hs_pow)
    have haxb_mem : algebraMap k F a * x + algebraMap k F b ∈
        riemannRochSpace (((A : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      add_mem (h.riemannRochSpace_smul_mem a hx0) (h.riemannRochSpace_zsmul_mono (Nat.zero_le A)
        (by rw [Nat.cast_zero, zero_smul,
              show algebraMap k F b = b • (1 : F) by rw [Algebra.smul_def, mul_one]]
            exact Submodule.smul_mem _ b (one_mem_riemannRochSpace_iff.mpr le_rfl)))
    have hrhs_mem : (algebraMap k F a * x + algebraMap k F b) ^ (2 ^ n + 1) ∈
        riemannRochSpace ((((2 ^ n) ^ 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      refine h.riemannRochSpace_zsmul_mono ?_ (h.riemannRochSpace_pow_mem haxb_mem)
      rw [hq_sq, h2n]; nlinarith
    exact sub_mem hh_mem hrhs_mem
  have hS_lt : (2 ^ n) ^ 2 < (h.affinePlaceFinset Finset.univ).card := by
    rw [h.card_affinePlaceFinset hk Finset.univ, Finset.card_univ, Fintype.card_eq_nat_card, hk,
      h2n, show (2 * A) ^ 2 = 4 * A ^ 2 by ring, show 2 ^ (n - 1) = A from rfl]
    nlinarith
  have hw_zero : w = 0 := h.eq_zero_of_mem_rr_of_card_zeros_gt hw_rr hS_lt fun Q hQ ↦ by
    obtain ⟨a₀, -, b₀, hb₀, rfl⟩ := (h.mem_affinePlaceFinset).mp hQ
    refine ⟨h.degree_affinePlace hk hb₀, h.affinePlace_ne_inftyPlace hb₀, ?_⟩
    set P := h.affinePlace hb₀
    have hw_int : w ∈ P.integers :=
      Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb₀), mul_zero])
        hw_rr
    have hxP := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb₀)
    have hyP := h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb₀)
    have hs_int : Polynomial.aeval x s ∈ P.integers := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hs)]
      exact sum_mem fun i _ ↦ by
        rw [Algebra.smul_def]; exact mul_mem (P.algebraMap_mem_integers _) (pow_mem hxP i)
    have hs_ev : P.evalAtRational (h.degree_affinePlace hk hb₀)
        ⟨Polynomial.aeval x s, hs_int⟩ = s.eval a₀ := by
      rw [show (⟨Polynomial.aeval x s, hs_int⟩ : P.integers) =
          ∑ i ∈ Finset.range 4, algebraMap k P.integers (s.coeff i) * ⟨x, hxP⟩ ^ i by
        apply Subtype.ext
        change Polynomial.aeval x s =
          ((∑ i ∈ Finset.range 4, algebraMap k P.integers (s.coeff i) * ⟨x, hxP⟩ ^ i :
            P.integers) : F)
        rw [coe_sum_integers, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hs)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change s.coeff i • x ^ i =
            (algebraMap k P.integers (s.coeff i) : F) * ((⟨x, hxP⟩ ^ i : P.integers) : F)
          rw [P.coe_algebraMap_constants, SubmonoidClass.coe_pow, Algebra.smul_def],
        map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hs)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, map_pow, Place.evalAtRational_algebraMap,
          h.evalAtRational_affinePlace_x hk hb₀]
    have hw_sub : (⟨w, hw_int⟩ : P.integers) =
        ∑ j ∈ Finset.range n,
            (algebraMap k P.integers c * ⟨y, hyP⟩ + ⟨Polynomial.aeval x s, hs_int⟩) ^ (2 ^ j) -
          (algebraMap k P.integers a * ⟨x, hxP⟩ + algebraMap k P.integers b) ^ (2 ^ n + 1) := by
      apply Subtype.ext
      change w = ((∑ j ∈ Finset.range n,
          (algebraMap k P.integers c * ⟨y, hyP⟩ +
            ⟨Polynomial.aeval x s, hs_int⟩) ^ (2 ^ j) : P.integers) : F) -
          (((algebraMap k P.integers a * ⟨x, hxP⟩ + algebraMap k P.integers b) ^ (2 ^ n + 1) :
            P.integers) : F)
      dsimp only [w]
      rw [coe_sum_integers, SubmonoidClass.coe_pow, eval_abdonTorresPoly]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
      · rw [SubmonoidClass.coe_pow]
        change _ = ((algebraMap k P.integers c : F) * y + Polynomial.aeval x s) ^ (2 ^ j)
        rw [P.coe_algebraMap_constants]
      · change _ = ((algebraMap k P.integers a : F) * x + (algebraMap k P.integers b : F)) ^ _
        rw [P.coe_algebraMap_constants, P.coe_algebraMap_constants]
    have hev0 : P.evalAtRational (h.degree_affinePlace hk hb₀) ⟨w, hw_int⟩ = 0 := by
      rw [hw_sub, map_sub, map_sum]
      simp_rw [map_pow, map_add, map_mul, Place.evalAtRational_algebraMap,
        h.evalAtRational_affinePlace_y hk hb₀, h.evalAtRational_affinePlace_x hk hb₀, hs_ev]
      rw [← eval_abdonTorresPoly, heval a₀ b₀ hb₀, sub_self]
    exact (P.evalAtRational_eq_zero_iff_valuation_lt_one
      (h.degree_affinePlace hk hb₀) ⟨w, hw_int⟩).mp hev0
  have heq_w :
      (abdonTorresPoly F n).eval (algebraMap k F c * y) +
        (abdonTorresPoly F n).eval (Polynomial.aeval x s) +
        (algebraMap k F a * x + algebraMap k F b) ^ (2 ^ n + 1) = 0 := by
    have hsub := sub_eq_zero.mp hw_zero
    rw [eval_abdonTorresPoly_add] at hsub
    rw [hsub, CharTwo.add_self_eq_zero]
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel h.one_le).symm
  have hcy_expand :
      (abdonTorresPoly F n).eval (algebraMap k F c * y) =
        algebraMap k F (c ^ A) * x ^ (2 ^ n + 1) +
          ∑ j ∈ Finset.range (n - 1),
            algebraMap k F (c ^ (2 ^ j) + c ^ A) * y ^ (2 ^ j) := by
    have hy_pow : y ^ A = x ^ (2 ^ n + 1) + ∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) := by
      have heq := h.eval_equation
      conv_lhs at heq =>
        rw [hn_eq, abdonTorresPoly_succ, eval_add, eval_X_pow, eval_abdonTorresPoly]
      calc y ^ A
          = (∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) + y ^ A) +
              ∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) := by
            rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
        _ = x ^ (2 ^ n + 1) + ∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) := by rw [heq]
    conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ]
    simp only [mul_pow, ← map_pow]
    rw [hy_pow, mul_add, Finset.mul_sum, ← add_assoc, add_comm _ (algebraMap k F _ * x ^ _),
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul]
  have hs_expand := h.eval_abdonTorresPoly_quadratic s hs
  have hrhs_expand :
      (algebraMap k F a * x + algebraMap k F b) ^ (2 ^ n + 1) =
        algebraMap k F (a ^ (2 ^ n + 1)) * x ^ (2 ^ n + 1) +
          algebraMap k F (a ^ (2 ^ n) * b) * x ^ (2 ^ n) +
          algebraMap k F (a * b ^ (2 ^ n)) * x +
          algebraMap k F (b ^ (2 ^ n + 1)) := by
    rw [pow_succ (algebraMap k F a * x + algebraMap k F b) (2 ^ n),
      add_pow_expChar_pow _ _ 2 n, mul_pow, ← map_pow, ← map_pow]
    simp only [pow_succ, map_mul, map_pow]; ring
  rw [hcy_expand, hs_expand, hrhs_expand] at heq_w
  let d₃ := s.coeff 3; let d₂ := s.coeff 2; let d₁ := s.coeff 1; let d₀ := s.coeff 0
  have hlin := (h.hasWeightedMonomialBasis_inftyPlace.linearIndependent (3 * A ^ 2)).comp
    (conformEmb h.two_le) (conformEmb_injective h.two_le)
  let coeff : conformIdx n → k
    | Sum.inl 0 => d₃ ^ A
    | Sum.inl 1 => c ^ A + a ^ (2 ^ n + 1)
    | Sum.inl 2 => d₂ ^ A + a ^ (2 ^ n) * b
    | Sum.inl 3 => d₁ + a * b ^ (2 ^ n)
    | Sum.inl 4 => (abdonTorresPoly k n).eval d₀ + b ^ (2 ^ n + 1)
    | Sum.inr (Sum.inl j) => d₃ ^ (2 ^ j.1)
    | Sum.inr (Sum.inr (Sum.inl j)) => d₂ ^ (2 ^ j.1) + d₁ ^ (2 ^ (j.1 + 1))
    | Sum.inr (Sum.inr (Sum.inr j)) => c ^ (2 ^ j.1) + c ^ A
  have hsum_eq : ∑ idx : conformIdx n,
      coeff idx • (x ^ (conformEmb h.two_le idx).1.1 * y ^ (conformEmb h.two_le idx).1.2) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_five]
    simp only [coeff, conformEmb, Algebra.smul_def, pow_zero, pow_one, mul_one, one_mul, map_add]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ algebraMap k F (d₃ ^ 2 ^ j) * x ^ (3 * 2 ^ j)),
      Fin.sum_univ_eq_sum_range (fun j ↦
        (algebraMap k F (d₂ ^ 2 ^ j) + algebraMap k F (d₁ ^ 2 ^ (j + 1))) * x ^ 2 ^ (j + 1)),
      Fin.sum_univ_eq_sum_range (fun j ↦
        (algebraMap k F (c ^ 2 ^ j) + algebraMap k F (c ^ A)) * y ^ 2 ^ j)]
    have hs1 :
        ∑ j ∈ Finset.range (n - 1),
            (algebraMap k F (d₂ ^ 2 ^ j) + algebraMap k F (d₁ ^ 2 ^ (j + 1))) * x ^ 2 ^ (j + 1) =
          ∑ j ∈ Finset.range (n - 1),
            algebraMap k F (d₂ ^ 2 ^ j + d₁ ^ 2 ^ (j + 1)) * x ^ 2 ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_add]
    have hs2 :
        ∑ j ∈ Finset.range (n - 1),
            (algebraMap k F (c ^ 2 ^ j) + algebraMap k F (c ^ A)) * y ^ 2 ^ j =
          ∑ j ∈ Finset.range (n - 1),
            algebraMap k F (c ^ 2 ^ j + c ^ A) * y ^ 2 ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_add]
    rw [hs1, hs2]
    linear_combination heq_w
  have hall := Fintype.linearIndependent_iff.mp hlin coeff hsum_eq
  have hc_rel : c ^ (2 ^ (n - 2)) + c ^ A = 0 :=
    hall (Sum.inr (Sum.inr (Sum.inr ⟨n - 2, by have := h.two_le; omega⟩)))
  have hc_pow1 : c ^ (2 ^ (n - 2)) = 1 := by
    have hsq : c ^ A = (c ^ (2 ^ (n - 2))) ^ 2 := by
      rw [← pow_mul, ← pow_succ, show n - 2 + 1 = n - 1 by have := h.two_le; omega]
    rw [hsq] at hc_rel
    have hfac : c ^ (2 ^ (n - 2)) * (c ^ (2 ^ (n - 2)) + 1) = 0 := by
      calc c ^ (2 ^ (n - 2)) * (c ^ (2 ^ (n - 2)) + 1)
          = c ^ (2 ^ (n - 2)) + (c ^ (2 ^ (n - 2))) ^ 2 := by ring
        _ = 0 := hc_rel
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hc0))
  have hc1 : c = 1 := by
    have hpow0 : (c + 1) ^ (2 ^ (n - 2)) = 0 := by
      rw [add_pow_expChar_pow _ _ 2 (n - 2), hc_pow1, one_pow, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
  have ha1 : a ^ (2 ^ n + 1) = 1 := by
    have h1 := hall (Sum.inl 1)
    dsimp only [coeff] at h1
    rw [hc1, one_pow, add_comm] at h1
    exact CharTwo.add_eq_zero.mp h1
  have hd3 : d₃ = 0 := eq_zero_of_pow_eq_zero (hall (Sum.inl 0))
  have hd2_pow : d₂ ^ A = a ^ (2 ^ n) * b := CharTwo.add_eq_zero.mp (hall (Sum.inl 2))
  have hd2 : d₂ = (a * b ^ (2 ^ n)) ^ 2 := by
    have hpow := congrArg (· ^ (2 ^ (n + 1))) hd2_pow
    have hlhs : (d₂ ^ A) ^ (2 ^ (n + 1)) = d₂ := by
      rw [← pow_mul, show A * 2 ^ (n + 1) = (2 ^ n) ^ 2 by
        dsimp only [A]; rw [← pow_add, show n - 1 + (n + 1) = 2 * n by have := h.one_le; omega,
          mul_comm, pow_mul, sq],
        pow_card_sq_local hk d₂]
    have hrhs : (a ^ (2 ^ n) * b) ^ (2 ^ (n + 1)) = (a * b ^ (2 ^ n)) ^ 2 := by
      rw [mul_pow, pow_succ, pow_mul, ← pow_mul a (2 ^ n) (2 ^ n), ← sq (2 ^ n),
        pow_card_sq_local hk a, pow_mul b (2 ^ n) 2, ← mul_pow]
    exact hlhs.symm.trans (hpow.trans hrhs)
  have hd1 : d₁ = a * b ^ (2 ^ n) := CharTwo.add_eq_zero.mp (hall (Sum.inl 3))
  have hd0 : (abdonTorresPoly k n).eval d₀ = b ^ (2 ^ n + 1) :=
    CharTwo.add_eq_zero.mp (hall (Sum.inl 4))
  refine ⟨hc1, ha1, d₀, hd0, AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)⟩
  by_cases hi : i < 4
  · interval_cases i
    · simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X, coeff_X_pow]
      simp [d₀]
    · simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X, coeff_X_pow]
      simp [d₁, hd1]
    · simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X, coeff_X_pow]
      simp [d₂, hd2]
    · simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X, coeff_X_pow]
      simp [d₃, hd3]
  · have hs0 : s.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hs (by omega))
    have hdegX : (C (a * b ^ (2 ^ n)) * X : k[X]).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
    have hdeg_rhs :
        (C d₀ + C (a * b ^ (2 ^ n)) * X + C ((a * b ^ (2 ^ n)) ^ 2) * X ^ 2).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) (hdegX.trans (by decide)))) (natDegree_C_mul_X_pow_le _ _))
    have hrhs0 : (C d₀ + C (a * b ^ (2 ^ n)) * X + C ((a * b ^ (2 ^ n)) ^ 2) * X ^ 2).coeff i =
        0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rhs (by omega))
    exact hs0.trans hrhs0.symm

end ComparisonLemma

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
