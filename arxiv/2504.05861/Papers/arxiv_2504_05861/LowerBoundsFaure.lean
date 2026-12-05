module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Papers.arxiv_2504_05861.LowerBoundsLines
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower Bounds: Faure Nets and Point-Box Incidences (`arXiv:2504.05861`)

This module formalizes a Faure $(0, k, d)$-net construction over $\mathbb{F}_p[X]$ and proves
Lemma 5.3(f) (`lem:K22`) from Section 5 of `arXiv:2504.05861`.

## Main results

* `exists_box_grid_int`: integer point-box $K_{2,2}$-free incidence construction in $\mathbb{R}^d$
  with $\Omega(n (\log n / \log\log n)^{d-1})$ incidences.
* `lem_K22_f`: Lemma 5.3(f) — $n$ points and $n$ axis-aligned boxes in $\mathbb{R}^d$ with
  $K_{2,2}$-free incidence graph of $\Omega(n (\log n / \log\log n)^{d-1})$ edges.
-/

public section

namespace Papers.arxiv_2504_05861


open SimpleGraph

/-! ### 1. Weak Compositions (Stars and Bars) & Base-`p` Digits -/

/-- All weak compositions of `s` into `d` natural numbers (`∑ j : Fin d, e j = s`). -/
private def weakComps : (d s : ℕ) → Finset (Fin d → ℕ)
  | 0, 0 => {Fin.elim0}
  | 0, _ + 1 => ∅
  | d + 1, s =>
      (Finset.range (s + 1)).biUnion fun a ↦ (weakComps d (s - a)).image (Fin.cons a)

private lemma mem_weakComps_iff :
    ∀ {d s : ℕ} {e : Fin d → ℕ}, e ∈ weakComps d s ↔ ∑ j : Fin d, e j = s
  | 0, 0, e => by
      simp [weakComps, Subsingleton.elim e Fin.elim0]
  | 0, s + 1, e => by
      simp [weakComps]
  | d + 1, s, e => by
      simp only [weakComps, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Fin.sum_univ_succ]
      constructor
      · rintro ⟨a, ha, e', he', rfl⟩
        have hsum := (mem_weakComps_iff (d := d) (s := s - a) (e := e')).mp he'
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro hsum
        refine ⟨e 0, by omega, fun j ↦ e j.succ, ?_, ?_⟩
        · rw [mem_weakComps_iff]; omega
        · ext i; cases i using Fin.cases <;> simp

private lemma card_weakComps :
    ∀ (d s : ℕ), 1 ≤ d → (weakComps d s).card = (s + d - 1).choose (d - 1)
  | 0, _, hd => by omega
  | 1, s, _ => by
      simp only [weakComps, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      have hsub : ((Finset.range (s + 1)).biUnion fun a ↦
          (weakComps 0 (s - a)).image (Fin.cons (α := fun _ ↦ ℕ) a)) =
          {Fin.cons (α := fun _ ↦ ℕ) s Fin.elim0} := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha, e', he', rfl⟩
          have hsa : s - a = 0 := by
            cases h : s - a with
            | zero => rfl
            | succ m => rw [h] at he'; simp [weakComps] at he'
          have has : a = s := by omega
          subst has
          congr 1; exact Subsingleton.elim e' Fin.elim0
        · rintro rfl
          exact ⟨s, by omega, Fin.elim0, by simp [weakComps], rfl⟩
      rw [hsub, Finset.card_singleton]
  | d + 2, s, _ => by
      have hdisj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ)
          (fun a ↦ (weakComps (d + 1) (s - a)).image (Fin.cons (α := fun _ ↦ ℕ) a)) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp he₂
        exact hne (by simpa using congrFun h2.symm 0)
      have hcons_inj : ∀ a : ℕ, Function.Injective (Fin.cons (α := fun _ ↦ ℕ) a :
          (Fin (d + 1) → ℕ) → _) := by
        intro a e₁ e₂ h
        ext i
        have := congrFun h i.succ
        simpa using this
      rw [weakComps]
      have hcard_un :
          ((Finset.range (s + 1)).biUnion fun a ↦
            (weakComps (d + 1) (s - a)).image (Fin.cons (α := fun _ ↦ ℕ) a)).card =
          ∑ a ∈ Finset.range (s + 1),
            ((weakComps (d + 1) (s - a)).image (Fin.cons (α := fun _ ↦ ℕ) a)).card :=
        Finset.card_biUnion hdisj
      rw [hcard_un]
      have hcards : ∑ a ∈ Finset.range (s + 1),
          ((weakComps (d + 1) (s - a)).image (Fin.cons (α := fun _ ↦ ℕ) a)).card =
          ∑ a ∈ Finset.range (s + 1), (s - a + d).choose d := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_image_of_injective _ (hcons_inj a),
          card_weakComps (d + 1) (s - a) (by omega)]
        simp
      rw [hcards]
      have hhockey : ∀ m : ℕ, ∑ a ∈ Finset.range (m + 1), (m - a + d).choose d =
          (m + d + 1).choose (d + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          rw [ih, add_comm]
          have h1 : m + 1 + d = m + d + 1 := by omega
          rw [h1]
          exact (Nat.choose_succ_succ (m + d + 1) d).symm
      simpa [Nat.add_assoc] using hhockey s

private lemma choose_ge_pow_div_factorial (s r : ℕ) :
    s ^ r ≤ r.factorial * (s + r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (r + 1) * (s + (r + 1)).choose (r + 1) = (s + r + 1) * (s + r).choose r := by
      have := (Nat.add_one_mul_choose_eq (s + r) r).symm
      rw [mul_comm] at this
      simpa [Nat.add_assoc] using this
    calc s ^ (r + 1) = s * s ^ r := by ring
      _ ≤ (s + r + 1) * (r.factorial * (s + r).choose r) :=
          Nat.mul_le_mul (by omega) ih
      _ = r.factorial * ((s + r + 1) * (s + r).choose r) := by ring
      _ = r.factorial * ((r + 1) * (s + (r + 1)).choose (r + 1)) := by rw [h1]
      _ = (r + 1).factorial * (s + (r + 1)).choose (r + 1) := by
          rw [Nat.factorial_succ]; ring

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  calc n.choose r ≤ r.factorial * n.choose r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    _ = n.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose n r).symm
    _ ≤ n ^ r := Nat.descFactorial_le_pow n r

/-- Value of a length-`k` base-`p` digit sequence (most significant digit at index `0`). -/
private def basePVal (p k : ℕ) (digits : Fin k → ℕ) : ℕ :=
  ∑ r : Fin k, digits r * p ^ (k - 1 - r.1)

private lemma basePVal_lt {p k : ℕ} (_hp : 1 ≤ p) {digits : Fin k → ℕ}
    (hdig : ∀ r : Fin k, digits r < p) :
    basePVal p k digits < p ^ k := by
  induction k with
  | zero => simp [basePVal]
  | succ k ih =>
    unfold basePVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    have hsum_eq : (∑ x : Fin k, digits x.succ * p ^ (k - (x.1 + 1))) =
        ∑ r : Fin k, digits r.succ * p ^ (k - 1 - r.1) :=
      Finset.sum_congr rfl fun r _ ↦ by congr 2; omega
    rw [hsum_eq]
    have htail : ∑ r : Fin k, digits r.succ * p ^ (k - 1 - r.1) < p ^ k :=
      ih (fun r ↦ hdig r.succ)
    have h0 : digits 0 + 1 ≤ p := hdig 0
    calc digits 0 * p ^ k + ∑ r : Fin k, digits r.succ * p ^ (k - 1 - r.1)
        < digits 0 * p ^ k + p ^ k := Nat.add_lt_add_left htail _
      _ = (digits 0 + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ h0
      _ = p ^ (k + 1) := by ring

private lemma basePVal_injective {p k : ℕ} (hp : 1 ≤ p) {d₁ d₂ : Fin k → ℕ}
    (h₁ : ∀ r, d₁ r < p) (h₂ : ∀ r, d₂ r < p) (heq : basePVal p k d₁ = basePVal p k d₂) :
    d₁ = d₂ := by
  induction k with
  | zero => exact Subsingleton.elim d₁ d₂
  | succ k ih =>
    unfold basePVal at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub] at heq
    have hrew : ∀ d : Fin (k + 1) → ℕ, (∑ x : Fin k, d x.succ * p ^ (k - (x.1 + 1))) =
        ∑ r : Fin k, d r.succ * p ^ (k - 1 - r.1) := fun d ↦
      Finset.sum_congr rfl fun r _ ↦ by congr 2; omega
    rw [hrew d₁, hrew d₂] at heq
    have ht1 : basePVal p k (fun r ↦ d₁ r.succ) < p ^ k := basePVal_lt hp (fun r ↦ h₁ r.succ)
    have ht2 : basePVal p k (fun r ↦ d₂ r.succ) < p ^ k := basePVal_lt hp (fun r ↦ h₂ r.succ)
    have hpk_pos : 0 < p ^ k := by positivity
    have h0 : d₁ 0 = d₂ 0 := by
      have hdiv := congrArg (· / p ^ k) heq
      dsimp only [basePVal] at ht1 ht2
      rw [mul_comm (d₁ 0) (p ^ k), Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt ht1, add_zero,
          mul_comm (d₂ 0) (p ^ k), Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt ht2, add_zero] at hdiv
      exact hdiv
    have htail : basePVal p k (fun r ↦ d₁ r.succ) = basePVal p k (fun r ↦ d₂ r.succ) := by
      dsimp only [basePVal]
      rw [h0] at heq
      exact Nat.add_left_cancel heq
    have hsucc := ih (fun r ↦ h₁ r.succ) (fun r ↦ h₂ r.succ) htail
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hsucc j

private lemma basePVal_split {p k e : ℕ} (he : e ≤ k) (digits : Fin k → ℕ) :
    basePVal p k digits =
      basePVal p e (fun r ↦ digits ⟨r.1, by omega⟩) * p ^ (k - e) +
      basePVal p (k - e) (fun r ↦ digits ⟨e + r.1, by omega⟩) := by
  unfold basePVal
  rw [Finset.sum_mul]
  have h1 : ∑ r : Fin e, digits ⟨r.1, by omega⟩ * p ^ (e - 1 - r.1) * p ^ (k - e) =
      ∑ r : Fin e, digits ⟨r.1, by omega⟩ * p ^ (k - 1 - r.1) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  have h2 : ∑ r : Fin (k - e), digits ⟨e + r.1, by omega⟩ * p ^ (k - e - 1 - r.1) =
      ∑ r : Fin (k - e), digits ⟨e + r.1, by omega⟩ * p ^ (k - 1 - (e + r.1)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2; omega
  rw [h1, h2]
  have hsum := Fin.sum_univ_add (f := fun i : Fin (e + (k - e)) ↦
    digits ⟨i.1, by omega⟩ * p ^ (k - 1 - i.1))
  have hcast : ∑ i : Fin k, digits i * p ^ (k - 1 - i.1) =
      ∑ i : Fin (e + (k - e)), digits ⟨i.1, by omega⟩ * p ^ (k - 1 - i.1) := by
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [hcast, hsum]
  congr 1

private lemma basePVal_mem_prefix_iff {p k e : ℕ} (hp : 1 ≤ p) (he : e ≤ k)
    {digits : Fin k → ℕ} (hdig : ∀ r, digits r < p)
    {pref : Fin e → ℕ} (hpref : ∀ r, pref r < p) :
    let L := basePVal p e pref * p ^ (k - e)
    (L ≤ basePVal p k digits ∧ basePVal p k digits ≤ L + (p ^ (k - e) - 1)) ↔
      ∀ r : Fin e, digits ⟨r.1, by omega⟩ = pref r := by
  intro L
  rw [basePVal_split he digits]
  set P' := basePVal p e (fun r ↦ digits ⟨r.1, by omega⟩)
  set L' := basePVal p e pref
  set tail := basePVal p (k - e) (fun r ↦ digits ⟨e + r.1, by omega⟩)
  have hL_eq : L = L' * p ^ (k - e) := rfl
  rw [hL_eq]
  have htail_lt : tail < p ^ (k - e) := basePVal_lt hp (fun r ↦ hdig _)
  have hpk_pos : 0 < p ^ (k - e) := by positivity
  constructor
  · rintro ⟨hlo, hhi⟩
    have hPL : P' = L' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : (P' + 1) * p ^ (k - e) ≤ L' * p ^ (k - e) :=
          Nat.mul_le_mul_right _ hlt
        have : P' * p ^ (k - e) + tail < L' * p ^ (k - e) := by
          calc P' * p ^ (k - e) + tail < P' * p ^ (k - e) + p ^ (k - e) := by omega
            _ = (P' + 1) * p ^ (k - e) := by ring
            _ ≤ L' * p ^ (k - e) := hstep
        omega
      · have hstep : (L' + 1) * p ^ (k - e) ≤ P' * p ^ (k - e) :=
          Nat.mul_le_mul_right _ hgt
        have : L' * p ^ (k - e) + (p ^ (k - e) - 1) < P' * p ^ (k - e) + tail := by
          have : (L' + 1) * p ^ (k - e) = L' * p ^ (k - e) + p ^ (k - e) := by ring
          omega
        omega
    have hfun := basePVal_injective hp (fun r ↦ hdig _) hpref hPL
    exact fun r ↦ congrFun hfun r
  · intro heq
    have hPL : P' = L' := by
      dsimp only [P', L', basePVal]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [heq r]
    rw [hPL]
    omega

/-! ### 2. Faure `(0, k, d)`-Net over `Polynomial (ZMod p)` -/

section FaureNet

open Polynomial

/-- Polynomial of degree `< k` over `ZMod p` associated to `f : Fin k → ZMod p`. -/
private noncomputable def polyOfCoeffs {p k : ℕ} (f : Fin k → ZMod p) : (ZMod p)[X] :=
  ∑ r : Fin k, C (f r) * X ^ r.1

private lemma coeff_polyOfCoeffs {p k : ℕ} (f : Fin k → ZMod p) (r : ℕ) :
    (polyOfCoeffs f).coeff r = if h : r < k then f ⟨r, h⟩ else 0 := by
  unfold polyOfCoeffs
  change (lcoeff (ZMod p) r) (∑ i : Fin k, C (f i) * X ^ i.1) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro b _ hne
      have : r ≠ b.1 := fun eq ↦ hne (Fin.ext eq.symm)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have : r ≠ b.1 := by omega
    simp [this]

private lemma polyOfCoeffs_injective {p k : ℕ} :
    Function.Injective (polyOfCoeffs (p := p) (k := k)) := by
  intro f₁ f₂ h
  ext r
  have := congrArg (fun P : (ZMod p)[X] ↦ P.coeff r.1) h
  simpa [coeff_polyOfCoeffs, r.2] using this

private lemma natDegree_polyOfCoeffs_sub_lt {p k : ℕ} (hk : 1 ≤ k) {f₁ f₂ : Fin k → ZMod p} :
    (polyOfCoeffs f₁ - polyOfCoeffs f₂).natDegree < k := by
  by_cases h0 : polyOfCoeffs f₁ - polyOfCoeffs f₂ = 0
  · rw [h0, natDegree_zero]; omega
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_polyOfCoeffs, coeff_polyOfCoeffs]
    have hnot : ¬ m < k := by omega
    simp [hnot]

/-- Single Faure `(0, k, d)`-net block with `p^k` distinct integer points in `[0, p^k)^d` and
`p^k` distinct integer boxes in `[0, 3 * p^k + 2)^d`, `K_{2,2}`-free, with at least
`p^k * (k + d - 2).choose (d - 1)` incidences. -/
private theorem exists_faure_block {d k p : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hp_prime : p.Prime) (hd_le_p : d ≤ p)
    (hchoose_le_p : (k + d - 2).choose (d - 1) ≤ p) :
    ∃ (pts : Fin (p ^ k) → (Fin d → ℕ))
      (lo hi : Fin (p ^ k) → (Fin d → ℕ)),
      Function.Injective pts ∧
      Function.Injective (fun b ↦ (lo b, hi b)) ∧
      (∀ i j, pts i j < p ^ k) ∧
      (∀ b j, lo b j ≤ hi b j ∧ hi b j < 3 * p ^ k + 2) ∧
      (∀ i₁ i₂ b₁ b₂, i₁ ≠ i₂ → b₁ ≠ b₂ →
        (∀ j, lo b₁ j ≤ pts i₁ j ∧ pts i₁ j ≤ hi b₁ j) →
        (∀ j, lo b₂ j ≤ pts i₁ j ∧ pts i₁ j ≤ hi b₂ j) →
        (∀ j, lo b₁ j ≤ pts i₂ j ∧ pts i₂ j ≤ hi b₁ j) →
        ¬ (∀ j, lo b₂ j ≤ pts i₂ j ∧ pts i₂ j ≤ hi b₂ j)) ∧
      p ^ k * (k + d - 2).choose (d - 1) ≤
        (((Finset.univ : Finset (Fin (p ^ k))) ×ˢ (Finset.univ : Finset (Fin (p ^ k)))).filter
          fun q ↦ ∀ j : Fin d, lo q.2 j ≤ pts q.1 j ∧ pts q.1 j ≤ hi q.2 j).card := by
  classical
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : 0 < p := hp_prime.pos
  have hcard_pts : Fintype.card (Fin k → ZMod p) = p ^ k := by
    simp [ZMod.card]
  let ePts : (Fin k → ZMod p) ≃ Fin (p ^ k) :=
    (Fintype.equivFin (Fin k → ZMod p)).trans (finCongr hcard_pts)
  let shiftPoly : Fin d → (Fin k → ZMod p) → (ZMod p)[X] := fun j f ↦
    (polyOfCoeffs f).comp (X + C (j.1 : ZMod p))
  let ptsOf : (Fin k → ZMod p) → (Fin d → ℕ) := fun f j ↦
    basePVal p k fun r ↦ ((shiftPoly j f).coeff r.1).val
  let pts : Fin (p ^ k) → (Fin d → ℕ) := fun i ↦ ptsOf (ePts.symm i)
  let ShapeType := {e : Fin d → ℕ // e ∈ weakComps d (k - 1)}
  let _instShape : Fintype ShapeType := Finset.fintypeCoeSort (weakComps d (k - 1))
  let BoxParam := Σ e : ShapeType, (∀ j : Fin d, Fin (e.1 j) → ZMod p)
  have hbox_card : Fintype.card BoxParam ≤ p ^ k := by
    have hsig : Fintype.card BoxParam =
        ∑ e : ShapeType, Fintype.card (∀ j : Fin d, Fin (e.1 j) → ZMod p) :=
      Fintype.card_sigma
    rw [hsig]
    have hinner : ∀ e : ShapeType,
        Fintype.card (∀ j : Fin d, Fin (e.1 j) → ZMod p) = p ^ (k - 1) := by
      intro e
      have h1 : Fintype.card (∀ j : Fin d, Fin (e.1 j) → ZMod p) =
          ∏ j : Fin d, Fintype.card (Fin (e.1 j) → ZMod p) := Fintype.card_pi
      rw [h1]
      have h2 : ∀ j : Fin d, Fintype.card (Fin (e.1 j) → ZMod p) = p ^ e.1 j := by
        intro j; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp_rw [h2]
      rw [Finset.prod_pow_eq_pow_sum, (mem_weakComps_iff).mp e.2]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    rw [card_weakComps d (k - 1) (by omega)]
    have hksub : k - 1 + d - 1 = k + d - 2 := by omega
    rw [hksub]
    calc (k + d - 2).choose (d - 1) * p ^ (k - 1)
        ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ hchoose_le_p
      _ = p ^ k := by rw [← pow_succ']; congr 1; omega
  let eBoxEquiv : BoxParam ≃ Fin (Fintype.card BoxParam) := Fintype.equivFin BoxParam
  let boxLoOf : BoxParam → (Fin d → ℕ) := fun ⟨e, a⟩ j ↦
    basePVal p (e.1 j) (fun r ↦ (a j r).val) * p ^ (k - e.1 j)
  let boxHiOf : BoxParam → (Fin d → ℕ) := fun ⟨e, a⟩ j ↦
    boxLoOf ⟨e, a⟩ j + (p ^ (k - e.1 j) - 1)
  let lo : Fin (p ^ k) → (Fin d → ℕ) := fun b j ↦
    if hb : b.1 < Fintype.card BoxParam then
      boxLoOf (eBoxEquiv.symm ⟨b.1, hb⟩) j
    else
      p ^ k + 2 * b.1
  let hi : Fin (p ^ k) → (Fin d → ℕ) := fun b j ↦
    if hb : b.1 < Fintype.card BoxParam then
      boxHiOf (eBoxEquiv.symm ⟨b.1, hb⟩) j
    else
      p ^ k + 2 * b.1 + 1
  -- Coordinate 0 of shiftPoly is literally polyOfCoeffs f (since C 0 = 0)
  have hshift0 : ∀ f, shiftPoly ⟨0, by omega⟩ f = polyOfCoeffs f := by
    intro f
    simp [shiftPoly]
  have he_le : ∀ (e : ShapeType) (j : Fin d), e.1 j ≤ k - 1 := by
    intro e j
    have hsum := mem_weakComps_iff.mp e.2
    have hle := Finset.single_le_sum (f := e.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  -- Membership characterization for real boxes
  have hmem_real : ∀ (f : Fin k → ZMod p) (bp : BoxParam),
      (∀ j : Fin d, boxLoOf bp j ≤ ptsOf f j ∧ ptsOf f j ≤ boxHiOf bp j) ↔
        ∀ (j : Fin d) (r : Fin (bp.1.1 j)), (shiftPoly j f).coeff r.1 = bp.2 j r := by
    intro f ⟨e, a⟩
    constructor
    · intro h j r
      have hek : e.1 j ≤ k := by have := he_le e j; omega
      have hiff := (basePVal_mem_prefix_iff (p := p) (k := k) (e := e.1 j) (by omega) hek
        (digits := fun r ↦ ((shiftPoly j f).coeff r.1).val)
        (fun r ↦ ZMod.val_lt _)
        (pref := fun r ↦ (a j r).val) (fun r ↦ ZMod.val_lt _)).mp (h j)
      have hval := hiff r
      exact (ZMod.val_injective p) hval
    · intro h j
      have hek : e.1 j ≤ k := by have := he_le e j; omega
      exact (basePVal_mem_prefix_iff (p := p) (k := k) (e := e.1 j) (by omega) hek
        (digits := fun r ↦ ((shiftPoly j f).coeff r.1).val)
        (fun r ↦ ZMod.val_lt _)
        (pref := fun r ↦ (a j r).val) (fun r ↦ ZMod.val_lt _)).mpr
        (fun r ↦ by rw [h j r])
  -- Bound on real box hi: < p^k
  have hbox_hi_lt : ∀ (bp : BoxParam) (j : Fin d), boxHiOf bp j < p ^ k := by
    rintro ⟨e, a⟩ j
    have hek : e.1 j ≤ k := by have := he_le e j; omega
    have hlt := basePVal_lt (p := p) (k := e.1 j) (by omega)
      (digits := fun r ↦ (a j r).val) (fun r ↦ ZMod.val_lt _)
    have hstep : (basePVal p (e.1 j) (fun r ↦ (a j r).val) + 1) * p ^ (k - e.1 j) ≤ p ^ k := by
      calc (basePVal p (e.1 j) (fun r ↦ (a j r).val) + 1) * p ^ (k - e.1 j)
          ≤ p ^ (e.1 j) * p ^ (k - e.1 j) := Nat.mul_le_mul_right _ hlt
        _ = p ^ (e.1 j + (k - e.1 j)) := (pow_add p _ _).symm
        _ = p ^ k := by congr 1; omega
    have hpk_pos : 0 < p ^ (k - e.1 j) := by positivity
    dsimp only [boxHiOf, boxLoOf]
    have hexp : (basePVal p (e.1 j) (fun r ↦ (a j r).val) + 1) * p ^ (k - e.1 j) =
        basePVal p (e.1 j) (fun r ↦ (a j r).val) * p ^ (k - e.1 j) + p ^ (k - e.1 j) := by ring
    omega
  have hpts_lt : ∀ i j, pts i j < p ^ k := fun i j ↦
    basePVal_lt (by omega) (fun _ ↦ ZMod.val_lt _)
  refine ⟨pts, lo, hi, ?_, ?_, hpts_lt, ?_, ?_, ?_⟩
  · -- Injectivity of pts (from coordinate 0)
    intro i₁ i₂ h
    have h0 := congrFun h ⟨0, by omega⟩
    dsimp only [pts, ptsOf] at h0
    rw [hshift0, hshift0] at h0
    have hdig := basePVal_injective (by omega) (fun _ ↦ ZMod.val_lt _)
      (fun _ ↦ ZMod.val_lt _) h0
    have hf : ePts.symm i₁ = ePts.symm i₂ := by
      ext r
      have hr := congrFun hdig r
      simp only [coeff_polyOfCoeffs, r.2, ↓reduceDIte] at hr
      exact ZMod.val_injective p hr
    exact ePts.symm.injective hf
  · -- Injectivity of (lo, hi)
    intro b₁ b₂ h
    have hlo : lo b₁ = lo b₂ := congrArg Prod.fst h
    have hhi : hi b₁ = hi b₂ := congrArg Prod.snd h
    by_cases hb1 : b₁.1 < Fintype.card BoxParam <;> by_cases hb2 : b₂.1 < Fintype.card BoxParam
    · set bp₁ := eBoxEquiv.symm ⟨b₁.1, hb1⟩
      set bp₂ := eBoxEquiv.symm ⟨b₂.1, hb2⟩
      have he_eq : bp₁.1 = bp₂.1 := by
        apply Subtype.ext; ext j
        have hlo_j : boxLoOf bp₁ j = boxLoOf bp₂ j := by
          simpa [lo, hb1, hb2, bp₁, bp₂] using congrFun hlo j
        have hhi_j : boxHiOf bp₁ j = boxHiOf bp₂ j := by
          simpa [hi, hb1, hb2, bp₁, bp₂] using congrFun hhi j
        have hdiff : p ^ (k - bp₁.1.1 j) - 1 = p ^ (k - bp₂.1.1 j) - 1 := by
          have hhi_eq : boxLoOf bp₁ j + (p ^ (k - bp₁.1.1 j) - 1) =
              boxLoOf bp₂ j + (p ^ (k - bp₂.1.1 j) - 1) := hhi_j
          rw [hlo_j] at hhi_eq
          exact Nat.add_left_cancel hhi_eq
        have hpos1 : 1 ≤ p ^ (k - bp₁.1.1 j) := Nat.one_le_pow _ _ hp_pos
        have hpos2 : 1 ≤ p ^ (k - bp₂.1.1 j) := Nat.one_le_pow _ _ hp_pos
        have hpow : p ^ (k - bp₁.1.1 j) = p ^ (k - bp₂.1.1 j) := by omega
        have hsub : k - bp₁.1.1 j = k - bp₂.1.1 j :=
          Nat.pow_right_injective hp2 hpow
        have h1 := he_le bp₁.1 j
        have h2 := he_le bp₂.1 j
        omega
      have hbp_eq : bp₁ = bp₂ := by
        have hlo_bp : ∀ j, boxLoOf bp₁ j = boxLoOf bp₂ j := fun j ↦ by
          simpa [lo, hb1, hb2, bp₁, bp₂] using congrFun hlo j
        rcases bp₁ with ⟨e₁, a₁⟩
        rcases bp₂ with ⟨e₂, a₂⟩
        dsimp only at he_eq hlo_bp
        subst he_eq
        congr 1
        ext j r
        have hlo_j : boxLoOf ⟨e₁, a₁⟩ j = boxLoOf ⟨e₁, a₂⟩ j := hlo_bp j
        dsimp only [boxLoOf] at hlo_j
        have hbase : basePVal p (e₁.1 j) (fun r ↦ (a₁ j r).val) =
            basePVal p (e₁.1 j) (fun r ↦ (a₂ j r).val) :=
          Nat.eq_of_mul_eq_mul_right (by positivity) hlo_j
        have hfun := basePVal_injective (by omega) (fun _ ↦ ZMod.val_lt _)
          (fun _ ↦ ZMod.val_lt _) hbase
        exact ZMod.val_injective p (congrFun hfun r)
      have hfin := eBoxEquiv.symm.injective hbp_eq
      exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card BoxParam) → ℕ) hfin)
    · exfalso
      have hhi0 := congrFun hhi ⟨0, by omega⟩
      simp only [hi, hb1, hb2, ↓reduceDIte] at hhi0
      have hlt := hbox_hi_lt (eBoxEquiv.symm ⟨b₁.1, hb1⟩) ⟨0, by omega⟩
      omega
    · exfalso
      have hhi0 := congrFun hhi ⟨0, by omega⟩
      simp only [hi, hb1, hb2, ↓reduceDIte] at hhi0
      have hlt := hbox_hi_lt (eBoxEquiv.symm ⟨b₂.1, hb2⟩) ⟨0, by omega⟩
      omega
    · have hlo0 := congrFun hlo ⟨0, by omega⟩
      simp only [lo, hb1, hb2, ↓reduceDIte] at hlo0
      exact Fin.ext (by omega)
  · -- Coordinate bounds for all boxes
    intro b j
    by_cases hb : b.1 < Fintype.card BoxParam
    · simp only [lo, hi, hb, ↓reduceDIte]
      have hlt := hbox_hi_lt (eBoxEquiv.symm ⟨b.1, hb⟩) j
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · simp only [lo, hi, hb, ↓reduceDIte]
      omega
  · -- K_{2,2}-free via polynomial divisibility over ZMod p
    intro i₁ i₂ b₁ b₂ hi_ne hb_ne h11 h12 h21 h22
    have hb1 : b₁.1 < Fintype.card BoxParam := by
      by_contra hnot
      have h0 := (h11 ⟨0, by omega⟩).1
      simp only [lo, hnot, ↓reduceDIte] at h0
      have hlt := hpts_lt i₁ ⟨0, by omega⟩
      omega
    have hb2 : b₂.1 < Fintype.card BoxParam := by
      by_contra hnot
      have h0 := (h12 ⟨0, by omega⟩).1
      simp only [lo, hnot, ↓reduceDIte] at h0
      have hlt := hpts_lt i₁ ⟨0, by omega⟩
      omega
    set f₁ := ePts.symm i₁
    set f₂ := ePts.symm i₂
    have hf_ne : f₁ ≠ f₂ := fun h ↦ hi_ne (ePts.symm.injective h)
    set bp₁ := eBoxEquiv.symm ⟨b₁.1, hb1⟩
    set bp₂ := eBoxEquiv.symm ⟨b₂.1, hb2⟩
    have hbp_ne : bp₁ ≠ bp₂ := fun h ↦
      hb_ne (Fin.ext (congrArg (Fin.val : Fin (Fintype.card BoxParam) → ℕ)
        (eBoxEquiv.symm.injective h)))
    have h11' := (hmem_real f₁ bp₁).mp (fun j ↦ by simpa [lo, hi, hb1, bp₁, pts, f₁] using h11 j)
    have h12' := (hmem_real f₁ bp₂).mp (fun j ↦ by simpa [lo, hi, hb2, bp₂, pts, f₁] using h12 j)
    have h21' := (hmem_real f₂ bp₁).mp (fun j ↦ by simpa [lo, hi, hb1, bp₁, pts, f₂] using h21 j)
    have h22' := (hmem_real f₂ bp₂).mp (fun j ↦ by simpa [lo, hi, hb2, bp₂, pts, f₂] using h22 j)
    by_cases heq : bp₁.1 = bp₂.1
    · rcases bp₁ with ⟨e₁, a₁⟩
      rcases bp₂ with ⟨e₂, a₂⟩
      dsimp only at heq
      subst heq
      apply hbp_ne
      congr 1
      ext j r
      exact (h11' j r).symm.trans (h12' j r)
    · -- Distinct shapes with equal sum k - 1 imply ∑ max(e₁ j, e₂ j) ≥ k
      have hsum1 : ∑ j : Fin d, bp₁.1.1 j = k - 1 := mem_weakComps_iff.mp bp₁.1.2
      have hsum2 : ∑ j : Fin d, bp₂.1.1 j = k - 1 := mem_weakComps_iff.mp bp₂.1.2
      have hex_gt : ∃ j₀ : Fin d, bp₁.1.1 j₀ < bp₂.1.1 j₀ := by
        by_contra hall
        push Not at hall
        have heq_all : ∀ j : Fin d, bp₁.1.1 j = bp₂.1.1 j := by
          intro j
          by_contra hne_j
          have hlt_j : bp₂.1.1 j < bp₁.1.1 j := lt_of_le_of_ne (hall j) (Ne.symm hne_j)
          have hsum_lt : ∑ i : Fin d, bp₂.1.1 i < ∑ i : Fin d, bp₁.1.1 i :=
            Finset.sum_lt_sum (fun i _ ↦ hall i) ⟨j, Finset.mem_univ j, hlt_j⟩
          omega
        exact heq (Subtype.ext (funext heq_all))
      obtain ⟨j₀, hj₀⟩ := hex_gt
      let mj : Fin d → ℕ := fun j ↦ max (bp₁.1.1 j) (bp₂.1.1 j)
      have hsum_mj : k ≤ ∑ j : Fin d, mj j := by
        have hlt : ∑ j : Fin d, bp₁.1.1 j < ∑ j : Fin d, mj j :=
          Finset.sum_lt_sum (fun j _ ↦ le_max_left _ _)
            ⟨j₀, Finset.mem_univ j₀, lt_of_lt_of_le hj₀ (le_max_right _ _)⟩
        omega
      -- Every factor (X - C j)^(mj j) divides P := polyOfCoeffs f₁ - polyOfCoeffs f₂
      let P : (ZMod p)[X] := polyOfCoeffs f₁ - polyOfCoeffs f₂
      have hP_ne : P ≠ 0 := sub_ne_zero.mpr (fun h ↦ hf_ne (polyOfCoeffs_injective h))
      have hdvd_each : ∀ j : Fin d, (X - C (j.1 : ZMod p)) ^ mj j ∣ P := by
        intro j
        have hcomp_dvd : X ^ mj j ∣ P.comp (X + C (j.1 : ZMod p)) := by
          rw [X_pow_dvd_iff]
          intro r hr
          rw [sub_comp, coeff_sub]
          change (shiftPoly j f₁).coeff r - (shiftPoly j f₂).coeff r = 0
          rcases lt_max_iff.mp hr with hr1 | hr2
          · rw [h11' j ⟨r, hr1⟩, h21' j ⟨r, hr1⟩, sub_self]
          · rw [h12' j ⟨r, hr2⟩, h22' j ⟨r, hr2⟩, sub_self]
        obtain ⟨q, hq⟩ := hcomp_dvd
        refine ⟨q.comp (X - C (j.1 : ZMod p)), ?_⟩
        have hcomp := congrArg (fun g : (ZMod p)[X] ↦ g.comp (X - C (j.1 : ZMod p))) hq
        simp only [comp_assoc, mul_comp, pow_comp, X_comp, add_comp, C_comp, sub_add_cancel,
          comp_X] at hcomp
        exact hcomp
      have hcop : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
          (Function.onFun IsCoprime fun j : Fin d ↦ (X - C (j.1 : ZMod p)) ^ mj j) := by
        intro j₁ _ j₂ _ hne
        have hsub_ne : ((j₁.1 : ZMod p) - (j₂.1 : ZMod p)) ≠ 0 := by
          intro h0
          have heq_z : (j₁.1 : ZMod p) = (j₂.1 : ZMod p) := sub_eq_zero.mp h0
          have hv := congrArg ZMod.val heq_z
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          exact hne (Fin.ext hv)
        exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hsub_ne)).pow
      have hprod_dvd : (∏ j : Fin d, (X - C (j.1 : ZMod p)) ^ mj j) ∣ P :=
        Finset.prod_dvd_of_coprime hcop (fun j _ ↦ hdvd_each j)
      have hmonic : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          ((X - C (j.1 : ZMod p)) ^ mj j).Monic := fun j _ ↦ (monic_X_sub_C _).pow _
      have hdeg_prod : (∏ j : Fin d, (X - C (j.1 : ZMod p)) ^ mj j).natDegree =
          ∑ j : Fin d, mj j := by
        rw [natDegree_prod_of_monic _ _ hmonic]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Monic.natDegree_pow (monic_X_sub_C _), natDegree_X_sub_C, mul_one]
      have hdeg_le := natDegree_le_of_dvd hprod_dvd hP_ne
      have hdeg_lt : P.natDegree < k :=
        natDegree_polyOfCoeffs_sub_lt (hk := by omega) (f₁ := f₁) (f₂ := f₂)
      omega
  · -- Double counting incidences: every (f, e) yields a distinct incident pair (ePts f, b(e, f))
    let T := (Finset.univ : Finset ((Fin k → ZMod p) × ShapeType))
    let incSet :=
      (((Finset.univ : Finset (Fin (p ^ k))) ×ˢ (Finset.univ : Finset (Fin (p ^ k)))).filter
        fun q ↦ ∀ j : Fin d, lo q.2 j ≤ pts q.1 j ∧ pts q.1 j ≤ hi q.2 j)
    let mkBox : (Fin k → ZMod p) × ShapeType → BoxParam := fun ⟨f, e⟩ ↦
      ⟨e, fun j r ↦ (shiftPoly j f).coeff r.1⟩
    let emb : (Fin k → ZMod p) × ShapeType → Fin (p ^ k) × Fin (p ^ k) := fun t ↦
      (ePts t.1, ⟨(eBoxEquiv (mkBox t)).1, lt_of_lt_of_le (eBoxEquiv (mkBox t)).2 hbox_card⟩)
    have hemb_mem : ∀ t ∈ T, emb t ∈ incSet := by
      rintro ⟨f, e⟩ _
      simp only [incSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, emb]
      have hb : (eBoxEquiv (mkBox (f, e))).1 < Fintype.card BoxParam := (eBoxEquiv _).2
      have hsymm : eBoxEquiv.symm ⟨(eBoxEquiv (mkBox (f, e))).1, hb⟩ = mkBox (f, e) := by
        simp
      intro j
      simp only [lo, hi, hb, ↓reduceDIte, hsymm, pts, Equiv.symm_apply_apply]
      exact (hmem_real f (mkBox (f, e))).mpr (fun _ _ ↦ rfl) j
    have hemb_inj : Set.InjOn emb T := by
      rintro ⟨f₁, e₁⟩ _ ⟨f₂, e₂⟩ _ h
      have hf : f₁ = f₂ := ePts.injective (congrArg Prod.fst h)
      have hb_val : (eBoxEquiv (mkBox (f₁, e₁))).1 = (eBoxEquiv (mkBox (f₂, e₂))).1 :=
        congrArg (fun q : Fin (p ^ k) × Fin (p ^ k) ↦ q.2.1) h
      have hbp : mkBox (f₁, e₁) = mkBox (f₂, e₂) := eBoxEquiv.injective (Fin.ext hb_val)
      have he : e₁ = e₂ := congrArg Sigma.fst hbp
      exact Prod.ext hf he
    have hcard_T : T.card = p ^ k * (k + d - 2).choose (d - 1) := by
      simp only [T, Finset.card_univ, Fintype.card_prod, hcard_pts, ShapeType, Fintype.card_coe]
      rw [card_weakComps d (k - 1) (by omega)]
      congr 2; omega
    calc p ^ k * (k + d - 2).choose (d - 1) = T.card := hcard_T.symm
      _ ≤ incSet.card := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj

end FaureNet

/-! ### 3. Asymptotic `log n / log log n` Integer Point-Box Grid & Lemma 5.3(f) -/

/-- For every `n ≥ 3`, `Real.log (Real.log n) > 0`. -/
lemma log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) := by
  have h1 : (1 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact Real.log_pos h1

/-- Integer point-box `K_{2,2}`-free incidence construction in `ℝ^d` with
`Ω(n (log n / log log n)^{d - 1})` incidences. -/
theorem exists_box_grid_int (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ (pts : Fin n → (Fin d → ℤ)) (lo hi : Fin n → (Fin d → ℤ)),
        Function.Injective pts ∧
        Function.Injective (fun b ↦ (lo b, hi b)) ∧
        (∀ b j, lo b j ≤ hi b j) ∧
        (∀ i₁ i₂ b₁ b₂, i₁ ≠ i₂ → b₁ ≠ b₂ →
          (∀ j, lo b₁ j ≤ pts i₁ j ∧ pts i₁ j ≤ hi b₁ j) →
          (∀ j, lo b₂ j ≤ pts i₁ j ∧ pts i₁ j ≤ hi b₂ j) →
          (∀ j, lo b₁ j ≤ pts i₂ j ∧ pts i₂ j ≤ hi b₁ j) →
          ¬ (∀ j, lo b₂ j ≤ pts i₂ j ∧ pts i₂ j ≤ hi b₂ j)) ∧
        c * (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
          ((((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
            fun q ↦ ∀ j : Fin d, lo q.2 j ≤ pts q.1 j ∧ pts q.1 j ≤ hi q.2 j).card : ℝ) := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨1, by norm_num, fun n hn ↦ ?_⟩
    let pts : Fin n → (Fin 1 → ℤ) := fun i _ ↦ (i.1 : ℤ)
    refine ⟨pts, pts, pts, ?_, ?_, fun _ _ ↦ le_rfl, ?_, ?_⟩
    · intro i₁ i₂ h
      exact Fin.ext (Int.ofNat.inj (congrFun h 0))
    · intro b₁ b₂ h
      exact Fin.ext (Int.ofNat.inj (congrFun (congrArg Prod.fst h) 0))
    · intro i₁ i₂ b₁ b₂ hi _ h11 _ h21 _
      have e1 : (i₁.1 : ℤ) = (b₁.1 : ℤ) := le_antisymm (h11 0).2 (h11 0).1
      have e2 : (i₂.1 : ℤ) = (b₁.1 : ℤ) := le_antisymm (h21 0).2 (h21 0).1
      exact hi (Fin.ext (Int.ofNat.inj (e1.trans e2.symm)))
    · simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
      have hcard : n ≤ (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun q ↦ ∀ j : Fin 1, pts q.2 j ≤ pts q.1 j ∧ pts q.1 j ≤ pts q.2 j).card := by
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ ≤ _ := Finset.card_le_card_of_injOn (fun i ↦ (i, i))
            (fun i _ ↦ by simp [pts]) (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      exact_mod_cast hcard
  · have hd2 : 2 ≤ d := by omega
    let M : ℕ → ℕ := fun k ↦ max d ((k + d - 2).choose (d - 1))
    let N₁ : ℕ := max 16 (max ((4 * d) ^ (2 * d)) (Nat.ceil (Real.exp (6 * (d : ℝ))) + 3))
    have hN1_ge3 : 3 ≤ N₁ := by omega
    have hlog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := log_log_pos_of_three_le le_rfl
    have hlogN1_nn : 0 ≤ Real.log (N₁ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N₁ by omega))
    let cSmall : ℝ :=
      1 / ((N₁ : ℝ) * (Real.log (N₁ : ℝ) / Real.log (Real.log (3 : ℝ))) ^ (d - 1) + 1)
    let cLarge : ℝ :=
      (1 / (2 * ((d - 1).factorial : ℝ))) * (1 / (8 * (d : ℝ))) ^ (d - 1)
    have hcSmall_pos : 0 < cSmall := by positivity
    have hcLarge_pos : 0 < cLarge := by
      have : 0 < ((d - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d - 1)
      positivity
    refine ⟨min cSmall cLarge, lt_min hcSmall_pos hcLarge_pos, fun n hn ↦ ?_⟩
    by_cases hn_lt : n < N₁
    · -- Small n ∈ [3, N₁): diagonal matching gives n ≥ 1 incidences
      let pts : Fin n → (Fin d → ℤ) := fun i _ ↦ (i.1 : ℤ)
      refine ⟨pts, pts, pts, ?_, ?_, fun _ _ ↦ le_rfl, ?_, ?_⟩
      · intro i₁ i₂ h
        exact Fin.ext (Int.ofNat.inj (congrFun h ⟨0, by omega⟩))
      · intro b₁ b₂ h
        exact Fin.ext (Int.ofNat.inj (congrFun (congrArg Prod.fst h) ⟨0, by omega⟩))
      · intro i₁ i₂ b₁ b₂ hi _ h11 _ h21 _
        have e1 : (i₁.1 : ℤ) = (b₁.1 : ℤ) :=
          le_antisymm (h11 ⟨0, by omega⟩).2 (h11 ⟨0, by omega⟩).1
        have e2 : (i₂.1 : ℤ) = (b₁.1 : ℤ) :=
          le_antisymm (h21 ⟨0, by omega⟩).2 (h21 ⟨0, by omega⟩).1
        exact hi (Fin.ext (Int.ofNat.inj (e1.trans e2.symm)))
      · let inc := (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun q ↦ ∀ j : Fin d, pts q.2 j ≤ pts q.1 j ∧ pts q.1 j ≤ pts q.2 j)
        have hcard : 1 ≤ inc.card :=
          Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [inc, pts]⟩
        have hlogn_pos : 0 < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
        have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₁ : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hn_lt.le)
        have hll_ge : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
          Real.log_le_log (Real.log_pos (by norm_num))
            (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
        have hratio : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
            Real.log (N₁ : ℝ) / Real.log (Real.log (3 : ℝ)) := by
          calc Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
              ≤ Real.log (N₁ : ℝ) / Real.log (Real.log (n : ℝ)) :=
                div_le_div_of_nonneg_right hlog_le hlln_pos.le
            _ ≤ Real.log (N₁ : ℝ) / Real.log (Real.log (3 : ℝ)) :=
                div_le_div_of_nonneg_left hlogN1_nn hlog3_pos hll_ge
        have hprod_le : (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
            (N₁ : ℝ) * (Real.log (N₁ : ℝ) / Real.log (Real.log (3 : ℝ))) ^ (d - 1) :=
          mul_le_mul (by exact_mod_cast hn_lt.le)
            (pow_le_pow_left₀ (by positivity) hratio (d - 1))
            (by positivity) (by positivity)
        have h1_le : (1 : ℝ) ≤ (inc.card : ℝ) := by exact_mod_cast hcard
        have hcs : cSmall *
            ((n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) ≤ 1 := by
          dsimp only [cSmall]
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        calc min cSmall cLarge * (n : ℝ) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)
            ≤ cSmall * ((n : ℝ) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ 1 := hcs
          _ ≤ _ := h1_le
    · -- Large n ≥ N₁: q disjoint copies of the Faure (0, k, d)-net block
      push Not at hn_lt
      let Ppred : ℕ → Prop := fun j ↦ (2 * M j) ^ j ≤ n
      have h2_sat : Ppred 2 := by
        dsimp only [Ppred, M]
        have hch : (2 + d - 2).choose (d - 1) = d := by
          have : 2 + d - 2 = (d - 1) + 1 := by omega
          rw [this, Nat.choose_succ_self_right]; omega
        rw [hch, max_self]
        calc (2 * d) ^ 2 ≤ (4 * d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (4 * d) ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ N₁ := le_trans (le_max_left _ _) (le_max_right _ _)
          _ ≤ n := hn_lt
      let k : ℕ := Nat.findGreatest Ppred n
      have hk_le : (2 * M k) ^ k ≤ n :=
        Nat.findGreatest_spec (P := Ppred) (m := 2) (by omega) h2_sat
      have hk_ge2 : 2 ≤ k :=
        Nat.le_findGreatest (P := Ppred) (by omega) h2_sat
      have hk_max : n < (2 * M (k + 1)) ^ (k + 1) := by
        by_contra h
        push Not at h
        have hkn : k + 1 ≤ n := by
          have hM1 : 2 ≤ 2 * M (k + 1) := by dsimp only [M]; omega
          exact Nat.le_of_lt (calc k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
            _ ≤ (2 * M (k + 1)) ^ (k + 1) := Nat.pow_le_pow_left hM1 _
            _ ≤ n := h)
        have hle : k + 1 ≤ k := Nat.le_findGreatest (P := Ppred) hkn h
        omega
      -- Bertrand's postulate: prime p with M k < p ≤ 2 * M k
      have hMk_ne : M k ≠ 0 := by dsimp only [M]; omega
      obtain ⟨p, hp_prime, hMk_lt_p, hp_le_2Mk⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (M k) hMk_ne
      have hd_le_p : d ≤ p := le_trans (le_max_left _ _) hMk_lt_p.le
      have hch_le_p : (k + d - 2).choose (d - 1) ≤ p := le_trans (le_max_right _ _) hMk_lt_p.le
      have hpk_pos : 0 < p ^ k := pow_pos hp_prime.pos k
      have hpk_le_n : p ^ k ≤ n :=
        le_trans (Nat.pow_le_pow_left hp_le_2Mk k) hk_le
      obtain ⟨pts₀, lo₀, hi₀, hpts₀_inj, hbox₀_inj, hpts₀_lt, hbox₀_b, hK22₀, hinc₀⟩ :=
        exists_faure_block hd2 hk_ge2 hp_prime hd_le_p hch_le_p
      let q : ℕ := n / p ^ k
      have hq_pos : 1 ≤ q := Nat.div_pos hpk_le_n hpk_pos
      have hqpk_le_n : q * p ^ k ≤ n := Nat.div_mul_le_self n (p ^ k)
      have hn_le_2qpk : n ≤ 2 * (q * p ^ k) := by
        have hlt : n < (q + 1) * p ^ k := by
          have h1 := Nat.div_add_mod n (p ^ k)
          have h2 := Nat.mod_lt n hpk_pos
          have h3 : (q + 1) * p ^ k = p ^ k * q + p ^ k := by ring
          have hqdef : n / p ^ k = q := rfl
          rw [hqdef] at h1
          omega
        have : (q + 1) * p ^ k ≤ 2 * (q * p ^ k) := by
          calc (q + 1) * p ^ k ≤ (2 * q) * p ^ k := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * (q * p ^ k) := by ring
        omega
      -- Place q copies shifted along coordinate 0 by stride S = 3 * p^k + 3
      let S : ℕ := 3 * p ^ k + 3
      let pts : Fin n → (Fin d → ℤ) := fun i j ↦
        if i.1 < q * p ^ k then
          let copy := i.1 / p ^ k
          let loc : Fin (p ^ k) := ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩
          if j.1 = 0 then ((copy * S + pts₀ loc j : ℕ) : ℤ) else ((pts₀ loc j : ℕ) : ℤ)
        else
          if j.1 = 0 then -((i.1 + 1 : ℕ) : ℤ) else 0
      let lo : Fin n → (Fin d → ℤ) := fun b j ↦
        if b.1 < q * p ^ k then
          let copy := b.1 / p ^ k
          let loc : Fin (p ^ k) := ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩
          if j.1 = 0 then ((copy * S + lo₀ loc j : ℕ) : ℤ) else ((lo₀ loc j : ℕ) : ℤ)
        else
          if j.1 = 0 then -((n + b.1 + 2 : ℕ) : ℤ) else 0
      let hi : Fin n → (Fin d → ℤ) := fun b j ↦
        if b.1 < q * p ^ k then
          let copy := b.1 / p ^ k
          let loc : Fin (p ^ k) := ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩
          if j.1 = 0 then ((copy * S + hi₀ loc j : ℕ) : ℤ) else ((hi₀ loc j : ℕ) : ℤ)
        else
          if j.1 = 0 then -((n + b.1 + 2 : ℕ) : ℤ) else 0
      have hS_pos : 0 < S := by positivity
      -- Helper: pts i ∈ box b implies both are in the SAME copy t < q and local incidence holds
      have hmem_iff_copy : ∀ (i b : Fin n),
          (∀ j : Fin d, lo b j ≤ pts i j ∧ pts i j ≤ hi b j) ↔
            (i.1 < q * p ^ k ∧ b.1 < q * p ^ k ∧ i.1 / p ^ k = b.1 / p ^ k ∧
              ∀ j : Fin d, lo₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j ≤
                pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j ∧
                pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j ≤
                hi₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j) := by
        intro i b
        constructor
        · intro h
          have h0 := h ⟨0, by omega⟩
          by_cases hi_in : i.1 < q * p ^ k <;> by_cases hb_in : b.1 < q * p ^ k
          · simp only [pts, lo, hi, hi_in, hb_in, ↓reduceIte] at h0
            have hlo0 : b.1 / p ^ k * S + lo₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ ≤
                i.1 / p ^ k * S + pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ := by
              exact_mod_cast h0.1
            have hhi0 : i.1 / p ^ k * S + pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ ≤
                b.1 / p ^ k * S + hi₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ := by
              exact_mod_cast h0.2
            have hpt0_lt : pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ < S := by
              have := hpts₀_lt ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩
              dsimp only [S]; omega
            have hhi0_lt : hi₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ < S := by
              have := (hbox₀_b ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩).2
              dsimp only [S]; omega
            have hcopy_eq : i.1 / p ^ k = b.1 / p ^ k := by
              by_contra hne_c
              rcases Nat.lt_or_gt_of_ne hne_c with hlt | hgt
              · have hstep : (i.1 / p ^ k + 1) * S ≤ b.1 / p ^ k * S := Nat.mul_le_mul_right S hlt
                have : (i.1 / p ^ k + 1) * S = i.1 / p ^ k * S + S := by ring
                omega
              · have hstep : (b.1 / p ^ k + 1) * S ≤ i.1 / p ^ k * S := Nat.mul_le_mul_right S hgt
                have : (b.1 / p ^ k + 1) * S = b.1 / p ^ k * S + S := by ring
                omega
            refine ⟨hi_in, hb_in, hcopy_eq, fun j ↦ ?_⟩
            have hj := h j
            by_cases hj0 : j.1 = 0
            · simp only [pts, lo, hi, hi_in, hb_in, hj0, ↓reduceIte] at hj
              have h1 : b.1 / p ^ k * S + lo₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j ≤
                  i.1 / p ^ k * S + pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j := by
                exact_mod_cast hj.1
              have h2 : i.1 / p ^ k * S + pts₀ ⟨i.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j ≤
                  b.1 / p ^ k * S + hi₀ ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j := by
                exact_mod_cast hj.2
              rw [hcopy_eq] at h1 h2; omega
            · simp only [pts, lo, hi, hi_in, hb_in, hj0, ↓reduceIte] at hj
              exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
          · simp only [pts, lo, hi, hi_in, hb_in, ↓reduceIte] at h0; omega
          · simp only [pts, lo, hi, hi_in, hb_in, ↓reduceIte] at h0; omega
          · simp only [pts, lo, hi, hi_in, hb_in, ↓reduceIte] at h0
            have := i.2; omega
        · rintro ⟨hi_in, hb_in, hcopy_eq, hloc⟩ j
          by_cases hj0 : j.1 = 0
          · simp only [pts, lo, hi, hi_in, hb_in, hj0, ↓reduceIte, hcopy_eq]
            have := hloc j
            constructor <;> exact_mod_cast (by omega : _)
          · simp only [pts, lo, hi, hi_in, hb_in, hj0, ↓reduceIte]
            have := hloc j
            exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      refine ⟨pts, lo, hi, ?_, ?_, ?_, ?_, ?_⟩
      · -- Injectivity of pts
        intro i₁ i₂ h
        have h0 := congrFun h ⟨0, by omega⟩
        by_cases h1 : i₁.1 < q * p ^ k <;> by_cases h2 : i₂.1 < q * p ^ k
        · simp only [pts, h1, h2, ↓reduceIte] at h0
          have hnat : i₁.1 / p ^ k * S + pts₀ ⟨i₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ =
              i₂.1 / p ^ k * S + pts₀ ⟨i₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ := by
            exact_mod_cast h0
          have hlt1 : pts₀ ⟨i₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ < S := by
            have := hpts₀_lt ⟨i₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0,
              by omega⟩; dsimp only [S]; omega
          have hlt2 : pts₀ ⟨i₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ < S := by
            have := hpts₀_lt ⟨i₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0,
              by omega⟩; dsimp only [S]; omega
          have hdiv : i₁.1 / p ^ k = i₂.1 / p ^ k := by
            have := congrArg (· / S) hnat
            rw [mul_comm (i₁.1 / p ^ k) S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hlt1, add_zero,
                mul_comm (i₂.1 / p ^ k) S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hlt2,
                  add_zero] at this
            exact this
          have hpts_eq : pts₀ ⟨i₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ =
              pts₀ ⟨i₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ := by
            ext j
            have hj := congrFun h j
            by_cases hj0 : j.1 = 0
            · simp only [pts, h1, h2, hj0, ↓reduceIte, hdiv] at hj
              have : i₂.1 / p ^ k * S + pts₀ ⟨i₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j =
                  i₂.1 / p ^ k * S + pts₀ ⟨i₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j := by
                exact_mod_cast hj
              omega
            · simp only [pts, h1, h2, hj0, ↓reduceIte] at hj
              exact_mod_cast hj
          have hmod : i₁.1 % p ^ k = i₂.1 % p ^ k :=
            congrArg Fin.val (hpts₀_inj hpts_eq)
          apply Fin.ext
          rw [← Nat.div_add_mod i₁.1 (p ^ k), ← Nat.div_add_mod i₂.1 (p ^ k), hdiv, hmod]
        · simp only [pts, h1, h2, ↓reduceIte] at h0; omega
        · simp only [pts, h1, h2, ↓reduceIte] at h0; omega
        · simp only [pts, h1, h2, ↓reduceIte] at h0; exact Fin.ext (by omega)
      · -- Injectivity of (lo, hi)
        intro b₁ b₂ h
        have hlo := congrArg Prod.fst h
        have hhi := congrArg Prod.snd h
        have hlo0 := congrFun hlo ⟨0, by omega⟩
        by_cases h1 : b₁.1 < q * p ^ k <;> by_cases h2 : b₂.1 < q * p ^ k
        · simp only [lo, h1, h2, ↓reduceIte] at hlo0
          have hnat : b₁.1 / p ^ k * S + lo₀ ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ =
              b₂.1 / p ^ k * S + lo₀ ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ := by
            exact_mod_cast hlo0
          have hlt1 : lo₀ ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ < S := by
            have := hbox₀_b ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0,
              by omega⟩; dsimp only [S]; omega
          have hlt2 : lo₀ ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0, by omega⟩ < S := by
            have := hbox₀_b ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ ⟨0,
              by omega⟩; dsimp only [S]; omega
          have hdiv : b₁.1 / p ^ k = b₂.1 / p ^ k := by
            have := congrArg (· / S) hnat
            rw [mul_comm (b₁.1 / p ^ k) S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hlt1, add_zero,
                mul_comm (b₂.1 / p ^ k) S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hlt2,
                  add_zero] at this
            exact this
          have hpair : (lo₀ ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩,
              hi₀ ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩) =
              (lo₀ ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩,
              hi₀ ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩) := by
            refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
            · have hj := congrFun hlo j
              by_cases hj0 : j.1 = 0
              · simp only [lo, h1, h2, hj0, ↓reduceIte, hdiv] at hj
                have : b₂.1 / p ^ k * S + lo₀ ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j =
                    b₂.1 / p ^ k * S + lo₀ ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j := by
                  exact_mod_cast hj
                exact Nat.add_left_cancel this
              · simp only [lo, h1, h2, hj0, ↓reduceIte] at hj; exact_mod_cast hj
            · have hj := congrFun hhi j
              by_cases hj0 : j.1 = 0
              · simp only [hi, h1, h2, hj0, ↓reduceIte, hdiv] at hj
                have : b₂.1 / p ^ k * S + hi₀ ⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j =
                    b₂.1 / p ^ k * S + hi₀ ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j := by
                  exact_mod_cast hj
                exact Nat.add_left_cancel this
              · simp only [hi, h1, h2, hj0, ↓reduceIte] at hj; exact_mod_cast hj
          have hmod : b₁.1 % p ^ k = b₂.1 % p ^ k := congrArg Fin.val (hbox₀_inj hpair)
          apply Fin.ext
          rw [← Nat.div_add_mod b₁.1 (p ^ k), ← Nat.div_add_mod b₂.1 (p ^ k), hdiv, hmod]
        · simp only [lo, h1, h2, ↓reduceIte] at hlo0; omega
        · simp only [lo, h1, h2, ↓reduceIte] at hlo0; omega
        · simp only [lo, h1, h2, ↓reduceIte] at hlo0; exact Fin.ext (by omega)
      · -- lo ≤ hi
        intro b j
        by_cases hb : b.1 < q * p ^ k
        · by_cases hj0 : j.1 = 0
          · simp only [lo, hi, hb, hj0, ↓reduceIte]
            have := (hbox₀_b ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j).1
            exact_mod_cast (by omega : _)
          · simp only [lo, hi, hb, hj0, ↓reduceIte]
            exact_mod_cast (hbox₀_b ⟨b.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ j).1
        · by_cases hj0 : j.1 = 0 <;> simp [lo, hi, hb, hj0]
      · -- K_{2,2}-free
        intro i₁ i₂ b₁ b₂ hi_ne hb_ne h11 h12 h21 h22
        obtain ⟨_, _, hc11, l11⟩ := (hmem_iff_copy i₁ b₁).mp h11
        obtain ⟨_, _, hc12, l12⟩ := (hmem_iff_copy i₁ b₂).mp h12
        obtain ⟨_, _, hc21, l21⟩ := (hmem_iff_copy i₂ b₁).mp h21
        obtain ⟨_, _, hc22, l22⟩ := (hmem_iff_copy i₂ b₂).mp h22
        have hi_mod_ne : (⟨i₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ : Fin (p ^ k)) ≠
            ⟨i₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ := by
          intro hmod
          have hm : i₁.1 % p ^ k = i₂.1 % p ^ k := congrArg Fin.val hmod
          have hd : i₁.1 / p ^ k = i₂.1 / p ^ k := hc11.trans hc21.symm
          apply hi_ne; apply Fin.ext
          rw [← Nat.div_add_mod i₁.1 (p ^ k), ← Nat.div_add_mod i₂.1 (p ^ k), hd, hm]
        have hb_mod_ne : (⟨b₁.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ : Fin (p ^ k)) ≠
            ⟨b₂.1 % p ^ k, Nat.mod_lt _ hpk_pos⟩ := by
          intro hmod
          have hm : b₁.1 % p ^ k = b₂.1 % p ^ k := congrArg Fin.val hmod
          have hd : b₁.1 / p ^ k = b₂.1 / p ^ k := hc11.symm.trans hc12
          apply hb_ne; apply Fin.ext
          rw [← Nat.div_add_mod b₁.1 (p ^ k), ← Nat.div_add_mod b₂.1 (p ^ k), hd, hm]
        exact hK22₀ _ _ _ _ hi_mod_ne hb_mod_ne l11 l12 l21 l22
      · -- Incidence lower bound: q copies × (p^k * choose(k+d-2, d-1))
        let inc₀ := (((Finset.univ : Finset (Fin (p ^ k))) ×ˢ
          (Finset.univ : Finset (Fin (p ^ k)))).filter
          fun r ↦ ∀ j : Fin d, lo₀ r.2 j ≤ pts₀ r.1 j ∧ pts₀ r.1 j ≤ hi₀ r.2 j)
        let incTot := (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun r ↦ ∀ j : Fin d, lo r.2 j ≤ pts r.1 j ∧ pts r.1 j ≤ hi r.2 j)
        let emb : Fin q × (Fin (p ^ k) × Fin (p ^ k)) → Fin n × Fin n := fun ⟨t, a, b⟩ ↦
          (⟨p ^ k * t.1 + a.1, by
              have ht1 : t.1 + 1 ≤ q := t.2
              have : p ^ k * t.1 + a.1 < q * p ^ k := by
                calc p ^ k * t.1 + a.1 < p ^ k * t.1 + p ^ k := by omega
                  _ = (t.1 + 1) * p ^ k := by ring
                  _ ≤ q * p ^ k := Nat.mul_le_mul_right _ ht1
              omega⟩,
           ⟨p ^ k * t.1 + b.1, by
              have ht1 : t.1 + 1 ≤ q := t.2
              have : p ^ k * t.1 + b.1 < q * p ^ k := by
                calc p ^ k * t.1 + b.1 < p ^ k * t.1 + p ^ k := by omega
                  _ = (t.1 + 1) * p ^ k := by ring
                  _ ≤ q * p ^ k := Nat.mul_le_mul_right _ ht1
              omega⟩)
        have hemb_mem : ∀ x ∈ (Finset.univ : Finset (Fin q)) ×ˢ inc₀, emb x ∈ incTot := by
          rintro ⟨t, a, b⟩ hx
          have hab := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
          simp only [incTot, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          rw [hmem_iff_copy]
          have ht1 : t.1 + 1 ≤ q := t.2
          have ha_lt : p ^ k * t.1 + a.1 < q * p ^ k := by
            calc p ^ k * t.1 + a.1 < p ^ k * t.1 + p ^ k := by omega
              _ = (t.1 + 1) * p ^ k := by ring
              _ ≤ q * p ^ k := Nat.mul_le_mul_right _ ht1
          have hb_lt : p ^ k * t.1 + b.1 < q * p ^ k := by
            calc p ^ k * t.1 + b.1 < p ^ k * t.1 + p ^ k := by omega
              _ = (t.1 + 1) * p ^ k := by ring
              _ ≤ q * p ^ k := Nat.mul_le_mul_right _ ht1
          have hd1 : (p ^ k * t.1 + a.1) / p ^ k = t.1 := by
            rw [Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt a.2, add_zero]
          have hd2 : (p ^ k * t.1 + b.1) / p ^ k = t.1 := by
            rw [Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt b.2, add_zero]
          have hm1 : (⟨(p ^ k * t.1 + a.1) % p ^ k, Nat.mod_lt _ hpk_pos⟩ : Fin (p ^ k)) = a := by
            apply Fin.ext; dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
          have hm2 : (⟨(p ^ k * t.1 + b.1) % p ^ k, Nat.mod_lt _ hpk_pos⟩ : Fin (p ^ k)) = b := by
            apply Fin.ext; dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
          refine ⟨ha_lt, hb_lt, hd1.trans hd2.symm, fun j ↦ ?_⟩
          change lo₀ ⟨(p ^ k * t.1 + b.1) % p ^ k, _⟩ j ≤
              pts₀ ⟨(p ^ k * t.1 + a.1) % p ^ k, _⟩ j ∧
            pts₀ ⟨(p ^ k * t.1 + a.1) % p ^ k, _⟩ j ≤
              hi₀ ⟨(p ^ k * t.1 + b.1) % p ^ k, _⟩ j
          rw [hm1, hm2]
          exact hab j
        have hemb_inj : Set.InjOn emb ↑((Finset.univ : Finset (Fin q)) ×ˢ inc₀) := by
          rintro ⟨t₁, a₁, b₁⟩ _ ⟨t₂, a₂, b₂⟩ _ heq
          have h1 := congrArg (fun r : Fin n × Fin n ↦ r.1.1) heq
          have h2 := congrArg (fun r : Fin n × Fin n ↦ r.2.1) heq
          dsimp only [emb] at h1 h2
          have ht : t₁.1 = t₂.1 := by
            have := congrArg (· / p ^ k) h1
            rwa [Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt a₁.2, add_zero,
                 Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt a₂.2, add_zero] at this
          have ha : a₁.1 = a₂.1 := by
            have := congrArg (· % p ^ k) h1
            rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt a₁.2,
                 Nat.mul_add_mod, Nat.mod_eq_of_lt a₂.2] at this
          have hb : b₁.1 = b₂.1 := by
            have := congrArg (· % p ^ k) h2
            rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.2,
                 Nat.mul_add_mod, Nat.mod_eq_of_lt b₂.2] at this
          exact Prod.ext (Fin.ext ht) (Prod.ext (Fin.ext ha) (Fin.ext hb))
        have hinc_nat : q * (p ^ k * (k + d - 2).choose (d - 1)) ≤ incTot.card := by
          calc q * (p ^ k * (k + d - 2).choose (d - 1))
              ≤ q * inc₀.card := Nat.mul_le_mul_left q hinc₀
            _ = ((Finset.univ : Finset (Fin q)) ×ˢ inc₀).card := by simp
            _ ≤ incTot.card := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
        -- Asymptotic lower bound on k: k ≥ (1 / (4 * d)) * (log n / log log n)
        have h2M_ub : 2 * M (k + 1) ≤ (2 * d * (k + 1)) ^ d := by
          have hch_ub : (k + 1 + d - 2).choose (d - 1) ≤ (d * (k + 1)) ^ (d - 1) := by
            calc (k + 1 + d - 2).choose (d - 1)
                ≤ (k + 1 + d - 2) ^ (d - 1) := choose_le_pow _ _
              _ ≤ (d * (k + 1)) ^ (d - 1) := by
                  refine Nat.pow_le_pow_left ?_ (d - 1)
                  have h1 : k + 1 + d ≤ d * (k + 1) + 2 := by nlinarith [hd2, hk_ge2]
                  omega
          have hM_ub : M (k + 1) ≤ (d * (k + 1)) ^ (d - 1) := by
            dsimp only [M]
            refine max_le ?_ hch_ub
            calc d ≤ d * (k + 1) := Nat.le_mul_of_pos_right d (by omega)
              _ ≤ (d * (k + 1)) ^ (d - 1) := Nat.le_self_pow (by omega) _
          calc 2 * M (k + 1) ≤ 2 * (d * (k + 1)) ^ (d - 1) := Nat.mul_le_mul_left 2 hM_ub
            _ ≤ 2 ^ d * (d * (k + 1)) ^ d := by
                have h1 : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
                have h2 : (d * (k + 1)) ^ (d - 1) ≤ (d * (k + 1)) ^ d :=
                  Nat.pow_le_pow_right (by positivity) (by omega)
                exact Nat.mul_le_mul h1 h2
            _ = (2 * d * (k + 1)) ^ d := by rw [← mul_pow]; ring
        have hn_lt_pow : (n : ℝ) < ((2 * (d : ℝ) * ((k : ℝ) + 1)) ^ (d * (k + 1))) := by
          have hnat : n < (2 * d * (k + 1)) ^ (d * (k + 1)) := by
            calc n < (2 * M (k + 1)) ^ (k + 1) := hk_max
              _ ≤ ((2 * d * (k + 1)) ^ d) ^ (k + 1) := Nat.pow_le_pow_left h2M_ub (k + 1)
              _ = (2 * d * (k + 1)) ^ (d * (k + 1)) := (pow_mul _ _ _).symm
          exact_mod_cast hnat
        have hlog_lt : Real.log (n : ℝ) <
            (d : ℝ) * ((k : ℝ) + 1) * Real.log (2 * (d : ℝ) * ((k : ℝ) + 1)) := by
          have h1 := Real.log_lt_log (by positivity) hn_lt_pow
          rw [Real.log_pow] at h1
          push_cast at h1
          linarith
        -- Upper bound k ≤ 2 * log n from 2^k ≤ n
        have hk_le_2log : (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          have h2k_le : (2 : ℝ) ^ k ≤ (n : ℝ) := by
            have h1 : 2 ^ k ≤ (2 * M k) ^ k := Nat.pow_le_pow_left (by dsimp only [M]; omega) k
            exact_mod_cast h1.trans hk_le
          have hlog2k : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            have := Real.log_le_log (by positivity) h2k_le
            rwa [Real.log_pow] at this
          have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
            rw [Real.le_log_iff_exp_le (by norm_num)]
            have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
              rw [sq, ← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        have hlogn_ge_6d : 6 * (d : ℝ) ≤ Real.log (n : ℝ) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          have hceil : Real.exp (6 * (d : ℝ)) ≤ (Nat.ceil (Real.exp (6 * (d : ℝ))) : ℝ) :=
            Nat.le_ceil _
          have hleN1 : Nat.ceil (Real.exp (6 * (d : ℝ))) ≤ N₁ := by omega
          exact hceil.trans (by exact_mod_cast hleN1.trans hn_lt)
        have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          linarith
        have harg_le : 2 * (d : ℝ) * ((k : ℝ) + 1) ≤ 6 * (d : ℝ) * Real.log (n : ℝ) := by
          nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
        have hlog_arg : Real.log (2 * (d : ℝ) * ((k : ℝ) + 1)) ≤
            2 * Real.log (Real.log (n : ℝ)) := by
          have h1 : Real.log (2 * (d : ℝ) * ((k : ℝ) + 1)) ≤
              Real.log (6 * (d : ℝ) * Real.log (n : ℝ)) :=
            Real.log_le_log (by positivity) harg_le
          have hlogn_ne : Real.log (n : ℝ) ≠ 0 := by linarith
          rw [Real.log_mul (by positivity) hlogn_ne] at h1
          have h2 : Real.log (6 * (d : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
            Real.log_le_log (by positivity) hlogn_ge_6d
          linarith
        have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
        have hk_lb : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 4 * (d : ℝ) * (k : ℝ) := by
          rw [div_le_iff₀ hll_pos]
          have hk1_le_2k : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
            linarith
          have h1 : (d : ℝ) * ((k : ℝ) + 1) * Real.log (2 * (d : ℝ) * ((k : ℝ) + 1)) ≤
              (d : ℝ) * ((k : ℝ) + 1) * (2 * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_arg (by positivity)
          have h2 : (d : ℝ) * ((k : ℝ) + 1) * (2 * Real.log (Real.log (n : ℝ))) ≤
              (d : ℝ) * (2 * (k : ℝ)) * (2 * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_le_2k (by positivity))
              (by positivity)
          linarith
        have hksub_lb : (1 / (8 * (d : ℝ))) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ ((k - 1 : ℕ) : ℝ) := by
          have hk_half : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
            have : k ≤ 2 * (k - 1) := by omega
            exact_mod_cast this
          have : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
              8 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            calc Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
                ≤ 4 * (d : ℝ) * (k : ℝ) := hk_lb
              _ ≤ 4 * (d : ℝ) * (2 * ((k - 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hk_half (by positivity)
              _ = 8 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by ring
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        -- Combine with choose(k+d-2, d-1) ≥ (k-1)^(d-1) / (d-1)! and q*p^k ≥ n/2
        have hch_lb : ((k - 1 : ℕ) : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
            ((k + d - 2).choose (d - 1) : ℝ) := by
          have hnat := choose_ge_pow_div_factorial (k - 1) (d - 1)
          have hidx : k - 1 + (d - 1) = k + d - 2 := by omega
          rw [hidx] at hnat
          have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (d - 1)
          rw [div_le_iff₀ hfac_pos, mul_comm]
          exact_mod_cast hnat
        have hqpk_r : (n : ℝ) / 2 ≤ ((q * p ^ k : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((q * p ^ k : ℕ) : ℝ) := by exact_mod_cast hn_le_2qpk
          linarith
        have hfinal_r : cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
            ((q * (p ^ k * (k + d - 2).choose (d - 1)) : ℕ) : ℝ) := by
          have hpow : (1 / (8 * (d : ℝ))) ^ (d - 1) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
              ((k - 1 : ℕ) : ℝ) ^ (d - 1) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hksub_lb (d - 1)
          have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (d - 1)
          have hstep1 : cLarge * (n : ℝ) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) =
              ((n : ℝ) / 2) * (((1 / (8 * (d : ℝ))) ^ (d - 1) *
                (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) /
                ((d - 1).factorial : ℝ)) := by
            dsimp only [cLarge]; field_simp [hfac_pos.ne']
          rw [hstep1]
          have hstep2 : ((1 / (8 * (d : ℝ))) ^ (d - 1) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) /
              ((d - 1).factorial : ℝ) ≤ ((k + d - 2).choose (d - 1) : ℝ) :=
            le_trans (div_le_div_of_nonneg_right hpow hfac_pos.le) hch_lb
          calc ((n : ℝ) / 2) * (((1 / (8 * (d : ℝ))) ^ (d - 1) *
                (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) /
                ((d - 1).factorial : ℝ))
              ≤ ((q * p ^ k : ℕ) : ℝ) * ((k + d - 2).choose (d - 1) : ℝ) :=
                mul_le_mul hqpk_r hstep2 (by positivity) (by positivity)
            _ = ((q * (p ^ k * (k + d - 2).choose (d - 1)) : ℕ) : ℝ) := by
                push_cast; ring
        calc min cSmall cLarge * (n : ℝ) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)
            ≤ cLarge * (n : ℝ) *
              (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
                (by positivity)
          _ ≤ ((q * (p ^ k * (k + d - 2).choose (d - 1)) : ℕ) : ℝ) := hfinal_r
          _ ≤ (incTot.card : ℝ) := by exact_mod_cast hinc_nat

/-- **Lemma 5.3(f)** (`lem:K22`, `main.tex:854-855`): for every `d ≥ 1`, there exists `c > 0`
such that for every `n ≥ 3`, there exist `n` distinct points and `n` distinct axis-aligned boxes
in `ℝ^d` whose incidence graph is `K_{2,2}`-free and has at least
`c * n * (log n / log log n)^{d - 1}` edges. -/
theorem lem_K22_f (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ (P : Fin n → EuclideanSpace ℝ (Fin d)) (B : Fin n → AxisAlignedBox d),
        Function.Injective P ∧ Function.Injective B ∧
        IsK22Free (incidenceGraph P (fun j ↦ (B j).toSet)) ∧
        c * (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
          ((incidenceGraph P (fun j ↦ (B j).toSet)).edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, hgrid⟩ := exists_box_grid_int d hd
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨pts, lo, hi, hpts_inj, hbox_inj, hle, hK22, hinc⟩ := hgrid n hn
  let P : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun j ↦ (pts i j : ℝ))
  let B : Fin n → AxisAlignedBox d := fun b ↦
    { lo := fun j ↦ (lo b j : ℝ)
      hi := fun j ↦ (hi b j : ℝ)
      le := fun j ↦ Int.cast_le.mpr (hle b j) }
  have hmem_iff : ∀ i b, P i ∈ (B b).toSet ↔
      ∀ j : Fin d, lo b j ≤ pts i j ∧ pts i j ≤ hi b j := fun i b ↦ by
    simp only [AxisAlignedBox.mem_toSet, P, B, Int.cast_le]
  refine ⟨P, B, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    exact hpts_inj (funext fun j ↦ Int.cast_injective (congrFun (congrArg WithLp.ofLp h) j))
  · intro b₁ b₂ h
    have hlo : lo b₁ = lo b₂ := funext fun j ↦
      Int.cast_injective (congrFun (congrArg AxisAlignedBox.lo h) j)
    have hhi : hi b₁ = hi b₂ := funext fun j ↦
      Int.cast_injective (congrFun (congrArg AxisAlignedBox.hi h) j)
    exact hbox_inj (Prod.ext hlo hhi)
  · rw [incidenceGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
    intro i₁ i₂ b₁ b₂ hi_ne hb_ne h11 h12 h21 h22
    rw [hmem_iff] at h11 h12 h21 h22
    exact hK22 i₁ i₂ b₁ b₂ hi_ne hb_ne h11 h12 h21 h22
  · classical
    rw [incidenceGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
    have hfilt :
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun q ↦ P q.1 ∈ (B q.2).toSet) =
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun q ↦ ∀ j : Fin d, lo q.2 j ≤ pts q.1 j ∧ pts q.1 j ≤ hi q.2 j) := by
      ext ⟨i, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hmem_iff]
    rw [hfilt]
    exact hinc


end Papers.arxiv_2504_05861
