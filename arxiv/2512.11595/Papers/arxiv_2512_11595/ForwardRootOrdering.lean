module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Papers.arxiv_2512_11595.ForwardWronskian

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root Ordering and Linear Factorization on the Forward Farey Tree (`arXiv:2512.11595`)

Formalizes Proposition 2.7 (`\label{prop: root ordering}`) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`), proved
under standard Lean axioms.

## Main declarations

* `IsAlternatingRootOrdering`, `forwardVertex_rootOrdering`, `vertexPoles`, `vertexRoots`:
  Exact full linear factorization over `ℝ`, root simplicity, and strict interlacing
  `s₀ < r₀ < ... < sₙ₋₁ < rₙ₋₁ ≤ 0` with `s₀ ≤ -1` (reverse indexing of `sₙ < ... < r₁`).
* `evalForwardTree_eq_prod_div`, `splits_fst_forwardVertex`, `splits_snd_forwardVertex`,
  `disjoint_roots_forwardVertex`, `nonpos_roots_forwardVertex`: Product formula and root
  separation properties.
* `strictMonoOn_add_evalForwardTree_Iio`, `strictMonoOn_add_evalForwardTree_Ioo`,
  `strictMonoOn_add_evalForwardTree_Ioi`: Strict monotonicity of `x ↦ x + evalForwardTree x w` on
  each pole-free open interval.
-/

public section

namespace Papers.arxiv_2512_11595

open Polynomial Filter Set
open scoped Topology

/-! ### Proposition 2.7: Root ordering, linear factorization, and pole-free monotonicity -/

/-- Exact linear factorization over `ℝ` and alternating root ordering `s₀ < r₀ < ... ≤ 0`
(reverse of the paper's `sₙ < rₙ < ... < s₁ < r₁ ≤ 0`). -/
def IsAlternatingRootOrdering {n : ℕ} (hn : 1 ≤ n) (pq : ℤ[X] × ℤ[X])
    (s r : Fin n → ℝ) : Prop :=
  pq.1.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)) ∧
  pq.2.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (s i)) ∧
  s ⟨0, hn⟩ ≤ -1 ∧
  (∀ i : Fin n, s i < r i) ∧
  (∀ i : Fin n, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩) ∧
  r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 0

theorem IsAlternatingRootOrdering_def :
    @IsAlternatingRootOrdering = fun n hn pq s r ↦
      pq.1.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)) ∧
      pq.2.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (s i)) ∧
      s ⟨0, hn⟩ ≤ -1 ∧
      (∀ i : Fin n, s i < r i) ∧
      (∀ i : Fin n, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩) ∧
      r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 0 := by rfl

theorem IsAlternatingRootOrdering_iff {n : ℕ} (hn : 1 ≤ n) (pq : ℤ[X] × ℤ[X])
    (s r : Fin n → ℝ) :
    IsAlternatingRootOrdering hn pq s r ↔
      pq.1.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)) ∧
      pq.2.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (s i)) ∧
      s ⟨0, hn⟩ ≤ -1 ∧
      (∀ i : Fin n, s i < r i) ∧
      (∀ i : Fin n, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩) ∧
      r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 0 := by
  rw [IsAlternatingRootOrdering_def]

theorem strictMono_of_step {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ i : Fin n, (hi : i.1 + 1 < n) → f i < f ⟨i.1 + 1, hi⟩) : StrictMono f := by
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; change i < j at hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hij' | rfl
    · exact lt_trans (ih (Nat.lt_trans (Nat.lt_succ_self _) hj) hij')
        (hstep ⟨j, Nat.lt_trans (Nat.lt_succ_self _) hj⟩ hj)
    · exact hstep ⟨i, hi⟩ hj

private theorem strictMono_poles_and_roots {n : ℕ} {hn : 1 ≤ n} {pq : ℤ[X] × ℤ[X]}
    {s r : Fin n → ℝ} (h : IsAlternatingRootOrdering hn pq s r) :
    StrictMono s ∧ StrictMono r := by
  obtain ⟨_, _, _, hsr, hrs, _⟩ := (IsAlternatingRootOrdering_iff hn pq s r).mp h
  exact ⟨strictMono_of_step fun i hi ↦ lt_trans (hsr i) (hrs i hi),
    strictMono_of_step fun i hi ↦ lt_trans (hrs i hi) (hsr ⟨i.1 + 1, hi⟩)⟩

theorem eq_of_strictMono_range_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : StrictMono a) (hb : StrictMono b)
    (himg : ∀ x : ℝ, (∃ i : Fin n, x = a i) ↔ ∃ i : Fin n, x = b i) : a = b := by
  have hlt : ∀ k : ℕ, ∀ hk : k < n, a ⟨k, hk⟩ = b ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨j, hj⟩ := (himg (a ⟨k, hk⟩)).mp ⟨⟨k, hk⟩, rfl⟩
      have hkj : k ≤ j.1 := by
        by_contra hlt'
        have hlt'' : j.1 < k := Nat.lt_of_not_ge hlt'
        have hlt_a : a j < a ⟨k, hk⟩ := ha (Fin.lt_def.mpr hlt'')
        have hja : a j = a ⟨j.1, j.2⟩ := rfl
        rw [hja, ih j.1 hlt'' j.2] at hlt_a
        exact absurd hj hlt_a.ne'
      obtain ⟨i, hi⟩ := (himg (b ⟨k, hk⟩)).mpr ⟨⟨k, hk⟩, rfl⟩
      have hki : k ≤ i.1 := by
        by_contra hlt'
        have hlt'' : i.1 < k := Nat.lt_of_not_ge hlt'
        have hlt_b : b i < b ⟨k, hk⟩ := hb (Fin.lt_def.mpr hlt'')
        have hib : b i = b ⟨i.1, i.2⟩ := rfl
        rw [hib, ← ih i.1 hlt'' i.2] at hlt_b
        exact absurd hi hlt_b.ne'
      have ha_le : a ⟨k, hk⟩ ≤ a i := ha.monotone (Fin.le_def.mpr hki)
      have hb_le : b ⟨k, hk⟩ ≤ b j := hb.monotone (Fin.le_def.mpr hkj)
      exact le_antisymm (hi ▸ ha_le) (hj ▸ hb_le)
  ext i; exact hlt i.1 i.2

theorem IsAlternatingRootOrdering.unique {n : ℕ} {hn : 1 ≤ n} {pq : ℤ[X] × ℤ[X]}
    {s₁ r₁ s₂ r₂ : Fin n → ℝ} (h₁ : IsAlternatingRootOrdering hn pq s₁ r₁)
    (h₂ : IsAlternatingRootOrdering hn pq s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  have hs1 := (strictMono_poles_and_roots h₁).1
  have hr1 := (strictMono_poles_and_roots h₁).2
  have hs2 := (strictMono_poles_and_roots h₂).1
  have hr2 := (strictMono_poles_and_roots h₂).2
  obtain ⟨hp1, hq1, _⟩ := (IsAlternatingRootOrdering_iff hn pq s₁ r₁).mp h₁
  obtain ⟨hp2, hq2, _⟩ := (IsAlternatingRootOrdering_iff hn pq s₂ r₂).mp h₂
  have hsr : ∀ x : ℝ, (∃ i, x = s₁ i) ↔ (∃ i, x = s₂ i) := fun x ↦ by
    have hqeq : (∏ i : Fin n, (X - C (s₁ i))).eval x = 0 ↔
        (∏ i : Fin n, (X - C (s₂ i))).eval x = 0 := by rw [← hq1, ← hq2]
    simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using hqeq
  have hrr : ∀ x : ℝ, (∃ i, x = r₁ i) ↔ (∃ i, x = r₂ i) := fun x ↦ by
    have hpeq : (∏ i : Fin n, (X - C (r₁ i))).eval x = 0 ↔
        (∏ i : Fin n, (X - C (r₂ i))).eval x = 0 := by rw [← hp1, ← hp2]
    simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using hpeq
  exact ⟨eq_of_strictMono_range_eq hs1 hs2 hsr, eq_of_strictMono_range_eq hr1 hr2 hrr⟩

theorem exists_root_Ioo_of_mul_neg (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hmul : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  have hne_a : p.eval a ≠ 0 := fun h ↦ by simp [h] at hmul
  have hne_b : p.eval b ≠ 0 := fun h ↦ by simp [h] at hmul
  have hmem : ∃ c ∈ Set.Icc a b, p.eval c = 0 := by
    rcases mul_neg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le p.continuous.continuousOn ⟨ha.le, hb.le⟩
  obtain ⟨c, hc, hc0⟩ := hmem
  exact ⟨c, ⟨lt_of_le_of_ne hc.1 (fun h ↦ hne_a (h ▸ hc0)),
    lt_of_le_of_ne hc.2 (fun h ↦ hne_b (h.symm ▸ hc0))⟩, hc0⟩

private theorem exists_neg_bound_sign_pos {p : ℝ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (M : ℝ) : ∃ R : ℝ, R < M ∧ 0 < (-1 : ℝ) ^ p.natDegree * p.eval R := by
  let g : ℝ[X] := C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X)
  have hcomp_deg : (p.comp (-X)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  have hne : (-1 : ℝ) ^ p.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
  have hg_deg : g.natDegree = p.natDegree := by
    rw [show g = C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X) from rfl,
      Polynomial.natDegree_C_mul hne, hcomp_deg]
  have hcomp_lead : (p.comp (-X)).leadingCoeff = (-1 : ℝ) ^ p.natDegree := by
    rw [Polynomial.leadingCoeff_comp (by simp), hp.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
  have hg_lead : g.leadingCoeff = 1 := by
    rw [show g = C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X) from rfl,
      Polynomial.leadingCoeff_C_mul_of_isUnit ((isUnit_one.neg).pow _), hcomp_lead, ← mul_pow]
    norm_num
  have hg_pos_deg : 0 < g.degree := by
    rw [Polynomial.degree_eq_natDegree
      (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hg_deg; omega)]
    exact_mod_cast (by omega : 0 < g.natDegree)
  have hev := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hg_pos_deg
    (hg_lead ▸ zero_le_one)) (eventually_gt_atTop 0)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let T := max N (1 - M)
  refine ⟨-T, by linarith [le_max_right N (1 - M)], ?_⟩
  simpa [g, Polynomial.eval_comp] using hN T (le_max_left N (1 - M))

theorem pos_neg_one_pow_mul_prod {n : ℕ} (k : ℕ) (hk : k ≤ n) (f : Fin n → ℝ)
    (hpos : ∀ i : Fin n, i.1 < n - k → 0 < f i)
    (hneg : ∀ i : Fin n, n - k ≤ i.1 → f i < 0) :
    0 < (-1 : ℝ) ^ k * ∏ i : Fin n, f i := by
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1)).card = k := by
    have hsub : Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < n - k) := by ext i; simp [not_lt]
    have hcompl : (Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k)).card = n - k := by
      have himg : Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k) =
          (Finset.range (n - k)).attach.map
            ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.sub_le n k)⟩,
              fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨m, hm, hmi⟩ ↦ hmi ▸ hm⟩
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.1 < n - k)
    rw [← hsub, hcompl, Finset.card_univ, Fintype.card_fin] at hsum; omega
  have hpow : (-1 : ℝ) ^ k = ∏ i : Fin n, (if n - k ≤ i.1 then (-1 : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ ↦ ?_
  by_cases hi : n - k ≤ i.1
  · simp only [hi, ↓reduceIte, neg_mul, one_mul, neg_pos]; exact hneg i hi
  · simp only [hi, ↓reduceIte, one_mul]; exact hpos i (Nat.lt_of_not_ge hi)

private theorem prod_X_sub_C_eq_of_monic_of_natDegree_eq {m : ℕ} {f : ℝ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = m) {a : Fin m → ℝ} (ha : StrictMono a)
    (hroot : ∀ i : Fin m, f.eval (a i) = 0) :
    f = ∏ i : Fin m, (X - C (a i)) := by
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin m))
      (Function.onFun IsCoprime fun i ↦ X - C (a i)) := by
    intro i _ j _ hij
    have hne : a j - a i ≠ 0 := sub_ne_zero.mpr (ha.injective.ne hij).symm
    refine ⟨C (a j - a i)⁻¹, -C (a j - a i)⁻¹, ?_⟩
    calc C (a j - a i)⁻¹ * (X - C (a i)) + (-C (a j - a i)⁻¹) * (X - C (a j))
        = C (a j - a i)⁻¹ * C (a j - a i) := by rw [C_sub]; ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hne, C_1]
  have hdvd : (∏ i : Fin m, (X - C (a i))) ∣ f :=
    Finset.prod_dvd_of_coprime hcop fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot i)
  have hpmonic : (∏ i : Fin m, (X - C (a i))).Monic := Polynomial.monic_prod_X_sub_C a Finset.univ
  have hpdeg : (∏ i : Fin m, (X - C (a i))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (a i))]
    simp
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hpmonic hf hdvd (hdeg.trans hpdeg.symm).le

private theorem choose_roots_in_intervals {m : ℕ} {Q' : ℝ[X]} (hf : Q'.Monic)
    (hdeg : Q'.natDegree = m) (a b : Fin m → ℝ) (hab : ∀ k : Fin m, a k < b k)
    (hstep : ∀ k : Fin m, (hk : k.1 + 1 < m) → b k ≤ a ⟨k.1 + 1, hk⟩)
    (hmul : ∀ k : Fin m, Q'.eval (a k) * Q'.eval (b k) < 0) :
    ∃ s' : Fin m → ℝ,
      Q' = ∏ i : Fin m, (X - C (s' i)) ∧ ∀ k : Fin m, s' k ∈ Set.Ioo (a k) (b k) := by
  have hex : ∀ k : Fin m, ∃ c ∈ Set.Ioo (a k) (b k), Q'.eval c = 0 :=
    fun k ↦ exists_root_Ioo_of_mul_neg Q' (hab k) (hmul k)
  choose s' hs'_mem hs'_eval using hex
  have hs'_mono : StrictMono s' := strictMono_of_step fun k hk ↦
    (hs'_mem k).2.trans_le ((hstep k hk).trans (hs'_mem ⟨k.1 + 1, hk⟩).1.le)
  exact ⟨s', prod_X_sub_C_eq_of_monic_of_natDegree_eq hf hdeg hs'_mono hs'_eval, hs'_mem⟩

theorem mul_neg_of_pow_sign_pos {x y : ℝ} {k : ℕ}
    (hx : 0 < (-1 : ℝ) ^ (k + 1) * x) (hy : 0 < (-1 : ℝ) ^ k * y) : x * y < 0 := by
  rw [pow_succ'] at hx
  have hprod := mul_pos hx hy
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  nlinarith [hneg]

theorem eval_prod_sign_at_s {n : ℕ} {P : ℝ[X]} {s r : Fin n → ℝ}
    (hs_mono : StrictMono s) (hr_mono : StrictMono r) (hsr : ∀ i, s i < r i)
    (hrs : ∀ i, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩)
    (hP : P = ∏ i : Fin n, (X - C (r i))) (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - i.1) * P.eval (s i) := by
  simp only [hP, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine pos_neg_one_pow_mul_prod (n - i.1) (Nat.sub_le n i.1) (fun k ↦ s i - r k) ?_ ?_
  · intro k hk
    have hki : k.1 < i.1 := by omega
    have hss := hs_mono.monotone (Fin.le_def.mpr hki : ⟨k.1 + 1, by omega⟩ ≤ i)
    linarith [hrs k (by omega)]
  · intro k hk
    have hri := hr_mono.monotone (Fin.le_def.mpr (by omega : i.1 ≤ k.1) : i ≤ k)
    linarith [hsr i]

theorem eval_prod_sign_at_r {n : ℕ} {Q : ℝ[X]} {s r : Fin n → ℝ}
    (hs_mono : StrictMono s) (hsr : ∀ i, s i < r i)
    (hrs : ∀ i, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩)
    (hQ : Q = ∏ i : Fin n, (X - C (s i))) (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - i.1) * Q.eval (r i) := by
  simp only [hQ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine pos_neg_one_pow_mul_prod (n - 1 - i.1) (by omega) (fun k ↦ r i - s k) ?_ ?_
  · intro k hk
    have hsk := hs_mono.monotone (Fin.le_def.mpr (by omega : k.1 ≤ i.1) : k ≤ i)
    linarith [hsr i]
  · intro k hk
    have hi : i.1 + 1 < n := by omega
    have hsk := hs_mono.monotone (Fin.le_def.mpr (by omega : i.1 + 1 ≤ k.1) :
      ⟨i.1 + 1, hi⟩ ≤ k)
    linarith [hrs i hi]

private theorem exists_poles_step_zero {n : ℕ} (hn : 1 ≤ n) {p q : ℤ[X]}
    (hp0 : p.eval 0 = 0) (hq_monic : (q + p.divX).Monic) (hq_deg : (q + p.divX).natDegree = n)
    {s r : Fin n → ℝ} (hs_mono : StrictMono s) (hr_mono : StrictMono r)
    (hsr : ∀ i : Fin n, s i < r i)
    (hrs : ∀ i : Fin n, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩)
    (hr_last : r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0)
    (hP : p.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)))
    (hQ : q.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (s i))) :
    ∃ s' : Fin n → ℝ,
      (q + p.divX).map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (s' i)) ∧
      s' ⟨0, hn⟩ < s ⟨0, hn⟩ ∧
      (∀ i : Fin n, (hi : i.1 + 1 < n) →
        r i < s' ⟨i.1 + 1, hi⟩ ∧ s' ⟨i.1 + 1, hi⟩ < s ⟨i.1 + 1, hi⟩) := by
  let Q' := (q + p.divX).map (Int.castRingHom ℝ)
  have hQ'_monic : Q'.Monic := hq_monic.map (Int.castRingHom ℝ)
  have hQ'_deg : Q'.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hq_deg]
  have hXQ' : X * Q' = X * (q.map (Int.castRingHom ℝ)) + p.map (Int.castRingHom ℝ) := by
    have hmap : X * (q + p.divX) = X * q + p := by
      calc X * (q + p.divX) = X * q + X * p.divX := by ring
        _ = X * q + p := by rw [X_mul_divX_eq_of_eval_zero hp0]
    simpa [Q'] using congrArg (Polynomial.map (Int.castRingHom ℝ)) hmap
  have hQ'_eval_s : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - i.1) * Q'.eval (s i) := fun i ↦ by
    have hsi_neg : s i < 0 := lt_of_lt_of_le (lt_of_lt_of_le (hsr i)
      (hr_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2) :
        i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))) hr_last.le
    have hmul := congrArg (Polynomial.eval (s i)) hXQ'
    have hQs : (q.map (Int.castRingHom ℝ)).eval (s i) = 0 := by
      rw [hQ, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hQs, mul_zero,
      zero_add] at hmul
    have hPs := eval_prod_sign_at_s hs_mono hr_mono hsr hrs hP i
    rw [← hmul, show n - i.1 = (n - 1 - i.1) + 1 from by omega, pow_succ'] at hPs
    exact pos_of_mul_pos_right (show 0 < (-s i) * ((-1 : ℝ) ^ (n - 1 - i.1) * Q'.eval (s i)) by
      linarith [hPs]) (by linarith)
  have hQ'_eval_r : ∀ i : Fin n, i.1 + 1 < n → 0 < (-1 : ℝ) ^ (n - 1 - i.1) * Q'.eval (r i) := by
    intro i hi
    have hri_neg : r i < 0 := hr_last ▸ hr_mono (Fin.lt_def.mpr (by dsimp only; omega) :
      i < ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    have hmul := congrArg (Polynomial.eval (r i)) hXQ'
    have hPr : (p.map (Int.castRingHom ℝ)).eval (r i) = 0 := by
      rw [hP, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hPr, add_zero] at hmul
    rw [mul_left_cancel₀ hri_neg.ne hmul]
    exact eval_prod_sign_at_r hs_mono hsr hrs hQ i
  obtain ⟨R, hR_lt, hR_pos⟩ := exists_neg_bound_sign_pos hQ'_monic (hQ'_deg ▸ hn) (s ⟨0, hn⟩)
  let a : Fin n → ℝ := fun k ↦ if hk : k.1 = 0 then R else r ⟨k.1 - 1, by omega⟩
  have ha_lt : ∀ k : Fin n, a k < s k := fun k ↦ by
    by_cases hk : k.1 = 0
    · dsimp only [a]; rw [dite_eq_left hk]; simpa [show k = ⟨0, hn⟩ from Fin.ext hk] using hR_lt
    · dsimp only [a]; rw [dite_eq_right hk]
      have hsucc : k.1 - 1 + 1 < n := by omega
      have h := hrs ⟨k.1 - 1, by omega⟩ hsucc
      simpa [show (⟨k.1 - 1 + 1, hsucc⟩ : Fin n) = k from Fin.ext (by dsimp only; omega)] using h
  have ha_step : ∀ k : Fin n, (hk : k.1 + 1 < n) → s k ≤ a ⟨k.1 + 1, hk⟩ := fun k hk ↦ by
    have hne0 : (⟨k.1 + 1, hk⟩ : Fin n).1 ≠ 0 := by dsimp only; omega
    dsimp only [a]; rw [dite_eq_right hne0]
    have hkeq : (⟨(⟨k.1 + 1, hk⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = k := by
      ext; dsimp only; omega
    rw [hkeq]; exact (hsr k).le
  have hmul : ∀ k : Fin n, Q'.eval (a k) * Q'.eval (s k) < 0 := fun k ↦ by
    by_cases hk : k.1 = 0
    · have ha0 : a k = R := by dsimp only [a]; exact dite_eq_left hk
      have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
      have h1 : 0 < (-1 : ℝ) ^ (n - 1 + 1) * Q'.eval (a k) := by
        rw [ha0, Nat.sub_add_cancel hn, ← hQ'_deg]; exact hR_pos
      have h2 := hQ'_eval_s ⟨0, hn⟩
      simp only [Nat.sub_zero] at h2
      rw [hk0]; rw [hk0] at h1; exact mul_neg_of_pow_sign_pos h1 h2
    · have hak : a k = r ⟨k.1 - 1, by omega⟩ := by dsimp only [a]; exact dite_eq_right hk
      have h1 := hQ'_eval_r ⟨k.1 - 1, by omega⟩ (by dsimp only; omega)
      have h2 := hQ'_eval_s k
      dsimp only at h1
      rw [show n - 1 - (k.1 - 1) = (n - 1 - k.1) + 1 from by omega] at h1
      rw [hak]; exact mul_neg_of_pow_sign_pos h1 h2
  obtain ⟨s', hQ', hs'_mem⟩ := choose_roots_in_intervals hQ'_monic hQ'_deg a s ha_lt ha_step hmul
  refine ⟨s', hQ', (hs'_mem ⟨0, hn⟩).2, fun i hi ↦ ?_⟩
  have hmem := hs'_mem ⟨i.1 + 1, hi⟩
  have hne0 : (⟨i.1 + 1, hi⟩ : Fin n).1 ≠ 0 := by dsimp only; omega
  dsimp only [a] at hmem; rw [dite_eq_right hne0] at hmem
  have hieq : (⟨(⟨i.1 + 1, hi⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = i := by
    ext; dsimp only; omega
  rwa [hieq] at hmem

private theorem exists_poles_step_nonzero {n : ℕ} (hn : 1 ≤ n) {p q : ℤ[X]}
    (hq_monic : (X * q + p).Monic) (hq_deg : (X * q + p).natDegree = n + 1)
    {s r : Fin n → ℝ} (hs_mono : StrictMono s) (hr_mono : StrictMono r)
    (hsr : ∀ i : Fin n, s i < r i)
    (hrs : ∀ i : Fin n, (hi : i.1 + 1 < n) → r i < s ⟨i.1 + 1, hi⟩)
    (hr_last : r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < 0)
    (hP : p.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)))
    (hQ : q.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (s i))) :
    ∃ s' : Fin (n + 1) → ℝ,
      (X * q + p).map (Int.castRingHom ℝ) = ∏ i : Fin (n + 1), (X - C (s' i)) ∧
      s' 0 < s ⟨0, hn⟩ ∧
      (∀ i : Fin n, (hi : i.1 + 1 < n) →
        r i < s' ⟨i.1 + 1, by omega⟩ ∧ s' ⟨i.1 + 1, by omega⟩ < s ⟨i.1 + 1, hi⟩) ∧
      r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < s' ⟨n, Nat.lt_succ_self n⟩ ∧
      s' ⟨n, Nat.lt_succ_self n⟩ < 0 := by
  let Q' := (X * q + p).map (Int.castRingHom ℝ)
  have hQ'_monic : Q'.Monic := hq_monic.map (Int.castRingHom ℝ)
  have hQ'_deg : Q'.natDegree = n + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hq_deg]
  have hQ'_eq : Q' = X * (q.map (Int.castRingHom ℝ)) + p.map (Int.castRingHom ℝ) := by simp [Q']
  have hQ'_eval_s : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - i.1) * Q'.eval (s i) := fun i ↦ by
    have hQs : (q.map (Int.castRingHom ℝ)).eval (s i) = 0 := by
      rw [hQ, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hQ'_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hQs, mul_zero,
      zero_add]
    exact eval_prod_sign_at_s hs_mono hr_mono hsr hrs hP i
  have hQ'_eval_r : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - i.1) * Q'.eval (r i) := fun i ↦ by
    have hri_neg : r i < 0 := lt_of_le_of_lt
      (hr_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2) :
        i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) hr_last
    have hPr : (p.map (Int.castRingHom ℝ)).eval (r i) = 0 := by
      rw [hP, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hQ'_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hPr, add_zero,
      show n - i.1 = (n - 1 - i.1) + 1 from by omega, pow_succ']
    have hQr := eval_prod_sign_at_r hs_mono hsr hrs hQ i
    linarith [mul_pos (by linarith : 0 < -r i) hQr]
  have hQ'_eval_zero : 0 < Q'.eval 0 := by
    rw [hQ'_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, zero_add,
      hP, Polynomial.eval_prod]
    refine Finset.prod_pos fun k _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hle : r k ≤ r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      hr_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))
    linarith
  obtain ⟨R, hR_lt, hR_pos⟩ :=
    exists_neg_bound_sign_pos hQ'_monic (hQ'_deg ▸ Nat.le_add_left 1 n) (s ⟨0, hn⟩)
  let a : Fin (n + 1) → ℝ := fun k ↦ if hk : k.1 = 0 then R else r ⟨k.1 - 1, by omega⟩
  let b : Fin (n + 1) → ℝ := fun k ↦ if hk : k.1 < n then s ⟨k.1, hk⟩ else 0
  have hab : ∀ k : Fin (n + 1), a k < b k := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · have hk_lt : k.1 < n := by omega
      dsimp only [a, b]; rw [dite_eq_left hk0, dite_eq_left hk_lt]
      simpa [show (⟨k.1, hk_lt⟩ : Fin n) = ⟨0, hn⟩ from Fin.ext hk0] using hR_lt
    · by_cases hkn : k.1 < n
      · dsimp only [a, b]; rw [dite_eq_right hk0, dite_eq_left hkn]
        have hsucc : k.1 - 1 + 1 < n := by omega
        have h := hrs ⟨k.1 - 1, by omega⟩ hsucc
        convert h using 2
        exact Fin.ext (by dsimp only; omega)
      · have hk_eq : k.1 - 1 = n - 1 := by omega
        dsimp only [a, b]; rw [dite_eq_right hk0, dite_eq_right hkn]
        simpa [show (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
          Fin.ext hk_eq] using hr_last
  have hstep : ∀ k : Fin (n + 1), (hk : k.1 + 1 < n + 1) → b k ≤ a ⟨k.1 + 1, hk⟩ := fun k hk ↦ by
    have hkn : k.1 < n := by omega
    have hne0 : (⟨k.1 + 1, hk⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp only; omega
    dsimp only [a, b]; rw [dite_eq_left hkn, dite_eq_right hne0]
    have hkeq : (⟨(⟨k.1 + 1, hk⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = ⟨k.1, hkn⟩ := by
      ext; dsimp only; omega
    rw [hkeq]; exact (hsr ⟨k.1, hkn⟩).le
  have hmul : ∀ k : Fin (n + 1), Q'.eval (a k) * Q'.eval (b k) < 0 := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · have ha0 : a k = R := by dsimp only [a]; exact dite_eq_left hk0
      have hb0 : b k = s ⟨0, hn⟩ := by
        have hk_lt : k.1 < n := by omega
        dsimp only [b]; rw [dite_eq_left hk_lt]; congr 1; ext; omega
      have h1 : 0 < (-1 : ℝ) ^ (n + 1) * Q'.eval (a k) := by rw [ha0, ← hQ'_deg]; exact hR_pos
      have h2 := hQ'_eval_s ⟨0, hn⟩
      simp only [Nat.sub_zero] at h2
      rw [hb0]; exact mul_neg_of_pow_sign_pos h1 h2
    · by_cases hkn : k.1 < n
      · have hak : a k = r ⟨k.1 - 1, by omega⟩ := by dsimp only [a]; exact dite_eq_right hk0
        have hbk : b k = s ⟨k.1, hkn⟩ := by dsimp only [b]; exact dite_eq_left hkn
        have h1 := hQ'_eval_r ⟨k.1 - 1, by omega⟩
        have h2 := hQ'_eval_s ⟨k.1, hkn⟩
        dsimp only at h1 h2
        rw [show n - (k.1 - 1) = (n - k.1) + 1 from by omega] at h1
        rw [hak, hbk]; exact mul_neg_of_pow_sign_pos h1 h2
      · have hk_eq : k.1 = n := by omega
        have hak : a k = r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
          dsimp only [a]; rw [dite_eq_right hk0]; congr 1; ext; dsimp only; omega
        have hbk : b k = 0 := by dsimp only [b]; exact dite_eq_right hkn
        have h1 := hQ'_eval_r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        dsimp only at h1
        rw [show n - (n - 1) = 0 + 1 from by omega] at h1
        have h2 : 0 < (-1 : ℝ) ^ 0 * Q'.eval 0 := by simpa using hQ'_eval_zero
        rw [hak, hbk]; exact mul_neg_of_pow_sign_pos h1 h2
  obtain ⟨s', hQ', hs'_mem⟩ := choose_roots_in_intervals hQ'_monic hQ'_deg a b hab hstep hmul
  have hn_ne : n ≠ 0 := by omega
  refine ⟨s', hQ', ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · have hb0 : b 0 = s ⟨0, hn⟩ := dite_eq_left hn
    exact hb0 ▸ (hs'_mem 0).2
  · have hmem := hs'_mem ⟨i.1 + 1, by omega⟩
    have hne0 : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp only; omega
    dsimp only [a, b] at hmem
    rw [dite_eq_right hne0, dite_eq_left hi] at hmem
    have heq : (⟨(⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = i := by
      ext; dsimp only; omega
    rwa [heq] at hmem
  · have han : a ⟨n, Nat.lt_succ_self n⟩ = r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      dite_eq_right hn_ne
    exact han ▸ (hs'_mem ⟨n, Nat.lt_succ_self n⟩).1
  · have hbn : b ⟨n, Nat.lt_succ_self n⟩ = 0 := dite_eq_right (lt_irrefl n)
    exact hbn ▸ (hs'_mem ⟨n, Nat.lt_succ_self n⟩).2

private theorem eval_zero_eq_zero_iff_last_eq_zero {n : ℕ} {hn : 1 ≤ n} {pq : ℤ[X] × ℤ[X]}
    {s r : Fin n → ℝ} (h : IsAlternatingRootOrdering hn pq s r) :
    pq.1.eval 0 = 0 ↔ r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
  have hr_mono := (strictMono_poles_and_roots h).2
  obtain ⟨hp, _, _, _, _, hr_last⟩ := (IsAlternatingRootOrdering_iff hn pq s r).mp h
  have h0 : ((pq.1.eval (0 : ℤ) : ℤ) : ℝ) = ∏ i : Fin n, (0 - r i) := by
    have := congrArg (Polynomial.eval 0) hp
    simpa [Polynomial.eval_prod] using this
  have hiff : ((pq.1.eval (0 : ℤ) : ℤ) : ℝ) = 0 ↔ ∃ i : Fin n, r i = 0 := by
    rw [h0, Finset.prod_eq_zero_iff]; simp
  rw [← Int.cast_eq_zero (α := ℝ), hiff]
  exact ⟨fun ⟨i, hi⟩ ↦ le_antisymm hr_last
    (hi ▸ hr_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))),
    fun h0' ↦ ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, h0'⟩⟩

private theorem exists_isAlternating_of_eq {pq₁ pq₂ : ℤ[X] × ℤ[X]} (heq : pq₁ = pq₂)
    (h₁ : 1 ≤ pq₁.2.natDegree) (h₂ : 1 ≤ pq₂.2.natDegree)
    (hex : ∃ s r : Fin pq₁.2.natDegree → ℝ, IsAlternatingRootOrdering h₁ pq₁ s r) :
    ∃ s r : Fin pq₂.2.natDegree → ℝ, IsAlternatingRootOrdering h₂ pq₂ s r := by
  subst heq; exact hex

private theorem exists_isAlternating_of_eq_deg {pq₁ pq₂ : ℤ[X] × ℤ[X]} (heq : pq₁ = pq₂)
    {n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ pq₂.2.natDegree) (hdeg : pq₂.2.natDegree = n)
    (s r : Fin n → ℝ) (h : IsAlternatingRootOrdering hn pq₁ s r) :
    ∃ s' r' : Fin pq₂.2.natDegree → ℝ, IsAlternatingRootOrdering hm pq₂ s' r' := by
  subst heq; subst hdeg; exact ⟨s, r, h⟩

private theorem isAlternatingRootOrdering_forwardRoot :
    IsAlternatingRootOrdering (by rw [forwardRoot_snd]; simp : 1 ≤ forwardRoot.2.natDegree)
      forwardRoot (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
  have hdeg : forwardRoot.2.natDegree = 1 := by rw [forwardRoot_snd]; simp
  have huniv : (Finset.univ : Finset (Fin forwardRoot.2.natDegree)) =
      {⟨0, hdeg ▸ Nat.one_pos⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    exact Nat.lt_one_iff.mp (hdeg ▸ i.2)
  exact (IsAlternatingRootOrdering_iff _ _ _ _).mpr
    ⟨by rw [huniv, Finset.prod_singleton]; simp [forwardRoot_fst],
      by rw [huniv, Finset.prod_singleton]; simp [forwardRoot_snd, sub_neg_eq_add],
      by norm_num, fun _ ↦ by norm_num, fun i hi ↦ by omega, by norm_num⟩

private theorem isAlternatingRootOrdering_forwardPhi0 {pq : ℤ[X] × ℤ[X]}
    (hred : IsReducedFareyPair pq) {s r : Fin pq.2.natDegree → ℝ}
    (h : IsAlternatingRootOrdering hred.one_le_natDegree pq s r) :
    ∃ s' r' : Fin (forwardPhi0 pq).2.natDegree → ℝ,
      IsAlternatingRootOrdering hred.forwardPhi0.one_le_natDegree (forwardPhi0 pq) s' r' := by
  have hn := hred.one_le_natDegree
  have hs_mono := (strictMono_poles_and_roots h).1
  have hr_mono := (strictMono_poles_and_roots h).2
  obtain ⟨hP, hQ, hs0, hsr, hrs, hr_last⟩ := (IsAlternatingRootOrdering_iff hn pq s r).mp h
  rcases pq with ⟨p, q⟩; dsimp only at hn hs_mono hr_mono hP hQ hs0 hsr hrs hr_last
  by_cases hp0 : p.eval 0 = 0
  · have hr_eq0 := (eval_zero_eq_zero_iff_last_eq_zero h).mp hp0
    have hred0 := hred.forwardPhi0
    have hphi : (q, q + p.divX) = forwardPhi0 (p, q) :=
      (forwardPhi0_of_eval_zero (pq := (p, q)) hp0).symm
    have hred' : IsReducedFareyPair (q, q + p.divX) := hphi ▸ hred0
    have hdeg_eq : (forwardPhi0 (p, q)).2.natDegree = q.natDegree := by
      rw [← hphi]; exact hred'.natDegree_eq.symm
    obtain ⟨s', hQ', hs'0, hmid⟩ := exists_poles_step_zero hn hp0 hred'.monic_snd
      hred'.natDegree_eq.symm hs_mono hr_mono hsr hrs hr_eq0 hP hQ
    refine exists_isAlternating_of_eq_deg hphi hn hred0.one_le_natDegree hdeg_eq s' s ?_
    refine (IsAlternatingRootOrdering_iff hn (q, q + p.divX) s' s).mpr
      ⟨hQ, hQ', le_trans hs'0.le hs0, ?_, ?_, (lt_of_lt_of_le (hsr _) hr_last).le⟩
    · intro i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
        simpa [hi_eq] using hs'0
      · have hi_lt : i.1 - 1 < q.natDegree := by omega
        have hi_succ : (⟨i.1 - 1, hi_lt⟩ : Fin q.natDegree).1 + 1 < q.natDegree := by
          dsimp only; omega
        have hprev := (hmid ⟨i.1 - 1, hi_lt⟩ hi_succ).2
        have heq1 : (⟨(⟨i.1 - 1, hi_lt⟩ : Fin q.natDegree).1 + 1, hi_succ⟩ :
            Fin q.natDegree) = i := by ext; dsimp only; omega
        rwa [heq1] at hprev
    · intro i hi
      exact lt_trans (hsr i) (hmid i hi).1
  · have hr_lt0 :=
      lt_of_le_of_ne hr_last (fun h0 ↦ hp0 ((eval_zero_eq_zero_iff_last_eq_zero h).mpr h0))
    have hred0 := hred.forwardPhi0
    have hphi : (X * q, X * q + p) = forwardPhi0 (p, q) :=
      (forwardPhi0_of_eval_ne_zero (pq := (p, q)) hp0).symm
    have hred' : IsReducedFareyPair (X * q, X * q + p) := hphi ▸ hred0
    have hdeg_raw : (X * q + p).natDegree = q.natDegree + 1 := by
      have h1 := hred'.natDegree_eq
      rw [Polynomial.natDegree_X_mul hred.monic_snd.ne_zero] at h1; exact h1.symm
    have hdeg_eq : (forwardPhi0 (p, q)).2.natDegree = q.natDegree + 1 := by
      rw [← hphi]; exact hdeg_raw
    obtain ⟨s', hQ', hs'0, hmid, hrl, hlt0⟩ := exists_poles_step_nonzero hn hred'.monic_snd
      hdeg_raw hs_mono hr_mono hsr hrs hr_lt0 hP hQ
    let r'' : Fin (q.natDegree + 1) → ℝ := fun i ↦ if hi : i.1 < q.natDegree then s ⟨i.1, hi⟩ else 0
    refine exists_isAlternating_of_eq_deg hphi (Nat.le_add_left 1 q.natDegree)
      hred0.one_le_natDegree hdeg_eq s' r'' ?_
    refine (IsAlternatingRootOrdering_iff (Nat.le_add_left 1 q.natDegree)
      (X * q, X * q + p) s' r'').mpr ⟨?_, hQ', le_trans hs'0.le hs0, ?_, ?_, ?_⟩
    · rw [Polynomial.map_mul, Polynomial.map_X, hQ, mul_comm, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [r'', Fin.castSucc, i.isLt]
      · simp [r'']
    · intro i
      have hq0 : 0 < q.natDegree := hn
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq]; simp only [r'', Fin.val_zero, hq0, ↓reduceDIte]
        exact hs'0
      · by_cases hi_lt : i.1 < q.natDegree
        · simp only [r'', dite_eq_left hi_lt]
          have hi1_lt : i.1 - 1 < q.natDegree := by omega
          have hi1_succ : (⟨i.1 - 1, hi1_lt⟩ : Fin q.natDegree).1 + 1 < q.natDegree := by
            dsimp only; omega
          have hprev := (hmid ⟨i.1 - 1, hi1_lt⟩ hi1_succ).2
          have heq1 : (⟨(⟨i.1 - 1, hi1_lt⟩ : Fin q.natDegree).1 + 1, by dsimp only; omega⟩ :
              Fin (q.natDegree + 1)) = i := by ext; dsimp only; omega
          have heq2 : (⟨(⟨i.1 - 1, hi1_lt⟩ : Fin q.natDegree).1 + 1, hi1_succ⟩ :
              Fin q.natDegree) = ⟨i.1, hi_lt⟩ := by ext; dsimp only; omega
          rwa [heq1, heq2] at hprev
        · have hi_eq : i = ⟨q.natDegree, Nat.lt_succ_self _⟩ := by ext; dsimp only; omega
          rw [hi_eq]; simp only [r'', dite_eq_right (lt_irrefl q.natDegree)]; exact hlt0
    · intro i hi
      have hi_lt : i.1 < q.natDegree := by omega
      simp only [r'', dite_eq_left hi_lt]
      by_cases hi1 : i.1 + 1 < q.natDegree
      · have hm := (hmid ⟨i.1, hi_lt⟩ hi1).1
        have heq1 : (⟨(⟨i.1, hi_lt⟩ : Fin q.natDegree).1 + 1, by omega⟩ :
            Fin (q.natDegree + 1)) = ⟨i.1 + 1, hi⟩ := by ext; rfl
        rw [heq1] at hm
        exact lt_trans (hsr ⟨i.1, hi_lt⟩) hm
      · have heq_r : (⟨i.1, hi_lt⟩ : Fin q.natDegree) =
            ⟨q.natDegree - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp only; omega
        have heq_s : (⟨i.1 + 1, hi⟩ : Fin (q.natDegree + 1)) =
            ⟨q.natDegree, Nat.lt_succ_self _⟩ := by ext; dsimp only; omega
        rw [heq_r, heq_s]
        exact lt_trans (hsr _) hrl
    · simp [r'']

private theorem isAlternatingRootOrdering_forwardPhi1 {pq : ℤ[X] × ℤ[X]}
    (hred : IsReducedFareyPair pq) {s r : Fin pq.2.natDegree → ℝ}
    (h : IsAlternatingRootOrdering hred.one_le_natDegree pq s r) :
    ∃ s' r' : Fin (forwardPhi1 pq).2.natDegree → ℝ,
      IsAlternatingRootOrdering hred.forwardPhi1.one_le_natDegree (forwardPhi1 pq) s' r' := by
  have hn := hred.one_le_natDegree
  have hs_mono := (strictMono_poles_and_roots h).1
  have hr_mono := (strictMono_poles_and_roots h).2
  obtain ⟨hP, hQ, hs0, hsr, hrs, hr_last⟩ := (IsAlternatingRootOrdering_iff hn pq s r).mp h
  rcases pq with ⟨p, q⟩; dsimp only at hn hs_mono hr_mono hP hQ hs0 hsr hrs hr_last
  by_cases hp0 : p.eval 0 = 0
  · have hr_eq0 := (eval_zero_eq_zero_iff_last_eq_zero h).mp hp0
    have hred1 := hred.forwardPhi1
    have hphi : (p, q + p.divX) = forwardPhi1 (p, q) :=
      (forwardPhi1_of_eval_zero (pq := (p, q)) hp0).symm
    have hred' : IsReducedFareyPair (p, q + p.divX) := hphi ▸ hred1
    have hdeg_raw : (q + p.divX).natDegree = q.natDegree :=
      hred'.natDegree_eq.symm.trans hred.natDegree_eq
    have hdeg_eq : (forwardPhi1 (p, q)).2.natDegree = q.natDegree := by
      rw [← hphi]; exact hdeg_raw
    obtain ⟨s', hQ', hs'0, hmid⟩ := exists_poles_step_zero hn hp0 hred'.monic_snd
      hdeg_raw hs_mono hr_mono hsr hrs hr_eq0 hP hQ
    refine exists_isAlternating_of_eq_deg hphi hn hred1.one_le_natDegree hdeg_eq s' r ?_
    refine (IsAlternatingRootOrdering_iff hn (p, q + p.divX) s' r).mpr
      ⟨hP, hQ', le_trans hs'0.le hs0, ?_, fun i hi ↦ (hmid i hi).1, hr_eq0.le⟩
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hi_eq]; exact lt_trans hs'0 (hsr ⟨0, hn⟩)
    · have hi_lt : i.1 - 1 < q.natDegree := by omega
      have hi_succ : (⟨i.1 - 1, hi_lt⟩ : Fin q.natDegree).1 + 1 < q.natDegree := by
        dsimp only; omega
      have hprev := (hmid ⟨i.1 - 1, hi_lt⟩ hi_succ).2
      have heq1 : (⟨(⟨i.1 - 1, hi_lt⟩ : Fin q.natDegree).1 + 1, hi_succ⟩ :
          Fin q.natDegree) = i := by ext; dsimp only; omega
      rw [heq1] at hprev
      exact lt_trans hprev (hsr i)
  · have hr_lt0 :=
      lt_of_le_of_ne hr_last (fun h0 ↦ hp0 ((eval_zero_eq_zero_iff_last_eq_zero h).mpr h0))
    have hred1 := hred.forwardPhi1
    have hphi : (X * p, X * q + p) = forwardPhi1 (p, q) :=
      (forwardPhi1_of_eval_ne_zero (pq := (p, q)) hp0).symm
    have hred' : IsReducedFareyPair (X * p, X * q + p) := hphi ▸ hred1
    have hdeg_raw : (X * q + p).natDegree = q.natDegree + 1 := by
      have h1 := hred'.natDegree_eq
      rw [Polynomial.natDegree_X_mul hred.monic_fst.ne_zero, hred.natDegree_eq] at h1; exact h1.symm
    have hdeg_eq : (forwardPhi1 (p, q)).2.natDegree = q.natDegree + 1 := by
      rw [← hphi]; exact hdeg_raw
    obtain ⟨s', hQ', hs'0, hmid, hrl, hlt0⟩ := exists_poles_step_nonzero hn hred'.monic_snd
      hdeg_raw hs_mono hr_mono hsr hrs hr_lt0 hP hQ
    let r'' : Fin (q.natDegree + 1) → ℝ := fun i ↦ if hi : i.1 < q.natDegree then r ⟨i.1, hi⟩ else 0
    refine exists_isAlternating_of_eq_deg hphi (Nat.le_add_left 1 q.natDegree)
      hred1.one_le_natDegree hdeg_eq s' r'' ?_
    refine (IsAlternatingRootOrdering_iff (Nat.le_add_left 1 q.natDegree)
      (X * p, X * q + p) s' r'').mpr ⟨?_, hQ', le_trans hs'0.le hs0, ?_, ?_, ?_⟩
    · rw [Polynomial.map_mul, Polynomial.map_X, hP, mul_comm, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [r'', Fin.castSucc, i.isLt]
      · simp [r'']
    · intro i
      have hq0 : 0 < q.natDegree := hn
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq]; simp only [r'', Fin.val_zero, hq0, ↓reduceDIte]
        exact lt_trans hs'0 (hsr ⟨0, hn⟩)
      · by_cases hi_lt : i.1 < q.natDegree
        · simp only [r'', dite_eq_left hi_lt]
          have hi1_lt : i.1 - 1 < q.natDegree := by omega
          have hi1_succ : (⟨i.1 - 1, hi1_lt⟩ : Fin q.natDegree).1 + 1 < q.natDegree := by
            dsimp only; omega
          have hprev := (hmid ⟨i.1 - 1, hi1_lt⟩ hi1_succ).2
          have heq1 : (⟨(⟨i.1 - 1, hi1_lt⟩ : Fin q.natDegree).1 + 1, by dsimp only; omega⟩ :
              Fin (q.natDegree + 1)) = i := by ext; dsimp only; omega
          have heq2 : (⟨(⟨i.1 - 1, hi1_lt⟩ : Fin q.natDegree).1 + 1, hi1_succ⟩ :
              Fin q.natDegree) = ⟨i.1, hi_lt⟩ := by ext; dsimp only; omega
          rw [heq1, heq2] at hprev
          exact lt_trans hprev (hsr ⟨i.1, hi_lt⟩)
        · have hi_eq : i = ⟨q.natDegree, Nat.lt_succ_self _⟩ := by ext; dsimp only; omega
          rw [hi_eq]; simp only [r'', dite_eq_right (lt_irrefl q.natDegree)]; exact hlt0
    · intro i hi
      have hi_lt : i.1 < q.natDegree := by omega
      simp only [r'', dite_eq_left hi_lt]
      by_cases hi1 : i.1 + 1 < q.natDegree
      · have hm := (hmid ⟨i.1, hi_lt⟩ hi1).1
        have heq1 : (⟨(⟨i.1, hi_lt⟩ : Fin q.natDegree).1 + 1, by omega⟩ :
            Fin (q.natDegree + 1)) = ⟨i.1 + 1, hi⟩ := by ext; rfl
        rwa [heq1] at hm
      · have heq_r : (⟨i.1, hi_lt⟩ : Fin q.natDegree) =
            ⟨q.natDegree - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp only; omega
        have heq_s : (⟨i.1 + 1, hi⟩ : Fin (q.natDegree + 1)) =
            ⟨q.natDegree, Nat.lt_succ_self _⟩ := by ext; dsimp only; omega
        rwa [heq_r, heq_s]
    · simp [r'']

/-- Proposition 2.7 (`\label{prop: root ordering}`): Existence of full linear factorizations
with alternating simple roots and poles `s₀ < r₀ < ... < sₙ₋₁ < rₙ₋₁ ≤ 0` and `s₀ ≤ -1`. -/
theorem forwardVertex_rootOrdering (w : List Bool) :
    ∃ s r : Fin (forwardVertex w).2.natDegree → ℝ,
      IsAlternatingRootOrdering (forwardVertex_props w).one_le_natDegree (forwardVertex w) s r := by
  induction w with
  | nil =>
    exact exists_isAlternating_of_eq (forwardVertex_nil).symm
      (by rw [forwardRoot_snd]; simp : 1 ≤ forwardRoot.2.natDegree)
      (forwardVertex_props []).one_le_natDegree
      ⟨_, _, isAlternatingRootOrdering_forwardRoot⟩
  | cons b w ih =>
    obtain ⟨s, r, h⟩ := ih
    cases b
    · exact exists_isAlternating_of_eq (forwardVertex_cons_false w).symm
        (forwardVertex_props w).forwardPhi0.one_le_natDegree
        (forwardVertex_props (false :: w)).one_le_natDegree
        (isAlternatingRootOrdering_forwardPhi0 (forwardVertex_props w) h)
    · exact exists_isAlternating_of_eq (forwardVertex_cons_true w).symm
        (forwardVertex_props w).forwardPhi1.one_le_natDegree
        (forwardVertex_props (true :: w)).one_le_natDegree
        (isAlternatingRootOrdering_forwardPhi1 (forwardVertex_props w) h)

/-- Unique strictly increasing sequence of real poles of `forwardVertex w`. -/
noncomputable def vertexPoles (w : List Bool) : Fin (forwardVertex w).2.natDegree → ℝ :=
  (forwardVertex_rootOrdering w).choose

/-- Unique strictly increasing sequence of real roots of `forwardVertex w`. -/
noncomputable def vertexRoots (w : List Bool) : Fin (forwardVertex w).2.natDegree → ℝ :=
  (forwardVertex_rootOrdering w).choose_spec.choose

theorem vertexPoles_def :
    vertexPoles = fun w ↦ (forwardVertex_rootOrdering w).choose := by rfl

theorem vertexRoots_def :
    vertexRoots = fun w ↦ (forwardVertex_rootOrdering w).choose_spec.choose := by rfl

/-- The canonical sequences `vertexPoles w` and `vertexRoots w` satisfy
`IsAlternatingRootOrdering`. -/
theorem isAlternatingRootOrdering_vertexPoles_vertexRoots (w : List Bool) :
    IsAlternatingRootOrdering (forwardVertex_props w).one_le_natDegree
      (forwardVertex w) (vertexPoles w) (vertexRoots w) :=
  (forwardVertex_rootOrdering w).choose_spec.choose_spec

theorem eq_vertexPoles_vertexRoots_of_isAlternating {w : List Bool}
    {s r : Fin (forwardVertex w).2.natDegree → ℝ}
    (h : IsAlternatingRootOrdering (forwardVertex_props w).one_le_natDegree
      (forwardVertex w) s r) :
    s = vertexPoles w ∧ r = vertexRoots w :=
  h.unique (isAlternatingRootOrdering_vertexPoles_vertexRoots w)

theorem vertexPoles_strictMono (w : List Bool) : StrictMono (vertexPoles w) :=
  (strictMono_poles_and_roots (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).1

theorem vertexRoots_strictMono (w : List Bool) : StrictMono (vertexRoots w) :=
  (strictMono_poles_and_roots (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2

theorem evalIntPoly_fst_eq_prod_sub (w : List Bool) (x : ℝ) :
    evalIntPoly (forwardVertex w).1 x = ∏ i, (x - vertexRoots w i) := by
  have hp := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).1
  simpa [evalIntPoly_apply, Polynomial.eval_prod] using congrArg (Polynomial.eval x) hp

theorem evalIntPoly_snd_eq_prod_sub (w : List Bool) (x : ℝ) :
    evalIntPoly (forwardVertex w).2 x = ∏ i, (x - vertexPoles w i) := by
  have hq := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.1
  simpa [evalIntPoly_apply, Polynomial.eval_prod] using congrArg (Polynomial.eval x) hq

/-- Product formula `v(x) = ∏ (x - rᵢ) / (x - sᵢ)` away from poles. -/
theorem evalForwardTree_eq_prod_div (w : List Bool) (x : ℝ) :
    evalForwardTree x w = ∏ i, (x - vertexRoots w i) / (x - vertexPoles w i) := by
  rw [evalForwardTree_apply, evalIntRat_apply, evalIntPoly_fst_eq_prod_sub,
    evalIntPoly_snd_eq_prod_sub, Finset.prod_div_distrib]

theorem evalIntPoly_fst_eq_zero_iff (w : List Bool) (x : ℝ) :
    evalIntPoly (forwardVertex w).1 x = 0 ↔ ∃ i, x = vertexRoots w i := by
  rw [evalIntPoly_fst_eq_prod_sub, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]

theorem evalIntPoly_snd_eq_zero_iff (w : List Bool) (x : ℝ) :
    evalIntPoly (forwardVertex w).2 x = 0 ↔ ∃ i, x = vertexPoles w i := by
  rw [evalIntPoly_snd_eq_prod_sub, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]

theorem splits_fst_forwardVertex (w : List Bool) :
    ((forwardVertex w).1.map (Int.castRingHom ℝ)).Splits := by
  rw [((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).1]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (vertexRoots w i)

theorem splits_snd_forwardVertex (w : List Bool) :
    ((forwardVertex w).2.map (Int.castRingHom ℝ)).Splits := by
  rw [((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.1]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (vertexPoles w i)

theorem nodup_roots_fst_forwardVertex (w : List Bool) :
    ((forwardVertex w).1.map (Int.castRingHom ℝ)).roots.Nodup := by
  have hp := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).1
  have himg : (∏ i, (X - C (vertexRoots w i))) =
      ∏ r ∈ Finset.univ.image (vertexRoots w), (X - C r) := by
    rw [Finset.prod_image]; intro a _ b _ hab; exact (vertexRoots_strictMono w).injective hab
  rw [hp, himg, Polynomial.roots_prod_X_sub_C]; exact (Finset.univ.image (vertexRoots w)).nodup

theorem nodup_roots_snd_forwardVertex (w : List Bool) :
    ((forwardVertex w).2.map (Int.castRingHom ℝ)).roots.Nodup := by
  have hq := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.1
  have himg : (∏ i, (X - C (vertexPoles w i))) =
      ∏ s ∈ Finset.univ.image (vertexPoles w), (X - C s) := by
    rw [Finset.prod_image]; intro a _ b _ hab; exact (vertexPoles_strictMono w).injective hab
  rw [hq, himg, Polynomial.roots_prod_X_sub_C]; exact (Finset.univ.image (vertexPoles w)).nodup

theorem disjoint_roots_forwardVertex (w : List Bool) (x : ℝ) :
    ¬ (evalIntPoly (forwardVertex w).1 x = 0 ∧ evalIntPoly (forwardVertex w).2 x = 0) := by
  rintro ⟨hp, hq⟩
  obtain ⟨i, rfl⟩ := (evalIntPoly_fst_eq_zero_iff w x).mp hp
  obtain ⟨j, hj⟩ := (evalIntPoly_snd_eq_zero_iff w _).mp hq
  obtain ⟨_, _, _, hsr, hrs, _⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hi1 : i.1 + 1 < (forwardVertex w).2.natDegree :=
      lt_of_le_of_lt (Fin.lt_def.mp hij) j.2
    have hstep := hrs i hi1
    have hmon := (vertexPoles_strictMono w).monotone (Fin.le_def.mpr hij : ⟨i.1 + 1, hi1⟩ ≤ j)
    linarith
  · exact (hsr i).ne' hj
  · linarith [hsr j, vertexRoots_strictMono w hij]

theorem nonpos_roots_forwardVertex (w : List Bool) {x : ℝ}
    (hx : evalIntPoly (forwardVertex w).1 x = 0 ∨ evalIntPoly (forwardVertex w).2 x = 0) :
    x ≤ 0 := by
  obtain ⟨_, _, _, hsr, _, hr_last⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)
  rcases hx with hp | hq
  · obtain ⟨i, rfl⟩ := (evalIntPoly_fst_eq_zero_iff w x).mp hp
    exact le_trans ((vertexRoots_strictMono w).monotone
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))) hr_last
  · obtain ⟨i, rfl⟩ := (evalIntPoly_snd_eq_zero_iff w x).mp hq
    exact le_trans (hsr i).le (le_trans ((vertexRoots_strictMono w).monotone
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))) hr_last)

private theorem strictMonoOn_add_evalForwardTree_of_pole_free (w : List Bool) {D : Set ℝ}
    (hconv : Convex ℝ D) (hopen : IsOpen D)
    (hfree : ∀ x ∈ D, evalIntPoly (forwardVertex w).2 x ≠ 0) :
    StrictMonoOn (fun x ↦ x + evalForwardTree x w) D := by
  refine strictMonoOn_of_deriv_pos hconv (continuousOn_id.add ?_) fun x hx ↦ ?_
  · have heq : (fun x ↦ evalForwardTree x w) =
        fun x ↦ ((forwardVertex w).1.map (Int.castRingHom ℝ)).eval x /
          ((forwardVertex w).2.map (Int.castRingHom ℝ)).eval x := by
      ext x; rw [evalForwardTree_apply, evalIntRat_apply, evalIntPoly_apply, evalIntPoly_apply]
    rw [heq]
    exact ContinuousOn.div
      (Polynomial.continuousOn ((forwardVertex w).1.map (Int.castRingHom ℝ)))
      (Polynomial.continuousOn ((forwardVertex w).2.map (Int.castRingHom ℝ))) fun x hx ↦ by
      simpa only [← evalIntPoly_apply] using hfree x hx
  · rw [hopen.interior_eq] at hx
    have hq := hfree x hx
    have hd := (hasDerivAt_id x).add (hasDerivAt_evalForwardTree w hq)
    rw [show (fun x ↦ x + evalForwardTree x w) = (id + fun t ↦ evalForwardTree t w) from rfl,
      hd.deriv]
    have hpos := div_pos ((IsFareyWronskianPair_iff _).mp (forwardVertex_wronskian w) |>.1 x)
      (sq_pos_of_ne_zero hq)
    linarith

/-- Strict monotonicity of `x ↦ x + evalForwardTree x w` on `(-∞, s₀)`. -/
theorem strictMonoOn_add_evalForwardTree_Iio (w : List Bool) :
    StrictMonoOn (fun x ↦ x + evalForwardTree x w)
      (Set.Iio (vertexPoles w ⟨0, (forwardVertex_props w).one_le_natDegree⟩)) := by
  refine strictMonoOn_add_evalForwardTree_of_pole_free w (convex_Iio _) isOpen_Iio fun x hx h0 ↦ ?_
  obtain ⟨i, rfl⟩ := (evalIntPoly_snd_eq_zero_iff w x).mp h0
  exact absurd (Set.mem_Iio.mp hx) (not_lt.mpr
    ((vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Nat.zero_le _))))

/-- Strict monotonicity of `x ↦ x + evalForwardTree x w` on `(sᵢ, sᵢ₊₁)`. -/
theorem strictMonoOn_add_evalForwardTree_Ioo (w : List Bool)
    (i : Fin (forwardVertex w).2.natDegree) (hi : i.1 + 1 < (forwardVertex w).2.natDegree) :
    StrictMonoOn (fun x ↦ x + evalForwardTree x w)
      (Set.Ioo (vertexPoles w i) (vertexPoles w ⟨i.1 + 1, hi⟩)) := by
  refine strictMonoOn_add_evalForwardTree_of_pole_free w (convex_Ioo _ _) isOpen_Ioo
    fun x hx h0 ↦ ?_
  obtain ⟨j, rfl⟩ := (evalIntPoly_snd_eq_zero_iff w x).mp h0
  have h1 : i.1 < j.1 := by
    by_contra hij
    exact absurd ((vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Nat.le_of_not_gt hij)))
      (not_le_of_gt hx.1)
  have h2 : j.1 < i.1 + 1 := by
    by_contra hij
    exact absurd ((vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Nat.le_of_not_gt hij)))
      (not_le_of_gt hx.2)
  omega

/-- Strict monotonicity of `x ↦ x + evalForwardTree x w` on `(sₙ₋₁, ∞)`. -/
theorem strictMonoOn_add_evalForwardTree_Ioi (w : List Bool) :
    StrictMonoOn (fun x ↦ x + evalForwardTree x w)
      (Set.Ioi (vertexPoles w ⟨(forwardVertex w).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩)) := by
  refine strictMonoOn_add_evalForwardTree_of_pole_free w (convex_Ioi _) isOpen_Ioi fun x hx h0 ↦ ?_
  obtain ⟨i, rfl⟩ := (evalIntPoly_snd_eq_zero_iff w x).mp h0
  exact absurd (Set.mem_Ioi.mp hx) (not_lt.mpr
    ((vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))))

end Papers.arxiv_2512_11595
