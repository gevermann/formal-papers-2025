module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.QueryAlg

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.Prelims
import Papers.arxiv_2512_01276.SpacVsPac

/-!
# Random Oracle Separations and Oracle Evasive Sets (`arXiv:2512.01276`)

This module formalizes Section 6.2.2 (`Hardness.tex:97-106, 230-270`) and the unconditional
random-oracle computational separation (`Hardness.tex:323-332`, `Intro.tex:207-212`):

- `prop_hitting_to_many` (`Hardness.tex:230-243`): `m = ⌈2 k / ε⌉₊` i.i.d. draws from an
  `(ε, k)`-hitting distribution contain at least `k` distinct elements of `H` with probability
  at least `1/2`.
- `thm_hard_to_sample_relative_to_random_oracle` (`Hardness.tex:97-106`): relative to a uniform
  random oracle `O`, with probability `1 - o(1)`, there is an explicit (`O(n^2)`-size) large
  (`2^{Ω(n)}`) set `H_O` that `(1/s, ⌈s^{1.01}⌉₊)`-evades all size-`s` oracle generators for
  `n ≤ s ≤ 2^{n/5}`.
- `thm_computational_sep_with_random_oracle` (`Hardness.tex:323-332`): unconditional computational
  separation between samplable PAC and standard PAC relative to a random oracle.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal

/-! ### Proposition `prop:hitting-to-many` (`Hardness.tex:230-243`) -/

/-- **Proposition `prop:hitting-to-many`** (`Hardness.tex:230-243`): if `D` `(ε, k)`-hits `H`
(`0 < ε`) and `2 * k ≤ m * ε`, then `m` i.i.d. draws from `D` contain at least `k` distinct
elements of `H` with probability at least `1/2`. -/
theorem prop_hitting_to_many {n k m : ℕ} {H : Finset (BitString n)} {D : PMF (BitString n)}
    {ε : ℝ} (hε : 0 < ε) (hkm : 2 * (k : ℝ) ≤ (m : ℝ) * ε) (hhit : EpsKHit D H ε k) :
    (1 / 2 : ℝ) ≤
      ((Cslib.Probability.PMF.iid D m).toOuterMeasure
        {ys | k ≤ ((Finset.univ.image ys) ∩ H).card}).toReal := by
  classical
  let prefSet (t : ℕ) (ys : Fin m → BitString n) : Finset (BitString n) :=
    ((Finset.univ.filter fun i : Fin m => i.1 < t).image ys) ∩ H
  let X (t : ℕ) (ys : Fin m → BitString n) : ℕ := min k (prefSet t ys).card
  let μ := Cslib.Probability.PMF.iid D m
  have hX0 : ∀ ys, X 0 ys = 0 := fun ys => by simp [X, prefSet]
  have hEX_le_k : ∑ ys : Fin m → BitString n, (μ ys).toReal * (X m ys : ℝ) ≤ (k : ℝ) := by
    calc ∑ ys, (μ ys).toReal * (X m ys : ℝ)
        ≤ ∑ ys, (μ ys).toReal * (k : ℝ) := Finset.sum_le_sum fun ys _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_left k _) ENNReal.toReal_nonneg
      _ = (k : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hstep (t : ℕ) (ht : t < m) :
      ε * (μ.toOuterMeasure {ys | X t ys < k}).toReal ≤
      (∑ ys, (μ ys).toReal * (X (t + 1) ys : ℝ)) - ∑ ys, (μ ys).toReal * (X t ys : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    let idx : Fin m := ⟨t, ht⟩
    let Sx : Finset (Fin m) := Finset.univ.erase idx
    let e : (Fin m → BitString n) ≃ BitString n × (Sx → BitString n) :=
      { toFun := fun ys => (ys idx, fun i => ys i.1)
        invFun := fun p i => if h : i =
          idx then p.1 else p.2 ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
        left_inv := fun ys => funext fun i => by by_cases h : i = idx <;> simp [h]
        right_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by
          simp [(Finset.mem_erase.mp hi).1]) }
    have hμ_factor (ys : Fin m → BitString n) :
        (μ ys).toReal = (D (ys idx)).toReal * ∏ i : Sx, (D (ys i.1)).toReal := by
      dsimp only [μ]
      rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ (fun i : Fin m => (D (ys i)).toReal)
          (Finset.mem_univ idx),
        ← Finset.prod_coe_sort Sx (fun i : Fin m => (D (ys i)).toReal)]
    have hpref_indep (x x' : BitString n) (r : Sx → BitString n) :
        prefSet t (e.symm (x, r)) = prefSet t (e.symm (x', r)) := by
      ext z; simp only [prefSet, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ,
        true_and]
      refine and_congr (exists_congr fun i => ?_) Iff.rfl
      constructor <;> rintro ⟨hlt, heq⟩
      · have hne : i ≠ idx := fun h => by subst h; dsimp only [idx] at hlt; omega
        exact ⟨hlt, by simpa [e, hne] using heq⟩
      · have hne : i ≠ idx := fun h => by subst h; dsimp only [idx] at hlt; omega
        exact ⟨hlt, by simpa [e, hne] using heq⟩
    have hpref_succ_mem {x : BitString n} (hxH : x ∈ H) (r : Sx → BitString n) :
        prefSet (t + 1) (e.symm (x, r)) = insert x (prefSet t (e.symm (x, r))) := by
      ext z
      simp only [prefSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hzH⟩
        by_cases hix : i = idx
        · subst hix; left; simp [e]
        · right; exact ⟨⟨i, by have : i.1 ≠ t := fun h => hix (Fin.ext h); omega, rfl⟩, hzH⟩
      · rintro (rfl | ⟨⟨i, hi, rfl⟩, hzH⟩)
        · exact ⟨⟨idx, by simp [idx], by simp [e]⟩, hxH⟩
        · exact ⟨⟨i, by omega, rfl⟩, hzH⟩
    have hdiff_ge (x : BitString n) (r : Sx → BitString n) :
        (X t (e.symm (x, r)) < k ∧ x ∈ H \ prefSet t (e.symm (x, r))) →
        (1 : ℝ) ≤ (X (t + 1) (e.symm (x, r)) : ℝ) - (X t (e.symm (x, r)) : ℝ) := by
      rintro ⟨hlt, hx⟩
      obtain ⟨hxH, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hcard_succ : (prefSet (t + 1) (e.symm (x, r))).card =
          (prefSet t (e.symm (x, r))).card + 1 := by
        rw [hpref_succ_mem hxH, Finset.card_insert_of_notMem hxnot]
      have hX_succ : X (t + 1) (e.symm (x, r)) = X t (e.symm (x, r)) + 1 := by
        dsimp only [X] at hlt ⊢; rw [hcard_succ]; omega
      rw [hX_succ]; push_cast; linarith
    have hX_mono (ys : Fin m → BitString n) : X t ys ≤ X (t + 1) ys := by
      refine min_le_min_left k (Finset.card_le_card (Finset.inter_subset_inter_right ?_))
      exact Finset.image_subset_image fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    rw [Fintype.sum_equiv e _ (fun p => ε * if X t (e.symm p) < k then
        (D p.1).toReal * (∏ i : Sx, (D (p.2 i)).toReal) else 0)
      (fun ys => by
        simp only [Set.mem_ofPred_eq, hμ_factor, e.symm_apply_apply]
        by_cases h : X t ys < k
        · rw [ite_eq_left h, ite_eq_left h]; rfl
        · rw [ite_eq_right h, ite_eq_right h])]
    rw [Fintype.sum_equiv e _ (fun p => (D p.1).toReal * (∏ i : Sx, (D (p.2 i)).toReal) *
        ((X (t + 1) (e.symm p) : ℝ) - (X t (e.symm p) : ℝ)))
      (fun ys => by rw [← mul_sub, hμ_factor, e.symm_apply_apply]; rfl)]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun r _ => ?_
    let x0 : BitString n := fun _ => false
    have hP_const (x : BitString n) : prefSet t (e.symm (x, r)) = prefSet t (e.symm (x0, r)) :=
      hpref_indep x x0 r
    have hX_const (x : BitString n) : X t (e.symm (x, r)) = X t (e.symm (x0, r)) := by
      simp [X, hP_const x]
    by_cases hlt : X t (e.symm (x0, r)) < k
    · have hcard_le_k : (prefSet t (e.symm (x0, r))).card ≤ k := by dsimp only [X] at hlt; omega
      have hhit_r : ε ≤ probOfSet D (H \ prefSet t (e.symm (x0, r))) :=
        hhit (prefSet t (e.symm (x0, r))) hcard_le_k
      have hlhs : ∑ x : BitString n, (ε * if X t (e.symm (x, r)) < k then
            (D x).toReal * ∏ i : Sx, (D (r i)).toReal else 0) =
          ε * ∏ i : Sx, (D (r i)).toReal := by
        have hcongr : ∀ x : BitString n,
            (ε * if X t (e.symm (x, r)) < k then (D x).toReal * ∏ i : Sx, (D (r i)).toReal else 0) =
            (D x).toReal * (ε * ∏ i : Sx, (D (r i)).toReal) := fun x => by
          rw [hX_const x, ite_eq_left hlt]; ring
        simp_rw [hcongr, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rw [hlhs]
      calc ε * ∏ i : Sx, (D (r i)).toReal
          ≤ probOfSet D (H \ prefSet t (e.symm (x0, r))) * ∏ i : Sx, (D (r i)).toReal :=
            mul_le_mul_of_nonneg_right hhit_r (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        _ = ∑ x ∈ H \ prefSet t (e.symm (x0, r)), (D x).toReal * ∏ i : Sx, (D (r i)).toReal := by
            rw [probOfSet_eq_sum, Finset.sum_mul]
        _ ≤ ∑ x : BitString n, (D x).toReal * (∏ i : Sx, (D (r i)).toReal) *
              ((X (t + 1) (e.symm (x, r)) : ℝ) - (X t (e.symm (x, r)) : ℝ)) := by
            refine (Finset.sum_le_sum fun x hx => ?_).trans
              (Finset.sum_le_univ_sum_of_nonneg fun x => by
                have hmono : (X t (e.symm (x, r)) : ℝ) ≤ (X (t + 1) (e.symm (x, r)) : ℝ) := by
                  exact_mod_cast hX_mono _
                exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
                  (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)) (by linarith))
            have h1 := hdiff_ge x r ⟨by rwa [hX_const x], by rwa [hP_const x]⟩
            nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := D x))
              (Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => ENNReal.toReal_nonneg (a :=
                D (r i)))]
    · have hlhs : ∑ x : BitString n, (ε * if X t (e.symm (x, r)) < k then
            (D x).toReal * ∏ i : Sx, (D (r i)).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hX_const x, ite_eq_right hlt, mul_zero]
      rw [hlhs]
      refine Finset.sum_nonneg fun x _ => ?_
      have hmono : (X t (e.symm (x, r)) : ℝ) ≤ (X (t + 1) (e.symm (x, r)) : ℝ) := by
        exact_mod_cast hX_mono _
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)) (by linarith)
  have htel : ∑ t ∈ Finset.range m,
      ((∑ ys, (μ ys).toReal * (X (t + 1) ys : ℝ)) - ∑ ys, (μ ys).toReal * (X t ys : ℝ)) =
      ∑ ys, (μ ys).toReal * (X m ys : ℝ) := by
    rw [Finset.sum_range_sub (fun t => ∑ ys, (μ ys).toReal * (X t ys : ℝ)) m]; simp [hX0]
  have hmono_lt (t : ℕ) (ht : t < m) :
      (μ.toOuterMeasure {ys | X m ys < k}).toReal ≤
        (μ.toOuterMeasure {ys | X t ys < k}).toReal := by
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ fun ys hys => ?_
    have hle : X t ys ≤ X m ys :=
      min_le_min_left k (Finset.card_le_card (Finset.inter_subset_inter_right
        (Finset.image_subset_image fun i hi =>
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩)))
    exact lt_of_le_of_lt hle hys
  have hsum_ge : (m : ℝ) * ε * (μ.toOuterMeasure {ys | X m ys < k}).toReal ≤ (k : ℝ) := by
    calc (m : ℝ) * ε * (μ.toOuterMeasure {ys | X m ys < k}).toReal
        = ∑ _t ∈ Finset.range m, ε * (μ.toOuterMeasure {ys | X m ys < k}).toReal := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ Finset.range m, ε * (μ.toOuterMeasure {ys | X t ys < k}).toReal :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (hmono_lt t (Finset.mem_range.mp ht)) hε.le
      _ ≤ ∑ t ∈ Finset.range m, ((∑ ys, (μ ys).toReal * (X (t + 1) ys : ℝ)) -
            ∑ ys, (μ ys).toReal * (X t ys : ℝ)) :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = ∑ ys, (μ ys).toReal * (X m ys : ℝ) := htel
      _ ≤ (k : ℝ) := hEX_le_k
  have hbad_le : (μ.toOuterMeasure {ys | X m ys < k}).toReal ≤ 1 / 2 := by
    by_cases hk0 : k = 0
    · subst hk0; simp [X]
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have h1 : 2 * (k : ℝ) * (μ.toOuterMeasure {ys | X m ys < k}).toReal ≤ (k : ℝ) :=
        (mul_le_mul_of_nonneg_right hkm ENNReal.toReal_nonneg).trans hsum_ge
      nlinarith
  have hset_m : {ys : Fin m → BitString n | X m ys < k} =
      {ys : Fin m → BitString n | k ≤ ((Finset.univ.image ys) ∩ H).card}ᶜ := by
    ext ys
    have hpm : prefSet m ys = (Finset.univ.image ys) ∩ H := by
      simp [prefSet]
    simp [X, hpm]
  rw [hset_m] at hbad_le
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {ys : Fin m → BitString n | k ≤ ((Finset.univ.image ys) ∩ H).card}
  linarith

/-! ### Theorem `thm:hard-to-sample-relative-to-random-oracle` (`Hardness.tex:97-106`) -/

private theorem outerMeasure_biUnion_finset_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (f : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) (f a) (⋃ i ∈ s, f i)
    have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top p (f a)
    have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top p (⋃ i ∈ s, f i)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h1
    rw [ENNReal.toReal_add hne1 hne2] at h2
    exact h2.trans (add_le_add le_rfl ih)

/-- Extract `k` distinct accepting inputs from `m` samples `(xs i, acc i)` when at least `k`
exist. -/
private noncomputable def extractKDistinct {n m k : ℕ}
    (xs : Fin m → BitString n) (acc : Fin m → Bool) : Fin k → BitString n :=
  let S : Finset (BitString n) := (Finset.univ.filter fun i : Fin m => acc i = true).image xs
  if h : k ≤ S.card then
    fun j : Fin k => (S.equivFin.symm ⟨j.1, j.2.trans_le h⟩).1
  else fun _ => fun _ => false

private theorem extractKDistinct_spec {n m k : ℕ}
    (xs : Fin m → BitString n) (acc : Fin m → Bool)
    (h : k ≤ ((Finset.univ.filter fun i : Fin m => acc i = true).image xs).card) :
    Function.Injective (extractKDistinct (k := k) xs acc) ∧
    ∀ j : Fin k, ∃ i : Fin m, xs i = extractKDistinct (k := k) xs acc j ∧ acc i = true := by
  let S := (Finset.univ.filter fun i : Fin m => acc i = true).image xs
  have hdef : extractKDistinct (k := k) xs acc =
      fun j : Fin k => (S.equivFin.symm ⟨j.1, j.2.trans_le h⟩).1 := dite_eq_left h
  rw [hdef]
  refine ⟨fun j₁ j₂ heq =>
      Fin.ext (by simpa using congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext heq))),
    fun j => ?_⟩
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (S.equivFin.symm ⟨j.1, j.2.trans_le h⟩).2
  exact ⟨i, hix, (Finset.mem_filter.mp hi).2⟩

/-- **Theorem `thm:hard-to-sample-relative-to-random-oracle`** (`Hardness.tex:97-106`):
for sufficiently large `n`, with probability at least `1 - 1 / n` over a uniform random oracle
`O : BitString (n + r) → Bool` (`r ≤ n`), there exists an explicit (`O(n^2)`-size) oracle circuit
`C` whose accepting set `H_O = (C^O)^{-1}(1)` has size at least `2^{n - n/2}` and
`(1 / s, ⌈s^{1.01}⌉₊)`-evades all size-`s` oracle distributions for all `n ≤ s ≤ 2^{n / 5}`. -/
theorem thm_hard_to_sample_relative_to_random_oracle :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (r : ℕ) (C : Circuit (oracleSignature (n + r)) n 1),
        r ≤ n ∧
        oracleWireSize C ≤ 4 * n ^ 2 + 3 ∧
        1 - (1 : ℝ) / (n : ℝ) ≤
          ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
            {O |
              let H : Finset (BitString n) :=
                Finset.univ.filter fun x => C.eval (oracleInterpretation O) x 0 = true
              (2 : ℝ) ^ (n - n / 2) ≤ (H.card : ℝ) ∧
              ∀ s : ℕ, n ≤ s → s ≤ 2 ^ (n / 5) →
                ∀ D : PMF (BitString n), IsSizeSOracleDistribution (n + r) n s O D →
                  ¬ EpsKHit D H (1 / (s : ℝ)) ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊}).toReal := by
  classical
  let N₀ : ℕ := 144000 ^ 200 + 200
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  let δ : ℝ := (2 : ℝ) ^ (-((n / 2 : ℕ) : ℤ))
  have hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hδ_hi : δ ≤ 1 / 16 := by
    have hle : (2 : ℝ) ^ (-((n / 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h16 : (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 := by norm_num
    linarith
  obtain ⟨hr_le, hℓ_le, C, hC_wire, hC_q, hLB1, hLB2⟩ := lem_oracle_LB hn1 hδ_lo hδ_hi
  let ℓ : ℕ := Nat.log 2 ⌊δ⁻¹⌋₊ - 1
  let r : ℕ := Nat.clog 2 ℓ
  refine ⟨r, C, hr_le, hC_wire.trans (by nlinarith), ?_⟩
  let μO := PMF.uniformOfFintype (BitString (n + r) → Bool)
  let H_of (O : BitString (n + r) → Bool) : Finset (BitString n) :=
    Finset.univ.filter fun x => C.eval (oracleInterpretation O) x 0 = true
  have hδ2n : δ * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - n / 2) := by
    dsimp only [δ]; rw [zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n - n / 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  let badLarge : Set (BitString (n + r) → Bool) := {O | ((H_of O).card : ℝ) < (2 : ℝ) ^ (n - n / 2)}
  have hbadLarge : (μO.toOuterMeasure badLarge).toReal ≤ 1 / (2 * (n : ℝ)) := by
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μO
      {O | δ * (2 : ℝ) ^ n ≤ ((H_of O).card : ℝ)}
    have hceq : {O : BitString (n + r) →
      Bool | δ * (2 : ℝ) ^ n ≤ ((H_of O).card : ℝ)}ᶜ = badLarge := by
      ext O; simp [badLarge, hδ2n]
    rw [hceq] at hcomp
    have h1 : (μO.toOuterMeasure badLarge).toReal ≤ Real.exp (-(δ * (2 : ℝ) ^ n / 4)) := by linarith
    refine h1.trans ?_
    rw [hδ2n]
    have h2n_ge : 8 * (n : ℝ) ≤ (2 : ℝ) ^ (n - n / 2) := by
      have hsq : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm4 : m < 4
          · have hm3 : m = 3 := by omega
            subst hm3; decide
          · have := ih (by omega); rw [pow_succ]; nlinarith
      have h2 := hsq (n - n / 2) (by omega)
      have hhalf : n ≤ 2 * (n - n / 2) := by omega
      have hge16 : 16 ≤ n - n / 2 := by omega
      have : 8 * n ≤ 2 ^ (n - n / 2) := by nlinarith only [h2, hhalf, hge16]
      exact_mod_cast this
    have hexp_ge : 2 * (n : ℝ) ≤ Real.exp ((2 : ℝ) ^ (n - n / 2) / 4) := by
      linarith [Real.add_one_le_exp ((2 : ℝ) ^ (n - n / 2) / 4)]
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    exact hexp_ge
  let kOf (s : ℕ) : ℕ := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
  let badHit : Set (BitString (n + r) → Bool) :=
    {O | ∃ s ∈ Finset.Icc n (2 ^ (n / 5)), ∃ D : PMF (BitString n),
      IsSizeSOracleDistribution (n + r) n s O D ∧ EpsKHit D (H_of O) (1 / (s : ℝ)) (kOf s)}
  have hsingle_G : ∀ s ∈ Finset.Icc n (2 ^ (n / 5)),
      ∀ G : Circuit (oracleSignature (n + r)) (2 * s + n) n, oracleWireSize G ≤ s →
        (μO.toOuterMeasure
          {O | EpsKHit (oracleCircuitDistribution O G) (H_of O) (1 / (s : ℝ)) (kOf s)}).toReal ≤
          2 * Real.exp (-((kOf s : ℝ) / 6)) := by
    intro s hs G hGsize
    have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_hi : s ≤ 2 ^ (n / 5) := (Finset.mem_Icc.mp hs).2
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    let k := kOf s
    let m : ℕ := 2 * k * s
    have hkm : 2 * (k : ℝ) ≤ (m : ℝ) * (1 / (s : ℝ)) := by
      dsimp only [m]; push_cast; field_simp [hs_pos.ne']; exact le_rfl
    let T_G (rs : Fin m → BitString (2 * s + n)) :
        QueryAlg (BitString (n + r)) Bool (Fin k → BitString n)
          (m * (oracleQueryCount G + oracleQueryCount C)) :=
      QueryAlg.seqFin (fun i : Fin m =>
        (QueryAlg.ofCircuit G (rs i)).bind fun x =>
          (QueryAlg.ofCircuit C x).map fun out => (x, out 0)) |>.map fun pairs =>
        extractKDistinct (k := k) (fun i => (pairs i).1) (fun i => (pairs i).2)
    have hT_eval (rs : Fin m → BitString (2 * s + n)) (O : BitString (n + r) → Bool) :
        (T_G rs).eval O = extractKDistinct (k := k)
          (fun i => G.eval (oracleInterpretation O) (rs i))
          (fun i => C.eval (oracleInterpretation O) (G.eval (oracleInterpretation O) (rs i)) 0)
            := by
      simp [T_G, QueryAlg.eval_map, QueryAlg.eval_seqFin, QueryAlg.eval_bind,
        QueryAlg.eval_ofCircuit]
    have hq_le : 16 * δ * ((m * (oracleQueryCount G + oracleQueryCount C) : ℕ) : ℝ) ≤ (k : ℝ) := by
      have hqG : oracleQueryCount G ≤ s := (oracleQueryCount_le_oracleWireSize G).trans hGsize
      have hqC : oracleQueryCount C ≤ s := hC_q.trans (hℓ_le.trans hns)
      have hq_nat : m * (oracleQueryCount G + oracleQueryCount C) ≤ 4 * k * s * s := by
        dsimp only [m]
        have hsum_q : oracleQueryCount G + oracleQueryCount C ≤ 2 * s := by omega
        calc 2 * k * s * (oracleQueryCount G + oracleQueryCount C)
            ≤ 2 * k * s * (2 * s) := Nat.mul_le_mul_left _ hsum_q
          _ = 4 * k * s * s := by ring
      have h64_s2 : 64 * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := by
        have hnat : 64 * s * s ≤ 2 ^ (n / 2) := by
          have h1 : s * s ≤ 2 ^ (2 * (n / 5)) := by
            rw [mul_comm 2, pow_mul, sq]; exact Nat.mul_le_mul hs_hi hs_hi
          have h2 : 64 * 2 ^ (2 * (n / 5)) = 2 ^ (6 + 2 * (n / 5)) := by rw [pow_add]; norm_num
          calc 64 * s * s = 64 * (s * s) := by ring
            _ ≤ 64 * 2 ^ (2 * (n / 5)) := Nat.mul_le_mul_left 64 h1
            _ = 2 ^ (6 + 2 * (n / 5)) := h2
            _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right two_pos (by omega)
        have hcast : ((64 * s * s : ℕ) : ℝ) ≤ ((2 ^ (n / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        have hsq : 64 * (s : ℝ) * (s : ℝ) = 64 * (s : ℝ) ^ 2 := by ring
        linarith
      have hq_r : ((m * (oracleQueryCount G + oracleQueryCount C) : ℕ) : ℝ) ≤
        4 * (k : ℝ) * (s : ℝ) ^ 2 := by
        have hcast : ((m * (oracleQueryCount G + oracleQueryCount C) : ℕ) : ℝ) ≤
          ((4 * k * s * s : ℕ) : ℝ) := by exact_mod_cast hq_nat
        push_cast at hcast ⊢
        have hsq : 4 * (k : ℝ) * (s : ℝ) * (s : ℝ) = 4 * (k : ℝ) * (s : ℝ) ^ 2 := by ring
        linarith
      have hδ_val : δ = ((2 : ℝ) ^ (n / 2))⁻¹ := by dsimp only [δ]; rw [zpow_neg, zpow_natCast]
      have h1 : 16 * ((2 : ℝ) ^ (n / 2))⁻¹ * ((m * (oracleQueryCount G +
        oracleQueryCount C) : ℕ) : ℝ) ≤
          ((2 : ℝ) ^ (n / 2))⁻¹ * (64 * (s : ℝ) ^ 2) * (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hq_r
          (by positivity : (0 : ℝ) ≤ 16 * ((2 : ℝ) ^ (n / 2))⁻¹)
        linarith
      have h2 : ((2 : ℝ) ^ (n / 2))⁻¹ * (64 * (s : ℝ) ^ 2) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact h64_s2
      calc 16 * δ * ((m * (oracleQueryCount G + oracleQueryCount C) : ℕ) : ℝ)
          = 16 * ((2 : ℝ) ^ (n / 2))⁻¹ * ((m * (oracleQueryCount G +
              oracleQueryCount C) : ℕ) : ℝ) := congrArg (fun x => 16 * x * _) hδ_val
        _ ≤ ((2 : ℝ) ^ (n / 2))⁻¹ * (64 * (s : ℝ) ^ 2) * (k : ℝ) := h1
        _ ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (k : ℝ) := one_mul _
    let μJoint : PMF ((BitString (n + r) → Bool) × (Fin m → BitString (2 * s + n))) :=
      μO.bind fun O => (PMF.uniformOfFintype (Fin m → BitString (2 * s + n))).map fun rs => (O, rs)
    have hT_avg :
        (μJoint.toOuterMeasure
          {p | Function.Injective ((T_G p.2).eval p.1) ∧
            ∀ j : Fin k, C.eval (oracleInterpretation p.1) ((T_G p.2).eval p.1 j) 0 =
              true}).toReal ≤
        Real.exp (-((k : ℝ) / 6)) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type_right]
      refine le_of_eq_of_le (b := ∑ rs : Fin m → BitString (2 * s + n),
          ((PMF.uniformOfFintype (Fin m → BitString (2 * s + n))) rs).toReal *
            (μO.toOuterMeasure {O | Function.Injective ((T_G rs).eval O) ∧
              ∀ j : Fin k, C.eval (oracleInterpretation O) ((T_G rs).eval O j) 0 =
                true}).toReal) ?_ ?_
      · refine Finset.sum_congr rfl fun rs _ => ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun O _ => ?_
        rw [Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
        simp only [Set.mem_ofPred_eq]
        by_cases h : Function.Injective ((T_G rs).eval O) ∧
            ∀ j : Fin k, C.eval (oracleInterpretation O) ((T_G rs).eval O j) 0 = true
        · rw [ite_eq_left h, ite_eq_left h, mul_comm]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      · calc ∑ rs, ((PMF.uniformOfFintype _) rs).toReal * (μO.toOuterMeasure _).toReal
            ≤ ∑ rs, ((PMF.uniformOfFintype _) rs).toReal * Real.exp (-((k : ℝ) / 6)) :=
              Finset.sum_le_sum fun rs _ => mul_le_mul_of_nonneg_left (hLB1 (T_G rs) hq_le)
                ENNReal.toReal_nonneg
          _ = Real.exp (-((k : ℝ) / 6)) := by
              rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hT_lb :
        (1 / 2 : ℝ) * (μO.toOuterMeasure
          {O | EpsKHit (oracleCircuitDistribution O G) (H_of O) (1 / (s : ℝ)) k}).toReal ≤
        (μJoint.toOuterMeasure
          {p | Function.Injective ((T_G p.2).eval p.1) ∧
            ∀ j : Fin k, C.eval (oracleInterpretation p.1) ((T_G p.2).eval p.1 j) 0 =
              true}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun O _ => ?_
      simp only [Set.mem_ofPred_eq]
      by_cases hhit : EpsKHit (oracleCircuitDistribution O G) (H_of O) (1 / (s : ℝ)) k
      · rw [ite_eq_left hhit]
        have hmany := prop_hitting_to_many (by positivity) hkm hhit
        have hiid_eq : Cslib.Probability.PMF.iid (oracleCircuitDistribution O G) m =
            (PMF.uniformOfFintype (Fin m → BitString (2 * s + n))).map
              (fun rs i => G.eval (oracleInterpretation O) (rs i)) := by
          ext ys
          rw [Cslib.Probability.PMF.iid_apply, PMF.map_apply, tsum_fintype]
          simp only [oracleCircuitDistribution_eq_map, PMF.map_apply, tsum_fintype]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun rs _ => ?_
          have hcard : Fintype.card (Fin m → BitString (2 * s + n)) =
              (Fintype.card (BitString (2 * s + n))) ^ m := by simp
          by_cases hys : ys = fun i => G.eval (oracleInterpretation O) (rs i)
          · rw [ite_eq_left hys, PMF.uniformOfFintype_apply, hcard, Nat.cast_pow, ENNReal.inv_pow]
            trans (∏ _i : Fin m, ((Fintype.card (BitString (2 * s + n)) : ℝ≥0∞)⁻¹))
            · exact Finset.prod_congr rfl fun i _ => by
                simp [congrFun hys i, PMF.uniformOfFintype_apply]
            · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          · rw [ite_eq_right hys]
            have ⟨i, hi⟩ : ∃ i, ys i ≠ G.eval (oracleInterpretation O) (rs i) := by
              by_contra h; push Not at h; exact hys (funext h)
            refine Finset.prod_eq_zero (M₀ := ℝ≥0∞) (Finset.mem_univ i) ?_
            simp [hi]
        rw [hiid_eq] at hmany
        have hprob_rs : (1 / 2 : ℝ) ≤
            ((PMF.uniformOfFintype (Fin m → BitString (2 * s + n))).toOuterMeasure
              {rs | Function.Injective ((T_G rs).eval O) ∧
                ∀ j : Fin k, C.eval (oracleInterpretation O) ((T_G rs).eval O j) 0 =
                  true}).toReal := by
          refine hmany.trans ?_
          rw [PMF.toOuterMeasure_map_apply]
          refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun rs hrs => ?_
          change k ≤ ((Finset.univ.image fun i =>
            G.eval (oracleInterpretation O) (rs i)) ∩ H_of O).card at hrs
          have hset_eq : (Finset.univ.image fun i =>
              G.eval (oracleInterpretation O) (rs i)) ∩ H_of O =
              (Finset.univ.filter fun i : Fin m =>
                C.eval (oracleInterpretation O) (G.eval (oracleInterpretation O) (rs i)) 0 =
                  true).image
                (fun i => G.eval (oracleInterpretation O) (rs i)) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_filter, H_of]
            exact ⟨fun ⟨⟨i, hi⟩, hacc⟩ => ⟨i, by rwa [hi], hi⟩,
              fun ⟨i, hacc, hi⟩ => ⟨⟨i, hi⟩, by rwa [← hi]⟩⟩
          rw [hset_eq] at hrs
          obtain ⟨hinj, hmem⟩ := extractKDistinct_spec
            (fun i => G.eval (oracleInterpretation O) (rs i))
            (fun i => C.eval (oracleInterpretation O)
              (G.eval (oracleInterpretation O) (rs i)) 0) hrs
          simp only [Set.mem_ofPred_eq]
          rw [hT_eval rs O]
          refine ⟨hinj, fun j => ?_⟩
          obtain ⟨i, hi, hacc⟩ := hmem j; rwa [← hi]
        refine le_trans (b := (μO O).toReal *
            ((PMF.uniformOfFintype (Fin m → BitString (2 * s + n))).toOuterMeasure
              {rs | Function.Injective ((T_G rs).eval O) ∧
                ∀ j : Fin k, C.eval (oracleInterpretation O) ((T_G rs).eval O j) 0 =
                  true}).toReal) ?_ (le_of_eq ?_)
        · rw [mul_comm (1 / 2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hprob_rs ENNReal.toReal_nonneg
        · rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun rs _ => ?_
          rw [Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
          simp only [Set.mem_ofPred_eq]
          by_cases h : Function.Injective ((T_G rs).eval O) ∧
              ∀ j : Fin k, C.eval (oracleInterpretation O) ((T_G rs).eval O j) 0 = true
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      · rw [ite_eq_right hhit, mul_zero]
        exact Finset.sum_nonneg fun rs _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    linarith
  have hbadHit : (μO.toOuterMeasure badHit).toReal ≤ 1 / (2 * (n : ℝ)) := by
    have hper_s : ∀ s ∈ Finset.Icc n (2 ^ (n / 5)),
        (μO.toOuterMeasure {O | ∃ D : PMF (BitString n),
          IsSizeSOracleDistribution (n + r) n s O D ∧
            EpsKHit D (H_of O) (1 / (s : ℝ)) (kOf s)}).toReal ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
      intro s hs
      have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
      obtain ⟨F, hFcard, hFsize, hFcover⟩ :=
        exists_finset_oracleCircuits_le (n + r) n s (by omega)
      have hsub_F : {O | ∃ D : PMF (BitString n),
          IsSizeSOracleDistribution (n + r) n s O D ∧ EpsKHit D (H_of O) (1 / (s : ℝ)) (kOf s)} ⊆
          ⋃ G ∈ F, {O | EpsKHit (oracleCircuitDistribution O G) (H_of O) (1 / (s : ℝ)) (kOf s)}
            := by
        rintro O ⟨D, hD, hhit⟩
        obtain ⟨G, hGF, rfl⟩ := hFcover O D hD
        exact Set.mem_biUnion hGF hhit
      have hub_G := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μO hsub_F).trans
        ((outerMeasure_biUnion_finset_le μO F _).trans
          (Finset.sum_le_sum fun G hG => hsingle_G s hs G (hFsize G hG)))
      rw [Finset.sum_const, nsmul_eq_mul] at hub_G
      refine hub_G.trans ?_
      have hFcard_pow : (F.card : ℝ) ≤ ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) := by
        have hnat : F.card ≤ (8 * (s + n + 2)) ^ (4 * s + n + 1) := by
          refine hFcard.trans ?_
          have h1 : s + 1 ≤ 8 * (s + n + 2) := by omega
          have h2 : 6 ^ s ≤ (8 * (s + n + 2)) ^ s := Nat.pow_le_pow_left (by omega) s
          have h3 : (3 * s + n + 1) ^ (2 * s + n) ≤ (8 * (s + n + 2)) ^ (2 * s + n) :=
            Nat.pow_le_pow_left (by omega) _
          calc (s + 1) * 6 ^ s * (3 * s + n + 1) ^ (2 * s + n)
              ≤ (8 * (s + n + 2)) * (8 * (s + n + 2)) ^ s * (8 * (s + n + 2)) ^ (2 * s + n) :=
                Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            _ = (8 * (s + n + 2)) ^ (1 + s + (2 * s + n)) := by
                conv_rhs => rw [pow_add, pow_add, pow_one]
            _ ≤ (8 * (s + n + 2)) ^ (4 * s + n + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hnat
      have hs_ge_N0 : (144000 : ℝ) ^ (200 : ℕ) ≤ (s : ℝ) := by
        have : 144000 ^ 200 ≤ s := by dsimp only [N₀] at hn; omega
        exact_mod_cast this
      have hs_pos : (0 : ℝ) < s := by positivity
      have hlog_le : Real.log ((s : ℝ) + 2) ≤ 400 * (s : ℝ) ^ ((1 : ℝ) / 200) := by
        have hu_pos : (0 : ℝ) < ((s : ℝ) + 2) ^ ((1 : ℝ) / 200) :=
          Real.rpow_pos_of_pos (by positivity) _
        have h1 : Real.log (((s : ℝ) + 2) ^ ((1 : ℝ) / 200)) ≤ ((s : ℝ) + 2) ^ ((1 : ℝ) / 200) := by
          linarith [Real.log_le_sub_one_of_pos hu_pos]
        rw [Real.log_rpow (by positivity)] at h1
        have h2 : ((s : ℝ) + 2) ^ ((1 : ℝ) / 200) ≤ 2 * (s : ℝ) ^ ((1 : ℝ) / 200) := by
          have hs2 : (s : ℝ) + 2 ≤ 2 * (s : ℝ) := by
            have : (2 : ℝ) ≤ s := by exact_mod_cast (by dsimp only [N₀] at hn; omega : 2 ≤ s)
            linarith
          calc ((s : ℝ) + 2) ^ ((1 : ℝ) / 200) ≤ (2 * (s : ℝ)) ^ ((1 : ℝ) / 200) :=
                Real.rpow_le_rpow (by positivity) hs2 (by norm_num)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 200) * (s : ℝ) ^ ((1 : ℝ) / 200) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 2 * (s : ℝ) ^ ((1 : ℝ) / 200) := by
                have h2p : (2 : ℝ) ^ ((1 : ℝ) / 200) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                rw [Real.rpow_one] at h2p
                exact mul_le_mul_of_nonneg_right h2p (by positivity)
        linarith
      have h30_le : 30 * (s : ℝ) * Real.log ((s : ℝ) + 2) ≤ (s : ℝ) ^ ((101 : ℝ) / 100) / 12 := by
        have h144 : (144000 : ℝ) ≤ (s : ℝ) ^ ((1 : ℝ) / 200) := by
          have hpow := Real.rpow_le_rpow (by positivity) hs_ge_N0 (by norm_num : (0 : ℝ) ≤
            (1 : ℝ) / 200)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
          norm_num at hpow; exact hpow
        have hsplit : (s : ℝ) ^ ((101 : ℝ) / 100) =
            (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 200) * (s : ℝ) ^ ((1 : ℝ) / 200) := by
          symm
          calc (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 200) * (s : ℝ) ^ ((1 : ℝ) / 200)
              = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 200) * (s : ℝ) ^ ((1 : ℝ) / 200) := by
                rw [Real.rpow_one]
            _ = (s : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 200 + (1 : ℝ) / 200) := by
                rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
            _ = (s : ℝ) ^ ((101 : ℝ) / 100) := by congr 1; norm_num
        rw [hsplit]
        have h1 : 30 * (s : ℝ) * Real.log ((s : ℝ) + 2) ≤
            12000 * (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 200) := by nlinarith
        have hnn : (0 : ℝ) ≤ (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 200) := by positivity
        nlinarith
      have hpow_le : ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) ≤
          Real.exp (30 * (s : ℝ) * Real.log ((s : ℝ) + 2)) := by
        have hbase : ((8 * (s + n + 2) : ℕ) : ℝ) ≤ ((s : ℝ) + 2) ^ (5 : ℕ) := by
          have h1 : 8 * (s + n + 2) ≤ 16 * (s + 2) := by omega
          have h4 : 16 ≤ (s + 2) ^ 4 := by
            have := Nat.pow_le_pow_left (by omega : 3 ≤ s + 2) 4; omega
          have htot : 8 * (s + n + 2) ≤ (s + 2) ^ 5 := h1.trans (by
            calc 16 * (s + 2) ≤ (s + 2) ^ 4 * (s + 2) := Nat.mul_le_mul_right _ h4
              _ = (s + 2) ^ 5 := by ring)
          exact_mod_cast htot
        have h1 : ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) ≤
            (((s : ℝ) + 2) ^ (5 : ℕ)) ^ (6 * s) :=
          (pow_le_pow_left₀ (by positivity) hbase _).trans
            (pow_le_pow_right₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (s : ℝ) + 2)) (by omega))
        refine h1.trans ?_
        rw [← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < ((s : ℝ) + 2) ^ (5 * (6 * s))),
          Real.log_pow]
        refine Real.exp_le_exp.mpr ?_; push_cast; ring_nf; exact le_rfl
      have hk_ge : (s : ℝ) ^ ((101 : ℝ) / 100) ≤ (kOf s : ℝ) := Nat.le_ceil _
      have h8_le : 8 * (2 : ℝ) ^ s ≤ Real.exp ((s : ℝ) ^ ((101 : ℝ) / 100) / 12) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2s : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ s), Real.log_pow]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have h8 : (8 : ℝ) ≤ Real.exp (s : ℝ) := by
          have : (8 : ℝ) ≤ s := by exact_mod_cast (by dsimp only [N₀] at hn; omega : 8 ≤ s)
          linarith [Real.add_one_le_exp (s : ℝ)]
        have h2s_le : 2 * (s : ℝ) ≤ (s : ℝ) ^ ((101 : ℝ) / 100) / 12 := by
          have h100 : (24 : ℝ) ≤ (s : ℝ) ^ ((1 : ℝ) / 100) := by
            have h24 : (24 : ℝ) ^ (100 : ℕ) ≤ (s : ℝ) := by
              have hle : (24 : ℝ) ^ (100 : ℕ) ≤ (144000 : ℝ) ^ (200 : ℕ) :=
                (pow_le_pow_left₀ (by norm_num) (by norm_num) 100).trans
                  (pow_le_pow_right₀ (by norm_num) (by decide))
              exact hle.trans hs_ge_N0
            have hpow := Real.rpow_le_rpow (by positivity) h24 (by norm_num : (0 : ℝ) ≤
              (1 : ℝ) / 100)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
            norm_num at hpow; exact hpow
          have hsplit : (s : ℝ) ^ ((101 : ℝ) / 100) = (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 100) := by
            symm
            calc (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 100)
                = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 100) := by rw [Real.rpow_one]
              _ = (s : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 100) := by rw [← Real.rpow_add hs_pos]
              _ = (s : ℝ) ^ ((101 : ℝ) / 100) := by congr 1; norm_num
          rw [hsplit]; nlinarith
        calc 8 * (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) * Real.exp (s : ℝ) :=
              mul_le_mul h8 h2s (by positivity) (by positivity)
          _ = Real.exp (2 * (s : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((s : ℝ) ^ ((101 : ℝ) / 100) / 12) := Real.exp_le_exp.mpr h2s_le
      calc (F.card : ℝ) * (2 * Real.exp (-((kOf s : ℝ) / 6)))
          ≤ Real.exp (30 * (s : ℝ) * Real.log ((s : ℝ) + 2)) *
              (2 * Real.exp (-((s : ℝ) ^ ((101 : ℝ) / 100) / 6))) := by
            gcongr; exact hFcard_pow.trans hpow_le
        _ ≤ Real.exp ((s : ℝ) ^ ((101 : ℝ) / 100) / 12) *
              (2 * Real.exp (-((s : ℝ) ^ ((101 : ℝ) / 100) / 6))) := by gcongr
        _ = 2 * Real.exp (-((s : ℝ) ^ ((101 : ℝ) / 100) / 12)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
            rw [one_div_pow, one_div_mul_one_div, le_div_iff₀ (by positivity)]
            calc 2 * Real.exp (-((s : ℝ) ^ ((101 : ℝ) / 100) / 12)) * (4 * (2 : ℝ) ^ s)
                = (8 * (2 : ℝ) ^ s) * Real.exp (-((s : ℝ) ^ ((101 : ℝ) / 100) / 12)) := by ring
              _ ≤ Real.exp ((s : ℝ) ^ ((101 : ℝ) / 100) / 12) *
                    Real.exp (-((s : ℝ) ^ ((101 : ℝ) / 100) / 12)) :=
                  mul_le_mul_of_nonneg_right h8_le (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsub_bh : badHit ⊆ ⋃ s ∈ Finset.Icc n (2 ^ (n / 5)),
        {O | ∃ D : PMF (BitString n),
          IsSizeSOracleDistribution (n + r) n s O D ∧
            EpsKHit D (H_of O) (1 / (s : ℝ)) (kOf s)} := by
      rintro O ⟨s, hs, D, hD, hhit⟩; exact Set.mem_biUnion hs ⟨D, hD, hhit⟩
    have hub := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μO hsub_bh).trans
      ((outerMeasure_biUnion_finset_le μO (Finset.Icc n (2 ^ (n / 5))) _).trans
        (Finset.sum_le_sum hper_s))
    refine hub.trans ?_
    rw [← Finset.mul_sum]
    have hsum_half : ∑ s ∈ Finset.Icc n (2 ^ (n / 5)), (1 / 2 : ℝ) ^ s ≤ 2 * (1 / 2 : ℝ) ^ n := by
      have hshift : ∑ s ∈ Finset.Icc n (2 ^ (n / 5)), (1 / 2 : ℝ) ^ s =
          (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range (2 ^ (n / 5) + 1 - n), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun s => s - n) (fun j => j + n)
          (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
          (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun s hs => by have := Finset.mem_Icc.mp hs; omega) (fun j _ => by omega)
          (fun s hs => by rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hs).1])
      rw [hshift, mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ (n / 5) + 1 - n) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (2 ^ (n / 5) + 1 - n) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (2 ^ (n / 5) + 1 - n) := by ring
      linarith
    have h2n_ge_n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (1 / 4 : ℝ) * ∑ s ∈ Finset.Icc n (2 ^ (n / 5)), (1 / 2 : ℝ) ^ s
        ≤ (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) := by gcongr
      _ = 1 / (2 * (2 : ℝ) ^ n) := by rw [one_div_pow]; ring
      _ ≤ 1 / (2 * (n : ℝ)) := by gcongr
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μO
    {O | (2 : ℝ) ^ (n - n / 2) ≤ ((H_of O).card : ℝ) ∧
      ∀ s : ℕ, n ≤ s → s ≤ 2 ^ (n / 5) → ∀ D : PMF (BitString n),
        IsSizeSOracleDistribution (n + r) n s O D →
          ¬ EpsKHit D (H_of O) (1 / (s : ℝ)) (kOf s)}
  have hsub_compl :
      {O : BitString (n + r) → Bool | (2 : ℝ) ^ (n - n / 2) ≤ ((H_of O).card : ℝ) ∧
        ∀ s : ℕ, n ≤ s → s ≤ 2 ^ (n / 5) → ∀ D : PMF (BitString n),
          IsSizeSOracleDistribution (n + r) n s O D →
            ¬ EpsKHit D (H_of O) (1 / (s : ℝ)) (kOf s)}ᶜ ⊆ badLarge ∪ badHit := by
    intro O hO
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hO
    by_cases hl : (2 : ℝ) ^ (n - n / 2) ≤ ((H_of O).card : ℝ)
    · right; obtain ⟨s, hns, hshi, D, hD, hhit⟩ := hO hl
      exact ⟨s, Finset.mem_Icc.mpr ⟨hns, hshi⟩, D, hD, hhit⟩
    · left; exact lt_of_not_ge hl
  have hunion : (μO.toOuterMeasure (badLarge ∪ badHit)).toReal ≤
      (μO.toOuterMeasure badLarge).toReal + (μO.toOuterMeasure badHit).toReal := by
    have h1 := MeasureTheory.measure_union_le (μ := μO.toOuterMeasure) badLarge badHit
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
       Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h2
  have hcompl_le := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μO hsub_compl).trans hunion
  have hhalf : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    field_simp [hn_pos.ne']; ring
  linarith

/-! ### Theorem `thm:computational-sep-with-random-oracle` (`Hardness.tex:323-332`) -/

/-- A `q`-query oracle learner that takes `m` labeled training examples and makes `q` adaptive
queries to a pair of oracles `(O_H, O_F)`, outputting a hypothesis `BitString n → Bool`. -/
abbrev OraclePACLearner (w n m q : ℕ) :=
  (Fin m → BitString n × Bool) → QueryAlg (BitString w ⊕ (BitString n × BitString n)) Bool
    (BooleanFunction n) q

/-- The finite set of `O_F`-keys queried by a `QueryAlg` along its execution on oracle `O`. -/
private def queriedKeys {w n : ℕ} :
    ∀ {q' : ℕ}, QueryAlg (BitString w ⊕ (BitString n × BitString n)) Bool (BooleanFunction n) q' →
      (BitString w ⊕ (BitString n × BitString n) → Bool) → Finset (BitString n)
  | 0, .done _, _ => ∅
  | _ + 1, .query a next, O =>
    let rest := queriedKeys (next (O a)) O
    match a with
    | .inl _ => rest
    | .inr (k', _) => insert k' rest

/-- **Theorem `thm:computational-sep-with-random-oracle`** (`Hardness.tex:323-332`,
`Intro.tex:207-212`): relative to a random oracle `O = (O_H, O_F)`, for sufficiently large `n`,
with probability `≥ 1 - 1 / n` over `O_H`, the concept class
`C_O = {x ↦ O_F(k, x) ∧ 1[x ∈ H_{O_H}] | k ∈ {0, 1}^n}` satisfies:
1. Every concept in `C_O` is computed by a size-`O(n^2)` oracle circuit.
2. **Easy in samplable PAC**: for every `n ≤ s ≤ 2^{n/5}`, the oracle-free `memorizeLearner`
   learns `C_O` to error `6 / s` over all size-`s` oracle distributions using `O(s^{2.01})`
   samples and DNF hypothesis size `O(n * s^{2.01})`.
3. **Hard in standard PAC**: over `Unif(H_{O_H})`, any `q`-query oracle learner using `m` samples
   with `q / 2^n + m / |H_{O_H}| ≤ 1 / 4` incurs average expected error at least `3 / 8`. -/
theorem thm_computational_sep_with_random_oracle :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (r : ℕ) (C : Circuit (oracleSignature (n + r)) n 1),
        r ≤ n ∧
        oracleWireSize C ≤ 4 * n ^ 2 + 3 ∧
        1 - (1 : ℝ) / (n : ℝ) ≤
          ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
            {O_H |
              let H : Finset (BitString n) :=
                Finset.univ.filter fun x => C.eval (oracleInterpretation O_H) x 0 = true
              ∃ hHne : H.Nonempty,
                (2 : ℝ) ^ (n - n / 2) ≤ (H.card : ℝ) ∧
                (∀ (O_F : BitString n × BitString n → Bool) (s : ℕ),
                  n ≤ s → s ≤ 2 ^ (n / 5) →
                  let C_O : ConceptClass (BitString n) Bool :=
                    restrictClass H {f | ∃ k : BitString n, f = fun x => O_F (k, x)}
                  let k_ev := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
                  let m := max 1 ⌈(k_ev : ℝ) / (1 / (s : ℝ))⌉₊
                  ∀ D : PMF (BitString n), IsSizeSOracleDistribution (n + r) n s O_H D →
                    PACLearnsOver (detToRPACLearner (memorizeLearner n m)) C_O D (6 / (s : ℝ)) ∧
                    ∀ S : Fin m → BitString n × Bool,
                      complexity Boolean.interpretation (single (memorizeLearner n m S)) ≤
                        m * (2 * n + 2) + 1) ∧
                (∀ {m q : ℕ} (L : OraclePACLearner (n + r) n m q),
                  (q : ℝ) / (2 : ℝ) ^ n + (m : ℝ) / (H.card : ℝ) ≤ 1 / 4 →
                  (3 / 8 : ℝ) ≤
                    ∑ O_F : BitString n × BitString n → Bool,
                      ((PMF.uniformOfFintype _) O_F).toReal *
                      ∑ k : BitString n, ((PMF.uniformOfFintype _) k).toReal *
                        ∑ xs : Fin m → BitString n,
                          ((Cslib.Probability.PMF.iid (PMF.uniformOfFinset H hHne) m) xs).toReal *
                          trueError (PMF.uniformOfFinset H hHne)
                            (restrictFn H fun x => O_F (k, x))
                            ((L fun i => (xs i, restrictFn H (fun x => O_F (k, x)) (xs i))).eval
                              (Sum.elim O_H O_F)))}).toReal := by
  classical
  obtain ⟨N₀, hN₀⟩ := thm_hard_to_sample_relative_to_random_oracle
  refine ⟨max 1 N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  obtain ⟨r, C, hr_le, hC_wire, hprob⟩ := hN₀ n ((le_max_right 1 N₀).trans hn)
  refine ⟨r, C, hr_le, hC_wire, hprob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)⟩
  intro O_H ⟨hHcard, hev⟩
  let H : Finset (BitString n) :=
    Finset.univ.filter fun x => C.eval (oracleInterpretation O_H) x 0 = true
  have hHne : H.Nonempty := Finset.card_pos.mp (by
    have : (1 : ℝ) ≤ (H.card : ℝ) := (one_le_pow₀ (by norm_num)).trans hHcard
    exact_mod_cast this)
  refine ⟨hHne, hHcard, ?_, ?_⟩
  · -- Item 2: Oracle-free memorization learner over size-`s` oracle distributions.
    intro O_F s hns hshi
    dsimp only
    intro D hD
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hε_pos : 0 < 1 / (s : ℝ) := by positivity
    let k_ev := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
    let m := max 1 ⌈(k_ev : ℝ) / (1 / (s : ℝ))⌉₊
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hkm : (k_ev : ℝ) ≤ (m : ℝ) * (1 / (s : ℝ)) :=
      (div_le_iff₀ hε_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    refine ⟨fun g hg => ?_, complexity_memorizeLearner_le n m⟩
    obtain ⟨f, _, rfl⟩ := mem_restrictClass.mp hg
    have hmiss : EpsKMiss D H (1 / (s : ℝ)) k_ev :=
      not_not.mp ((not_congr epsKHit_iff_not_epsKMiss).mp (hev s hns hshi D hD))
    have hexp := expectedError_memorizeLearner_le hm1 hmiss f
    have hexp2 : expectedError (detToRPACLearner (memorizeLearner n m)) D (restrictFn H f) ≤
        2 * (1 / (s : ℝ)) := by
      have h1 : (k_ev : ℝ) / (Real.exp 1 * (m : ℝ)) ≤ 1 / (s : ℝ) := by
        rw [div_le_iff₀ (mul_pos (Real.exp_pos 1) hm_pos)]
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      linarith
    let μout := (labeledSampleDist D (restrictFn H f) m).bind
      (detToRPACLearner (memorizeLearner n m))
    have hmarkov : (6 / (s : ℝ)) *
        (μout.toOuterMeasure {h | 6 / (s : ℝ) < trueError D (restrictFn H f) h}).toReal ≤
        expectedError (detToRPACLearner (memorizeLearner n m)) D (restrictFn H f) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, expectedError_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      split_ifs with hh
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_lt hh) ENNReal.toReal_nonneg
      · rw [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (trueError_nonneg D _ h)
    have hfail : (μout.toOuterMeasure {h | 6 / (s : ℝ) < trueError D (restrictFn H f) h}).toReal ≤
      1 / 3 := by
      have h6 : 6 / (s : ℝ) = 6 * (1 / (s : ℝ)) := by ring
      rw [h6] at hmarkov ⊢
      nlinarith only [hmarkov, hexp2, hε_pos]
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μout
      {h | trueError D (restrictFn H f) h ≤ 6 / (s : ℝ)}
    have hceq : {h : BooleanFunction n | trueError D (restrictFn H f) h ≤ 6 / (s : ℝ)}ᶜ =
        {h : BooleanFunction n | 6 / (s : ℝ) < trueError D (restrictFn H f) h} := by ext h; simp
    rw [hceq] at hcomp; linarith
  · -- Item 3: Coupling proof for `q`-query `m`-sample lower bound over uniform `(O_F, k)`.
    intro m q L hqm
    let D := PMF.uniformOfFinset H hHne
    let μOF := PMF.uniformOfFintype (BitString n × BitString n → Bool)
    let μK := PMF.uniformOfFintype (BitString n)
    let μG := PMF.uniformOfFintype (BitString n → Bool)
    let μXS := Cslib.Probability.PMF.iid D m
    have hcard_qk : ∀ {q' : ℕ}
        (T : QueryAlg (BitString (n + r) ⊕ BitString n × BitString n) Bool (BooleanFunction n) q')
        (O : BitString (n + r) ⊕ BitString n × BitString n → Bool),
        (queriedKeys T O).card ≤ q' := by
      intro q' T
      induction T with
      | done _ => intro _; simp [queriedKeys]
      | query a next ih =>
        intro O
        cases a with
        | inl _ => exact (ih (O _) O).trans (Nat.le_succ _)
        | inr kx => exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (O _) O) 1)
    let patchRow (O_F : BitString n × BitString n → Bool) (k : BitString n)
        (g : BitString n → Bool) : BitString n × BitString n → Bool :=
      fun p => if p.1 = k then g p.2 else O_F p
    have heval_patch : ∀ {q' : ℕ}
        (T : QueryAlg (BitString (n + r) ⊕ BitString n × BitString n) Bool (BooleanFunction n) q')
        (O_F : BitString n × BitString n → Bool) (k : BitString n) (g : BitString n → Bool),
        k ∉ queriedKeys T (Sum.elim O_H O_F) →
        T.eval (Sum.elim O_H (patchRow O_F k g)) = T.eval (Sum.elim O_H O_F) := by
      intro q' T
      induction T with
      | done _ => intro _ _ _ _; simp [QueryAlg.eval_done]
      | query a next ih =>
        intro O_F k g hnot
        cases a with
        | inl z =>
          simp only [queriedKeys, QueryAlg.eval_query, Sum.elim_inl] at hnot ⊢
          exact ih (O_H z) O_F k g hnot
        | inr kx =>
          rcases kx with ⟨k', x'⟩
          simp only [queriedKeys, Finset.mem_insert, not_or] at hnot
          have hne : k' ≠ k := Ne.symm hnot.1
          simp only [QueryAlg.eval_query, Sum.elim_inr, patchRow, ite_eq_right hne]
          exact ih (O_F (k', x')) O_F k g hnot.2
    -- Step 1: Replacing row `k` of uniform `O_F` with independent uniform `g` preserves
    -- expectation.
    have hrow_invar (k : BitString n) (F : (BitString n × BitString n → Bool) → ℝ) :
        ∑ O_F, (μOF O_F).toReal * F O_F =
        ∑ O_F, (μOF O_F).toReal * ∑ g, (μG g).toReal * F (patchRow O_F k g) := by
      let Rest := {p : BitString n × BitString n // p.1 ≠ k}
      let eRow : (BitString n × BitString n → Bool) ≃ (BitString n → Bool) × (Rest → Bool) :=
        { toFun := fun O_F => (fun x => O_F (k, x), fun p => O_F p.1)
          invFun := fun q p => if h : p.1 = k then q.1 p.2 else q.2 ⟨p, h⟩
          left_inv := fun O_F => funext fun ⟨k', x'⟩ => by
            by_cases h : k' = k
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨g0, rest⟩ => Prod.ext (funext fun x => by simp)
            (funext fun ⟨⟨k', x'⟩, hne⟩ => by simp [hne]) }
      have hcard_OF : Fintype.card (BitString n × BitString n → Bool) =
          Fintype.card (BitString n → Bool) * Fintype.card (Rest → Bool) := by
        simpa [Fintype.card_prod] using Fintype.card_congr eRow
      have hμOF_val (O_F : BitString n × BitString n → Bool) :
          (μOF O_F).toReal = (μG (eRow O_F).1).toReal * ((Fintype.card (Rest → Bool) : ℝ))⁻¹ := by
        simp only [μOF, μG, PMF.uniformOfFintype_apply, hcard_OF, Nat.cast_mul, ENNReal.toReal_inv,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]
      have hpatch_eq (g0 g : BitString n → Bool) (rest : Rest → Bool) :
          patchRow (eRow.symm (g0, rest)) k g = eRow.symm (g, rest) := by
        funext ⟨k', x'⟩
        by_cases h : k' = k
        · subst h; simp [patchRow, eRow]
        · simp [patchRow, eRow, h]
      have hlhs : ∑ O_F, (μOF O_F).toReal * F O_F =
          ∑ g, (μG g).toReal * ∑ rest : Rest → Bool,
            ((Fintype.card (Rest → Bool) : ℝ))⁻¹ * F (eRow.symm (g, rest)) := by
        rw [Fintype.sum_equiv eRow _ (fun p => (μG p.1).toReal * ((Fintype.card (Rest →
          Bool) : ℝ))⁻¹ *
            F (eRow.symm p)) (fun O_F => by rw [hμOF_val O_F, eRow.symm_apply_apply])]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hrhs : ∑ O_F, (μOF O_F).toReal * ∑ g, (μG g).toReal * F (patchRow O_F k g) =
          ∑ g, (μG g).toReal * ∑ rest : Rest → Bool,
            ((Fintype.card (Rest → Bool) : ℝ))⁻¹ * F (eRow.symm (g, rest)) := by
        rw [Fintype.sum_equiv eRow _ (fun p => (μG p.1).toReal * ((Fintype.card (Rest →
          Bool) : ℝ))⁻¹ *
            ∑ g, (μG g).toReal * F (eRow.symm (g, p.2))) (fun O_F => by rw [hμOF_val O_F]; rfl)]
        rw [Fintype.sum_prod_type]
        have hfac (g0 : BitString n → Bool) :
            ∑ rest : Rest → Bool, (μG g0).toReal * ((Fintype.card (Rest → Bool) : ℝ))⁻¹ *
              ∑ g, (μG g).toReal * F (eRow.symm (g, rest)) =
            (μG g0).toReal * ∑ rest : Rest → Bool, ((Fintype.card (Rest → Bool) : ℝ))⁻¹ *
              ∑ g, (μG g).toReal * F (eRow.symm (g, rest)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [hfac, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun rest _ => by ring
      exact hlhs.trans hrhs.symm
    -- Step 2: Apply `hrow_invar` and drop keys `k ∈ queriedKeys T_g (O_H, O_F)`.
    let T_of (xs : Fin m → BitString n) (g : BitString n → Bool) :=
      L fun i => (xs i, restrictFn H g (xs i))
    have hstep2 :
        (1 - (q : ℝ) / (2 : ℝ) ^ n) *
          (∑ O_F, (μOF O_F).toReal * ∑ xs, (μXS xs).toReal * ∑ g, (μG g).toReal *
            trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H O_F))) ≤
        ∑ O_F, (μOF O_F).toReal * ∑ k, (μK k).toReal * ∑ xs, (μXS xs).toReal *
          trueError D (restrictFn H fun x => O_F (k, x))
            ((L fun i => (xs i, restrictFn H (fun x => O_F (k,
              x)) (xs i))).eval (Sum.elim O_H O_F)) := by
      -- Swap `O_F` and `k` on RHS, apply `hrow_invar k`, then swap sums to put `k` innermost.
      have hrhs_eq :
          ∑ O_F, (μOF O_F).toReal * ∑ k, (μK k).toReal * ∑ xs, (μXS xs).toReal *
            trueError D (restrictFn H fun x => O_F (k, x))
              ((L fun i => (xs i, restrictFn H (fun x => O_F (k,
                x)) (xs i))).eval (Sum.elim O_H O_F)) =
          ∑ O_F, (μOF O_F).toReal * ∑ xs, (μXS xs).toReal * ∑ g, (μG g).toReal *
            ∑ k, (μK k).toReal *
              trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H (patchRow O_F k g)))
                := by
        conv_lhs => arg 2; ext O_F; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hper_k (k : BitString n) :
            ∑ O_F, (μOF O_F).toReal * ((μK k).toReal * ∑ xs, (μXS xs).toReal *
              trueError D (restrictFn H fun x => O_F (k, x))
                ((L fun i => (xs i, restrictFn H (fun x => O_F (k,
                  x)) (xs i))).eval (Sum.elim O_H O_F))) =
            ∑ O_F, (μOF O_F).toReal * ∑ g, (μG g).toReal * ((μK k).toReal * ∑ xs, (μXS xs).toReal *
              trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H (patchRow O_F k g))))
                := by
          have hi := hrow_invar k (fun O_F => (μK k).toReal * ∑ xs, (μXS xs).toReal *
            trueError D (restrictFn H fun x => O_F (k, x))
              ((L fun i => (xs i, restrictFn H (fun x => O_F (k,
                x)) (xs i))).eval (Sum.elim O_H O_F)))
          refine hi.trans (Finset.sum_congr rfl fun O_F _ => ?_)
          congr 1; refine Finset.sum_congr rfl fun g _ => ?_
          have hpg : (fun x => patchRow O_F k g (k, x)) = g := funext fun x => by simp [patchRow]
          simp [hpg, T_of]
        simp_rw [hper_k]
        -- Reorder sums `(k, O_F, g, xs) ↦ (O_F, xs, g, k)`.
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun O_F _ => ?_
        rw [Finset.sum_comm]
        -- Now `∑ g, ∑ k, ∑ xs` -> `∑ xs, ∑ g, ∑ k`.
        have h1 : ∀ g, ∑ k, ∑ xs, (μOF O_F).toReal * ((μG g).toReal * ((μK k).toReal *
            ((μXS xs).toReal * trueError D (restrictFn H g)
              ((T_of xs g).eval (Sum.elim O_H (patchRow O_F k g)))))) =
            ∑ xs, ∑ k, (μOF O_F).toReal * ((μXS xs).toReal * ((μG g).toReal *
              ((μK k).toReal * trueError D (restrictFn H g)
                ((T_of xs g).eval (Sum.elim O_H (patchRow O_F k g)))))) := fun g => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun k _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
      rw [hrhs_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun O_F _ => ?_
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => ?_) ENNReal.toReal_nonneg
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) ENNReal.toReal_nonneg
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      -- Innermost bound over `k`: restrict to `k ∉ queriedKeys (T_of xs g) (Sum.elim O_H O_F)`.
      let Q := queriedKeys (T_of xs g) (Sum.elim O_H O_F)
      have hQ_card : Q.card ≤ q := hcard_qk _ _
      have hprob_notQ : 1 - (q : ℝ) / (2 : ℝ) ^ n ≤ ∑ k ∈ Qᶜ, (μK k).toReal := by
        have hcongr : ∀ k ∈ Qᶜ, (μK k).toReal = ((2 : ℝ) ^ n)⁻¹ := fun _ _ => by
          simp [μK, PMF.uniformOfFintype_apply, BitString]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_compl, nsmul_eq_mul]
        have hcardK : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
        rw [hcardK]
        by_cases hq2n : q ≤ 2 ^ n
        · have hsub : 2 ^ n - q ≤ 2 ^ n - Q.card := by omega
          have hsub_r : ((2 : ℝ) ^ n - (q : ℝ)) ≤ ((2 ^ n - Q.card : ℕ) : ℝ) := by
            have h1 : ((2 ^ n - q : ℕ) : ℝ) ≤ ((2 ^ n - Q.card : ℕ) : ℝ) := by exact_mod_cast hsub
            rwa [Nat.cast_sub hq2n, Nat.cast_pow, Nat.cast_ofNat] at h1
          have hmul := mul_le_mul_of_nonneg_right hsub_r (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)
          rw [sub_mul, mul_inv_cancel₀ (by positivity), ← div_eq_mul_inv] at hmul
          exact hmul
        · push Not at hq2n
          have h1 : (1 : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ n :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast hq2n.le)
          have hnn : (0 : ℝ) ≤ ((2 ^ n - Q.card : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by positivity
          linarith
      calc (1 - (q : ℝ) / (2 : ℝ) ^ n) *
              trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H O_F))
          ≤ (∑ k ∈ Qᶜ, (μK k).toReal) *
              trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H O_F)) :=
            mul_le_mul_of_nonneg_right hprob_notQ (trueError_nonneg D _ _)
        _ = ∑ k ∈ Qᶜ, (μK k).toReal * trueError D (restrictFn H g)
              ((T_of xs g).eval (Sum.elim O_H (patchRow O_F k g))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [heval_patch (T_of xs g) O_F k g (Finset.mem_compl.mp hk)]
        _ ≤ ∑ k : BitString n, (μK k).toReal * trueError D (restrictFn H g)
              ((T_of xs g).eval (Sum.elim O_H (patchRow O_F k g))) :=
            Finset.sum_le_univ_sum_of_nonneg fun k =>
              mul_nonneg ENNReal.toReal_nonneg (trueError_nonneg D _ _)
    -- Step 3: For every fixed `(O_F, xs)`, averaging over uniform `g` gives expected error `≥ (1/2)
    -- * (1 - m / |H|)`.
    have hstep3 (O_F : BitString n × BitString n → Bool) (xs : Fin m → BitString n) :
        (1 / 2 : ℝ) * (1 - (m : ℝ) / (H.card : ℝ)) ≤
        ∑ g, (μG g).toReal * trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H O_F))
          := by
      have hexpand (g : BitString n → Bool) :
          trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H O_F)) =
          ∑ x ∈ H, ((H.card : ℝ))⁻¹ *
            if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0 := by
        rw [trueError_eq_sum]
        rw [← Finset.sum_subset (Finset.subset_univ H) (fun x _ hx => by
          simp [D, PMF.uniformOfFinset_apply, hx])]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [D, PMF.uniformOfFinset_apply, ite_eq_left hx, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, restrictFn_of_mem hx]
        by_cases h : (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x
        · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
        · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h, mul_zero]
      simp_rw [hexpand, Finset.mul_sum]
      rw [Finset.sum_comm]
      -- For every unseen test point `x ∈ H \ image xs`, flipping `g x` is an involution keeping
      -- `T_of xs g` fixed.
      have hunseen (x : BitString n) (hx : x ∈ H \ Finset.univ.image xs) :
          ∑ g, (μG g).toReal * (((H.card : ℝ))⁻¹ *
            if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * ((H.card : ℝ))⁻¹ := by
        have hxnot : ∀ i : Fin m, xs i ≠ x := fun i hi =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        let flip : (BitString n → Bool) ≃ (BitString n → Bool) :=
          { toFun := fun g => Function.update g x (!g x)
            invFun := fun g => Function.update g x (!g x)
            left_inv := fun g => funext fun y => by
              by_cases h : y = x
              · subst h; simp
              · simp [h]
            right_inv := fun g => funext fun y => by
              by_cases h : y = x
              · subst h; simp
              · simp [h] }
        have hT_flip (g : BitString n → Bool) : T_of xs (flip g) = T_of xs g := by
          dsimp only [T_of]
          congr 1; funext i; congr 1
          by_cases hmem : xs i ∈ H
          · simp [hmem, flip, Function.update_of_ne (hxnot i)]
          · simp [hmem]
        have hsum_flip :
            ∑ g, (μG g).toReal * (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠
              g x then (1 : ℝ) else 0) =
            ∑ g, (μG g).toReal * (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠
              !g x then (1 : ℝ) else 0) := by
          rw [Fintype.sum_equiv flip _
            (fun g => (μG g).toReal * (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠
              !g x then (1 : ℝ) else 0))
            (fun g => by
              have hμ : μG (flip g) = μG g := by simp [μG, PMF.uniformOfFintype_apply]
              rw [hμ, hT_flip g]; simp [flip])]
        have hadd :
            2 * ∑ g, (μG g).toReal * (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠
              g x then (1 : ℝ) else 0) = 1 := by
          rw [two_mul]
          conv_lhs => arg 2; rw [hsum_flip]
          rw [← Finset.sum_add_distrib]
          have h1 (g : BitString n → Bool) :
              (μG g).toReal * (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0) +
              (μG g).toReal * (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠
                !g x then (1 : ℝ) else 0) =
              (μG g).toReal := by
            cases (T_of xs g).eval (Sum.elim O_H O_F) x <;> cases g x <;> simp
          simp_rw [h1, Cslib.Probability.PMF.sum_toReal]
        have hpull : ∑ g, (μG g).toReal * (((H.card : ℝ))⁻¹ *
            if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0) =
            ((H.card : ℝ))⁻¹ * ∑ g, (μG g).toReal *
              (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
        have hhalf_s : ∑ g, (μG g).toReal *
            (if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0) = 1 / 2 := by
          linarith
        rw [hpull, hhalf_s]; ring
      have hge_sdiff : ∑ x ∈ H \ Finset.univ.image xs, ((1 / 2 : ℝ) * ((H.card : ℝ))⁻¹) ≤
          ∑ x ∈ H, ∑ g, (μG g).toReal * (((H.card : ℝ))⁻¹ *
            if (T_of xs g).eval (Sum.elim O_H O_F) x ≠ g x then (1 : ℝ) else 0) := by
        rw [← Finset.sum_congr rfl fun x hx => hunseen x hx]
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ =>
          Finset.sum_nonneg fun g _ => mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
      refine le_trans ?_ hge_sdiff
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_sdiff : H.card - m ≤ (H \ Finset.univ.image xs).card := by
        have h1 := Finset.le_card_sdiff (Finset.univ.image xs) H
        have h2 : (Finset.univ.image xs).card ≤ m := Finset.card_image_le.trans (by simp)
        omega
      have hHpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHne
      by_cases hmH : m ≤ H.card
      · have hsub_r : (H.card : ℝ) - (m : ℝ) ≤ ((H \ Finset.univ.image xs).card : ℝ) := by
          have : ((H.card - m : ℕ) : ℝ) ≤ ((H \ Finset.univ.image xs).card : ℝ) := by
            exact_mod_cast hcard_sdiff
          rwa [Nat.cast_sub hmH] at this
        have hmul := mul_le_mul_of_nonneg_right hsub_r (by positivity : (0 : ℝ) ≤
          (1 / 2 : ℝ) * ((H.card : ℝ))⁻¹)
        have hlhs : ((H.card : ℝ) - (m : ℝ)) * ((1 / 2 : ℝ) * ((H.card : ℝ))⁻¹) =
            (1 / 2 : ℝ) * (1 - (m : ℝ) / (H.card : ℝ)) := by field_simp [hHpos.ne']
        linarith
      · push Not at hmH
        have h1 : (1 : ℝ) ≤ (m : ℝ) / (H.card : ℝ) :=
          (one_le_div hHpos).mpr (by exact_mod_cast hmH.le)
        have hnn : (0 : ℝ) ≤
          ((H \ Finset.univ.image xs).card : ℝ) * ((1 / 2 : ℝ) * ((H.card : ℝ))⁻¹) :=
          by positivity
        linarith
    -- Combine Steps 2 and 3.
    have hstep3_avg : (1 / 2 : ℝ) * (1 - (m : ℝ) / (H.card : ℝ)) ≤
        ∑ O_F, (μOF O_F).toReal * ∑ xs, (μXS xs).toReal * ∑ g, (μG g).toReal *
          trueError D (restrictFn H g) ((T_of xs g).eval (Sum.elim O_H O_F)) := by
      calc (1 / 2 : ℝ) * (1 - (m : ℝ) / (H.card : ℝ))
          = ∑ O_F, (μOF O_F).toReal * ∑ xs, (μXS xs).toReal *
              ((1 / 2 : ℝ) * (1 - (m : ℝ) / (H.card : ℝ))) := by
            simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun O_F _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun xs _ =>
              mul_le_mul_of_nonneg_left (hstep3 O_F xs) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
    have h1q_nn : 0 ≤ 1 - (q : ℝ) / (2 : ℝ) ^ n := by
      have : (0 : ℝ) ≤ (m : ℝ) / (H.card : ℝ) := by positivity
      linarith
    have hfinal : (3 / 8 : ℝ) ≤
      (1 - (q : ℝ) / (2 : ℝ) ^ n) * ((1 / 2 : ℝ) * (1 - (m : ℝ) / (H.card : ℝ))) := by
      have hprod_nn : (0 : ℝ) ≤ ((q : ℝ) / (2 : ℝ) ^ n) * ((m : ℝ) / (H.card : ℝ)) := by positivity
      nlinarith
    exact hfinal.trans ((mul_le_mul_of_nonneg_left hstep3_avg h1q_nn).trans hstep2)

end Papers.arxiv_2512_01276
