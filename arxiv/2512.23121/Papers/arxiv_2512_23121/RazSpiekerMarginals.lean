module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2512_23121.MatchingCompat
public import Papers.arxiv_2512_23121.Prelims
public import Papers.arxiv_2512_23121.RazSpiekerEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation Marginals and Average Conditional Entropy for the Raz–Spieker Bound

This module develops the permutation-rectangle marginals, total correlation, average conditional
entropy, and exact sequential `U`-contraction identities needed to prove Lemma 4.2
(`lem:raz_spieker`, Raz & Spieker 1995) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2512_23121.IsSymMatchingRect`: symmetric form `b⁻¹ * a ∈ singleCyclePerms m`.
* `Papers.arxiv_2512_23121.permMarg`: 1-coordinate marginal distribution of a set of permutations.
* `Papers.arxiv_2512_23121.setDeficit`, `rectDeficit`, `rowDeficit`, `totalCorr`: entropy
  deficits and total correlation functionals.
* `Papers.arxiv_2512_23121.tupleMarg`, `tupleProdMarg`, `tupleKL`, `avgCondEnt`: tuple marginals,
  KL divergence from product marginals, and average conditional entropy.

## Main results

* `Papers.arxiv_2512_23121.totalCorr_nonneg`, `totalCorr_le`: nonnegativity and Stirling upper
  bound on total correlation.
* `Papers.arxiv_2512_23121.avgCondEnt_antitone`: monotonicity of average conditional entropy via
  strong subadditivity.
* `Papers.arxiv_2512_23121.avgTupleKL_le_mul_sub_avgCondEnt`: bounding average `t`-tuple KL by
  `t * (avgCondEnt 0 - avgCondEnt T)` for `1 ≤ t ≤ T`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat

/-! ### Symmetric 1-rectangles and permutation marginals -/

/-- Symmetric form of a 1-rectangle of $\mathcal{M}_m$: `b⁻¹ * a ∈ singleCyclePerms m`. -/
@[expose] def IsSymMatchingRect {m : ℕ} (A B : Finset (Perm (Fin m))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, b⁻¹ * a ∈ singleCyclePerms m

lemma isSymMatchingRect_of_isMatchingRect {m : ℕ} {P₁ P₂ : Finset (Perm (Fin m))}
    (hR : IsMatchingRect P₁ P₂) :
    IsSymMatchingRect P₁ (P₂.image (·⁻¹)) := by
  intro a ha b hb
  rw [Finset.mem_image] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  simpa using hR a ha b₀ hb₀

/-- One-coordinate marginal `P(a(u) = v)` for a uniform random `a ∈ A`. -/
noncomputable def permMarg {m : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin m) : ℝ :=
  ((A.filter fun a => a u = v).card : ℝ) / (A.card : ℝ)

/-- Entropy deficit `log(m!) - log(|A|)`. -/
noncomputable def setDeficit {m : ℕ} (A : Finset (Perm (Fin m))) : ℝ :=
  Real.log (m ! : ℝ) - Real.log (A.card : ℝ)

/-- Combined entropy deficit of a rectangle `(A, B)`. -/
noncomputable def rectDeficit {m : ℕ} (A B : Finset (Perm (Fin m))) : ℝ :=
  setDeficit A + setDeficit B

/-- Row entropy deficit `log m - H(a(u))` at coordinate `u`. -/
noncomputable def rowDeficit {m : ℕ} (A : Finset (Perm (Fin m))) (u : Fin m) : ℝ :=
  Real.log (m : ℝ) - finEntropy (permMarg A u)

/-- Total correlation `(∑ u, H(a(u))) - log |A|`. -/
noncomputable def totalCorr {m : ℕ} (A : Finset (Perm (Fin m))) : ℝ :=
  (∑ u : Fin m, finEntropy (permMarg A u)) - Real.log (A.card : ℝ)

/-- Coordinate slice `{a ∈ A | ∀ i, a (u i) = v i}`. -/
def permSlice {m t : ℕ} (A : Finset (Perm (Fin m))) (u : Fin t → Fin m)
    (v : Fin t → Fin m) : Finset (Perm (Fin m)) :=
  A.filter fun a => ∀ i : Fin t, a (u i) = v i

/-- Joint `t`-tuple marginal `P(∀ i, a(u i) = v i)`. -/
noncomputable def tupleMarg {m t : ℕ} (A : Finset (Perm (Fin m))) (u : Fin t → Fin m)
    (v : Fin t → Fin m) : ℝ :=
  ((permSlice A u v).card : ℝ) / (A.card : ℝ)

/-- Product of 1-coordinate marginals `∏ i, permMarg A (u i) (v i)`. -/
noncomputable def tupleProdMarg {m t : ℕ} (A : Finset (Perm (Fin m))) (u : Fin t → Fin m)
    (v : Fin t → Fin m) : ℝ :=
  ∏ i : Fin t, permMarg A (u i) (v i)

/-- KL divergence between the true `t`-tuple marginal and the product of 1-coordinate marginals. -/
noncomputable def tupleKL {m t : ℕ} (A : Finset (Perm (Fin m))) (u : Fin t → Fin m) : ℝ :=
  finKL (tupleMarg A u) (tupleProdMarg A u)

/-- Finset of injective `t`-tuples in `Fin m`. -/
def injTuples (m t : ℕ) : Finset (Fin t → Fin m) :=
  Finset.univ.filter Function.Injective

/-- Average conditional entropy `E_{u ∈ injTuples m (s+1)}[H(u) - H(u ∘ castSucc)]`. -/
noncomputable def avgCondEnt {m : ℕ} (A : Finset (Perm (Fin m))) (s : ℕ) : ℝ :=
  (∑ u ∈ injTuples m (s + 1),
      (finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc)))) /
    ((injTuples m (s + 1)).card : ℝ)

lemma permMarg_apply {m : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin m) :
    permMarg A u v = ((A.filter fun a => a u = v).card : ℝ) / (A.card : ℝ) := by rfl

lemma setDeficit_eq_sub {m : ℕ} (A : Finset (Perm (Fin m))) :
    setDeficit A = Real.log (m ! : ℝ) - Real.log (A.card : ℝ) := by rfl

lemma rectDeficit_eq_add {m : ℕ} (A B : Finset (Perm (Fin m))) :
    rectDeficit A B = setDeficit A + setDeficit B := by rfl

lemma rowDeficit_eq_sub {m : ℕ} (A : Finset (Perm (Fin m))) (u : Fin m) :
    rowDeficit A u = Real.log (m : ℝ) - finEntropy (permMarg A u) := by rfl

lemma totalCorr_eq_sub {m : ℕ} (A : Finset (Perm (Fin m))) :
    totalCorr A = (∑ u : Fin m, finEntropy (permMarg A u)) - Real.log (A.card : ℝ) := by rfl

lemma mem_permSlice {m t : ℕ} {A : Finset (Perm (Fin m))} {u v : Fin t → Fin m}
    {a : Perm (Fin m)} : a ∈ permSlice A u v ↔ a ∈ A ∧ ∀ i : Fin t, a (u i) = v i := by
  simp [permSlice]

lemma permSlice_eq_empty_iff {m t : ℕ} {A : Finset (Perm (Fin m))} {u v : Fin t → Fin m} :
    permSlice A u v = ∅ ↔ ∀ a ∈ A, ¬ ∀ i : Fin t, a (u i) = v i := by
  simp [permSlice, Finset.filter_eq_empty_iff]

lemma tupleMarg_apply {m t : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin t → Fin m) :
    tupleMarg A u v = ((permSlice A u v).card : ℝ) / (A.card : ℝ) := by rfl

lemma tupleProdMarg_apply {m t : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin t → Fin m) :
    tupleProdMarg A u v = ∏ i : Fin t, permMarg A (u i) (v i) := by rfl

lemma tupleKL_eq_finKL {m t : ℕ} (A : Finset (Perm (Fin m))) (u : Fin t → Fin m) :
    tupleKL A u = finKL (tupleMarg A u) (tupleProdMarg A u) := by rfl

lemma mem_injTuples {m t : ℕ} {u : Fin t → Fin m} :
    u ∈ injTuples m t ↔ Function.Injective u := by
  simp [injTuples]

lemma avgCondEnt_eq_div {m : ℕ} (A : Finset (Perm (Fin m))) (s : ℕ) :
    avgCondEnt A s =
      (∑ u ∈ injTuples m (s + 1),
          (finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc)))) /
        ((injTuples m (s + 1)).card : ℝ) := by rfl

/-! ### Basic properties of `permMarg`, deficits, `totalCorr`, and `tupleKL` -/

lemma permMarg_nonneg {m : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin m) :
    0 ≤ permMarg A u v := by
  dsimp only [permMarg]; positivity

lemma sum_permMarg_right {m : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) (u : Fin m) :
    ∑ v : Fin m, permMarg A u v = 1 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  simp only [permMarg, ← Finset.sum_div]
  have hcard : ∑ v : Fin m, (A.filter fun a => a u = v).card = A.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
      (f := fun a : Perm (Fin m) => a u) (fun _ _ => Finset.mem_univ _)).symm
  rw [← Nat.cast_sum, hcard, div_self hApos.ne']

lemma sum_permMarg_left {m : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) (v : Fin m) :
    ∑ u : Fin m, permMarg A u v = 1 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  simp only [permMarg, ← Finset.sum_div]
  have hfilt : ∀ u : Fin m,
      (A.filter fun a => a u = v) = (A.filter fun a => a⁻¹ v = u) := by
    intro u; ext a
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => by rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
  have hcard : ∑ u : Fin m, (A.filter fun a => a u = v).card = A.card := by
    simp_rw [hfilt]
    simpa using (Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
      (f := fun a : Perm (Fin m) => a⁻¹ v) (fun _ _ => Finset.mem_univ _)).symm
  rw [← Nat.cast_sum, hcard, div_self hApos.ne']

lemma setDeficit_nonneg {m : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    0 ≤ setDeficit A := by
  rw [setDeficit, sub_nonneg]
  have hcard : A.card ≤ m ! := by
    simpa [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ A
  exact Real.log_le_log (Nat.cast_pos.mpr hA.card_pos) (by exact_mod_cast hcard)

lemma rectDeficit_nonneg {m : ℕ} {A B : Finset (Perm (Fin m))}
    (hA : A.Nonempty) (hB : B.Nonempty) : 0 ≤ rectDeficit A B :=
  add_nonneg (setDeficit_nonneg hA) (setDeficit_nonneg hB)

lemma rowDeficit_nonneg {m : ℕ} (hm : 1 ≤ m) {A : Finset (Perm (Fin m))}
    (hA : A.Nonempty) (u : Fin m) : 0 ≤ rowDeficit A u := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [rowDeficit, sub_nonneg]
  simpa [Fintype.card_fin] using
    finEntropy_le_log_card (permMarg_nonneg A u) (sum_permMarg_right hA u)

lemma tupleMarg_nonneg {m t : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin t → Fin m) :
    0 ≤ tupleMarg A u v := by
  dsimp only [tupleMarg]; positivity

lemma sum_tupleMarg {m t : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) (u : Fin t → Fin m) :
    ∑ v : Fin t → Fin m, tupleMarg A u v = 1 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  simp only [tupleMarg, permSlice, ← Finset.sum_div]
  have hfilt : ∀ v : Fin t → Fin m,
      (A.filter fun a => ∀ i : Fin t, a (u i) = v i) =
      (A.filter fun a => (fun i : Fin t => a (u i)) = v) := by
    intro v; ext a; simp [funext_iff]
  have hcard : ∑ v : Fin t → Fin m, (A.filter fun a => ∀ i : Fin t, a (u i) = v i).card =
      A.card := by
    simp_rw [hfilt]
    simpa using (Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
      (f := fun a : Perm (Fin m) => fun i : Fin t => a (u i))
      (fun _ _ => Finset.mem_univ _)).symm
  rw [← Nat.cast_sum, hcard, div_self hApos.ne']

lemma tupleProdMarg_nonneg {m t : ℕ} (A : Finset (Perm (Fin m))) (u v : Fin t → Fin m) :
    0 ≤ tupleProdMarg A u v :=
  Finset.prod_nonneg fun _ _ => permMarg_nonneg A _ _

lemma sum_tupleProdMarg {m t : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty)
    (u : Fin t → Fin m) : ∑ v : Fin t → Fin m, tupleProdMarg A u v = 1 := by
  simp only [tupleProdMarg]
  rw [← Fintype.prod_sum (fun i v => permMarg A (u i) v)]
  exact Finset.prod_eq_one fun i _ => sum_permMarg_right hA (u i)

lemma tupleMarg_ac {m t : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty)
    (u v : Fin t → Fin m) (h : tupleMarg A u v ≠ 0) : 0 < tupleProdMarg A u v := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hne : (permSlice A u v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    apply h
    simp [tupleMarg, hem]
  obtain ⟨a, ha⟩ := hne
  have haA : a ∈ A := (Finset.mem_filter.mp ha).1
  have hav : ∀ i, a (u i) = v i := (Finset.mem_filter.mp ha).2
  refine Finset.prod_pos fun i _ => ?_
  have hmem : a ∈ A.filter fun a' => a' (u i) = v i := Finset.mem_filter.mpr ⟨haA, hav i⟩
  have hpos : (0 : ℝ) < ((A.filter fun a' => a' (u i) = v i).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, hmem⟩)
  exact div_pos hpos hApos

lemma tupleKL_nonneg {m t : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) (u : Fin t → Fin m) :
    0 ≤ tupleKL A u :=
  finKL_nonneg (tupleMarg_nonneg A u) (tupleProdMarg_nonneg A u)
    ((sum_tupleMarg hA u).trans (sum_tupleProdMarg hA u).symm) (tupleMarg_ac hA u)

/-- Marginalization of `tupleMarg` onto coordinate `i`: summing over all `v` with `v i = w`
recovers `permMarg A (u i) w`. -/
lemma sum_tupleMarg_filter_eq {m t : ℕ} (A : Finset (Perm (Fin m))) (u : Fin t → Fin m)
    (i : Fin t) (w : Fin m) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin t → Fin m => v i = w), tupleMarg A u v =
      permMarg A (u i) w := by
  simp only [tupleMarg, permMarg, ← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hfilt : ∀ v : Fin t → Fin m,
      (permSlice A u v).card = ((A.filter fun a => (fun j => a (u j)) = v)).card := by
    intro v; congr 1; ext a; simp [permSlice, funext_iff]
  simp_rw [hfilt]
  have hfib := (Finset.card_eq_sum_card_fiberwise
    (s := A.filter fun a => a (u i) = w)
    (t := Finset.univ.filter fun v : Fin t → Fin m => v i = w)
    (f := fun a : Perm (Fin m) => fun j : Fin t => a (u j))
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)).symm
  rw [← hfib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvi : v i = w := (Finset.mem_filter.mp hv).2
  congr 1; ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ha, hfun⟩; exact ⟨⟨ha, by rw [← hvi, ← hfun]⟩, hfun⟩
  · rintro ⟨⟨ha, _⟩, hfun⟩; exact ⟨ha, hfun⟩

/-- Exact formula `tupleKL A u = (∑ i, H(a(u i))) - H(a(u_0), ..., a(u_{t-1}))`. -/
lemma tupleKL_eq_sum_finEntropy_sub {m t : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty)
    (u : Fin t → Fin m) :
    tupleKL A u = (∑ i : Fin t, finEntropy (permMarg A (u i))) - finEntropy (tupleMarg A u) := by
  rw [tupleKL, finKL_eq_neg_finEntropy_sub (tupleMarg_nonneg A u) (tupleMarg_ac hA u)]
  have hlog : ∑ v : Fin t → Fin m, tupleMarg A u v * Real.log (tupleProdMarg A u v) =
      -(∑ i : Fin t, finEntropy (permMarg A (u i))) := by
    have hterm : ∀ v : Fin t → Fin m,
        tupleMarg A u v * Real.log (tupleProdMarg A u v) =
          ∑ i : Fin t, tupleMarg A u v * Real.log (permMarg A (u i) (v i)) := by
      intro v
      by_cases hv : tupleMarg A u v = 0
      · simp [hv]
      · have hpos := tupleMarg_ac hA u v hv
        have hfac_ne : ∀ i ∈ (Finset.univ : Finset (Fin t)), permMarg A (u i) (v i) ≠ 0 := by
          intro i _ hi0
          have h0 : tupleProdMarg A u v = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi0
          linarith
        rw [tupleProdMarg, Real.log_prod hfac_ne, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finEntropy_eq_sum, ← Finset.sum_neg_distrib]
    simp_rw [neg_neg]
    have hgroup : ∑ v : Fin t → Fin m, tupleMarg A u v * Real.log (permMarg A (u i) (v i)) =
        ∑ w : Fin m, ∑ v ∈ Finset.univ.filter (fun v : Fin t → Fin m => v i = w),
          tupleMarg A u v * Real.log (permMarg A (u i) w) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin t → Fin m => v i)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2]
    rw [hgroup]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, sum_tupleMarg_filter_eq]
  linarith

/-- Total correlation is always nonnegative: `totalCorr A = tupleKL A id ≥ 0`. -/
lemma totalCorr_nonneg {m : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    0 ≤ totalCorr A := by
  have hkl := tupleKL_nonneg hA (id : Fin m → Fin m)
  rw [tupleKL_eq_sum_finEntropy_sub hA id] at hkl
  have hH_id : finEntropy (tupleMarg A (id : Fin m → Fin m)) = Real.log (A.card : ℝ) := by
    classical
    let coeFn : Perm (Fin m) → (Fin m → Fin m) := fun a => (a : Fin m → Fin m)
    let S : Finset (Fin m → Fin m) := A.image coeFn
    have hinj : Function.Injective coeFn := DFunLike.coe_injective
    have hScard : S.card = A.card := Finset.card_image_of_injective A hinj
    have hSne : S.Nonempty := hA.image coeFn
    have hEq : tupleMarg A (id : Fin m → Fin m) =
        fun v : Fin m → Fin m => if v ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      funext v
      dsimp only [tupleMarg, permSlice, id_eq]
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, hScard]
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hv
        have hfilt : (A.filter fun a' : Perm (Fin m) => ∀ i : Fin m, a' i = a i) = {a} := by
          ext a'; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact Equiv.ext h
          · rintro rfl; exact ⟨haA, fun _ => rfl⟩
        change ((A.filter fun a' : Perm (Fin m) => ∀ i : Fin m, a' i = a i).card : ℝ) /
            (A.card : ℝ) = _
        rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]
      · simp only [hv, ↓reduceIte]
        have hfilt : (A.filter fun a' : Perm (Fin m) => ∀ i : Fin m, a' i = v i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha h
          exact hv (Finset.mem_image.mpr ⟨a, ha, funext h⟩)
        change ((A.filter fun a' : Perm (Fin m) => ∀ i : Fin m, a' i = v i).card : ℝ) /
            (A.card : ℝ) = _
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hEq, finEntropy_uniform hSne, hScard]
  rw [hH_id] at hkl
  simpa [totalCorr] using hkl

/-- Elementary upper bound `totalCorr A ≤ m + setDeficit A`. -/
lemma totalCorr_le {m : ℕ} (hm : 1 ≤ m) {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    totalCorr A ≤ (m : ℝ) + setDeficit A := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum_le : ∑ u : Fin m, finEntropy (permMarg A u) ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc ∑ u : Fin m, finEntropy (permMarg A u)
        ≤ ∑ _u : Fin m, Real.log (m : ℝ) := Finset.sum_le_sum fun u _ => by
          simpa [Fintype.card_fin] using
            finEntropy_le_log_card (permMarg_nonneg A u) (sum_permMarg_right hA u)
      _ = (m : ℝ) * Real.log (m : ℝ) := by simp
  have hstirling : (m : ℝ) * Real.log (m : ℝ) - Real.log (m ! : ℝ) ≤ (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp : (m : ℝ) ^ m / (m ! : ℝ) ≤ Real.exp (m : ℝ) :=
      Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
    have hmul : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m ! : ℝ) := (div_le_iff₀ hfac_pos).mp hexp
    have hlog := Real.log_le_log (pow_pos hm_pos m) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith
  rw [totalCorr, setDeficit]
  linarith

/-! ### Injective tuples, strong subadditivity, and monotonicity of `avgCondEnt` -/

lemma card_injTuples (m t : ℕ) : (injTuples m t).card = m.descFactorial t := by
  classical
  have hbij : (injTuples m t).card = Fintype.card (Fin t ↪ Fin m) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (u : Fin t → Fin m) hu =>
        ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact congrArg DFunLike.coe h
    · intro e _; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext; rfl⟩
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

lemma card_injTuples_pos {m t : ℕ} (ht : t ≤ m) : 0 < (injTuples m t).card := by
  rw [card_injTuples]
  exact Nat.descFactorial_pos.mpr ht

/-- Forgetting an index `j` from `injTuples m (s + 1)` is a uniform `(m - s)`-to-1 map onto
`injTuples m s`. -/
lemma sum_injTuples_comp_succAbove {m s : ℕ} (_hs : s < m) (j : Fin (s + 1))
    (f : (Fin s → Fin m) → ℝ) :
    ∑ u ∈ injTuples m (s + 1), f (u ∘ j.succAbove) =
      ((m - s : ℕ) : ℝ) * ∑ u' ∈ injTuples m s, f u' := by
  classical
  have hmaps : ∀ u ∈ injTuples m (s + 1), u ∘ j.succAbove ∈ injTuples m s := by
    intro u hu
    rw [injTuples, Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, hu.2.comp Fin.succAbove_right_injective⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  have hu'_inj : Function.Injective u' := (Finset.mem_filter.mp hu').2
  have hfiber_card : ((injTuples m (s + 1)).filter fun u => u ∘ j.succAbove = u').card = m - s := by
    let S : Finset (Fin m) := (Finset.univ.image u')ᶜ
    have hScard : S.card = m - s := by
      have himg : (Finset.univ.image u').card = s := by
        rw [Finset.card_image_of_injective _ hu'_inj, Finset.card_fin]
      rw [Finset.card_compl, Fintype.card_fin, himg]
    rw [← hScard]
    refine Finset.card_bij (fun u _ => u j) ?_ ?_ ?_
    · intro u hu
      have hu1 := (Finset.mem_filter.mp hu).1
      have hu2 := (Finset.mem_filter.mp hu).2
      have hu_inj : Function.Injective u := (Finset.mem_filter.mp hu1).2
      rw [Finset.mem_compl, Finset.mem_image]
      rintro ⟨k, _, hk⟩
      have hkj : u (j.succAbove k) = u j := by
        have := congrFun hu2 k; simpa [Function.comp_apply] using this.trans hk
      exact Fin.succAbove_ne j k (hu_inj hkj)
    · intro u₁ hu₁ u₂ hu₂ hjeq
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      funext i
      by_cases hi : i = j
      · subst hi; exact hjeq
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        have hk1 := congrFun h1 k
        have hk2 := congrFun h2 k
        exact hk1.trans hk2.symm
    · intro y hy
      have hy_not : ∀ k : Fin s, u' k ≠ y := by
        intro k hk
        exact (Finset.mem_compl.mp hy) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      let u : Fin (s + 1) → Fin m := fun i =>
        if hi : i = j then y else u' (Fin.exists_succAbove_eq hi).choose
      have hu_j : u j = y := by simp [u]
      have hu_sa : ∀ k : Fin s, u (j.succAbove k) = u' k := by
        intro k
        have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
        simp only [u, hne, ↓reduceDIte]
        have hch := (Fin.exists_succAbove_eq hne).choose_spec
        exact congrArg u' (Fin.succAbove_right_injective hch)
      have hu_inj : Function.Injective u := by
        intro i₁ i₂ h
        by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
        · rw [h1, h2]
        · subst h1
          obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq h2
          rw [hu_j, hu_sa k₂] at h
          exact (hy_not k₂ h.symm).elim
        · subst h2
          obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq h1
          rw [hu_sa k₁, hu_j] at h
          exact (hy_not k₁ h).elim
        · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq h1
          obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq h2
          rw [hu_sa k₁, hu_sa k₂] at h
          rw [hu'_inj h]
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_inj⟩,
        funext hu_sa⟩, hu_j⟩
  have hsum : ∑ u ∈ (injTuples m (s + 1)).filter (fun u => u ∘ j.succAbove = u'),
      f (u ∘ j.succAbove) =
      ∑ _u ∈ (injTuples m (s + 1)).filter (fun u => u ∘ j.succAbove = u'), f u' :=
    Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
  rw [hsum, Finset.sum_const, hfiber_card, nsmul_eq_mul]

/-- `avgCondEnt A 0` is the average 1-coordinate marginal entropy. -/
lemma avgCondEnt_zero {m : ℕ} (_hm : 1 ≤ m) {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    avgCondEnt A 0 = (∑ u : Fin m, finEntropy (permMarg A u)) / (m : ℝ) := by
  have hH0 : ∀ u : Fin 1 → Fin m, finEntropy (tupleMarg A (u ∘ Fin.castSucc)) = 0 := by
    intro u
    have hEq : tupleMarg A (u ∘ Fin.castSucc) = fun _ => 1 := by
      funext v
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
      have hfilt : permSlice A (u ∘ Fin.castSucc) v = A := by
        ext a; simp [permSlice]
      simp [tupleMarg, hfilt, div_self hApos.ne']
    rw [hEq, finEntropy_eq_sum]
    simp
  have hH1 : ∀ u : Fin 1 → Fin m, finEntropy (tupleMarg A u) = finEntropy (permMarg A (u 0)) := by
    intro u
    let e : (Fin 1 → Fin m) ≃ Fin m := Equiv.funUnique (Fin 1) (Fin m)
    rw [← finEntropy_comp_equiv e (permMarg A (u 0))]
    congr 1; funext v
    dsimp only [Function.comp_apply, e, Equiv.funUnique_apply, tupleMarg, permMarg]
    have hcard : (permSlice A u v).card = (A.filter fun a => a (u 0) = v 0).card := by
      congr 1; ext a; simp [permSlice, Fin.forall_fin_one]
    rw [hcard]; rfl
  rw [avgCondEnt, card_injTuples, Nat.descFactorial_one]
  congr 1
  have hinj1 : injTuples m 1 = Finset.univ := by
    ext u; simp [injTuples, Function.Injective]
  rw [hinj1]
  have hsum : ∑ u : Fin 1 → Fin m,
      (finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc))) =
      ∑ u : Fin 1 → Fin m, finEntropy (permMarg A (u 0)) :=
    Finset.sum_congr rfl fun u _ => by rw [hH1 u, hH0 u, sub_zero]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun _ => rfl

/-- Strong subadditivity for `tupleMarg`: conditioning on an extra coordinate cannot increase
conditional entropy. -/
lemma tupleMarg_strong_subadd {m s : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty)
    (u : Fin (s + 2) → Fin m) :
    finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc)) ≤
      finEntropy (tupleMarg A (u ∘ (Fin.castSucc (Fin.last s)).succAbove)) -
        finEntropy (tupleMarg A ((u ∘ Fin.castSucc) ∘ Fin.castSucc)) := by
  -- Split `Fin (s + 2)` into `Fin s` (middle `B`), `Fin.castSucc (Fin.last s)` (first `A`),
  -- and `Fin.last (s + 1)` (third `C`).
  let iA : Fin (s + 2) := (Fin.last s).castSucc
  let iC : Fin (s + 2) := Fin.last (s + 1)
  let eTriple : (Fin m × (Fin s → Fin m) × Fin m) ≃ (Fin (s + 2) → Fin m) :=
    { toFun := fun ⟨xA, xB, xC⟩ i =>
        if h1 : i.val < s then xB ⟨i.val, h1⟩
        else if i.val = s then xA
        else xC
      invFun := fun v => (v iA, fun k => v k.castSucc.castSucc, v iC)
      left_inv := fun ⟨xA, xB, xC⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [iA]
        · funext k; simp [k.isLt]
        · simp [iC, show ¬ (s + 1 < s) by omega]
      right_inv := fun v => by
        funext i
        by_cases h1 : i.val < s
        · simp only [h1, ↓reduceDIte]; congr 1
        · by_cases h2 : i.val = s
          · simp only [h1, ↓reduceDIte]
            simp only [h2, ↓reduceIte]
            exact congrArg v (Fin.ext (by simp [iA, h2]))
          · simp only [h1, ↓reduceDIte]
            simp only [h2, ↓reduceIte]
            exact congrArg v (Fin.ext (by simp [iC]; omega)) }
  let p : Fin m × (Fin s → Fin m) × Fin m → ℝ := fun x => tupleMarg A u (eTriple x)
  have hp_nn : ∀ x, 0 ≤ p x := fun x => tupleMarg_nonneg A u _
  have hp_sum : ∑ x, p x = 1 := by
    rw [Fintype.sum_equiv eTriple p (tupleMarg A u) (fun _ => rfl)]
    exact sum_tupleMarg hA u
  have hss := finEntropy_strong_subadd hp_nn hp_sum
  have hHp : finEntropy p = finEntropy (tupleMarg A u) :=
    finEntropy_comp_equiv eTriple (tupleMarg A u)
  -- Identify `pAB` with `tupleMarg A (u ∘ Fin.castSucc)` via an equivalence
  let eAB : (Fin m × (Fin s → Fin m)) ≃ (Fin (s + 1) → Fin m) :=
    { toFun := fun ⟨xA, xB⟩ j => if h : j.val < s then xB ⟨j.val, h⟩ else xA
      invFun := fun v => (v (Fin.last s), fun k => v k.castSucc)
      left_inv := fun ⟨xA, xB⟩ => by
        refine Prod.ext ?_ (funext fun k => ?_)
        · simp
        · simp [k.isLt]
      right_inv := fun v => by
        funext j
        by_cases h : j.val < s
        · simp only [h, ↓reduceDIte]; congr 1
        · simp only [h, ↓reduceDIte]; congr 1; ext; simp; omega }
  have hpAB_eq : (fun x : Fin m × (Fin s → Fin m) => ∑ c : Fin m, p (x.1, x.2, c)) =
      tupleMarg A (u ∘ Fin.castSucc) ∘ eAB := by
    funext ⟨xA, xB⟩
    dsimp only [Function.comp_apply, p, tupleMarg]
    rw [← Finset.sum_div]
    congr 1; rw [← Nat.cast_sum]; congr 1
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (s := permSlice A (u ∘ Fin.castSucc) (eAB (xA, xB)))
      (t := Finset.univ)
      (f := fun a : Perm (Fin m) => a (u iC))
      (fun _ _ => Finset.mem_univ _)).symm
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; ext a
    simp only [permSlice, Finset.mem_filter, Function.comp_apply]
    constructor
    · intro ⟨ha, h⟩
      refine ⟨⟨ha, fun j => ?_⟩, ?_⟩
      · have hj := h j.castSucc
        dsimp only [eTriple, Equiv.coe_fn_mk, eAB] at hj ⊢
        by_cases hj1 : j.val < s
        · simpa [hj1] using hj
        · have hj2 : j.val = s := by omega
          simpa [hj1, hj2] using hj
      · have hc := h iC
        dsimp only [eTriple, Equiv.coe_fn_mk] at hc
        simpa [iC, show ¬ (s + 1 < s) by omega, show s + 1 ≠ s by omega] using hc
    · rintro ⟨⟨ha, hj⟩, hc⟩
      refine ⟨ha, fun i => ?_⟩
      by_cases h1 : i.val < s
      · have h := hj ⟨i.val, by omega⟩
        dsimp only [eTriple, Equiv.coe_fn_mk, eAB] at h ⊢
        simpa [h1] using h
      · by_cases h2 : i.val = s
        · have h := hj (Fin.last s)
          have hi : i = (Fin.last s).castSucc := Fin.ext (by simp [h2])
          subst hi
          dsimp only [eTriple, Equiv.coe_fn_mk, eAB] at h ⊢
          simpa [h1, h2] using h
        · have hi : i = iC := Fin.ext (by simp [iC]; omega)
          subst hi
          dsimp only [eTriple, Equiv.coe_fn_mk]
          simpa [iC, show ¬ (s + 1 < s) by omega, show s + 1 ≠ s by omega] using hc
  -- Identify `pBC` with `tupleMarg A (u ∘ iA.succAbove)`
  let eBC : ((Fin s → Fin m) × Fin m) ≃ (Fin (s + 1) → Fin m) :=
    { toFun := fun ⟨xB, xC⟩ j => if h : j.val < s then xB ⟨j.val, h⟩ else xC
      invFun := fun v => (fun k => v k.castSucc, v (Fin.last s))
      left_inv := fun ⟨xB, xC⟩ => by
        refine Prod.ext (funext fun k => ?_) ?_
        · simp [k.isLt]
        · simp
      right_inv := fun v => by
        funext j
        by_cases h : j.val < s
        · simp only [h, ↓reduceDIte]; congr 1
        · simp only [h, ↓reduceDIte]; congr 1; ext; simp; omega }
  have hpBC_eq : (fun x : (Fin s → Fin m) × Fin m => ∑ a : Fin m, p (a, x.1, x.2)) =
      tupleMarg A (u ∘ iA.succAbove) ∘ eBC := by
    funext ⟨xB, xC⟩
    dsimp only [Function.comp_apply, p, tupleMarg]
    rw [← Finset.sum_div]
    congr 1; rw [← Nat.cast_sum]; congr 1
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (s := permSlice A (u ∘ iA.succAbove) (eBC (xB, xC)))
      (t := Finset.univ)
      (f := fun a : Perm (Fin m) => a (u iA))
      (fun _ _ => Finset.mem_univ _)).symm
    rw [← hfib]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    congr 1; ext a
    simp only [permSlice, Finset.mem_filter, Function.comp_apply]
    constructor
    · intro ⟨ha, h⟩
      refine ⟨⟨ha, fun j => ?_⟩, ?_⟩
      · have hj := h (iA.succAbove j)
        by_cases hj1 : j.val < s
        · have hsa : iA.succAbove j = j.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [iA, Fin.lt_def, hj1])]
          rw [hsa] at hj ⊢
          dsimp only [eTriple, Equiv.coe_fn_mk, eBC] at hj ⊢
          simpa [hj1] using hj
        · have hj2 : j = Fin.last s := Fin.ext (by simp; omega)
          subst hj2
          have hsa : iA.succAbove (Fin.last s) = iC := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [iA])]
            ext; simp [iC]
          rw [hsa] at hj ⊢
          dsimp only [eTriple, Equiv.coe_fn_mk, eBC] at hj ⊢
          simpa [iC, show ¬ (s + 1 < s) by omega, show s + 1 ≠ s by omega] using hj
      · have ha0 := h iA
        dsimp only [eTriple, Equiv.coe_fn_mk] at ha0
        simpa [iA] using ha0
    · rintro ⟨⟨ha, hj⟩, ha0⟩
      refine ⟨ha, fun i => ?_⟩
      by_cases h1 : i.val < s
      · have h := hj ⟨i.val, by omega⟩
        have hsa : iA.succAbove ⟨i.val, by omega⟩ = i := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [iA, Fin.lt_def, h1])]
          ext; rfl
        rw [hsa] at h
        dsimp only [eTriple, Equiv.coe_fn_mk, eBC] at h ⊢
        simpa [h1] using h
      · by_cases h2 : i.val = s
        · have hi : i = iA := Fin.ext (by simp [iA, h2])
          subst hi
          dsimp only [eTriple, Equiv.coe_fn_mk]
          simpa [iA] using ha0
        · have hi : i = iC := Fin.ext (by simp [iC]; omega)
          subst hi
          have h := hj (Fin.last s)
          have hsa : iA.succAbove (Fin.last s) = iC := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [iA])]
            ext; simp [iC]
          rw [hsa] at h
          dsimp only [eTriple, Equiv.coe_fn_mk, eBC] at h ⊢
          simpa [iC, show ¬ (s + 1 < s) by omega, show s + 1 ≠ s by omega] using h
  -- Identify `pB` with `tupleMarg A ((u ∘ Fin.castSucc) ∘ Fin.castSucc)`
  have hpB_eq : (fun b : Fin s → Fin m => ∑ a : Fin m, ∑ c : Fin m, p (a, b, c)) =
      tupleMarg A ((u ∘ Fin.castSucc) ∘ Fin.castSucc) := by
    funext b
    dsimp only [p, tupleMarg]
    simp_rw [← Finset.sum_div]
    congr 1; simp_rw [← Nat.cast_sum]; congr 1
    rw [← Fintype.sum_prod_type']
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (s := permSlice A ((u ∘ Fin.castSucc) ∘ Fin.castSucc) b)
      (t := Finset.univ)
      (f := fun a : Perm (Fin m) => (a (u iA), a (u iC)))
      (fun _ _ => Finset.mem_univ _)).symm
    rw [← hfib]
    refine Finset.sum_congr rfl fun ⟨a₀, c₀⟩ _ => ?_
    congr 1; ext a
    simp only [permSlice, Finset.mem_filter, Function.comp_apply, Prod.mk.injEq]
    constructor
    · intro ⟨ha, h⟩
      refine ⟨⟨ha, fun k => ?_⟩, ?_, ?_⟩
      · have hk := h k.castSucc.castSucc
        dsimp only [eTriple, Equiv.coe_fn_mk] at hk
        simpa [k.isLt] using hk
      · have ha0 := h iA; dsimp only [eTriple, Equiv.coe_fn_mk] at ha0; simpa [iA] using ha0
      · have hc0 := h iC; dsimp only [eTriple, Equiv.coe_fn_mk] at hc0
        simpa [iC, show ¬ (s + 1 < s) by omega, show s + 1 ≠ s by omega] using hc0
    · rintro ⟨⟨ha, hb⟩, ha0, hc0⟩
      refine ⟨ha, fun i => ?_⟩
      by_cases h1 : i.val < s
      · have hk := hb ⟨i.val, h1⟩
        dsimp only [eTriple, Equiv.coe_fn_mk]
        simpa [h1] using hk
      · by_cases h2 : i.val = s
        · have hi : i = iA := Fin.ext (by simp [iA, h2])
          subst hi; dsimp only [eTriple, Equiv.coe_fn_mk]; simpa [iA] using ha0
        · have hi : i = iC := Fin.ext (by simp [iC]; omega)
          subst hi; dsimp only [eTriple, Equiv.coe_fn_mk]
          simpa [iC, show ¬ (s + 1 < s) by omega, show s + 1 ≠ s by omega] using hc0
  dsimp only at hss
  rw [hHp, hpAB_eq, hpBC_eq, hpB_eq, finEntropy_comp_equiv eAB, finEntropy_comp_equiv eBC] at hss
  linarith

/-- `avgCondEnt A` is antitone on `s + 1 < m`. -/
lemma avgCondEnt_succ_le {m s : ℕ} (hs : s + 1 < m) {A : Finset (Perm (Fin m))}
    (hA : A.Nonempty) : avgCondEnt A (s + 1) ≤ avgCondEnt A s := by
  have hsum : ∑ u ∈ injTuples m (s + 2),
        (finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc))) ≤
      ∑ u ∈ injTuples m (s + 2),
        (finEntropy (tupleMarg A (u ∘ (Fin.last s).castSucc.succAbove)) -
          finEntropy (tupleMarg A ((u ∘ Fin.castSucc) ∘ Fin.castSucc))) :=
    Finset.sum_le_sum fun u _ => tupleMarg_strong_subadd hA u
  have hcomp_eq : ∀ u : Fin (s + 2) → Fin m,
      ((u ∘ Fin.castSucc) ∘ Fin.castSucc) =
        (u ∘ (Fin.last s).castSucc.succAbove) ∘ Fin.castSucc := by
    intro u; funext k
    simp only [Function.comp_apply]
    congr 1
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, k.isLt])]
  simp_rw [hcomp_eq] at hsum
  have hrhs := sum_injTuples_comp_succAbove hs (Fin.last s).castSucc
    (fun u' => finEntropy (tupleMarg A u') - finEntropy (tupleMarg A (u' ∘ Fin.castSucc)))
  rw [hrhs] at hsum
  have hcard1 : (injTuples m (s + 2)).card = (m - (s + 1)) * (injTuples m (s + 1)).card := by
    rw [card_injTuples, card_injTuples, Nat.descFactorial_succ]
  have hc1_pos : (0 : ℝ) < ((injTuples m (s + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (card_injTuples_pos (by omega))
  have hms_pos : (0 : ℝ) < ((m - (s + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [avgCondEnt, avgCondEnt, hcard1, Nat.cast_mul, div_le_div_iff₀ (mul_pos hms_pos hc1_pos)
    hc1_pos]
  nlinarith

lemma avgCondEnt_antitone {m : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty)
    {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (h2m : s₂ < m) : avgCondEnt A s₂ ≤ avgCondEnt A s₁ := by
  induction h12 with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact (avgCondEnt_succ_le (by omega) hA).trans (ih (by omega))

/-- Telescoping identity: the average `t`-tuple entropy equals `∑ j < t, avgCondEnt A j`. -/
lemma avg_tupleEntropy_eq_sum_avgCondEnt {m : ℕ} {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    ∀ t : ℕ, t ≤ m →
      (∑ u ∈ injTuples m t, finEntropy (tupleMarg A u)) / ((injTuples m t).card : ℝ) =
        ∑ j ∈ Finset.range t, avgCondEnt A j
  | 0, _ => by
    have hH0 : ∀ u : Fin 0 → Fin m, finEntropy (tupleMarg A u) = 0 := by
      intro u
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
      have hEq : tupleMarg A u = fun _ => 1 := by
        funext v
        have hfilt : permSlice A u v = A := by ext a; simp [permSlice]
        simp [tupleMarg, hfilt, div_self hApos.ne']
      rw [hEq, finEntropy_eq_sum]; simp
    simp [hH0]
  | t + 1, ht => by
    rw [Finset.sum_range_succ, ← avg_tupleEntropy_eq_sum_avgCondEnt hA t (by omega), avgCondEnt]
    have hlast : ∀ u : Fin (t + 1) → Fin m, u ∘ Fin.castSucc = u ∘ (Fin.last t).succAbove := by
      intro u; funext k
      simp [Function.comp_apply, Fin.succAbove_last]
    have hsub := sum_injTuples_comp_succAbove (show t < m by omega) (Fin.last t)
      (fun u' => finEntropy (tupleMarg A u'))
    have hcard : (injTuples m (t + 1)).card = (m - t) * (injTuples m t).card := by
      rw [card_injTuples, card_injTuples, Nat.descFactorial_succ]
    have hct_pos : (0 : ℝ) < ((injTuples m t).card : ℝ) :=
      Nat.cast_pos.mpr (card_injTuples_pos (by omega))
    have hmt_pos : (0 : ℝ) < ((m - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Finset.sum_sub_distrib]
    simp_rw [hlast]
    rw [hsub, hcard, Nat.cast_mul]
    field_simp [hct_pos.ne', hmt_pos.ne']
    ring

/-- Average `t`-tuple KL divergence is bounded by `t * (avgCondEnt A 0 - avgCondEnt A T)`
for every `1 ≤ t ≤ T < m`. -/
lemma avgTupleKL_le_mul_sub_avgCondEnt {m t T : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) (hTm : T < m)
    {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    (∑ u ∈ injTuples m t, tupleKL A u) / ((injTuples m t).card : ℝ) ≤
      (t : ℝ) * (avgCondEnt A 0 - avgCondEnt A T) := by
  have hm1 : 1 ≤ m := by omega
  have hct_pos : (0 : ℝ) < ((injTuples m t).card : ℝ) :=
    Nat.cast_pos.mpr (card_injTuples_pos (by omega))
  have hsum_single : (∑ u ∈ injTuples m t, ∑ i : Fin t, finEntropy (permMarg A (u i))) /
      ((injTuples m t).card : ℝ) = (t : ℝ) * avgCondEnt A 0 := by
    rw [Finset.sum_comm, avgCondEnt_zero hm1 hA]
    have hcoord : ∀ i : Fin t,
        ∑ u ∈ injTuples m t, finEntropy (permMarg A (u i)) =
          (((injTuples m t).card : ℝ) / (m : ℝ)) * ∑ x : Fin m, finEntropy (permMarg A x) := by
      intro i
      have hfib : ∑ u ∈ injTuples m t, finEntropy (permMarg A (u i)) =
          ∑ x : Fin m, (((injTuples m t).filter fun u => u i = x).card : ℝ) *
            finEntropy (permMarg A x) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin t → Fin m => u i)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hcon : ∑ u ∈ (injTuples m t).filter (fun u => u i = x),
            finEntropy (permMarg A (u i)) =
            ∑ _u ∈ (injTuples m t).filter (fun u => u i = x), finEntropy (permMarg A x) :=
          Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        rw [hcon, Finset.sum_const, nsmul_eq_mul]
      have hcard_x : ∀ x : Fin m,
          (((injTuples m t).filter fun u => u i = x).card : ℝ) =
            ((injTuples m t).card : ℝ) / (m : ℝ) := by
        intro x
        have heq_all : ∀ y : Fin m,
            ((injTuples m t).filter fun u => u i = y).card =
            ((injTuples m t).filter fun u => u i = x).card := by
          intro y
          refine Finset.card_bij (fun u _ => Equiv.swap y x ∘ u) ?_ ?_ ?_
          · intro u hu
            have hu1 := (Finset.mem_filter.mp hu).1
            have hu2 := (Finset.mem_filter.mp hu).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Equiv.swap y x).injective.comp (Finset.mem_filter.mp hu1).2⟩,
              by simp [hu2]⟩
          · intro u₁ _ u₂ _ h
            funext k; exact (Equiv.swap y x).injective (congrFun h k)
          · intro u hu
            have hu1 := (Finset.mem_filter.mp hu).1
            have hu2 := (Finset.mem_filter.mp hu).2
            refine ⟨Equiv.swap y x ∘ u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Equiv.swap y x).injective.comp (Finset.mem_filter.mp hu1).2⟩,
              by simp [hu2]⟩, ?_⟩
            funext k; simp
        have htot : ∑ y : Fin m, ((injTuples m t).filter fun u => u i = y).card =
            (injTuples m t).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise (s := injTuples m t) (t := Finset.univ)
            (f := fun u : Fin t → Fin m => u i) (fun _ _ => Finset.mem_univ _)).symm
        simp_rw [heq_all] at htot
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hcast : (m : ℝ) * (((injTuples m t).filter fun u => u i = x).card : ℝ) =
            ((injTuples m t).card : ℝ) := by exact_mod_cast htot
        exact eq_div_of_mul_eq hm_pos.ne' (by linarith)
      rw [hfib]
      simp_rw [hcard_x]
      rw [← Finset.mul_sum]
    simp_rw [hcoord]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    field_simp [hct_pos.ne', hm_pos.ne']
  have hexpand : (∑ u ∈ injTuples m t, tupleKL A u) / ((injTuples m t).card : ℝ) =
      ∑ j ∈ Finset.range t, (avgCondEnt A 0 - avgCondEnt A j) := by
    have hkl_sum : ∑ u ∈ injTuples m t, tupleKL A u =
        (∑ u ∈ injTuples m t, ∑ i : Fin t, finEntropy (permMarg A (u i))) -
          ∑ u ∈ injTuples m t, finEntropy (tupleMarg A u) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => tupleKL_eq_sum_finEntropy_sub hA u
    rw [hkl_sum, sub_div, hsum_single, avg_tupleEntropy_eq_sum_avgCondEnt hA t (by omega),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexpand]
  calc ∑ j ∈ Finset.range t, (avgCondEnt A 0 - avgCondEnt A j)
      ≤ ∑ _j ∈ Finset.range t, (avgCondEnt A 0 - avgCondEnt A T) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjT : j ≤ T := by have := Finset.mem_range.mp hj; omega
        linarith [avgCondEnt_antitone hA hjT hTm]
    _ = (t : ℝ) * (avgCondEnt A 0 - avgCondEnt A T) := by simp [mul_sub]


end Papers.arxiv_2512_23121
