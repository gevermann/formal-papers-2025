module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Binomial
import Papers.arxiv_2511_14127.Prelim

/-!
# Helper Lemmas for Kolmogorov Distance Bounds (Section 3.2)

Subset Hamming weights (`subWeight`), coordinate-subset projections (`projSubset`) of `k`-wise
`γ`-biased distributions, total-probability sums (`pmf_sum_toReal_eq_one`), `Bin(n, 1/2)` shift
bounds, and 2-wise/`k`-wise subset-weight concentration tails supporting
`Papers.arxiv_2511_14127.Kolmogorov`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

/-! ### Subset Hamming weights, coordinate projections, and product splitting -/

/-- The Hamming weight of `x : BitString n` restricted to the coordinate subset `S`. -/
@[expose] def subWeight {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : ℕ :=
  ∑ i ∈ S, (x i).toNat

theorem subWeight_empty {n : ℕ} (x : BitString n) : subWeight ∅ x = 0 := by
  simp [subWeight]

theorem weight_eq_subWeight_add_compl {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    weight x = subWeight S x + subWeight Sᶜ x := by
  rw [weight_eq_sum_toNat, subWeight, subWeight, ← Finset.sum_union disjoint_compl_right,
    Finset.union_compl]

theorem subWeight_le_card {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    subWeight S x ≤ S.card := by
  calc
    ∑ i ∈ S, (x i).toNat ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => by cases x i <;> simp
    _ = S.card := by simp

theorem subWeight_union_of_disjoint {n : ℕ} {A B : Finset (Fin n)} (h : Disjoint A B)
    (x : BitString n) :
    subWeight (A ∪ B) x = subWeight A x + subWeight B x :=
  Finset.sum_union h

/-- Restrict a bitstring `x : BitString n` to the coordinate subset `A` via an enumeration `e`. -/
@[expose] def projSubset {n : ℕ} {A : Finset (Fin n)} (e : Fin A.card ≃ A) (x : BitString n) :
    BitString A.card :=
  fun i => x (e i).1

theorem weight_projSubset {n : ℕ} {A : Finset (Fin n)} (e : Fin A.card ≃ A)
    (x : BitString n) :
    weight (projSubset e x) = subWeight A x := by
  rw [weight_eq_sum_toNat, subWeight, ← Finset.sum_coe_sort A, ← Equiv.sum_comp e]
  rfl

theorem isKWiseBiased_map_projSubset {n k : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {D : PMF (BitString n)} {T A : Finset (Fin n)} (hD : IsKWiseBiased D T k γ h0 h1)
    (hdisj : Disjoint A T) (e : Fin A.card ≃ A) :
    IsKWiseBiased (D.map (projSubset e)) ∅ k γ h0 h1 := by
  classical
  intro I _ hIk
  let J : Finset (Fin n) := I.image (fun i => (e i).1)
  have hJsub : J ⊆ A := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    exact (e i).2
  have hJdisj : Disjoint J T := Finset.disjoint_of_subset_left hJsub hdisj
  have hJcard : J.card ≤ k := (Finset.card_image_le).trans hIk
  have hmargJ := hD J hJdisj hJcard
  let φ : (J → Bool) → (I → Bool) := fun y i =>
    y ⟨(e i.1).1, Finset.mem_image_of_mem (fun a => (e a).1) i.2⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro y₁ y₂ hEq
      ext ⟨j, hj⟩
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact congrFun hEq ⟨i, hi⟩
    · intro z
      refine ⟨fun ⟨j, hj⟩ => z ⟨e.symm ⟨j, hJsub hj⟩, ?_⟩, ?_⟩
      · rcases Finset.mem_image.mp hj with ⟨i, hi, hji⟩
        have hsub : (⟨j, hJsub hj⟩ : A) = e i := Subtype.ext hji.symm
        rw [hsub, Equiv.symm_apply_apply]
        exact hi
      · ext ⟨i, hi⟩
        simp only [φ]
        congr 1
        ext
        have : e.symm (e i) = i := Equiv.symm_apply_apply e i
        exact congrArg Fin.val this
  have hcomp : marginal (D.map (projSubset e)) I = (marginal D J).map φ := by
    rw [marginal_map_eq (α := fun _ => Bool), marginal_map (α := fun _ => Bool)]
    rfl
  rw [hcomp, hmargJ]
  ext z
  rw [_root_.PMF.map_apply, tsum_fintype, pi_apply]
  obtain ⟨y₀, hy₀⟩ := hbij.2 z
  rw [Finset.sum_eq_single y₀]
  · simp only [hy₀, ↓reduceIte, pi_apply]
    let eIJ : I ≃ J :=
      { toFun := fun i => ⟨(e i.1).1, Finset.mem_image_of_mem (fun a => (e a).1) i.2⟩
        invFun := fun j => ⟨e.symm ⟨j.1, hJsub j.2⟩, by
          rcases Finset.mem_image.mp j.2 with ⟨i, hi, hji⟩
          have hsub : (⟨j.1, hJsub j.2⟩ : A) = e i := Subtype.ext hji.symm
          rw [hsub, Equiv.symm_apply_apply]
          exact hi⟩
        left_inv := fun i => by ext; simp
        right_inv := fun j => by ext; simp }
    rw [← Equiv.prod_comp eIJ]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : z i = y₀ (eIJ i) := (congrFun hy₀ i).symm
    rw [hz]
  · intro y _ hy
    have hne : z ≠ φ y := fun h => hy (hbij.1 (h.symm.trans hy₀.symm))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ y₀) h

theorem biasedProduct_map_projSubset {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {A : Finset (Fin n)} (e : Fin A.card ≃ A) :
    (biasedProduct n γ h0 h1).map (projSubset e) = biasedProduct A.card γ h0 h1 := by
  classical
  have hbiased : IsKWiseBiased (biasedProduct n γ h0 h1) ∅ A.card γ h0 h1 := by
    intro S _ _
    ext y
    rw [marginal_apply, pi_apply]
    let eS : BitString n ≃ (S → Bool) × ({j : Fin n // j ∉ S} → Bool) :=
      { toFun := fun x => (S.restrict x, fun j => x j.1)
        invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun x => by ext i; by_cases hi : i ∈ S <;> simp [Finset.restrict, hi]
        right_inv := fun ⟨y₁, y₂⟩ => by
          refine Prod.ext ?_ ?_ <;> (ext ⟨i, hi⟩; simp [Finset.restrict, hi]) }
    have hsum : (∑ x : BitString n,
          @ite ℝ≥0∞ (y = S.restrict x) (Classical.propDecidable _)
            (biasedProduct n γ h0 h1 x) 0) =
        ∑ p : (S → Bool) × ({j : Fin n // j ∉ S} → Bool),
          if y = p.1 then biasedProduct n γ h0 h1 (eS.symm p) else 0 := by
      refine Fintype.sum_equiv eS _ _ fun x => ?_
      have h1' : eS.symm (eS x) = x := eS.symm_apply_apply x
      rw [h1']
      by_cases h : y = S.restrict x <;> simp [eS, h]
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      have hsplit : ∀ z : {j : Fin n // j ∉ S} → Bool,
          biasedProduct n γ h0 h1 (eS.symm (y, z)) =
          (∏ i : S, biasedBit γ h0 h1 (y i)) *
            (∏ j : {j : Fin n // j ∉ S}, biasedBit γ h0 h1 (z j)) := fun z => by
        rw [biasedProduct_apply_prod,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
        congr 1
        · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          · intro i hi; simp [eS, (Finset.mem_filter.mp hi).2]
        · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          · intro i hi; simp [eS, (Finset.mem_filter.mp hi).2]
      simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
      have hone : ∑ b : Bool, biasedBit γ h0 h1 b = 1 := by
        simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
      simp only [hone, Finset.prod_const_one, mul_one]
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfull := isKWiseBiased_map_projSubset h0 h1 hbiased (Finset.disjoint_empty_right A) e
    Finset.univ (Finset.disjoint_empty_right _) (by simp)
  ext x
  have h1' := congrArg (fun Q => Q (Finset.univ.restrict x)) hfull
  have hlhs : marginal ((biasedProduct n γ h0 h1).map (projSubset e)) Finset.univ
      (Finset.univ.restrict x) = (biasedProduct n γ h0 h1).map (projSubset e) x := by
    rw [marginal_apply, Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hne : Finset.univ.restrict x ≠ Finset.univ.restrict y := by
        intro hEq; apply hy; ext i
        exact (congrFun hEq ⟨i, Finset.mem_univ i⟩).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hrhs : pi (fun _ : (Finset.univ : Finset (Fin A.card)) => biasedBit γ h0 h1)
      (Finset.univ.restrict x) = biasedProduct A.card γ h0 h1 x := by
    rw [biasedProduct_apply_prod, pi_apply]
    refine Finset.prod_bij (fun i _ => i.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨⟨i, Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hlhs, hrhs] at h1'
  exact h1'

theorem biasedProduct_Ico_nat_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (a : ℝ) (K : ℕ) :
    ((biasedProduct n γ h0.le h1.le).toOuterMeasure
        {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) < a + (K : ℝ)}).toReal ≤
      4 * (K : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
  by_cases hK : K = 0
  · subst hK
    have hempty : {x : BitString n | a ≤ (weight x : ℝ) ∧
      (weight x : ℝ) < a + ((0 : ℕ) : ℝ)} = ∅ := by
      ext x; simp
    rw [hempty]
    simp
  · have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hsub : {x : BitString n | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) < a + (K : ℝ)} ⊆
        weightFin ⁻¹' {k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ a + (K : ℝ)} := by
      intro x hx
      exact ⟨hx.1, hx.2.le⟩
    have hmono : ((biasedProduct n γ h0.le h1.le).toOuterMeasure
        {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) < a + (K : ℝ)}).toReal ≤
        ((binPMF n γ h0.le h1.le).toOuterMeasure
          {k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ a + (K : ℝ)}).toReal := by
      rw [binPMF_toOuterMeasure]
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((biasedProduct n γ h0.le h1.le).toOuterMeasure.mono hsub)
    refine hmono.trans ?_
    have hbd := binPMF_Icc_le hn h0 h1 (a := a) (b := a + (K : ℝ)) (by linarith)
    have hceil : (Int.ceil ((a + (K : ℝ)) - a) : ℤ) = (K : ℤ) := by
      rw [add_sub_cancel_left]
      exact_mod_cast Int.ceil_intCast (K : ℤ)
    simpa [hceil] using hbd

theorem biasedProduct_Ico_real_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {a b : ℝ} (hab : a < b) :
    ((biasedProduct n γ h0.le h1.le).toOuterMeasure
        {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) < b}).toReal ≤
      4 * (b - a + 1) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
  have hsub : {x : BitString n | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) < b} ⊆
      weightFin ⁻¹' {k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} := fun _ hx => ⟨hx.1, hx.2.le⟩
  have hmono : ((biasedProduct n γ h0.le h1.le).toOuterMeasure
      {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) < b}).toReal ≤
      ((binPMF n γ h0.le h1.le).toOuterMeasure
        {k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}).toReal := by
    rw [binPMF_toOuterMeasure]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((biasedProduct n γ h0.le h1.le).toOuterMeasure.mono hsub)
  refine hmono.trans ((binPMF_Icc_le hn h0 h1 hab).trans ?_)
  have hceil : ((Int.ceil (b - a) : ℤ) : ℝ) ≤ b - a + 1 := (Int.ceil_lt_add_one (b - a)).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (by norm_num))
    (Real.sqrt_nonneg _)

theorem prob_ge_sub_prob_ge {α : Type*} [Finite α] (P : PMF α) (f : α → ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    (P.toOuterMeasure {x | a ≤ f x}).toReal - (P.toOuterMeasure {x | b ≤ f x}).toReal =
      (P.toOuterMeasure {x | a ≤ f x ∧ f x < b}).toReal := by
  classical
  let _ := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : a ≤ f x <;> by_cases h2 : b ≤ f x
  · simp [h1, h2, not_lt.mpr h2]
  · simp [h1, h2, lt_of_not_ge h2]
  · exact absurd (hab.trans h2) h1
  · simp [h1, h2]


theorem toOuterMeasure_bind_toReal {ι α : Type*} [Fintype ι] [Finite α]
    (w : PMF ι) (D : ι → PMF α) (E : Set α) :
    ((w.bind D).toOuterMeasure E).toReal =
      ∑ i : ι, (w i).toReal * ((D i).toOuterMeasure E).toReal := by
  classical
  let _ := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal]
  have hterm : ∀ x : α, (if x ∈ E then (w.bind D x).toReal else 0) =
      ∑ i : ι, (w i).toReal * (if x ∈ E then (D i x).toReal else 0) := fun x => by
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
          (_root_.PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
    · simp [hx]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← toOuterMeasure_apply_toReal]

theorem pmf_sum_toReal_eq_one {ι : Type*} [Fintype ι] (w : PMF ι) :
    ∑ i : ι, (w i).toReal = 1 :=
  Cslib.Probability.PMF.sum_toReal w


/-! ### Binomial shift inequalities for `γ = 1 / 2` -/

/-- Exact variance of `Bin(s, 1 / 2)` as a sum over `BitString s`. -/
private theorem sum_biasedProduct_half_sq_dev (s : ℕ) :
    ∑ y : BitString s, (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal *
        ((weight y : ℝ) - (s : ℝ) / 2) ^ 2 = (s : ℝ) / 4 := by
  let c : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - 1 / 2
  have hdev : ∀ y : BitString s, (weight y : ℝ) - (s : ℝ) / 2 = ∑ i : Fin s, c (y i) := fun y => by
    rw [weight_eq_sum_toNat]
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
    congr 1; push_cast
    exact Finset.sum_congr rfl fun i _ => by cases y i <;> simp
  simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin s,
      (∑ y : BitString s, ∑ j : Fin s,
        (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal * (c (y i) * c (y j))) =
        1 / 4 := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hsq : ∀ y : BitString s, c (y i) * c (y i) = 1 / 4 := fun y => by
        cases y i <;> norm_num [c]
      simp_rw [hsq, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    · intro j _ hji
      -- Flip coordinate `j` to cancel the sum to `0`.
      let flip : BitString s ≃ BitString s :=
        { toFun := fun y => Function.update y j (!y j)
          invFun := fun y => Function.update y j (!y j)
          left_inv := fun y => by ext a; by_cases h : a = j <;> simp [h]
          right_inv := fun y => by ext a; by_cases h : a = j <;> simp [h] }
      have hneg : (∑ y : BitString s,
          (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal * (c (y i) * c (y j))) =
          -(∑ y : BitString s,
            (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal *
              (c (y i) * c (y j))) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv flip _ _ fun y => ?_
        have hprob : biasedProduct s (1 / 2) (by norm_num) (by norm_num) (flip y) =
            biasedProduct s (1 / 2) (by norm_num) (by norm_num) y := by
          rw [biasedProduct_half]
          simp [uniformOfFintype_apply]
        have hi : flip y i = y i := Function.update_of_ne (Ne.symm hji) _ _
        have hj : c (flip y j) = -c (y j) := by
          simp only [flip, Equiv.coe_fn_mk, Function.update_self, c]
          cases y j <;> norm_num
        rw [hprob, hi, hj]; ring
      linarith
    · intro h; exact absurd (Finset.mem_univ i) h
  have hswap : (∑ y : BitString s, ∑ i : Fin s, ∑ j : Fin s,
      (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal * (c (y i) * c (y j))) =
      ∑ i : Fin s, ∑ y : BitString s, ∑ j : Fin s,
        (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal * (c (y i) * c (y j)) :=
    Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- Mean absolute deviation of `Bin(s, 1 / 2)` is at most `√s / 2` (Cauchy–Schwarz). -/
private theorem sum_biasedProduct_half_abs_dev_le (s : ℕ) :
    ∑ y : BitString s, (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal *
        |(weight y : ℝ) - (s : ℝ) / 2| ≤ Real.sqrt (s : ℝ) / 2 := by
  let p : BitString s → ℝ := fun y =>
    (biasedProduct s (1 / 2) (by norm_num) (by norm_num) y).toReal
  let f : BitString s → ℝ := fun y => |(weight y : ℝ) - (s : ℝ) / 2|
  have hcs : (∑ y : BitString s, p y * f y) ^ 2 ≤
      (∑ y : BitString s, p y) * (∑ y : BitString s, p y * f y ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BitString s))
      (fun y => Real.sqrt (p y)) (fun y => Real.sqrt (p y) * f y)
    have hlhs : ∀ y : BitString s, Real.sqrt (p y) * (Real.sqrt (p y) * f y) = p y * f y :=
      fun y => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hr1 : ∀ y : BitString s, Real.sqrt (p y) ^ 2 = p y := fun y =>
      Real.sq_sqrt ENNReal.toReal_nonneg
    have hr2 : ∀ y : BitString s, (Real.sqrt (p y) * f y) ^ 2 = p y * f y ^ 2 := fun y => by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    simpa only [hlhs, hr1, hr2] using h1
  have hsum1 : ∑ y : BitString s, p y = 1 := pmf_sum_toReal_eq_one _
  have hvar : ∑ y : BitString s, p y * f y ^ 2 = (s : ℝ) / 4 := by
    simp only [f, sq_abs]
    exact sum_biasedProduct_half_sq_dev s
  rw [hsum1, one_mul, hvar] at hcs
  have hnn : 0 ≤ ∑ y : BitString s, p y * f y :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hsq : (∑ y : BitString s, p y * f y) ^ 2 ≤ (Real.sqrt (s : ℝ) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
    norm_num at hcs ⊢
    exact hcs
  nlinarith [Real.sqrt_nonneg (s : ℝ)]

/-- Comparing `Bin(n - |S|, 1 / 2)` shifted by `|S| / 2 ± Δ` against `Bin(n, 1 / 2)` (both
lower and upper bounds for `char.tex:538-555`). -/
theorem biasedProduct_half_shift_bounds {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n))
    (hS2 : 2 * S.card ≤ n) (t : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {x | t ≤ (weight x : ℝ)}).toReal -
      12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) ≤
      ((biasedProduct Sᶜ.card (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {x | t - ((S.card : ℝ) / 2 - Δ) ≤ (weight x : ℝ)}).toReal ∧
    ((biasedProduct Sᶜ.card (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {x | t - ((S.card : ℝ) / 2 + Δ) ≤ (weight x : ℝ)}).toReal ≤
      ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {x | t ≤ (weight x : ℝ)}).toReal +
      12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) := by
  classical
  have hSc_card : Sᶜ.card = n - S.card := by simp [Finset.card_compl]
  have hSc_pos : 1 ≤ Sᶜ.card := by omega
  have hSc_half : (n : ℝ) / 2 ≤ (Sᶜ.card : ℝ) := by
    rw [hSc_card, Nat.cast_sub (by omega)]
    have : (2 : ℝ) * (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS2
    linarith
  have hinv_sqrt : 8 / Real.sqrt (Sᶜ.card : ℝ) ≤ 12 / Real.sqrt (n : ℝ) := by
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsc_pos : 0 < Real.sqrt (Sᶜ.card : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hsc_pos hsn_pos]
    have hsq : (8 * Real.sqrt (n : ℝ)) ^ 2 ≤ (12 * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        Real.sq_sqrt (Nat.cast_nonneg Sᶜ.card)]
      nlinarith
    nlinarith
  let eOut : Fin (Sᶜ).card ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  let eIn : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eSplit : BitString n ≃ BitString Sᶜ.card × BitString S.card :=
    { toFun := fun x => (projSubset eOut x, projSubset eIn x)
      invFun := fun p i =>
        if hi : i ∈ S then p.2 (eIn.symm ⟨i, hi⟩)
        else p.1 (eOut.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      left_inv := fun x => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi, projSubset]
        · simp [hi, projSubset]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · ext j
          have hnot : (eOut j).1 ∉ S := Finset.mem_compl.mp (eOut j).2
          simp [projSubset, hnot]
        · ext j
          have hmem : (eIn j).1 ∈ S := (eIn j).2
          simp [projSubset, hmem] }
  let UX := biasedProduct Sᶜ.card (1 / 2) (by norm_num) (by norm_num)
  let UY := biasedProduct S.card (1 / 2) (by norm_num) (by norm_num)
  let U := biasedProduct n (1 / 2) (by norm_num) (by norm_num)
  have hprob_split : ∀ x : BitString n, (U x).toReal = (UX (eSplit x).1).toReal *
      (UY (eSplit x).2).toReal := fun x => by
    simp only [U, UX, UY, biasedProduct_half, uniformOfFintype_apply, Cslib.BitString.card,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← mul_inv]; congr 1
    rw [← Nat.cast_mul, ← pow_add, hSc_card, Nat.sub_add_cancel (by omega)]
  have hw_split : ∀ x : BitString n,
      weight x = weight (eSplit x).1 + weight (eSplit x).2 := fun x => by
    simp only [eSplit, Equiv.coe_fn_mk, weight_projSubset]
    rw [weight_eq_subWeight_add_compl S x, add_comm]
  have hU_eq : (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal =
      ∑ y : BitString S.card, (UY y).toReal *
        (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal := by
    rw [toOuterMeasure_apply_toReal]
    have hsum : (∑ x : BitString n,
          if x ∈ ({x | t ≤ (weight x : ℝ)} : Set _) then (U x).toReal else 0) =
        ∑ p : BitString Sᶜ.card × BitString S.card,
          (UX p.1).toReal * (UY p.2).toReal *
            (if t ≤ (weight p.1 : ℝ) + (weight p.2 : ℝ) then 1 else 0) := by
      refine Fintype.sum_equiv eSplit _ _ fun x => ?_
      simp only [hprob_split x, Set.mem_ofPred_eq, hw_split x, Nat.cast_add]
      split_ifs <;> ring
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hiff : t - (weight y : ℝ) ≤ (weight z : ℝ) ↔ t ≤ (weight z : ℝ) + (weight y : ℝ) :=
      sub_le_iff_le_add
    simp only [Set.mem_ofPred_eq, hiff]
    split_ifs <;> ring
  have hico_half : ∀ a b : ℝ, a < b →
      (UX.toOuterMeasure {z | a ≤ (weight z : ℝ) ∧ (weight z : ℝ) < b}).toReal ≤
        (12 / Real.sqrt (n : ℝ)) * (b - a + 1) := by
    intro a b hab
    have h1 := biasedProduct_Ico_real_le hSc_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hab
    have hsqrt_eq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2) * (Sᶜ.card : ℝ)) =
        Real.sqrt (Sᶜ.card : ℝ) / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) * (Sᶜ.card : ℝ) = (Sᶜ.card : ℝ) / 4 by ring,
        Real.sqrt_div (Nat.cast_nonneg _),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt_eq] at h1
    have hrew : 4 * (b - a + 1) / (Real.sqrt (Sᶜ.card : ℝ) / 2) =
        (8 / Real.sqrt (Sᶜ.card : ℝ)) * (b - a + 1) := by ring
    rw [hrew] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hinv_sqrt (by linarith))
  constructor
  · -- Lower bound for `C = |S|/2 - Δ`.
    let C : ℝ := (S.card : ℝ) / 2 - Δ
    have hX_const : (UX.toOuterMeasure {z | t - C ≤ (weight z : ℝ)}).toReal =
        ∑ y : BitString S.card, (UY y).toReal *
          (UX.toOuterMeasure {z | t - C ≤ (weight z : ℝ)}).toReal := by
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rw [hU_eq, hX_const]
    have hdiff_le : (∑ y : BitString S.card, (UY y).toReal *
          (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal) -
        (∑ y : BitString S.card, (UY y).toReal *
          (UX.toOuterMeasure {z | t - C ≤ (weight z : ℝ)}).toReal) ≤
        12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ y : BitString S.card,
          (UY y).toReal * (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal -
          (UY y).toReal * (UX.toOuterMeasure {z | t - C ≤ (weight z : ℝ)}).toReal ≤
          (12 / Real.sqrt (n : ℝ)) *
            ((UY y).toReal * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) := by
        intro y
        rw [← mul_sub]
        by_cases hy : C < (weight y : ℝ)
        · rw [prob_ge_sub_prob_ge UX (fun z => (weight z : ℝ)) (by linarith)]
          have h1 := hico_half (t - (weight y : ℝ)) (t - C) (by linarith)
          have hlen : (t - C) - (t - (weight y : ℝ)) + 1 ≤
              Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1 := by
            have := le_abs_self ((weight y : ℝ) - (S.card : ℝ) / 2)
            simp only [C]; linarith
          have h2 : (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ) ∧
              (weight z : ℝ) < t - C}).toReal ≤
              (12 / Real.sqrt (n : ℝ)) * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1) :=
            h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
          calc
            (UY y).toReal * _ ≤ (UY y).toReal *
                ((12 / Real.sqrt (n : ℝ)) * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) :=
              mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
            _ = _ := by ring
        · push Not at hy
          have hle : (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal ≤
              (UX.toOuterMeasure {z | t - C ≤ (weight z : ℝ)}).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              (UX.toOuterMeasure.mono fun z (hz : t - (weight y : ℝ) ≤ (weight z : ℝ)) =>
                show t - C ≤ (weight z : ℝ) by linarith)
          have hnonpos : (UY y).toReal *
              ((UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal -
               (UX.toOuterMeasure {z | t - C ≤ (weight z : ℝ)}).toReal) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr hle)
          have hnn : 0 ≤ (12 / Real.sqrt (n : ℝ)) *
              ((UY y).toReal * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) :=
            mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg
              (by linarith [abs_nonneg ((weight y : ℝ) - (S.card : ℝ) / 2)]))
          linarith
      calc
        _ ≤ ∑ y : BitString S.card, (12 / Real.sqrt (n : ℝ)) *
              ((UY y).toReal * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (12 / Real.sqrt (n : ℝ)) *
              ((Δ + 1) * (∑ y : BitString S.card, (UY y).toReal) +
                ∑ y : BitString S.card, (UY y).toReal * |(weight y : ℝ) - (S.card : ℝ) / 2|) := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (12 / Real.sqrt (n : ℝ)) * ((Δ + 1) * 1 + Real.sqrt (S.card : ℝ) / 2) := by
            rw [pmf_sum_toReal_eq_one]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (sum_biasedProduct_half_abs_dev_le S.card)) (by positivity)
        _ = 12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) := by ring
    linarith
  · -- Upper bound for `C_up = |S|/2 + Δ`.
    let Cup : ℝ := (S.card : ℝ) / 2 + Δ
    have hX_const : (UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ)}).toReal =
        ∑ y : BitString S.card, (UY y).toReal *
          (UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ)}).toReal := by
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rw [hU_eq, hX_const]
    have hdiff_le : (∑ y : BitString S.card, (UY y).toReal *
          (UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ)}).toReal) -
        (∑ y : BitString S.card, (UY y).toReal *
          (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal) ≤
        12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ y : BitString S.card,
          (UY y).toReal * (UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ)}).toReal -
          (UY y).toReal * (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal ≤
          (12 / Real.sqrt (n : ℝ)) *
            ((UY y).toReal * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) := by
        intro y
        rw [← mul_sub]
        by_cases hy : (weight y : ℝ) < Cup
        · rw [prob_ge_sub_prob_ge UX (fun z => (weight z : ℝ)) (by linarith)]
          have h1 := hico_half (t - Cup) (t - (weight y : ℝ)) (by linarith)
          have hlen : (t - (weight y : ℝ)) - (t - Cup) + 1 ≤
              Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1 := by
            have := neg_le_abs ((weight y : ℝ) - (S.card : ℝ) / 2)
            simp only [Cup]; linarith
          have h2 : (UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ) ∧
              (weight z : ℝ) < t - (weight y : ℝ)}).toReal ≤
              (12 / Real.sqrt (n : ℝ)) * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1) :=
            h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
          calc
            (UY y).toReal * _ ≤ (UY y).toReal *
                ((12 / Real.sqrt (n : ℝ)) * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) :=
              mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
            _ = _ := by ring
        · push Not at hy
          have hle : (UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ)}).toReal ≤
              (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              (UX.toOuterMeasure.mono fun z (hz : t - Cup ≤ (weight z : ℝ)) =>
                show t - (weight y : ℝ) ≤ (weight z : ℝ) by linarith)
          have hnonpos : (UY y).toReal *
              ((UX.toOuterMeasure {z | t - Cup ≤ (weight z : ℝ)}).toReal -
               (UX.toOuterMeasure {z | t - (weight y : ℝ) ≤ (weight z : ℝ)}).toReal) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr hle)
          have hnn : 0 ≤ (12 / Real.sqrt (n : ℝ)) *
              ((UY y).toReal * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) :=
            mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg
              (by linarith [abs_nonneg ((weight y : ℝ) - (S.card : ℝ) / 2)]))
          linarith
      calc
        _ ≤ ∑ y : BitString S.card, (12 / Real.sqrt (n : ℝ)) *
              ((UY y).toReal * (Δ + |(weight y : ℝ) - (S.card : ℝ) / 2| + 1)) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (12 / Real.sqrt (n : ℝ)) *
              ((Δ + 1) * (∑ y : BitString S.card, (UY y).toReal) +
                ∑ y : BitString S.card, (UY y).toReal * |(weight y : ℝ) - (S.card : ℝ) / 2|) := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (12 / Real.sqrt (n : ℝ)) * ((Δ + 1) * 1 + Real.sqrt (S.card : ℝ) / 2) := by
            rw [pmf_sum_toReal_eq_one]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (sum_biasedProduct_half_abs_dev_le S.card)) (by positivity)
        _ = 12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) := by ring
    linarith

/-! ### Concentration tails for `subWeight S` under `k`-wise unbiasedness -/

/-- Pairwise-independent Chebyshev tail for `subWeight S` around `|S| / 2` (`k ≥ 2`). -/
theorem chebyshev_subWeight_tail {n k : ℕ} (hk : 2 ≤ k)
    {D : PMF (BitString n)} {T S : Finset (Fin n)} (hTS : T ⊆ S)
    (hD : IsKWiseBiased D T k (1 / 2) (by norm_num) (by norm_num))
    {δ : ℝ} (hδ : 0 < δ) :
    (D.toOuterMeasure
        {x | Real.sqrt ((S.card : ℝ) / δ) + (T.card : ℝ) <
          |(subWeight S x : ℝ) - (S.card : ℝ) / 2|}).toReal ≤ δ := by
  classical
  let A : Finset (Fin n) := S \ T
  have hS_eq : S = A ∪ T := (Finset.sdiff_union_of_subset hTS).symm
  have hdisj : Disjoint A T := disjoint_sdiff_self_left
  have hsub_ev : {x : BitString n | Real.sqrt ((S.card : ℝ) / δ) + (T.card : ℝ) <
        |(subWeight S x : ℝ) - (S.card : ℝ) / 2|} ⊆
      {x : BitString n | Real.sqrt ((A.card : ℝ) / δ) <
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hw : (subWeight S x : ℝ) = (subWeight A x : ℝ) + (subWeight T x : ℝ) := by
      rw [hS_eq, subWeight_union_of_disjoint hdisj, Nat.cast_add]
    have hc : (S.card : ℝ) = (A.card : ℝ) + (T.card : ℝ) := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hTbd : |(subWeight T x : ℝ) - (T.card : ℝ) / 2| ≤ (T.card : ℝ) := by
      have h1 : (subWeight T x : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast subWeight_le_card T x
      have h0 : (0 : ℝ) ≤ (subWeight T x : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have htri : |(subWeight S x : ℝ) - (S.card : ℝ) / 2| ≤
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2| + |(subWeight T x : ℝ) - (T.card : ℝ) / 2| := by
      have hrew : (subWeight S x : ℝ) - (S.card : ℝ) / 2 =
          ((subWeight A x : ℝ) - (A.card : ℝ) / 2) + ((subWeight T x : ℝ) - (T.card : ℝ) / 2) := by
        rw [hw, hc]; ring
      rw [hrew]; exact abs_add_le _ _
    have hsqrt_le : Real.sqrt ((A.card : ℝ) / δ) ≤ Real.sqrt ((S.card : ℝ) / δ) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) T.card])
        hδ.le)
    linarith
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (D.toOuterMeasure.mono hsub_ev)).trans ?_
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    have hempty : {x : BitString n | Real.sqrt ((A.card : ℝ) / δ) <
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2|} = ∅ := by
      ext x; simp [hAe, subWeight]
    rw [hempty]; simp [hδ.le]
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let D' : PMF (BitString A.card) := D.map (projSubset eA)
    have hD' : IsKWiseBiased D' ∅ k (1 / 2) (by norm_num) (by norm_num) :=
      isKWiseBiased_map_projSubset (by norm_num) (by norm_num) hD hdisj eA
    have heq : (D.toOuterMeasure {x | Real.sqrt ((A.card : ℝ) / δ) <
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2|}).toReal =
        (D'.toOuterMeasure {y | Real.sqrt ((A.card : ℝ) / δ) <
          |(weight y : ℝ) - (A.card : ℝ) / 2|}).toReal := by
      rw [show D' = D.map (projSubset eA) from rfl, _root_.PMF.toOuterMeasure_map_apply]
      congr 2; ext x; simp [weight_projSubset]
    rw [heq]
    -- Markov + exact 2-wise variance `= A.card / 4`.
    have hmarkov : (D'.toOuterMeasure {y | Real.sqrt ((A.card : ℝ) / δ) <
        |(weight y : ℝ) - (A.card : ℝ) / 2|}).toReal * ((A.card : ℝ) / δ) ≤
        ∑ y : BitString A.card, (D' y).toReal * ((weight y : ℝ) - (A.card : ℝ) / 2) ^ 2 := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ ({y : BitString A.card | Real.sqrt ((A.card : ℝ) / δ) <
          |(weight y : ℝ) - (A.card : ℝ) / 2|} : Set _)
      · simp only [hy, ↓reduceIte]
        have hlt : Real.sqrt ((A.card : ℝ) / δ) < |(weight y : ℝ) - (A.card : ℝ) / 2| := hy
        have hsq : (A.card : ℝ) / δ ≤ ((weight y : ℝ) - (A.card : ℝ) / 2) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
          rwa [Real.sq_sqrt (div_nonneg hApos.le hδ.le), sq_abs] at this
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      · simp only [hy, ↓reduceIte, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    -- By 2-wise unbiasedness, the 2nd moment matches `biasedProduct A.card (1/2)` (`= A.card / 4`).
    have hvar : ∑ y : BitString A.card, (D' y).toReal * ((weight y : ℝ) - (A.card : ℝ) / 2) ^ 2 =
        (A.card : ℝ) / 4 := by
      let c : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - 1 / 2
      have hdev : ∀ y : BitString A.card, (weight y : ℝ) - (A.card : ℝ) / 2 =
          ∑ i : Fin A.card, c (y i) := fun y => by
        rw [weight_eq_sum_toNat]
        simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one_div]
        congr 1; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases y i <;> simp
      have hpair_eq : ∀ i j : Fin A.card,
          ∑ y : BitString A.card, (D' y).toReal * (c (y i) * c (y j)) =
          ∑ y : BitString A.card,
            (biasedProduct A.card (1 / 2) (by norm_num) (by norm_num) y).toReal *
              (c (y i) * c (y j)) := by
        intro i j
        let I : Finset (Fin A.card) := {i, j}
        have hIcard : I.card ≤ k := (Finset.card_insert_le i {j}).trans (by simp; omega)
        have hmarg : marginal D' I =
            marginal (biasedProduct A.card (1 / 2) (by norm_num) (by norm_num)) I := by
          rw [hD' I (Finset.disjoint_empty_right I) hIcard]
          -- Marginal of `biasedProduct` on `I` is `pi (biasedBit)`.
          let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
          have hbm := biasedProduct_map_projSubset (n := A.card) (γ := 1 / 2)
            (by norm_num) (by norm_num) eI
          ext z
          have h1' := congrArg (fun Q => Q (fun r => z (eI r))) hbm
          have hL : ((biasedProduct A.card (1 / 2) (by norm_num) (by norm_num)).map
              (projSubset eI)) (fun r => z (eI r)) =
              marginal (biasedProduct A.card (1 / 2) (by norm_num) (by norm_num)) I z := by
            rw [_root_.PMF.map_apply, tsum_fintype, marginal_apply]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hiff : (fun r => z (eI r)) = projSubset eI y ↔ z = I.restrict y := by
              constructor
              · intro hEq; ext a
                have := congrFun hEq (eI.symm a)
                simpa [projSubset, Finset.restrict] using this
              · intro hEq; ext r
                have := congrFun hEq (eI r)
                simpa [projSubset, Finset.restrict] using this
            simp only [hiff]
            split_ifs <;> rfl
          have hR : biasedProduct I.card (1 / 2) (by norm_num) (by norm_num) (fun r => z (eI r)) =
              pi (fun _ : I => biasedBit (1 / 2) (by norm_num) (by norm_num)) z := by
            rw [biasedProduct_apply_prod, pi_apply]
            exact Equiv.prod_comp eI (fun a => biasedBit (1 / 2) (by norm_num) (by norm_num) (z a))
          rw [hL, hR] at h1'
          exact h1'.symm
        have hpush : ∀ R : PMF (BitString A.card),
            ∑ y : BitString A.card, (R y).toReal * (c (y i) * c (y j)) =
            ∑ z : I → Bool, (marginal R I z).toReal *
              (c (z ⟨i, Finset.mem_insert_self i {j}⟩) *
                c (z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)) := fun R => by
          rw [← Finset.sum_fiberwise_of_maps_to (g := I.restrict) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hm : (marginal R I z).toReal =
              ∑ y ∈ Finset.univ.filter (fun y : BitString A.card => I.restrict y = z),
                (R y).toReal := by
            rw [marginal_apply,
              ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h : I.restrict y = z <;> simp [h, Ne.symm]
          rw [hm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hrest : I.restrict y = z := (Finset.mem_filter.mp hy).2
          have hi : z ⟨i, Finset.mem_insert_self i {j}⟩ = y i := by rw [← hrest]; rfl
          have hj : z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ = y j := by
            rw [← hrest]; rfl
          rw [hi, hj]
        rw [hpush D', hpush _, hmarg]
      calc
        ∑ y : BitString A.card, (D' y).toReal * ((weight y : ℝ) - (A.card : ℝ) / 2) ^ 2
            = ∑ i : Fin A.card, ∑ j : Fin A.card,
                ∑ y : BitString A.card, (D' y).toReal * (c (y i) * c (y j)) := by
              simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin A.card, ∑ j : Fin A.card,
              ∑ y : BitString A.card,
                (biasedProduct A.card (1 / 2) (by norm_num) (by norm_num) y).toReal *
                  (c (y i) * c (y j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair_eq i j
        _ = ∑ y : BitString A.card,
              (biasedProduct A.card (1 / 2) (by norm_num) (by norm_num) y).toReal *
                ((weight y : ℝ) - (A.card : ℝ) / 2) ^ 2 := by
            symm
            simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = (A.card : ℝ) / 4 := sum_biasedProduct_half_sq_dev A.card
    rw [hvar] at hmarkov
    have hdiv := (le_div_iff₀ (div_pos hApos hδ)).mpr hmarkov
    have hsimpl : ((A.card : ℝ) / 4) / ((A.card : ℝ) / δ) = δ / 4 := by
      rw [div_div_div_eq, mul_comm (A.card : ℝ) δ, mul_div_mul_right _ _ hApos.ne']
    linarith

/-- Upgraded `k`-wise moment tail for `subWeight S` around `|S| / 2` when
`2 * (⌈log₂(2 / δ)⌉ + 2) ≤ k`, avoiding the `1 / √δ` width loss. -/
theorem kwise_subWeight_tail {n k : ℕ}
    {D : PMF (BitString n)} {T S : Finset (Fin n)} (hTS : T ⊆ S)
    (hD : IsKWiseBiased D T k (1 / 2) (by norm_num) (by norm_num))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hk_ge : 2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2) ≤ k) :
    let r : ℕ := 2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2)
    (D.toOuterMeasure
        {x | Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) + (T.card : ℝ) <
          |(subWeight S x : ℝ) - (S.card : ℝ) / 2|}).toReal ≤ δ := by
  classical
  intro r
  let A : Finset (Fin n) := S \ T
  have hS_eq : S = A ∪ T := (Finset.sdiff_union_of_subset hTS).symm
  have hdisj : Disjoint A T := disjoint_sdiff_self_left
  have hsub_ev : {x : BitString n | Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) + (T.card : ℝ) <
        |(subWeight S x : ℝ) - (S.card : ℝ) / 2|} ⊆
      {x : BitString n | Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) <
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hw : (subWeight S x : ℝ) = (subWeight A x : ℝ) + (subWeight T x : ℝ) := by
      rw [hS_eq, subWeight_union_of_disjoint hdisj, Nat.cast_add]
    have hc : (S.card : ℝ) = (A.card : ℝ) + (T.card : ℝ) := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hTbd : |(subWeight T x : ℝ) - (T.card : ℝ) / 2| ≤ (T.card : ℝ) := by
      have h1 : (subWeight T x : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast subWeight_le_card T x
      have h0 : (0 : ℝ) ≤ (subWeight T x : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have htri : |(subWeight S x : ℝ) - (S.card : ℝ) / 2| ≤
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2| + |(subWeight T x : ℝ) - (T.card : ℝ) / 2| := by
      have hrew : (subWeight S x : ℝ) - (S.card : ℝ) / 2 =
          ((subWeight A x : ℝ) - (A.card : ℝ) / 2) + ((subWeight T x : ℝ) - (T.card : ℝ) / 2) := by
        rw [hw, hc]; ring
      rw [hrew]; exact abs_add_le _ _
    have hsqrt_le : Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) ≤
        Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) (by positivity))
    linarith
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (D.toOuterMeasure.mono hsub_ev)).trans ?_
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    have hempty : {x : BitString n | Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) <
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2|} = ∅ := by
      ext x; simp [hAe, subWeight]
    rw [hempty]; simp [hδ0.le]
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let D' : PMF (BitString A.card) := D.map (projSubset eA)
    have hD' : IsKWiseBiased D' ∅ k (1 / 2) (by norm_num) (by norm_num) :=
      isKWiseBiased_map_projSubset (by norm_num) (by norm_num) hD hdisj eA
    have hr4 : 4 ≤ r := by simp only [r]; omega
    have hreven : Even r := ⟨Nat.ceil (Real.logb 2 (2 / δ)) + 2, by simp only [r]; omega⟩
    have hD'_indep : IsKWiseIndep D' r := by
      rw [isKWiseIndep_iff]
      intro I hIr
      rw [isProductDist_iff, hD' I (Finset.disjoint_empty_right I) (hIr.trans hk_ge)]
      congr 1; funext i
      ext b
      rw [coordMarginal_apply]
      let eI : (I → Bool) ≃ Bool × ({s : I // s ≠ i} → Bool) :=
        { toFun := fun y => (y i, fun s => y s.1)
          invFun := fun p s => if hs : s = i then p.1 else p.2 ⟨s, hs⟩
          left_inv := fun y => by ext s; by_cases hs : s = i <;> simp [hs]
          right_inv := fun ⟨b₀, z⟩ => by
            refine Prod.ext (by simp) ?_; ext ⟨s, hs⟩; simp [hs] }
      have hsum : (∑ y : I → Bool, @ite ℝ≥0∞ (b = y i) (Classical.propDecidable _)
            (pi (fun _ : I => biasedBit (1 / 2) (by norm_num) (by norm_num)) y) 0) =
          ∑ p : Bool × ({s : I // s ≠ i} → Bool),
            if b = p.1 then pi (fun _ : I => biasedBit (1 / 2) (by norm_num) (by norm_num))
              (eI.symm p) else 0 := by
        refine Fintype.sum_equiv eI _ _ fun y => ?_
        have h1' : eI.symm (eI y) = y := eI.symm_apply_apply y
        rw [h1']
        by_cases h : b = y i <;> simp [eI, h]
      rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        have hsplit : ∀ z : {s : I // s ≠ i} → Bool,
            pi (fun _ : I => biasedBit (1 / 2) (by norm_num) (by norm_num)) (eI.symm (b, z)) =
            biasedBit (1 / 2) (by norm_num) (by norm_num) b *
              ∏ s : {s : I // s ≠ i}, biasedBit (1 / 2) (by norm_num) (by norm_num) (z s) := by
          intro z
          rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp [eI]
          · refine Finset.prod_bij (fun s hs => ⟨s, Finset.ne_of_mem_erase hs⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨s, hs⟩ _ => ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩)
              (fun s hs => by simp [eI, Finset.ne_of_mem_erase hs])
        simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
        have hone : ∑ b' : Bool, biasedBit (1 / 2) (by norm_num) (by norm_num) b' = 1 := by
          simpa [tsum_fintype] using _root_.PMF.tsum_coe
            (biasedBit (1 / 2) (by norm_num) (by norm_num))
        simp only [hone, Finset.prod_const_one, mul_one]
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcoord_D' : ∀ i : Fin A.card,
        coordMarginal D' i = biasedBit (1 / 2) (by norm_num) (by norm_num) := by
      intro i
      have h1 := hD' {i} (Finset.disjoint_empty_right {i}) (by simp; omega)
      ext b
      have h2 := congrArg (fun Q => Q (fun _ => b)) h1
      have hL : marginal D' {i} (fun _ => b) = coordMarginal D' i b := by
        simp only [marginal_apply, coordMarginal_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : (fun _ : ({i} : Finset (Fin A.card)) => b) = ({i} : Finset _).restrict y ↔
            b = y i := by
          constructor
          · intro hEq; exact congrFun hEq ⟨i, Finset.mem_singleton_self i⟩
          · intro hEq; ext ⟨a, ha⟩
            have ha' : a = i := Finset.mem_singleton.mp ha
            subst ha'; exact hEq
        simp only [hiff]
        split_ifs <;> rfl
      have hR : pi (fun _ : ({i} : Finset (Fin A.card)) =>
          biasedBit (1 / 2) (by norm_num) (by norm_num)) (fun _ => b) =
          biasedBit (1 / 2) (by norm_num) (by norm_num) b := by
        rw [pi_apply, Finset.prod_eq_single ⟨i, Finset.mem_singleton_self i⟩]
        · intro ⟨a, ha⟩ _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp ha)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at h2
      exact h2
    have hmean : ∑ i : Fin A.card, ∑ b : Bool,
        (coordMarginal D' i b).toReal * (if b then (1 : ℝ) else 0) = (A.card : ℝ) / 2 := by
      have hterm : ∀ i : Fin A.card, ∑ b : Bool,
          (coordMarginal D' i b).toReal * (if b then (1 : ℝ) else 0) = 1 / 2 := fun i => by
        rw [hcoord_D' i, Fintype.sum_bool]
        simp [biasedBit_apply_toReal]
      simp_rw [hterm]
      simp; ring
    have hX_sum : ∀ y : BitString A.card,
        (∑ i : Fin A.card, if y i then (1 : ℝ) else 0) = (weight y : ℝ) := fun y => by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by cases y i <;> simp
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2rA_pos : 0 < 2 * (r : ℝ) * (A.card : ℝ) :=
      mul_pos (mul_pos (by norm_num) hr_pos) hApos
    have ht_pos : 0 < Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) :=
      Real.sqrt_pos.mpr h2rA_pos
    have hmom := kWise_moment_tail_bound hr4 hreven D' hD'_indep
      (fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b => by cases b <;> simp) ht_pos
    simp_rw [hX_sum, hmean] at hmom
    have heq : (D.toOuterMeasure {x | Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) <
        |(subWeight A x : ℝ) - (A.card : ℝ) / 2|}).toReal ≤
        (D'.toOuterMeasure {y | Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) ≤
          |(weight y : ℝ) - (A.card : ℝ) / 2|}).toReal := by
      rw [show D' = D.map (projSubset eA) from rfl, _root_.PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (D.toOuterMeasure.mono fun x hx => ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, weight_projSubset] at hx ⊢
      exact hx.le
    refine heq.trans (hmom.trans ?_)
    have hbr : bellareRompelConst r ≤ 1.0004 := bellareRompelConst_le hr4
    have hratio : ((A.card : ℝ) * (r : ℝ)) / Real.sqrt (2 * (r : ℝ) * (A.card : ℝ)) ^ 2 =
      1 / 2 := by
      rw [Real.sq_sqrt h2rA_pos.le, show 2 * (r : ℝ) * (A.card : ℝ) = ((A.card : ℝ) * (r : ℝ)) * 2
        by ring, div_mul_eq_div_div, div_self (mul_pos hApos hr_pos).ne']
    rw [hratio]
    have hr_half : r / 2 = Nat.ceil (Real.logb 2 (2 / δ)) + 2 := by simp only [r]; omega
    rw [hr_half]
    have hpow : (1 / 2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / δ)) + 2) ≤ δ / 8 := by
      have hceil : Real.logb 2 (2 / δ) ≤ (Nat.ceil (Real.logb 2 (2 / δ)) : ℝ) := Nat.le_ceil _
      have h2ge : 2 / δ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / δ))) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h1
      have h2ge8 : 8 / δ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / δ)) + 2) := by
        rw [pow_add, show (8 : ℝ) / δ = (2 / δ) * 4 by ring]
        norm_num; linarith
      have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8 / δ) h2ge8
      simpa [one_div_pow, one_div_div] using hinv
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / δ)) + 2) := by positivity
    have hmul : bellareRompelConst r * (1 / 2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / δ)) + 2) ≤
        1.0004 * (δ / 8) :=
      (mul_le_mul_of_nonneg_right hbr hnn).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    linarith [hδ0]


end

end Papers.arxiv_2511_14127
