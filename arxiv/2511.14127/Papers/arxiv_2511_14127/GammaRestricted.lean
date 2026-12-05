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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_14127.Defs
public import Papers.arxiv_2511_14127.RemovingInfluences

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.DyadicWeightAfterCond
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.MixtureWeightsHelper
import Papers.arxiv_2511_14127.Prelim

/-!
# Conditioned Slice TVD Bound (Claim 3.14 / `clm:gamma_restricted_TVD`)

This module formalizes Claim 3.14 (`clm:gamma_restricted_TVD`, `char.tex:976-978`,
`app.tex:280-404`) unconditionally under standard Lean axioms, establishing the sharp `O_d(ε)`
total variation distance bound between each bias-`γ` restriction mixture `F_γ` and the symmetric
distribution `D` conditioned on weights `γ n ± n^(2/3)`.

## Main definitions

- `condPMF`: conditional probability mass function `P(· | E)` on a finite type.
- `weightBandEvent`: the Hamming-weight band `{x | ||x| - (a / 2^d) n| ≤ n^(2/3)}`.

## Main results

- `kwise_weight_tail_of_isKWiseBiased`: `k`-wise moment tail around `γ n` outside an exception
  set `T`.
- `outputDist_eq_bind_restrictFuncSub`: decomposition of `outputDist f` as a uniform mixture over
  assignments to any input subset `S`.
- `clm_gamma_restricted_TVD`: Claim 3.14 (`clm:gamma_restricted_TVD`) with exact `O_d(ε)` bound,
  using `highDegInputs f (2^(100 d)) ⊆ highDegInputs f A` and `dyadic_weight_after_cond` to show
  every non-empty bias slice has probability `p_γ ≥ 2^(-d * 2^(100 d)) = Ω_d(1)`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

/-! ### Conditional PMF on a finite type -/

/-- Condition a discrete distribution `P : PMF α` on an event `E` of positive probability. -/
noncomputable def condPMF {α : Type*} [Fintype α] (P : PMF α) (E : Set α)
    (hpos : 0 < (P.toOuterMeasure E).toReal) : PMF α := by
  classical
  refine _root_.PMF.ofFintype
    (fun x => if x ∈ E then ENNReal.ofReal ((P x).toReal / (P.toOuterMeasure E).toReal) else 0) ?_
  have hnn : ∀ x : α, 0 ≤ (if x ∈ E then (P x).toReal / (P.toOuterMeasure E).toReal else 0) :=
    fun x => by split_ifs <;> [exact div_nonneg ENNReal.toReal_nonneg hpos.le; exact le_rfl]
  have heq : (fun x : α => if x ∈ E then ENNReal.ofReal ((P x).toReal / (P.toOuterMeasure E).toReal)
      else 0) = fun x => ENNReal.ofReal
        (if x ∈ E then (P x).toReal / (P.toOuterMeasure E).toReal else 0) := by
    funext x; split_ifs <;> simp
  rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
  have hsum : ∑ x : α, (if x ∈ E then (P x).toReal / (P.toOuterMeasure E).toReal else 0) = 1 := by
    have hdiv : ∀ x : α, (if x ∈ E then (P x).toReal / (P.toOuterMeasure E).toReal else 0) =
        (if x ∈ E then (P x).toReal else 0) / (P.toOuterMeasure E).toReal := fun x => by
      split_ifs <;> simp
    simp_rw [hdiv, ← Finset.sum_div, ← toOuterMeasure_apply_toReal, div_self hpos.ne']
  rw [hsum, ENNReal.ofReal_one]

theorem condPMF_apply_toReal_of_mem {α : Type*} [Fintype α] (P : PMF α) (E : Set α)
    (hpos : 0 < (P.toOuterMeasure E).toReal) {x : α} (hx : x ∈ E) :
    (condPMF P E hpos x).toReal = (P x).toReal / (P.toOuterMeasure E).toReal := by
  classical
  simp only [condPMF, _root_.PMF.ofFintype_apply, hx, ↓reduceIte]
  exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)

theorem condPMF_apply_toReal_of_not_mem {α : Type*} [Fintype α] (P : PMF α) (E : Set α)
    (hpos : 0 < (P.toOuterMeasure E).toReal) {x : α} (hx : x ∉ E) :
    (condPMF P E hpos x).toReal = 0 := by
  classical
  simp only [condPMF, _root_.PMF.ofFintype_apply, hx, ↓reduceIte, ENNReal.toReal_zero]

theorem condPMF_toOuterMeasure_toReal {α : Type*} [Fintype α] (P : PMF α) (E A : Set α)
    (hpos : 0 < (P.toOuterMeasure E).toReal) :
    ((condPMF P E hpos).toOuterMeasure A).toReal =
      (P.toOuterMeasure (A ∩ E)).toReal / (P.toOuterMeasure E).toReal := by
  classical
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hE : x ∈ E
  · simp only [hA, hE, Set.mem_inter_iff, and_self, ↓reduceIte,
      condPMF_apply_toReal_of_mem P E hpos hE]
  · simp only [hA, hE, Set.mem_inter_iff, and_false, ↓reduceIte,
      condPMF_apply_toReal_of_not_mem P E hpos hE, zero_div]
  · simp only [hA, hE, Set.mem_inter_iff, false_and, ↓reduceIte, zero_div]
  · simp only [hA, hE, Set.mem_inter_iff, and_self, ↓reduceIte, zero_div]

theorem support_condPMF_subset {α : Type*} [Fintype α] (P : PMF α) (E : Set α)
    (hpos : 0 < (P.toOuterMeasure E).toReal) :
    ∀ x ∈ (condPMF P E hpos).support, x ∈ E := by
  intro x hx
  have hne : condPMF P E hpos x ≠ 0 := (_root_.PMF.mem_support_iff (condPMF P E hpos) x).mp hx
  by_contra hnot
  apply hne
  have h0 : (condPMF P E hpos x).toReal = 0 := condPMF_apply_toReal_of_not_mem P E hpos hnot
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (_root_.PMF.apply_ne_top _ _)

theorem isSymmetric_condPMF {n : ℕ} {P : PMF (BitString n)} (hP : IsSymmetric P)
    {E : Set (BitString n)} (hE_inv : ∀ (x : BitString n) (σ : Equiv.Perm (Fin n)),
      (x ∘ σ) ∈ E ↔ x ∈ E)
    (hpos : 0 < (P.toOuterMeasure E).toReal) :
    IsSymmetric (condPMF P E hpos) := by
  intro σ
  ext y
  rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single (y ∘ σ.symm)]
  · split_ifs with hcomp
    · have hPeq : P (y ∘ σ.symm) = P y := by
        have h1 := congrArg (fun Q : PMF (BitString n) => Q y) (hP σ)
        rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single (y ∘ σ.symm)] at h1
        · split_ifs at h1 with hc
          · exact h1
          · exact absurd (by ext i; simp) hc
        · intro x _ hx
          have hne : y ≠ x ∘ σ := fun h => hx (by
            ext i; have h' := congrFun h (σ.symm i); simpa using h'.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hEeq : (y ∘ σ.symm) ∈ E ↔ y ∈ E := hE_inv y σ.symm
      rw [← ENNReal.ofReal_toReal (_root_.PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_toReal (_root_.PMF.apply_ne_top (condPMF P E hpos) y)]
      congr 1
      by_cases hyE : y ∈ E
      · rw [condPMF_apply_toReal_of_mem P E hpos (hEeq.mpr hyE),
          condPMF_apply_toReal_of_mem P E hpos hyE, hPeq]
      · rw [condPMF_apply_toReal_of_not_mem P E hpos (fun h => hyE (hEeq.mp h)),
          condPMF_apply_toReal_of_not_mem P E hpos hyE]
    · exact absurd (by ext i; simp) hcomp
  · intro x _ hx
    have hne : y ≠ x ∘ σ := fun h => hx (by
      ext i; have h' := congrFun h (σ.symm i); simpa using h'.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Hamming-weight band `{x | ||x| - (a / 2^d) n| ≤ n^(2/3)}`. -/
@[expose] def weightBandEvent (n d : ℕ) (a : Fin (2 ^ d + 1)) : Set (BitString n) :=
  {x | |(weight x : ℝ) - ((a : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ)}

theorem weightBandEvent_perm_iff (n d : ℕ) (a : Fin (2 ^ d + 1))
    (x : BitString n) (σ : Equiv.Perm (Fin n)) :
    (x ∘ σ) ∈ weightBandEvent n d a ↔ x ∈ weightBandEvent n d a := by
  have hw : weight (x ∘ σ) = weight x := by
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
    exact Equiv.sum_comp σ (fun i => (x i).toNat)
  simp [weightBandEvent, hw]

/-! ### `k`-wise moment weight tail around arbitrary `γ ∈ [0, 1]` -/

/-- `k`-wise moment tail around `γ * n` outside an exception set `T` (`k ≥ 4` even). -/
theorem kwise_weight_tail_of_isKWiseBiased {n k : ℕ} (hk4 : 4 ≤ k) (hkeven : Even k)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {D : PMF (BitString n)} {T : Finset (Fin n)} (hD : IsKWiseBiased D T k γ h0 h1)
    {t : ℝ} (ht : (T.card : ℝ) < t) :
    (D.toOuterMeasure {x | t ≤ |(weight x : ℝ) - γ * (n : ℝ)|}).toReal ≤
      1.0004 * ((n : ℝ) * (k : ℝ) / (t - (T.card : ℝ)) ^ 2) ^ (k / 2) := by
  classical
  let A : Finset (Fin n) := Tᶜ
  have hdisj : Disjoint A T := disjoint_compl_left
  have hsub : {x : BitString n | t ≤ |(weight x : ℝ) - γ * (n : ℝ)|} ⊆
      {x : BitString n | t - (T.card : ℝ) ≤ |(subWeight A x : ℝ) - γ * (A.card : ℝ)|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hw : (weight x : ℝ) = (subWeight T x : ℝ) + (subWeight A x : ℝ) := by
      rw [weight_eq_subWeight_add_compl T x, Nat.cast_add]
    have hc : (n : ℝ) = (T.card : ℝ) + (A.card : ℝ) := by
      have hcard : T.card + A.card = n := by
        simp [A, Fintype.card_fin]
      exact_mod_cast hcard.symm
    have hTbd : |(subWeight T x : ℝ) - γ * (T.card : ℝ)| ≤ (T.card : ℝ) := by
      have h1' : (subWeight T x : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast subWeight_le_card T x
      have h0' : (0 : ℝ) ≤ (subWeight T x : ℝ) := Nat.cast_nonneg _
      have hγT0 : 0 ≤ γ * (T.card : ℝ) := mul_nonneg h0 (Nat.cast_nonneg _)
      have hγT1 : γ * (T.card : ℝ) ≤ (T.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
      rw [abs_le]; constructor <;> linarith
    have htri : |(weight x : ℝ) - γ * (n : ℝ)| ≤
        |(subWeight A x : ℝ) - γ * (A.card : ℝ)| + |(subWeight T x : ℝ) - γ * (T.card : ℝ)| := by
      have hrew : (weight x : ℝ) - γ * (n : ℝ) =
          ((subWeight A x : ℝ) - γ * (A.card : ℝ)) + ((subWeight T x : ℝ) - γ * (T.card : ℝ)) := by
        rw [hw, hc]; ring
      rw [hrew]; exact abs_add_le _ _
    linarith
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (D.toOuterMeasure.mono hsub)).trans ?_
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    have hempty : {x : BitString n | t - (T.card : ℝ) ≤
        |(subWeight A x : ℝ) - γ * (A.card : ℝ)|} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hAe, subWeight_empty,
        Finset.card_empty, Nat.cast_zero, mul_zero, sub_self, abs_zero, not_le]
      linarith
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · let eA : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let D' : PMF (BitString A.card) := D.map (projSubset eA)
    have hD' : IsKWiseBiased D' ∅ k γ h0 h1 := isKWiseBiased_map_projSubset h0 h1 hD hdisj eA
    have hD'_indep : IsKWiseIndep D' k := by
      rw [isKWiseIndep_iff]
      intro I hIk
      rw [isProductDist_iff, hD' I (Finset.disjoint_empty_right I) hIk]
      congr 1; funext i; ext b
      rw [coordMarginal_apply]
      let eI : (I → Bool) ≃ Bool × ({s : I // s ≠ i} → Bool) :=
        { toFun := fun y => (y i, fun s => y s.1)
          invFun := fun p s => if hs : s = i then p.1 else p.2 ⟨s, hs⟩
          left_inv := fun y => by ext s; by_cases hs : s = i <;> simp [hs]
          right_inv := fun ⟨b₀, z⟩ => by refine Prod.ext (by simp) ?_; ext ⟨s, hs⟩; simp [hs] }
      have hsum : (∑ y : I → Bool, @ite ℝ≥0∞ (b = y i) (Classical.propDecidable _)
            (pi (fun _ : I => biasedBit γ h0 h1) y) 0) =
          ∑ p : Bool × ({s : I // s ≠ i} → Bool),
            if b = p.1 then pi (fun _ : I => biasedBit γ h0 h1) (eI.symm p) else 0 := by
        refine Fintype.sum_equiv eI _ _ fun y => ?_
        have h1' : eI.symm (eI y) = y := eI.symm_apply_apply y
        rw [h1']; by_cases h : b = y i <;> simp [eI, h]
      rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        have hsplit : ∀ z : {s : I // s ≠ i} → Bool,
            pi (fun _ : I => biasedBit γ h0 h1) (eI.symm (b, z)) =
            biasedBit γ h0 h1 b * ∏ s : {s : I // s ≠ i}, biasedBit γ h0 h1 (z s) := fun z => by
          rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp [eI]
          · refine Finset.prod_bij (fun s hs => ⟨s, Finset.ne_of_mem_erase hs⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨s, hs⟩ _ => ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩)
              (fun s hs => by simp [eI, Finset.ne_of_mem_erase hs])
        simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
        have hone : ∑ b' : Bool, biasedBit γ h0 h1 b' = 1 := by
          simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
        simp only [hone, Finset.prod_const_one, mul_one]
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcoord_D' : ∀ i : Fin A.card, coordMarginal D' i = biasedBit γ h0 h1 := by
      intro i
      have h1' := hD' {i} (Finset.disjoint_empty_right {i}) (by simp; omega)
      ext b
      have h2 := congrArg (fun Q => Q (fun _ => b)) h1'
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
        simp only [hiff]; split_ifs <;> rfl
      have hR : pi (fun _ : ({i} : Finset (Fin A.card)) => biasedBit γ h0 h1) (fun _ => b) =
          biasedBit γ h0 h1 b := by
        rw [pi_apply, Finset.prod_eq_single ⟨i, Finset.mem_singleton_self i⟩]
        · intro ⟨a, ha⟩ _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp ha)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at h2; exact h2
    have hmean : ∑ i : Fin A.card, ∑ b : Bool,
        (coordMarginal D' i b).toReal * (if b then (1 : ℝ) else 0) = γ * (A.card : ℝ) := by
      have hterm : ∀ i : Fin A.card, ∑ b : Bool,
          (coordMarginal D' i b).toReal * (if b then (1 : ℝ) else 0) = γ := fun i => by
        rw [hcoord_D' i, Fintype.sum_bool]; simp [biasedBit_apply_toReal]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hX_sum : ∀ y : BitString A.card,
        (∑ i : Fin A.card, if y i then (1 : ℝ) else 0) = (weight y : ℝ) := fun y => by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by cases y i <;> simp
    have hmom := kWise_moment_tail_bound hk4 hkeven D' hD'_indep
      (fun _ b => if b then (1 : ℝ) else 0) (fun _ b => by cases b <;> simp)
      (sub_pos.mpr ht)
    simp_rw [hX_sum, hmean] at hmom
    have heq : (D.toOuterMeasure {x | t - (T.card : ℝ) ≤
        |(subWeight A x : ℝ) - γ * (A.card : ℝ)|}).toReal =
        (D'.toOuterMeasure {y | t - (T.card : ℝ) ≤
          |(weight y : ℝ) - γ * (A.card : ℝ)|}).toReal := by
      rw [show D' = D.map (projSubset eA) from rfl, _root_.PMF.toOuterMeasure_map_apply]
      congr 2; ext x; simp [weight_projSubset]
    rw [heq]
    refine hmom.trans ?_
    have hbr : bellareRompelConst k ≤ 1.0004 := bellareRompelConst_le hk4
    have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by
      have : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
      exact_mod_cast this
    have hbase : ((A.card : ℝ) * (k : ℝ) / (t - (T.card : ℝ)) ^ 2) ^ (k / 2) ≤
        ((n : ℝ) * (k : ℝ) / (t - (T.card : ℝ)) ^ 2) ^ (k / 2) :=
      pow_le_pow_left₀ (by positivity) (by gcongr) (k / 2)
    have hnn : 0 ≤ ((A.card : ℝ) * (k : ℝ) / (t - (T.card : ℝ)) ^ 2) ^ (k / 2) := by positivity
    exact (mul_le_mul_of_nonneg_right hbr hnn).trans
      (mul_le_mul_of_nonneg_left hbase (by norm_num))

/-! ### Decomposition of `outputDist f` and nested restrictions -/

/-- `outputDist f` equals the uniform mixture of `outputDist (restrictFuncSub f S ρ)` over
`ρ : S → Bool`. -/
theorem outputDist_eq_bind_restrictFuncSub {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) :
    outputDist f =
      (uniformOfFintype (S → Bool)).bind fun ρ => outputDist (restrictFuncSub f S ρ) :=
  outputDist_eq_uniform_bind_restrictFuncSub f S

/-- Pointwise dominance when refining a restriction `S₀ ⊆ S`: for every assignment `ρ : S → Bool`,
`Pr[f(·, ρ) ∈ E] ≤ 2 ^ |S| * Pr[f(·, ρ|_{S₀}) ∈ E]`. -/
theorem toOuterMeasure_restrictFuncSub_le_of_subset {m n : ℕ} (f : BitString m → BitString n)
    {S₀ S : Finset (Fin m)} (hsub : S₀ ⊆ S) (ρ : S → Bool) (E : Set (BitString n)) :
    ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure E).toReal ≤
      (2 : ℝ) ^ S.card *
        ((outputDist (restrictFuncSub f S₀ (fun j => ρ ⟨j.1,
          hsub j.2⟩))).toOuterMeasure E).toReal := by
  classical
  let σ : S₀ → Bool := fun j => ρ ⟨j.1, hsub j.2⟩
  let f₀ : BitString m → BitString n := restrictFuncSub f S₀ σ
  have hstep : restrictFuncSub f₀ S ρ = restrictFuncSub f S ρ := by
    ext x i
    simp only [f₀, restrictFuncSub_eq_restrictFunc, restrictFunc_apply]
    congr 1; ext j
    by_cases hj₀ : j ∈ S₀
    · have hjS : j ∈ S := hsub hj₀
      simp [hj₀, hjS, σ]
    · by_cases hjS : j ∈ S <;> simp [hj₀, hjS]
  have hdecomp := outputDist_eq_bind_restrictFuncSub f₀ S
  have h1 : ((outputDist f₀).toOuterMeasure E).toReal =
      ∑ ρ' : S → Bool, (uniformOfFintype (S → Bool) ρ').toReal *
        ((outputDist (restrictFuncSub f₀ S ρ')).toOuterMeasure E).toReal := by
    rw [hdecomp, toOuterMeasure_bind_toReal]
  have hsingle : (uniformOfFintype (S → Bool) ρ).toReal *
      ((outputDist (restrictFuncSub f₀ S ρ)).toOuterMeasure E).toReal ≤
      ((outputDist f₀).toOuterMeasure E).toReal := by
    rw [h1]
    exact Finset.single_le_sum
      (f := fun ρ' : S → Bool => (uniformOfFintype (S → Bool) ρ').toReal *
        ((outputDist (restrictFuncSub f₀ S ρ')).toOuterMeasure E).toReal)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_univ ρ)
  rw [hstep] at hsingle
  have hu : (uniformOfFintype (S → Bool) ρ).toReal = ((2 : ℝ) ^ S.card)⁻¹ := by
    simp [uniformOfFintype_apply, Fintype.card_bool]
  rw [hu, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hsingle
  linarith

/-! ### Claim 3.14 (`clm:gamma_restricted_TVD`) with exact `O_d(ε)` bound -/

private lemma dist_mixture_condPMF_le {n : ℕ} (F_a F : PMF (BitString n))
    (Estar : Set (BitString n)) {B p_a η₁ η₂ ε : ℝ}
    (hB_eq : B = (F.toOuterMeasure Estar).toReal) (hB_pos : 0 < B)
    (hpa_pos : 0 < p_a) (hη₁_pos : 0 < η₁) (hη₂_nn : 0 ≤ η₂) (hε0 : 0 < ε)
    (hF_Estar_ge : 1 - 2 * η₁ ≤ (F_a.toOuterMeasure Estar).toReal)
    (hnum : ∀ E : Set (BitString n),
      p_a * (F_a.toOuterMeasure (E ∩ Estar)).toReal ≤ (F.toOuterMeasure (E ∩ Estar)).toReal)
    (hden : B ≤ p_a + 2 * η₂)
    (hη₁_ε : 2 * η₁ ≤ ε / 8) (hη₂_ε : 2 * η₂ / p_a ≤ ε / 4) :
    dist F_a (condPMF F Estar (hB_eq ▸ hB_pos)) ≤ ε := by
  classical
  let G_a : PMF (BitString n) := condPMF F Estar (hB_eq ▸ hB_pos)
  rw [dist_eq_toOuterMeasure_sub_lt]
  let E : Set (BitString n) := {x | G_a x < F_a x}
  have hG_E : (G_a.toOuterMeasure E).toReal = (F.toOuterMeasure (E ∩ Estar)).toReal / B := by
    simpa only [hB_eq] using condPMF_toOuterMeasure_toReal F Estar E (hB_eq ▸ hB_pos)
  have hF_inter_ge : (F_a.toOuterMeasure E).toReal - 2 * η₁ ≤
      (F_a.toOuterMeasure (E ∩ Estar)).toReal := by
    have h1 : (F_a.toOuterMeasure E).toReal ≤
        (F_a.toOuterMeasure (E ∩ Estar)).toReal + (F_a.toOuterMeasure Estarᶜ).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h1' : x ∈ E <;> by_cases h2' : x ∈ Estar <;> simp [h1', h2', ENNReal.toReal_nonneg]
    have hc := toOuterMeasure_toReal_add_compl F_a Estar
    linarith only [h1, hc, hF_Estar_ge]
  have hnum_ge : p_a * ((F_a.toOuterMeasure E).toReal - 2 * η₁) ≤
      (F.toOuterMeasure (E ∩ Estar)).toReal :=
    (mul_le_mul_of_nonneg_left hF_inter_ge hpa_pos.le).trans (hnum E)
  have hden_le : B ≤ p_a * (1 + 2 * η₂ / p_a) := by
    have hmul : p_a * (1 + 2 * η₂ / p_a) = p_a + 2 * η₂ := by field_simp [hpa_pos.ne']
    linarith only [hden, hmul]
  have hF_E_le1 : (F_a.toOuterMeasure E).toReal ≤ 1 := by
    rw [toOuterMeasure_apply_toReal]
    exact (Finset.sum_le_sum fun _ _ => by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
      (le_of_eq (pmf_sum_toReal_eq_one _))
  rw [hG_E]
  have hdiff_le : (F_a.toOuterMeasure E).toReal - (F.toOuterMeasure (E ∩ Estar)).toReal / B ≤
      2 * η₁ + 2 * η₂ / p_a := by
    by_cases hFE : (F_a.toOuterMeasure E).toReal ≤ 2 * η₁
    · have h1 : 0 ≤ (F.toOuterMeasure (E ∩ Estar)).toReal / B := by positivity
      have h2 : 0 ≤ 2 * η₂ / p_a := by positivity
      linarith only [hFE, h1, h2]
    · push Not at hFE
      have hpos_d : 0 < 1 + 2 * η₂ / p_a := by positivity
      have hstep : ((F_a.toOuterMeasure E).toReal - 2 * η₁) / (1 + 2 * η₂ / p_a) ≤
          (F.toOuterMeasure (E ∩ Estar)).toReal / B := by
        rw [div_le_div_iff₀ hpos_d hB_pos]
        have h1' := mul_le_mul_of_nonneg_right hnum_ge hpos_d.le
        have h2' := mul_le_mul_of_nonneg_left hden_le (sub_pos.mpr hFE).le
        calc
          ((F_a.toOuterMeasure E).toReal - 2 * η₁) * B
              ≤ ((F_a.toOuterMeasure E).toReal - 2 * η₁) * (p_a * (1 + 2 * η₂ / p_a)) := h2'
          _ = p_a * ((F_a.toOuterMeasure E).toReal - 2 * η₁) * (1 + 2 * η₂ / p_a) := by ring
          _ ≤ (F.toOuterMeasure (E ∩ Estar)).toReal * (1 + 2 * η₂ / p_a) := h1'
      have hfrac : (F_a.toOuterMeasure E).toReal -
          ((F_a.toOuterMeasure E).toReal - 2 * η₁) / (1 + 2 * η₂ / p_a) ≤
          2 * η₁ + 2 * η₂ / p_a := by
        have hsub_le : (F_a.toOuterMeasure E).toReal - (2 * η₁ + 2 * η₂ / p_a) ≤
            ((F_a.toOuterMeasure E).toReal - 2 * η₁) / (1 + 2 * η₂ / p_a) := by
          rw [le_div_iff₀ hpos_d]
          have hr_nn : 0 ≤ 2 * η₂ / p_a := by positivity
          nlinarith only [hF_E_le1, hr_nn, hη₁_pos]
        linarith only [hsub_le]
      linarith only [hstep, hfrac]
  linarith only [hdiff_le, hη₁_ε, hη₂_ε, hε0]

private lemma dist_condPMF_condPMF_le {n : ℕ} (F D : PMF (BitString n))
    (Estar : Set (BitString n)) {B B' Cpow ε : ℝ}
    (hB_eq : B = (F.toOuterMeasure Estar).toReal)
    (hB'_eq : B' = (D.toOuterMeasure Estar).toReal)
    (hB_pos : 0 < B) (hB'_pos : 0 < B') (hCpow_pos : 0 < Cpow) (hε0 : 0 < ε)
    (hdist_FD : dist F D ≤ ε) (hB'_lb : 1 / (4 * Cpow) ≤ B') :
    dist (condPMF F Estar (hB_eq ▸ hB_pos)) (condPMF D Estar (hB'_eq ▸ hB'_pos)) ≤
      8 * Cpow * ε := by
  classical
  let G_a := condPMF F Estar (hB_eq ▸ hB_pos)
  let D_a := condPMF D Estar (hB'_eq ▸ hB'_pos)
  rw [dist_eq_toOuterMeasure_sub_lt]
  let E : Set (BitString n) := {x | D_a x < G_a x}
  rw [condPMF_toOuterMeasure_toReal F Estar E (hB_eq ▸ hB_pos),
    condPMF_toOuterMeasure_toReal D Estar E (hB'_eq ▸ hB'_pos), ← hB_eq, ← hB'_eq]
  set AE : ℝ := (F.toOuterMeasure (E ∩ Estar)).toReal
  set AE' : ℝ := (D.toOuterMeasure (E ∩ Estar)).toReal
  have hAA' : |AE - AE'| ≤ ε := (abs_toOuterMeasure_sub_le_dist F D (E ∩ Estar)).trans hdist_FD
  have hBB' : |B - B'| ≤ ε := by
    rw [hB_eq, hB'_eq]; exact (abs_toOuterMeasure_sub_le_dist F D Estar).trans hdist_FD
  have hAE_le_B : AE ≤ B := by
    rw [hB_eq]; exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (F.toOuterMeasure.mono Set.inter_subset_right)
  have hAE_nn : 0 ≤ AE := ENNReal.toReal_nonneg
  have hdiff : AE / B - AE' / B' ≤ 2 * ε / B' := by
    rw [div_sub_div _ _ hB_pos.ne' hB'_pos.ne', div_le_div_iff₀ (mul_pos hB_pos hB'_pos) hB'_pos]
    have h1 : AE * B' - B * AE' = (AE - AE') * B + AE * (B' - B) := by ring
    have h2 : (AE - AE') * B ≤ ε * B := mul_le_mul_of_nonneg_right (abs_le.mp hAA').2 hB_pos.le
    have h3 : AE * (B' - B) ≤ B * ε := by
      have h3' : AE * (B' - B) ≤ AE * ε :=
        mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hBB').1]) hAE_nn
      exact h3'.trans (mul_le_mul_of_nonneg_right hAE_le_B hε0.le)
    have hnum : AE * B' - B * AE' ≤ 2 * ε * B := by linarith only [h1, h2, h3]
    nlinarith only [hnum, hB'_pos]
  have h8pa : 2 * ε / B' ≤ 8 * Cpow * ε := by
    have h1 : 2 * ε / B' ≤ 2 * ε / (1 / (4 * Cpow)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB'_lb
    refine h1.trans (le_of_eq ?_)
    field_simp [hCpow_pos.ne']; ring
  linarith only [hdiff, h8pa]

/-- Claim 3.14 (`clm:gamma_restricted_TVD`, `char.tex:976-978`, `app.tex:280-404`):
when `f` is `d`-local (`d ≥ 1`), `dist (outputDist f) D ≤ ε` for symmetric `D`,
`S = highDegInputs f A` (`A ≥ 2^(100 d)`), and every restriction `f_ρ` (`ρ : S → Bool`) is `k`-wise
`(a_ρ / 2^d)`-biased outside `T_ρ` (`|T_ρ| ≤ B_T`, `k ≥ 4` even), every non-empty bias slice `F_a`
is within `O_d(ε)` in total variation distance of `D` conditioned on `weightBandEvent n d a` (for
`ε` sufficiently small in terms of `d` with `2^|S| * ε` small, and `n` sufficiently large in terms
of `d, k, B_T, |S|, ε`). -/
theorem clm_gamma_restricted_TVD (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C_tvd ε₀ : ℝ), 0 < C_tvd ∧ 0 < ε₀ ∧
    ∀ (k B_T M_S : ℕ), 4 ≤ k → Even k →
    ∀ {ε : ℝ}, 0 < ε → (2 : ℝ) ^ M_S * ε < ε₀ →
    ∃ N₁ : ℕ,
    ∀ {m n : ℕ}, N₁ ≤ n →
    ∀ {A : ℝ}, (2 : ℝ) ^ (100 * d) ≤ A →
    ∀ {f : BitString m → BitString n}, IsLocal d f →
      (highDegInputs f A).card ≤ M_S →
    ∀ {D : PMF (BitString n)}, IsSymmetric D → dist (outputDist f) D ≤ ε →
    ∀ (a_ρ : (highDegInputs f A → Bool) → Fin (2 ^ d + 1))
      (T_ρ : (highDegInputs f A → Bool) → Finset (Fin n)),
      (∀ ρ, (T_ρ ρ).card ≤ B_T) →
      (∀ ρ, IsKWiseBiased (outputDist (restrictFuncSub f (highDegInputs f A) ρ)) (T_ρ ρ) k
        ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) (by positivity)
        ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.lt_succ_iff.mp (a_ρ ρ).isLt))) →
    ∀ (a : Fin (2 ^ d + 1))
      (hne : (Finset.univ.filter fun ρ : highDegInputs f A → Bool => a_ρ ρ = a).Nonempty),
      ∃ hDpos : 0 < (D.toOuterMeasure (weightBandEvent n d a)).toReal,
        dist
          ((uniformOfFinset (Finset.univ.filter fun ρ => a_ρ ρ = a) hne).bind fun ρ =>
            outputDist (restrictFuncSub f (highDegInputs f A) ρ))
          (condPMF D (weightBandEvent n d a) hDpos) ≤ C_tvd * ε := by
  let S0_cap : ℕ := d * 2 ^ (100 * d)
  let C_dyad : ℝ := (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ S0_cap * dyadicWeightEpsConst
  let C_tvd : ℝ := 9 * (2 : ℝ) ^ S0_cap
  let ε₀ : ℝ := 1 / (64 * (C_dyad + 1) * (2 : ℝ) ^ S0_cap)
  have hdyad_pos : (0 : ℝ) < dyadicWeightEpsConst :=
    lt_of_lt_of_le (by norm_num) dyadicWeightEpsConst_ge
  have hCdyad_pos : 0 < C_dyad := by
    simp only [C_dyad]; positivity
  refine ⟨C_tvd, ε₀, by positivity, by positivity, ?_⟩
  intro k B_T M_S hk4 hkeven ε hε0 hε_small
  -- Threshold `N₁` large enough for all `k`-wise tails and `dyadic_weight_after_cond`.
  let N_dyad : ℕ := 2 ^ (40000 * d ^ 2)
  let N_exp : ℕ := Nat.ceil ((Real.log (1 / ε)) ^ 2) + 2 ^ 10
  let N_band : ℕ := max (Nat.ceil ((2 * (B_T : ℝ) + 4) ^ 3) + 2)
    (max (Nat.ceil ((2 : ℝ) ^ (3 * d + 6)) + 2)
      (Nat.ceil (((2 : ℝ) ^ (d + 2) * ((B_T : ℝ) + 1)) * 2) + 2))
  let N_t1 : ℕ := Nat.ceil (((4 * (k : ℝ)) / (min (1 / 4) (ε / 16)) ^ (2 / (k : ℝ))) ^ 3) + 2
  let N_t2 : ℕ := Nat.ceil ((2 : ℝ) ^ (2 * d + 4) * (k : ℝ) /
    (min (1 / 4) (ε / (16 * (2 : ℝ) ^ M_S))) ^ (2 / (k : ℝ))) + 2
  let N₁ : ℕ := max (max N_dyad N_exp) (max N_band (max N_t1 N_t2))
  refine ⟨N₁, ?_⟩
  intro m n hnN₁ A hA f hf hScard D hDsym hdist_FD a_ρ T_ρ hT_card hD_ρ a hne
  classical
  have hn_dyad : N_dyad ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN₁
  have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN₁
  have hn_band : N_band ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN₁
  have hn_t1 : N_t1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hnN₁)
  have hn_t2 : N_t2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hnN₁)
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn_dyad
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let S := highDegInputs f A
  let S₀ := highDegInputs f ((2 : ℝ) ^ (100 * d))
  have hS₀_sub_S : S₀ ⊆ S := by
    intro j hj
    simp only [S₀, S, mem_highDegInputs_iff] at hj ⊢
    exact (div_le_div_of_nonneg_left hn_pos.le (by positivity) hA).trans hj
  have hS₀_card : S₀.card ≤ S0_cap := by
    have h1 := card_highDegInputs_le hn1 hf (show (0 : ℝ) < (2 : ℝ) ^ (100 * d) by positivity)
    exact_mod_cast (by simpa [S0_cap] using h1 : (S₀.card : ℝ) ≤ (S0_cap : ℝ))
  -- Exponential decay `e^(-n^0.9) ≤ ε`.
  have hexp_le_ε : Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ ε := by
    have hn_ge2 : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
      have : 2 ^ 10 ≤ N_exp := le_add_left le_rfl
      exact_mod_cast (show 2 ^ 10 ≤ n by omega)
    have hlog_sq : (Real.log (1 / ε)) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil ((Real.log (1 / ε)) ^ 2) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hpow_ge_sqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog_le : Real.log (1 / ε) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : Real.log (1 / ε) ≤ Real.sqrt (n : ℝ) := by
        rcases le_or_gt (Real.log (1 / ε)) 0 with hl | hl
        · exact hl.trans (Real.sqrt_nonneg _)
        · rw [Real.le_sqrt hl.le hn_pos.le]; exact hlog_sq
      exact h1.trans hpow_ge_sqrt
    have hexp_ge : 1 / ε ≤ Real.exp ((n : ℝ) ^ (9 / 10 : ℝ)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 1 / ε by positivity)]
      exact Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by positivity) hexp_ge).trans (by simp)
  -- `ε < ε₀` and `2 ^ S.card * ε < ε₀`.
  have h2S_ε : (2 : ℝ) ^ S.card * ε < ε₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hScard) hε0.le).trans_lt hε_small
  have hε_lt_ε₀ : ε < ε₀ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
    nlinarith only [h1, h2S_ε, hε0]
  -- Tail bounds for every `ρ : S → Bool`:
  -- (1) On `a_ρ ρ = a`: `Pr_{f_ρ}[¬ weightBandEvent n d a] ≤ min (1/4) (ε / 16)`.
  -- (2) On `a_ρ ρ ≠ a`: `Pr_{f_ρ}[weightBandEvent n d a] ≤ min (1/4) (ε / (16 * 2^M_S))`.
  let η₁ : ℝ := min (1 / 4) (ε / 16)
  let η₂_base : ℝ := min (1 / 4) (ε / (16 * (2 : ℝ) ^ M_S))
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₂_pos : 0 < η₂_base := lt_min (by norm_num) (by positivity)
  have htail_same : ∀ ρ : S → Bool,
      ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure
        (weightBandEvent n d (a_ρ ρ))ᶜ).toReal ≤ 2 * η₁ := by
    intro ρ
    have hn_r : (2 * (B_T : ℝ) + 4) ^ 3 ≤ (n : ℝ) := by
      have hceil_le : Nat.ceil ((2 * (B_T : ℝ) + 4) ^ 3) ≤ n :=
        le_trans (le_trans (Nat.le_add_right _ 2) (le_max_left _ _)) hn_band
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    have hBT_half : ((T_ρ ρ).card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / 2 := by
      have h1 : (2 * (B_T : ℝ) + 4) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hn_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
        norm_num at this; exact this
      have h2 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      have hTr : ((T_ρ ρ).card : ℝ) ≤ (B_T : ℝ) := by exact_mod_cast hT_card ρ
      linarith only [h1, h2, hTr]
    have hlt : ((T_ρ ρ).card : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      linarith only [hBT_half, hpos]
    have hsub : (weightBandEvent n d (a_ρ ρ))ᶜ ⊆
        {x : BitString n | (n : ℝ) ^ (2 / 3 : ℝ) ≤
          |(weight x : ℝ) - ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)|} := by
      intro x hx
      simp only [Set.mem_compl_iff, weightBandEvent, Set.mem_ofPred_eq, not_le] at hx ⊢
      exact hx.le
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((outputDist _).toOuterMeasure.mono hsub)).trans ?_
    have hkt := kwise_weight_tail_of_isKWiseBiased hk4 hkeven (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (a_ρ ρ).isLt))
      (hD_ρ ρ) hlt
    refine hkt.trans ?_
    have hdiff : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) - ((T_ρ ρ).card : ℝ) := by
      linarith only [hBT_half]
    have hfrac : (n : ℝ) * (k : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) - ((T_ρ ρ).card : ℝ)) ^ 2 ≤
        (4 * (k : ℝ)) / (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hsq : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) / 4 := by
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2,
          ← Real.rpow_mul hn_pos.le]; norm_num
      have hden : (n : ℝ) ^ (4 / 3 : ℝ) / 4 ≤ ((n : ℝ) ^ (2 / 3 : ℝ) - ((T_ρ ρ).card : ℝ)) ^ 2 := by
        rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hdiff 2
      calc
        (n : ℝ) * (k : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) - ((T_ρ ρ).card : ℝ)) ^ 2
            ≤ (n : ℝ) * (k : ℝ) / ((n : ℝ) ^ (4 / 3 : ℝ) / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 4 * (k : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by
              have hsplit : (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
                rw [show (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) =
                  (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) by rw [Real.rpow_one],
                  ← Real.rpow_add hn_pos]
                norm_num
              rw [hsplit]
              field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)).ne']
    have hnt1 : ((4 * (k : ℝ)) / η₁ ^ (2 / (k : ℝ))) ^ 3 ≤ (n : ℝ) := by
      have hceil_le : Nat.ceil (((4 * (k : ℝ)) / η₁ ^ (2 / (k : ℝ))) ^ 3) ≤ n :=
        le_trans (Nat.le_add_right _ 2) hn_t1
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    have hcube : (4 * (k : ℝ)) / η₁ ^ (2 / (k : ℝ)) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hnt1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      norm_num at this; exact this
    have hbase : 4 * (k : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) ≤ η₁ ^ (2 / (k : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity)).mp hcube
      linarith only [h1]
    have hpow : ((n : ℝ) * (k : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) - ((T_ρ ρ).card : ℝ)) ^ 2) ^ (k / 2) ≤
        η₁ := by
      have h1 := pow_le_pow_left₀ (by positivity) (hfrac.trans hbase) (k / 2)
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη₁_pos.le]
      rcases hkeven with ⟨r, hr⟩
      have hk2 : (k / 2 : ℕ) = r := by omega
      have hcast : (2 / (k : ℝ)) * ((k / 2 : ℕ) : ℝ) = 1 := by
        rw [hk2, hr]; push_cast
        have hr1 : 1 ≤ r := by omega
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr_ne]; ring
      rw [hcast, Real.rpow_one]
    nlinarith only [hpow, hη₁_pos]
  have htail_diff : ∀ (ρ : S → Bool) (b : Fin (2 ^ d + 1)), a_ρ ρ ≠ b →
      ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure (weightBandEvent n d b)).toReal ≤
        2 * η₂_base := by
    intro ρ b hne_ab
    have hgap : (1 : ℝ) / (2 : ℝ) ^ d ≤
        |(a_ρ ρ : ℝ) / (2 : ℝ) ^ d - (b : ℝ) / (2 : ℝ) ^ d| := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hne_nat : (a_ρ ρ : ℕ) ≠ (b : ℕ) := fun h => hne_ab (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have h1 : ((a_ρ ρ : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        exact (neg_le_abs _).trans' (by linarith only [h1])
      · have h1 : (b : ℝ) + 1 ≤ ((a_ρ ρ : ℕ) : ℝ) := by exact_mod_cast hgt
        exact (le_abs_self _).trans' (by linarith only [h1])
    have hn23_le : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (d + 1) := by
      have hn_ge : (2 : ℝ) ^ (3 * d + 6) ≤ (n : ℝ) := by
        have hceil_le : Nat.ceil ((2 : ℝ) ^ (3 * d + 6)) ≤ n :=
          le_trans (le_trans (Nat.le_add_right _ 2) (le_trans (le_max_left _ _) (le_max_right _ _)))
            hn_band
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hcube : (2 : ℝ) ^ (d + 2) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
        have hexp : ((3 * d + 6 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast] at this; exact this
      have hmul := mul_le_mul_of_nonneg_right hcube (by positivity : (0 : ℝ) ≤
        (n : ℝ) ^ (2 / 3 : ℝ))
      rw [← Real.rpow_add hn_pos] at hmul
      norm_num at hmul
      have h2d : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hmul, h2d, show (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) by positivity]
    have hsub : weightBandEvent n d b ⊆
        {x : BitString n | (n : ℝ) / (2 : ℝ) ^ (d + 1) ≤
          |(weight x : ℝ) - ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)|} := by
      intro x hx
      simp only [weightBandEvent, Set.mem_ofPred_eq] at hx ⊢
      have h1 : (n : ℝ) / (2 : ℝ) ^ d ≤
          |((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ) - ((b : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| := by
        rw [← sub_mul, abs_mul, abs_of_pos hn_pos]
        have hmul := mul_le_mul_of_nonneg_right hgap hn_pos.le
        rwa [one_div_mul_eq_div] at hmul
      have htri := abs_sub_le (((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)) (weight x : ℝ)
        (((b : ℝ) / (2 : ℝ) ^ d) * (n : ℝ))
      rw [abs_sub_comm (((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)) (weight x : ℝ)] at htri
      have hhalf : (n : ℝ) / (2 : ℝ) ^ d = 2 * ((n : ℝ) / (2 : ℝ) ^ (d + 1)) := by
        rw [pow_succ]; ring
      linarith only [hx, hn23_le, h1, htri, hhalf]
    have hBT_le : ((T_ρ ρ).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (d + 2) := by
      have hn_ge : (2 : ℝ) ^ (d + 2) * ((B_T : ℝ) + 1) * 2 ≤ (n : ℝ) := by
        have hceil_le : Nat.ceil (((2 : ℝ) ^ (d + 2) * ((B_T : ℝ) + 1)) * 2) ≤ n :=
          le_trans (le_trans (Nat.le_add_right _ 2)
            (le_trans (le_max_right _ _) (le_max_right _ _)))
            hn_band
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hTr : ((T_ρ ρ).card : ℝ) ≤ (B_T : ℝ) := by exact_mod_cast hT_card ρ
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hn_ge, hTr, show (0 : ℝ) ≤ (2 : ℝ) ^ (d + 2) by positivity]
    have hlt : ((T_ρ ρ).card : ℝ) < (n : ℝ) / (2 : ℝ) ^ (d + 1) := by
      have h2 : (n : ℝ) / (2 : ℝ) ^ (d + 1) = 2 * ((n : ℝ) / (2 : ℝ) ^ (d + 2)) := by
        rw [pow_succ]; ring
      have hpos : 0 < (n : ℝ) / (2 : ℝ) ^ (d + 2) := by positivity
      linarith only [hBT_le, h2, hpos]
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((outputDist _).toOuterMeasure.mono hsub)).trans ?_
    have hkt := kwise_weight_tail_of_isKWiseBiased hk4 hkeven (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (a_ρ ρ).isLt))
      (hD_ρ ρ) hlt
    refine hkt.trans ?_
    have hdiff : (n : ℝ) / (2 : ℝ) ^ (d + 2) ≤
        (n : ℝ) / (2 : ℝ) ^ (d + 1) - ((T_ρ ρ).card : ℝ) := by
      have h2 : (n : ℝ) / (2 : ℝ) ^ (d + 1) = 2 * ((n : ℝ) / (2 : ℝ) ^ (d + 2)) := by
        rw [pow_succ]; ring
      linarith only [hBT_le, h2]
    have hfrac : (n : ℝ) * (k : ℝ) / ((n : ℝ) / (2 : ℝ) ^ (d + 1) - ((T_ρ ρ).card : ℝ)) ^ 2 ≤
        (2 : ℝ) ^ (2 * d + 4) * (k : ℝ) / (n : ℝ) := by
      have hden : ((n : ℝ) / (2 : ℝ) ^ (d + 2)) ^ 2 ≤
          ((n : ℝ) / (2 : ℝ) ^ (d + 1) - ((T_ρ ρ).card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      calc
        (n : ℝ) * (k : ℝ) / ((n : ℝ) / (2 : ℝ) ^ (d + 1) - ((T_ρ ρ).card : ℝ)) ^ 2
            ≤ (n : ℝ) * (k : ℝ) / ((n : ℝ) / (2 : ℝ) ^ (d + 2)) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (2 : ℝ) ^ (2 * d + 4) * (k : ℝ) / (n : ℝ) := by
              rw [div_pow, ← pow_mul, show (d + 2) * 2 = 2 * d + 4 by ring]
              field_simp [hn_pos.ne']
    have hnt2 : (2 : ℝ) ^ (2 * d + 4) * (k : ℝ) / η₂_base ^ (2 / (k : ℝ)) ≤ (n : ℝ) := by
      have hceil_le : Nat.ceil ((2 : ℝ) ^ (2 * d + 4) * (k : ℝ) / η₂_base ^ (2 / (k : ℝ))) ≤ n :=
        le_trans (Nat.le_add_right _ 2) hn_t2
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    have hbase : (2 : ℝ) ^ (2 * d + 4) * (k : ℝ) / (n : ℝ) ≤ η₂_base ^ (2 / (k : ℝ)) := by
      rw [div_le_iff₀ hn_pos]
      have h1 := (div_le_iff₀ (by positivity)).mp hnt2
      linarith only [h1]
    have hpow : ((n : ℝ) * (k : ℝ) / ((n : ℝ) / (2 : ℝ) ^ (d + 1) - ((T_ρ ρ).card : ℝ)) ^ 2) ^
        (k / 2) ≤ η₂_base := by
      have h1 := pow_le_pow_left₀ (by positivity) (hfrac.trans hbase) (k / 2)
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη₂_pos.le]
      rcases hkeven with ⟨r, hr⟩
      have hk2 : (k / 2 : ℕ) = r := by omega
      have hcast : (2 / (k : ℝ)) * ((k / 2 : ℕ) : ℝ) = 1 := by
        rw [hk2, hr]; push_cast
        have hr1 : 1 ≤ r := by omega
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr_ne]; ring
      rw [hcast, Real.rpow_one]
    nlinarith only [hpow, hη₂_pos]
  -- Key structural step: `a_ρ ρ` depends only on `ρ|_{S₀}`, giving `p_a ≥ 2 ^ (-S0_cap) = Ω_d(1)`!
  have hε_dyad : 4 * dyadicWeightEpsConst * (2 : ℝ) ^ (d * Nat.ceil ((2 : ℝ) ^ (100 * d))) *
      (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) < 1 := by
    have hceil_eq : Nat.ceil ((2 : ℝ) ^ (100 * d)) = 2 ^ (100 * d) := by
      exact_mod_cast Nat.ceil_natCast (2 ^ (100 * d))
    rw [hceil_eq]
    have hC1 : (2 : ℝ) ^ S0_cap * dyadicWeightEpsConst ≤ C_dyad := by
      simp only [C_dyad, S0_cap]
      have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (20 * d) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * d) by positivity]
      have := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (d * 2 ^ (100 * d)) * dyadicWeightEpsConst by positivity)
      simpa [mul_assoc] using this
    have hsum : ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ 2 * ε := by linarith only [hexp_le_ε]
    have hε_bd : 8 * C_dyad * ε < 1 := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S0_cap := one_le_pow₀ (by norm_num)
      have h1 : 8 * C_dyad * ε < 8 * C_dyad * ε₀ := mul_lt_mul_of_pos_left hε_lt_ε₀ (by positivity)
      refine h1.trans_le ?_
      simp only [ε₀]
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith only [h2ge1, hCdyad_pos]
    have hrew : 4 * dyadicWeightEpsConst * (2 : ℝ) ^ (d * 2 ^ (100 * d)) =
        4 * ((2 : ℝ) ^ S0_cap * dyadicWeightEpsConst) := by simp only [S0_cap]; ring
    rw [hrew]
    have hprod : 4 * ((2 : ℝ) ^ S0_cap * dyadicWeightEpsConst) *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤ 4 * C_dyad * (2 * ε) :=
      mul_le_mul (by linarith only [hC1]) hsum (by positivity) (by positivity)
    linarith only [hprod, hε_bd]
  have hdyad_all : ∀ σ : S₀ → Bool, ∃ b : Fin (2 ^ d + 1),
      ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (b : ℝ) / (2 : ℝ) ^ d|}).toReal ≤
      C_dyad * (2 * ε) := fun σ => by
    obtain ⟨b, hb⟩ := dyadic_weight_after_cond hd le_rfl hf hDsym hdist_FD hn_dyad hε_dyad σ
    refine ⟨b, hb.trans ?_⟩
    have h2S₀ : (2 : ℝ) ^ (highDegInputs f ((2 : ℝ) ^ (100 * d))).card ≤ (2 : ℝ) ^ S0_cap :=
      pow_le_pow_right₀ (by norm_num) hS₀_card
    have h1 : (1 + (2 : ℝ) ^ (20 * d)) *
        (2 : ℝ) ^ (highDegInputs f ((2 : ℝ) ^ (100 * d))).card * dyadicWeightEpsConst ≤ C_dyad := by
      simp only [C_dyad]; gcongr
    have h2 : ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ 2 * ε := by linarith only [hexp_le_ε]
    exact mul_le_mul h1 h2 (by positivity) hCdyad_pos.le
  choose b_σ hb_σ using hdyad_all
  have ha_eq_b : ∀ ρ : S → Bool, a_ρ ρ = b_σ (fun j => ρ ⟨j.1, hS₀_sub_S j.2⟩) := by
    intro ρ
    by_contra hne_ab
    let σ : S₀ → Bool := fun j => ρ ⟨j.1, hS₀_sub_S j.2⟩
    have hupper : ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (b_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal < 1 / 2 := by
      have hdom := toOuterMeasure_restrictFuncSub_le_of_subset f hS₀_sub_S ρ
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (b_σ σ : ℝ) / (2 : ℝ) ^ d|}
      have h1 := hdom.trans (mul_le_mul_of_nonneg_left (hb_σ σ) (by positivity))
      refine h1.trans_lt ?_
      have h2 : (2 : ℝ) ^ S.card * (C_dyad * (2 * ε)) = 2 * C_dyad * ((2 : ℝ) ^ S.card * ε) := by
        ring
      rw [h2]
      have h3 : 2 * C_dyad * ((2 : ℝ) ^ S.card * ε) < 2 * C_dyad * ε₀ :=
        mul_lt_mul_of_pos_left h2S_ε (by positivity)
      refine h3.trans_le ?_
      simp only [ε₀]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S0_cap := one_le_pow₀ (by norm_num)
      nlinarith only [h2ge1, hCdyad_pos]
    -- On the other hand, `weightBandEvent n d (a_ρ ρ)` has probability `≥ 1 - 2 * η₁ ≥ 1/2`
    -- and is contained in `{y | n^(-1/(800 d)) ≤ |weight y / n - b_σ σ / 2^d|}`!
    have hincl : weightBandEvent n d (a_ρ ρ) ⊆
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (b_σ σ : ℝ) / (2 : ℝ) ^ d|} := by
      intro y hy
      simp only [weightBandEvent, Set.mem_ofPred_eq] at hy ⊢
      have hgap : (1 : ℝ) / (2 : ℝ) ^ d ≤
          |(a_ρ ρ : ℝ) / (2 : ℝ) ^ d - (b_σ σ : ℝ) / (2 : ℝ) ^ d| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hne_nat : (a_ρ ρ : ℕ) ≠ (b_σ σ : ℕ) := fun h => hne_ab (Fin.ext h)
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have h1 : ((a_ρ ρ : ℕ) : ℝ) + 1 ≤ (b_σ σ : ℝ) := by exact_mod_cast hlt
          exact (neg_le_abs _).trans' (by linarith only [h1])
        · have h1 : (b_σ σ : ℝ) + 1 ≤ ((a_ρ ρ : ℕ) : ℝ) := by exact_mod_cast hgt
          exact (le_abs_self _).trans' (by linarith only [h1])
      have hy_div : |(weight y : ℝ) / (n : ℝ) - (a_ρ ρ : ℝ) / (2 : ℝ) ^ d| ≤
          (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have h1 : |(weight y : ℝ) / (n : ℝ) - (a_ρ ρ : ℝ) / (2 : ℝ) ^ d| =
            |(weight y : ℝ) - ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| / (n : ℝ) := by
          rw [show |(weight y : ℝ) - ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| / (n : ℝ) =
              |(weight y : ℝ) - ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| / |(n : ℝ)| by
                rw [abs_of_pos hn_pos],
            ← abs_div, sub_div, mul_div_cancel_right₀ _ hn_pos.ne']
        rw [h1]
        calc
          _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hy hn_pos.le
          _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
                rw [show (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) =
                  (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
                  ← Real.rpow_sub hn_pos]
                norm_num
      have hn_small1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (2 : ℝ) ^ (d + 2) := by
        have hn_ge : (2 : ℝ) ^ (3 * d + 6) ≤ (n : ℝ) := by
          have hceil_le : Nat.ceil ((2 : ℝ) ^ (3 * d + 6)) ≤ n :=
            le_trans (le_trans (Nat.le_add_right _ 2)
              (le_trans (le_max_left _ _) (le_max_right _ _)))
              hn_band
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
        have h1 := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
        have hexp : ((3 * d + 6 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast] at h1
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) h1
      have hn_small2 : ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤ 1 / (2 : ℝ) ^ (d + 2) := by
        have h1 : (2 : ℝ) ^ (40000 * d ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn_dyad
        have h2 := Real.rpow_le_rpow (by positivity) h1
          (show (0 : ℝ) ≤ 1 / (800 * (d : ℝ)) by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
        have hexp : ((40000 * d ^ 2 : ℕ) : ℝ) * (1 / (800 * (d : ℝ))) = (50 * d : ℕ) := by
          push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
        rw [hexp, Real.rpow_natCast] at h2
        have hpow_ge : (2 : ℝ) ^ (d + 2) ≤ (2 : ℝ) ^ (50 * d) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (hpow_ge.trans h2)
      have htri := abs_sub_le ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) ((weight y : ℝ) / (n : ℝ))
        ((b_σ σ : ℝ) / (2 : ℝ) ^ d)
      rw [abs_sub_comm ((a_ρ ρ : ℝ) / (2 : ℝ) ^ d) ((weight y : ℝ) / (n : ℝ))] at htri
      have h2d : (1 : ℝ) / (2 : ℝ) ^ d = 4 * (1 / (2 : ℝ) ^ (d + 2)) := by
        rw [pow_add]; ring
      have h2pos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (d + 2) := by positivity
      linarith only [hgap, hy_div, hn_small1, hn_small2, htri, h2d, h2pos]
    have hlower : 1 / 2 ≤ ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure
        (weightBandEvent n d (a_ρ ρ))).toReal := by
      have hc := toOuterMeasure_toReal_add_compl (outputDist (restrictFuncSub f S ρ))
        (weightBandEvent n d (a_ρ ρ))
      have hη1_le : η₁ ≤ 1 / 4 := min_le_left _ _
      linarith only [hc, hη1_le, htail_same ρ]
    have hmono : ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure
          (weightBandEvent n d (a_ρ ρ))).toReal ≤
        ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure
          {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
            |(weight y : ℝ) / (n : ℝ) - (b_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure.mono hincl)
    exact lt_irrefl (1 / 2 : ℝ) (hlower.trans_lt (hmono.trans_lt hupper))
  -- Deduce `p_a ≥ 1 / 2 ^ S0_cap`!
  let slice : Finset (S → Bool) := Finset.univ.filter fun ρ : S → Bool => a_ρ ρ = a
  let p_a : ℝ := (slice.card : ℝ) / (2 : ℝ) ^ S.card
  have hpa_lb : 1 / (2 : ℝ) ^ S0_cap ≤ p_a := by
    obtain ⟨ρ₀, hρ₀⟩ := hne
    have hρ₀_eq : a_ρ ρ₀ = a := (Finset.mem_filter.mp hρ₀).2
    let extSet : Finset (S → Bool) :=
      Finset.univ.filter fun ρ : S →
        Bool => ∀ j : S₀, ρ ⟨j.1, hS₀_sub_S j.2⟩ = ρ₀ ⟨j.1, hS₀_sub_S j.2⟩
    have hext_sub : extSet ⊆ slice := by
      intro ρ hρ
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
      have hagree : (fun j : S₀ => ρ ⟨j.1, hS₀_sub_S j.2⟩) =
        (fun j : S₀ => ρ₀ ⟨j.1, hS₀_sub_S j.2⟩) :=
        funext (Finset.mem_filter.mp hρ).2
      rw [ha_eq_b ρ, hagree, ← ha_eq_b ρ₀, hρ₀_eq]
    have hext_card : extSet.card = 2 ^ (S.card - S₀.card) := by
      let rem : Finset (Fin m) := S \ S₀
      have hbij : extSet.card = Fintype.card (rem → Bool) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun ρ _ j => ρ ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ρ₁ hρ₁ ρ₂ hρ₂ hEq
          have ha1 := (Finset.mem_filter.mp hρ₁).2
          have ha2 := (Finset.mem_filter.mp hρ₂).2
          ext ⟨j, hjS⟩
          by_cases hj₀ : j ∈ S₀
          · rw [ha1 ⟨j, hj₀⟩, ha2 ⟨j, hj₀⟩]
          · exact congrFun hEq ⟨j, Finset.mem_sdiff.mpr ⟨hjS, hj₀⟩⟩
        · intro g _
          refine ⟨fun ⟨j, hjS⟩ => if hj₀ : j ∈ S₀ then ρ₀ ⟨j, hjS⟩ else g ⟨j,
            Finset.mem_sdiff.mpr ⟨hjS, hj₀⟩⟩,
            ?_, ?_⟩
          · simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j; simp [j.2]
          · ext ⟨j, hj⟩
            have hj₀ : j ∉ S₀ := (Finset.mem_sdiff.mp hj).2
            simp [hj₀]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hS₀_sub_S]
    have hcard_le : 2 ^ (S.card - S₀.card) ≤ slice.card := hext_card ▸ Finset.card_le_card hext_sub
    have hS₀_le_S : S₀.card ≤ S.card := Finset.card_le_card hS₀_sub_S
    have hpow_mul : (2 : ℝ) ^ S.card = (2 : ℝ) ^ S₀.card * (2 : ℝ) ^ (S.card - S₀.card) := by
      rw [← pow_add, Nat.add_sub_of_le hS₀_le_S]
    calc
      1 / (2 : ℝ) ^ S0_cap ≤ 1 / (2 : ℝ) ^ S₀.card :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hS₀_card)
      _ = (2 : ℝ) ^ (S.card - S₀.card) / (2 : ℝ) ^ S.card := by
            rw [hpow_mul]; field_simp [show (2 : ℝ) ^ S₀.card ≠ 0 by positivity,
              show (2 : ℝ) ^ (S.card - S₀.card) ≠ 0 by positivity]
      _ ≤ (slice.card : ℝ) / (2 : ℝ) ^ S.card := by
            gcongr; exact_mod_cast hcard_le
  -- Now compare `F_a`, `G_a = condPMF (outputDist f) E*`, and `D_a = condPMF D E*`!
  let Estar : Set (BitString n) := weightBandEvent n d a
  let F_a : PMF (BitString n) :=
    (uniformOfFinset slice hne).bind fun ρ => outputDist (restrictFuncSub f S ρ)
  have hF_Estar_ge : 1 - 2 * η₁ ≤ (F_a.toOuterMeasure Estar).toReal := by
    rw [show F_a = (uniformOfFinset slice hne).bind _ from rfl, toOuterMeasure_bind_toReal]
    have hterm : ∀ ρ : S → Bool, (uniformOfFinset slice hne ρ).toReal * (1 - 2 * η₁) ≤
        (uniformOfFinset slice hne ρ).toReal *
          ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Estar).toReal := fun ρ => by
      by_cases hρ : ρ ∈ slice
      · have hρ_eq : a_ρ ρ = a := (Finset.mem_filter.mp hρ).2
        have hc := toOuterMeasure_toReal_add_compl (outputDist (restrictFuncSub f S ρ)) Estar
        have h1 : 1 - 2 * η₁ ≤
          ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Estar).toReal := by
          have ht := htail_same ρ
          rw [hρ_eq] at ht
          linarith
        exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      · simp [uniformOfFinset_apply, hρ]
    calc
      1 - 2 * η₁ = ∑ ρ : S → Bool, (uniformOfFinset slice hne ρ).toReal * (1 - 2 * η₁) := by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ρ _ => hterm ρ
  -- Express `Pr_f[A]` via `slice` + `sliceᶜ`!
  have hf_split : ∀ E : Set (BitString n),
      ((outputDist f).toOuterMeasure E).toReal =
        p_a * (F_a.toOuterMeasure E).toReal +
        (∑ ρ ∈ sliceᶜ, ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure E).toReal) /
          (2 : ℝ) ^ S.card := fun E => by
    rw [outputDist_eq_bind_restrictFuncSub f S, toOuterMeasure_bind_toReal,
      ← Finset.sum_add_sum_compl slice]
    have hu : ∀ ρ : S → Bool, (uniformOfFintype (S → Bool) ρ).toReal = ((2 : ℝ) ^ S.card)⁻¹ :=
      fun ρ => by simp [uniformOfFintype_apply, Fintype.card_bool]
    simp_rw [hu, ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    rw [show F_a = (uniformOfFinset slice hne).bind _ from rfl, toOuterMeasure_bind_toReal]
    have hfilt : ∑ ρ : S → Bool, (uniformOfFinset slice hne ρ).toReal *
          ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure E).toReal =
        (∑ ρ ∈ slice, ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure E).toReal) /
          (slice.card : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ slice)
          (fun ρ _ hnot => by simp [uniformOfFinset_apply, hnot]),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun ρ hρ => by
        simp [uniformOfFinset_apply, hρ, div_eq_inv_mul]
    rw [hfilt]
    have hsc_pos : (0 : ℝ) < (slice.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    simp only [p_a]
    field_simp [hsc_pos.ne']
  have hrem_bd : (∑ ρ ∈ sliceᶜ,
    ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Estar).toReal) /
      (2 : ℝ) ^ S.card ≤ 2 * η₂_base := by
    have hsum : ∑ ρ ∈ sliceᶜ, ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Estar).toReal ≤
        (sliceᶜ.card : ℝ) * (2 * η₂_base) := by
      calc
        _ ≤ ∑ _ρ ∈ sliceᶜ, 2 * η₂_base := Finset.sum_le_sum fun ρ hρ => by
              have hne_a : a_ρ ρ ≠ a := by simpa [slice] using hρ
              exact htail_diff ρ a hne_a
        _ = (sliceᶜ.card : ℝ) * (2 * η₂_base) := by simp
    have hcard_le : (sliceᶜ.card : ℝ) ≤ (2 : ℝ) ^ S.card := by
      have : sliceᶜ.card ≤ Fintype.card (S → Bool) := Finset.card_le_univ _
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using
        (Nat.cast_le (α := ℝ)).mpr this
    rw [div_le_iff₀ (by positivity), mul_comm (2 * η₂_base)]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  -- Positivity of `B = Pr_f[E*]` and `B' = Pr_D[E*]`.
  set B : ℝ := ((outputDist f).toOuterMeasure Estar).toReal
  set B' : ℝ := (D.toOuterMeasure Estar).toReal
  have hη1_le : η₁ ≤ 1 / 4 := min_le_left _ _
  have hB_ge : p_a / 2 ≤ B := by
    have h1 := hf_split Estar
    have hrem_nn : 0 ≤ (∑ ρ ∈ sliceᶜ,
        ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Estar).toReal) / (2 : ℝ) ^ S.card :=
      div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
    have hpa_nn : 0 ≤ p_a := by positivity
    nlinarith only [h1, hF_Estar_ge, hη1_le, hrem_nn, hpa_nn]
  have hε_le_pa4 : ε ≤ p_a / 4 := by
    have h1 : ε < 1 / (64 * (2 : ℝ) ^ S0_cap) := by
      refine hε_lt_ε₀.trans_le ?_
      simp only [ε₀]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hC1 : 1 ≤ C_dyad + 1 := by linarith only [hCdyad_pos]
      nlinarith only [hC1, show (0 : ℝ) < (2 : ℝ) ^ S0_cap by positivity]
    have hrew : 1 / (64 * (2 : ℝ) ^ S0_cap) = (1 / (2 : ℝ) ^ S0_cap) / 64 := by ring
    linarith only [h1, hrew, hpa_lb, show (0 : ℝ) < 1 / (2 : ℝ) ^ S0_cap by positivity]
  have hB_pos : 0 < B := by
    linarith only [hB_ge, hpa_lb, show (0 : ℝ) < 1 / (2 : ℝ) ^ S0_cap by positivity]
  have hBB' : |B - B'| ≤ ε :=
    (abs_toOuterMeasure_sub_le_dist (outputDist f) D Estar).trans hdist_FD
  have hB'_ge : p_a / 4 ≤ B' := by linarith only [(abs_le.mp hBB').2, hB_ge, hε_le_pa4]
  have hB'_pos : 0 < B' := by
    linarith only [hB'_ge, hpa_lb, show (0 : ℝ) < 1 / (2 : ℝ) ^ S0_cap by positivity]
  refine ⟨hB'_pos, ?_⟩
  let G_a : PMF (BitString n) := condPMF (outputDist f) Estar hB_pos
  let D_a : PMF (BitString n) := condPMF D Estar hB'_pos
  -- Bound `dist F_a G_a ≤ ε` and `dist G_a D_a ≤ 8 * 2^S0_cap * ε`.
  have hpa_pos : 0 < p_a := lt_of_lt_of_le (by positivity) hpa_lb
  have hFG : dist F_a G_a ≤ ε := by
    have hnum : ∀ E : Set (BitString n),
        p_a * (F_a.toOuterMeasure (E ∩ Estar)).toReal ≤
          ((outputDist f).toOuterMeasure (E ∩ Estar)).toReal := fun E => by
      have hsp := hf_split (E ∩ Estar)
      have hrem_nn : 0 ≤ (∑ ρ ∈ sliceᶜ,
          ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure (E ∩ Estar)).toReal) /
          (2 : ℝ) ^ S.card :=
        div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      linarith only [hsp, hrem_nn]
    have hden : B ≤ p_a + 2 * η₂_base := by
      have hsp := hf_split Estar
      have hFE_le1 : (F_a.toOuterMeasure Estar).toReal ≤ 1 := by
        rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      nlinarith only [hsp, hFE_le1, hrem_bd, hpa_pos]
    have hη1_ε : 2 * η₁ ≤ ε / 8 := by
      have h1 : η₁ ≤ ε / 16 := min_le_right _ _
      linarith only [h1]
    have hη2_ratio : 2 * η₂_base / p_a ≤ ε / 4 := by
      have h1 : η₂_base ≤ ε / (16 * (2 : ℝ) ^ M_S) := min_le_right _ _
      have hpa_ge_MS : 1 / (2 : ℝ) ^ M_S ≤ p_a := by
        have h1' : (1 : ℝ) ≤ (slice.card : ℝ) := by exact_mod_cast hne.card_pos
        have h2' : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ M_S := pow_le_pow_right₀ (by norm_num) hScard
        calc
          1 / (2 : ℝ) ^ M_S ≤ 1 / (2 : ℝ) ^ S.card :=
            one_div_le_one_div_of_le (by positivity) h2'
          _ ≤ (slice.card : ℝ) / (2 : ℝ) ^ S.card :=
            div_le_div_of_nonneg_right h1' (by positivity)
      rw [div_le_iff₀ hpa_pos]
      have hmul : (2 : ℝ) * η₂_base ≤ (ε / 8) * (1 / (2 : ℝ) ^ M_S) := by
        have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
        refine this.trans (le_of_eq (by ring))
      nlinarith only [hmul, hpa_ge_MS, hε0, hpa_pos]
    exact dist_mixture_condPMF_le F_a (outputDist f) Estar rfl hB_pos hpa_pos hη₁_pos
      hη₂_pos.le hε0 hF_Estar_ge hnum hden hη1_ε hη2_ratio
  have hGD : dist G_a D_a ≤ 8 * (2 : ℝ) ^ S0_cap * ε := by
    have hB'_lb : 1 / (4 * (2 : ℝ) ^ S0_cap) ≤ B' := by
      have h1 := div_le_div_of_nonneg_right hpa_lb (by norm_num : (0 : ℝ) ≤ 4)
      rw [div_div, mul_comm ((2 : ℝ) ^ S0_cap) 4] at h1
      exact h1.trans hB'_ge
    exact dist_condPMF_condPMF_le (outputDist f) D Estar rfl rfl hB_pos hB'_pos (by positivity)
      hε0 hdist_FD hB'_lb
  have htri := dist_triangle F_a G_a D_a
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S0_cap := one_le_pow₀ (by norm_num)
  simp only [C_tvd]
  nlinarith only [htri, hFG, hGD, h2ge1, hε0]

end

end Papers.arxiv_2511_14127
