module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.Defs
public import Papers.arxiv_2507_22265.SpectralTrace

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Probe Helpers: Parity Dependence, `oddImage`, Non-XOR Decomposition, and Small-Bias Marginals

Provides the shared algebraic and probabilistic primitives used across Section 5 (Theorems 3, 4,
10, 11) and Section 6 (Theorems 5 and 6):

- `exists_parity_relation_of_many_parities` & `prob_mem_range_le_of_parity_relation` (`ZMod 2`
  linear dependence whenever `≥ n + 1` outputs are XOR/NXOR, `main.tex:683-687`).
- `oddImage`, `prod_signVal_eq_chi_oddImage`, `card_oddImage_le`, and
  `card_oddImage_univ_lt_of_not_injective` (exact cancellation of repeated queried variables).
- `abs_fourierCoeff_univ_le_of_not_xor_nxor` (`eqn:bound_leading_term_coefficient`, `main.tex:693`)
  and `exists_nonadaptive_xor_schemes` (`main.tex:701-716`).
- `prob_mem_range_le_two_pow_mul` (via `Cslib.BitString.IsSmallBias.abs_mul_mass_sub_one_le`)
  and `isSmallBias_marginal`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### `ZMod 2` Linear Dependence for `≥ n + 1` Parity Outputs (`main.tex:683-687`) -/

/-- Whenever a family of `> n` output coordinates `I : Finset (Fin m)` each compute an XOR or
NXOR predicate over `Fin n → Bool`, linear dependence over `ZMod 2` yields a nonempty subset
`J ⊆ I` and a constant `cStar : Bool` such that `parityOn J (fun i ↦ f i x) = cStar` for ALL
`x : Fin n → Bool` (`main.tex:683`). -/
theorem exists_parity_relation_of_many_parities {n m : ℕ} (f : Fin m → (Fin n → Bool) → Bool)
    (I : Finset (Fin m)) (hI : n < #I)
    (hpar : ∀ i ∈ I, ∃ (S : Finset (Fin n)) (c : Bool), ∀ x, f i x = (parityOn S x ^^ c)) :
    ∃ (J : Finset (Fin m)) (cStar : Bool),
      J.Nonempty ∧ J ⊆ I ∧ ∀ x : Fin n → Bool, parityOn J (fun i ↦ f i x) = cStar := by
  classical
  have hpar' : ∀ i : I, ∃ (S : Finset (Fin n)) (c : Bool), ∀ x, f i.1 x = (parityOn S x ^^ c) :=
    fun i ↦ hpar i.1 i.2
  choose S c hfc using hpar'
  let v : I → (Fin n → ZMod 2) := fun i u ↦ if u ∈ S i then 1 else 0
  have hnot_li : ¬LinearIndependent (ZMod 2) v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := hnot_li
  let subI : Finset I := univ.filter (fun i : I ↦ g i ≠ 0)
  have hsubI_ne : subI.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  let J : Finset (Fin m) := subI.image Subtype.val
  have hJ_ne : J.Nonempty := hsubI_ne.image Subtype.val
  have hJ_sub : J ⊆ I := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact a.2
  have hg_one : ∀ i : I, g i ≠ 0 → g i = 1 := fun i hne ↦ by
    have hval : (g i).val < 2 := (g i).isLt
    have hnz : (g i).val ≠ 0 := fun h0 ↦ hne ((ZMod.val_eq_zero (g i)).mp h0)
    have h1 : (g i).val = 1 := by omega
    calc g i = ((g i).val : ZMod 2) := (ZMod.natCast_zmod_val (g i)).symm
      _ = 1 := by rw [h1]; rfl
  have hev_u : ∀ u : Fin n, Even #{i ∈ subI | u ∈ S i} := by
    intro u
    have hu0 : (∑ i : I, g i * v i u) = 0 := by
      have h1 := congrFun hg_sum u
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hfilt : (∑ i : I, g i * v i u) = (#{i ∈ subI | u ∈ S i} : ZMod 2) := by
      rw [card_filter, Nat.cast_sum]
      have hsplit : (∑ i : I, g i * v i u) = ∑ i ∈ subI, g i * v i u := by
        symm
        refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
        have h0 : g i = 0 := by
          by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ _, hne⟩)
        rw [h0, zero_mul]
      rw [hsplit]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [hg_one i (mem_filter.mp hi).2, one_mul]
      dsimp only [v]
      split_ifs <;> simp
    rw [hfilt] at hu0
    have hdvd : 2 ∣ #{i ∈ subI | u ∈ S i} := (ZMod.natCast_eq_zero_iff _ 2).mp hu0
    exact even_iff_two_dvd.mpr hdvd
  have hprod_one : ∀ x : Fin n → Bool, (∏ i ∈ subI, chi ℝ (S i) x) = 1 := by
    intro x
    have h1 : (∏ i ∈ subI, chi ℝ (S i) x) =
        ∏ i ∈ subI, ∏ u : Fin n, if u ∈ S i then signVal (x u) else 1 := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [chi_eq_prod_signVal, ← prod_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, prod_comm]
    refine prod_eq_one fun u _ ↦ ?_
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    obtain ⟨q, hq⟩ := hev_u u
    rw [hq, ← two_mul, pow_mul, sq, signVal_mul_self, one_pow]
  let cStar : Bool := parityOn subI c
  refine ⟨J, cStar, hJ_ne, hJ_sub, fun x ↦ ?_⟩
  have hsign_eq : signVal (parityOn J (fun i ↦ f i x)) = signVal cStar := by
    rw [← chi_eq_signVal_parityOn, chi_eq_prod_signVal]
    dsimp only [J]
    rw [prod_image (fun a _ b _ h ↦ Subtype.ext h)]
    have hterm : ∀ i ∈ subI, signVal (f i.1 x) = chi ℝ (S i) x * signVal (c i) := fun i _ ↦ by
      rw [hfc i x, signVal_xor, chi_eq_signVal_parityOn]
    rw [prod_congr rfl hterm, prod_mul_distrib, hprod_one x, one_mul,
      ← chi_eq_prod_signVal, chi_eq_signVal_parityOn]
  cases h1 : parityOn J (fun i ↦ f i x) <;> cases h2 : cStar
  · rfl
  · rw [h1, h2] at hsign_eq; norm_num [signVal] at hsign_eq
  · rw [h1, h2] at hsign_eq; norm_num [signVal] at hsign_eq
  · rfl

/-- If a nonempty subset `J` of outputs has constant parity `cStar` across `Set.range F`, then
any `η`-biased distribution `D` hits `Set.range F` with probability at most `(1 + η) / 2`. -/
theorem prob_mem_range_le_of_parity_relation {α : Type*} {m : ℕ} {F : α → Fin m → Bool}
    {J : Finset (Fin m)} (hJ : J.Nonempty) {cStar : Bool}
    (hconst : ∀ x, parityOn J (F x) = cStar)
    {η : ℝ} {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D) :
    (D.toOuterMeasure {b | b ∈ Set.range F}).toReal ≤ (1 + η) / 2 := by
  have hsub : {b : Fin m → Bool | b ∈ Set.range F} ⊆ {b | parityOn J b = cStar} := by
    rintro _ ⟨x, rfl⟩
    exact hconst x
  have hmono : (D.toOuterMeasure {b | b ∈ Set.range F}).toReal ≤
      (D.toOuterMeasure {b | parityOn J b = cStar}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
  refine hmono.trans ?_
  have hb := (isSmallBias_iff_prob_even_parity.mp hD) J hJ
  cases cStar
  · exact hb.2
  · have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | parityOn J b = false}
    have heq : {b : Fin m → Bool | parityOn J b = false}ᶜ =
        {b : Fin m → Bool | parityOn J b = true} := by
      ext b; simp [Set.mem_compl_iff]
    rw [heq] at hcomp
    linarith only [hb.1, hcomp]

/-! ### Non-XOR Predicate Decomposition and Leading Fourier Coefficient Bound -/

/-- Output `i` of an `NC0Circuit` computes an XOR or NXOR predicate on some subset of inputs. -/
def IsXorOrNxorAt {t n m : ℕ} (C : NC0Circuit t n m) (i : Fin m) : Prop :=
  ∃ (S : Finset (Fin n)) (c : Bool), ∀ x : Fin n → Bool, C.eval x i = (parityOn S x ^^ c)

/-- Characterization of `IsXorOrNxorAt`. -/
theorem isXorOrNxorAt_iff {t n m : ℕ} {C : NC0Circuit t n m} {i : Fin m} :
    IsXorOrNxorAt C i ↔
      ∃ (S : Finset (Fin n)) (c : Bool), ∀ x : Fin n → Bool, C.eval x i = (parityOn S x ^^ c) :=
  Iff.rfl

/-- Reduced vertex subset of `Fin n` formed by elements appearing an odd number of times under
`vars : Fin t → Fin n` on `α : Finset (Fin t)`. -/
def oddImage {t n : ℕ} (vars : Fin t → Fin n) (α : Finset (Fin t)) : Finset (Fin n) :=
  univ.filter (fun u : Fin n ↦ Odd #{j ∈ α | vars j = u})

/-- Product of `signVal (x (vars j))` over `j ∈ α` equals `chi ℝ (oddImage vars α) x`. -/
theorem prod_signVal_eq_chi_oddImage {t n : ℕ} (vars : Fin t → Fin n) (α : Finset (Fin t))
    (x : Fin n → Bool) :
    (∏ j ∈ α, signVal (x (vars j))) = chi ℝ (oddImage vars α) x := by
  classical
  have h1 : (∏ j ∈ α, signVal (x (vars j))) =
      ∏ u : Fin n, signVal (x u) ^ #{j ∈ α | vars j = u} := by
    rw [← prod_fiberwise_of_maps_to (t := univ) (g := vars) (fun _ _ ↦ mem_univ _)]
    refine prod_congr rfl fun u _ ↦ ?_
    have hconst : ∀ j ∈ α.filter (fun j ↦ vars j = u), signVal (x (vars j)) = signVal (x u) :=
      fun j hj ↦ by rw [(mem_filter.mp hj).2]
    rw [prod_congr rfl hconst, prod_const]
  rw [h1, chi_eq_prod_signVal, oddImage, ← prod_filter_mul_prod_filter_not (univ : Finset (Fin n))
    (fun u ↦ Odd #{j ∈ α | vars j = u})]
  have hodd : (∏ u ∈ univ.filter (fun u : Fin n ↦ Odd #{j ∈ α | vars j = u}),
      signVal (x u) ^ #{j ∈ α | vars j = u}) =
      ∏ u ∈ univ.filter (fun u : Fin n ↦ Odd #{j ∈ α | vars j = u}), signVal (x u) := by
    refine prod_congr rfl fun u hu ↦ ?_
    obtain ⟨q, hq⟩ := (mem_filter.mp hu).2
    rw [hq, pow_succ, pow_mul, sq, signVal_mul_self, one_pow, one_mul]
  have heven : (∏ u ∈ univ.filter (fun u : Fin n ↦ ¬Odd #{j ∈ α | vars j = u}),
      signVal (x u) ^ #{j ∈ α | vars j = u}) = 1 := by
    refine prod_eq_one fun u hu ↦ ?_
    obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp (mem_filter.mp hu).2
    rw [hq, ← two_mul, pow_mul, sq, signVal_mul_self, one_pow]
  rw [hodd, heven, mul_one]

/-- Cardinality of `oddImage vars α` is at most `#α`. -/
theorem card_oddImage_le {t n : ℕ} (vars : Fin t → Fin n) (α : Finset (Fin t)) :
    #(oddImage vars α) ≤ #α := by
  classical
  have hsub : oddImage vars α ⊆ α.image vars := by
    intro u hu
    obtain ⟨q, hq⟩ := (mem_filter.mp hu).2
    have hpos : 0 < #{j ∈ α | vars j = u} := by omega
    obtain ⟨j, hj⟩ := card_pos.mp hpos
    exact mem_image.mpr ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
  exact (card_le_card hsub).trans card_image_le

/-- If `vars : Fin t → Fin n` is NOT injective, then `#(oddImage vars univ) < t`. -/
theorem card_oddImage_univ_lt_of_not_injective {t n : ℕ} {vars : Fin t → Fin n}
    (hninj : ¬Function.Injective vars) : #(oddImage vars univ) < t := by
  classical
  have hnot_inj : ∃ a b : Fin t, vars a = vars b ∧ a ≠ b := by
    by_contra h
    push Not at h
    exact hninj fun a b hab ↦ h a b hab
  obtain ⟨a, b, hab, hne⟩ := hnot_inj
  let u₀ := vars a
  have hsum : (∑ u : Fin n, #{j : Fin t | vars j = u}) = t := by
    have h1 : (∑ u : Fin n, #{j : Fin t | vars j = u}) = #(univ : Finset (Fin t)) := by
      rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (t := univ) (g := vars)]
      · refine sum_congr rfl fun u _ ↦ by simp
      · intro j _; exact mem_univ _
    simpa using h1
  have hu0_ge2 : 2 ≤ #{j : Fin t | vars j = u₀} := by
    have hsub : ({a, b} : Finset (Fin t)) ⊆ univ.filter (fun j ↦ vars j = u₀) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · rw [mem_singleton.mp hj']; exact mem_filter.mpr ⟨mem_univ _, hab.symm⟩
    calc 2 = #({a, b} : Finset (Fin t)) := (card_pair hne).symm
      _ ≤ #{j : Fin t | vars j = u₀} := card_le_card hsub
  have hge1 : ∀ u ∈ oddImage vars univ, 1 ≤ #{j : Fin t | vars j = u} := by
    intro u hu
    obtain ⟨q, hq⟩ := (mem_filter.mp hu).2
    omega
  by_cases hu0 : u₀ ∈ oddImage vars univ
  · have hu0_odd : Odd #{j : Fin t | vars j = u₀} := (mem_filter.mp hu0).2
    obtain ⟨q, hq⟩ := hu0_odd
    have hu0_ge3 : 3 ≤ #{j : Fin t | vars j = u₀} := by omega
    have hle : #(oddImage vars univ) + 2 ≤ ∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u} := by
      rw [← add_sum_erase (oddImage vars univ) _ hu0]
      have hrest : #((oddImage vars univ).erase u₀) ≤
          ∑ u ∈ (oddImage vars univ).erase u₀, #{j : Fin t | vars j = u} := by
        calc #((oddImage vars univ).erase u₀) = ∑ _u ∈ (oddImage vars univ).erase u₀, 1 := by simp
          _ ≤ ∑ u ∈ (oddImage vars univ).erase u₀, #{j : Fin t | vars j = u} :=
              sum_le_sum fun u hu ↦ hge1 u (mem_of_mem_erase hu)
      have hcard_er : #((oddImage vars univ).erase u₀) + 1 = #(oddImage vars univ) := by
        rw [card_erase_of_mem hu0]
        have := card_pos.mpr ⟨u₀, hu0⟩
        omega
      omega
    have hsub_sum : (∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u}) ≤ t :=
      (sum_le_sum_of_subset (subset_univ _)).trans_eq hsum
    omega
  · have hle : #(oddImage vars univ) + 2 ≤
        (∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u}) + #{j : Fin t | vars j = u₀} := by
      have h1 : #(oddImage vars univ) ≤ ∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u} := by
        calc #(oddImage vars univ) = ∑ _u ∈ oddImage vars univ, 1 := by simp
          _ ≤ ∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u} := sum_le_sum hge1
      omega
    have hsub_sum : (∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u}) +
        #{j : Fin t | vars j = u₀} ≤ t := by
      have hins : #{j : Fin t | vars j = u₀} + ∑ u ∈ oddImage vars univ, #{j : Fin t | vars j = u} =
          ∑ u ∈ insert u₀ (oddImage vars univ), #{j : Fin t | vars j = u} :=
        (sum_insert (f := fun u ↦ #{j : Fin t | vars j = u}) hu0).symm
      rw [add_comm, hins]
      exact (sum_le_sum_of_subset (subset_univ _)).trans_eq hsum
    omega

/-- **Leading Fourier Coefficient Bound (`eqn:bound_leading_term_coefficient`, `main.tex:693`)**:
If output `i` of an `NC0Circuit t n m` has injective `C.vars i` and is neither XOR nor NXOR, then
`|fourierCoeff (fun z ↦ signVal (C.pred i z)) univ| ≤ 1 - 2 / 2 ^ t`. -/
theorem abs_fourierCoeff_univ_le_of_not_xor_nxor {t n m : ℕ} (ht : 1 ≤ t)
    {C : NC0Circuit t n m} {i : Fin m}
    (hinj : Function.Injective (C.vars i)) (hnot : ¬IsXorOrNxorAt C i) :
    |fourierCoeff (fun z : Fin t → Bool ↦ signVal (C.pred i z)) univ| ≤ 1 - 2 / (2 : ℝ) ^ t := by
  classical
  let u (z : Fin t → Bool) : ℝ := signVal (C.pred i z) * chi ℝ (univ : Finset (Fin t)) z
  have hpm : ∀ z, u z = 1 ∨ u z = -1 := fun z ↦ by
    have habs : |u z| = 1 := by dsimp only [u]; rw [abs_mul, abs_signVal, abs_chi, mul_one]
    exact eq_or_eq_neg_of_abs_eq habs
  have hnot_all_one : ¬∀ z, u z = 1 := by
    intro hall
    apply hnot
    refine ⟨univ.image (C.vars i), false, fun x ↦ ?_⟩
    have h1 := hall (fun j ↦ x (C.vars i j))
    have hpar_eq : parityOn (univ.image (C.vars i)) x =
        parityOn (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j)) := by
      have hchi : chi ℝ (univ.image (C.vars i)) x =
          chi ℝ (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j)) := by
        rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image (fun a _ b _ h ↦ hinj h)]
      rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn] at hchi
      cases ha : parityOn (univ.image (C.vars i)) x <;>
        cases hb : parityOn (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j))
      · rfl
      · rw [ha, hb] at hchi; norm_num [signVal] at hchi
      · rw [ha, hb] at hchi; norm_num [signVal] at hchi
      · rfl
    rw [NC0Circuit.eval_apply, Bool.xor_false, hpar_eq]
    dsimp only [u] at h1
    rw [chi_eq_signVal_parityOn, signVal_mul_signVal] at h1
    cases hc : C.pred i (fun j ↦ x (C.vars i j)) <;>
      cases hp : parityOn (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j))
    · rfl
    · rw [hc, hp] at h1; norm_num at h1
    · rw [hc, hp] at h1; norm_num at h1
    · rfl
  have hnot_all_neg : ¬∀ z, u z = -1 := by
    intro hall
    apply hnot
    refine ⟨univ.image (C.vars i), true, fun x ↦ ?_⟩
    have h1 := hall (fun j ↦ x (C.vars i j))
    have hpar_eq : parityOn (univ.image (C.vars i)) x =
        parityOn (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j)) := by
      have hchi : chi ℝ (univ.image (C.vars i)) x =
          chi ℝ (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j)) := by
        rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image (fun a _ b _ h ↦ hinj h)]
      rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn] at hchi
      cases ha : parityOn (univ.image (C.vars i)) x <;>
        cases hb : parityOn (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j))
      · rfl
      · rw [ha, hb] at hchi; norm_num [signVal] at hchi
      · rw [ha, hb] at hchi; norm_num [signVal] at hchi
      · rfl
    rw [NC0Circuit.eval_apply, Bool.xor_true, hpar_eq]
    dsimp only [u] at h1
    rw [chi_eq_signVal_parityOn, signVal_mul_signVal] at h1
    cases hc : C.pred i (fun j ↦ x (C.vars i j)) <;>
      cases hp : parityOn (univ : Finset (Fin t)) (fun j ↦ x (C.vars i j))
    · rw [hc, hp] at h1; norm_num at h1
    · rfl
    · rfl
    · rw [hc, hp] at h1; norm_num at h1
  push Not at hnot_all_one hnot_all_neg
  obtain ⟨z₁, hz₁⟩ := hnot_all_one
  obtain ⟨z₂, hz₂⟩ := hnot_all_neg
  have hu₁ : u z₁ = -1 := (hpm z₁).resolve_left hz₁
  have hu₂ : u z₂ = 1 := (hpm z₂).resolve_right hz₂
  have hzne : z₁ ≠ z₂ := by intro h; rw [h, hu₂] at hu₁; norm_num at hu₁
  have hz₂' : z₂ ∈ (univ : Finset (Fin t → Bool)).erase z₁ := mem_erase.mpr ⟨hzne.symm, mem_univ _⟩
  have hsplit : (∑ z : Fin t → Bool, u z) =
      ∑ z ∈ ((univ : Finset (Fin t → Bool)).erase z₁).erase z₂, u z := by
    rw [← add_sum_erase univ u (mem_univ z₁), ← add_sum_erase (univ.erase z₁) u hz₂', hu₁, hu₂]
    ring
  have hcard_er : #(((univ : Finset (Fin t → Bool)).erase z₁).erase z₂) = 2 ^ t - 2 := by
    rw [card_erase_of_mem hz₂', card_erase_of_mem (mem_univ z₁), card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    omega
  have h2t_ge2 : 2 ≤ 2 ^ t := le_self_pow₀ (by norm_num) (by omega)
  have habs_sum : |∑ z : Fin t → Bool, u z| ≤ (2 : ℝ) ^ t - 2 := by
    rw [hsplit]
    calc |∑ z ∈ ((univ : Finset (Fin t → Bool)).erase z₁).erase z₂, u z|
        ≤ ∑ z ∈ ((univ : Finset (Fin t → Bool)).erase z₁).erase z₂, |u z| := abs_sum_le_sum_abs _ _
      _ = ∑ _z ∈ ((univ : Finset (Fin t → Bool)).erase z₁).erase z₂, (1 : ℝ) := by
          refine sum_congr rfl fun z _ ↦ ?_
          dsimp only [u]; rw [abs_mul, abs_signVal, abs_chi, mul_one]
      _ = (#(((univ : Finset (Fin t → Bool)).erase z₁).erase z₂) : ℝ) := by simp
      _ = (2 : ℝ) ^ t - 2 := by rw [hcard_er, Nat.cast_sub h2t_ge2, Nat.cast_pow, Nat.cast_ofNat]
  rw [fourierCoeff_eq_sum, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin t))]
  calc |∑ z : Fin t → Bool, signVal (C.pred i z) * chi ℝ univ z| / (2 : ℝ) ^ Fintype.card (Fin t)
      = |∑ z : Fin t → Bool, u z| / (2 : ℝ) ^ t := by simp [u]
    _ ≤ ((2 : ℝ) ^ t - 2) / (2 : ℝ) ^ t := by gcongr
    _ = 1 - 2 / (2 : ℝ) ^ t := by rw [sub_div, div_self (by positivity)]

/-- **Nonadaptive `NC^0_t` Lower-Arity XOR Decomposition (`main.tex:701-716`)**:
For any `NC0Circuit t n m` (`1 ≤ t`, `t ≤ n`, `0 < m`) whose outputs are ALL non-XOR/NXOR,
constructs `t * 2 ^ t` weighted `s`-XOR schemes on `Fin n` (`s ∈ {0, ..., t - 1}`) such that
whenever EVERY scheme has `val b ≤ 1 / (t * 2 ^ (2 * t))`, we have `b ∉ Set.range C.eval`. -/
theorem exists_nonadaptive_xor_schemes {t n m : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hm : 0 < m)
    (C : NC0Circuit t n m) (hno : ∀ i, ¬IsXorOrNxorAt C i) :
    ∃ schemes : ∀ s : Fin t, Finset (Fin t) → WeightedKXORScheme s.val n m,
      ∀ b : Fin m → Bool,
        (∀ s α, (schemes s α).val b ≤ 1 / ((t : ℝ) * (2 : ℝ) ^ (2 * t))) →
        b ∉ Set.range C.eval := by
  classical
  let dummyEdge (s : Fin t) : Finset (Fin n) :=
    (Finset.range s.val).attach.image (fun j ↦ ⟨j.val, by
      have hj := Finset.mem_range.mp j.2; omega⟩)
  have hdummy_card : ∀ s : Fin t, #(dummyEdge s) = s.val := fun s ↦ by
    rw [card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h))]
    simp
  let wHat (i : Fin m) (α : Finset (Fin t)) : ℝ :=
    fourierCoeff (fun z : Fin t → Bool ↦ signVal (C.pred i z)) α
  have hwHat_le1 : ∀ i α, |wHat i α| ≤ 1 := fun i α ↦ by
    dsimp only [wHat]
    rw [fourierCoeff_eq_sum, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin t))]
    have h1 : |∑ z : Fin t → Bool, signVal (C.pred i z) * chi ℝ α z| ≤ (2 : ℝ) ^ t := by
      calc _ ≤ ∑ z : Fin t → Bool, |signVal (C.pred i z) * chi ℝ α z| := abs_sum_le_sum_abs _ _
        _ = ∑ _z : Fin t → Bool, (1 : ℝ) := by
            refine sum_congr rfl fun z _ ↦ by rw [abs_mul, abs_signVal, abs_chi, mul_one]
        _ = (2 : ℝ) ^ t := by simp
    simpa [Fintype.card_fin] using (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)).mpr h1
  let schemes (s : Fin t) (α : Finset (Fin t)) : WeightedKXORScheme s.val n m :=
    { hypergraph :=
        { edges := fun i ↦
            if #(oddImage (C.vars i) α) = s.val then oddImage (C.vars i) α else dummyEdge s
          card_eq := fun i ↦ by
            split_ifs with hc
            · exact hc
            · exact hdummy_card s }
      weights := fun i ↦ if #(oddImage (C.vars i) α) = s.val then wHat i α else 0
      abs_weight_le_one := fun i ↦ by
        split_ifs
        · exact hwHat_le1 i α
        · norm_num }
  refine ⟨schemes, fun b hvals ⟨x, hx⟩ ↦ ?_⟩
  have hcorr1 : signCorr (C.eval x) b = 1 := (signCorr_eq_one_iff hm).mpr hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbit : ∀ i : Fin m,
      signVal (C.eval x i) * signVal (b i) ≤
        (∑ s : Fin t, ∑ α : Finset (Fin t),
          (schemes s α).weights i * signVal (b i) *
            chi ℝ ((schemes s α).hypergraph.edges i) x) +
        (1 - 2 / (2 : ℝ) ^ t) := by
    intro i
    have hfour : signVal (C.eval x i) =
        ∑ α : Finset (Fin t), wHat i α * chi ℝ (oddImage (C.vars i) α) x := by
      have h1 := sum_fourierCoeff_mul_chi (fun z : Fin t → Bool ↦ signVal (C.pred i z))
        (fun j ↦ x (C.vars i j))
      rw [NC0Circuit.eval_apply, ← h1]
      refine sum_congr rfl fun α _ ↦ ?_
      rw [chi_eq_prod_signVal, prod_signVal_eq_chi_oddImage]
    have hterm_lt : ∀ α : Finset (Fin t), #(oddImage (C.vars i) α) < t →
        (∑ s : Fin t, (schemes s α).weights i * signVal (b i) *
          chi ℝ ((schemes s α).hypergraph.edges i) x) =
        wHat i α * signVal (b i) * chi ℝ (oddImage (C.vars i) α) x := by
      intro α hlt
      let s₀ : Fin t := ⟨#(oddImage (C.vars i) α), hlt⟩
      rw [sum_eq_single s₀]
      · dsimp only [schemes, s₀]; rw [ite_eq_left rfl, ite_eq_left rfl]
      · intro s _ hs
        have hne : #(oddImage (C.vars i) α) ≠ s.val := fun heq ↦ hs (Fin.ext heq.symm)
        dsimp only [schemes]; rw [ite_eq_right hne, zero_mul, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    have hterm_eq : ∀ α : Finset (Fin t), #(oddImage (C.vars i) α) = t →
        (∑ s : Fin t, (schemes s α).weights i * signVal (b i) *
          chi ℝ ((schemes s α).hypergraph.edges i) x) = 0 := by
      intro α heq
      refine sum_eq_zero fun s _ ↦ ?_
      have hne : #(oddImage (C.vars i) α) ≠ s.val := by omega
      dsimp only [schemes]; rw [ite_eq_right hne, zero_mul, zero_mul]
    rw [hfour, sum_mul]
    have hswap : (∑ s : Fin t, ∑ α : Finset (Fin t),
          (schemes s α).weights i * signVal (b i) *
            chi ℝ ((schemes s α).hypergraph.edges i) x) =
        ∑ α : Finset (Fin t), ∑ s : Fin t,
          (schemes s α).weights i * signVal (b i) *
            chi ℝ ((schemes s α).hypergraph.edges i) x := sum_comm
    rw [hswap]
    have hlead : ∀ α : Finset (Fin t), α ≠ univ → #(oddImage (C.vars i) α) < t := by
      intro α hne
      have hlt : #α < t := by
        have h1 : α ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hne⟩
        simpa using card_lt_card h1
      exact (card_oddImage_le (C.vars i) α).trans_lt hlt
    rw [← add_sum_erase univ _ (mem_univ (univ : Finset (Fin t))),
      ← add_sum_erase univ _ (mem_univ (univ : Finset (Fin t)))]
    have hrest : (∑ α ∈ univ.erase (univ : Finset (Fin t)),
          wHat i α * chi ℝ (oddImage (C.vars i) α) x * signVal (b i)) =
        ∑ α ∈ univ.erase (univ : Finset (Fin t)),
          ∑ s : Fin t, (schemes s α).weights i * signVal (b i) *
            chi ℝ ((schemes s α).hypergraph.edges i) x := by
      refine sum_congr rfl fun α hα ↦ ?_
      rw [hterm_lt α (hlead α (ne_of_mem_erase hα))]
      ring
    rw [hrest]
    by_cases hinj : Function.Injective (C.vars i)
    · have hcard_u : #(oddImage (C.vars i) univ) = t := by
        have heq : oddImage (C.vars i) univ = univ.image (C.vars i) := by
          ext u
          simp only [oddImage, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro ⟨q, hq⟩
            have hpos : 0 < #{j : Fin t | C.vars i j = u} := by omega
            obtain ⟨j, hj⟩ := card_pos.mp hpos
            exact ⟨j, (mem_filter.mp hj).2⟩
          · rintro ⟨j, rfl⟩
            have hsing : univ.filter (fun j' : Fin t ↦ C.vars i j' = C.vars i j) = {j} := by
              ext j'; simp [hinj.eq_iff]
            rw [hsing, card_singleton]
            exact odd_one
        rw [heq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      rw [hterm_eq univ hcard_u, zero_add]
      have hbound : wHat i univ * chi ℝ (oddImage (C.vars i) univ) x * signVal (b i) ≤
          1 - 2 / (2 : ℝ) ^ t := by
        calc _ ≤ |wHat i univ * chi ℝ (oddImage (C.vars i) univ) x * signVal (b i)| := le_abs_self _
          _ = |wHat i univ| := by rw [abs_mul, abs_mul, abs_chi, abs_signVal, mul_one, mul_one]
          _ ≤ 1 - 2 / (2 : ℝ) ^ t := abs_fourierCoeff_univ_le_of_not_xor_nxor ht hinj (hno i)
      linarith only [hbound]
    · have hlt_u : #(oddImage (C.vars i) univ) < t := card_oddImage_univ_lt_of_not_injective hinj
      rw [hterm_lt univ hlt_u]
      have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
        exact_mod_cast (le_self_pow₀ (by norm_num) (by omega) : 2 ≤ 2 ^ t)
      have hnonneg : (0 : ℝ) ≤ 1 - 2 / (2 : ℝ) ^ t := by
        have : 2 / (2 : ℝ) ^ t ≤ 1 := (div_le_one (by positivity)).mpr h2t
        linarith only [this]
      have heq_mul : wHat i univ * chi ℝ (oddImage (C.vars i) univ) x * signVal (b i) =
          wHat i univ * signVal (b i) * chi ℝ (oddImage (C.vars i) univ) x := by ring
      linarith only [heq_mul, hnonneg]
  have hcorr_le : signCorr (C.eval x) b ≤
      (∑ s : Fin t, ∑ α : Finset (Fin t), (schemes s α).val b) + (1 - 2 / (2 : ℝ) ^ t) := by
    rw [signCorr_eq_sum_div]
    calc (∑ i : Fin m, signVal (C.eval x i) * signVal (b i)) / m
        ≤ (∑ i : Fin m, ((∑ s : Fin t, ∑ α : Finset (Fin t),
              (schemes s α).weights i * signVal (b i) *
                chi ℝ ((schemes s α).hypergraph.edges i) x) + (1 - 2 / (2 : ℝ) ^ t))) / m := by
          gcongr with i
          exact hbit i
      _ = (∑ s : Fin t, ∑ α : Finset (Fin t), (schemes s α).eval b x) + (1 - 2 / (2 : ℝ) ^ t) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ hmR.ne']
          congr 1
          rw [sum_comm, sum_div]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [sum_comm, sum_div]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [WeightedKXORScheme.eval_eq_sum_div]
      _ ≤ (∑ s : Fin t, ∑ α : Finset (Fin t), (schemes s α).val b) + (1 - 2 / (2 : ℝ) ^ t) := by
          gcongr with s _ α _
          exact (le_abs_self _).trans ((schemes s α).abs_eval_le_val b x)
  have hsum_le : (∑ s : Fin t, ∑ α : Finset (Fin t), (schemes s α).val b) ≤ 1 / (2 : ℝ) ^ t := by
    calc _ ≤ ∑ _s : Fin t, ∑ _α : Finset (Fin t), (1 / ((t : ℝ) * (2 : ℝ) ^ (2 * t))) :=
          sum_le_sum fun s _ ↦ sum_le_sum fun α _ ↦ hvals s α
      _ = (t : ℝ) * (2 : ℝ) ^ t * (1 / ((t : ℝ) * (2 : ℝ) ^ (2 * t))) := by
          simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ = 1 / (2 : ℝ) ^ t := by
          rw [two_mul, pow_add]
          have htpos : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
          have h2pos : (2 : ℝ) ^ t ≠ 0 := by positivity
          field_simp
  have hpos2t : (0 : ℝ) < 1 / (2 : ℝ) ^ t := by positivity
  have h21 : 2 / (2 : ℝ) ^ t = 2 * (1 / (2 : ℝ) ^ t) := by ring
  linarith only [hcorr1, hcorr_le, hsum_le, hpos2t, h21]

/-! ### Pointwise Range Bound and Small-Bias Marginals -/

/-- Pointwise range-size probability bound from `IsSmallBias.abs_mul_mass_sub_one_le`:
for any `F : (Fin n → Bool) → (Fin m → Bool)` and `η`-biased `D`,
`Pr_{b ~ D}[b ∈ Set.range F] ≤ 2 ^ n * (2 ^ (-m) + η)`. -/
theorem prob_mem_range_le_two_pow_mul {n m : ℕ} (F : (Fin n → Bool) → Fin m → Bool)
    {η : ℝ} (hη : 0 ≤ η) {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D) :
    (D.toOuterMeasure {b | b ∈ Set.range F}).toReal ≤
      (2 : ℝ) ^ n * (((2 : ℝ) ^ m)⁻¹ + η) := by
  classical
  have hsub : {b : Fin m → Bool | b ∈ Set.range F} ⊆
      ⋃ x ∈ (univ : Finset (Fin n → Bool)), {F x} := by
    rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion (mem_univ x) rfl
  have hmono : (D.toOuterMeasure {b | b ∈ Set.range F}).toReal ≤
      (D.toOuterMeasure (⋃ x ∈ (univ : Finset (Fin n → Bool)), {F x})).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
  have hunion := pmf_prob_biUnion_le D (univ : Finset (Fin n → Bool)) (fun x ↦ {F x})
  have hpoint : ∀ y : Fin m → Bool, (D.toOuterMeasure {y}).toReal ≤ ((2 : ℝ) ^ m)⁻¹ + η := by
    intro y
    rw [PMF.toOuterMeasure_apply_singleton]
    have hpt := hD.abs_mul_mass_sub_one_le y
    simp only [Fintype.card_fin] at hpt
    have hupper := (abs_le.mp hpt).2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hle1 : (2 : ℝ) ^ m * (D y).toReal ≤ 1 + (2 : ℝ) ^ m * η := by linarith only [hupper, hη]
    calc (D y).toReal = ((2 : ℝ) ^ m * (D y).toReal) / (2 : ℝ) ^ m := by field_simp
      _ ≤ (1 + (2 : ℝ) ^ m * η) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hle1 h2pos.le
      _ = ((2 : ℝ) ^ m)⁻¹ + η := by field_simp
  calc (D.toOuterMeasure {b | b ∈ Set.range F}).toReal
      ≤ ∑ x : Fin n → Bool, (D.toOuterMeasure {F x}).toReal := hmono.trans hunion
    _ ≤ ∑ _x : Fin n → Bool, (((2 : ℝ) ^ m)⁻¹ + η) := sum_le_sum fun x _ ↦ hpoint (F x)
    _ = (2 : ℝ) ^ n * (((2 : ℝ) ^ m)⁻¹ + η) := by simp [sum_const]; ring

/-- Marginal of an `η`-biased distribution onto any subset of coordinates `I : Finset (Fin m)`
(indexed by `Fin #I`) remains `η`-biased. -/
theorem isSmallBias_marginal {m : ℕ} {η : ℝ} {D : PMF (Fin m → Bool)}
    (hD : IsSmallBias η D) (I : Finset (Fin m)) :
    IsSmallBias η (D.map fun b (j : Fin #I) ↦ b ((Finset.equivFin I).symm j).1) := by
  classical
  let e : Fin #I ≃ I := (Finset.equivFin I).symm
  intro S hS
  let S' : Finset (Fin m) := S.image (fun j ↦ (e j).1)
  have hS'_ne : S'.Nonempty := hS.image _
  have hinj : Function.Injective (fun j : Fin #I ↦ (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hbias_eq : bias (D.map fun b (j : Fin #I) ↦ b (e j).1) S = bias D S' := by
    rw [bias_map, bias]
    refine sum_congr rfl fun b _ ↦ ?_
    congr 1
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image (fun a _ c _ h ↦ hinj h)]
  rw [hbias_eq]
  exact hD S' hS'_ne

end Papers.arxiv_2507_22265
