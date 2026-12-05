module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
public import Papers.arxiv_2511_06171.SampleBasics
public import Cslib.Probability.StatisticalDistance
import Papers.arxiv_2511_06171.Params
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rejection-Sampling Coupling and XOR-Invariance for Section 3.2

Conditioning identities for the `3s`-draw coupled distributions `v*` and `w*`, XOR-invariance of
all sample distributions, and the asymptotic decay of `sampleGoodEventError`
(`sections/Boolean-lower-bound.tex:495-595`).

## Main results

* `Papers.arxiv_2511_06171.prob_selectByBits_none_le`: fair-coin Hoeffding bound `≤ exp(-s/6)`.
* `Papers.arxiv_2511_06171.dist_vDist_vStarDist_le`: `dist (v.map some) v* ≤ exp(-s/6)`.
* `Papers.arxiv_2511_06171.dist_wJointDist_wStarJointDist_eq`:
  `dist ((wJointDist).map (some × id)) wStarJointDist = Pr[w* = none]`.
* `Papers.arxiv_2511_06171.tendsto_sampleGoodEventError_zero`: `sampleGoodEventError n → 0`.
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology Cslib.Probability.PMF

/-! ### Properties of `selectByBits`, `v*`, and `w*` -/

/-- Fair-coin Hoeffding bound: fewer than `s` ones in `3s` fair coins occurs with probability
at most `exp(-s / 6)`. -/
theorem prob_selectByBits_none_le {n s : ℕ} (hs : 1 ≤ s) (xs : Fin (3 * s) → BitString n) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool)).toOuterMeasure
      {b | selectByBits xs b = none}).toReal ≤ Real.exp (-(s : ℝ) / 6) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hnone : ∀ b : Fin (3 * s) → Bool,
      selectByBits xs b = none ↔ #{j : Fin (3 * s) | b j = true} < s :=
    selectByBits_none_iff xs
  have hfilt : (univ.filter fun b : Fin (3 * s) → Bool => selectByBits xs b = none) =
      (range s).biUnion fun k => univ.filter fun b : Fin (3 * s) → Bool =>
        #{j : Fin (3 * s) | b j = true} = k := by
    ext b; simp [hnone]
  have hcard_le : (#{b : Fin (3 * s) → Bool | selectByBits xs b = none} : ℝ) /
      (Fintype.card (Fin (3 * s) → Bool) : ℝ) ≤
      ∑ k ∈ (range (3 * s + 1)).filter (fun k : ℕ =>
          (s : ℝ) / 2 ≤ ((3 * s : ℕ) : ℝ) * (1 / 2 : ℝ) - (k : ℝ)),
        ((3 * s).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (3 * s - k) := by
    have hsum_k : #{b : Fin (3 * s) → Bool | selectByBits xs b = none} =
        ∑ k ∈ range s, (3 * s).choose k := by
      rw [hfilt, card_biUnion (fun a _ b _ hab =>
        disjoint_filter.2 fun _ _ h1 h2 => hab (h1.symm.trans h2))]
      refine sum_congr rfl fun k _ => ?_
      have h := Finset.card_bij (fun (b : Fin (3 * s) → Bool) _ =>
          univ.filter fun j : Fin (3 * s) => b j = true)
        (s := univ.filter fun b : Fin (3 * s) → Bool => #{j : Fin (3 * s) | b j = true} = k)
        (t := (univ : Finset (Fin (3 * s))).powersetCard k)
        (fun b hb => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hb).2⟩)
        (fun b₁ _ b₂ _ heq => by
          funext j
          have : j ∈ univ.filter (fun i => b₁ i = true) ↔
              j ∈ univ.filter (fun i => b₂ i = true) := by rw [heq]
          simp only [mem_filter, mem_univ, true_and] at this
          exact Bool.eq_iff_iff.2 this)
        (fun T hT => by
          rw [mem_powersetCard] at hT
          refine ⟨fun j => decide (j ∈ T), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · convert hT.2; ext j; simp
          · ext j; simp)
      rw [h, card_powersetCard, card_univ, Fintype.card_fin]
    have hcard_all : (Fintype.card (Fin (3 * s) → Bool) : ℝ) = (2 : ℝ) ^ (3 * s) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hsub_range : range s ⊆
        (range (3 * s + 1)).filter
          (fun k : ℕ => (s : ℝ) / 2 ≤ ((3 * s : ℕ) : ℝ) * (1 / 2 : ℝ) - (k : ℝ)) := by
      intro k hk
      rw [mem_range] at hk
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have hkR : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show k ≤ s by omega)
      push_cast; linarith
    have hterm (k : ℕ) (hk : k ≤ 3 * s) :
        ((3 * s).choose k : ℝ) / (2 : ℝ) ^ (3 * s) =
          ((3 * s).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (3 * s - k) := by
      have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_of_le hk, one_div, inv_pow, div_eq_mul_inv]
    rw [hsum_k, hcard_all, Nat.cast_sum, sum_div]
    calc ∑ k ∈ range s, ((3 * s).choose k : ℝ) / (2 : ℝ) ^ (3 * s)
        = ∑ k ∈ range s,
            ((3 * s).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (3 * s - k) :=
          sum_congr rfl fun k hk => hterm k (by have := mem_range.1 hk; omega)
      _ ≤ ∑ k ∈ (range (3 * s + 1)).filter (fun k : ℕ =>
              (s : ℝ) / 2 ≤ ((3 * s : ℕ) : ℝ) * (1 / 2 : ℝ) - (k : ℝ)),
            ((3 * s).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (3 * s - k) :=
          sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
  have htail := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le (3 * s)
    (p := (1 / 2 : ℝ)) (t := (s : ℝ) / 2) (by norm_num) (by norm_num) (by positivity)
  have hexp : -2 * ((s : ℝ) / 2) ^ 2 / ((3 * s : ℕ) : ℝ) = -(s : ℝ) / 6 := by
    have hs_ne : (s : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hexp] at htail
  exact hcard_le.trans htail

/-- Pushing an i.i.d. product distribution forward along an injective coordinate map yields the
shorter i.i.d. product distribution. -/
theorem iid_map_comp_embedding {α : Type*} [Finite α]
    {m k : ℕ} (p : PMF α) (emb : Fin k ↪ Fin m) :
    (Cslib.Probability.PMF.iid p m).map (fun xs i => xs (emb i)) =
      Cslib.Probability.PMF.iid p k := by
  classical
  let _ := Fintype.ofFinite α
  let S : Finset (Fin m) := univ.image emb
  let e : (Fin m → α) ≃ (S → α) × ({j // j ∉ S} → α) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => α)
  let eS : Fin k ≃ S :=
    { toFun := fun i => ⟨emb i, mem_image_of_mem emb (mem_univ i)⟩
      invFun := fun j => (mem_image.1 j.2).choose
      left_inv := fun i =>
        emb.injective (mem_image.1 (mem_image_of_mem emb (mem_univ i))).choose_spec.2
      right_inv := fun j => Subtype.ext (mem_image.1 j.2).choose_spec.2 }
  ext u
  rw [PMF.map_apply, Cslib.Probability.PMF.iid_apply, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.iid_apply]
  have hsum_e : ∑ xs : Fin m → α, (if u = (fun i => xs (emb i)) then ∏ j : Fin m, p (xs j) else 0) =
      ∑ q : (S → α) × ({j // j ∉ S} → α),
        if u = (fun i => q.1 (eS i)) then (∏ j : S, p (q.1 j)) * ∏ j : {j // j ∉ S}, p (q.2 j)
        else 0 := by
    refine Fintype.sum_equiv e _ _ fun xs => ?_
    have hprod : (∏ j : Fin m, p (xs j)) =
        (∏ j : S, p (xs j.1)) * ∏ j : {j // j ∉ S}, p (xs j.1) := by
      rw [← prod_mul_prod_compl S (fun j => p (xs j))]
      congr 1
      · refine Finset.prod_bij (fun j hj => ⟨j, hj⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun j _ => ⟨j.1, j.2, rfl⟩) (fun _ _ => rfl)
      · refine Finset.prod_bij (fun j hj => ⟨j, mem_compl.1 hj⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, mem_compl.2 j.2, rfl⟩) (fun _ _ => rfl)
    have hfun : (fun i => xs (emb i)) = (fun i => (e xs).1 (eS i)) := by
      funext i; simp [e, eS]
    rw [hfun, hprod]; rfl
  rw [hsum_e, Fintype.sum_prod_type]
  let g₀ : S → α := fun j => u (eS.symm j)
  rw [sum_eq_single g₀]
  · have hu : u = fun i => g₀ (eS i) := by funext i; simp [g₀]
    simp only [hu, ↓reduceIte, ← mul_sum]
    have hprodS : (∏ j : S, p (g₀ j)) = ∏ i : Fin k, p (u i) :=
      Fintype.prod_equiv eS.symm _ _ fun j => rfl
    have hrest : (∑ q₂ : {j // j ∉ S} → α, ∏ j : {j // j ∉ S}, p (q₂ j)) = 1 := by
      rw [← Fintype.prod_sum]
      refine prod_eq_one fun _ _ => ?_
      simpa [tsum_fintype] using p.tsum_coe
    rw [hprodS, hrest, mul_one]
    exact prod_congr rfl fun i _ => by simp [g₀]
  · intro g _ hg
    refine sum_eq_zero fun _ _ => ?_
    have hne : u ≠ fun i => g (eS i) := by
      intro heq; apply hg; funext j; simp [g₀, heq]
    simp [hne]
  · intro h; exact absurd (mem_univ g₀) h

/-- `v*` conditioned on `≠ none` equals `v.map some`, hence `dist (v.map some) v* ≤ exp(-s/6)`. -/
theorem dist_vDist_vStarDist_le {n r s : ℕ} (hs : 1 ≤ s) (z : BitString n) :
    dist ((vDist z r s).map some) (vStarDist z r s) ≤ Real.exp (-(s : ℝ) / 6) := by
  classical
  let pB := Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r)
  let Pb := Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool)
  -- Swap the order of sampling `xs` and `b`.
  have hvstar_swap : vStarDist z r s =
      Pb.bind fun b => (Cslib.Probability.PMF.iid pB (3 * s)).map fun xs => selectByBits xs b := by
    rw [vStarDist_eq_bind]
    ext o
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, pB, Pb]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun xs _ => sum_congr rfl fun b _ => by split_ifs <;> ring
  let Gb : Set (Fin (3 * s) → Bool) := {b | s ≤ #{j : Fin (3 * s) | b j = true}}
  have hcond_b : ∀ b : Fin (3 * s) → Bool,
      (Cslib.Probability.PMF.iid pB (3 * s)).map (fun xs => selectByBits xs b) =
        if b ∈ Gb then (vDist z r s).map some else PMF.pure none := by
    intro b
    have hlen : ((List.finRange (3 * s)).filter (fun j => b j)).length =
        #{j : Fin (3 * s) | b j = true} := by
      have hnd : (List.finRange (3 * s)).Nodup := List.nodup_finRange (3 * s)
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext j; simp
    by_cases hb : b ∈ Gb
    · simp only [hb, ↓reduceIte]
      have hsL : s ≤ ((List.finRange (3 * s)).filter (fun j => b j)).length := by
        rw [hlen]; exact hb
      let L := (List.finRange (3 * s)).filter (fun j => b j)
      have hndL : L.Nodup := (List.nodup_finRange (3 * s)).filter _
      let emb : Fin s ↪ Fin (3 * s) :=
        ⟨fun i => L[i.val]'(lt_of_lt_of_le i.isLt hsL), fun i₁ i₂ heq => by
          have := (List.Nodup.getElem_inj_iff hndL).1 heq
          exact Fin.ext this⟩
      have hsel : (fun xs : Fin (3 * s) → BitString n => selectByBits xs b) =
          some ∘ (fun xs i => xs (emb i)) := by
        funext xs
        simp only [selectByBits_eq, hsL, ↓reduceDIte, Function.comp_apply]
        rfl
      rw [hsel, ← PMF.map_comp, iid_map_comp_embedding pB emb, vDist_eq_iid_ball]
    · simp only [hb, ↓reduceIte]
      have hsL : ¬ s ≤ ((List.finRange (3 * s)).filter (fun j => b j)).length := by
        rw [hlen]; exact hb
      have hsel : (fun xs : Fin (3 * s) → BitString n => selectByBits xs b) =
          Function.const _ none := by
        funext xs; simp [selectByBits_eq, hsL]
      rw [hsel, PMF.map_const]
  -- Now compute `vStarDist` pointwise and show `filter (· ≠ none) = (vDist).map some`.
  have hvstar_some : ∀ u : Fin s → BitString n,
      vStarDist z r s (some u) = Pb.toOuterMeasure Gb * vDist z r s u := by
    intro u
    rw [hvstar_swap, PMF.bind_apply, tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype]
    simp_rw [hcond_b]
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ Gb
    · simp only [hb, ↓reduceIte, Set.indicator_of_mem]
      rw [Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective _)]
    · simp [hb, Set.indicator_of_notMem]
  have hvstar_none : vStarDist z r s none = Pb.toOuterMeasure Gbᶜ := by
    rw [hvstar_swap, PMF.bind_apply, tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype]
    simp_rw [hcond_b]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ Gb
    · simp [hb, PMF.map_apply]
    · simp [hb, Set.indicator_of_mem]
  have houter_ne_none : (vStarDist z r s).toOuterMeasure {o | o ≠ none} = Pb.toOuterMeasure Gb := by
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (vStarDist z r s) {o | o ≠
      none}
    have hcomp2 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal Pb Gb
    have hc1 : ({o : Option (Fin s → BitString n) | o ≠ none})ᶜ = {none} := by ext o; simp
    rw [hc1, PMF.toOuterMeasure_apply_singleton, hvstar_none] at hcomp
    have hne_top : Pb.toOuterMeasure Gbᶜ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hsum_eq := hcomp.trans hcomp2.symm
    rw [add_comm _ (Pb.toOuterMeasure Gbᶜ), add_comm (Pb.toOuterMeasure Gb)] at hsum_eq
    exact (ENNReal.add_right_inj hne_top).1 hsum_eq
  have hev : ∃ o ∈ ({o : Option (Fin s →
    BitString n) | o ≠ none}), o ∈ (vStarDist z r s).support := by
    have hpos : 0 < Pb.toOuterMeasure Gb := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      have h1 : (fun _ : Fin (3 * s) => true) ∈ Gb := by
        simp [Gb]; omega
      have hlt : 0 < Pb (fun _ => true) :=
        pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1
          (Cslib.Probability.PMF.mem_support_uniformOfFintype _))
      exact lt_of_lt_of_le hlt (by
        have := single_le_sum (f := fun b => Gb.indicator Pb b) (fun _ _ => zero_le)
          (mem_univ (fun _ => true))
        simpa [Set.indicator_of_mem h1] using this)
    have hmem : (fun _ : Fin s => z) ∈ (vDist z r s).support := by
      rw [PMF.mem_support_iff, vDist_eq_iid_ball, Cslib.Probability.PMF.iid_apply]
      have hz : z ∈ hammingBall z r := mem_hammingBall.2 (by simp)
      simp [Cslib.Probability.PMF.uniformOfFinset_apply, hz, ENNReal.natCast_ne_top]
    refine ⟨some (fun _ => z), by simp, ?_⟩
    rw [PMF.mem_support_iff, hvstar_some]
    exact mul_ne_zero hpos.ne' ((PMF.mem_support_iff _ _).1 hmem)
  have hfilt : (vStarDist z r s).filter {o | o ≠ none} hev = (vDist z r s).map some := by
    ext o
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, houter_ne_none]
    cases o with
    | none =>
        simp only [Set.mem_ofPred_eq, ne_eq, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem, zero_mul]
        symm; rw [PMF.map_apply]; simp
    | some u =>
        simp only [Set.mem_ofPred_eq, ne_eq, reduceCtorEq, not_false_eq_true,
          Set.indicator_of_mem, hvstar_some]
        rw [Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective _)]
        have hG0 : Pb.toOuterMeasure Gb ≠ 0 := by
          intro h0; rw [h0] at houter_ne_none
          rcases hev with ⟨o, ho, hsupp⟩
          have : (vStarDist z r s).toOuterMeasure {o | o ≠ none} = 0 := houter_ne_none
          have hle : vStarDist z r s o ≤ (vStarDist z r s).toOuterMeasure {o | o ≠ none} := by
            rw [← PMF.toOuterMeasure_apply_singleton]
            exact MeasureTheory.measure_mono (Set.singleton_subset_iff.2 ho)
          rw [this, nonpos_iff_eq_zero] at hle
          exact (PMF.mem_support_iff _ _).1 hsupp hle
        have hGtop : Pb.toOuterMeasure Gb ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
        rw [mul_comm (Pb.toOuterMeasure Gb), mul_assoc, ENNReal.mul_inv_cancel hG0 hGtop, mul_one]
  rw [dist_comm, ← hfilt, Cslib.Probability.PMF.dist_filter]
  have hc_eq : ({o : Option (Fin s → BitString n) | o ≠ none})ᶜ = {none} := by ext o; simp
  rw [hc_eq, PMF.toOuterMeasure_apply_singleton, hvstar_none]
  have hGb_compl : Pb.toOuterMeasure Gbᶜ =
      Pb.toOuterMeasure {b | selectByBits (fun _ => z) b = none} := by
    congr 1; ext b
    simp only [Set.mem_compl_iff, Gb, Set.mem_ofPred_eq, not_le, selectByBits_none_iff]
  rw [hGb_compl]
  exact prob_selectByBits_none_le hs (fun _ => z)

/-- For any nonempty `A ⊆ B`, filtering `3s` i.i.d. uniform draws from `B` to the first `s`
entries in `A` (conditioned on `≠ none`) yields `s` i.i.d. uniform draws from `A`. -/
private theorem selectByBits_iid_filter {α : Type*} [Finite α] [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) (hA : A.Nonempty) (s : ℕ) :
    let pB := Cslib.Probability.PMF.uniformOfFinset B (hA.mono hAB)
    let pA := Cslib.Probability.PMF.uniformOfFinset A hA
    let sel (xs : Fin (3 * s) → α) : Option (Fin s → α) :=
      let L := (List.finRange (3 * s)).filter (fun j => decide (xs j ∈ A))
      if h : s ≤ L.length then some (fun i => xs (L[i.val]'(lt_of_lt_of_le i.isLt h))) else none
    let μ := (Cslib.Probability.PMF.iid pB (3 * s)).map sel
    have hev : ∃ o ∈ ({o : Option (Fin s → α) | o ≠ none}), o ∈ μ.support := by
      rcases hA with ⟨a, ha⟩
      refine ⟨some (fun _ => a), by simp, ?_⟩
      rw [PMF.mem_support_map_iff]
      refine ⟨fun _ => a, ?_, ?_⟩
      · rw [PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply]
        simp [pB, Cslib.Probability.PMF.uniformOfFinset_apply, hAB ha, ENNReal.natCast_ne_top]
      · have hlen :
            ((List.finRange (3 * s)).filter (fun _ : Fin (3 * s) => decide (a ∈ A))).length =
            3 * s := by
          simp [ha]
        have hs3 : s ≤ 3 * s := by omega
        simp [sel, hlen, hs3]
    μ.filter {o | o ≠ none} hev = (Cslib.Probability.PMF.iid pA s).map some := by
  classical
  let _ := Fintype.ofFinite α
  intro pB pA sel μ hev
  -- First show `μ (some u)` is constant over `u ∈ A^s` and `0` outside `A^s`.
  have hconst : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ u : Fin s → α,
      μ (some u) = if ∀ i, u i ∈ A then c else 0 := by
    -- Fiber cardinality for a fixed `u ∈ A^s`: partition by accepted index set `T ⊆ Fin (3*s)`.
    let fibCount (T : Finset (Fin (3 * s))) : ℕ :=
      A.card ^ (T.card - s) * (B \ A).card ^ (3 * s - T.card)
    let C : ℕ := ∑ T ∈ (univ : Finset (Finset (Fin (3 * s)))).filter (fun T => s ≤ T.card),
      fibCount T
    have hC_pos : 0 < C := by
      have hmem : (univ : Finset (Fin (3 * s))) ∈
          (univ : Finset (Finset (Fin (3 * s)))).filter (fun T => s ≤ T.card) := by
        simp; omega
      have hterm : 0 < fibCount univ := by
        simp only [fibCount, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
        exact pow_pos (card_pos.2 hA) _
      exact lt_of_lt_of_le hterm (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    have hcard_u : ∀ u : Fin s → α, (∀ i, u i ∈ A) →
        #{xs : Fin (3 * s) → α | (∀ j, xs j ∈ B) ∧ sel xs = some u} = C := by
      intro u hu
      let S_u := univ.filter fun xs : Fin (3 * s) → α => (∀ j, xs j ∈ B) ∧ sel xs = some u
      let acc (xs : Fin (3 * s) → α) : Finset (Fin (3 * s)) := univ.filter fun j => xs j ∈ A
      have hpart : S_u =
        ((univ : Finset (Finset (Fin (3 * s)))).filter (fun T => s ≤ T.card)).biUnion
          fun T => S_u.filter fun xs => acc xs = T := by
        ext xs
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · intro hxs
          refine ⟨acc xs, ?_, hxs, rfl⟩
          have hsel := (mem_filter.1 hxs).2.2
          simp only [sel] at hsel
          have hlen : ((List.finRange (3 * s)).filter (fun j => decide (xs j ∈ A))).length =
              (acc xs).card := by
            have hnd := List.nodup_finRange (3 * s)
            rw [← List.toFinset_card_of_nodup (hnd.filter _)]
            congr 1; ext j; simp [acc]
          split_ifs at hsel with h
          omega
        · rintro ⟨_, _, hxs, _⟩; exact hxs
      change S_u.card = C
      rw [hpart, card_biUnion (fun T₁ _ T₂ _ hne =>
        disjoint_filter.2 fun _ _ h1 h2 => hne (h1.symm.trans h2))]
      refine sum_congr rfl fun T hT => ?_
      have hsT : s ≤ T.card := (mem_filter.1 hT).2
      let L_T := (List.finRange (3 * s)).filter (fun j => decide (j ∈ T))
      have hlenT : L_T.length = T.card := by
        have hnd := List.nodup_finRange (3 * s)
        rw [← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1; ext j; simp
      have hsLT : s ≤ L_T.length := by rw [hlenT]; exact hsT
      have hndLT : L_T.Nodup := (List.nodup_finRange (3 * s)).filter _
      let embT : Fin s ↪ Fin (3 * s) :=
        ⟨fun i => L_T[i.val]'(lt_of_lt_of_le i.isLt hsLT), fun i₁ i₂ heq =>
          Fin.ext ((List.Nodup.getElem_inj_iff hndLT).1 heq)⟩
      let S1 : Finset (Fin (3 * s)) := univ.image embT
      have hS1_sub : S1 ⊆ T := by
        intro j hj
        rcases mem_image.1 hj with ⟨i, -, rfl⟩
        have hm : L_T[i.val]'(lt_of_lt_of_le i.isLt hsLT) ∈ L_T := List.getElem_mem _
        exact of_decide_eq_true (List.mem_filter.1 hm).2
      have hS1_card : S1.card = s := by
        rw [card_image_of_injective _ embT.injective, card_univ, Fintype.card_fin]
      -- Identify `S_u.filter (acc · = T)` with functions specifying `T \ S1 → A` and `Tᶜ → B \ A`.
      have hfib_eq : S_u.filter (fun xs => acc xs = T) =
          univ.filter fun xs : Fin (3 * s) → α =>
            (∀ i : Fin s, xs (embT i) = u i) ∧
            (∀ j ∈ T \ S1, xs j ∈ A) ∧
            (∀ j ∈ Tᶜ, xs j ∈ B \ A) := by
        ext xs
        simp only [mem_filter, mem_univ, true_and, S_u, acc]
        constructor
        · rintro ⟨⟨hB, hsel⟩, hacc⟩
          have hL_eq : (List.finRange (3 * s)).filter (fun j => decide (xs j ∈ A)) = L_T := by
            refine List.filter_congr fun j _ => ?_
            have : j ∈ univ.filter (fun k => xs k ∈ A) ↔ j ∈ T := by rw [hacc]
            simp only [mem_filter, mem_univ, true_and] at this
            simp [this]
          simp only [sel, hL_eq, hsLT, ↓reduceDIte, Option.some.injEq] at hsel
          refine ⟨fun i => congrFun hsel i, fun j hj => ?_, fun j hj => ?_⟩
          · have hjT : j ∈ T := (mem_sdiff.1 hj).1
            rw [← hacc] at hjT; exact (mem_filter.1 hjT).2
          · have hjT : j ∉ T := mem_compl.1 hj
            rw [← hacc] at hjT
            exact mem_sdiff.2 ⟨hB j, by simpa using hjT⟩
        · rintro ⟨h1, h2, h3⟩
          have hacc : (univ.filter fun j : Fin (3 * s) => xs j ∈ A) = T := by
            ext j
            simp only [mem_filter, mem_univ, true_and]
            by_cases hj : j ∈ T
            · simp only [hj, iff_true]
              by_cases hj1 : j ∈ S1
              · rcases mem_image.1 hj1 with ⟨i, -, rfl⟩; rw [h1 i]; exact hu i
              · exact h2 j (mem_sdiff.2 ⟨hj, hj1⟩)
            · simp only [hj, iff_false]
              exact (mem_sdiff.1 (h3 j (mem_compl.2 hj))).2
          have hB : ∀ j, xs j ∈ B := fun j => by
            by_cases hj : j ∈ T
            · rw [← hacc] at hj; exact hAB (mem_filter.1 hj).2
            · exact (mem_sdiff.1 (h3 j (mem_compl.2 hj))).1
          have hL_eq : (List.finRange (3 * s)).filter (fun j => decide (xs j ∈ A)) = L_T := by
            refine List.filter_congr fun j _ => ?_
            have : j ∈ univ.filter (fun k => xs k ∈ A) ↔ j ∈ T := by rw [hacc]
            simp only [mem_filter, mem_univ, true_and] at this
            simp [this]
          refine ⟨⟨hB, ?_⟩, hacc⟩
          simp only [sel, hL_eq, hsLT, ↓reduceDIte, Option.some.injEq]
          funext i; exact h1 i
      rw [hfib_eq]
      -- Biject with `((T \ S1) → A) × (Tᶜ → B \ A)`.
      let P1 (j : Fin (3 * s)) : Prop := j ∈ T \ S1
      let P2 (j : Fin (3 * s)) : Prop := j ∈ Tᶜ
      have hcard_bij : (univ.filter fun xs : Fin (3 * s) → α =>
          (∀ i : Fin s, xs (embT i) = u i) ∧ (∀ j ∈ T \ S1, xs j ∈ A) ∧
          (∀ j ∈ Tᶜ, xs j ∈ B \ A)).card =
          (Fintype.piFinset (fun _ : {j // j ∈ T \ S1} => A) ×ˢ
           Fintype.piFinset (fun _ : {j // j ∈ Tᶜ} => B \ A)).card := by
        refine Finset.card_bij
          (fun xs _ => (fun j => xs j.1, fun j => xs j.1))
          (fun xs hxs => by
            simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset] at hxs ⊢
            exact ⟨fun j => hxs.2.1 j.1 j.2, fun j => hxs.2.2 j.1 j.2⟩)
          (fun xs₁ hxs₁ xs₂ hxs₂ heq => by
            simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hxs₁ hxs₂ heq
            funext j
            by_cases hj : j ∈ T
            · by_cases hj1 : j ∈ S1
              · rcases mem_image.1 hj1 with ⟨i, -, rfl⟩
                rw [hxs₁.1 i, hxs₂.1 i]
              · exact congrFun heq.1 ⟨j, mem_sdiff.2 ⟨hj, hj1⟩⟩
            · exact congrFun heq.2 ⟨j, mem_compl.2 hj⟩)
          (fun q hq => by
            simp only [mem_product, Fintype.mem_piFinset] at hq
            let xs : Fin (3 * s) → α := fun j =>
              if hT1 : j ∈ T then
                if h1 : j ∈ S1 then u (mem_image.1 h1).choose
                else q.1 ⟨j, mem_sdiff.2 ⟨hT1, h1⟩⟩
              else q.2 ⟨j, mem_compl.2 hT1⟩
            refine ⟨xs, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
            · intro i
              have hiS1 : embT i ∈ S1 := mem_image_of_mem embT (mem_univ i)
              have hiT : embT i ∈ T := hS1_sub hiS1
              have hch := (mem_image.1 hiS1).choose_spec.2
              simp only [xs, hiT, hiS1, ↓reduceDIte]
              rw [embT.injective hch]
            · intro j hj
              have hjT := (mem_sdiff.1 hj).1
              have hj1 := (mem_sdiff.1 hj).2
              simp only [xs, hjT, hj1, ↓reduceDIte]
              exact hq.1 ⟨j, hj⟩
            · intro j hj
              have hjT := mem_compl.1 hj
              simp only [xs, hjT, ↓reduceDIte]
              exact hq.2 ⟨j, hj⟩
            · ext j
              · have hjT := (mem_sdiff.1 j.2).1
                have hj1 := (mem_sdiff.1 j.2).2
                simp [xs, hjT, hj1]
              · have hjT := mem_compl.1 j.2
                simp [xs, hjT])
      rw [hcard_bij, card_product, Fintype.card_piFinset, Fintype.card_piFinset,
        prod_const, prod_const, card_univ, card_univ, Fintype.card_coe, Fintype.card_coe,
        card_sdiff, inter_eq_left.2 hS1_sub, hS1_card, card_compl, Fintype.card_fin]
    refine ⟨(C : ℝ≥0∞) * (((B.card : ℝ≥0∞)⁻¹) ^ (3 * s)), ?_, fun u => ?_⟩
    · refine mul_ne_zero (by exact_mod_cast hC_pos.ne')
        (pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
    · rw [PMF.map_apply, tsum_fintype]
      by_cases hu : ∀ i, u i ∈ A
      · rw [show (if ∀ i, u i ∈ A then (C : ℝ≥0∞) * (((B.card : ℝ≥0∞)⁻¹) ^ (3 * s)) else 0) =
            (C : ℝ≥0∞) * (((B.card : ℝ≥0∞)⁻¹) ^ (3 * s)) from by simp [hu]]
        have hrew : ∀ xs : Fin (3 * s) → α,
            (if some u = sel xs then Cslib.Probability.PMF.iid pB (3 * s) xs else 0) =
              if (∀ j, xs j ∈ B) ∧ sel xs = some u then ((B.card : ℝ≥0∞)⁻¹) ^ (3 * s) else 0 := by
          intro xs
          rw [Cslib.Probability.PMF.iid_apply]
          by_cases hBxs : ∀ j, xs j ∈ B
          · by_cases hs : sel xs = some u
            · simp [hs, pB, Cslib.Probability.PMF.uniformOfFinset_apply, hBxs]
            · have hs' : some u ≠ sel xs := Ne.symm hs
              simp [hs, hs']
          · have ⟨j, hj⟩ : ∃ j, xs j ∉ B := by by_contra h; push Not at h; exact hBxs h
            have h0 : (∏ k : Fin (3 * s), pB (xs k)) = 0 :=
              prod_eq_zero (mem_univ j) (by simp [pB, Cslib.Probability.PMF.uniformOfFinset_apply,
                hj])
            simp [hBxs, h0]
        trans ∑ xs : Fin (3 * s) → α,
            if (∀ j, xs j ∈ B) ∧ sel xs = some u then ((B.card : ℝ≥0∞)⁻¹) ^ (3 * s) else 0
        · exact sum_congr rfl fun xs _ => by convert hrew xs
        · rw [← sum_filter, sum_const, nsmul_eq_mul, hcard_u u hu]
      · rw [show (if ∀ i, u i ∈ A then (C : ℝ≥0∞) * (((B.card : ℝ≥0∞)⁻¹) ^ (3 * s)) else 0) = 0
            from by simp [hu]]
        refine sum_eq_zero fun xs _ => ?_
        split_ifs with hs
        · exfalso; apply hu; intro i
          simp only [sel] at hs
          split_ifs at hs with hlen
          simp only [Option.some.injEq] at hs
          have hi_eq := congrFun hs i
          have hm : ((List.finRange (3 * s)).filter (fun j => decide (xs j ∈ A)))[i.val]'
              (lt_of_lt_of_le i.isLt hlen) ∈
              (List.finRange (3 * s)).filter (fun j => decide (xs j ∈ A)) := List.getElem_mem _
          rw [hi_eq]
          exact of_decide_eq_true (List.mem_filter.1 hm).2
        · rfl
  rcases hconst with ⟨c, hc0, hc_eq⟩
  have houter : μ.toOuterMeasure {o | o ≠ none} = ((A.card : ℝ≥0∞) ^ s) * c := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ o : Option (Fin s → α), ({o | o ≠ none} : Set _).indicator μ o) =
        ∑ u : Fin s → α, μ (some u) := by
      rw [Fintype.sum_option]; simp [Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [hsum]
    simp_rw [hc_eq, ← sum_filter]
    have hf : (univ.filter fun u : Fin s → α => ∀ i, u i ∈ A) =
        Fintype.piFinset (fun _ : Fin s => A) := by ext u; simp [Fintype.mem_piFinset]
    rw [hf, sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have hc_top : c ≠ ⊤ := by
    intro htop
    rcases hA with ⟨a, ha⟩
    exact PMF.apply_ne_top μ (some (fun _ => a)) (by simpa [ha, htop] using hc_eq (fun _ => a))
  ext o
  rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, houter]
  cases o with
  | none =>
      simp only [Set.mem_ofPred_eq, ne_eq, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, zero_mul]
      symm; rw [PMF.map_apply]; simp
  | some u =>
      simp only [Set.mem_ofPred_eq, ne_eq, reduceCtorEq, not_false_eq_true,
        Set.indicator_of_mem, hc_eq]
      rw [Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective _),
        Cslib.Probability.PMF.iid_apply]
      by_cases hu : ∀ i, u i ∈ A
      · have hprodA : (∏ i : Fin s, pA (u i)) = ((A.card : ℝ≥0∞)⁻¹) ^ s := by
          calc (∏ i : Fin s, pA (u i))
              = ∏ _i : Fin s, (A.card : ℝ≥0∞)⁻¹ :=
                prod_congr rfl fun i _ => by
                  simp only [pA, Cslib.Probability.PMF.uniformOfFinset_apply, hu i, ↓reduceIte]
            _ = ((A.card : ℝ≥0∞)⁻¹) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
        have hite : (if ∀ i, u i ∈ A then c else 0) = c := by simp [hu]
        rw [hite, hprodA]
        have hA0 : ((A.card : ℝ≥0∞) ^ s) ≠ 0 :=
          pow_ne_zero s (by exact_mod_cast (card_pos.2 hA).ne')
        have hAtop : ((A.card : ℝ≥0∞) ^ s) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
        rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAtop), mul_comm (((A.card : ℝ≥0∞) ^ s)⁻¹),
          ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul, ENNReal.inv_pow]
      · simp only [hu, ↓reduceIte, zero_mul]
        have ⟨i, hi⟩ : ∃ i, u i ∉ A := by by_contra h; push Not at h; exact hu h
        symm
        exact prod_eq_zero (mem_univ i)
          (by simp [pA, Cslib.Probability.PMF.uniformOfFinset_apply, hi])

/-- Joint distance between `(w, ζs, a)` and `(w*, ζs, a)` equals `Pr[w* = none]`
(`sections/Boolean-lower-bound.tex:530, 583-586`). -/
theorem dist_wJointDist_wStarJointDist_eq {n r t s : ℕ} (hr : 1 ≤ r) (z : BitString n) :
    dist ((wJointDist z r t s hr).map fun p => (some p.1, p.2)) (wStarJointDist z r t s) =
      ((wStarDist z r t s).toOuterMeasure {none}).toReal := by
  classical
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  let Pζa := Pζ.bind fun ζs => Pa.map fun a => (ζs, a)
  let pB := Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r)
  let wCond (p : (Fin t → BitString n) × (BitString t → Bool)) : PMF (Fin s → BitString n) :=
    sampleDist (noFunction z p.1 p.2 r) (noFunction_satisfyingSet_nonempty z p.1 p.2 hr) s
  let wStarCond (p : (Fin t → BitString n) × (BitString t → Bool)) :
      PMF (Option (Fin s → BitString n)) :=
    (Cslib.Probability.PMF.iid pB (3 * s)).map
      fun xs => selectByBits xs (fun j => noFunction z p.1 p.2 r (xs j))
  -- Express both joint distributions via `Pζa.bind (fun p => (f p).map (p, ·))` after `Prod.swap`.
  have hL : ((wJointDist z r t s hr).map fun q => (some q.1, q.2)).map Prod.swap =
      Pζa.bind fun p => ((wCond p).map some).map (p, ·) := by
    simp only [wJointDist_eq_bind, Pζa, wCond, Pζ, Pa, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def, Prod.swap]
  have hR : (wStarJointDist z r t s).map Prod.swap =
      Pζa.bind fun p => (wStarCond p).map (p, ·) := by
    ext ⟨⟨ζs, a⟩, o⟩
    simp only [wStarJointDist_eq_bind, Pζa, wStarCond, Pζ, Pa, pB, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.swap, PMF.bind_apply, PMF.map_apply,
      tsum_fintype]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ζs' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    refine sum_congr rfl fun xs _ => by split_ifs <;> ring
  rw [← Cslib.Probability.PMF.dist_map_of_injective _ _ Prod.swap_injective, hL, hR,
    Cslib.Probability.PMF.dist_bind_pair]
  have hpt : ∀ p : (Fin t → BitString n) × (BitString t → Bool),
      dist ((wCond p).map some) (wStarCond p) = ((wStarCond p).toOuterMeasure {none}).toReal := by
    intro p
    have hsub := noFunction_satisfyingSet_subset_hammingBall z p.1 p.2 r
    have hne := noFunction_satisfyingSet_nonempty z p.1 p.2 hr
    have hsel_eq : wStarCond p = (Cslib.Probability.PMF.iid pB (3 * s)).map
        (fun xs =>
          let L := (List.finRange (3 * s)).filter
            (fun j => decide (xs j ∈ satisfyingSet (noFunction z p.1 p.2 r)))
          if h : s ≤ L.length then
            some (fun i : Fin s => xs (L[i.val]'(lt_of_lt_of_le i.isLt h)))
          else none) := by
      dsimp only [wStarCond]
      simp only [selectByBits_eq]
      congr 1; funext xs
      have hL : (List.finRange (3 * s)).filter (fun j => noFunction z p.1 p.2 r (xs j)) =
          (List.finRange (3 * s)).filter
            (fun j => decide (xs j ∈ satisfyingSet (noFunction z p.1 p.2 r))) :=
        List.filter_congr fun j _ => by simp [mem_satisfyingSet]
      simp only [hL]
    have hfilt := selectByBits_iid_filter hsub hne s
    dsimp only at hfilt
    have hfilt' : ∃ o ∈ ({o : Option (Fin s → BitString n) | o ≠ none}),
        o ∈ (wStarCond p).support := by
      rcases hne with ⟨a, ha⟩
      refine ⟨some (fun _ => a), by simp, ?_⟩
      rw [hsel_eq, PMF.mem_support_map_iff]
      refine ⟨fun _ => a, ?_, ?_⟩
      · rw [PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply]
        simp [pB, Cslib.Probability.PMF.uniformOfFinset_apply, hsub ha, ENNReal.natCast_ne_top]
      · have hlen :
            ((List.finRange (3 * s)).filter
              (fun _ : Fin (3 * s) => decide (a ∈ satisfyingSet (noFunction z p.1 p.2 r)))).length =
            3 * s := by simp [ha]
        have hs3 : s ≤ 3 * s := by omega
        simp [hlen, hs3]
    have hfilt_eq : (wStarCond p).filter {o | o ≠ none} hfilt' = (wCond p).map some := by
      rw [show wCond p = Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFinset (satisfyingSet (noFunction z p.1 p.2 r)) hne) s
          from sampleDist_eq_iid _ _ _, ← hfilt]
      ext o
      simp only [PMF.filter_apply, hsel_eq, pB]
    rw [dist_comm, ← hfilt_eq, Cslib.Probability.PMF.dist_filter]
    have hc : ({o : Option (Fin s → BitString n) | o ≠ none})ᶜ = {none} := by ext o; simp
    rw [hc]
  simp_rw [hpt]
  -- Now equate `∑ p, Pζa p * (wStarCond p none)` with `(wStarDist z r t s none)`.
  have hsum_eq : (∑ p, (Pζa p).toReal * ((wStarCond p).toOuterMeasure {none}).toReal) =
      ((wStarDist z r t s).toOuterMeasure {none}).toReal := by
    have hmap_eq : wStarDist z r t s = Pζa.bind wStarCond := by
      have h1 : wStarDist z r t s = ((wStarJointDist z r t s).map Prod.swap).map Prod.snd := by
        rw [wStarDist_eq_map_fst, PMF.map_comp]; rfl
      rw [h1, hR, PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
      rw [PMF.map_comp]
      exact PMF.map_id (wStarCond p)
    rw [hmap_eq, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  exact hsum_eq

/-! ### XOR-Invariance of Sample Distributions -/

private theorem iid_map_xor {n s : ℕ} (p : PMF (BitString n)) (z : BitString n) :
    Cslib.Probability.PMF.iid (p.map (xorEquiv z)) s =
      (Cslib.Probability.PMF.iid p s).map (fun u i => xorBitString (u i) z) := by
  classical
  ext u
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.iid_apply,
    sum_eq_single (fun i => xorBitString (u i) z)]
  · simp only [xorBitString_cancel_right, ↓reduceIte, Cslib.Probability.PMF.iid_apply]
    refine prod_congr rfl fun i _ => ?_
    rw [PMF.map_apply, tsum_fintype, sum_eq_single (xorBitString (u i) z)]
    · simp
    · intro y _ hy
      have hne : u i ≠ xorBitString y z := fun h => hy (by rw [h]; simp)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · intro v _ hv
    have hne : u ≠ fun i => xorBitString (v i) z := by
      intro h; apply hv; funext i; rw [h]; simp
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

theorem uDist_eq_map_xor {n r s : ℕ} (hr : r ≤ n) (z : BitString n) :
    uDist z r s hr = (uDist (zeroBitString n) r s hr).map (fun u i => xorBitString (u i) z) := by
  classical
  have h1 : Cslib.Probability.PMF.uniformOfFinset (hammingSphere z r)
    (hammingSphere_nonempty z hr) =
      (Cslib.Probability.PMF.uniformOfFinset (hammingSphere (zeroBitString n) r)
        (hammingSphere_nonempty (zeroBitString n) hr)).map (xorEquiv z) := by
    ext x
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, PMF.map_apply, tsum_fintype,
      card_hammingSphere]
    rw [sum_eq_single (xorBitString x z)]
    · rw [Cslib.Probability.PMF.uniformOfFinset_apply, card_hammingSphere]
      simp [mem_hammingSphere, hammingDist_eq_hammingDist_xor_zero]
    · intro y _ hy
      have hne : x ≠ xorBitString y z := fun h => hy (by rw [h]; simp)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  rw [uDist_eq_iid, uDist_eq_iid, h1, iid_map_xor]

theorem vDist_eq_map_xor {n r s : ℕ} (z : BitString n) :
    vDist z r s = (vDist (zeroBitString n) r s).map (fun u i => xorBitString (u i) z) := by
  classical
  have h1 : Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r) =
      (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
        (hammingBall_nonempty (zeroBitString n) r)).map (xorEquiv z) := by
    ext x
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, PMF.map_apply, tsum_fintype]
    rw [sum_eq_single (xorBitString x z)]
    · rw [Cslib.Probability.PMF.uniformOfFinset_apply, card_hammingBall, card_hammingBall]
      simp [mem_hammingBall, hammingDist_eq_hammingDist_xor_zero]
    · intro y _ hy
      have hne : x ≠ xorBitString y z := fun h => hy (by rw [h]; simp)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  rw [vDist_eq_iid_ball, vDist_eq_iid_ball, h1, iid_map_xor]

theorem wJointDist_eq_map_xor {n r t s : ℕ} (hr : 1 ≤ r) (z : BitString n) :
    wJointDist z r t s hr = (wJointDist (zeroBitString n) r t s hr).map
      (fun p => (fun i => xorBitString (p.1 i) z, p.2)) := by
  classical
  simp only [wJointDist_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ζs _ => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  have hset : satisfyingSet (noFunction z ζs a r) =
      (satisfyingSet (noFunction (zeroBitString n) ζs a r)).map (xorEquiv z).toEmbedding := by
    ext x
    simp only [mem_satisfyingSet, Finset.mem_map, Equiv.coe_toEmbedding, xorEquiv_apply]
    have hcomp := congrFun (noFunction_comp_xor (zeroBitString n) z ζs a r) x
    simp only [xorBitString_zero_left] at hcomp
    constructor
    · intro hx
      refine ⟨xorBitString x z, ?_, xorBitString_cancel_right x z⟩
      have h2 := congrFun (noFunction_comp_xor z z ζs a r) (xorBitString x z)
      simp only [xorBitString_self, xorBitString_cancel_right] at h2
      rwa [← h2]
    · rintro ⟨y, hy, rfl⟩
      simp only [xorBitString_cancel_right] at hcomp
      rwa [← hcomp]
  have h1 : Cslib.Probability.PMF.uniformOfFinset (satisfyingSet (noFunction z ζs a r))
      (noFunction_satisfyingSet_nonempty z ζs a hr) =
      (Cslib.Probability.PMF.uniformOfFinset (satisfyingSet (noFunction (zeroBitString n) ζs a r))
        (noFunction_satisfyingSet_nonempty (zeroBitString n) ζs a hr)).map (xorEquiv z) := by
    ext x
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, PMF.map_apply, tsum_fintype,
      hset, card_map]
    rw [sum_eq_single (xorBitString x z)]
    · rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      simp
    · intro y _ hy
      have hne : x ≠ xorBitString y z := fun h => hy (by rw [h]; simp)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  have hsample : sampleDist (noFunction z ζs a r) (noFunction_satisfyingSet_nonempty z ζs a hr) s =
      (sampleDist (noFunction (zeroBitString n) ζs a r)
        (noFunction_satisfyingSet_nonempty (zeroBitString n) ζs a hr) s).map
        (fun u i => xorBitString (u i) z) := by
    rw [sampleDist_eq_iid, sampleDist_eq_iid, h1, iid_map_xor]
  rw [hsample, PMF.map_comp]; rfl

/-! ### Good Event on `(xs, ζs)`, Claim 6 (`claim:hehe2`), Claim 7, and Lemma 5 -/

/-- Explicit error bound for the good event `G_0(xs, ζs)` in Section 3.2. -/
noncomputable def sampleGoodEventError (n : ℕ) : ℝ :=
  3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)) +
  (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 3 : ℝ) *
    (1 / 4 : ℝ) ^ ((radiusParam n) ^ 2 / n) +
  (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (hyperplaneParam n)

theorem sampleGoodEventError_eq (n : ℕ) :
    sampleGoodEventError n =
      3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)) +
      (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 3 : ℝ) *
        (1 / 4 : ℝ) ^ ((radiusParam n) ^ 2 / n) +
      (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (hyperplaneParam n) := by rfl

/-- `sampleGoodEventError n → 0` as `n → ∞`. -/
theorem tendsto_sampleGoodEventError_zero : Tendsto sampleGoodEventError atTop (𝓝 0) := by
  unfold sampleGoodEventError
  have h1 : Tendsto (fun n : ℕ =>
      3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h6 := (tendsto_deltaParam_mul_sampleParam_zero).const_mul (6 : ℝ)
    refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using h6)
    · filter_upwards [eventually_radiusParam_bounds] with n hrb
      have hr : (radiusParam n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show radiusParam n ≤ n by omega)
      have : (0 : ℝ) < (n : ℝ) - (radiusParam n : ℝ) + 1 := by linarith
      positivity
    · filter_upwards [eventually_radiusParam_bounds, eventually_ge_atTop 2] with n hrb hn
      have hr_le := radiusParam_le_deltaParam_mul n
      have hnr : (n : ℝ) / 2 ≤ (n : ℝ) - (radiusParam n : ℝ) + 1 := by
        have : (10 : ℝ) * (radiusParam n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrb.2
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hδ_nn : 0 ≤ deltaParam n := (deltaParam_pos (by omega)).le
      calc 3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1))
          ≤ 3 * (sampleParam n : ℝ) * ((deltaParam n * (n : ℝ)) / ((n : ℝ) / 2)) := by gcongr
        _ = 6 * (deltaParam n * (sampleParam n : ℝ)) := by field_simp; ring
  have h2 : Tendsto (fun n : ℕ =>
      (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 3 : ℝ) *
        (1 / 4 : ℝ) ^ ((radiusParam n) ^ 2 / n)) atTop (𝓝 0) := by
    have hdecay : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊)
        atTop (𝓝 0) := by
      have hexp := tendsto_exp_neg_rpow_mul_rpow_zero (a := (0.5 : ℝ)) (by norm_num) (2 : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
        (by simpa [mul_zero] using hexp.const_mul (4 * Real.exp 1))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hfl : (n : ℝ) ^ (0.5 : ℝ) - 1 ≤ (⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (0.5 : ℝ))]
      have h14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.exp (-1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hpow1 : (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ ≤
          Real.exp (-1) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ := pow_le_pow_left₀ (by norm_num) h14 _
      have hpow2 : Real.exp (-1) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ =
          Real.exp (-(⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hpow3 : Real.exp (-(⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ : ℝ)) ≤
          Real.exp (1) * Real.exp (-(n : ℝ) ^ (0.5 : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have hnpow : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [hnpow]
      calc (n : ℝ) ^ (2 : ℝ) * (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊
          ≤ (n : ℝ) ^ (2 : ℝ) * (Real.exp 1 * Real.exp (-(n : ℝ) ^ (0.5 : ℝ))) := by
            gcongr; exact hpow1.trans (hpow2.trans_le hpow3)
        _ ≤ 4 * Real.exp 1 * (Real.exp (-(n : ℝ) ^ (0.5 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) := by
            have : (0 : ℝ) ≤
              Real.exp 1 * (Real.exp (-(n : ℝ) ^ (0.5 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) := by
              positivity
            linarith
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (by convert hdecay.const_mul (6 : ℝ); ring)
    filter_upwards [eventually_radiusParam_sq_div_n_ge, eventually_ge_atTop 16] with n hsq hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hs_le_n : 3 * sampleParam n ≤ n := by
      have hlog : 4 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
        have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        rw [this]; exact_mod_cast hn
      have hll : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this]; exact hlog
      have hlog_le : Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hn_pos
        have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          rw [one_div, Real.log_inv] at h; linarith
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith
      have hs := sampleParam_le_exact (n := n) (by omega)
      have hstep : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
          0.05 * Real.logb 2 (n : ℝ) / 2 := by gcongr
      have : (3 * sampleParam n : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hch : (((3 * sampleParam n).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h2 : (3 * sampleParam n).choose 2 * 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
        calc 3 * sampleParam n * (3 * sampleParam n - 1)
            ≤ n * n := Nat.mul_le_mul hs_le_n ((Nat.sub_le _ _).trans hs_le_n)
          _ = n ^ 2 := by ring
      have hR : (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
      linarith
    have hm_ge : ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ ≤ (radiusParam n) ^ 2 / n := by
      have hdiv : (radiusParam n : ℝ) ^ 2 / (n : ℝ) < (((radiusParam n) ^ 2 / n : ℕ) : ℝ) + 1 := by
        have hnat : (radiusParam n) ^ 2 < ((radiusParam n) ^ 2 / n + 1) * n := by
          have hdm := Nat.div_add_mod ((radiusParam n) ^ 2) n
          have hml := Nat.mod_lt ((radiusParam n) ^ 2) (by omega : 0 < n)
          linarith
        have hR : (radiusParam n : ℝ) ^ 2 < ((((radiusParam n) ^ 2 / n : ℕ) : ℝ) +
          1) * (n : ℝ) := by
          exact_mod_cast hnat
        exact (div_lt_iff₀ hn_pos).2 hR
      have hlt : ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ < (radiusParam n) ^ 2 / n + 1 := by
        rw [Nat.floor_lt (by positivity)]
        push_cast
        linarith
      omega
    have hpow_le : (1 / 4 : ℝ) ^ ((radiusParam n) ^ 2 / n) ≤ (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge
    calc (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 3 : ℝ) *
            (1 / 4 : ℝ) ^ ((radiusParam n) ^ 2 / n)
        ≤ ((n : ℝ) ^ 2 / 2) * (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ := by gcongr
      _ ≤ 6 * ((n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊) := by
            have : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ ⌊(n : ℝ) ^ (0.5 : ℝ)⌋₊ := by positivity
            linarith
  have h3 := tendsto_hyperplane_collision_zero
  simpa using (h1.add h2).add h3

end Papers.arxiv_2511_06171
