module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Flip
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partitioning Lemma, Real Block Sensitivity, and Bernstein Degree-1 Bound

Formalizes the partitioning lemma (Lemma 23), the real block sensitivity upper bound
(Lemma 24 / Theorem 12), and Bernstein's deterministic `L¹` degree-1 Fourier bound used in the
main junta theorems of `lipics-itcs-2025-17`:

* `lemma23_balanced_partition`: any sequence of nonnegative weights bounded by `A / (2 L)` can be
  partitioned into `L` buckets each of weight at least `A / (2 L)`.
* `lemma24_realBlockSensitivity_le`, `theorem12_realBlockSensitivity_le_six_mul_sq`:
  `realBlockSensitivity f ≤ 4 * d² ≤ 6 * d²` for `[0, 1]`-valued functions of degree at most `d`.
* `sum_abs_fourierCoeff_singleton_le_half_deg`: for any `[0, 1]`-valued `g` of degree at most `d`,
  any subset `U`, and any fixing `y`, `∑_{j ∈ U} |ĝ_y({j})| ≤ d / 2`.
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset Polynomial
open scoped BigOperators

public section

/-! ### Lemma 23: Balanced partitioning of bounded nonnegative weights -/

/-- **Lemma 23**: given nonnegative weights `a : ι → ℝ` with total `A = ∑ i, a i` and
`∀ i, a i ≤ A / (2 L)` for `1 ≤ L`, there exists a partition `part : ι → Fin L` such that every
bucket has weight at least `A / (2 L)`. -/
public theorem lemma23_balanced_partition {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {L : ℕ} (hL : 1 ≤ L)
    (hle : ∀ i, a i ≤ (∑ j, a j) / (2 * L)) :
    ∃ part : ι → Fin L, ∀ b : Fin L, (∑ i, a i) / (2 * L) ≤ ∑ i with part i = b, a i := by
  let A : ℝ := ∑ i, a i
  let T : ℝ := A / (2 * L)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · refine ⟨fun _ => ⟨0, hL⟩, fun b => ?_⟩
    have hT0 : T = 0 := by simp [T, ← hA_eq]
    change T ≤ _
    rw [hT0]
    exact Finset.sum_nonneg fun i _ => ha i
  · classical
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hT_pos : 0 < T := div_pos hA_pos (by positivity)
    let bucketSum (part : ι → Fin L) (b : Fin L) : ℝ := ∑ i with part i = b, a i
    let deficit (part : ι → Fin L) : ℝ := ∑ b : Fin L, max (T - bucketSum part b) 0
    obtain ⟨part, -, hmin⟩ :=
      Finset.univ.exists_min_image deficit ⟨fun _ => ⟨0, hL⟩, Finset.mem_univ _⟩
    refine ⟨part, fun b => ?_⟩
    by_contra hlt
    push Not at hlt
    have hsum_buckets (p : ι → Fin L) : ∑ c : Fin L, bucketSum p c = A := by
      simp only [bucketSum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq Finset.univ (p i) (fun _ => a i)]
      simp
    have hexists_heavy : ∃ b₁ : Fin L, 2 * T < bucketSum part b₁ := by
      by_contra hnone
      push Not at hnone
      have hsum_le : ∑ c : Fin L, bucketSum part c < T + ((L : ℝ) - 1) * (2 * T) := by
        rw [← Finset.add_sum_erase Finset.univ (fun c => bucketSum part c) (Finset.mem_univ b)]
        have herase : ∑ c ∈ Finset.univ.erase b, bucketSum part c ≤ ((L : ℝ) - 1) * (2 * T) := by
          calc ∑ c ∈ Finset.univ.erase b, bucketSum part c
              ≤ ∑ _c ∈ Finset.univ.erase b, 2 * T := Finset.sum_le_sum fun c _ => hnone c
            _ = (#(Finset.univ.erase b) : ℝ) * (2 * T) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((L : ℝ) - 1) * (2 * T) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
                  Fintype.card_fin]
                have hL1 : 1 ≤ L := hL
                push_cast [hL1]
                ring
        linarith
      have hA_eq_sum : T + ((L : ℝ) - 1) * (2 * T) = A - T := by
        have h2LT : (2 * L : ℝ) * T = A := mul_div_cancel₀ A (by positivity)
        linarith
      linarith [hsum_buckets part]
    obtain ⟨b₁, hb₁⟩ := hexists_heavy
    have hb_ne : b₁ ≠ b := by
      intro h
      subst h
      linarith
    have hexists_item : ∃ i : ι, part i = b₁ ∧ 0 < a i := by
      by_contra hnone
      push Not at hnone
      have hzero : bucketSum part b₁ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hpi : part i = b₁ := (Finset.mem_filter.1 hi).2
        exact le_antisymm (hnone i hpi) (ha i)
      linarith
    obtain ⟨i₀, hi₀_part, hi₀_pos⟩ := hexists_item
    let part' : ι → Fin L := fun i => if i = i₀ then b else part i
    have hsum_b : bucketSum part' b = bucketSum part b + a i₀ := by
      simp only [bucketSum, Finset.sum_filter]
      rw [← Finset.sum_erase_add Finset.univ (fun i => if part' i = b then a i else 0)
            (Finset.mem_univ i₀),
        ← Finset.sum_erase_add Finset.univ (fun i => if part i = b then a i else 0)
            (Finset.mem_univ i₀)]
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀, (if part' i = b then a i else 0) =
            ∑ i ∈ Finset.univ.erase i₀, (if part i = b then a i else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [part', (Finset.mem_erase.1 hi).1]
      rw [hrest]
      simp [part', hi₀_part, hb_ne]
    have hsum_b₁ : bucketSum part' b₁ = bucketSum part b₁ - a i₀ := by
      simp only [bucketSum, Finset.sum_filter]
      rw [← Finset.sum_erase_add Finset.univ (fun i => if part' i = b₁ then a i else 0)
            (Finset.mem_univ i₀),
        ← Finset.sum_erase_add Finset.univ (fun i => if part i = b₁ then a i else 0)
            (Finset.mem_univ i₀)]
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀, (if part' i = b₁ then a i else 0) =
            ∑ i ∈ Finset.univ.erase i₀, (if part i = b₁ then a i else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [part', (Finset.mem_erase.1 hi).1]
      rw [hrest]
      simp [part', hi₀_part, hb_ne.symm]
    have hsum_other (c : Fin L) (hcb : c ≠ b) (hcb₁ : c ≠ b₁) :
        bucketSum part' c = bucketSum part c := by
      simp only [bucketSum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp [part', hi₀_part, hcb.symm, hcb₁.symm]
      · simp [part', hi]
    have hlt_def : deficit part' < deficit part := by
      have hdiff_b : max (T - bucketSum part' b) 0 < max (T - bucketSum part b) 0 := by
        rw [hsum_b]
        have hpos : 0 < T - bucketSum part b := sub_pos.2 hlt
        rw [max_eq_left hpos.le, max_lt_iff]
        exact ⟨by linarith, hpos⟩
      have hdiff_b₁ : max (T - bucketSum part' b₁) 0 ≤ max (T - bucketSum part b₁) 0 := by
        rw [hsum_b₁]
        have hai : a i₀ ≤ T := hle i₀
        have hge : T ≤ bucketSum part b₁ - a i₀ := by linarith
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      have hle_all (c : Fin L) :
          max (T - bucketSum part' c) 0 ≤ max (T - bucketSum part c) 0 := by
        by_cases hcb : c = b
        · subst hcb; exact hdiff_b.le
        · by_cases hcb₁ : c = b₁
          · subst hcb₁; exact hdiff_b₁
          · rw [hsum_other c hcb hcb₁]
      exact Finset.sum_lt_sum (fun c _ => hle_all c) ⟨b, Finset.mem_univ b, hdiff_b⟩
    exact absurd (hmin part' (Finset.mem_univ part')) (not_le_of_gt hlt_def)

/-! ### Lemma 24 / Theorem 12: Real block sensitivity is at most `O(d²)` -/

section BlockSensitivity

private theorem sum_nonneg_block_diff_le {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → ℝ} {d : ℕ}
    (hf_deg : f ∈ lowDegree ℝ ι d) (hf_rng : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → Bool) (G : Finset (Finset ι))
    (hG_disj : (G : Set (Finset ι)).PairwiseDisjoint id)
    (hG_sign : (∀ B ∈ G, f x ≤ f (flipOn B x)) ∨ (∀ B ∈ G, f (flipOn B x) ≤ f x)) :
    ∑ B ∈ G, |f x - f (flipOn B x)| ≤ 2 * (d : ℝ) ^ 2 := by
  by_cases hG_empty : G = ∅
  · subst hG_empty
    simp
  have hm_pos : 0 < #G := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hG_empty)
  by_cases hd0 : d = 0
  · subst hd0
    have hconst (z : ι → Bool) : f z = f x := by
      have hconst_span : ∀ h ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : ι → Bool => c),
          ∀ y, h y = h x := by
        intro h hh y
        induction hh using Submodule.span_induction with
        | mem g hg => rcases hg with ⟨c, rfl⟩; rfl
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | smul _ _ _ ih => simp [ih]
      have hsub : f ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : ι → Bool => c) := by
        refine Submodule.span_le.2 ?_ hf_deg
        rintro _ ⟨S, hS, rfl⟩
        have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
        subst hSe
        exact Submodule.subset_span ⟨1, funext fun _ => by simp [Cslib.BitString.monomial]⟩
      exact hconst_span f hsub z
    have hzero : ∑ B ∈ G, |f x - f (flipOn B x)| = 0 :=
      Finset.sum_eq_zero fun B _ => by rw [hconst (flipOn B x), sub_self, abs_zero]
    rw [hzero]
    simp
  set m : ℕ := #G
  let e : Fin m ≃ G := (Finset.equivFin G).symm
  let φ : (Fin m → Bool) → (ι → Bool) := fun y j =>
    if ∃ k : Fin m, y k = true ∧ j ∈ (e k : Finset ι) then !x j else x j
  have hdisj_elem {k₁ k₂ : Fin m} {j : ι} (hj₁ : j ∈ (e k₁ : Finset ι))
      (hj₂ : j ∈ (e k₂ : Finset ι)) : k₁ = k₂ := by
    by_contra hne
    have hneG : (e k₁ : Finset ι) ≠ (e k₂ : Finset ι) := fun heq =>
      hne (e.injective (Subtype.ext heq))
    exact Finset.disjoint_left.1 (hG_disj (e k₁).2 (e k₂).2 hneG) hj₁ hj₂
  have hg_deg : (fun y => f (φ y)) ∈ lowDegree ℝ (Fin m) d := by
    refine comp_mem_lowDegree (φ := φ) (fun j => ?_) hf_deg
    by_cases hex : ∃ k₀ : Fin m, j ∈ (e k₀ : Finset ι)
    · obtain ⟨k₀, hk₀⟩ := hex
      have hEq : (fun y : Fin m → Bool => bitVal ℝ (φ y j)) =
          fun y => bitVal ℝ (x j) + (bitVal ℝ (!x j) - bitVal ℝ (x j)) * bitVal ℝ (y k₀) := by
        funext y
        have hcond : (∃ k : Fin m, y k = true ∧ j ∈ (e k : Finset ι)) ↔ y k₀ = true :=
          ⟨fun ⟨k, hyk, hjk⟩ => (hdisj_elem hjk hk₀) ▸ hyk, fun hy => ⟨k₀, hy, hk₀⟩⟩
        simp only [φ, hcond]
        cases y k₀ <;> simp [bitVal]
      rw [hEq]
      exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
        (Submodule.smul_mem _ _ (bitVal_mem_lowDegree (R := ℝ) k₀))
    · have hEq : (fun y : Fin m → Bool => bitVal ℝ (φ y j)) = fun _ => bitVal ℝ (x j) := by
        funext y
        have hcond : ¬ ∃ k : Fin m, y k = true ∧ j ∈ (e k : Finset ι) :=
          fun ⟨k, _, hjk⟩ => hex ⟨k, hjk⟩
        simp [φ, hcond]
      rw [hEq]
      exact const_mem_lowDegree 1 _
  set g : (Fin m → Bool) → ℝ := fun y => f (φ y)
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hg_deg
  have hlayer_mem (r : ℕ) (hr : r ≤ m) : layerAverage g r ∈ Set.Icc (0 : ℝ) 1 := by
    let y₀ : Fin m → Bool := fun k => decide (k.val < r)
    have hy₀_w : weight y₀ = r := by
      rw [weight]
      calc #(Finset.univ.filter fun k : Fin m => y₀ k = true)
          = #(Finset.range r) := by
            refine Finset.card_bij (fun k _ => k.val) (fun k hk => ?_)
              (fun _ _ _ _ h => Fin.ext h)
              (fun a ha => ⟨⟨a, Nat.lt_of_lt_of_le (Finset.mem_range.1 ha) hr⟩, ?_, rfl⟩)
            · simpa [y₀] using (Finset.mem_filter.1 hk).2
            · simp [y₀, Finset.mem_range.1 ha]
        _ = r := Finset.card_range r
    have hne : ({y : Fin m → Bool | weight y = r} : Finset (Fin m → Bool)).Nonempty :=
      ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₀_w⟩⟩
    exact ⟨Finset.le_expect hne fun y _ => (hf_rng (φ y)).1,
      Finset.expect_le hne fun y _ => (hf_rng (φ y)).2⟩
  have hq_rng : ∀ r : ℕ, r ≤ m → q.eval (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    rw [hq_eval r (by simpa [Fintype.card_fin] using hr)]
    exact hlayer_mem r hr
  have h0 : layerAverage g 0 = f x := by
    have hset : ({y : Fin m → Bool | weight y = 0} : Finset (Fin m → Bool)) = {fun _ => false} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp [weight, Finset.filter_eq_empty_iff, funext_iff]
    have hφ0 : φ (fun _ => false) = x := by
      funext j
      simp [φ]
    rw [layerAverage, hset, Finset.expect_singleton, show g (fun _ => false) = f x by simp [g, hφ0]]
  have h1 : layerAverage g 1 = (∑ k : Fin m, f (flipOn (e k : Finset ι) x)) / m := by
    let mkUnit (k : Fin m) : Fin m → Bool := fun j => decide (j = k)
    have hset : ({y : Fin m → Bool | weight y = 1} : Finset (Fin m → Bool)) =
        Finset.univ.image mkUnit := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        rw [weight] at hw
        obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hw
        refine ⟨k, funext fun j => ?_⟩
        have hmem : j ∈ Finset.univ.filter (fun i => y i = true) ↔ j = k := by
          rw [hk, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hj : y j <;> simp [mkUnit, hj] at hmem ⊢ <;> tauto
      · rintro ⟨k, rfl⟩
        rw [weight]
        have hfilt : Finset.univ.filter (fun i => mkUnit k i = true) = {k} := by
          ext j
          simp [mkUnit]
        rw [hfilt, Finset.card_singleton]
    have hinj : Function.Injective mkUnit := by
      intro k₁ k₂ h
      simpa [mkUnit] using (congrFun h k₁).symm
    have hφk (k : Fin m) : φ (mkUnit k) = flipOn (e k : Finset ι) x := by
      funext j
      have hcond : (∃ r : Fin m, mkUnit k r = true ∧ j ∈ (e r : Finset ι)) ↔
          j ∈ (e k : Finset ι) := by
        constructor
        · rintro ⟨r, hr, hjr⟩
          have hrk : r = k := by simpa [mkUnit] using hr
          exact hrk ▸ hjr
        · intro hjk
          exact ⟨k, by simp [mkUnit], hjk⟩
      simp [φ, flipOn, hcond]
    rw [layerAverage, hset, Finset.expect_image (fun a _ b _ h => hinj h),
      Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by simp [g, hφk k]
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hq0 : q.eval (0 : ℝ) = f x := by
    have := hq_eval 0 (by simp)
    simpa [h0] using this
  have hq1 : q.eval (1 : ℝ) = (∑ k : Fin m, f (flipOn (e k : Finset ι) x)) / m := by
    have := hq_eval 1 (by simpa [Fintype.card_fin] using Nat.succ_le_of_lt hm_pos)
    simpa [h1] using this
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_hasDerivAt_eq_slope (fun t => q.eval t)
    (fun t => (Polynomial.derivative q).eval t) (by norm_num : (0 : ℝ) < 1)
    q.continuous.continuousOn fun t _ => q.hasDerivAt t
  have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) m := ⟨hξ_mem.1.le, hξ_mem.2.le.trans (by exact_mod_cast hm_pos)⟩
  set c : ℝ := |(Polynomial.derivative q).eval ξ|
  have hc_nonneg : 0 ≤ c := abs_nonneg _
  have hns := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hq_deg hm_pos hq_rng hξ_Icc
    hc_nonneg le_rfl
  have hc_eq : c = (∑ B ∈ G, |f x - f (flipOn B x)|) / m := by
    have hderiv_val : (Polynomial.derivative q).eval ξ =
        (∑ k : Fin m, (f (flipOn (e k : Finset ι) x) - f x)) / m := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_posR.ne'
      rw [hξ_deriv, sub_zero, div_one, hq1, hq0]
      have hfx : f x = (∑ _k : Fin m, f x) / m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hm_ne]
      conv_lhs => rhs; rw [hfx]
      rw [← sub_div, ← Finset.sum_sub_distrib]
    have hsum_abs :
        |∑ k : Fin m, (f (flipOn (e k : Finset ι) x) - f x)| =
          ∑ B ∈ G, |f x - f (flipOn B x)| := by
      have heq_sum : ∑ k : Fin m, |f x - f (flipOn (e k : Finset ι) x)| =
          ∑ B ∈ G, |f x - f (flipOn B x)| := by
        rw [← Finset.sum_coe_sort G]
        exact Fintype.sum_equiv e _ (fun B : G => |f x - f (flipOn (B : Finset ι) x)|) fun _ => rfl
      rw [← heq_sum]
      rcases hG_sign with hpos | hneg
      · have hterm (k : Fin m) : 0 ≤ f (flipOn (e k : Finset ι) x) - f x :=
          sub_nonneg.2 (hpos (e k).1 (e k).2)
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => hterm k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_sub_comm, abs_of_nonneg (hterm k)]
      · have hterm (k : Fin m) : f (flipOn (e k : Finset ι) x) - f x ≤ 0 :=
          sub_nonpos.2 (hneg (e k).1 (e k).2)
        rw [abs_of_nonpos (Finset.sum_nonpos fun k _ => hterm k), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_of_nonneg (by linarith [hterm k])]
        ring
    rw [show c = |(Polynomial.derivative q).eval ξ| from rfl, hderiv_val, abs_div,
      abs_of_pos hm_posR, hsum_abs]
  have hc_le_one : c ≤ 1 := by
    rw [hc_eq, div_le_one hm_posR]
    calc ∑ B ∈ G, |f x - f (flipOn B x)|
        ≤ ∑ _B ∈ G, (1 : ℝ) := Finset.sum_le_sum fun B _ => by
          have hx0 := (hf_rng x).1
          have hx1 := (hf_rng x).2
          have hy0 := (hf_rng (flipOn B x)).1
          have hy1 := (hf_rng (flipOn B x)).2
          exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      _ = m := by simp [m]
  have hcm : c * m = ∑ B ∈ G, |f x - f (flipOn B x)| := by
    rw [hc_eq, div_mul_cancel₀ _ hm_posR.ne']
  nlinarith

/-- **Lemma 24 / Theorem 12 (`4 d²` form)**: if `f : (ι → Bool) → [0, 1]` has degree at most `d`,
then `realBlockSensitivity f ≤ 4 * d²`. -/
public theorem lemma24_realBlockSensitivity_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf_deg : f ∈ lowDegree ℝ ι d) (hf_rng : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    realBlockSensitivity f ≤ 4 * (d : ℝ) ^ 2 := by
  classical
  refine Finset.max'_le _ _ _ fun v hv => ?_
  rcases Finset.mem_image.1 hv with ⟨x, _, rfl⟩
  refine Finset.max'_le _ _ _ fun w hw => ?_
  rcases Finset.mem_image.1 hw with ⟨F, hF, rfl⟩
  have hF_disj : (F : Set (Finset ι)).PairwiseDisjoint id := (Finset.mem_filter.1 hF).2
  let Fne : Finset (Finset ι) := F.filter fun B => B.Nonempty
  let Fpos : Finset (Finset ι) := Fne.filter fun B => f x ≤ f (flipOn B x)
  let Fneg : Finset (Finset ι) := Fne.filter fun B => ¬ f x ≤ f (flipOn B x)
  have hsplit : ∑ B ∈ F, |f x - f (flipOn B x)| =
      (∑ B ∈ Fpos, |f x - f (flipOn B x)|) + ∑ B ∈ Fneg, |f x - f (flipOn B x)| := by
    have h1 : ∑ B ∈ F, |f x - f (flipOn B x)| = ∑ B ∈ Fne, |f x - f (flipOn B x)| := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun B => B.Nonempty)]
      have hz : ∑ B ∈ F.filter (fun B => ¬ B.Nonempty), |f x - f (flipOn B x)| = 0 :=
        Finset.sum_eq_zero fun B hB => by
          have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hB).2
          simp [hBe]
      rw [hz, add_zero]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Fne (fun B => f x ≤ f (flipOn B x))]
  have hpos_le : ∑ B ∈ Fpos, |f x - f (flipOn B x)| ≤ 2 * (d : ℝ) ^ 2 :=
    sum_nonneg_block_diff_le hf_deg hf_rng x Fpos
      (hF_disj.subset fun B hB => (Finset.mem_filter.1 (Finset.mem_filter.1 hB).1).1)
      (Or.inl fun B hB => (Finset.mem_filter.1 hB).2)
  have hneg_le : ∑ B ∈ Fneg, |f x - f (flipOn B x)| ≤ 2 * (d : ℝ) ^ 2 :=
    sum_nonneg_block_diff_le hf_deg hf_rng x Fneg
      (hF_disj.subset fun B hB => (Finset.mem_filter.1 (Finset.mem_filter.1 hB).1).1)
      (Or.inr fun B hB => le_of_not_ge (Finset.mem_filter.1 hB).2)
  linarith

/-- **Theorem 12**: if `f : (ι → Bool) → [0, 1]` has degree at most `d`, then
`realBlockSensitivity f ≤ 6 * d²`. -/
public theorem theorem12_realBlockSensitivity_le_six_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf_deg : f ∈ lowDegree ℝ ι d) (hf_rng : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    realBlockSensitivity f ≤ 6 * (d : ℝ) ^ 2 :=
  (lemma24_realBlockSensitivity_le hf_deg hf_rng).trans (by nlinarith [sq_nonneg (d : ℝ)])

end BlockSensitivity

/-! ### Bernstein `L¹` degree-1 Fourier bound for bounded low-degree polynomials -/

/-- **Bernstein's `L¹` degree-1 bound**: if `g : (ι → Bool) → [0, 1]` has degree at most `d`, then
for any subset `U : Finset ι` and any fixing `y : ι → Bool`,
`∑_{j ∈ U} |ĝ_y({j})| ≤ d / 2`. -/
public theorem sum_abs_fourierCoeff_singleton_le_half_deg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {g : (ι → Bool) → ℝ} (hg_deg : g ∈ lowDegree ℝ ι d)
    (hg_rng : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (U : Finset ι) (y : ι → Bool) :
    ∑ j ∈ U, |fourierCoeff (restrictFun g U y) {j}| ≤ (d : ℝ) / 2 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hr_deg := restrictFun_mem_lowDegree hg_deg U y
    have hzero : ∀ j ∈ U, fourierCoeff (restrictFun g U y) {j} = 0 := fun j _ =>
      fourierCoeff_eq_zero_of_mem_lowDegree hr_deg (by simp)
    rw [Finset.sum_eq_zero fun j hj => by rw [hzero j hj, abs_zero]]
    simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let h : (ι → Bool) → ℝ := fun x => restrictFun g U y x - 1 / 2
  have hh_deg : h ∈ lowDegree ℝ ι d :=
    Submodule.sub_mem _ (restrictFun_mem_lowDegree hg_deg U y) (const_mem_lowDegree d _)
  have hh_rng (x : ι → Bool) : |h x| ≤ 1 / 2 := by
    have h1 := (restrictFun_mem_Icc hg_rng U y x).1
    have h2 := (restrictFun_mem_Icc hg_rng U y x).2
    exact abs_le.2 ⟨by dsimp only [h]; linarith, by dsimp only [h]; linarith⟩
  have hh_coeff (j : ι) : fourierCoeff h {j} = fourierCoeff (restrictFun g U y) {j} := by
    change fourierCoeff (fun x => restrictFun g U y x - (1 / 2 : ℝ)) {j} =
      fourierCoeff (restrictFun g U y) {j}
    simp [fourierCoeff_sub, fourierCoeff_const]
  let z : ι → Bool := fun j => decide (fourierCoeff h {j} < 0)
  have hz_term (j : ι) : fourierCoeff h {j} * chi ℝ {j} z = |fourierCoeff h {j}| := by
    rw [chi_singleton]
    by_cases hj : fourierCoeff h {j} < 0
    · simp only [z, hj, decide_true, signVal_true, mul_neg, mul_one, abs_of_neg hj]
    · simp only [z, hj, decide_false, signVal_false, mul_one, abs_of_nonneg (le_of_not_gt hj)]
  let a : ℕ → ℝ := fun m => ∑ S with #S = m, fourierCoeff h S * chi ℝ S z
  let p : ℝ[X] := ∑ m ∈ Finset.range (d + 1), C (a m) * X ^ m
  have hp_deg : p.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le m).trans ?_)
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hp_eval (ρ : ℝ) : p.eval ρ = noiseOp ρ h z := by
    rw [noiseOp_eq_sum]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, a, Finset.sum_mul]
    have hsum_range :
        ∑ m ∈ Finset.range (d + 1), ∑ S with #S = m,
            fourierCoeff h S * chi ℝ S z * ρ ^ m =
          ∑ S with #S ≤ d, ρ ^ #S * fourierCoeff h S * chi ℝ S z := by
      have hleft :
          ∑ m ∈ Finset.range (d + 1), ∑ S with #S = m, fourierCoeff h S * chi ℝ S z * ρ ^ m =
            ∑ m ∈ Finset.range (d + 1), ∑ S : Finset ι,
              if #S = m then ρ ^ #S * fourierCoeff h S * chi ℝ S z else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs with hSm
        · subst hSm; ring
        · rfl
      rw [hleft, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hSd : #S ≤ d
      · simp only [hSd, ↓reduceIte]
        rw [Finset.sum_eq_single_of_mem #S (Finset.mem_range.2 (Nat.lt_succ_of_le hSd))]
        · simp
        · intro m _ hmne
          simp [hmne.symm]
      · simp only [hSd, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne : #S ≠ m := fun heq => hSd (heq ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        simp [hne]
    rw [hsum_range, Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hSd : #S ≤ d
    · simp [hSd]
    · simp [hSd, fourierCoeff_eq_zero_of_mem_lowDegree hh_deg (not_le.1 hSd)]
  have hp_bound : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, |p.eval ρ| ≤ 1 / 2 := by
    intro ρ hρ
    rw [hp_eval, noiseOp]
    have hprob0 : 0 ≤ (1 - ρ) / 2 := by linarith [hρ.2]
    have hprob1 : (1 - ρ) / 2 ≤ 1 := by linarith [hρ.1]
    have hhi : bernoulliAverage ((1 - ρ) / 2) (fun P => h (z + P)) ≤ 1 / 2 := by
      calc bernoulliAverage ((1 - ρ) / 2) (fun P => h (z + P))
          ≤ bernoulliAverage ((1 - ρ) / 2) (fun _ => 1 / 2) :=
            bernoulliAverage_mono hprob0 hprob1 fun P => (abs_le.1 (hh_rng (z + P))).2
        _ = 1 / 2 := bernoulliAverage_const _ _
    have hlo : -(1 / 2 : ℝ) ≤ bernoulliAverage ((1 - ρ) / 2) (fun P => h (z + P)) := by
      calc -(1 / 2 : ℝ) = bernoulliAverage ((1 - ρ) / 2) (fun _ => -(1 / 2 : ℝ)) :=
            (bernoulliAverage_const _ _).symm
        _ ≤ bernoulliAverage ((1 - ρ) / 2) (fun P => h (z + P)) :=
            bernoulliAverage_mono hprob0 hprob1 fun P => (abs_le.1 (hh_rng (z + P))).1
    exact abs_le.2 ⟨hlo, hhi⟩
  have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hp_deg hp_bound
    ⟨by norm_num, by norm_num⟩ (x := 0)
  have hderiv0 :
      (Polynomial.derivative p).eval 0 = ∑ j ∈ U, |fourierCoeff (restrictFun g U y) {j}| := by
    have hderiv_coeff : (Polynomial.derivative p).eval 0 = a 1 := by
      simp only [p, derivative_sum, eval_finsetSum, derivative_C_mul_X_pow]
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega))]
      · simp
      · intro m _ hmne
        rcases m with _ | _ | k
        · simp
        · exact absurd rfl hmne
        · simp
    rw [hderiv_coeff]
    have hsingle : a 1 = ∑ j : ι, fourierCoeff h {j} * chi ℝ {j} z := by
      simp only [a]
      symm
      refine Finset.sum_nbij (fun j => ({j} : Finset ι)) (fun _ _ => ?_) (fun _ _ _ _ h => ?_)
        (fun S hS => ?_) fun _ _ => rfl
      · simp
      · exact Finset.singleton_injective h
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hS).2
        exact ⟨j, Finset.mem_univ j, hj.symm⟩
    rw [hsingle]
    simp_rw [hz_term, hh_coeff]
    symm
    refine Finset.sum_subset (Finset.subset_univ U) fun j _ hjU => ?_
    rw [fourierCoeff_restrictFun_eq_zero_of_not_subset g U y
        (fun h => hjU (h (Finset.mem_singleton_self j))),
      abs_zero]
  rw [hderiv0] at hbern
  have hsqrt : √(1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  have hnonneg : 0 ≤ ∑ j ∈ U, |fourierCoeff (restrictFun g U y) {j}| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [hsqrt, one_mul, abs_of_nonneg hnonneg] at hbern
  linarith

end

end Papers.lipics_itcs_2025_17
