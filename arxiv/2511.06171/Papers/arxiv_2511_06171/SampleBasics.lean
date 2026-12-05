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
public import Cslib.Probability.StatisticalDistance
import Papers.arxiv_2511_06171.NoDistFar
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.IntersectionTail
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Distributions, Overlap Tails, and Rademacher Separation

Foundational distributions and probabilistic estimates for Section 3.2 of `arXiv:2511.06171`
(`sections/Boolean-lower-bound.tex:407-566`).

## Main definitions

* `Papers.arxiv_2511_06171.uDist`, `vDist`, `wJointDist`, `wDist`: the three sample
  distributions `u`, `v`, `w` for a fixed center `z`.
* `Papers.arxiv_2511_06171.selectByBits`, `vStarDist`, `wStarJointDist`, `wStarDist`:
  coupled rejection-sampling distributions `v*` and `w*`.
* `Papers.arxiv_2511_06171.IsWellSeparatedSample`: the high-probability well-separation event.

## Main results

* `Papers.arxiv_2511_06171.dist_uDist_vDist_le`: explicit bound proving Eq. (`eq:uv-close`).
* `Papers.arxiv_2511_06171.prob_sphere_overlap_ge_le`: hypergeometric support-overlap tail.
* `Papers.arxiv_2511_06171.rademacher_abs_le_prob_le`,
  `Papers.arxiv_2511_06171.rademacher_small_overlap_sep_prob`: Rademacher anti-concentration
  and small-overlap hyperplane separation (`≥ 1/5`).
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology Cslib.Probability.PMF

/-! ### Sample Distributions `u`, `v`, `w`, `v*`, and `w*` -/

/-- Distribution (a) of Lemma 5: `s` i.i.d. uniform draws from `Sphere_r(z)`. -/
noncomputable def uDist {n : ℕ} (z : BitString n) (r s : ℕ) (hr : r ≤ n) :
    PMF (Fin s → BitString n) :=
  Cslib.Probability.PMF.iid
    (Cslib.Probability.PMF.uniformOfFinset (hammingSphere z r) (hammingSphere_nonempty z hr)) s

theorem uDist_eq_iid {n : ℕ} (z : BitString n) (r s : ℕ) (hr : r ≤ n) :
    uDist z r s hr = Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFinset (hammingSphere z r)
        (hammingSphere_nonempty z hr)) s := by rfl

/-- Distribution (b) of Lemma 5: `s` i.i.d. uniform draws from `f_z⁻¹(1) = B_r(z)`. -/
noncomputable def vDist {n : ℕ} (z : BitString n) (r s : ℕ) : PMF (Fin s → BitString n) :=
  sampleDist (yesFunction z r) (yesFunction_satisfyingSet_nonempty z r) s

theorem vDist_eq_iid_ball {n : ℕ} (z : BitString n) (r s : ℕ) :
    vDist z r s = Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r)) s := by
  simp only [vDist, sampleDist_eq_iid, satisfyingSet_yesFunction]

theorem vDist_eq_sampleDist {n : ℕ} (z : BitString n) (r s : ℕ) :
    vDist z r s = sampleDist (yesFunction z r) (yesFunction_satisfyingSet_nonempty z r) s := by rfl

/-- Joint distribution of `(w, (ζs, a))` in item (c) of Lemma 5. -/
noncomputable def wJointDist {n : ℕ} (z : BitString n) (r t s : ℕ) (hr : 1 ≤ r) :
    PMF ((Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool))) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).bind fun ζs =>
    (Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).bind fun a =>
      (sampleDist (noFunction z ζs a r) (noFunction_satisfyingSet_nonempty z ζs a hr) s).map
        fun w => (w, (ζs, a))

theorem wJointDist_eq_bind {n : ℕ} (z : BitString n) (r t s : ℕ) (hr : 1 ≤ r) :
    wJointDist z r t s hr =
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).bind fun ζs =>
        (Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).bind fun a =>
          (sampleDist (noFunction z ζs a r) (noFunction_satisfyingSet_nonempty z ζs a hr) s).map
            fun w => (w, (ζs, a)) := by rfl

theorem mem_support_wJointDist_satisfyingSet {n r t s : ℕ} {hr : 1 ≤ r} {z : BitString n}
    {w : Fin s → BitString n} {ζs : Fin t → BitString n} {a : BitString t → Bool}
    (h : (w, (ζs, a)) ∈ (wJointDist z r t s hr).support) :
    ∀ i : Fin s, w i ∈ satisfyingSet (noFunction z ζs a r) := by
  simp only [wJointDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  rcases h with ⟨_, _, _, _, w', hw', heq⟩
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun q => q.2.1) heq
  have h3 := congrArg (fun q => q.2.2) heq
  simp only at h1 h2 h3
  subst h1; subst h2; subst h3
  rw [sampleDist_eq_iid, PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply] at hw'
  intro i
  by_contra hi
  apply hw'
  exact prod_eq_zero (mem_univ i)
    (by simp [Cslib.Probability.PMF.uniformOfFinset_apply, hi])

/-- Distribution (c) of Lemma 5: marginal distribution of `w` from `wJointDist`. -/
noncomputable def wDist {n : ℕ} (z : BitString n) (r t s : ℕ) (hr : 1 ≤ r) :
    PMF (Fin s → BitString n) :=
  (wJointDist z r t s hr).map Prod.fst

theorem wDist_eq_map_fst {n : ℕ} (z : BitString n) (r t s : ℕ) (hr : 1 ≤ r) :
    wDist z r t s hr = (wJointDist z r t s hr).map Prod.fst := by rfl

/-- Extract the ordered tuple of the first `s` entries `xs j` with `b j = true`, or `none` if
fewer than `s` entries are marked `true` (`sections/Boolean-lower-bound.tex:500-510`). -/
def selectByBits {n s : ℕ} (xs : Fin (3 * s) → BitString n)
    (b : Fin (3 * s) → Bool) : Option (Fin s → BitString n) :=
  let L := (List.finRange (3 * s)).filter (fun j => b j)
  if h : s ≤ L.length then
    some (fun i => xs (L[i.val]'(lt_of_lt_of_le i.isLt h)))
  else
    none

theorem selectByBits_eq {n s : ℕ} (xs : Fin (3 * s) → BitString n) (b : Fin (3 * s) → Bool) :
    selectByBits xs b =
      let L := (List.finRange (3 * s)).filter (fun j => b j)
      if h : s ≤ L.length then
        some (fun i : Fin s => xs (L[i.val]'(lt_of_lt_of_le i.isLt h)))
      else none := by rfl

theorem selectByBits_none_iff {n s : ℕ} (xs : Fin (3 * s) → BitString n)
    (b : Fin (3 * s) → Bool) :
    selectByBits xs b = none ↔ #{j : Fin (3 * s) | b j = true} < s := by
  classical
  dsimp only [selectByBits]
  have hlen : ((List.finRange (3 * s)).filter (fun j => b j)).length =
      #{j : Fin (3 * s) | b j = true} := by
    have hnd : (List.finRange (3 * s)).Nodup := List.nodup_finRange (3 * s)
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext j; simp
  split_ifs with h
  · simp only [false_iff, not_lt]; omega
  · simp only [true_iff]; omega

theorem selectByBits_some_mem {n s : ℕ} {xs : Fin (3 * s) → BitString n}
    {b : Fin (3 * s) → Bool} {w : Fin s → BitString n}
    (h : selectByBits xs b = some w) (i : Fin s) :
    ∃ j : Fin (3 * s), w i = xs j := by
  dsimp only [selectByBits] at h
  split_ifs at h with hlen
  simp only [Option.some.injEq] at h
  exact ⟨_, (congrFun h i).symm⟩

theorem selectByBits_map_xor {n s : ℕ} (xs : Fin (3 * s) → BitString n)
    (b : Fin (3 * s) → Bool) (z : BitString n) :
    Option.map (fun u i => xorBitString (u i) z) (selectByBits xs b) =
      selectByBits (fun j => xorBitString (xs j) z) b := by
  simp only [selectByBits]
  split_ifs <;> rfl

/-- Coupled distribution `v*` (`sections/Boolean-lower-bound.tex:499-504`). -/
noncomputable def vStarDist {n : ℕ} (z : BitString n) (r s : ℕ) :
    PMF (Option (Fin s → BitString n)) :=
  (Cslib.Probability.PMF.iid
    (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r))
    (3 * s)).bind fun xs =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool)).map fun b =>
      selectByBits xs b

theorem vStarDist_eq_bind {n : ℕ} (z : BitString n) (r s : ℕ) :
    vStarDist z r s =
      (Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r))
        (3 * s)).bind fun xs =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool)).map fun b =>
          selectByBits xs b := by rfl

/-- Joint coupled distribution `(w*, (ζs, a))` (`sections/Boolean-lower-bound.tex:505-510`). -/
noncomputable def wStarJointDist {n : ℕ} (z : BitString n) (r t s : ℕ) :
    PMF (Option (Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool))) :=
  (Cslib.Probability.PMF.iid
    (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r))
    (3 * s)).bind fun xs =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).bind fun ζs =>
      (Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).map fun a =>
        (selectByBits xs (fun j => noFunction z ζs a r (xs j)), (ζs, a))

theorem wStarJointDist_eq_bind {n : ℕ} (z : BitString n) (r t s : ℕ) :
    wStarJointDist z r t s =
      (Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r))
        (3 * s)).bind fun xs =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).bind fun ζs =>
          (Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).map fun a =>
            (selectByBits xs (fun j => noFunction z ζs a r (xs j)), (ζs, a)) := by rfl

/-- Marginal coupled distribution `w*`. -/
noncomputable def wStarDist {n : ℕ} (z : BitString n) (r t s : ℕ) :
    PMF (Option (Fin s → BitString n)) :=
  (wStarJointDist z r t s).map Prod.fst

theorem wStarDist_eq_map_fst {n : ℕ} (z : BitString n) (r t s : ℕ) :
    wStarDist z r t s = (wStarJointDist z r t s).map Prod.fst := by rfl

/-- The high-probability event of Claim 6 (`claim:hehe2`): every sample `w i` lies in
`Sphere_r(z)` and has `|ζ_j · (w i ⊕ z)| ≥ n^{0.49}` for all `j : Fin t`. -/
def IsWellSeparatedSample {n t s : ℕ} (z : BitString n) (r : ℕ)
    (w : Fin s → BitString n) (ζs : Fin t → BitString n) : Prop :=
  (∀ i : Fin s, w i ∈ hammingSphere z r) ∧
  (∀ (i : Fin s) (j : Fin t),
    (n : ℝ) ^ (0.49 : ℝ) ≤ |(rademacherDot (ζs j) (xorBitString (w i) z) : ℝ)|)

theorem IsWellSeparatedSample.mk {n t s : ℕ} {z : BitString n} {r : ℕ}
    {w : Fin s → BitString n} {ζs : Fin t → BitString n}
    (hsph : ∀ i : Fin s, w i ∈ hammingSphere z r)
    (hdot : ∀ (i : Fin s) (j : Fin t),
      (n : ℝ) ^ (0.49 : ℝ) ≤ |(rademacherDot (ζs j) (xorBitString (w i) z) : ℝ)|) :
    IsWellSeparatedSample z r w ζs := by
  exact ⟨hsph, hdot⟩

theorem IsWellSeparatedSample.mem_sphere {n t s : ℕ} {z : BitString n} {r : ℕ}
    {w : Fin s → BitString n} {ζs : Fin t → BitString n}
    (h : IsWellSeparatedSample z r w ζs) (i : Fin s) :
    w i ∈ hammingSphere z r := by
  exact h.1 i

theorem IsWellSeparatedSample.abs_rademacherDot_ge {n t s : ℕ} {z : BitString n} {r : ℕ}
    {w : Fin s → BitString n} {ζs : Fin t → BitString n}
    (h : IsWellSeparatedSample z r w ζs) (i : Fin s) (j : Fin t) :
    (n : ℝ) ^ (0.49 : ℝ) ≤ |(rademacherDot (ζs j) (xorBitString (w i) z) : ℝ)| := by
  exact h.2 i j

/-! ### Sphere Density in `B_r(z)` and Proof of Eq. (`eq:uv-close`) -/

/-- A uniform draw from `B_r(z)` misses `Sphere_r(z)` with probability at most `r / (n - r + 1)`. -/
theorem prob_ball_not_mem_sphere_le {n r : ℕ} (hr : r ≤ n) (z : BitString n) :
    ((Cslib.Probability.PMF.uniformOfFinset (hammingBall z r)
      (hammingBall_nonempty z r)).toOuterMeasure {x | x ∉ hammingSphere z r}).toReal ≤
      (r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  simp only [Set.mem_ofPred_eq]
  have hfilt : (hammingBall z r).filter (fun x => x ∉ hammingSphere z r) =
      hammingBall z r \ hammingSphere z r := by
    ext x; simp
  rw [hfilt, card_sdiff, inter_eq_left.2 (hammingSphere_subset_hammingBall z r),
    card_hammingBall, card_hammingSphere, sum_range_succ, Nat.add_sub_cancel, ← sum_range_succ]
  have hstep : ∀ k ∈ range r, n.choose k * (n - r + 1) ≤ n.choose (k + 1) * r := by
    intro k hk
    have hkr : k < r := mem_range.1 hk
    have hmul := Nat.choose_succ_right_eq n k
    have h1 : n.choose k * (n - r + 1) ≤ n.choose k * (n - k) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : n.choose (k + 1) * (k + 1) ≤ n.choose (k + 1) * r :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hsum_le : (∑ k ∈ range r, n.choose k) * (n - r + 1) ≤
      (∑ k ∈ range (r + 1), n.choose k) * r := by
    rw [sum_mul, sum_mul]
    have h1 : ∑ k ∈ range r, n.choose k * (n - r + 1) ≤
        ∑ k ∈ range r, n.choose (k + 1) * r := sum_le_sum hstep
    have h2 : ∑ k ∈ range r, n.choose (k + 1) * r ≤
        ∑ k ∈ range (r + 1), n.choose k * r := by
      rw [sum_range_succ']; exact Nat.le_add_right _ _
    exact h1.trans h2
  have hden_pos : (0 : ℝ) < ((∑ k ∈ range (r + 1), n.choose k : ℕ) : ℝ) := by
    have hpos : 0 < ∑ k ∈ range (r + 1), n.choose k :=
      lt_of_lt_of_le (Nat.choose_pos hr)
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_self r)))
    exact_mod_cast hpos
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
    linarith
  rw [div_le_div_iff₀ hden_pos hnr_pos]
  have hnatR : ((∑ k ∈ range r, n.choose k : ℕ) : ℝ) * ((n - r + 1 : ℕ) : ℝ) ≤
      ((∑ k ∈ range (r + 1), n.choose k : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hsum_le
  have hcast : ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_one]
  rw [hcast] at hnatR
  linarith

/-- Conditioning `iid (uniformOfFinset B) s` on all coordinates lying in `A ⊆ B` yields
`iid (uniformOfFinset A) s`. -/
private theorem iid_uniformOfFinset_filter {α : Type*} [Finite α]
    {A B : Finset α} (hAB : A ⊆ B) (hA : A.Nonempty) (s : ℕ) :
    let hB : B.Nonempty := hA.mono hAB
    let ev : Set (Fin s → α) := {u | ∀ i, u i ∈ A}
    have hev : ∃ u ∈ ev, u ∈ (Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset B hB) s).support := by
      rcases hA with ⟨a, ha⟩
      refine ⟨fun _ => a, fun _ => ha, ?_⟩
      rw [PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply]
      have htop : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp [Cslib.Probability.PMF.uniformOfFinset_apply, hAB ha, htop]
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFinset B hB) s).filter ev hev =
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFinset A hA) s := by
  classical
  let _ := Fintype.ofFinite α
  intro hB ev hev
  ext u
  rw [PMF.filter_apply]
  have hmass : ∀ v : Fin s → α,
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFinset B hB) s v =
        if ∀ i, v i ∈ B then ((B.card : ℝ≥0∞)⁻¹) ^ s else 0 := by
    intro v
    rw [Cslib.Probability.PMF.iid_apply]
    by_cases hv : ∀ i, v i ∈ B
    · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hv]
    · have ⟨i, hi⟩ : ∃ i, v i ∉ B := by by_contra h; push Not at h; exact hv h
      have h0 : (∏ j : Fin s, Cslib.Probability.PMF.uniformOfFinset B hB (v j)) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [Cslib.Probability.PMF.uniformOfFinset_apply, hi])
      rw [h0]; simp [hv]
  have houter : (Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFinset B hB) s).toOuterMeasure
      ev = ((A.card : ℝ≥0∞) ^ s) * ((B.card : ℝ≥0∞)⁻¹) ^ s := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hrew : ∀ v : Fin s → α,
        ev.indicator (Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFinset B hB) s) v =
          if v ∈ Fintype.piFinset (fun _ : Fin s => A) then ((B.card : ℝ≥0∞)⁻¹) ^ s else 0 := by
      intro v
      by_cases hv : v ∈ ev
      · have hvB : ∀ i, v i ∈ B := fun i => hAB (hv i)
        have hvp : v ∈ Fintype.piFinset (fun _ : Fin s => A) := by
          simpa [ev, Fintype.mem_piFinset] using hv
        simp [Set.indicator_of_mem hv, hvp, hmass, hvB]
      · have hvp : v ∉ Fintype.piFinset (fun _ : Fin s => A) := by
          simpa [ev, Fintype.mem_piFinset] using hv
        simp [Set.indicator_of_notMem hv, hvp]
    simp_rw [hrew, ← sum_filter]
    have hf : (univ.filter fun v => v ∈ Fintype.piFinset (fun _ : Fin s => A)) =
        Fintype.piFinset (fun _ : Fin s => A) := by ext v; simp
    rw [hf, sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have hA0 : ((A.card : ℝ≥0∞) ^ s) ≠ 0 := by
    exact pow_ne_zero s (by exact_mod_cast (card_pos.2 hA).ne')
  have hB0 : ((B.card : ℝ≥0∞)⁻¹) ^ s ≠ 0 :=
    pow_ne_zero s (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have hBtop : ((B.card : ℝ≥0∞)⁻¹) ^ s ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast (card_pos.2 hB).ne'))
  rw [← PMF.toOuterMeasure_apply, houter, Cslib.Probability.PMF.iid_apply]
  by_cases hu : u ∈ ev
  · have huB : ∀ i, u i ∈ B := fun i => hAB (hu i)
    have hprodA : (∏ i : Fin s, Cslib.Probability.PMF.uniformOfFinset A hA (u i)) =
        ((A.card : ℝ≥0∞)⁻¹) ^ s := by
      calc (∏ i : Fin s, Cslib.Probability.PMF.uniformOfFinset A hA (u i))
          = ∏ _i : Fin s, (A.card : ℝ≥0∞)⁻¹ :=
            prod_congr rfl fun i _ => by
              simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hu i, ↓reduceIte]
        _ = ((A.card : ℝ≥0∞)⁻¹) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
    have hite : (if ∀ i, u i ∈ B then ((B.card : ℝ≥0∞)⁻¹) ^ s else 0) =
        ((B.card : ℝ≥0∞)⁻¹) ^ s := by simp [huB]
    rw [Set.indicator_of_mem hu, hmass u, hite, hprodA,
      ENNReal.mul_inv (Or.inl hA0) (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
      mul_comm (((A.card : ℝ≥0∞) ^ s)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel hB0 hBtop, one_mul,
      ENNReal.inv_pow]
  · have ⟨i, hi⟩ : ∃ i, u i ∉ A := by by_contra h; push Not at h; exact hu h
    have h0 : (∏ j : Fin s, Cslib.Probability.PMF.uniformOfFinset A hA (u j)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [Cslib.Probability.PMF.uniformOfFinset_apply, hi])
    rw [h0, Set.indicator_of_notMem hu, zero_mul]

/-- Explicit bound for Eq. (`eq:uv-close`):
`dist (uDist z r s) (vDist z r s) ≤ s * r / (n - r + 1)`. -/
theorem dist_uDist_vDist_le {n r s : ℕ} (hr : r ≤ n) (z : BitString n) :
    dist (uDist z r s hr) (vDist z r s) ≤ (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) := by
  classical
  have hsub := hammingSphere_subset_hammingBall z r
  have hne := hammingSphere_nonempty z hr
  have hv : vDist z r s =
      Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r)) s :=
    vDist_eq_iid_ball z r s
  have hev : ∃ u ∈ ({u : Fin s → BitString n | ∀ i, u i ∈ hammingSphere z r}),
      u ∈ (vDist z r s).support := by
    rcases hne with ⟨a, ha⟩
    refine ⟨fun _ => a, fun _ => ha, ?_⟩
    rw [hv, PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply]
    simp [Cslib.Probability.PMF.uniformOfFinset_apply, hsub ha, ENNReal.natCast_ne_top]
  have hfilt : (vDist z r s).filter {u | ∀ i, u i ∈ hammingSphere z r} hev = uDist z r s hr := by
    have h1 := iid_uniformOfFinset_filter hsub hne s
    dsimp only at h1
    rw [uDist_eq_iid, ← h1]
    ext u
    simp only [PMF.filter_apply, hv]
  rw [dist_comm, ← hfilt, Cslib.Probability.PMF.dist_filter]
  -- Union bound over `i : Fin s`.
  have hcov : ({u : Fin s → BitString n | ∀ i, u i ∈ hammingSphere z r})ᶜ ⊆
      ⋃ i ∈ (univ : Finset (Fin s)), {u | u i ∉ hammingSphere z r} := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hu
    rcases hu with ⟨i, hi⟩
    exact Set.mem_iUnion₂.2 ⟨i, mem_univ i, hi⟩
  have henn := (MeasureTheory.measure_mono hcov).trans
    (MeasureTheory.measure_biUnion_finset_le (μ := (vDist z r s).toOuterMeasure) _ _)
  have hr_le := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ =>
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
  rw [ENNReal.toReal_sum (fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hr_le
  refine hr_le.trans ?_
  have hcoord : ∀ i : Fin s,
      ((vDist z r s).toOuterMeasure {u | u i ∉ hammingSphere z r}).toReal =
        ((Cslib.Probability.PMF.uniformOfFinset (hammingBall z r)
          (hammingBall_nonempty z r)).toOuterMeasure {x | x ∉ hammingSphere z r}).toReal := by
    intro i
    have hmap : (vDist z r s).map (fun u => u i) =
        Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r) := by
      rw [hv]
      -- Coordinate marginal of an i.i.d. product distribution.
      ext x
      rw [PMF.map_apply]
      simp_rw [Cslib.Probability.PMF.iid_apply]
      let p := Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r)
      have htsum : (∑' u : Fin s → BitString n,
          (if x = u i then ∏ j : Fin s, p (u j) else 0)) = p x := by
        rw [tsum_fintype]
        let e : (Fin s → BitString n) ≃ BitString n × ({j : Fin s // j ≠ i} → BitString n) :=
          { toFun := fun u => (u i, fun j => u j.1)
            invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
            left_inv := fun u => by funext j; by_cases h : j = i <;> simp [h]
            right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (by funext j; simp [j.2]) }
        have hsum_e : ∑ u : Fin s → BitString n, (if x = u i then ∏ j : Fin s, p (u j) else 0) =
            ∑ q : BitString n × ({j : Fin s // j ≠ i} → BitString n),
              if x = q.1 then p q.1 * ∏ j : {j : Fin s // j ≠ i}, p (q.2 j) else 0 := by
          refine Fintype.sum_equiv e _ _ fun u => ?_
          have hprod : (∏ j : Fin s, p (u j)) =
            p (u i) * ∏ j : {j : Fin s // j ≠ i}, p (u j.1) := by
            rw [← mul_prod_erase univ (fun j => p (u j)) (mem_univ i)]
            congr 1
            refine Finset.prod_bij (fun j hj => ⟨j, (mem_erase.1 hj).1⟩)
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, mem_erase.2 ⟨j.2, mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
          simp [e, hprod]
        rw [hsum_e, Fintype.sum_prod_type, sum_eq_single x]
        · simp only [↓reduceIte, ← mul_sum]
          have hprod1 : (∑ g : {j : Fin s // j ≠ i} → BitString n,
              ∏ j : {j : Fin s // j ≠ i}, p (g j)) = 1 := by
            rw [← Fintype.prod_sum]
            refine prod_eq_one fun _ _ => ?_
            simpa [tsum_fintype] using p.tsum_coe
          rw [hprod1, mul_one]
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (mem_univ x) h
      simpa [p] using htsum
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  calc ∑ i : Fin s, ((vDist z r s).toOuterMeasure {u | u i ∉ hammingSphere z r}).toReal
      ≤ ∑ _i : Fin s, (r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) :=
        sum_le_sum fun i _ => (hcoord i).le.trans (prob_ball_not_mem_sphere_le hr z)
    _ = (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Hypergeometric Intersection Tail and Small-Overlap Rademacher Separation -/

/-- Elementary hypergeometric tail bound: for `10 * r ≤ n` and `x₁ ∈ Sphere_r(0^n)`, a uniform
`x₂ ~ Sphere_r(0^n)` satisfies `|(supp x₁) ∩ (supp x₂)| ≥ (5*r^2)/n + 1 + r^2/n` with probability
at most `(4/3) * (1/4)^(r^2/n)` (`sections/Boolean-lower-bound.tex:535-540`). -/
theorem prob_sphere_overlap_ge_le {n r : ℕ} (h10 : 10 * r ≤ n) (x₁ : BitString n)
    (hx₁ : x₁ ∈ hammingSphere (zeroBitString n) r) :
    let k₁ := (5 * r ^ 2) / n + 1
    let m := r ^ 2 / n
    ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (zeroBitString n) r)
      (hammingSphere_nonempty (zeroBitString n) (by omega))).toOuterMeasure
      {x₂ | k₁ + m ≤ (bitSupport x₁ ∩ bitSupport x₂).card}).toReal ≤
      (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
  classical
  intro k₁ m
  have hr : r ≤ n := by omega
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal, card_hammingSphere]
  simp only [Set.mem_ofPred_eq]
  -- Biject `hammingSphere (zeroBitString n) r` with `univ.powersetCard r` via `bitSupport`.
  have hbij : ((hammingSphere (zeroBitString n) r).filter
      fun x₂ => k₁ + m ≤ (bitSupport x₁ ∩ bitSupport x₂).card).card =
      ((univ : Finset (Fin n)).powersetCard r |>.filter
        fun B => k₁ + m ≤ (bitSupport x₁ ∩ B).card).card := by
    refine Finset.card_bij (fun x _ => bitSupport x) (fun x hx => ?_)
      (fun x _ a _ h => ?_) (fun B hB => ?_)
    · simp only [mem_filter, mem_hammingSphere, mem_powersetCard, subset_univ, true_and] at hx ⊢
      exact ⟨by rw [card_bitSupport]; exact hx.1, hx.2⟩
    · funext i
      have hi : i ∈ bitSupport x ↔ i ∈ bitSupport a := by rw [h]
      simp only [mem_bitSupport] at hi
      exact Bool.eq_iff_iff.2 hi
    · simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hB
      refine ⟨fun i => decide (i ∈ B), mem_filter.2 ⟨mem_hammingSphere.2 ?_, ?_⟩, ?_⟩
      · rw [← card_bitSupport]; convert hB.1; ext i; simp
      · convert hB.2 using 2; ext i; simp
      · ext i; simp
  rw [hbij]
  have hA : (bitSupport x₁).card = r := by rw [card_bitSupport]; exact mem_hammingSphere.1 hx₁
  rw [Cslib.card_filter_powersetCard_inter_ge (subset_univ _) hA, card_univ, Fintype.card_fin]
  let N : ℕ → ℕ := fun k => r.choose k * (n - r).choose (r - k)
  -- Ratio bound `4 * N (k + 1) ≤ N k` for all `k ≥ k₁`.
  have hratio : ∀ k, k₁ ≤ k → 4 * N (k + 1) ≤ N k := by
    intro k hk
    by_cases hkr : k < r
    · have hid1 : r.choose (k + 1) * (k + 1) = r.choose k * (r - k) :=
        Nat.choose_succ_right_eq r k
      have hid2 : (n - r).choose (r - k) * (r - k) =
          (n - r).choose (r - (k + 1)) * (n - 2 * r + k + 1) := by
        have h := Nat.choose_succ_right_eq (n - r) (r - (k + 1))
        have heq1 : r - (k + 1) + 1 = r - k := by omega
        have heq2 : n - r - (r - (k + 1)) = n - 2 * r + k + 1 := by omega
        rw [heq1, heq2] at h
        exact h
      have hprod : N (k + 1) * ((k + 1) * (n - 2 * r + k + 1)) = N k * ((r - k) * (r - k)) := by
        dsimp only [N]
        calc r.choose (k + 1) * (n - r).choose (r - (k + 1)) * ((k + 1) * (n - 2 * r + k + 1))
            = (r.choose (k + 1) * (k + 1)) * ((n - r).choose (r - (k + 1)) * (n - 2 * r + k +
              1)) := by ring
          _ = (r.choose k * (r - k)) * ((n - r).choose (r - k) * (r - k)) := by rw [hid1, ← hid2]
          _ = r.choose k * (n - r).choose (r - k) * ((r - k) * (r - k)) := by ring
      have hn_pos : 0 < n := by
        rcases eq_or_ne r 0 with rfl | hr0
        · omega
        · omega
      have hk1n : 5 * r ^ 2 ≤ k * n := by
        have hlt : 5 * r ^ 2 < ((5 * r ^ 2) / n + 1) * n := by
          have hdm := Nat.div_add_mod (5 * r ^ 2) n
          have hml := Nat.mod_lt (5 * r ^ 2) hn_pos
          nlinarith
        have hle : k₁ * n ≤ k * n := Nat.mul_le_mul_right n hk
        dsimp only [k₁] at hle
        omega
      have h5n : 4 * n ≤ 5 * (n - 2 * r) := by omega
      have h4sq : 4 * ((r - k) * (r - k)) ≤ (k + 1) * (n - 2 * r + k + 1) := by
        have hsq : (r - k) * (r - k) ≤ r ^ 2 := by
          have : r - k ≤ r := Nat.sub_le r k
          calc (r - k) * (r - k) ≤ r * r := Nat.mul_le_mul this this
            _ = r ^ 2 := by ring
        have h5 : 5 * (4 * ((r - k) * (r - k))) ≤ 5 * ((k + 1) * (n - 2 * r + k + 1)) := by
          calc 5 * (4 * ((r - k) * (r - k))) ≤ 4 * (5 * r ^ 2) := by linarith
            _ ≤ 4 * (k * n) := by linarith
            _ = k * (4 * n) := by ring
            _ ≤ k * (5 * (n - 2 * r)) := Nat.mul_le_mul_left k h5n
            _ = 5 * (k * (n - 2 * r)) := by ring
            _ ≤ 5 * ((k + 1) * (n - 2 * r + k + 1)) := by
                refine Nat.mul_le_mul_left 5 (Nat.mul_le_mul (by omega) (by omega))
        omega
      have hmul : 4 * N (k + 1) * ((r - k) * (r - k)) ≤ N k * ((r - k) * (r - k)) := by
        calc 4 * N (k + 1) * ((r - k) * (r - k))
            = N (k + 1) * (4 * ((r - k) * (r - k))) := by ring
          _ ≤ N (k + 1) * ((k + 1) * (n - 2 * r + k + 1)) := Nat.mul_le_mul_left _ h4sq
          _ = N k * ((r - k) * (r - k)) := hprod
      have hpos : 0 < (r - k) * (r - k) := Nat.mul_pos (by omega) (by omega)
      exact Nat.le_of_mul_le_mul_right hmul hpos
    · have h0 : r.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [N, h0]
  -- Geometric series sum bound: `3 * ∑_{j=0}^L N (a + j) ≤ 4 * N a` for `a ≥ k₁`.
  have hgeom : ∀ (L a : ℕ), k₁ ≤ a → 3 * ∑ j ∈ range (L + 1), N (a + j) ≤ 4 * N a := by
    intro L
    induction L with
    | zero => intro a _; simp; omega
    | succ L ih =>
        intro a ha
        rw [sum_range_succ']
        have h1 : 3 * ∑ j ∈ range (L + 1), N (a + (j + 1)) ≤ 4 * N (a + 1) := by
          have := ih (a + 1) (by omega)
          have hrew : (∑ j ∈ range (L + 1), N (a + (j + 1))) =
              ∑ j ∈ range (L + 1), N (a + 1 + j) :=
            sum_congr rfl fun j _ => by congr 1; omega
          rw [hrew]; exact this
        have h2 := hratio a ha
        simp only [add_zero]
        omega
  -- Decay bound: `4 ^ d * N (k₁ + d) ≤ N k₁`.
  have hdecay : ∀ d : ℕ, 4 ^ d * N (k₁ + d) ≤ N k₁ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        have h1 := hratio (k₁ + d) (by omega)
        have hpow : 4 ^ (d + 1) = 4 ^ d * 4 := by ring
        rw [hpow, show k₁ + (d + 1) = k₁ + d + 1 by omega]
        calc 4 ^ d * 4 * N (k₁ + d + 1) = 4 ^ d * (4 * N (k₁ + d + 1)) := by ring
          _ ≤ 4 ^ d * N (k₁ + d) := Nat.mul_le_mul_left _ h1
          _ ≤ N k₁ := ih
  -- Total sum `∑_{k=0}^r N k = n.choose r` (Vandermonde).
  have hvand : N k₁ ≤ n.choose r := by
    have hsum_all : ∑ j ∈ Icc 0 r, N j = n.choose r := by
      have h0 : ((univ : Finset (Fin n)).powersetCard r |>.filter
          fun B => 0 ≤ (bitSupport x₁ ∩ B).card).card = n.choose r := by
        have hf : ((univ : Finset (Fin n)).powersetCard r |>.filter
            fun B => 0 ≤ (bitSupport x₁ ∩ B).card) = (univ : Finset (Fin n)).powersetCard r := by
          ext B; simp
        rw [hf, card_powersetCard, card_univ, Fintype.card_fin]
      rw [← h0, Cslib.card_filter_powersetCard_inter_ge (subset_univ _) hA, card_univ,
        Fintype.card_fin]
    by_cases hk1 : k₁ ≤ r
    · exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_Icc.2 ⟨Nat.zero_le _, hk1⟩)).trans_eq
        hsum_all
    · have : r.choose k₁ = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [N, this]
  -- Combine into the final inequality.
  have htail_nat : 3 * 4 ^ m * ∑ j ∈ Icc (k₁ + m) r, N j ≤ 4 * n.choose r := by
    by_cases hkm : k₁ + m ≤ r
    · have hrew : ∑ j ∈ Icc (k₁ + m) r, N j = ∑ j ∈ range (r - (k₁ + m) + 1), N (k₁ + m + j) := by
        refine sum_nbij' (fun j => j - (k₁ + m)) (fun j => k₁ + m + j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
        · intro j hj; rw [mem_Icc] at hj; omega
        · intro j _; omega
        · intro j hj; rw [mem_Icc] at hj; congr 1; omega
      rw [hrew]
      have h1 := hgeom (r - (k₁ + m)) (k₁ + m) (Nat.le_add_right k₁ m)
      have h2 := hdecay m
      calc 3 * 4 ^ m * ∑ j ∈ range (r - (k₁ + m) + 1), N (k₁ + m + j)
          = 4 ^ m * (3 * ∑ j ∈ range (r - (k₁ + m) + 1), N (k₁ + m + j)) := by ring
        _ ≤ 4 ^ m * (4 * N (k₁ + m)) := Nat.mul_le_mul_left _ h1
        _ = 4 * (4 ^ m * N (k₁ + m)) := by ring
        _ ≤ 4 * N k₁ := Nat.mul_le_mul_left _ h2
        _ ≤ 4 * n.choose r := Nat.mul_le_mul_left _ hvand
    · have : Icc (k₁ + m) r = ∅ := Icc_eq_empty (by omega)
      simp [this]
  have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  rw [div_le_iff₀ hchoose_pos]
  have hR : (3 : ℝ) * (4 : ℝ) ^ m * ((∑ j ∈ Icc (k₁ + m) r, N j : ℕ) : ℝ) ≤
      4 * (n.choose r : ℝ) := by exact_mod_cast htail_nat
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h1 : ((∑ j ∈ Icc (k₁ + m) r, N j : ℕ) : ℝ) ≤
      (4 / 3 : ℝ) * ((n.choose r : ℝ) / (4 : ℝ) ^ m) := by
    have hdiv : ((∑ j ∈ Icc (k₁ + m) r, N j : ℕ) : ℝ) ≤
        4 * (n.choose r : ℝ) / (3 * (4 : ℝ) ^ m) := (le_div_iff₀ (by positivity)).2 (by linarith)
    calc ((∑ j ∈ Icc (k₁ + m) r, N j : ℕ) : ℝ)
        ≤ 4 * (n.choose r : ℝ) / (3 * (4 : ℝ) ^ m) := hdiv
      _ = (4 / 3 : ℝ) * ((n.choose r : ℝ) / (4 : ℝ) ^ m) := by field_simp
  calc ((∑ j ∈ Icc (k₁ + m) r, N j : ℕ) : ℝ)
      ≤ (4 / 3 : ℝ) * ((n.choose r : ℝ) / (4 : ℝ) ^ m) := h1
    _ = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m * (n.choose r : ℝ) := by
        rw [one_div, inv_pow, div_eq_mul_inv]; ring

/-- Anti-concentration of Rademacher sums: `Pr[|∑_{i ∈ S} ζ_i| ≤ L] ≤ (L + 1) / √(|S| + 1)`
for all `S : Finset (Fin n)` and `L ≥ 0`. -/
theorem rademacher_abs_le_prob_le {n : ℕ} (S : Finset (Fin n)) {L : ℝ} (hL : 0 ≤ L) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | |(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ)| ≤ L}).toReal ≤
      (L + 1) / Real.sqrt ((S.card : ℝ) + 1) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  set m := S.card
  let K : Finset ℕ := (range (m + 1)).filter fun k => |2 * (k : ℝ) - (m : ℝ)| ≤ L
  have hK_card : (K.card : ℝ) ≤ L + 1 := by
    rcases K.eq_empty_or_nonempty with hE | hne
    · rw [hE, card_empty, Nat.cast_zero]; linarith
    · let k₀ := K.min' hne
      have hk₀_mem : k₀ ∈ K := min'_mem K hne
      have hk₀_cond : |2 * (k₀ : ℝ) - (m : ℝ)| ≤ L := (mem_filter.1 hk₀_mem).2
      have hsub : K ⊆ Icc k₀ (k₀ + ⌊L⌋₊) := by
        intro k hk
        rw [mem_Icc]
        refine ⟨min'_le K k hk, ?_⟩
        have hk_cond : |2 * (k : ℝ) - (m : ℝ)| ≤ L := (mem_filter.1 hk).2
        have hdiff : (k : ℝ) - (k₀ : ℝ) ≤ L := by
          have h1 : 2 * (k : ℝ) - (m : ℝ) ≤ L := (abs_le.1 hk_cond).2
          have h2 : -L ≤ 2 * (k₀ : ℝ) - (m : ℝ) := (abs_le.1 hk₀_cond).1
          linarith
        have hle_k : k₀ ≤ k := min'_le K k hk
        have hnat : ((k - k₀ : ℕ) : ℝ) ≤ L := by rw [Nat.cast_sub hle_k]; exact hdiff
        have : k - k₀ ≤ ⌊L⌋₊ := (Nat.le_floor_iff hL).2 hnat
        omega
      have hc : K.card ≤ ⌊L⌋₊ + 1 := by
        calc K.card ≤ (Icc k₀ (k₀ + ⌊L⌋₊)).card := card_le_card hsub
          _ = ⌊L⌋₊ + 1 := by rw [Nat.card_Icc]; omega
      have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL
      have hcR : (K.card : ℝ) ≤ (⌊L⌋₊ : ℝ) + 1 := by exact_mod_cast hc
      linarith
  have hsum_eq (ζ : BitString n) :
      ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) =
        2 * (#{i ∈ S | ζ i = true} : ℝ) - (m : ℝ) := by
    have hpart : m = #{i ∈ S | ζ i = true} + #{i ∈ S | ζ i = false} := by
      have h := card_filter_add_card_filter_not (s := S) (fun i => ζ i = true)
      have hf : S.filter (fun i => ¬ ζ i = true) = S.filter (fun i => ζ i = false) := by
        ext i; simp
      rw [hf] at h; exact h.symm
    have hsplit : (∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)) =
        (#{i ∈ S | ζ i = true} : ℤ) - (#{i ∈ S | ζ i = false} : ℤ) := by
      simp only [card_filter, Nat.cast_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by cases ζ i <;> simp
    have hR : ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) =
        (#{i ∈ S | ζ i = true} : ℝ) - (#{i ∈ S | ζ i = false} : ℝ) := by
      rw [hsplit]; push_cast; rfl
    have hmR : (m : ℝ) = (#{i ∈ S | ζ i = true} : ℝ) + (#{i ∈ S | ζ i = false} : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hcount : #{ζ : BitString n | |(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ)| ≤ L} =
      2 ^ (n - m) * ∑ k ∈ K, m.choose k := by
    have hfilt : (univ.filter fun ζ : BitString n =>
        |(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ)| ≤ L) =
        K.biUnion fun k => univ.filter fun ζ : BitString n => #{i ∈ S | ζ i = true} = k := by
      ext ζ
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, K, mem_range]
      have hInt : ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) =
          (∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ) := by push_cast; rfl
      rw [← hInt, hsum_eq ζ]
      constructor
      · intro h
        refine ⟨#{i ∈ S | ζ i = true}, ⟨?_, h⟩, rfl⟩
        exact Nat.lt_succ_of_le (card_filter_le _ _)
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk
    rw [hfilt, card_biUnion (fun a _ b _ hab =>
      disjoint_filter.2 fun _ _ h1 h2 => hab (h1.symm.trans h2)), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    let e : BitString n ≃ (S → Bool) × ({i // i ∉ S} → Bool) :=
      Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
    have hbij : #{ζ : BitString n | #{i ∈ S | ζ i = true} = k} =
        #{g : S → Bool | #{i : S | g i = true} = k} * 2 ^ (n - m) := by
      have h := Finset.card_bij (fun ζ _ => e ζ)
        (s := univ.filter fun ζ : BitString n => #{i ∈ S | ζ i = true} = k)
        (t := (univ.filter fun g : S → Bool => #{i : S | g i = true} = k) ×ˢ univ)
        (fun ζ hζ => by
          simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hζ ⊢
          rw [← hζ]
          refine Finset.card_bij (fun i _ => i.1) (fun i hi => by
              simp only [mem_filter, mem_univ, true_and, e] at hi ⊢; exact ⟨i.2, hi⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun i hi => by
              simp only [mem_filter] at hi
              exact ⟨⟨i, hi.1⟩, mem_filter.2 ⟨mem_univ _, by simpa [e] using hi.2⟩, rfl⟩))
        (fun _ _ _ _ h => e.injective h)
        (fun p hp => by
          simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp
          refine ⟨e.symm p, mem_filter.2 ⟨mem_univ _, ?_⟩, e.apply_symm_apply p⟩
          rw [← hp]
          refine Finset.card_bij (fun i hi => ⟨i, (mem_filter.1 hi).1⟩)
            (fun i hi => by
              simp only [mem_filter, mem_univ, true_and] at hi ⊢
              have := congrArg (fun q => q.1 ⟨i, hi.1⟩) (e.apply_symm_apply p)
              simpa [e, hi.1] using this ▸ hi.2)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun i hi => by
              simp only [mem_filter, mem_univ, true_and] at hi
              have := congrArg (fun q => q.1 i) (e.apply_symm_apply p)
              exact ⟨i.1, mem_filter.2 ⟨i.2, by simpa [e, i.2] using this.symm ▸ hi⟩, rfl⟩))
      rw [h, card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have hpow : #{g : S → Bool | #{i : S | g i = true} = k} = m.choose k := by
      have h := Finset.card_bij (fun g _ => univ.filter fun i : S => g i = true)
        (s := univ.filter fun g : S → Bool => #{i : S | g i = true} = k)
        (t := (univ : Finset S).powersetCard k)
        (fun g hg => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hg).2⟩)
        (fun g₁ _ g₂ _ heq => by
          funext i
          have : i ∈ univ.filter (fun j : S => g₁ j = true) ↔
              i ∈ univ.filter (fun j : S => g₂ j = true) := by rw [heq]
          simp only [mem_filter, mem_univ, true_and] at this
          exact Bool.eq_iff_iff.2 this)
        (fun T hT => by
          rw [mem_powersetCard] at hT
          refine ⟨fun i => decide (i ∈ T), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · convert hT.2; ext i; simp
          · ext i; simp)
      rw [h, card_powersetCard, card_univ, Fintype.card_coe]
    rw [hbij, hpow, mul_comm]
  have hmid : (m.choose (m / 2) : ℝ) ≤ (2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) := by
    have hsq := Cslib.choose_half_sq_mul_le m
    have hsqR : ((m.choose (m / 2) : ℝ)) ^ 2 * ((m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
      exact_mod_cast hsq
    have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at hsqR
    have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ hsqrt_pos]
    have hsq_le : ((m.choose (m / 2) : ℝ) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsqR
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hsum_le : (∑ k ∈ K, m.choose k : ℝ) ≤
    (K.card : ℝ) * ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) := by
    calc (∑ k ∈ K, (m.choose k : ℝ))
        ≤ ∑ _k ∈ K, (m.choose (m / 2) : ℝ) :=
          sum_le_sum fun k _ => by exact_mod_cast Nat.choose_le_middle k m
      _ = (K.card : ℝ) * (m.choose (m / 2) : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (K.card : ℝ) * ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) := by gcongr
  have h2n : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hm_le : m ≤ n := by simpa [m] using card_le_univ S
  simp only [Set.mem_ofPred_eq]
  rw [hcount, h2n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  have hpow_eq : (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hm_le]
  rw [div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ (n - m) * ∑ k ∈ K, (m.choose k : ℝ)
      ≤ (2 : ℝ) ^ (n - m) * ((K.card : ℝ) * ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1))) := by gcongr
    _ = ((K.card : ℝ) / Real.sqrt ((m : ℝ) + 1)) * ((2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m) := by ring
    _ = ((K.card : ℝ) / Real.sqrt ((m : ℝ) + 1)) * (2 : ℝ) ^ n := by rw [hpow_eq]
    _ ≤ ((L + 1) / Real.sqrt ((m : ℝ) + 1)) * (2 : ℝ) ^ n := by gcongr

/-- Second moment of a Rademacher sum: `∑_ζ (∑_{i ∈ S} ζ_i)^2 = 2^n * |S|`. -/
private theorem rademacher_second_moment {n : ℕ} (S : Finset (Fin n)) :
    ∑ ζ : BitString n, ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) ^ 2 =
      (2 : ℝ) ^ n * (S.card : ℝ) := by
  classical
  have hsq (ζ : BitString n) :
      ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (if ζ i then (1 : ℝ) else -1) * (if ζ j then (1 : ℝ) else -1) := by
    have hcast : ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) =
        ∑ i ∈ S, (if ζ i then (1 : ℝ) else -1) := by
      push_cast; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
    rw [hcast, sq, sum_mul_sum]
  simp_rw [hsq]
  rw [sum_comm]
  have houter : ∀ i ∈ S, (∑ ζ : BitString n, ∑ j ∈ S,
      (if ζ i then (1 : ℝ) else -1) * (if ζ j then (1 : ℝ) else -1)) = (2 : ℝ) ^ n := by
    intro i hi
    rw [sum_comm, sum_eq_single i]
    · have h1 : ∀ ζ : BitString n,
          (if ζ i then (1 : ℝ) else -1) * (if ζ i then (1 : ℝ) else -1) = 1 := fun ζ => by
        cases ζ i <;> norm_num
      simp_rw [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · intro j _ hji
      -- Flip coordinate `j` to cancel the sum to `0`.
      let flip (ζ : BitString n) : BitString n := fun k => if k = j then !(ζ k) else ζ k
      have hflip_inv : Function.Involutive flip := fun ζ => by
        funext k; by_cases h : k = j <;> simp [flip, h]
      have hneg : ∀ ζ : BitString n,
          (if flip ζ i then (1 : ℝ) else -1) * (if flip ζ j then (1 : ℝ) else -1) =
            -((if ζ i then (1 : ℝ) else -1) * (if ζ j then (1 : ℝ) else -1)) := fun ζ => by
        have hij : i ≠ j := hji.symm
        simp only [flip, hij, ↓reduceIte]
        cases ζ i <;> cases ζ j <;> norm_num
      have hsum_eq : ∑ ζ : BitString n,
          (if ζ i then (1 : ℝ) else -1) * (if ζ j then (1 : ℝ) else -1) =
          -(∑ ζ : BitString n,
            (if ζ i then (1 : ℝ) else -1) * (if ζ j then (1 : ℝ) else -1)) := by
        rw [← sum_neg_distrib]
        conv_lhs =>
          rw [← Equiv.sum_comp (Equiv.ofBijective flip hflip_inv.bijective)]
        refine sum_congr rfl fun ζ _ => hneg ζ
      linarith
    · intro h; exact absurd hi h
  rw [sum_congr rfl houter, sum_const, nsmul_eq_mul, mul_comm]

/-- Chebyshev bound for Rademacher sums: `Pr[|∑_{i ∈ S} ζ_i| > L] ≤ |S| / L^2` for `L > 0`. -/
theorem rademacher_chebyshev {n : ℕ} (S : Finset (Fin n)) {L : ℝ} (hL : 0 < L) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | L < |(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ)|}).toReal ≤
      (S.card : ℝ) / L ^ 2 := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have h2n : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [h2n, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmark : (#{ζ : BitString n | L < |(∑ i ∈ S,
    (if ζ i then (1 : ℤ) else -1) : ℝ)|} : ℝ) * L ^ 2 ≤
      ∑ ζ : BitString n, ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) ^ 2 := by
    rw [card_filter, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun ζ _ => ?_
    split_ifs with hζ
    · rw [Nat.cast_one, one_mul]
      have hcast : ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) =
          (∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ) := by push_cast; rfl
      rw [hcast, ← sq_abs (∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℝ)]
      exact pow_le_pow_left₀ hL.le hζ.le 2
    · rw [Nat.cast_zero, zero_mul]; exact sq_nonneg _
  rw [rademacher_second_moment] at hmark
  linarith

/-- Small-overlap Rademacher separation (`sections/Boolean-lower-bound.tex:551-563`): if
`S₁.card = S₂.card = r` and `|S₁ ∩ S₂| ≤ r / 100000`, then for `r ≥ 40000` a uniform
`ζ ~ {±1}^n` separates `S₁` and `S₂` across `0` with probability at least `1 / 5`. -/
theorem rademacher_small_overlap_sep_prob {n r : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : S₁.card = r) (hS₂ : S₂.card = r) (hr : 40000 ≤ r)
    (hover : ((S₁ ∩ S₂).card : ℝ) ≤ (r : ℝ) / 100000) :
    (1 / 5 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | decide (0 ≤ ∑ i ∈ S₁, (if ζ i then (1 : ℤ) else -1)) ≠
           decide (0 ≤ ∑ i ∈ S₂, (if ζ i then (1 : ℤ) else -1))}).toReal := by
  classical
  let I := S₁ ∩ S₂
  let A := S₁ \ I
  let B := S₂ \ I
  have hIA : Disjoint I A := disjoint_sdiff
  have hIB : Disjoint I B := disjoint_sdiff
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.2 fun i hiA hiB => ?_
    have hi1 : i ∈ S₁ := (mem_sdiff.1 hiA).1
    have hi2 : i ∈ S₂ := (mem_sdiff.1 hiB).1
    exact (mem_sdiff.1 hiA).2 (mem_inter.2 ⟨hi1, hi2⟩)
  have hS₁_eq : I ∪ A = S₁ := union_sdiff_of_subset inter_subset_left
  have hS₂_eq : I ∪ B = S₂ := union_sdiff_of_subset inter_subset_right
  have hI_le : I.card ≤ r := by
    rw [← hS₁]; exact card_le_card inter_subset_left
  have hA_card : A.card = r - I.card := by
    rw [card_sdiff, inter_eq_left.2 inter_subset_left, hS₁]
  have hB_card : B.card = r - I.card := by
    rw [card_sdiff, inter_eq_left.2 inter_subset_right, hS₂]
  let L : ℝ := 0.01 * Real.sqrt (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hL_pos : 0 < L := by positivity
  let s (T : Finset (Fin n)) (ζ : BitString n) : ℤ := ∑ i ∈ T, (if ζ i then (1 : ℤ) else -1)
  have hcast_s (T : Finset (Fin n)) (ζ : BitString n) :
      ((s T ζ : ℤ) : ℝ) = (∑ i ∈ T, (if ζ i then (1 : ℤ) else -1) : ℝ) := by
    dsimp only [s]; push_cast; rfl
  have hsub : {ζ : BitString n | |(s I ζ : ℝ)| ≤ L ∧ L < (s A ζ : ℝ) ∧ (s B ζ : ℝ) < -L} ⊆
      {ζ | decide (0 ≤ s S₁ ζ) ≠ decide (0 ≤ s S₂ ζ)} := by
    intro ζ ⟨hIζ, hAζ, hBζ⟩
    simp only [Set.mem_ofPred_eq, s, ← hS₁_eq, ← hS₂_eq, sum_union hIA,
      sum_union hIB] at hIζ hAζ hBζ ⊢
    have h1 : (0 : ℝ) < ((s I ζ + s A ζ : ℤ) : ℝ) := by
      have hle : -(L : ℝ) ≤ (s I ζ : ℝ) := (abs_le.1 hIζ).1
      push_cast; linarith
    have h2 : ((s I ζ + s B ζ : ℤ) : ℝ) < 0 := by
      have hle : (s I ζ : ℝ) ≤ L := (abs_le.1 hIζ).2
      push_cast; linarith
    have h1' : (0 : ℤ) ≤ s I ζ + s A ζ := by
      have : (0 : ℝ) ≤ ((s I ζ + s A ζ : ℤ) : ℝ) := h1.le
      exact_mod_cast this
    have h2' : ¬ (0 : ℤ) ≤ s I ζ + s B ζ := by
      intro hc
      have : (0 : ℝ) ≤ ((s I ζ + s B ζ : ℤ) : ℝ) := by exact_mod_cast hc
      linarith
    simp only [s] at h1' h2'
    simp [h1', h2']
  -- Factor probability across `I`, `A`, `B` using `uniform_indep_prob_split` twice.
  have hdep (T : Finset (Fin n)) (ζ₁ ζ₂ : BitString n) (h : ∀ i ∈ T, ζ₁ i = ζ₂ i) :
      s T ζ₁ = s T ζ₂ := sum_congr rfl fun i hi => by rw [h i hi]
  have hfact1 :
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | |(s I ζ : ℝ)| ≤ L ∧ L < (s A ζ : ℝ) ∧ (s B ζ : ℝ) < -L}).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | |(s I ζ : ℝ)| ≤ L}).toReal *
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | L < (s A ζ : ℝ) ∧ (s B ζ : ℝ) < -L}).toReal := by
    refine uniform_indep_prob_split I _ _ (fun _ _ h => by rw [hdep I _ _ h]) (fun _ _ h => ?_)
    rw [hdep A _ _ (fun i hi => h i (Finset.disjoint_right.1 hIA hi)),
      hdep B _ _ (fun i hi => h i (Finset.disjoint_right.1 hIB hi))]
  have hfact2 :
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | L < (s A ζ : ℝ) ∧ (s B ζ : ℝ) < -L}).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | L < (s A ζ : ℝ)}).toReal *
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | (s B ζ : ℝ) < -L}).toReal :=
    uniform_indep_prob_split A _ _ (fun _ _ h => by rw [hdep A _ _ h])
      (fun _ _ h => by rw [hdep B _ _ (fun i hi => h i (Finset.disjoint_right.1 hAB hi))])
  -- Factor 1: `Pr[|s I| ≤ L] ≥ 9/10`.
  have hP_I : (9 / 10 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | |(s I ζ : ℝ)| ≤ L}).toReal := by
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.uniformOfFintype (BitString n)) {ζ | |(s I ζ : ℝ)| ≤ L}
    have hceq : ({ζ : BitString n | |(s I ζ : ℝ)| ≤ L})ᶜ = {ζ | L < |(s I ζ : ℝ)|} := by
      ext ζ; simp
    rw [hceq] at hcomp
    have hcheb : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | L < |(s I ζ : ℝ)|}).toReal ≤ 1 / 10 := by
      have h1 := rademacher_chebyshev I hL_pos
      simp_rw [← hcast_s I] at h1
      have hLsq : L ^ 2 = (r : ℝ) / 10000 := by
        dsimp only [L]; rw [mul_pow, Real.sq_sqrt hr_pos.le]; ring
      rw [hLsq] at h1
      have h2 : (I.card : ℝ) / ((r : ℝ) / 10000) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hover]
      exact h1.trans h2
    linarith only [hcomp, hcheb]
  -- Factors 2 & 3: `Pr[s A > L] ≥ 0.478` and `Pr[s B < -L] ≥ 0.478`.
  have hhalf_gt : ∀ (T : Finset (Fin n)), (r : ℝ) / 2 ≤ (T.card : ℝ) →
      (0.478 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | L < (s T ζ : ℝ)}).toReal := by
    intro T hT
    have h1 := half_le_rademacher_sum_nonneg_prob T
    have h2 := rademacher_abs_le_prob_le T hL_pos.le
    have hsubT : {ζ : BitString n | 0 ≤ s T ζ} ⊆
        {ζ | |(s T ζ : ℝ)| ≤ L} ∪ {ζ | L < (s T ζ : ℝ)} := by
      intro ζ hζ
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hζ ⊢
      have hnn : (0 : ℝ) ≤ (s T ζ : ℝ) := by exact_mod_cast hζ
      rw [abs_of_nonneg hnn]
      exact le_or_gt _ L
    have hunion : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | 0 ≤ s T ζ}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | |(s T ζ : ℝ)| ≤ L}).toReal +
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | L < (s T ζ : ℝ)}).toReal := by
      have henn := (MeasureTheory.measure_mono hsubT).trans
        (MeasureTheory.measure_union_le
          (μ := (Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure) _ _)
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
         Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) henn
      rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htr
    have hsmall : (L + 1) / Real.sqrt ((T.card : ℝ) + 1) ≤ 0.022 := by
      have hsqrt_ge : Real.sqrt (r : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((T.card : ℝ) + 1) := by
        rw [← Real.sqrt_div hr_pos.le]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsqrt_pos : 0 < Real.sqrt (r : ℝ) / Real.sqrt 2 := by positivity
      have hsqrt_r : (200 : ℝ) ≤ Real.sqrt (r : ℝ) := by
        calc (200 : ℝ) = Real.sqrt 40000 := by
                rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hr)
      have hsqrt2 : Real.sqrt 2 ≤ 1.42 := by
        calc Real.sqrt 2 ≤ Real.sqrt (1.42 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 1.42 := Real.sqrt_sq (by norm_num)
      calc (L + 1) / Real.sqrt ((T.card : ℝ) + 1)
          ≤ (L + 1) / (Real.sqrt (r : ℝ) / Real.sqrt 2) := by gcongr
        _ = (0.01 + 1 / Real.sqrt (r : ℝ)) * Real.sqrt 2 := by
            dsimp only [L]; field_simp
        _ ≤ (0.01 + 1 / 200) * 1.42 := by gcongr
        _ ≤ 0.022 := by norm_num
    have hle0 : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | |(s T ζ : ℝ)| ≤ L}).toReal ≤ 0.022 := by
      refine (le_trans ?_ h2).trans hsmall
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun ζ hζ => ?_)
      simp only [Set.mem_ofPred_eq] at hζ ⊢
      rwa [← hcast_s T ζ]
    dsimp only [s] at hunion
    linarith only [h1, hunion, hle0]
  have hA_ge : (r : ℝ) / 2 ≤ (A.card : ℝ) := by
    rw [hA_card, Nat.cast_sub hI_le]; linarith only [hover]
  have hB_ge : (r : ℝ) / 2 ≤ (B.card : ℝ) := by
    rw [hB_card, Nat.cast_sub hI_le]; linarith only [hover]
  have hP_A : (0.478 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | L < (s A ζ : ℝ)}).toReal := hhalf_gt A hA_ge
  have hP_B : (0.478 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | (s B ζ : ℝ) < -L}).toReal := by
    have hneg : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | (s B ζ : ℝ) < -L}).toReal =
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | L < (s B ζ : ℝ)}).toReal := by
      simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
      congr 1
      exact_mod_cast Finset.card_bij (fun (ζ : BitString n) _ => fun i => !(ζ i))
        (fun ζ hζ => by
          simp only [mem_filter, mem_univ, true_and, s] at hζ ⊢
          have hn : ∑ i ∈ B, (if !(ζ i) then (1 : ℤ) else -1) =
              -(∑ i ∈ B, (if ζ i then (1 : ℤ) else -1)) := by
            rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
          rw [hn, Int.cast_neg]; linarith only [hζ])
        (fun ζ₁ _ ζ₂ _ heq => by funext i; simpa using congrFun heq i)
        (fun ζ hζ => ⟨fun i => !(ζ i), by
          simp only [mem_filter, mem_univ, true_and, s] at hζ ⊢
          have hn : ∑ i ∈ B, (if !(ζ i) then (1 : ℤ) else -1) =
              -(∑ i ∈ B, (if ζ i then (1 : ℤ) else -1)) := by
            rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
          rw [hn, Int.cast_neg]; linarith only [hζ], by funext i; simp⟩)
    rw [hneg]
    exact hhalf_gt B hB_ge
  have hmono : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | |(s I ζ : ℝ)| ≤ L ∧ L < (s A ζ : ℝ) ∧ (s B ζ : ℝ) < -L}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | decide (0 ≤ s S₁ ζ) ≠ decide (0 ≤ s S₂ ζ)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  rw [hfact1, hfact2] at hmono
  have hprod_ge : (1 / 5 : ℝ) ≤ (9 / 10 : ℝ) * (0.478 * 0.478) := by norm_num
  have hmul : (9 / 10 : ℝ) * (0.478 * 0.478) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | |(s I ζ : ℝ)| ≤ L}).toReal *
      (((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | L < (s A ζ : ℝ)}).toReal *
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | (s B ζ : ℝ) < -L}).toReal) := by
    have hmul2 : (0.478 : ℝ) * 0.478 ≤
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | L < (s A ζ : ℝ)}).toReal *
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | (s B ζ : ℝ) < -L}).toReal := by gcongr
    gcongr
  linarith


end Papers.arxiv_2511_06171
