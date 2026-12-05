module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.DyadicFreezing

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Associated Freezing Interaction (Remark 3.7) and Substitution Complexity (Corollary 3.8)

This module formalizes Remark 3.7 (`rem:freezing-Phi`) and Corollary 3.8 (`cor:entropy_gap`) of
Chazottes--Kucherenko--Quas (arXiv:2504.20881):

## Main declarations

* `freezingInteraction`, `isInSpaceB_freezingInteraction`,
  `not_isInSpaceS_freezingInteraction_of_not_summable`, `not_summable_of_dyadic_lower_bound`,
  `tsum_freezingInteraction_statBox_eq_potentialOfSeq`,
  `integral_potentialOfInteraction_freezingInteraction_eq`, `rem_freezing_Phi`:
  Remark 3.7 (`rem:freezing-Phi`), constructing the associated shift-invariant interaction in
  $\mathcal{B} \setminus \mathcal{S}$ and proving thermodynamic equivalence with
  `potentialOfSeq X₀ a`.
* `rectBox`, `ConstantBoxSub`, `IsConstantBoxSubSubshift`,
  `zdLanguageCard_le_of_constantBoxSub`, `zdTopEntropy_eq_zero_of_constantBoxSub`,
  `cor_entropy_gap`: Corollary 3.8 (`cor:entropy_gap`) and Robinson's polynomial complexity bound
  for constant-box $\mathbb{Z}^d$-substitution subshifts.

## Source correspondence

* Remark 3.7 (`rem:freezing-Phi`) and Corollary 3.8 (`cor:entropy_gap`) of `arXiv:2504.20881`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Remark 3.7 (`rem:freezing-Phi`): Associated Interaction in `ℬ \ 𝒮` -/

section Remark37

variable {A : Type*} {d : ℕ}

private lemma tendsto_two_pow_atTop' : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) tendsto_id

private lemma eq_of_image_statBox_eq (hd : 0 < d) {n₁ n₂ : ℕ} {v₁ v₂ : Fin d → ℤ}
    (h : (statBox d n₁).image (· + v₁) = (statBox d n₂).image (· + v₂)) :
    n₁ = n₂ ∧ v₁ = v₂ := by
  have hcard : (2 * n₁ + 1) ^ d = (2 * n₂ + 1) ^ d := by
    have := congrArg Finset.card h
    simpa only [Finset.card_image_of_injective _ (add_left_injective _), card_statBox] using this
  have hn : n₁ = n₂ := by have := Nat.pow_left_injective hd.ne' hcard; omega
  subst hn
  refine ⟨rfl, funext fun r ↦ ?_⟩
  have hmem1 : (fun _ : Fin d ↦ (n₁ : ℤ)) + v₁ ∈ (statBox d n₁).image (· + v₂) :=
    h ▸ Finset.mem_image_of_mem _ (mem_statBox.mpr fun _ ↦ ⟨by omega, le_rfl⟩)
  have hmem2 : (fun _ : Fin d ↦ (n₁ : ℤ)) + v₂ ∈ (statBox d n₁).image (· + v₁) :=
    h.symm ▸ Finset.mem_image_of_mem _ (mem_statBox.mpr fun _ ↦ ⟨by omega, le_rfl⟩)
  obtain ⟨u₁, hu₁, heq₁⟩ := Finset.mem_image.mp hmem1
  obtain ⟨u₂, hu₂, heq₂⟩ := Finset.mem_image.mp hmem2
  have h1 := congrFun heq₁ r; have h2 := congrFun heq₂ r
  have hb1 := (mem_statBox.mp hu₁ r).2; have hb2 := (mem_statBox.mp hu₂ r).2
  simp only [Pi.add_apply] at h1 h2; omega

/-- Remark 3.7 (`rem:freezing-Phi`): shift-invariant interaction `Φ` with
`Φ_{statBox d n + v}(x) = a_{n+1} - a_n` if `(shift v x)|_{statBox d n} ∉ L(X₀)` and `0`
otherwise (and `0` off translates of `statBox d n`). -/
def freezingInteraction [TopologicalSpace A] (hd : 0 < d) (X₀ : Subshift A (Fin d → ℤ))
    (a : ℕ → ℝ) : ZdInteraction A d where
  eval Λ x := by
    classical
    exact if h : ∃ p : ℕ × (Fin d → ℤ), Λ = (statBox d p.1).image (· + p.2) then
      if (fun u : statBox d h.choose.1 ↦ shift h.choose.2 x u.1) ∉
          zdBoxPatterns X₀.carrier (statBox d h.choose.1) then
        a (h.choose.1 + 1) - a h.choose.1
      else 0
    else 0
  depends_on Λ x y hxy := by
    classical
    by_cases h : ∃ p : ℕ × (Fin d → ℤ), Λ = (statBox d p.1).image (· + p.2)
    · have hfun : (fun u : statBox d h.choose.1 ↦ shift h.choose.2 x u.1) =
          fun u : statBox d h.choose.1 ↦ shift h.choose.2 y u.1 := funext fun u ↦ by
        simp only [shift_apply, add_comm h.choose.2 u.1]
        exact hxy (u.1 + h.choose.2)
          ((Finset.ext_iff.mp h.choose_spec _).mpr (Finset.mem_image_of_mem (· + h.choose.2) u.2))
      simp only [h, ↓reduceDIte, hfun]
    · simp only [h, ↓reduceDIte]
  shift_inv w Λ x := by
    classical
    have hiff : (∃ p : ℕ × (Fin d → ℤ), Λ = (statBox d p.1).image (· + p.2)) ↔
        (∃ p : ℕ × (Fin d → ℤ), Λ.image (· + w) = (statBox d p.1).image (· + p.2)) := by
      refine ⟨fun ⟨⟨n, v⟩, h⟩ ↦ ⟨⟨n, v + w⟩, ?_⟩, fun ⟨⟨n, v⟩, h⟩ ↦ ⟨⟨n, v - w⟩, ?_⟩⟩
      · rw [h, Finset.image_image]; congr 1; ext u; simp [add_assoc]
      · ext u
        have hu : u + w ∈ Λ.image (· + w) ↔ u + w ∈ (statBox d n).image (· + v) := by rw [h]
        simp only [Finset.mem_image] at hu ⊢
        refine ⟨fun huΛ ↦ ?_, fun ⟨z, hz, hzu⟩ ↦ ?_⟩
        · obtain ⟨z, hz, hzw⟩ := hu.mp ⟨u, huΛ, rfl⟩
          exact ⟨z, hz, by rw [← add_sub_assoc, hzw, add_sub_cancel_right]⟩
        · obtain ⟨z', hz', hzz'⟩ := hu.mpr ⟨z, hz, by rw [← hzu]; abel⟩
          rwa [add_right_cancel hzz'] at hz'
    by_cases h : ∃ p : ℕ × (Fin d → ℤ), Λ = (statBox d p.1).image (· + p.2)
    · have h' := hiff.mp h
      simp only [h, h', ↓reduceDIte]
      have hbox : (statBox d h.choose.1).image (· + (h.choose.2 + w)) =
          (statBox d h'.choose.1).image (· + h'.choose.2) := by
        calc (statBox d h.choose.1).image (· + (h.choose.2 + w))
            = ((statBox d h.choose.1).image (· + h.choose.2)).image (· + w) := by
              rw [Finset.image_image]; congr 1; ext u; simp [add_assoc]
          _ = Λ.image (· + w) := congrArg (Finset.image (· + w)) h.choose_spec.symm
          _ = (statBox d h'.choose.1).image (· + h'.choose.2) := h'.choose_spec
      obtain ⟨hn, hv⟩ := eq_of_image_statBox_eq hd hbox
      have hpat_iff :
          ((fun u : statBox d h.choose.1 ↦ shift h.choose.2 (shift w x) u.1) ∈
            zdBoxPatterns X₀.carrier (statBox d h.choose.1)) ↔
          ((fun u : statBox d h'.choose.1 ↦ shift h'.choose.2 x u.1) ∈
            zdBoxPatterns X₀.carrier (statBox d h'.choose.1)) := by
        have hsh : shift h.choose.2 (shift w x) = shift (h.choose.2 + w) x := by
          ext u; simp only [shift_apply]; congr 1; abel
        rw [hsh, hv]
        generalize h.choose.1 = n₁ at hn ⊢
        subst hn; rfl
      exact if_congr (not_congr hpat_iff) (by rw [hn]) rfl
    · have h' : ¬ ∃ p : ℕ × (Fin d → ℤ), Λ.image (· + w) = (statBox d p.1).image (· + p.2) :=
        fun h' ↦ h (hiff.mpr h')
      simp only [h, h', ↓reduceDIte]
  eval_empty x := by
    classical
    have hnot : ¬ ∃ p : ℕ × (Fin d → ℤ), (∅ : Finset (Fin d → ℤ)) =
        (statBox d p.1).image (· + p.2) := by
      rintro ⟨⟨n, v⟩, h⟩
      exact Finset.notMem_empty ((0 : Fin d → ℤ) + v)
        (h ▸ Finset.mem_image_of_mem _ (zero_mem_statBox d n))
    simp only [hnot, ↓reduceDIte]

lemma freezingInteraction_eval_image_statBox [TopologicalSpace A] (hd : 0 < d)
    (X₀ : Subshift A (Fin d → ℤ)) (a : ℕ → ℝ) (n : ℕ) (v : Fin d → ℤ) (x : (Fin d → ℤ) → A) :
    (freezingInteraction hd X₀ a).eval ((statBox d n).image (· + v)) x =
      (by classical
        exact if (fun u : statBox d n ↦ shift v x u.1) ∉
            zdBoxPatterns X₀.carrier (statBox d n) then a (n + 1) - a n else 0) := by
  classical
  have hex : ∃ p : ℕ × (Fin d → ℤ),
      (statBox d n).image (· + v) = (statBox d p.1).image (· + p.2) := ⟨⟨n, v⟩, rfl⟩
  simp only [freezingInteraction, hex, ↓reduceDIte]
  obtain ⟨hn, hv⟩ := eq_of_image_statBox_eq hd hex.choose_spec.symm
  rw [hv]
  generalize hex.choose.1 = n' at hn ⊢
  subst hn; rfl

lemma freezingInteraction_eval_statBox [TopologicalSpace A] (hd : 0 < d)
    (X₀ : Subshift A (Fin d → ℤ)) (a : ℕ → ℝ) (n : ℕ) (x : (Fin d → ℤ) → A) :
    (freezingInteraction hd X₀ a).eval (statBox d n) x =
      (by classical
        exact if (fun u : statBox d n ↦ x u.1) ∉
            zdBoxPatterns X₀.carrier (statBox d n) then a (n + 1) - a n else 0) := by
  have h1 : statBox d n = (statBox d n).image (· + (0 : Fin d → ℤ)) := by simp
  conv_lhs => rw [h1]
  rw [freezingInteraction_eval_image_statBox hd X₀ a n 0 x]
  classical
  exact if_congr (by simp [shift_apply]) rfl rfl

lemma freezingInteraction_eval_eq_zero_of_not_statBox [TopologicalSpace A] (hd : 0 < d)
    (X₀ : Subshift A (Fin d → ℤ)) (a : ℕ → ℝ) {Λ : Finset (Fin d → ℤ)}
    (hnot : ¬ ∃ p : ℕ × (Fin d → ℤ), Λ = (statBox d p.1).image (· + p.2))
    (x : (Fin d → ℤ) → A) :
    (freezingInteraction hd X₀ a).eval Λ x = 0 := by
  classical
  simp only [freezingInteraction, hnot, ↓reduceDIte]

private lemma hasSum_telescope {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0)) :
    HasSum (fun n : ℕ ↦ a n - a (n + 1)) (a 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (ha_anti (Nat.le_succ n)))]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (a n - a (n + 1)) = a 0 - a N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [hpart]
  simpa [sub_zero] using tendsto_const_nhds.sub ha_tend

private def statBoxZero (p : Σ n : ℕ, statBox d n) : ZeroFinset d :=
  ⟨(statBox d p.1).image (· + p.2.1), Finset.mem_image.mpr
    ⟨-p.2.1, mem_statBox.mpr fun r ↦ by
      have h := mem_statBox.mp p.2.2 r; simp only [Pi.neg_apply]; omega,
      neg_add_cancel p.2.1⟩⟩

private lemma statBoxZero_injective (hd : 0 < d) :
    Function.Injective (statBoxZero (d := d)) := by
  intro ⟨n₁, v₁⟩ ⟨n₂, v₂⟩ h
  obtain ⟨hn, hv⟩ := eq_of_image_statBox_eq hd (congrArg Subtype.val h)
  subst hn; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

private lemma mem_range_statBoxZero_of_eq_image {Λ : ZeroFinset d} {n : ℕ} {v : Fin d → ℤ}
    (h : Λ.1 = (statBox d n).image (· + v)) : Λ ∈ Set.range (statBoxZero (d := d)) := by
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (h ▸ Λ.2)
  have hv_mem : v ∈ statBox d n := mem_statBox.mpr fun r ↦ by
    have hu' := mem_statBox.mp hu r
    have hsum := congrFun huv r; simp only [Pi.add_apply, Pi.zero_apply] at hsum; omega
  exact ⟨⟨n, ⟨v, hv_mem⟩⟩, Subtype.ext h.symm⟩

lemma interactionSupNorm_freezingInteraction_le [Nonempty A] [TopologicalSpace A] (hd : 0 < d)
    (X₀ : Subshift A (Fin d → ℤ)) {a : ℕ → ℝ} (ha_anti : Antitone a) (n : ℕ) (v : Fin d → ℤ) :
    interactionSupNorm (freezingInteraction hd X₀ a) ((statBox d n).image (· + v)) ≤
      a n - a (n + 1) := by
  refine interactionSupNorm_le_of_forall fun x ↦ ?_
  rw [freezingInteraction_eval_image_statBox]
  classical
  have hnn : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (ha_anti (Nat.le_succ n))
  by_cases h : (fun u : statBox d n ↦ shift v x u.1) ∉ zdBoxPatterns X₀.carrier (statBox d n)
  · rw [ite_eq_left h, show a (n + 1) - a n = -(a n - a (n + 1)) by ring, abs_neg,
      abs_of_nonneg hnn]
  · rw [ite_eq_right h, abs_zero]; exact hnn

/-- Remark 3.7 (part 1): the freezing interaction lies in `ℬ` with `‖Φ‖_ℬ ≤ a 0`. -/
theorem isInSpaceB_freezingInteraction [Nonempty A] [TopologicalSpace A]
    (hd : 0 < d) (X₀ : Subshift A (Fin d → ℤ)) {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0)) :
    IsInSpaceB (freezingInteraction hd X₀ a) ∧ normB (freezingInteraction hd X₀ a) ≤ a 0 := by
  let Φ := freezingInteraction hd X₀ a
  let f : ZeroFinset d → ℝ := fun Λ ↦ (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1
  have hf_nn : ∀ Λ, 0 ≤ f Λ := fun Λ ↦ mul_nonneg (by positivity) (interactionSupNorm_nonneg Φ _)
  have hf_zero : ∀ Λ ∉ Set.range (statBoxZero (d := d)), f Λ = 0 := by
    intro Λ hnot
    have hnot_box : ¬ ∃ p : ℕ × (Fin d → ℤ), Λ.1 = (statBox d p.1).image (· + p.2) := by
      rintro ⟨⟨n, v⟩, h⟩; exact hnot (mem_range_statBoxZero_of_eq_image h)
    have hsup0 : interactionSupNorm Φ Λ.1 = 0 := le_antisymm
      (interactionSupNorm_le_of_forall fun x ↦ by
        rw [freezingInteraction_eval_eq_zero_of_not_statBox hd X₀ a hnot_box x, abs_zero])
      (interactionSupNorm_nonneg Φ Λ.1)
    simp [f, hsup0]
  have hinner_le : ∀ n : ℕ, (∑' v : statBox d n, f (statBoxZero ⟨n, v⟩)) ≤ a n - a (n + 1) := by
    intro n; rw [tsum_fintype]
    have hcard_pos : (0 : ℝ) < ((statBox d n).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_statBox d n⟩)
    calc ∑ v : statBox d n, f (statBoxZero ⟨n, v⟩)
        ≤ ∑ _v : statBox d n, ((statBox d n).card : ℝ)⁻¹ * (a n - a (n + 1)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          simp only [f, statBoxZero, Finset.card_image_of_injective _ (add_left_injective _)]
          exact mul_le_mul_of_nonneg_left
            (interactionSupNorm_freezingInteraction_le hd X₀ ha_anti n v.1) (by positivity)
      _ = a n - a (n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hcard_pos.ne', one_mul]
  have htele := hasSum_telescope ha_anti ha_tend
  have houter : Summable (fun n : ℕ ↦ ∑' v : statBox d n, f (statBoxZero ⟨n, v⟩)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hf_nn _) hinner_le htele.summable
  have hsigma : Summable (fun p : Σ n : ℕ, statBox d n ↦ f (statBoxZero p)) :=
    (summable_sigma_of_nonneg (fun p ↦ hf_nn _)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, houter⟩
  have hB : IsInSpaceB Φ := by
    rw [isInSpaceB_def]; exact (statBoxZero_injective hd).summable_iff hf_zero |>.mp hsigma
  refine ⟨hB, ?_⟩
  have hsupp : Function.support f ⊆ Set.range (statBoxZero (d := d)) := fun Λ hΛ ↦ by
    by_contra hnot; exact hΛ (hf_zero Λ hnot)
  rw [normB_def]
  change ∑' Λ : ZeroFinset d, f Λ ≤ a 0
  rw [← (statBoxZero_injective hd).tsum_eq hsupp,
    hsigma.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  exact (houter.tsum_le_tsum hinner_le htele.summable).trans_eq htele.tsum_eq

private lemma nat_pow_succ_sub_pow_ge (hd : 0 < d) (n : ℕ) :
    (n : ℝ) ^ (d - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ d - (n : ℝ) ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.succ_sub_one]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((n + 1 : ℕ) : ℝ) ^ (k + 2) - (n : ℝ) ^ (k + 2) =
        ((n + 1 : ℕ) : ℝ) ^ (k + 1) +
          (n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)) := by
      rw [pow_succ', pow_succ']; push_cast; ring
    have hge : (n : ℝ) ^ (k + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by push_cast; linarith) (k + 1)
    rw [hstep]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Remark 3.7 (part 2): if `X₀ ⊊ X` and `∑ j^{d-1} a_j = ∞`, then `freezingInteraction` does
not belong to `𝒮`. -/
theorem not_isInSpaceS_freezingInteraction_of_not_summable [Finite A]
    [TopologicalSpace A] (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hproper : X₀.carrier ≠ Set.univ) {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_tend : Tendsto a atTop (𝓝 0))
    (hdiv : ¬ Summable fun j : ℕ ↦ (j : ℝ) ^ (d - 1) * a j) :
    ¬ IsInSpaceS (freezingInteraction hd X₀ a) := by
  intro hS
  rw [isInSpaceS_def] at hS
  have hex : ∃ x₀ : (Fin d → ℤ) → A, x₀ ∉ X₀.carrier := by
    by_contra h; push Not at h; exact hproper (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨x₀, hx₀⟩ := hex
  let N₀ := subshiftBadRadius X₀ x₀
  let Φ := freezingInteraction hd X₀ a
  have hS_sigma : Summable (fun p : Σ n : ℕ, statBox d n ↦
      interactionSupNorm Φ (statBoxZero p).1) := hS.comp_injective (statBoxZero_injective hd)
  have hS_outer : Summable (fun n : ℕ ↦
      ∑' v : statBox d n, interactionSupNorm Φ (statBoxZero ⟨n, v⟩).1) :=
    ((summable_sigma_of_nonneg (fun _ ↦ interactionSupNorm_nonneg Φ _)).mp hS_sigma).2
  have hnorm_ge : ∀ n ≥ N₀, ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1)) ≤
      ∑' v : statBox d n, interactionSupNorm Φ (statBoxZero ⟨n, v⟩).1 := by
    intro n hn
    have hnot : (fun u : statBox d n ↦ x₀ u.1) ∉ zdBoxPatterns X₀.carrier (statBox d n) := by
      intro hmem; obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp hmem
      exact subshiftBadRadius_not_mem hx₀
        (mem_zdBoxPatterns.mpr ⟨z, hzX, fun u ↦ hzx ⟨u.1, statBox_mono hn u.2⟩⟩)
    have hval : ∀ v : statBox d n, a n - a (n + 1) ≤
        interactionSupNorm Φ (statBoxZero ⟨n, v⟩).1 := by
      intro v
      have hge := abs_eval_le_interactionSupNorm Φ (statBoxZero ⟨n, v⟩).1 (shift (-v.1) x₀)
      have hev := freezingInteraction_eval_image_statBox hd X₀ a n v.1 (shift (-v.1) x₀)
      have hsh : shift v.1 (shift (-v.1) x₀) = x₀ := by ext u; simp [shift_apply]
      rw [hsh] at hev
      have hev' : Φ.eval (statBoxZero ⟨n, v⟩).1 (shift (-v.1) x₀) = a (n + 1) - a n := by
        simpa only [Φ, statBoxZero, hnot, not_false_eq_true, ↓reduceIte] using hev
      rw [hev', show a (n + 1) - a n = -(a n - a (n + 1)) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr (ha_anti (Nat.le_succ n)))] at hge
      exact hge
    rw [tsum_fintype]
    calc ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1))
        ≤ ((statBox d n).card : ℝ) * (a n - a (n + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (ha_anti (Nat.le_succ n)))
          rw [card_statBox, Nat.cast_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) d
      _ = ∑ _v : statBox d n, (a n - a (n + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ v : statBox d n, interactionSupNorm Φ (statBoxZero ⟨n, v⟩).1 :=
          Finset.sum_le_sum fun v _ ↦ hval v
  have hsum_diff : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1))) := by
    rw [← summable_nat_add_iff N₀]
    exact Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (ha_anti (Nat.le_succ _))))
      (fun k ↦ hnorm_ge (k + N₀) (Nat.le_add_left _ _)) ((summable_nat_add_iff N₀).mpr hS_outer)
  let S_tot : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1))
  have hbound_part : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ d - (n : ℝ) ^ d) * a n ≤ 2 * S_tot := by
    intro M
    have hsbp : ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ d - (n : ℝ) ^ d) * a n =
        (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1))) +
          (M : ℝ) ^ d * a M := by
      induction M with
      | zero => simp [zero_pow hd.ne']
      | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    have h1 : ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1)) ≤ S_tot :=
      hsum_diff.sum_le_tsum (Finset.range M) fun n _ ↦
        mul_nonneg (by positivity) (sub_nonneg.mpr (ha_anti (Nat.le_succ n)))
    have htail : HasSum (fun k : ℕ ↦ a (M + k) - a (M + k + 1)) (a M) := by
      have htend_M : Tendsto (fun k : ℕ ↦ a (M + k)) atTop (𝓝 0) :=
        (ha_tend.comp (tendsto_add_atTop_nat M)).congr fun k ↦ by simp [add_comm]
      simpa [add_assoc] using hasSum_telescope (fun _ _ h ↦ ha_anti (Nat.add_le_add_left h M))
        htend_M
    have h2 : (M : ℝ) ^ d * a M ≤ S_tot := by
      have hmul := htail.mul_left ((M : ℝ) ^ d)
      have hshift : Summable (fun k : ℕ ↦
          ((M + k + 1 : ℕ) : ℝ) ^ d * (a (M + k) - a (M + k + 1))) := by
        simpa [add_comm M, add_assoc] using (summable_nat_add_iff M).mpr hsum_diff
      rw [← hmul.tsum_eq]
      calc ∑' k : ℕ, (M : ℝ) ^ d * (a (M + k) - a (M + k + 1))
          ≤ ∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ d * (a (M + k) - a (M + k + 1)) :=
            hmul.summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg M)
                (by exact_mod_cast (show M ≤ M + k + 1 by omega)) d)
              (sub_nonneg.mpr (ha_anti (Nat.le_succ _)))) hshift
        _ ≤ S_tot := by
            have hsplit := hsum_diff.sum_add_tsum_nat_add M
            have hnn : 0 ≤ ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) ^ d * (a n - a (n + 1)) :=
              Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
                (sub_nonneg.mpr (ha_anti (Nat.le_succ n)))
            have heq_s : (∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ d * (a (k + M) - a (k + M + 1))) =
                ∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ d * (a (M + k) - a (M + k + 1)) :=
              tsum_congr fun k ↦ by rw [add_comm k M]
            linarith
    linarith
  exact hdiv (summable_of_sum_range_le (fun j ↦ mul_nonneg (by positivity) (ha_nonneg j)) fun M ↦
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      (nat_pow_succ_sub_pow_ge hd n) (ha_nonneg n)).trans (hbound_part M))

/-- Every antitone sequence satisfying the Theorem 3.6 lower bound fails
`Summable (fun j ↦ (j : ℝ)^(d - 1) * a j)`. -/
theorem not_summable_of_dyadic_lower_bound (hd : 0 < d) {a : ℕ → ℝ} (ha_anti : Antitone a)
    (hlb : ∀ i : ℕ, 3 / ((2 ^ i : ℕ) : ℝ) ^ d ≤ a (2 ^ (i + 1))) :
    ¬ Summable fun j : ℕ ↦ (j : ℝ) ^ (d - 1) * a j := by
  intro hsum
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) ^ (d - 1) * a j
  have hblock : ∀ i : ℕ, (3 : ℝ) ≤ ∑ j ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)), f j := by
    intro i
    have hcard : (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).card = 2 ^ i := by
      rw [Nat.card_Ioc, pow_succ]; omega
    have hpow_mul : ((2 ^ i : ℕ) : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ (d - 1) =
        ((2 ^ i : ℕ) : ℝ) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
    calc (3 : ℝ) = ((2 ^ i : ℕ) : ℝ) * (((2 ^ i : ℕ) : ℝ) ^ (d - 1) *
            (3 / ((2 ^ i : ℕ) : ℝ) ^ d)) := by
          rw [← mul_assoc, hpow_mul, mul_div_cancel₀ _ (by positivity)]
      _ = ∑ _j ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)),
            ((2 ^ i : ℕ) : ℝ) ^ (d - 1) * (3 / ((2 ^ i : ℕ) : ℝ) ^ d) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)), f j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hj
          exact mul_le_mul
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlo.le) (d - 1))
            ((hlb i).trans (ha_anti hhi)) (by positivity) (by positivity)
  have hdiff_tend : Tendsto (fun i : ℕ ↦ ∑ j ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)), f j)
      atTop (𝓝 0) := by
    have hS := hsum.hasSum.tendsto_sum_nat
    have hpow1 : Tendsto (fun i : ℕ ↦ 2 ^ (i + 1) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i ↦ Nat.le_succ _)
        (tendsto_two_pow_atTop'.comp (tendsto_add_atTop_nat 1))
    have hpow0 : Tendsto (fun i : ℕ ↦ 2 ^ i + 1) atTop atTop :=
      tendsto_atTop_mono (fun i ↦ Nat.le_succ _) tendsto_two_pow_atTop'
    have hsub := (hS.comp hpow1).sub (hS.comp hpow0)
    rw [sub_self] at hsub
    refine hsub.congr fun i ↦ ?_
    have hdisj : Disjoint (Finset.range (2 ^ i + 1)) (Finset.Ioc (2 ^ i) (2 ^ (i + 1))) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ioc] at hj1 hj2; omega
    have hunion : Finset.range (2 ^ i + 1) ∪ Finset.Ioc (2 ^ i) (2 ^ (i + 1)) =
        Finset.range (2 ^ (i + 1) + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
      have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ i)
      omega
    have hadd := Finset.sum_union hdisj (f := f)
    rw [hunion] at hadd; simp only [Function.comp_def]; linarith
  linarith [ge_of_tendsto hdiff_tend (Eventually.of_forall hblock)]

/-- Pointwise telescoping: `∑' n, (freezingInteraction hd X₀ a).eval (statBox d n) x =
potentialOfSeq X₀ a x`. -/
theorem tsum_freezingInteraction_statBox_eq_potentialOfSeq [TopologicalSpace A] (hd : 0 < d)
    (X₀ : Subshift A (Fin d → ℤ)) {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0)) (x : (Fin d → ℤ) → A) :
    ∑' n : ℕ, (freezingInteraction hd X₀ a).eval (statBox d n) x = potentialOfSeq X₀ a x := by
  by_cases hx : x ∈ X₀.carrier
  · rw [potentialOfSeq_eq_zero_of_mem hx]
    have h0 : (fun n : ℕ ↦ (freezingInteraction hd X₀ a).eval (statBox d n) x) = fun _ ↦ 0 := by
      ext n; rw [freezingInteraction_eval_statBox]
      have hmem : (fun u : statBox d n ↦ x u.1) ∈ zdBoxPatterns X₀.carrier (statBox d n) :=
        mem_zdBoxPatterns.mpr ⟨x, hx, fun _ ↦ rfl⟩
      classical simp [hmem]
    rw [h0, tsum_zero]
  · rw [potentialOfSeq_of_not_mem hx]
    let k := subshiftBadRadius X₀ x
    have hneg_has : HasSum (fun n : ℕ ↦ -(freezingInteraction hd X₀ a).eval (statBox d n) x)
        (a k) := by
      have hterm : ∀ n : ℕ, -(freezingInteraction hd X₀ a).eval (statBox d n) x =
          if k ≤ n then a n - a (n + 1) else 0 := by
        intro n; rw [freezingInteraction_eval_statBox]; classical
        by_cases hkn : k ≤ n
        · have hnot : (fun u : statBox d n ↦ x u.1) ∉ zdBoxPatterns X₀.carrier (statBox d n) := by
            intro hmem; obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp hmem
            exact subshiftBadRadius_not_mem hx
              (mem_zdBoxPatterns.mpr ⟨z, hzX, fun u ↦ hzx ⟨u.1, statBox_mono hkn u.2⟩⟩)
          simp only [hnot, not_false_eq_true, ↓reduceIte, hkn]; ring
        · have hmem : (fun u : statBox d n ↦ x u.1) ∈ zdBoxPatterns X₀.carrier (statBox d n) :=
            mem_zdBoxPatterns_of_lt_subshiftBadRadius (Nat.lt_of_not_ge hkn)
          simp [hmem, hkn]
      simp_rw [hterm]
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte]; exact sub_nonneg.mpr (ha_anti (Nat.le_succ n))
        · simp only [hkn, ↓reduceIte, le_rfl])]
      have hpart : ∀ m : ℕ, ∑ n ∈ Finset.range (m + k), (if k ≤ n then a n - a (n + 1) else 0) =
          a k - a (m + k) := fun m ↦ by
        induction m with
        | zero =>
          simp only [zero_add, sub_self]
          exact Finset.sum_eq_zero fun n hn ↦ by
            simp [show ¬ k ≤ n by have := Finset.mem_range.mp hn; omega]
        | succ m ih =>
          rw [Nat.succ_add, Finset.sum_range_succ, ih, ite_eq_left (Nat.le_add_left k m)]; ring
      rw [← tendsto_add_atTop_iff_nat k]
      simp_rw [hpart]
      simpa [sub_zero] using tendsto_const_nhds.sub (ha_tend.comp (tendsto_add_atTop_nat k))
    simpa only [neg_neg] using hneg_has.neg.tsum_eq

/-- Shift-averaged integral equivalence for Remark 3.7: for every shift-invariant probability
measure `μ`, `∫ potentialOfInteraction (freezingInteraction hd X₀ a) dμ =
∫ potentialOfSeq X₀ a dμ`. -/
theorem integral_potentialOfInteraction_freezingInteraction_eq [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) (X₀ : Subshift A (Fin d → ℤ)) {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0))
    {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ] (hμ : IsZdShiftInvariant μ) :
    ∫ x, potentialOfInteraction (freezingInteraction hd X₀ a) x ∂μ =
      ∫ x, potentialOfSeq X₀ a x ∂μ := by
  let Φ := freezingInteraction hd X₀ a
  have hB : IsInSpaceB Φ := (isInSpaceB_freezingInteraction hd X₀ ha_anti ha_tend).1
  rw [isInSpaceB_def] at hB
  have hF_int : ∀ Λ : ZeroFinset d, Integrable (fun x ↦ (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x) μ :=
    fun Λ ↦ integrable_of_continuous_zd (continuous_const.mul (continuous_eval_interaction Φ Λ.1)) μ
  have hF_sum : Summable (fun Λ : ZeroFinset d ↦ ∫ x, ‖(Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun Λ ↦ by
      calc ∫ x, ‖(Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x‖ ∂μ
          ≤ ∫ _x, (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1 ∂μ :=
            integral_mono (hF_int Λ).norm (integrable_const _) fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left
                (abs_eval_le_interactionSupNorm Φ Λ.1 x) (by positivity)
        _ = (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1 := by simp) hB
  have hswap1 := integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [← potentialOfInteraction_def] at hswap1
  let g : ZeroFinset d → ℝ := fun Λ ↦ ∫ x, (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x ∂μ
  have hg_sum : Summable g := Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun Λ ↦ norm_integral_le_integral_norm _) hF_sum)
  have hg_supp : Function.support g ⊆ Set.range (statBoxZero (d := d)) := by
    intro Λ hΛ; by_contra hnot
    have hnot_box : ¬ ∃ p : ℕ × (Fin d → ℤ), Λ.1 = (statBox d p.1).image (· + p.2) := by
      rintro ⟨⟨n, v⟩, h⟩; exact hnot (mem_range_statBoxZero_of_eq_image h)
    apply hΛ; simp only [g]
    have h0 : (fun x ↦ (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x) = fun _ ↦ 0 := funext fun x ↦ by
      rw [freezingInteraction_eval_eq_zero_of_not_statBox hd X₀ a hnot_box x, mul_zero]
    rw [h0, integral_zero]
  have hshift_int : ∀ (n : ℕ) (v : statBox d n),
      g (statBoxZero ⟨n, v⟩) = ((statBox d n).card : ℝ)⁻¹ * ∫ x, Φ.eval (statBox d n) x ∂μ := by
    intro n v
    simp only [g, statBoxZero, Finset.card_image_of_injective _ (add_left_injective _),
      integral_const_mul]
    congr 1
    have hinv : ∀ x, Φ.eval ((statBox d n).image (· + v.1)) x =
        Φ.eval (statBox d n) (shift v.1 x) := fun x ↦ (Φ.shift_inv v.1 (statBox d n) x).symm
    simp_rw [hinv]
    have hmp := isZdShiftInvariant_iff.mp hμ v.1
    rw [← integral_map hmp.measurable.aemeasurable
      (continuous_eval_interaction Φ (statBox d n)).aestronglyMeasurable, hmp.map_eq]
  have hG_int : ∀ n : ℕ, Integrable (fun x ↦ Φ.eval (statBox d n) x) μ := fun n ↦
    integrable_of_continuous_zd (continuous_eval_interaction Φ (statBox d n)) μ
  have hG_sum : Summable (fun n : ℕ ↦ ∫ x, ‖Φ.eval (statBox d n) x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
      have h2 : interactionSupNorm Φ (statBox d n) ≤ a n - a (n + 1) := by
        simpa using interactionSupNorm_freezingInteraction_le hd X₀ ha_anti n 0
      calc ∫ x, ‖Φ.eval (statBox d n) x‖ ∂μ
          ≤ ∫ _x, (a n - a (n + 1)) ∂μ :=
            integral_mono (hG_int n).norm (integrable_const _) fun x ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_eval_le_interactionSupNorm Φ (statBox d n) x).trans h2
        _ = a n - a (n + 1) := by simp) (hasSum_telescope ha_anti ha_tend).summable
  have hswap2 := integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hg_sigma : Summable (fun p : Σ n : ℕ, statBox d n ↦ g (statBoxZero p)) :=
    hg_sum.comp_injective (statBoxZero_injective hd)
  have hnorm_eq : ∑' Λ : ZeroFinset d, g Λ = ∑' n : ℕ, ∫ x, Φ.eval (statBox d n) x ∂μ := by
    rw [← (statBoxZero_injective hd).tsum_eq hg_supp,
      hg_sigma.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]; simp_rw [hshift_int n]
    have hcard_pos : (0 : ℝ) < ((statBox d n).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_statBox d n⟩)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard_pos.ne', one_mul]
  rw [← hswap1, hnorm_eq, hswap2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    tsum_freezingInteraction_statBox_eq_potentialOfSeq hd X₀ ha_anti ha_tend x)

/-- **Remark 3.7 (`rem:freezing-Phi`)**: `freezingInteraction` belongs to `ℬ \ 𝒮` whenever
`∑ j^{d-1} a_j = ∞`, and its associated potential has identical pressure, equilibrium states,
zero-temperature accumulation points, and freezing behavior as `potentialOfSeq X₀ a`. -/
theorem rem_freezing_Phi [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hproper : X₀.carrier ≠ Set.univ) {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_tend : Tendsto a atTop (𝓝 0))
    (hdiv : ¬ Summable fun j : ℕ ↦ (j : ℝ) ^ (d - 1) * a j) :
    let Φ := freezingInteraction hd X₀ a
    let ψ := potentialOfInteraction Φ
    let φ := potentialOfSeq X₀ a
    IsInSpaceB Φ ∧ ¬ IsInSpaceS Φ ∧ Continuous ψ ∧
      (∀ β : ℝ, zdPressureFn ψ β = zdPressureFn φ β) ∧
      (∀ β : ℝ, zdEquilibriumStates (fun x ↦ β * ψ x) = zdEquilibriumStates (fun x ↦ β * φ x)) ∧
      zdZeroTempAccum ψ = zdZeroTempAccum φ ∧
      (∀ βc : ℝ, HasFreezingPhaseTransition ψ βc ↔ HasFreezingPhaseTransition φ βc) ∧
      (∀ βc : ℝ, FreezesOnAt X₀ ψ βc ↔ FreezesOnAt X₀ φ βc) := by
  intro Φ ψ φ
  have hB : IsInSpaceB Φ := (isInSpaceB_freezingInteraction hd X₀ ha_anti ha_tend).1
  have hnotS : ¬ IsInSpaceS Φ :=
    not_isInSpaceS_freezingInteraction_of_not_summable hd hproper ha_anti ha_nonneg ha_tend hdiv
  have hint_eq : ∀ (β : ℝ) (μ : ProbabilityMeasure ((Fin d → ℤ) → A)),
      μ ∈ zdInvariantProb A d →
        ∫ x, β * ψ x ∂(μ : Measure _) = ∫ x, β * φ x ∂(μ : Measure _) := fun β μ hμ ↦ by
    rw [integral_const_mul, integral_const_mul,
      integral_potentialOfInteraction_freezingInteraction_eq hd X₀ ha_anti ha_tend
        (mem_zdInvariantProb_iff.mp hμ)]
  have hP_eq : ∀ β : ℝ, zdPressureFn ψ β = zdPressureFn φ β := fun β ↦ by
    simp only [zdPressureFn_def, zdPressure_def]
    congr 1; ext r; constructor <;> rintro ⟨μ, hμ, rfl⟩ <;>
      exact ⟨μ, hμ, by dsimp only; rw [hint_eq β μ hμ]⟩
  have hES_eq : ∀ β : ℝ,
      zdEquilibriumStates (fun x ↦ β * ψ x) = zdEquilibriumStates (fun x ↦ β * φ x) := fun β ↦ by
    ext μ; simp only [mem_zdEquilibriumStates_iff]
    constructor <;> rintro ⟨hμ, heq⟩ <;> refine ⟨hμ, ?_⟩
    · rw [← hint_eq β μ hμ, ← zdPressureFn_def, ← hP_eq β, zdPressureFn_def]; exact heq
    · rw [hint_eq β μ hμ, ← zdPressureFn_def, hP_eq β, zdPressureFn_def]; exact heq
  have hZTA_eq : zdZeroTempAccum ψ = zdZeroTempAccum φ := by
    ext μ; simp only [mem_zdZeroTempAccum_iff, hES_eq]
  refine ⟨hB, hnotS, continuous_potentialOfInteraction hB, hP_eq, hES_eq, hZTA_eq, fun βc ↦ ?_,
    fun βc ↦ ?_⟩
  · simp only [hasFreezingPhaseTransition_iff, hES_eq]
  · simp only [freezesOnAt_iff, hasFreezingPhaseTransition_iff, hES_eq, hZTA_eq]

end Remark37

/-! ### 2. Corollary 3.8 (`cor:entropy_gap`): Constant-Box Substitutions and Robinson's Bound -/

section Corollary38

variable {A : Type*} {d : ℕ}

private lemma max_log_nat_le' (i : ℕ) : max (Real.log i) 0 ≤ (i : ℝ) := by
  refine max_le ?_ (Nat.cast_nonneg i)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hi)]

/-- Rectangular integer box `[0, m_1) × ⋯ × [0, m_d) ⊆ ℤ^d`. -/
def rectBox (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun r : Fin d ↦ Finset.Ico (0 : ℤ) (m r : ℤ)

lemma mem_rectBox {m : Fin d → ℕ} {v : Fin d → ℤ} :
    v ∈ rectBox m ↔ ∀ r : Fin d, 0 ≤ v r ∧ v r < (m r : ℤ) := by
  simp [rectBox, Fintype.mem_piFinset]

lemma card_rectBox (m : Fin d → ℕ) : (rectBox m).card = ∏ r : Fin d, m r := by
  simp [rectBox, Fintype.card_piFinset]

/-- A constant-box `ℤ^d`-substitution mapping each letter `a : A` to a box of dimensions
`m_1 × ⋯ × m_d` (`m_r ≥ 2`). -/
structure ConstantBoxSub (A : Type*) (d : ℕ) where
  /-- Box side lengths `(m_1, …, m_d)`. -/
  dims : Fin d → ℕ
  /-- Every expansion factor satisfies `2 ≤ m_r`. -/
  two_le_dims : ∀ r : Fin d, 2 ≤ dims r
  /-- Substitution rule `A → A^{rectBox dims}`. -/
  rule : A → rectBox dims → A

/-- Box dimensions after `k` iterations of `σ`: `r ↦ (σ.dims r) ^ k`. -/
def ConstantBoxSub.iterDims (σ : ConstantBoxSub A d) (k : ℕ) : Fin d → ℕ :=
  fun r ↦ σ.dims r ^ k

lemma ConstantBoxSub.iterDims_pos (σ : ConstantBoxSub A d) (k : ℕ) (r : Fin d) :
    0 < σ.iterDims k r :=
  pow_pos (by have := σ.two_le_dims r; omega) k

/-- `k`-fold iterated substitution rule `σ^k(a)` on `rectBox (σ.iterDims k)`. -/
def ConstantBoxSub.iterRule (σ : ConstantBoxSub A d) :
    (k : ℕ) → A → rectBox (σ.iterDims k) → A
  | 0, a, _ => a
  | k + 1, a, u =>
    let q : rectBox σ.dims := ⟨fun r ↦ u.1 r / (σ.iterDims k r : ℤ), mem_rectBox.mpr fun r ↦ by
      have hu := mem_rectBox.mp u.2 r
      have hpos : (0 : ℤ) < (σ.iterDims k r : ℤ) := Nat.cast_pos.mpr (σ.iterDims_pos k r)
      have hmul : (σ.iterDims (k + 1) r : ℤ) = (σ.dims r : ℤ) * (σ.iterDims k r : ℤ) := by
        simp only [ConstantBoxSub.iterDims, pow_succ', Nat.cast_mul]
      rw [hmul] at hu
      exact ⟨Int.ediv_nonneg hu.1 hpos.le, Int.ediv_lt_of_lt_mul hpos (by linarith)⟩⟩
    let rem : rectBox (σ.iterDims k) := ⟨fun r ↦ u.1 r % (σ.iterDims k r : ℤ),
      mem_rectBox.mpr fun r ↦ by
        have hpos : (0 : ℤ) < (σ.iterDims k r : ℤ) := Nat.cast_pos.mpr (σ.iterDims_pos k r)
        exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩⟩
    σ.iterRule k (σ.rule a q) rem

/-- A subshift `X₀` is generated by a constant-box `ℤ^d`-substitution `σ` if every configuration
`x ∈ X₀` admits a level-`k` supertile decomposition into `σ.iterRule k`-blocks for every `k`. -/
def IsConstantBoxSubSubshift [TopologicalSpace A] (σ : ConstantBoxSub A d)
    (X₀ : Subshift A (Fin d → ℤ)) : Prop :=
  ∀ x ∈ X₀.carrier, ∀ k : ℕ,
    ∃ (o : rectBox (σ.iterDims k)) (c : (Fin d → ℤ) → A),
      ∀ (b : Fin d → ℤ) (u : rectBox (σ.iterDims k)),
        x (fun r ↦ b r * (σ.iterDims k r : ℤ) + u.1 r - o.1 r) = σ.iterRule k (c b) u

private lemma constantBoxSub_minDim_ge_two (hd : 0 < d) (σ : ConstantBoxSub A d) :
    2 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) σ.dims :=
  (Finset.le_inf'_iff _ _).mpr fun r _ ↦ σ.two_le_dims r

private lemma constantBoxSub_one_le_prod (σ : ConstantBoxSub A d) :
    (1 : ℝ) ≤ ∏ r : Fin d, (σ.dims r : ℝ) := by
  have hnat : 1 ≤ ∏ r : Fin d, σ.dims r :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
      have := σ.two_le_dims r; omega)
  exact_mod_cast hnat

private lemma constantBoxSub_Q_nonneg (hd : 0 < d) (σ : ConstantBoxSub A d) :
    let m_min : ℕ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) σ.dims
    0 ≤ ∑ r : Fin d, Real.log (σ.dims r) / Real.log m_min := by
  intro m_min
  have hm2 : 2 ≤ m_min := constantBoxSub_minDim_ge_two hd σ
  have hlogm : 0 < Real.log (m_min : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m_min by omega))
  exact Finset.sum_nonneg fun r _ ↦ div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ σ.dims r by have := σ.two_le_dims r; omega)))
    hlogm.le

/-- **Robinson complexity bound** (proved in Corollary 3.8): for a constant-box `ℤ^d`-substitution
subshift `X₀` (`d ≥ 1`) with `m_min = min_r m_r` and `Q = ∑_r log m_r / log m_min`, every `n ≥ 1`
satisfies `zdLanguageCard X₀ n ≤ |A|^(2^d) * (∏ m_r) * n^Q`. -/
theorem zdLanguageCard_le_of_constantBoxSub [Fintype A] [TopologicalSpace A] (hd : 0 < d)
    {σ : ConstantBoxSub A d} {X₀ : Subshift A (Fin d → ℤ)}
    (hsub : IsConstantBoxSubSubshift σ X₀) (n : ℕ) (hn : 1 ≤ n) :
    let m_min : ℕ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) σ.dims
    let Q : ℝ := ∑ r : Fin d, Real.log (σ.dims r) / Real.log m_min
    (zdLanguageCard X₀ n : ℝ) ≤
      (Fintype.card A : ℝ) ^ (2 ^ d) * (∏ r : Fin d, (σ.dims r : ℝ)) * (n : ℝ) ^ Q := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro m_min Q
  have hm_ge2 : 2 ≤ m_min := constantBoxSub_minDim_ge_two hd σ
  have hm_le : ∀ r : Fin d, m_min ≤ σ.dims r := fun r ↦ Finset.inf'_le σ.dims (Finset.mem_univ r)
  let k : ℕ := if n = 1 then 0 else Nat.log m_min (n - 1) + 1
  have hn_le_mk : n ≤ m_min ^ k := by
    by_cases hn1 : n = 1
    · simp [k, hn1]
    · simp only [k, hn1, ↓reduceIte]
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < m_min) (n - 1)
      simp only [Nat.succ_eq_add_one] at hlt; omega
  have hmk_lt : m_min ^ k < m_min * n := by
    by_cases hn1 : n = 1
    · simp only [k, hn1, ↓reduceIte, pow_zero, mul_one]; omega
    · simp only [k, hn1, ↓reduceIte, pow_succ']
      have hle := Nat.pow_log_le_self m_min (by omega : n - 1 ≠ 0)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  let W : Finset (ergBox d n → A) :=
    Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d n)
  let enc : (((Fin d → Fin 2) → A) × rectBox (σ.iterDims k)) → (ergBox d n → A) :=
    fun ⟨lbl, o⟩ v ↦
      let b : Fin d → Fin 2 := fun r ↦
        ⟨((v.1 r + o.1 r) / (σ.iterDims k r : ℤ)).toNat, by
          have hv := mem_ergBox.mp v.2 r; have ho := mem_rectBox.mp o.2 r
          have hMn : (n : ℤ) ≤ (σ.iterDims k r : ℤ) := by
            exact_mod_cast hn_le_mk.trans (Nat.pow_le_pow_left (hm_le r) k)
          have hMpos : (0 : ℤ) < (σ.iterDims k r : ℤ) := Nat.cast_pos.mpr (σ.iterDims_pos k r)
          have h1 : 0 ≤ (v.1 r + o.1 r) / (σ.iterDims k r : ℤ) :=
            Int.ediv_nonneg (by omega) hMpos.le
          have h2 : (v.1 r + o.1 r) / (σ.iterDims k r : ℤ) < 2 :=
            Int.ediv_lt_of_lt_mul hMpos (by omega)
          omega⟩
      let u : rectBox (σ.iterDims k) := ⟨fun r ↦ (v.1 r + o.1 r) % (σ.iterDims k r : ℤ),
        mem_rectBox.mpr fun r ↦ by
          have hMpos : (0 : ℤ) < (σ.iterDims k r : ℤ) := Nat.cast_pos.mpr (σ.iterDims_pos k r)
          exact ⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩⟩
      σ.iterRule k (lbl b) u
  have hsub_img : W ⊆ Finset.univ.image enc := by
    intro w hw
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨x, hxX, hxw⟩ := mem_zdBoxPatterns.mp hw
    obtain ⟨o, c, hxc⟩ := hsub x hxX k
    refine Finset.mem_image.mpr ⟨⟨fun ε ↦ c (fun r ↦ (ε r : ℤ)), o⟩, Finset.mem_univ _, ?_⟩
    ext ⟨v, hv⟩; rw [← hxw ⟨v, hv⟩]
    have hv_eq : v = fun r ↦
        ((((v r + o.1 r) / (σ.iterDims k r : ℤ)).toNat : ℤ)) * (σ.iterDims k r : ℤ) +
          ((v r + o.1 r) % (σ.iterDims k r : ℤ)) - o.1 r := by
      ext r; have hvr := mem_ergBox.mp hv r; have hor := mem_rectBox.mp o.2 r
      have hMpos : (0 : ℤ) < (σ.iterDims k r : ℤ) := Nat.cast_pos.mpr (σ.iterDims_pos k r)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hMpos.le)]
      linarith [Int.mul_ediv_add_emod (v r + o.1 r) (σ.iterDims k r : ℤ)]
    have heval := hxc (fun r ↦ (((v r + o.1 r) / (σ.iterDims k r : ℤ)).toNat : ℤ))
      ⟨fun r ↦ (v r + o.1 r) % (σ.iterDims k r : ℤ), mem_rectBox.mpr fun r ↦ by
        have hMpos : (0 : ℤ) < (σ.iterDims k r : ℤ) := Nat.cast_pos.mpr (σ.iterDims_pos k r)
        exact ⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩⟩
    rw [← hv_eq] at heval; exact heval.symm
  have hcard_nat : zdLanguageCard X₀ n ≤
      Fintype.card A ^ (2 ^ d) * (∏ r : Fin d, σ.dims r) ^ k := by
    rw [← card_filter_zdBoxPatterns X₀ n]
    calc W.card ≤ (Finset.univ.image enc).card := Finset.card_le_card hsub_img
      _ ≤ (Finset.univ : Finset (((Fin d → Fin 2) → A) × rectBox (σ.iterDims k))).card :=
          Finset.card_image_le
      _ = Fintype.card A ^ (2 ^ d) * (∏ r : Fin d, σ.dims r) ^ k := by
          simp [Fintype.card_prod, Fintype.card_coe, card_rectBox, ConstantBoxSub.iterDims,
            Finset.prod_pow]
  have hm_pos : (0 : ℝ) < (m_min : ℝ) := by positivity
  have hlogm_pos : 0 < Real.log (m_min : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m_min))
  have hmQ : (m_min : ℝ) ^ Q = ∏ r : Fin d, (σ.dims r : ℝ) := by
    rw [Real.rpow_def_of_pos hm_pos, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr_pos : (0 : ℝ) < (σ.dims r : ℝ) := by have := σ.two_le_dims r; positivity
    rw [mul_div_cancel₀ _ hlogm_pos.ne', Real.exp_log hr_pos]
  have hpow_le : (∏ r : Fin d, (σ.dims r : ℝ)) ^ k ≤
      (∏ r : Fin d, (σ.dims r : ℝ)) * (n : ℝ) ^ Q := by
    rw [← hmQ, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_comm Q (k : ℝ),
      Real.rpow_mul hm_pos.le, Real.rpow_natCast]
    calc ((m_min : ℝ) ^ k) ^ Q ≤ ((m_min : ℝ) * (n : ℝ)) ^ Q :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmk_lt.le)
            (constantBoxSub_Q_nonneg hd σ)
      _ = (m_min : ℝ) ^ Q * (n : ℝ) ^ Q := Real.mul_rpow hm_pos.le (Nat.cast_nonneg n)
  calc (zdLanguageCard X₀ n : ℝ)
      ≤ (Fintype.card A : ℝ) ^ (2 ^ d) * (∏ r : Fin d, (σ.dims r : ℝ)) ^ k := by
        exact_mod_cast hcard_nat
    _ ≤ (Fintype.card A : ℝ) ^ (2 ^ d) * ((∏ r : Fin d, (σ.dims r : ℝ)) * (n : ℝ) ^ Q) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (Fintype.card A : ℝ) ^ (2 ^ d) * (∏ r : Fin d, (σ.dims r : ℝ)) * (n : ℝ) ^ Q := by ring

/-- Every constant-box `ℤ^d`-substitution subshift (`d ≥ 1`) has zero topological entropy. -/
theorem zdTopEntropy_eq_zero_of_constantBoxSub [Finite A] [Nonempty A] [TopologicalSpace A]
    (hd : 0 < d) {σ : ConstantBoxSub A d} {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (hsub : IsConstantBoxSubSubshift σ X₀) :
    zdTopEntropy X₀ = 0 := by
  have : Fintype A := Fintype.ofFinite A
  let m_min : ℕ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) σ.dims
  let Q : ℝ := ∑ r : Fin d, Real.log (σ.dims r) / Real.log m_min
  let K : ℝ := (Fintype.card A : ℝ) ^ (2 ^ d) * ∏ r : Fin d, (σ.dims r : ℝ)
  have hK_pos : 0 < K := mul_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
    (lt_of_lt_of_le zero_lt_one (constantBoxSub_one_le_prod σ))
  refine le_antisymm ?_ (zdTopEntropy_nonneg hX₀)
  have hle : ∀ n : ℕ, 1 ≤ n → zdTopEntropy X₀ ≤ (Real.log K + Q * Real.log n) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnd_ge : (n : ℝ) ≤ (n : ℝ) ^ d := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hn) hd
    have hlog_card : Real.log (zdLanguageCard X₀ n) ≤ Real.log K + Q * Real.log n := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (one_le_zdLanguageCard hX₀ n))
        (zdLanguageCard_le_of_constantBoxSub hd hsub n hn)
      rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hn_pos Q).ne', Real.log_rpow hn_pos] at h1
      exact h1
    calc zdTopEntropy X₀
        ≤ Real.log (zdLanguageCard X₀ n) / (n : ℝ) ^ d := zdTopEntropy_le_div hX₀ hn
      _ ≤ Real.log (zdLanguageCard X₀ n) / (n : ℝ) :=
          div_le_div_of_nonneg_left
            (Real.log_nonneg (by exact_mod_cast one_le_zdLanguageCard hX₀ n)) hn_pos hnd_ge
      _ ≤ (Real.log K + Q * Real.log n) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_card hn_pos.le
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Real.log_natCast_nonneg n)
        (Nat.cast_nonneg n)) ?_ hsq
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hs_pos]
      rw [Real.log_sqrt hn_pos.le] at h1; linarith
    calc Real.log (n : ℝ) / (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = 2 / Real.sqrt (n : ℝ) := by
          rw [div_eq_div_iff hn_pos.ne' hs_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le]
  have htend : Tendsto (fun n : ℕ ↦ (Real.log K + Q * Real.log n) / (n : ℝ)) atTop (𝓝 0) := by
    have hadd := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ Real.log K / (n : ℝ)) atTop (𝓝 0)).add
      (by simpa [mul_zero] using htend_log.const_mul Q)
    rw [add_zero] at hadd; exact hadd.congr fun n ↦ by ring
  exact ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hle n hn)

/-- **Corollary 3.8 (`cor:entropy_gap`)**: for any proper nonempty constant-box `ℤ^d`-substitution
subshift `X₀` (`d ≥ 1`), `φ = explicitFreezingPotential X₀` satisfies
`var_j φ ≤ C * log j / j^d` for all `j ≥ 2`, has a freezing phase transition at some
`βc ∈ (0, 1]` with `ES(β φ) = MME(X₀) = ZTA(φ)` for `β > βc`, `μ(X₀) = 0` for `β < βc`,
freezes on `X₀` whenever `X₀` is the smallest subshift containing the supports of `MME(X₀)`,
and satisfies `∑ j^{d-1} a_j = ∞`. -/
theorem cor_entropy_gap [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (hd : 0 < d) {σ : ConstantBoxSub A d}
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) (hproper : X₀.carrier ≠ Set.univ)
    (hsub : IsConstantBoxSubSubshift σ X₀) :
    let φ := explicitFreezingPotential X₀
    ∃ C : ℝ, 0 < C ∧
      (∀ j : ℕ, 2 ≤ j → shiftVar φ j ≤ C * (Real.log j / (j : ℝ) ^ d)) ∧
      (¬ Summable fun j : ℕ ↦ (j : ℝ) ^ (d - 1) * explicitFreezingSeq X₀ j) ∧
      ∃ βc ∈ Set.Ioc (0 : ℝ) 1, HasSubshiftFreezingTransition X₀ φ βc := by
  intro φ
  have htop0 : zdTopEntropy X₀ = 0 := zdTopEntropy_eq_zero_of_constantBoxSub hd hX₀ hsub
  let m_min : ℕ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) σ.dims
  let Q : ℝ := ∑ r : Fin d, Real.log (σ.dims r) / Real.log m_min
  let K : ℝ := (Fintype.card A : ℝ) ^ (2 ^ d) * ∏ r : Fin d, (σ.dims r : ℝ)
  have hK_ge1 : (1 : ℝ) ≤ K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := A)))
      (constantBoxSub_one_le_prod σ)
  have hQ_nn : 0 ≤ Q := constantBoxSub_Q_nonneg hd σ
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (2 : ℝ) ^ d * ((Real.log K + 3) / Real.log 2 + Q + 2 / Real.log 2)
  have hC_pos : 0 < C := by have := Real.log_nonneg hK_ge1; positivity
  have hvar : ∀ j : ℕ, 2 ≤ j → shiftVar φ j ≤ C * (Real.log j / (j : ℝ) ^ d) := by
    intro j hj
    refine (shiftVar_explicitFreezingPotential_le hd hX₀ j).trans ?_
    set i := Nat.log 2 j
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hlogj_ge : Real.log 2 ≤ Real.log (j : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hj)
    have hi_pow_le : (2 ^ i : ℕ) ≤ j := Nat.pow_log_le_self 2 (by omega)
    have hj_lt_pow : j < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) j
    have hi_le_log : (i : ℝ) ≤ Real.log (j : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity)
        (by exact_mod_cast hi_pow_le : ((2 ^ i : ℕ) : ℝ) ≤ (j : ℝ))
    have hden_ge : (j : ℝ) ^ d / (2 : ℝ) ^ d ≤ ((2 ^ i : ℕ) : ℝ) ^ d := by
      have hj_le : (j : ℝ) / 2 ≤ ((2 ^ i : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        simpa [pow_succ, Nat.cast_mul] using
          (by exact_mod_cast hj_lt_pow.le : (j : ℝ) ≤ ((2 ^ (i + 1) : ℕ) : ℝ))
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hj_le d
    have hlogM_le : Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) ≤
        Real.log K + Q * Real.log (j : ℝ) := by
      rcases eq_or_ne i 0 with hi0 | hi0
      · simp only [hi0, ↓reduceIte]
        have hA_le : (Fintype.card A : ℝ) ≤ K := by
          have h1 : (Fintype.card A : ℝ) ≤ (Fintype.card A : ℝ) ^ (2 ^ d) :=
            le_self_pow₀ (by exact_mod_cast Fintype.card_pos (α := A)) (by positivity)
          nlinarith [constantBoxSub_one_le_prod σ]
        have hlogA := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hA_le
        nlinarith [mul_nonneg hQ_nn (show 0 ≤ Real.log (j : ℝ) by linarith)]
      · simp only [hi0, ↓reduceIte]
        have h2i_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
        have hlog1 := Real.log_le_log (Nat.cast_pos.mpr (one_le_zdLanguageCard hX₀ (2 ^ i)))
          (zdLanguageCard_le_of_constantBoxSub hd hsub (2 ^ i) Nat.one_le_two_pow)
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos h2i_pos Q).ne',
          Real.log_rpow h2i_pos] at hlog1
        have hlog2i_le :=
          Real.log_le_log h2i_pos (by exact_mod_cast hi_pow_le : ((2 ^ i : ℕ) : ℝ) ≤ (j : ℝ))
        nlinarith
    have hnum_le : Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) +
        (2 * max (Real.log i) 0 + 3) ≤
        ((Real.log K + 3) / Real.log 2 + Q + 2 / Real.log 2) * Real.log (j : ℝ) := by
      have h1 : 1 ≤ Real.log (j : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogj_ge
      have h2 : Real.log K + 3 ≤ ((Real.log K + 3) / Real.log 2) * Real.log (j : ℝ) := by
        calc Real.log K + 3 = (Real.log K + 3) * 1 := by ring
          _ ≤ (Real.log K + 3) * (Real.log (j : ℝ) / Real.log 2) :=
              mul_le_mul_of_nonneg_left h1 (by linarith [Real.log_nonneg hK_ge1])
          _ = ((Real.log K + 3) / Real.log 2) * Real.log (j : ℝ) := by ring
      have h3 : 2 * max (Real.log i) 0 ≤ (2 / Real.log 2) * Real.log (j : ℝ) := by
        calc 2 * max (Real.log i) 0 ≤ 2 * (Real.log (j : ℝ) / Real.log 2) := by
              linarith [(max_log_nat_le' i).trans hi_le_log]
          _ = (2 / Real.log 2) * Real.log (j : ℝ) := by ring
      linarith
    simp only [explicitDyadicLevel_def, htop0, sub_zero, ← add_div]
    have hM1 : (1 : ℝ) ≤
        if i = 0 then (Fintype.card A : ℝ) else (zdLanguageCard X₀ (2 ^ i) : ℝ) := by
      rcases eq_or_ne i 0 with hi0 | hi0
      · simp only [hi0, ↓reduceIte]; exact_mod_cast Fintype.card_pos (α := A)
      · simp only [hi0, ↓reduceIte]; exact_mod_cast one_le_zdLanguageCard hX₀ (2 ^ i)
    have hnum_nn : 0 ≤ Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) +
        (2 * max (Real.log i) 0 + 3) := by
      have := Real.log_nonneg hM1; linarith [le_max_right (Real.log i) 0]
    calc (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) +
            (2 * max (Real.log i) 0 + 3)) / ((2 ^ i : ℕ) : ℝ) ^ d
        ≤ (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) +
            (2 * max (Real.log i) 0 + 3)) / ((j : ℝ) ^ d / (2 : ℝ) ^ d) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
      _ ≤ (((Real.log K + 3) / Real.log 2 + Q + 2 / Real.log 2) * Real.log (j : ℝ)) /
            ((j : ℝ) ^ d / (2 : ℝ) ^ d) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = C * (Real.log (j : ℝ) / (j : ℝ) ^ d) := by simp only [C]; field_simp [hj_pos.ne']
  have hnot_sum : ¬ Summable fun j : ℕ ↦ (j : ℝ) ^ (d - 1) * explicitFreezingSeq X₀ j := by
    refine not_summable_of_dyadic_lower_bound hd (explicitFreezingSeq_antitone hd hX₀) fun i ↦ ?_
    rw [explicitFreezingSeq_two_pow_succ]
    have hgap_nn : 0 ≤ Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
        ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀ := by
      rcases i with _ | m
      · simp only [↓reduceIte, pow_zero, Nat.cast_one, one_pow, div_one, sub_nonneg]
        exact zdTopEntropy_le_log_card hX₀
      · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_nonneg]
        exact zdTopEntropy_le_div hX₀ Nat.one_le_two_pow
    have h3 : 3 / ((2 ^ i : ℕ) : ℝ) ^ d ≤
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d :=
      div_le_div_of_nonneg_right (by linarith [le_max_right (Real.log i) 0]) (by positivity)
    simp only [explicitDyadicLevel_def]; linarith
  exact ⟨C, hC_pos, hvar, hnot_sum, (thm_A hd hX₀ hproper).2.2⟩

end Corollary38

end Papers.arxiv_2504_20881
