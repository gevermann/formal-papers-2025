module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.AltImplosionCadlag

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Skorokhod $J_1$-Convergence of Shifted Joined Trajectories under Implosion

Second half of the Skorokhod-convergence formalization for Remark L483–486 of Pilipenko and
Tkachenko (`arXiv:2511.11076`), directly on `ProbabilityTheory.SkorokhodSpace CompactNat`:

* `altLimitCtrwPath_isCadlag`: when `ρ_∞ < ∞` and component waiting times are positive with
  unbounded jump epochs, the limiting trajectory `Z_∞` is càdlàg in `CompactNat`.
* `tendsto_skorokhodSpace_joinedCtrwPath` and `ae_tendsto_skorokhodSpace_joinedCtrwPath`:
  when implosion happens (`ImplodesFromInfty`), `Z_n → Z_∞` almost surely in the Skorokhod $J_1$
  topology on `ProbabilityTheory.SkorokhodSpace CompactNat`.

## Main declarations

* `altLimitCtrwPath_isCadlag`.
* `tendsto_skorokhodSpace_joinedCtrwPath`, `ae_tendsto_skorokhodSpace_joinedCtrwPath`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Section 5.1, Remark L483–486: compactification `ℕ_0 ∪ {∞}` with metric
  `d(i, j) = |arctan(i) - arctan(j)|` and almost-sure Skorokhod $J_1$ convergence
  `Z_n → Z_∞` in `D([0, ∞), ℕ_0 ∪ {∞})` when implosion occurs.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Lower Bounds, Tail Shift Identity, and Càdlàg Limit `Z_∞` -/

private lemma sk_nhdsLT_zero_nnreal : (𝓝[<] (0 : ℝ≥0)) = ⊥ := by
  rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]

private lemma sk_ennreal_tsum_eq_sum_add_tsum_add (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, f (N + k) := by
  let e : ℕ ≃ ↥((Finset.range N : Set ℕ)ᶜ) :=
    { toFun := fun k ↦ ⟨N + k, by simp⟩
      invFun := fun k ↦ k.1 - N
      left_inv := fun k ↦ Nat.add_sub_cancel_left N k
      right_inv := fun k ↦ Subtype.ext (Nat.add_sub_cancel' (not_lt.mp (by simpa using k.2))) }
  have h := Equiv.tsum_eq e (fun x : ↥((Finset.range N : Set ℕ)ᶜ) ↦ f x.1)
  rw [← sum_add_tsum_compl (Finset.range N) f, ← h]; rfl

private lemma sk_ctrwPath_eventually_const_right {Ω : Type*} {X : ℕ → Ω → ℕ}
    {τPlus τMinus : ℕ → ℕ → Ω → ℝ} {ω : Ω}
    (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) {s : ℝ} (hs : 0 ≤ s) :
    ∃ ε > 0, ∀ u ∈ Set.Ico s (s + ε),
      ctrwPath X τPlus τMinus u ω = ctrwPath X τPlus τMinus s ω := by
  by_cases hex : ∃ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ s ∧
      s < ctrwJumpTime X τPlus τMinus (k + 1) ω
  · obtain ⟨k, hk1, hk2⟩ := hex
    refine ⟨ctrwJumpTime X τPlus τMinus (k + 1) ω - s, sub_pos.mpr hk2, fun u hu ↦ ?_⟩
    rw [ctrwPath_of_mem_Ico hpos (hk1.trans hu.1) (by linarith [hu.2]),
      ctrwPath_of_mem_Ico hpos hk1 hk2]
  · push Not at hex
    have hall : ∀ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ s := fun k ↦ by
      induction k with
      | zero => simpa using hs
      | succ k ih => exact hex k ih
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    rw [ctrwPath_eq_top_of_forall_ge fun k ↦ (hall k).trans hu.1,
      ctrwPath_eq_top_of_forall_ge hall]

private lemma sk_joinedCtrwPath_eventually_const_right (ω : AltCtrwFamilySpace)
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m)) :
    ∀ (N : ℕ) {s : ℝ}, 0 ≤ s →
      ∃ ε > 0, ∀ u ∈ Set.Ico s (s + ε), joinedCtrwPath N u ω = joinedCtrwPath N s ω
  | 0, s, hs => by
    simp_rw [joinedCtrwPath_zero, canonicalCtrwPath_def]
    exact sk_ctrwPath_eventually_const_right (hpos 0) hs
  | N + 1, s, hs => by
    by_cases hlt : ENNReal.ofReal s < downwardHitTime (N + 1) ω
    · obtain ⟨ε₁, hε₁, hconst⟩ := sk_ctrwPath_eventually_const_right (hpos (N + 1)) hs
      cases hθ : downwardHitTime (N + 1) ω with
      | top =>
        refine ⟨ε₁, hε₁, fun u hu ↦ ?_⟩
        rw [joinedCtrwPath_succ_of_lt (by rw [hθ]; exact ENNReal.ofReal_lt_top),
          joinedCtrwPath_succ_of_lt (by rw [hθ]; exact ENNReal.ofReal_lt_top)]
        exact hconst u hu
      | coe θ =>
        rw [hθ] at hlt
        have hlt_real : s < (θ : ℝ) := (ENNReal.ofReal_lt_coe_iff hs).mp hlt
        refine ⟨min ε₁ ((θ : ℝ) - s), lt_min hε₁ (sub_pos.mpr hlt_real), fun u hu ↦ ?_⟩
        have hu_lt : ENNReal.ofReal u < downwardHitTime (N + 1) ω := by
          rw [hθ]; exact (ENNReal.ofReal_lt_coe_iff (le_trans hs hu.1)).mpr
            (by linarith [hu.2, min_le_right ε₁ ((θ : ℝ) - s)])
        rw [joinedCtrwPath_succ_of_lt hu_lt, joinedCtrwPath_succ_of_lt (hθ ▸ hlt)]
        exact hconst u ⟨hu.1, hu.2.trans_le (add_le_add_right (min_le_left _ _) s)⟩
    · push Not at hlt
      have hθ_ne : downwardHitTime (N + 1) ω ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
      have hθ_real : (downwardHitTime (N + 1) ω).toReal ≤ s :=
        (ENNReal.toReal_le_toReal hθ_ne ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq
          (ENNReal.toReal_ofReal hs)
      obtain ⟨ε, hε, hconst⟩ := sk_joinedCtrwPath_eventually_const_right ω hpos N
        (sub_nonneg.mpr hθ_real)
      refine ⟨ε, hε, fun u hu ↦ ?_⟩
      have hu_ge : downwardHitTime (N + 1) ω ≤ ENNReal.ofReal u :=
        hlt.trans (ENNReal.ofReal_le_ofReal hu.1)
      rw [joinedCtrwPath_succ_of_le hu_ge, joinedCtrwPath_succ_of_le hlt]
      exact hconst (u - (downwardHitTime (N + 1) ω).toReal)
        ⟨sub_le_sub_right hu.1 _, by linarith [hu.2]⟩

private lemma le_canonicalCtrwPath_of_lt_hitTime
    {u : CanonicalCtrwSpace} {m : ℕ} (hm : 1 ≤ m) (hinit : u.1 0 = m)
    (hnn : IsNearestNeighborPath (fun k ↦ u.1 k))
    (hpos : ∀ i k : ℕ, 0 < canonicalTauPlus i k u ∧ 0 < canonicalTauMinus i k u)
    {s : ℝ} (hs : ENNReal.ofReal s < canonicalCtrwHitTime (m - 1) u) :
    (m : WithTop ℕ) ≤ canonicalCtrwPath s u := by
  rw [canonicalCtrwPath_def]
  cases hval : ctrwPath canonicalChain canonicalTauPlus canonicalTauMinus s u with
  | top => exact le_top
  | coe r =>
    obtain ⟨k, hkr, hk_le⟩ := exists_step_of_ctrwPath_eq_coe hval
    have hmr : m ≤ r := by
      by_contra! hrm
      have hkr' : u.1 k = r := by simpa [canonicalChain_def] using hkr
      have hmid : (u.1 k ≤ m - 1 ∧ m - 1 ≤ u.1 0) ∨ (u.1 0 ≤ m - 1 ∧ m - 1 ≤ u.1 k) := by
        rw [hinit, hkr']; exact Or.inl ⟨by omega, by omega⟩
      obtain ⟨j, hjk, hj⟩ := nearestNeighbor_intermediate hnn hmid rfl
      have hcs_le : chainHitStep canonicalChain (m - 1) u ≤ (j : WithTop ℕ) := by
        rw [chainHitStep_canonicalChain_eq_hittingAfter]
        exact (hittingAfter_le_iff (u := fun r x ↦ x r) (ω := u.1) (s := {m - 1})
          (n := 0) (i := j)).mpr ⟨j, ⟨Nat.zero_le _, le_rfl⟩, hj⟩
      have hhit_le : canonicalCtrwHitTime (m - 1) u ≤ ENNReal.ofReal s := by
        rw [canonicalCtrwHitTime_def, ctrwHitTime_eq_jumpTime_chainHitStep hpos (m - 1)]
        cases hcs : chainHitStep canonicalChain (m - 1) u with
        | top =>
          rw [hcs] at hcs_le
          exact absurd hcs_le (not_le_of_gt (WithTop.coe_lt_top j))
        | coe s0 =>
          rw [hcs] at hcs_le
          exact ENNReal.ofReal_le_ofReal
            (((ctrwJumpTime_strictMono hpos).monotone
              ((WithTop.coe_le_coe.mp hcs_le).trans hjk)).trans hk_le)
      exact (not_le_of_gt hs) hhit_le
    simpa using hmr

private lemma joinedCtrwPath_ge_of_lt_partialSum {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hnn : ∀ n : ℕ, IsNearestNeighborPath (fun k ↦ (ω n).1 k))
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (N : ℕ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {s : ℝ}, 0 ≤ s →
      ENNReal.ofReal s < downwardPartialSum (N + m) m ω →
      ((N + 1 : ℕ) : WithTop ℕ) ≤ joinedCtrwPath (N + m) s ω
  | 0, hm, _, _, _ => by omega
  | 1, _, s, hs, hlt => by
    change ENNReal.ofReal s < downwardPartialSum (N + 0 + 1) (0 + 1) ω at hlt
    rw [downwardPartialSum_succ_succ, downwardPartialSum_zero, add_zero] at hlt
    rw [joinedCtrwPath_succ_of_lt hlt]
    refine le_trans (Nat.cast_le.mpr (by omega))
      (le_canonicalCtrwPath_of_lt_hitTime (by omega : 1 ≤ N + 1)
        (hinit (N + 1)) (hnn (N + 1)) (hpos (N + 1)) ?_)
    rwa [downwardHitTime_def, Nat.add_sub_cancel] at hlt
  | r + 2, _, s, hs, hlt => by
    change ((N + 1 : ℕ) : WithTop ℕ) ≤ joinedCtrwPath (N + (r + 1) + 1) s ω
    change ENNReal.ofReal s < downwardPartialSum (N + (r + 1) + 1) (r + 1 + 1) ω at hlt
    rw [downwardPartialSum_succ_succ] at hlt
    by_cases hθ : ENNReal.ofReal s < downwardHitTime (N + (r + 1) + 1) ω
    · rw [joinedCtrwPath_succ_of_lt hθ]
      refine le_trans (Nat.cast_le.mpr (by omega))
        (le_canonicalCtrwPath_of_lt_hitTime (by omega : 1 ≤ N + (r + 1) + 1)
          (hinit (N + (r + 1) + 1)) (hnn (N + (r + 1) + 1)) (hpos (N + (r + 1) + 1)) ?_)
      rwa [downwardHitTime_def, Nat.add_sub_cancel] at hθ
    · push Not at hθ
      have hθ_ne : downwardHitTime (N + (r + 1) + 1) ω ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hθ
      have hθ_real : (downwardHitTime (N + (r + 1) + 1) ω).toReal ≤ s :=
        (ENNReal.toReal_le_toReal hθ_ne ENNReal.ofReal_ne_top).mpr hθ |>.trans_eq
          (ENNReal.toReal_ofReal hs)
      have hsub_lt : ENNReal.ofReal (s - (downwardHitTime (N + (r + 1) + 1) ω).toReal) <
          downwardPartialSum (N + (r + 1)) (r + 1) ω := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hθ_ne]
        exact ENNReal.sub_lt_of_lt_add hθ (by rwa [add_comm] at hlt)
      rw [joinedCtrwPath_succ_of_le hθ]
      exact joinedCtrwPath_ge_of_lt_partialSum hinit hnn hpos N (r + 1) (by omega)
        (sub_nonneg.mpr hθ_real) hsub_lt

private lemma downwardHitTime_pos {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (k : ℕ) :
    (0 : ℝ≥0∞) < downwardHitTime (k + 1) ω := by
  rw [downwardHitTime_def, canonicalCtrwHitTime_def]; simp only [Nat.add_sub_cancel]
  rw [ctrwHitTime_eq_jumpTime_chainHitStep (hpos (k + 1)) k]
  cases hcs : chainHitStep canonicalChain k (ω (k + 1)) with
  | top => exact ENNReal.zero_lt_top
  | coe m =>
    rw [ENNReal.ofReal_pos]
    rcases eq_or_ne m 0 with rfl | hm0
    · exfalso
      have hle : chainHitStep canonicalChain k (ω (k + 1)) ≤ (0 : WithTop ℕ) := hcs ▸ le_rfl
      rw [chainHitStep_canonicalChain_eq_hittingAfter] at hle
      obtain ⟨j, ⟨_, hj0⟩, hjn⟩ :=
        (hittingAfter_le_iff (u := fun r (u : ℕ → ℕ) ↦ u r) (ω := (ω (k + 1)).1)
          (s := {k}) (n := 0) (i := 0)).mp hle
      have : j = 0 := by omega
      subst this; simp [hinit (k + 1)] at hjn
    · exact (ctrwJumpTime_strictMono (hpos (k + 1))).lt_iff_lt.mpr (Nat.pos_of_ne_zero hm0)

private lemma tail_ne_top_of_altImplosionTime_lt_top {ω : AltCtrwFamilySpace}
    (hfin : altImplosionTime ω < ⊤) (N : ℕ) :
    (∑' k : ℕ, downwardHitTime (N + 1 + k) ω) ≠ ⊤ := by
  have hsplit : altImplosionTime ω =
      (∑ k ∈ Finset.range N, downwardHitTime (k + 1) ω) +
        ∑' k : ℕ, downwardHitTime (N + 1 + k) ω := by
    rw [altImplosionTime_def]
    have h := sk_ennreal_tsum_eq_sum_add_tsum_add (fun k ↦ downwardHitTime (k + 1) ω) N
    exact h.trans (congrArg _ (tsum_congr fun k ↦ congrArg (fun r ↦ downwardHitTime r ω)
      (by omega)))
  intro htop
  rw [htop, add_top] at hsplit
  exact hfin.ne hsplit

private lemma altLimitCtrwPath_eq_joinedCtrwPath_of_tail_le {ω : AltCtrwFamilySpace}
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (hfin : altImplosionTime ω < ⊤) {N : ℕ} {t : ℝ}
    (htail_le : (∑' k : ℕ, downwardHitTime (N + 1 + k) ω).toReal ≤ t) :
    altLimitCtrwPath t ω =
      joinedCtrwPath N (t - (∑' k : ℕ, downwardHitTime (N + 1 + k) ω).toReal) ω := by
  let tailN : ℝ≥0∞ := ∑' k : ℕ, downwardHitTime (N + 1 + k) ω
  have htail_ne : tailN ≠ ⊤ := tail_ne_top_of_altImplosionTime_lt_top hfin N
  have ht_nonneg : 0 ≤ t := ENNReal.toReal_nonneg.trans htail_le
  have hle_enn : tailN ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal htail_ne]
    exact ENNReal.ofReal_le_ofReal htail_le
  obtain ⟨ε, hε, hconst⟩ := sk_joinedCtrwPath_eventually_const_right ω hpos N
    (sub_nonneg.mpr htail_le)
  have hpart_eq : ∀ m : ℕ, downwardPartialSum (N + m) m ω =
      ∑ k ∈ Finset.range m, downwardHitTime (N + 1 + k) ω := fun m ↦ by
    rw [downwardPartialSum_def,
      ← Finset.sum_range_reflect (fun k ↦ downwardHitTime (N + 1 + k) ω) m]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg (fun r ↦ downwardHitTime r ω)
      (by have := Finset.mem_range.mp hj; omega)
  have htend_part : Tendsto (fun m : ℕ ↦ (downwardPartialSum (N + m) m ω).toReal)
      atTop (𝓝 tailN.toReal) := by
    simp_rw [hpart_eq]
    exact (ENNReal.tendsto_toReal htail_ne).comp
      (ENNReal.tendsto_nat_tsum (fun k ↦ downwardHitTime (N + 1 + k) ω))
  obtain ⟨M, hM⟩ := (htend_part.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  have hev : (fun n : ℕ ↦ joinedCtrwPath n t ω) =ᶠ[atTop]
      fun _ ↦ joinedCtrwPath N (t - tailN.toReal) ω := by
    rw [EventuallyEq, eventually_atTop]
    refine ⟨N + M, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpart_le_tail : downwardPartialSum (N + (M + m)) (M + m) ω ≤ tailN := by
      rw [hpart_eq]; exact sum_le_tsum _
    rw [Nat.add_assoc,
      joinedCtrwPath_add_eq_shift N (M + m) ht_nonneg (hpart_le_tail.trans hle_enn)]
    refine hconst _ ⟨?_, ?_⟩
    · have hreal_le : (downwardPartialSum (N + (M + m)) (M + m) ω).toReal ≤ tailN.toReal :=
        (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top htail_ne hpart_le_tail) htail_ne).mpr
          hpart_le_tail
      linarith
    · have hmono_part : (downwardPartialSum (N + M) M ω).toReal ≤
          (downwardPartialSum (N + (M + m)) (M + m) ω).toReal := by
        have hle_enn' : downwardPartialSum (N + M) M ω ≤
            downwardPartialSum (N + (M + m)) (M + m) ω := by
          rw [hpart_eq, hpart_eq]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right M m))
        exact (ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top htail_ne (hle_enn'.trans hpart_le_tail))
          (ne_top_of_le_ne_top htail_ne hpart_le_tail)).mpr hle_enn'
      have := hM; linarith
  rw [altLimitCtrwPath_def, liminf_congr hev, liminf_const]

private lemma altLimitCtrwPath_ge_of_lt_tail {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hnn : ∀ n : ℕ, IsNearestNeighborPath (fun k ↦ (ω n).1 k))
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < ∑' k : ℕ, downwardHitTime (N + 1 + k) ω) :
    ((N + 1 : ℕ) : WithTop ℕ) ≤ altLimitCtrwPath t ω := by
  have hpart_eq : ∀ m : ℕ, downwardPartialSum (N + m) m ω =
      ∑ k ∈ Finset.range m, downwardHitTime (N + 1 + k) ω := fun m ↦ by
    rw [downwardPartialSum_def,
      ← Finset.sum_range_reflect (fun k ↦ downwardHitTime (N + 1 + k) ω) m]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg (fun r ↦ downwardHitTime r ω)
      (by have := Finset.mem_range.mp hj; omega)
  have htend : Tendsto (fun m : ℕ ↦ downwardPartialSum (N + m) m ω) atTop
      (𝓝 (∑' k : ℕ, downwardHitTime (N + 1 + k) ω)) := by
    simp_rw [hpart_eq]
    exact ENNReal.tendsto_nat_tsum (fun k ↦ downwardHitTime (N + 1 + k) ω)
  obtain ⟨M, hM⟩ := (htend.eventually (lt_mem_nhds ht)).exists
  have hev : ∀ᶠ n in atTop, ((N + 1 : ℕ) : WithTop ℕ) ≤ joinedCtrwPath n t ω := by
    rw [eventually_atTop]
    refine ⟨N + max M 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hM_le : downwardPartialSum (N + M) M ω ≤
        downwardPartialSum (N + (max M 1 + m)) (max M 1 + m) ω := by
      rw [hpart_eq, hpart_eq]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_trans (le_max_left M 1)
        (Nat.le_add_right _ m)))
    rw [Nat.add_assoc]
    exact joinedCtrwPath_ge_of_lt_partialSum hinit hnn hpos N (max M 1 + m)
      (Nat.le_add_right_of_le (le_max_right M 1)) ht0 (lt_of_lt_of_le hM hM_le)
  rw [altLimitCtrwPath_def]
  exact le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ hev

private lemma altLimitCtrwPath_zero {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m)) :
    altLimitCtrwPath 0 ω = ⊤ := by
  have hzero : ∀ n : ℕ, joinedCtrwPath n 0 ω = (n : WithTop ℕ) := fun n ↦ by
    cases n with
    | zero =>
      rw [joinedCtrwPath_zero, canonicalCtrwPath_def, ctrwPath_zero (hpos 0)]
      exact congrArg Nat.cast (hinit 0)
    | succ n =>
      have hθ : (0 : ℝ≥0∞) < downwardHitTime (n + 1) ω := downwardHitTime_pos hinit hpos n
      rw [joinedCtrwPath_succ_of_lt (by simpa using hθ), canonicalCtrwPath_def,
        ctrwPath_zero (hpos (n + 1))]
      exact congrArg Nat.cast (hinit (n + 1))
  rw [altLimitCtrwPath_def]; simp_rw [hzero]
  rw [liminf_eq_iSup_iInf_of_nat]
  refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
  cases a with
  | top => exact absurd ha (lt_irrefl _)
  | coe k =>
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) ?_
    refine (le_iInf fun n : ℕ ↦ le_iInf fun (hkn : k + 1 ≤ n) ↦ Nat.cast_le.mpr hkn).trans ?_
    exact le_iSup (fun N : ℕ ↦ ⨅ n : ℕ, ⨅ (_ : N ≤ n), (n : WithTop ℕ)) (k + 1)

private lemma tendsto_tail_nhds_zero {ω : AltCtrwFamilySpace}
    (hfin : altImplosionTime ω < ⊤) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (N + 1 + k) ω) atTop (𝓝 0) := by
  have heq : (fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (N + 1 + k) ω) =
      fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (k + N + 1) ω :=
    funext fun N ↦ tsum_congr fun k ↦ congrArg (fun r ↦ downwardHitTime r ω) (by omega)
  rw [heq]
  exact ENNReal.tendsto_sum_nat_add (fun k : ℕ ↦ downwardHitTime (k + 1) ω)
    (by rw [← altImplosionTime_def]; exact hfin.ne)

/-- Under finite implosion time (`ρ_∞ < ∞`), the limit trajectory `Z_∞` (`altLimitCtrwPath`)
has càdlàg paths in `CompactNat`. -/
theorem altLimitCtrwPath_isCadlag {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hnn : ∀ n : ℕ, IsNearestNeighborPath (fun k ↦ (ω n).1 k))
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (hunb : ∀ m : ℕ, ∀ B : ℝ,
      ∃ K : ℕ, B < ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K (ω m))
    (hfin : altImplosionTime ω < ⊤) :
    IsCadlag (fun t : ℝ≥0 ↦ CompactNat.mk (altLimitCtrwPath (t : ℝ) ω)) := by
  let gInf : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (altLimitCtrwPath (t : ℝ) ω)
  change IsCadlag gInf
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | ha_pos
    · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have harctan : Tendsto (fun N : ℕ ↦ 2 * (Real.pi / 2 - Real.arctan ((N + 1 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have ht : Tendsto (fun N : ℕ ↦ 2 * (Real.pi / 2 - Real.arctan ((N + 1 : ℕ) : ℝ)))
            atTop (𝓝 (2 * (Real.pi / 2 - Real.pi / 2))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub
            ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
        simpa using ht
      obtain ⟨N, hN⟩ := (harctan.eventually (gt_mem_nhds hε)).exists
      let tailN : ℝ≥0∞ := ∑' k : ℕ, downwardHitTime (N + 1 + k) ω
      have htail_ne : tailN ≠ ⊤ := tail_ne_top_of_altImplosionTime_lt_top hfin N
      have htail_pos : (0 : ℝ≥0∞) < tailN :=
        lt_of_lt_of_le (downwardHitTime_pos hinit hpos N)
          (le_tsum (f := fun k ↦ downwardHitTime (N + 1 + k) ω) 0)
      have htail_real_pos : 0 < tailN.toReal := ENNReal.toReal_pos htail_pos.ne' htail_ne
      refine ⟨tailN.toReal, htail_real_pos, fun u _ hu_dist ↦ ?_⟩
      have hu_lt : (u : ℝ) < tailN.toReal := by
        simpa [NNReal.dist_eq] using hu_dist
      have hu_enn : ENNReal.ofReal (u : ℝ) < tailN := by
        rw [← ENNReal.ofReal_toReal htail_ne]
        exact ENNReal.ofReal_lt_ofReal_iff htail_real_pos |>.mpr hu_lt
      have hge := altLimitCtrwPath_ge_of_lt_tail hinit hnn hpos N u.2 hu_enn
      change dist (gInf u) (gInf 0) < ε
      rw [compactNat_dist_eq]
      dsimp only [gInf]
      rw [NNReal.coe_zero, altLimitCtrwPath_zero hinit hpos]
      exact (compactNatDist_le_two_mul hge le_top).trans_lt hN
    · obtain ⟨N, hN⟩ :=
        ((tendsto_tail_nhds_zero hfin).eventually
          (gt_mem_nhds (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr ha_pos)))).exists
      let tailN : ℝ≥0∞ := ∑' k : ℕ, downwardHitTime (N + 1 + k) ω
      have htail_ne : tailN ≠ ⊤ := tail_ne_top_of_altImplosionTime_lt_top hfin N
      let c : ℝ≥0 := ⟨tailN.toReal, ENNReal.toReal_nonneg⟩
      have hca : c < a := by
        rw [← NNReal.coe_lt_coe]
        exact (ENNReal.toReal_lt_toReal htail_ne ENNReal.ofReal_ne_top).mpr hN |>.trans_eq
          (ENNReal.toReal_ofReal a.2)
      let gN : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (joinedCtrwPath N (t : ℝ) ω)
      have hN_cad := joinedCtrwPath_isCadlag hpos hunb N
      change IsCadlag gN at hN_cad
      have hcongr : ∀ {u : ℝ≥0}, c ≤ u → gInf u = gN (u - c) := fun {u} hcu ↦ by
        dsimp only [gInf, gN]; congr 1
        rw [altLimitCtrwPath_eq_joinedCtrwPath_of_tail_le hpos hfin
          (NNReal.coe_le_coe.mpr hcu), show tailN.toReal = (c : ℝ) from rfl,
          ← NNReal.coe_sub hcu]
      have hev : gInf =ᶠ[𝓝[>] a] fun u : ℝ≥0 ↦ gN (u - c) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hca)] with u hu
        exact hcongr hu.le
      have hsub : Tendsto (fun u : ℝ≥0 ↦ u - c) (𝓝[>] a) (𝓝[>] (a - c)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_sub_right c).tendsto a).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hu ↦ tsub_lt_tsub_right_of_le hca.le hu)
      change Tendsto gInf (𝓝[>] a) (𝓝 (gInf a))
      have hlim := ((hN_cad.isRightContinuous (a - c)).tendsto.comp hsub).congr'
        (hev.mono fun _ h ↦ h.symm)
      rwa [show gN (a - c) = gInf a by rw [hcongr hca.le]] at hlim
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | ha_pos
    · exact ⟨default, by rw [sk_nhdsLT_zero_nnreal]; exact tendsto_bot⟩
    · obtain ⟨N, hN⟩ :=
        ((tendsto_tail_nhds_zero hfin).eventually
          (gt_mem_nhds (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr ha_pos)))).exists
      let tailN : ℝ≥0∞ := ∑' k : ℕ, downwardHitTime (N + 1 + k) ω
      have htail_ne : tailN ≠ ⊤ := tail_ne_top_of_altImplosionTime_lt_top hfin N
      let c : ℝ≥0 := ⟨tailN.toReal, ENNReal.toReal_nonneg⟩
      have hca : c < a := by
        rw [← NNReal.coe_lt_coe]
        exact (ENNReal.toReal_lt_toReal htail_ne ENNReal.ofReal_ne_top).mpr hN |>.trans_eq
          (ENNReal.toReal_ofReal a.2)
      let gN : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (joinedCtrwPath N (t : ℝ) ω)
      have hN_cad := joinedCtrwPath_isCadlag hpos hunb N
      change IsCadlag gN at hN_cad
      obtain ⟨l, hl⟩ := hN_cad.tendsto_nhdsLT (a - c)
      have hsub : Tendsto (fun u : ℝ≥0 ↦ u - c) (𝓝[<] a) (𝓝[<] (a - c)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_sub_right c).tendsto a).mono_left nhdsWithin_le_nhds)
          (by
            filter_upwards [Ioo_mem_nhdsLT hca] with u hu
            exact tsub_lt_tsub_right_of_le hu.1.le hu.2)
      refine ⟨l, (hl.comp hsub).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hca] with u hu
      exact congrArg CompactNat.mk (by
        rw [altLimitCtrwPath_eq_joinedCtrwPath_of_tail_le hpos hfin
          (NNReal.coe_le_coe.mpr hu.1.le), show tailN.toReal = (c : ℝ) from rfl,
          ← NNReal.coe_sub hu.1.le])

/-! ### 2. Skorokhod $J_1$-Convergence `Z_n → Z_∞` in `SkorokhodSpace CompactNat` -/

private noncomputable def piecewiseTimeChangeFun (a b : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t ≤ b then (a / b) * t else a + (t - b)

private lemma piecewiseTimeChangeFun_left_inv {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (t : ℝ≥0) :
    piecewiseTimeChangeFun b a (piecewiseTimeChangeFun a b t) = t := by
  by_cases ht : t ≤ b
  · have hlt : (a / b) * t ≤ a :=
      (mul_le_mul_of_nonneg_left ht (zero_le : 0 ≤ a / b)).trans_eq (div_mul_cancel₀ a hb.ne')
    simp only [piecewiseTimeChangeFun, ht, ↓reduceIte, hlt]
    rw [← mul_assoc, div_mul_div_cancel₀ ha.ne', div_self hb.ne', one_mul]
  · have hgt : ¬a + (t - b) ≤ a := by
      rw [not_le]
      exact lt_add_of_pos_right a (tsub_pos_iff_lt.mpr (not_le.mp ht))
    simp only [piecewiseTimeChangeFun, ht, ↓reduceIte, hgt, add_tsub_cancel_left]
    exact add_tsub_cancel_of_le (not_le.mp ht).le

private lemma piecewiseTimeChangeFun_le_iff {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (t₁ t₂ : ℝ≥0) :
    piecewiseTimeChangeFun a b t₁ ≤ piecewiseTimeChangeFun a b t₂ ↔ t₁ ≤ t₂ := by
  by_cases h1 : t₁ ≤ b <;> by_cases h2 : t₂ ≤ b
  · simp only [piecewiseTimeChangeFun, h1, h2, ↓reduceIte]
    exact mul_le_mul_iff_right₀ (div_pos ha hb)
  · have hlt : (a / b) * t₁ ≤ a :=
      (mul_le_mul_of_nonneg_left h1 (zero_le : 0 ≤ a / b)).trans_eq (div_mul_cancel₀ a hb.ne')
    simp only [piecewiseTimeChangeFun, h1, h2, ↓reduceIte]
    exact iff_of_true (hlt.trans le_self_add) (h1.trans (not_le.mp h2).le)
  · have hgt : a < a + (t₁ - b) := lt_add_of_pos_right a (tsub_pos_iff_lt.mpr (not_le.mp h1))
    have hle : (a / b) * t₂ ≤ a :=
      (mul_le_mul_of_nonneg_left h2 (zero_le : 0 ≤ a / b)).trans_eq (div_mul_cancel₀ a hb.ne')
    simp only [piecewiseTimeChangeFun, h1, h2, ↓reduceIte]
    exact iff_of_false (not_le_of_gt (hle.trans_lt hgt))
      (not_le_of_gt (h2.trans_lt (not_le.mp h1)))
  · simp only [piecewiseTimeChangeFun, h1, h2, ↓reduceIte, add_le_add_iff_left]
    exact tsub_le_tsub_iff_right (not_le.mp h2).le

private noncomputable def piecewiseTimeChange (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    SkorokhodSpace.TimeChange where
  toFun := piecewiseTimeChangeFun a b
  invFun := piecewiseTimeChangeFun b a
  left_inv := piecewiseTimeChangeFun_left_inv ha hb
  right_inv := piecewiseTimeChangeFun_left_inv hb ha
  map_rel_iff' {t₁ t₂} := piecewiseTimeChangeFun_le_iff ha hb t₁ t₂

private lemma piecewiseTimeChange_lt_of_lt {a b t : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (ht : t < b) :
    piecewiseTimeChange a b ha hb t < a := by
  change piecewiseTimeChangeFun a b t < a
  simp only [piecewiseTimeChangeFun, ht.le, ↓reduceIte]
  calc (a / b) * t < (a / b) * b := mul_lt_mul_of_pos_left ht (div_pos ha hb)
    _ = a := div_mul_cancel₀ a hb.ne'

private lemma piecewiseTimeChange_ge_of_ge {a b t : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (ht : b ≤ t) :
    piecewiseTimeChange a b ha hb t = a + (t - b) := by
  change piecewiseTimeChangeFun a b t = a + (t - b)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [piecewiseTimeChangeFun, div_mul_cancel₀ a hb.ne']
  · simp [piecewiseTimeChangeFun, not_le.mpr hlt]

private lemma abs_coe_sub_piecewiseTimeChange_le {a b t : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) :
    |((piecewiseTimeChange a b ha hb t : ℝ≥0) : ℝ) - (t : ℝ)| ≤ (a : ℝ) - (b : ℝ) := by
  change |(piecewiseTimeChangeFun a b t : ℝ) - (t : ℝ)| ≤ (a : ℝ) - (b : ℝ)
  have hba_real : (b : ℝ) ≤ (a : ℝ) := NNReal.coe_le_coe.mpr hba
  have hb_pos : (0 : ℝ) < (b : ℝ) := NNReal.coe_pos.mpr hb
  by_cases ht : t ≤ b
  · simp only [piecewiseTimeChangeFun, ht, ↓reduceIte]
    push_cast
    have heq : (a : ℝ) / (b : ℝ) * (t : ℝ) - (t : ℝ) =
        ((a : ℝ) - (b : ℝ)) * ((t : ℝ) / (b : ℝ)) := by
      field_simp [hb_pos.ne']
    have hfrac_nonneg : 0 ≤ (t : ℝ) / (b : ℝ) := div_nonneg t.2 hb_pos.le
    have hfrac_le : (t : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (NNReal.coe_le_coe.mpr ht)
    rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hba_real), abs_of_nonneg hfrac_nonneg]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hba_real) hfrac_le
  · simp only [piecewiseTimeChangeFun, ht, ↓reduceIte]
    have hbt : b ≤ t := (not_le.mp ht).le
    rw [NNReal.coe_add, NNReal.coe_sub hbt]
    rw [show (a : ℝ) + ((t : ℝ) - (b : ℝ)) - (t : ℝ) = (a : ℝ) - (b : ℝ) by ring]
    exact le_of_eq (abs_of_nonneg (sub_nonneg.mpr hba_real))

/-- Pathwise Skorokhod $J_1$-convergence `Z_n → Z_∞` in
`ProbabilityTheory.SkorokhodSpace CompactNat` (Remark L483–486). -/
theorem tendsto_skorokhodSpace_joinedCtrwPath
    {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hnn : ∀ n : ℕ, IsNearestNeighborPath (fun k ↦ (ω n).1 k))
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (hunb : ∀ m : ℕ, ∀ B : ℝ,
      ∃ K : ℕ, B < ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K (ω m))
    (hfin : altImplosionTime ω < ⊤) :
    Tendsto
      (fun n : ℕ ↦
        (⟨fun t : ℝ≥0 ↦ CompactNat.mk (joinedCtrwPath n (t : ℝ) ω),
          joinedCtrwPath_isCadlag hpos hunb n⟩ : SkorokhodSpace CompactNat))
      atTop
      (𝓝 ⟨fun t : ℝ≥0 ↦ CompactNat.mk (altLimitCtrwPath (t : ℝ) ω),
        altLimitCtrwPath_isCadlag hinit hnn hpos hunb hfin⟩) := by
  rw [SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T ε hε
  have harctan : Tendsto (fun N : ℕ ↦ 2 * (Real.pi / 2 - Real.arctan ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ 2 * (Real.pi / 2 - Real.arctan ((N + 1 : ℕ) : ℝ)))
        atTop (𝓝 (2 * (Real.pi / 2 - Real.pi / 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    simpa using ht
  have htail_enn_tend :
      Tendsto (fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (N + 1 + k) ω) atTop (𝓝 0) :=
    tendsto_tail_nhds_zero hfin
  have htail_real_tend :
      Tendsto (fun N : ℕ ↦ (∑' k : ℕ, downwardHitTime (N + 1 + k) ω).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail_enn_tend
  obtain ⟨N, hN_arc, hN_tail⟩ :=
    ((harctan.eventually (gt_mem_nhds hε)).and (htail_real_tend.eventually (gt_mem_nhds hε))).exists
  let tailN_enn : ℝ≥0∞ := ∑' k : ℕ, downwardHitTime (N + 1 + k) ω
  have htail_ne : tailN_enn ≠ ⊤ := tail_ne_top_of_altImplosionTime_lt_top hfin N
  have htail_pos : (0 : ℝ≥0∞) < tailN_enn :=
    lt_of_lt_of_le (downwardHitTime_pos hinit hpos N)
      (le_tsum (f := fun k ↦ downwardHitTime (N + 1 + k) ω) 0)
  let a : ℝ≥0 := ⟨tailN_enn.toReal, ENNReal.toReal_nonneg⟩
  have ha_pos : 0 < a := NNReal.coe_pos.mp (ENNReal.toReal_pos htail_pos.ne' htail_ne)
  rw [eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le hn
  let m : ℕ := r + 1
  have hn_eq : n = N + m := by dsimp only [m]; omega
  subst hn_eq
  let part_enn : ℝ≥0∞ := downwardPartialSum (N + m) m ω
  have hpart_eq : part_enn = ∑ k ∈ Finset.range m, downwardHitTime (N + 1 + k) ω := by
    dsimp only [part_enn]
    rw [downwardPartialSum_def,
      ← Finset.sum_range_reflect (fun k ↦ downwardHitTime (N + 1 + k) ω) m]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg (fun k ↦ downwardHitTime k ω)
      (by have := Finset.mem_range.mp hj; omega)
  have hpart_le_tail : part_enn ≤ tailN_enn := by rw [hpart_eq]; exact sum_le_tsum _
  have hpart_ne : part_enn ≠ ⊤ := ne_top_of_le_ne_top htail_ne hpart_le_tail
  have hpart_pos : (0 : ℝ≥0∞) < part_enn := by
    rw [hpart_eq]
    exact lt_of_lt_of_le (downwardHitTime_pos hinit hpos N)
      (Finset.single_le_sum (f := fun k ↦ downwardHitTime (N + 1 + k) ω)
        (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr (Nat.succ_pos r)))
  let b : ℝ≥0 := ⟨part_enn.toReal, ENNReal.toReal_nonneg⟩
  have hb_pos : 0 < b := NNReal.coe_pos.mp (ENNReal.toReal_pos hpart_pos.ne' hpart_ne)
  have hba : b ≤ a := NNReal.coe_le_coe.mp
    ((ENNReal.toReal_le_toReal hpart_ne htail_ne).mpr hpart_le_tail)
  let γ := piecewiseTimeChange a b ha_pos hb_pos
  refine ⟨γ, ?_⟩
  rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt
      (SkorokhodSpace.timeDistortion_le (c := (a : ℝ) - (b : ℝ)) fun t _ ↦
        abs_coe_sub_piecewiseTimeChange_le ha_pos hb_pos hba) ?_
    linarith [show (0 : ℝ) ≤ (b : ℝ) from b.2, show (a : ℝ) < ε from hN_tail]
  · refine lt_of_le_of_lt (SkorokhodSpace.distSupAt_le fun t _ ↦ ?_) hN_arc
    rw [SkorokhodSpace.coe_mk, SkorokhodSpace.coe_mk, compactNat_dist_eq]
    by_cases ht : t < b
    · have hγ_lt : γ t < a := piecewiseTimeChange_lt_of_lt ha_pos hb_pos ht
      have hγ_enn : ENNReal.ofReal ((γ t : ℝ≥0) : ℝ) < tailN_enn := by
        rw [← ENNReal.ofReal_toReal htail_ne]
        exact ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr ha_pos) |>.mpr
          (NNReal.coe_lt_coe.mpr hγ_lt)
      have ht_enn : ENNReal.ofReal (t : ℝ) < part_enn := by
        rw [← ENNReal.ofReal_toReal hpart_ne]
        exact ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hb_pos) |>.mpr
          (NNReal.coe_lt_coe.mpr ht)
      exact compactNatDist_le_two_mul
        (altLimitCtrwPath_ge_of_lt_tail hinit hnn hpos N (γ t).2 hγ_enn)
        (joinedCtrwPath_ge_of_lt_partialSum hinit hnn hpos N m
          (by dsimp only [m]; omega) t.2 ht_enn)
    · push Not at ht
      rw [piecewiseTimeChange_ge_of_ge ha_pos hb_pos ht]
      have hsub_eq : ((a + (t - b) : ℝ≥0) : ℝ) - tailN_enn.toReal = (t : ℝ) - part_enn.toReal := by
        rw [NNReal.coe_add, NNReal.coe_sub ht]
        change (tailN_enn.toReal + ((t : ℝ) - part_enn.toReal)) - tailN_enn.toReal = _
        ring
      have htail_le' : tailN_enn.toReal ≤ ((a + (t - b) : ℝ≥0) : ℝ) := by
        change (a : ℝ) ≤ (a + (t - b) : ℝ≥0)
        exact NNReal.coe_le_coe.mpr le_self_add
      have hpart_le' : part_enn ≤ ENNReal.ofReal (t : ℝ) := by
        rw [← ENNReal.ofReal_toReal hpart_ne]
        exact ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr ht)
      have h_eq1 := altLimitCtrwPath_eq_joinedCtrwPath_of_tail_le hpos hfin htail_le'
      have h_eq2 : joinedCtrwPath (N + m) (t : ℝ) ω =
          joinedCtrwPath N ((t : ℝ) - part_enn.toReal) ω :=
        joinedCtrwPath_add_eq_shift N m t.2 hpart_le'
      change compactNatDist (altLimitCtrwPath ((a + (t - b) : ℝ≥0) : ℝ) ω)
        (joinedCtrwPath (N + m) (t : ℝ) ω) ≤ _
      rw [h_eq1, hsub_eq, h_eq2, compactNatDist_self]
      have hnonneg : 0 ≤ 2 * (Real.pi / 2 - Real.arctan ((N + 1 : ℕ) : ℝ)) := by
        linarith [(Real.arctan_lt_pi_div_two ((N + 1 : ℕ) : ℝ)).le]
      exact hnonneg

/-- Almost-sure Skorokhod $J_1$-convergence of `Z_n` to `Z_∞` in `SkorokhodSpace CompactNat`
under `ImplodesFromInfty` (Remark L483–486). -/
theorem ae_tendsto_skorokhodSpace_joinedCtrwPath
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himpl : ImplodesFromInfty p μPlus μMinus) :
    ∀ᵐ ω ∂altCtrwFamilyMeasure p μPlus μMinus,
      ∃ (hZ : ∀ n : ℕ, IsCadlag (fun t : ℝ≥0 ↦ CompactNat.mk (joinedCtrwPath n (t : ℝ) ω)))
        (hZ_inf : IsCadlag (fun t : ℝ≥0 ↦ CompactNat.mk (altLimitCtrwPath (t : ℝ) ω))),
        Tendsto
          (fun n : ℕ ↦
            (⟨fun t : ℝ≥0 ↦ CompactNat.mk (joinedCtrwPath n (t : ℝ) ω),
              hZ n⟩ : SkorokhodSpace CompactNat))
          atTop
          (𝓝 ⟨fun t : ℝ≥0 ↦ CompactNat.mk (altLimitCtrwPath (t : ℝ) ω), hZ_inf⟩) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  obtain ⟨_, _, hnotsum⟩ := (implosionSeriesConv_iff p μPlus μMinus).mp
    ((implodesFromInfty_iff_implosionSeriesConv hp hμ).mp himpl)
  have halt_impl : AltImplodesFromInfty p μPlus μMinus :=
    (implodesFromInfty_iff_altImplodesFromInfty hp hμ).mp himpl
  rw [altImplodesFromInfty_def] at halt_impl
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  have hae_init : ∀ᵐ ω ∂μ, ∀ n : ℕ, (ω n).1 0 = n := by
    dsimp only [μ]; rw [altCtrwFamilyMeasure_def, ae_all_iff]; intro n
    exact ((measurePreserving_eval_infinitePi
      (fun m : ℕ ↦ canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus)
        n).quasiMeasurePreserving).ae
      (ae_canonicalCtrw_eval_zero p μPlus μMinus n)
  have hae_nn_pos : ∀ᵐ ω ∂μ,
      (∀ n : ℕ, IsNearestNeighborPath (fun k ↦ (ω n).1 k)) ∧
        (∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m)) := by
    rw [eventually_and]; dsimp only [μ]
    refine ⟨?_, ?_⟩
    · rw [altCtrwFamilyMeasure_def, ae_all_iff]; intro n
      exact ((measurePreserving_eval_infinitePi
        (fun k : ℕ ↦ canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus)
          n).quasiMeasurePreserving).ae
        ((ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac n)).mono fun _ h ↦ h.1)
    · rw [altCtrwFamilyMeasure_def, ae_all_iff]; intro m
      exact ((measurePreserving_eval_infinitePi
        (fun k : ℕ ↦ canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus)
          m).quasiMeasurePreserving).ae
        ((ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac m)).mono fun _ h ↦ h.2)
  have hae_fin : ∀ᵐ ω ∂μ, altImplosionTime ω < ⊤ := by
    have hcompl : {ω : AltCtrwFamilySpace | altImplosionTime ω < ⊤}ᶜ =
        {ω | ¬altImplosionTime ω < ⊤} := rfl
    rw [ae_iff, ← hcompl]
    have hnull : NullMeasurableSet {ω : AltCtrwFamilySpace | altImplosionTime ω < ⊤} μ :=
      ((Measurable.tsum fun k : ℕ ↦
        (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1)))
        measurableSet_Iio).nullMeasurableSet.congr
        ((ae_altImplosionTime_eq_tsum_meas hp hμ).mono fun ω hω ↦ by
          change ∑' k, canonicalCtrwHitTimeMeas k (ω (k + 1)) < ⊤ ↔ altImplosionTime ω < ⊤
          rw [hω])
    rw [prob_compl_eq_zero_iff₀ hnull]; exact halt_impl
  filter_upwards [hae_init, hae_nn_pos, ae_altCtrwFamily_jumpTime_unbdd hp hμ hnotsum,
    hae_fin] with ω hinit ⟨hnn, hpos⟩ hunb hfin
  exact ⟨joinedCtrwPath_isCadlag hpos hunb,
    altLimitCtrwPath_isCadlag hinit hnn hpos hunb hfin,
    tendsto_skorokhodSpace_joinedCtrwPath hinit hnn hpos hunb hfin⟩

end Papers.arxiv_2511_11076
