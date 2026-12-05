module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs
public import Papers.lipics_ccc_2025_33.Prelims
public import Papers.lipics_ccc_2025_33.SetIntersectionTree

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set Intersection Lower Bounds (`lipics-ccc-2025-33`, §3.2–§3.3)

- **Theorem 16** (`theorem_16_dist1_lower_bound`, `theorem_16_dist1_rand_lower_bound`):
  any deterministic or public-coin randomized `NIHProtocol` achieving accuracy `> 0.1` under
  `hardnessDist1` requires communication depth `> 0.0001 * N ^ (∑ i, α i - sup' α) / k`.
- **Lemma 19** (`lemma_19_dist3_to_dist2`): Chernoff reduction from `hardnessDist3` to
  `hardnessDist2`, losing at most `2 k exp (- N ^ (1 - sup' α) / (3 k^2)) < 0.01` accuracy.
- **Lemma 20** (`lemma_20_dist2_to_dist1`): reduction from `hardnessDist2` to `hardnessDist1`
  via duplicate-count Markov bound and permutation symmetrization, losing at most `0.05` accuracy.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators ENNReal

/-! ### 1. Public-Coin Vector Accuracy and Theorem 16 (§3.2) -/

/-- Public-coin randomized accuracy `Acc_Π(D)` on vector inputs (`§2`). -/
noncomputable def randSetInterVecAcc {k N : ℕ} {M : Fin k → ℕ}
    (μ : PMF (NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N)))
    (D : PMF (∀ i : Fin k, Fin (M i) → Fin N)) : ℝ :=
  ((D.bind fun x => μ.map fun P => (x, P.run x)).toOuterMeasure
    {xp | setInterRel (fun i => vecToFinset (xp.1 i)) xp.2}).toReal

private lemma hardnessDist1_apply_toReal {k N : ℕ} [NeZero N] (M : Fin k → ℕ)
    (x : ∀ i : Fin k, Fin (M i) → Fin N) :
    (hardnessDist1 M x).toReal = (∏ i : Fin k, (N : ℝ) ^ M i)⁻¹ := by
  rw [hardnessDist1_eq, Cslib.Probability.PMF.pi_apply]
  have hcoord : ∀ i : Fin k,
      ((Cslib.Probability.PMF.uniformOfFinset (Finset.univ : Finset (Fin (M i) → Fin N))
        Finset.univ_nonempty) (x i)).toReal = ((N : ℝ) ^ M i)⁻¹ := by
    intro i
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    split_ifs with h
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]
    · exact absurd (Finset.mem_univ (x i)) h
  rw [ENNReal.toReal_prod, Finset.prod_congr rfl fun i _ => hcoord i, ← Finset.prod_inv_distrib]

/-- **Theorem 16** (deterministic, `paper.md`, line 301): under `SetInterParams k N α`, any
deterministic protocol achieving accuracy `> 0.1` on `hardnessDist1 (dist1Len k N α)` has
depth `> 0.0001 * N ^ (∑ i, α i - sup' α) / k`. -/
theorem theorem_16_dist1_lower_bound {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (P : NIHProtocol (fun i => Fin (dist1Len k N α i) → Fin N) (Fin N))
    (hacc : 0.1 < setInterVecAcc P (hardnessDist1 (dist1Len k N α))) :
    0.0001 * (N : ℝ) ^
      (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / k <
      (P.depth : ℝ) := by
  classical
  by_contra hdepth_le
  push Not at hdepth_le
  have hk1 : 1 ≤ k := by have := hp.hk; omega
  let M := dist1Len k N α
  let hγ := (dsGamma_lt_one hk1 hp.hN).le
  let L := dsSetInterTree (dsGamma k N) hγ P
  let R0 : StructuredRectangle k N M (dsGamma k N) := rootStructuredRectangle M hγ
  have hprod_pos : (0 : ℝ) < ∏ i : Fin k, (N : ℝ) ^ M i :=
    Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (by have := hp.hN; omega)) _
  have hacc_eq : setInterVecAcc P (hardnessDist1 M) =
      (#(Finset.univ.filter fun x : ∀ i, Fin (M i) → Fin N =>
        setInterRel (fun i => vecToFinset (x i)) (P.run x)) : ℝ) /
      (∏ i : Fin k, (N : ℝ) ^ M i) := by
    rw [setInterVecAcc_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [hardnessDist1_apply_toReal]
    have hfilt_eq : Finset.univ.filter (fun x : ∀ i, Fin (M i) → Fin N =>
        x ∈ ({x | setInterRel (fun i => vecToFinset (x i)) (P.run x)})) =
        Finset.univ.filter (fun x : ∀ i, Fin (M i) → Fin N =>
          setInterRel (fun i => vecToFinset (x i)) (P.run x)) := rfl
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt_eq, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  have hsum_pi := dsSetInterTreeAux_sum_piFinset (dsGamma k N)
    (fun x : ∀ i, Fin (M i) → Fin N =>
      if setInterRel (fun i => vecToFinset (x i)) (P.run x) then (1 : ℝ) else 0) P R0
  have hpiR0 : Fintype.piFinset R0.sets = Finset.univ := by
    ext x; simp [R0]
  have hroot_sum : (∑ x ∈ Fintype.piFinset R0.sets,
      if setInterRel (fun i => vecToFinset (x i)) (P.run x) then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun x : ∀ i, Fin (M i) → Fin N =>
        setInterRel (fun i => vecToFinset (x i)) (P.run x)) : ℝ) := by
    rw [hpiR0, Finset.sum_boole]
  have hleaf_le : ∀ r ∈ L,
      (∑ x ∈ Fintype.piFinset r.sets,
        if setInterRel (fun i => vecToFinset (x i)) (P.run x) then (1 : ℝ) else 0) ≤
      (if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0) +
        0.05 * (∏ i, #(r.sets i) : ℝ) := by
    intro r hr
    by_cases hbad : r.IsBad
    · rw [ite_eq_left_iff.mpr fun h => absurd hbad h]
      have h1 : (∑ x ∈ Fintype.piFinset r.sets,
          if setInterRel (fun i => vecToFinset (x i)) (P.run x) then (1 : ℝ) else 0) ≤
          ∑ _x ∈ Fintype.piFinset r.sets, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Nat.cast_prod] at h1
      exact h1.trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)))
    · rw [ite_eq_right_iff.mpr fun h => absurd h hbad, zero_add]
      have hgood : r.IsGood := (StructuredRectangle.isGood_iff_forall_not r).mpr fun a => by
        by_contra h; push Not at h; exact hbad ((StructuredRectangle.isBad_iff r).mpr ⟨a, h⟩)
      have hr' : r ∈ dsSetInterTreeAux (dsGamma k N) P R0 := by rwa [← dsSetInterTree_eq]
      obtain ⟨_, _, _, z, hz⟩ := dsSetInterTreeAux_spec (dsGamma k N) P R0 r hr'
      have hcongr : (∑ x ∈ Fintype.piFinset r.sets,
          if setInterRel (fun i => vecToFinset (x i)) (P.run x) then (1 : ℝ) else 0) =
          (#((Fintype.piFinset r.sets).filter fun x =>
            setInterRel (fun i => vecToFinset (x i)) z) : ℝ) := by
        rw [Finset.sum_boole]
        have hfilt : (Fintype.piFinset r.sets).filter
            (fun x => setInterRel (fun i => vecToFinset (x i)) (P.run x)) =
            (Fintype.piFinset r.sets).filter
            (fun x => setInterRel (fun i => vecToFinset (x i)) z) := by
          ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset]
          exact and_congr_right fun hx => by rw [hz x hx]
        rw [hfilt]
      rw [hcongr]
      have h18 := lemma_18_good_rect_acc_le hp r hgood z
      have hr_pos : (0 : ℝ) < ∏ i : Fin k, (#(r.sets i) : ℝ) :=
        Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (r.sets_nonempty i))
      exact (div_le_iff₀ hr_pos).mp h18
  have hlist_le : ∀ Lsub : List (StructuredRectangle k N M (dsGamma k N)),
      (∀ r ∈ Lsub, r ∈ L) →
      (Lsub.map fun r => ∑ x ∈ Fintype.piFinset r.sets,
        if setInterRel (fun i => vecToFinset (x i)) (P.run x) then (1 : ℝ) else 0).sum ≤
      (Lsub.map fun r => if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0).sum +
        0.05 * (Lsub.map fun r => (∏ i, #(r.sets i) : ℝ)).sum := by
    intro Lsub hsub; induction Lsub with
    | nil => simp
    | cons r Lsub ih =>
        simp only [List.map_cons, List.sum_cons]
        have hr := hleaf_le r (hsub r (by simp))
        have hih := ih fun s hs => hsub s (by simp [hs])
        linarith
  have hsum_card : (L.map fun r => (∏ i, #(r.sets i) : ℝ)).sum = ∏ i : Fin k, (N : ℝ) ^ M i := by
    have hnat : (L.map fun r => ∏ i, #(r.sets i)).sum = ∏ i, #(R0.sets i) := by
      dsimp only [L]; rw [dsSetInterTree_eq]; exact dsSetInterTreeAux_sum_card (dsGamma k N) P R0
    have hcast : ∀ Lsub : List (StructuredRectangle k N M (dsGamma k N)),
        (Lsub.map fun r => (∏ i, #(r.sets i) : ℝ)).sum =
          ((Lsub.map fun r => ∏ i, #(r.sets i)).sum : ℝ) := by
      intro Lsub; induction Lsub with | nil => simp | cons r Lsub ih => simp [List.map_cons, ih]
    rw [hcast, hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [R0, Fintype.card_fin]
  have hL17 := lemma_17_bad_rect_prob_le hp P hdepth_le
  have htotal : (#(Finset.univ.filter fun x : ∀ i, Fin (M i) → Fin N =>
      setInterRel (fun i => vecToFinset (x i)) (P.run x)) : ℝ) ≤
      (L.map fun r => if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0).sum +
        0.05 * (∏ i : Fin k, (N : ℝ) ^ M i) := by
    rw [← hroot_sum, ← hsum_pi]
    have hL_eq : L = dsSetInterTreeAux (dsGamma k N) P R0 := dsSetInterTree_eq (dsGamma k N) hγ P
    rw [← hL_eq, ← hsum_card]
    exact hlist_le L fun _ h => h
  have hdiv : setInterVecAcc P (hardnessDist1 M) ≤ 0.1 := by
    rw [hacc_eq, div_le_iff₀ hprod_pos]
    have h17' := (div_le_iff₀ hprod_pos).mp hL17
    linarith
  linarith

/-- **Theorem 16** (public-coin randomized, `paper.md`, line 301): under `SetInterParams k N α`,
if a public-coin randomized protocol `μ` achieves `randSetInterVecAcc μ (hardnessDist1 M) > 0.1`,
then some protocol `P ∈ μ.support` has depth `> 0.0001 * N ^ (∑ i, α i - sup' α) / k`. -/
theorem theorem_16_dist1_rand_lower_bound {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (μ : PMF (NIHProtocol (fun i => Fin (dist1Len k N α i) → Fin N) (Fin N)))
    (hacc : 0.1 < randSetInterVecAcc μ (hardnessDist1 (dist1Len k N α))) :
    ∃ P ∈ μ.support, 0.0001 * (N : ℝ) ^
      (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / k <
      (P.depth : ℝ) := by
  by_contra hnot
  push Not at hnot
  let D : PMF (∀ i, Fin (dist1Len k N α i) → Fin N) := hardnessDist1 (dist1Len k N α)
  let E : Set ((∀ i, Fin (dist1Len k N α i) → Fin N) × Fin N) :=
    {xp | setInterRel (fun i => vecToFinset (xp.1 i)) xp.2}
  have hmeas_eq : (D.bind fun x => μ.map fun P => (x, P.run x)).toOuterMeasure E =
      ∑' P, μ P * D.toOuterMeasure {x | setInterRel (fun i => vecToFinset (x i)) (P.run x)} := by
    rw [PMF.toOuterMeasure_apply]
    have h1 : ∀ xp, E.indicator (D.bind fun x => μ.map fun P => (x, P.run x)) xp =
        ∑' P, μ P * ∑' x, D x *
          if (x, P.run x) ∈ E ∧ (x, P.run x) = xp then (1 : ℝ≥0∞) else 0 := by
      intro xp
      by_cases hxp : xp ∈ E
      · rw [Set.indicator_of_mem hxp, PMF.bind_apply]
        simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun P => ?_
        refine tsum_congr fun x => ?_
        by_cases heq : (x, P.run x) = xp
        · subst heq; simp [hxp, mul_comm]
        · have hne : xp ≠ (x, P.run x) := Ne.symm heq
          simp [hne, heq]
      · rw [Set.indicator_of_notMem hxp]
        symm; rw [tsum_eq_zero_iff]; intro P
        rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro x
        rw [mul_eq_zero]; right; split_ifs with h
        · exact absurd (h.2 ▸ h.1) hxp
        · rfl
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun P => ?_
    rw [ENNReal.tsum_mul_left]; congr 1
    rw [tsum_comm, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_mul_left]
    have hmem : x ∈ {x | setInterRel (fun i => vecToFinset (x i)) (P.run x)} ↔ (x, P.run x) ∈ E :=
      Iff.rfl
    by_cases hxE : (x, P.run x) ∈ E
    · rw [Set.indicator_of_mem (hmem.mpr hxE)]
      have hsum : (∑' xp, if (x, P.run x) ∈ E ∧ (x, P.run x) = xp then (1 : ℝ≥0∞) else 0) =
          1 := by
        rw [tsum_eq_single (x, P.run x)]
        · simp [hxE]
        · intro xp hne; simp [Ne.symm hne]
      rw [hsum, mul_one]
    · rw [Set.indicator_of_notMem (fun h => hxE (hmem.mp h))]
      have hsum : (∑' xp, if (x, P.run x) ∈ E ∧ (x, P.run x) = xp then (1 : ℝ≥0∞) else 0) =
          0 := by
        rw [tsum_eq_zero_iff]; intro xp; split_ifs with h
        · exact absurd h.1 hxE
        · rfl
      rw [hsum, mul_zero]
  have hP_le : ∀ P,
    μ P * D.toOuterMeasure {x | setInterRel (fun i => vecToFinset (x i)) (P.run x)} ≤
      μ P * ENNReal.ofReal 0.1 := by
    intro P
    by_cases hP : P ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ μ P)
      have h16 : setInterVecAcc P D ≤ 0.1 := by
        by_contra hgt; push Not at hgt
        exact absurd (theorem_16_dist1_lower_bound hp P hgt) (not_lt.mpr (hnot P hP))
      rw [setInterVecAcc_eq] at h16
      exact (ENNReal.le_ofReal_iff_toReal_le
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by norm_num)).mpr h16
    · have h0 : μ P = 0 := (PMF.apply_eq_zero_iff μ P).mpr hP
      simp [h0]
  have hbound_enn : (D.bind fun x => μ.map fun P => (x, P.run x)).toOuterMeasure E ≤
      ENNReal.ofReal 0.1 := by
    rw [hmeas_eq]
    calc ∑' P, μ P * D.toOuterMeasure {x | setInterRel (fun i => vecToFinset (x i)) (P.run x)}
        ≤ ∑' P, μ P * ENNReal.ofReal 0.1 := tsum_le_tsum hP_le
      _ = (∑' P, μ P) * ENNReal.ofReal 0.1 := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal 0.1 := by rw [μ.tsum_coe, one_mul]
  have hbound : randSetInterVecAcc μ D ≤ 0.1 := by
    change ((D.bind fun x => μ.map fun P => (x, P.run x)).toOuterMeasure E).toReal ≤ 0.1
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hbound_enn
  linarith

/-! ### 2. Lemma 19: Reduction from `hardnessDist3` to `hardnessDist2` (§3.3) -/

private noncomputable def bernoulliSetPMF (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Finset (Fin N)) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin N => boolBernoulliPMF p hp0 hp1)).map fun f =>
    Finset.univ.filter (fun a => f a = true)

private lemma bernoulliSetPMF_card_tail {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (α : ℝ)
    (hα0 : 0 ≤ α) :
    ((bernoulliSetPMF N ((N : ℝ) ^ (-α)) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN)
        (neg_nonpos.mpr hα0))).toOuterMeasure
        {S : Finset (Fin N) |
          (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) ≤ |(S.card : ℝ) - (N : ℝ) ^ (1 - α)|}).toReal ≤
      2 * Real.exp (-(N : ℝ) ^ (1 - α) / (3 * (k : ℝ) ^ 2)) := by
  set p := (N : ℝ) ^ (-α)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (neg_nonpos.mpr hα0)
  let b := boolBernoulliPMF p hp0 hp1
  let score : Fin N → Bool → ℝ := fun _ v => if v then 1 else 0
  have hscore : ∀ i v, v ∈ b.support → score i v ∈ Set.Icc 0 1 := by
    intro _ v _; cases v <;> simp [score]
  have hmean : ∑ i : Fin N, ∑ v : Bool, (b v).toReal * score i v = (N : ℝ) ^ (1 - α) := by
    have hbtrue : (b true).toReal = p := by
      dsimp only [b]; rw [boolBernoulliPMF_apply, ite_eq_left_iff.mpr fun h => absurd rfl h,
        ENNReal.toReal_ofReal hp0]
    simp only [score, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      add_zero, hbtrue, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-α) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 - α) := by rw [← Real.rpow_add hNpos, sub_eq_add_neg]
  have hδ0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hδ1 : (1 / (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (by positivity)
  have hcher := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul (fun _ : Fin N => b) score hscore
    hδ0 hδ1
  rw [hmean] at hcher
  have heq_prob :
      (bernoulliSetPMF N p hp0 hp1).toOuterMeasure
        {S : Finset (Fin N) | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) ≤
          |(S.card : ℝ) - (N : ℝ) ^ (1 - α)|} =
      (Cslib.Probability.PMF.pi (fun _ : Fin N => b)).toOuterMeasure
        {f : Fin N → Bool | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) ≤
          |∑ i : Fin N, score i (f i) - (N : ℝ) ^ (1 - α)|} := by
    rw [bernoulliSetPMF, PMF.toOuterMeasure_map_apply]
    congr 1; ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, score, Finset.sum_boole]
  rw [heq_prob]
  exact hcher.trans_eq (by congr 2; ring)

private lemma bernoulliSetPMF_apply_eq {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin N)) :
    (bernoulliSetPMF N p hp0 hp1 S).toReal = p ^ S.card * (1 - p) ^ (N - S.card) := by
  let fS : Fin N → Bool := fun a => decide (a ∈ S)
  rw [bernoulliSetPMF, PMF.map_apply]
  have huniq : ∀ f : Fin N → Bool, (Finset.univ.filter (fun a => f a = true) = S) ↔ f = fS := by
    intro f; constructor
    · intro hf; ext a; simp only [fS, ← hf, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    · intro hf; subst hf; ext a; simp [fS]
  rw [tsum_eq_single fS]
  · have hfS : S = Finset.univ.filter (fun a => fS a = true) := ((huniq fS).mpr rfl).symm
    refine (congrArg ENNReal.toReal
      (a₂ := Cslib.Probability.PMF.pi (fun _ : Fin N => boolBernoulliPMF p hp0 hp1) fS)
      ?_).trans ?_
    · convert ite_eq_left_iff.mpr fun h => absurd hfS h
    · rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hterm : ∀ a : Fin N, ((boolBernoulliPMF p hp0 hp1) (fS a)).toReal =
          if a ∈ S then p else 1 - p := by
        intro a; dsimp only [fS]; rw [boolBernoulliPMF_apply]
        by_cases ha : a ∈ S <;> simp [ha, hp0, sub_nonneg.mpr hp1]
      simp_rw [hterm, Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      congr 2
      have hnot : (Finset.univ.filter fun a : Fin N => ¬ a ∈ S) = Finset.univ \ S := by
        ext a; simp
      rw [hnot, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
  · intro f hf
    have hne : S ≠ Finset.univ.filter (fun a => f a = true) := fun h => hf ((huniq f).mp h.symm)
    convert ite_eq_right_iff.mpr fun h => absurd h hne

private lemma sum_ite_mem_card_eq {N : ℕ} (m : ℕ) (f : Finset (Fin N) → ℝ) :
    (∑ a : Finset (Fin N),
      @ite ℝ (a ∈ ({Si : Finset (Fin N) | Si.card = m}))
        (Classical.propDecidable _) (f a) 0) =
      ∑ Si ∈ Finset.univ.filter (fun Si : Finset (Fin N) => Si.card = m), f Si := by
  have h1 : (∑ a : Finset (Fin N),
      @ite ℝ (a ∈ ({Si : Finset (Fin N) | Si.card = m}))
        (Classical.propDecidable _) (f a) 0) =
      ∑ a : Finset (Fin N), if a.card = m then f a else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a.card = m <;> simp [h]
  rw [h1, ← Finset.sum_filter]

/-- **Lemma 19** (`paper.md`, line 468): Chernoff reduction from `hardnessDist3` (`D₃`) to
`hardnessDist2` (`D₂`), losing at most `2 k * exp (- N ^ (1 - sup α) / (3 k^2))`. -/
theorem lemma_19_dist3_to_dist2 {k N : ℕ} {α : Fin k → ℝ} (hp : SetInterParams k N α)
    (P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)) {ε : ℝ}
    (hacc : ε ≤ setInterAcc P (hardnessDist3 α (by have := hp.hN; omega)
      (fun i => (hp.hα_pos i).le))) :
    ∃ (s : Fin k → ℕ)
      (hs : ∀ i, (Finset.univ.filter (fun S : Finset (Fin N) => S.card = s i)).Nonempty),
      (∀ i, (1 - 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤ (s i : ℝ) ∧
        (s i : ℝ) ≤ (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i)) ∧
      ε - 2 * (k : ℝ) * Real.exp (-(N : ℝ) ^ (1 - Finset.univ.sup'
        ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / (3 * (k : ℝ) ^ 2)) ≤
        setInterAcc P (hardnessDist2 s hs) := by
  classical
  have hkpos : 0 < k := setInterParams_k_pos hp
  have hN1 : 1 ≤ N := by have := hp.hN; omega
  have hα0 : ∀ i, 0 ≤ α i := fun i => (hp.hα_pos i).le
  set supα := Finset.univ.sup' ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ α
  let goodCard (i : Fin k) (m : ℕ) : Prop :=
    (1 - 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i)
  have hgoodCard_iff : ∀ i m, goodCard i m ↔
      |((m : ℝ) - (N : ℝ) ^ (1 - α i))| ≤ (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) := by
    intro i m; rw [abs_sub_le_iff]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hex_s0 : ∀ i : Fin k, ∃ m ≤ N, goodCard i m := by
    intro i
    refine ⟨Nat.floor ((N : ℝ) ^ (1 - α i)), ?_, ?_⟩
    · have hle : (N : ℝ) ^ (1 - α i) ≤ N := by
        calc (N : ℝ) ^ (1 - α i) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1)
                (by linarith [hα0 i])
          _ = N := Real.rpow_one _
      exact_mod_cast (Nat.floor_le (by positivity)).trans hle
    · have hfl := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (1 - α i))
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 - α i))
      have hgap : (1 : ℝ) ≤ (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) := by
        have hk_le : (k : ℝ) ≤ (N : ℝ) ^ (1 - α i) := by
          have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hkpos
          have h3 := setInterParams_rpow_one_sub_ge hp i
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
        rw [one_div_mul_eq_div]; exact (one_le_div (by exact_mod_cast hkpos)).mpr hk_le
      constructor <;> linarith
  have hslice_ne : ∀ m : ℕ, m ≤ N →
      (Finset.univ.filter (fun S : Finset (Fin N) => S.card = m)).Nonempty := by
    intro m hm
    obtain ⟨S, -, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa [Finset.card_univ, Fintype.card_fin] using hm)
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc⟩⟩
  let err := 2 * (k : ℝ) * Real.exp (-(N : ℝ) ^ (1 - supα) / (3 * (k : ℝ) ^ 2))
  let μi := fun i : Fin k => bernoulliSetPMF N ((N : ℝ) ^ (-α i)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN1)
      (neg_nonpos.mpr (hα0 i)))
  have hdist3_eq : hardnessDist3 α hN1 hα0 = Cslib.Probability.PMF.pi μi :=
    hardnessDist3_eq α hN1 hα0
  let G : Set (∀ _ : Fin k, Finset (Fin N)) := {S | ∀ i, goodCard i (S i).card}
  have hbad_prob : ((hardnessDist3 α hN1 hα0).toOuterMeasure Gᶜ).toReal ≤ err := by
    have hcov : Gᶜ ⊆ ⋃ i : Fin k, {S : ∀ _ : Fin k, Finset (Fin N) |
        (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤ |((S i).card : ℝ) - (N : ℝ) ^ (1 - α i)|} := by
      intro S hS; simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_forall,
        Set.mem_iUnion] at hS ⊢
      obtain ⟨i, hi⟩ := hS; refine ⟨i, ?_⟩
      by_contra hlt; push Not at hlt; exact hi ((hgoodCard_iff i (S i).card).mpr hlt.le)
    have hunion := (MeasureTheory.measure_mono (μ :=
      (hardnessDist3 α hN1 hα0).toOuterMeasure) hcov).trans
      (MeasureTheory.measure_iUnion_le _)
    have hreal : ((hardnessDist3 α hN1 hα0).toOuterMeasure Gᶜ).toReal ≤
        ∑ i : Fin k, ((hardnessDist3 α hN1 hα0).toOuterMeasure
          {S | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤
            |((S i).card : ℝ) - (N : ℝ) ^ (1 - α i)|}).toReal := by
      have hne_top : ∀ i : Fin k, (hardnessDist3 α hN1 hα0).toOuterMeasure
          {S | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤
            |((S i).card : ℝ) - (N : ℝ) ^ (1 - α i)|} ≠ ⊤ :=
        fun _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (hunion.trans_eq (by
          rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hne_top i)).symm))
    refine hreal.trans ?_
    have hterm : ∀ i : Fin k,
        ((hardnessDist3 α hN1 hα0).toOuterMeasure
          {S | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤
            |((S i).card : ℝ) - (N : ℝ) ^ (1 - α i)|}).toReal ≤
        2 * Real.exp (-(N : ℝ) ^ (1 - supα) / (3 * (k : ℝ) ^ 2)) := by
      intro i
      have hmap : (hardnessDist3 α hN1 hα0).toOuterMeasure
          {S | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤ |((S i).card : ℝ) - (N : ℝ) ^ (1 - α i)|} =
          ((hardnessDist3 α hN1 hα0).map fun S => S i).toOuterMeasure
            {Si : Finset (Fin N) | (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤
              |(Si.card : ℝ) - (N : ℝ) ^ (1 - α i)|} := by
        rw [PMF.toOuterMeasure_map_apply]; rfl
      rw [hmap, hdist3_eq, Cslib.Probability.PMF.pi_map_eval]
      refine (bernoulliSetPMF_card_tail (Nat.one_le_of_lt hkpos) hN1 (α i)
        (hα0 i)).trans ?_
      have hle_exp : (N : ℝ) ^ (1 - supα) ≤ (N : ℝ) ^ (1 - α i) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1)
          (sub_le_sub_left (Finset.le_sup' α (Finset.mem_univ i)) 1)
      gcongr
    calc ∑ i : Fin k, _ ≤
      ∑ _i : Fin k, (2 * Real.exp (-(N : ℝ) ^ (1 - supα) / (3 * (k : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = err := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp [err]; ring
  by_cases hε_small : ε - err ≤ 0
  · refine ⟨fun i => (hex_s0 i).choose, fun i => hslice_ne _ (hex_s0 i).choose_spec.1,
      fun i => (hex_s0 i).choose_spec.2, hε_small.trans ?_⟩
    rw [setInterAcc_eq]; exact ENNReal.toReal_nonneg
  · push Not at hε_small
    have haccG : ε - err ≤ ∑ S : ∀ _ : Fin k, Finset (Fin N),
        (if ∀ i, goodCard i (S i).card then ((Cslib.Probability.PMF.pi μi) S).toReal else 0) *
          (if setInterRel S (P.run S) then (1 : ℝ) else 0) := by
      have hsplit : setInterAcc P (hardnessDist3 α hN1 hα0) ≤
          (∑ S, (if ∀ i,
            goodCard i (S i).card then ((Cslib.Probability.PMF.pi μi) S).toReal else 0) *
            (if setInterRel S (P.run S) then (1 : ℝ) else 0)) +
          ((hardnessDist3 α hN1 hα0).toOuterMeasure Gᶜ).toReal := by
        rw [setInterAcc_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← hdist3_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hG : ∀ i, goodCard i (S i).card <;> by_cases hS : setInterRel S (P.run S) <;>
          simp [G, hG, hS, ENNReal.toReal_nonneg]
      linarith
    let allS : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.range (N + 1))
    have hpart_all : (Finset.univ : Finset (∀ _ : Fin k, Finset (Fin N))) =
        allS.biUnion fun s => Fintype.piFinset (fun i => Finset.univ.filter fun Si => Si.card =
          s i) := by
      ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Fintype.mem_piFinset,
        Finset.mem_filter, true_and, true_iff]
      refine ⟨fun i => (S i).card, ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,
        fun _ => rfl⟩⟩
      have := Finset.card_le_univ (S i); rw [Fintype.card_fin] at this; omega
    have hdisj_all : Set.PairwiseDisjoint (↑allS : Set (Fin k → ℕ))
        (fun s => Fintype.piFinset (fun i => Finset.univ.filter fun Si : Finset (Fin N) => Si.card =
          s i)) := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
      apply hne; ext i
      have ha := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp h1) i)).2
      have hb := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp h2) i)).2
      exact ha.symm.trans hb
    let w (s : Fin k → ℕ) : ℝ := ∏ i : Fin k, ((μi i).toOuterMeasure {Si | Si.card = s i}).toReal
    have hw_nonneg : ∀ s, 0 ≤ w s := fun s => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hfiber_sum : ∀ (s : Fin k → ℕ) (hs : s ∈ allS),
        (∑ S ∈ Fintype.piFinset (fun i => Finset.univ.filter fun Si : Finset (Fin N) => Si.card =
          s i),
          ((Cslib.Probability.PMF.pi μi) S).toReal *
            (if setInterRel S (P.run S) then (1 : ℝ) else 0)) =
        w s * setInterAcc P (hardnessDist2 s (fun i => hslice_ne (s i)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs) i))))) := by
      intro s hs
      have hs_le : ∀ i, s i ≤ N := fun i => Nat.lt_succ_iff.mp
        (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs) i))
      let hs_pf := fun i => hslice_ne (s i) (hs_le i)
      let slice (i : Fin k) := Finset.univ.filter (fun Si : Finset (Fin N) => Si.card = s i)
      have hslice_prob : ∀ i, ((μi i).toOuterMeasure {Si | Si.card = s i}).toReal =
          ((slice i).card : ℝ) * (((N : ℝ) ^ (-α i)) ^ (s i) * (1 - (N : ℝ) ^ (-α i)) ^ (N -
            s i)) := by
        intro i; rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine (sum_ite_mem_card_eq (s i) fun a => (μi i a).toReal).trans ?_
        have hm : ∀ Si ∈ slice i, (μi i Si).toReal =
            ((N : ℝ) ^ (-α i)) ^ (s i) * (1 - (N : ℝ) ^ (-α i)) ^ (N - s i) := by
          intro Si hSi; dsimp only [μi]; rw [bernoulliSetPMF_apply_eq, (Finset.mem_filter.mp hSi).2]
        rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
      have hacc2 : setInterAcc P (hardnessDist2 s hs_pf) =
          ∑ S ∈ Fintype.piFinset slice,
            (∏ i : Fin k, ((slice i).card : ℝ)⁻¹) *
              (if setInterRel S (P.run S) then (1 : ℝ) else 0) := by
        rw [setInterAcc_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have hsupp : ∀ S : ∀ _ : Fin k, Finset (Fin N), S ∉ Fintype.piFinset slice →
            ((hardnessDist2 s hs_pf) S).toReal = 0 := by
          intro S hS; rw [hardnessDist2_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          obtain ⟨i, hi⟩ : ∃ i, S i ∉ slice i := by
            by_contra h; push Not at h; exact hS (Fintype.mem_piFinset.mpr h)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by
            rw [Cslib.Probability.PMF.uniformOfFinset_apply]
            split_ifs with hmem
            · exact absurd hmem hi
            · simp)
        rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset slice)) (fun S _ hS => by
          by_cases hr : setInterRel S (P.run S) <;> simp [hsupp S hS, hr])]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hmass : ((hardnessDist2 s hs_pf) S).toReal = ∏ i : Fin k, ((slice i).card : ℝ)⁻¹ := by
          rw [hardnessDist2_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hi : S i ∈ slice i := (Fintype.mem_piFinset.mp hS) i
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          split_ifs with hmem
          · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · exact absurd hi hmem
        by_cases hr : setInterRel S (P.run S) <;> simp [hmass, hr]
      rw [hacc2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← mul_assoc]; congr 1
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hcard_ne : ∀ i, ((slice i).card : ℝ) ≠ 0 :=
        fun i => (Nat.cast_pos.mpr (Finset.card_pos.mpr (hs_pf i))).ne'
      calc ∏ i : Fin k, (μi i (S i)).toReal
          = ∏ i : Fin k, (((N : ℝ) ^ (-α i)) ^ (s i) * (1 - (N : ℝ) ^ (-α i)) ^ (N - s i)) :=
            Finset.prod_congr rfl fun i _ => by
              dsimp only [μi]; rw [bernoulliSetPMF_apply_eq,
                (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hS) i)).2]
        _ = (∏ i : Fin k, ((slice i).card : ℝ) *
              (((N : ℝ) ^ (-α i)) ^ (s i) * (1 - (N : ℝ) ^ (-α i)) ^ (N - s i))) *
              ∏ i : Fin k, ((slice i).card : ℝ)⁻¹ := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
            field_simp [hcard_ne i]
        _ = w s * ∏ i : Fin k, ((slice i).card : ℝ)⁻¹ := by
            congr 1; exact Finset.prod_congr rfl fun i _ => (hslice_prob i).symm
    have hw_sum_le : ∑ s ∈ allS, w s ≤ 1 := by
      have h1 : ∑ s ∈ allS, w s =
          ∑ s ∈ allS, ∑ S ∈ Fintype.piFinset (fun i =>
              Finset.univ.filter fun Si : Finset (Fin N) => Si.card = s i),
            ((Cslib.Probability.PMF.pi μi) S).toReal := by
        refine Finset.sum_congr rfl fun s _ => ?_
        let slice (i : Fin k) := Finset.univ.filter (fun Si : Finset (Fin N) => Si.card = s i)
        have hmass : ∀ S ∈ Fintype.piFinset slice,
            ((Cslib.Probability.PMF.pi μi) S).toReal =
            ∏ i : Fin k, (((N : ℝ) ^ (-α i)) ^ (s i) * (1 - (N : ℝ) ^ (-α i)) ^ (N - s i)) := by
          intro S hS; rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl fun i _ => by
            dsimp only [μi]; rw [bernoulliSetPMF_apply_eq,
              (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hS) i)).2]
        rw [Finset.sum_congr rfl hmass, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul,
          Nat.cast_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine (sum_ite_mem_card_eq (s i) fun a => (μi i a).toReal).trans ?_
        have hm : ∀ Si ∈ slice i, (μi i Si).toReal =
            ((N : ℝ) ^ (-α i)) ^ (s i) * (1 - (N : ℝ) ^ (-α i)) ^ (N - s i) := by
          intro Si hSi; dsimp only [μi]; rw [bernoulliSetPMF_apply_eq, (Finset.mem_filter.mp hSi).2]
        rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
      rw [h1, ← Finset.sum_biUnion hdisj_all, ← hpart_all, Cslib.Probability.PMF.sum_toReal]
    have hG_eq : (∑ S : ∀ _ : Fin k, Finset (Fin N),
        (if ∀ i, goodCard i (S i).card then ((Cslib.Probability.PMF.pi μi) S).toReal else 0) *
          (if setInterRel S (P.run S) then (1 : ℝ) else 0)) =
        ∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)),
          ∑ S ∈ Fintype.piFinset (fun i => Finset.univ.filter fun Si : Finset (Fin N) => Si.card =
            s i),
            ((Cslib.Probability.PMF.pi μi) S).toReal *
              (if setInterRel S (P.run S) then (1 : ℝ) else 0) := by
      conv_lhs =>
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun _ _ h => absurd (Finset.mem_univ _) h)]
      rw [hpart_all, Finset.sum_biUnion hdisj_all, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : ∀ i, goodCard i (s i)
      · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSgood : ∀ i, goodCard i (S i).card := fun i => by
          rw [(Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hS) i)).2]; exact hs i
        rw [ite_eq_left_iff.mpr fun h => absurd hSgood h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hs, Finset.sum_eq_zero]
        intro S hS
        have hSnot : ¬ ∀ i, goodCard i (S i).card := fun h => hs fun i => by
          rw [← (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hS) i)).2]; exact h i
        simp [hSnot]
    rw [hG_eq] at haccG
    by_contra hno; push Not at hno
    have hlt_all : ∀ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)),
        (∑ S ∈ Fintype.piFinset (fun i => Finset.univ.filter fun Si : Finset (Fin N) => Si.card =
          s i),
          ((Cslib.Probability.PMF.pi μi) S).toReal *
            (if setInterRel S (P.run S) then (1 : ℝ) else 0)) ≤ w s * (ε - err) := by
      intro s hs
      have hs_mem := (Finset.mem_filter.mp hs).1
      have hs_good := (Finset.mem_filter.mp hs).2
      have hs_le : ∀ i, s i ≤ N := fun i => Nat.lt_succ_iff.mp
        (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs_mem) i))
      rw [hfiber_sum s hs_mem]
      exact mul_le_mul_of_nonneg_left (hno s (fun i => hslice_ne (s i) (hs_le i)) hs_good).le
        (hw_nonneg s)
    have hsum_ub : (∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)),
        ∑ S ∈ Fintype.piFinset (fun i => Finset.univ.filter fun Si : Finset (Fin N) => Si.card =
          s i),
          ((Cslib.Probability.PMF.pi μi) S).toReal *
            (if setInterRel S (P.run S) then (1 : ℝ) else 0)) ≤ (∑ s ∈ allS, w s) * (ε - err) := by
      calc _ ≤ ∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)), w s * (ε - err) :=
            Finset.sum_le_sum hlt_all
        _ = (∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)), w s) * (ε - err) := by
            rw [Finset.sum_mul]
        _ ≤ (∑ s ∈ allS, w s) * (ε - err) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => hw_nonneg _) hε_small.le
    have hsum_pos : 0 < ∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)), w s := by
      by_contra h0; push Not at h0
      have hle0 : ∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)), w s = 0 :=
        le_antisymm h0 (Finset.sum_nonneg fun _ _ => hw_nonneg _)
      have hzero : (∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)),
          w s * (ε - err)) = 0 := by rw [← Finset.sum_mul, hle0, zero_mul]
      linarith [Finset.sum_le_sum hlt_all]
    have hstrict : ∃ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)), 0 < w s := by
      by_contra h; push Not at h
      have h0 : ∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)), w s = 0 :=
        Finset.sum_eq_zero fun s hs => le_antisymm (h s hs) (hw_nonneg s)
      linarith
    obtain ⟨s, hs, hws⟩ := hstrict
    have hs_mem := (Finset.mem_filter.mp hs).1
    have hs_good := (Finset.mem_filter.mp hs).2
    have hs_le : ∀ i, s i ≤ N := fun i => Nat.lt_succ_iff.mp
      (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs_mem) i))
    have hlt1 : (∑ s ∈ allS.filter (fun s => ∀ i, goodCard i (s i)),
        ∑ S ∈ Fintype.piFinset (fun i => Finset.univ.filter fun Si : Finset (Fin N) => Si.card =
          s i),
          ((Cslib.Probability.PMF.pi μi) S).toReal *
            (if setInterRel S (P.run S) then (1 : ℝ) else 0)) < (∑ s ∈ allS, w s) * (ε - err) := by
      have hlt_s := mul_lt_mul_of_pos_left (hno s (fun i => hslice_ne (s i) (hs_le i)) hs_good) hws
      rw [← hfiber_sum s hs_mem] at hlt_s
      have h1 := Finset.sum_lt_sum hlt_all ⟨s, hs, hlt_s⟩
      rw [← Finset.sum_mul] at h1
      exact h1.trans_le (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => hw_nonneg _) hε_small.le)
    have hle1 : (∑ s ∈ allS, w s) * (ε - err) ≤ ε - err := by
      nlinarith
    linarith [hsum_ub]

lemma lemma_19_err_lt {k N : ℕ} {α : Fin k → ℝ} (hp : SetInterParams k N α) :
    2 * (k : ℝ) * Real.exp (-(N : ℝ) ^ (1 - Finset.univ.sup'
      ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / (3 * (k : ℝ) ^ 2)) < 0.01 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.hk
  have h1 : (N : ℝ) ^ (1 - Finset.univ.sup'
      ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / (3 * (k : ℝ) ^ 2) ≥ 300 * k := by
    have h3 := setInterParams_rpow_one_sub_alphaSup_ge hp
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith
  have hexp : Real.exp (-(N : ℝ) ^ (1 - Finset.univ.sup'
      ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / (3 * (k : ℝ) ^ 2)) ≤
      Real.exp (-300 * (k : ℝ)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hexp2 : Real.exp (-300 * (k : ℝ)) ≤ 1 / (100 * (k : ℝ)) ^ 3 := by
    have h1 : 100 * (k : ℝ) ≤ Real.exp (100 * (k : ℝ)) := by
      linarith [Real.add_one_le_exp (100 * (k : ℝ))]
    have hcube : (100 * (k : ℝ)) ^ 3 ≤ (Real.exp (100 * (k : ℝ))) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hexp_3 : Real.exp (300 * (k : ℝ)) = (Real.exp (100 * (k : ℝ))) ^ 3 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [show (-300 * (k : ℝ)) = -(300 * k) by ring, Real.exp_neg, one_div, hexp_3]
    exact inv_anti₀ (by positivity) hcube
  have hk_bd : 2 * (k : ℝ) / (100 * (k : ℝ)) ^ 3 < 0.01 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  calc 2 * (k : ℝ) * Real.exp _ ≤ 2 * (k : ℝ) * (1 / (100 * (k : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (hexp.trans hexp2) (by positivity)
    _ = 2 * (k : ℝ) / (100 * (k : ℝ)) ^ 3 := by ring
    _ < 0.01 := hk_bd

/-! ### 3. Lemma 20: Reduction from `hardnessDist2` to `hardnessDist1` (§3.3) -/

private noncomputable def pickByPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ)
    (S : Finset (Fin N)) : Finset (Fin N) :=
  (((S.image σ).sort (· ≤ ·)).take m).toFinset.image σ.symm

private lemma pickByPerm_subset {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ)
    (S : Finset (Fin N)) : pickByPerm σ m S ⊆ S := by
  intro a ha
  rw [pickByPerm, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [List.mem_toFinset] at hb
  have hb' := (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hb)
  obtain ⟨a', ha', ha'b⟩ := Finset.mem_image.mp hb'
  rwa [← ha'b, Equiv.symm_apply_apply]

private lemma pickByPerm_card {N : ℕ} (σ : Equiv.Perm (Fin N)) {m : ℕ}
    {S : Finset (Fin N)} (hm : m ≤ S.card) : (pickByPerm σ m S).card = m := by
  rw [pickByPerm, Finset.card_image_of_injective _ σ.symm.injective]
  have hnd : (((S.image σ).sort (· ≤ ·)).take m).Nodup :=
    (Finset.sort_nodup (S.image σ) (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort,
    Finset.card_image_of_injective _ σ.injective, min_eq_left hm]

private lemma pickByPerm_equivariant {N : ℕ} (σ π : Equiv.Perm (Fin N)) (m : ℕ)
    (S : Finset (Fin N)) :
    pickByPerm (σ * π⁻¹) m (S.image π) = (pickByPerm σ m S).image π := by
  have himg : (S.image π).image (σ * π⁻¹) = S.image σ := by
    ext b; simp
  have hsymm : ∀ b : Fin N, (σ * π⁻¹).symm b = π (σ.symm b) := by
    intro b; rfl
  rw [pickByPerm, himg, pickByPerm, Finset.image_image]
  exact Finset.image_congr fun b _ => hsymm b

private lemma exists_perm_image_eq {N : ℕ} {Y₁ Y₂ : Finset (Fin N)} (hcard : Y₁.card = Y₂.card) :
    ∃ π : Equiv.Perm (Fin N), Y₁.image π = Y₂ := by
  classical
  have hc1 : Fintype.card Y₁ = Fintype.card Y₂ := by simp [hcard]
  have hc2 : Fintype.card (Finset.univ \ Y₁ : Finset (Fin N)) =
      Fintype.card (Finset.univ \ Y₂ : Finset (Fin N)) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let e1 : Y₁ ≃ Y₂ := Fintype.equivOfCardEq hc1
  let e2 : (Finset.univ \ Y₁ : Finset (Fin N)) ≃ (Finset.univ \ Y₂ : Finset (Fin N)) :=
    Fintype.equivOfCardEq hc2
  let f : Fin N → Fin N := fun a =>
    if ha : a ∈ Y₁ then (e1 ⟨a, ha⟩).1
    else (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).1
  let g : Fin N → Fin N := fun b =>
    if hb : b ∈ Y₂ then (e1.symm ⟨b, hb⟩).1
    else (e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩).1
  have hfg : Function.LeftInverse g f := by
    intro a; dsimp only [f, g]
    by_cases ha : a ∈ Y₁
    · have h1 : (e1 ⟨a, ha⟩).1 ∈ Y₂ := (e1 ⟨a, ha⟩).2
      simp only [ha, h1, ↓reduceDIte]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨a, ha⟩)
    · have hnot : (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).1 ∉ Y₂ :=
        (Finset.mem_sdiff.mp (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).2).2
      simp only [ha, hnot, ↓reduceDIte]
      exact congrArg Subtype.val (e2.symm_apply_apply ⟨a, _⟩)
  have hgf : Function.RightInverse g f := by
    intro b; dsimp only [f, g]
    by_cases hb : b ∈ Y₂
    · have h1 : (e1.symm ⟨b, hb⟩).1 ∈ Y₁ := (e1.symm ⟨b, hb⟩).2
      simp only [hb, h1, ↓reduceDIte]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨b, hb⟩)
    · have hnot : (e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩).1 ∉ Y₁ :=
        (Finset.mem_sdiff.mp (e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩).2).2
      simp only [hb, hnot, ↓reduceDIte]
      exact congrArg Subtype.val (e2.apply_symm_apply ⟨b, _⟩)
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  ext b; simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩; dsimp only [f]; simp only [ha, ↓reduceDIte]; exact (e1 ⟨a, ha⟩).2
  · intro hb; refine ⟨(e1.symm ⟨b, hb⟩).1, (e1.symm ⟨b, hb⟩).2, ?_⟩
    dsimp only [f]; simp only [(e1.symm ⟨b, hb⟩).2, ↓reduceDIte]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨b, hb⟩)

private lemma card_add_collisions_ge {m N : ℕ} (x : Fin m → Fin N) :
    m ≤ (vecToFinset x).card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ x p.1 = x p.2).card := by
  classical
  let jMin (a : Fin N) (ha : a ∈ vecToFinset x) : Fin m :=
    (Finset.univ.filter fun j => x j = a).min' (by
      obtain ⟨j, _, rfl⟩ :=
        Finset.mem_image.mp ha; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have hjMin_eq : ∀ a ha, x (jMin a ha) = a := fun a ha =>
    (Finset.mem_filter.mp ((Finset.univ.filter fun j : Fin m => x j = a).min'_mem _)).2
  have hjMin_le : ∀ a ha j, x j = a → jMin a ha ≤ j := fun a ha j hj => by
    dsimp only [jMin]
    exact Finset.min'_le (Finset.univ.filter fun j : Fin m => x j = a) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  let firsts : Finset (Fin m) := (vecToFinset x).attach.image fun ⟨a, ha⟩ => jMin a ha
  let nonfirsts : Finset (Fin m) := Finset.univ.filter fun j => j ∉ firsts
  have hpart : m ≤ firsts.card + nonfirsts.card := by
    have hunion : firsts ∪ nonfirsts = Finset.univ := by
      ext j; simp [nonfirsts]; tauto
    calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ = (Finset.univ : Finset (Fin m)).card := Finset.card_univ.symm
      _ = (firsts ∪ nonfirsts).card := by rw [hunion]
      _ ≤ firsts.card + nonfirsts.card := Finset.card_union_le _ _
  have hfirsts : firsts.card ≤ (vecToFinset x).card := by
    calc firsts.card ≤ (vecToFinset x).attach.card := Finset.card_image_le
      _ = (vecToFinset x).card := Finset.card_attach
  let coll := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ x p.1 = x p.2
  have hnonfirsts : nonfirsts.card ≤ coll.card := by
    refine Finset.card_le_card_of_injOn
      (fun j => (jMin (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j)), j))
      (fun j hj => ?_) (fun j₁ _ j₂ _ h => congrArg Prod.snd h)
    have hxj : x j ∈ vecToFinset x := Finset.mem_image_of_mem x (Finset.mem_univ j)
    have hj_not : j ∉ firsts := (Finset.mem_filter.mp hj).2
    have hne : jMin (x j) hxj ≠ j := fun h => hj_not (Finset.mem_image.mpr
      ⟨⟨x j, hxj⟩, Finset.mem_attach _ _, h⟩)
    have hle := hjMin_le (x j) hxj j rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle hne, hjMin_eq (x j) hxj⟩
  change nonfirsts.card ≤ ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    p.1 < p.2 ∧ x p.1 = x p.2).card at hnonfirsts
  omega

private lemma card_bad_vec_le {k N m s : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    {α : ℝ} (hm_ge : (1 + 2 / (k : ℝ)) * (N : ℝ) ^ (1 - α) ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α))
    (hs_le : (s : ℝ) ≤ (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α)) :
    ((Finset.univ.filter fun x : Fin m → Fin N => (vecToFinset x).card < s).card : ℝ) /
      ((N : ℝ) ^ m) ≤ 2.02 * (k : ℝ) * (N : ℝ) ^ (-α) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  let bad := (Finset.univ : Finset (Fin m → Fin N)).filter fun x => (vecToFinset x).card < s
  let coll (x : Fin m → Fin N) :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ x p.1 = x p.2).card
  have hgap : (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) ≤ (m : ℝ) - (s : ℝ) := by
    have hdiff : (1 + 2 / (k : ℝ)) * (N : ℝ) ^ (1 - α) - (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) =
        (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) := by ring
    linarith
  have hm_pos : 0 < m := by
    have h0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
    exact Nat.cast_pos.mp h0
  have hbad_coll : ∀ x ∈ bad, (1 / (k : ℝ)) * (N : ℝ) ^ (1 - α) ≤ (coll x : ℝ) := by
    intro x hx
    have hlt : (vecToFinset x).card < s := (Finset.mem_filter.mp hx).2
    have hge : m ≤ (vecToFinset x).card + coll x := card_add_collisions_ge x
    have hle_m : (m : ℝ) - (s : ℝ) ≤ (coll x : ℝ) := by
      have : (m : ℝ) ≤ (s : ℝ) + (coll x : ℝ) := by exact_mod_cast (by omega : m ≤ s + coll x)
      linarith
    exact hgap.trans hle_m
  have hsum_bad : (bad.card : ℝ) * ((1 / (k : ℝ)) * (N : ℝ) ^ (1 - α)) ≤
      ∑ x : Fin m → Fin N, (coll x : ℝ) := by
    calc (bad.card : ℝ) * ((1 / (k : ℝ)) * (N : ℝ) ^ (1 - α))
        = ∑ _x ∈ bad, ((1 / (k : ℝ)) * (N : ℝ) ^ (1 - α)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, (coll x : ℝ) := Finset.sum_le_sum fun x hx => hbad_coll x hx
      _ ≤ ∑ x : Fin m → Fin N, (coll x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _
  have hsum_coll : ∑ x : Fin m → Fin N, (coll x : ℝ) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((Finset.univ.filter fun x : Fin m → Fin N => x p.1 = x p.2).card : ℝ) := by
    have hpt : ∀ p : Fin m × Fin m,
        (∑ x : Fin m → Fin N, ((if p.1 < p.2 ∧ x p.1 = x p.2 then 1 else 0 : ℕ) : ℝ)) =
        if p.1 < p.2 then
          ((Finset.univ.filter fun x : Fin m → Fin N => x p.1 = x p.2).card : ℝ)
        else 0 := by
      intro p; by_cases hp : p.1 < p.2
      · simp [hp, Finset.sum_boole]
      · simp [hp]
    calc ∑ x : Fin m → Fin N, (coll x : ℝ)
        = ∑ p : Fin m × Fin m, ∑ x : Fin m → Fin N,
            ((if p.1 < p.2 ∧ x p.1 = x p.2 then 1 else 0 : ℕ) : ℝ) := by
          simp only [coll, Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_comm
      _ = ∑ p : Fin m × Fin m, if p.1 < p.2 then
            ((Finset.univ.filter fun x : Fin m → Fin N => x p.1 = x p.2).card : ℝ) else 0 :=
          Finset.sum_congr rfl fun p _ => hpt p
      _ = _ := (Finset.sum_filter _ _).symm
  have hpair_card : ∀ p : Fin m × Fin m, p.1 < p.2 →
      (Finset.univ.filter fun x : Fin m → Fin N => x p.1 = x p.2).card = N ^ (m - 1) := by
    intro p hlt
    have hne : p.1 ≠ p.2 := hlt.ne
    let e : {x : Fin m → Fin N // x p.1 = x p.2} ≃ ({j : Fin m // j ≠ p.2} → Fin N) :=
      { toFun := fun x j => x.1 j.1
        invFun := fun y => ⟨fun j => if h : j = p.2 then y ⟨p.1, hne⟩ else y ⟨j, h⟩, by
          dsimp only
          split_ifs <;> first
            | exact absurd ‹p.1 = p.2› hne
            | exact absurd rfl ‹¬p.2 = p.2›
            | rfl⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun j => by
          by_cases hj : j = p.2 <;> simp [hj, hx])
        right_inv := fun y => funext fun ⟨j, hj⟩ => by simp [hj] }
    rw [← Fintype.card_subtype (fun x : Fin m → Fin N => x p.1 = x p.2),
      Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_unique]
  have hpairs_le : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).card * 2 ≤
    m ^ 2 := by
    let ltSet := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2
    let gtSet := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.2 < p.1
    have hdisj : Disjoint ltSet gtSet := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact absurd ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2) (lt_irrefl _)
    have hgt : gtSet.card = ltSet.card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq => ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hq).2⟩,
          Prod.ext rfl rfl⟩)
    calc ltSet.card * 2 = ltSet.card + gtSet.card := by rw [hgt]; ring
      _ = (ltSet ∪ gtSet).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_le_univ _
      _ = m ^ 2 := by simp [Fintype.card_prod, sq]
  have hsum_ub : ∑ x : Fin m → Fin N, (coll x : ℝ) ≤ (m : ℝ) ^ 2 / 2 * (N : ℝ) ^ (m - 1) := by
    rw [hsum_coll]
    have h1 : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((Finset.univ.filter fun x : Fin m → Fin N => x p.1 = x p.2).card : ℝ) =
        (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card : ℝ) *
          (N : ℝ) ^ (m - 1) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [hpair_card p (Finset.mem_filter.mp hp).2,
        Nat.cast_pow],
        Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card : ℝ) ≤
        (m : ℝ) ^ 2 / 2 := by
      rw [le_div_iff₀ zero_lt_two]; exact_mod_cast hpairs_le
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hNm : (N : ℝ) ^ m = (N : ℝ) * (N : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_add, pow_one, mul_comm]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc_le : (1 + 2.01 / (k : ℝ)) ≤ 2.005 := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤
      2.01) (by norm_num : (0 : ℝ) < 2) hk2]
  have hm_sq : (m : ℝ) ^ 2 ≤ (2.005 * (N : ℝ) ^ (1 - α)) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (hm_le.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))) 2
  have hN_split : (N : ℝ) ^ (1 - α) = (N : ℝ) * (N : ℝ) ^ (-α) := by
    rw [show (1 - α : ℝ) = 1 + -α by ring, Real.rpow_add hNpos, Real.rpow_one]
  calc (bad.card : ℝ) / (N : ℝ) ^ m
      ≤ ((m : ℝ) ^ 2 / 2 * (N : ℝ) ^ (m - 1)) /
          (((N : ℝ) ^ m) * ((1 / (k : ℝ)) * (N : ℝ) ^ (1 - α))) := by
        rw [div_le_div_iff₀ (pow_pos hNpos m) (by positivity)]
        calc (bad.card : ℝ) * ((N : ℝ) ^ m * (1 / (k : ℝ) * (N : ℝ) ^ (1 - α)))
            = (N : ℝ) ^ m * ((bad.card : ℝ) * (1 / (k : ℝ) * (N : ℝ) ^ (1 - α))) := by ring
          _ ≤ (N : ℝ) ^ m * ((m : ℝ) ^ 2 / 2 * (N : ℝ) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_left (hsum_bad.trans hsum_ub) (by positivity)
          _ = (m : ℝ) ^ 2 / 2 * (N : ℝ) ^ (m - 1) * (N : ℝ) ^ m := by ring
    _ = (m : ℝ) ^ 2 / (2 * (N : ℝ)) * (k : ℝ) / (N : ℝ) ^ (1 - α) := by
        rw [hNm]; field_simp [hNpos.ne', hkpos.ne', (Real.rpow_pos_of_pos hNpos (1 - α)).ne']
    _ ≤ (2.005 * (N : ℝ) ^ (1 - α)) ^ 2 / (2 * (N : ℝ)) * (k : ℝ) / (N : ℝ) ^ (1 - α) := by
        gcongr
    _ = (2.005 ^ 2 / 2) * (k : ℝ) * (N : ℝ) ^ (-α) := by
        rw [hN_split]; field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (-α)).ne']
    _ ≤ 2.02 * (k : ℝ) * (N : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

/-- **Lemma 20** (`paper.md`, line 492): reduction from `hardnessDist2` (`D₂`) to
`hardnessDist1` (`D₁`) via duplicate-count Markov bound and permutation symmetrization, losing
at most `0.05` accuracy while preserving protocol depth. -/
theorem lemma_20_dist2_to_dist1 {k N : ℕ} [NeZero N] {α : Fin k → ℝ} (hp : SetInterParams k N α)
    (s : Fin k → ℕ)
    (hs : ∀ i, (Finset.univ.filter (fun S : Finset (Fin N) => S.card = s i)).Nonempty)
    (hs_ub : ∀ i, (s i : ℝ) ≤ (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (1 - α i))
    (P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)) :
    ∃ P' : NIHProtocol (fun i => Fin (dist1Len k N α i) → Fin N) (Fin N),
      P'.depth ≤ P.depth ∧
      setInterAcc P (hardnessDist2 s hs) - 0.05 ≤
        setInterVecAcc P' (hardnessDist1 (dist1Len k N α)) := by
  classical
  set M := dist1Len k N α
  let P_σ (σ : ∀ _ : Fin k, Equiv.Perm (Fin N)) :
      NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N) :=
    P.comap (fun i xi => pickByPerm (σ i) (s i) (vecToFinset xi))
  have hdepth_σ : ∀ σ, (P_σ σ).depth = P.depth := fun σ => NIHProtocol.depth_comap _ P
  let goodX (i : Fin k) : Finset (Fin (M i) → Fin N) :=
    Finset.univ.filter fun xi => s i ≤ (vecToFinset xi).card
  let slice (i : Fin k) : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun Y => Y.card = s i
  let cnt (i : Fin k) (Y : Finset (Fin N)) : ℕ :=
    ((goodX i ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin N)))).filter
      fun p => pickByPerm p.2 (s i) (vecToFinset p.1) = Y).card
  have hcnt_const : ∀ i, ∀ Y₁ ∈ slice i, ∀ Y₂ ∈ slice i, cnt i Y₁ = cnt i Y₂ := by
    intro i Y₁ hY₁ Y₂ hY₂
    obtain ⟨π, hπ⟩ := exists_perm_image_eq
      ((Finset.mem_filter.mp hY₁).2.trans (Finset.mem_filter.mp hY₂).2.symm)
    refine Finset.card_bij (fun p _ => (π ∘ p.1, p.2 * π⁻¹)) (fun p hp_mem => ?_)
      (fun p₁ _ p₂ _ h => ?_) (fun q hq_mem => ?_)
    · rw [Finset.mem_filter, Finset.mem_product] at hp_mem ⊢
      have hvec : vecToFinset (π ∘ p.1) = (vecToFinset p.1).image π := by
        ext b; simp [vecToFinset_eq, Function.comp]
      have hcard_eq : (vecToFinset (π ∘ p.1)).card = (vecToFinset p.1).card := by
        rw [hvec, Finset.card_image_of_injective _ π.injective]
      refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcard_eq ▸ (Finset.mem_filter.mp hp_mem.1.1).2⟩,
        Finset.mem_univ _⟩, ?_⟩
      rw [hvec, pickByPerm_equivariant, hp_mem.2, hπ]
    · exact Prod.ext (funext fun j => π.injective (congrFun (congrArg Prod.fst h) j))
        (mul_right_cancel (congrArg Prod.snd h))
    · have hvec : vecToFinset (π.symm ∘ q.1) = (vecToFinset q.1).image π.symm := by
        ext b; simp [vecToFinset_eq, Function.comp]
      have hcard_eq : (vecToFinset (π.symm ∘ q.1)).card = (vecToFinset q.1).card := by
        rw [hvec, Finset.card_image_of_injective _ π.symm.injective]
      rw [Finset.mem_filter, Finset.mem_product] at hq_mem
      refine ⟨(π.symm ∘ q.1, q.2 * π),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcard_eq ▸ (Finset.mem_filter.mp hq_mem.1.1).2⟩, Finset.mem_univ _⟩, ?_⟩,
        Prod.ext (funext fun j => by simp) (by simp)⟩
      have h1 : pickByPerm (q.2 * π) (s i) (vecToFinset (π.symm ∘ q.1)) =
          (pickByPerm q.2 (s i) (vecToFinset q.1)).image π.symm := by
        have hq := pickByPerm_equivariant (q.2 * π) π (s i) (vecToFinset (π.symm ∘ q.1))
        simp only [mul_inv_cancel_right] at hq
        have himg : (vecToFinset (π.symm ∘ q.1)).image π = vecToFinset q.1 := by
          rw [hvec, Finset.image_image]; ext a; simp
        rw [himg] at hq
        have h2 := congrArg (·.image π.symm) hq
        rw [Finset.image_image] at h2
        simpa using h2.symm
      rw [h1, hq_mem.2, ← hπ, Finset.image_image]; ext a; simp
  have hcnt_sum : ∀ i, ∑ Y ∈ slice i, cnt i Y =
      (goodX i).card * Fintype.card (Equiv.Perm (Fin N)) := by
    intro i
    have hbij : goodX i ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin N))) =
        (slice i).biUnion fun Y => (goodX i ×ˢ Finset.univ).filter
          fun p => pickByPerm p.2 (s i) (vecToFinset p.1) = Y := by
      ext p; simp only [Finset.mem_product, Finset.mem_biUnion, Finset.mem_filter, slice,
        Finset.mem_univ, and_true, true_and]
      constructor
      · intro hp_mem
        exact ⟨pickByPerm p.2 (s i) (vecToFinset p.1),
          pickByPerm_card p.2 (Finset.mem_filter.mp hp_mem).2, hp_mem, rfl⟩
      · rintro ⟨Y, _, hp_mem, _⟩; exact hp_mem
    have hdisj : Set.PairwiseDisjoint (↑(slice i) : Set (Finset (Fin N)))
        (fun Y => (goodX i ×ˢ Finset.univ).filter
          fun p => pickByPerm p.2 (s i) (vecToFinset p.1) = Y) := by
      intro Y₁ _ Y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_p : (goodX i ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin N)))).card =
        (goodX i).card * Fintype.card (Equiv.Perm (Fin N)) := by
      rw [Finset.card_product, Finset.card_univ]
    rw [← hcard_p, hbij, Finset.card_biUnion hdisj]
  have hcnt_val : ∀ i, ∀ Y ∈ slice i,
      (cnt i Y : ℝ) = ((goodX i).card : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) /
        ((slice i).card : ℝ) := by
    intro i Y hY
    have hsum := hcnt_sum i
    have hconst := Finset.sum_congr rfl fun Y' hY' => hcnt_const i Y' hY' Y hY
    rw [Finset.sum_const, nsmul_eq_mul] at hconst
    have heq : ((slice i).card : ℝ) * (cnt i Y : ℝ) =
        ((goodX i).card : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
      exact_mod_cast hconst.symm.trans hsum
    have hpos : (0 : ℝ) < (slice i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hs i))
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  have hbad_le : 1 - (∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) ≤ 0.05 := by
    have hcoord : ∀ i : Fin k,
        1 - ((goodX i).card : ℝ) / ((N : ℝ) ^ M i) ≤ 2.02 * (k : ℝ) * (N : ℝ) ^ (-α i) := by
      intro i
      have hm_ge : (1 + 2 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) ≤ (M i : ℝ) := Nat.le_ceil _
      have hm_le := setInterParams_dist1Len_le hp i
      have hc := card_bad_vec_le hp.hk hp.hN hm_ge hm_le (hs_ub i)
      have hpart : (Finset.univ.filter fun xi : Fin (M i) →
        Fin N => (vecToFinset xi).card < s i).card +
          (goodX i).card = N ^ M i := by
        have h1 : (Finset.univ.filter fun xi : Fin (M i) → Fin N => (vecToFinset xi).card < s i) ∪
            goodX i = Finset.univ := by
          ext xi; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, goodX]
          exact ⟨fun _ => trivial, fun _ => lt_or_ge _ _⟩
        have hd : Disjoint (Finset.univ.filter fun xi : Fin (M i) →
          Fin N => (vecToFinset xi).card < s i)
            (goodX i) := by
          rw [Finset.disjoint_left]; intro xi h1 h2
          exact absurd (Finset.mem_filter.mp h1).2 (not_lt.mpr (Finset.mem_filter.mp h2).2)
        rw [← Finset.card_union_of_disjoint hd, h1, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      have hNm_pos : (0 : ℝ) < (N : ℝ) ^ M i :=
        pow_pos (Nat.cast_pos.mpr (by have := hp.hN; omega)) (M i)
      have heq : 1 - ((goodX i).card : ℝ) / ((N : ℝ) ^ M i) =
          ((Finset.univ.filter fun xi : Fin (M i) →
            Fin N => (vecToFinset xi).card < s i).card : ℝ) /
            ((N : ℝ) ^ M i) := by
        have hpart_r : ((Finset.univ.filter fun xi : Fin (M i) → Fin N =>
            (vecToFinset xi).card < s i).card : ℝ) + ((goodX i).card : ℝ) = (N : ℝ) ^ M i := by
          exact_mod_cast hpart
        field_simp [hNm_pos.ne']; linarith
      rwa [heq]
    have hprod_ge : ∀ (T : Finset (Fin k)) (p : Fin k → ℝ),
        (∀ i ∈ T, p i ∈ Set.Icc 0 1) →
        (1 - (∑ i ∈ T, (1 - p i)) ≤ ∏ i ∈ T, p i) ∧ (0 ≤ ∏ i ∈ T, p i ∧ ∏ i ∈ T, p i ≤ 1) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
          intro p hp_mem
          rw [Finset.sum_insert hi, Finset.prod_insert hi]
          obtain ⟨h1, hT0, hT1⟩ := ih p fun j hj => hp_mem j (Finset.mem_insert_of_mem hj)
          have hpi := hp_mem i (Finset.mem_insert_self i T)
          refine ⟨?_, mul_nonneg hpi.1 hT0,
            (mul_le_mul_of_nonneg_right hpi.2 hT0).trans (by linarith)⟩
          nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (sub_nonneg.mpr hT1)]
    have hprob_mem : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ((goodX i).card : ℝ) / ((N : ℝ) ^ M i) ∈ Set.Icc 0 1 := by
      intro i _; constructor
      · positivity
      · rw [div_le_one (pow_pos (Nat.cast_pos.mpr (by have := hp.hN; omega)) (M i))]
        have hc : (goodX i).card ≤ N ^ M i := by
          simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (goodX i)
        exact_mod_cast hc
    obtain ⟨h1, _, _⟩ :=
      hprod_ge Finset.univ (fun i => ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) hprob_mem
    have h2 : ∑ i : Fin k, (1 - ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) ≤ 0.05 := by
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by have := hp.hN; omega)
      have hsum_bd : ∑ i : Fin k, (2.02 * (k : ℝ) * (N : ℝ) ^ (-α i)) ≤ 0.05 := by
        let infα := Finset.univ.inf' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α
        have hterm : ∀ i : Fin k, 2.02 * (k : ℝ) * (N : ℝ) ^ (-α i) ≤
          2.02 * (k : ℝ) * (N : ℝ) ^ (-infα) :=
          fun i => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
            (neg_le_neg (Finset.inf'_le α (Finset.mem_univ i)))) (by positivity)
        calc ∑ i : Fin k, 2.02 * (k : ℝ) * (N : ℝ) ^ (-α i)
            ≤ ∑ _i : Fin k, 2.02 * (k : ℝ) * (N : ℝ) ^ (-infα) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = 2.02 * ((k : ℝ) ^ 2 * (N : ℝ) ^ (-infα)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ 2.02 * (1 / 100) :=
            mul_le_mul_of_nonneg_left (setInterParams_k_sq_mul_rpow_le hp) (by positivity)
          _ ≤ 0.05 := by norm_num
      exact (Finset.sum_le_sum fun i _ => hcoord i).trans hsum_bd
    linarith
  have havg_ge : (∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
      setInterVecAcc (P_σ σ) (hardnessDist1 M)) /
      (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) ≥
      setInterAcc P (hardnessDist2 s hs) - 0.05 := by
    have hacc_σ : ∀ σ, setInterVecAcc (P_σ σ) (hardnessDist1 M) ≥
        (∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹) *
          ∑ x ∈ Fintype.piFinset goodX,
            if setInterRel (fun i => pickByPerm (σ i) (s i) (vecToFinset (x i)))
              (P.run fun i => pickByPerm (σ i) (s i) (vecToFinset (x i))) then (1 : ℝ) else 0 := by
      intro σ
      rw [setInterVecAcc_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp_rw [hardnessDist1_apply_toReal, ← Finset.prod_inv_distrib]
      have hL : (∑ x : ∀ i, Fin (M i) → Fin N,
          if x ∈ ({x : ∀ i, Fin (M i) → Fin N |
              setInterRel (fun i => vecToFinset (x i)) ((P_σ σ).run x)}) then
            ∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹ else 0) =
          ∑ _x ∈ Finset.univ.filter (fun x : ∀ i, Fin (M i) → Fin N =>
              setInterRel (fun i => vecToFinset (x i)) ((P_σ σ).run x)),
            ∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹ := by
        rw [← Finset.sum_filter]; rfl
      rw [hL, Finset.mul_sum]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hsub : (Fintype.piFinset goodX).filter (fun x =>
          setInterRel (fun i => pickByPerm (σ i) (s i) (vecToFinset (x i)))
            (P.run fun i => pickByPerm (σ i) (s i) (vecToFinset (x i)))) ⊆
          Finset.univ.filter (fun x => setInterRel (fun i => vecToFinset (x i)) ((P_σ σ).run x))
            := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [NIHProtocol.run_comap]
        exact fun i => pickByPerm_subset (σ i) (s i) (vecToFinset (x i)) (hx.2 i)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hperm_card : (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) =
        ∏ _i : Fin k, (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
      simp [Fintype.card_pi]
    have hswap : (∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
        ∑ x ∈ Fintype.piFinset goodX,
          if setInterRel (fun i => pickByPerm (σ i) (s i) (vecToFinset (x i)))
            (P.run fun i => pickByPerm (σ i) (s i) (vecToFinset (x i))) then (1 : ℝ) else 0) =
        ∑ Y ∈ Fintype.piFinset slice,
          (∏ i : Fin k, (cnt i (Y i) : ℝ)) *
            (if setInterRel Y (P.run Y) then (1 : ℝ) else 0) := by
      have hsum_prod :
          (∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N), ∑ x ∈ Fintype.piFinset goodX,
            if setInterRel (fun i => pickByPerm (σ i) (s i) (vecToFinset (x i)))
              (P.run fun i => pickByPerm (σ i) (s i) (vecToFinset (x i))) then (1 : ℝ) else 0) =
          ∑ p ∈ (Finset.univ : Finset (∀ _ : Fin k, Equiv.Perm (Fin N))) ×ˢ Fintype.piFinset goodX,
            if setInterRel (fun i => pickByPerm (p.1 i) (s i) (vecToFinset (p.2 i)))
              (P.run fun i => pickByPerm (p.1 i) (s i)
                (vecToFinset (p.2 i))) then (1 : ℝ) else 0 := by
        rw [Finset.sum_product]
      rw [hsum_prod]
      have hmem_slice : ∀ p ∈ (Finset.univ : Finset (∀ _ : Fin k, Equiv.Perm (Fin N))) ×ˢ
          Fintype.piFinset goodX,
          (fun i => pickByPerm (p.1 i) (s i) (vecToFinset (p.2 i))) ∈ Fintype.piFinset slice := by
        intro p hp_mem
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp_mem
        exact Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, pickByPerm_card (p.1 i) (Finset.mem_filter.mp (hp_mem.2 i)).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmem_slice]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hcongr : ∀ p ∈ ((Finset.univ : Finset (∀ _ : Fin k, Equiv.Perm (Fin N))) ×ˢ
            Fintype.piFinset goodX).filter
            (fun p => (fun i => pickByPerm (p.1 i) (s i) (vecToFinset (p.2 i))) = Y),
          (if setInterRel (fun i => pickByPerm (p.1 i) (s i) (vecToFinset (p.2 i)))
            (P.run fun i => pickByPerm (p.1 i) (s i) (vecToFinset (p.2 i))) then (1 : ℝ) else 0) =
          (if setInterRel Y (P.run Y) then (1 : ℝ) else 0) := by
        intro p hp_mem; rw [(Finset.mem_filter.mp hp_mem).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      let fib := ((Finset.univ : Finset (∀ _ : Fin k, Equiv.Perm (Fin N))) ×ˢ
          Fintype.piFinset goodX).filter
          (fun p => (fun i => pickByPerm (p.1 i) (s i) (vecToFinset (p.2 i))) = Y)
      let e : fib ≃ Fintype.piFinset (fun i =>
          (goodX i ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin N)))).filter
            fun q => pickByPerm q.2 (s i) (vecToFinset q.1) = Y i) :=
        { toFun := fun ⟨p, hp⟩ => ⟨fun i => (p.2 i, p.1 i), Fintype.mem_piFinset.mpr fun i => by
            rw [Finset.mem_filter] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨(Fintype.mem_piFinset.mp (Finset.mem_product.mp hp.1).2) i, Finset.mem_univ _⟩,
              congrFun hp.2 i⟩⟩
          invFun := fun ⟨q, hq⟩ => ⟨(fun i => (q i).2, fun i => (q i).1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Fintype.mem_piFinset.mpr fun i =>
                (Finset.mem_product.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).1).1⟩,
              funext fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2⟩⟩
          left_inv := fun ⟨p, _⟩ => rfl
          right_inv := fun ⟨q, _⟩ => rfl }
      have hcard_eq : fib.card =
          (Fintype.piFinset (fun i =>
            (goodX i ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin N)))).filter
              fun q => pickByPerm q.2 (s i) (vecToFinset q.1) = Y i)).card := by
        simpa only [Fintype.card_coe] using Fintype.card_congr e
      rw [hcard_eq, Fintype.card_piFinset, Nat.cast_prod]
    have hacc2_eq : setInterAcc P (hardnessDist2 s hs) =
        ∑ Y ∈ Fintype.piFinset slice, (∏ i : Fin k, ((slice i).card : ℝ)⁻¹) *
          (if setInterRel Y (P.run Y) then (1 : ℝ) else 0) := by
      rw [setInterAcc_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hsupp : ∀ Y : ∀ _ : Fin k, Finset (Fin N), Y ∉ Fintype.piFinset slice →
          ((hardnessDist2 s hs) Y).toReal = 0 := by
        intro Y hY; rw [hardnessDist2_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        obtain ⟨i, hi⟩ : ∃ i, Y i ∉ slice i := by
          by_contra h; push Not at h; exact hY (Fintype.mem_piFinset.mpr h)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          split_ifs with hmem
          · exact absurd hmem hi
          · simp)
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset slice)) (fun Y _ hY => by
        simp [hsupp Y hY])]
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hmass : ((hardnessDist2 s hs) Y).toReal = ∏ i : Fin k, ((slice i).card : ℝ)⁻¹ := by
        rw [hardnessDist2_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ => by
          have hi : Y i ∈ slice i := (Fintype.mem_piFinset.mp hY) i
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          split_ifs with hmem
          · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · exact absurd hi hmem
      by_cases hrel : setInterRel Y (P.run Y) <;> simp [hmass, hrel]
    have hperm_pos : (0 : ℝ) < Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hmid_alg : ∀ A B C D I : ℝ, B ≠ 0 → (A * D) * (C * I) = (D * ((A * B * C) * I)) / B := by
      intro A B C D I hB; field_simp [hB]
    have hperm_ne : (∏ _i : Fin k, (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hmid_eq : (∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) *
          setInterAcc P (hardnessDist2 s hs) =
        ((∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹) *
          ∑ Y ∈ Fintype.piFinset slice, (∏ i : Fin k, (cnt i (Y i) : ℝ)) *
            (if setInterRel Y (P.run Y) then (1 : ℝ) else 0)) /
          (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) := by
      rw [hacc2_eq, Finset.mul_sum, Finset.mul_sum, hperm_card, Finset.sum_div]
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hprod_cnt : (∏ i : Fin k, (cnt i (Y i) : ℝ)) =
          ((∏ i : Fin k, ((goodX i).card : ℝ)) *
            (∏ _i : Fin k, (Fintype.card (Equiv.Perm (Fin N)) : ℝ))) *
            (∏ i : Fin k, ((slice i).card : ℝ)⁻¹) := by
        rw [Finset.prod_congr rfl fun i _ => hcnt_val i (Y i) ((Fintype.mem_piFinset.mp hY) i)]
        simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
      have hgx_eq : (∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) =
          (∏ i : Fin k, ((goodX i).card : ℝ)) * ∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹ := by
        simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
      rw [hprod_cnt, hgx_eq]
      exact hmid_alg _ _ _ _ _ hperm_ne
    calc setInterAcc P (hardnessDist2 s hs) - 0.05
        ≤ setInterAcc P (hardnessDist2 s hs) -
            (1 - ∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) := by linarith
      _ ≤ (∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i)) *
            setInterAcc P (hardnessDist2 s hs) := by
          have h1 : setInterAcc P (hardnessDist2 s hs) ≤ 1 := by
            rw [setInterAcc_eq]
            have hle1 : (hardnessDist2 s hs).toOuterMeasure {S | setInterRel S (P.run S)} ≤
                ENNReal.ofReal 1 := by
              rw [ENNReal.ofReal_one]
              exact Cslib.Probability.PMF.toOuterMeasure_le_one (hardnessDist2 s hs)
                {S | setInterRel S (P.run S)}
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one hle1
          have hprod0 : 0 ≤ ∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i) :=
            Finset.prod_nonneg fun _ _ => by positivity
          have hprod1 : ∏ i : Fin k, ((goodX i).card : ℝ) / ((N : ℝ) ^ M i) ≤ 1 :=
            Finset.prod_le_one₀ (fun i _ => by positivity) (fun i _ => by
              rw [div_le_one (pow_pos (Nat.cast_pos.mpr (by have := hp.hN; omega)) (M i))]
              have hc : (goodX i).card ≤ N ^ M i := by
                simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (goodX i)
              exact_mod_cast hc)
          nlinarith
      _ = ((∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹) *
            ∑ Y ∈ Fintype.piFinset slice, (∏ i : Fin k, (cnt i (Y i) : ℝ)) *
              (if setInterRel Y (P.run Y) then (1 : ℝ) else 0)) /
            (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) := hmid_eq
      _ = ((∏ i : Fin k, ((N : ℝ) ^ M i)⁻¹) *
            ∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
              ∑ x ∈ Fintype.piFinset goodX,
                if setInterRel (fun i => pickByPerm (σ i) (s i) (vecToFinset (x i)))
                  (P.run fun i => pickByPerm (σ i) (s i) (vecToFinset (x i))) then (1 : ℝ) else 0) /
            (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) := by rw [← hswap]
      _ ≤ (∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
            setInterVecAcc (P_σ σ) (hardnessDist1 M)) /
            (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) := by
          rw [Finset.mul_sum]
          exact div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun σ _ => hacc_σ σ) hperm_pos.le
  by_contra hno; push Not at hno
  have hlt : (∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
      setInterVecAcc (P_σ σ) (hardnessDist1 M)) <
      (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) *
        (setInterAcc P (hardnessDist2 s hs) - 0.05) := by
    calc _ < ∑ _σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
            (setInterAcc P (hardnessDist2 s hs) - 0.05) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ =>
            hno (P_σ σ) (hdepth_σ σ).le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hperm_pos : (0 : ℝ) < Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hlt' : (∑ σ : ∀ _ : Fin k, Equiv.Perm (Fin N),
      setInterVecAcc (P_σ σ) (hardnessDist1 M)) /
      (Fintype.card (∀ _ : Fin k, Equiv.Perm (Fin N)) : ℝ) <
      setInterAcc P (hardnessDist2 s hs) - 0.05 :=
    (div_lt_iff₀ hperm_pos).mpr (by linarith)
  linarith

end Papers.lipics_ccc_2025_33
