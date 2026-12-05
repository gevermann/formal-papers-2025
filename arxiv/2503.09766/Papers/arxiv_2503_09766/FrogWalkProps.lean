/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.Defs
public import Papers.arxiv_2503_09766.FireworkSpreaderPos
public import Papers.arxiv_2503_09766.GeomWalkDisp
import Papers.arxiv_2503_09766.GeomFrogBarrier
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Frog Model Walk, Independence, Symmetry, and Coupling Properties

Measurability, i.i.d. site-bundle and displacement properties, reflection symmetry, nearest-neighbor
walk properties, unboundedness, and firework/bi-directional firework couplings for `FM(ℤ, L, η)`
(`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Activation time & measurability**: `frogActivationTime_le_natCast_iff`,
  `natCast_le_frogActivationTime_iff`, `frogActivationTime_eq_natCast_iff`,
  `measurable_frogRightDisp`, `measurable_frogLeftDisp`, `measurable_frogMaxDisp`,
  `measurableSet_frogVisitedAt`, `measurable_frogActivationTime`, `measurableSet_frogSurvives`,
  `measurableSet_frogRootVisits_eq_top`.
- **Site-bundle & displacement i.i.d.**: `frogProcess_iIndepFun_siteBundle`,
  `frogProcess_iIndepFun_LS`, `frogProcess_indep_η_LS`,
  `frogProcess_iIndepFun_{rightDisp,leftDisp,maxDisp}`,
  `frogProcess_indep_η_{rightDisp,leftDisp,maxDisp}`,
  `frogProcess_identDistrib_{rightDisp,leftDisp,maxDisp}`.
- **Symmetry & `\label{eq:d*/2}`**: `isFrogProcess_reflect`,
  `frogProcess_rightDisp_identDistrib_leftDisp`, `frogProcess_leftDisp_tail_eq_rightDisp_tail`,
  `frogProcess_maxDisp_tail_le_two_mul`, `frogProcess_maxDisp_tail_le_two_mul_left`.
- **Walks, unboundedness, couplings**: `nn_walk_mem_Icc_of_le`, `nn_walk_mem_Icc_of_ge`,
  `frogProcess_ae_nn`, `walkLaw_ae_unbounded`, `frogProcess_ae_unbounded`,
  `frogProcess_ae_lt_top_L_of_tendsto_zero`, `walkLaw_all_left_steps_prob`,
  `frogProcess_prob_rightDisp_zero_pos`, `infinite_frogVisited_imp_frogSurvives`,
  `fwPercolates_imp_frogSurvives`, `frogSurvives_imp_bfwPercolates`,
  `frogVisitedAt_interval_of_nn`, `frogSurvives_forall_pos_or_neg_visited`,
  `frogRootVisits_top_of_pos_frequently`, `frogRootVisits_top_of_neg_frequently`.

## Source correspondence

- Section 1 (ll. 124–125): `frogProcess_{iIndepFun,identDistrib}_{rightDisp,maxDisp}`.
- `\ref{prop:bz13}` (ll. 350–366): `fwPercolates_imp_frogSurvives`,
  `frogSurvives_imp_bfwPercolates`, `frogProcess_prob_rightDisp_zero_pos`.
- `\label{eq:d*/2}` (ll. 392–395): `frogProcess_rightDisp_identDistrib_leftDisp`,
  `frogProcess_leftDisp_tail_eq_rightDisp_tail`, `frogProcess_maxDisp_tail_le_two_mul*`.
- `\ref{teo:recor}` (ll. 480–507): `isFrogProcess_reflect`,
  `frogSurvives_forall_pos_or_neg_visited`, `frogRootVisits_top_of_{pos,neg}_frequently`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

private noncomputable abbrev walkKernel : Kernel ℤ ℤ :=
  TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable abbrev walkLaw (z : ℤ) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac z) walkKernel

private theorem measurable_enat_of_le_natCast {α : Type*} [MeasurableSpace α] {f : α → ℕ∞}
    (hge : ∀ k : ℕ, MeasurableSet {a : α | (k : ℕ∞) ≤ f a}) : Measurable f := by
  refine ENat.measurable_iff.mpr fun k ↦ ?_
  rw [show f ⁻¹' {(k : ℕ∞)} = {a | (k : ℕ∞) ≤ f a} \ {a | ((k + 1 : ℕ) : ℕ∞) ≤ f a} by
    ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases f a with
    | top => simp
    | coe n => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega]
  exact (hge k).diff (hge (k + 1))

/-! ### Activation time and measurability -/

/-- `frogActivationTime η L S x ≤ t` iff `x` has been visited by time `t`. -/
theorem frogActivationTime_le_natCast_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {x : ℤ} {t : ℕ} :
    frogActivationTime η L S x ≤ (t : ℕ∞) ↔ x ∈ frogVisitedAt η L S t := by
  refine ⟨fun hle ↦ ?_, frogActivationTime_le_of_mem⟩
  lift frogActivationTime η L S x to ℕ using (hle.trans_lt (ENat.natCast_lt_top t)).ne with s hs
  exact frogVisitedAt_mono η L S (ENat.natCast_le_natCast.mp hle)
    (mem_frogVisitedAt_of_activationTime_eq hs.symm)

/-- `t ≤ frogActivationTime η L S x` iff `x` was not visited at any time `r < t`. -/
theorem natCast_le_frogActivationTime_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {x : ℤ} {t : ℕ} :
    (t : ℕ∞) ≤ frogActivationTime η L S x ↔ ∀ r < t, x ∉ frogVisitedAt η L S r := by
  refine ⟨fun hle r hr hmem ↦ lt_irrefl _ ((frogActivationTime_le_of_mem hmem).trans_lt
    (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hr) hle)), fun hnot ↦ ?_⟩
  rcases eq_or_ne (frogActivationTime η L S x) ⊤ with htop | hne
  · simp [htop]
  · lift frogActivationTime η L S x to ℕ using hne with s hs
    rw [ENat.natCast_le_natCast]; by_contra! hst
    exact hnot s hst (mem_frogVisitedAt_of_activationTime_eq hs.symm)

/-- `frogActivationTime η L S x = t` iff `t` is the first time `x` is visited. -/
theorem frogActivationTime_eq_natCast_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {x : ℤ} {t : ℕ} :
    frogActivationTime η L S x = (t : ℕ∞) ↔
      x ∈ frogVisitedAt η L S t ∧ ∀ r < t, x ∉ frogVisitedAt η L S r := by
  rw [le_antisymm_iff, frogActivationTime_le_natCast_iff, natCast_le_frogActivationTime_iff]

private theorem measurable_frogRightDisp_pair (z : ℤ) :
    Measurable fun q : ℕ∞ × (ℕ → ℤ) ↦ frogRightDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0 := by
  refine measurable_enat_of_le_natCast fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [show {q : ℕ∞ × (ℕ → ℤ) |
          (k : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0} =
        ⋃ n : ℕ, {l : ℕ∞ | (n : ℕ∞) ≤ l} ×ˢ {w : ℕ → ℤ | (k : ℤ) ≤ w n - z} by
      ext ⟨l, w⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      refine ⟨fun hle ↦ ?_, fun ⟨n, hnL, hkn⟩ ↦ ?_⟩
      · by_contra! hall
        have hup : frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z 0 ≤ ((k - 1 : ℕ) : ℕ∞) := by
          rw [frogRightDisp_def]; refine sSup_le ?_; rintro _ ⟨d, ⟨n, hnL, rfl⟩, rfl⟩
          exact ENat.natCast_le_natCast.mpr (Int.toNat_le.mpr (by have := hall n hnL; omega))
        have h1 : k ≤ k - 1 := ENat.natCast_le_natCast.mp (hle.trans hup); omega
      · rw [frogRightDisp_def]
        exact (ENat.natCast_le_natCast.mpr ((Int.le_toNat (by omega)).mpr hkn)).trans
          (le_sSup ⟨(w n - z).toNat, ⟨n, hnL, rfl⟩, rfl⟩)]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.prod ?_
    have hm : Measurable fun w : ℕ → ℤ ↦ w n - z := (measurable_pi_apply n).sub measurable_const
    exact hm (measurableSet_Ici (a := (k : ℤ)))

private theorem measurable_frogLeftDisp_pair (z : ℤ) :
    Measurable fun q : ℕ∞ × (ℕ → ℤ) ↦ frogLeftDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0 := by
  rw [show (fun q : ℕ∞ × (ℕ → ℤ) ↦ frogLeftDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0) =
      (fun q : ℕ∞ × (ℕ → ℤ) ↦ frogRightDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) (-z) 0) ∘
        fun q ↦ (q.1, fun n ↦ -q.2 n) by
    funext ⟨l, w⟩; simp [frogLeftDisp_def, frogRightDisp_def, add_comm, sub_eq_add_neg]]
  exact (measurable_frogRightDisp_pair (-z)).comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun n ↦ ((measurable_pi_apply n).comp measurable_snd).neg))

/-- Measurability of `frogRightDisp (L ω) (S ω) z i`. -/
theorem measurable_frogRightDisp {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hL : ∀ z i, Measurable (fun ω ↦ L ω z i))
    (hS : ∀ z i n, Measurable (fun ω ↦ S ω z i n))
    (hS0 : ∀ ω z i, S ω z i 0 = z) (z : ℤ) (i : ℕ) :
    Measurable (fun ω ↦ frogRightDisp (L ω) (S ω) z i) := by
  refine measurable_enat_of_le_natCast fun m ↦ ?_
  rw [show {ω | (m : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} =
      ⋃ n : ℕ, {ω | (n : ℕ∞) ≤ L ω z i} ∩ {ω | (m : ℤ) ≤ S ω z i n - z} by
    ext ω; simp [le_frogRightDisp_iff (hS0 ω z i) m]]
  exact MeasurableSet.iUnion fun n ↦
    (hL z i (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞)))).inter
      (((hS z i n).sub measurable_const) (measurableSet_Ici (a := (m : ℤ))))

/-- Measurability of `frogLeftDisp (L ω) (S ω) z i`. -/
theorem measurable_frogLeftDisp {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hL : ∀ z i, Measurable (fun ω ↦ L ω z i))
    (hS : ∀ z i n, Measurable (fun ω ↦ S ω z i n))
    (hS0 : ∀ ω z i, S ω z i 0 = z) (z : ℤ) (i : ℕ) :
    Measurable (fun ω ↦ frogLeftDisp (L ω) (S ω) z i) := by
  rw [show (fun ω ↦ frogLeftDisp (L ω) (S ω) z i) =
      fun ω ↦ frogRightDisp (fun x j ↦ L ω (-x) j) (fun x j n ↦ -S ω (-x) j n) (-z) i by
    funext ω; simp [frogLeftDisp_def, frogRightDisp_def, add_comm, sub_eq_add_neg]]
  exact measurable_frogRightDisp (fun x j ↦ hL (-x) j) (fun x j n ↦ (hS (-x) j n).neg)
    (fun ω x j ↦ by simp [hS0 ω (-x) j]) (-z) i

/-- Measurability of `frogMaxDisp (L ω) (S ω) z i`. -/
theorem measurable_frogMaxDisp {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hL : ∀ z i, Measurable (fun ω ↦ L ω z i))
    (hS : ∀ z i n, Measurable (fun ω ↦ S ω z i n))
    (hS0 : ∀ ω z i, S ω z i 0 = z) (z : ℤ) (i : ℕ) :
    Measurable (fun ω ↦ frogMaxDisp (L ω) (S ω) z i) := by
  rw [show (fun ω ↦ frogMaxDisp (L ω) (S ω) z i) = (fun p : ℕ∞ × ℕ∞ ↦ max p.1 p.2) ∘
      fun ω ↦ (frogRightDisp (L ω) (S ω) z i, frogLeftDisp (L ω) (S ω) z i) by
    funext ω; exact frogMaxDisp_def (L ω) (S ω) z i]
  exact Measurable.of_discrete.comp
    ((measurable_frogRightDisp hL hS hS0 z i).prodMk (measurable_frogLeftDisp hL hS hS0 z i))

/-- Measurability of the time-`t` visitation event `{ω | x ∈ frogVisitedAt (η ω) (L ω) (S ω) t}`.
-/
theorem measurableSet_frogVisitedAt {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hη : ∀ x, Measurable (fun ω ↦ η ω x)) (hL : ∀ x i, Measurable (fun ω ↦ L ω x i))
    (hS : ∀ x i n, Measurable (fun ω ↦ S ω x i n)) (t : ℕ) (x : ℤ) :
    MeasurableSet {ω | x ∈ frogVisitedAt (η ω) (L ω) (S ω) t} := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
      cases t with
      | zero => by_cases hx : x = 0 <;> simp [hx]
      | succ t =>
          rw [show {ω | x ∈ frogVisitedAt (η ω) (L ω) (S ω) (t + 1)} =
              {ω | x ∈ frogVisitedAt (η ω) (L ω) (S ω) t} ∪
                ⋃ y : ℤ, ⋃ r ∈ Finset.Iic t,
                  ({ω | y ∈ frogVisitedAt (η ω) (L ω) (S ω) r} ∩
                    ⋂ r' ∈ Finset.range r, {ω | y ∈ frogVisitedAt (η ω) (L ω) (S ω) r'}ᶜ) ∩
                    ⋃ i : ℕ, {ω | i < η ω y} ∩ {ω | ((t + 1 - r : ℕ) : ℕ∞) ≤ L ω y i} ∩
                      {ω | S ω y i (t + 1 - r) = x} by
            ext ω; simp only [frogVisitedAt_succ, Set.mem_ofPred_eq, Set.mem_union,
              Set.mem_iUnion, Finset.mem_Iic, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
              Set.mem_compl_iff, exists_prop, and_assoc]]
          refine (ih t (Nat.lt_succ_self t) x).union (MeasurableSet.iUnion fun y ↦
            Finset.measurableSet_biUnion (Finset.Iic t) fun r hr ↦ ?_)
          have hrt : r < t + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.mp hr)
          refine ((ih r hrt y).inter (Finset.measurableSet_biInter (Finset.range r) fun r' hr' ↦
            (ih r' ((Finset.mem_range.mp hr').trans hrt) y).compl)).inter
            (MeasurableSet.iUnion fun i ↦ ((hη y (measurableSet_Ioi (a := i))).inter
              (hL y i (MeasurableSet.of_discrete (s := Set.Ici ((t + 1 - r : ℕ) : ℕ∞))))).inter
              (hS y i (t + 1 - r) (measurableSet_singleton x)))

/-- Measurability of `frogActivationTime (η ω) (L ω) (S ω) x`. -/
theorem measurable_frogActivationTime {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hη : ∀ x, Measurable (fun ω ↦ η ω x)) (hL : ∀ x i, Measurable (fun ω ↦ L ω x i))
    (hS : ∀ x i n, Measurable (fun ω ↦ S ω x i n)) (x : ℤ) :
    Measurable (fun ω ↦ frogActivationTime (η ω) (L ω) (S ω) x) := by
  refine ENat.measurable_iff.mpr fun t ↦ ?_
  rw [show (fun ω ↦ frogActivationTime (η ω) (L ω) (S ω) x) ⁻¹' {(t : ℕ∞)} =
      {ω | x ∈ frogVisitedAt (η ω) (L ω) (S ω) t} ∩
        ⋂ r ∈ Finset.range t, {ω | x ∈ frogVisitedAt (η ω) (L ω) (S ω) r}ᶜ by
    ext ω; simp [frogActivationTime_eq_natCast_iff]]
  exact (measurableSet_frogVisitedAt hη hL hS t x).inter (Finset.measurableSet_biInter
    (Finset.range t) fun r _ ↦ (measurableSet_frogVisitedAt hη hL hS r x).compl)

/-- Measurability of the survival event `{ω | FrogSurvives (η ω) (L ω) (S ω)}`. -/
theorem measurableSet_frogSurvives {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hη : ∀ x, Measurable (fun ω ↦ η ω x)) (hL : ∀ x i, Measurable (fun ω ↦ L ω x i))
    (hS : ∀ x i n, Measurable (fun ω ↦ S ω x i n)) :
    MeasurableSet {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  rw [show {ω | FrogSurvives (η ω) (L ω) (S ω)} = ⋂ t : ℕ, ⋃ p : ℤ × ℕ,
      {ω | p.2 < η ω p.1} ∩ {ω | frogActivationTime (η ω) (L ω) (S ω) p.1 ≤ (t : ℕ∞)} ∩
        {ω | (t : ℕ∞) ≤ frogActivationTime (η ω) (L ω) (S ω) p.1 + L ω p.1 p.2} by
    ext ω; simp only [frogSurvives_iff, Set.Nonempty, mem_frogActiveParticlesAt_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]]
  refine MeasurableSet.iInter fun t ↦ MeasurableSet.iUnion fun p ↦ ?_
  have hact := measurable_frogActivationTime hη hL hS p.1
  have hsum : Measurable fun ω ↦ frogActivationTime (η ω) (L ω) (S ω) p.1 + L ω p.1 p.2 :=
    (Measurable.of_discrete (f := fun q : ℕ∞ × ℕ∞ ↦ q.1 + q.2)).comp (hact.prodMk (hL p.1 p.2))
  exact ((hη p.1 (measurableSet_Ioi (a := p.2))).inter
    (hact (MeasurableSet.of_discrete (s := Set.Iic (t : ℕ∞))))).inter
    (hsum (MeasurableSet.of_discrete (s := Set.Ici (t : ℕ∞))))

private theorem set_triple_infinite_iff {A : Set (ℤ × ℕ × ℕ)} :
    A.Infinite ↔ ∀ N : ℕ, ∃ q ∈ A, N ≤ q.1.natAbs ∨ N ≤ q.2.1 ∨ N ≤ q.2.2 := by
  refine ⟨fun hinf N ↦ ?_, fun hbig hfin ↦ ?_⟩
  · by_contra! hall
    refine hinf (((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
        Finset.range N ×ˢ Finset.range N).finite_toSet.subset fun q hq ↦ ?_)
    obtain ⟨h1, h2, h3⟩ := hall q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, h2, h3⟩
  · obtain ⟨q, hq, hMq⟩ := hbig (1 + hfin.toFinset.sup fun q : ℤ × ℕ × ℕ ↦
      max q.1.natAbs (max q.2.1 q.2.2))
    have := Finset.le_sup (f := fun q : ℤ × ℕ × ℕ ↦ max q.1.natAbs (max q.2.1 q.2.2))
      (hfin.mem_toFinset.mpr hq)
    omega

/-- Measurability of `{ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤}`. -/
theorem measurableSet_frogRootVisits_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hη : ∀ x, Measurable (fun ω ↦ η ω x)) (hL : ∀ x i, Measurable (fun ω ↦ L ω x i))
    (hS : ∀ x i n, Measurable (fun ω ↦ S ω x i n)) :
    MeasurableSet {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} := by
  rw [show {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} =
      ⋂ N : ℕ, ⋃ q ∈ {q : ℤ × ℕ × ℕ | N ≤ q.1.natAbs ∨ N ≤ q.2.1 ∨ N ≤ q.2.2},
        {ω | q.2.1 < η ω q.1} ∩ {ω | frogActivationTime (η ω) (L ω) (S ω) q.1 < ⊤} ∩
          {ω | (q.2.2 : ℕ∞) ≤ L ω q.1 q.2.1} ∩ {ω | S ω q.1 q.2.1 q.2.2 = 0} by
    ext ω
    simp only [frogRootVisits_def, Set.encard_eq_top_iff, set_triple_infinite_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact forall_congr' fun N ↦ ⟨fun ⟨q, ⟨h1, h2, h3, h4⟩, hN⟩ ↦ ⟨q, hN, ⟨⟨h1, h2⟩, h3⟩, h4⟩,
      fun ⟨q, hN, ⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨q, ⟨h1, h2, h3, h4⟩, hN⟩⟩]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦
    (((hη q.1 (measurableSet_Ioi (a := q.2.1))).inter (measurable_frogActivationTime
        hη hL hS q.1 (MeasurableSet.of_discrete (s := Set.Iio ⊤)))).inter
      (hL q.1 q.2.1 (MeasurableSet.of_discrete (s := Set.Ici (q.2.2 : ℕ∞))))).inter
      (hS q.1 q.2.1 q.2.2 (measurableSet_singleton 0))

/-! ### Site-bundle and displacement i.i.d. properties -/

/-- Mutual independence across vertices `x : ℤ` of the site bundles `(η x, (L x, S x))`. -/
theorem frogProcess_iIndepFun_siteBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    iIndepFun (fun x : ℤ ↦ fun ω ↦ (η ω x, (fun i ↦ L ω x i, fun i n ↦ S ω x i n))) P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  rw [iIndepFun_iff]; intro s g hg
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [show (⋂ x ∈ insert a s, g x) = g a ∩ ⋂ x ∈ s, g x by ext ω; simp, Finset.prod_insert ha]
      have hind := geomFrog_indepFun_disjoint_sites hfrog (A := {a}) (B := s)
        (Finset.disjoint_singleton_left.mpr ha)
      have mk_proj : ∀ {T : Finset ℤ} (x : ℤ) (hx : x ∈ T),
          Measurable (fun v : (((T → ℕ) × (T × ℕ → ℕ∞)) × (T × ℕ → ℕ → ℤ)) ↦
            (v.1.1 ⟨x, hx⟩, (fun i ↦ v.1.2 (⟨x, hx⟩, i), fun i n ↦ v.2 (⟨x, hx⟩, i) n))) :=
        fun {T} x hx ↦ ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_iff.mpr fun i ↦
            (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦
              (measurable_pi_apply n).comp ((measurable_pi_apply _).comp measurable_snd)))
      have hm_a : MeasurableSet[MeasurableSpace.comap
          (fun ω ↦ (((fun x : ({a} : Finset ℤ) ↦ η ω x.1),
              (fun p : ({a} : Finset ℤ) × ℕ ↦ L ω p.1.1 p.2)),
            (fun q : ({a} : Finset ℤ) × ℕ ↦ fun n ↦ S ω q.1.1 q.2 n))) inferInstance] (g a) :=
        let ⟨A, hA, hA_eq⟩ := hg a (Finset.mem_insert_self a s)
        ⟨_ ⁻¹' A, mk_proj a (Finset.mem_singleton_self a) hA, hA_eq⟩
      have hm_s : MeasurableSet[MeasurableSpace.comap
          (fun ω ↦ (((fun x : s ↦ η ω x.1), (fun p : s × ℕ ↦ L ω p.1.1 p.2)),
            (fun q : s × ℕ ↦ fun n ↦ S ω q.1.1 q.2 n))) inferInstance] (⋂ x ∈ s, g x) :=
        Finset.measurableSet_biInter s fun x hx ↦
          let ⟨A, hA, hA_eq⟩ := hg x (Finset.mem_insert_of_mem hx)
          ⟨_ ⁻¹' A, mk_proj x hx hA, hA_eq⟩
      rw [hind.meas_inter hm_a hm_s, ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)]

/-- Mutual independence of `(L_{z,i}, S_{z,i})` across all `(z, i) : ℤ × ℕ`. -/
theorem frogProcess_iIndepFun_LS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ (L ω p.1 p.2, fun n ↦ S ω p.1 p.2 n)) P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let Y : ℤ × ℕ → Ω → ℕ∞ × (ℕ → ℤ) := fun p ω ↦ (L ω p.1 p.2, fun n ↦ S ω p.1 p.2 n)
  have hL_m : ∀ p : ℤ × ℕ, Measurable (fun ω ↦ L ω p.1 p.2) := fun p ↦ hfrog.measurable_L p.1 p.2
  have hS_m : ∀ p : ℤ × ℕ, Measurable (fun ω n ↦ S ω p.1 p.2 n) :=
    fun p ↦ measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S p.1 p.2 n
  have hY_m : ∀ p : ℤ × ℕ, Measurable (Y p) := fun p ↦ (hL_m p).prodMk (hS_m p)
  have hind_LS : IndepFun L S P := hfrog.indep_ηL_S.comp measurable_snd measurable_id
  rw [iIndepFun_iff_finset]; intro s; change iIndepFun (fun p : s ↦ Y p.1) P
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun p : s ↦ Y p.1) fun p ↦ (hY_m p.1).aemeasurable]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℕ∞ (ℕ → ℤ) s
  have hpair : ∀ p : ℤ × ℕ, P.map (Y p) =
      (P.map (fun ω ↦ L ω p.1 p.2)).prod (P.map (fun ω n ↦ S ω p.1 p.2 n)) := fun p ↦
    (indepFun_iff_map_prod_eq_prod_map_map (hL_m p).aemeasurable (hS_m p).aemeasurable).mp <|
      hind_LS.comp ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
        (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).comp
          ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) :
            Measurable fun f : ℤ → ℕ → ℕ → ℤ ↦ fun n ↦ f p.1 p.2 n)
  have hmL_s : Measurable fun ω (p : s) ↦ L ω p.1.1 p.1.2 := measurable_pi_iff.mpr fun p ↦ hL_m p.1
  have hmS_s : Measurable fun ω (p : s) n ↦ S ω p.1.1 p.1.2 n :=
    measurable_pi_iff.mpr fun p ↦ hS_m p.1
  have h_prod_ind : IndepFun (fun ω (p : s) ↦ L ω p.1.1 p.1.2)
      (fun ω (p : s) ↦ fun n ↦ S ω p.1.1 p.1.2 n) P :=
    hind_LS.comp (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.1.2).comp
        (measurable_pi_apply p.1.1) : Measurable fun (f : ℤ → ℕ → ℕ∞) (p : s) ↦ f p.1.1 p.1.2)
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun n ↦
        (measurable_pi_apply n).comp ((measurable_pi_apply p.1.2).comp
          (measurable_pi_apply p.1.1)) :
            Measurable fun (f : ℤ → ℕ → ℕ → ℤ) (p : s) n ↦ f p.1.1 p.1.2 n)
  have hL_pi : P.map (fun ω (p : s) ↦ L ω p.1.1 p.1.2) =
      Measure.pi (fun p : s ↦ P.map (fun ω ↦ L ω p.1.1 p.1.2)) :=
    (hfrog.iIndepFun_L.precomp Subtype.val_injective).map_fun_eq_pi_map
      fun p ↦ (hL_m p.1).aemeasurable
  have hS_pi : P.map (fun ω (p : s) ↦ fun n ↦ S ω p.1.1 p.1.2 n) =
      Measure.pi (fun p : s ↦ P.map (fun ω n ↦ S ω p.1.1 p.1.2 n)) :=
    (hfrog.iIndepFun_S.precomp Subtype.val_injective).map_fun_eq_pi_map
      fun p ↦ (hS_m p.1).aemeasurable
  have hlhs : (P.map (fun ω (p : s) ↦ Y p.1 ω)).map e =
      (Measure.pi (fun p : s ↦ P.map (fun ω ↦ L ω p.1.1 p.1.2))).prod
        (Measure.pi (fun p : s ↦ P.map (fun ω n ↦ S ω p.1.1 p.1.2 n))) := by
    rw [Measure.map_map e.measurable (measurable_pi_iff.mpr fun p ↦ hY_m p.1)]
    change P.map (fun ω ↦ ((fun p : s ↦ L ω p.1.1 p.1.2),
      (fun p : s ↦ fun n ↦ S ω p.1.1 p.1.2 n))) = _
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmL_s.aemeasurable hmS_s.aemeasurable).mp
      h_prod_ind, hL_pi, hS_pi]
  have hrhs : (Measure.pi (fun p : s ↦ P.map (Y p.1))).map e =
      (Measure.pi (fun p : s ↦ P.map (fun ω ↦ L ω p.1.1 p.1.2))).prod
        (Measure.pi (fun p : s ↦ P.map (fun ω n ↦ S ω p.1.1 p.1.2 n))) := by
    have _ : ∀ p : s, IsProbabilityMeasure (P.map (fun ω ↦ L ω p.1.1 p.1.2)) := fun p ↦
      ⟨by rw [Measure.map_apply (hL_m p.1) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have _ : ∀ p : s, IsProbabilityMeasure (P.map (fun ω n ↦ S ω p.1.1 p.1.2 n)) := fun p ↦
      ⟨by rw [Measure.map_apply (hS_m p.1) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    simp_rw [hpair]; exact (measurePreserving_arrowProdEquivProdArrow ℕ∞ (ℕ → ℤ) s _ _).map_eq
  have hmap := congrArg (Measure.map e.symm) (hlhs.trans hrhs.symm)
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at hmap

/-- Independence of the initial particle counts `η` from the joint collection `(L, S)`. -/
theorem frogProcess_indep_η_LS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    IndepFun (fun ω ↦ η ω) (fun ω ↦ (L ω, S ω)) P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let LS : Ω → (ℤ → ℕ → ℕ∞) × (ℤ → ℕ → ℕ → ℤ) := fun ω ↦ (L ω, S ω)
  have hη_m : Measurable η := measurable_pi_iff.mpr fun x ↦ hfrog.measurable_η x
  have hLS_m : Measurable LS := (measurable_pi_iff.mpr fun x ↦ measurable_pi_iff.mpr fun i ↦
    hfrog.measurable_L x i).prodMk (measurable_pi_iff.mpr fun x ↦ measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S x i n)
  have hind_LS : IndepFun L S P := hfrog.indep_ηL_S.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hη_m.aemeasurable hLS_m.aemeasurable]
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.prod_prod, Measure.map_apply (hη_m.prodMk hLS_m) (hs.prod ht),
    Measure.map_apply hη_m hs, Measure.map_apply hLS_m ht]
  change P (η ⁻¹' s ∩ LS ⁻¹' t) = P (η ⁻¹' s) * P (LS ⁻¹' t)
  induction t, ht using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic t htp =>
      rcases htp with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      rw [show LS ⁻¹' (t₁ ×ˢ t₂) = L ⁻¹' t₁ ∩ S ⁻¹' t₂ from rfl,
        show η ⁻¹' s ∩ (L ⁻¹' t₁ ∩ S ⁻¹' t₂) =
          (fun ω ↦ (η ω, L ω)) ⁻¹' (s ×ˢ t₁) ∩ S ⁻¹' t₂ by ext ω; simp [and_assoc],
        hfrog.indep_ηL_S.measure_inter_preimage_eq_mul (s ×ˢ t₁) t₂ (hs.prod ht₁) ht₂,
        show (fun ω ↦ (η ω, L ω)) ⁻¹' (s ×ˢ t₁) = η ⁻¹' s ∩ L ⁻¹' t₁ from rfl,
        hfrog.indep_η_L.measure_inter_preimage_eq_mul s t₁ hs ht₁,
        hind_LS.measure_inter_preimage_eq_mul t₁ t₂ ht₁ ht₂, mul_assoc]
  | compl t ht ih =>
      have hpart := measure_inter_add_sdiff (μ := P) (η ⁻¹' s) (hLS_m ht)
      rw [show η ⁻¹' s \ LS ⁻¹' t = η ⁻¹' s ∩ LS ⁻¹' tᶜ from rfl, ih] at hpart
      have htot : P (LS ⁻¹' t) + P (LS ⁻¹' tᶜ) = 1 := by
        rw [Set.preimage_compl, prob_compl_eq_one_sub (hLS_m ht),
          add_tsub_cancel_of_le prob_le_one]
      refine (ENNReal.add_right_inj (a := P (η ⁻¹' s) * P (LS ⁻¹' t))
        (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).mp ?_
      calc P (η ⁻¹' s) * P (LS ⁻¹' t) + P (η ⁻¹' s ∩ LS ⁻¹' tᶜ)
          = P (η ⁻¹' s) * (P (LS ⁻¹' t) + P (LS ⁻¹' tᶜ)) := by rw [hpart, htot, mul_one]
        _ = P (η ⁻¹' s) * P (LS ⁻¹' t) + P (η ⁻¹' s) * P (LS ⁻¹' tᶜ) := mul_add _ _ _
  | iUnion f hdisj hf ih =>
      have hdisj' : Pairwise (Function.onFun Disjoint fun n ↦ η ⁻¹' s ∩ LS ⁻¹' f n) :=
        fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          Set.disjoint_left.mp (hdisj hij) h1.2 h2.2
      rw [Set.preimage_iUnion, Set.inter_iUnion,
        measure_iUnion hdisj' fun n ↦ (hη_m hs).inter (hLS_m (hf n)),
        measure_iUnion (fun _ _ hij ↦ (hdisj hij).preimage _) fun n ↦ hLS_m (hf n),
        ← ENNReal.tsum_mul_left]
      exact tsum_congr ih

private theorem measurable_frogMaxDisp_pair (z : ℤ) :
    Measurable fun q : ℕ∞ × (ℕ → ℤ) ↦ frogMaxDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0 := by
  rw [show (fun q : ℕ∞ × (ℕ → ℤ) ↦ frogMaxDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0) =
      (fun r : ℕ∞ × ℕ∞ ↦ max r.1 r.2) ∘ fun q ↦
        (frogRightDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0,
         frogLeftDisp (fun _ _ ↦ q.1) (fun _ _ ↦ q.2) z 0) by
    funext q; exact frogMaxDisp_def _ _ z 0]
  exact Measurable.of_discrete.comp
    ((measurable_frogRightDisp_pair z).prodMk (measurable_frogLeftDisp_pair z))

private theorem frogDisp_eq_pair (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) :
    frogRightDisp L S z i = frogRightDisp (fun _ _ ↦ L z i) (fun _ _ ↦ S z i) z 0 ∧
    frogLeftDisp L S z i = frogLeftDisp (fun _ _ ↦ L z i) (fun _ _ ↦ S z i) z 0 ∧
    frogMaxDisp L S z i = frogMaxDisp (fun _ _ ↦ L z i) (fun _ _ ↦ S z i) z 0 := by
  simp [frogRightDisp_def, frogLeftDisp_def, frogMaxDisp_def]

/-- Mutual independence of the rightward particle displacements `{D^→_{z,i}}`. -/
theorem frogProcess_iIndepFun_rightDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ frogRightDisp (L ω) (S ω) p.1 p.2) P := by
  rw [show (fun p : ℤ × ℕ ↦ fun ω ↦ frogRightDisp (L ω) (S ω) p.1 p.2) =
      fun p ω ↦ frogRightDisp (fun _ _ ↦ L ω p.1 p.2) (fun _ _ ↦ S ω p.1 p.2) p.1 0 from
    funext fun p ↦ funext fun ω ↦ (frogDisp_eq_pair (L ω) (S ω) p.1 p.2).1]
  exact (frogProcess_iIndepFun_LS hfrog).comp _ fun p ↦ measurable_frogRightDisp_pair p.1

/-- Mutual independence of the leftward particle displacements `{D^←_{z,i}}`. -/
theorem frogProcess_iIndepFun_leftDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ frogLeftDisp (L ω) (S ω) p.1 p.2) P := by
  rw [show (fun p : ℤ × ℕ ↦ fun ω ↦ frogLeftDisp (L ω) (S ω) p.1 p.2) =
      fun p ω ↦ frogLeftDisp (fun _ _ ↦ L ω p.1 p.2) (fun _ _ ↦ S ω p.1 p.2) p.1 0 from
    funext fun p ↦ funext fun ω ↦ (frogDisp_eq_pair (L ω) (S ω) p.1 p.2).2.1]
  exact (frogProcess_iIndepFun_LS hfrog).comp _ fun p ↦ measurable_frogLeftDisp_pair p.1

/-- Mutual independence of the maximal particle displacements `{D^*_{z,i}}`. -/
theorem frogProcess_iIndepFun_maxDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ frogMaxDisp (L ω) (S ω) p.1 p.2) P := by
  rw [show (fun p : ℤ × ℕ ↦ fun ω ↦ frogMaxDisp (L ω) (S ω) p.1 p.2) =
      fun p ω ↦ frogMaxDisp (fun _ _ ↦ L ω p.1 p.2) (fun _ _ ↦ S ω p.1 p.2) p.1 0 from
    funext fun p ↦ funext fun ω ↦ (frogDisp_eq_pair (L ω) (S ω) p.1 p.2).2.2]
  exact (frogProcess_iIndepFun_LS hfrog).comp _ fun p ↦ measurable_frogMaxDisp_pair p.1

private theorem frogProcess_indep_η_disp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (G : ℤ → ℕ∞ × (ℕ → ℤ) → ℕ∞) (hG : ∀ z, Measurable (G z)) :
    IndepFun (fun ω ↦ η ω)
      (fun ω (p : ℤ × ℕ) ↦ G p.1 (L ω p.1 p.2, fun n ↦ S ω p.1 p.2 n)) P := by
  have hm : Measurable (fun (q : (ℤ → ℕ → ℕ∞) × (ℤ → ℕ → ℕ → ℤ)) (p : ℤ × ℕ) ↦
      G p.1 (q.1 p.1 p.2, fun n ↦ q.2 p.1 p.2 n)) :=
    measurable_pi_iff.mpr fun p ↦ (hG p.1).comp
      (((measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp measurable_fst)).prodMk
        (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).comp
          ((measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp measurable_snd))))
  exact (frogProcess_indep_η_LS hfrog).comp measurable_id hm

/-- Independence of `η` from the rightward displacement collection `{D^→_{z,i}}`. -/
theorem frogProcess_indep_η_rightDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    IndepFun (fun ω ↦ η ω) (fun ω (p : ℤ × ℕ) ↦ frogRightDisp (L ω) (S ω) p.1 p.2) P := by
  rw [show (fun ω (p : ℤ × ℕ) ↦ frogRightDisp (L ω) (S ω) p.1 p.2) =
      fun ω p ↦ frogRightDisp (fun _ _ ↦ L ω p.1 p.2) (fun _ _ ↦ S ω p.1 p.2) p.1 0 from
    funext fun ω ↦ funext fun p ↦ (frogDisp_eq_pair (L ω) (S ω) p.1 p.2).1]
  exact frogProcess_indep_η_disp hfrog _ measurable_frogRightDisp_pair

/-- Independence of `η` from the leftward displacement collection `{D^←_{z,i}}`. -/
theorem frogProcess_indep_η_leftDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    IndepFun (fun ω ↦ η ω) (fun ω (p : ℤ × ℕ) ↦ frogLeftDisp (L ω) (S ω) p.1 p.2) P := by
  rw [show (fun ω (p : ℤ × ℕ) ↦ frogLeftDisp (L ω) (S ω) p.1 p.2) =
      fun ω p ↦ frogLeftDisp (fun _ _ ↦ L ω p.1 p.2) (fun _ _ ↦ S ω p.1 p.2) p.1 0 from
    funext fun ω ↦ funext fun p ↦ (frogDisp_eq_pair (L ω) (S ω) p.1 p.2).2.1]
  exact frogProcess_indep_η_disp hfrog _ measurable_frogLeftDisp_pair

/-- Independence of `η` from the maximal displacement collection `{D^*_{z,i}}`. -/
theorem frogProcess_indep_η_maxDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    IndepFun (fun ω ↦ η ω) (fun ω (p : ℤ × ℕ) ↦ frogMaxDisp (L ω) (S ω) p.1 p.2) P := by
  rw [show (fun ω (p : ℤ × ℕ) ↦ frogMaxDisp (L ω) (S ω) p.1 p.2) =
      fun ω p ↦ frogMaxDisp (fun _ _ ↦ L ω p.1 p.2) (fun _ _ ↦ S ω p.1 p.2) p.1 0 from
    funext fun ω ↦ funext fun p ↦ (frogDisp_eq_pair (L ω) (S ω) p.1 p.2).2.2]
  exact frogProcess_indep_η_disp hfrog _ measurable_frogMaxDisp_pair

private theorem frogProcess_hasLaw_shifted_walk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i : ℕ) :
    HasLaw (fun ω n ↦ S ω z i n - z) (walkLaw 0) P := by
  have hS := hfrog.hasLaw_S z i
  have hmeas : Measurable fun (w : ℕ → ℤ) (n : ℕ) ↦ w n - z :=
    measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).sub measurable_const
  refine ⟨hmeas.comp_aemeasurable hS.aemeasurable, ?_⟩
  change P.map ((fun w n ↦ w n - z) ∘ fun ω n ↦ S ω z i n) = walkLaw 0
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hS.aemeasurable, hS.map_eq]
  simpa only [sub_eq_add_neg, add_neg_cancel] using walkLaw_map_add z (-z)

private theorem frogProcess_identDistrib_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i : ℕ) :
    IdentDistrib (fun ω ↦ (L ω z i, fun n ↦ S ω z i n - z))
      (fun ω ↦ (L ω 0 0, fun n ↦ S ω 0 0 n)) P P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  have hLm := hfrog.measurable_L
  have hSm : ∀ w j, Measurable (fun ω n ↦ S ω w j n - w) := fun w j ↦
    measurable_pi_iff.mpr fun n ↦ (hfrog.measurable_S w j n).sub measurable_const
  have hind : ∀ w j, IndepFun (fun ω ↦ L ω w j) (fun ω n ↦ S ω w j n - w) P := fun w j ↦
    (hfrog.indep_ηL_S.comp measurable_snd measurable_id).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply w) :
        Measurable fun f : ℤ → ℕ → ℕ∞ ↦ f w j)
      (measurable_pi_iff.mpr fun n ↦
        (((measurable_pi_apply n).comp ((measurable_pi_apply j).comp (measurable_pi_apply w)) :
          Measurable fun s : ℤ → ℕ → ℕ → ℤ ↦ s w j n).sub measurable_const))
  refine ⟨((hLm z i).prodMk (hSm z i)).aemeasurable,
    ((hLm 0 0).prodMk (measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S 0 0 n)).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hLm z i).aemeasurable (hSm z i).aemeasurable).mp
      (hind z i),
    (hfrog.identDistrib_L z i).map_eq, (frogProcess_hasLaw_shifted_walk hfrog z i).map_eq,
    ← (frogProcess_hasLaw_shifted_walk hfrog 0 0).map_eq,
    ← (indepFun_iff_map_prod_eq_prod_map_map (hLm 0 0).aemeasurable
      (hSm 0 0).aemeasurable).mp (hind 0 0)]
  simp only [sub_zero]

/-- Identical distribution of `frogRightDisp (L ω) (S ω) z i` with `frogRightDisp (L ω) (S ω) 0 0`.
-/
theorem frogProcess_identDistrib_rightDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i : ℕ) :
    IdentDistrib (fun ω ↦ frogRightDisp (L ω) (S ω) z i)
      (fun ω ↦ frogRightDisp (L ω) (S ω) 0 0) P P := by
  simpa only [Function.comp_def, frogRightDisp_def, sub_zero] using
    (frogProcess_identDistrib_pair hfrog z i).comp (measurable_frogRightDisp_pair 0)

/-- Identical distribution of `frogLeftDisp (L ω) (S ω) z i` with `frogLeftDisp (L ω) (S ω) 0 0`.
-/
theorem frogProcess_identDistrib_leftDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i : ℕ) :
    IdentDistrib (fun ω ↦ frogLeftDisp (L ω) (S ω) z i)
      (fun ω ↦ frogLeftDisp (L ω) (S ω) 0 0) P P := by
  simpa only [Function.comp_def, frogLeftDisp_def, zero_sub, neg_sub] using
    (frogProcess_identDistrib_pair hfrog z i).comp (measurable_frogLeftDisp_pair 0)

/-- Identical distribution of `frogMaxDisp (L ω) (S ω) z i` with `frogMaxDisp (L ω) (S ω) 0 0`. -/
theorem frogProcess_identDistrib_maxDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i : ℕ) :
    IdentDistrib (fun ω ↦ frogMaxDisp (L ω) (S ω) z i)
      (fun ω ↦ frogMaxDisp (L ω) (S ω) 0 0) P P := by
  simpa only [Function.comp_def, frogMaxDisp_def, frogRightDisp_def, frogLeftDisp_def,
    sub_zero, zero_sub, neg_sub] using
    (frogProcess_identDistrib_pair hfrog z i).comp (measurable_frogMaxDisp_pair 0)

/-! ### Reflection symmetry and Equation `\label{eq:d*/2}` -/

/-- Spatial reflection of a frog process `FM(ℤ, L, η)` across `0` remains an `IsFrogProcess`. -/
theorem isFrogProcess_reflect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    IsFrogProcess P (fun ω x ↦ η ω (-x)) (fun ω x i ↦ L ω (-x) i)
      (fun ω x i n ↦ -S ω (-x) i n) where
  isProbabilityMeasure := hfrog.isProbabilityMeasure
  measurable_η x := hfrog.measurable_η (-x)
  measurable_L x i := hfrog.measurable_L (-x) i
  measurable_S x i n := (hfrog.measurable_S (-x) i n).neg
  start_at ω x i := by simp [hfrog.start_at ω (-x) i]
  iIndepFun_η := hfrog.iIndepFun_η.precomp neg_injective
  identDistrib_η x := hfrog.identDistrib_η (-x)
  iIndepFun_L := hfrog.iIndepFun_L.precomp (g := fun p : ℤ × ℕ ↦ (-p.1, p.2))
    fun _ _ h ↦ Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
  identDistrib_L x i := hfrog.identDistrib_L (-x) i
  iIndepFun_S := (hfrog.iIndepFun_S.precomp (g := fun p : ℤ × ℕ ↦ (-p.1, p.2))
    fun _ _ h ↦ Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2).comp
    (fun _ w n ↦ -w n) (fun _ ↦ measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).neg)
  hasLaw_S x i := by
    have hS := hfrog.hasLaw_S (-x) i
    have hm : Measurable fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n :=
      measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).neg
    refine ⟨hm.comp_aemeasurable hS.aemeasurable, ?_⟩
    change P.map ((fun w n ↦ -w n) ∘ fun ω n ↦ S ω (-x) i n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hS.aemeasurable,
      hS.map_eq, walkLaw_map_neg (-x), neg_neg]
  indep_η_L := hfrog.indep_η_L.comp
    (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (-x))
    (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (-x))
  indep_ηL_S := hfrog.indep_ηL_S.comp
    ((measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (-x)).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (-x)).comp measurable_snd) :
        Measurable fun p : (ℤ → ℕ) × (ℤ → ℕ → ℕ∞) ↦ (fun x ↦ p.1 (-x), fun x ↦ p.2 (-x)))
    (measurable_pi_iff.mpr fun x ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦
      (((measurable_pi_apply n).comp ((measurable_pi_apply i).comp (measurable_pi_apply (-x))) :
        Measurable fun s : ℤ → ℕ → ℕ → ℤ ↦ s (-x) i n).neg))

/-- Rightward and leftward single-particle displacements are identically distributed. -/
theorem frogProcess_rightDisp_identDistrib_leftDisp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i : ℕ) :
    IdentDistrib (fun ω ↦ frogRightDisp (L ω) (S ω) z i)
      (fun ω ↦ frogLeftDisp (L ω) (S ω) z i) P P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  have href := isFrogProcess_reflect hfrog
  have h0 : IdentDistrib (fun ω ↦ frogRightDisp (L ω) (S ω) 0 0)
      (fun ω ↦ frogLeftDisp (L ω) (S ω) 0 0) P P := by
    have hL0 := hfrog.measurable_L 0 0
    have hS0 : Measurable fun ω n ↦ S ω 0 0 n :=
      measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S 0 0 n
    have hS0' : Measurable fun ω n ↦ -S ω 0 0 n :=
      measurable_pi_iff.mpr fun n ↦ (hfrog.measurable_S 0 0 n).neg
    have h_ind1 : IndepFun (fun ω ↦ L ω 0 0) (fun ω n ↦ S ω 0 0 n) P :=
      (hfrog.indep_ηL_S.comp measurable_snd measurable_id).comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply 0) :
          Measurable fun f : ℤ → ℕ → ℕ∞ ↦ f 0 0)
        ((measurable_pi_apply 0).comp (measurable_pi_apply 0) :
          Measurable fun s : ℤ → ℕ → ℕ → ℤ ↦ s 0 0)
    have h_ind2 : IndepFun (fun ω ↦ L ω 0 0) (fun ω n ↦ -S ω 0 0 n) P :=
      h_ind1.comp measurable_id (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).neg)
    have hpair : IdentDistrib (fun ω ↦ (L ω 0 0, fun n ↦ S ω 0 0 n))
        (fun ω ↦ (L ω 0 0, fun n ↦ -S ω 0 0 n)) P P :=
      ⟨(hL0.prodMk hS0).aemeasurable, (hL0.prodMk hS0').aemeasurable, by
        have hS0_law := (hfrog.hasLaw_S 0 0).map_eq
        have hS0'_law : P.map (fun ω n ↦ -S ω 0 0 n) = walkLaw 0 := by
          simpa only [neg_zero] using (href.hasLaw_S 0 0).map_eq
        rw [(indepFun_iff_map_prod_eq_prod_map_map hL0.aemeasurable hS0.aemeasurable).mp h_ind1,
          (indepFun_iff_map_prod_eq_prod_map_map hL0.aemeasurable hS0'.aemeasurable).mp h_ind2,
          hS0_law, hS0'_law]⟩
    simpa only [Function.comp_def, frogRightDisp_def, frogLeftDisp_def, sub_zero, zero_sub] using
      hpair.comp (measurable_frogRightDisp_pair 0)
  exact ((frogProcess_identDistrib_rightDisp hfrog z i).trans h0).trans
    (frogProcess_identDistrib_leftDisp hfrog z i).symm

/-- `P(D^←_{z,i} ≥ n) = P(D^→_{z,i} ≥ n)`. -/
theorem frogProcess_leftDisp_tail_eq_rightDisp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) z i} =
      P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} :=
  (frogProcess_rightDisp_identDistrib_leftDisp hfrog z i).symm.measure_mem_eq
    (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞)))

/-- Equation `\label{eq:d*/2}`: `P(D^*_{z,i} ≥ n) ≤ 2 * P(D^→_{z,i} ≥ n)`. -/
theorem frogProcess_maxDisp_tail_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) z i} ≤
      2 * P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} := by
  have hsub : {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) z i} ⊆
      {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} ∪
      {ω | (n : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) z i} :=
    fun ω hω ↦ (le_frogMaxDisp_iff (L ω) (S ω) z i n).mp hω
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [frogProcess_leftDisp_tail_eq_rightDisp_tail hfrog z i n, two_mul]

/-- Symmetric Equation `\label{eq:d*/2}`: `P(D^*_{z,i} ≥ n) ≤ 2 * P(D^←_{z,i} ≥ n)`. -/
theorem frogProcess_maxDisp_tail_le_two_mul_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (z : ℤ) (i n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) z i} ≤
      2 * P {ω | (n : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) z i} := by
  rw [frogProcess_leftDisp_tail_eq_rightDisp_tail hfrog z i n]
  exact frogProcess_maxDisp_tail_le_two_mul hfrog z i n

/-! ### Nearest-neighbor walks, unboundedness, barriers, and couplings -/

/-- Upward discrete intermediate value theorem for nearest-neighbor walks on `ℤ`. -/
theorem nn_walk_mem_Icc_of_le {w : ℕ → ℤ} {x y : ℤ}
    (hw : IsNearestNeighborWalk (fun n ↦ w n - x)) {m k : ℕ}
    (hmk : m ≤ k) (hm : w m < y) (hk : y ≤ w k) :
    ∃ n : ℕ, m < n ∧ n ≤ k ∧ w n = y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk; clear hmk
  induction d with
  | zero => simp only [Nat.add_zero] at hk; omega
  | succ d ih =>
      rw [← Nat.add_assoc] at hk
      by_cases hy : y ≤ w (m + d)
      · obtain ⟨n, hmn, hnd, hwn⟩ := ih hy; exact ⟨n, hmn, Nat.le_succ_of_le hnd, hwn⟩
      · have hstep := ((isNearestNeighborWalk_iff _).mp hw).2 (m + d)
        exact ⟨m + (d + 1), by omega, le_rfl, by rw [← Nat.add_assoc]; omega⟩

/-- Downward discrete intermediate value theorem for nearest-neighbor walks on `ℤ`. -/
theorem nn_walk_mem_Icc_of_ge {w : ℕ → ℤ} {x y : ℤ}
    (hw : IsNearestNeighborWalk (fun n ↦ w n - x)) {m k : ℕ}
    (hmk : m ≤ k) (hm : y < w m) (hk : w k ≤ y) :
    ∃ n : ℕ, m < n ∧ n ≤ k ∧ w n = y := by
  have hw0 := ((isNearestNeighborWalk_iff _).mp hw).1
  have hw' : IsNearestNeighborWalk (fun n ↦ (-w n) - (-x)) :=
    (isNearestNeighborWalk_iff _).mpr ⟨by omega, fun j ↦ by
      rcases ((isNearestNeighborWalk_iff _).mp hw).2 j with h1 | h2
      exacts [Or.inr (by omega), Or.inl (by omega)]⟩
  obtain ⟨n, hmn, hnk, hwn⟩ := nn_walk_mem_Icc_of_le hw' hmk (by omega : -w m < -y)
    (by omega : -y ≤ -w k)
  exact ⟨n, hmn, hnk, by omega⟩

/-- Almost every realization of a frog process has nearest-neighbor particle trajectories. -/
theorem frogProcess_ae_nn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    ∀ᵐ ω ∂P, ∀ z i, IsNearestNeighborWalk (fun n ↦ S ω z i n - z) := by
  rw [ae_all_iff]; intro z; rw [ae_all_iff]; intro i
  exact hasLaw_walkLaw_ae_nn (frogProcess_hasLaw_shifted_walk hfrog z i)

/-- Almost every simple symmetric random walk starting at `0` is unbounded above and below. -/
theorem walkLaw_ae_unbounded :
    ∀ᵐ w ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)),
      ∀ K : ℕ, (∃ t : ℕ, (K : ℤ) ≤ w t) ∧ (∃ t : ℕ, (K : ℤ) ≤ -w t) := by
  let μ := walkLaw 0
  have _ : IsProbabilityMeasure μ := inferInstance
  have hpos : ∀ᵐ w ∂μ, ∀ K : ℕ, ∃ t : ℕ, (K : ℤ) ≤ w t := by
    rw [ae_all_iff]; intro K
    have hint := lintegral_geomLifetimeMeasure_rightDisp (p := 1) ⟨zero_lt_one, le_rfl⟩ 0 0 K
    rw [geomLifetimeMeasure_one, lintegral_dirac, frogRightTailBase_one, one_pow,
      ENNReal.ofReal_one] at hint
    have hprob1 : ∀ᵐ w ∂μ,
        (K : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ (⊤ : ℕ∞)) (fun _ _ ↦ w) 0 0 := by
      have hm : MeasurableSet
          {w : ℕ → ℤ | (K : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ (⊤ : ℕ∞)) (fun _ _ ↦ w) 0 0} :=
        (measurable_frogRightDisp_pair 0).comp (measurable_const.prodMk measurable_id)
          (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞)))
      rw [ae_iff, show {a : ℕ → ℤ |
            ¬ (K : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ (⊤ : ℕ∞)) (fun _ _ ↦ a) 0 0} =
          {w | (K : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ (⊤ : ℕ∞)) (fun _ _ ↦ w) 0 0}ᶜ from rfl,
        prob_compl_eq_zero_iff hm]; exact hint
    filter_upwards [ae_isNearestNeighborWalk, hprob1] with w hw hK
    obtain ⟨t, _, ht⟩ := (le_frogRightDisp_iff ((isNearestNeighborWalk_iff _).mp hw).1 K).mp hK
    exact ⟨t, by simpa using ht⟩
  have hneg : ∀ᵐ w ∂μ, ∀ K : ℕ, ∃ t : ℕ, (K : ℤ) ≤ -w t := by
    let S_pos : Set (ℕ → ℤ) := {w : ℕ → ℤ | ∀ K : ℕ, ∃ t : ℕ, (K : ℤ) ≤ w t}
    have hS_meas : MeasurableSet S_pos := by
      rw [show S_pos = ⋂ K : ℕ, ⋃ t : ℕ, (fun w : ℕ → ℤ ↦ w t) ⁻¹' Set.Ici (K : ℤ) by
        ext w; simp [S_pos]]
      exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun t ↦
        (measurable_pi_apply t) (measurableSet_Ici (a := (K : ℤ)))
    have hm_neg : Measurable fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n :=
      measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).neg
    change μ ((fun w n ↦ -w n) ⁻¹' S_posᶜ) = 0
    rw [← Measure.map_apply hm_neg hS_meas.compl, show μ.map (fun w n ↦ -w n) = μ by
      simpa only [neg_zero] using walkLaw_map_neg 0]
    exact ae_iff.mp hpos
  filter_upwards [hpos, hneg] with w hw_pos hw_neg K; exact ⟨hw_pos K, hw_neg K⟩

/-- Almost surely in a frog process, every particle's walk is unbounded above and below. -/
theorem frogProcess_ae_unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) :
    ∀ᵐ ω ∂P, ∀ z i (K : ℕ), (∃ t : ℕ, (K : ℤ) ≤ S ω z i t - z) ∧
      (∃ t : ℕ, (K : ℤ) ≤ z - S ω z i t) := by
  rw [ae_all_iff]; intro z; rw [ae_all_iff]; intro i
  let S_unb : Set (ℕ → ℤ) :=
    {w : ℕ → ℤ | ∀ K : ℕ, (∃ t : ℕ, (K : ℤ) ≤ w t) ∧ (∃ t : ℕ, (K : ℤ) ≤ -w t)}
  have hS_meas : MeasurableSet S_unb := by
    rw [show S_unb = ⋂ K : ℕ, (⋃ t : ℕ, (fun w : ℕ → ℤ ↦ w t) ⁻¹' Set.Ici (K : ℤ)) ∩
        (⋃ t : ℕ, (fun w : ℕ → ℤ ↦ -w t) ⁻¹' Set.Ici (K : ℤ)) by ext w; simp [S_unb]]
    exact MeasurableSet.iInter fun K ↦
      (MeasurableSet.iUnion fun t ↦ (measurable_pi_apply t)
          (measurableSet_Ici (a := (K : ℤ)))).inter
        (MeasurableSet.iUnion fun t ↦ (measurable_pi_apply t).neg
          (measurableSet_Ici (a := (K : ℤ))))
  have hlaw := frogProcess_hasLaw_shifted_walk hfrog z i
  have hnull : P ((fun ω n ↦ S ω z i n - z) ⁻¹' S_unbᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS_meas.compl, hlaw.map_eq]
    exact ae_iff.mp walkLaw_ae_unbounded
  rw [ae_iff]; convert hnull using 2; ext ω; simp [S_unb, neg_sub]

/-- If `P(D^* ≥ n) → 0`, then almost surely every particle lifetime `L_{z,i}` is finite. -/
theorem frogProcess_ae_lt_top_L_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S)
    (htend : Tendsto (fun n : ℕ ↦ P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0})
      atTop (nhds 0)) :
    ∀ᵐ ω ∂P, ∀ z i, L ω z i < ⊤ := by
  have h0_null : P {ω | L ω 0 0 = ⊤} = 0 := by
    refine le_antisymm (ge_of_tendsto' htend fun n ↦ measure_mono_ae ?_) bot_le
    filter_upwards [frogProcess_ae_unbounded hfrog] with ω hunb htop
    obtain ⟨t, ht⟩ := (hunb 0 0 n).1
    exact (le_frogMaxDisp_iff (L ω) (S ω) 0 0 n).mpr
      (Or.inl ((le_frogRightDisp_iff (hfrog.start_at ω 0 0) n).mpr ⟨t, htop ▸ le_top, ht⟩))
  rw [ae_all_iff]; intro z; rw [ae_all_iff]; intro i; rw [ae_iff]
  rw [show {ω | ¬ L ω z i < ⊤} = (fun ω ↦ L ω z i) ⁻¹' {⊤} by ext ω; simp [not_lt, top_le_iff],
    (hfrog.identDistrib_L z i).measure_mem_eq (MeasurableSet.of_discrete (s := {⊤}))]
  exact h0_null

/-- Under `walkLaw 0`, the probability of taking `k` consecutive `-1` steps is `(1/2)^k`. -/
theorem walkLaw_all_left_steps_prob (k : ℕ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)
      {w : ℕ → ℤ | ∀ n ≤ k, w n = -(n : ℤ)} = ENNReal.ofReal (1 / 2) ^ k := by
  let μ := walkLaw 0
  have _ : IsProbabilityMeasure μ := inferInstance
  induction k with
  | zero =>
      rw [pow_zero, measure_congr (s := {w : ℕ → ℤ | ∀ n ≤ 0, w n = -(n : ℤ)}) (t := Set.univ)
        ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel 0).mono fun w h ↦ by
          simp [h]), measure_univ]
  | succ k ih =>
      let B : Set (ℕ → ℤ) := {w : ℕ → ℤ | ∀ n ≤ k, w n = -(n : ℤ)}
      have hinter : {w : ℕ → ℤ | ∀ n ≤ k + 1, w n = -(n : ℤ)} =
          B ∩ (fun w : ℕ → ℤ ↦ w (k + 1)) ⁻¹' {-(k + 1 : ℤ)} := by
        ext w; simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        refine ⟨fun h ↦ ⟨fun n hn ↦ h n (Nat.le_succ_of_le hn), by simpa using h (k + 1) le_rfl⟩,
          fun ⟨hB, hk⟩ n hn ↦ ?_⟩
        rcases Nat.of_le_succ hn with hn' | rfl; exacts [hB n hn', by simpa using hk]
      have hB_meas : MeasurableSet[MeasureTheory.Filtration.piLE k] B := by
        rw [MeasureTheory.Filtration.piLE_eq_comap_prefix]
        refine ⟨{u : Fin (k + 1) → ℤ | ∀ i : Fin (k + 1), u i = -(i.1 : ℤ)},
          MeasurableSet.of_discrete, ?_⟩
        ext w; simp only [B, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h n hn ↦ h ⟨n, Nat.lt_succ_of_le hn⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
      rw [hinter, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac (0 : ℤ))
        walkKernel k hB_meas (measurableSet_singleton _)]
      have hcongr : ∫⁻ w in B, walkKernel (w k) {-(k + 1 : ℤ)} ∂μ =
          ∫⁻ _ in B, ENNReal.ofReal (1 / 2) ∂μ := by
        refine setLIntegral_congr_fun
          ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℤ)).le k B hB_meas) fun w hw ↦ ?_
        have hwk : w k = -(k : ℤ) := hw k le_rfl
        rw [show -(k + 1 : ℤ) = w k - 1 by omega, walkKernel,
          TauCeti.Probability.integerWalk_apply_sub_one]; norm_num
      rw [hcongr, setLIntegral_const, ih, pow_succ, mul_comm]

/-- In any frog process with `P(L_{0,0} = ∞) = 0`, the rightward spreader radius at `0`
vanishes with positive probability. -/
theorem frogProcess_prob_rightDisp_zero_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hL_fin : P {ω | L ω 0 0 = ⊤} = 0) :
    0 < P.real {ω | spreaderRadius (η ω) (fun z i ↦ frogRightDisp (L ω) (S ω) z i) 0 = 0} := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : ℕ, 0 < P {ω | η ω 0 = k₀} := by
    by_contra! hall
    have h1 := measure_iUnion (μ := P) (f := fun k : ℕ ↦ {ω | η ω 0 = k})
      (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (Eq.symm h1 |>.trans h2))
      (fun k ↦ hfrog.measurable_η 0 (measurableSet_singleton k))
    rw [show (⋃ k : ℕ, {ω | η ω 0 = k}) = Set.univ by ext ω; simp, measure_univ] at h1
    simp [fun k ↦ nonpos_iff_eq_zero.mp (hall k)] at h1
  obtain ⟨m₀, hm₀_pos⟩ : ∃ m₀ : ℕ, 0 < P {ω | L ω 0 0 = (m₀ : ℕ∞)} := by
    by_contra! hall
    have h1 := measure_iUnion (μ := P) (f := fun m : ℕ ↦ {ω | L ω 0 0 = (m : ℕ∞)})
      (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hij (ENat.natCast_inj.mp (Eq.symm h1 |>.trans h2)))
      (fun m ↦ hfrog.measurable_L 0 0 (measurableSet_singleton (m : ℕ∞)))
    rw [show (⋃ m : ℕ, {ω | L ω 0 0 = (m : ℕ∞)}) = ((fun ω ↦ L ω 0 0) ⁻¹' {⊤})ᶜ by
        ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage,
          Set.mem_singleton_iff]; cases L ω 0 0 <;> simp,
      prob_compl_eq_one_sub (hfrog.measurable_L 0 0 (measurableSet_singleton ⊤)),
      show P ((fun ω ↦ L ω 0 0) ⁻¹' {⊤}) = P {ω | L ω 0 0 = ⊤} from rfl, hL_fin, tsub_zero] at h1
    simp [fun m ↦ nonpos_iff_eq_zero.mp (hall m)] at h1
  let A_η : Set Ω := {ω | η ω 0 = k₀}
  let B : ℕ → Set Ω := fun i ↦ {ω | L ω 0 i = (m₀ : ℕ∞) ∧ ∀ n ≤ m₀, S ω 0 i n = -(n : ℤ)}
  let E : Set Ω := A_η ∩ ⋂ i ∈ Finset.range k₀, B i
  have hE_sub : E ⊆
      {ω | spreaderRadius (η ω) (fun z i ↦ frogRightDisp (L ω) (S ω) z i) 0 = 0} := by
    rintro ω ⟨hη0, hB⟩
    change η ω 0 = k₀ at hη0
    simp only [Set.mem_ofPred_eq, spreaderRadius_apply]
    rw [hη0]
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) bot_le
    obtain ⟨hL_eq, hS_left⟩ := Set.mem_iInter₂.mp hB i hi
    have hS0 : S ω 0 i 0 = 0 := by simpa using hS_left 0 (Nat.zero_le m₀)
    by_contra! hpos
    obtain ⟨n, hnL, hnS⟩ := (le_frogRightDisp_iff hS0 1).mp (Order.one_le_iff_pos.mpr hpos)
    rw [hL_eq, ENat.natCast_le_natCast] at hnL; rw [hS_left n hnL] at hnS; omega
  let W_S : Set (ℕ → ℤ) := {w : ℕ → ℤ | ∀ n ≤ m₀, w n = -(n : ℤ)}
  have hWS_meas : MeasurableSet W_S := by
    rw [show W_S = ⋂ n ∈ Finset.Iic m₀, (fun w : ℕ → ℤ ↦ w n) ⁻¹' {-(n : ℤ)} by ext w; simp [W_S]]
    exact Finset.measurableSet_biInter (Finset.Iic m₀) fun n _ ↦
      (measurable_pi_apply n) (measurableSet_singleton (-(n : ℤ)))
  let C_B : Set (ℕ∞ × (ℕ → ℤ)) := {(m₀ : ℕ∞)} ×ˢ W_S
  have hCB_meas : MeasurableSet C_B := (measurableSet_singleton (m₀ : ℕ∞)).prod hWS_meas
  have hB_pre : ∀ i : ℕ, B i = (fun ω ↦ (L ω 0 i, fun n ↦ S ω 0 i n)) ⁻¹' C_B := fun i ↦ by
    ext ω; simp [B, C_B, W_S]
  have hE_meas_right : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (L ω, S ω)) inferInstance]
      (⋂ i ∈ Finset.range k₀, B i) :=
    Finset.measurableSet_biInter (Finset.range k₀) fun i _ ↦
      ⟨(fun p : (ℤ → ℕ → ℕ∞) × (ℤ → ℕ → ℕ → ℤ) ↦ (p.1 0 i, fun n ↦ p.2 0 i n)) ⁻¹' C_B,
        (((measurable_pi_apply i).comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
          (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply 0).comp measurable_snd)))) hCB_meas, (hB_pre i).symm⟩
  have hPB_pos : ∀ i : ℕ, 0 < P (B i) := fun i ↦ by
    have hind_i : IndepFun (fun ω ↦ L ω 0 i) (fun ω n ↦ S ω 0 i n) P :=
      (hfrog.indep_ηL_S.comp measurable_snd measurable_id).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply 0) :
          Measurable fun f : ℤ → ℕ → ℕ∞ ↦ f 0 i)
        ((measurable_pi_apply i).comp (measurable_pi_apply 0) :
          Measurable fun s : ℤ → ℕ → ℕ → ℤ ↦ s 0 i)
    have hL_eq : P {ω | L ω 0 i = (m₀ : ℕ∞)} = P {ω | L ω 0 0 = (m₀ : ℕ∞)} :=
      (hfrog.identDistrib_L 0 i).measure_mem_eq (MeasurableSet.of_discrete (s := {(m₀ : ℕ∞)}))
    rw [show P (B i) = P {ω | L ω 0 i = (m₀ : ℕ∞)} *
        P {ω | ∀ n ≤ m₀, S ω 0 i n = -(n : ℤ)} from
      hind_i.measure_inter_preimage_eq_mul {(m₀ : ℕ∞)} W_S (measurableSet_singleton _) hWS_meas,
      hL_eq,
      show P {ω | ∀ n ≤ m₀, S ω 0 i n = -(n : ℤ)} = P ((fun ω n ↦ S ω 0 i n) ⁻¹' W_S) from rfl,
      ← Measure.map_apply_of_aemeasurable (hfrog.hasLaw_S 0 i).aemeasurable hWS_meas,
      (hfrog.hasLaw_S 0 i).map_eq, walkLaw_all_left_steps_prob m₀]
    exact ENNReal.mul_pos hm₀_pos.ne' (pow_ne_zero m₀ (by norm_num))
  have hPE_pos : 0 < P E := by
    have hind_0 : iIndepFun (fun i : ℕ ↦ fun ω ↦ (L ω 0 i, fun n ↦ S ω 0 i n)) P :=
      (frogProcess_iIndepFun_LS hfrog).precomp (g := fun i : ℕ ↦ ((0 : ℤ), i))
        fun _ _ h ↦ (Prod.mk.inj h).2
    have hE_ind : P (A_η ∩ ⋂ i ∈ Finset.range k₀, B i) =
        P A_η * P (⋂ i ∈ Finset.range k₀, B i) :=
      (frogProcess_indep_η_LS hfrog).meas_inter ⟨(fun f : ℤ → ℕ ↦ f 0) ⁻¹' {k₀},
        (measurable_pi_apply 0) (measurableSet_singleton k₀), rfl⟩ hE_meas_right
    have hB_prod : P (⋂ i ∈ Finset.range k₀, B i) = ∏ i ∈ Finset.range k₀, P (B i) :=
      hind_0.meas_biInter (fun i _ ↦ ⟨C_B, hCB_meas, (hB_pre i).symm⟩)
    rw [show E = A_η ∩ ⋂ i ∈ Finset.range k₀, B i from rfl, hE_ind, hB_prod]
    exact ENNReal.mul_pos hk₀_pos.ne' (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hPB_pos i).ne')
  exact ENNReal.toReal_pos (hPE_pos.trans_le (measure_mono hE_sub)).ne' (measure_ne_top P _)

private theorem frogVisitedAt_reach_add {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    {x : ℤ} {r i k : ℕ} (hS0 : S x i 0 = x)
    (hact : frogActivationTime η L S x = (r : ℕ∞)) (hi : i < η x) (hk : (k : ℕ∞) ≤ L x i) :
    S x i k ∈ frogVisitedAt η L S (r + k) := by
  have hfirst := frogActivationTime_eq_natCast_iff.mp hact
  cases k with
  | zero => simpa [hS0] using hfirst.1
  | succ k =>
      rw [show r + (k + 1) = (r + k) + 1 by omega, frogVisitedAt_succ]; right
      exact ⟨x, r, by omega, hfirst, i, hi,
        by simpa [show r + k + 1 - r = k + 1 by omega] using hk,
        by simp [show r + k + 1 - r = k + 1 by omega]⟩

/-- Visiting infinitely many distinct vertices implies survival at all times. -/
theorem infinite_frogVisited_imp_frogSurvives {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} :
    (⋃ t : ℕ, frogVisitedAt η L S t).Infinite → FrogSurvives η L S := by
  intro hinf; by_contra hnot
  simp only [frogSurvives_iff, Set.not_nonempty_iff_eq_empty, not_forall] at hnot
  obtain ⟨t, hemp⟩ := hnot
  have hstab : ∀ k : ℕ, frogVisitedAt η L S (t + k) = frogVisitedAt η L S t := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [show t + (k + 1) = (t + k) + 1 by omega, frogVisitedAt_succ, ih]
        refine Set.union_eq_left.mpr ?_
        rintro y ⟨x, r, hrk, ⟨hxr, hfirst⟩, i, hi, hrL, _⟩
        have hrt : r ≤ t := by
          by_contra! htr; exact hfirst t htr ((ih ▸ frogVisitedAt_mono η L S hrk) hxr)
        have hact : frogActivationTime η L S x = (r : ℕ∞) :=
          frogActivationTime_eq_natCast_iff.mpr ⟨hxr, hfirst⟩
        have hmem : (x, i) ∈ frogActiveParticlesAt η L S t := mem_frogActiveParticlesAt_iff.mpr
          ⟨hi, hact ▸ ENat.natCast_le_natCast.mpr hrt,
            ((ENat.natCast_le_natCast.mpr (by omega : t ≤ r + (t + k + 1 - r))).trans
              (by rw [Nat.cast_add]; exact hact ▸ add_le_add_right hrL (r : ℕ∞)))⟩
        rw [hemp] at hmem; exact False.elim hmem
  refine hinf ((finite_frogVisitedAt η L S t).subset (Set.iUnion_subset fun s ↦ ?_))
  by_cases hst : s ≤ t
  · exact frogVisitedAt_mono η L S hst
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hst); rw [hstab k]

/-- Percolation of the uni-directional firework process `FW(I^→)` implies survival of
`FM(ℤ, L, η)`. -/
theorem fwPercolates_imp_frogSurvives {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    (hS0 : ∀ x i, S x i 0 = x)
    (hnn : ∀ x i, IsNearestNeighborWalk (fun n ↦ S x i n - x))
    (hfw : FwPercolates (spreaderRadius η (frogRightDisp L S))) :
    FrogSurvives η L S := by
  refine infinite_frogVisited_imp_frogSurvives ?_
  let I := spreaderRadius η (frogRightDisp L S)
  refine ((fwPercolates_iff I).mp hfw).mono (Set.iUnion_subset fun n ↦ ?_)
  induction n with
  | zero => intro z hz; rw [fwAware_zero, Set.mem_singleton_iff] at hz; subst hz
            exact Set.mem_iUnion.mpr ⟨0, by simp⟩
  | succ n ih =>
      rw [fwAware_succ]; refine Set.union_subset ih fun z hz ↦ ?_
      rw [fwNewAware_succ, Set.mem_iUnion₂] at hz; obtain ⟨u, hu, _, huz, hle⟩ := hz
      obtain ⟨t_u, htu⟩ := Set.mem_iUnion.mp (ih (fwNewAware_subset_fwAware I n hu))
      rw [show I u = (Finset.range (η u)).sup (frogRightDisp L S u) from
        spreaderRadius_apply _ _ _] at hle
      have hI_pos : (0 : ℕ∞) < (Finset.range (η u)).sup (frogRightDisp L S u) :=
        lt_of_lt_of_le zero_lt_one
          ((ENat.natCast_le_natCast.mpr (by omega : 1 ≤ (z - u).toNat)).trans hle)
      have hne : (Finset.range (η u)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty] at hI_pos
        exact not_lt_bot hI_pos
      obtain ⟨i, hi_mem, hi_eq⟩ :=
        Finset.exists_mem_eq_sup (Finset.range (η u)) hne (frogRightDisp L S u)
      obtain ⟨m, hmL, hzm⟩ := (le_frogRightDisp_iff (hS0 u i) (z - u).toNat).mp (hi_eq ▸ hle)
      obtain ⟨k, _, hkm, hzk⟩ := nn_walk_mem_Icc_of_le (hnn u i) (Nat.zero_le m)
        (by rw [hS0 u i]; exact huz) (by omega : z ≤ S u i m)
      lift frogActivationTime η L S u to ℕ using
        (frogActivationTime_lt_top_iff.mpr ⟨t_u, htu⟩).ne with r hr
      exact Set.mem_iUnion.mpr ⟨r + k, hzk ▸ frogVisitedAt_reach_add (hS0 u i) hr.symm
        (Finset.mem_range.mp hi_mem) ((ENat.natCast_le_natCast.mpr hkm).trans hmL)⟩

/-- Survival of `FM(ℤ, L, η)` with finite lifetimes implies percolation of the
bi-directional firework process `BFW(I^*)`. -/
theorem frogSurvives_imp_bfwPercolates {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    (hL_fin : ∀ x i, L x i < ⊤) (hS0 : ∀ x i, S x i 0 = x)
    (hsurv : FrogSurvives η L S) :
    BfwPercolates (spreaderRadius η (frogMaxDisp L S)) := by
  have hperc := (frogSurvives_iff_orientedPercolates hS0 (fun x i _ ↦ hL_fin x i)).mp hsurv
  rw [frogOrientedPercolates_iff] at hperc; obtain ⟨z, hinj, hz0, hstep⟩ := hperc
  refine bfwPath_imp_bfwPercolates ⟨z, hinj, hz0, fun n ↦ ?_⟩
  obtain ⟨i, hi, m, hmL, hzm⟩ := mem_frogReachSet_iff.mp (hstep n)
  rw [mem_bfwBall_iff, spreaderRadius_apply]
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.mpr hi))
  rw [le_frogMaxDisp_iff]; by_cases hsign : 0 ≤ z (n + 1) - z n
  · exact Or.inl ((le_frogRightDisp_iff (hS0 (z n) i) _).mpr
      ⟨m, hmL, by rw [hzm]; exact le_of_eq (Int.ofNat_natAbs_of_nonneg hsign)⟩)
  · have hneg := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hsign)
    exact Or.inr ((le_frogLeftDisp_iff (hS0 (z n) i) _).mpr ⟨m, hmL, by rw [hzm]; omega⟩)

/-- At every time `t`, the visited set `frogVisitedAt η L S t` is a contiguous interval in `ℤ`. -/
theorem frogVisitedAt_interval_of_nn {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    (hS0 : ∀ x i, S x i 0 = x)
    (hnn : ∀ x i, IsNearestNeighborWalk (fun n ↦ S x i n - x))
    (t : ℕ) {a b y : ℤ} :
    a ∈ frogVisitedAt η L S t → b ∈ frogVisitedAt η L S t → a ≤ y → y ≤ b →
      y ∈ frogVisitedAt η L S t := by
  have hzero_seg : ∀ s : ℕ, ∀ z ∈ frogVisitedAt η L S s, ∀ w : ℤ,
      ((0 ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ 0)) → w ∈ frogVisitedAt η L S s := fun s ↦ by
    induction s with
    | zero => intro z hz w hw; rw [frogVisitedAt_zero, Set.mem_singleton_iff] at hz; subst hz
              rcases hw with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [show w = 0 by omega]
    | succ s ih =>
        intro z hz w hw; rw [frogVisitedAt_succ] at hz
        rcases hz with hzs | ⟨x, r, hrs, ⟨hxr, hfirst⟩, i, hi, hrL, hxz⟩
        · exact frogVisitedAt_mono η L S (Nat.le_succ s) (ih z hzs w hw)
        · by_cases hwx : (0 ≤ w ∧ w ≤ x) ∨ (x ≤ w ∧ w ≤ 0)
          · exact frogVisitedAt_mono η L S (Nat.le_succ s)
              (ih x (frogVisitedAt_mono η L S hrs hxr) w hwx)
          · have hstep_mem : ∀ m ≤ s + 1 - r, S x i m ∈ frogVisitedAt η L S (s + 1) := fun m hm ↦
              frogVisitedAt_mono η L S (by omega) (frogVisitedAt_reach_add (hS0 x i)
                (frogActivationTime_eq_natCast_iff.mpr ⟨hxr, hfirst⟩) hi
                ((ENat.natCast_le_natCast.mpr hm).trans hrL))
            by_cases hwz : w = z
            · exact hwz ▸ hxz ▸ hstep_mem (s + 1 - r) le_rfl
            · rcases (by omega : (x < w ∧ w ≤ z) ∨ (z ≤ w ∧ w < x)) with
                ⟨hxw, hwz'⟩ | ⟨hzw', hwx'⟩
              · obtain ⟨m, _, hm_le, hwm⟩ := nn_walk_mem_Icc_of_le (hnn x i)
                  (Nat.zero_le (s + 1 - r)) (by rw [hS0 x i]; exact hxw) (hxz ▸ hwz')
                exact hwm ▸ hstep_mem m hm_le
              · obtain ⟨m, _, hm_le, hwm⟩ := nn_walk_mem_Icc_of_ge (hnn x i)
                  (Nat.zero_le (s + 1 - r)) (by rw [hS0 x i]; exact hwx') (hxz ▸ hzw')
                exact hwm ▸ hstep_mem m hm_le
  intro ha hb hay hyb; by_cases hy0 : 0 ≤ y
  · exact hzero_seg t b hb y (Or.inl ⟨hy0, hyb⟩)
  · exact hzero_seg t a ha y (Or.inr ⟨hay, le_of_not_ge hy0⟩)

/-- Survival of `FM(ℤ, L, η)` with unbounded nearest-neighbor walks implies that either all
non-negative integers or all non-positive integers are eventually visited. -/
theorem frogSurvives_forall_pos_or_neg_visited {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} (hsurv : FrogSurvives η L S) (hS0 : ∀ x i, S x i 0 = x)
    (hnn : ∀ x i, IsNearestNeighborWalk (fun n ↦ S x i n - x))
    (hunb : ∀ x i (K : ℕ), (∃ t, (K : ℤ) ≤ S x i t - x) ∧ (∃ t, (K : ℤ) ≤ x - S x i t)) :
    (∀ x : ℕ, (x : ℤ) ∈ ⋃ t : ℕ, frogVisitedAt η L S t) ∨
      (∀ x : ℕ, -(x : ℤ) ∈ ⋃ t : ℕ, frogVisitedAt η L S t) := by
  have hinf : (⋃ t : ℕ, frogVisitedAt η L S t).Infinite := by
    intro hfin
    by_cases hex_top : ∃ x ∈ ⋃ t : ℕ, frogVisitedAt η L S t, ∃ i < η x, L x i = ⊤
    · obtain ⟨x, hx_vis, i, hi, htop⟩ := hex_top
      obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.mp hx_vis
      lift frogActivationTime η L S x to ℕ using
        (frogActivationTime_lt_top_iff.mpr ⟨t₀, ht₀⟩).ne with r hr
      obtain ⟨t, ht⟩ := (hunb x i ((hfin.toFinset.sup fun z : ℤ ↦ z.natAbs) + x.natAbs + 1)).1
      have hmem : S x i t ∈ ⋃ s : ℕ, frogVisitedAt η L S s :=
        Set.mem_iUnion.mpr ⟨r + t, frogVisitedAt_reach_add (hS0 x i) hr.symm hi (htop ▸ le_top)⟩
      have hle := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) (hfin.mem_toFinset.mpr hmem)
      omega
    · push Not at hex_top; rw [frogSurvives_iff] at hsurv
      let M : ℕ := hfin.toFinset.sup fun x ↦
        (frogActivationTime η L S x).toNat + (Finset.range (η x)).sup fun i ↦ (L x i).toNat
      obtain ⟨⟨x, i⟩, hp⟩ := hsurv (M + 1)
      obtain ⟨hi, hact_le, ht_le⟩ := mem_frogActiveParticlesAt_iff.mp hp
      have hx_vis : x ∈ ⋃ t : ℕ, frogVisitedAt η L S t := by
        obtain ⟨t, ht⟩ := frogActivationTime_lt_top_iff.mp
          (hact_le.trans_lt (ENat.natCast_lt_top (M + 1)))
        exact Set.mem_iUnion.mpr ⟨t, ht⟩
      have hact_ne : frogActivationTime η L S x ≠ ⊤ :=
        (hact_le.trans_lt (ENat.natCast_lt_top (M + 1))).ne
      rw [show frogActivationTime η L S x + L x i =
          (((frogActivationTime η L S x).toNat + (L x i).toNat : ℕ) : ℕ∞) by
        rw [Nat.cast_add, ENat.natCast_toNat hact_ne, ENat.natCast_toNat (hex_top x hx_vis i hi)],
        ENat.natCast_le_natCast] at ht_le
      have h1 : (L x i).toNat ≤ (Finset.range (η x)).sup fun j ↦ (L x j).toNat :=
        Finset.le_sup (f := fun j ↦ (L x j).toNat) (Finset.mem_range.mpr hi)
      have h2 := Finset.le_sup (f := fun u ↦ (frogActivationTime η L S u).toNat +
        (Finset.range (η u)).sup fun j ↦ (L u j).toNat) (hfin.mem_toFinset.mpr hx_vis)
      omega
  by_contra hnot; rw [not_or] at hnot; obtain ⟨h1, h2⟩ := hnot; rw [not_forall] at h1 h2
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := And.intro h1 h2
  simp only [Set.mem_iUnion, not_exists] at hx₁ hx₂
  refine hinf ((Set.finite_Icc (-(x₂ : ℤ)) (x₁ : ℤ)).subset fun z hz ↦ ?_)
  obtain ⟨t, hzt⟩ := Set.mem_iUnion.mp hz
  have h0t : (0 : ℤ) ∈ frogVisitedAt η L S t := frogVisitedAt_mono η L S (Nat.zero_le t) (by simp)
  exact ⟨by by_contra! hlt; exact hx₂ t (frogVisitedAt_interval_of_nn hS0 hnn t hzt h0t hlt.le
      (by omega)),
    by by_contra! hgt; exact hx₁ t (frogVisitedAt_interval_of_nn hS0 hnn t h0t hzt
      (by omega) hgt.le)⟩

/-- If every `x : ℕ` is visited and infinitely many `x ≥ 1` have `η x ≥ 1` and
`D^←_{x,0} ≥ x`, then vertex `0` is visited infinitely often. -/
theorem frogRootVisits_top_of_pos_frequently {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} (hpos : ∀ x : ℕ, (x : ℤ) ∈ ⋃ t : ℕ, frogVisitedAt η L S t)
    (hS0 : ∀ x i, S x i 0 = x) (hnn : ∀ x i, IsNearestNeighborWalk (fun n ↦ S x i n - x))
    (hinf : Set.Infinite {x : ℕ | 1 ≤ x ∧ 1 ≤ η (x : ℤ) ∧
      (x : ℕ∞) ≤ frogLeftDisp L S (x : ℤ) 0}) :
    frogRootVisits η L S = ⊤ := by
  classical
  rw [frogRootVisits_def, Set.encard_eq_top_iff]
  let B := {x : ℕ | 1 ≤ x ∧ 1 ≤ η (x : ℤ) ∧ (x : ℕ∞) ≤ frogLeftDisp L S (x : ℤ) 0}
  have hex : ∀ x : B, ∃ n : ℕ, (n : ℕ∞) ≤ L (x.1 : ℤ) 0 ∧ S (x.1 : ℤ) 0 n = 0 := by
    rintro ⟨x, hx1, _, hdisp⟩
    obtain ⟨m, hmL, hxm⟩ := (le_frogLeftDisp_iff (hS0 (x : ℤ) 0) x).mp hdisp
    obtain ⟨n, _, hnm, hn0⟩ := nn_walk_mem_Icc_of_ge (hnn (x : ℤ) 0) (Nat.zero_le m)
      (by rw [hS0 (x : ℤ) 0]; omega) (by omega : S (x : ℤ) 0 m ≤ 0)
    exact ⟨n, (ENat.natCast_le_natCast.mpr hnm).trans hmL, hn0⟩
  have : Infinite B := hinf.to_subtype
  refine (Set.infinite_range_of_injective (f := fun x : B ↦ ((x.1 : ℤ), 0, (hex x).choose))
    fun a b hab ↦ Subtype.ext (Int.ofNat.inj (congrArg Prod.fst hab))).mono ?_
  rintro _ ⟨⟨x, hx1, hηx, hdisp⟩, rfl⟩
  exact ⟨hηx, frogActivationTime_lt_top_iff.mpr (Set.mem_iUnion.mp (hpos x)),
    (hex ⟨x, hx1, hηx, hdisp⟩).choose_spec.1, (hex ⟨x, hx1, hηx, hdisp⟩).choose_spec.2⟩

/-- If every `-x` (`x : ℕ`) is visited and infinitely many `x ≥ 1` have `η (-x) ≥ 1` and
`D^→_{-x,0} ≥ x`, then vertex `0` is visited infinitely often. -/
theorem frogRootVisits_top_of_neg_frequently {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} (hneg : ∀ x : ℕ, -(x : ℤ) ∈ ⋃ t : ℕ, frogVisitedAt η L S t)
    (hS0 : ∀ x i, S x i 0 = x) (hnn : ∀ x i, IsNearestNeighborWalk (fun n ↦ S x i n - x))
    (hinf : Set.Infinite {x : ℕ | 1 ≤ x ∧ 1 ≤ η (-(x : ℤ)) ∧
      (x : ℕ∞) ≤ frogRightDisp L S (-(x : ℤ)) 0}) :
    frogRootVisits η L S = ⊤ := by
  classical
  rw [frogRootVisits_def, Set.encard_eq_top_iff]
  let B := {x : ℕ | 1 ≤ x ∧ 1 ≤ η (-(x : ℤ)) ∧ (x : ℕ∞) ≤ frogRightDisp L S (-(x : ℤ)) 0}
  have hex : ∀ x : B, ∃ n : ℕ, (n : ℕ∞) ≤ L (-(x.1 : ℤ)) 0 ∧ S (-(x.1 : ℤ)) 0 n = 0 := by
    rintro ⟨x, hx1, _, hdisp⟩
    obtain ⟨m, hmL, hxm⟩ := (le_frogRightDisp_iff (hS0 (-(x : ℤ)) 0) x).mp hdisp
    obtain ⟨n, _, hnm, hn0⟩ := nn_walk_mem_Icc_of_le (hnn (-(x : ℤ)) 0) (Nat.zero_le m)
      (by rw [hS0 (-(x : ℤ)) 0]; omega) (by omega : 0 ≤ S (-(x : ℤ)) 0 m)
    exact ⟨n, (ENat.natCast_le_natCast.mpr hnm).trans hmL, hn0⟩
  have : Infinite B := hinf.to_subtype
  refine (Set.infinite_range_of_injective (f := fun x : B ↦ (-(x.1 : ℤ), 0, (hex x).choose))
    fun a b hab ↦ Subtype.ext (Int.ofNat.inj (neg_inj.mp (congrArg Prod.fst hab)))).mono ?_
  rintro _ ⟨⟨x, hx1, hηx, hdisp⟩, rfl⟩
  exact ⟨hηx, frogActivationTime_lt_top_iff.mpr (Set.mem_iUnion.mp (hneg x)),
    (hex ⟨x, hx1, hηx, hdisp⟩).choose_spec.1, (hex ⟨x, hx1, hηx, hdisp⟩).choose_spec.2⟩

end Papers.arxiv_2503_09766
