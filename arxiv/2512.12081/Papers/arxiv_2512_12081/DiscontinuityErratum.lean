module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12081.CongestionGame

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congestion Game Continuity Erratum Counterexample and Non-Vacuity Witness

This module establishes two complementary results for the congestion game model in
`Papers.arxiv_2512_12081.CongestionGame`:

1. **Compiled-source erratum counterexample**: on a genuine two-link parallel `TauCeti.SimplePath`
   network with unit non-charging demand and monotone non-decreasing, step-discontinuous link
   delays (`0` on `[0, 1/2)` and `2` on `[1/2, ∞)` on one link, constant `1` on the second link),
   every `extendedPotential` minimizer splits the flow `(1/2, 1/2)` yet is **not** a Wardrop
   equilibrium, and **no** feasible Wardrop equilibrium exists. This shows that continuity (or
   left-continuity) of `d_l` is a necessary side condition for Theorem 1
   and Lemma 1 in `arXiv:2512.12081v1`.
2. **Three-vertex non-vacuity witness**: under monotone continuous delays, positive demands across
   all three agent categories (`F1`, `F2`, `F3`), and positive charging benefit, the hypotheses of
   `exists_wardropEquilibrium` are jointly satisfied and produce a Wardrop equilibrium and global
   potential minimizer with strictly positive total delay.

## Main declarations

- **Discontinuity erratum counterexamples**:
  `Papers.arxiv_2512_12081.ParLink`, `Papers.arxiv_2512_12081.TwoParHom`,
  `Papers.arxiv_2512_12081.jumpLinkDelay`,
  `Papers.arxiv_2512_12081.exists_isMinOn_not_isWardropEquilibrium_of_discontinuous`,
  `Papers.arxiv_2512_12081.exists_no_wardropEquilibrium_of_discontinuous`.
- **Three-vertex joint non-vacuity witness**:
  `Papers.arxiv_2512_12081.exists_nontrivial_wardropEquilibrium_fin3`.

## Source correspondence

Corresponds to Theorem 1 (`\label{prop:mainprop}`, lines 234–241) and Lemma 1 (lines 244–250) in
Section II-A of `2025_version.tex` (`arXiv:2512.12081v1`).

## Formalization Notes

Theorem 1 and Lemma 1 state only non-decreasing link delays `d_l`. When
`d_l` has an upward jump discontinuity at `x = 1/2`, the minimizer of `extendedPotential` fails
the Wardrop equilibrium condition and no Wardrop equilibrium exists.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Compiled-source counterexample: step-discontinuous monotone link delays -/

section DiscontinuityCounterexample

/-- Binary index distinguishing two parallel directed links from `0` to `1` in `Fin 2`. -/
inductive ParLink where
  | e1
  | e2
  deriving DecidableEq, Repr

/-- Explicit equivalence between `ParLink` and `Fin 2`. -/
def parLinkEquivFin2 : ParLink ≃ Fin 2 where
  toFun | .e1 => 0 | .e2 => 1
  invFun | ⟨0, _⟩ => .e1 | ⟨1, _⟩ => .e2
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ParLink := Fintype.ofEquiv (Fin 2) parLinkEquivFin2.symm

/-- Arrow family on `Fin 2` with two parallel directed links `.e1` and `.e2` from `0` to `1`. -/
def TwoParHom (u v : Fin 2) : Type :=
  if u = 0 ∧ v = 1 then ParLink else Empty

instance instDecidableEqTwoParHom (u v : Fin 2) : DecidableEq (TwoParHom u v) := by
  dsimp [TwoParHom]; split_ifs <;> infer_instance

instance instFintypeTwoParHom (u v : Fin 2) : Fintype (TwoParHom u v) := by
  dsimp [TwoParHom]; split_ifs <;> infer_instance

/-- Monotone non-decreasing, step-discontinuous link delay on `TwoParHom`: `0` for `x < 1/2` and
`2` for `1/2 ≤ x` on link `.e1`, and constant `1` on link `.e2`. -/
noncomputable def jumpLinkDelay : LinkDelay TwoParHom
  | 0, 1, e, x => match e with | .e1 => if x < 1 / 2 then 0 else 2 | .e2 => 1
  | _, _, _, _ => 0

/-- Constant zero charger delay for the parallel-link counterexample. -/
def jumpChargerDelay : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0

/-- Constant zero benefit vector for the parallel-link counterexample. -/
def jumpBenefit : Fin 1 → ℝ := fun _ ↦ 0

/-- Unit `F1` non-charging demand on the parallel-link counterexample (`S = ∅`). -/
def jumpDemand : Fin 1 → AgentCategory → ℝ :=
  fun _ t ↦ match t with | .F1 => 1 | .F2 => 0 | .F3 => 0

private def pe1 : TwoParHom 0 1 := ParLink.e1
private def pe2 : TwoParHom 0 1 := ParLink.e2

private lemma jumpLinkDelay_pe1 (x : ℝ) :
    jumpLinkDelay pe1 x = if x < 1 / 2 then 0 else 2 := rfl

private lemma jumpLinkDelay_pe2 (x : ℝ) :
    jumpLinkDelay pe2 x = 1 := rfl

private def pr1 : Route TwoParHom ∅ 0 1 :=
  .nonCharging (TauCeti.SimplePath.single pe1 (by decide))
private def pr2 : Route TwoParHom ∅ 0 1 :=
  .nonCharging (TauCeti.SimplePath.single pe2 (by decide))

private lemma pr1_def : pr1 = .nonCharging (TauCeti.SimplePath.single pe1 (by decide)) := rfl
private lemma pr2_def : pr2 = .nonCharging (TauCeti.SimplePath.single pe2 (by decide)) := rfl

private lemma par_single_01 (e₁ e₂ : TwoParHom 0 1) :
    TauCeti.Assignment.single e₁ (1 : ℝ) e₂ = if e₂ = e₁ then 1 else 0 := by
  rw [TauCeti.Assignment.single_apply]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]

private lemma pr1_ne_pr2 : pr1 ≠ pr2 := by
  intro h
  have h1 := congrArg (fun r : Route TwoParHom ∅ 0 1 ↦ r.linkWeight pe1) h
  have hL : pr1.linkWeight pe1 = 1 := by
    change TauCeti.walkAssignment ((TauCeti.ArrowWalk.nil 0).cons pe1) (1 : ℝ) pe1 = 1
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
      zero_add, par_single_01]
    rfl
  have hR : pr2.linkWeight pe1 = 0 := by
    change TauCeti.walkAssignment ((TauCeti.ArrowWalk.nil 0).cons pe2) (1 : ℝ) pe1 = 0
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
      zero_add, par_single_01, ite_eq_right fun h ↦ absurd h (by decide)]
  linarith

private lemma walk_twoPar_0_1_eq (w : TauCeti.ArrowWalk TwoParHom 0 1) :
    w = (TauCeti.ArrowWalk.nil 0).cons pe1 ∨ w = (TauCeti.ArrowWalk.nil 0).cons pe2 := by
  cases w with
  | cons w' e =>
      rename_i u
      rcases Nat.lt_succ_iff_lt_or_eq.mp u.2 with hu0 | hu1
      · have hu : u = 0 := Fin.ext (Nat.lt_one_iff.mp hu0)
        subst hu
        cases w' with
        | nil => cases e with | e1 => exact Or.inl rfl | e2 => exact Or.inr rfl
        | @cons b _ _ e' =>
            rcases Nat.lt_succ_iff_lt_or_eq.mp b.2 with hb0 | hb1
            · have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp hb0); subst hb
              exact Empty.elim (by simpa [TwoParHom] using e')
            · have hb : b = 1 := Fin.ext hb1; subst hb
              exact Empty.elim (by simpa [TwoParHom] using e')
      · have hu : u = 1 := Fin.ext hu1
        subst hu
        exact Empty.elim (by simpa [TwoParHom] using e)

private lemma route_twoPar_eq (r : Route TwoParHom ∅ 0 1) : r = pr1 ∨ r = pr2 := by
  cases r with
  | nonCharging p =>
      rcases walk_twoPar_0_1_eq p.1 with h | h
      · exact Or.inl (congrArg Route.nonCharging (Subtype.ext h))
      · exact Or.inr (congrArg Route.nonCharging (Subtype.ext h))
  | charging v _ _ => exact False.elim (Finset.notMem_empty v.1 v.2)

private lemma feasibleRoutes_twoPar_F1 :
    feasibleRoutes TwoParHom ∅ 0 1 .F1 = {pr1, pr2} := by
  ext r; rw [mem_feasibleRoutes, Route.isAllowedFor_F1, Finset.mem_insert, Finset.mem_singleton]
  rcases route_twoPar_eq r with rfl | rfl <;> simp [pr1, pr2]

private lemma jump_sum_links (g : ∀ u v : Fin 2, TwoParHom u v → ℝ) :
    (∑ u : Fin 2, ∑ v : Fin 2, ∑ e : TwoParHom u v, g u v e) =
      g 0 1 pe1 + g 0 1 pe2 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  have he : ∀ {u v : Fin 2}, ¬ (u = 0 ∧ v = 1) →
      (∑ e : TwoParHom u v, g u v e) = 0 := fun {u v} h ↦ by
    have hemp : IsEmpty (TwoParHom u v) := by
      dsimp [TwoParHom]
      rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
      infer_instance
    exact Finset.sum_eq_zero fun e _ ↦ hemp.elim e
  have h01 : (∑ e : TwoParHom 0 1, g 0 1 e) = g 0 1 pe1 + g 0 1 pe2 := by
    have huniv : (Finset.univ : Finset (TwoParHom 0 1)) = {pe1, pe2} := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases e with | e1 => exact Or.inl rfl | e2 => exact Or.inr rfl
    rw [huniv, Finset.sum_pair (by decide)]
  rw [he (by decide), h01, he (by decide), he (by decide)]
  ring

private lemma linkWeight_pe1 (r : Route TwoParHom ∅ 0 1) :
    r.linkWeight pe1 = if r = pr1 then 1 else 0 := by
  rcases route_twoPar_eq r with rfl | rfl
  · change TauCeti.walkAssignment ((TauCeti.ArrowWalk.nil 0).cons pe1) (1 : ℝ) pe1 =
      if pr1 = pr1 then 1 else 0
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
      zero_add, par_single_01]
    rfl
  · rw [ite_eq_right fun h ↦ absurd h pr1_ne_pr2.symm]
    change TauCeti.walkAssignment ((TauCeti.ArrowWalk.nil 0).cons pe2) (1 : ℝ) pe1 = 0
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
      zero_add, par_single_01, ite_eq_right fun h ↦ absurd h (by decide)]

private lemma linkWeight_pe2 (r : Route TwoParHom ∅ 0 1) :
    r.linkWeight pe2 = if r = pr2 then 1 else 0 := by
  rcases route_twoPar_eq r with rfl | rfl
  · rw [ite_eq_right fun h ↦ absurd h pr1_ne_pr2]
    change TauCeti.walkAssignment ((TauCeti.ArrowWalk.nil 0).cons pe1) (1 : ℝ) pe2 = 0
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
      zero_add, par_single_01, ite_eq_right fun h ↦ absurd h (by decide)]
  · change TauCeti.walkAssignment ((TauCeti.ArrowWalk.nil 0).cons pe2) (1 : ℝ) pe2 =
      if pr2 = pr2 then 1 else 0
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
      zero_add, par_single_01]
    rfl

private lemma jump_flow_zero_of_ne_F1 (t : AgentCategory) (ht : t ≠ .F1)
    {f : RouteFlow TwoParHom ∅ (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)}
    (hf : IsFeasibleRouteFlow jumpDemand f) (r : Route TwoParHom ∅ 0 1) :
    f 0 t r = 0 := by
  by_cases hr : r ∈ feasibleRoutes TwoParHom ∅ 0 1 t
  · have hq0 : jumpDemand 0 t = 0 := by cases t <;> simp_all [jumpDemand]
    have hsum : (∑ r' ∈ feasibleRoutes TwoParHom ∅ 0 1 t, f 0 t r') = 0 :=
      (hf.sum_eq 0 t).trans hq0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hf.nonneg 0 t r').mp hsum r hr
  · exact hf.eq_zero_of_notMem 0 t hr

private lemma jump_linkFlow_eval
    {f : RouteFlow TwoParHom ∅ (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)}
    (hf : IsFeasibleRouteFlow jumpDemand f) :
    linkFlowOfRoute f pe1 = f 0 .F1 pr1 ∧ linkFlowOfRoute f pe2 = f 0 .F1 pr2 := by
  have h12 : ∀ e : TwoParHom 0 1,
      linkFlowOfRoute f e = f 0 .F1 pr1 * pr1.linkWeight e + f 0 .F1 pr2 * pr2.linkWeight e := by
    intro e
    rw [linkFlowOfRoute_apply, Fin.sum_univ_one, sum_agentCategory]
    have hF2 : (∑ r ∈ feasibleRoutes TwoParHom ∅ 0 1 .F2, f 0 .F2 r * r.linkWeight e) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [jump_flow_zero_of_ne_F1 .F2 (by decide) hf r, zero_mul]
    have hF3 : (∑ r ∈ feasibleRoutes TwoParHom ∅ 0 1 .F3, f 0 .F3 r * r.linkWeight e) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [jump_flow_zero_of_ne_F1 .F3 (by decide) hf r, zero_mul]
    rw [hF2, hF3, add_zero, add_zero, feasibleRoutes_twoPar_F1, Finset.sum_pair pr1_ne_pr2]
  refine ⟨?_, ?_⟩
  · rw [h12 pe1, linkWeight_pe1 pr1, linkWeight_pe1 pr2]; simp [pr1_ne_pr2.symm]
  · rw [h12 pe2, linkWeight_pe2 pr1, linkWeight_pe2 pr2]; simp [pr1_ne_pr2]

private lemma jumpLinkDelay_monoOn :
    ∀ ⦃u v : Fin 2⦄ (e : TwoParHom u v), MonotoneOn (jumpLinkDelay e) (Set.Ici 0) := by
  intro u v e x _ y _ hxy
  by_cases huv : u = 0 ∧ v = 1
  · rcases huv with ⟨rfl, rfl⟩
    cases e with
    | e1 =>
        change (if x < 1 / 2 then (0 : ℝ) else 2) ≤ if y < 1 / 2 then 0 else 2
        split_ifs <;> linarith
    | e2 => exact le_rfl
  · have hemp : IsEmpty (TwoParHom u v) := by
      dsimp [TwoParHom]
      rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (huv h')]
      infer_instance
    exact hemp.elim e

private lemma integral_jump_e1_le_half {u : ℝ} (hu : 0 ≤ u) (hle : u ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..u, jumpLinkDelay pe1 x) = 0 := by
  calc (∫ x in (0 : ℝ)..u, jumpLinkDelay pe1 x)
      = ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (1 / 2 : ℝ) :=
            MeasureTheory.ae_iff.mpr (by simp)
          filter_upwards [hne] with x hx hmem
          rw [Set.uIoc_of_le hu] at hmem
          have hlt : x < 1 / 2 := lt_of_le_of_ne (hmem.2.trans hle) hx
          simp only [jumpLinkDelay_pe1, hlt, ↓reduceIte]
    _ = 0 := by rw [intervalIntegral.integral_const, smul_zero]

private lemma integral_jump_e1_gt_half {u : ℝ} (hgt : 1 / 2 < u) :
    (∫ x in (0 : ℝ)..u, jumpLinkDelay pe1 x) = 2 * (u - 1 / 2) := by
  have hint : IntervalIntegrable (jumpLinkDelay pe1) MeasureTheory.volume 0 u :=
    ((jumpLinkDelay_monoOn pe1).mono
      (by rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ u)]
          exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have h1 : IntervalIntegrable (jumpLinkDelay pe1) MeasureTheory.volume 0 (1 / 2) :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right hgt.le)
  have h2 : IntervalIntegrable (jumpLinkDelay pe1) MeasureTheory.volume (1 / 2) u :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hgt.le, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_jump_e1_le_half (by norm_num) le_rfl, zero_add]
  have hcongr : (∫ x in (1 / 2 : ℝ)..u, jumpLinkDelay pe1 x) = ∫ _ in (1 / 2 : ℝ)..u, (2 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hgt.le] at hx
    simp only [jumpLinkDelay_pe1, not_lt.mpr hx.1, ↓reduceIte]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma jump_extendedPotential_eval
    {f : RouteFlow TwoParHom ∅ (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)}
    (hf : IsFeasibleRouteFlow jumpDemand f) :
    extendedPotential jumpLinkDelay jumpChargerDelay jumpBenefit f =
      (if f 0 .F1 pr1 ≤ 1 / 2 then 0 else 2 * (f 0 .F1 pr1 - 1 / 2)) + f 0 .F1 pr2 := by
  obtain ⟨hl1, hl2⟩ := jump_linkFlow_eval hf
  rw [extendedPotential_def]
  have hchg : (∑ c : ↥(∅ : Finset (Fin 2)),
      ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c), jumpChargerDelay c.1 x) = 0 := by simp
  have hben : (∑ c : ↥(∅ : Finset (Fin 2)), ∑ i : Fin 1,
      jumpBenefit i * chargerFlowOfRouteByCat f i .F3 c) = 0 := by simp
  rw [hchg, hben, add_zero, sub_zero, jump_sum_links, hl1, hl2]
  congr 1
  · by_cases hle : f 0 .F1 pr1 ≤ 1 / 2
    · simp only [hle, ↓reduceIte]
      exact integral_jump_e1_le_half (hf.nonneg 0 .F1 pr1) hle
    · simp only [hle, ↓reduceIte]
      exact integral_jump_e1_gt_half (lt_of_not_ge hle)
  · have hstep2 : (fun x : ℝ ↦ jumpLinkDelay pe2 x) = fun _ ↦ (1 : ℝ) := rfl
    rw [hstep2, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private noncomputable def jumpMidFlow :
    RouteFlow TwoParHom ∅ (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) :=
  fun _ t r ↦ match t with | .F1 => if r = pr1 ∨ r = pr2 then 1 / 2 else 0 | _ => 0

private lemma jumpMidFlow_isFeasible : IsFeasibleRouteFlow jumpDemand jumpMidFlow := by
  rw [isFeasibleRouteFlow_iff]
  refine ⟨fun i t r ↦ ?_, fun i t r hr ↦ ?_, fun i t ↦ ?_⟩
  · cases t
    · dsimp only [jumpMidFlow]; split_ifs <;> norm_num
    · rfl
    · rfl
  · cases t
    · rw [feasibleRoutes_twoPar_F1, Finset.mem_insert, Finset.mem_singleton] at hr
      dsimp only [jumpMidFlow]; simp [hr]
    · rfl
    · rfl
  · fin_cases i; cases t
    · rw [feasibleRoutes_twoPar_F1, Finset.sum_pair pr1_ne_pr2]
      dsimp only [jumpMidFlow]
      have h1 : (if pr1 = pr1 ∨ pr1 = pr2 then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp
      have h2 : (if pr2 = pr1 ∨ pr2 = pr2 then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp
      rw [h1, h2]
      change (1 / 2 : ℝ) + 1 / 2 = 1
      norm_num
    · simp [jumpMidFlow, jumpDemand]
    · simp [jumpMidFlow, jumpDemand]

private lemma jumpMidFlow_isMinOn :
    IsMinOn (extendedPotential jumpLinkDelay jumpChargerDelay jumpBenefit)
      {g | IsFeasibleRouteFlow jumpDemand g} jumpMidFlow := by
  intro g hg
  change extendedPotential jumpLinkDelay jumpChargerDelay jumpBenefit jumpMidFlow ≤
    extendedPotential jumpLinkDelay jumpChargerDelay jumpBenefit g
  have hmid : extendedPotential jumpLinkDelay jumpChargerDelay jumpBenefit jumpMidFlow = 1 / 2 := by
    rw [jump_extendedPotential_eval jumpMidFlow_isFeasible]
    dsimp only [jumpMidFlow]
    simp [pr1_ne_pr2.symm]
  rw [hmid, jump_extendedPotential_eval hg]
  have hsum : g 0 .F1 pr1 + g 0 .F1 pr2 = 1 := by
    have h := hg.sum_eq 0 .F1
    rw [feasibleRoutes_twoPar_F1, Finset.sum_pair pr1_ne_pr2] at h
    exact h
  split_ifs with hle
  · linarith
  · linarith

/-- **Compiled-source counterexample to Theorem 1 without continuity**:
with monotone non-decreasing, step-discontinuous link delays on a genuine two-link parallel
`TauCeti.SimplePath` network, `jumpMidFlow` minimizes `extendedPotential` over all feasible route
flows yet violates the Wardrop equilibrium inequality (`routeCost pr1 = 2 > 1 = routeCost pr2`). -/
theorem exists_isMinOn_not_isWardropEquilibrium_of_discontinuous :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v)) (_ : ∀ u v, DecidableEq (Q u v))
      (S : Finset (Fin 2)) (O D : Fin 1 → Fin 2) (dLink : LinkDelay Q)
      (dCharger : Fin 2 → ℝ → ℝ) (benefit : Fin 1 → ℝ) (q : Fin 1 → AgentCategory → ℝ)
      (f : RouteFlow Q S O D),
      (∀ u v (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0)) ∧
      (∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0)) ∧
      (∀ i t, 0 ≤ q i t) ∧
      (∀ i t, 0 < q i t → (feasibleRoutes Q S (O i) (D i) t).Nonempty) ∧
      IsFeasibleRouteFlow q f ∧
      IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f ∧
      ¬ IsWardropEquilibrium dLink dCharger benefit f := by
  refine ⟨TwoParHom, instFintypeTwoParHom, instDecidableEqTwoParHom, ∅, (fun _ ↦ 0), (fun _ ↦ 1),
    jumpLinkDelay, jumpChargerDelay, jumpBenefit, jumpDemand, jumpMidFlow,
    jumpLinkDelay_monoOn, (fun c ↦ False.elim (Finset.notMem_empty c.1 c.2)),
    (fun _ t ↦ by cases t <;> norm_num [jumpDemand]),
    (fun i t ht ↦ by
      fin_cases i; cases t
      · exact ⟨pr1, by rw [feasibleRoutes_twoPar_F1]; simp⟩
      · norm_num [jumpDemand] at ht
      · norm_num [jumpDemand] at ht),
    jumpMidFlow_isFeasible, jumpMidFlow_isMinOn, ?_⟩
  intro heq
  have hle := heq 0 .F1 pr1 (by rw [feasibleRoutes_twoPar_F1]; simp)
    pr2 (by rw [feasibleRoutes_twoPar_F1]; simp) (by dsimp only [jumpMidFlow]; norm_num)
  have hc1 : routeCost jumpLinkDelay jumpChargerDelay jumpBenefit jumpMidFlow 0 .F1 pr1 = 2 := by
    rw [routeCost_F1]
    have hchg : (∑ c : ↥(∅ : Finset (Fin 2)),
        pr1.chargerWeight c * jumpChargerDelay c.1 (chargerFlowOfRoute jumpMidFlow c)) = 0 := by
      simp
    rw [hchg, add_zero,
      show (∑ u, ∑ v, ∑ e : TwoParHom u v, pr1.linkWeight e *
          jumpLinkDelay e (linkFlowOfRoute jumpMidFlow e)) =
        pr1.linkWeight pe1 * jumpLinkDelay pe1 (linkFlowOfRoute jumpMidFlow pe1) +
          pr1.linkWeight pe2 * jumpLinkDelay pe2 (linkFlowOfRoute jumpMidFlow pe2) from
        jump_sum_links (fun u v e ↦ pr1.linkWeight e *
          jumpLinkDelay e (linkFlowOfRoute jumpMidFlow e))]
    obtain ⟨hl1, hl2⟩ := jump_linkFlow_eval jumpMidFlow_isFeasible
    rw [hl1, linkWeight_pe1 pr1, linkWeight_pe2 pr1]
    simp only [↓reduceIte, pr1_ne_pr2, one_mul, zero_mul, add_zero]
    have hm1 : jumpMidFlow 0 .F1 pr1 = 1 / 2 := by dsimp only [jumpMidFlow]; simp
    rw [hm1]
    change (if (1 / 2 : ℝ) < 1 / 2 then (0 : ℝ) else 2) = 2
    norm_num
  have hc2 : routeCost jumpLinkDelay jumpChargerDelay jumpBenefit jumpMidFlow 0 .F1 pr2 = 1 := by
    rw [routeCost_F1]
    have hchg : (∑ c : ↥(∅ : Finset (Fin 2)),
        pr2.chargerWeight c * jumpChargerDelay c.1 (chargerFlowOfRoute jumpMidFlow c)) = 0 := by
      simp
    rw [hchg, add_zero,
      show (∑ u, ∑ v, ∑ e : TwoParHom u v, pr2.linkWeight e *
          jumpLinkDelay e (linkFlowOfRoute jumpMidFlow e)) =
        pr2.linkWeight pe1 * jumpLinkDelay pe1 (linkFlowOfRoute jumpMidFlow pe1) +
          pr2.linkWeight pe2 * jumpLinkDelay pe2 (linkFlowOfRoute jumpMidFlow pe2) from
        jump_sum_links (fun u v e ↦ pr2.linkWeight e *
          jumpLinkDelay e (linkFlowOfRoute jumpMidFlow e))]
    rw [linkWeight_pe1 pr2, linkWeight_pe2 pr2]
    simp only [pr1_ne_pr2.symm, ↓reduceIte, zero_mul, one_mul, zero_add]
    rfl
  linarith

/-- **Compiled-source counterexample to Lemma 1 without continuity**: on the same parallel-link
network with monotone non-decreasing, step-discontinuous link delays, no feasible Wardrop
equilibrium exists at all. -/
theorem exists_no_wardropEquilibrium_of_discontinuous :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v)) (_ : ∀ u v, DecidableEq (Q u v))
      (S : Finset (Fin 2)) (O D : Fin 1 → Fin 2) (dLink : LinkDelay Q)
      (dCharger : Fin 2 → ℝ → ℝ) (benefit : Fin 1 → ℝ) (q : Fin 1 → AgentCategory → ℝ),
      (∀ u v (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0)) ∧
      (∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0)) ∧
      (∀ i t, 0 ≤ q i t) ∧
      (∀ i t, 0 < q i t → (feasibleRoutes Q S (O i) (D i) t).Nonempty) ∧
      ¬ ∃ f : RouteFlow Q S O D,
        IsFeasibleRouteFlow q f ∧ IsWardropEquilibrium dLink dCharger benefit f := by
  refine ⟨TwoParHom, instFintypeTwoParHom, instDecidableEqTwoParHom, ∅, (fun _ ↦ 0), (fun _ ↦ 1),
    jumpLinkDelay, jumpChargerDelay, jumpBenefit, jumpDemand,
    jumpLinkDelay_monoOn, (fun c ↦ False.elim (Finset.notMem_empty c.1 c.2)),
    (fun _ t ↦ by cases t <;> norm_num [jumpDemand]),
    (fun i t ht ↦ by
      fin_cases i; cases t
      · exact ⟨pr1, by rw [feasibleRoutes_twoPar_F1]; simp⟩
      · norm_num [jumpDemand] at ht
      · norm_num [jumpDemand] at ht), ?_⟩
  rintro ⟨f, hf, heq⟩
  have hc1 : routeCost jumpLinkDelay jumpChargerDelay jumpBenefit f 0 .F1 pr1 =
      if f 0 .F1 pr1 < 1 / 2 then 0 else 2 := by
    rw [routeCost_F1]
    have hchg : (∑ c : ↥(∅ : Finset (Fin 2)),
        pr1.chargerWeight c * jumpChargerDelay c.1 (chargerFlowOfRoute f c)) = 0 := by simp
    rw [hchg, add_zero,
      show (∑ u, ∑ v, ∑ e : TwoParHom u v, pr1.linkWeight e *
          jumpLinkDelay e (linkFlowOfRoute f e)) =
        pr1.linkWeight pe1 * jumpLinkDelay pe1 (linkFlowOfRoute f pe1) +
          pr1.linkWeight pe2 * jumpLinkDelay pe2 (linkFlowOfRoute f pe2) from
        jump_sum_links (fun u v e ↦ pr1.linkWeight e * jumpLinkDelay e (linkFlowOfRoute f e))]
    obtain ⟨hl1, _⟩ := jump_linkFlow_eval hf
    rw [hl1, linkWeight_pe1 pr1, linkWeight_pe2 pr1]
    simp only [↓reduceIte, pr1_ne_pr2, one_mul, zero_mul, add_zero]
    rfl
  have hc2 : routeCost jumpLinkDelay jumpChargerDelay jumpBenefit f 0 .F1 pr2 = 1 := by
    rw [routeCost_F1]
    have hchg : (∑ c : ↥(∅ : Finset (Fin 2)),
        pr2.chargerWeight c * jumpChargerDelay c.1 (chargerFlowOfRoute f c)) = 0 := by simp
    rw [hchg, add_zero,
      show (∑ u, ∑ v, ∑ e : TwoParHom u v, pr2.linkWeight e *
          jumpLinkDelay e (linkFlowOfRoute f e)) =
        pr2.linkWeight pe1 * jumpLinkDelay pe1 (linkFlowOfRoute f pe1) +
          pr2.linkWeight pe2 * jumpLinkDelay pe2 (linkFlowOfRoute f pe2) from
        jump_sum_links (fun u v e ↦ pr2.linkWeight e * jumpLinkDelay e (linkFlowOfRoute f e))]
    rw [linkWeight_pe1 pr2, linkWeight_pe2 pr2]
    simp only [pr1_ne_pr2.symm, ↓reduceIte, zero_mul, one_mul, zero_add]
    rfl
  have hsum : f 0 .F1 pr1 + f 0 .F1 pr2 = 1 := by
    have h := hf.sum_eq 0 .F1
    rw [feasibleRoutes_twoPar_F1, Finset.sum_pair pr1_ne_pr2] at h
    exact h
  by_cases hlt : f 0 .F1 pr1 < 1 / 2
  · have hpos2 : 0 < f 0 .F1 pr2 := by linarith
    have hle := heq 0 .F1 pr2 (by rw [feasibleRoutes_twoPar_F1]; simp)
      pr1 (by rw [feasibleRoutes_twoPar_F1]; simp) hpos2
    simp only [hc1, hc2, hlt, ↓reduceIte] at hle
    linarith
  · have hge : 1 / 2 ≤ f 0 .F1 pr1 := not_lt.mp hlt
    have hpos1 : 0 < f 0 .F1 pr1 := by linarith
    have hle := heq 0 .F1 pr1 (by rw [feasibleRoutes_twoPar_F1]; simp)
      pr2 (by rw [feasibleRoutes_twoPar_F1]; simp) hpos1
    simp only [hc1, hc2, hlt, ↓reduceIte] at hle
    linarith

end DiscontinuityCounterexample

/-! ### Non-vacuity witness on a three-vertex network -/

section Witness

private abbrev TriRoadPred (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

private def TriRoadHom (u v : Fin 3) : Type := PLift (TriRoadPred u v)

private instance instDecidableEqTriRoadHom (u v : Fin 3) : DecidableEq (TriRoadHom u v) := by
  unfold TriRoadHom; infer_instance

private instance instFintypeTriRoadHom (u v : Fin 3) : Fintype (TriRoadHom u v) := by
  unfold TriRoadHom; infer_instance

private def triLinkDelay : LinkDelay TriRoadHom :=
  fun u v _ x ↦ if u = 0 ∧ v = 2 then 3 + 2 * x else 1 + x

private def triChargerDelay : Fin 3 → ℝ → ℝ := fun _ x ↦ 1 + x

private def triDemand : Fin 1 → AgentCategory → ℝ :=
  fun _ t ↦ match t with | .F1 => 1 | .F2 => 1 | .F3 => 2

/-- **Non-vacuity witness on a three-vertex network**: on `Fin 3` with links `0 → 1`, `1 → 2`, and
`0 → 2`, charger station `S = {1}`, positive affine delays, positive charging benefit, and strictly
positive demands across `F1`, `F2`, and `F3`, the hypotheses of `exists_wardropEquilibrium` are
jointly inhabited and yield a feasible Wardrop equilibrium with positive total delay. -/
theorem exists_nontrivial_wardropEquilibrium_fin3 :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (_ : ∀ u v, DecidableEq (Q u v))
      (S : Finset (Fin 3)) (O D : Fin 1 → Fin 3) (dLink : LinkDelay Q)
      (dCharger : Fin 3 → ℝ → ℝ) (benefit : Fin 1 → ℝ) (q : Fin 1 → AgentCategory → ℝ),
      (∀ u v (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0)) ∧
      (∀ u v (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0)) ∧
      (∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0)) ∧
      (∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0)) ∧
      (∀ i t, 0 < q i t) ∧
      ∃ f : RouteFlow Q S O D,
        IsFeasibleRouteFlow q f ∧
        IsWardropEquilibrium dLink dCharger benefit f ∧
        IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f ∧
        0 < totalDelay dLink dCharger f := by
  let S : Finset (Fin 3) := {1}
  let O : Fin 1 → Fin 3 := fun _ ↦ 0
  let D : Fin 1 → Fin 3 := fun _ ↦ 2
  let benefit : Fin 1 → ℝ := fun _ ↦ 2
  have hdLink_mono : ∀ u v (e : TriRoadHom u v), MonotoneOn (triLinkDelay e) (Set.Ici 0) :=
    fun u v _ x _ y _ hxy ↦ by dsimp only [triLinkDelay]; split_ifs <;> linarith
  have hdLink_cont : ∀ u v (e : TriRoadHom u v), ContinuousOn (triLinkDelay e) (Set.Ici 0) :=
    fun u v _ ↦ by
      change ContinuousOn (fun x : ℝ ↦ if u = 0 ∧ v = 2 then 3 + 2 * x else 1 + x) (Set.Ici 0)
      split_ifs <;> fun_prop
  have hdCharger_mono : ∀ c : ↥S, MonotoneOn (triChargerDelay c.1) (Set.Ici 0) :=
    fun _ x _ y _ hxy ↦ by change 1 + x ≤ 1 + y; linarith
  have hdCharger_cont : ∀ c : ↥S, ContinuousOn (triChargerDelay c.1) (Set.Ici 0) :=
    fun _ ↦ by change ContinuousOn (fun x : ℝ ↦ 1 + x) (Set.Ici 0); fun_prop
  have hq_pos : ∀ i t, 0 < triDemand i t := fun _ t ↦ by cases t <;> simp [triDemand]
  have e01 : TriRoadHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : TriRoadHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e02 : TriRoadHom 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let v₁ : ↥S := ⟨1, Finset.mem_singleton_self 1⟩
  let rDirect : Route TriRoadHom S 0 2 := .nonCharging (TauCeti.SimplePath.single e02 (by decide))
  let rCharge : Route TriRoadHom S 0 2 :=
    .charging v₁ (TauCeti.SimplePath.single e01 (by decide))
      (TauCeti.SimplePath.single e12 (by decide))
  have hne : ∀ i t, 0 < triDemand i t → (feasibleRoutes TriRoadHom S (O i) (D i) t).Nonempty := by
    intro i t _; fin_cases i; cases t
    · exact ⟨rDirect, by simp [rDirect]⟩
    · exact ⟨rCharge, by simp [rCharge]⟩
    · exact ⟨rDirect, by simp [rDirect]⟩
  obtain ⟨f, hf_feas, hf_eq⟩ := exists_wardropEquilibrium benefit
    (fun {_ _} e ↦ hdLink_mono _ _ e) (fun {_ _} e ↦ hdLink_cont _ _ e)
    hdCharger_mono hdCharger_cont (fun i t ↦ (hq_pos i t).le) hne
  have hf_min := isMinOn_of_isWardropEquilibrium
    (fun {_ _} e ↦ hdLink_mono _ _ e) hdCharger_mono hf_feas hf_eq
  have hdLink_nn : ∀ ⦃u v : Fin 3⦄ (e : TriRoadHom u v) {x : ℝ}, 0 ≤ x → 0 ≤ triLinkDelay e x :=
    fun u v _ x hx ↦ by
      change 0 ≤ if u = 0 ∧ v = 2 then 3 + 2 * x else 1 + x; split_ifs <;> linarith
  have hdCharger_nn : ∀ (c : ↥S) {x : ℝ}, 0 ≤ x → 0 ≤ triChargerDelay c.1 x :=
    fun _ x hx ↦ by change 0 ≤ 1 + x; linarith
  have hdelay_pos : 0 < totalDelay triLinkDelay triChargerDelay f := by
    have hcharger_v1 : 1 ≤ chargerFlowOfRoute f v₁ := by
      have hcw : ∀ r ∈ feasibleRoutes TriRoadHom S 0 2 .F2,
          f 0 .F2 r ≤ f 0 .F2 r * r.chargerWeight v₁ := by
        intro r hr; rw [mem_feasibleRoutes, Route.isAllowedFor_F2] at hr
        cases r with
        | nonCharging _ => simp at hr
        | charging w _ _ =>
            have hw : w = v₁ := Subtype.ext (Finset.mem_singleton.mp w.2); subst hw; simp
      have hsum_F2 : (∑ r ∈ feasibleRoutes TriRoadHom S 0 2 .F2, f 0 .F2 r) = 1 :=
        hf_feas.sum_eq 0 .F2
      have hcat : 1 ≤ chargerFlowOfRouteByCat f 0 .F2 v₁ := by
        rw [chargerFlowOfRouteByCat_def, ← hsum_F2]; exact Finset.sum_le_sum hcw
      have h1 : chargerFlowOfRouteByCat f 0 .F2 v₁ ≤ ∑ t : AgentCategory,
          chargerFlowOfRouteByCat f 0 t v₁ :=
        Finset.single_le_sum (fun t _ ↦ chargerFlowOfRouteByCat_nonneg hf_feas.1 0 t v₁)
          (Finset.mem_univ AgentCategory.F2)
      have h2 : (∑ t : AgentCategory, chargerFlowOfRouteByCat f 0 t v₁) ≤
          chargerFlowOfRoute f v₁ := by
        rw [chargerFlowOfRoute_def]
        exact Finset.single_le_sum
          (fun i _ ↦ Finset.sum_nonneg fun t _ ↦ chargerFlowOfRouteByCat_nonneg hf_feas.1 i t v₁)
          (Finset.mem_univ 0)
      linarith
    have hge1 : 1 ≤ triChargerDelay v₁.1 (chargerFlowOfRoute f v₁) := by
      change 1 ≤ 1 + chargerFlowOfRoute f v₁; linarith [chargerFlowOfRoute_nonneg hf_feas.1 v₁]
    have hc_term :
        1 ≤ chargerFlowOfRoute f v₁ * triChargerDelay v₁.1 (chargerFlowOfRoute f v₁) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ chargerFlowOfRoute f v₁ * triChargerDelay v₁.1 (chargerFlowOfRoute f v₁) :=
          mul_le_mul hcharger_v1 hge1 zero_le_one (zero_le_one.trans hcharger_v1)
    have hsum_c :
        1 ≤ ∑ c : ↥S, chargerFlowOfRoute f c * triChargerDelay c.1 (chargerFlowOfRoute f c) :=
      hc_term.trans (Finset.single_le_sum
        (fun c _ ↦ mul_nonneg (chargerFlowOfRoute_nonneg hf_feas.1 c)
          (hdCharger_nn c (chargerFlowOfRoute_nonneg hf_feas.1 c))) (Finset.mem_univ v₁))
    have hsum_e : 0 ≤ ∑ u, ∑ v, ∑ e : TriRoadHom u v,
        linkFlowOfRoute f e * triLinkDelay e (linkFlowOfRoute f e) :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
        mul_nonneg (linkFlowOfRoute_nonneg hf_feas.1 u v e)
          (hdLink_nn e (linkFlowOfRoute_nonneg hf_feas.1 u v e))
    rw [totalDelay_def]; linarith
  exact ⟨TriRoadHom, instFintypeTriRoadHom, instDecidableEqTriRoadHom, S, O, D, triLinkDelay,
    triChargerDelay, benefit, triDemand, hdLink_mono, hdLink_cont, hdCharger_mono, hdCharger_cont,
    hq_pos, f, hf_feas, hf_eq, hf_min, hdelay_pos⟩

end Witness

end Papers.arxiv_2512_12081
