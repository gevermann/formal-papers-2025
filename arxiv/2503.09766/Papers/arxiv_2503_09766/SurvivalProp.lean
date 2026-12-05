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

public import Papers.arxiv_2503_09766.FrogWalkProps
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.ENat

/-!
# General Survival and Extinction Criteria for the Frog Model on `ℤ`

This module proves Proposition 1.2 (`\label{prop:bz13}`, lines 126–133 and 350–366 of
`beta-ressubmissao_SPA-02Out.tex`), establishing general extinction
and survival conditions for `FM(ℤ, L, η)` via comparisons with the bi-directional and
uni-directional firework processes.

## Main declarations

- `frogProcess_survives_zero_of_expectation_zero`: trivial extinction when `E(η_0) = 0`.
- `frogProcess_survives_zero_of_limsup_lt`: Proposition 1.2(i), `P(FM(ℤ, L, η) survives) = 0` when
  `E(η_0) < ∞` and `limsup_{n → ∞} n P(D^* ≥ n) < 1 / (2 E(η_0))`.
- `frogProcess_pos_survives_of_lt_liminf`: Proposition 1.2(ii), `P(FM(ℤ, L, η) survives) > 0` when
  `liminf_{n → ∞} n P(D^→ ≥ n) > 1 / E(η_0)` (with `1 / ∞ := 0`).

## Source correspondence

- Proposition 1.2 (`\label{prop:bz13}`, `beta-ressubmissao_SPA-02Out.tex`, lines 126–133 &
  350–366): `frogProcess_survives_zero_of_limsup_lt`, `frogProcess_pos_survives_of_lt_liminf`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Zero initial particle mean extinction -/

private lemma not_frogSurvives_of_eta_zero {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} (hη0 : η 0 = 0) :
    ¬ FrogSurvives η L S := by
  intro hsurv
  obtain ⟨⟨x, i⟩, hp⟩ := (frogSurvives_iff.mp hsurv) 0
  obtain ⟨hi, hact, _⟩ := mem_frogActiveParticlesAt_iff.mp hp
  dsimp only at hi hact
  have hx0 : x ∈ frogVisitedAt η L S 0 := frogActivationTime_le_natCast_iff.mp hact
  rw [frogVisitedAt_zero, Set.mem_singleton_iff] at hx0
  rw [hx0, hη0] at hi
  omega

/-- If `E(η_0) = 0`, then `FM(ℤ, L, η)` survives with probability `0`. -/
theorem frogProcess_survives_zero_of_expectation_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hE : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = 0) :
    P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0 := by
  have hae : ∀ᵐ ω ∂P, η ω 0 = 0 := by
    have h0 := (lintegral_eq_zero_iff (Measurable.of_discrete.comp (hfrog.measurable_η 0))).mp hE
    exact h0.mono fun ω hω ↦ Nat.cast_eq_zero.mp hω
  refine le_antisymm ((measure_mono_ae (t := (∅ : Set Ω)) (hae.mono fun ω hω hsurv ↦
    False.elim (not_frogSurvives_of_eta_zero hω hsurv))).trans ?_) bot_le
  simp

/-! ### Block-renormalized firework coupling for `P(L = 0) = P(η = 0) = 0` -/

private lemma int_ediv_eq_iff {y k : ℤ} {B : ℕ} (hB : 0 < B) :
    y / (B : ℤ) = k ↔ k * (B : ℤ) ≤ y ∧ y < (k + 1) * (B : ℤ) := by
  have hB_pos : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
  constructor
  · rintro rfl
    exact ⟨(Int.le_ediv_iff_mul_le hB_pos).mp le_rfl,
      (Int.ediv_lt_iff_lt_mul hB_pos).mp (Int.lt_succ_self _)⟩
  · intro ⟨hlo, hhi⟩
    have h1 : k ≤ y / (B : ℤ) := (Int.le_ediv_iff_mul_le hB_pos).mpr hlo
    have h2 : y / (B : ℤ) < k + 1 := (Int.ediv_lt_iff_lt_mul hB_pos).mpr hhi
    omega

private lemma int_add_mul_ediv_eq {y k : ℤ} {B : ℕ} (hB : 0 < B) :
    (y + k * (B : ℤ)) / (B : ℤ) = y / (B : ℤ) + k := by
  rw [int_ediv_eq_iff hB]
  have hcur := (int_ediv_eq_iff hB).mp (rfl : y / (B : ℤ) = y / (B : ℤ))
  have h1 : (y / (B : ℤ) + k) * (B : ℤ) = y / (B : ℤ) * (B : ℤ) + k * (B : ℤ) := by ring
  have h2 : (y / (B : ℤ) + k + 1) * (B : ℤ) = (y / (B : ℤ) + 1) * (B : ℤ) + k * (B : ℤ) := by ring
  constructor <;> linarith [hcur.1, hcur.2]

private noncomputable def blockDisp (B : ℕ) (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞)
    (S : ℤ → ℕ → ℕ → ℤ) (k : ℤ) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ x ∈ Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ)),
    ∃ i < η x, ∃ t : ℕ, (t : ℕ∞) ≤ L x i ∧ d = (Int.natAbs (S x i t / (B : ℤ) - k) : ℕ∞)}

private lemma le_blockDisp_iff {B : ℕ} {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {k : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ blockDisp B η L S k ↔
      ∃ x ∈ Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ)),
        ∃ i < η x, ∃ t : ℕ, (t : ℕ∞) ≤ L x i ∧ n ≤ Int.natAbs (S x i t / (B : ℤ) - k) := by
  constructor
  · intro hle
    by_contra! hall
    have hupper : blockDisp B η L S k ≤ ((n - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, i, hi, t, htL, rfl⟩
      have hlt := hall x hx i hi t htL
      exact ENat.natCast_le_natCast.mpr (by omega)
    have h1 : n ≤ n - 1 := ENat.natCast_le_natCast.mp (hle.trans hupper)
    omega
  · rintro ⟨x, hx, i, hi, t, htL, hnt⟩
    exact (ENat.natCast_le_natCast.mpr hnt).trans
      (le_sSup ⟨x, hx, i, hi, t, htL, rfl⟩)

private lemma blockDisp_eq_zero_iff {B : ℕ} {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {k : ℤ} :
    blockDisp B η L S k = 0 ↔
      ∀ x ∈ Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ)),
        ∀ i < η x, ∀ t : ℕ, (t : ℕ∞) ≤ L x i → S x i t / (B : ℤ) = k := by
  constructor
  · intro h0 x hx i hi t htL
    by_contra hne
    have h1 : 1 ≤ Int.natAbs (S x i t / (B : ℤ) - k) := by omega
    have hge := (le_blockDisp_iff (B := B) (η := η) (L := L) (S := S) (k := k) le_rfl).mpr
      ⟨x, hx, i, hi, t, htL, h1⟩
    rw [h0] at hge
    exact not_lt_of_ge hge zero_lt_one
  · intro hall
    refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨x, hx, i, hi, t, htL, rfl⟩
    simp [hall x hx i hi t htL]

private noncomputable def blockDispSlice (B : ℕ) (k : ℤ)
    (u : (Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ))) →
      (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)))) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ x : Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ)),
    ∃ i < (u x).1, ∃ t : ℕ, (t : ℕ∞) ≤ (u x).2.1 i ∧
      d = (Int.natAbs ((u x).2.2 i t / (B : ℤ) - k) : ℕ∞)}

private noncomputable def blockDispCenteredSlice (B : ℕ)
    (u : (Finset.Ico (0 : ℤ) (B : ℤ)) → (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)))) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ x₀ : Finset.Ico (0 : ℤ) (B : ℤ),
    ∃ i < (u x₀).1, ∃ t : ℕ, (t : ℕ∞) ≤ (u x₀).2.1 i ∧
      d = (Int.natAbs ((x₀.1 + (u x₀).2.2 i t) / (B : ℤ)) : ℕ∞)}

private lemma blockDisp_eq_slice (B : ℕ) (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞)
    (S : ℤ → ℕ → ℕ → ℤ) (k : ℤ) :
    blockDisp B η L S k =
      blockDispSlice B k (fun x ↦ (η x.1, (fun i ↦ L x.1 i, fun i n ↦ S x.1 i n))) := by
  simp only [blockDisp, blockDispSlice]
  congr 1
  ext d
  simp

private lemma blockDisp_eq_centeredSlice {B : ℕ} (hB : 0 < B) (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞)
    (S : ℤ → ℕ → ℕ → ℤ) (k : ℤ) :
    blockDisp B η L S k =
      blockDispCenteredSlice B (fun x₀ : Finset.Ico (0 : ℤ) (B : ℤ) ↦
        (η (x₀.1 + k * (B : ℤ)),
          (fun i ↦ L (x₀.1 + k * (B : ℤ)) i,
            fun i t ↦ S (x₀.1 + k * (B : ℤ)) i t - (x₀.1 + k * (B : ℤ))))) := by
  simp only [blockDisp, blockDispCenteredSlice]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, i, hi, t, htL, rfl⟩
    refine ⟨⟨x - k * (B : ℤ), Finset.mem_Ico.mpr ⟨by linarith [hx0], by linarith [hx1]⟩⟩,
      i, ?_, t, ?_, ?_⟩
    · simpa [sub_add_cancel] using hi
    · simpa [sub_add_cancel] using htL
    · have heq : x - k * (B : ℤ) + (S x i t - x) = S x i t + (-k) * (B : ℤ) := by ring
      rw [sub_add_cancel, heq, int_add_mul_ediv_eq hB]
      rfl
  · rintro ⟨⟨x₀, hx₀⟩, i, hi, t, htL, rfl⟩
    have hx₀_bnd := Finset.mem_Ico.mp hx₀
    refine ⟨x₀ + k * (B : ℤ), ⟨by linarith, by linarith⟩, i, hi, t, htL, ?_⟩
    have heq : x₀ + (S (x₀ + k * (B : ℤ)) i t - (x₀ + k * (B : ℤ))) =
        S (x₀ + k * (B : ℤ)) i t + (-k) * (B : ℤ) := by ring
    rw [heq, int_add_mul_ediv_eq hB]
    rfl

private lemma measurable_blockDispSlice (B : ℕ) (k : ℤ) :
    Measurable (blockDispSlice B k) := by
  let U := (Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ))) → (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)))
  refine ENat.measurable_iff.mpr fun n ↦ ?_
  have hge : ∀ m : ℕ, MeasurableSet {u : U | (m : ℕ∞) ≤ blockDispSlice B k u} := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [show {u : U | (m : ℕ∞) ≤ blockDispSlice B k u} =
        ⋃ x : Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ)),
          ⋃ i : ℕ, ⋃ t : ℕ,
            {u : U | i < (u x).1} ∩ {u : U | (t : ℕ∞) ≤ (u x).2.1 i} ∩
              {u : U | m ≤ Int.natAbs ((u x).2.2 i t / (B : ℤ) - k)} by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]
      constructor
      · intro hle
        by_contra! hall
        have hup : blockDispSlice B k u ≤ ((m - 1 : ℕ) : ℕ∞) := by
          refine sSup_le ?_
          rintro _ ⟨x, i, hi, t, htL, rfl⟩
          have hlt := hall x i t hi htL
          exact ENat.natCast_le_natCast.mpr (by omega)
        have h1 : m ≤ m - 1 := ENat.natCast_le_natCast.mp (hle.trans hup)
        omega
      · rintro ⟨x, i, t, hi, htL, hnt⟩
        exact (ENat.natCast_le_natCast.mpr hnt).trans
          (le_sSup ⟨x, i, hi, t, htL, rfl⟩)]
    refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun t ↦ ?_
    have hm_x : Measurable (fun u : U ↦ u x) := measurable_pi_apply x
    have hm1' : MeasurableSet {u : U | i < (u x).1} :=
      (measurable_fst.comp hm_x) (measurableSet_Ioi (a := i))
    have hm_21i : Measurable fun u : U ↦ (u x).2.1 i :=
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp hm_x))
    have hm2' : MeasurableSet {u : U | (t : ℕ∞) ≤ (u x).2.1 i} :=
      hm_21i (MeasurableSet.of_discrete (s := Set.Ici (t : ℕ∞)))
    have hm_abs : Measurable fun u : U ↦ Int.natAbs ((u x).2.2 i t / (B : ℤ) - k) :=
      (Measurable.of_discrete (f := fun z : ℤ ↦ Int.natAbs (z / (B : ℤ) - k))).comp
        ((measurable_pi_apply t).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp hm_x))))
    have hm3' : MeasurableSet {u : U | m ≤ Int.natAbs ((u x).2.2 i t / (B : ℤ) - k)} :=
      hm_abs (measurableSet_Ici (a := m))
    exact (hm1'.inter hm2').inter hm3'
  rw [show blockDispSlice B k ⁻¹' {(n : ℕ∞)} =
      {u : U | (n : ℕ∞) ≤ blockDispSlice B k u} \
        {u : U | ((n + 1 : ℕ) : ℕ∞) ≤ blockDispSlice B k u} by
    ext u
    change blockDispSlice B k u = (n : ℕ∞) ↔
      (n : ℕ∞) ≤ blockDispSlice B k u ∧ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ blockDispSlice B k u
    cases blockDispSlice B k u with
    | top => simp
    | coe v => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega]
  exact (hge n).diff (hge (n + 1))

private lemma measurable_blockDispCenteredSlice (B : ℕ) :
    Measurable (blockDispCenteredSlice B) := by
  let U := (Finset.Ico (0 : ℤ) (B : ℤ)) → (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)))
  refine ENat.measurable_iff.mpr fun n ↦ ?_
  have hge : ∀ m : ℕ, MeasurableSet {u : U | (m : ℕ∞) ≤ blockDispCenteredSlice B u} := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [show {u : U | (m : ℕ∞) ≤ blockDispCenteredSlice B u} =
        ⋃ x₀ : Finset.Ico (0 : ℤ) (B : ℤ),
          ⋃ i : ℕ, ⋃ t : ℕ,
            {u : U | i < (u x₀).1} ∩ {u : U | (t : ℕ∞) ≤ (u x₀).2.1 i} ∩
              {u : U | m ≤ Int.natAbs ((x₀.1 + (u x₀).2.2 i t) / (B : ℤ))} by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]
      constructor
      · intro hle
        by_contra! hall
        have hup : blockDispCenteredSlice B u ≤ ((m - 1 : ℕ) : ℕ∞) := by
          refine sSup_le ?_
          rintro _ ⟨x₀, i, hi, t, htL, rfl⟩
          have hlt := hall x₀ i t hi htL
          exact ENat.natCast_le_natCast.mpr (by omega)
        have h1 : m ≤ m - 1 := ENat.natCast_le_natCast.mp (hle.trans hup)
        omega
      · rintro ⟨x₀, i, t, hi, htL, hnt⟩
        exact (ENat.natCast_le_natCast.mpr hnt).trans
          (le_sSup ⟨x₀, i, hi, t, htL, rfl⟩)]
    refine MeasurableSet.iUnion fun x₀ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun t ↦ ?_
    have hm_x : Measurable (fun u : U ↦ u x₀) := measurable_pi_apply x₀
    have hm1' : MeasurableSet {u : U | i < (u x₀).1} :=
      (measurable_fst.comp hm_x) (measurableSet_Ioi (a := i))
    have hm_21i : Measurable fun u : U ↦ (u x₀).2.1 i :=
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp hm_x))
    have hm2' : MeasurableSet {u : U | (t : ℕ∞) ≤ (u x₀).2.1 i} :=
      hm_21i (MeasurableSet.of_discrete (s := Set.Ici (t : ℕ∞)))
    have hm_abs : Measurable fun u : U ↦ Int.natAbs ((x₀.1 + (u x₀).2.2 i t) / (B : ℤ)) :=
      (Measurable.of_discrete (f := fun z : ℤ ↦ Int.natAbs ((x₀.1 + z) / (B : ℤ)))).comp
        ((measurable_pi_apply t).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp hm_x))))
    have hm3' : MeasurableSet {u : U | m ≤ Int.natAbs ((x₀.1 + (u x₀).2.2 i t) / (B : ℤ))} :=
      hm_abs (measurableSet_Ici (a := m))
    exact (hm1'.inter hm2').inter hm3'
  rw [show blockDispCenteredSlice B ⁻¹' {(n : ℕ∞)} =
      {u : U | (n : ℕ∞) ≤ blockDispCenteredSlice B u} \
        {u : U | ((n + 1 : ℕ) : ℕ∞) ≤ blockDispCenteredSlice B u} by
    ext u
    change blockDispCenteredSlice B u = (n : ℕ∞) ↔
      (n : ℕ∞) ≤ blockDispCenteredSlice B u ∧ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ blockDispCenteredSlice B u
    cases blockDispCenteredSlice B u with
    | top => simp
    | coe v => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega]
  exact (hge n).diff (hge (n + 1))

private lemma measurable_siteBundle {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hη : ∀ x, Measurable (fun ω ↦ η ω x))
    (hL : ∀ x i, Measurable (fun ω ↦ L ω x i))
    (hS : ∀ x i n, Measurable (fun ω ↦ S ω x i n)) (x : ℤ) :
    Measurable (fun ω ↦ (η ω x, (fun i ↦ L ω x i, fun i n ↦ S ω x i n))) :=
  (hη x).prodMk ((measurable_pi_iff.mpr fun i ↦ hL x i).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦ hS x i n))

private lemma measurable_centeredSiteBundle {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hη : ∀ x, Measurable (fun ω ↦ η ω x))
    (hL : ∀ x i, Measurable (fun ω ↦ L ω x i))
    (hS : ∀ x i n, Measurable (fun ω ↦ S ω x i n)) (x : ℤ) :
    Measurable (fun ω ↦ (η ω x, (fun i ↦ L ω x i, fun i n ↦ S ω x i n - x))) :=
  (hη x).prodMk ((measurable_pi_iff.mpr fun i ↦ hL x i).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦
      (hS x i n).sub measurable_const))

private lemma measurable_blockDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (B : ℕ) (k : ℤ) :
    Measurable (fun ω ↦ blockDisp B (η ω) (L ω) (S ω) k) := by
  have heq : (fun ω ↦ blockDisp B (η ω) (L ω) (S ω) k) =
      (blockDispSlice B k) ∘
        (fun ω (x : Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ))) ↦
          (η ω x.1, (fun i ↦ L ω x.1 i, fun i n ↦ S ω x.1 i n))) := by
    ext ω
    exact blockDisp_eq_slice B (η ω) (L ω) (S ω) k
  rw [heq]
  exact (measurable_blockDispSlice B k).comp (measurable_pi_iff.mpr fun x ↦
    measurable_siteBundle hfrog.measurable_η hfrog.measurable_L hfrog.measurable_S x.1)

private lemma iIndepFun_blockDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) {B : ℕ} (hB : 0 < B) :
    iIndepFun (fun k : ℤ ↦ fun ω ↦ blockDisp B (η ω) (L ω) (S ω) k) P := by
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun k : ℤ ↦ Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ)))) := by
    intro a b hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_Ico] at hxa hxb
    have ha_eq : x / (B : ℤ) = a := (int_ediv_eq_iff hB).mpr hxa
    have hb_eq : x / (B : ℤ) = b := (int_ediv_eq_iff hB).mpr hxb
    exact hab (ha_eq.symm.trans hb_eq)
  have hraw := iIndepFun_slices
    (fun x ↦ measurable_siteBundle hfrog.measurable_η hfrog.measurable_L hfrog.measurable_S x)
    (frogProcess_iIndepFun_siteBundle hfrog) hdisj (fun k ↦ measurable_blockDispSlice B k)
  refine hraw.congr (fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (blockDisp_eq_slice B (η ω) (L ω) (S ω) k).symm

private lemma identDistrib_centeredSiteBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (x : ℤ) :
    IdentDistrib
      (fun ω ↦ (η ω x, (fun i ↦ L ω x i, fun i n ↦ S ω x i n - x)))
      (fun ω ↦ (η ω 0, (fun i ↦ L ω 0 i, fun i n ↦ S ω 0 i n))) P P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let fη (z : ℤ) (ω : Ω) : ℕ := η ω z
  let fL (z : ℤ) (ω : Ω) : ℕ → ℕ∞ := fun i ↦ L ω z i
  let fS (z : ℤ) (ω : Ω) : ℕ → ℕ → ℤ := fun i n ↦ S ω z i n - z
  have hmη : ∀ z, Measurable (fη z) := fun z ↦ hfrog.measurable_η z
  have hmL : ∀ z, Measurable (fL z) := fun z ↦ measurable_pi_iff.mpr fun i ↦ hfrog.measurable_L z i
  have hmS : ∀ z, Measurable (fS z) := fun z ↦ measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun n ↦ (hfrog.measurable_S z i n).sub measurable_const
  have hid_η : IdentDistrib (fη x) (fη 0) P P := hfrog.identDistrib_η x
  have hid_L : IdentDistrib (fL x) (fL 0) P P := by
    refine ⟨(hmL x).aemeasurable, (hmL 0).aemeasurable, ?_⟩
    have hind : ∀ z, iIndepFun (fun i : ℕ ↦ fun ω ↦ L ω z i) P := fun z ↦
      hfrog.iIndepFun_L.precomp (g := fun i : ℕ ↦ (z, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ hfrog.measurable_L x i).mp (hind x),
      (iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ hfrog.measurable_L 0 i).mp (hind 0)]
    congr 1
    funext i
    exact ((hfrog.identDistrib_L x i).trans (hfrog.identDistrib_L 0 i).symm).map_eq
  have hlaw_S : ∀ z, P.map (fS z) =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
        (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) := fun z ↦ by
    have hind : iIndepFun (fun i : ℕ ↦ fun ω ↦ fS z ω i) P :=
      (hfrog.iIndepFun_S.precomp (g := fun i : ℕ ↦ (z, i)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun _ w n ↦ w n - z)
        (fun _ ↦ by fun_prop)
    have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦
      (measurable_pi_apply i).comp (hmS z)).mp hind
    change Measure.map (fun ω i ↦ ((fun f ↦ f i) ∘ fS z) ω) P = _
    refine hmap.trans ?_
    congr 1
    funext i
    have hS := hfrog.hasLaw_S z i
    let subz : (ℕ → ℤ) → ℕ → ℤ := fun w n ↦ w n - z
    have hm : Measurable subz := by fun_prop
    change P.map (subz ∘ fun ω n ↦ S ω z i n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hS.aemeasurable, hS.map_eq]
    simpa only [subz, sub_eq_add_neg, add_neg_cancel] using walkLaw_map_add z (-z)
  have hid_S : IdentDistrib (fS x) (fS 0) P P :=
    ⟨(hmS x).aemeasurable, (hmS 0).aemeasurable, (hlaw_S x).trans (hlaw_S 0).symm⟩
  have hind_ηL : ∀ z, IndepFun (fη z) (fL z) P := fun z ↦
    hfrog.indep_η_L.comp (measurable_pi_apply z) (measurable_pi_apply z)
  have hind_ηL_S : ∀ z, IndepFun (fun ω ↦ (fη z ω, fL z ω)) (fS z) P := fun z ↦
    hfrog.indep_ηL_S.comp
      (by fun_prop : Measurable fun p : (ℤ → ℕ) × (ℤ → ℕ → ℕ∞) ↦ (p.1 z, p.2 z))
      (by fun_prop : Measurable fun (s : ℤ → ℕ → ℕ → ℤ) (i n : ℕ) ↦ s z i n - z)
  have hid_ηL : IdentDistrib (fun ω ↦ (fη x ω, fL x ω)) (fun ω ↦ (fη 0 ω, fL 0 ω)) P P := by
    refine ⟨((hmη x).prodMk (hmL x)).aemeasurable, ((hmη 0).prodMk (hmL 0)).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hmη x).aemeasurable (hmL x).aemeasurable).mp
        (hind_ηL x),
      (indepFun_iff_map_prod_eq_prod_map_map (hmη 0).aemeasurable (hmL 0).aemeasurable).mp
        (hind_ηL 0),
      hid_η.map_eq, hid_L.map_eq]
  have hid_pair : IdentDistrib (fun ω ↦ ((fη x ω, fL x ω), fS x ω))
      (fun ω ↦ ((fη 0 ω, fL 0 ω), fS 0 ω)) P P := by
    refine ⟨(((hmη x).prodMk (hmL x)).prodMk (hmS x)).aemeasurable,
      (((hmη 0).prodMk (hmL 0)).prodMk (hmS 0)).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map ((hmη x).prodMk (hmL x)).aemeasurable
        (hmS x).aemeasurable).mp (hind_ηL_S x),
      (indepFun_iff_map_prod_eq_prod_map_map ((hmη 0).prodMk (hmL 0)).aemeasurable
        (hmS 0).aemeasurable).mp (hind_ηL_S 0),
      hid_ηL.map_eq, hid_S.map_eq]
  have hcomp := hid_pair.comp (MeasurableEquiv.prodAssoc).measurable
  change IdentDistrib (fun ω ↦ (fη x ω, (fL x ω, fS x ω)))
    (fun ω ↦ (fη 0 ω, (fL 0 ω, fS 0 ω))) P P at hcomp
  simpa only [fη, fL, fS, sub_zero] using hcomp

private lemma identDistrib_blockDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) {B : ℕ} (hB : 0 < B) (k : ℤ) :
    IdentDistrib (fun ω ↦ blockDisp B (η ω) (L ω) (S ω) k)
      (fun ω ↦ blockDisp B (η ω) (L ω) (S ω) 0) P P := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let Q₀ := Finset.Ico (0 : ℤ) (B : ℤ)
  let cBundle (x : ℤ) (ω : Ω) : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) :=
    (η ω x, (fun i ↦ L ω x i, fun i n ↦ S ω x i n - x))
  have hm_c : ∀ x, Measurable (cBundle x) :=
    measurable_centeredSiteBundle hfrog.measurable_η hfrog.measurable_L hfrog.measurable_S
  have hind_c : iIndepFun cBundle P := by
    refine (frogProcess_iIndepFun_siteBundle hfrog).comp
      (fun (x : ℤ) (u : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ))) ↦ (u.1, (u.2.1, fun i n ↦ u.2.2 i n - x)))
      fun x ↦ by fun_prop
  have hid_c : ∀ x, IdentDistrib (cBundle x) (cBundle 0) P P := fun x ↦ by
    simpa only [cBundle, sub_zero] using identDistrib_centeredSiteBundle hfrog x
  have hind_k : iIndepFun (fun x₀ : Q₀ ↦ cBundle (x₀.1 + k * (B : ℤ))) P :=
    hind_c.precomp fun a b hab ↦ Subtype.ext (add_right_cancel hab)
  have hind_0 : iIndepFun (fun x₀ : Q₀ ↦ cBundle x₀.1) P :=
    hind_c.precomp Subtype.val_injective
  have hid_Q₀ :
      IdentDistrib (fun ω (x₀ : Q₀) ↦ cBundle (x₀.1 + k * (B : ℤ)) ω)
        (fun ω (x₀ : Q₀) ↦ cBundle x₀.1 ω) P P := by
    refine ⟨(measurable_pi_iff.mpr fun x₀ ↦ hm_c _).aemeasurable,
      (measurable_pi_iff.mpr fun x₀ ↦ hm_c _).aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun x₀ ↦ (hm_c _).aemeasurable).mp hind_k,
      (iIndepFun_iff_map_fun_eq_pi_map fun x₀ ↦ (hm_c _).aemeasurable).mp hind_0]
    congr 1
    funext x₀
    exact ((hid_c _).trans (hid_c _).symm).map_eq
  have hcomp := hid_Q₀.comp (measurable_blockDispCenteredSlice B)
  have heq_k :
      (blockDispCenteredSlice B ∘ fun ω (x₀ : Q₀) ↦ cBundle (x₀.1 + k * (B : ℤ)) ω) =
        fun ω ↦ blockDisp B (η ω) (L ω) (S ω) k := by
    ext ω
    exact (blockDisp_eq_centeredSlice hB (η ω) (L ω) (S ω) k).symm
  have heq_0 :
      (blockDispCenteredSlice B ∘ fun ω (x₀ : Q₀) ↦ cBundle x₀.1 ω) =
        fun ω ↦ blockDisp B (η ω) (L ω) (S ω) 0 := by
    ext ω
    have h := (blockDisp_eq_centeredSlice hB (η ω) (L ω) (S ω) 0).symm
    dsimp only [Function.comp_def, cBundle]
    simpa only [zero_mul, add_zero] using h
  rwa [heq_k, heq_0] at hcomp

private lemma walkLaw_all_right_steps_prob (k : ℕ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)
      {w : ℕ → ℤ | ∀ n ≤ k, w n = (n : ℤ)} = ENNReal.ofReal (1 / 2) ^ k := by
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
    (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)
  let W : Set (ℕ → ℤ) := {w : ℕ → ℤ | ∀ n ≤ k, w n = -(n : ℤ)}
  have hW_meas : MeasurableSet W := by
    rw [show W = ⋂ n ∈ Finset.Iic k, (fun w : ℕ → ℤ ↦ w n) ⁻¹' {-(n : ℤ)} by ext w; simp [W]]
    exact Finset.measurableSet_biInter (Finset.Iic k) fun n _ ↦
      (measurable_pi_apply n) (measurableSet_singleton _)
  have hm_neg : Measurable fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n :=
    measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).neg
  have hpre : (fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n) ⁻¹' W = {w : ℕ → ℤ | ∀ n ≤ k, w n = (n : ℤ)} := by
    ext w
    simp [W, neg_eq_iff_eq_neg]
  rw [← hpre, ← Measure.map_apply hm_neg hW_meas,
    show μ.map (fun w n ↦ -w n) = μ by simpa only [neg_zero] using walkLaw_map_neg 0]
  exact walkLaw_all_left_steps_prob k

private lemma prob_blockDisp_zero_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hL_fin : P {ω | L ω 0 0 = ⊤} = 0) :
    ∃ m₀ : ℕ, 0 < P.real {ω | blockDisp (2 * m₀ + 2) (η ω) (L ω) (S ω) 0 = 0} := by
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
  refine ⟨m₀, ?_⟩
  let B : ℕ := 2 * m₀ + 2
  have hB : 0 < B := by omega
  let Q₀ : Finset ℤ := Finset.Ico (0 : ℤ) (B : ℤ)
  let siteW (x : ℤ) (n : ℕ) : ℤ := if x < (m₀ + 1 : ℤ) then (n : ℤ) else -(n : ℤ)
  let SiteCyl (x : ℤ) : Set (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ))) :=
    {u | u.1 = k₀ ∧ ∀ i ∈ Finset.range k₀, u.2.1 i = (m₀ : ℕ∞) ∧ ∀ n ∈ Finset.Iic m₀,
      u.2.2 i n - x = siteW x n}
  have hCyl_meas : ∀ x, MeasurableSet (SiteCyl x) := fun x ↦ by
    rw [show SiteCyl x =
        (Prod.fst ⁻¹' {k₀}) ∩
          ⋂ i ∈ Finset.range k₀,
            (((fun p : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦ p.2.1 i) ⁻¹' {(m₀ : ℕ∞)}) ∩
              ⋂ n ∈ Finset.Iic m₀,
                (fun p : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦ p.2.2 i n - x) ⁻¹' {siteW x n}) by
      ext u; simp [SiteCyl]]
    refine (measurable_fst (measurableSet_singleton k₀)).inter
      (Finset.measurableSet_biInter (Finset.range k₀) fun i _ ↦ ?_)
    refine (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      (measurableSet_singleton (m₀ : ℕ∞))).inter
      (Finset.measurableSet_biInter (Finset.Iic m₀) fun n _ ↦ ?_)
    exact (by fun_prop :
      Measurable fun p : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦ p.2.2 i n - x)
        (measurableSet_singleton (siteW x n))
  let bundle (x : ℤ) (ω : Ω) : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) :=
    (η ω x, (fun i ↦ L ω x i, fun i n ↦ S ω x i n))
  let E : Set Ω := ⋂ x ∈ Q₀, bundle x ⁻¹' SiteCyl x
  have hE_sub : E ⊆ {ω | blockDisp B (η ω) (L ω) (S ω) 0 = 0} := by
    intro ω hω
    change blockDisp B (η ω) (L ω) (S ω) 0 = 0
    rw [blockDisp_eq_zero_iff]
    intro x hx i hi t htL
    simp only [zero_mul, zero_add, one_mul] at hx
    have hsite := Set.mem_iInter₂.mp hω x hx
    simp only [Set.mem_preimage, bundle, SiteCyl, Set.mem_ofPred_eq] at hsite
    rw [hsite.1] at hi
    obtain ⟨hL_eq, hS_eq⟩ := hsite.2 i (Finset.mem_range.mpr hi)
    rw [hL_eq, ENat.natCast_le_natCast] at htL
    have hstep := hS_eq t (Finset.mem_Iic.mpr htL)
    have hx_mem := Finset.mem_Ico.mp hx
    rw [int_ediv_eq_iff hB, zero_mul, zero_add]
    dsimp [siteW] at hstep
    split_ifs at hstep with hlt <;> omega
  have hP_site : ∀ x : ℤ, 0 < P (bundle x ⁻¹' SiteCyl x) := fun x ↦ by
    let W_x : Set (ℕ → ℤ) := {w : ℕ → ℤ | ∀ n ≤ m₀, w n = siteW x n}
    have hWx_meas : MeasurableSet W_x := by
      rw [show W_x = ⋂ n ∈ Finset.Iic m₀, (fun w : ℕ → ℤ ↦ w n) ⁻¹' {siteW x n} by
        ext w; simp [W_x]]
      exact Finset.measurableSet_biInter (Finset.Iic m₀) fun n _ ↦
        (measurable_pi_apply n) (measurableSet_singleton _)
    let A_η : Set Ω := {ω | η ω x = k₀}
    let A_L : Set Ω := ⋂ i ∈ Finset.range k₀, {ω | L ω x i = (m₀ : ℕ∞)}
    let A_S : Set Ω := ⋂ i ∈ Finset.range k₀, {ω | ∀ n ≤ m₀, S ω x i n - x = siteW x n}
    have hpre : bundle x ⁻¹' SiteCyl x = A_η ∩ (A_L ∩ A_S) := by
      ext ω
      simp only [Set.mem_preimage, bundle, SiteCyl, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Finset.mem_Iic, A_η, A_L, A_S]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ (h2 i hi).1, fun i hi n hn ↦ (h2 i hi).2 n hn⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i hi ↦ ⟨h2 i hi, fun n hn ↦ h3 i hi n hn⟩⟩⟩
    have hη_eq : P A_η = P {ω | η ω 0 = k₀} := by
      change P ((fun ω ↦ η ω x) ⁻¹' {k₀}) = P ((fun ω ↦ η ω 0) ⁻¹' {k₀})
      exact (hfrog.identDistrib_η x).measure_mem_eq (measurableSet_singleton k₀)
    have hL_prod : P A_L = ∏ _ ∈ Finset.range k₀, P {ω | L ω 0 0 = (m₀ : ℕ∞)} := by
      have hind_L : iIndepFun (fun i : ℕ ↦ fun ω ↦ L ω x i) P :=
        hfrog.iIndepFun_L.precomp (g := fun i : ℕ ↦ (x, i)) fun _ _ h ↦ (Prod.mk.inj h).2
      rw [show A_L = ⋂ i ∈ Finset.range k₀, (fun ω ↦ L ω x i) ⁻¹' {(m₀ : ℕ∞)} by ext ω; simp [A_L],
        hind_L.meas_biInter fun i _ ↦ ⟨{(m₀ : ℕ∞)}, measurableSet_singleton _, rfl⟩]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (hfrog.identDistrib_L x i).measure_mem_eq (measurableSet_singleton (m₀ : ℕ∞))
    have hS_prod : P A_S = ∏ _ ∈ Finset.range k₀, ENNReal.ofReal (1 / 2) ^ m₀ := by
      have hind_S : iIndepFun (fun i : ℕ ↦ fun ω n ↦ S ω x i n - x) P :=
        (hfrog.iIndepFun_S.precomp (g := fun i : ℕ ↦ (x, i)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
          (fun _ w n ↦ w n - x)
          (fun _ ↦ by fun_prop)
      rw [show A_S = ⋂ i ∈ Finset.range k₀, (fun ω n ↦ S ω x i n - x) ⁻¹' W_x by
          ext ω; simp [A_S, W_x],
        hind_S.meas_biInter fun i _ ↦ ⟨W_x, hWx_meas, rfl⟩]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hS := hfrog.hasLaw_S x i
      let subx : (ℕ → ℤ) → (ℕ → ℤ) := fun w n ↦ w n - x
      have hm : Measurable subx := by fun_prop
      have hlaw : P.map (fun ω n ↦ S ω x i n - x) =
          TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
            (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩) := by
        change P.map (subx ∘ fun ω n ↦ S ω x i n) = _
        rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hS.aemeasurable, hS.map_eq]
        simpa only [subx, sub_eq_add_neg, add_neg_cancel] using walkLaw_map_add x (-x)
      have hm_Si : Measurable fun ω n ↦ S ω x i n - x :=
        measurable_pi_iff.mpr fun n ↦ (hfrog.measurable_S x i n).sub measurable_const
      change P ((fun ω n ↦ S ω x i n - x) ⁻¹' W_x) = _
      rw [← Measure.map_apply hm_Si hWx_meas, hlaw]
      dsimp [W_x, siteW]
      split_ifs
      · exact walkLaw_all_right_steps_prob m₀
      · exact walkLaw_all_left_steps_prob m₀
    have hind_ηL : P (A_η ∩ A_L) = P A_η * P A_L := by
      refine hfrog.indep_η_L.meas_inter
        ⟨(fun f : ℤ → ℕ ↦ f x) ⁻¹' {k₀}, (measurable_pi_apply x) (measurableSet_singleton k₀), rfl⟩
        ⟨⋂ i ∈ Finset.range k₀, (fun g : ℤ → ℕ → ℕ∞ ↦ g x i) ⁻¹' {(m₀ : ℕ∞)},
          Finset.measurableSet_biInter _ fun i _ ↦
            ((measurable_pi_apply i).comp (measurable_pi_apply x)) (measurableSet_singleton _),
          by ext ω; simp [A_L]⟩
    have hind_ηL_S : P ((A_η ∩ A_L) ∩ A_S) = P (A_η ∩ A_L) * P A_S := by
      refine hfrog.indep_ηL_S.meas_inter
        ⟨((fun p : (ℤ → ℕ) × (ℤ → ℕ → ℕ∞) ↦ p.1 x) ⁻¹' {k₀}) ∩
            ⋂ i ∈ Finset.range k₀, (fun p : (ℤ → ℕ) × (ℤ → ℕ → ℕ∞) ↦ p.2 x i) ⁻¹' {(m₀ : ℕ∞)},
          ((measurable_pi_apply x).comp measurable_fst (measurableSet_singleton k₀)).inter
            (Finset.measurableSet_biInter _ fun i _ ↦
              ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_snd))
                (measurableSet_singleton _)),
          by ext ω; simp [A_η, A_L]⟩
        ⟨⋂ i ∈ Finset.range k₀, (fun s : ℤ → ℕ → ℕ → ℤ ↦ fun n ↦ s x i n - x) ⁻¹' W_x,
          Finset.measurableSet_biInter _ fun i _ ↦
            (by fun_prop : Measurable fun (s : ℤ → ℕ → ℕ → ℤ) (n : ℕ) ↦ s x i n - x) hWx_meas,
          by ext ω; simp [A_S, W_x]⟩
    rw [hpre, ← Set.inter_assoc, hind_ηL_S, hind_ηL, hη_eq, hL_prod, hS_prod]
    exact ENNReal.mul_pos (ENNReal.mul_pos hk₀_pos.ne'
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hm₀_pos.ne')).ne'
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        pow_ne_zero m₀ (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
  have hE_prod : P E = ∏ x ∈ Q₀, P (bundle x ⁻¹' SiteCyl x) :=
    (frogProcess_iIndepFun_siteBundle hfrog).meas_biInter fun x _ ↦
      ⟨SiteCyl x, hCyl_meas x, rfl⟩
  have hE_pos : 0 < P E := by
    rw [hE_prod, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun x _ ↦ (hP_site x).ne'
  exact ENNReal.toReal_pos (hE_pos.trans_le (measure_mono hE_sub)).ne' (measure_ne_top P _)

private lemma lintegral_eta_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} (hη : Measurable (fun ω ↦ η ω 0)) :
    (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | η ω 0 = k} := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | η ω 0 = k} :=
    fun k ↦ hη (measurableSet_singleton k)
  rw [← setLIntegral_univ, show (Set.univ : Set Ω) = ⋃ k : ℕ, {ω | η ω 0 = k} by ext ω; simp,
    lintegral_iUnion hmeas (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hij (h1.symm.trans h2))]
  refine tsum_congr fun k ↦ ?_
  rw [setLIntegral_congr_fun (hmeas k) (g := fun _ ↦ (k : ℝ≥0∞))
    (fun ω (hω : η ω 0 = k) ↦ by simp [hω]), setLIntegral_const]

private lemma prob_exists_maxDisp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (x : ℤ) (r : ℕ) :
    P {ω | ∃ j < η ω x, (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j} ≤
      (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) * P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  have hdecomp : {ω | ∃ j < η ω x, (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j} =
      ⋃ k : ℕ, ({ω | η ω x = k} ∩
        ⋃ j ∈ Finset.range k, {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨j, hj, hd⟩ ↦ ⟨η ω x, rfl, j, hj, hd⟩, fun ⟨k, hk, j, hj, hd⟩ ↦ ⟨j, hk ▸ hj, hd⟩⟩
  have hind := frogProcess_indep_η_maxDisp hfrog
  have hterm : ∀ k : ℕ,
      P ({ω | η ω x = k} ∩ ⋃ j ∈ Finset.range k, {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j}) ≤
        ((k : ℝ≥0∞) * P {ω | η ω 0 = k}) * P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
    intro k
    have hm1 : MeasurableSet[MeasurableSpace.comap (fun ω ↦ η ω) inferInstance] {ω | η ω x = k} :=
      ⟨(fun f : ℤ → ℕ ↦ f x) ⁻¹' {k}, (measurable_pi_apply x) (measurableSet_singleton k), rfl⟩
    have hm2 : MeasurableSet[MeasurableSpace.comap
        (fun ω (p : ℤ × ℕ) ↦ frogMaxDisp (L ω) (S ω) p.1 p.2) inferInstance]
        (⋃ j ∈ Finset.range k, {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j}) :=
      Finset.measurableSet_biUnion (Finset.range k) fun j _ ↦
        ⟨(fun d : ℤ × ℕ → ℕ∞ ↦ d (x, j)) ⁻¹' Set.Ici (r : ℕ∞),
          (measurable_pi_apply (x, j)) MeasurableSet.of_discrete, rfl⟩
    have hη_eq : P {ω | η ω x = k} = P {ω | η ω 0 = k} :=
      (hfrog.identDistrib_η x).measure_mem_eq (measurableSet_singleton k)
    rw [hind.meas_inter hm1 hm2, hη_eq]
    calc
      P {ω | η ω 0 = k} * P (⋃ j ∈ Finset.range k, {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j})
          ≤ P {ω | η ω 0 = k} * ∑ j ∈ Finset.range k,
              P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j} :=
            mul_le_mul_of_nonneg_left (measure_biUnion_finset_le _ _) bot_le
      _ = P {ω | η ω 0 = k} * ((k : ℝ≥0∞) * P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) := by
            congr 1
            have heq : ∀ j ∈ Finset.range k,
                P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j} =
                  P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := fun j _ ↦
              (frogProcess_identDistrib_maxDisp hfrog x j).measure_mem_eq
                (MeasurableSet.of_discrete (s := Set.Ici (r : ℕ∞)))
            rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((k : ℝ≥0∞) * P {ω | η ω 0 = k}) * P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
            ring
  calc
    P {ω | ∃ j < η ω x, (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j}
        ≤ ∑' k : ℕ, P ({ω | η ω x = k} ∩
            ⋃ j ∈ Finset.range k, {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j}) := by
          rw [hdecomp]; exact measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ((k : ℝ≥0∞) * P {ω | η ω 0 = k}) *
          P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} :=
          tsum_le_tsum hterm
    _ = (∑' k : ℕ, (k : ℝ≥0∞) * P {ω | η ω 0 = k}) *
          P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} :=
          ENNReal.tsum_mul_right
    _ = (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) * P {ω | (r : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
          rw [lintegral_eta_eq_tsum (hfrog.measurable_η 0)]

private lemma blockDisp_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) {B : ℕ} (hB : 0 < B) {i : ℕ} (hi : 1 ≤ i) :
    P {ω | ((i + 1 : ℕ) : ℕ∞) ≤ blockDisp B (η ω) (L ω) (S ω) 0} ≤
      (B : ℝ≥0∞) * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) *
        P {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
  have hsub : {ω | ((i + 1 : ℕ) : ℕ∞) ≤ blockDisp B (η ω) (L ω) (S ω) 0} ⊆
      ⋃ x ∈ Finset.Ico (0 : ℤ) (B : ℤ),
        {ω | ∃ j < η ω x, ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j} := by
    intro ω hω
    change ((i + 1 : ℕ) : ℕ∞) ≤ blockDisp B (η ω) (L ω) (S ω) 0 at hω
    obtain ⟨x, hx, j, hj, t, htL, hq_abs⟩ :=
      (le_blockDisp_iff (B := B) (η := η ω) (L := L ω) (S := S ω) (k := 0) (by omega)).mp hω
    simp only [zero_mul, zero_add, one_mul, sub_zero] at hx hq_abs
    rw [Set.mem_iUnion₂]
    refine ⟨x, hx, j, hj, ?_⟩
    set q : ℤ := S ω x j t / (B : ℤ)
    have hq_bounds := (int_ediv_eq_iff hB).mp (rfl : S ω x j t / (B : ℤ) = q)
    have hx_bounds := Finset.mem_Ico.mp hx
    rw [le_frogMaxDisp_iff]
    by_cases hq_nonneg : 0 ≤ q
    · left
      rw [le_frogRightDisp_iff (hfrog.start_at ω x j)]
      refine ⟨t, htL, ?_⟩
      have hq_ge : ((i + 1 : ℕ) : ℤ) ≤ q := by
        have := Int.natAbs_of_nonneg hq_nonneg
        omega
      have hmul_le : ((i + 1 : ℕ) : ℤ) * (B : ℤ) ≤ q * (B : ℤ) :=
        mul_le_mul_of_nonneg_right hq_ge (Int.natCast_nonneg B)
      push_cast at hmul_le ⊢
      rw [add_mul, one_mul] at hmul_le
      linarith [hq_bounds.1, hx_bounds.2, hmul_le]
    · right
      rw [le_frogLeftDisp_iff (hfrog.start_at ω x j)]
      refine ⟨t, htL, ?_⟩
      have hq_neg : q < 0 := lt_of_not_ge hq_nonneg
      have hq_le : q ≤ -((i + 1 : ℕ) : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos hq_neg.le
        omega
      have hmul_le : (q + 1) * (B : ℤ) ≤ -((i : ℕ) : ℤ) * (B : ℤ) := by
        have hq1 : q + 1 ≤ -((i : ℕ) : ℤ) := by push_cast at hq_le ⊢; omega
        exact mul_le_mul_of_nonneg_right hq1 (Int.natCast_nonneg B)
      push_cast
      linarith [hq_bounds.2, hx_bounds.1, hmul_le]
  calc
    P {ω | ((i + 1 : ℕ) : ℕ∞) ≤ blockDisp B (η ω) (L ω) (S ω) 0}
        ≤ ∑ x ∈ Finset.Ico (0 : ℤ) (B : ℤ),
            P {ω | ∃ j < η ω x, ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) x j} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ Finset.Ico (0 : ℤ) (B : ℤ),
          (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) *
            P {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} :=
          Finset.sum_le_sum fun x _ ↦ prob_exists_maxDisp_le hfrog x (i * B + 1)
    _ = (B : ℝ≥0∞) * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) *
          P {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
          rw [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_assoc]

private lemma frogSurvives_imp_bfwPercolates_blockDisp {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {B : ℕ} (hB : 0 < B) (hL_fin : ∀ x i, L x i < ⊤)
    (hS0 : ∀ x i, S x i 0 = x) (hsurv : FrogSurvives η L S) :
    BfwPercolates (blockDisp B η L S) := by
  have hperc := (frogSurvives_iff_orientedPercolates hS0 (fun x i _ ↦ hL_fin x i)).mp hsurv
  rw [frogOrientedPercolates_iff] at hperc
  obtain ⟨z, hinj, hz0, hstep⟩ := hperc
  let m (j : ℕ) : ℤ := z j / (B : ℤ)
  have hm0 : m 0 = 0 := by simp [m, hz0]
  have hm_step : ∀ j : ℕ, (Int.natAbs (m (j + 1) - m j) : ℕ∞) ≤ blockDisp B η L S (m j) := by
    intro j
    obtain ⟨i, hi, t, htL, hzt⟩ := mem_frogReachSet_iff.mp (hstep j)
    refine le_sSup ?_
    refine ⟨z j, Finset.mem_Ico.mpr ((int_ediv_eq_iff hB).mp (rfl : m j = z j / (B : ℤ))),
      i, hi, t, htL, ?_⟩
    rw [hzt]
  have hm_aw : ∀ j : ℕ, m j ∈ ⋃ n : ℕ, bfwAware (blockDisp B η L S) n := by
    intro j
    induction j with
    | zero =>
        rw [hm0]
        exact Set.mem_iUnion.mpr ⟨0, by simp⟩
    | succ j ih =>
        rw [iUnion_bfwAware_eq_iUnion_newAware, Set.mem_iUnion] at ih ⊢
        obtain ⟨n, hn⟩ := ih
        by_cases hmem : m (j + 1) ∈ bfwAware (blockDisp B η L S) n
        · rw [bfwAware_eq_biUnion_newAware, Set.mem_iUnion₂] at hmem
          exact ⟨hmem.choose, hmem.choose_spec.2⟩
        · refine ⟨n + 1, ?_⟩
          rw [bfwNewAware_succ, Set.mem_iUnion₂]
          exact ⟨m j, hn, hmem, hm_step j⟩
  rw [bfwPercolates_iff]
  intro hfin
  have hm_fin : (Set.range m).Finite := hfin.subset (Set.range_subset_iff.mpr hm_aw)
  refine (Set.infinite_range_of_injective hinj) ?_
  refine (hm_fin.biUnion fun k _ ↦
    (Finset.Ico (k * (B : ℤ)) ((k + 1) * (B : ℤ))).finite_toSet).subset ?_
  rintro _ ⟨j, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨m j, Set.mem_range_self j,
    Finset.mem_coe.mpr (Finset.mem_Ico.mpr ((int_ediv_eq_iff hB).mp (rfl : m j = z j / (B : ℤ))))⟩

private lemma atom_zero_bfw_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {I : Ω → ℤ → ℕ∞}
    (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_ge : ¬ P.real {ω | I ω 0 = 0} < 1) :
    P {ω | BfwPercolates (I ω)} = 0 := by
  have hq0_eq1 : P {ω | I ω 0 = 0} = 1 :=
    le_antisymm prob_le_one
      (ENNReal.ofReal_one ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr
        (not_lt.mp h0_ge))
  have hnull_z : ∀ z : ℤ, P {ω | I ω z ≠ 0} = 0 := fun z ↦ by
    have hid := (hI_ident z).measure_mem_eq (MeasurableSet.of_discrete (s := ({0} : Set ℕ∞)))
    change P ((fun ω ↦ I ω z) ⁻¹' {0}) = P {ω | I ω 0 = 0} at hid
    rw [show {ω | I ω z ≠ 0} = ((fun ω ↦ I ω z) ⁻¹' {0})ᶜ from rfl,
      prob_compl_eq_one_sub (hI_meas z MeasurableSet.of_discrete), hid, hq0_eq1, tsub_self]
  refine le_antisymm ((measure_mono fun ω hperc ↦ ?_).trans (measure_iUnion_null hnull_z).le) bot_le
  change BfwPercolates (I ω) at hperc
  rw [bfwPercolates_iff] at hperc
  by_contra hall
  simp only [Set.mem_iUnion, ne_eq, not_exists] at hall
  refine hperc ((Set.finite_singleton 0).subset (Set.iUnion_subset fun n ↦ ?_))
  induction n with
  | zero => simp
  | succ n ih =>
      rw [bfwAware_succ]
      refine Set.union_subset ih ?_
      rw [bfwNewAware_succ]
      refine Set.iUnion₂_subset fun u hu z ⟨_, hle⟩ ↦ ?_
      have hu0 := Set.mem_singleton_iff.mp (ih (bfwNewAware_subset_bfwAware _ n hu))
      rw [hu0, not_ne_iff.mp (hall 0)] at hle
      simp only [nonpos_iff_eq_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at hle
      simp [show z = 0 by omega]

/-! ### Proposition 1.2 (`\label{prop:bz13}`) -/

/-- Proposition 1.2(i) (`\label{prop:bz13}`): if `E(η) < ∞` and
`limsup_{n → ∞} n P(D^* ≥ n) < 1 / (2 E(η))`, then `P(FM(ℤ, L, η) survives) = 0`. -/
theorem frogProcess_survives_zero_of_limsup_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S)
    (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hlimsup : Filter.limsup (fun n : ℕ ↦
        (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) Filter.atTop <
      (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P)) :
    P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0 := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  by_cases hE0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = 0
  · exact frogProcess_survives_zero_of_expectation_zero hfrog hE0
  have hdiv_lt : (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) < ⊤ :=
    ENNReal.div_lt_top ENNReal.one_ne_top (mul_ne_zero two_ne_zero hE0)
  have htend_zero : Tendsto (fun n : ℕ ↦ P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0})
      atTop (nhds 0) := by
    let limVal := Filter.limsup (fun n : ℕ ↦
      (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) Filter.atTop
    have hlim_lt : limVal < ⊤ := hlimsup.trans hdiv_lt
    let C : ℝ := limVal.toReal + 1
    have hC_pos : 0 < C := by positivity
    have hlt_C : limVal < ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hlim_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp [C]; linarith)
    have hev := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_C)
    obtain ⟨N₀, hN₀⟩ := hev
    have hup : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / (n : ℝ))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul_lt := hN₀ n (le_trans (le_max_left _ _) hn)
    have hne : (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := n)) (measure_ne_top P _)
    have hreal : (n : ℝ) * P.real {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} < C := by
      have h1 := (ENNReal.lt_ofReal_iff_toReal_lt hne).mp hmul_lt
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [Measure.real] at hreal
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hn_pos).mpr (by linarith))
  have hae_L : ∀ᵐ ω ∂P, ∀ z i, L ω z i < ⊤ :=
    frogProcess_ae_lt_top_L_of_tendsto_zero hfrog htend_zero
  by_cases h0_pos :
      0 < P.real {ω | spreaderRadius (η ω) (fun z i ↦ frogMaxDisp (L ω) (S ω) z i) 0 = 0}
  · have hbfw_zero := bfw_spreader_percolates_zero P hfrog.measurable_η
      (fun z i ↦ measurable_frogMaxDisp hfrog.measurable_L hfrog.measurable_S hfrog.start_at z i)
      hfrog.iIndepFun_η (frogProcess_iIndepFun_maxDisp hfrog)
      (frogProcess_indep_η_maxDisp hfrog) hfrog.identDistrib_η
      (frogProcess_identDistrib_maxDisp hfrog) h0_pos hE_fin hlimsup
    have hmono : {ω | FrogSurvives (η ω) (L ω) (S ω)} ≤ᵐ[P]
        {ω | BfwPercolates (spreaderRadius (η ω) (fun z i ↦ frogMaxDisp (L ω) (S ω) z i))} :=
      hae_L.mono fun ω hL hsurv ↦
        frogSurvives_imp_bfwPercolates hL (hfrog.start_at ω) hsurv
    exact le_antisymm ((measure_mono_ae hmono).trans hbfw_zero.le) bot_le
  · have hL_null : P {ω | L ω 0 0 = ⊤} = 0 := by
      have h := ae_iff.mp hae_L
      refine le_antisymm ((measure_mono (s := {ω | L ω 0 0 = ⊤})
        (t := {ω | ¬ ∀ z i, L ω z i < ⊤}) fun ω (hω : L ω 0 0 = ⊤) hall ↦
          (hall 0 0).ne hω).trans h.le) bot_le
    obtain ⟨m₀, hm₀_pos⟩ := prob_blockDisp_zero_pos hfrog hL_null
    let B : ℕ := 2 * m₀ + 2
    have hB : 0 < B := by omega
    let I_blk : Ω → ℤ → ℕ∞ := fun ω k ↦ blockDisp B (η ω) (L ω) (S ω) k
    have hI_meas : ∀ k : ℤ, Measurable (fun ω ↦ I_blk ω k) :=
      measurable_blockDisp hfrog B
    have hI_indep : iIndepFun (fun k : ℤ ↦ fun ω ↦ I_blk ω k) P :=
      iIndepFun_blockDisp hfrog hB
    have hI_ident : ∀ k : ℤ, IdentDistrib (fun ω ↦ I_blk ω k) (fun ω ↦ I_blk ω 0) P P :=
      identDistrib_blockDisp hfrog hB
    have hbfw_zero : P {ω | BfwPercolates (I_blk ω)} = 0 := by
      by_cases h0_lt : P.real {ω | I_blk ω 0 = 0} < 1
      · refine bfw_percolates_zero_of_not_summable_sq P hI_meas hI_indep hI_ident hm₀_pos h0_lt ?_
        have hEN_pos : 0 < (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal :=
          ENNReal.toReal_pos hE0 hE_fin
        have hdiv_eq : (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) =
            ENNReal.ofReal (1 / (2 * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal)) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hE_fin]
        rw [hdiv_eq] at hlimsup
        let limVal := Filter.limsup (fun n : ℕ ↦
          (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) Filter.atTop
        have hlim_lt : limVal < ⊤ := hlimsup.trans ENNReal.ofReal_lt_top
        have hlim_real : limVal.toReal < 1 / (2 * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) :=
          (ENNReal.lt_ofReal_iff_toReal_lt hlim_lt.ne).mp hlimsup
        let c : ℝ := (limVal.toReal + 1 / (2 * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal)) / 2
        have hc_pos : 0 < c := by positivity
        have hlim_lt_c : limVal < ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_toReal hlim_lt.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by dsimp [c]; linarith)
        have hc_lt_inv : 2 * c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal < 1 := by
          have h1 : c < 1 / (2 * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) := by
            dsimp [c]; linarith
          have h2 := mul_lt_mul_of_pos_left h1
            (by positivity : 0 < 2 * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal)
          rw [mul_one_div_cancel (by positivity)] at h2
          linarith
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
          (Filter.eventually_lt_of_limsup_lt hlim_lt_c)
        let M : ℕ := max (N₀ + 2)
          (Nat.ceil (1 / (1 - 2 * c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal)) + 2)
        refine not_summable_of_eventually_ge_inv (fun _ ↦ sq_nonneg _)
          (le_max_right M 2) (fun i _ ↦ ?_) fun i hi ↦ ?_
        · exact sq_pos_of_pos (hm₀_pos.trans_le (ENNReal.toReal_mono (measure_ne_top P _)
            (measure_mono fun ω (h : I_blk ω 0 = 0) ↦ by
              simp only [Set.mem_ofPred_eq]; rw [h]; exact bot_le)))
        · have hiM : M ≤ i := le_trans (le_max_left _ _) hi
          have hiN : N₀ ≤ i * B + 1 := by
            have h1 : N₀ + 2 ≤ i := le_trans (le_max_left _ _) hiM
            have h2 : i ≤ i * B := Nat.le_mul_of_pos_right i hB
            omega
          have hi_ge1 : 1 ≤ i := by
            have h1 : N₀ + 2 ≤ i := le_trans (le_max_left _ _) hiM
            omega
          have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi_ge1
          have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
          have hmul_lt := hN₀ (i * B + 1) hiN
          have hne : ((i * B + 1 : ℕ) : ℝ≥0∞) *
              P {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := i * B + 1)) (measure_ne_top P _)
          have hdisp_real :
              ((i * B + 1 : ℕ) : ℝ) *
                P.real {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} < c := by
            have h1 := (ENNReal.lt_ofReal_iff_toReal_lt hne).mp hmul_lt
            rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
          have htail := blockDisp_tail_le hfrog hB hi_ge1
          have htail_real :
              P.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I_blk ω 0} ≤
                (B : ℝ) * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal *
                  P.real {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} := by
            have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top
              (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := B)) hE_fin)
              (measure_ne_top P _)) htail
            simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast] using h1
          have hr_le :
              P.real {ω | ((i * B + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} ≤
                c / ((i : ℝ) * (B : ℝ) + 1) := by
            have hden_pos : (0 : ℝ) < (i : ℝ) * (B : ℝ) + 1 := by positivity
            have hcoe : ((i * B + 1 : ℕ) : ℝ) = (i : ℝ) * (B : ℝ) + 1 := by push_cast; ring
            rw [hcoe, mul_comm] at hdisp_real
            exact (le_div_iff₀ hden_pos).mpr hdisp_real.le
          have htail_bound :
              P.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I_blk ω 0} ≤
                (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ) := by
            calc
              P.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I_blk ω 0}
                  ≤ (B : ℝ) * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal *
                      (c / ((i : ℝ) * (B : ℝ) + 1)) :=
                    htail_real.trans (mul_le_mul_of_nonneg_left hr_le (by positivity))
              _ ≤ (B : ℝ) * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal * (c / ((i : ℝ) * (B : ℝ))) := by
                    gcongr
                    linarith
              _ = (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ) := by
                    field_simp [hi_pos.ne', hB_pos.ne']
          have hq_eq : P.real {ω | I_blk ω 0 ≤ (i : ℕ∞)} =
              1 - P.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I_blk ω 0} := by
            have hmeas_s : MeasurableSet {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I_blk ω 0} :=
              (hI_meas 0) (MeasurableSet.of_discrete (s := Set.Ici ((i + 1 : ℕ) : ℕ∞)))
            rw [Measure.real, Measure.real,
              show {ω | I_blk ω 0 ≤ (i : ℕ∞)} =
                  ({ω | ((i + 1 : ℕ) : ℕ∞) ≤ I_blk ω 0})ᶜ by
                ext ω; simp [ENat.add_one_le_iff (ENat.natCast_ne_top i)],
              prob_compl_eq_one_sub hmeas_s,
              ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
          let α_c : ℝ := 2 * c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal
          have hgap : (i : ℝ) / ((i : ℝ) + 1) ≤ 1 - α_c / (i : ℝ) := by
            have hceil : 1 / (1 - α_c) ≤ (i : ℝ) := by
              have h1 : Nat.ceil (1 / (1 - α_c)) + 2 ≤ i := le_trans (le_max_right _ _) hiM
              have h2 : (Nat.ceil (1 / (1 - α_c)) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega)
              exact (Nat.le_ceil _).trans h2
            have hα_pos : 0 < 1 - α_c := sub_pos.mpr hc_lt_inv
            have hmul : 1 ≤ (1 - α_c) * (i : ℝ) := by
              have h1 := (div_le_iff₀ hα_pos).mp hceil
              linarith
            have hsub_le : α_c * ((i : ℝ) + 1) ≤ (i : ℝ) := by linarith
            have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
            rw [div_le_iff₀ hi1_pos]
            have hdiv_i : (1 - α_c / (i : ℝ)) * ((i : ℝ) + 1) =
                (i : ℝ) + 1 - α_c * ((i : ℝ) + 1) / (i : ℝ) := by
              field_simp [hi_pos.ne']
            have h3 : α_c * ((i : ℝ) + 1) / (i : ℝ) ≤ 1 := by
              rw [div_le_one hi_pos]; exact hsub_le
            rw [hdiv_i]
            linarith [h3]
          have hq_ge : 1 - (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ) ≤
              P.real {ω | I_blk ω 0 ≤ (i : ℕ∞)} := by
            rw [hq_eq]; linarith
          have hsq : 1 - α_c / (i : ℝ) ≤ (P.real {ω | I_blk ω 0 ≤ (i : ℕ∞)}) ^ 2 := by
            have h1 : (1 - (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ)) ^ 2 =
                1 - α_c / (i : ℝ) +
                  ((c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ)) ^ 2 := by
              dsimp [α_c]; ring
            have hnn : 0 ≤ 1 - (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ) := by
              have h2 : (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ) ≤ α_c / (i : ℝ) := by
                gcongr; dsimp [α_c]; nlinarith [hc_pos, hEN_pos]
              have h3 : 0 ≤ (i : ℝ) / ((i : ℝ) + 1) := by positivity
              linarith
            have hsq_le : (1 - (c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ)) ^ 2 ≤
                (P.real {ω | I_blk ω 0 ≤ (i : ℕ∞)}) ^ 2 := by nlinarith
            linarith [sq_nonneg ((c * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal) / (i : ℝ))]
          exact hgap.trans hsq
      · exact atom_zero_bfw_null P hI_meas hI_ident h0_lt
    have hmono : {ω | FrogSurvives (η ω) (L ω) (S ω)} ≤ᵐ[P]
        {ω | BfwPercolates (I_blk ω)} :=
      hae_L.mono fun ω hL hsurv ↦
        frogSurvives_imp_bfwPercolates_blockDisp hB hL (hfrog.start_at ω) hsurv
    exact le_antisymm ((measure_mono_ae hmono).trans hbfw_zero.le) bot_le

/-- Proposition 1.2(ii) (`\label{prop:bz13}`): if
`liminf_{n → ∞} n P(D^→ ≥ n) > 1 / E(η)` (with `1 / ∞ := 0`), then
`P(FM(ℤ, L, η) survives) > 0`. -/
theorem frogProcess_pos_survives_of_lt_liminf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S)
    (hliminf : (1 : ℝ≥0∞) / (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0})
        Filter.atTop) :
    0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  have hfw := (fw_and_bfw_spreader_percolates_pos P hfrog.measurable_η
    (fun z i ↦ measurable_frogRightDisp hfrog.measurable_L hfrog.measurable_S hfrog.start_at z i)
    hfrog.iIndepFun_η (frogProcess_iIndepFun_rightDisp hfrog)
    (frogProcess_indep_η_rightDisp hfrog) hfrog.identDistrib_η
    (frogProcess_identDistrib_rightDisp hfrog) hliminf).1
  refine hfw.trans_le (measure_mono_ae ?_)
  filter_upwards [frogProcess_ae_nn hfrog] with ω hnn hperc
  exact fwPercolates_imp_frogSurvives (hfrog.start_at ω) hnn hperc

end Papers.arxiv_2503_09766
