/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16343.VolterraOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Picard Iteration, Existence, Measurability, and Uniqueness for Random Neural Fields

Formalizes Steps 1–4 of Theorem `thm:existenceRealisationLNF` from Section 4 of
*Neural Field Equations with random data* (`arXiv:2505.16343`, `manuscript.tex:1656-1872`) under
standard Lean axioms:

1. **Picard iteration (`eq:ynDef`)**: `picardIter` in `C¹([0, T], X)`, strong `ℙ`-measurability
   of every iterate (`aestronglyMeasurable_picardIter`), and factorial contraction estimate
   `‖y_{n+1}(ω)(t) - y_n(ω)(t)‖ ≤ B_N(ω) κ_N(ω)^n t^(n+1) / (n+1)!`.
2. **Existence and strong `C¹`-measurability**: convergence of Picard iterates in `C⁰([0, T], X)`
   to `nrnfSolC0` and in `C¹([0, T], X)` to the canonical fixed point
   `nrnfSol ω = φ(nrnfSolC0 ω, ω)`, establishing `isNRNFSolution_nrnfSol`.
3. **Uniqueness**: pathwise uniqueness (`eq_of_isNRNFPathSolution`) via Grönwall's inequality
   (`IntegralEquation.IsSemilinearEvolutionSolution.eqOn`) and `ℙ`-almost sure uniqueness
   (`nrnfSol_ae_unique`).

## Main declarations

* `Papers.arxiv_2505_16343.picardIter`, `Papers.arxiv_2505_16343.nrnfSolC0`,
  `Papers.arxiv_2505_16343.nrnfSol`.
* `Papers.arxiv_2505_16343.aestronglyMeasurable_picardIter`,
  `Papers.arxiv_2505_16343.cauchySeq_picardIter_toFun`,
  `Papers.arxiv_2505_16343.isNRNFPathSolution_nrnfSol`.
* `Papers.arxiv_2505_16343.eq_of_isNRNFPathSolution`,
  `Papers.arxiv_2505_16343.nrnfSol_ae_unique`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_nrnfSol`,
  `Papers.arxiv_2505_16343.isNRNFSolution_nrnfSol`.

## Source correspondence

* `thm:existenceRealisationLNF`, Steps 1–4 (`manuscript.tex:1656-1872`): `picardIter`,
  `nrnfSolC0`, `nrnfSol`, `isNRNFSolution_nrnfSol`, `nrnfSol_ae_unique`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

section WellPosedness

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
  {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
  {Ωw Ωf Ωg Ωv : Type u}

/-- Picard iterates `y₀(ω) = v(ω_v)` and `y_{n+1}(ω) = φ(y_n(ω), ω)` in `C¹([0, T], X)`
(`eq:ynDef`). -/
def picardIter (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c) :
    ℕ → EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)
  | 0 => fun ω ↦ ContDiffOneIcc.const (v (eventV mode ω))
  | n + 1 => fun ω ↦
      volterraPhi hT mode c w f g v (picardIter w f g v n ω).toFun ω

@[simp]
theorem picardIter_zero (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    picardIter hT mode c w f g v 0 ω = ContDiffOneIcc.const (v (eventV mode ω)) := rfl

@[simp]
theorem picardIter_succ (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (n : ℕ) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    picardIter hT mode c w f g v (n + 1) ω =
      volterraPhi hT mode c w f g v (picardIter hT mode c w f g v n ω).toFun ω :=
  rfl

/-- Step 1 of `thm:existenceRealisationLNF`: each Picard iterate `y_n` is a strongly
`ℙ`-measurable `C¹([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_picardIter
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (n : ℕ) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (picardIter hT mode c w f g v n) := by
  induction n with
  | zero =>
      have hv' : IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
          (fun ω ↦ v (eventV mode ω)) :=
        hv.comp_quasiMeasurePreserving
          (measurePreserving_eventV mode μw μf μg μv).quasiMeasurePreserving
      exact (ContDiffOneIcc.constCLM (T := T) (hT := hT) (Y := PhaseSpace D c)).continuous
        |>.comp_aestronglyMeasurable hv'
  | succ n ih =>
      exact aestronglyMeasurable_volterraPhi_comp_contDiffOne hT mode c μw μf μg μv
        hw hf hg hv ih

theorem aestronglyMeasurable_picardIter_toFun
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (n : ℕ) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ (picardIter hT mode c w f g v n ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_picardIter hT mode c μw μf μg μv hw hf hg hv n)

/-- Step 2 of `thm:existenceRealisationLNF` (pointwise bound):
`‖y_{n+1}(ω)(t) - y_n(ω)(t)‖ ≤ B(ω) κ_N(ω)^n t^(n+1) / (n+1)!`. -/
theorem norm_picardIter_succ_sub_apply_le (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (n : ℕ) (ω : EventOmega mode Ωw Ωf Ωg Ωv)
    (t : Set.Icc (0 : ℝ) T) :
    ‖picardIter hT mode c w f g v (n + 1) ω t - picardIter hT mode c w f g v n ω t‖ ≤
      BN D mode c ‖v (eventV mode ω)‖ w f g ω * (κN D mode c w f ω) ^ n * t.1 ^ (n + 1) /
        ((n + 1).factorial : ℝ) := by
  induction n generalizing t with
  | zero =>
      rw [picardIter_succ, picardIter_zero, ContDiffOneIcc.const_apply, volterraPhi_apply,
        add_sub_cancel_left]
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
          ‖randVectorField D mode c w f g (Set.projIcc 0 T hT.le s)
            ((ContDiffOneIcc.const (T := T) (hT := hT) (v (eventV mode ω))).toFun
              (Set.projIcc 0 T hT.le s)) ω‖ ≤
            BN D mode c ‖v (eventV mode ω)‖ w f g ω := fun s _ ↦
        norm_randVectorField_le D mode c w f g _ (v (eventV mode ω)) ω
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [sub_zero, abs_of_nonneg t.2.1] at hint
      simpa using hint.trans_eq (by ring)
  | succ n ih =>
      have hi₁ : IntervalIntegrable
          (fun s ↦ randVectorFieldTraj mode c w f g
            (picardIter hT mode c w f g v (n + 1) ω).toFun ω (Set.projIcc 0 T hT.le s))
          volume 0 t.1 :=
        ((randVectorFieldTraj mode c w f g
          (picardIter hT mode c w f g v (n + 1) ω).toFun ω).continuous.comp
          continuous_projIcc).intervalIntegrable 0 t.1
      have hi₂ : IntervalIntegrable
          (fun s ↦ randVectorFieldTraj mode c w f g
            (picardIter hT mode c w f g v n ω).toFun ω (Set.projIcc 0 T hT.le s))
          volume 0 t.1 :=
        ((randVectorFieldTraj mode c w f g
          (picardIter hT mode c w f g v n ω).toFun ω).continuous.comp
          continuous_projIcc).intervalIntegrable 0 t.1
      have hdiff : picardIter hT mode c w f g v (n + 2) ω t -
            picardIter hT mode c w f g v (n + 1) ω t =
          ∫ s in (0 : ℝ)..t.1,
            (randVectorFieldTraj mode c w f g
              (picardIter hT mode c w f g v (n + 1) ω).toFun ω (Set.projIcc 0 T hT.le s) -
             randVectorFieldTraj mode c w f g
              (picardIter hT mode c w f g v n ω).toFun ω (Set.projIcc 0 T hT.le s)) := by
        rw [picardIter_succ (n := n + 1)]
        conv_lhs => rhs; rw [picardIter_succ (n := n)]
        rw [volterraPhi_apply, volterraPhi_apply, add_sub_add_left_eq_sub]
        simp only [← randVectorFieldTraj_apply]
        rw [← intervalIntegral.integral_sub hi₁ hi₂]
      rw [hdiff]
      let B : ℝ := BN D mode c ‖v (eventV mode ω)‖ w f g ω
      let K : ℝ := κN D mode c w f ω
      let C : ℝ := B * K ^ (n + 1) / ((n + 1).factorial : ℝ)
      have hB : 0 ≤ B := nonneg_BN mode c (norm_nonneg _) w f g ω
      have hK : 0 ≤ K := nonneg_κN mode c w f ω
      have hnorm_int : IntervalIntegrable
          (fun s ↦ ‖randVectorFieldTraj mode c w f g
            (picardIter hT mode c w f g v (n + 1) ω).toFun ω (Set.projIcc 0 T hT.le s) -
           randVectorFieldTraj mode c w f g
            (picardIter hT mode c w f g v n ω).toFun ω (Set.projIcc 0 T hT.le s)‖)
          volume 0 t.1 :=
        (hi₁.sub hi₂).norm
      have hpow_int : IntervalIntegrable (fun s : ℝ ↦ C * s ^ (n + 1)) volume 0 t.1 :=
        (continuous_const.mul (continuous_pow (n + 1))).intervalIntegrable 0 t.1
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t.1,
          ‖randVectorFieldTraj mode c w f g
            (picardIter hT mode c w f g v (n + 1) ω).toFun ω (Set.projIcc 0 T hT.le s) -
           randVectorFieldTraj mode c w f g
            (picardIter hT mode c w f g v n ω).toFun ω (Set.projIcc 0 T hT.le s)‖ ≤
            C * s ^ (n + 1) := by
        intro s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
        simp only [randVectorFieldTraj_apply, Set.projIcc_of_mem hT.le hsT]
        have hlip := norm_randVectorField_sub_le D mode c w f g ⟨s, hsT⟩
          (picardIter hT mode c w f g v (n + 1) ω ⟨s, hsT⟩)
          (picardIter hT mode c w f g v n ω ⟨s, hsT⟩) ω
        have hih := ih ⟨s, hsT⟩
        calc ‖randVectorField D mode c w f g ⟨s, hsT⟩
              (picardIter hT mode c w f g v (n + 1) ω ⟨s, hsT⟩) ω -
              randVectorField D mode c w f g ⟨s, hsT⟩
              (picardIter hT mode c w f g v n ω ⟨s, hsT⟩) ω‖
            ≤ K * ‖picardIter hT mode c w f g v (n + 1) ω ⟨s, hsT⟩ -
                picardIter hT mode c w f g v n ω ⟨s, hsT⟩‖ := hlip
          _ ≤ K * (B * K ^ n * s ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hih hK
          _ = C * s ^ (n + 1) := by
              dsimp only [C]
              rw [pow_succ']
              ring
      calc ‖∫ s in (0 : ℝ)..t.1,
            (randVectorFieldTraj mode c w f g
              (picardIter hT mode c w f g v (n + 1) ω).toFun ω (Set.projIcc 0 T hT.le s) -
             randVectorFieldTraj mode c w f g
              (picardIter hT mode c w f g v n ω).toFun ω (Set.projIcc 0 T hT.le s))‖
          ≤ ∫ s in (0 : ℝ)..t.1,
              ‖randVectorFieldTraj mode c w f g
                (picardIter hT mode c w f g v (n + 1) ω).toFun ω (Set.projIcc 0 T hT.le s) -
               randVectorFieldTraj mode c w f g
                (picardIter hT mode c w f g v n ω).toFun ω (Set.projIcc 0 T hT.le s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..t.1, C * s ^ (n + 1) :=
            intervalIntegral.integral_mono_on t.2.1 hnorm_int hpow_int hpt
        _ = C * ∫ s in (0 : ℝ)..t.1, s ^ (n + 1) := intervalIntegral.integral_const_mul _ _
        _ = C * (t.1 ^ (n + 2) / (n + 2 : ℝ)) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
            push_cast
            ring_nf
        _ = B * K ^ (n + 1) * t.1 ^ (n + 2) / ((n + 2).factorial : ℝ) := by
            dsimp only [C]
            rw [Nat.factorial_succ (n + 1)]
            push_cast
            field_simp
            ring

theorem norm_picardIter_succ_sub_toFun_le (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (n : ℕ) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖(picardIter hT mode c w f g v (n + 1) ω).toFun -
       (picardIter hT mode c w f g v n ω).toFun‖ ≤
      BN D mode c ‖v (eventV mode ω)‖ w f g ω * (κN D mode c w f ω) ^ n * T ^ (n + 1) /
        ((n + 1).factorial : ℝ) := by
  have hB : 0 ≤ BN D mode c ‖v (eventV mode ω)‖ w f g ω :=
    nonneg_BN mode c (norm_nonneg _) w f g ω
  have hK : 0 ≤ κN D mode c w f ω := nonneg_κN mode c w f ω
  have hnonneg : 0 ≤ BN D mode c ‖v (eventV mode ω)‖ w f g ω * (κN D mode c w f ω) ^ n *
      T ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
  refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
  calc ‖(picardIter hT mode c w f g v (n + 1) ω).toFun t -
          (picardIter hT mode c w f g v n ω).toFun t‖
      = ‖picardIter hT mode c w f g v (n + 1) ω t - picardIter hT mode c w f g v n ω t‖ := rfl
    _ ≤ BN D mode c ‖v (eventV mode ω)‖ w f g ω * (κN D mode c w f ω) ^ n * t.1 ^ (n + 1) /
          ((n + 1).factorial : ℝ) :=
        norm_picardIter_succ_sub_apply_le hT mode c w f g v n ω t
    _ ≤ BN D mode c ‖v (eventV mode ω)‖ w f g ω * (κN D mode c w f ω) ^ n * T ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by
        have ht0 : 0 ≤ t.1 := t.2.1
        have htT : t.1 ≤ T := t.2.2
        gcongr

theorem cauchySeq_picardIter_toFun (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    CauchySeq (fun n ↦ (picardIter hT mode c w f g v n ω).toFun) := by
  refine cauchySeq_of_summable_dist ?_
  let B : ℝ := BN D mode c ‖v (eventV mode ω)‖ w f g ω
  let K : ℝ := κN D mode c w f ω
  have hB : 0 ≤ B := nonneg_BN mode c (norm_nonneg _) w f g ω
  have hK : 0 ≤ K := nonneg_κN mode c w f ω
  have hsum : Summable (fun n : ℕ ↦ (B * T) * ((K * T) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (K * T)).mul_left (B * T)
  refine hsum.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun n ↦ ?_
  rw [dist_comm, dist_eq_norm]
  have hbound := norm_picardIter_succ_sub_toFun_le hT mode c w f g v n ω
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  calc ‖(picardIter hT mode c w f g v (n + 1) ω).toFun -
          (picardIter hT mode c w f g v n ω).toFun‖
      ≤ B * K ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ) := hbound
    _ ≤ B * K ^ n * T ^ (n + 1) / (n.factorial : ℝ) := by
        exact div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
    _ = (B * T) * ((K * T) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow, pow_succ]
        ring

/-- `C⁰([0, T], X)` limit of the Picard sequence `picardIter`. -/
def nrnfSolC0 (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    C(Set.Icc (0 : ℝ) T, PhaseSpace D c) :=
  limUnder atTop (fun n ↦ (picardIter hT mode c w f g v n ω).toFun)

theorem tendsto_picardIter_toFun (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Tendsto (fun n ↦ (picardIter hT mode c w f g v n ω).toFun) atTop
      (𝓝 (nrnfSolC0 hT mode c w f g v ω)) :=
  (cauchySeq_picardIter_toFun hT mode c w f g v ω).tendsto_limUnder

/-- Canonical `C¹([0, T], X)`-valued solution `u(ω) = φ(nrnfSolC0(ω), ω)`
(`thm:existenceRealisationLNF`). -/
def nrnfSol (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ContDiffOneIcc T hT (PhaseSpace D c) :=
  volterraPhi hT mode c w f g v (nrnfSolC0 hT mode c w f g v ω) ω

theorem nrnfSol_def (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    nrnfSol hT mode c w f g v ω =
      volterraPhi hT mode c w f g v (nrnfSolC0 hT mode c w f g v ω) ω :=
  rfl

theorem nrnfSol_toFun_eq_nrnfSolC0 (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    (nrnfSol hT mode c w f g v ω).toFun = nrnfSolC0 hT mode c w f g v ω := by
  have h1 : Tendsto (fun n ↦ (picardIter hT mode c w f g v (n + 1) ω).toFun) atTop
      (𝓝 (nrnfSolC0 hT mode c w f g v ω)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_picardIter_toFun hT mode c w f g v ω)
  have h2 : Tendsto (fun n ↦ (picardIter hT mode c w f g v (n + 1) ω).toFun) atTop
      (𝓝 (nrnfSol hT mode c w f g v ω).toFun) :=
    ((continuous_volterraPhi_toFun hT mode c w f g v ω).continuousAt.tendsto).comp
      (tendsto_picardIter_toFun hT mode c w f g v ω)
  exact (tendsto_nhds_unique h1 h2).symm

theorem tendsto_picardIter_succ (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Tendsto (fun n ↦ picardIter hT mode c w f g v (n + 1) ω) atTop
      (𝓝 (nrnfSol hT mode c w f g v ω)) :=
  ((continuous_volterraPhi hT mode c w f g v ω).continuousAt.tendsto).comp
    (tendsto_picardIter_toFun hT mode c w f g v ω)

theorem nrnfSol_eq_volterraPhi (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    nrnfSol hT mode c w f g v ω =
      volterraPhi hT mode c w f g v (nrnfSol hT mode c w f g v ω).toFun ω := by
  rw [nrnfSol_toFun_eq_nrnfSolC0, nrnfSol_def]

theorem isNRNFPathSolution_nrnfSol (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    IsNRNFPathSolution hT mode c w f g v ω (nrnfSol hT mode c w f g v ω) :=
  (isNRNFPathSolution_iff_eq_volterraPhi hT mode c w f g v ω _).mpr
    (nrnfSol_eq_volterraPhi hT mode c w f g v ω)

/-- Pathwise uniqueness (`Step 3` of `thm:existenceRealisationLNF`): any two solutions at `ω`
coincide in `C¹([0, T], X)`. -/
theorem eq_of_isNRNFPathSolution (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u₁ u₂ : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu₁ : IsNRNFPathSolution hT mode c w f g v ω u₁)
    (hu₂ : IsNRNFPathSolution hT mode c w f g v ω u₂) :
    u₁ = u₂ := by
  obtain ⟨L, hL⟩ := lipschitzWith_randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω
  have hg_cont : ContinuousOn (fun s ↦ g (eventG mode ω) (Set.projIcc 0 T hT.le s))
      (Set.Icc 0 T) :=
    ((g (eventG mode ω)).continuous.comp continuous_projIcc).continuousOn
  have hs₁ := isSemilinearEvolutionSolution_of_isNRNFPathSolution hT mode c w f g v hu₁
  have hs₂ := isSemilinearEvolutionSolution_of_isNRNFPathSolution hT mode c w f g v hu₂
  have heqOn := hs₁.eqOn hT.le hL hg_cont hs₂
  ext t
  have hpt := heqOn t.2
  simp only [Set.projIcc_of_mem hT.le t.2, ContDiffOneIcc.toFun_apply] at hpt
  exact hpt

theorem eq_nrnfSol_of_isNRNFPathSolution (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) {ω : EventOmega mode Ωw Ωf Ωg Ωv}
    {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFPathSolution hT mode c w f g v ω u) :
    u = nrnfSol hT mode c w f g v ω :=
  eq_of_isNRNFPathSolution hT mode c w f g v hu (isNRNFPathSolution_nrnfSol hT mode c w f g v ω)

/-- `ℙ`-almost sure uniqueness of solutions to `prob:NRNF` (`Step 3` of
`thm:existenceRealisationLNF`). -/
theorem nrnfSol_ae_unique
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u) :
    u =ᵐ[eventMeasure mode μw μf μg μv] nrnfSol hT mode c w f g v := by
  filter_upwards [hu.2] with ω hω
  exact eq_nrnfSol_of_isNRNFPathSolution hT mode c w f g v hω

/-- Step 4 of `thm:existenceRealisationLNF` (`C¹` codomain): `nrnfSol` is a strongly
`ℙ`-measurable `C¹([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_nrnfSol
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (nrnfSol hT mode c w f g v) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ aestronglyMeasurable_picardIter hT mode c μw μf μg μv hw hf hg hv (n + 1))
    (.of_forall fun ω ↦ tendsto_picardIter_succ hT mode c w f g v ω)

/-- Step 4 of `thm:existenceRealisationLNF` (`C⁰` codomain): `ω ↦ (nrnfSol ω).toFun` is a
strongly `ℙ`-measurable `C⁰([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_nrnfSol_toFun
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ (nrnfSol hT mode c w f g v ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_nrnfSol hT mode c μw μf μg μv hw hf hg hv)

/-- `nrnfSol` solves `prob:NRNF` (`IsNRNFSolution`). -/
theorem isNRNFSolution_nrnfSol
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsNRNFSolution hT mode c μw μf μg μv w f g v (nrnfSol hT mode c w f g v) :=
  ⟨aestronglyMeasurable_nrnfSol hT mode c μw μf μg μv hw hf hg hv,
   .of_forall fun ω ↦ isNRNFPathSolution_nrnfSol hT mode c w f g v ω⟩

end WellPosedness

end Papers.arxiv_2505_16343
