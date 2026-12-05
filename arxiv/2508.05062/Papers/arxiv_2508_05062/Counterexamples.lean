module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Badings, Alessandro Abate,
   "Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical
   Systems", arXiv:2508.05062 (v1), https://arxiv.org/abs/2508.05062v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05062.RMDP

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

This module provides compiling genuine-carrier counterexamples on Polish Borel RMDPs for the source
statement refinements documented in `Papers/arxiv_2508_05062/README.md` (`## Formalization Notes`)
for Thom Badings and Alessandro Abate, *Probabilistic Alternating Simulations for Policy Synthesis
in Uncertain Stochastic Dynamical Systems* (`arXiv:2508.05062v1`), proved under standard Lean
axioms:

1. **`counterexample_interfaceSet_empty_off_rel`**: Lemma 1 (`lemma:nonempty_interface`, `line 395`)
   fails when $(x_1, x_2) \notin \mathcal{R}$, even under the identity PASR.
2. **`counterexample_liftedRel_image_measure_ne`**: the intermediate proof step in Lemma 2
   (`lemma:observations`, `line 432`) claiming
   $\mathbb{P}(x'_1 \in X_1) = \mathbb{P}(x'_2 \in \mathcal{R}(X_1))$ fails for non-saturated
   Borel sets $X_1 \subseteq \mathbb{X}_1$ (while Lemma 2 itself holds via preimages in
   `pasr_oneStep_observation`).
3. **`counterexample_pasr_randomized_policy`**: Theorem 2 (`thm:PASR_synthesis`, `lines 444–457`)
   fails when the abstract policy $\mu_2$ is randomized (`def:policy`), even when $\mathcal{R}$ is
   the identity relation.
4. **`counterexample_pasr_markov_adversary`**: Theorem 2 (`thm:PASR_synthesis`, `lines 444–457`)
   fails against strictly Markov abstract adversaries $\tau_2$ (`def:adversary`) on multi-step
   trajectory events when $\mathcal{R}$ merges states, even for deterministic policies.

## Main declarations

- `Papers.arxiv_2508_05062.counterexample_interfaceSet_empty_off_rel`
- `Papers.arxiv_2508_05062.counterexample_liftedRel_image_measure_ne`
- `Papers.arxiv_2508_05062.counterexample_pasr_randomized_policy`
- `Papers.arxiv_2508_05062.counterexample_pasr_markov_adversary`

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Lemma `\label{lemma:nonempty_interface}` (`line 395`):
    `counterexample_interfaceSet_empty_off_rel`.
  - Proof of Lemma `\label{lemma:observations}` (`line 432`):
    `counterexample_liftedRel_image_measure_ne`.
  - Theorem `\label{thm:PASR_synthesis}` (`lines 444–457`):
    `counterexample_pasr_randomized_policy`, `counterexample_pasr_markov_adversary`.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_05062

section SourceRefinementCounterexamples

private def mkHist0 {X : Type*} (x₀ : X) : Π _ : Finset.Iic 0, X :=
  fun _ ↦ x₀

private def mkHist1 {X : Type*} (x₀ x₁ : X) : Π _ : Finset.Iic 1, X :=
  fun i ↦ if i.1 = 0 then x₀ else x₁

private lemma frestrictLe_zero_eq {X : Type*} (x : ℕ → X) :
    Preorder.frestrictLe 0 x = mkHist0 (x 0) := by
  funext ⟨i, hi⟩
  simp only [Finset.mem_Iic, nonpos_iff_eq_zero] at hi
  subst hi
  rfl

private lemma frestrictLe_one_eq {X : Type*} (x : ℕ → X) :
    Preorder.frestrictLe 1 x = mkHist1 (x 0) (x 1) := by
  funext ⟨i, hi⟩
  simp only [Finset.mem_Iic] at hi
  interval_cases i <;> rfl

/-! #### Counterexample 1: `lemma:nonempty_interface` (`line 395`) off the relation `R` -/

/-- Two-state identity RMDP used in `counterexample_interfaceSet_empty_off_rel`. -/
noncomputable def ce1RMDP : RMDP Bool PUnit.{1} PUnit.{1} Bool where
  initState := ⟨Measure.dirac false, inferInstance⟩
  kernel := Kernel.deterministic (fun p : (Bool × PUnit.{1}) × PUnit.{1} ↦ p.1.1)
    measurable_fst.fst
  label := fun b ↦ {b}

/-- **Counterexample to unguarded `lemma:nonempty_interface` (`main_CDC.tex` line 395)**:
`ce1RMDP` satisfies all standing RMDP hypotheses (`IsMarkovKernel`, `Measurable label`),
`R = {p | p.1 = p.2}` is measurable, and `IsPASR ce1RMDP ce1RMDP R` holds, yet for the unrelated
pair `(false, true) ∉ R`, `interfaceSet ce1RMDP ce1RMDP R false true () = ∅`. -/
theorem counterexample_interfaceSet_empty_off_rel :
    let R : Set (Bool × Bool) := {p | p.1 = p.2}
    IsMarkovKernel ce1RMDP.kernel ∧
      Measurable ce1RMDP.label ∧
      MeasurableSet R ∧
      IsPASR ce1RMDP ce1RMDP R ∧
      (false, true) ∉ R ∧
      interfaceSet ce1RMDP ce1RMDP R false true (PUnit.unit : PUnit.{1}) = ∅ := by
  let R : Set (Bool × Bool) := {p | p.1 = p.2}
  have hker : IsMarkovKernel ce1RMDP.kernel := by
    dsimp only [ce1RMDP]
    infer_instance
  have hsingle : IsSingleValuedRel R := fun x ↦ ⟨x, rfl, fun _ ht ↦ ht.symm⟩
  have hdiag : ∀ μ : Measure Bool, IsProbabilityMeasure μ → LiftedRel R μ μ :=
    fun μ hμ ↦ @liftedRel_of_map_eq _ _ _ _ R μ hμ id measurable_id μ (Measure.map_id)
      (fun _ ↦ rfl)
  have hPASR : IsPASR ce1RMDP ce1RMDP R := by
    refine ⟨hsingle, hdiag ce1RMDP.initState.1 ce1RMDP.initState.2, ?_,
      fun _ _ hxy ↦ congrArg (fun b ↦ ({b} : Set Bool)) hxy⟩
    intro x y hxy u₂
    dsimp only [R, mem_ofPred_eq] at hxy
    subst hxy
    refine ⟨(PUnit.unit : PUnit.{1}), fun v₁ ↦ ⟨(PUnit.unit : PUnit.{1}), ?_⟩⟩
    simpa only [ce1RMDP, Kernel.deterministic_apply] using hdiag _ inferInstance
  refine ⟨hker, measurable_of_countable _, MeasurableSet.of_discrete, hPASR, by simp, ?_⟩
  ext u₁
  simp only [mem_interfaceSet, mem_empty_iff_false, iff_false, not_forall, not_exists]
  refine ⟨(PUnit.unit : PUnit.{1}), fun v₂ hlift ↦ ?_⟩
  have hmap := liftedRel_map_eq hsingle measurable_id hlift
  have hrelFun : relFun R hsingle = id :=
    funext fun x ↦ (eq_relFun_of_mem R hsingle (rfl : (x, x) ∈ R)).symm
  rw [hrelFun, Measure.map_id] at hmap
  simp only [ce1RMDP, Kernel.deterministic_apply] at hmap
  have hfalse := congrArg (fun μ : Measure Bool ↦ μ {false}) hmap
  simp at hfalse

/-! #### Counterexample 2: Intermediate proof step in `lemma:observations` (`line 432`) -/

/-- Uniform distribution on `Bool` used in `counterexample_liftedRel_image_measure_ne`. -/
noncomputable def ce2HalfBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance instIsProbabilityMeasureCe2HalfBool : IsProbabilityMeasure ce2HalfBool := by
  refine ⟨?_⟩
  simp only [ce2HalfBool, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Two-state concrete RMDP used in `counterexample_liftedRel_image_measure_ne`. -/
noncomputable def ce2RMDP₁ : RMDP Bool PUnit.{1} PUnit.{1} Bool where
  initState := ⟨ce2HalfBool, instIsProbabilityMeasureCe2HalfBool⟩
  kernel := Kernel.const ((Bool × PUnit.{1}) × PUnit.{1}) ce2HalfBool
  label := fun _ ↦ ∅

/-- One-state abstract RMDP used in `counterexample_liftedRel_image_measure_ne`. -/
noncomputable def ce2RMDP₂ : RMDP PUnit.{1} PUnit.{1} PUnit.{1} Bool where
  initState := ⟨Measure.dirac (PUnit.unit : PUnit.{1}), inferInstance⟩
  kernel := Kernel.const ((PUnit.{1} × PUnit.{1}) × PUnit.{1})
    (Measure.dirac (PUnit.unit : PUnit.{1}))
  label := fun _ ↦ ∅

/-- **Counterexample to the proof equation in `lemma:observations` (`main_CDC.tex` line 432)**:
`ce2RMDP₁` and `ce2RMDP₂` satisfy all standing RMDP hypotheses (`IsMarkovKernel`,
`Measurable label`), `R = Set.univ` is measurable, and `IsPASR ce2RMDP₁ ce2RMDP₂ R` holds with
`(T₁, T₂) ∈ R^P` for `T₁ = 1/2 δ_false + 1/2 δ_true` and `T₂ = δ_()`, yet for the non-saturated
Borel set `X₁ = {false}`, `T₁(X₁) = 1/2 ≠ 1 = T₂(R(X₁))`. -/
theorem counterexample_liftedRel_image_measure_ne :
    let R : Set (Bool × PUnit.{1}) := Set.univ
    IsMarkovKernel ce2RMDP₁.kernel ∧
      IsMarkovKernel ce2RMDP₂.kernel ∧
      Measurable ce2RMDP₁.label ∧
      Measurable ce2RMDP₂.label ∧
      MeasurableSet R ∧
      IsPASR ce2RMDP₁ ce2RMDP₂ R ∧
      LiftedRel R (ce2RMDP₁.kernel ((false, (PUnit.unit : PUnit.{1})), (PUnit.unit : PUnit.{1})))
        (ce2RMDP₂.kernel (((PUnit.unit : PUnit.{1}), (PUnit.unit : PUnit.{1})),
          (PUnit.unit : PUnit.{1}))) ∧
      MeasurableSet ({false} : Set Bool) ∧
      ce2RMDP₁.kernel ((false, (PUnit.unit : PUnit.{1})), (PUnit.unit : PUnit.{1})) {false} ≠
        ce2RMDP₂.kernel (((PUnit.unit : PUnit.{1}), (PUnit.unit : PUnit.{1})),
          (PUnit.unit : PUnit.{1}))
          (relSetImage R ({false} : Set Bool)) := by
  let R : Set (Bool × PUnit.{1}) := Set.univ
  have hker₁ : IsMarkovKernel ce2RMDP₁.kernel := by
    dsimp only [ce2RMDP₁]
    infer_instance
  have hker₂ : IsMarkovKernel ce2RMDP₂.kernel := by
    dsimp only [ce2RMDP₂]
    infer_instance
  have hsingle : IsSingleValuedRel R :=
    fun _ ↦ ⟨(PUnit.unit : PUnit.{1}), trivial, fun _ _ ↦ rfl⟩
  have hlift : LiftedRel R ce2HalfBool (Measure.dirac (PUnit.unit : PUnit.{1})) := by
    refine @liftedRel_of_map_eq _ _ _ _ R ce2HalfBool _ (fun _ ↦ (PUnit.unit : PUnit.{1}))
      measurable_const (Measure.dirac (PUnit.unit : PUnit.{1})) ?_ (fun _ ↦ trivial)
    refine Measure.ext fun s _ ↦ ?_
    by_cases hs : (PUnit.unit : PUnit.{1}) ∈ s
    · have hpre : (fun _ : Bool ↦ (PUnit.unit : PUnit.{1})) ⁻¹' s = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ hs
      rw [Measure.map_apply measurable_const (MeasurableSet.of_discrete (s := s)), hpre,
        measure_univ, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s)),
        Set.indicator_of_mem hs, Pi.one_apply]
    · have hpre : (fun _ : Bool ↦ (PUnit.unit : PUnit.{1})) ⁻¹' s = ∅ := by
        ext b; simp [hs]
      rw [Measure.map_apply measurable_const (MeasurableSet.of_discrete (s := s)), hpre,
        measure_empty, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s)),
        Set.indicator_of_notMem hs]
  have hPASR : IsPASR ce2RMDP₁ ce2RMDP₂ R := by
    refine ⟨hsingle, hlift,
      fun _ _ _ _ ↦ ⟨(PUnit.unit : PUnit.{1}), fun _ ↦ ⟨(PUnit.unit : PUnit.{1}), hlift⟩⟩,
      fun _ _ _ ↦ rfl⟩
  refine ⟨hker₁, hker₂, measurable_const, measurable_const, MeasurableSet.univ, hPASR, hlift,
    MeasurableSet.of_discrete (s := ({false} : Set Bool)), ?_⟩
  have hlhs : ce2RMDP₁.kernel ((false, (PUnit.unit : PUnit.{1})), (PUnit.unit : PUnit.{1}))
      {false} = (1 / 2 : ℝ≥0∞) := by
    simp [ce2RMDP₁, ce2HalfBool]
  have hrelIm : relSetImage R ({false} : Set Bool) = Set.univ := by
    ext u
    simp [R, mem_relSetImage]
  have hrhs : ce2RMDP₂.kernel (((PUnit.unit : PUnit.{1}), (PUnit.unit : PUnit.{1})),
      (PUnit.unit : PUnit.{1}))
      (relSetImage R ({false} : Set Bool)) = 1 := by
    rw [hrelIm]
    simp [ce2RMDP₂]
  rw [hlhs, hrhs]
  norm_num

/-! #### Counterexample 3: Failure of `thm:PASR_synthesis` for randomized policies `μ₂` -/

/-- Initial state `0` in `Fin 3` for `counterexample_pasr_randomized_policy`. -/
def ce3Start : Fin 3 := 0
/-- Winning state `1` in `Fin 3` for `counterexample_pasr_randomized_policy`. -/
def ce3Win : Fin 3 := 1
/-- Losing state `2` in `Fin 3` for `counterexample_pasr_randomized_policy`. -/
def ce3Lose : Fin 3 := 2

/-- Labelling function for `ce3RMDP₁` and `ce3RMDP₂`. -/
def ce3Label : Fin 3 → Set Bool :=
  fun s ↦ if s = ce3Win then {true} else ∅

/-- Transition function for `ce3RMDP₁`. -/
def ce3Next₁ : ((Fin 3 × PUnit.{1}) × Bool) → Fin 3 :=
  fun p ↦ if p.1.1 = ce3Start then (if p.2 then ce3Win else ce3Lose) else p.1.1

/-- Transition function for `ce3RMDP₂`. -/
def ce3Next₂ : ((Fin 3 × Bool) × Bool) → Fin 3 :=
  fun p ↦ if p.1.1 = ce3Start then (if p.1.2 = p.2 then ce3Win else ce3Lose) else p.1.1

/-- Concrete 3-state RMDP with singleton action `PUnit` used in
`counterexample_pasr_randomized_policy`. -/
noncomputable def ce3RMDP₁ : RMDP (Fin 3) PUnit.{1} Bool Bool where
  initState := ⟨Measure.dirac ce3Start, inferInstance⟩
  kernel := Kernel.deterministic ce3Next₁ (measurable_of_countable ce3Next₁)
  label := ce3Label

/-- Abstract 3-state matching-pennies RMDP used in `counterexample_pasr_randomized_policy`. -/
noncomputable def ce3RMDP₂ : RMDP (Fin 3) Bool Bool Bool where
  initState := ⟨Measure.dirac ce3Start, inferInstance⟩
  kernel := Kernel.deterministic ce3Next₂ (measurable_of_countable ce3Next₂)
  label := ce3Label

instance instIsMarkovKernelCe3RMDP₁ : IsMarkovKernel ce3RMDP₁.kernel := by
  dsimp only [ce3RMDP₁]
  infer_instance

instance instIsMarkovKernelCe3RMDP₂ : IsMarkovKernel ce3RMDP₂.kernel := by
  dsimp only [ce3RMDP₂]
  infer_instance

/-- Uniform probability measure on `Bool` used in `ce3RandPolicy₂`. -/
noncomputable def ce3UniformBool : ProbabilityMeasure Bool :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false, by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩

/-- Uniformly randomized Markov policy on `Bool` used in `counterexample_pasr_randomized_policy`. -/
noncomputable def ce3RandPolicy₂ : MarkovPolicy (Fin 3) Bool :=
  MarkovPolicy.ofProba (fun _ _ ↦ ce3UniformBool) (fun _ ↦ measurable_const)

instance instIsMarkovKernelCe3RandPolicy₂ (k : ℕ) :
    IsMarkovKernel (ce3RandPolicy₂ k) :=
  instIsMarkovKernelMarkovPolicyOfProba _ _ k

private lemma ce3_step1_win_prob {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (M : RMDP (Fin 3) U V Bool) [IsMarkovKernel M.kernel]
    (hinit : M.initState.1 = Measure.dirac ce3Start)
    (μ : MarkovPolicy (Fin 3) U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary (Fin 3) V) [∀ k, IsMarkovKernel (τ k)] :
    M.trajMeasure μ τ {x : ℕ → Fin 3 | x 1 = ce3Win} =
      ∫⁻ p : U × V, M.kernel ((ce3Start, p.1), p.2) {ce3Win}
        ∂((μ 0 ce3Start).prod (τ 0 ce3Start)) := by
  let P : Measure (ℕ → Fin 3) := M.trajMeasure μ τ
  have hP0 : P.map (fun x ↦ x 0) = Measure.dirac ce3Start := by
    rw [← hinit]
    exact @Kernel.map_zero_univTrajMeasure (fun _ : ℕ ↦ Fin 3) _ _ M.initState.1 M.initState.2
      (M.histStepKernel μ (MarkovAdversary.toHistory τ))
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k)
  have hP0_hist : P.map (Preorder.frestrictLe 0) = Measure.dirac (mkHist0 ce3Start) := by
    have hcomp : Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin 3) 0 =
        mkHist0 ∘ (fun x : ℕ → Fin 3 ↦ x 0) :=
      funext frestrictLe_zero_eq
    have hmk_meas : Measurable (mkHist0 : Fin 3 → Π _ : Finset.Iic 0, Fin 3) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [hcomp, ← Measure.map_map hmk_meas (measurable_pi_apply 0), hP0,
      Measure.map_dirac' hmk_meas ce3Start]
  have hstep := @Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ Fin 3) _ _
    M.initState.1 M.initState.2 (M.histStepKernel μ (MarkovAdversary.toHistory τ))
    (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k) 0
  have hpair_meas : Measurable (fun x : ℕ → Fin 3 ↦ (Preorder.frestrictLe 0 x, x 1)) :=
    (Preorder.measurable_frestrictLe 0).prodMk (measurable_pi_apply 1)
  have hset_eq : {x : ℕ → Fin 3 | x 1 = ce3Win} =
      (fun x : ℕ → Fin 3 ↦ (Preorder.frestrictLe 0 x, x 1)) ⁻¹'
        (Set.univ ×ˢ ({ce3Win} : Set (Fin 3))) := by
    ext x; simp
  have hS_meas : MeasurableSet (Set.univ ×ˢ ({ce3Win} : Set (Fin 3))) :=
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Π _ : Finset.Iic 0, Fin 3))).prod
      (MeasurableSet.of_discrete (s := ({ce3Win} : Set (Fin 3))))
  change P {x : ℕ → Fin 3 | x 1 = ce3Win} = _
  rw [hset_eq, ← Measure.map_apply hpair_meas hS_meas]
  have hmap_eq : P.map (fun x ↦ (Preorder.frestrictLe 0 x, x 1)) =
      (P.map (Preorder.frestrictLe 0)).univCompProd
        (M.histStepKernel μ (MarkovAdversary.toHistory τ) 0) := by
    dsimp only [P]
    exact hstep.symm
  rw [hmap_eq, Measure.univCompProd_apply _ _ hS_meas]
  let g0 : (Π _ : Finset.Iic 0, Fin 3) → ℝ≥0∞ :=
    fun h ↦ M.histStepKernel μ (MarkovAdversary.toHistory τ) 0 h
      (Prod.mk h ⁻¹' (Set.univ ×ˢ ({ce3Win} : Set (Fin 3))))
  have hg0_borel : Measurable g0 := measurable_of_countable g0
  change ∫⁻ h, g0 h ∂(P.map (Preorder.frestrictLe 0)).toUniversallyMeasurable = _
  rw [lintegral_toUniversallyMeasurable _ (hg0_borel.mono (le_universallyMeasurable _) le_rfl),
    hP0_hist, lintegral_dirac' _ hg0_borel]
  dsimp only [g0]
  have hslice : Prod.mk (mkHist0 ce3Start) ⁻¹' (Set.univ ×ˢ ({ce3Win} : Set (Fin 3))) =
      {ce3Win} := by
    ext y; simp
  rw [hslice, RMDP.histStepKernel_apply_set M μ (MarkovAdversary.toHistory τ) 0
    (mkHist0 ce3Start) (MeasurableSet.of_discrete (s := ({ce3Win} : Set (Fin 3))))]
  rfl

/-- **Counterexample to `thm:PASR_synthesis` (`main_CDC.tex` lines 444–457) for randomized policies
$\mu_2$**: `ce3RMDP₁` and `ce3RMDP₂` satisfy all standing RMDP hypotheses (`IsMarkovKernel`,
`Measurable label`), `R = {p | p.1 = p.2}` is measurable, and `IsPASR ce3RMDP₁ ce3RMDP₂ R` holds,
yet the uniformly randomized policy `ce3RandPolicy₂` guarantees worst-case probability `1 / 2` of
observing `{true}` at step `1` whereas every Markov policy $\mu_1$ of `ce3RMDP₁` achieves
worst-case probability `0 < 1 / 2`. -/
theorem counterexample_pasr_randomized_policy :
    let R : Set (Fin 3 × Fin 3) := {p | p.1 = p.2}
    let φ : Set (ℕ → Set Bool) := {ω | ω 1 = {true}}
    IsMarkovKernel ce3RMDP₁.kernel ∧
      IsMarkovKernel ce3RMDP₂.kernel ∧
      Measurable ce3RMDP₁.label ∧
      Measurable ce3RMDP₂.label ∧
      MeasurableSet R ∧
      IsPASR ce3RMDP₁ ce3RMDP₂ R ∧
      MeasurableSet φ ∧
      (∀ (τ₂ : MarkovAdversary (Fin 3) Bool) [∀ k, IsMarkovKernel (τ₂ k)],
        ce3RMDP₂.labelTrajMeasure ce3RandPolicy₂ τ₂ φ = (1 / 2 : ℝ≥0∞)) ∧
      (∀ (μ₁ : MarkovPolicy (Fin 3) PUnit.{1}) [∀ k, IsMarkovKernel (μ₁ k)],
        ∃ (τ₁ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
          ce3RMDP₁.labelTrajMeasure μ₁ τ₁ φ = 0) ∧
      (∀ (μ₁ : MarkovPolicy (Fin 3) PUnit.{1}) [∀ k, IsMarkovKernel (μ₁ k)],
        (⨅ (τ₁ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
          ce3RMDP₁.labelTrajMeasure μ₁ τ₁ φ) <
        (⨅ (τ₂ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
          ce3RMDP₂.labelTrajMeasure ce3RandPolicy₂ τ₂ φ)) := by
  let R : Set (Fin 3 × Fin 3) := {p | p.1 = p.2}
  let φ : Set (ℕ → Set Bool) := {ω | ω 1 = {true}}
  have hsingle : IsSingleValuedRel R := fun x ↦ ⟨x, rfl, fun _ ht ↦ ht.symm⟩
  have hdiag : ∀ μ : Measure (Fin 3), IsProbabilityMeasure μ → LiftedRel R μ μ :=
    fun μ hμ ↦ @liftedRel_of_map_eq _ _ _ _ R μ hμ id measurable_id μ (Measure.map_id)
      (fun _ ↦ rfl)
  have hPASR : IsPASR ce3RMDP₁ ce3RMDP₂ R := by
    refine ⟨hsingle, hdiag ce3RMDP₁.initState.1 ce3RMDP₁.initState.2, ?_,
      fun _ _ hxy ↦ congrArg ce3Label hxy⟩
    intro x y hxy u₂
    dsimp only [R, mem_ofPred_eq] at hxy
    subst hxy
    refine ⟨(PUnit.unit : PUnit.{1}), fun v₁ ↦ ?_⟩
    fin_cases x
    · cases v₁ with
      | true =>
        refine ⟨u₂, ?_⟩
        have hstep : ce3Next₁ ((⟨0, by decide⟩, (PUnit.unit : PUnit.{1})), true) =
            ce3Next₂ ((⟨0, by decide⟩, u₂), u₂) := by
          cases u₂ <;> decide
        dsimp only [ce3RMDP₁, ce3RMDP₂]
        rw [Kernel.deterministic_apply, Kernel.deterministic_apply, hstep]
        exact hdiag (Measure.dirac (ce3Next₂ ((⟨0, by decide⟩, u₂), u₂))) inferInstance
      | false =>
        refine ⟨!u₂, ?_⟩
        have hstep : ce3Next₁ ((⟨0, by decide⟩, (PUnit.unit : PUnit.{1})), false) =
            ce3Next₂ ((⟨0, by decide⟩, u₂), !u₂) := by
          cases u₂ <;> decide
        dsimp only [ce3RMDP₁, ce3RMDP₂]
        rw [Kernel.deterministic_apply, Kernel.deterministic_apply, hstep]
        exact hdiag (Measure.dirac (ce3Next₂ ((⟨0, by decide⟩, u₂), !u₂))) inferInstance
    · refine ⟨false, ?_⟩
      dsimp only [ce3RMDP₁, ce3RMDP₂]
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
      exact hdiag (Measure.dirac ce3Win) inferInstance
    · refine ⟨false, ?_⟩
      dsimp only [ce3RMDP₁, ce3RMDP₂]
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
      exact hdiag (Measure.dirac ce3Lose) inferInstance
  have hφ : MeasurableSet φ := by
    change MeasurableSet
      ((fun ω : ℕ → Set Bool ↦ ω 1) ⁻¹' ({({true} : Set Bool)} : Set (Set Bool)))
    exact (measurable_pi_apply 1)
      (MeasurableSet.of_discrete (s := ({({true} : Set Bool)} : Set (Set Bool))))
  have hprob₂ : ∀ (τ₂ : MarkovAdversary (Fin 3) Bool) [∀ k, IsMarkovKernel (τ₂ k)],
      ce3RMDP₂.labelTrajMeasure ce3RandPolicy₂ τ₂ φ = (1 / 2 : ℝ≥0∞) := by
    intro τ₂ _
    rw [ce3RMDP₂.labelTrajMeasure_apply ce3RandPolicy₂ τ₂ (measurable_of_countable _) hφ]
    have hpre : {x : ℕ → Fin 3 | ce3RMDP₂.labelTraj x ∈ φ} = {x | x 1 = ce3Win} := by
      ext x
      simp only [φ, mem_ofPred_eq, ce3RMDP₂]
      change (if x 1 = ce3Win then ({true} : Set Bool) else ∅) = {true} ↔ x 1 = ce3Win
      split_ifs with h <;> simp [h]
    rw [hpre, ce3_step1_win_prob ce3RMDP₂ rfl ce3RandPolicy₂ τ₂]
    have hmeas_uv : Measurable (fun p : Bool × Bool ↦
        ce3RMDP₂.kernel ((ce3Start, p.1), p.2) {ce3Win}) :=
      measurable_of_countable _
    have : IsProbabilityMeasure (τ₂ 0 ce3Start) := inferInstance
    have hunif_val : (ce3UniformBool : Measure Bool) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl
    rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable,
      ce3RandPolicy₂, MarkovPolicy.ofProba_apply, hunif_val]
    simp only [lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul]
    have hsum : ∀ v₂ : Bool,
        (1 / 2 : ℝ≥0∞) * ce3RMDP₂.kernel ((ce3Start, true), v₂) {ce3Win} +
          (1 / 2 : ℝ≥0∞) * ce3RMDP₂.kernel ((ce3Start, false), v₂) {ce3Win} =
        (1 / 2 : ℝ≥0∞) := by
      intro v₂
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      cases v₂ <;>
        simp [ce3RMDP₂, Kernel.deterministic_apply, ce3Next₂, ce3Start, ce3Win, ce3Lose,
          h12.symm]
    rw [← lintegral_const_mul _ (measurable_of_countable _),
      ← lintegral_const_mul _ (measurable_of_countable _),
      ← lintegral_add_left (measurable_of_countable _),
      lintegral_congr hsum, lintegral_const, measure_univ, mul_one]
  have hprob₁ : ∀ (μ₁ : MarkovPolicy (Fin 3) PUnit.{1}) [∀ k, IsMarkovKernel (μ₁ k)],
      ∃ (τ₁ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        ce3RMDP₁.labelTrajMeasure μ₁ τ₁ φ = 0 := by
    intro μ₁ _
    let τ₁ : MarkovAdversary (Fin 3) Bool :=
      MarkovAdversary.deterministic (fun _ _ ↦ false) (fun _ ↦ measurable_const)
    refine ⟨τ₁, fun k ↦ instIsMarkovKernelMarkovAdversaryDeterministic _ _ k, ?_⟩
    rw [ce3RMDP₁.labelTrajMeasure_apply μ₁ τ₁ (measurable_of_countable _) hφ]
    have hpre : {x : ℕ → Fin 3 | ce3RMDP₁.labelTraj x ∈ φ} = {x | x 1 = ce3Win} := by
      ext x
      simp only [φ, mem_ofPred_eq, ce3RMDP₁]
      change (if x 1 = ce3Win then ({true} : Set Bool) else ∅) = {true} ↔ x 1 = ce3Win
      split_ifs with h <;> simp [h]
    rw [hpre, ce3_step1_win_prob ce3RMDP₁ rfl μ₁ τ₁]
    have hmeas_uv : Measurable (fun p : PUnit.{1} × Bool ↦
        ce3RMDP₁.kernel ((ce3Start, p.1), p.2) {ce3Win}) :=
      measurable_of_countable _
    have : IsProbabilityMeasure (τ₁ 0 ce3Start) :=
      (instIsMarkovKernelMarkovAdversaryDeterministic _ _ 0).isProbabilityMeasure _
    rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable]
    have hzero : ∀ u₁ : PUnit.{1},
        ∫⁻ v₁ : Bool, ce3RMDP₁.kernel ((ce3Start, u₁), v₁) {ce3Win} ∂(τ₁ 0 ce3Start) = 0 := by
      intro u₁
      simp [τ₁, MarkovAdversary.deterministic_apply,
        lintegral_dirac' _ (measurable_of_countable _),
        ce3RMDP₁, Kernel.deterministic_apply, ce3Next₁, ce3Start, ce3Win, ce3Lose]
    simp_rw [hzero]
    simp
  refine ⟨inferInstance, inferInstance, measurable_of_countable _, measurable_of_countable _,
    MeasurableSet.of_discrete, hPASR, hφ, hprob₂, hprob₁, ?_⟩
  intro μ₁ _
  obtain ⟨τ₁, hτ₁, hzero⟩ := hprob₁ μ₁
  let τ₂₀ : MarkovAdversary (Fin 3) Bool :=
    MarkovAdversary.deterministic (fun _ _ ↦ false) (fun _ ↦ measurable_const)
  have hτ₂₀ : ∀ k, IsMarkovKernel (τ₂₀ k) :=
    fun k ↦ instIsMarkovKernelMarkovAdversaryDeterministic _ _ k
  have hinf₁ :
      (⨅ (τ₁ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        ce3RMDP₁.labelTrajMeasure μ₁ τ₁ φ) = 0 :=
    le_antisymm ((iInf₂_le τ₁ hτ₁).trans_eq hzero) zero_le
  have hinf₂ :
      (⨅ (τ₂ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        ce3RMDP₂.labelTrajMeasure ce3RandPolicy₂ τ₂ φ) = (1 / 2 : ℝ≥0∞) :=
    le_antisymm ((iInf₂_le τ₂₀ hτ₂₀).trans_eq (hprob₂ τ₂₀))
      (le_iInf₂ fun τ₂ _ ↦ (hprob₂ τ₂).ge)
  rw [hinf₁, hinf₂]
  norm_num

/-! #### Counterexample 4: Failure of `thm:PASR_synthesis` for Markov adversaries `τ₂` -/

/-- Branching initial state `0` in `Fin 6`. -/
def ce4S0 : Fin 6 := 0
/-- Branching initial state `1` in `Fin 6`. -/
def ce4S1 : Fin 6 := 1
/-- Intermediate state `A` in `Fin 6` recording `ce4S0`. -/
def ce4SA : Fin 6 := 2
/-- Intermediate state `B` in `Fin 6` recording `ce4S1`. -/
def ce4SB : Fin 6 := 3
/-- Winning terminal state `4` in `Fin 6`. -/
def ce4SWin : Fin 6 := 4
/-- Losing terminal state `5` in `Fin 6`. -/
def ce4SLose : Fin 6 := 5

/-- Abstract initial state `0` in `Fin 5`. -/
def ce4T0 : Fin 5 := 0
/-- Abstract initial state `1` in `Fin 5`. -/
def ce4T1 : Fin 5 := 1
/-- Merged intermediate state `2` in `Fin 5`. -/
def ce4TM : Fin 5 := 2
/-- Abstract winning terminal state `3` in `Fin 5`. -/
def ce4TWin : Fin 5 := 3
/-- Abstract losing terminal state `4` in `Fin 5`. -/
def ce4TLose : Fin 5 := 4

/-- State-merging projection from `Fin 6` to `Fin 5` used in
`counterexample_pasr_markov_adversary`. -/
def ce4Merge : Fin 6 → Fin 5
  | ⟨0, _⟩ => ce4T0
  | ⟨1, _⟩ => ce4T1
  | ⟨2, _⟩ => ce4TM
  | ⟨3, _⟩ => ce4TM
  | ⟨4, _⟩ => ce4TWin
  | ⟨5, _⟩ => ce4TLose

/-- Labelling function for `ce4RMDP₁`. -/
def ce4Label₁ (s : Fin 6) : Set Bool :=
  if s = ce4S0 ∨ s = ce4SWin then {true} else ∅

/-- Labelling function for `ce4RMDP₂`. -/
def ce4Label₂ (t : Fin 5) : Set Bool :=
  if t = ce4T0 ∨ t = ce4TWin then {true} else ∅

/-- Transition function for `ce4RMDP₁`. -/
def ce4Next₁ (p : (Fin 6 × PUnit.{1}) × Bool) : Fin 6 :=
  match p.1.1 with
  | ⟨0, _⟩ => ce4SA
  | ⟨1, _⟩ => ce4SB
  | ⟨2, _⟩ => if p.2 then ce4SWin else ce4SLose
  | ⟨3, _⟩ => if p.2 then ce4SWin else ce4SLose
  | ⟨4, _⟩ => ce4SWin
  | ⟨5, _⟩ => ce4SLose

/-- Transition function for `ce4RMDP₂`. -/
def ce4Next₂ (p : (Fin 5 × PUnit.{1}) × Bool) : Fin 5 :=
  match p.1.1 with
  | ⟨0, _⟩ => ce4TM
  | ⟨1, _⟩ => ce4TM
  | ⟨2, _⟩ => if p.2 then ce4TWin else ce4TLose
  | ⟨3, _⟩ => ce4TWin
  | ⟨4, _⟩ => ce4TLose

/-- Uniform initial distribution over `{ce4S0, ce4S1}` in `ce4RMDP₁`. -/
noncomputable def ce4Init₁ : Measure (Fin 6) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ce4S0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ce4S1

/-- Uniform initial distribution over `{ce4T0, ce4T1}` in `ce4RMDP₂`. -/
noncomputable def ce4Init₂ : Measure (Fin 5) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ce4T0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ce4T1

instance instIsProbabilityMeasureCe4Init₁ : IsProbabilityMeasure ce4Init₁ := by
  refine ⟨?_⟩
  simp only [ce4Init₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

instance instIsProbabilityMeasureCe4Init₂ : IsProbabilityMeasure ce4Init₂ := by
  refine ⟨?_⟩
  simp only [ce4Init₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Concrete 6-state branching RMDP used in `counterexample_pasr_markov_adversary`. -/
noncomputable def ce4RMDP₁ : RMDP (Fin 6) PUnit.{1} Bool Bool where
  initState := ⟨ce4Init₁, instIsProbabilityMeasureCe4Init₁⟩
  kernel := Kernel.deterministic ce4Next₁ (measurable_of_countable ce4Next₁)
  label := ce4Label₁

/-- Abstract 5-state merging RMDP used in `counterexample_pasr_markov_adversary`. -/
noncomputable def ce4RMDP₂ : RMDP (Fin 5) PUnit.{1} Bool Bool where
  initState := ⟨ce4Init₂, instIsProbabilityMeasureCe4Init₂⟩
  kernel := Kernel.deterministic ce4Next₂ (measurable_of_countable ce4Next₂)
  label := ce4Label₂

instance instIsMarkovKernelCe4RMDP₁ : IsMarkovKernel ce4RMDP₁.kernel := by
  dsimp only [ce4RMDP₁]
  infer_instance

instance instIsMarkovKernelCe4RMDP₂ : IsMarkovKernel ce4RMDP₂.kernel := by
  dsimp only [ce4RMDP₂]
  infer_instance

/-- Unique deterministic Markov policy on `Fin 6` with singleton action `PUnit`. -/
noncomputable def ce4DetPolicy₁ : MarkovPolicy (Fin 6) PUnit.{1} :=
  MarkovPolicy.deterministic (fun _ _ ↦ (PUnit.unit : PUnit.{1})) (fun _ ↦ measurable_const)

/-- Unique deterministic Markov policy on `Fin 5` with singleton action `PUnit`. -/
noncomputable def ce4DetPolicy₂ : MarkovPolicy (Fin 5) PUnit.{1} :=
  MarkovPolicy.deterministic (fun _ _ ↦ (PUnit.unit : PUnit.{1})) (fun _ ↦ measurable_const)

instance instIsMarkovKernelCe4DetPolicy₁ (k : ℕ) : IsMarkovKernel (ce4DetPolicy₁ k) :=
  instIsMarkovKernelMarkovPolicyDeterministic _ _ k

instance instIsMarkovKernelCe4DetPolicy₂ (k : ℕ) : IsMarkovKernel (ce4DetPolicy₂ k) :=
  instIsMarkovKernelMarkovPolicyDeterministic _ _ k

private lemma ce4_det_histStepKernel_apply {n : ℕ}
    (M : RMDP (Fin n) PUnit.{1} Bool Bool) (next : (Fin n × PUnit.{1}) × Bool → Fin n)
    (hker : M.kernel = Kernel.deterministic next (measurable_of_countable next))
    (μ : MarkovPolicy (Fin n) PUnit.{1}) [∀ k, IsMarkovKernel (μ k)]
    (hμ : μ = MarkovPolicy.deterministic (fun _ _ ↦ (PUnit.unit : PUnit.{1}))
      (fun _ ↦ measurable_const))
    (τ : MarkovAdversary (Fin n) Bool) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) (h : Π _ : Finset.Iic k, Fin n) (B : Set (Fin n)) :
    M.histStepKernel μ (MarkovAdversary.toHistory τ) k h B =
      ∫⁻ v : Bool, B.indicator 1
        (next ((h ⟨k, Finset.mem_Iic.mpr le_rfl⟩, (PUnit.unit : PUnit.{1})), v))
        ∂(τ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) := by
  rw [RMDP.histStepKernel_apply_set M μ (MarkovAdversary.toHistory τ) k h
    (MeasurableSet.of_discrete (s := B))]
  have : IsProbabilityMeasure (MarkovAdversary.toHistory τ k h) :=
    (instIsMarkovKernelMarkovAdversaryToHistory τ k).isProbabilityMeasure h
  rw [MeasureTheory.lintegral_prod _ (measurable_of_countable _).aemeasurable]
  simp only [hμ, MarkovPolicy.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _),
    MarkovAdversary.toHistory_apply, hker]
  refine lintegral_congr fun v ↦ ?_
  rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := B))]

private lemma ce4_det_histStepKernel_eq_dirac {n : ℕ}
    (M : RMDP (Fin n) PUnit.{1} Bool Bool) (next : (Fin n × PUnit.{1}) × Bool → Fin n)
    (hker : M.kernel = Kernel.deterministic next (measurable_of_countable next))
    (μ : MarkovPolicy (Fin n) PUnit.{1}) [∀ k, IsMarkovKernel (μ k)]
    (hμ : μ = MarkovPolicy.deterministic (fun _ _ ↦ (PUnit.unit : PUnit.{1}))
      (fun _ ↦ measurable_const))
    (τ : MarkovAdversary (Fin n) Bool) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) (h : Π _ : Finset.Iic k, Fin n) (y : Fin n)
    (hnext : ∀ v : Bool,
      next ((h ⟨k, Finset.mem_Iic.mpr le_rfl⟩, (PUnit.unit : PUnit.{1})), v) = y) :
    M.histStepKernel μ (MarkovAdversary.toHistory τ) k h = Measure.dirac y := by
  refine Measure.ext fun B _ ↦ ?_
  rw [ce4_det_histStepKernel_apply M next hker μ hμ τ k h B,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := B))]
  simp_rw [hnext]
  have : IsProbabilityMeasure (τ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) := inferInstance
  rw [lintegral_const, measure_univ, mul_one]

private lemma ce4_step2_pair_prob {n : ℕ} {V : Type*} [MeasurableSpace V]
    (M : RMDP (Fin n) PUnit.{1} V Bool) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy (Fin n) PUnit.{1}) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary (Fin n) V) [∀ k, IsMarkovKernel (τ k)]
    (E : Set (Fin n × Fin n)) :
    M.trajMeasure μ τ {x : ℕ → Fin n | (x 0, x 2) ∈ E} =
      ∫⁻ x₀, ∫⁻ x₁,
        M.histStepKernel μ (MarkovAdversary.toHistory τ) 1 (mkHist1 x₀ x₁)
          {x₂ | (x₀, x₂) ∈ E}
        ∂(M.histStepKernel μ (MarkovAdversary.toHistory τ) 0 (mkHist0 x₀))
        ∂M.initState.1 := by
  let P : Measure (ℕ → Fin n) := M.trajMeasure μ τ
  let κ0 := M.histStepKernel μ (MarkovAdversary.toHistory τ) 0
  let κ1 := M.histStepKernel μ (MarkovAdversary.toHistory τ) 1
  have hP0 : P.map (fun x ↦ x 0) = M.initState.1 :=
    @Kernel.map_zero_univTrajMeasure (fun _ : ℕ ↦ Fin n) _ _ M.initState.1 M.initState.2
      (M.histStepKernel μ (MarkovAdversary.toHistory τ))
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k)
  have hmk_meas : Measurable (mkHist0 : Fin n → Π _ : Finset.Iic 0, Fin n) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hP0_hist : P.map (Preorder.frestrictLe 0) = M.initState.1.map mkHist0 := by
    have hcomp : Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin n) 0 =
        mkHist0 ∘ (fun x : ℕ → Fin n ↦ x 0) :=
      funext frestrictLe_zero_eq
    rw [hcomp, ← Measure.map_map hmk_meas (measurable_pi_apply 0), hP0]
  have hstep0 := @Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ Fin n) _ _
    M.initState.1 M.initState.2 (M.histStepKernel μ (MarkovAdversary.toHistory τ))
    (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k) 0
  have hstep1 := @Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ Fin n) _ _
    M.initState.1 M.initState.2 (M.histStepKernel μ (MarkovAdversary.toHistory τ))
    (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k) 1
  let lift01 : (Π _ : Finset.Iic 0, Fin n) × Fin n → Π _ : Finset.Iic 1, Fin n :=
    fun q ↦ mkHist1 (q.1 ⟨0, Finset.mem_Iic.mpr le_rfl⟩) q.2
  have hlift01_meas : Measurable lift01 :=
    measurable_pi_iff.mpr fun i ↦ by
      dsimp only [lift01, mkHist1]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_snd
  have hP1_hist : P.map (Preorder.frestrictLe 1) =
      ((P.map (Preorder.frestrictLe 0)).univCompProd κ0).map lift01 := by
    have hcomp : Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin n) 1 =
        lift01 ∘ (fun x : ℕ → Fin n ↦ (Preorder.frestrictLe 0 x, x 1)) :=
      funext frestrictLe_one_eq
    have hpair0_meas : Measurable (fun x : ℕ → Fin n ↦ (Preorder.frestrictLe 0 x, x 1)) :=
      (Preorder.measurable_frestrictLe 0).prodMk (measurable_pi_apply 1)
    have hmap0_eq : P.map (fun x ↦ (Preorder.frestrictLe 0 x, x 1)) =
        (P.map (Preorder.frestrictLe 0)).univCompProd κ0 := by
      dsimp only [P, κ0]
      exact hstep0.symm
    rw [hcomp, ← Measure.map_map hlift01_meas hpair0_meas, hmap0_eq]
  let S₁ : Set ((Π _ : Finset.Iic 1, Fin n) × Fin n) :=
    {q | (q.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le 1)⟩, q.2) ∈ E}
  have hS₁_meas : MeasurableSet S₁ :=
    (MeasurableSet.of_discrete (s := E)).preimage
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have hpair1_meas : Measurable (fun x : ℕ → Fin n ↦ (Preorder.frestrictLe 1 x, x 2)) :=
    (Preorder.measurable_frestrictLe 1).prodMk (measurable_pi_apply 2)
  have hset_eq : {x : ℕ → Fin n | (x 0, x 2) ∈ E} =
      (fun x : ℕ → Fin n ↦ (Preorder.frestrictLe 1 x, x 2)) ⁻¹' S₁ := by
    ext x; simp [S₁]
  change P {x : ℕ → Fin n | (x 0, x 2) ∈ E} = _
  rw [hset_eq, ← Measure.map_apply hpair1_meas hS₁_meas]
  have hmap1_eq : P.map (fun x ↦ (Preorder.frestrictLe 1 x, x 2)) =
      (P.map (Preorder.frestrictLe 1)).univCompProd κ1 := by
    dsimp only [P, κ1]
    exact hstep1.symm
  rw [hmap1_eq, Measure.univCompProd_apply _ _ hS₁_meas]
  let g₁ : (Π _ : Finset.Iic 1, Fin n) → ℝ≥0∞ := fun h₁ ↦ κ1 h₁ (Prod.mk h₁ ⁻¹' S₁)
  have hg₁_borel : Measurable g₁ := measurable_of_countable g₁
  rw [lintegral_toUniversallyMeasurable _ (hg₁_borel.mono (le_universallyMeasurable _) le_rfl),
    hP1_hist, MeasureTheory.lintegral_map' hg₁_borel.aemeasurable hlift01_meas.aemeasurable]
  let g₀ : (Π _ : Finset.Iic 0, Fin n) × Fin n → ℝ≥0∞ := fun q ↦ g₁ (lift01 q)
  have hg₀_borel : Measurable g₀ := measurable_of_countable g₀
  have hle : (inferInstance : MeasurableSpace ((Π _ : Finset.Iic 0, Fin n) × Fin n)) ≤
      @MeasurableSpace.prod (Π _ : Finset.Iic 0, Fin n) (Fin n)
        (universallyMeasurable _) inferInstance :=
    sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable _)))
      le_sup_right
  have hg₀_prod_univ : @Measurable ((Π _ : Finset.Iic 0, Fin n) × Fin n) ℝ≥0∞
      (@MeasurableSpace.prod (Π _ : Finset.Iic 0, Fin n) (Fin n)
        (universallyMeasurable _) inferInstance) inferInstance g₀ :=
    hg₀_borel.mono hle le_rfl
  change ∫⁻ q, g₀ q ∂((P.map (Preorder.frestrictLe 0)).univCompProd κ0) = _
  rw [Measure.univCompProd_def, lintegral_trim hle hg₀_borel,
    @Measure.lintegral_compProd (Π _ : Finset.Iic 0, Fin n) (Fin n)
      (universallyMeasurable _) inferInstance
      (P.map (Preorder.frestrictLe 0)).toUniversallyMeasurable κ0 _ _ g₀ hg₀_prod_univ]
  let outer : (Π _ : Finset.Iic 0, Fin n) → ℝ≥0∞ := fun h₀ ↦ ∫⁻ x₁, g₀ (h₀, x₁) ∂(κ0 h₀)
  have houter_borel : Measurable outer := measurable_of_countable outer
  change ∫⁻ h₀, outer h₀ ∂(P.map (Preorder.frestrictLe 0)).toUniversallyMeasurable = _
  rw [lintegral_toUniversallyMeasurable _ (houter_borel.mono (le_universallyMeasurable _) le_rfl),
    hP0_hist, MeasureTheory.lintegral_map' houter_borel.aemeasurable hmk_meas.aemeasurable]
  refine lintegral_congr fun x₀ ↦ ?_
  dsimp only [outer]
  refine lintegral_congr fun x₁ ↦ ?_
  have hlift_eq : lift01 (mkHist0 x₀, x₁) = mkHist1 x₀ x₁ := rfl
  have hslice_eq : Prod.mk (mkHist1 x₀ x₁) ⁻¹' S₁ = {x₂ | (x₀, x₂) ∈ E} := by
    ext x₂; simp [S₁, mkHist1]
  simp only [g₀, g₁, hlift_eq, hslice_eq, κ1]

/-- **Counterexample to `thm:PASR_synthesis` (`main_CDC.tex` lines 444–457) against Markov
adversaries $\tau_2$ on multi-step events**: `ce4RMDP₁` and `ce4RMDP₂` satisfy all standing RMDP
hypotheses (`IsMarkovKernel`, `Measurable label`), `R = {p | ce4Merge p.1 = p.2}` is measurable,
and `IsPASR ce4RMDP₁ ce4RMDP₂ R` holds with interface-compatible deterministic policies
`ce4DetPolicy₁`, `ce4DetPolicy₂`, yet the two-step label-equality event
$\varphi = \{\omega \mid \omega_0 = \omega_2\}$ has worst-case probability `0` under Markov
adversaries $\tau_1$ in `ce4RMDP₁` whereas every Markov adversary $\tau_2$ in `ce4RMDP₂` yields
probability `1 / 2`, violating `0 < 1 / 2`. -/
theorem counterexample_pasr_markov_adversary :
    let R : Set (Fin 6 × Fin 5) := {p | ce4Merge p.1 = p.2}
    let φ : Set (ℕ → Set Bool) := {ω | ω 0 = ω 2}
    IsMarkovKernel ce4RMDP₁.kernel ∧
      IsMarkovKernel ce4RMDP₂.kernel ∧
      Measurable ce4RMDP₁.label ∧
      Measurable ce4RMDP₂.label ∧
      MeasurableSet R ∧
      IsPASR ce4RMDP₁ ce4RMDP₂ R ∧
      (∀ (_k : ℕ) (s : Fin 6),
        (PUnit.unit : PUnit.{1}) ∈
          interfaceSet ce4RMDP₁ ce4RMDP₂ R s (ce4Merge s) (PUnit.unit : PUnit.{1})) ∧
      MeasurableSet φ ∧
      (∃ (τ₁ : MarkovAdversary (Fin 6) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        ce4RMDP₁.labelTrajMeasure ce4DetPolicy₁ τ₁ φ = 0) ∧
      (∀ (τ₂ : MarkovAdversary (Fin 5) Bool) [∀ k, IsMarkovKernel (τ₂ k)],
        ce4RMDP₂.labelTrajMeasure ce4DetPolicy₂ τ₂ φ = (1 / 2 : ℝ≥0∞)) ∧
      ((⨅ (τ₁ : MarkovAdversary (Fin 6) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        ce4RMDP₁.labelTrajMeasure ce4DetPolicy₁ τ₁ φ) <
       (⨅ (τ₂ : MarkovAdversary (Fin 5) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        ce4RMDP₂.labelTrajMeasure ce4DetPolicy₂ τ₂ φ)) := by
  let R : Set (Fin 6 × Fin 5) := {p | ce4Merge p.1 = p.2}
  let hsingle : IsSingleValuedRel R := fun s ↦ ⟨ce4Merge s, rfl, fun _ ht ↦ ht.symm⟩
  let φ : Set (ℕ → Set Bool) := {ω | ω 0 = ω 2}
  have hmerge_meas : Measurable ce4Merge := measurable_of_countable ce4Merge
  have hlift_dirac : ∀ s : Fin 6,
      LiftedRel R (Measure.dirac s) (Measure.dirac (ce4Merge s)) := fun s ↦
    liftedRel_of_map_eq hmerge_meas (Measure.map_dirac' hmerge_meas s) (fun _ ↦ rfl)
  have hinit_lift : LiftedRel R ce4RMDP₁.initState.1 ce4RMDP₂.initState.1 := by
    refine @liftedRel_of_map_eq _ _ _ _ R ce4RMDP₁.initState.1 ce4RMDP₁.initState.2
      ce4Merge hmerge_meas ce4RMDP₂.initState.1 ?_ (fun _ ↦ rfl)
    dsimp only [ce4RMDP₁, ce4RMDP₂, ce4Init₁, ce4Init₂]
    rw [Measure.map_add _ _ hmerge_meas, Measure.map_smul _ hmerge_meas.aemeasurable,
      Measure.map_smul _ hmerge_meas.aemeasurable, Measure.map_dirac' hmerge_meas ce4S0,
      Measure.map_dirac' hmerge_meas ce4S1]
    dsimp only [ce4Merge, ce4S0, ce4S1]
  have hstep_rel : ∀ (s : Fin 6) (v₁ : Bool),
      LiftedRel R (ce4RMDP₁.kernel ((s, (PUnit.unit : PUnit.{1})), v₁))
        (ce4RMDP₂.kernel ((ce4Merge s, (PUnit.unit : PUnit.{1})), v₁)) := by
    intro s v₁
    have hcomm : ce4Merge (ce4Next₁ ((s, (PUnit.unit : PUnit.{1})), v₁)) =
        ce4Next₂ ((ce4Merge s, (PUnit.unit : PUnit.{1})), v₁) := by
      fin_cases s <;> cases v₁ <;> dsimp only [ce4Merge, ce4Next₁, ce4Next₂] <;> rfl
    dsimp only [ce4RMDP₁, ce4RMDP₂]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply, ← hcomm]
    exact hlift_dirac _
  have hPASR : IsPASR ce4RMDP₁ ce4RMDP₂ R := by
    refine ⟨hsingle, hinit_lift, ?_, ?_⟩
    · intro s t hst _
      dsimp only [R, mem_ofPred_eq] at hst
      subst hst
      exact ⟨(PUnit.unit : PUnit.{1}), fun v₁ ↦ ⟨v₁, hstep_rel s v₁⟩⟩
    · intro s t hst
      dsimp only [R, mem_ofPred_eq] at hst
      subst hst
      fin_cases s <;> dsimp only [ce4RMDP₁, ce4RMDP₂, ce4Label₁, ce4Label₂, ce4Merge] <;> rfl
  have hint : ∀ (k : ℕ) (s : Fin 6),
      (PUnit.unit : PUnit.{1}) ∈
        interfaceSet ce4RMDP₁ ce4RMDP₂ R s (ce4Merge s) (PUnit.unit : PUnit.{1}) :=
    fun _ s v₁ ↦ ⟨v₁, hstep_rel s v₁⟩
  let diag : Set (Set Bool × Set Bool) := {p | p.1 = p.2}
  have hφ : MeasurableSet φ := by
    change MeasurableSet ((fun ω : ℕ → Set Bool ↦ (ω 0, ω 2)) ⁻¹' diag)
    exact (MeasurableSet.of_discrete (s := diag)).preimage
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
  have hprob₁ :
      ∃ (τ₁ : MarkovAdversary (Fin 6) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        ce4RMDP₁.labelTrajMeasure ce4DetPolicy₁ τ₁ φ = 0 := by
    let adv₁ : ℕ → Fin 6 → Bool := fun _ s ↦ if s = ce4SB then true else false
    let τ₁ : MarkovAdversary (Fin 6) Bool :=
      MarkovAdversary.deterministic adv₁
        (fun _ ↦ (measurable_of_countable _).mono (le_universallyMeasurable _) le_rfl)
    have : ∀ k, IsMarkovKernel (τ₁ k) :=
      fun k ↦ instIsMarkovKernelMarkovAdversaryDeterministic _ _ k
    refine ⟨τ₁, fun k ↦ inferInstance, ?_⟩
    rw [ce4RMDP₁.labelTrajMeasure_apply ce4DetPolicy₁ τ₁ (measurable_of_countable _) hφ]
    let E₁ : Set (Fin 6 × Fin 6) := {p | ce4Label₁ p.1 = ce4Label₁ p.2}
    have hpre₁ : {x : ℕ → Fin 6 | ce4RMDP₁.labelTraj x ∈ φ} = {x | (x 0, x 2) ∈ E₁} := rfl
    rw [hpre₁, ce4_step2_pair_prob ce4RMDP₁ ce4DetPolicy₁ τ₁ E₁]
    have hs0 : ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 0
        (mkHist0 ce4S0) = Measure.dirac ce4SA :=
      ce4_det_histStepKernel_eq_dirac ce4RMDP₁ ce4Next₁ rfl ce4DetPolicy₁ rfl τ₁ 0 _ ce4SA
        (fun _ ↦ rfl)
    have hs1 : ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 0
        (mkHist0 ce4S1) = Measure.dirac ce4SB :=
      ce4_det_histStepKernel_eq_dirac ce4RMDP₁ ce4Next₁ rfl ce4DetPolicy₁ rfl τ₁ 0 _ ce4SB
        (fun _ ↦ rfl)
    have hinit_int₁ :
        ∫⁻ x₀, ∫⁻ x₁,
          ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 1 (mkHist1 x₀ x₁)
            {x₂ | (x₀, x₂) ∈ E₁}
          ∂(ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 0 (mkHist0 x₀))
          ∂ce4RMDP₁.initState.1 =
        (1 / 2 : ℝ≥0∞) *
          (∫⁻ x₁,
            ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 1
              (mkHist1 ce4S0 x₁) {x₂ | (ce4S0, x₂) ∈ E₁}
            ∂(ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 0
              (mkHist0 ce4S0))) +
        (1 / 2 : ℝ≥0∞) *
          (∫⁻ x₁,
            ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 1
              (mkHist1 ce4S1 x₁) {x₂ | (ce4S1, x₂) ∈ E₁}
            ∂(ce4RMDP₁.histStepKernel ce4DetPolicy₁ (MarkovAdversary.toHistory τ₁) 0
              (mkHist0 ce4S1))) := by
      change ∫⁻ x₀, _ ∂ce4Init₁ = _
      simp only [ce4Init₁, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul]
    rw [hinit_int₁, hs0, hs1,
      lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _),
      ce4_det_histStepKernel_apply ce4RMDP₁ ce4Next₁ rfl ce4DetPolicy₁ rfl τ₁,
      ce4_det_histStepKernel_apply ce4RMDP₁ ce4Next₁ rfl ce4DetPolicy₁ rfl τ₁]
    simp only [τ₁, MarkovAdversary.deterministic_apply,
      lintegral_dirac' _ (measurable_of_countable _)]
    simp [ce4Next₁, ce4S0, ce4S1, ce4SA, ce4SB, ce4SWin, ce4SLose, adv₁,
      mkHist1, E₁, ce4Label₁]
  have hprob₂ : ∀ (τ₂ : MarkovAdversary (Fin 5) Bool) [∀ k, IsMarkovKernel (τ₂ k)],
      ce4RMDP₂.labelTrajMeasure ce4DetPolicy₂ τ₂ φ = (1 / 2 : ℝ≥0∞) := by
    intro τ₂ _
    rw [ce4RMDP₂.labelTrajMeasure_apply ce4DetPolicy₂ τ₂ (measurable_of_countable _) hφ]
    let E₂ : Set (Fin 5 × Fin 5) := {p | ce4Label₂ p.1 = ce4Label₂ p.2}
    have hpre₂ : {x : ℕ → Fin 5 | ce4RMDP₂.labelTraj x ∈ φ} = {x | (x 0, x 2) ∈ E₂} := rfl
    rw [hpre₂, ce4_step2_pair_prob ce4RMDP₂ ce4DetPolicy₂ τ₂ E₂]
    have ht0 : ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 0
        (mkHist0 ce4T0) = Measure.dirac ce4TM :=
      ce4_det_histStepKernel_eq_dirac ce4RMDP₂ ce4Next₂ rfl ce4DetPolicy₂ rfl τ₂ 0 _ ce4TM
        (fun _ ↦ rfl)
    have ht1 : ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 0
        (mkHist0 ce4T1) = Measure.dirac ce4TM :=
      ce4_det_histStepKernel_eq_dirac ce4RMDP₂ ce4Next₂ rfl ce4DetPolicy₂ rfl τ₂ 0 _ ce4TM
        (fun _ ↦ rfl)
    have hinit_int₂ :
        ∫⁻ x₀, ∫⁻ x₁,
          ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 1 (mkHist1 x₀ x₁)
            {x₂ | (x₀, x₂) ∈ E₂}
          ∂(ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 0 (mkHist0 x₀))
          ∂ce4RMDP₂.initState.1 =
        (1 / 2 : ℝ≥0∞) *
          (∫⁻ x₁,
            ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 1
              (mkHist1 ce4T0 x₁) {x₂ | (ce4T0, x₂) ∈ E₂}
            ∂(ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 0
              (mkHist0 ce4T0))) +
        (1 / 2 : ℝ≥0∞) *
          (∫⁻ x₁,
            ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 1
              (mkHist1 ce4T1 x₁) {x₂ | (ce4T1, x₂) ∈ E₂}
            ∂(ce4RMDP₂.histStepKernel ce4DetPolicy₂ (MarkovAdversary.toHistory τ₂) 0
              (mkHist0 ce4T1))) := by
      change ∫⁻ x₀, _ ∂ce4Init₂ = _
      simp only [ce4Init₂, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul]
    rw [hinit_int₂, ht0, ht1,
      lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _),
      ce4_det_histStepKernel_apply ce4RMDP₂ ce4Next₂ rfl ce4DetPolicy₂ rfl τ₂,
      ce4_det_histStepKernel_apply ce4RMDP₂ ce4Next₂ rfl ce4DetPolicy₂ rfl τ₂]
    have hset0 : {v : Bool | ce4Next₂ ((ce4TM, (PUnit.unit : PUnit.{1})), v) ∈
        {x₂ | (ce4T0, x₂) ∈ E₂}} = {true} := by
      have h40 : (4 : Fin 5) ≠ ce4T0 := by decide
      ext v
      cases v <;> simp [ce4Next₂, ce4TM, ce4TWin, ce4TLose, E₂, ce4Label₂, h40]
    have hset1 : {v : Bool | ce4Next₂ ((ce4TM, (PUnit.unit : PUnit.{1})), v) ∈
        {x₂ | (ce4T1, x₂) ∈ E₂}} = {false} := by
      have h10 : ce4T1 ≠ ce4T0 := by decide
      have h13 : ce4T1 ≠ (3 : Fin 5) := by decide
      have h40 : (4 : Fin 5) ≠ ce4T0 := by decide
      ext v
      cases v <;> simp [ce4Next₂, ce4TM, ce4TWin, ce4TLose, E₂, ce4Label₂, h10, h13, h40]
    have h0 : ∫⁻ v : Bool, {x₂ | (ce4T0, x₂) ∈ E₂}.indicator 1
        (ce4Next₂ ((mkHist1 ce4T0 ce4TM ⟨1, Finset.mem_Iic.mpr le_rfl⟩,
          (PUnit.unit : PUnit.{1})), v))
        ∂(τ₂ 1 (mkHist1 ce4T0 ce4TM ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) = τ₂ 1 ce4TM {true} := by
      change ∫⁻ v : Bool, {v : Bool | ce4Next₂ ((ce4TM, (PUnit.unit : PUnit.{1})), v) ∈
        {x₂ | (ce4T0, x₂) ∈ E₂}}.indicator 1 v ∂(τ₂ 1 ce4TM) = _
      rw [hset0, lintegral_indicator_one (MeasurableSet.of_discrete (s := ({true} : Set Bool)))]
    have h1 : ∫⁻ v : Bool, {x₂ | (ce4T1, x₂) ∈ E₂}.indicator 1
        (ce4Next₂ ((mkHist1 ce4T1 ce4TM ⟨1, Finset.mem_Iic.mpr le_rfl⟩,
          (PUnit.unit : PUnit.{1})), v))
        ∂(τ₂ 1 (mkHist1 ce4T1 ce4TM ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) = τ₂ 1 ce4TM {false} := by
      change ∫⁻ v : Bool, {v : Bool | ce4Next₂ ((ce4TM, (PUnit.unit : PUnit.{1})), v) ∈
        {x₂ | (ce4T1, x₂) ∈ E₂}}.indicator 1 v ∂(τ₂ 1 ce4TM) = _
      rw [hset1, lintegral_indicator_one (MeasurableSet.of_discrete (s := ({false} : Set Bool)))]
    rw [h0, h1, ← mul_add]
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext b; cases b <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have : IsProbabilityMeasure (τ₂ 1 ce4TM) := inferInstance
    rw [← measure_union hdisj (MeasurableSet.of_discrete (s := ({false} : Set Bool))),
      huniv, measure_univ, mul_one]
  refine ⟨inferInstance, inferInstance, measurable_of_countable _, measurable_of_countable _,
    MeasurableSet.of_discrete, hPASR, hint, hφ, hprob₁, hprob₂, ?_⟩
  obtain ⟨τ₁, hτ₁, hzero⟩ := hprob₁
  let τ₂₀ : MarkovAdversary (Fin 5) Bool :=
    MarkovAdversary.deterministic (fun _ _ ↦ false) (fun _ ↦ measurable_const)
  have hτ₂₀ : ∀ k, IsMarkovKernel (τ₂₀ k) :=
    fun k ↦ instIsMarkovKernelMarkovAdversaryDeterministic _ _ k
  have hinf₁ :
      (⨅ (τ₁ : MarkovAdversary (Fin 6) Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        ce4RMDP₁.labelTrajMeasure ce4DetPolicy₁ τ₁ φ) = 0 :=
    le_antisymm ((iInf₂_le τ₁ hτ₁).trans_eq hzero) zero_le
  have hinf₂ :
      (⨅ (τ₂ : MarkovAdversary (Fin 5) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        ce4RMDP₂.labelTrajMeasure ce4DetPolicy₂ τ₂ φ) = (1 / 2 : ℝ≥0∞) :=
    le_antisymm ((iInf₂_le τ₂₀ hτ₂₀).trans_eq (hprob₂ τ₂₀))
      (le_iInf₂ fun τ₂ _ ↦ (hprob₂ τ₂).ge)
  rw [hinf₁, hinf₂]
  norm_num

end SourceRefinementCounterexamples

end Papers.arxiv_2508_05062

end
