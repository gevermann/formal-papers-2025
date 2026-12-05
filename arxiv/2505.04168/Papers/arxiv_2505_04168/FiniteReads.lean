module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_04168.FiniteReadsModel
public import Papers.arxiv_2505_04168.FiniteReadsWitness
public import Papers.arxiv_2505_04168.WassersteinConsistency
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Finite-Reads Consistency on the Standard Simplex

Formalization of Proposition `prop:finite-reads`, Part (1) (`arXiv:2505.04168v2`,
`main.tex:184-194, 913-933, 2170-2199`) on the canonical Euclidean `L²` standard simplex
`Optimization.stdSimplex (Fin d)` under standard Lean axioms:
1. Three-level finite-reads convergence in `L¹`, in probability, and a.s. weak-* along a
   subsequence (`finite_reads_converges_in_probability`).
2. Concrete canonical product-space witness (`exists_finiteReads_space`), including
   cell-level read independence and batch-level block conditional law.
-/

public section

namespace Papers.arxiv_2505_04168

open Convexity Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 3. Finite-Reads Consistency (`prop:finite-reads`) -/

section FiniteReadsConsistency

/-- Three-level noisy empirical measure `Λ̂_{N,M,R} = (1 / N) ∑_n δ_{μ̃_{N,n}}`
for `0 < N` (and a measurable Dirac fallback at `N = 0`), where
`μ̃_{N,n} = (1 / M_N) ∑_m δ_{Y_{N,n,m}}`. -/
noncomputable def noisyEmp {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    (N : ℕ) (ω : Ω) : ProbabilityMeasure (ProbabilityMeasure V) :=
  if hN : 0 < N then
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    empiricalMeasureOfFintype (fun n ↦ batchEmp hM Y N n ω)
  else
    diracProba (batchEmp hM Y 1 ⟨0, Nat.zero_lt_one⟩ ω)

/-- Definitional unfolding of `noisyEmp`. -/
theorem noisyEmp_def {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V) (N : ℕ) (ω : Ω) :
    noisyEmp hM Y N ω =
      if hN : 0 < N then
        let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
        empiricalMeasureOfFintype (fun n ↦ batchEmp hM Y N n ω)
      else
        diracProba (batchEmp hM Y 1 ⟨0, Nat.zero_lt_one⟩ ω) := by
  rfl

/-- Evaluation of `noisyEmp` for `0 < N`. -/
@[simp]
theorem noisyEmp_of_pos {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    noisyEmp hM Y N ω = empiricalMeasureOfFintype (fun n ↦ batchEmp hM Y N n ω) := by
  rw [noisyEmp_def]
  split_ifs
  rfl

/-- For `0 < N`, `noisyEmp hM Y N ω` agrees with `doublyEmp hM Y N ω`. -/
theorem noisyEmp_eq_doublyEmp_of_pos {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    {N : ℕ} (hN : 0 < N) (ω : Ω) :
    noisyEmp hM Y N ω = doublyEmp hM Y N ω := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [noisyEmp_of_pos hM Y hN, doublyEmp_of_pos hM Y hN]

private lemma measurable_batchEmp_local {V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    (hX : ∀ N n m, Measurable (X N n m)) (N : ℕ) (n : Fin N) :
    Measurable (batchEmp hM X N n) := by
  have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
  have hfn : batchEmp hM X N n = fun ω ↦ empiricalMeasureOfFintype (fun m ↦ X N n m ω) :=
    funext fun ω ↦ batchEmp_apply hM X N n ω
  rw [hfn]
  exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
    (Measurable.of_eval (hX N n))

private lemma measurable_noisyEmp_local {V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    (hY : ∀ N n m, Measurable (Y N n m)) (N : ℕ) :
    Measurable (noisyEmp hM Y N) := by
  by_cases hN : 0 < N
  · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hfn : noisyEmp hM Y N =
        fun ω ↦ empiricalMeasureOfFintype (fun n : Fin N ↦ batchEmp hM Y N n ω) :=
      funext fun ω ↦ noisyEmp_of_pos hM Y hN ω
    rw [hfn]
    exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (Measurable.of_eval (measurable_batchEmp_local hM Y hY N))
  · have hfn : noisyEmp hM Y N =
        fun ω ↦ diracProba (batchEmp hM Y 1 ⟨0, Nat.zero_lt_one⟩ ω) := by
      ext ω
      rw [noisyEmp_def]
      split_ifs
      rfl
    have hdirac :
        Measurable (diracProba :
          ProbabilityMeasure V → ProbabilityMeasure (ProbabilityMeasure V)) := by
      refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
      change Measurable fun x : ProbabilityMeasure V ↦ (diracProba x).toMeasure s
      simp_rw [diracProba_toMeasure_apply' _ hs]
      exact measurable_const.indicator hs
    rw [hfn]
    exact hdirac.comp (measurable_batchEmp_local hM Y hY 1 ⟨0, Nat.zero_lt_one⟩)

private lemma wassersteinEDist_one_simplex_toReal_le_sqrt_two {d : ℕ}
    (α β : Measure (Optimization.stdSimplex (Fin d)))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    (wassersteinEDist 1 α β).toReal ≤ Real.sqrt 2 := by
  refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg 2) ?_
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod α β) 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (Real.sqrt 2)) fun z ↦ ?_).trans_eq ?_
  · rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_stdSimplex_le_sqrt_two z.1 z.2)
  · rw [lintegral_const, measure_univ, mul_one]

private lemma dist_wassersteinOne_simplex_le_sqrt_two {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (μ ν : WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :
    dist μ ν ≤ Real.sqrt 2 := by
  rw [WassersteinSpace.dist_def]
  exact wassersteinEDist_one_simplex_toReal_le_sqrt_two _ _

private lemma wassersteinEDist_one_wassersteinOne_simplex_le_sqrt_two {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (α β : Measure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    wassersteinEDist 1 α β ≤ ENNReal.ofReal (Real.sqrt 2) := by
  have _ : SecondCountableTopology (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    secondCountableTopology_wassersteinSpace ENNReal.one_ne_top
  have _ : BorelSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    borelSpace_wassersteinSpace ENNReal.one_ne_top
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod α β) 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (Real.sqrt 2)) fun z ↦ ?_).trans_eq ?_
  · rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_wassersteinOne_simplex_le_sqrt_two z.1 z.2)
  · rw [lintegral_const, measure_univ, mul_one]

private lemma wassersteinEDist_one_wassersteinOne_simplex_toReal_le_sqrt_two {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (α β : Measure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    (wassersteinEDist 1 α β).toReal ≤ Real.sqrt 2 :=
  ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg 2)
    (wassersteinEDist_one_wassersteinOne_simplex_le_sqrt_two α β)

private lemma integrable_wassersteinEDist_one_simplex {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f g : Ω → ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d)))}
    (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω ↦ (wassersteinEDist 1
      (f ω).toMeasure (g ω).toMeasure).toReal) P := by
  have _ : SecondCountableTopology (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    secondCountableTopology_wassersteinSpace ENNReal.one_ne_top
  have _ : BorelSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    borelSpace_wassersteinSpace ENNReal.one_ne_top
  have _ : CompactSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    WassersteinCompact.compactSpace_wassersteinSpace ENNReal.one_ne_top
  have _ : PolishSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) := inferInstance
  have hm : Measurable (fun ω ↦ (wassersteinEDist 1 (f ω).toMeasure (g ω).toMeasure).toReal) :=
    ((TauCeti.measurable_wassersteinEDist 1).comp (hf.prodMk hg)).ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt 2) (ae_of_all P fun _ ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact wassersteinEDist_one_wassersteinOne_simplex_toReal_le_sqrt_two _ _

private lemma empPop_wassersteinOne_tendsto_integral {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i)) (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure _)) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
      1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
    Tendsto (fun N ↦ ∫ ω, (wassersteinEDist 1
      (if hN : 0 < N then
          let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
          empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω))
        else diracProba (hW.symm (μ 0 ω))).toMeasure
      (Λ.map hW.symm).toMeasure).toReal ∂P) atTop (𝓝 0) := by
  let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
  have _ : CompactSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    WassersteinCompact.compactSpace_wassersteinSpace ENNReal.one_ne_top
  have _ : SecondCountableTopology (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    secondCountableTopology_wassersteinSpace ENNReal.one_ne_top
  have _ : BorelSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    borelSpace_wassersteinSpace ENNReal.one_ne_top
  let μW : ℕ → Ω → WassersteinSpace 1 (Optimization.stdSimplex (Fin d)) :=
    fun i ω ↦ hW.symm (μ i ω)
  let ΛW : ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    Λ.map hW.symm
  have hsymm_meas : Measurable hW.symm := hW.symm.continuous.measurable
  have hμW_meas (i : ℕ) : Measurable (μW i) := hsymm_meas.comp (hμ_meas i)
  have hμW_indep : iIndepFun μW P := hμ_indep.comp (fun _ ↦ hW.symm) (fun _ ↦ hsymm_meas)
  have hμW_law (i : ℕ) : HasLaw (μW i) (ΛW : Measure _) P := by
    refine ⟨(hμW_meas i).aemeasurable, ?_⟩
    change P.map (hW.symm ∘ μ i) = (Λ : Measure _).map hW.symm
    rw [← Measure.map_map hsymm_meas (hμ_meas i), hμ_law i]
  have hae := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (p := 1) one_ne_zero
    ENNReal.one_ne_top (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 ΛW) hμW_indep hμW_law
  let f (N : ℕ) (ω : Ω) :
      ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    if hN : 0 < N then
      let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      empiricalMeasureOfFintype (fun n : Fin N ↦ μW n ω)
    else diracProba (μW 0 ω)
  have hf_meas (N : ℕ) : Measurable (f N) := by
    by_cases hN : 0 < N
    · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      rw [show f N = fun ω ↦ empiricalMeasureOfFintype (fun n : Fin N ↦ μW n ω) from
        funext fun ω ↦ by dsimp only [f]; split_ifs; rfl]
      exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
        (Measurable.of_eval fun n : Fin N ↦ hμW_meas n)
    · rw [show f N = fun ω ↦ diracProba (μW 0 ω) from
        funext fun ω ↦ by dsimp only [f]; split_ifs; rfl]
      exact continuous_diracProba.measurable.comp (hμW_meas 0)
  have hae_toReal : ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ (wassersteinEDist 1 (f N ω).toMeasure ΛW.toMeasure).toReal)
        atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω
    have hshift : Tendsto (fun k : ℕ ↦ (wassersteinEDist 1
        (empiricalMeasure (fun i ↦ μW i ω) k).toMeasure ΛW.toMeasure).toReal)
        atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hshift.congr fun k ↦ ?_
    have hk : 0 < k + 1 := Nat.succ_pos k
    have _ : Nonempty (Fin (k + 1)) := Fin.pos_iff_nonempty.mp hk
    dsimp only [f]
    split_ifs
    congr 2
    rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    symm
    exact Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (μW i ω)) (k + 1)
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.sqrt 2)
    (fun N ↦ (integrable_wassersteinEDist_one_simplex P (hf_meas N)
      measurable_const).aestronglyMeasurable)
    (integrable_const (Real.sqrt 2))
    (fun N ↦ ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact wassersteinEDist_one_wassersteinOne_simplex_toReal_le_sqrt_two _ _)
    hae_toReal
  simp only [integral_zero] at hdom
  exact hdom

private lemma batchEmp_wassersteinOne_integral_le {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ N, 0 < N → M₀ ≤ M N → ∀ n : Fin N,
      ∫ ω, (wassersteinEDist 1 (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal ∂P ≤
        ε := by
  obtain ⟨M₀, hM₀_pos, hunif⟩ :=
    WassersteinCompact.tendsto_uniform_integral_wassersteinOne_empiricalMeasure
      (V := Optimization.stdSimplex (Fin d)) hε
  refine ⟨M₀, hM₀_pos, fun N hN hMN n ↦ ?_⟩
  have hm : 0 < M N := hM N
  have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp hm
  have _ : NeZero (M N) := ⟨hm.ne'⟩
  let F : ProbabilityMeasure (Optimization.stdSimplex (Fin d)) ×
      (Fin (M N) → Optimization.stdSimplex (Fin d)) → ℝ := fun p ↦
    (wassersteinEDist 1 p.1.toMeasure (empiricalMeasureOfFintype p.2).toMeasure).toReal
  have hF_meas : Measurable F :=
    ((TauCeti.measurable_wassersteinEDist 1).comp
      (measurable_fst.prodMk
        (TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
          measurable_snd))).ennreal_toReal
  have hF_bd (p : ProbabilityMeasure (Optimization.stdSimplex (Fin d)) ×
      (Fin (M N) → Optimization.stdSimplex (Fin d))) : ‖F p‖ ≤ Real.sqrt 2 := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact wassersteinEDist_one_simplex_toReal_le_sqrt_two _ _
  have hF_int : Integrable F
      ((Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (Real.sqrt 2) (ae_of_all _ hF_bd)
  let φ : Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)) ×
      (Fin (M N) → Optimization.stdSimplex (Fin d)) :=
    fun ω ↦ (μ n ω, fun m ↦ X N n m ω)
  have hφ_meas : Measurable φ := (hμ_meas n).prodMk (Measurable.of_eval (hX_meas N n))
  simp_rw [batchEmp_apply]
  have hlhs : ∫ ω, (wassersteinEDist 1 (μ n ω).toMeasure
      (empiricalMeasureOfFintype (fun m ↦ X N n m ω)).toMeasure).toReal ∂P =
      ∫ ν, (∫ x : Fin (M N) → Optimization.stdSimplex (Fin d), F (ν, x)
        ∂(TauCeti.MeasureTheory.iidBlockKernel (M N) ν)) ∂(Λ : Measure _) := by
    change ∫ ω, F (φ ω) ∂P = _
    rw [← integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable, hX_joint N hN n,
      Measure.integral_compProd hF_int]
  rw [hlhs]
  have hinner (ν : ProbabilityMeasure (Optimization.stdSimplex (Fin d))) :
      ∫ x : Fin (M N) → Optimization.stdSimplex (Fin d), F (ν, x)
        ∂(TauCeti.MeasureTheory.iidBlockKernel (M N) ν) ≤ ε := by
    rw [TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    let μpi : Measure (Fin (M N) → Optimization.stdSimplex (Fin d)) :=
      Measure.pi (fun _ : Fin (M N) ↦ (ν : Measure (Optimization.stdSimplex (Fin d))))
    have hlaw (m : Fin (M N)) :
        HasLaw (fun x : Fin (M N) → Optimization.stdSimplex (Fin d) ↦ x m)
          (ν : Measure (Optimization.stdSimplex (Fin d))) μpi :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin (M N) ↦ (ν : Measure (Optimization.stdSimplex (Fin d)))) m).hasLaw
    exact hunif (M N) hMN (Ω := Fin (M N) → Optimization.stdSimplex (Fin d)) μpi ν
      (fun m x ↦ x m) (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)) hlaw
  refine (integral_mono hF_int.integral_compProd (integrable_const ε) hinner).trans_eq ?_
  simp

private lemma integral_dist_noisy_read_le {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hRTotal : ∀ N, 0 < RTotal N)
    (X Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hY_meas : ∀ N n m, Measurable (Y N n m))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_meas : ∀ N n m, Measurable (fun ω ↦ R N n ω m))
    (hY_joint : ∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
      P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel)
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) (n : Fin N) (m : Fin (M N)) :
    ∫ ω, dist (X N n m ω) (Y N n m ω) ∂P ≤
      Real.sqrt 2 * (⨆ n' : Fin N, ⨆ m' : Fin (M N),
        P.real {ω | (R N n' ω m' : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) +
        Real.sqrt ((M N : ℝ) / (c * RTotal N)) := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
  let F : (ℕ × Optimization.stdSimplex (Fin d)) × Optimization.stdSimplex (Fin d) → ℝ :=
    fun z ↦ dist z.1.2 z.2
  have hF_meas : Measurable F :=
    (continuous_fst.snd.dist continuous_snd).measurable
  have hF_int : Integrable F
      ((P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (Real.sqrt 2) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_stdSimplex_le_sqrt_two z.1.2 z.2)
  let ψ : Ω → (ℕ × Optimization.stdSimplex (Fin d)) × Optimization.stdSimplex (Fin d) :=
    fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)
  have hψ_meas : Measurable ψ :=
    ((hR_meas N n m).prodMk (hX_meas N n m)).prodMk (hY_meas N n m)
  let qmap : Ω → ℕ × Optimization.stdSimplex (Fin d) := fun ω ↦ (R N n ω m, X N n m ω)
  have hqmap_meas : Measurable qmap := (hR_meas N n m).prodMk (hX_meas N n m)
  let h : Ω → ℝ := fun ω ↦
    ∫ y, dist (X N n m ω) y ∂(multinomialReadMeasure (R N n ω m) (X N n m ω) : Measure _)
  have hlhs : ∫ ω, dist (X N n m ω) (Y N n m ω) ∂P = ∫ ω, h ω ∂P := by
    change ∫ ω, F (ψ ω) ∂P = _
    rw [← integral_map hψ_meas.aemeasurable hF_meas.aestronglyMeasurable, hY_joint N hN n m,
      Measure.integral_compProd hF_int]
    have hq_int : Integrable (fun q : ℕ × Optimization.stdSimplex (Fin d) ↦
        ∫ y, F (q, y) ∂(multinomialReadKernel q)) (P.map qmap) :=
      hF_int.integral_compProd
    rw [integral_map hqmap_meas.aemeasurable hq_int.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    simp only [h, F, qmap, multinomialReadKernel_apply]
  have hh_int : Integrable h P :=
    ((hF_int.integral_compProd).comp_measurable hqmap_meas).congr (ae_of_all P fun ω ↦ by
      simp only [Function.comp_apply, h, F, Kernel.prodMkLeft_apply, multinomialReadKernel_apply])
  let t : ℝ := c * ((RTotal N : ℝ) / (M N : ℝ))
  have hM_pos : (0 : ℝ) < M N := Nat.cast_pos.2 (hM N)
  have hR_pos : (0 : ℝ) < RTotal N := Nat.cast_pos.2 (hRTotal N)
  have ht_pos : 0 < t := by positivity
  let B : Set Ω := {ω | (R N n ω m : ℝ) ≤ t}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (Measurable.of_discrete.comp (hR_meas N n m)) measurable_const
  have hpt (ω : Ω) : h ω ≤ B.indicator (fun _ ↦ Real.sqrt 2) ω + 1 / Real.sqrt t := by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have hle : h ω ≤ Real.sqrt 2 := by
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ dist_nonneg)
          (integrable_const (Real.sqrt 2))
          (ae_of_all _ fun y ↦ dist_stdSimplex_le_sqrt_two _ _)).trans_eq ?_
        simp
      linarith [show (0 : ℝ) ≤ 1 / Real.sqrt t by positivity]
    · rw [Set.indicator_of_notMem hω]
      simp only [B, Set.mem_ofPred_eq, not_le] at hω
      have hr_pos : 0 < R N n ω m := Nat.cast_pos.1 (ht_pos.trans hω)
      have hcomm : h ω = ∫ y, dist y (X N n m ω)
          ∂(multinomialReadMeasure (R N n ω m) (X N n m ω) : Measure _) := by
        simp only [h, dist_comm]
      rw [zero_add, hcomm]
      refine (integral_dist_multinomialReadMeasure_le hr_pos _).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 ht_pos)
        (Real.sqrt_le_sqrt hω.le)
  have hupper_int : Integrable (fun ω ↦ B.indicator (fun _ ↦ Real.sqrt 2) ω + 1 / Real.sqrt t) P :=
    (integrable_indicator_iff hB_meas).2 (integrableOn_const (hs := measure_ne_top P B)) |>.add
      (integrable_const _)
  have hint_le : ∫ ω, h ω ∂P ≤ Real.sqrt 2 * P.real B + 1 / Real.sqrt t := by
    refine (integral_mono hh_int hupper_int hpt).trans_eq ?_
    rw [integral_add ((integrable_indicator_iff hB_meas).2
      (integrableOn_const (hs := measure_ne_top P B))) (integrable_const _),
      integral_indicator_const (Real.sqrt 2) hB_meas, integral_const, smul_eq_mul, mul_comm]
    simp [Measure.real_def]
  rw [hlhs]
  refine hint_le.trans ?_
  have hsup : P.real B ≤ ⨆ n' : Fin N, ⨆ m' : Fin (M N),
      P.real {ω | (R N n' ω m' : ℝ) ≤ t} :=
    le_ciSup_of_le (Finite.bddAbove_range _) n <|
      le_ciSup_of_le (Finite.bddAbove_range _) m le_rfl
  have hsqrt_eq : 1 / Real.sqrt t = Real.sqrt ((M N : ℝ) / (c * RTotal N)) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    congr 1
    dsimp only [t]
    field_simp [hc.ne', hM_pos.ne', hR_pos.ne']
  rw [hsqrt_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg 2)) le_rfl

private lemma tendsto_subseq_ae_of_tendsto_integral_real {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW_nn : ∀ N ω, 0 ≤ W N ω)
    (hW_int : ∀ N, Integrable (W N) P) (hW_lim : Tendsto (fun N ↦ ∫ ω, W N ω ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ W (φ k) ω) atTop (𝓝 0) := by
  have hex : ∀ k n : ℕ, ∃ m > n, ∫ ω, W m ω ∂P ≤ (4 : ℝ)⁻¹ ^ k := fun k n ↦ by
    have hev := (hW_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ k))).and
      (eventually_gt_atTop n)
    exact hev.exists.imp fun m hm ↦ ⟨hm.2, hm.1.le⟩
  choose g hg_gt hg_le using hex
  let φ : ℕ → ℕ := Nat.rec (g 0 0) (fun k acc ↦ g (k + 1) acc)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hg_gt (k + 1) (φ k)
  have hφ_le (k : ℕ) : ∫ ω, W (φ k) ω ∂P ≤ (4 : ℝ)⁻¹ ^ k := by
    cases k <;> [exact hg_le 0 0; exact hg_le _ _]
  let E : ℕ → Set Ω := fun k ↦ {ω | (2 : ℝ)⁻¹ ^ k ≤ W (φ k) ω}
  have hE_le (k : ℕ) : P.real (E k) ≤ (2 : ℝ)⁻¹ ^ k := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ hW_nn (φ k) ω)
      (hW_int (φ k)) ((2 : ℝ)⁻¹ ^ k)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    calc P.real (E k)
        ≤ (∫ ω, W (φ k) ω ∂P) / (2 : ℝ)⁻¹ ^ k := (le_div_iff₀' hpos).2 hmk
      _ ≤ ((4 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k := div_le_div_of_nonneg_right (hφ_le k) hpos.le
      _ = (2 : ℝ)⁻¹ ^ k := by
          rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow,
            mul_div_cancel_right₀ _ hpos.ne']
  have hsumm : Summable (fun k ↦ P.real (E k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hbc : P (limsup E atTop) = 0 :=
    ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsumm
  have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbc
  refine ⟨φ, hφ_strict, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, W (φ k) ω < (2 : ℝ)⁻¹ ^ k := by
    filter_upwards [hae_not] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    change ¬ (ω ∈ ⨅ n, ⨆ i ≥ n, E i) at hω
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion,
      not_forall, not_exists] at hω
    obtain ⟨K, hK⟩ := hω
    exact eventually_atTop.2 ⟨K, fun k hk ↦ lt_of_not_ge (hK k hk)⟩
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hae] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun k ↦ hW_nn (φ k) ω) (hω.mono fun _ h ↦ h.le)

/-- **Finite-reads consistency (`prop:finite-reads`, `main.tex:913-933`)**:
On the canonical Euclidean standard simplex `V := Optimization.stdSimplex (Fin d)`, equipped with
the `1`-Wasserstein metric via `homeomorphProbabilityMeasureOfCompact 1 V ENNReal.one_ne_top`, if
`M N → ∞`, `M N / RTotal N → 0`, and the read counts `R N n ω m` satisfy uniform low-read tail
concentration, then the three-level noisy empirical measure `Λ̂_{N,M,R}` converges to `Λ` in `L¹` of
`W₁` and in probability, and weakly almost surely along a deterministic subsequence. -/
theorem finite_reads_converges_in_probability {d : ℕ} [NeZero d]
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hM_top : Tendsto M atTop atTop)
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0))
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i)) (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure _))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_meas : ∀ N n m, Measurable (fun ω ↦ R N n ω m))
    {c : ℝ} (hc : 0 < c)
    (hR_unif : Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
      P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0))
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hY_meas : ∀ N n m, Measurable (Y N n m))
    (hY_joint : ∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
      P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) :
    let _ : CompactSpace (Optimization.stdSimplex (Fin d)) :=
      isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
      1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
    Tendsto (fun N ↦ ∫ ω, (wassersteinEDist 1
        ((noisyEmp hM Y N ω).map hW.symm).toMeasure
        (Λ.map hW.symm).toMeasure).toReal ∂P) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ (wassersteinEDist 1
        ((noisyEmp hM Y N ω).map hW.symm).toMeasure
        (Λ.map hW.symm).toMeasure).toReal}) atTop (𝓝 0)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ noisyEmp hM Y (φ k) ω) atTop (𝓝 Λ)) := by
  have _ : CompactSpace (Optimization.stdSimplex (Fin d)) :=
    isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex
  let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
  have _ : CompactSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    WassersteinCompact.compactSpace_wassersteinSpace ENNReal.one_ne_top
  have _ : SecondCountableTopology (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    secondCountableTopology_wassersteinSpace ENNReal.one_ne_top
  have _ : BorelSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    borelSpace_wassersteinSpace ENNReal.one_ne_top
  let hW2 := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    1 (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) ENNReal.one_ne_top
  have hsymm_meas : Measurable hW.symm := hW.symm.continuous.measurable
  let popW (N : ℕ) (ω : Ω) :
      ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    if hN : 0 < N then
      let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω))
    else diracProba (hW.symm (μ 0 ω))
  let empXW (N : ℕ) (ω : Ω) :
      ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    (noisyEmp hM X N ω).map hW.symm
  let empYW (N : ℕ) (ω : Ω) :
      ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    (noisyEmp hM Y N ω).map hW.symm
  let ΛW : ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
    Λ.map hW.symm
  have hpopW_meas (N : ℕ) : Measurable (popW N) := by
    by_cases hN : 0 < N
    · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      rw [show popW N = fun ω ↦ empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω)) from
        funext fun ω ↦ by dsimp only [popW]; split_ifs; rfl]
      exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
        (Measurable.of_eval fun n : Fin N ↦ hsymm_meas.comp (hμ_meas n))
    · rw [show popW N = fun ω ↦ diracProba (hW.symm (μ 0 ω)) from
        funext fun ω ↦ by dsimp only [popW]; split_ifs; rfl]
      exact continuous_diracProba.measurable.comp (hsymm_meas.comp (hμ_meas 0))
  have hempXW_meas (N : ℕ) : Measurable (empXW N) :=
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_map hsymm_meas).comp
      (measurable_noisyEmp_local hM X hX_meas N)
  have hempYW_meas (N : ℕ) : Measurable (empYW N) :=
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_map hsymm_meas).comp
      (measurable_noisyEmp_local hM Y hY_meas N)
  let W (N : ℕ) (ω : Ω) : ℝ :=
    (wassersteinEDist 1 (empYW N ω).toMeasure ΛW.toMeasure).toReal
  let W_noise (N : ℕ) (ω : Ω) : ℝ :=
    (wassersteinEDist 1 (empYW N ω).toMeasure (empXW N ω).toMeasure).toReal
  let W_batch (N : ℕ) (ω : Ω) : ℝ :=
    (wassersteinEDist 1 (empXW N ω).toMeasure (popW N ω).toMeasure).toReal
  let W_pop (N : ℕ) (ω : Ω) : ℝ :=
    (wassersteinEDist 1 (popW N ω).toMeasure ΛW.toMeasure).toReal
  have hW_int (N : ℕ) : Integrable (W N) P :=
    integrable_wassersteinEDist_one_simplex P (hempYW_meas N) measurable_const
  have hWnoise_int (N : ℕ) : Integrable (W_noise N) P :=
    integrable_wassersteinEDist_one_simplex P (hempYW_meas N) (hempXW_meas N)
  have hWbatch_int (N : ℕ) : Integrable (W_batch N) P :=
    integrable_wassersteinEDist_one_simplex P (hempXW_meas N) (hpopW_meas N)
  have hWpop_int (N : ℕ) : Integrable (W_pop N) P :=
    integrable_wassersteinEDist_one_simplex P (hpopW_meas N) measurable_const
  have hdist2 (α β : ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d)))) :
      (wassersteinEDist 1 α.toMeasure β.toMeasure).toReal = dist (hW2.symm α) (hW2.symm β) := by
    rw [WassersteinSpace.dist_def,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinSpace.coe_mk, WassersteinSpace.coe_mk]
  have htri (N : ℕ) (ω : Ω) : W N ω ≤ W_noise N ω + W_batch N ω + W_pop N ω := by
    dsimp only [W, W_noise, W_batch, W_pop]
    rw [hdist2, hdist2, hdist2, hdist2]
    have htri1 := dist_triangle (hW2.symm (empYW N ω)) (hW2.symm (empXW N ω)) (hW2.symm ΛW)
    have htri2 := dist_triangle (hW2.symm (empXW N ω)) (hW2.symm (popW N ω)) (hW2.symm ΛW)
    exact htri1.trans (by linarith)
  have hnoise_pt {N : ℕ} (hN : 0 < N) (ω : Ω) :
      W_noise N ω ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
        ((M N : ℝ)⁻¹ * ∑ m : Fin (M N), dist (Y N n m ω) (X N n m ω)) := by
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
    have hYw : empYW N ω =
        empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (batchEmp hM Y N n ω)) := by
      dsimp only [empYW]
      rw [noisyEmp_of_pos hM Y hN ω,
        TauCeti.Probability.map_empiricalMeasureOfFintype hsymm_meas]
      rfl
    have hXw : empXW N ω =
        empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (batchEmp hM X N n ω)) := by
      dsimp only [empXW]
      rw [noisyEmp_of_pos hM X hN ω,
        TauCeti.Probability.map_empiricalMeasureOfFintype hsymm_meas]
      rfl
    have hdist_eq : W_noise N ω =
        dist (WassersteinCompact.empiricalWasserstein 1
            (fun n : Fin N ↦ hW.symm (batchEmp hM Y N n ω)))
          (WassersteinCompact.empiricalWasserstein 1
            (fun n : Fin N ↦ hW.symm (batchEmp hM X N n ω))) := by
      dsimp only [W_noise]
      rw [hYw, hXw, WassersteinSpace.dist_def, WassersteinCompact.coe_empiricalWasserstein,
        WassersteinCompact.coe_empiricalWasserstein]
    rw [hdist_eq]
    refine (WassersteinCompact.dist_empiricalWasserstein_one_le _ _).trans ?_
    simp only [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    have hinner_eq :
        dist (hW.symm (batchEmp hM Y N n ω)) (hW.symm (batchEmp hM X N n ω)) =
          dist (WassersteinCompact.empiricalWasserstein 1 (fun m : Fin (M N) ↦ Y N n m ω))
            (WassersteinCompact.empiricalWasserstein 1 (fun m : Fin (M N) ↦ X N n m ω)) := by
      rw [WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
        WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
        batchEmp_apply, batchEmp_apply,
        WassersteinCompact.mk_empiricalMeasureOfFintype_eq,
        WassersteinCompact.mk_empiricalMeasureOfFintype_eq]
    rw [hinner_eq]
    simpa only [Fintype.card_fin] using
      WassersteinCompact.dist_empiricalWasserstein_one_le
        (fun m : Fin (M N) ↦ Y N n m ω) (fun m : Fin (M N) ↦ X N n m ω)
  have hbatch_pt {N : ℕ} (hN : 0 < N) (ω : Ω) :
      W_batch N ω ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
        (wassersteinEDist 1 (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal := by
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
    have hXw : empXW N ω =
        empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (batchEmp hM X N n ω)) := by
      dsimp only [empXW]
      rw [noisyEmp_of_pos hM X hN ω,
        TauCeti.Probability.map_empiricalMeasureOfFintype hsymm_meas]
      rfl
    have hpop : popW N ω = empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω)) := by
      dsimp only [popW]; split_ifs; rfl
    have hdist_eq : W_batch N ω =
        dist (WassersteinCompact.empiricalWasserstein 1
            (fun n : Fin N ↦ hW.symm (batchEmp hM X N n ω)))
          (WassersteinCompact.empiricalWasserstein 1
            (fun n : Fin N ↦ hW.symm (μ n ω))) := by
      dsimp only [W_batch]
      rw [hXw, hpop, WassersteinSpace.dist_def, WassersteinCompact.coe_empiricalWasserstein,
        WassersteinCompact.coe_empiricalWasserstein]
    rw [hdist_eq]
    refine (WassersteinCompact.dist_empiricalWasserstein_one_le _ _).trans ?_
    simp only [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    rw [dist_comm, WassersteinSpace.dist_def,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinSpace.coe_mk, WassersteinSpace.coe_mk]
  have hnoise_lim : Tendsto (fun N ↦ ∫ ω, W_noise N ω ∂P) atTop (𝓝 0) := by
    let tail (N : ℕ) : ℝ := ⨆ n : Fin N, ⨆ m : Fin (M N),
      P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}
    let upper (N : ℕ) : ℝ := Real.sqrt 2 * tail N + Real.sqrt ((M N : ℝ) / (c * RTotal N))
    have hupper_lim : Tendsto upper atTop (𝓝 0) := by
      have hsqrt_lim :
          Tendsto (fun N ↦ Real.sqrt ((M N : ℝ) / (c * RTotal N))) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun N ↦ ((M N : ℝ) / (RTotal N : ℝ)) / c) atTop (𝓝 0) := by
          simpa using hMR_lim.div_const c
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv
        simpa [Function.comp_def, div_div, mul_comm] using hcomp
      simpa [upper] using (hR_unif.const_mul (Real.sqrt 2)).add hsqrt_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hM_pos : (0 : ℝ) < M N := Nat.cast_pos.2 (hM N)
    have hd_int (n : Fin N) (m : Fin (M N)) :
        Integrable (fun ω ↦ dist (Y N n m ω) (X N n m ω)) P :=
      Integrable.of_bound
        ((continuous_fst.dist continuous_snd).measurable.comp
          ((hY_meas N n m).prodMk (hX_meas N n m))).aestronglyMeasurable
        (Real.sqrt 2) (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg dist_nonneg]
          exact dist_stdSimplex_le_sqrt_two _ _)
    have hrhs_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N,
        ((M N : ℝ)⁻¹ * ∑ m : Fin (M N), dist (Y N n m ω) (X N n m ω))) P :=
      (integrable_finsetSum Finset.univ fun n _ ↦
        (integrable_finsetSum Finset.univ fun m _ ↦ hd_int n m).const_mul _).const_mul _
    calc ∫ ω, W_noise N ω ∂P
        ≤ ∫ ω, (N : ℝ)⁻¹ * ∑ n : Fin N,
            ((M N : ℝ)⁻¹ * ∑ m : Fin (M N), dist (Y N n m ω) (X N n m ω)) ∂P :=
          integral_mono (hWnoise_int N) hrhs_int (hnoise_pt hN)
      _ = (N : ℝ)⁻¹ * ∑ n : Fin N, (M N : ℝ)⁻¹ * ∑ m : Fin (M N),
            ∫ ω, dist (X N n m ω) (Y N n m ω) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun n _ ↦
            (integrable_finsetSum _ fun m _ ↦ hd_int n m).const_mul _]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hd_int n m]
          simp_rw [dist_comm]
      _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, (M N : ℝ)⁻¹ * ∑ _m : Fin (M N), upper N := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
              integral_dist_noisy_read_le P hM hRTotal X Y hX_meas hY_meas R hR_meas hY_joint
                hc hN n m)
              (by positivity))
            (by positivity)
      _ = upper N := by simp [hN_pos.ne', hM_pos.ne']
  have hbatch_lim : Tendsto (fun N ↦ ∫ ω, W_batch N ω ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M₀, _, hM₀⟩ := batchEmp_wassersteinOne_integral_le Λ P hM μ hμ_meas X hX_meas
      hX_joint (div_pos hε two_pos)
    have hM₀_ev : ∀ᶠ N in atTop, M₀ ≤ M N := Filter.tendsto_atTop.1 hM_top M₀
    refine ((eventually_gt_atTop 0).and hM₀_ev).mono fun N ⟨hN, hMN⟩ ↦ ?_
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hint_term (n : Fin N) : Integrable (fun ω ↦ (wassersteinEDist 1
        (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal) P := by
      have hm : Measurable (fun ω ↦ (μ n ω, batchEmp hM X N n ω)) :=
        (hμ_meas n).prodMk (measurable_batchEmp_local hM X hX_meas N n)
      refine Integrable.of_bound
        (((TauCeti.measurable_wassersteinEDist 1).comp hm).ennreal_toReal).aestronglyMeasurable
        (Real.sqrt 2) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact wassersteinEDist_one_simplex_toReal_le_sqrt_two _ _
    have hrhs_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, (wassersteinEDist 1
        (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal) P :=
      (integrable_finsetSum Finset.univ fun n _ ↦ hint_term n).const_mul _
    have hle : ∫ ω, W_batch N ω ∂P ≤ ε / 2 := calc
      ∫ ω, W_batch N ω ∂P
          ≤ ∫ ω, (N : ℝ)⁻¹ * ∑ n : Fin N, (wassersteinEDist 1
              (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal ∂P :=
            integral_mono (hWbatch_int N) hrhs_int (hbatch_pt hN)
      _ = (N : ℝ)⁻¹ * ∑ n : Fin N, ∫ ω, (wassersteinEDist 1
            (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ hint_term n]
      _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, (ε / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hM₀ N hN hMN n) (by positivity)
      _ = ε / 2 := by simp [hN_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
    linarith
  have hpop_lim : Tendsto (fun N ↦ ∫ ω, W_pop N ω ∂P) atTop (𝓝 0) :=
    empPop_wassersteinOne_tendsto_integral Λ P μ hμ_meas hμ_indep hμ_law
  have hL1 : Tendsto (fun N ↦ ∫ ω, W N ω ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hnoise_lim.add hbatch_lim).add hpop_lim)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (Eventually.of_forall fun N ↦
        (integral_mono (hW_int N) (((hWnoise_int N).add (hWbatch_int N)).add (hWpop_int N))
          (htri N)).trans_eq (by
          dsimp only [Pi.add_apply]
          rw [integral_add (f := fun ω ↦ W_noise N ω + W_batch N ω)
            ((hWnoise_int N).add (hWbatch_int N)) (hWpop_int N),
            integral_add (hWnoise_int N) (hWbatch_int N)]))
  refine ⟨hL1, fun ε hε ↦ ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hL1.div_const ε)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ ?_)
    exact (le_div_iff₀' hε).2 <| mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ ENNReal.toReal_nonneg) (hW_int N) ε
  · obtain ⟨φ, hφ, hae⟩ := tendsto_subseq_ae_of_tendsto_integral_real P
      (fun _ _ ↦ ENNReal.toReal_nonneg) hW_int hL1
    refine ⟨φ, hφ, hae.mono fun ω hω ↦ ?_⟩
    have hWlim : Tendsto (fun k ↦ hW2.symm (empYW (φ k) ω)) atTop (𝓝 (hW2.symm ΛW)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      refine (hω.eventually (gt_mem_nhds hδ)).mono fun k hk ↦ ?_
      rwa [← hdist2]
    have hconvW : Tendsto (fun k ↦ empYW (φ k) ω) atTop (𝓝 ΛW) := by
      have hconv := (WassersteinCompact.tendsto_wassersteinSpace_iff_tendsto_probabilityMeasure
        (X := WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) ENNReal.one_ne_top).1 hWlim
      have hsub (ν : ProbabilityMeasure (WassersteinSpace 1 (Optimization.stdSimplex (Fin d)))) :
          (hW2.symm ν : ProbabilityMeasure _) = ν := by
        dsimp only [hW2]
        rw [WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
          WassersteinSpace.coe_mk]
      simp_rw [hsub] at hconv
      exact hconv
    have hmap_back :=
      (ProbabilityMeasure.continuous_map hW.continuous).tendsto ΛW |>.comp hconvW
    have hmap_id (ν : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) :
        (ν.map hW.symm).map hW = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map hW.continuous.measurable hsymm_meas]
      simp [Function.comp_def]
    simpa [Function.comp_def, empYW, ΛW, hmap_id] using hmap_back

end FiniteReadsConsistency


end Papers.arxiv_2505_04168
