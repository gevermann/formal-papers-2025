module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27593.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Tie Counterexample for Sample Rank-Order Consistency (`thm:T_rank`, `thm:F_rank`)

Formalizes the positive-definite i.i.d. normal counterexample showing that the
$\varepsilon$-separation
hypothesis `hsep` from Lemma 4 (`lemma:rank`) is indispensable in Theorems 3 (`thm:T_rank`,
`arXiv:2510.27593v2`, `main.tex` lines 465–467) and 5 (`thm:F_rank`, `arXiv:2510.27593v2`,
`main.tex` lines 516–518), documented in `Papers/arxiv_2510_27593/README.md`
(`## Formalization Notes` #5), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

When $p = 2$, $H = 2$, $\pi_1 = \pi_2 = 1/2$, $\boldsymbol{\mu}_1 = \boldsymbol{\mu}_2 =
\mathbf{0}$, $\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2 = \mathbf{I}_2$, and $n_h(n) = n + 2$
with $\widehat{\mathbf{v}}_j^{(n)} = \mathbf{v}_j = \mathbf{e}_j$, all population scores tie at
$\Delta_1 = \Delta_2 = 0$ and $\Psi_1 = \Psi_2 = 0$ (so $\mathcal{R}(\boldsymbol{\Delta}) =
\mathcal{R}(\boldsymbol{\Psi}) = (1, 1)$), whereas the continuous sample statistics satisfy
$\mathbb{P}(T_1 = T_2) = \mathbb{P}(F_1 = F_2) = 0$ at every sample stage $n$.

## Main declarations

- `Papers.arxiv_2510_27593.counterexample_hsep_tie_thm3_and_thm5`
- `Papers.arxiv_2510_27593.refutes_unguarded_thm3_thm5_without_hsep`
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

section TieRankCounterexample

private abbrev TieSpace := Fin 2 → ℕ → (Fin 2 → ℝ)

private def tieVecLaw : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureTieVecLaw : IsProbabilityMeasure tieVecLaw := by
  dsimp [tieVecLaw]
  infer_instance

private def tieProb : Measure TieSpace :=
  Measure.infinitePi fun _ : Fin 2 ↦ Measure.infinitePi fun _ : ℕ ↦ tieVecLaw

private instance instIsProbabilityMeasureTieProb : IsProbabilityMeasure tieProb := by
  dsimp [tieProb]
  infer_instance

private def tieEps (h : Fin 2) (i : ℕ) (ω : TieSpace) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (ω h i)

private lemma hasLaw_tieVecLaw_eval (a : Fin 2) :
    HasLaw (fun x : Fin 2 → ℝ ↦ x a) (gaussianReal 0 1) tieVecLaw where
  aemeasurable := (measurable_pi_apply a).aemeasurable
  map_eq := by
    simpa [tieVecLaw] using
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) a).map_eq

private lemma hasLaw_tieProb_slot (h : Fin 2) (i : ℕ) :
    HasLaw (fun ω : TieSpace ↦ ω h i) tieVecLaw tieProb where
  aemeasurable := ((measurable_pi_apply i).comp (measurable_pi_apply h)).aemeasurable
  map_eq := by
    let P_pop : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ tieVecLaw
    have hpop : tieProb.map (fun ω : TieSpace ↦ ω h) = P_pop := by
      simpa [tieProb, P_pop] using Measure.infinitePi_map_eval (fun _ : Fin 2 ↦ P_pop) h
    have hstep : P_pop.map (fun u : ℕ → Fin 2 → ℝ ↦ u i) = tieVecLaw := by
      simpa [P_pop] using Measure.infinitePi_map_eval (fun _ : ℕ ↦ tieVecLaw) i
    have hcomp : (fun ω : TieSpace ↦ ω h i) =
        (fun u : ℕ → Fin 2 → ℝ ↦ u i) ∘ (fun ω : TieSpace ↦ ω h) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply h), hpop, hstep]

private lemma hasLaw_tieProb_coord (h : Fin 2) (i : ℕ) (a : Fin 2) :
    HasLaw (fun ω : TieSpace ↦ ω h i a) (gaussianReal 0 1) tieProb :=
  (hasLaw_tieVecLaw_eval a).comp (hasLaw_tieProb_slot h i)

private def tiePopModel :
    PopulationModelC123 2 tieProb (fun _ ↦ 1 / 2) 0
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) where
  eps := tieEps
  sampleSize := fun _ n ↦ n + 2
  meas_eps := fun h i ↦
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      ((measurable_pi_apply i).comp (measurable_pi_apply h))
  indep_eps := fun h ↦ by
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
    have hind_joint : iIndepFun
        (fun (p : Fin 2 × ℕ) (ω : TieSpace) ↦ WithLp.toLp 2 (ω p.1 p.2)) tieProb :=
      iIndepFun_uncurry_infinitePi' (fun _ _ ↦ tieVecLaw) (fun _ _ ↦ hmeas_toLp)
    have hinj : Function.Injective (fun i : ℕ ↦ (h, i)) := fun i j hij ↦ by
      simpa using hij
    exact hind_joint.precomp hinj (g := fun i : ℕ ↦ (h, i))
  indep_pops := by
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
    have hmeas_proc : Measurable (fun (u : ℕ → Fin 2 → ℝ) (i : ℕ) ↦ WithLp.toLp 2 (u i)) :=
      measurable_pi_iff.mpr fun i ↦ hmeas_toLp.comp (measurable_pi_apply i)
    simpa [tieProb, tieEps] using iIndepFun_infinitePi
      (Ω := fun _ : Fin 2 ↦ ℕ → Fin 2 → ℝ)
      (P := fun _ : Fin 2 ↦ Measure.infinitePi fun _ : ℕ ↦ tieVecLaw)
      (X := fun (_ : Fin 2) (u : ℕ → Fin 2 → ℝ) (i : ℕ) ↦ WithLp.toLp 2 (u i))
      (fun _ ↦ hmeas_proc)
  ident_eps := fun h i ↦ by
    have hmap_i := (hasLaw_tieProb_slot h i).map_eq
    have hmap_0 := (hasLaw_tieProb_slot h 0).map_eq
    have hid : IdentDistrib (fun ω : TieSpace ↦ ω h i) (fun ω : TieSpace ↦ ω h 0)
        tieProb tieProb :=
      { aemeasurable_fst := ((measurable_pi_apply i).comp (measurable_pi_apply h)).aemeasurable
        aemeasurable_snd := ((measurable_pi_apply 0).comp (measurable_pi_apply h)).aemeasurable
        map_eq := hmap_i.trans hmap_0.symm }
    exact hid.comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  memLp_two := fun h a ↦ by
    have hlaw := hasLaw_tieProb_coord h 0 a
    have hmeas : Measurable (fun ω : TieSpace ↦ ω h 0 a) :=
      (measurable_pi_apply a).comp ((measurable_pi_apply 0).comp (measurable_pi_apply h))
    have hmem : MemLp id 2 (gaussianReal (0 : ℝ) 1) := memLp_id_gaussianReal' 2 (by simp)
    simpa [tieEps] using hmem.comp_measurePreserving (hlaw.measurePreserving hmeas)
  mean_zero := fun h a ↦ by
    have hlaw := hasLaw_tieProb_coord h 0 a
    have hint : ∫ x, x ∂gaussianReal (0 : ℝ) 1 = 0 := integral_id_gaussianReal
    have hid_m : AEStronglyMeasurable (fun x : ℝ ↦ x)
        (tieProb.map fun ω : TieSpace ↦ ω h 0 a) := aestronglyMeasurable_id
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hid_m] at hint
    exact hint
  cov_eq := fun h a b ↦ by
    have hslot := hasLaw_tieProb_slot h 0
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x a * x b
    have hg_meas : Measurable g := (measurable_pi_apply a).mul (measurable_pi_apply b)
    have htrans : ∫ ω, (tieEps h 0 ω).ofLp a * (tieEps h 0 ω).ofLp b ∂tieProb =
        ∫ x, g x ∂tieVecLaw := by
      rw [← hslot.map_eq, integral_map hslot.aemeasurable hg_meas.aestronglyMeasurable]
      rfl
    rw [htrans]
    rcases eq_or_ne a b with rfl | hab
    · have hl := hasLaw_tieVecLaw_eval a
      have hvar : variance id (gaussianReal (0 : ℝ) 1) = 1 := by
        simp
      rw [variance_eq_integral measurable_id.aemeasurable] at hvar
      dsimp only [id_eq] at hvar
      rw [integral_id_gaussianReal] at hvar
      simp_rw [sub_zero] at hvar
      have hsq : ∫ x, g x ∂tieVecLaw = ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by
        have hpow_m : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2)
            (tieVecLaw.map fun x : Fin 2 → ℝ ↦ x a) :=
          (measurable_id.pow_const 2).aestronglyMeasurable
        rw [← hl.map_eq, integral_map hl.aemeasurable hpow_m]
        simp [g, sq]
      rw [hsq, hvar]
      simp
    · have hind_pi : iIndepFun (fun c (x : Fin 2 → ℝ) ↦ x c) tieVecLaw :=
        iIndepFun_pi (fun _ ↦ aemeasurable_id)
      have hind_ab : IndepFun (fun x : Fin 2 → ℝ ↦ x a) (fun x : Fin 2 → ℝ ↦ x b) tieVecLaw :=
        hind_pi.indepFun hab
      have hint_c : ∀ c : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ x c) tieVecLaw := fun c ↦ by
        have hmem : MemLp id 2 (gaussianReal (0 : ℝ) 1) := memLp_id_gaussianReal' 2 (by simp)
        exact (hmem.comp_measurePreserving
          ((hasLaw_tieVecLaw_eval c).measurePreserving (measurable_pi_apply c))).integrable
          one_le_two
      have hmean_c : ∀ c : Fin 2, ∫ x, x c ∂tieVecLaw = 0 := fun c ↦ by
        have hl := hasLaw_tieVecLaw_eval c
        have hint : ∫ z, z ∂gaussianReal (0 : ℝ) 1 = 0 := integral_id_gaussianReal
        have hid_m : AEStronglyMeasurable (fun z : ℝ ↦ z)
            (tieVecLaw.map fun x : Fin 2 → ℝ ↦ x c) := aestronglyMeasurable_id
        rw [← hl.map_eq, integral_map hl.aemeasurable hid_m] at hint
        exact hint
      have hmul := hind_ab.integral_bilin (hint_c a) (hint_c b) (ContinuousLinearMap.mul ℝ ℝ)
      simpa [g, hmean_c a, hmean_c b, Matrix.one_apply_ne hab] using hmul
  posDef_cov := fun _ ↦ by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) from
      Matrix.diagonal_one.symm, Matrix.posDef_diagonal_iff]
    intro _
    exact zero_lt_one
  pos_pi := fun _ ↦ by norm_num
  tendsto_sampleSize := fun _ ↦ tendsto_add_atTop_nat 2
  tendsto_prop := fun _ ↦ by
    have heq : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ∑ _ : Fin 2, ((n + 2 : ℕ) : ℝ)) =
        fun _ ↦ (1 / 2 : ℝ) := by
      funext n
      rw [Fin.sum_univ_two]
      have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      field_simp
      ring
    rw [heq]
    exact tendsto_const_nhds

private lemma gaussianReal_singleton_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal m v {c} = 0 := by
  rw [gaussianReal_of_var_ne_zero m hv, withDensity_apply _ (measurableSet_singleton c)]
  simp [Measure.restrict_eq_zero.mpr (measure_singleton c)]

private lemma tieProb_sampleProjectedT_eq_zero (n : ℕ) :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    tieProb {ω | sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
        (fun i ↦ tiePopModel.obs 1 n i ω) (v 0) =
      sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
        (fun i ↦ tiePopModel.obs 1 n i ω) (v 1)} = 0 := by
  intro v
  let m : ℕ := n + 2
  have hm_pos : 0 < m := Nat.succ_pos (n + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_left 2 n
    linarith
  let Q := (Fin 2 × Fin m) × Fin 2
  let Y_all : Q → TieSpace → ℝ := fun q ω ↦ ω q.1.1 q.1.2.1 q.2
  have hY_meas : ∀ q : Q, Measurable (Y_all q) := fun q ↦
    (measurable_pi_apply q.2).comp
      ((measurable_pi_apply q.1.2.1).comp (measurable_pi_apply q.1.1))
  have hY_indep : iIndepFun Y_all tieProb := by
    have hinj : Function.Injective (fun p : Fin 2 × Fin m ↦ (p.1, p.2.1)) := by
      rintro ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ hij
      simp only [Prod.mk.injEq] at hij
      exact Prod.ext hij.1 (Fin.ext hij.2)
    have hind_pair : iIndepFun (fun (p : Fin 2 × ℕ) (ω : TieSpace) ↦ ω p.1 p.2) tieProb :=
      iIndepFun_uncurry_infinitePi' (fun _ _ ↦ tieVecLaw) (fun _ _ ↦ measurable_id)
    have h1 : iIndepFun (fun (p : Fin 2 × Fin m) (ω : TieSpace) ↦ ω p.1 p.2.1) tieProb :=
      hind_pair.precomp hinj (g := fun p : Fin 2 × Fin m ↦ (p.1, p.2.1))
    have h2 : ∀ p : Fin 2 × Fin m,
        iIndepFun (fun a (ω : TieSpace) ↦ ω p.1 p.2.1 a) tieProb := by
      intro p
      have hslot := hasLaw_tieProb_slot p.1 p.2.1
      have hmeas_pa : ∀ a : Fin 2, AEMeasurable (fun ω : TieSpace ↦ ω p.1 p.2.1 a) tieProb :=
        fun a ↦ ((measurable_pi_apply a).comp
          ((measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1))).aemeasurable
      rw [iIndepFun_iff_map_fun_eq_pi_map hmeas_pa]
      have hmap_eq : tieProb.map (fun ω a ↦ ω p.1 p.2.1 a) = tieVecLaw := hslot.map_eq
      rw [hmap_eq]
      have hmargin : ∀ a : Fin 2,
          tieProb.map (fun ω ↦ ω p.1 p.2.1 a) = gaussianReal 0 1 :=
        fun a ↦ (hasLaw_tieProb_coord p.1 p.2.1 a).map_eq
      simp_rw [hmargin]
      rfl
    exact iIndepFun_uncurry'
      (fun p a ↦ (measurable_pi_apply a).comp
        ((measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1)))
      h1 h2
  classical
  let SA : Finset Q := Finset.univ.filter fun q : Q ↦ q.1.1 = 1 ∧ q.2 = 0
  let SB : Finset Q := Finset.univ \ SA
  have hAB_indep : IndepFun (fun ω (q : SA) ↦ Y_all q.1 ω)
      (fun ω (q : SB) ↦ Y_all q.1 ω) tieProb :=
    hY_indep.indepFun_finset SA SB disjoint_sdiff_self_right hY_meas
  let embA : Fin m → SA := fun i ↦
    ⟨((1, i), 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  let embB00 : Fin m → SB := fun i ↦
    ⟨((0, i), 0), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [SA]⟩⟩
  let embB01 : Fin m → SB := fun i ↦
    ⟨((0, i), 1), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [SA]⟩⟩
  let embB11 : Fin m → SB := fun i ↦
    ⟨((1, i), 1), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [SA]⟩⟩
  let fA : (SA → ℝ) → ℝ × ℝ := fun u ↦
    (ProbabilityTheory.sampleMean (fun i : Fin m ↦ u (embA i)),
      ProbabilityTheory.sampleSumSqDev (fun i : Fin m ↦ u (embA i)) / (1 : ℝ) ^ 2)
  let fB : (SB → ℝ) → ℝ × ℝ × ℝ := fun w ↦
    let x00 : Fin m → ℝ := fun i ↦ w (embB00 i)
    let x01 : Fin m → ℝ := fun i ↦ w (embB01 i)
    let x11 : Fin m → ℝ := fun i ↦ w (embB11 i)
    let m00 := ProbabilityTheory.sampleMean x00
    let v00 := ProbabilityTheory.sampleSumSqDev x00 / ((m : ℝ) - 1)
    let t1 := |ProbabilityTheory.sampleMean x11 - ProbabilityTheory.sampleMean x01| /
      Real.sqrt ((1 / 2 : ℝ) * (ProbabilityTheory.sampleSumSqDev x11 / ((m : ℝ) - 1)) +
        (1 / 2 : ℝ) * (ProbabilityTheory.sampleSumSqDev x01 / ((m : ℝ) - 1)))
    (m00, v00, t1)
  have hfA_meas : Measurable fA := by
    dsimp [fA]
    fun_prop
  have hfB_meas : Measurable fB := by
    dsimp [fB]
    fun_prop
  let ZA : TieSpace → ℝ × ℝ := fun ω ↦ fA (fun q ↦ Y_all q.1 ω)
  let ZB : TieSpace → ℝ × ℝ × ℝ := fun ω ↦ fB (fun q ↦ Y_all q.1 ω)
  have hZ_indep : IndepFun ZA ZB tieProb := hAB_indep.comp hfA_meas hfB_meas
  have hW_indep : iIndepFun (fun (i : Fin m) (ω : TieSpace) ↦ ω 1 i.1 0) tieProb :=
    show iIndepFun (fun (i : Fin m) ↦ Y_all ((1, i), 0)) tieProb from
      hY_indep.precomp fun _ _ hij ↦ congrArg (fun q : Q ↦ q.1.2) hij
  have hZA_law : HasLaw ZA
      ((gaussianReal 0 ⟨1 / (m : ℝ), by positivity⟩).prod
        (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1))) tieProb := by
    have hlaw_each : ∀ i : Fin m,
        HasLaw (fun ω : TieSpace ↦ ω 1 i.1 0)
          (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) tieProb := by
      intro i
      have hnn : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by
        ext
        norm_num
      rw [hnn]
      exact hasLaw_tieProb_coord 1 i.1 0
    simpa [ZA, fA, embA, Y_all] using
      ProbabilityTheory.hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun_fin hm_pos zero_lt_one
        hW_indep hlaw_each
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {p | |p.1.1 - p.2.1| /
        Real.sqrt ((1 / 2 : ℝ) * (p.1.2 / ((m : ℝ) - 1)) + (1 / 2 : ℝ) * p.2.2.1) = p.2.2.2}
  have hE_meas : MeasurableSet E := by
    have hg1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        |p.1.1 - p.2.1| /
          Real.sqrt ((1 / 2 : ℝ) * (p.1.2 / ((m : ℝ) - 1)) + (1 / 2 : ℝ) * p.2.2.1)) := by
      fun_prop
    have hg2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.2.2) := by
      fun_prop
    exact measurableSet_eq_fun hg1 hg2
  have htarget_eq :
      {ω : TieSpace | sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
          (fun i ↦ tiePopModel.obs 1 n i ω) (v 0) =
        sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
          (fun i ↦ tiePopModel.obs 1 n i ω) (v 1)} =
      (fun ω ↦ (ZA ω, ZB ω)) ⁻¹' E := by
    ext ω
    have hproj_obs : ∀ (h : Fin 2) (a : Fin 2) (i : Fin m),
        ⟪v a, tiePopModel.obs h n i ω⟫ = ω h i.1 a := by
      intro h a i
      simp [v, PopulationModelC123.obs_def, tiePopModel, tieEps, PiLp.inner_apply]
    have hpi_half : ((m : ℝ) / ((m : ℝ) + (m : ℝ))) = 1 / 2 := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp
      ring
    simp only [mem_ofPred_eq, mem_preimage, E, ZA, ZB, fA, fB, sampleProjectedT_def,
      sampleProjectedMean_def, sampleProjectedVar_def, Fintype.card_fin]
    change (|ProbabilityTheory.sampleMean (fun i : Fin m ↦ ⟪v 0, tiePopModel.obs 1 n i ω⟫) -
            ProbabilityTheory.sampleMean (fun i : Fin m ↦ ⟪v 0, tiePopModel.obs 0 n i ω⟫)| /
          Real.sqrt (((m : ℝ) / ((m : ℝ) + (m : ℝ))) *
              (ProbabilityTheory.sampleSumSqDev
                (fun i : Fin m ↦ ⟪v 0, tiePopModel.obs 1 n i ω⟫) / ((m : ℝ) - 1)) +
            ((m : ℝ) / ((m : ℝ) + (m : ℝ))) *
              (ProbabilityTheory.sampleSumSqDev
                (fun i : Fin m ↦ ⟪v 0, tiePopModel.obs 0 n i ω⟫) / ((m : ℝ) - 1))) =
        |ProbabilityTheory.sampleMean (fun i : Fin m ↦ ⟪v 1, tiePopModel.obs 1 n i ω⟫) -
            ProbabilityTheory.sampleMean (fun i : Fin m ↦ ⟪v 1, tiePopModel.obs 0 n i ω⟫)| /
          Real.sqrt (((m : ℝ) / ((m : ℝ) + (m : ℝ))) *
              (ProbabilityTheory.sampleSumSqDev
                (fun i : Fin m ↦ ⟪v 1, tiePopModel.obs 1 n i ω⟫) / ((m : ℝ) - 1)) +
            ((m : ℝ) / ((m : ℝ) + (m : ℝ))) *
              (ProbabilityTheory.sampleSumSqDev
                (fun i : Fin m ↦ ⟪v 1, tiePopModel.obs 0 n i ω⟫) / ((m : ℝ) - 1)))) ↔ _
    simp only [hproj_obs, hpi_half, one_pow, div_one, Y_all, embA, embB00, embB01, embB11]
  rw [htarget_eq]
  have hYA_meas : Measurable (fun (ω : TieSpace) (q : SA) ↦ Y_all q.1 ω) :=
    measurable_pi_iff.mpr fun q ↦ hY_meas q.1
  have hYB_meas : Measurable (fun (ω : TieSpace) (q : SB) ↦ Y_all q.1 ω) :=
    measurable_pi_iff.mpr fun q ↦ hY_meas q.1
  have hZA_meas : Measurable ZA := hfA_meas.comp hYA_meas
  have hZB_meas : Measurable ZB := hfB_meas.comp hYB_meas
  rw [← Measure.map_apply (hZA_meas.prodMk hZB_meas) hE_meas,
    hZ_indep.map_prod_eq_prod_map_map hZA_meas.aemeasurable hZB_meas.aemeasurable, hZA_law.map_eq]
  set νG : Measure ℝ := gaussianReal 0 ⟨1 / (m : ℝ), by positivity⟩
  set νC : Measure ℝ := TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)
  set νB : Measure (ℝ × ℝ × ℝ) := tieProb.map ZB
  have : IsProbabilityMeasure νG :=
    instIsProbabilityMeasureGaussianReal 0 ⟨1 / (m : ℝ), by positivity⟩
  have : IsProbabilityMeasure νC :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm1_pos.le
  have : IsProbabilityMeasure νB :=
    ⟨by simp [νB, Measure.map_apply hZB_meas MeasurableSet.univ]⟩
  rw [Measure.prod_apply_symm hE_meas]
  have hae_B : ∀ᵐ b ∂νB, 0 ≤ b.2.1 := by
    have hm_set : MeasurableSet {b : ℝ × ℝ × ℝ | 0 ≤ b.2.1} :=
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).measurableSet
    exact (ae_map_iff hZB_meas.aemeasurable hm_set).mpr
      (Filter.Eventually.of_forall fun ω ↦
        div_nonneg (ProbabilityTheory.sampleSumSqDev_nonneg _) hm1_pos.le)
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hE_meas)).mpr ?_
  filter_upwards [hae_B] with b hb_nonneg
  have hslice_meas : MeasurableSet ((fun a : ℝ × ℝ ↦ (a, b)) ⁻¹' E) :=
    hE_meas.preimage (measurable_id.prodMk measurable_const)
  rw [Measure.prod_apply_symm hslice_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hslice_meas)).mpr ?_
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hm1_pos] with s₁ hs₁_pos
  set d := Real.sqrt ((1 / 2 : ℝ) * (s₁ / ((m : ℝ) - 1)) + (1 / 2 : ℝ) * b.2.1)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hsub_two :
      ((fun m₁ : ℝ ↦ (m₁, s₁)) ⁻¹' ((fun a : ℝ × ℝ ↦ (a, b)) ⁻¹' E)) ⊆
        {b.1 + d * b.2.2} ∪ {b.1 - d * b.2.2} := by
    intro m₁ hm₁
    simp only [mem_preimage, mem_ofPred_eq, E] at hm₁
    change |m₁ - b.1| / d = b.2.2 at hm₁
    have habs : |m₁ - b.1| = d * b.2.2 := by
      have h1 := (div_eq_iff hd_pos.ne').mp hm₁
      linarith
    rcases le_or_gt 0 (m₁ - b.1) with hge | hlt
    · rw [abs_of_nonneg hge] at habs
      exact Or.inl (mem_singleton_iff.mpr (by linarith))
    · rw [abs_of_neg hlt] at habs
      exact Or.inr (mem_singleton_iff.mpr (by linarith))
  have hv_ne : (⟨1 / (m : ℝ), by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro hv0
    have hval : (1 / (m : ℝ)) = 0 := congrArg NNReal.toReal hv0
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hpos_div : (0 : ℝ) < 1 / (m : ℝ) := div_pos zero_lt_one hm0
    linarith
  exact measure_mono_null hsub_two
    (measure_union_null (gaussianReal_singleton_zero 0 hv_ne _)
      (gaussianReal_singleton_zero 0 hv_ne _))

/-- **Counterexample 5 (`thm:T_rank` and `thm:F_rank`, `arXiv:2510.27593v2`, `main.tex` lines
465–467 & 516–518)**:
Under a genuine positive-definite i.i.d. normal `PopulationModelC123` ($p = 2$, $H = 2$,
$\pi_1 = \pi_2 = 1/2$, $\boldsymbol{\mu}_1 = \boldsymbol{\mu}_2 = \mathbf{0}$,
$\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2 = \mathbf{I}_2 \in \mathbb{S}^2_+$,
$n_h(n) = n + 2$) with orthonormal candidate directions $\mathbf{v}_1 = \mathbf{e}_1$,
$\mathbf{v}_2 = \mathbf{e}_2$ and $\widehat{\mathbf{v}}_j^{(n)} = \mathbf{v}_j$:
- Conditions (C1)–(C3) and consistent nonzero direction estimation hold;
- $\Delta_1 = \Delta_2 = 0$ and $\Psi_1 = \Psi_2 = 0$ (violating `hsep`);
- Yet $\mathbb{P}(\mathcal{R}(T_1, T_2) = \mathcal{R}(\Delta_1, \Delta_2)) = 0$ and
  $\mathbb{P}(\mathcal{R}(F_1, F_2) = \mathcal{R}(\Psi_1, \Psi_2)) = 0$ for every
  $n \in \mathbb{N}$, so neither rank-order probability converges to $1$. -/
theorem counterexample_hsep_tie_thm3_and_thm5 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : PopulationModelC123 2 P (fun _ ↦ 1 / 2) 0
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (vHat : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ n j, Measurable (vHat n j)) ∧
      (∀ j, v j ≠ 0) ∧
      (∀ j, TendstoInMeasure P (fun n ↦ vHat n j) atTop (fun _ ↦ v j)) ∧
      projectedSNR (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v 0) = 0 ∧
      projectedSNR (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v 1) = 0 ∧
      projectedF (H := 2) (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v 0) = 0 ∧
      projectedF (H := 2) (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v 1) = 0 ∧
      ¬ Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
          sampleProjectedT (fun i ↦ M.obs 0 n i ω) (fun i ↦ M.obs 1 n i ω) (vHat n j ω)) =
        rankOrder (fun j ↦ projectedSNR (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v j))})
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
          sampleProjectedF (fun h i ↦ M.obs h n i ω) (vHat n j ω)) =
        rankOrder (fun j ↦ projectedF (H := 2) (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v j))})
        atTop (𝓝 1) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  let vHat : ℕ → Fin 2 → TieSpace → EuclideanSpace ℝ (Fin 2) := fun _ j _ ↦ v j
  refine ⟨TieSpace, inferInstance, tieProb, inferInstance, tiePopModel, v, vHat, ?_⟩
  have hv_meas : ∀ n j, Measurable (vHat n j) := fun _ _ ↦ measurable_const
  have hv_ne : ∀ j : Fin 2, v j ≠ 0 :=
    fun j ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero j
  have hv_conv : ∀ j : Fin 2,
      TendstoInMeasure tieProb (fun n ↦ vHat n j) atTop (fun _ ↦ v j) := by
    intro j
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hfun : (fun n : ℕ ↦ tieProb {ω : TieSpace | ε ≤ ‖vHat n j ω - v j‖}) =
        fun _ ↦ 0 := by
      funext n
      have heq_n : {ω : TieSpace | ε ≤ ‖vHat n j ω - v j‖} = ∅ := by
        ext ω
        simp [vHat, not_le.mpr hε]
      rw [heq_n, measure_empty]
    rw [hfun]
    exact tendsto_const_nhds
  have hsnr0 : ∀ j : Fin 2,
      projectedSNR (fun _ ↦ 1 / 2) 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (v j) = 0 := by
    intro j
    simp [projectedSNR_def]
  have hpsi0 : ∀ j : Fin 2,
      projectedF (H := 2) (fun _ ↦ 1 / 2) 0
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (v j) = 0 := by
    intro j
    simp [projectedF_def]
  have hrank_eq_iff : ∀ f : Fin 2 → ℝ,
      rankOrder f = rankOrder (fun _ : Fin 2 ↦ (0 : ℝ)) ↔ f 0 = f 1 := by
    intro f
    have hr0 : rankOrder (fun _ : Fin 2 ↦ (0 : ℝ)) 0 = 1 := by simp [rankOrder_apply]
    have hr1 : rankOrder (fun _ : Fin 2 ↦ (0 : ℝ)) 1 = 1 := by simp [rankOrder_apply]
    refine ⟨fun heq ↦ ?_, fun hf01 ↦ ?_⟩
    · have h0 : (Finset.univ.filter (fun i : Fin 2 ↦ f 0 < f i)).card = 0 := by
        have e0 := (congrFun heq 0).trans hr0
        rw [rankOrder_apply] at e0
        omega
      have h1 : (Finset.univ.filter (fun i : Fin 2 ↦ f 1 < f i)).card = 0 := by
        have e1 := (congrFun heq 1).trans hr1
        rw [rankOrder_apply] at e1
        omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0 h1
      have hle01 : f 1 ≤ f 0 := not_lt.mp (h0 (Finset.mem_univ 1))
      have hle10 : f 0 ≤ f 1 := not_lt.mp (h1 (Finset.mem_univ 0))
      exact le_antisymm hle10 hle01
    · ext j
      fin_cases j
      · simp [rankOrder_apply, hf01]
      · simp [rankOrder_apply, hf01]
  have hprobT_zero : ∀ n : ℕ,
      tieProb.real {ω | rankOrder (fun j ↦
          sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
            (fun i ↦ tiePopModel.obs 1 n i ω) (vHat n j ω)) =
        rankOrder (fun j ↦ projectedSNR (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v j))} = 0 := by
    intro n
    simp_rw [hsnr0]
    have hset :
        {ω : TieSpace | rankOrder (fun j ↦
            sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
              (fun i ↦ tiePopModel.obs 1 n i ω) (v j)) =
          rankOrder (fun _ : Fin 2 ↦ (0 : ℝ))} =
        {ω : TieSpace |
          sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
            (fun i ↦ tiePopModel.obs 1 n i ω) (v 0) =
          sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
            (fun i ↦ tiePopModel.obs 1 n i ω) (v 1)} := by
      ext ω
      exact hrank_eq_iff _
    dsimp [vHat]
    rw [hset, measureReal_def, tieProb_sampleProjectedT_eq_zero n, ENNReal.toReal_zero]
  have hF_eq_T_sq : ∀ (n : ℕ) (ω : TieSpace) (w : EuclideanSpace ℝ (Fin 2)),
      sampleProjectedF (fun h i ↦ tiePopModel.obs h n i ω) w =
        (1 / 4 : ℝ) *
          (sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
            (fun i ↦ tiePopModel.obs 1 n i ω) w) ^ 2 := by
    intro n ω w
    set m : ℝ := ((n + 2 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have hm1_pos : 0 < m - 1 := by
      have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      linarith
    have hpi_half : m / (m + m) = 1 / 2 := by
      field_simp
      ring
    have hcard : ∀ h : Fin 2, Fintype.card (Fin (tiePopModel.sampleSize h n)) = n + 2 :=
      fun _ ↦ Fintype.card_fin (n + 2)
    have hvar_nonneg : ∀ h : Fin 2,
        0 ≤ sampleProjectedVar (fun i ↦ tiePopModel.obs h n i ω) w := by
      intro h
      rw [sampleProjectedVar_def, hcard h]
      exact div_nonneg (ProbabilityTheory.sampleSumSqDev_nonneg _) hm1_pos.le
    have hden_nonneg :
        0 ≤ (1 / 2 : ℝ) * sampleProjectedVar (fun i ↦ tiePopModel.obs 1 n i ω) w +
          (1 / 2 : ℝ) * sampleProjectedVar (fun i ↦ tiePopModel.obs 0 n i ω) w :=
      add_nonneg (mul_nonneg (by norm_num) (hvar_nonneg 1))
        (mul_nonneg (by norm_num) (hvar_nonneg 0))
    rw [sampleProjectedF_def, sampleProjectedT_def]
    dsimp only
    simp only [Fin.sum_univ_two, hcard]
    have hm_eq : (((n + 2 : ℕ) : ℝ)) = m := rfl
    simp_rw [hm_eq]
    rw [hpi_half, div_pow, sq_abs, Real.sq_sqrt hden_nonneg]
    ring
  have hprobF_zero : ∀ n : ℕ,
      tieProb.real {ω | rankOrder (fun j ↦
          sampleProjectedF (fun h i ↦ tiePopModel.obs h n i ω) (vHat n j ω)) =
        rankOrder (fun j ↦ projectedF (H := 2) (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) (v j))} = 0 := by
    intro n
    simp_rw [hpsi0]
    have hset :
        {ω : TieSpace | rankOrder (fun j ↦
            sampleProjectedF (fun h i ↦ tiePopModel.obs h n i ω) (v j)) =
          rankOrder (fun _ : Fin 2 ↦ (0 : ℝ))} =
        {ω : TieSpace |
          sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
            (fun i ↦ tiePopModel.obs 1 n i ω) (v 0) =
          sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
            (fun i ↦ tiePopModel.obs 1 n i ω) (v 1)} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [hrank_eq_iff, hF_eq_T_sq n ω (v 0), hF_eq_T_sq n ω (v 1)]
      have ht0 : 0 ≤ sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
          (fun i ↦ tiePopModel.obs 1 n i ω) (v 0) :=
        div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have ht1 : 0 ≤ sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
          (fun i ↦ tiePopModel.obs 1 n i ω) (v 1) :=
        div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      refine ⟨fun hsq ↦ ?_, fun heq ↦ by rw [heq]⟩
      have hsq_eq :
          (sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
              (fun i ↦ tiePopModel.obs 1 n i ω) (v 0)) ^ 2 =
            (sampleProjectedT (fun i ↦ tiePopModel.obs 0 n i ω)
              (fun i ↦ tiePopModel.obs 1 n i ω) (v 1)) ^ 2 := by
        linarith
      nlinarith
    dsimp [vHat]
    rw [hset, measureReal_def, tieProb_sampleProjectedT_eq_zero n, ENNReal.toReal_zero]
  have hnot_tendsto_zero : ¬ Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 1) := by
    intro ht
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at h01
  refine ⟨hv_meas, hv_ne, hv_conv, hsnr0 0, hsnr0 1, hpsi0 0, hpsi0 1, ?_, ?_⟩
  · rw [funext hprobT_zero]
    exact hnot_tendsto_zero
  · rw [funext hprobF_zero]
    exact hnot_tendsto_zero

/-- **Refutation of unguarded Theorems 3 and 5 (`thm:T_rank` and `thm:F_rank`,
`arXiv:2510.27593v2`, `main.tex` lines 465–467 & 516–518)**:
The universally quantified rank-order consistency statement under Conditions (C1)–(C3) and
consistent nonzero direction estimators—without Lemma 4's population-score separation hypothesis
`hsep`—is false. -/
theorem refutes_unguarded_thm3_thm5_without_hsep :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {pi : Fin 2 → ℝ} {μ : Fin 2 → EuclideanSpace ℝ (Fin 2)}
      {Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
      (M : PopulationModelC123 2 P pi μ Sigma)
      {vHat : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)}
      {v : Fin 2 → EuclideanSpace ℝ (Fin 2)},
      (∀ n j, Measurable (vHat n j)) →
      (∀ j, v j ≠ 0) →
      (∀ j, TendstoInMeasure P (fun n ↦ vHat n j) atTop (fun _ ↦ v j)) →
      Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
          sampleProjectedT (fun i ↦ M.obs 0 n i ω) (fun i ↦ M.obs 1 n i ω) (vHat n j ω)) =
        rankOrder (fun j ↦ projectedSNR pi μ Sigma (v j))}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
          sampleProjectedF (fun h i ↦ M.obs h n i ω) (vHat n j ω)) =
        rankOrder (fun j ↦ projectedF pi μ Sigma (v j))}) atTop (𝓝 1)) := by
  intro hall
  obtain ⟨Ω, instM, P, instP, M, v, vHat, hv_meas, hv_ne, hv_conv, _, _, _, _, hnotT, _⟩ :=
    counterexample_hsep_tie_thm3_and_thm5
  exact hnotT (@hall Ω instM P instP (fun _ ↦ 1 / 2) 0 (fun _ ↦ 1) M vHat v
    hv_meas hv_ne hv_conv).1

end TieRankCounterexample

end Papers.arxiv_2510_27593
