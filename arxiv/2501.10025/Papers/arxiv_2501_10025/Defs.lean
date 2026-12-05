module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import PaperLib.Statistics.HighDimensional.MetricAssouad
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Core Definitions, Local Metric Entropy, and Minimax Risk Setup for `arxiv-2501.10025`

Canonical shared-carrier formulation of the bounded ambient density class
$\mathcal{F}_B^{[\alpha,\beta]}$, its $L_2(\mu)$-pseudometric carrier `L2Member`, total variation
and $L_2$ diameters, local packing numbers and local metric entropy
$\log \mathcal{M}_{\mathcal{F}}^{\mathrm{loc}}(\tau, c)$, monotonicity on star-shaped classes, the
segment packing lower bound, $\tau^*$, the total-variation/L_2 modulus $\xi(\epsilon)$, adversarial
corruption models, and minimax risks.

## Main declarations

- `ambientDensityClass`, `densityMeasure`, `L2Member`, `toL2Member`, `toL2MemSet`.
- `tvDist_densityMeasure_eq`, `probTvDist_densityMeasure_eq`, `l2Diam`, `tvDiam`.
- `l2PackingNumber`, `localPackingNumber`, `enatLog`, `localMetricEntropy`,
  `localPackingNumber_anti_tau`, `segment_localPackingNumber_ge`, `tauStar`.
- `xiEpsilon`, `IsConditionOptimal`, `IsDetCorrupt`, `IsRandCorrupt`,
  `robustMinimaxRiskDet`, `robustMinimaxRiskRand`, `uncorruptedMinimaxRisk`.
- `unitIntervalProbMeasure`, `piecewiseOptimalDensity`, `isConditionOptimal_piecewiseOptimal`.

## Source correspondence

Formalizes definitions and preliminaries of `arXiv:2501.10025` (`main.tex`):
- `Condition: L_2 and TV` (`main.tex:128-134`): `xiEpsilon`, `IsConditionOptimal`.
- Remark example (`main.tex:140-154`): `unitIntervalProbMeasure`, `piecewiseOptimalDensity`,
  `isConditionOptimal_piecewiseOptimal`.
- `def of F` (`main.tex:159-172`): `ambientDensityClass`, `L2Member`, `l2Diam`.
- `def:packing sets` (`main.tex:294-296`), `def local metric` (`main.tex:299-308`):
  `l2PackingNumber`, `localPackingNumber`, `localMetricEntropy`.
- `Core Problem` (`main.tex:182-188`) and `Minimax Rate` (`main.tex:577-580`):
  `IsDetCorrupt`, `IsRandCorrupt`, `robustMinimaxRiskDet`, `robustMinimaxRiskRand`, `tauStar`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

/-! ### 1. Ambient Density Class and Canonical `L2Member` Carrier -/

section AmbientDensity

variable {B : Type*} [MeasurableSpace B]

/-- Ambient bounded density class $\mathcal{F}_B^{[\alpha,\beta]}$ relative to measure `μ`:
all measurable functions `f : B → ℝ` taking values in `[α, β]` everywhere and integrating to `1`. -/
@[expose] def ambientDensityClass (μ : Measure B) (α β : ℝ) : Set (B → ℝ) :=
  {f : B → ℝ | Measurable f ∧ (∀ x, α ≤ f x ∧ f x ≤ β) ∧ ∫ x, f x ∂μ = 1}

lemma ambientDensityClass_def (μ : Measure B) (α β : ℝ) :
    ambientDensityClass μ α β =
      {f : B → ℝ | Measurable f ∧ (∀ x, α ≤ f x ∧ f x ≤ β) ∧ ∫ x, f x ∂μ = 1} := by rfl

@[simp]
theorem mem_ambientDensityClass_iff {μ : Measure B} {α β : ℝ} {f : B → ℝ} :
    f ∈ ambientDensityClass μ α β ↔
      Measurable f ∧ (∀ x, α ≤ f x ∧ f x ≤ β) ∧ ∫ x, f x ∂μ = 1 := Iff.rfl

/-- Bridge between `ambientDensityClass` and `InformationTheory.IsBoundedDensityClass`. -/
theorem subset_ambientDensityClass_iff_isBoundedDensityClass {μ : Measure B} {F : Set (B → ℝ)}
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    F ⊆ ambientDensityClass μ α β ↔ IsBoundedDensityClass μ F α β := by
  simp [ambientDensityClass_def, isBoundedDensityClass_iff, hα, hαβ, Set.subset_def]

/-- Probability measure `μ.withDensity (ENNReal.ofReal ∘ f)` induced by a density `f`. -/
@[expose] noncomputable def densityMeasure (μ : Measure B) (f : B → ℝ) : Measure B :=
  μ.withDensity fun x ↦ ENNReal.ofReal (f x)

lemma densityMeasure_def (μ : Measure B) (f : B → ℝ) :
    densityMeasure μ f = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- Every `f ∈ ambientDensityClass μ α β` with `0 ≤ α` induces a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {μ : Measure B} {α β : ℝ} (hα : 0 ≤ α)
    {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β) :
    IsProbabilityMeasure (densityMeasure μ f) := by
  refine ⟨?_⟩
  have hint : Integrable f μ := integrable_of_integral_eq_one hf.2.2
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ hα.trans (hf.2.1 x).1),
    hf.2.2, ENNReal.ofReal_one]

/-- Remark (`main.tex:178-180`): the ambient density class $\mathcal{F}_B^{[\alpha,\beta]}$ is
convex. -/
theorem convex_ambientDensityClass (μ : Measure B) (α β : ℝ) :
    Convex ℝ (ambientDensityClass μ α β) := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), fun x ↦ ?_, ?_⟩
  · rcases hf.2.1 x with ⟨hfx1, hfx2⟩
    rcases hg.2.1 x with ⟨hgx1, hgx2⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨(by rw [← add_mul, hab, one_mul] : a * α + b * α = α).symm.trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hfx1 ha) (mul_le_mul_of_nonneg_left hgx1 hb)),
      (add_le_add (mul_le_mul_of_nonneg_left hfx2 ha)
        (mul_le_mul_of_nonneg_left hgx2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩
  · have hfi := integrable_of_integral_eq_one hf.2.2
    have hgi := integrable_of_integral_eq_one hg.2.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hfi.const_mul a) (hgi.const_mul b),
      integral_const_mul, integral_const_mul, hf.2.2, hg.2.2]
    linarith

/-- Every member of `ambientDensityClass μ α β` belongs to `L²(μ)` when `μ` is finite and
`0 ≤ α`. -/
theorem memLp_two_of_mem_ambientDensityClass {μ : Measure B} [IsFiniteMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.1.aestronglyMeasurable β (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hα.trans (hf.2.1 x).1)]
    exact (hf.2.1 x).2)

end AmbientDensity

/-! ### 2. `L2Member` Pseudometric Carrier and Total Variation Bridges -/

section L2Carrier

variable {B : Type*} [MeasurableSpace B]

/-- Functions `B → ℝ` in `L²(μ)`, equipped with the `L²(μ)` seminorm `ProbabilityTheory.l2Norm`. -/
@[ext]
structure L2Member (μ : Measure B) where
  /-- Underlying measurable-class representative function `B → ℝ`. -/
  toFun : B → ℝ
  /-- Square-integrability `MemLp toFun 2 μ`. -/
  memLp : MemLp toFun 2 μ

noncomputable instance instZeroL2Member (μ : Measure B) : Zero (L2Member μ) :=
  ⟨⟨0, MemLp.zero⟩⟩

noncomputable instance instAddL2Member (μ : Measure B) : Add (L2Member μ) :=
  ⟨fun u v ↦ ⟨u.toFun + v.toFun, u.memLp.add v.memLp⟩⟩

noncomputable instance instNegL2Member (μ : Measure B) : Neg (L2Member μ) :=
  ⟨fun u ↦ ⟨-u.toFun, u.memLp.neg⟩⟩

noncomputable instance instSubL2Member (μ : Measure B) : Sub (L2Member μ) :=
  ⟨fun u v ↦ ⟨u.toFun - v.toFun, u.memLp.sub v.memLp⟩⟩

noncomputable instance instSMulRealL2Member (μ : Measure B) : SMul ℝ (L2Member μ) :=
  ⟨fun c u ↦ ⟨c • u.toFun, u.memLp.const_smul c⟩⟩

noncomputable instance instAddCommGroupL2Member (μ : Measure B) :
    AddCommGroup (L2Member μ) where
  add := (· + ·)
  add_assoc a b c := by
    ext x
    change (a.toFun x + b.toFun x) + c.toFun x = a.toFun x + (b.toFun x + c.toFun x)
    ring
  zero := 0
  zero_add a := by ext x; change (0 : ℝ) + a.toFun x = a.toFun x; ring
  add_zero a := by ext x; change a.toFun x + (0 : ℝ) = a.toFun x; ring
  nsmul := nsmulRec
  neg := (-·)
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; change -(a.toFun x) + a.toFun x = (0 : ℝ); ring
  add_comm a b := by ext x; change a.toFun x + b.toFun x = b.toFun x + a.toFun x; ring
  sub := (· - ·)
  sub_eq_add_neg a b := by ext x; rfl

noncomputable instance instModuleRealL2Member (μ : Measure B) :
    Module ℝ (L2Member μ) where
  smul := (· • ·)
  one_smul a := by ext x; change (1 : ℝ) * a.toFun x = a.toFun x; ring
  mul_smul r s a := by ext x; change (r * s) * a.toFun x = r * (s * a.toFun x); ring
  smul_zero r := by ext x; change r * (0 : ℝ) = (0 : ℝ); ring
  smul_add r a b := by
    ext x; change r * (a.toFun x + b.toFun x) = r * a.toFun x + r * b.toFun x; ring
  add_smul r s a := by
    ext x; change (r + s) * a.toFun x = r * a.toFun x + s * a.toFun x; ring
  zero_smul a := by ext x; change (0 : ℝ) * a.toFun x = (0 : ℝ); ring

@[simp]
lemma l2Member_toFun_zero (μ : Measure B) : (0 : L2Member μ).toFun = 0 := by rfl

@[simp]
lemma l2Member_toFun_add (μ : Measure B) (u v : L2Member μ) :
    (u + v).toFun = u.toFun + v.toFun := by rfl

@[simp]
lemma l2Member_toFun_sub (μ : Measure B) (u v : L2Member μ) :
    (u - v).toFun = u.toFun - v.toFun := by rfl

@[simp]
lemma l2Member_toFun_neg (μ : Measure B) (u : L2Member μ) : (-u).toFun = -u.toFun := by rfl

@[simp]
lemma l2Member_toFun_smul (μ : Measure B) (c : ℝ) (u : L2Member μ) :
    (c • u).toFun = c • u.toFun := by rfl

noncomputable instance instSeminormedAddCommGroupL2Member (μ : Measure B) :
    SeminormedAddCommGroup (L2Member μ) where
  norm u := l2Norm μ u.toFun
  dist u v := l2Norm μ (u.toFun - v.toFun)
  dist_self u := by simp [sub_self]
  dist_comm u v := by rw [← l2Norm_neg μ (u.toFun - v.toFun), neg_sub]
  dist_triangle u v w := by
    have h := l2Norm_add_le (u.memLp.sub v.memLp) (v.memLp.sub w.memLp)
    simpa [sub_add_sub_cancel] using h
  edist_dist u v := by
    rw [ENNReal.ofReal_eq_coe_nnreal (l2Norm_nonneg _ _)]
  dist_eq u v := by
    change l2Norm μ (u.toFun - v.toFun) = l2Norm μ (-u + v).toFun
    rw [l2Member_toFun_add, l2Member_toFun_neg, neg_add_eq_sub, ← l2Norm_neg μ (v.toFun - u.toFun),
      neg_sub]

noncomputable instance instNormedSpaceRealL2Member (μ : Measure B) :
    NormedSpace ℝ (L2Member μ) where
  norm_smul_le c u := by
    change l2Norm μ (c • u.toFun) ≤ ‖c‖ * l2Norm μ u.toFun
    rw [l2Norm_smul, Real.norm_eq_abs]

noncomputable instance instMeasurableSpaceL2Member (μ : Measure B) :
    MeasurableSpace (L2Member μ) := borel (L2Member μ)

instance instBorelSpaceL2Member (μ : Measure B) : BorelSpace (L2Member μ) := ⟨rfl⟩

@[simp]
theorem dist_l2Member_eq (μ : Measure B) (u v : L2Member μ) :
    dist u v = l2Norm μ (u.toFun - v.toFun) := by rfl

@[simp]
theorem norm_l2Member_eq (μ : Measure B) (u : L2Member μ) :
    ‖u‖ = l2Norm μ u.toFun := by rfl

/-- Embed a function `f` with `MemLp f 2 μ` into `L2Member μ`. -/
@[expose] noncomputable def toL2Member (μ : Measure B) (f : B → ℝ) (hf : MemLp f 2 μ) :
    L2Member μ :=
  ⟨f, hf⟩

@[simp]
theorem toL2Member_toFun (μ : Measure B) (f : B → ℝ) (hf : MemLp f 2 μ) :
    (toL2Member μ f hf).toFun = f := by rfl

/-- Image of a set `S : Set (B → ℝ)` inside `L2Member μ` (`{u | u.toFun ∈ S}`). -/
@[expose] def toL2MemSet (μ : Measure B) (S : Set (B → ℝ)) : Set (L2Member μ) :=
  {u : L2Member μ | u.toFun ∈ S}

lemma toL2MemSet_def (μ : Measure B) (S : Set (B → ℝ)) :
    toL2MemSet μ S = {u : L2Member μ | u.toFun ∈ S} := by rfl

@[simp]
theorem mem_toL2MemSet_iff (μ : Measure B) (S : Set (B → ℝ)) (u : L2Member μ) :
    u ∈ toL2MemSet μ S ↔ u.toFun ∈ S := Iff.rfl

/-- Star-convexity of `S : Set (B → ℝ)` around `f₀` transfers to `toL2MemSet μ S`. -/
theorem starConvex_toL2MemSet {μ : Measure B} {f₀ : B → ℝ} (hf₀ : MemLp f₀ 2 μ)
    {S : Set (B → ℝ)} (hS : StarConvex ℝ f₀ S) :
    StarConvex ℝ (toL2Member μ f₀ hf₀) (toL2MemSet μ S) := by
  intro u hu a b ha hb hab
  change a • f₀ + b • u.toFun ∈ S
  exact hS hu ha hb hab

private lemma tvDist_eq_integral_abs_sub_rnDeriv_of_ac_aux {ξ P Q : Measure B} [SigmaFinite ξ]
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hP : P ≪ ξ) (hQ : Q ≪ ξ) :
    tvDist P Q = ∫ x, |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ := by
  set s := {x | P.rnDeriv ξ x ≤ Q.rnDeriv ξ x}
  have hs : MeasurableSet s := measurableSet_le (P.measurable_rnDeriv ξ) (Q.measurable_rnDeriv ξ)
  have h_hahn : IsHahnDecomposition P Q s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hP (ht.inter hs),
        ← Measure.setLIntegral_rnDeriv' hQ (ht.inter hs)]
      exact setLIntegral_mono (Q.measurable_rnDeriv ξ) fun _ hx ↦ hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hQ (ht.inter hs.compl),
        ← Measure.setLIntegral_rnDeriv' hP (ht.inter hs.compl)]
      exact setLIntegral_mono (P.measurable_rnDeriv ξ) fun _ hx ↦ le_of_not_ge hx.2
  have hP_int : Integrable (fun x ↦ (P.rnDeriv ξ x).toReal) ξ := Measure.integrable_toReal_rnDeriv
  have hQ_int : Integrable (fun x ↦ (Q.rnDeriv ξ x).toReal) ξ := Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq, ← Measure.setIntegral_toReal_rnDeriv hQ s,
    ← Measure.setIntegral_toReal_rnDeriv hP s, ← Measure.setIntegral_toReal_rnDeriv hP sᶜ,
    ← Measure.setIntegral_toReal_rnDeriv hQ sᶜ,
    ← integral_sub hQ_int.integrableOn hP_int.integrableOn,
    ← integral_sub hP_int.integrableOn hQ_int.integrableOn]
  have hs_eq : ∫ x in s, ((Q.rnDeriv ξ x).toReal - (P.rnDeriv ξ x).toReal) ∂ξ =
      ∫ x in s, |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (Q.rnDeriv_ne_top ξ)] with x hxs hQtop
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hQtop hxs))]
  have hsc_eq : ∫ x in sᶜ, ((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal) ∂ξ =
      ∫ x in sᶜ, |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl,
      ae_restrict_of_ae (P.rnDeriv_ne_top ξ)] with x hxsc hPtop
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hPtop (le_of_not_ge hxsc)))]
  rw [hs_eq, hsc_eq]
  exact integral_add_compl hs (hP_int.sub hQ_int).abs

/-- Exact `tvDist` formula between two density measures `densityMeasure μ f` and
`densityMeasure μ g`. -/
theorem tvDist_densityMeasure_eq {μ : Measure B} [IsFiniteMeasure μ] {f g : B → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfi : Integrable f μ) (hgi : Integrable g μ) :
    tvDist (densityMeasure μ f) (densityMeasure μ g) = ∫ x, |f x - g x| ∂μ := by
  let P := densityMeasure μ f
  let Q := densityMeasure μ g
  have hPfin : IsFiniteMeasure P := by
    refine ⟨?_⟩
    change densityMeasure μ f univ < ∞
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]
    exact ENNReal.ofReal_lt_top
  have hQfin : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    change densityMeasure μ g univ < ∞
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
    exact ENNReal.ofReal_lt_top
  have hPμ : P ≪ μ := withDensity_absolutelyContinuous _ _
  have hQμ : Q ≪ μ := withDensity_absolutelyContinuous _ _
  have hrnP : P.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity μ hf.ennreal_ofReal
  have hrnQ : Q.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity μ hg.ennreal_ofReal
  rw [show tvDist (densityMeasure μ f) (densityMeasure μ g) = tvDist P Q from rfl,
    tvDist_eq_integral_abs_sub_rnDeriv_of_ac_aux hPμ hQμ]
  refine integral_congr_ae ?_
  filter_upwards [hrnP, hrnQ] with x hxP hxQ
  rw [hxP, hxQ, ENNReal.toReal_ofReal (hf0 x), ENNReal.toReal_ofReal (hg0 x)]

/-- Exact normalized total-variation distance `probTvDist` between density measures:
`probTvDist (densityMeasure μ f) (densityMeasure μ g) = (1 / 2) * ∫ x, |f x - g x| ∂μ`. -/
theorem probTvDist_densityMeasure_eq {μ : Measure B} [IsFiniteMeasure μ] {f g : B → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfi : Integrable f μ) (hgi : Integrable g μ) :
    probTvDist (densityMeasure μ f) (densityMeasure μ g) =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
  rw [probTvDist_def, tvDist_densityMeasure_eq hf hg hf0 hg0 hfi hgi]

/-- Cauchy–Schwarz bound:
`probTvDist (densityMeasure μ f) (densityMeasure μ g) ≤ (1 / 2) * ‖f - g‖₂`
on a probability measure `μ` (Remark `main.tex:175`). -/
theorem probTvDist_densityMeasure_le_half_l2Norm {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    probTvDist (densityMeasure μ f) (densityMeasure μ g) ≤ (1 / 2 : ℝ) * l2Norm μ (f - g) := by
  have hfi := integrable_of_integral_eq_one hf.2.2
  have hgi := integrable_of_integral_eq_one hg.2.2
  rw [probTvDist_densityMeasure_eq hf.1 hg.1 (fun x ↦ hα.trans (hf.2.1 x).1)
    (fun x ↦ hα.trans (hg.2.1 x).1) hfi hgi]
  have hmem : MemLp (f - g) 2 μ :=
    (memLp_two_of_mem_ambientDensityClass hα hf).sub
      (memLp_two_of_mem_ambientDensityClass hα hg)
  have hcs := integral_abs_le_l2Norm hmem
  exact mul_le_mul_of_nonneg_left (by simpa [Pi.sub_apply] using hcs) (by norm_num)

/-- $L_2(\mu)$-diameter of a density class `F`. -/
@[expose] noncomputable def l2Diam (μ : Measure B) (F : Set (B → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ F, ∃ g ∈ F, r = l2Norm μ (f - g)}

lemma l2Diam_def (μ : Measure B) (F : Set (B → ℝ)) :
    l2Diam μ F = sSup {r : ℝ | ∃ f ∈ F, ∃ g ∈ F, r = l2Norm μ (f - g)} := by rfl

theorem l2Diam_nonneg (μ : Measure B) (F : Set (B → ℝ)) : 0 ≤ l2Diam μ F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
  · simp [l2Diam_def]
  · by_cases hbd : BddAbove {r : ℝ | ∃ f ∈ F, ∃ g ∈ F, r = l2Norm μ (f - g)}
    · refine le_csSup_of_le hbd ⟨f, hf, f, hf, by simp⟩ le_rfl
    · simp [l2Diam_def, Real.sSup_of_not_bddAbove hbd]

/-- For `F ⊆ ambientDensityClass μ α β` with `0 ≤ α ≤ β`, `‖f - g‖₂ ≤ β - α`. -/
theorem l2Norm_sub_le_of_mem_ambientDensityClass {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} {f g : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    (hg : g ∈ ambientDensityClass μ α β) :
    l2Norm μ (f - g) ≤ β - α := by
  rw [l2Norm_def]
  have hle : (∫ x, (f x - g x) ^ 2 ∂μ) ≤ (β - α) ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_const ((β - α) ^ 2)) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · have hf1 := hf.2.1 x; have hg1 := hg.2.1 x
      have habs : |f x - g x| ≤ β - α := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs (f x - g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    · simp [probReal_univ]
  have hba : 0 ≤ β - α := by
    rcases isEmpty_or_nonempty B with hB | hne
    · have h0 : ∫ x, f x ∂μ = 0 := by simp [Measure.eq_zero_of_isEmpty μ]
      linarith [hf.2.2]
    · obtain ⟨x₀⟩ := hne
      linarith [(hf.2.1 x₀).1, (hf.2.1 x₀).2]
  calc
    √(∫ x, (f x - g x) ^ 2 ∂μ) ≤ √((β - α) ^ 2) := Real.sqrt_le_sqrt hle
    _ = β - α := Real.sqrt_sq hba

theorem bddAbove_l2Diam_set {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) :
    BddAbove {r : ℝ | ∃ f ∈ F, ∃ g ∈ F, r = l2Norm μ (f - g)} :=
  ⟨β - α, by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact l2Norm_sub_le_of_mem_ambientDensityClass (hF hf) (hF hg)⟩

theorem l2Norm_sub_le_l2Diam {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f g : B → ℝ}
    (hf : f ∈ F) (hg : g ∈ F) :
    l2Norm μ (f - g) ≤ l2Diam μ F :=
  le_csSup (bddAbove_l2Diam_set hF) ⟨f, hf, g, hg, rfl⟩

theorem l2Diam_le_sub {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) :
    l2Diam μ F ≤ β - α := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simpa [l2Diam_def] using sub_nonneg.mpr hαβ
  · refine csSup_le ⟨0, f₀, hf₀, f₀, hf₀, by simp⟩ ?_
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact l2Norm_sub_le_of_mem_ambientDensityClass (hF hf) (hF hg)

/-- Total-variation diameter of a density class `F`. -/
@[expose] noncomputable def tvDiam (μ : Measure B) (F : Set (B → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ F, ∃ g ∈ F, r = probTvDist (densityMeasure μ f) (densityMeasure μ g)}

lemma tvDiam_def (μ : Measure B) (F : Set (B → ℝ)) :
    tvDiam μ F =
      sSup {r : ℝ | ∃ f ∈ F, ∃ g ∈ F,
        r = probTvDist (densityMeasure μ f) (densityMeasure μ g)} := by rfl

theorem tvDiam_nonneg (μ : Measure B) (F : Set (B → ℝ)) : 0 ≤ tvDiam μ F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
  · simp [tvDiam_def]
  · by_cases hbd : BddAbove {r : ℝ | ∃ f ∈ F, ∃ g ∈ F,
        r = probTvDist (densityMeasure μ f) (densityMeasure μ g)}
    · refine le_csSup_of_le hbd ⟨f, hf, f, hf, by simp⟩ le_rfl
    · simp [tvDiam_def, Real.sSup_of_not_bddAbove hbd]

theorem bddAbove_tvDiam_set {μ : Measure B} {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) :
    BddAbove {r : ℝ | ∃ f ∈ F, ∃ g ∈ F,
      r = probTvDist (densityMeasure μ f) (densityMeasure μ g)} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  have := isProbabilityMeasure_densityMeasure hα (hF hf)
  have := isProbabilityMeasure_densityMeasure hα (hF hg)
  exact probTvDist_le_one _ _

/-- On `F ⊆ ambientDensityClass μ α β` (`0 ≤ α`), `l2Diam μ F ^ 2 ≤ 2 * (β - α) * tvDiam μ F`. -/
theorem l2Diam_sq_le_two_mul_sub_mul_tvDiam {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) :
    l2Diam μ F ^ 2 ≤ 2 * (β - α) * tvDiam μ F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [l2Diam_def, tvDiam_def]
  · have hne : {r : ℝ | ∃ f ∈ F, ∃ g ∈ F, r = l2Norm μ (f - g)}.Nonempty :=
      ⟨0, f₀, hf₀, f₀, hf₀, by simp⟩
    have hpt : ∀ f ∈ F, ∀ g ∈ F,
        l2Norm μ (f - g) ^ 2 ≤ 2 * (β - α) * tvDiam μ F := fun f hf g hg ↦ by
      have hf' := hF hf; have hg' := hF hg
      have hfi := integrable_of_integral_eq_one hf'.2.2
      have hgi := integrable_of_integral_eq_one hg'.2.2
      have htv : probTvDist (densityMeasure μ f) (densityMeasure μ g) ≤ tvDiam μ F :=
        le_csSup (bddAbove_tvDiam_set hα hF) ⟨f, hf, g, hg, rfl⟩
      rw [probTvDist_densityMeasure_eq hf'.1 hg'.1 (fun x ↦ hα.trans (hf'.2.1 x).1)
        (fun x ↦ hα.trans (hg'.2.1 x).1) hfi hgi] at htv
      rw [l2Norm_sq]
      have hint : ∫ x, (f x - g x) ^ 2 ∂μ ≤ (β - α) * ∫ x, |f x - g x| ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono ((memLp_two_of_mem_ambientDensityClass hα hf').sub
          (memLp_two_of_mem_ambientDensityClass hα hg')).integrable_sq
          ((hfi.sub hgi).abs.const_mul (β - α)) fun x ↦ ?_
        have hx : |f x - g x| ≤ β - α :=
          abs_le.mpr ⟨by linarith [(hf'.2.1 x).1, (hg'.2.1 x).2],
            by linarith [(hf'.2.1 x).2, (hg'.2.1 x).1]⟩
        rw [← sq_abs (f x - g x), sq]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      calc
        ∫ x, (f x - g x) ^ 2 ∂μ ≤ (β - α) * ∫ x, |f x - g x| ∂μ := hint
        _ = 2 * (β - α) * ((1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ) := by ring
        _ ≤ 2 * (β - α) * tvDiam μ F :=
          mul_le_mul_of_nonneg_left htv (by linarith)
    have hdiam : l2Diam μ F ≤ √(2 * (β - α) * tvDiam μ F) := by
      refine csSup_le hne ?_
      rintro _ ⟨f, hf, g, hg, rfl⟩
      exact (Real.le_sqrt_of_sq_le (hpt f hf g hg))
    have hrhs : 0 ≤ 2 * (β - α) * tvDiam μ F :=
      mul_nonneg (by linarith) (tvDiam_nonneg μ F)
    calc
      l2Diam μ F ^ 2 ≤ (√(2 * (β - α) * tvDiam μ F)) ^ 2 :=
        pow_le_pow_left₀ (l2Diam_nonneg μ F) hdiam 2
      _ = 2 * (β - α) * tvDiam μ F := Real.sq_sqrt hrhs

end L2Carrier

/-! ### 3. Local Packing Numbers, Local Metric Entropy, and `τ*` -/

section LocalEntropy

variable {B : Type*} [MeasurableSpace B]

/-- Packing number of `S ⊆ B → ℝ` at radius `r` in the `L²(μ)` pseudometric. -/
@[expose] noncomputable def l2PackingNumber (μ : Measure B) (r : ℝ) (S : Set (B → ℝ)) : ℕ∞ :=
  Metric.packingNumber r.toNNReal (toL2MemSet μ S)

lemma l2PackingNumber_def (μ : Measure B) (r : ℝ) (S : Set (B → ℝ)) :
    l2PackingNumber μ r S = Metric.packingNumber r.toNNReal (toL2MemSet μ S) := by rfl

/-- Closed $L_2(\mu)$-ball around `f` of radius `τ` in `B → ℝ`. -/
@[expose] def l2ClosedBall (μ : Measure B) (f : B → ℝ) (τ : ℝ) : Set (B → ℝ) :=
  {g : B → ℝ | l2Norm μ (g - f) ≤ τ}

lemma l2ClosedBall_def (μ : Measure B) (f : B → ℝ) (τ : ℝ) :
    l2ClosedBall μ f τ = {g : B → ℝ | l2Norm μ (g - f) ≤ τ} := by rfl

@[simp]
theorem mem_l2ClosedBall_iff (μ : Measure B) (f g : B → ℝ) (τ : ℝ) :
    g ∈ l2ClosedBall μ f τ ↔ l2Norm μ (g - f) ≤ τ := Iff.rfl

/-- Local packing number $\mathcal{M}_{\mathcal{F}}^{\mathrm{loc}}(\tau, c) :=
\sup_{f \in \mathcal{F}} \mathcal{M}(\tau/c, \mathcal{F} \cap B_2(f, \tau))$. -/
@[expose] noncomputable def localPackingNumber (μ : Measure B) (F : Set (B → ℝ)) (τ c : ℝ) :
    ℕ∞ :=
  ⨆ f ∈ F, l2PackingNumber μ (τ / c) (F ∩ l2ClosedBall μ f τ)

lemma localPackingNumber_def (μ : Measure B) (F : Set (B → ℝ)) (τ c : ℝ) :
    localPackingNumber μ F τ c =
      ⨆ f ∈ F, l2PackingNumber μ (τ / c) (F ∩ l2ClosedBall μ f τ) := by rfl

/-- Extended-real natural logarithm on `ℕ∞`, mapping `0 ↦ ⊥`, `k ≥ 1 ↦ log k`, `⊤ ↦ ⊤`.
Avoids `⊤.toNat = 0` totalization artifacts in `log M_loc`. -/
@[expose] noncomputable def enatLog : ℕ∞ → EReal
  | ⊤ => ⊤
  | ((k : ℕ) : ℕ∞) => if k = 0 then ⊥ else (Real.log k : EReal)

@[simp]
theorem enatLog_top : enatLog ⊤ = ⊤ := by rfl

@[simp]
theorem enatLog_zero : enatLog (0 : ℕ∞) = ⊥ := by rfl

@[simp]
theorem enatLog_coe_pos {k : ℕ} (hk : 0 < k) :
    enatLog (k : ℕ∞) = (Real.log k : EReal) := by
  change (if k = 0 then (⊥ : EReal) else (Real.log k : EReal)) = (Real.log k : EReal)
  simp [hk.ne']

@[simp]
theorem enatLog_one : enatLog (1 : ℕ∞) = 0 := by
  simpa using enatLog_coe_pos one_pos

theorem monotone_enatLog : Monotone enatLog := by
  intro a b hab
  cases a with
  | top =>
    obtain rfl : b = ⊤ := top_le_iff.mp hab
    exact le_rfl
  | coe m =>
    cases b with
    | top => exact le_top
    | coe n =>
      have hmn : m ≤ n := ENat.natCast_le_natCast.mp hab
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
        have hn0 : 0 < n := lt_of_lt_of_le hm0 hmn
        rw [enatLog_coe_pos hm0, enatLog_coe_pos hn0]
        exact EReal.coe_le_coe_iff.mpr
          (Real.log_le_log (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr hmn))

theorem coe_le_enatLog_iff {r : ℝ} {n : ℕ∞} :
    (r : EReal) ≤ enatLog n ↔ ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) ≤ n ∧ r ≤ Real.log m := by
  cases n with
  | top =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ le_top⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp r)
    refine ⟨max m 1, le_max_right _ _, le_top, ?_⟩
    have hm' : Real.exp r < ((max m 1 : ℕ) : ℝ) :=
      hm.trans_le (Nat.cast_le.mpr (le_max_left m 1))
    calc
      r = Real.log (Real.exp r) := (Real.log_exp r).symm
      _ ≤ Real.log ((max m 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos r) hm'.le
  | coe k =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.cast_zero, enatLog_zero, le_bot_iff, EReal.coe_ne_bot, false_iff,
        not_exists, not_and]
      intro m hm h0
      have h0' : m ≤ 0 := ENat.natCast_le_natCast.mp (by simpa using h0)
      omega
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      rw [enatLog_coe_pos hk0, EReal.coe_le_coe_iff]
      refine ⟨fun h ↦ ⟨k, hk0, le_rfl, h⟩, ?_⟩
      rintro ⟨m, hm1, hmk, hrm⟩
      exact hrm.trans (Real.log_le_log (Nat.cast_pos.mpr hm1)
        (Nat.cast_le.mpr (ENat.natCast_le_natCast.mp hmk)))

theorem coe_lt_enatLog_iff {r : ℝ} {n : ℕ∞} :
    (r : EReal) < enatLog n ↔ ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) ≤ n ∧ r < Real.log m := by
  cases n with
  | top =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ EReal.coe_lt_top _⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp r)
    refine ⟨max m 1, le_max_right _ _, le_top, ?_⟩
    have hm' : Real.exp r < ((max m 1 : ℕ) : ℝ) :=
      hm.trans_le (Nat.cast_le.mpr (le_max_left m 1))
    calc
      r = Real.log (Real.exp r) := (Real.log_exp r).symm
      _ < Real.log ((max m 1 : ℕ) : ℝ) := Real.log_lt_log (Real.exp_pos r) hm'
  | coe k =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.cast_zero, enatLog_zero, not_lt_bot, false_iff, not_exists, not_and]
      intro m hm h0
      have h0' : m ≤ 0 := ENat.natCast_le_natCast.mp (by simpa using h0)
      omega
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      rw [enatLog_coe_pos hk0, EReal.coe_lt_coe_iff]
      refine ⟨fun h ↦ ⟨k, hk0, le_rfl, h⟩, ?_⟩
      rintro ⟨m, hm1, hmk, hrm⟩
      exact hrm.trans_le (Real.log_le_log (Nat.cast_pos.mpr hm1)
        (Nat.cast_le.mpr (ENat.natCast_le_natCast.mp hmk)))

/-- Local metric entropy $\log \mathcal{M}_{\mathcal{F}}^{\mathrm{loc}}(\tau, c)$ as an `EReal`. -/
@[expose] noncomputable def localMetricEntropy (μ : Measure B) (F : Set (B → ℝ)) (τ c : ℝ) :
    EReal :=
  enatLog (localPackingNumber μ F τ c)

lemma localMetricEntropy_def (μ : Measure B) (F : Set (B → ℝ)) (τ c : ℝ) :
    localMetricEntropy μ F τ c = enatLog (localPackingNumber μ F τ c) := by rfl

/-- When `0 ≤ τ`, `f ∈ F` witnesses `1 ≤ localPackingNumber μ F τ c`. -/
theorem one_le_localPackingNumber {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (hne : F.Nonempty)
    {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    1 ≤ localPackingNumber μ F τ c := by
  obtain ⟨f, hf⟩ := hne
  refine le_iSup₂_of_le f hf ?_
  have hmem : toL2Member μ f (memLp_two_of_mem_ambientDensityClass hα (hF hf)) ∈
      toL2MemSet μ (F ∩ l2ClosedBall μ f τ) :=
    ⟨hf, by simp [hτ]⟩
  exact Order.one_le_iff_pos.mpr (Metric.packingNumber_pos_iff.mpr ⟨_, hmem⟩)

/-- Monotonicity in `c`: increasing `c` decreases `τ / c`, hence increases `localPackingNumber`. -/
theorem localPackingNumber_mono_c {μ : Measure B} (F : Set (B → ℝ)) {τ c₁ c₂ : ℝ}
    (hτ : 0 ≤ τ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    localPackingNumber μ F τ c₁ ≤ localPackingNumber μ F τ c₂ := by
  refine iSup₂_le fun f hf ↦ le_iSup₂_of_le f hf ?_
  rw [l2PackingNumber_def, l2PackingNumber_def, Metric.packingNumber]
  refine iSup₂_le fun S hSsub ↦ iSup_le fun hSsep ↦ ?_
  refine Metric.IsSeparated.encard_le_packingNumber hSsub ?_
  intro x hx y hy hxy
  have hle : ((τ / c₂).toNNReal : ℝ≥0∞) ≤ (τ / c₁).toNNReal :=
    ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_left hτ hc₁ hc))
  exact hle.trans_lt (hSsep hx hy hxy)

/-- Antitonicity of `localPackingNumber` in `τ > 0` on star-shaped density classes
(Lemma 1.4 in Prasadan & Neykov 2024). -/
theorem localPackingNumber_anti_tau {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {τ₁ τ₂ c : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hc : 0 < c) :
    localPackingNumber μ F τ₂ c ≤ localPackingNumber μ F τ₁ c := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  let t : ℝ := τ₁ / τ₂
  have ht0 : 0 < t := div_pos hτ₁ hτ₂
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hτ hτ₂.le
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hmem0 : MemLp f₀ 2 μ := memLp_two_of_mem_ambientDensityClass hα (hF hf₀)
  let u₀ : L2Member μ := toL2Member μ f₀ hmem0
  have hstarU : StarConvex ℝ u₀ (toL2MemSet μ F) := starConvex_toL2MemSet hmem0 hstar
  let shrink : L2Member μ → L2Member μ := fun u ↦ (1 - t) • u₀ + t • u
  have hshrink_dist : ∀ u v : L2Member μ, dist (shrink u) (shrink v) = t * dist u v := by
    intro u v
    have hsub : (shrink u).toFun - (shrink v).toFun = t • (u.toFun - v.toFun) := by
      ext x; simp [shrink]; ring
    rw [dist_l2Member_eq, dist_l2Member_eq, hsub, l2Norm_smul, abs_of_pos ht0]
  have hshrink_inj : Function.Injective shrink := by
    intro u v huv
    ext x
    have h1 : (shrink u).toFun x = (shrink v).toFun x := congrArg (fun z ↦ z.toFun x) huv
    simp only [shrink, l2Member_toFun_add, l2Member_toFun_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    have h2 : t * u.toFun x = t * v.toFun x := by linarith
    exact mul_left_cancel₀ ht0.ne' h2
  refine iSup₂_le fun f hf ↦ ?_
  have hmemf : MemLp f 2 μ := memLp_two_of_mem_ambientDensityClass hα (hF hf)
  let uf : L2Member μ := toL2Member μ f hmemf
  have hsf_mem : (shrink uf).toFun ∈ F := by
    have := hstarU (show uf ∈ toL2MemSet μ F from hf) h1t ht0.le (sub_add_cancel 1 t)
    exact this
  refine le_iSup₂_of_le (shrink uf).toFun hsf_mem ?_
  rw [l2PackingNumber_def, l2PackingNumber_def, Metric.packingNumber, Metric.packingNumber]
  refine iSup₂_le fun S hSsub ↦ iSup_le fun hSsep ↦ ?_
  refine le_iSup₂_of_le (shrink '' S) ?_ (le_iSup_of_le ?_ ?_)
  · rintro _ ⟨u, huS, rfl⟩
    have hu := hSsub huS
    refine ⟨hstarU hu.1 h1t ht0.le (sub_add_cancel 1 t), ?_⟩
    rw [mem_l2ClosedBall_iff]
    change dist (shrink u) (shrink uf) ≤ τ₁
    rw [hshrink_dist]
    have hud : dist u uf ≤ τ₂ := hu.2
    calc
      t * dist u uf ≤ t * τ₂ := mul_le_mul_of_nonneg_left hud ht0.le
      _ = τ₁ := div_mul_cancel₀ τ₁ hτ₂.ne'
  · intro x hx y hy hxy
    rcases hx with ⟨u, huS, rfl⟩
    rcases hy with ⟨v, hvS, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg shrink h)
    have hsep := hSsep huS hvS huv
    change ((τ₂ / c).toNNReal : ℝ≥0∞) < edist u v at hsep
    change ((τ₁ / c).toNNReal : ℝ≥0∞) < edist (shrink u) (shrink v)
    rw [edist_dist] at hsep ⊢
    rw [ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe] at hsep ⊢
    simp only [NNReal.coe_mk, Real.coe_toNNReal _ (div_nonneg hτ₁.le hc.le),
      Real.coe_toNNReal _ (div_nonneg hτ₂.le hc.le)] at hsep ⊢
    rw [hshrink_dist]
    calc
      τ₁ / c = t * (τ₂ / c) := by simp only [t, div_mul_div_cancel₀ hτ₂.ne']
      _ < t * dist u v := mul_lt_mul_of_pos_left hsep ht0
  · rw [hshrink_inj.injOn.encard_image]

/-- Above `c * l2Diam μ F`, every pair in `F` has distance `≤ τ / c`, so
`localPackingNumber μ F τ c = 1`. -/
theorem localPackingNumber_eq_one_of_le {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (hne : F.Nonempty)
    {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hdiam : c * l2Diam μ F ≤ τ) :
    localPackingNumber μ F τ c = 1 := by
  refine le_antisymm ?_ (one_le_localPackingNumber hα hF hne hτ.le c)
  refine iSup₂_le fun f hf ↦ ?_
  rw [l2PackingNumber_def, Metric.packingNumber]
  refine iSup₂_le fun S hSsub ↦ iSup_le fun hSsep ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · have hsub : S.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have hsep := hSsep hx hy hxy
      change ((τ / c).toNNReal : ℝ≥0∞) < edist x y at hsep
      rw [edist_dist, ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe, NNReal.coe_mk,
        Real.coe_toNNReal _ (div_nonneg hτ.le hc.le)] at hsep
      have hle : dist x y ≤ l2Diam μ F :=
        l2Norm_sub_le_l2Diam hF (hSsub hx).1 (hSsub hy).1
      have hcd : l2Diam μ F ≤ τ / c := (le_div_iff₀' hc).mpr hdiam
      linarith
    exact Set.encard_le_one_iff_subsingleton.mpr hsub

/-- Segment local packing lower bound on star-shaped classes: for any `0 < r < l2Diam μ F` and
integer `M ≥ 2` with `2 * ((M : ℝ) - 1) < c`, `M ≤ localPackingNumber μ F r c`. -/
theorem segment_localPackingNumber_ge {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {r c : ℝ} (hr0 : 0 < r) (hrd : r < l2Diam μ F) {M : ℕ} (hM : 2 ≤ M)
    (hc : 2 * ((M : ℝ) - 1) < c) :
    (M : ℕ∞) ≤ localPackingNumber μ F r c := by
  have hc0 : 0 < c := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hne : {s : ℝ | ∃ f ∈ F, ∃ g ∈ F, s = l2Norm μ (f - g)}.Nonempty :=
    ⟨0, f₀, hf₀, f₀, hf₀, by simp⟩
  obtain ⟨s, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, hrs⟩ := exists_lt_of_lt_csSup hne hrd
  have hmem0 : MemLp f₀ 2 μ := memLp_two_of_mem_ambientDensityClass hα (hF hf₀)
  have hmem1 : MemLp g₁ 2 μ := memLp_two_of_mem_ambientDensityClass hα (hF hg₁)
  have hmem2 : MemLp g₂ 2 μ := memLp_two_of_mem_ambientDensityClass hα (hF hg₂)
  have htri : l2Norm μ (g₁ - g₂) ≤ l2Norm μ (g₁ - f₀) + l2Norm μ (g₂ - f₀) := by
    have h1 := l2Norm_add_le (hmem1.sub hmem0) (hmem0.sub hmem2)
    have heq : (g₁ - f₀) + (f₀ - g₂) = g₁ - g₂ := by ext x; simp
    rw [heq, show f₀ - g₂ = -(g₂ - f₀) from (neg_sub g₂ f₀).symm, l2Norm_neg] at h1
    exact h1
  have hor : r / 2 < l2Norm μ (g₁ - f₀) ∨ r / 2 < l2Norm μ (g₂ - f₀) := by
    by_contra! hnot
    linarith
  obtain ⟨g, hgF, hmemg, hgr⟩ :
      ∃ g ∈ F, MemLp g 2 μ ∧ r / 2 < l2Norm μ (g - f₀) := by
    rcases hor with h1 | h2
    · exact ⟨g₁, hg₁, hmem1, h1⟩
    · exact ⟨g₂, hg₂, hmem2, h2⟩
  let dg : ℝ := l2Norm μ (g - f₀)
  have hdg_pos : 0 < dg := lt_trans (half_pos hr0) hgr
  let tmax : ℝ := min 1 (r / dg)
  have htmax_pos : 0 < tmax := lt_min one_pos (div_pos hr0 hdg_pos)
  have htmax_le1 : tmax ≤ 1 := min_le_left _ _
  have htmax_dg : tmax * dg ≥ min dg r := by
    dsimp [tmax]
    rcases le_total 1 (r / dg) with h | h
    · calc
        min dg r ≤ dg := min_le_left dg r
        _ = 1 * dg := (one_mul dg).symm
        _ = min 1 (r / dg) * dg := by rw [min_eq_left h]
    · calc
        min dg r ≤ r := min_le_right dg r
        _ = (r / dg) * dg := (div_mul_cancel₀ r hdg_pos.ne').symm
        _ = min 1 (r / dg) * dg := by rw [min_eq_right h]
  have hr2_lt : r / 2 < tmax * dg := lt_of_lt_of_le (lt_min hgr (half_lt_self hr0)) htmax_dg
  let p : Fin M → L2Member μ := fun j ↦
    let tj : ℝ := ((j : ℝ) / ((M : ℝ) - 1)) * tmax
    toL2Member μ ((1 - tj) • f₀ + tj • g) ((hmem0.const_smul _).add (hmemg.const_smul _))
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hp_mem : ∀ j : Fin M, p j ∈ toL2MemSet μ (F ∩ l2ClosedBall μ f₀ r) := fun j ↦ by
    let tj : ℝ := ((j : ℝ) / ((M : ℝ) - 1)) * tmax
    have hjm : (j : ℝ) ≤ (M : ℝ) - 1 := by
      have hj : (j : ℕ) + 1 ≤ M := j.isLt
      have : ((j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast hj
      linarith
    have htj0 : 0 ≤ tj := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hM1.le) htmax_pos.le
    have htj1 : tj ≤ 1 := by
      calc
        tj = ((j : ℝ) / ((M : ℝ) - 1)) * tmax := rfl
        _ ≤ 1 * tmax := mul_le_mul_of_nonneg_right ((div_le_one hM1).mpr hjm) htmax_pos.le
        _ ≤ 1 := by linarith
    refine ⟨hstar hgF (sub_nonneg.mpr htj1) htj0 (sub_add_cancel 1 tj), ?_⟩
    rw [mem_l2ClosedBall_iff]
    have hdiff : (p j).toFun - f₀ = tj • (g - f₀) := by
      ext x; simp [p, tj]; ring
    rw [hdiff, l2Norm_smul, abs_of_nonneg htj0]
    calc
      tj * dg ≤ tmax * dg :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left htmax_pos.le
          ((div_le_one hM1).mpr hjm)) hdg_pos.le
      _ ≤ (r / dg) * dg := mul_le_mul_of_nonneg_right (min_le_right _ _) hdg_pos.le
      _ = r := div_mul_cancel₀ r hdg_pos.ne'
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ hj
    by_contra hne_j
    have hdiff : (p j₁).toFun - (p j₂).toFun =
        ((((j₁ : ℝ) - (j₂ : ℝ)) / ((M : ℝ) - 1)) * tmax) • (g - f₀) := by
      ext x; simp [p]; ring
    have hnorm : l2Norm μ ((p j₁).toFun - (p j₂).toFun) = 0 := by
      have h0 : (p j₁).toFun - (p j₂).toFun = 0 := by rw [hj, sub_self]
      rw [h0, l2Norm_zero]
    rw [hdiff, l2Norm_smul, abs_mul, abs_of_pos htmax_pos, abs_div, abs_of_pos hM1] at hnorm
    have hsub_ne : (j₁ : ℝ) - (j₂ : ℝ) ≠ 0 := by
      intro heq
      apply hne_j; ext
      exact Nat.cast_injective (sub_eq_zero.mp heq)
    have hpos : 0 < (|(j₁ : ℝ) - (j₂ : ℝ)| / ((M : ℝ) - 1)) * tmax * dg :=
      mul_pos (mul_pos (div_pos (abs_pos.mpr hsub_ne) hM1) htmax_pos) hdg_pos
    linarith
  have hp_sep : Metric.IsSeparated (r / c).toNNReal (Set.range p) := by
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne_p
    have hne_j : j₁ ≠ j₂ := fun h ↦ hne_p (congrArg p h)
    have hdiff : (p j₁).toFun - (p j₂).toFun =
        ((((j₁ : ℝ) - (j₂ : ℝ)) / ((M : ℝ) - 1)) * tmax) • (g - f₀) := by
      ext x; simp [p]; ring
    rw [edist_dist, ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, NNReal.coe_mk, Real.coe_toNNReal _ (div_nonneg hr0.le hc0.le)]
    change r / c < l2Norm μ ((p j₁).toFun - (p j₂).toFun)
    rw [hdiff, l2Norm_smul, abs_mul, abs_of_pos htmax_pos, abs_div, abs_of_pos hM1]
    have h1j : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
      have hne_nat : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne_j (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_nat with hlt | hgt
      · have : ((j₁ : ℕ) : ℝ) + 1 ≤ (j₂ : ℕ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((j₂ : ℕ) : ℝ) + 1 ≤ (j₁ : ℕ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hrc : r / c < (r / 2) / ((M : ℝ) - 1) := by
      have : r / c < r / (2 * ((M : ℝ) - 1)) :=
        div_lt_div_of_pos_left hr0 (by positivity) hc
      linarith [show r / (2 * ((M : ℝ) - 1)) = (r / 2) / ((M : ℝ) - 1) by
        field_simp [hM1.ne']]
    calc
      r / c < (r / 2) / ((M : ℝ) - 1) := hrc
      _ < (tmax * dg) / ((M : ℝ) - 1) := div_lt_div_of_pos_right hr2_lt hM1
      _ = (1 / ((M : ℝ) - 1)) * tmax * dg := by ring
      _ ≤ (|(j₁ : ℝ) - (j₂ : ℝ)| / ((M : ℝ) - 1)) * tmax * dg := by
        gcongr
  refine le_iSup₂_of_le f₀ hf₀ ?_
  calc
    (M : ℕ∞) = (Set.univ : Set (Fin M)).encard := by simp
    _ = (p '' Set.univ).encard := hp_inj.injOn.encard_image.symm
    _ = (Set.range p).encard := by simp
    _ ≤ l2PackingNumber μ (r / c) (F ∩ l2ClosedBall μ f₀ r) :=
      Metric.IsSeparated.encard_le_packingNumber
        (by rintro _ ⟨j, rfl⟩; exact hp_mem j) hp_sep

/-- Critical local-entropy radius
$\tau^* := \sup\{\tau > 0 : N \tau^2 \le \log \mathcal{M}_{\mathcal{F}}^{\mathrm{loc}}(\tau, c)\}$.
-/
@[expose] noncomputable def tauStar (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (c : ℝ) : ℝ :=
  sSup {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ F τ c}

lemma tauStar_def (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (c : ℝ) :
    tauStar μ F N c =
      sSup {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ F τ c} := by rfl

theorem bddAbove_tauStar_set {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (hne : F.Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    BddAbove {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ F τ c} := by
  refine ⟨max (c * l2Diam μ F) 1, fun τ hτ ↦ ?_⟩
  by_contra! hgt
  have hcτ : c * l2Diam μ F < τ := (le_max_left _ _).trans_lt hgt
  have h1τ : 1 < τ := (le_max_right _ _).trans_lt hgt
  have hloc : localPackingNumber μ F τ c = 1 :=
    localPackingNumber_eq_one_of_le hα hF hne hτ.1 hc hcτ.le
  have hle : ((N : ℝ) * τ ^ 2 : EReal) ≤ (0 : EReal) := by
    simpa [localMetricEntropy_def, hloc] using hτ.2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) * τ ^ 2 := by positivity
  exact (EReal.coe_le_coe_iff.mp hle).not_gt hpos

theorem tauStar_nonneg (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (c : ℝ) :
    0 ≤ tauStar μ F N c := by
  set S := {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ F τ c}
  rcases S.eq_empty_or_nonempty with hS | ⟨τ, hτ⟩
  · rw [tauStar_def]; change 0 ≤ sSup S; rw [hS, Real.sSup_empty]
  · by_cases hbd : BddAbove S
    · exact le_csSup_of_le hbd hτ hτ.1.le
    · rw [tauStar_def]; change 0 ≤ sSup S; rw [Real.sSup_of_not_bddAbove hbd]

theorem localMetricEntropy_lt_of_gt_tauStar {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (hne : F.Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {c τ : ℝ} (hc : 0 < c) (hτ : tauStar μ F N c < τ) :
    localMetricEntropy μ F τ c < ((N : ℝ) * τ ^ 2 : EReal) := by
  by_contra! hle
  have hτ0 : 0 < τ := lt_of_le_of_lt (tauStar_nonneg μ F N c) hτ
  exact hτ.not_ge (le_csSup (bddAbove_tauStar_set hα hF hne hN hc) ⟨hτ0, hle⟩)

end LocalEntropy

/-! ### 4. Total-Variation Modulus `ξ(ε)`, Condition 1, and Adversarial Corruption Risks -/

section CorruptionAndRisk

variable {B : Type*} [MeasurableSpace B]

/-- Modulus $\xi(\epsilon) := \sup \{ \|f_1 - f_2\|_2^2 : f_1, f_2 \in \mathcal{F},
\mathrm{TV}(P_1, P_2) \le \frac{\epsilon'}{1 - \epsilon'} \}$ with $\epsilon' = \epsilon - 1/N$. -/
@[expose] noncomputable def xiEpsilon (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ) : ℝ :=
  let ε' := ε - 1 / (N : ℝ)
  sSup {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
    probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤ ε' / (1 - ε') ∧
      r = l2Norm μ (f₁ - f₂) ^ 2}

lemma xiEpsilon_def (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ) :
    xiEpsilon μ F N ε =
      sSup {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
        probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤
          (ε - 1 / (N : ℝ)) / (1 - (ε - 1 / (N : ℝ))) ∧
        r = l2Norm μ (f₁ - f₂) ^ 2} := by rfl

theorem bddAbove_xiEpsilon_set {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
      probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤
        (ε - 1 / (N : ℝ)) / (1 - (ε - 1 / (N : ℝ))) ∧
      r = l2Norm μ (f₁ - f₂) ^ 2} := by
  refine ⟨(β - α) ^ 2, ?_⟩
  rintro _ ⟨f₁, hf₁, f₂, hf₂, -, rfl⟩
  exact pow_le_pow_left₀ (l2Norm_nonneg _ _)
    (l2Norm_sub_le_of_mem_ambientDensityClass (hF hf₁) (hF hf₂)) 2

theorem xiEpsilon_nonneg (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ) :
    0 ≤ xiEpsilon μ F N ε := by
  set S := {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
    probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤
      (ε - 1 / (N : ℝ)) / (1 - (ε - 1 / (N : ℝ))) ∧ r = l2Norm μ (f₁ - f₂) ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨r, hr⟩
  · rw [xiEpsilon_def]; change 0 ≤ sSup S; rw [hS, Real.sSup_empty]
  · by_cases hbd : BddAbove S
    · refine le_csSup_of_le hbd hr ?_
      rcases hr with ⟨f₁, -, f₂, -, -, rfl⟩
      exact sq_nonneg _
    · rw [xiEpsilon_def]; change 0 ≤ sSup S; rw [Real.sSup_of_not_bddAbove hbd]

theorem xiEpsilon_le_l2Diam_sq {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    xiEpsilon μ F N ε ≤ l2Diam μ F ^ 2 := by
  set S := {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
    probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤
      (ε - 1 / (N : ℝ)) / (1 - (ε - 1 / (N : ℝ))) ∧ r = l2Norm μ (f₁ - f₂) ^ 2}
  rcases S.eq_empty_or_nonempty with hS | hSne
  · rw [xiEpsilon_def]; change sSup S ≤ l2Diam μ F ^ 2; rw [hS, Real.sSup_empty]
    exact sq_nonneg _
  · refine csSup_le hSne ?_
    rintro _ ⟨f₁, hf₁, f₂, hf₂, -, rfl⟩
    exact pow_le_pow_left₀ (l2Norm_nonneg _ _) (l2Norm_sub_le_l2Diam hF hf₁ hf₂) 2

/-- Condition 1 (`Condition: L_2 and TV`, `main.tex:128-134`): whenever `k / N ≤ ε` (`k > 7`),
`c₀ * ε ≤ ξ(ε)`. -/
@[expose] def IsConditionOptimal (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε c₀ k : ℝ) : Prop :=
  7 < k ∧ 0 < c₀ ∧ (k / (N : ℝ) ≤ ε → c₀ * ε ≤ xiEpsilon μ F N ε)

lemma isConditionOptimal_iff (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε c₀ k : ℝ) :
    IsConditionOptimal μ F N ε c₀ k ↔
      7 < k ∧ 0 < c₀ ∧ (k / (N : ℝ) ≤ ε → c₀ * ε ≤ xiEpsilon μ F N ε) := Iff.rfl

/-- Deterministic measurable `ε`-corruption mechanism modifying at most `⌊ε * N⌋` coordinates. -/
@[expose] def IsDetCorrupt (N : ℕ) (ε : ℝ) (c : (Fin N → B) → (Fin N → B)) : Prop :=
  Measurable c ∧ ∀ x : Fin N → B, {i : Fin N | c x i ≠ x i}.ncard ≤ Nat.floor (ε * N)

lemma isDetCorrupt_iff (N : ℕ) (ε : ℝ) (c : (Fin N → B) → (Fin N → B)) :
    IsDetCorrupt N ε c ↔
      Measurable c ∧ ∀ x : Fin N → B, {i : Fin N | c x i ≠ x i}.ncard ≤ Nat.floor (ε * N) :=
  Iff.rfl

/-- Randomized Markov-kernel `ε`-corruption mechanism changing at most `⌊ε * N⌋` coordinates
almost surely. -/
@[expose] def IsRandCorrupt (N : ℕ) (ε : ℝ) (κ : Kernel (Fin N → B) (Fin N → B)) : Prop :=
  IsMarkovKernel κ ∧
    ∀ x : Fin N → B, (κ x) {y : Fin N → B | Nat.floor (ε * N) < {i : Fin N | y i ≠ x i}.ncard} = 0

lemma isRandCorrupt_iff (N : ℕ) (ε : ℝ) (κ : Kernel (Fin N → B) (Fin N → B)) :
    IsRandCorrupt N ε κ ↔
      IsMarkovKernel κ ∧
        ∀ x : Fin N → B,
          (κ x) {y : Fin N → B | Nat.floor (ε * N) < {i : Fin N | y i ≠ x i}.ncard} = 0 :=
  Iff.rfl

/-- Every deterministic corruption map lifts to a randomized corruption kernel. -/
theorem isRandCorrupt_deterministic [MeasurableSingletonClass B] {N : ℕ} {ε : ℝ}
    {c : (Fin N → B) → (Fin N → B)} (hc : IsDetCorrupt N ε c) :
    IsRandCorrupt N ε (Kernel.deterministic c hc.1) := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  rw [Kernel.deterministic_apply, Measure.dirac_apply (c x)]
  simp [Nat.not_lt.mpr (hc.2 x)]

/-- `N`-fold i.i.d. product measure generated by density `f`. -/
@[expose] noncomputable def iidDensityProduct (μ : Measure B) (f : B → ℝ) (N : ℕ) :
    Measure (Fin N → B) :=
  Measure.pi fun _ : Fin N ↦ densityMeasure μ f

lemma iidDensityProduct_def (μ : Measure B) (f : B → ℝ) (N : ℕ) :
    iidDensityProduct μ f N = Measure.pi fun _ : Fin N ↦ densityMeasure μ f := by rfl

theorem isProbabilityMeasure_iidDensityProduct {μ : Measure B}
    {α β : ℝ} (hα : 0 ≤ α) {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β) (N : ℕ) :
    IsProbabilityMeasure (iidDensityProduct μ f N) := by
  have := isProbabilityMeasure_densityMeasure hα hf
  unfold iidDensityProduct
  infer_instance

/-- Squared $L_2(\mu)$ loss `ENNReal.ofReal (dist y u ^ 2)` on `L2Member μ`. -/
@[expose] noncomputable def l2SqLoss (μ : Measure B) (f : L2Member μ) (y : L2Member μ) : ℝ≥0∞ :=
  ENNReal.ofReal (dist y f ^ 2)

lemma l2SqLoss_def (μ : Measure B) (f y : L2Member μ) :
    l2SqLoss μ f y = ENNReal.ofReal (dist y f ^ 2) := by rfl

theorem measurable_l2SqLoss (μ : Measure B) (f : L2Member μ) : Measurable (l2SqLoss μ f) :=
  (((continuous_id.dist continuous_const).pow 2).measurable).ennreal_ofReal

/-- Expected squared $L_2(\mu)$ risk of a Markov-kernel estimator `κ_est` under a Markov-kernel
corruption `κ_c` when the uncorrupted sample is `iidDensityProduct μ f N`. -/
noncomputable def corruptedKernelRisk (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ)
    (κ_est : Kernel (Fin N → B) (L2Member μ)) (κ_c : Kernel (Fin N → B) (Fin N → B))
    (f : F) : ℝ≥0∞ :=
  ∫⁻ y : L2Member μ,
    l2SqLoss μ (toL2Member μ f.1 (memLp_two_of_mem_ambientDensityClass hα (hF f.2))) y
    ∂((κ_est ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f.1 N)

lemma corruptedKernelRisk_def (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ)
    (κ_est : Kernel (Fin N → B) (L2Member μ)) (κ_c : Kernel (Fin N → B) (Fin N → B))
    (f : F) :
    corruptedKernelRisk μ hα F hF N κ_est κ_c f =
      ∫⁻ y : L2Member μ,
        l2SqLoss μ (toL2Member μ f.1 (memLp_two_of_mem_ambientDensityClass hα (hF f.2))) y
        ∂((κ_est ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f.1 N) := by rfl

/-- Robust minimax risk over Markov-kernel estimators and deterministic `ε`-corruptions. -/
noncomputable def robustMinimaxRiskDet (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (κ_est : Kernel (Fin N → B) (L2Member μ)) (_ : IsMarkovKernel κ_est),
    ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
      corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) f

lemma robustMinimaxRiskDet_def (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskDet μ hα F hF N ε =
      ⨅ (κ_est : Kernel (Fin N → B) (L2Member μ)) (_ : IsMarkovKernel κ_est),
        ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
          corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) f := by rfl

/-- Robust minimax risk over Markov-kernel estimators and randomized `ε`-corruptions. -/
noncomputable def robustMinimaxRiskRand (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (κ_est : Kernel (Fin N → B) (L2Member μ)) (_ : IsMarkovKernel κ_est),
    ⨆ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)) (_ : IsRandCorrupt N ε κ_c),
      corruptedKernelRisk μ hα F hF N κ_est κ_c f

lemma robustMinimaxRiskRand_def (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskRand μ hα F hF N ε =
      ⨅ (κ_est : Kernel (Fin N → B) (L2Member μ)) (_ : IsMarkovKernel κ_est),
        ⨆ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)) (_ : IsRandCorrupt N ε κ_c),
          corruptedKernelRisk μ hα F hF N κ_est κ_c f := by rfl

/-- Uncorrupted minimax risk over Markov-kernel estimators (`ε = 0`). -/
noncomputable def uncorruptedMinimaxRisk (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) :
    ℝ≥0∞ :=
  ⨅ (κ_est : Kernel (Fin N → B) (L2Member μ)) (_ : IsMarkovKernel κ_est),
    ⨆ (f : F),
      corruptedKernelRisk μ hα F hF N κ_est Kernel.id f

lemma uncorruptedMinimaxRisk_def (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) :
    uncorruptedMinimaxRisk μ hα F hF N =
      ⨅ (κ_est : Kernel (Fin N → B) (L2Member μ)) (_ : IsMarkovKernel κ_est),
        ⨆ (f : F),
          corruptedKernelRisk μ hα F hF N κ_est Kernel.id f := by rfl

theorem uncorruptedMinimaxRisk_le_robustMinimaxRiskDet (μ : Measure B) [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β)
    (N : ℕ) (ε : ℝ) :
    uncorruptedMinimaxRisk μ hα F hF N ≤ robustMinimaxRiskDet μ hα F hF N ε := by
  refine iInf₂_mono fun κ_est _ ↦ iSup_le fun f ↦ ?_
  have hid : IsDetCorrupt N ε (id : (Fin N → B) → (Fin N → B)) :=
    ⟨measurable_id, fun x ↦ by simp⟩
  have hle : corruptedKernelRisk μ hα F hF N κ_est Kernel.id f ≤
      ⨆ (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
        corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) f := by
    refine le_iSup₂_of_le (id : (Fin N → B) → (Fin N → B)) hid ?_
    rw [← Kernel.id]
  exact hle.trans (le_iSup (fun g : F ↦ ⨆ (c : (Fin N → B) → (Fin N → B))
    (hc : IsDetCorrupt N ε c),
    corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) g) f)

theorem robustMinimaxRiskDet_le_robustMinimaxRiskRand (μ : Measure B) [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β : ℝ} (hα : 0 ≤ α) (F : Set (B → ℝ))
    (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskDet μ hα F hF N ε ≤ robustMinimaxRiskRand μ hα F hF N ε := by
  refine iInf₂_mono fun κ_est _ ↦ iSup_le fun f ↦ iSup₂_le fun c hc ↦ ?_
  exact le_iSup_of_le f (le_iSup₂_of_le (Kernel.deterministic c hc.1)
    (isRandCorrupt_deterministic hc) le_rfl)

end CorruptionAndRisk

/-! ### 5. Concrete `[0, 1]` Probability Measure and Condition 1 Example (`main.tex:140-154`) -/

section ConcreteWitness

/-- Probability measure on `Set.Icc (0 : ℝ) 1` induced by Lebesgue measure on `ℝ`. -/
@[expose] noncomputable def unitIntervalProbMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume.restrict (Set.Icc 0 1))

instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalProbMeasure := by
  refine ⟨?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [unitIntervalProbMeasure, hemb.comap_apply, Set.image_univ, Subtype.range_coe,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Remark `main.tex:140-154`: monotone density `g_ε` on `[0, 1]` equal to `1/2` on `[0, ε/2)`,
`1` on `[ε/2, 1 - ε/2]`, and `3/2` on `(1 - ε/2, 1]`. -/
@[expose] noncomputable def piecewiseOptimalDensity (ε : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if (x : ℝ) < ε / 2 then (1 / 2 : ℝ)
  else if (x : ℝ) ≤ 1 - ε / 2 then 1
  else (3 / 2 : ℝ)

lemma piecewiseOptimalDensity_def (ε : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    piecewiseOptimalDensity ε x =
      if (x : ℝ) < ε / 2 then (1 / 2 : ℝ)
      else if (x : ℝ) ≤ 1 - ε / 2 then 1
      else (3 / 2 : ℝ) := by rfl

/-- Integration against `unitIntervalProbMeasure` reduces to the Lebesgue set integral over
`Set.Icc (0 : ℝ) 1`. -/
theorem integral_unitIntervalProbMeasure {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ x, φ (x : ℝ) ∂unitIntervalProbMeasure) = ∫ y in Set.Icc (0 : ℝ) 1, φ y := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : unitIntervalProbMeasure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) =
      volume.restrict (Set.Icc 0 1) := by
    rw [unitIntervalProbMeasure, map_comap_subtype_coe measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  rw [← hmap, integral_map hemb.measurable.aemeasurable hφ.aestronglyMeasurable]

theorem piecewiseOptimalDensity_mem_ambient {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    piecewiseOptimalDensity ε ∈ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) := by
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_const (Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
        measurable_const measurable_const)
  · simp only [piecewiseOptimalDensity_def]
    split_ifs <;> norm_num
  · let φ : ℝ → ℝ := fun y ↦
      if y < ε / 2 then (1 / 2 : ℝ) else if y ≤ 1 - ε / 2 then 1 else (3 / 2 : ℝ)
    have hφmeas : Measurable φ :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const)
    have hcomap : (∫ x, piecewiseOptimalDensity ε x ∂unitIntervalProbMeasure) =
        ∫ y in Set.Icc (0 : ℝ) 1, φ y :=
      integral_unitIntervalProbMeasure hφmeas
    rw [hcomap, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hintφ : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦
      (intervalIntegrable_const (c := (3 / 2 : ℝ))).mono_fun' hφmeas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by dsimp [φ]; split_ifs <;> norm_num)
    have hsplit : intervalIntegral φ 0 1 volume =
        intervalIntegral φ 0 (ε / 2) volume +
          intervalIntegral φ (ε / 2) (1 - ε / 2) volume +
          intervalIntegral φ (1 - ε / 2) 1 volume := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hintφ 0 (ε / 2)).trans (hintφ (ε / 2) (1 - ε / 2))) (hintφ (1 - ε / 2) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hintφ 0 (ε / 2))
          (hintφ (ε / 2) (1 - ε / 2))]
    have hI1 : intervalIntegral φ 0 (ε / 2) volume = (ε / 2) * (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have heq : Set.EqOn φ (fun _ ↦ (1 / 2 : ℝ)) (Set.Ioo 0 (ε / 2)) := fun y hy ↦ by
        dsimp [φ]; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    have hI2 : intervalIntegral φ (ε / 2) (1 - ε / 2) volume = (1 - ε) * 1 := by
      have hsub : ε / 2 ≤ 1 - ε / 2 := by linarith
      rw [intervalIntegral.integral_of_le hsub, integral_Ioc_eq_integral_Ioo]
      have heq : Set.EqOn φ (fun _ ↦ (1 : ℝ)) (Set.Ioo (ε / 2) (1 - ε / 2)) := fun y hy ↦ by
        dsimp [φ]; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le hsub]
      ring
    have hI3 : intervalIntegral φ (1 - ε / 2) 1 volume = (ε / 2) * (3 / 2 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have heq : Set.EqOn φ (fun _ ↦ (3 / 2 : ℝ)) (Set.Ioo (1 - ε / 2) 1) := fun y hy ↦ by
        dsimp [φ]; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    rw [hsplit, hI1, hI2, hI3]; ring

/-- Concrete non-vacuity and Remark `main.tex:140-154` witness: on `[0, 1]`, the monotone class
`F := {f | f ∈ ambientDensityClass unitIntervalProbMeasure (1/2) (3/2) ∧ Monotone f}` is
convex (hence star-shaped around `1`) and satisfies `IsConditionOptimal` with `c₀ = 1/4`. -/
theorem isConditionOptimal_piecewiseOptimal {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hεk : (8 : ℝ) / N ≤ ε) (hε : ε ≤ 1 / 3) :
    let F : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
      {f | f ∈ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧ Monotone f}
    StarConvex ℝ (fun _ ↦ 1) F ∧
      F ⊆ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧
      IsConditionOptimal unitIntervalProbMeasure F N ε (1 / 4) 8 := by
  intro F
  have hNpos : (0 : ℝ) < N := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεk
  have h1mem : (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) ∈ F := by
    refine ⟨⟨measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩, monotone_const⟩
    simp [probReal_univ]
  have hconv : Convex ℝ F := by
    intro f hf g hg a b ha hb hab
    refine ⟨⟨(hf.1.1.const_mul a).add (hg.1.1.const_mul b), fun x ↦ ?_, ?_⟩, ?_⟩
    · have hfx := hf.1.2.1 x; have hgx := hg.1.2.1 x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hfi := integrable_of_integral_eq_one hf.1.2.2
      have hgi := integrable_of_integral_eq_one hg.1.2.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hfi.const_mul a) (hgi.const_mul b),
        integral_const_mul, integral_const_mul, hf.1.2.2, hg.1.2.2]
      linarith
    · intro x y hxy
      exact add_le_add (mul_le_mul_of_nonneg_left (hf.2 hxy) ha)
        (mul_le_mul_of_nonneg_left (hg.2 hxy) hb)
  have hgmem : piecewiseOptimalDensity ε ∈ F := by
    refine ⟨piecewiseOptimalDensity_mem_ambient hε0.le (by linarith), fun x y hxy ↦ ?_⟩
    change (x : ℝ) ≤ (y : ℝ) at hxy
    simp only [piecewiseOptimalDensity_def]
    split_ifs <;> linarith
  refine ⟨hconv.starConvex h1mem, fun _ hf ↦ hf.1, by norm_num, by norm_num, fun _ ↦ ?_⟩
  let ε' := ε - 1 / (N : ℝ)
  let δ := ε
  have hNinv_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hNinv_le : 1 / (N : ℝ) ≤ ε / 8 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 8)]
    have h1 : (8 : ℝ) ≤ ε * N := (div_le_iff₀ hNpos).mp hεk
    linarith
  have hε'_pos : (7 / 8 : ℝ) * ε ≤ ε' := by dsimp [ε']; linarith
  have hε'_lt : ε' < 1 := by dsimp [ε']; linarith
  let g := piecewiseOptimalDensity δ
  have hδ0 : 0 < δ := hε0
  have hδ1 : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have hg_mem' : g ∈ F := hgmem
  have htv : probTvDist (densityMeasure unitIntervalProbMeasure (fun _ ↦ 1))
      (densityMeasure unitIntervalProbMeasure g) ≤ ε' / (1 - ε') := by
    rw [probTvDist_densityMeasure_eq h1mem.1.1 hg_mem'.1.1 (fun _ ↦ by norm_num)
      (fun x ↦ by linarith [(hg_mem'.1.2.1 x).1]) (integrable_of_integral_eq_one h1mem.1.2.2)
      (integrable_of_integral_eq_one hg_mem'.1.2.2)]
    let ψ : ℝ → ℝ := fun y ↦
      |1 - (if y < δ / 2 then (1 / 2 : ℝ) else if y ≤ 1 - δ / 2 then 1 else (3 / 2 : ℝ))|
    have hψmeas : Measurable ψ :=
      continuous_abs.measurable.comp
        (measurable_const.sub (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const (Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const)))
    have hint_eq : (∫ x, |(1 : ℝ) - g x| ∂unitIntervalProbMeasure) =
        ∫ y in Set.Icc (0 : ℝ) 1, ψ y :=
      integral_unitIntervalProbMeasure hψmeas
    have hint_le : ∫ y in Set.Icc (0 : ℝ) 1, ψ y ≤ δ / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hintg : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b ↦
        (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hψmeas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by dsimp [ψ]; split_ifs <;> norm_num)
      have h1 : intervalIntegral ψ 0 1 volume =
          intervalIntegral ψ 0 (δ / 2) volume + intervalIntegral ψ (δ / 2) (1 - δ / 2) volume +
            intervalIntegral ψ (1 - δ / 2) 1 volume := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hintg 0 (δ / 2)).trans (hintg (δ / 2) (1 - δ / 2))) (hintg (1 - δ / 2) 1),
          ← intervalIntegral.integral_add_adjacent_intervals (hintg 0 (δ / 2))
            (hintg (δ / 2) (1 - δ / 2))]
      have ha : intervalIntegral ψ 0 (δ / 2) volume = (δ / 2) * (1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        have heq : Set.EqOn ψ (fun _ ↦ (1 / 2 : ℝ)) (Set.Ioo 0 (δ / 2)) := fun y hy ↦ by
          dsimp [ψ]; split_ifs <;> first | (norm_num; done) | linarith [hy.1, hy.2]
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (by linarith)]
        ring
      have hb : intervalIntegral ψ (δ / 2) (1 - δ / 2) volume = 0 := by
        have hsub : δ / 2 ≤ 1 - δ / 2 := by dsimp [δ]; linarith
        rw [intervalIntegral.integral_of_le hsub, integral_Ioc_eq_integral_Ioo]
        have heq : Set.EqOn ψ (fun _ ↦ (0 : ℝ)) (Set.Ioo (δ / 2) (1 - δ / 2)) := fun y hy ↦ by
          dsimp [ψ]; split_ifs <;> first | (norm_num; done) | linarith [hy.1, hy.2]
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, mul_zero]
      have hc : intervalIntegral ψ (1 - δ / 2) 1 volume = (δ / 2) * (1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        have heq : Set.EqOn ψ (fun _ ↦ (1 / 2 : ℝ)) (Set.Ioo (1 - δ / 2) 1) := fun y hy ↦ by
          dsimp [ψ]; split_ifs <;> first | (norm_num; done) | linarith [hy.1, hy.2]
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rw [h1, ha, hb, hc]; linarith
    rw [hint_eq]
    have hδ_le : (1 / 2 : ℝ) * (δ / 2) ≤ ε' / (1 - ε') := by
      have h1ε' : 0 < 1 - ε' := sub_pos.mpr hε'_lt
      rw [le_div_iff₀ h1ε']
      have : (1 / 2 : ℝ) * (δ / 2) * (1 - ε') ≤ (1 / 2 : ℝ) * (δ / 2) := by
        nlinarith [hδ0, hε'_pos]
      dsimp [δ] at this ⊢
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hint_le (by norm_num)) hδ_le
  have hl2 : (1 / 4 : ℝ) * ε ≤ l2Norm unitIntervalProbMeasure ((fun _ ↦ 1) - g) ^ 2 := by
    rw [l2Norm_sq]
    simp only [Pi.sub_apply]
    let ψ₂ : ℝ → ℝ := fun y ↦
      (1 - (if y < δ / 2 then (1 / 2 : ℝ) else if y ≤ 1 - δ / 2 then 1 else (3 / 2 : ℝ))) ^ 2
    have hψ₂meas : Measurable ψ₂ :=
      (measurable_const.sub (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const))).pow_const 2
    have hint_eq : (∫ x, (1 - g x) ^ 2 ∂unitIntervalProbMeasure) =
        ∫ y in Set.Icc (0 : ℝ) 1, ψ₂ y :=
      integral_unitIntervalProbMeasure hψ₂meas
    rw [hint_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hintg : ∀ a b : ℝ, IntervalIntegrable ψ₂ volume a b := fun a b ↦
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hψ₂meas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by dsimp [ψ₂]; split_ifs <;> norm_num)
    have h1 : intervalIntegral ψ₂ 0 1 volume =
        intervalIntegral ψ₂ 0 (δ / 2) volume + intervalIntegral ψ₂ (δ / 2) (1 - δ / 2) volume +
          intervalIntegral ψ₂ (1 - δ / 2) 1 volume := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hintg 0 (δ / 2)).trans (hintg (δ / 2) (1 - δ / 2))) (hintg (1 - δ / 2) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hintg 0 (δ / 2))
          (hintg (δ / 2) (1 - δ / 2))]
    have ha : intervalIntegral ψ₂ 0 (δ / 2) volume = (δ / 2) * (1 / 4 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have heq : Set.EqOn ψ₂ (fun _ ↦ (1 / 4 : ℝ)) (Set.Ioo 0 (δ / 2)) := fun y hy ↦ by
        dsimp [ψ₂]; split_ifs <;> first | (norm_num; done) | linarith [hy.1, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    have hb : intervalIntegral ψ₂ (δ / 2) (1 - δ / 2) volume = 0 := by
      have hsub : δ / 2 ≤ 1 - δ / 2 := by dsimp [δ]; linarith
      rw [intervalIntegral.integral_of_le hsub, integral_Ioc_eq_integral_Ioo]
      have heq : Set.EqOn ψ₂ (fun _ ↦ (0 : ℝ)) (Set.Ioo (δ / 2) (1 - δ / 2)) := fun y hy ↦ by
        dsimp [ψ₂]; split_ifs <;> first | (norm_num; done) | linarith [hy.1, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, mul_zero]
    have hc : intervalIntegral ψ₂ (1 - δ / 2) 1 volume = (δ / 2) * (1 / 4 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have heq : Set.EqOn ψ₂ (fun _ ↦ (1 / 4 : ℝ)) (Set.Ioo (1 - δ / 2) 1) := fun y hy ↦ by
        dsimp [ψ₂]; split_ifs <;> first | (norm_num; done) | linarith [hy.1, hy.2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    rw [h1, ha, hb, hc]
    dsimp [δ]; linarith
  calc
    (1 / 4 : ℝ) * ε ≤ l2Norm unitIntervalProbMeasure ((fun _ ↦ 1) - g) ^ 2 := hl2
    _ ≤ xiEpsilon unitIntervalProbMeasure F N ε :=
      le_csSup (bddAbove_xiEpsilon_set (F := F) (fun _ hf ↦ hf.1) N ε)
        ⟨fun _ ↦ 1, h1mem, g, hg_mem', htv, rfl⟩

end ConcreteWitness

end Papers.arxiv_2501_10025
