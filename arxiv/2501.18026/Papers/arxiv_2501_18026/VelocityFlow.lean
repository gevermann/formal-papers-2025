module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.SpatialDomain
public import Papers.arxiv_2501_18026.BoundedWeakLimits
public import PaperLib.MeasureTheory.Measure.BoundedLipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.PeriodicCube
import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spatial Domains and Characteristic Velocity Flows

Formalizes the unified spatial domain $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$ with its
canonical Borel--Lebesgue measure $\lambda$, admissible bounded Lipschitz time-dependent velocity
fields satisfying `(V1)`--`(V3)`, and the global two-parameter characteristic ODE flow
$\Phi^v_{s, t} : \Omega \to \Omega$ together with its semigroup, Lipschitz, and displacement
estimates under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ## Section 1: Unified Spatial Domain $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$ -/

/-- Tag selecting either Euclidean space $\mathbb{R}^d$ or the flat torus
$\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$. -/
inductive DomainKind : Type
  | euclidean
  | torus
  deriving DecidableEq

/-- Unified spatial domain $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$. -/
@[expose] def DomainType (d : ℕ) : DomainKind → Type
  | .euclidean => EuclideanDomain d
  | .torus => FlatTorus d

/-- Borel measurable space on `FlatTorus d`. -/
instance instMeasurableSpaceFlatTorus (d : ℕ) : MeasurableSpace (FlatTorus d) :=
  borel (FlatTorus d)

/-- `FlatTorus d` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceFlatTorus (d : ℕ) : BorelSpace (FlatTorus d) := ⟨rfl⟩

/-- `FlatTorus d` is complete (being compact). -/
instance instCompleteSpaceFlatTorus (d : ℕ) : CompleteSpace (FlatTorus d) :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- Normed additive commutative group structure on `DomainType d k`. -/
instance instNormedAddCommGroupDomainType (d : ℕ) :
    (k : DomainKind) → NormedAddCommGroup (DomainType d k)
  | .euclidean => inferInstanceAs (NormedAddCommGroup (EuclideanDomain d))
  | .torus => inferInstanceAs (NormedAddCommGroup (FlatTorus d))

/-- Canonical Borel measurable space on `DomainType d k`. -/
instance instMeasurableSpaceDomainType (d : ℕ) :
    (k : DomainKind) → MeasurableSpace (DomainType d k)
  | .euclidean => inferInstanceAs (MeasurableSpace (EuclideanDomain d))
  | .torus => inferInstanceAs (MeasurableSpace (FlatTorus d))

/-- `DomainType d k` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceDomainType (d : ℕ) :
    (k : DomainKind) → BorelSpace (DomainType d k)
  | .euclidean => inferInstanceAs (BorelSpace (EuclideanDomain d))
  | .torus => inferInstanceAs (BorelSpace (FlatTorus d))

/-- `DomainType d k` has second-countable topology. -/
instance instSecondCountableTopologyDomainType (d : ℕ) :
    (k : DomainKind) → SecondCountableTopology (DomainType d k)
  | .euclidean => inferInstanceAs (SecondCountableTopology (EuclideanDomain d))
  | .torus => inferInstanceAs (SecondCountableTopology (FlatTorus d))

/-- `DomainType d k` is a Polish space. -/
instance instPolishSpaceDomainType (d : ℕ) :
    (k : DomainKind) → PolishSpace (DomainType d k)
  | .euclidean => inferInstanceAs (PolishSpace (EuclideanDomain d))
  | .torus => inferInstanceAs (PolishSpace (FlatTorus d))

/-- `DomainType d k` is a complete metric space. -/
instance instCompleteSpaceDomainType (d : ℕ) :
    (k : DomainKind) → CompleteSpace (DomainType d k)
  | .euclidean => inferInstanceAs (CompleteSpace (EuclideanDomain d))
  | .torus => inferInstanceAs (CompleteSpace (FlatTorus d))

/-- Canonical covering projection $\mathbb{R}^d \to \Omega$. -/
@[expose] def domainMk (d : ℕ) : (k : DomainKind) → EuclideanDomain d → DomainType d k
  | .euclidean => id
  | .torus => FlatTorus.mk

/-- Unapplied definitional equality for `domainMk`. -/
theorem domainMk_def (d : ℕ) (k : DomainKind) :
    domainMk d k = match k with | .euclidean => id | .torus => FlatTorus.mk := rfl

@[simp, grind =]
theorem domainMk_euclidean {d : ℕ} (x : EuclideanDomain d) : domainMk d .euclidean x = x := rfl

@[simp, grind =]
theorem domainMk_torus {d : ℕ} (x : EuclideanDomain d) :
    domainMk d .torus x = FlatTorus.mk x := rfl

/-- `domainMk d k` preserves zero. -/
theorem domainMk_zero (d : ℕ) (k : DomainKind) : domainMk d k 0 = 0 := by
  cases k; exacts [rfl, map_zero (@FlatTorus.mk d)]

/-- `domainMk d k` preserves addition. -/
theorem domainMk_add {d : ℕ} (k : DomainKind) (x y : EuclideanDomain d) :
    domainMk d k (x + y) = domainMk d k x + domainMk d k y := by
  cases k; exacts [rfl, map_add (@FlatTorus.mk d) x y]

/-- `domainMk d k` preserves subtraction. -/
theorem domainMk_sub {d : ℕ} (k : DomainKind) (x y : EuclideanDomain d) :
    domainMk d k (x - y) = domainMk d k x - domainMk d k y := by
  cases k; exacts [rfl, map_sub (@FlatTorus.mk d) x y]

/-- `domainMk d k` is $1$-Lipschitz. -/
theorem lipschitzWith_one_domainMk (d : ℕ) (k : DomainKind) :
    LipschitzWith 1 (domainMk d k) := by
  cases k; exacts [LipschitzWith.id, lipschitzWith_one_flatTorusMk d]

/-- `domainMk d k` is continuous. -/
theorem continuous_domainMk (d : ℕ) (k : DomainKind) : Continuous (domainMk d k) :=
  (lipschitzWith_one_domainMk d k).continuous

/-- `domainMk d k` is Borel measurable. -/
theorem measurable_domainMk (d : ℕ) (k : DomainKind) : Measurable (domainMk d k) :=
  (continuous_domainMk d k).measurable

/-- `domainMk d k` is surjective. -/
theorem domainMk_surjective (d : ℕ) (k : DomainKind) : Function.Surjective (domainMk d k) := by
  cases k; exacts [Function.surjective_id, FlatTorus.mk_surjective d]

/-- Half-open unit cube $[0, 1)^d \subset \mathbb{R}^d$ serving as fundamental domain for
$\mathbb{T}^d$. -/
@[expose] def torusUnitCube (d : ℕ) : Set (EuclideanDomain d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1)

/-- Definitional unfolding of `torusUnitCube`. -/
theorem torusUnitCube_def (d : ℕ) :
    torusUnitCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1) :=
  rfl

private theorem torusUnitCube_eq_unitCubeIco (d : ℕ) :
    torusUnitCube d = MeasureTheory.unitCubeIco d := by
  ext x; simp [torusUnitCube_def, MeasureTheory.mem_unitCubeIco_iff]

/-- `torusUnitCube d` is Borel measurable. -/
theorem measurableSet_torusUnitCube (d : ℕ) : MeasurableSet (torusUnitCube d) :=
  torusUnitCube_eq_unitCubeIco d ▸ MeasureTheory.measurableSet_unitCubeIco d

/-- `torusUnitCube d` has Lebesgue volume $1$. -/
@[simp]
theorem volume_torusUnitCube (d : ℕ) :
    (volume : Measure (EuclideanDomain d)) (torusUnitCube d) = 1 :=
  torusUnitCube_eq_unitCubeIco d ▸ MeasureTheory.volume_unitCubeIco d

private theorem integerLattice_eq_zLattice (d : ℕ) :
    integerLattice d = MeasureTheory.zLattice d := by
  ext x; rw [mem_integerLattice_iff, MeasureTheory.mem_zLattice_iff]
  exact ⟨fun hx ↦ let ⟨k, hk⟩ := Classical.axiomOfChoice hx; ⟨k, by ext i; exact (hk i).symm⟩,
    fun ⟨k, hk⟩ i ↦ ⟨k i, by rw [← hk]; rfl⟩⟩

private theorem isAddFundamentalDomain_torusUnitCube (d : ℕ) :
    IsAddFundamentalDomain (MeasureTheory.zLattice d) (torusUnitCube d) volume := by
  rw [torusUnitCube_eq_unitCubeIco]; exact MeasureTheory.isAddFundamentalDomain_unitCubeIco d

private theorem injOn_flatTorusMk_torusUnitCube (d : ℕ) :
    Set.InjOn (@FlatTorus.mk d) (torusUnitCube d) := by
  intro x hx y hy hxy
  rw [torusUnitCube_eq_unitCubeIco, MeasureTheory.mem_unitCubeIco_iff] at hx hy
  rw [FlatTorus.mk_eq_mk_iff] at hxy
  ext i; rcases hxy i with ⟨k, hk⟩; rw [PiLp.sub_apply] at hk
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [(hx i).1, (hy i).2] : (-1 : ℝ) < k)
    have h2 : k < 1 := by exact_mod_cast (by linarith [(hx i).2, (hy i).1] : (k : ℝ) < 1)
    omega
  simp only [hk0, Int.cast_zero, sub_eq_zero] at hk; exact hk

/-- Canonical Borel-measurable right-inverse section `DomainType d k → EuclideanDomain d` of
`domainMk d k`, mapping $\mathbb{T}^d$ onto $[0, 1)^d$. -/
@[expose] def domainLift (d : ℕ) : (k : DomainKind) → DomainType d k → EuclideanDomain d
  | .euclidean => id
  | .torus => fun y ↦ Quotient.liftOn y
      (fun x : EuclideanDomain d ↦ WithLp.toLp 2 fun i ↦ Int.fract (x.ofLp i))
      fun (x₁ x₂ : EuclideanDomain d) h ↦ by
        have hxy := FlatTorus.mk_eq_mk_iff.mp
          (by simpa [FlatTorus.mk_def, QuotientAddGroup.mk'_apply] using Quotient.sound h)
        ext i; rcases hxy i with ⟨k, hk⟩; rw [PiLp.sub_apply] at hk
        simp [show x₁.ofLp i = x₂.ofLp i + (k : ℝ) by linarith, Int.fract_add_intCast]

@[simp, grind =]
theorem domainLift_euclidean {d : ℕ} (y : EuclideanDomain d) :
    domainLift d .euclidean y = y := rfl

/-- `domainLift` is a right inverse to `domainMk`. -/
theorem domainMk_domainLift {d : ℕ} (k : DomainKind) (y : DomainType d k) :
    domainMk d k (domainLift d k y) = y := by
  cases k with
  | euclidean => rfl
  | torus =>
    rcases FlatTorus.mk_surjective d y with ⟨x, rfl⟩
    change FlatTorus.mk (WithLp.toLp 2 fun i ↦ Int.fract (x.ofLp i)) = FlatTorus.mk x
    rw [FlatTorus.mk_eq_mk_iff]; refine fun i ↦ ⟨-⌊x.ofLp i⌋, ?_⟩
    simp only [PiLp.sub_apply, Int.cast_neg]; linarith [Int.fract_add_floor (x.ofLp i)]

/-- On the torus, `domainLift` lands in `[0, 1)^d`. -/
theorem domainLift_mem_torusUnitCube {d : ℕ} (y : FlatTorus d) :
    domainLift d .torus y ∈ torusUnitCube d := by
  rcases FlatTorus.mk_surjective d y with ⟨x, rfl⟩
  rw [torusUnitCube_eq_unitCubeIco, MeasureTheory.mem_unitCubeIco_iff]
  exact fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- On `[0, 1)^d`, `domainLift` is a left inverse to `FlatTorus.mk`. -/
theorem domainLift_domainMk_torus_of_mem {d : ℕ} {x : EuclideanDomain d}
    (hx : x ∈ torusUnitCube d) : domainLift d .torus (FlatTorus.mk x) = x :=
  injOn_flatTorusMk_torusUnitCube d (domainLift_mem_torusUnitCube _) hx
    (domainMk_domainLift .torus (FlatTorus.mk x))

/-- Difference between the canonical torus lift and any Euclidean preimage lies in `ℤ^d`. -/
theorem domainLift_sub_mem_integerLattice {d : ℕ} (x : EuclideanDomain d) :
    domainLift d .torus (FlatTorus.mk x) - x ∈ integerLattice d :=
  FlatTorus.mk_eq_mk_iff.mp (domainMk_domainLift .torus (FlatTorus.mk x))

/-- `domainLift d k` is Borel measurable. -/
theorem measurable_domainLift (d : ℕ) (k : DomainKind) : Measurable (domainLift d k) := by
  cases k with
  | euclidean => exact measurable_id
  | torus =>
    have hemb : MeasurableEmbedding ((torusUnitCube d).domRestrict (@FlatTorus.mk d)) :=
      (lipschitzWith_one_flatTorusMk d).continuous.continuousOn.measurableEmbedding
        (measurableSet_torusUnitCube d) (injOn_flatTorusMk_torusUnitCube d)
    intro A hA
    have hpre : domainLift d .torus ⁻¹' A =
        ((torusUnitCube d).domRestrict (@FlatTorus.mk d)) ''
          (Subtype.val ⁻¹' (A ∩ torusUnitCube d)) := by
      ext y; refine ⟨fun hy ↦ ⟨⟨_, domainLift_mem_torusUnitCube y⟩,
        ⟨hy, domainLift_mem_torusUnitCube y⟩, domainMk_domainLift .torus y⟩,
        fun ⟨⟨x, hx⟩, ⟨hxA, _⟩, hxy⟩ ↦ ?_⟩
      change FlatTorus.mk x = y at hxy; rw [← hxy]
      change domainLift d .torus (FlatTorus.mk x) ∈ A
      rwa [domainLift_domainMk_torus_of_mem hx]
    rw [hpre]; exact hemb.measurableSet_image.mpr
      ((hA.inter (measurableSet_torusUnitCube d)).preimage measurable_subtype_coe)

/-- Canonical Borel--Lebesgue measure $\lambda$ on $\Omega = \mathrm{DomainType}\ d\ k$. -/
@[expose] def domainLebesgue (d : ℕ) : (k : DomainKind) → Measure (DomainType d k)
  | .euclidean => (volume : Measure (EuclideanDomain d))
  | .torus => ((volume : Measure (EuclideanDomain d)).restrict (torusUnitCube d)).map
      (@FlatTorus.mk d)

@[simp, grind =]
theorem domainLebesgue_euclidean (d : ℕ) :
    domainLebesgue d .euclidean = (volume : Measure (EuclideanDomain d)) := rfl

@[simp, grind =]
theorem domainLebesgue_torus (d : ℕ) :
    domainLebesgue d .torus =
      ((volume : Measure (EuclideanDomain d)).restrict (torusUnitCube d)).map
        (@FlatTorus.mk d) := rfl

private theorem isProbabilityMeasure_torusLebesgue (d : ℕ) :
    IsProbabilityMeasure
      (((volume : Measure (EuclideanDomain d)).restrict (torusUnitCube d)).map
        (@FlatTorus.mk d)) :=
  ⟨by rw [Measure.map_apply (lipschitzWith_one_flatTorusMk d).continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, volume_torusUnitCube]⟩

/-- `domainLebesgue d .torus` is a probability measure on $\mathbb{T}^d$. -/
instance instIsProbabilityMeasureDomainLebesgueTorus (d : ℕ) :
    IsProbabilityMeasure (domainLebesgue d .torus) := isProbabilityMeasure_torusLebesgue d

/-- `domainLebesgue d .torus` is a finite measure on $\mathbb{T}^d$. -/
instance instIsFiniteMeasureDomainLebesgueTorus (d : ℕ) :
    IsFiniteMeasure (domainLebesgue d .torus) := inferInstance

/-- `domainLebesgue d k` is $\sigma$-finite. -/
instance instSigmaFiniteDomainLebesgue (d : ℕ) :
    (k : DomainKind) → SigmaFinite (domainLebesgue d k)
  | .euclidean => inferInstanceAs (SigmaFinite (volume : Measure (EuclideanDomain d)))
  | .torus => inferInstanceAs (SigmaFinite (domainLebesgue d .torus))

/-- `domainLebesgue d k` is finite on compact sets. -/
instance instIsFiniteMeasureOnCompactsDomainLebesgue (d : ℕ) :
    (k : DomainKind) → IsFiniteMeasureOnCompacts (domainLebesgue d k)
  | .euclidean =>
      inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (EuclideanDomain d)))
  | .torus => inferInstanceAs (IsFiniteMeasureOnCompacts (domainLebesgue d .torus))

/-- `domainLebesgue d k` is a positive Radon measure on `DomainType d k`. -/
theorem isPositiveRadonMeasure_domainLebesgue (d : ℕ) (k : DomainKind) :
    IsPositiveRadonMeasure (domainLebesgue d k) :=
  isPositiveRadonMeasure_of_sigmaFinite_polish (domainLebesgue d k)

/-- `domainLebesgue d k` is nonzero. -/
theorem domainLebesgue_ne_zero (d : ℕ) (k : DomainKind) : domainLebesgue d k ≠ 0 := by
  cases k with
  | euclidean =>
    intro h0; have := congrArg (fun μ : Measure (DomainType d .euclidean) ↦ μ Set.univ) h0
    simp only [domainLebesgue_euclidean, FunLike.coe_zero, Pi.zero_apply] at this
    exact (isOpen_univ.measure_pos (volume : Measure (EuclideanDomain d))
      Set.univ_nonempty).ne' this
  | torus => exact IsProbabilityMeasure.ne_zero _

private theorem isAddLeftInvariant_torusLebesgue (d : ℕ) :
    (((volume : Measure (EuclideanDomain d)).restrict (torusUnitCube d)).map
      (@FlatTorus.mk d)).IsAddLeftInvariant := by
  refine ⟨fun y ↦ ?_⟩; rcases FlatTorus.mk_surjective d y with ⟨u, rfl⟩; ext A hA
  have hm := (lipschitzWith_one_flatTorusMk d).continuous.measurable
  rw [Measure.map_apply (continuous_const_add _).measurable hA,
    Measure.map_apply hm (hA.preimage (continuous_const_add _).measurable), Measure.map_apply hm hA]
  have hpre : FlatTorus.mk ⁻¹' ((FlatTorus.mk u + ·) ⁻¹' A) =
      (u + ·) ⁻¹' (FlatTorus.mk ⁻¹' A) := by ext x; simp [map_add]
  rw [hpre, Measure.restrict_apply ((hA.preimage hm).preimage (measurable_const_add u)),
    Measure.restrict_apply (hA.preimage hm)]
  have hpre_set : (u + ·) ⁻¹' (FlatTorus.mk ⁻¹' A) ∩ torusUnitCube d =
      (u + ·) ⁻¹' (FlatTorus.mk ⁻¹' A ∩ (u +ᵥ torusUnitCube d)) := by
    ext x; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hmp := (measurePreserving_add_left (volume : Measure (EuclideanDomain d)) u).measure_preimage
    ((hA.preimage hm).inter ((measurableSet_torusUnitCube d).const_vadd u)).nullMeasurableSet
  rw [hpre_set, hmp]
  have hfdu : IsAddFundamentalDomain (MeasureTheory.zLattice d) (u +ᵥ torusUnitCube d) volume := by
    rw [torusUnitCube_eq_unitCubeIco]; exact MeasureTheory.isAddFundamentalDomain_vadd_unitCubeIco u
  refine hfdu.measure_set_eq (isAddFundamentalDomain_torusUnitCube d) (hA.preimage hm) fun g ↦ ?_
  ext x; simp only [mem_preimage]
  have hgx : (g : EuclideanDomain d) ∈ integerLattice d := by
    rw [integerLattice_eq_zLattice]; exact g.2
  have hmk : FlatTorus.mk (g +ᵥ x) = FlatTorus.mk x := by
    change FlatTorus.mk ((g : EuclideanDomain d) + x) = FlatTorus.mk x
    rw [FlatTorus.mk_eq_mk_iff]; simpa using hgx
  rw [hmk]

/-- `domainLebesgue d k` is left-translation invariant. -/
instance instIsAddLeftInvariantDomainLebesgue (d : ℕ) :
    (k : DomainKind) → (domainLebesgue d k).IsAddLeftInvariant
  | .euclidean => inferInstanceAs ((volume : Measure (EuclideanDomain d)).IsAddLeftInvariant)
  | .torus => isAddLeftInvariant_torusLebesgue d

/-! ## Section 2: Admissible Velocity Fields `(V1)`--`(V3)` and Flow $\Phi^v_{s,t}$ -/

/-- Velocity condition `(V1)`: $(t, x) \mapsto v_t(x)$ is jointly continuous. -/
@[expose] def IsVelocityV1 {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) : Prop :=
  Continuous (Function.uncurry v)

/-- Velocity condition `(V2)`: each slice $v_t$ is bounded and globally Lipschitz on $\Omega$. -/
@[expose] def IsVelocityV2 {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) : Prop :=
  ∀ t : ℝ≥0, ∃ (L : ℝ≥0) (C : ℝ), LipschitzWith L (v t) ∧ ∀ x, ‖v t x‖ ≤ C

/-- Velocity condition `(V3)`: $t \mapsto v_t$ is continuous into `BoundedLipschitzMap Ω ℝ^d`. -/
@[expose] def IsVelocityV3 {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) : Prop :=
  ∃ V : ℝ≥0 → BoundedLipschitzMap (DomainType d k) (EuclideanDomain d),
    Continuous V ∧ ∀ t x, V t x = v t x

/-- Combined admissibility hypothesis `(V1)`--`(V3)` on a time-dependent velocity field. -/
@[expose] def IsAdmissibleVelocity {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) : Prop :=
  IsVelocityV1 v ∧ IsVelocityV2 v ∧ IsVelocityV3 v

/-- Condition `(V3)` alone implies `(V1)`--`(V3)`. -/
theorem isAdmissibleVelocity_of_v3 {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv3 : IsVelocityV3 v) :
    IsAdmissibleVelocity v := by
  rcases hv3 with ⟨V, hVc, hVeq⟩
  refine ⟨?_, fun t ↦ ?_, V, hVc, hVeq⟩
  · rw [IsVelocityV1, continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hV_lip⟩ := Metric.continuousAt_iff.mp hVc.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hx_cont⟩ :=
      Metric.continuousAt_iff.mp (V t₀).continuous.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {p} hp ↦ ?_⟩
    have hn : ‖V p.1 - V t₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hV_lip ((le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _)))
    have h1 : dist (V p.1 p.2) (V t₀ p.2) < ε / 2 :=
      ((V p.1 - V t₀).norm_apply_le p.2).trans_lt hn |>.trans_eq'
        (by simp [dist_eq_norm, BoundedLipschitzMap.sub_apply])
    have h2 : dist (V t₀ p.2) (V t₀ x₀) < ε / 2 :=
      hx_cont ((le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))
    change dist (v p.1 p.2) (v t₀ x₀) < ε; rw [← hVeq p.1 p.2, ← hVeq t₀ x₀]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  · obtain ⟨L, hL⟩ := (V t).lipschitz'
    exact ⟨L, ‖(V t).toBoundedContinuousFunction‖,
      LipschitzWith.of_dist_le_mul fun x y ↦ by rw [← hVeq, ← hVeq]; exact hL.dist_le_mul x y,
      fun x ↦ by rw [← hVeq]; exact (V t).toBoundedContinuousFunction.norm_coe_le_norm x⟩

/-- Canonical `BoundedLipschitzMap` representative $v_t \in \mathrm{BL}(\Omega, \mathbb{R}^d)$. -/
def velocityToBL {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ≥0) :
    BoundedLipschitzMap (DomainType d k) (EuclideanDomain d) :=
  hv.2.2.choose t

@[simp, grind =]
theorem velocityToBL_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (t : ℝ≥0) (x : DomainType d k) : velocityToBL v hv t x = v t x :=
  hv.2.2.choose_spec.2 t x

/-- Continuity of `velocityToBL v hv`. -/
theorem continuous_velocityToBL {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) :
    Continuous (velocityToBL v hv) := hv.2.2.choose_spec.1

/-- Supremum norm $\|v_t\|_\infty$ of the velocity slice `v t`. -/
@[expose] def velocitySupNorm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (t : ℝ≥0) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x, ‖v t x‖ ≤ C}

/-- Identification of `velocitySupNorm v t` with the `BoundedContinuousFunction` norm. -/
theorem velocitySupNorm_eq_norm_toBCF {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ≥0) :
    velocitySupNorm v t = ‖(velocityToBL v hv t).toBoundedContinuousFunction‖ := by
  have hset : {C : ℝ | 0 ≤ C ∧ ∀ x, ‖v t x‖ ≤ C} =
      Set.Ici ‖(velocityToBL v hv t).toBoundedContinuousFunction‖ := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨hC0, hC⟩ ↦ (BoundedContinuousFunction.norm_le hC0).mpr fun x ↦ by
        simpa [velocityToBL_apply] using hC x,
      fun hC ↦ ⟨(norm_nonneg _).trans hC, fun x ↦ by
        simpa [velocityToBL_apply] using
          ((velocityToBL v hv t).toBoundedContinuousFunction.norm_coe_le_norm x).trans hC⟩⟩
  rw [velocitySupNorm, hset, csInf_Ici]

/-- Nonnegativity of `velocitySupNorm v t`. -/
theorem velocitySupNorm_nonneg {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ≥0) :
    0 ≤ velocitySupNorm v t := (velocitySupNorm_eq_norm_toBCF v hv t).symm ▸ norm_nonneg _

/-- Pointwise bound `‖v t x‖ ≤ velocitySupNorm v t`. -/
theorem norm_velocity_le_velocitySupNorm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (t : ℝ≥0) (x : DomainType d k) : ‖v t x‖ ≤ velocitySupNorm v t := by
  rw [velocitySupNorm_eq_norm_toBCF v hv t, ← velocityToBL_apply v hv t x]
  exact (velocityToBL v hv t).toBoundedContinuousFunction.norm_coe_le_norm x

/-- Continuity of `velocitySupNorm v`. -/
theorem continuous_velocitySupNorm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) :
    Continuous (velocitySupNorm v) := by
  rw [show velocitySupNorm v = fun t ↦ ‖(velocityToBL v hv t).toBoundedContinuousFunction‖ from
    funext (velocitySupNorm_eq_norm_toBCF v hv)]
  refine continuous_norm.comp (continuous_iff_continuousAt.mpr fun t₀ ↦ ?_)
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hV⟩ := Metric.continuousAt_iff.mp (continuous_velocityToBL v hv).continuousAt ε hε
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  calc dist (velocityToBL v hv t).toBoundedContinuousFunction
        (velocityToBL v hv t₀).toBoundedContinuousFunction
      = ‖(velocityToBL v hv t - velocityToBL v hv t₀).toBoundedContinuousFunction‖ := by
        rw [dist_eq_norm, BoundedLipschitzMap.toBoundedContinuousFunction_sub]
    _ ≤ ‖velocityToBL v hv t - velocityToBL v hv t₀‖ :=
        BoundedLipschitzMap.norm_toBoundedContinuousFunction_le _
    _ < ε := by simpa [dist_eq_norm] using hV ht

/-- Lipschitz constant $|v_t|_L$ of the velocity slice `v t`. -/
@[expose] def velocityLipConst {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (t : ℝ≥0) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ x y, dist (v t x) (v t y) ≤ K * dist x y}

/-- Identification of `velocityLipConst v t` with `(velocityToBL v hv t).lipConst`. -/
theorem velocityLipConst_eq_lipConst {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ≥0) :
    velocityLipConst v t = (velocityToBL v hv t).lipConst := by
  simp only [velocityLipConst, BoundedLipschitzMap.lipConst_def, velocityToBL_apply]

/-- Nonnegativity of `velocityLipConst v t`. -/
theorem velocityLipConst_nonneg {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ≥0) :
    0 ≤ velocityLipConst v t :=
  (velocityLipConst_eq_lipConst v hv t).symm ▸ (velocityToBL v hv t).lipConst_nonneg

/-- Spatial Lipschitz inequality for `v t`. -/
theorem dist_velocity_le_velocityLipConst {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (t : ℝ≥0) (x y : DomainType d k) :
    dist (v t x) (v t y) ≤ velocityLipConst v t * dist x y := by
  rw [velocityLipConst_eq_lipConst v hv t, ← velocityToBL_apply v hv t x,
    ← velocityToBL_apply v hv t y]
  exact (velocityToBL v hv t).dist_apply_le_lipConst_mul_dist x y

/-- Bundled `LipschitzWith` witness for `v t`. -/
theorem lipschitzWith_velocity {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ≥0) :
    LipschitzWith (velocityLipConst v t).toNNReal (v t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (velocityLipConst_nonneg v hv t)]
    exact dist_velocity_le_velocityLipConst v hv t x y

/-- Continuity of `velocityLipConst v`. -/
theorem continuous_velocityLipConst {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) :
    Continuous (velocityLipConst v) := by
  rw [show velocityLipConst v = fun t ↦ (velocityToBL v hv t).lipConst from
    funext (velocityLipConst_eq_lipConst v hv), continuous_iff_continuousAt]
  intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hV⟩ := Metric.continuousAt_iff.mp (continuous_velocityToBL v hv).continuousAt ε hε
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have hdiff : ∀ a b : ℝ≥0, (velocityToBL v hv a).lipConst - (velocityToBL v hv b).lipConst ≤
      ‖velocityToBL v hv a - velocityToBL v hv b‖ := fun a b ↦ by
    have h := BoundedLipschitzMap.lipConst_add_le (velocityToBL v hv b)
      (velocityToBL v hv a - velocityToBL v hv b)
    rw [add_sub_cancel] at h
    exact (sub_le_iff_le_add'.mpr h).trans (BoundedLipschitzMap.lipConst_le_norm _)
  have h2 := hdiff t₀ t; rw [← neg_sub (velocityToBL v hv t), norm_neg] at h2
  exact (Real.dist_eq _ _ ▸ abs_sub_le_iff.mpr ⟨hdiff t t₀, h2⟩).trans_lt
    (by simpa [dist_eq_norm] using hV ht)

/-- Exponential Lipschitz bound $L^v_{s, t} := \exp\bigl(\int_s^t |v_\tau|_L\,d\tau\bigr)$. -/
@[expose] def velocityFlowLipBound {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s t : ℝ) : ℝ :=
  Real.exp (∫ τ in s..t, velocityLipConst v τ.toNNReal)

/-- Positivity of `velocityFlowLipBound v s t`. -/
theorem velocityFlowLipBound_pos {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s t : ℝ) :
    0 < velocityFlowLipBound v s t := Real.exp_pos _

@[simp]
theorem velocityFlowLipBound_self {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ) :
    velocityFlowLipBound v s s = 1 := by simp [velocityFlowLipBound]

/-- Symmetric exponential Lipschitz bound
$\exp\bigl(\int_{\min s t}^{\max s t} |v_\tau|_L\,d\tau\bigr)$ for arbitrary $s, t \in \mathbb{R}$.
-/
@[expose] def velocityFlowLipBoundAny {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s t : ℝ) : ℝ :=
  Real.exp (∫ τ in min s t..max s t, velocityLipConst v τ.toNNReal)

/-- Unapplied definitional equality for `velocityFlowLipBoundAny`. -/
theorem velocityFlowLipBoundAny_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) :
    velocityFlowLipBoundAny v = fun s t ↦
      Real.exp (∫ τ in min s t..max s t, velocityLipConst v τ.toNNReal) :=
  rfl

/-- Positivity of `velocityFlowLipBoundAny v s t`. -/
theorem velocityFlowLipBoundAny_pos {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s t : ℝ) :
    0 < velocityFlowLipBoundAny v s t := Real.exp_pos _

@[simp]
theorem velocityFlowLipBoundAny_self {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ) :
    velocityFlowLipBoundAny v s s = 1 := by simp [velocityFlowLipBoundAny]

/-- Symmetry of `velocityFlowLipBoundAny` in `s` and `t`. -/
theorem velocityFlowLipBoundAny_comm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s t : ℝ) :
    velocityFlowLipBoundAny v s t = velocityFlowLipBoundAny v t s := by
  simp only [velocityFlowLipBoundAny, min_comm, max_comm]

/-- Identification of `velocityFlowLipBoundAny` with `velocityFlowLipBound` when $s \le t$. -/
theorem velocityFlowLipBoundAny_of_le {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) {s t : ℝ} (hst : s ≤ t) :
    velocityFlowLipBoundAny v s t = velocityFlowLipBound v s t := by
  simp only [velocityFlowLipBoundAny, velocityFlowLipBound, min_eq_left hst, max_eq_right hst]

/-- Identification of `velocityFlowLipBoundAny` with `velocityFlowLipBound v t s` when
$t \le s$. -/
theorem velocityFlowLipBoundAny_of_ge {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) {s t : ℝ} (hts : t ≤ s) :
    velocityFlowLipBoundAny v s t = velocityFlowLipBound v t s := by
  simp only [velocityFlowLipBoundAny, velocityFlowLipBound, min_eq_right hts, max_eq_left hts]

/-- Lift of a velocity field $v : \mathbb{R}_+ \times \Omega \to \mathbb{R}^d$ to
$\mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$, clamping $t < 0$ to $0$. -/
@[expose] def velocityLift {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (t : ℝ) (x : EuclideanDomain d) :
    EuclideanDomain d :=
  v t.toNNReal (domainMk d k x)

@[simp, grind =]
theorem velocityLift_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (t : ℝ) (x : EuclideanDomain d) :
    velocityLift v t x = v t.toNNReal (domainMk d k x) := rfl

/-- Joint continuity of `velocityLift v`. -/
theorem continuous_velocityLift {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous (Function.uncurry (velocityLift v)) :=
  hv.1.comp (continuous_real_toNNReal.fst'.prodMk (continuous_domainMk d k).snd')

/-- Spatial Lipschitz constant of `velocityLift v t`. -/
theorem lipschitzWith_velocityLift {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (t : ℝ) :
    LipschitzWith (velocityLipConst v t.toNNReal).toNNReal (velocityLift v t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (velocityLipConst_nonneg v hv t.toNNReal)]
    exact (dist_velocity_le_velocityLipConst v hv t.toNNReal _ _).trans
      (mul_le_mul_of_nonneg_left (by simpa using (lipschitzWith_one_domainMk d k).dist_le_mul x y)
        (velocityLipConst_nonneg v hv t.toNNReal))

/-- Uniform spatial norm bound for `velocityLift v t`. -/
theorem norm_velocityLift_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (t : ℝ) (x : EuclideanDomain d) : ‖velocityLift v t x‖ ≤ velocitySupNorm v t.toNNReal :=
  norm_velocity_le_velocitySupNorm v hv t.toNNReal (domainMk d k x)

/-- Lattice periodicity of `velocityLift v` on the torus. -/
theorem velocityLift_add_of_mem_integerLattice {d : ℕ}
    (v : ℝ≥0 → DomainType d .torus → EuclideanDomain d) (t : ℝ)
    (x : EuclideanDomain d) {z : EuclideanDomain d} (hz : z ∈ integerLattice d) :
    velocityLift v t (x + z) = velocityLift v t x := by
  have hmk : FlatTorus.mk (x + z) = FlatTorus.mk x := by rw [FlatTorus.mk_eq_mk_iff]; simpa
  change v t.toNNReal (FlatTorus.mk (x + z)) = v t.toNNReal (FlatTorus.mk x); rw [hmk]

private def vClamped {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (τ : ℝ)
    (x : EuclideanDomain d) : EuclideanDomain d :=
  velocityLift v (min τ (T : ℝ)) x

private theorem continuous_vClamped {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    Continuous (Function.uncurry (vClamped v T)) :=
  (continuous_velocityLift hv).comp ((continuous_fst.min continuous_const).prodMk continuous_snd)

private theorem vClamped_lip_bound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    ∃ L : ℝ≥0, ∀ τ : ℝ, LipschitzWith L (vClamped v T τ) := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le⟩ (continuous_velocityLipConst v hv).continuousOn
  exact ⟨(velocityLipConst v t₀).toNNReal, fun τ ↦
    (lipschitzWith_velocityLift hv (min τ (T : ℝ))).weaken (Real.toNNReal_le_toNNReal
      (ht₀ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)⟩))⟩

private theorem vClamped_norm_bound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ τ x, ‖vClamped v T τ x‖ ≤ M := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le⟩ (continuous_velocitySupNorm v hv).continuousOn
  exact ⟨velocitySupNorm v t₀, fun τ x ↦ (norm_velocityLift_le hv (min τ (T : ℝ)) x).trans
    (ht₀ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)⟩)⟩

private noncomputable def clampedFlow {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (s t : ℝ) (x : EuclideanDomain d) : EuclideanDomain d :=
  ODE.nonautonomousFlow (vClamped v T) (continuous_vClamped hv T)
    (vClamped_lip_bound hv T).choose_spec
    ⟨(vClamped_norm_bound hv T).choose, fun τ ↦ (vClamped_norm_bound hv T).choose_spec τ 0⟩
    s t x

private lemma eq_on_Icc_of_hasDerivAt_velocityLift {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f g : ℝ → EuclideanDomain d} {a b : ℝ} (_hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf : ∀ τ ∈ Set.Icc a b, HasDerivAt f (velocityLift v τ (f τ)) τ)
    (hg : ∀ τ ∈ Set.Icc a b, HasDerivAt g (velocityLift v τ (g τ)) τ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (heq : f t₀ = g t₀) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  obtain ⟨τ₀, -, hτ₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := b.toNNReal)).exists_isMaxOn
    ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le⟩ (continuous_velocityLipConst v hv).continuousOn
  have hLip : ∀ τ ∈ Set.Icc a b, LipschitzOnWith (velocityLipConst v τ₀).toNNReal
      (velocityLift v τ) Set.univ := fun τ hτ ↦
    ((lipschitzWith_velocityLift hv τ).weaken (Real.toNNReal_le_toNNReal
      (hτ₀ ⟨zero_le, Real.toNNReal_mono hτ.2⟩))).lipschitzOnWith
  intro t ht; rcases le_or_gt t₀ t with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := velocityLift v) (s := fun _ ↦ Set.univ)
      (fun τ hτ ↦ hLip τ ⟨ht₀.1.trans hτ.1, hτ.2.le⟩)
      (hf_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun τ hτ ↦ (hf τ ⟨ht₀.1.trans hτ.1, hτ.2.le⟩).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (hg_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun τ hτ ↦ (hg τ ⟨ht₀.1.trans hτ.1, hτ.2.le⟩).hasDerivWithinAt) (fun _ _ ↦ trivial)
      heq ⟨h, ht.2⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := velocityLift v) (s := fun _ ↦ Set.univ)
      (fun τ hτ ↦ hLip τ ⟨hτ.1.le, hτ.2.trans ht₀.2⟩)
      (hf_cont.mono (Set.Icc_subset_Icc_right ht₀.2))
      (fun τ hτ ↦ (hf τ ⟨hτ.1.le, hτ.2.trans ht₀.2⟩).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (hg_cont.mono (Set.Icc_subset_Icc_right ht₀.2))
      (fun τ hτ ↦ (hg τ ⟨hτ.1.le, hτ.2.trans ht₀.2⟩).hasDerivWithinAt) (fun _ _ ↦ trivial)
      heq ⟨ht.1, h.le⟩

private theorem clampedFlow_eq_of_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) {s t : ℝ} (hs : s ≤ T₁) (ht : t ≤ T₁) (x : EuclideanDomain d) :
    clampedFlow v hv T₁ s t x = clampedFlow v hv T₂ s t x := by
  have hd : ∀ (T : ℝ≥0) (_ : max s t ≤ T) (τ : ℝ), τ ∈ Set.Icc (min s t) (max s t) →
      HasDerivAt (fun u ↦ clampedFlow v hv T s u x)
        (velocityLift v τ (clampedFlow v hv T s τ x)) τ := fun T hmax τ hτ ↦ by
    simpa [clampedFlow, vClamped, min_eq_left (hτ.2.trans hmax)] using
      ODE.hasDerivAt_nonautonomousFlow (vClamped v T) (continuous_vClamped hv T)
        (vClamped_lip_bound hv T).choose_spec
        ⟨(vClamped_norm_bound hv T).choose, fun r ↦ (vClamped_norm_bound hv T).choose_spec r 0⟩
        s τ x
  refine eq_on_Icc_of_hasDerivAt_velocityLift hv (min_le_max : min s t ≤ max s t)
    (ODE.continuous_nonautonomousFlow_right _ _ _ _ s x).continuousOn
    (ODE.continuous_nonautonomousFlow_right _ _ _ _ s x).continuousOn
    (hd T₁ (max_le hs ht)) (hd T₂ ((max_le hs ht).trans (NNReal.coe_le_coe.mpr hT)))
    ⟨min_le_left s t, le_max_left s t⟩ (by simp) t ⟨min_le_right s t, le_max_right s t⟩

/-- Global lifted characteristic ODE flow $\Phi^{\tilde v}_{s, t} : \mathbb{R}^d \to \mathbb{R}^d$
solving $\dot{x}(t) = v_{\max(t,0)}(\pi(x(t)))$, $x(s) = x_0$. -/
def velocityLiftFlow {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) : EuclideanDomain d :=
  clampedFlow v hv (max s.toNNReal t.toNNReal + 1) s t x

private theorem velocityLiftFlow_eq_clampedFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {T : ℝ≥0} {s t : ℝ} (hs : s ≤ T) (ht : t ≤ T) (x : EuclideanDomain d) :
    velocityLiftFlow v hv s t x = clampedFlow v hv T s t x := by
  let T₀ := max s.toNNReal t.toNNReal + 1
  have hs0 : s ≤ (T₀ : ℝ) := (Real.le_coe_toNNReal s).trans
    (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
  have ht0 : t ≤ (T₀ : ℝ) := (Real.le_coe_toNNReal t).trans
    (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))
  exact (clampedFlow_eq_of_le hv (le_max_left T₀ T) hs0 ht0 x).trans
    (clampedFlow_eq_of_le hv (le_max_right T₀ T) hs ht x).symm

@[simp, grind =]
theorem velocityLiftFlow_self {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s : ℝ) (x : EuclideanDomain d) : velocityLiftFlow v hv s s x = x := by
  simp [velocityLiftFlow, clampedFlow]

/-- ODE derivative identity for `velocityLiftFlow`. -/
theorem hasDerivAt_velocityLiftFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) :
    HasDerivAt (fun u ↦ velocityLiftFlow v hv s u x)
      (velocityLift v t (velocityLiftFlow v hv s t x)) t := by
  let T : ℝ≥0 := max s.toNNReal t.toNNReal + 2
  have hsT : s ≤ (T : ℝ) := (Real.le_coe_toNNReal s).trans
    (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))))
  have htT_lt : t < (T : ℝ) := (Real.le_coe_toNNReal t).trans_lt (by
    exact_mod_cast lt_add_of_le_of_pos (le_max_right s.toNNReal t.toNNReal) zero_lt_two)
  have hd := ODE.hasDerivAt_nonautonomousFlow (vClamped v T) (continuous_vClamped hv T)
    (vClamped_lip_bound hv T).choose_spec
    ⟨(vClamped_norm_bound hv T).choose, fun r ↦ (vClamped_norm_bound hv T).choose_spec r 0⟩
    s t x
  refine (hd.congr_of_eventuallyEq (by
    filter_upwards [eventually_lt_nhds htT_lt] with u hu
    exact velocityLiftFlow_eq_clampedFlow hv hsT hu.le x)).congr_deriv ?_
  rw [velocityLiftFlow_eq_clampedFlow hv hsT htT_lt.le x, clampedFlow, vClamped,
    min_eq_left htT_lt.le]

/-- Two-parameter cocycle property for `velocityLiftFlow`. -/
theorem velocityLiftFlow_trans {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (r s t : ℝ) (x : EuclideanDomain d) :
    velocityLiftFlow v hv s t (velocityLiftFlow v hv r s x) = velocityLiftFlow v hv r t x := by
  let T : ℝ≥0 := max (max r.toNNReal s.toNNReal) t.toNNReal + 1
  have hrT : r ≤ (T : ℝ) := (Real.le_coe_toNNReal r).trans
    (NNReal.coe_le_coe.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_add_of_nonneg_right zero_le_one)))
  have hsT : s ≤ (T : ℝ) := (Real.le_coe_toNNReal s).trans
    (NNReal.coe_le_coe.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_add_of_nonneg_right zero_le_one)))
  have htT : t ≤ (T : ℝ) := (Real.le_coe_toNNReal t).trans
    (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))
  rw [velocityLiftFlow_eq_clampedFlow hv hrT hsT x, velocityLiftFlow_eq_clampedFlow hv hsT htT _,
    velocityLiftFlow_eq_clampedFlow hv hrT htT x]
  exact ODE.nonautonomousFlow_trans _ _ _ _ r s t x

/-- Joint continuity of `velocityLiftFlow` in `(s, t, x)`. -/
theorem continuous_velocityLiftFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous fun p : (ℝ × ℝ) × EuclideanDomain d ↦ velocityLiftFlow v hv p.1.1 p.1.2 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨⟨s₀, t₀⟩, x₀⟩
  let T : ℝ≥0 := max s₀.toNNReal t₀.toNNReal + 2
  have hs_lt : s₀ < (T : ℝ) := (Real.le_coe_toNNReal s₀).trans_lt
    (by exact_mod_cast lt_add_of_le_of_pos (le_max_left s₀.toNNReal t₀.toNNReal) zero_lt_two)
  have ht_lt : t₀ < (T : ℝ) := (Real.le_coe_toNNReal t₀).trans_lt
    (by exact_mod_cast lt_add_of_le_of_pos (le_max_right s₀.toNNReal t₀.toNNReal) zero_lt_two)
  refine ((ODE.continuous_nonautonomousFlow (vClamped v T) (continuous_vClamped hv T)
    (vClamped_lip_bound hv T).choose_spec
    ⟨(vClamped_norm_bound hv T).choose,
      fun r ↦ (vClamped_norm_bound hv T).choose_spec r 0⟩).continuousAt
      (x := ((s₀, t₀), x₀))).congr ?_
  filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually
    (eventually_lt_nhds hs_lt), (continuous_snd.comp continuous_fst).continuousAt.eventually
    (eventually_lt_nhds ht_lt)] with p hps hpt
  exact (velocityLiftFlow_eq_clampedFlow hv hps.le hpt.le p.2).symm

/-- Lattice equivariance of `velocityLiftFlow` on the torus. -/
theorem velocityLiftFlow_add_of_mem_integerLattice {d : ℕ}
    {v : ℝ≥0 → DomainType d .torus → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) {z : EuclideanDomain d} (hz : z ∈ integerLattice d) :
    velocityLiftFlow v hv s t (x + z) = velocityLiftFlow v hv s t x + z :=
  eq_on_Icc_of_hasDerivAt_velocityLift hv (min_le_max : min s t ≤ max s t)
    ((continuous_velocityLiftFlow hv).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).continuousOn
    (((continuous_velocityLiftFlow hv).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).add
      continuous_const).continuousOn
    (fun τ _ ↦ hasDerivAt_velocityLiftFlow hv s τ (x + z))
    (fun τ _ ↦ ((hasDerivAt_velocityLiftFlow hv s τ x).add_const z).congr_deriv
      (velocityLift_add_of_mem_integerLattice v τ _ hz).symm)
    ⟨min_le_left s t, le_max_left s t⟩ (by simp [velocityLiftFlow_self])
    t ⟨min_le_right s t, le_max_right s t⟩

private lemma norm_flow_diff_le_exp_integral {d : ℕ}
    {L : ℝ → ℝ} (hL_cont : Continuous L) (hL_nn : ∀ τ, 0 ≤ L τ)
    {γ γ' : ℝ → EuclideanDomain d} (hγ : ∀ τ, HasDerivAt γ (γ' τ) τ)
    (hbound : ∀ τ, ‖γ' τ‖ ≤ L τ * ‖γ τ‖) {a b : ℝ} (hab : a ≤ b) :
    ‖γ b‖ ≤ Real.exp (∫ r in a..b, L r) * ‖γ a‖ ∧
      ‖γ a‖ ≤ Real.exp (∫ r in a..b, L r) * ‖γ b‖ := by
  let I : ℝ → ℝ := fun τ ↦ ∫ r in a..τ, L r
  have hI_deriv : ∀ τ, HasDerivAt I (L τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hL_cont.intervalIntegrable a τ)
      (hL_cont.stronglyMeasurableAtFilter _ _) hL_cont.continuousAt
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ‖γ b‖ ≤ Real.exp (I b) * Real.sqrt (‖γ a‖ ^ 2 + ε ^ 2) ∧
        ‖γ a‖ ≤ Real.exp (I b) * Real.sqrt (‖γ b‖ ^ 2 + ε ^ 2) := fun ε hε ↦ by
    let φ : ℝ → ℝ := fun τ ↦ Real.sqrt (‖γ τ‖ ^ 2 + ε ^ 2)
    have hsq_pos : ∀ τ, 0 < ‖γ τ‖ ^ 2 + ε ^ 2 := fun τ ↦ by positivity
    have hφ_pos : ∀ τ, 0 < φ τ := fun τ ↦ Real.sqrt_pos.mpr (hsq_pos τ)
    have hcs : ∀ τ, |⟪γ τ, γ' τ⟫_ℝ| ≤ L τ * (φ τ) ^ 2 := fun τ ↦ by
      have h1 := abs_real_inner_le_norm (γ τ) (γ' τ)
      have hnorm : ‖γ τ‖ ^ 2 ≤ (φ τ) ^ 2 := by
        rw [Real.sq_sqrt (hsq_pos τ).le]; linarith [sq_nonneg ε]
      have h2 : ‖γ τ‖ * ‖γ' τ‖ ≤ L τ * (φ τ) ^ 2 := by
        calc ‖γ τ‖ * ‖γ' τ‖ ≤ ‖γ τ‖ * (L τ * ‖γ τ‖) :=
              mul_le_mul_of_nonneg_left (hbound τ) (norm_nonneg _)
          _ = L τ * ‖γ τ‖ ^ 2 := by ring
          _ ≤ L τ * (φ τ) ^ 2 := mul_le_mul_of_nonneg_left hnorm (hL_nn τ)
      exact h1.trans h2
    have hφ_abs : ∀ τ, |(2 * ⟪γ τ, γ' τ⟫_ℝ) / (2 * φ τ)| ≤ L τ * φ τ := fun τ ↦ by
      rw [show (2 * ⟪γ τ, γ' τ⟫_ℝ) / (2 * φ τ) = ⟪γ τ, γ' τ⟫_ℝ / φ τ by ring,
        abs_div, abs_of_pos (hφ_pos τ)]
      exact (div_le_iff₀ (hφ_pos τ)).mpr (by simpa [sq, ← mul_assoc] using hcs τ)
    let ψ₁ : ℝ → ℝ := fun τ ↦ Real.exp (-I τ) * φ τ
    have hψ₁_d : ∀ τ, HasDerivAt ψ₁ ((-L τ * Real.exp (-I τ)) * φ τ +
        Real.exp (-I τ) * ((2 * ⟪γ τ, γ' τ⟫_ℝ) / (2 * φ τ))) τ := fun τ ↦
      ((hI_deriv τ).neg.exp.mul (((hγ τ).norm_sq.add_const (ε ^ 2)).sqrt
        (hsq_pos τ).ne')).congr_deriv (by simp only [Pi.neg_apply]; ring)
    have hψ₁_anti : AntitoneOn ψ₁ (Set.Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (continuous_iff_continuousAt.mpr fun τ ↦ (hψ₁_d τ).continuousAt).continuousOn
        (fun τ _ ↦ (hψ₁_d τ).hasDerivWithinAt) fun τ _ ↦ ?_
      have hle := (le_abs_self _).trans (hφ_abs τ)
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-I τ)).le
      linarith
    let ψ₂ : ℝ → ℝ := fun τ ↦ Real.exp (I τ) * φ τ
    have hψ₂_d : ∀ τ, HasDerivAt ψ₂ ((L τ * Real.exp (I τ)) * φ τ +
        Real.exp (I τ) * ((2 * ⟪γ τ, γ' τ⟫_ℝ) / (2 * φ τ))) τ := fun τ ↦
      ((hI_deriv τ).exp.mul (((hγ τ).norm_sq.add_const (ε ^ 2)).sqrt
        (hsq_pos τ).ne')).congr_deriv (by ring)
    have hψ₂_mono : MonotoneOn ψ₂ (Set.Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (continuous_iff_continuousAt.mpr fun τ ↦ (hψ₂_d τ).continuousAt).continuousOn
        (fun τ _ ↦ (hψ₂_d τ).hasDerivWithinAt) fun τ _ ↦ ?_
      have hge := neg_le_of_abs_le (hφ_abs τ)
      have := mul_le_mul_of_nonneg_left hge (Real.exp_pos (I τ)).le
      linarith
    have ha := Set.left_mem_Icc.mpr hab
    have hb := Set.right_mem_Icc.mpr hab
    have hle_φ : ∀ τ, ‖γ τ‖ ≤ φ τ := fun τ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (γ τ))]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    refine ⟨?_, ?_⟩
    · calc ‖γ b‖ ≤ Real.exp (I b) * ψ₁ b := (hle_φ b).trans_eq
            (by dsimp only [ψ₁]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              one_mul])
        _ ≤ Real.exp (I b) * ψ₁ a := mul_le_mul_of_nonneg_left (hψ₁_anti ha hb hab)
            (Real.exp_pos _).le
        _ = Real.exp (I b) * Real.sqrt (‖γ a‖ ^ 2 + ε ^ 2) := by simp [ψ₁, φ, I]
    · calc ‖γ a‖ ≤ φ a := hle_φ a
        _ = ψ₂ a := by simp [ψ₂, I]
        _ ≤ ψ₂ b := hψ₂_mono ha hb hab
        _ = Real.exp (I b) * Real.sqrt (‖γ b‖ ^ 2 + ε ^ 2) := rfl
  have hlim : ∀ u : ℝ, 0 ≤ u → Tendsto (fun ε : ℝ ↦ Real.exp (I b) * Real.sqrt (u ^ 2 + ε ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (I b) * u)) := fun u hu ↦ by
    have hc : Continuous fun ε : ℝ ↦ Real.exp (I b) * Real.sqrt (u ^ 2 + ε ^ 2) := by fun_prop
    simpa [Real.sqrt_sq hu] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  exact ⟨ge_of_tendsto (hlim ‖γ a‖ (norm_nonneg _))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦ (hbound_eps ε hε).1)),
    ge_of_tendsto (hlim ‖γ b‖ (norm_nonneg _))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦ (hbound_eps ε hε).2))⟩

private lemma norm_velocityLiftFlow_diff_pair {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a b : ℝ} (hab : a ≤ b) (s : ℝ) (x y : EuclideanDomain d) :
    dist (velocityLiftFlow v hv s b x) (velocityLiftFlow v hv s b y) ≤
      velocityFlowLipBound v a b *
        dist (velocityLiftFlow v hv s a x) (velocityLiftFlow v hv s a y) ∧
    dist (velocityLiftFlow v hv s a x) (velocityLiftFlow v hv s a y) ≤
      velocityFlowLipBound v a b *
        dist (velocityLiftFlow v hv s b x) (velocityLiftFlow v hv s b y) := by
  simpa [dist_eq_norm, velocityFlowLipBound] using norm_flow_diff_le_exp_integral
    ((continuous_velocityLipConst v hv).comp continuous_real_toNNReal)
    (fun τ ↦ velocityLipConst_nonneg v hv τ.toNNReal)
    (fun τ ↦ (hasDerivAt_velocityLiftFlow hv s τ x).sub (hasDerivAt_velocityLiftFlow hv s τ y))
    (fun τ ↦ by
      simpa [Real.coe_toNNReal _ (velocityLipConst_nonneg v hv τ.toNNReal), dist_eq_norm] using
        (lipschitzWith_velocityLift hv τ).dist_le_mul
          (velocityLiftFlow v hv s τ x) (velocityLiftFlow v hv s τ y))
    hab

/-- Sharp exponential Lipschitz estimate for `velocityLiftFlow` on $s \le t$. -/
theorem dist_velocityLiftFlow_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) (x y : EuclideanDomain d) :
    dist (velocityLiftFlow v hv s t x) (velocityLiftFlow v hv s t y) ≤
      velocityFlowLipBound v s t * dist x y := by
  simpa [velocityLiftFlow_self] using (norm_velocityLiftFlow_diff_pair hv hst s x y).1

/-- Bundled spatial Lipschitz property for `velocityLiftFlow v hv s t`. -/
theorem lipschitzWith_velocityLiftFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) :
    LipschitzWith ⟨velocityFlowLipBound v s t, (velocityFlowLipBound_pos v s t).le⟩
      (velocityLiftFlow v hv s t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ dist_velocityLiftFlow_le hv hst x y

/-- Sharp exponential Lipschitz estimate for `velocityLiftFlow` on $t \le s$. -/
theorem dist_velocityLiftFlow_rev_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hts : t ≤ s) (x y : EuclideanDomain d) :
    dist (velocityLiftFlow v hv s t x) (velocityLiftFlow v hv s t y) ≤
      velocityFlowLipBound v t s * dist x y := by
  simpa [velocityLiftFlow_self] using (norm_velocityLiftFlow_diff_pair hv hts s x y).2

/-- Sharp exponential Lipschitz estimate for `velocityLiftFlow` for all $s, t \in \mathbb{R}$. -/
theorem dist_velocityLiftFlow_any_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x y : EuclideanDomain d) :
    dist (velocityLiftFlow v hv s t x) (velocityLiftFlow v hv s t y) ≤
      velocityFlowLipBoundAny v s t * dist x y := by
  rcases le_total s t with hst | hts
  · rw [velocityFlowLipBoundAny_of_le v hst]
    exact dist_velocityLiftFlow_le hv hst x y
  · rw [velocityFlowLipBoundAny_of_ge v hts]
    exact dist_velocityLiftFlow_rev_le hv hts x y

/-- Bundled spatial Lipschitz property for `velocityLiftFlow v hv s t` for all
$s, t \in \mathbb{R}$. -/
theorem lipschitzWith_velocityLiftFlow_any {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) :
    LipschitzWith ⟨velocityFlowLipBoundAny v s t, (velocityFlowLipBoundAny_pos v s t).le⟩
      (velocityLiftFlow v hv s t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ dist_velocityLiftFlow_any_le hv s t x y

/-- Symmetric displacement bound
`dist (Φ^v_{s,t} x) x ≤ ∫_{min s t}^{max s t} ‖v_τ‖_∞ dτ` for the lifted flow. -/
theorem dist_velocityLiftFlow_self_any_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) :
    dist (velocityLiftFlow v hv s t x) x ≤
      ∫ τ in min s t..max s t, velocitySupNorm v τ.toNNReal := by
  have hcont_rhs : Continuous fun τ ↦ velocityLift v τ (velocityLiftFlow v hv s τ x) :=
    (continuous_velocityLift hv).comp (continuous_id.prodMk ((continuous_velocityLiftFlow hv).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  have hnorm : ‖velocityLiftFlow v hv s t x - x‖ =
      ‖∫ τ in min s t..max s t, velocityLift v τ (velocityLiftFlow v hv s τ x)‖ := by
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, max_eq_right hst, ← show velocityLiftFlow v hv s t x - x =
        ∫ τ in s..t, velocityLift v τ (velocityLiftFlow v hv s τ x) by
        simpa [velocityLiftFlow_self] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ ↦ hasDerivAt_velocityLiftFlow hv s τ x)
          (hcont_rhs.intervalIntegrable s t)).symm]
    · rw [min_eq_right hts, max_eq_left hts, ← show x - velocityLiftFlow v hv s t x =
        ∫ τ in t..s, velocityLift v τ (velocityLiftFlow v hv s τ x) by
        simpa [velocityLiftFlow_self] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ ↦ hasDerivAt_velocityLiftFlow hv s τ x)
          (hcont_rhs.intervalIntegrable t s)).symm, norm_sub_rev]
  rw [dist_eq_norm, hnorm]
  exact (intervalIntegral.norm_integral_le_integral_norm min_le_max).trans
    (intervalIntegral.integral_mono_on min_le_max (hcont_rhs.norm.intervalIntegrable _ _)
      (((continuous_velocitySupNorm v hv).comp continuous_real_toNNReal).intervalIntegrable _ _)
      fun τ _ ↦ norm_velocityLift_le hv τ _)

/-- Displacement bound `dist (Φ^v_{s,t} x) x ≤ ∫_s^t ‖v_τ‖_∞ dτ` for the lifted flow. -/
theorem dist_velocityLiftFlow_self_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) (x : EuclideanDomain d) :
    dist (velocityLiftFlow v hv s t x) x ≤ ∫ τ in s..t, velocitySupNorm v τ.toNNReal := by
  simpa [min_eq_left hst, max_eq_right hst] using dist_velocityLiftFlow_self_any_le hv s t x

/-- Global two-parameter characteristic ODE flow $\Phi^v_{s, t} : \Omega \to \Omega$ on
$\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$. -/
@[expose] def velocityFlow {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d k) : DomainType d k :=
  domainMk d k (velocityLiftFlow v hv s t (domainLift d k x))

@[simp, grind =]
theorem velocityFlow_euclidean {d : ℕ}
    {v : ℝ≥0 → DomainType d .euclidean → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d .euclidean) :
    velocityFlow v hv s t x = velocityLiftFlow v hv s t x := rfl

private theorem flatTorusMk_velocityLiftFlow {d : ℕ}
    {v : ℝ≥0 → DomainType d .torus → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) :
    FlatTorus.mk (velocityLiftFlow v hv s t x) = velocityFlow v hv s t (FlatTorus.mk x) := by
  have hz := domainLift_sub_mem_integerLattice x
  have hadd := velocityLiftFlow_add_of_mem_integerLattice hv s t x hz
  have heq : domainLift d .torus (FlatTorus.mk x) =
      x + (domainLift d .torus (FlatTorus.mk x) - x) := by abel
  change FlatTorus.mk (velocityLiftFlow v hv s t x) =
    FlatTorus.mk (velocityLiftFlow v hv s t (domainLift d .torus (FlatTorus.mk x)))
  rw [heq, hadd, FlatTorus.mk_eq_mk_iff]
  simpa [add_sub_cancel_left] using (integerLattice d).neg_mem hz

/-- Semiconjugacy between `velocityLiftFlow` and `velocityFlow` via `domainMk`. -/
theorem domainMk_velocityLiftFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : EuclideanDomain d) :
    domainMk d k (velocityLiftFlow v hv s t x) = velocityFlow v hv s t (domainMk d k x) := by
  cases k; exacts [rfl, flatTorusMk_velocityLiftFlow hv s t x]

@[simp, grind =]
theorem velocityFlow_self {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s : ℝ) (x : DomainType d k) : velocityFlow v hv s s x = x := by
  simp [velocityFlow, velocityLiftFlow_self, domainMk_domainLift]

/-- Two-parameter cocycle law `Φ_{s,t} (Φ_{r,s} x) = Φ_{r,t} x`. -/
theorem velocityFlow_trans {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (r s t : ℝ) (x : DomainType d k) :
    velocityFlow v hv s t (velocityFlow v hv r s x) = velocityFlow v hv r t x := by
  rcases domainMk_surjective d k x with ⟨x₀, rfl⟩
  rw [← domainMk_velocityLiftFlow hv r s x₀, ← domainMk_velocityLiftFlow hv s t _,
    ← domainMk_velocityLiftFlow hv r t x₀, velocityLiftFlow_trans]

private lemma exists_torus_lift_dist_lt {d : ℕ} (x₀ y₀ : EuclideanDomain d) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ integerLattice d, FlatTorus.mk (x₀ + z) = FlatTorus.mk x₀ ∧
      dist (x₀ + z) y₀ < dist (FlatTorus.mk x₀) (FlatTorus.mk y₀) + ε := by
  obtain ⟨z, hz, hznorm⟩ := QuotientAddGroup.exists_norm_add_lt (integerLattice d) (x₀ - y₀) hε
  refine ⟨z, hz, by rw [FlatTorus.mk_eq_mk_iff]; simpa, ?_⟩
  have hmk : ‖QuotientAddGroup.mk' (integerLattice d) (x₀ - y₀)‖ =
      dist (FlatTorus.mk x₀) (FlatTorus.mk y₀) := by rw [dist_eq_norm, ← map_sub]; rfl
  rw [dist_eq_norm, show x₀ + z - y₀ = (x₀ - y₀) + z by abel]; linarith

private theorem continuous_velocityFlow_torus {d : ℕ}
    {v : ℝ≥0 → DomainType d .torus → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous fun p : (ℝ × ℝ) × FlatTorus d ↦ velocityFlow v hv p.1.1 p.1.2 p.2 := by
  have hq : IsQuotientMap (Prod.map (id : (ℝ × ℝ) → (ℝ × ℝ)) (@FlatTorus.mk d)) :=
    (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  rw [hq.continuous_iff]
  have heq : (fun p : (ℝ × ℝ) × FlatTorus d ↦ velocityFlow v hv p.1.1 p.1.2 p.2) ∘
      Prod.map (id : (ℝ × ℝ) → (ℝ × ℝ)) (@FlatTorus.mk d) =
      fun p : (ℝ × ℝ) × EuclideanDomain d ↦
        domainMk d .torus (velocityLiftFlow v hv p.1.1 p.1.2 p.2) := by
    ext ⟨⟨s, t⟩, x⟩; exact (flatTorusMk_velocityLiftFlow hv s t x).symm
  rw [heq]; exact (continuous_domainMk d .torus).comp (continuous_velocityLiftFlow hv)

/-- Joint continuity of `velocityFlow` in `(s, t, x)`. -/
theorem continuous_velocityFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous fun p : (ℝ × ℝ) × DomainType d k ↦ velocityFlow v hv p.1.1 p.1.2 p.2 := by
  cases k; exacts [continuous_velocityLiftFlow hv, continuous_velocityFlow_torus hv]

/-- Flow homeomorphism $\Phi^v_{s,t} : \Omega \simeq_t \Omega$. -/
@[expose] def velocityFlowHomeomorph {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    DomainType d k ≃ₜ DomainType d k where
  toFun := velocityFlow v hv s t
  invFun := velocityFlow v hv t s
  left_inv x := by rw [velocityFlow_trans, velocityFlow_self]
  right_inv x := by rw [velocityFlow_trans, velocityFlow_self]
  continuous_toFun := (continuous_velocityFlow hv).comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  continuous_invFun := (continuous_velocityFlow hv).comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)

@[simp, grind =]
theorem velocityFlowHomeomorph_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d k) :
    velocityFlowHomeomorph v hv s t x = velocityFlow v hv s t x := rfl

@[simp]
theorem velocityFlowHomeomorph_symm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    (velocityFlowHomeomorph v hv s t).symm = velocityFlowHomeomorph v hv t s := rfl

private theorem dist_velocityFlow_torus_any_le {d : ℕ}
    {v : ℝ≥0 → DomainType d .torus → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x y : FlatTorus d) :
    dist (velocityFlow v hv s t x) (velocityFlow v hv s t y) ≤
      velocityFlowLipBoundAny v s t * dist x y := by
  rcases FlatTorus.mk_surjective d x with ⟨x₀, rfl⟩
  rcases FlatTorus.mk_surjective d y with ⟨y₀, rfl⟩
  have hbound : ∀ ε : ℝ, 0 < ε →
      dist (velocityFlow v hv s t (FlatTorus.mk x₀)) (velocityFlow v hv s t (FlatTorus.mk y₀)) ≤
        velocityFlowLipBoundAny v s t * (dist (FlatTorus.mk x₀) (FlatTorus.mk y₀) + ε) := by
    intro ε hε; obtain ⟨z, _, hmk_xz, hx_dist⟩ := exists_torus_lift_dist_lt x₀ y₀ hε
    conv_lhs => rw [← hmk_xz]
    rw [← flatTorusMk_velocityLiftFlow hv s t (x₀ + z), ← flatTorusMk_velocityLiftFlow hv s t y₀]
    calc dist (FlatTorus.mk (velocityLiftFlow v hv s t (x₀ + z)))
            (FlatTorus.mk (velocityLiftFlow v hv s t y₀))
        ≤ dist (velocityLiftFlow v hv s t (x₀ + z)) (velocityLiftFlow v hv s t y₀) := by
          simpa using (lipschitzWith_one_flatTorusMk d).dist_le_mul _ _
      _ ≤ velocityFlowLipBoundAny v s t * dist (x₀ + z) y₀ :=
          dist_velocityLiftFlow_any_le hv s t (x₀ + z) y₀
      _ ≤ velocityFlowLipBoundAny v s t * (dist (FlatTorus.mk x₀) (FlatTorus.mk y₀) + ε) :=
          mul_le_mul_of_nonneg_left hx_dist.le (velocityFlowLipBoundAny_pos v s t).le
  have htend : Tendsto (fun ε : ℝ ↦
      velocityFlowLipBoundAny v s t * (dist (FlatTorus.mk x₀) (FlatTorus.mk y₀) + ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (velocityFlowLipBoundAny v s t * dist (FlatTorus.mk x₀) (FlatTorus.mk y₀))) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
  exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hbound))

/-- Spatial Lipschitz inequality for `velocityFlow` for all $s, t \in \mathbb{R}$. -/
theorem dist_velocityFlow_any_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x y : DomainType d k) :
    dist (velocityFlow v hv s t x) (velocityFlow v hv s t y) ≤
      velocityFlowLipBoundAny v s t * dist x y := by
  cases k
  exacts [dist_velocityLiftFlow_any_le hv s t x y, dist_velocityFlow_torus_any_le hv s t x y]

/-- Bundled `LipschitzWith` statement for `velocityFlow` for all $s, t \in \mathbb{R}$. -/
theorem lipschitzWith_velocityFlow_any {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) :
    LipschitzWith ⟨velocityFlowLipBoundAny v s t, (velocityFlowLipBoundAny_pos v s t).le⟩
      (velocityFlow v hv s t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ dist_velocityFlow_any_le hv s t x y

/-- Spatial Lipschitz inequality for `velocityFlow` on $s \le t$. -/
theorem dist_velocityFlow_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) (x y : DomainType d k) :
    dist (velocityFlow v hv s t x) (velocityFlow v hv s t y) ≤
      velocityFlowLipBound v s t * dist x y := by
  rw [← velocityFlowLipBoundAny_of_le v hst]
  exact dist_velocityFlow_any_le hv s t x y

/-- Bundled `LipschitzWith` statement for `velocityFlow` on $s \le t$. -/
theorem lipschitzWith_velocityFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) :
    LipschitzWith ⟨velocityFlowLipBound v s t, (velocityFlowLipBound_pos v s t).le⟩
      (velocityFlow v hv s t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ dist_velocityFlow_le hv hst x y

/-- Symmetric displacement bound
`dist (Φ^v_{s,t} x) x ≤ ∫_{min s t}^{max s t} ‖v_τ‖_∞ dτ` on $\Omega$. -/
theorem dist_velocityFlow_self_any_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (x : DomainType d k) :
    dist (velocityFlow v hv s t x) x ≤
      ∫ τ in min s t..max s t, velocitySupNorm v τ.toNNReal := by
  rcases domainMk_surjective d k x with ⟨x₀, rfl⟩
  rw [← domainMk_velocityLiftFlow]
  have hlip : dist (domainMk d k (velocityLiftFlow v hv s t x₀)) (domainMk d k x₀) ≤
      dist (velocityLiftFlow v hv s t x₀) x₀ := by
    simpa using (lipschitzWith_one_domainMk d k).dist_le_mul _ _
  exact hlip.trans (dist_velocityLiftFlow_self_any_le hv s t x₀)

/-- Displacement bound `dist (Φ^v_{s,t} x) x ≤ ∫_s^t ‖v_τ‖_∞ dτ` on $\Omega$. -/
theorem dist_velocityFlow_self_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) (x : DomainType d k) :
    dist (velocityFlow v hv s t x) x ≤ ∫ τ in s..t, velocitySupNorm v τ.toNNReal := by
  simpa [min_eq_left hst, max_eq_right hst] using dist_velocityFlow_self_any_le hv s t x

end Papers.arxiv_2501_18026

end
