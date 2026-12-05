module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.Defs
public import PaperLib.Geometry.ExteriorCalculus.HodgeStar
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.RepresentationTheory.SU2.LieAlgebra
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Yang-Mills Lagrangian Split, `L²` Decay Conditions, and Boundary Gauge Orbits

Formalization of Sections 3 and 3.1 of Borsboom and Posthuma (`arXiv:2502.16151v4`,
`SciPostversion2__1_.tex:238-302, 357`):

* `IsAdInvariantInnerProduct`, `exists_isAdInvariantInnerProduct`, `ymPointwiseInner`,
  `ymFormNormSq`, `ymLagrangian`: `Ad`-invariant inner products on `AdjointLieFiber IG G`,
  pointwise and `L²` norms, and the temporal-gauge Yang-Mills Lagrangian.
* `minkowskiActionDensity_split_temporalGauge`, `integral_minkowskiActionDensity_eq_ymLagrangian`,
  `line194_sign_discrepancy_u1_counterexample`: `3 + 1` temporal-gauge split in `(-, +, +, +)`
  signature and a `Circle` (`U(1)`) counterexample to the intermediate sign slip at
  `SciPostversion2__1_.tex:261` (formerly line 194 in the earlier preprint).
* `integrableOn_norm_rpow_tail`, `integrableOn_ymPointwiseInner_one_of_cartesian_decay`,
  `integrableOn_ymPointwiseInner_two_of_cartesian_decay`, `ymPointwiseInner_one_spherical`,
  `ymPointwiseInner_two_spherical`, `integrableOn_ymPointwiseInner_one_of_spherical_decay`,
  `integrableOn_ymPointwiseInner_two_of_spherical_decay`: radial, Cartesian, and spherical
  coordinate `L²` decay criteria on `Space3`.
* `boundaryCovariantDeriv`, `boundaryOrbitDifferential`,
  `nontrivial_range_boundaryOrbitDifferential`,
  `constGaugeConjugate_exp_invariant_iff_bracket_zero`, `su2_center_eq_bot`,
  `su2_constGaugeConjugate_invariant_iff_eq_zero`: boundary gauge-orbit tangent spaces on `S²`,
  global `Ad(G)`-invariance, and triviality of `SU(2)`-invariant boundary connections.
-/

public section

noncomputable section

open Bundle ExteriorCalculus Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Yang-Mills Inner Product, L² Norm, and 3+1 Temporal Gauge Split -/

section YangMillsLagrangian

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [CompleteSpace EG]

/-- A continuous bilinear form `κ` on `AdjointLieFiber IG G` is an `Ad`-invariant inner product
when it is symmetric, positive-definite, and invariant under the adjoint `G`-action. -/
def IsAdInvariantInnerProduct
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) : Prop :=
  (∀ x y, κ x y = κ y x) ∧ (∀ x, x ≠ 0 → 0 < κ x x) ∧
    (∀ (g : G) (x y : AdjointLieFiber IG G), κ (g • x) (g • y) = κ x y)

theorem isAdInvariantInnerProduct_iff
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) :
    IsAdInvariantInnerProduct κ ↔
      (∀ x y, κ x y = κ y x) ∧ (∀ x, x ≠ 0 → 0 < κ x x) ∧
        (∀ (g : G) (x y : AdjointLieFiber IG G), κ (g • x) (g • y) = κ x y) :=
  Iff.rfl

/-- Every compact Lie group admits a positive-definite `Ad`-invariant inner product on
`AdjointLieFiber IG G`, obtained by Haar averaging. -/
theorem exists_isAdInvariantInnerProduct [FiniteDimensional ℝ EG] [CompactSpace G] :
    ∃ κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ,
      IsAdInvariantInnerProduct κ := by
  let : T2Space G := IG.t2Space_of_lieGroup ∞
  let : NormedAddCommGroup (GroupLieAlgebra IG G) := inferInstanceAs (NormedAddCommGroup EG)
  let : NormedSpace ℝ (GroupLieAlgebra IG G) := inferInstanceAs (NormedSpace ℝ EG)
  let : IsNormableSpace ℝ (GroupLieAlgebra IG G) := inferInstanceAs (IsNormableSpace ℝ EG)
  obtain ⟨b, hsymm, hpos, hAd⟩ :=
    TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IG) (G := G)
  let e : AdjointLieFiber IG G →L[ℝ] GroupLieAlgebra IG G :=
    (AdjointLieFiber.toModelEquiv IG G).toContinuousLinearEquiv.toContinuousLinearMap
  have he (x : AdjointLieFiber IG G) : e x = x.val := AdjointLieFiber.toModelEquiv_apply x
  refine ⟨b.bilinearComp e e, fun x y ↦ ?_, fun x hx ↦ ?_, fun g x y ↦ ?_⟩
  · change b (e x) (e y) = b (e y) (e x); rw [he, he]; exact hsymm x.val y.val
  · change 0 < b (e x) (e x); rw [he]; exact hpos x.val fun h ↦ hx (AdjointLieFiber.ext h)
  · change b (e (g • x)) (e (g • y)) = b (e x) (e y)
    rw [he, he, he, he, AdjointLieFiber.val_gsmul, AdjointLieFiber.val_gsmul]
    exact hAd g x.val y.val

/-- Pointwise Euclidean inner product of `AdjointLieFiber`-valued `k`-forms on `Space3`. -/
def ymPointwiseInner
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (k : ℕ) (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) : ℝ :=
  ∑ s : Set.powersetCard (Fin 3) k,
    κ (η₁ (EuclideanSpace.basisFun (Fin 3) ℝ ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
      (η₂ (EuclideanSpace.basisFun (Fin 3) ℝ ∘ Set.powersetCard.ofFinEmbEquiv.symm s))

theorem ymPointwiseInner_def
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (k : ℕ) (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k η₁ η₂ =
      ∑ s : Set.powersetCard (Fin 3) k,
        κ (η₁ (EuclideanSpace.basisFun (Fin 3) ℝ ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
          (η₂ (EuclideanSpace.basisFun (Fin 3) ℝ ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) :=
  (rfl)

@[simp]
theorem ymPointwiseInner_zero_left
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) (k : ℕ)
    (η : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k 0 η = 0 := by simp [ymPointwiseInner]

@[simp]
theorem ymPointwiseInner_zero_right
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) (k : ℕ)
    (η : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k η 0 = 0 := by simp [ymPointwiseInner]

/-- Symmetry of `ymPointwiseInner` when `κ` is an `Ad`-invariant inner product. -/
theorem ymPointwiseInner_symm
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ) (k : ℕ)
    (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k η₁ η₂ = ymPointwiseInner κ k η₂ η₁ :=
  Finset.sum_congr rfl fun _ _ ↦ hκ.1 _ _

/-- Pointwise non-negativity of `ymPointwiseInner` on diagonal arguments. -/
theorem ymPointwiseInner_self_nonneg
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ) (k : ℕ)
    (η : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    0 ≤ ymPointwiseInner κ k η η := by
  refine Finset.sum_nonneg fun s _ ↦ ?_
  by_cases h : η (EuclideanSpace.basisFun (Fin 3) ℝ ∘ Set.powersetCard.ofFinEmbEquiv.symm s) = 0
  · simp [h]
  · exact (hκ.2.1 _ h).le

/-- Invariance of `ymPointwiseInner` under the fiberwise adjoint `G`-action. -/
theorem ymPointwiseInner_gsmul
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ) (k : ℕ) (g : G)
    (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k
        ((AdjointLieFiber.adjointCLM IG g).compContinuousAlternatingMap η₁)
        ((AdjointLieFiber.adjointCLM IG g).compContinuousAlternatingMap η₂) =
      ymPointwiseInner κ k η₁ η₂ := by
  simp only [ymPointwiseInner, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, AdjointLieFiber.adjointCLM_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ hκ.2.2 g _ _

private theorem sum_kappa_eq_sum_alternatingFormInner [FiniteDimensional ℝ EG]
    {ι : Type*} [Fintype ι]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (c : Module.Basis ι ℝ (AdjointLieFiber IG G)) (b : OrthonormalBasis (Fin 3) ℝ Space3)
    (k : ℕ) (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    (∑ s : Set.powersetCard (Fin 3) k,
      κ (η₁ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
        (η₂ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))) =
      ∑ i : ι, ∑ j : ι, κ (c i) (c j) *
        alternatingFormInner Space3 k
          (((c.coord i).toContinuousLinearMap).compContinuousAlternatingMap η₁)
          (((c.coord j).toContinuousLinearMap).compContinuousAlternatingMap η₂) := by
  have hexp (u v : AdjointLieFiber IG G) :
      κ u v = ∑ i : ι, ∑ j : ι, κ (c i) (c j) * (c.coord i u * c.coord j v) := by
    conv_lhs => rw [← c.sum_repr u, ← c.sum_repr v]
    simp only [Module.Basis.coord_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  conv_lhs => enter [2, s]; rw [hexp]
  simp_rw [alternatingFormInner_eq_sum b, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

open scoped EuclideanSpace in
/-- Expansion of `ymPointwiseInner` in any Lie algebra basis via `α ∧ ⋆β`. -/
theorem ymPointwiseInner_eq_sum_topFormCoeff_wedge_hodgeStar [FiniteDimensional ℝ EG]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ Space3)
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℝ (AdjointLieFiber IG G))
    (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k η₁ η₂ =
      ∑ a : ι, ∑ b : ι, κ (c a) (c b) *
        topFormCoeff (stdOrientation 3) hkl
          ((((c.coord a).toContinuousLinearMap).compContinuousAlternatingMap η₁).wedge
            ((stdOrientation 3).formHodgeStar hkl
              (((c.coord b).toContinuousLinearMap).compContinuousAlternatingMap η₂))) := by
  simp_rw [topFormCoeff_wedge_formHodgeStar]
  exact sum_kappa_eq_sum_alternatingFormInner κ c (EuclideanSpace.basisFun (Fin 3) ℝ) k η₁ η₂

/-- Independence of `ymPointwiseInner` from the choice of orthonormal basis of `Space3`. -/
theorem ymPointwiseInner_eq_sum_orthonormalBasis [FiniteDimensional ℝ EG]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space3)
    (k : ℕ) (η₁ η₂ : Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ k η₁ η₂ =
      ∑ s : Set.powersetCard (Fin 3) k,
        κ (η₁ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
          (η₂ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) :=
  let c := Module.finBasis ℝ (AdjointLieFiber IG G)
  (sum_kappa_eq_sum_alternatingFormInner κ c (EuclideanSpace.basisFun (Fin 3) ℝ) k η₁ η₂).trans
    (sum_kappa_eq_sum_alternatingFormInner κ c b k η₁ η₂).symm

/-- Explicit orthonormal-frame formula for `ymPointwiseInner` on `1`-forms. -/
theorem ymPointwiseInner_one_eq_sum [FiniteDimensional ℝ EG]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space3)
    (α₁ α₂ : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ 1 α₁ α₂ = ∑ i : Fin 3, κ (α₁ ![b i]) (α₂ ![b i]) := by
  rw [ymPointwiseInner_eq_sum_orthonormalBasis κ b, ← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv]
  let e : Fin 3 ≃ (Fin 1 ↪o Fin 3) :=
    { toFun := fun i ↦ OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b h ↦
        absurd (Subsingleton.elim a b ▸ h) (lt_irrefl _)
      invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext j; fin_cases j; rfl }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (b ∘ e i) = ![b i] := funext fun j ↦ by fin_cases j; rfl
  simp_rw [Equiv.symm_apply_apply, hfun]

private theorem powersetCard_three_two_sum
    (f : Fin 3 → Fin 3 → ℝ) (hf : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ s : Set.powersetCard (Fin 3) 2,
      f (Set.powersetCard.ofFinEmbEquiv.symm s 0)
        (Set.powersetCard.ofFinEmbEquiv.symm s 1)) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, f i j := by
  have hpair : (∑ i : Fin 3, ∑ j : Fin 3, f i j) = 2 * (f 0 1 + f 0 2 + f 1 2) := by
    simp only [Fin.sum_univ_three, hdiag 0, hdiag 1, hdiag 2, hf 1 0, hf 2 0, hf 2 1]; ring
  rw [hpair, ← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv]
  let mkE (a b : Fin 3) (hab : a < b) : Fin 2 ↪o Fin 3 :=
    OrderEmbedding.ofStrictMono ![a, b] fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  let eq3 : Fin 3 ≃ (Fin 2 ↪o Fin 3) :=
    { toFun := ![mkE 0 1 (by decide), mkE 0 2 (by decide), mkE 1 2 (by decide)]
      invFun := fun g ↦ if g 0 = 0 then (if g 1 = 1 then 0 else 1) else 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun g ↦ by
        apply RelEmbedding.ext; rw [Fin.forall_fin_two]
        have h01 : (g 0).val < (g 1).val := g.strictMono Fin.zero_lt_one
        have hlt1 : (g 1).val < 3 := (g 1).isLt
        dsimp; split_ifs with h0 h1
        · exact ⟨h0.symm, h1.symm⟩
        · have : (g 1).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
          have : (g 0).val = 0 := congrArg Fin.val h0
          exact ⟨h0.symm, (Fin.ext (by omega : (g 1).val = 2)).symm⟩
        · have : (g 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          exact ⟨(Fin.ext (by omega : (g 0).val = 1)).symm,
            (Fin.ext (by omega : (g 1).val = 2)).symm⟩ }
  rw [← Equiv.sum_comp eq3]; simp_rw [Equiv.symm_apply_apply, Fin.sum_univ_three]
  change f 0 1 + f 0 2 + f 1 2 = _; ring

/-- Explicit orthonormal-frame formula for `ymPointwiseInner` on `2`-forms:
`g_Σ(F₁, F₂) = (1 / 2) ∑_{i,j} κ(F₁(e_i, e_j), F₂(e_i, e_j))`. -/
theorem ymPointwiseInner_two_eq_half_sum [FiniteDimensional ℝ EG]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space3)
    (F₁ F₂ : Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G) :
    ymPointwiseInner κ 2 F₁ F₂ =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, κ (F₁ ![b i, b j]) (F₂ ![b i, b j]) := by
  rw [ymPointwiseInner_eq_sum_orthonormalBasis κ b]
  have hf_eq (s : Set.powersetCard (Fin 3) 2) :
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        ![b (Set.powersetCard.ofFinEmbEquiv.symm s 0),
          b (Set.powersetCard.ofFinEmbEquiv.symm s 1)] := by ext j; fin_cases j <;> rfl
  simp_rw [hf_eq]
  refine powersetCard_three_two_sum (fun i j ↦ κ (F₁ ![b i, b j]) (F₂ ![b i, b j]))
    (fun i j ↦ ?_) fun i ↦ ?_
  · have hsw : ![b i, b j] ∘ Equiv.swap (0 : Fin 2) 1 = ![b j, b i] := by ext a; fin_cases a <;> rfl
    have hsw1 : F₁ ![b j, b i] = -F₁ ![b i, b j] := by
      rw [← hsw]; exact F₁.map_swap _ Fin.zero_ne_one
    have hsw2 : F₂ ![b j, b i] = -F₂ ![b i, b j] := by
      rw [← hsw]; exact F₂.map_swap _ Fin.zero_ne_one
    have hneg : (-κ (F₁ ![b i, b j])) (F₂ ![b i, b j]) =
        -(κ (F₁ ![b i, b j]) (F₂ ![b i, b j])) := rfl
    rw [hsw1, hsw2, map_neg (κ (-F₁ ![b i, b j])), map_neg κ, hneg, neg_neg]
  · simp [F₁.map_eq_zero_of_eq ![b i, b i] (by simp) Fin.zero_ne_one]

/-- Squared `L²` norm `‖ω‖² = ∫_Σ g_Σ(ω, ω) dVol` of an `AdjointLieFiber`-valued `k`-form on
`Space3`. -/
def ymFormNormSq
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (k : ℕ) (η : Space3 → Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) : ℝ :=
  ∫ x : Space3, ymPointwiseInner κ k (η x) (η x)

theorem ymFormNormSq_def
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (k : ℕ) (η : Space3 → Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    ymFormNormSq κ k η = ∫ x : Space3, ymPointwiseInner κ k (η x) (η x) := (rfl)

/-- Non-negativity of `ymFormNormSq` for an `Ad`-invariant inner product `κ`. -/
theorem ymFormNormSq_nonneg
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ) (k : ℕ)
    (η : Space3 → Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) :
    0 ≤ ymFormNormSq κ k η :=
  integral_nonneg fun x ↦ ymPointwiseInner_self_nonneg hκ k (η x)

/-- Temporal-gauge Yang-Mills Lagrangian `ℒ(A, α) = (1/2)‖α‖² - (1/2)‖F‖²`. -/
def ymLagrangian
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G) : ℝ :=
  (1 / 2 : ℝ) * ymFormNormSq κ 1 α - (1 / 2 : ℝ) * ymFormNormSq κ 2 F

theorem ymLagrangian_def
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G) :
    ymLagrangian κ α F = (1 / 2 : ℝ) * ymFormNormSq κ 1 α - (1 / 2 : ℝ) * ymFormNormSq κ 2 F :=
  (rfl)

/-- Minkowski metric diagonal entries in `(-, +, +, +)` signature. -/
def minkowskiEta : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- Covariant Yang-Mills action density `-(1/4) Tr(F_{μν} F^{μν})` in `(-, +, +, +)` signature. -/
def minkowskiActionDensity
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (F4 : Fin 4 → Fin 4 → AdjointLieFiber IG G) : ℝ :=
  -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    minkowskiEta μ * minkowskiEta ν * κ (F4 μ ν) (F4 μ ν)

/-- Pointwise `3 + 1` temporal-gauge split in `(-, +, +, +)` signature: for antisymmetric `F4`
with `F_{0i} = \dot{A}_i` and spatial curvature `F_{ij}`,
`-(1/4) Tr(F_{μν} F^{μν}) = (1/4)(2 \dot{A}_i \dot{A}^i - F_{ij} F^{ij})
 = (1/2) g_Σ(\dot{A}, \dot{A}) - (1/2) g_Σ(F, F)`. -/
theorem minkowskiActionDensity_split_temporalGauge [FiniteDimensional ℝ EG]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (F4 : Fin 4 → Fin 4 → AdjointLieFiber IG G)
    (hantisym : ∀ μ ν, F4 μ ν = -F4 ν μ)
    (α : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (h0i : ∀ i : Fin 3, F4 0 i.succ = α ![EuclideanSpace.basisFun (Fin 3) ℝ i])
    (hij : ∀ i j : Fin 3,
      F4 i.succ j.succ = F ![EuclideanSpace.basisFun (Fin 3) ℝ i,
        EuclideanSpace.basisFun (Fin 3) ℝ j]) :
    minkowskiActionDensity κ F4 =
      (1 / 4 : ℝ) * (2 * ∑ i : Fin 3,
        κ (α ![EuclideanSpace.basisFun (Fin 3) ℝ i]) (α ![EuclideanSpace.basisFun (Fin 3) ℝ i]) -
        ∑ i : Fin 3, ∑ j : Fin 3,
          κ (F ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])
            (F ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])) ∧
    minkowskiActionDensity κ F4 =
      (1 / 2 : ℝ) * ymPointwiseInner κ 1 α α - (1 / 2 : ℝ) * ymPointwiseInner κ 2 F F := by
  have h00 : F4 0 0 = 0 := (smul_eq_zero.mp (show (2 : ℝ) • F4 0 0 = 0 by
    rw [two_smul]; nth_rw 2 [hantisym 0 0]; exact add_neg_cancel _)).resolve_left two_ne_zero
  have hi0 (i : Fin 3) : κ (F4 i.succ 0) (F4 i.succ 0) = κ (F4 0 i.succ) (F4 0 i.succ) := by
    rw [hantisym i.succ 0, map_neg, map_neg, neg_apply, neg_neg]
  have heta (i : Fin 3) : minkowskiEta i.succ = 1 := by fin_cases i <;> rfl
  have hsplit : minkowskiActionDensity κ F4 =
      (1 / 4 : ℝ) * (2 * ∑ i : Fin 3,
        κ (α ![EuclideanSpace.basisFun (Fin 3) ℝ i]) (α ![EuclideanSpace.basisFun (Fin 3) ℝ i]) -
        ∑ i : Fin 3, ∑ j : Fin 3,
          κ (F ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])
            (F ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])) := by
    rw [minkowskiActionDensity, Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]
    simp only [h00, hi0, h0i, hij, heta, show minkowskiEta 0 = -1 from rfl, map_zero, mul_zero,
      zero_add, mul_one, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
    ring
  refine ⟨hsplit, ?_⟩
  rw [hsplit, ymPointwiseInner_one_eq_sum κ (EuclideanSpace.basisFun (Fin 3) ℝ) α α,
    ymPointwiseInner_two_eq_half_sum κ (EuclideanSpace.basisFun (Fin 3) ℝ) F F]; ring

/-- Integrating the `3 + 1` temporal-gauge action density over `Space3` yields `ymLagrangian`. -/
theorem integral_minkowskiActionDensity_eq_ymLagrangian [FiniteDimensional ℝ EG]
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (F4 : Space3 → Fin 4 → Fin 4 → AdjointLieFiber IG G)
    (hantisym : ∀ x μ ν, F4 x μ ν = -F4 x ν μ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (h0i : ∀ x (i : Fin 3), F4 x 0 i.succ = α x ![EuclideanSpace.basisFun (Fin 3) ℝ i])
    (hij : ∀ x (i j : Fin 3),
      F4 x i.succ j.succ = F x ![EuclideanSpace.basisFun (Fin 3) ℝ i,
        EuclideanSpace.basisFun (Fin 3) ℝ j])
    (hα : Integrable (fun x ↦ ymPointwiseInner κ 1 (α x) (α x)))
    (hF : Integrable (fun x ↦ ymPointwiseInner κ 2 (F x) (F x))) :
    (∫ x : Space3, minkowskiActionDensity κ (F4 x)) = ymLagrangian κ α F := by
  have heq : (fun x : Space3 ↦ minkowskiActionDensity κ (F4 x)) = fun x ↦
      (1 / 2 : ℝ) * ymPointwiseInner κ 1 (α x) (α x) -
        (1 / 2 : ℝ) * ymPointwiseInner κ 2 (F x) (F x) :=
    funext fun x ↦ (minkowskiActionDensity_split_temporalGauge κ (F4 x) (hantisym x)
      (α x) (F x) (h0i x) (hij x)).2
  rw [heq, integral_sub (hα.const_mul _) (hF.const_mul _), integral_const_mul,
    integral_const_mul, ymLagrangian_def, ymFormNormSq_def, ymFormNormSq_def]

/-! #### Counterexample to the Coordinate-Split Sign Flip -/

/-- Canonical positive-definite `Ad`-invariant inner product on `AdjointLieFiber (𝓡 1) Circle`. -/
def circleAdInvariantInner :
    AdjointLieFiber (𝓡 1) Circle →L[ℝ] AdjointLieFiber (𝓡 1) Circle →L[ℝ] ℝ :=
  (innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))).bilinearComp
    (AdjointLieFiber.toModelEquiv (𝓡 1) Circle).toContinuousLinearEquiv.toContinuousLinearMap
    (AdjointLieFiber.toModelEquiv (𝓡 1) Circle).toContinuousLinearEquiv.toContinuousLinearMap

private theorem circle_gsmul_eq_self (g : Circle) (x : AdjointLieFiber (𝓡 1) Circle) :
    g • x = x := by
  apply AdjointLieFiber.ext
  rw [AdjointLieFiber.val_gsmul, TauCeti.Lie.adjointContinuousLinearMap_apply]
  have hconj : (TauCeti.Lie.conjDiffeomorph (I := 𝓡 1) (n := 1) g : Circle → Circle) = id := by
    funext h; simp
  rw [mfderiv_congr hconj, mfderiv_id]; rfl

/-- `circleAdInvariantInner` is a positive-definite `Ad`-invariant inner product on `𝔲(1)`. -/
theorem isAdInvariantInnerProduct_circleAdInvariantInner :
    IsAdInvariantInnerProduct circleAdInvariantInner :=
  ⟨fun _ _ ↦ by simp [circleAdInvariantInner, ContinuousLinearMap.bilinearComp_apply,
      real_inner_comm],
   fun _ hx ↦ by simpa [circleAdInvariantInner, ContinuousLinearMap.bilinearComp_apply] using
      real_inner_self_pos.mpr fun h ↦ hx (AdjointLieFiber.ext_asModel h),
   fun _ _ _ ↦ by simp [circle_gsmul_eq_self]⟩

/-- Unit generator of `AdjointLieFiber (𝓡 1) Circle`. -/
def u1Generator : AdjointLieFiber (𝓡 1) Circle := ⟨EuclideanSpace.single 0 (1 : ℝ)⟩

/-- `u1Generator` has unit norm with respect to `circleAdInvariantInner`. -/
theorem u1Generator_inner_self : circleAdInvariantInner u1Generator u1Generator = 1 := by
  rw [circleAdInvariantInner, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    AdjointLieFiber.toModelEquiv_apply]
  change ⟪u1Generator.asModel, u1Generator.asModel⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq,
    show ‖u1Generator.asModel‖ = 1 by change ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1; simp,
    one_pow]

/-- Temporal-gauge `U(1)` (`Circle`) potential path `A(t, x) = d(t exp(-‖x‖²)) ⊗ ξ₀`,
satisfying `A₀ = 0`, `F_{ij} = 0`, and nonzero `L²` electric velocity. -/
def u1TemporalGaugePath (t : ℝ) (x : Space3) :
    Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber (𝓡 1) Circle :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Space3 (AdjointLieFiber (𝓡 1) Circle) 0
    ((fderiv ℝ (fun y : Space3 ↦ t * Real.exp (-‖y‖ ^ 2)) x).smulRight u1Generator)

/-- Spatial velocity `α(x) = ∂_t|_{t=0} A(t, x) = d(exp(-‖x‖²)) ⊗ ξ₀` of `u1TemporalGaugePath`. -/
def u1TemporalGaugeVel (x : Space3) :
    Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber (𝓡 1) Circle :=
  u1TemporalGaugePath 1 x

private lemma u1TemporalGaugeVel_apply_basis (y : Space3) (k : Fin 3) :
    u1TemporalGaugeVel y ![EuclideanSpace.basisFun (Fin 3) ℝ k] =
      (-2 * Real.exp (-‖y‖ ^ 2) * y k) • u1Generator := by
  have h1 : HasFDerivAt (fun z : Space3 ↦ -‖z‖ ^ 2) (-((2 : ℝ) • innerSL ℝ y)) y := by
    convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.neg using 1; ext v; simp [smul_eq_mul]
  have hfd : HasFDerivAt (fun z : Space3 ↦ (1 : ℝ) * Real.exp (-‖z‖ ^ 2))
      ((-2 * Real.exp (-‖y‖ ^ 2)) • innerSL ℝ y) y := by
    have h0 := ((Real.hasDerivAt_exp (-‖y‖ ^ 2)).comp_hasFDerivAt y h1).const_mul (1 : ℝ)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change (1 : ℝ) * (Real.exp (-‖y‖ ^ 2) * -(2 * ⟪y, v⟫)) = (-2 * Real.exp (-‖y‖ ^ 2)) * ⟪y, v⟫
    ring
  simp only [u1TemporalGaugeVel, u1TemporalGaugePath,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, hfd.fderiv, Matrix.cons_val_zero,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm, EuclideanSpace.basisFun_inner]

/-- For the temporal-gauge `U(1)` perturbation `u1TemporalGaugePath` with `F_{ij} = 0` and nonzero
`L²` velocity `α = u1TemporalGaugeVel`, the covariant action integral equals `ymLagrangian > 0`,
whereas the sign-flipped coordinate integrand `(1/4)(-2 \dot{A}_i \dot{A}^i - F_{ij} F^{ij})`
integrates to `-ymLagrangian < 0`. -/
theorem line194_sign_discrepancy_u1_counterexample :
    let κ := circleAdInvariantInner
    let α := u1TemporalGaugeVel
    let F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber (𝓡 1) Circle := 0
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let F4 : Space3 → Fin 4 → Fin 4 → AdjointLieFiber (𝓡 1) Circle := fun x ↦
      Fin.cases (Fin.cases 0 (fun j ↦ α x ![e j]))
        (fun i ↦ Fin.cases (-(α x ![e i])) (fun _ ↦ 0))
    let line194Integrand : Space3 → ℝ := fun x ↦
      (1 / 4 : ℝ) * (-2 * ∑ i : Fin 3, κ (α x ![e i]) (α x ![e i]) -
        ∑ i : Fin 3, ∑ j : Fin 3, κ (F x ![e i, e j]) (F x ![e i, e j]))
    Integrable (fun x ↦ ymPointwiseInner κ 1 (α x) (α x)) ∧
    (∫ x : Space3, minkowskiActionDensity κ (F4 x)) = ymLagrangian κ α F ∧
    (∫ x : Space3, line194Integrand x) < 0 ∧
    0 < ymLagrangian κ α F ∧
    (∫ x : Space3, line194Integrand x) ≠ ymLagrangian κ α F := by
  intro κ α F e F4 line194Integrand
  have hnorm_formula (x : Space3) :
      ymPointwiseInner κ 1 (α x) (α x) = 4 * ‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2) := by
    rw [ymPointwiseInner_one_eq_sum κ e (α x) (α x)]
    have hterm (i : Fin 3) :
        κ (α x ![e i]) (α x ![e i]) = 4 * Real.exp (-2 * ‖x‖ ^ 2) * (x i) ^ 2 := by
      simp only [κ, α, e, u1TemporalGaugeVel_apply_basis, map_smul, smul_apply,
        u1Generator_inner_self, smul_eq_mul, mul_one]
      rw [show (-2 * Real.exp (-‖x‖ ^ 2) * x i) * (-2 * Real.exp (-‖x‖ ^ 2) * x i) =
          4 * (Real.exp (-‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2)) * (x i) ^ 2 by ring,
        ← Real.exp_add, show -‖x‖ ^ 2 + -‖x‖ ^ 2 = -2 * ‖x‖ ^ 2 by ring]
    simp_rw [hterm, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : Fin 3, (x i) ^ 2 = ∑ i : Fin 3, ‖x i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]; ring
  have hcont : Continuous (fun x : Space3 ↦ ymPointwiseInner κ 1 (α x) (α x)) := by
    simp_rw [hnorm_formula]; fun_prop
  have hdom (x : Space3) :
      ‖ymPointwiseInner κ 1 (α x) (α x)‖ ≤ 32 * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    rw [hnorm_formula, Real.norm_of_nonneg (by positivity)]
    set u := ‖x‖ ^ 2; have hu : 0 ≤ u := sq_nonneg _
    have hexp1 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have hexp3 : (1 + u / 2) ^ 3 ≤ Real.exp (2 * u) := by
      calc (1 + u / 2) ^ 3 ≤ Real.exp (u / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hexp1 3
        _ = Real.exp ((3 : ℕ) * (u / 2)) := (Real.exp_nat_mul (u / 2) 3).symm
        _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by norm_num; linarith)
    have hpoly : u * (1 + u) ^ 2 ≤ 8 * (1 + u / 2) ^ 3 := by nlinarith [sq_nonneg u]
    rw [show (-(4 : ℝ) / 2) = (-2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_two, show (-2 * u : ℝ) = -(2 * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    calc 4 * u * (1 + u) ^ 2 = 4 * (u * (1 + u) ^ 2) := by ring
      _ ≤ 4 * (8 * (1 + u / 2) ^ 3) := by linarith
      _ = 32 * (1 + u / 2) ^ 3 := by ring
      _ ≤ 32 * Real.exp (2 * u) := by nlinarith
  have hα : Integrable (fun x : Space3 ↦ ymPointwiseInner κ 1 (α x) (α x)) :=
    ((integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
      (by norm_num [finrank_euclideanSpace_fin])).const_mul 32).mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (hdom x).trans (le_abs_self _))
  have hantisym : ∀ x μ ν, F4 x μ ν = -F4 x ν μ := fun x μ ν ↦ by
    revert μ ν; rw [Fin.forall_fin_succ]
    refine ⟨?_, fun i ↦ ?_⟩ <;>
      (rw [Fin.forall_fin_succ]; exact ⟨by simp [F4], fun _ ↦ by simp [F4]⟩)
  have hsplit := integral_minkowskiActionDensity_eq_ymLagrangian κ F4 hantisym α F
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp [F4, F]) hα (by simp [F])
  have hym_pos : 0 < ymLagrangian κ α F := by
    rw [ymLagrangian_def, show ymFormNormSq κ 2 F = 0 by simp [ymFormNormSq_def, F],
      mul_zero, sub_zero, ymFormNormSq_def]
    refine mul_pos (by norm_num) ((integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ ymPointwiseInner_self_nonneg
        isAdInvariantInnerProduct_circleAdInvariantInner 1 (α x)) hα).mpr
      (hcont.isOpen_support.measure_pos volume ⟨e 0, ?_⟩))
    rw [Function.mem_support, hnorm_formula, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0]
    positivity
  have hline_eq : (∫ x : Space3, line194Integrand x) = -ymLagrangian κ α F := by
    have hfun : line194Integrand = fun x ↦ -(1 / 2 : ℝ) * ymPointwiseInner κ 1 (α x) (α x) := by
      funext x; simp only [line194Integrand, F, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
        map_zero, Finset.sum_const_zero, sub_zero, ← ymPointwiseInner_one_eq_sum κ e]; ring
    rw [hfun, integral_const_mul, ymLagrangian_def,
      show ymFormNormSq κ 2 F = 0 by simp [ymFormNormSq_def, F], mul_zero, sub_zero,
      ymFormNormSq_def]; ring
  refine ⟨hα, hsplit, ?_, hym_pos, ?_⟩ <;> (rw [hline_eq]; linarith)

end YangMillsLagrangian

/-! ### L² Integrability and Cartesian vs. Spherical Decay Bounds -/

section RadialAndCoordinateDecay

/-- Radial tail integrability on `Space3 = ℝ³`: `‖x‖ ^ (-3 - ε)` is integrable on `{1 ≤ ‖x‖}`
for every `0 < ε`. -/
theorem integrableOn_norm_rpow_tail {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : Space3 ↦ ‖x‖ ^ (-(3 : ℝ) - ε)) {x : Space3 | 1 ≤ ‖x‖} := by
  have hcomp : IntegrableOn (fun x : Space3 ↦ ‖x‖ ^ (-(3 : ℝ) - ε))
      (Metric.closedBall (0 : Space3) (1 / 2))ᶜ := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num)]
    norm_num [finrank_euclideanSpace_fin]; linarith
  refine hcomp.mono_set fun x hx ↦ ?_
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  have hx' : 1 ≤ ‖x‖ := hx; linarith

/-- Any measurable function on `Space3` bounded by `C * ‖x‖ ^ (-3 - ε)` on `{1 ≤ ‖x‖}` (`0 < ε`)
is `IntegrableOn` `{1 ≤ ‖x‖}`. -/
theorem integrableOn_of_norm_le_rpow_tail {f : Space3 → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hf : AEStronglyMeasurable f (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) - ε)) :
    IntegrableOn f {x : Space3 | 1 ≤ ‖x‖} := by
  refine Integrable.mono ((integrableOn_norm_rpow_tail hε).const_mul C) hf ?_
  rw [ae_restrict_iff' (isClosed_le continuous_const continuous_norm).measurableSet]
  exact Filter.Eventually.of_forall fun x hx ↦ (hbound x hx).trans (le_abs_self _)

/-- A non-negative measurable function on `Space3` bounded by `C * ‖x‖ ^ (-3 - ε)` on `{1 ≤ ‖x‖}`
(`0 < ε`) is `IntegrableOn` `{1 ≤ ‖x‖}`. -/
theorem integrableOn_of_nonneg_le_rpow_tail {f : Space3 → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hf : AEStronglyMeasurable f (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    (hnonneg : ∀ x : Space3, 1 ≤ ‖x‖ → 0 ≤ f x)
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ → f x ≤ C * ‖x‖ ^ (-(3 : ℝ) - ε)) :
    IntegrableOn f {x : Space3 | 1 ≤ ‖x‖} :=
  integrableOn_of_norm_le_rpow_tail hε hf fun x hx ↦ by
    rw [Real.norm_of_nonneg (hnonneg x hx)]; exact hbound x hx

private lemma integrable_of_continuous_of_integrableOn_tail {f : Space3 → ℝ}
    (hcont : Continuous f) (htail : IntegrableOn f {x : Space3 | 1 ≤ ‖x‖} volume) :
    Integrable f := by
  have hunion : Metric.closedBall (0 : Space3) 1 ∪ {x : Space3 | 1 ≤ ‖x‖} = univ := by
    ext x; simp only [mem_union, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq,
      mem_univ, iff_true]; exact le_total ‖x‖ 1
  rw [← integrableOn_univ, ← hunion]
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).union htail

/-- A continuous function on `Space3` with `O(r ^ (-3 - ε))` radial decay (`0 < ε`) is globally
`Integrable` on `Space3`. -/
theorem integrable_of_continuous_of_norm_le_rpow_tail {f : Space3 → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hcont : Continuous f)
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) - ε)) :
    Integrable f :=
  integrable_of_continuous_of_integrableOn_tail hcont
    (integrableOn_of_norm_le_rpow_tail hε hcont.aestronglyMeasurable hbound)

section CartesianAndSphericalDecay

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]

omit [FiniteDimensional ℝ EG] in
private lemma kappa_self_rpow_le (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    {v : AdjointLieFiber IG G} {A r p : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ A * r ^ p) :
    κ v v ≤ ‖κ‖ * A ^ 2 * r ^ (2 * p) := by
  have h1 : κ v v ≤ ‖κ‖ * ‖v‖ ^ 2 := by
    rw [sq, ← mul_assoc]; exact (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm₂ κ v v)
  have h2 : ‖v‖ ^ 2 ≤ A ^ 2 * r ^ (2 * p) :=
    (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast (r ^ p) 2, ← Real.rpow_mul hr.le]; ring)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg κ))).trans_eq (by ring)

/-- Cartesian decay bound for `1`-forms: if each Cartesian component `α_i(x)` satisfies
`‖α_i(x)‖ ≤ C * ‖x‖ ^ (-3/2 - ε)` for `1 ≤ ‖x‖`, then
`g_Σ(α(x), α(x)) ≤ 3 * ‖κ‖ * C² * ‖x‖ ^ (-3 - 2ε)`. -/
theorem ymPointwiseInner_one_le_of_cartesian_decay
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G) {C ε : ℝ}
    (hα : ∀ (x : Space3) (i : Fin 3), 1 ≤ ‖x‖ →
      ‖α x ![EuclideanSpace.basisFun (Fin 3) ℝ i]‖ ≤ C * ‖x‖ ^ (-(3 / 2 : ℝ) - ε))
    {x : Space3} (hx : 1 ≤ ‖x‖) :
    ymPointwiseInner κ 1 (α x) (α x) ≤ 3 * ‖κ‖ * C ^ 2 * ‖x‖ ^ (-(3 : ℝ) - 2 * ε) := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hexp : 2 * (-(3 / 2 : ℝ) - ε) = -(3 : ℝ) - 2 * ε := by ring
  rw [ymPointwiseInner_one_eq_sum κ (EuclideanSpace.basisFun (Fin 3) ℝ) (α x) (α x)]
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦
    hexp ▸ kappa_self_rpow_le κ hxpos (hα x i hx)).trans_eq (by simp; ring)

/-- Cartesian `O(r ^ (-3/2 - ε))` decay (`0 < ε`) implies `L²` tail integrability for `1`-forms. -/
theorem integrableOn_ymPointwiseInner_one_of_cartesian_decay
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (hmeas : AEStronglyMeasurable (fun x ↦ ymPointwiseInner κ 1 (α x) (α x))
      (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    {C ε : ℝ} (hε : 0 < ε)
    (hα : ∀ (x : Space3) (i : Fin 3), 1 ≤ ‖x‖ →
      ‖α x ![EuclideanSpace.basisFun (Fin 3) ℝ i]‖ ≤ C * ‖x‖ ^ (-(3 / 2 : ℝ) - ε)) :
    IntegrableOn (fun x ↦ ymPointwiseInner κ 1 (α x) (α x)) {x : Space3 | 1 ≤ ‖x‖} :=
  integrableOn_of_nonneg_le_rpow_tail (by positivity : 0 < 2 * ε) hmeas
    (fun x _ ↦ ymPointwiseInner_self_nonneg hκ 1 (α x))
    (fun _ hx ↦ ymPointwiseInner_one_le_of_cartesian_decay κ α hα hx)

/-- Cartesian decay bound for `2`-forms: if each Cartesian component `F_{ij}(x)` satisfies
`‖F_{ij}(x)‖ ≤ C * ‖x‖ ^ (-3/2 - ε)` for `1 ≤ ‖x‖`, then
`g_Σ(F(x), F(x)) ≤ (9 / 2) * ‖κ‖ * C² * ‖x‖ ^ (-3 - 2ε)`. -/
theorem ymPointwiseInner_two_le_of_cartesian_decay
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G) {C ε : ℝ}
    (hF : ∀ (x : Space3) (i j : Fin 3), 1 ≤ ‖x‖ →
      ‖F x ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j]‖ ≤
        C * ‖x‖ ^ (-(3 / 2 : ℝ) - ε))
    {x : Space3} (hx : 1 ≤ ‖x‖) :
    ymPointwiseInner κ 2 (F x) (F x) ≤ (9 / 2 : ℝ) * ‖κ‖ * C ^ 2 * ‖x‖ ^ (-(3 : ℝ) - 2 * ε) := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hexp : 2 * (-(3 / 2 : ℝ) - ε) = -(3 : ℝ) - 2 * ε := by ring
  rw [ymPointwiseInner_two_eq_half_sum κ (EuclideanSpace.basisFun (Fin 3) ℝ) (F x) (F x)]
  have hsum := Finset.sum_le_card_nsmul Finset.univ _
    (3 * (‖κ‖ * C ^ 2 * ‖x‖ ^ (-(3 : ℝ) - 2 * ε))) fun i _ ↦
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦
        hexp ▸ kappa_self_rpow_le κ hxpos (hF x i j hx)).trans_eq (by simp)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith

/-- Cartesian `O(r ^ (-3/2 - ε))` decay (`0 < ε`) implies `L²` tail integrability for `2`-forms. -/
theorem integrableOn_ymPointwiseInner_two_of_cartesian_decay
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (hmeas : AEStronglyMeasurable (fun x ↦ ymPointwiseInner κ 2 (F x) (F x))
      (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    {C ε : ℝ} (hε : 0 < ε)
    (hF : ∀ (x : Space3) (i j : Fin 3), 1 ≤ ‖x‖ →
      ‖F x ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j]‖ ≤
        C * ‖x‖ ^ (-(3 / 2 : ℝ) - ε)) :
    IntegrableOn (fun x ↦ ymPointwiseInner κ 2 (F x) (F x)) {x : Space3 | 1 ≤ ‖x‖} :=
  integrableOn_of_nonneg_le_rpow_tail (by positivity : 0 < 2 * ε) hmeas
    (fun x _ ↦ ymPointwiseInner_self_nonneg hκ 2 (F x))
    (fun _ hx ↦ ymPointwiseInner_two_le_of_cartesian_decay κ F hF hx)

/-! #### Spherical Coordinate Metric Weights -/

/-- Spherical coordinate parametrization `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphPoint (r θ φ : ℝ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem sphPoint_def (r θ φ : ℝ) :
    sphPoint r θ φ = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := (rfl)

/-- Unit radial vector `e_r = ∂_r` in spherical coordinates. -/
def sphRadialVec (θ φ : ℝ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem sphRadialVec_def (θ φ : ℝ) :
    sphRadialVec θ φ = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := (rfl)

/-- Unit polar vector `e_θ = r⁻¹ ∂_θ` in spherical coordinates. -/
def sphThetaVec (θ φ : ℝ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

theorem sphThetaVec_def (θ φ : ℝ) :
    sphThetaVec θ φ = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := (rfl)

/-- Unit azimuthal vector `e_φ = (r sin θ)⁻¹ ∂_φ` in spherical coordinates. -/
def sphPhiVec (φ : ℝ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-Real.sin φ, Real.cos φ, 0]

theorem sphPhiVec_def (φ : ℝ) :
    sphPhiVec φ =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-Real.sin φ, Real.cos φ, 0] := (rfl)

/-- The spherical frame `(e_r, e_θ, e_φ)` is orthonormal everywhere on `Space3`. -/
theorem orthonormal_sphFrame (θ φ : ℝ) :
    Orthonormal ℝ ![sphRadialVec θ φ, sphThetaVec θ φ, sphPhiVec φ] := by
  have h3 (a b c d e f : ℝ) : ⟪(EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c],
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![d, e, f]⟫_ℝ = a * d + b * e + c * f := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [sphRadialVec, sphThetaVec, sphPhiVec, h3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals ring
  · linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq θ
  · linear_combination Real.cos θ * Real.sin θ * Real.cos_sq_add_sin_sq φ
  · linear_combination Real.sin θ * Real.cos θ * Real.cos_sq_add_sin_sq φ
  · linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ
  · exact Real.sin_sq_add_cos_sq φ

/-- Moving orthonormal spherical frame `(e_r, e_θ, e_φ)` on `Space3`. -/
def sphOrthonormalBasis (θ φ : ℝ) : OrthonormalBasis (Fin 3) ℝ Space3 :=
  OrthonormalBasis.mk (orthonormal_sphFrame θ φ)
    ((orthonormal_sphFrame θ φ).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

@[simp]
theorem sphOrthonormalBasis_zero (θ φ : ℝ) : sphOrthonormalBasis θ φ 0 = sphRadialVec θ φ := by
  simp [sphOrthonormalBasis, OrthonormalBasis.coe_mk]

@[simp]
theorem sphOrthonormalBasis_one (θ φ : ℝ) : sphOrthonormalBasis θ φ 1 = sphThetaVec θ φ := by
  simp [sphOrthonormalBasis, OrthonormalBasis.coe_mk]

@[simp]
theorem sphOrthonormalBasis_two (θ φ : ℝ) : sphOrthonormalBasis θ φ 2 = sphPhiVec φ := by
  simp [sphOrthonormalBasis, OrthonormalBasis.coe_mk]

private lemma hasDerivAt_vec3 {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a s, b s, c s])
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![a', b', c']) t := by
  have hsum (x y z : ℝ) : (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z] =
      x • EuclideanSpace.single (0 : Fin 3) 1 + y • EuclideanSpace.single (1 : Fin 3) 1 +
      z • EuclideanSpace.single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
  simp_rw [hsum]; exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

/-- Radial partial derivative `∂_r sphPoint = e_r`. -/
theorem hasDerivAt_sphPoint_r (r θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphPoint t θ φ) (sphRadialVec θ φ) r :=
  (hasDerivAt_vec3 (((hasDerivAt_id r).mul_const _).mul_const _)
    (((hasDerivAt_id r).mul_const _).mul_const _)
    ((hasDerivAt_id r).mul_const _)).congr_deriv (by simp [sphRadialVec])

/-- Polar partial derivative `∂_θ sphPoint = r • e_θ`. -/
theorem hasDerivAt_sphPoint_theta (r θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphPoint r t φ) (r • sphThetaVec θ φ) θ := by
  refine (hasDerivAt_vec3 (((Real.hasDerivAt_sin θ).const_mul r).mul_const _)
    (((Real.hasDerivAt_sin θ).const_mul r).mul_const _)
    ((Real.hasDerivAt_cos θ).const_mul r)).congr_deriv ?_
  ext i; fin_cases i <;> simp [sphThetaVec] <;> ring

/-- Azimuthal partial derivative `∂_φ sphPoint = (r sin θ) • e_φ`. -/
theorem hasDerivAt_sphPoint_phi (r θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphPoint r θ t) ((r * Real.sin θ) • sphPhiVec φ) φ := by
  refine (hasDerivAt_vec3 ((Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ))
    ((Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ))
    (hasDerivAt_const φ (r * Real.cos θ))).congr_deriv ?_
  ext i; fin_cases i <;> simp [sphPhiVec]

omit [FiniteDimensional ℝ EG] in
private lemma alt1_smul (α : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G) (c : ℝ) (v : Space3) :
    α ![c • v] = c • α ![v] := by
  have h1 : (![c • v] : Fin 1 → Space3) = Function.update ![v] 0 (c • v) := by
    ext i; fin_cases i; rfl
  have h0 : Function.update ![v] 0 v = ![v] := by ext i; fin_cases i; rfl
  rw [h1, α.map_update_smul, h0]

omit [FiniteDimensional ℝ EG] in
private lemma alt2_smul_both (F : Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G) (a b : ℝ)
    (v w : Space3) : F ![a • v, b • w] = (a * b) • F ![v, w] := by
  have h1 : (![a • v, b • w] : Fin 2 → Space3) = Function.update ![v, b • w] 0 (a • v) := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![v, b • w] 0 v = Function.update ![v, w] 1 (b • w) := by
    ext i; fin_cases i <;> rfl
  have h3 : Function.update ![v, w] 1 w = ![v, w] := by ext i; fin_cases i <;> rfl
  rw [h1, F.map_update_smul, h2, F.map_update_smul, h3, smul_smul]

private lemma rpow_neg_two_eq (a : ℝ) : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl

/-- Spherical metric formula for `1`-forms when `r ≠ 0` and `sin θ ≠ 0`:
`g_Σ(α, α) = κ(α_r, α_r) + r⁻² κ(α_θ, α_θ) + (r sin θ)⁻² κ(α_φ, α_φ)`. -/
theorem ymPointwiseInner_one_spherical
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (α : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    {r θ φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let dr := deriv (fun t ↦ sphPoint t θ φ) r
    let dθ := deriv (fun t ↦ sphPoint r t φ) θ
    let dφ := deriv (fun t ↦ sphPoint r θ t) φ
    ymPointwiseInner κ 1 α α =
      κ (α ![dr]) (α ![dr]) + r ^ (-2 : ℝ) * κ (α ![dθ]) (α ![dθ]) +
        (r * Real.sin θ) ^ (-2 : ℝ) * κ (α ![dφ]) (α ![dφ]) := by
  intro dr dθ dφ
  rw [ymPointwiseInner_one_eq_sum κ (sphOrthonormalBasis θ φ) α α, Fin.sum_univ_three]
  have hrs : r * Real.sin θ ≠ 0 := mul_ne_zero hr hsin
  simp only [sphOrthonormalBasis_zero, sphOrthonormalBasis_one, sphOrthonormalBasis_two, dr, dθ,
    dφ, (hasDerivAt_sphPoint_r r θ φ).deriv, (hasDerivAt_sphPoint_theta r θ φ).deriv,
    (hasDerivAt_sphPoint_phi r θ φ).deriv, alt1_smul, map_smul, smul_apply, smul_eq_mul,
    rpow_neg_two_eq]
  field_simp [hr, hrs]

/-- Spherical metric formula for `2`-forms when `r ≠ 0` and `sin θ ≠ 0`:
`g_Σ(F, F) = r⁻² κ(F_{rθ}, F_{rθ}) + (r sin θ)⁻² κ(F_{rφ}, F_{rφ}) +
(r² sin θ)⁻² κ(F_{θφ}, F_{θφ})`. -/
theorem ymPointwiseInner_two_spherical
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (F : Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    {r θ φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let dr := deriv (fun t ↦ sphPoint t θ φ) r
    let dθ := deriv (fun t ↦ sphPoint r t φ) θ
    let dφ := deriv (fun t ↦ sphPoint r θ t) φ
    ymPointwiseInner κ 2 F F =
      r ^ (-2 : ℝ) * κ (F ![dr, dθ]) (F ![dr, dθ]) +
        (r * Real.sin θ) ^ (-2 : ℝ) * κ (F ![dr, dφ]) (F ![dr, dφ]) +
        (r ^ 2 * Real.sin θ) ^ (-2 : ℝ) * κ (F ![dθ, dφ]) (F ![dθ, dφ]) := by
  intro dr dθ dφ
  rw [ymPointwiseInner_two_eq_half_sum κ (sphOrthonormalBasis θ φ) F F]
  simp only [Fin.sum_univ_three, sphOrthonormalBasis_zero, sphOrthonormalBasis_one,
    sphOrthonormalBasis_two]
  have hdiag (v : Space3) : κ (F ![v, v]) (F ![v, v]) = 0 := by
    simp [F.map_eq_zero_of_eq ![v, v] (by simp) Fin.zero_ne_one]
  have hsymm (u v : Space3) : κ (F ![v, u]) (F ![v, u]) = κ (F ![u, v]) (F ![u, v]) := by
    have hsw : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by ext a; fin_cases a <;> rfl
    rw [show F ![v, u] = -F ![u, v] by rw [← hsw]; exact F.map_swap _ Fin.zero_ne_one,
      map_neg, map_neg, neg_apply, neg_neg]
  have hrs : r * Real.sin θ ≠ 0 := mul_ne_zero hr hsin
  have hr2s : r ^ 2 * Real.sin θ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) hsin
  have hdr : dr = (1 : ℝ) • sphRadialVec θ φ := by simp [dr, (hasDerivAt_sphPoint_r r θ φ).deriv]
  simp only [hdiag, hsymm (sphRadialVec θ φ) (sphThetaVec θ φ),
    hsymm (sphRadialVec θ φ) (sphPhiVec φ), hsymm (sphThetaVec θ φ) (sphPhiVec φ), hdr, dθ, dφ,
    (hasDerivAt_sphPoint_theta r θ φ).deriv, (hasDerivAt_sphPoint_phi r θ φ).deriv, alt2_smul_both,
    map_smul, smul_apply, smul_eq_mul, rpow_neg_two_eq]
  field_simp [hr, hrs, hr2s]; ring

/-- The `z`-axis `{0} × {0} × ℝ ⊂ Space3`, which has Lebesgue measure zero. -/
def zAxis : Submodule ℝ Space3 := Submodule.span ℝ {EuclideanSpace.basisFun (Fin 3) ℝ 2}

/-- The `z`-axis has Lebesgue measure zero in `Space3`. -/
theorem volume_zAxis_eq_zero : volume (zAxis : Set Space3) = 0 := by
  refine MeasureTheory.Measure.addHaar_submodule volume zAxis fun htop ↦ ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show EuclideanSpace.basisFun (Fin 3) ℝ 0 ∈ zAxis by rw [htop]; trivial)
  simpa [EuclideanSpace.basisFun_apply] using congrArg (fun v : Space3 ↦ v 0) hc

/-- Every point `x ∈ Space3` off the `z`-axis is represented in spherical coordinates
`x = sphPoint r θ φ` with `r = ‖x‖ > 0`, `0 < θ < π`, and `sin θ > 0`. -/
theorem exists_sphPoint_eq {x : Space3} (hx : x ∉ zAxis) :
    ∃ r θ φ : ℝ, 0 < r ∧ r = ‖x‖ ∧ 0 < θ ∧ θ < Real.pi ∧ 0 < Real.sin θ ∧
      sphPoint r θ φ = x := by
  have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hx (h ▸ zAxis.zero_mem)
  let z : ℂ := ⟨x 0, x 1⟩
  have hz_ne : z ≠ 0 := fun hz ↦ hx <| Submodule.mem_span_singleton.mpr ⟨x 2, by
    have hx0 : x 0 = 0 := congrArg Complex.re hz
    have hx1 : x 1 = 0 := congrArg Complex.im hz
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply, hx0, hx1]⟩
  have hnorm_sq : ‖x‖ ^ 2 = ‖z‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Real.norm_eq_abs, sq_abs]; ring
  obtain ⟨hcos_gt, hcos_lt⟩ := abs_lt.mp (show |x 2 / ‖x‖| < 1 by
    rw [abs_div, abs_of_pos hrpos, div_lt_one hrpos, ← sq_lt_sq₀ (abs_nonneg _) hrpos.le, sq_abs]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hz_ne)])
  let θ := Real.arccos (x 2 / ‖x‖)
  have hsin_eq : ‖x‖ * Real.sin θ = ‖z‖ := by
    rw [Real.sin_arccos, show 1 - (x 2 / ‖x‖) ^ 2 = (‖z‖ / ‖x‖) ^ 2 by
      field_simp [hrpos.ne']; linarith, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hrpos.ne']
  refine ⟨‖x‖, θ, Complex.arg z, hrpos, rfl, Real.arccos_pos.mpr hcos_lt,
    Real.arccos_lt_pi.mpr hcos_gt,
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hcos_lt) (Real.arccos_lt_pi.mpr hcos_gt), ?_⟩
  ext i; fin_cases i
  · change ‖x‖ * Real.sin θ * Real.cos (Complex.arg z) = x 0
    rw [hsin_eq, Complex.cos_arg hz_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
  · change ‖x‖ * Real.sin θ * Real.sin (Complex.arg z) = x 1
    rw [hsin_eq, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
  · change ‖x‖ * Real.cos θ = x 2
    rw [Real.cos_arccos hcos_gt.le hcos_lt.le, mul_div_cancel₀ _ hrpos.ne']

omit [FiniteDimensional ℝ EG] in
private lemma kappa_sph_term_le
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    {v : AdjointLieFiber IG G} {C r sinθ p ε : ℝ} {m : ℕ}
    (hr : 0 < r) (hsin : 0 < sinθ) (hv : ‖v‖ ≤ C * |sinθ| * r ^ p)
    (hexp : -(2 * (m : ℝ)) + 2 * p = -3 - 2 * ε) :
    (r ^ m * sinθ) ^ (-2 : ℝ) * κ v v ≤ ‖κ‖ * C ^ 2 * r ^ (-3 - 2 * ε) := by
  have hrs : 0 < r ^ m * sinθ := mul_pos (pow_pos hr m) hsin
  refine (mul_le_mul_of_nonneg_left (kappa_self_rpow_le (A := C * |sinθ|) κ hr hv)
    (Real.rpow_nonneg hrs.le _)).trans_eq ?_
  rw [mul_pow, sq_abs, show (r ^ m * sinθ) ^ (-2 : ℝ) * (‖κ‖ * (C ^ 2 * sinθ ^ 2) * r ^ (2 * p)) =
      ‖κ‖ * C ^ 2 * ((r ^ m * sinθ) ^ (-2 : ℝ) * sinθ ^ 2 * r ^ (2 * p)) by ring,
    Real.rpow_neg hrs.le, Real.rpow_two, mul_pow, mul_inv, ← pow_mul, ← Real.rpow_natCast r (m * 2),
    ← Real.rpow_neg hr.le, mul_assoc (r ^ (-(↑(m * 2) : ℝ))),
    inv_mul_cancel₀ (pow_ne_zero 2 hsin.ne'), mul_one, ← Real.rpow_add hr]
  congr 2; push_cast; linarith

omit [FiniteDimensional ℝ EG] in
private lemma integrableOn_ymPointwiseInner_of_ae_rpow_tail {k : ℕ}
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (η : Space3 → Space3 [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G)
    (hmeas : AEStronglyMeasurable (fun x ↦ ymPointwiseInner κ k (η x) (η x))
      (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    (C : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hae : ∀ x : Space3, x ∉ zAxis → 1 ≤ ‖x‖ →
      ymPointwiseInner κ k (η x) (η x) ≤ 3 * ‖κ‖ * C ^ 2 * ‖x‖ ^ (-(3 : ℝ) - 2 * ε)) :
    IntegrableOn (fun x ↦ ymPointwiseInner κ k (η x) (η x)) {x : Space3 | 1 ≤ ‖x‖} := by
  refine Integrable.mono (g := fun x : Space3 ↦ 3 * ‖κ‖ * C ^ 2 * ‖x‖ ^ (-(3 : ℝ) - 2 * ε))
    ((integrableOn_norm_rpow_tail (by positivity : 0 < 2 * ε)).const_mul _) hmeas ?_
  rw [ae_restrict_iff' (isClosed_le continuous_const continuous_norm).measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr volume_zAxis_eq_zero] with x hxz hx1
  rw [Real.norm_of_nonneg (ymPointwiseInner_self_nonneg hκ k (η x)),
    Real.norm_of_nonneg (by positivity)]
  exact hae x hxz hx1

/-- Spherical decay bound for `1`-forms: if `α_r = O(r^{-3/2 - ε})`, `α_θ = O(r^{-1/2 - ε})`,
and `α_φ = O(|sin θ| r^{-1/2 - ε})` with `0 < ε`, then `g_Σ(α, α)` is `L²`-integrable on
`{1 ≤ ‖x‖}`. -/
theorem integrableOn_ymPointwiseInner_one_of_spherical_decay
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (hmeas : AEStronglyMeasurable (fun x ↦ ymPointwiseInner κ 1 (α x) (α x))
      (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    {C ε : ℝ} (hε : 0 < ε)
    (hdecay : ∀ (r θ φ : ℝ), 1 ≤ r → Real.sin θ ≠ 0 →
      ‖α (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤ C * r ^ (-(3 / 2 : ℝ) - ε) ∧
      ‖α (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-(1 / 2 : ℝ) - ε) ∧
      ‖α (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤
        C * |Real.sin θ| * r ^ (-(1 / 2 : ℝ) - ε)) :
    IntegrableOn (fun x ↦ ymPointwiseInner κ 1 (α x) (α x)) {x : Space3 | 1 ≤ ‖x‖} := by
  refine integrableOn_ymPointwiseInner_of_ae_rpow_tail hκ α hmeas C hε fun x hxz hx1 ↦ ?_
  obtain ⟨r, θ, φ, hrpos, rfl, _, _, hsin_pos, hpt⟩ := exists_sphPoint_eq hxz
  obtain ⟨hrb, hθb, hφb⟩ := hdecay ‖x‖ θ φ hx1 hsin_pos.ne'
  have hsph := ymPointwiseInner_one_spherical (φ := φ) κ (α x) hrpos.ne' hsin_pos.ne'
  rw [← hpt] at hsph ⊢; rw [hsph, hpt] at *
  have ht1 : κ (α x ![deriv (fun t ↦ sphPoint t θ φ) ‖x‖])
      (α x ![deriv (fun t ↦ sphPoint t θ φ) ‖x‖]) ≤ ‖κ‖ * C ^ 2 * ‖x‖ ^ (-3 - 2 * ε) := by
    convert kappa_self_rpow_le κ hrpos hrb using 2; ring
  have ht2 :=
    kappa_sph_term_le (m := 1) κ hrpos zero_lt_one (by simpa using hθb) (by norm_num; ring)
  have ht3 := kappa_sph_term_le (m := 1) κ hrpos hsin_pos hφb (by norm_num; ring)
  simp only [pow_one, mul_one] at ht2 ht3; linarith

/-- Spherical decay bound for `2`-forms: if `F_{rθ} = O(r^{-1/2 - ε})`,
`F_{rφ} = O(|sin θ| r^{-1/2 - ε})`, and `F_{θφ} = O(|sin θ| r^{1/2 - ε})` with `0 < ε`, then
`g_Σ(F, F)` is `L²`-integrable on `{1 ≤ ‖x‖}`. -/
theorem integrableOn_ymPointwiseInner_two_of_spherical_decay
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (hmeas : AEStronglyMeasurable (fun x ↦ ymPointwiseInner κ 2 (F x) (F x))
      (volume.restrict {x : Space3 | 1 ≤ ‖x‖}))
    {C ε : ℝ} (hε : 0 < ε)
    (hdecay : ∀ (r θ φ : ℝ), 1 ≤ r → Real.sin θ ≠ 0 →
      ‖F (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r,
          deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-(1 / 2 : ℝ) - ε) ∧
      ‖F (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r,
          deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ| * r ^ (-(1 / 2 : ℝ) - ε) ∧
      ‖F (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ,
          deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * |Real.sin θ| * r ^ ((1 / 2 : ℝ) - ε)) :
    IntegrableOn (fun x ↦ ymPointwiseInner κ 2 (F x) (F x)) {x : Space3 | 1 ≤ ‖x‖} := by
  refine integrableOn_ymPointwiseInner_of_ae_rpow_tail hκ F hmeas C hε fun x hxz hx1 ↦ ?_
  obtain ⟨r, θ, φ, hrpos, rfl, _, _, hsin_pos, hpt⟩ := exists_sphPoint_eq hxz
  obtain ⟨hrθ, hrφ, hθφ⟩ := hdecay ‖x‖ θ φ hx1 hsin_pos.ne'
  have hsph := ymPointwiseInner_two_spherical (φ := φ) κ (F x) hrpos.ne' hsin_pos.ne'
  rw [← hpt] at hsph ⊢; rw [hsph, hpt] at *
  have ht1 :=
    kappa_sph_term_le (m := 1) κ hrpos zero_lt_one (by simpa using hrθ) (by norm_num; ring)
  have ht2 := kappa_sph_term_le (m := 1) κ hrpos hsin_pos hrφ (by norm_num; ring)
  have ht3 := kappa_sph_term_le (m := 2) κ hrpos hsin_pos hθφ (by norm_num; ring)
  simp only [pow_one, mul_one] at ht1 ht2; linarith

end CartesianAndSphericalDecay

private def sinFreeBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private def sinFreeU (x : Space3) : ℝ := (x 0 ^ 2 + x 1 ^ 2) * Real.exp (2 * ‖x‖ ^ 2)
private def sinFreeOmega (x : Space3) : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber (𝓡 1) Circle :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Space3 (AdjointLieFiber (𝓡 1) Circle) 0
    ((x 0 • (EuclideanSpace.proj 1 : Space3 →L[ℝ] ℝ) -
      x 1 • (EuclideanSpace.proj 0 : Space3 →L[ℝ] ℝ)).smulRight u1Generator)
private def sinFreeCoeff (x : Space3) : ℝ := if x 0 ^ 2 + x 1 ^ 2 = 0 then 0 else
  (1 - sinFreeBump (sinFreeU x)) * (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) / (x 0 ^ 2 + x 1 ^ 2)
private def sinFreeForm (x : Space3) : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber (𝓡 1) Circle :=
  sinFreeCoeff x • sinFreeOmega x

private lemma sinFreeForm_contDiff : ContDiff ℝ ∞ sinFreeForm := by
  let p0 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let mk (p : Space3 →L[ℝ] ℝ) := ContinuousAlternatingMap.ofSubsingleton ℝ Space3
    (AdjointLieFiber (𝓡 1) Circle) (0 : Fin 1) (p.smulRight u1Generator)
  have hden : ContDiff ℝ ∞ (fun x : Space3 ↦ x 0 ^ 2 + x 1 ^ 2) :=
    (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  have hu : ContDiff ℝ ∞ sinFreeU := hden.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).exp)
  refine ContDiff.smul (f := sinFreeCoeff) ?_ (by
    rw [show sinFreeOmega = fun x ↦ p0 x • mk p1 - p1 x • mk p0 by
      ext x v i; simp [sinFreeOmega, mk, p0, p1, PiLp.proj_apply, sub_smul, smul_smul]]
    exact (p0.contDiff.smul contDiff_const).sub (p1.contDiff.smul contDiff_const))
  rw [contDiff_iff_contDiffAt]; intro x₀; by_cases h0 : x₀ 0 ^ 2 + x₀ 1 ^ 2 = 0
  · refine (contDiff_const (E := Space3) (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.continuous.continuousAt.eventually_lt continuousAt_const
      (by simp [sinFreeU, h0] : sinFreeU x₀ < 1)] with x hx
    have hb : sinFreeBump (sinFreeU x) = 1 := sinFreeBump.one_of_mem_closedBall (by
      change dist (sinFreeU x) 0 ≤ (1 : ℝ); rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (by dsimp [sinFreeU]; positivity)]; exact hx.le)
    by_cases hx0 : x 0 ^ 2 + x 1 ^ 2 = 0 <;> simp [sinFreeCoeff, hx0, hb]
  · have hrp : ContDiff ℝ ∞ (fun x : Space3 ↦ (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).rpow contDiff_const fun _ ↦ by positivity
    refine (((((contDiff_const (E := ℝ) (c := (1 : ℝ))).sub sinFreeBump.contDiff).comp
      hu).contDiffAt.mul hrp.contDiffAt).div hden.contDiffAt h0).congr_of_eventuallyEq ?_
    filter_upwards [hden.continuous.continuousAt.eventually_ne h0] with x hx
    simp [sinFreeCoeff, hx]

private lemma sinFreeForm_spherical (r θ φ : ℝ) (hr : 1 ≤ r) (hsin : Real.sin θ ≠ 0) :
    ‖sinFreeForm (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤
        1 * r ^ (-(3 / 2 : ℝ) - 1 / 2) ∧
      ‖sinFreeForm (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤
        1 * r ^ (-(1 / 2 : ℝ) - 1 / 2) ∧
      ‖sinFreeForm (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤
        1 * r ^ (-(1 / 2 : ℝ) - 1 / 2) := by
  set x := sphPoint r θ φ; have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hx0 : x 0 = r * Real.sin θ * Real.cos φ := rfl
  have hx1 : x 1 = r * Real.sin θ * Real.sin φ := rfl
  have hωa (v : Space3) : sinFreeOmega x ![v] = (x 0 * v 1 - x 1 * v 0) • u1Generator := by
    simp [sinFreeOmega, PiLp.proj_apply]
  have hω0 (a : ℝ) (v : Space3) (hv : x 0 * v 1 - x 1 * v 0 = 0) :
      ‖sinFreeForm x ![v]‖ ≤ 1 * r ^ a := by
    simp only [sinFreeForm, ContinuousAlternatingMap.smul_apply, hωa, hv, zero_smul, smul_zero,
      norm_zero, one_mul]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_sphPoint_r r θ φ).deriv]; exact hω0 _ _ (by
      change x 0 * (Real.sin θ * Real.sin φ) - x 1 * (Real.sin θ * Real.cos φ) = 0
      rw [hx0, hx1]; ring)
  · rw [(hasDerivAt_sphPoint_theta r θ φ).deriv]; exact hω0 _ _ (by
      change x 0 * (r * (Real.cos θ * Real.sin φ)) - x 1 * (r * (Real.cos θ * Real.cos φ)) = 0
      rw [hx0, hx1]; ring)
  · have hxy : x 0 ^ 2 + x 1 ^ 2 = (r * Real.sin θ) ^ 2 := by
      rw [hx0, hx1]; linear_combination (r * Real.sin θ) ^ 2 * Real.cos_sq_add_sin_sq φ
    have hcross : x 0 * ((r * Real.sin θ) • sphPhiVec φ) 1 -
        x 1 * ((r * Real.sin θ) • sphPhiVec φ) 0 = (r * Real.sin θ) ^ 2 := by
      change x 0 * (r * Real.sin θ * Real.cos φ) - x 1 * (r * Real.sin θ * -Real.sin φ) = _
      rw [hx0, hx1]; linear_combination (r * Real.sin θ) ^ 2 * Real.cos_sq_add_sin_sq φ
    have hnormx : ‖x‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
      rw [hxy, show x 2 = r * Real.cos θ from rfl]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    have hval : sinFreeForm x ![deriv (fun t ↦ sphPoint r θ t) φ] =
        ((1 - sinFreeBump (sinFreeU x)) * (1 + r ^ 2) ^ (-(1 : ℝ) / 2)) • u1Generator := by
      rw [(hasDerivAt_sphPoint_phi r θ φ).deriv]
      simp only [sinFreeForm, ContinuousAlternatingMap.smul_apply, hωa, smul_smul, sinFreeCoeff,
        hxy, hcross, hnormx, ite_eq_right_iff.mpr fun h ↦ absurd (hxy.trans h)
          (by rw [hxy]; exact pow_ne_zero 2 (mul_ne_zero hrpos.ne' hsin))]
      congr 1; field_simp [mul_ne_zero hrpos.ne' hsin]
    rw [hval, norm_smul, show ‖u1Generator‖ = 1 by
        change ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1; simp, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr sinFreeBump.le_one),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), show -(1 / 2 : ℝ) - 1 / 2 =
        -1 by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_one]
    refine (mul_le_mul_of_nonneg_right (sub_le_self _ sinFreeBump.nonneg) (by positivity)).trans ?_
    rw [one_mul, one_mul, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity)]
    exact inv_anti₀ hrpos (le_trans (le_of_eq (by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le]; norm_num)) (Real.rpow_le_rpow
      (by positivity) (by linarith : r ^ 2 ≤ 1 + r ^ 2) (by norm_num)))

private lemma two_pow_le_exp_two_sq {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n ^ 2) :
    (2 : ℝ) ^ (2 * k + 3) ≤ Real.exp (2 * (n : ℝ) ^ 2) := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs; have hm4 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  calc (2 : ℝ) ^ (2 * k + 3) = 8 * (4 : ℝ) ^ k := by rw [pow_add, pow_mul]; norm_num; ring
    _ ≤ 8 * (4 : ℝ) ^ (n ^ 2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hk) (by norm_num)
    _ ≤ (7 : ℝ) ^ (n ^ 2) := by
        rw [show n ^ 2 = (n ^ 2 - 4) + 4 by omega, pow_add, pow_add, mul_left_comm]
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
          (by positivity) (by positivity)
    _ ≤ (Real.exp 2) ^ (n ^ 2) := pow_le_pow_left₀ (by norm_num) (by linarith only [hs]) _
    _ = Real.exp (2 * (n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

open MeasureTheory in private lemma sinFreeForm_not_integrableOn :
    ¬ IntegrableOn (fun x ↦ ymPointwiseInner circleAdInvariantInner 1 (sinFreeForm x)
      (sinFreeForm x)) {x : Space3 | 1 ≤ ‖x‖} := by
  intro hInt; let ρ : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (k + 2))⁻¹
  let ctr (n k j : ℕ) : Space3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3 * ρ k, 0, (n : ℝ) + (j : ℝ) * (2 * ρ k)]
  let B (n k j : ℕ) : Set Space3 := Metric.ball (ctr n k j) (ρ k)
  have hρ_pos (k : ℕ) : 0 < ρ k := by positivity
  have hρ_le {k : ℕ} (hk : 1 ≤ k) : ρ k ≤ 1 / 8 := by
    simpa [ρ] using inv_anti₀ (by norm_num) (show (8 : ℝ) ≤ (2 : ℝ) ^ (k + 2) by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 3 ≤ 2 ^ (k + 2)))
  have h2k_ρ (k : ℕ) : (2 : ℝ) ^ k * ρ k = 1 / 4 := by
    simp only [ρ, pow_add, pow_two]; field_simp; ring
  have hcoord {n k j : ℕ} {x : Space3} (hx : x ∈ B n k j) (i : Fin 3) :
      |x i - ctr n k j i| < ρ k :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - ctr n k j) i).trans_lt (mem_ball_iff_norm.mp hx)
  have hball {n k j : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2) (hj1 : 1 ≤ j)
      (hj2 : j ≤ 2 ^ k) {x : Space3} (hx : x ∈ B n k j) : 2 * ρ k < x 0 ∧ x 0 < 4 * ρ k ∧
        (n : ℝ) < x 2 ∧ x 2 < (n : ℝ) + 1 ∧ 1 ≤ ‖x‖ ∧ (34 * ((n : ℝ) + 1) ^ 2 * ρ k ^ 2)⁻¹ ≤
          ymPointwiseInner circleAdInvariantInner 1 (sinFreeForm x) (sinFreeForm x) := by
    obtain ⟨hx0l, hx0u⟩ := abs_lt.mp (show |x 0 - 3 * ρ k| < ρ k from hcoord hx 0)
    obtain ⟨hx2l, hx2u⟩ := abs_lt.mp
      (show |x 2 - ((n : ℝ) + (j : ℝ) * (2 * ρ k))| < ρ k from hcoord hx 2)
    have hρk := hρ_pos k; have hρ8 := hρ_le hk1; have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hx2_gt : (n : ℝ) < x 2 := by
      linarith only [hx2l, hρk, le_mul_of_one_le_left (by positivity : 0 ≤ 2 * ρ k)
        (by exact_mod_cast hj1 : (1 : ℝ) ≤ j)]
    have hx2_lt : x 2 < (n : ℝ) + 1 := by
      linarith only [hx2u, hρ8, (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hj2 : (j : ℝ) ≤ 2 ^ k) (by positivity : 0 ≤ 2 * ρ k)).trans_eq
        (by rw [mul_left_comm, h2k_ρ k])]
    have hx01_pos : 4 * ρ k ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
      nlinarith only [hx0l, hρk, sq_nonneg (x 1)]
    have hx01_lt : x 0 ^ 2 + x 1 ^ 2 < 17 * ρ k ^ 2 := by
      have hx1_lt : |x 1| < ρ k := by simpa [ctr] using hcoord hx 1
      rw [← sq_abs (x 1)]; nlinarith only [hx0l, hx0u, hx1_lt, abs_nonneg (x 1), hρk]
    have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
    have h1_nsq : 1 + ‖x‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
      nlinarith only [hnsq, hx01_lt, hρk, hρ8, hx2_gt, hx2_lt, hn2]
    have hu_ge : 2 ≤ sinFreeU x := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hx01_pos.le (Real.exp_pos _).le)
      rw [show 4 * ρ k ^ 2 = ((2 : ℝ) ^ (2 * k + 2))⁻¹ by
          simp only [ρ, inv_pow, ← pow_mul]; rw [show (k + 2) * 2 = (2 * k + 2) + 2 by ring,
            pow_add]; field_simp; norm_num,
        ← div_eq_inv_mul, le_div_iff₀ (by positivity), show 2 * (2 : ℝ) ^ (2 * k + 2) =
          (2 : ℝ) ^ (2 * k + 3) by rw [pow_succ]; ring]
      exact (two_pow_le_exp_two_sq hn hk2).trans (Real.exp_le_exp.mpr (by
        nlinarith only [hnsq, hx2_gt, hn2, sq_nonneg (x 0), sq_nonneg (x 1)]))
    have hx01_ne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by linarith only [hx01_pos, sq_pos_of_pos hρk]
    have hym_eq : ymPointwiseInner circleAdInvariantInner 1 (sinFreeForm x) (sinFreeForm x) =
        (1 + ‖x‖ ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2)⁻¹ := by
      have h3 : ymPointwiseInner circleAdInvariantInner 1 (sinFreeForm x) (sinFreeForm x) =
          sinFreeCoeff x ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
        rw [ymPointwiseInner_one_eq_sum circleAdInvariantInner
          (EuclideanSpace.basisFun (Fin 3) ℝ) _ _, Fin.sum_univ_three]
        simp [sinFreeForm, sinFreeOmega, PiLp.proj_apply, EuclideanSpace.basisFun_apply,
          smul_smul, u1Generator_inner_self]; ring
      rw [h3, show sinFreeCoeff x = (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) / (x 0 ^ 2 + x 1 ^ 2) by
        simp [sinFreeCoeff, hx01_ne, sinFreeBump.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; exact hu_ge.trans (le_abs_self _))],
        div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num; rw [Real.rpow_neg_one]; field_simp [hx01_ne]
    exact ⟨by linarith only [hx0l], by linarith only [hx0u], hx2_gt, hx2_lt, by
      linarith [le_abs_self (x 2), Real.norm_eq_abs (x 2) ▸ PiLp.norm_apply_le x 2], by
        rw [hym_eq, ← mul_inv]; exact inv_anti₀ (by positivity)
          ((mul_le_mul h1_nsq hx01_lt.le (by positivity) (by positivity)).trans_eq (by ring))⟩
  let S (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.Icc 2 (N + 1)).sigma fun n ↦ (Finset.Icc 1 (n ^ 2)).sigma fun k ↦ Finset.Icc 1 (2 ^ k)
  let V₀ := volume.real (Metric.ball (0 : Space3) 1)
  have hV₀ : 0 < V₀ := ENNReal.toReal_pos (IsOpen.measure_pos volume Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne' Metric.isBounded_ball.measure_lt_top.ne
  let M := ∫ x in {x : Space3 | 1 ≤ ‖x‖},
    ymPointwiseInner circleAdInvariantInner 1 (sinFreeForm x) (sinFreeForm x)
  suffices h : ∀ N : ℕ, (N : ℝ) * (V₀ / 306) ≤ M by
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (V₀ / 306))
    linarith only [h N, (div_lt_iff₀ (by positivity)).mp hN]
  intro N
  have hdisj : (↑(S N) : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)).Pairwise
      (Function.onFun Disjoint fun a ↦ B a.1 a.2.1 a.2.2) := by
    rintro ⟨n₁, k₁, j₁⟩ ha ⟨n₂, k₂, j₂⟩ hb hne
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_Icc] at ha hb
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hb₁ := hball ha.1.1 ha.2.1.1 ha.2.1.2 ha.2.2.1 ha.2.2.2 hx₁
    have hb₂ := hball hb.1.1 hb.2.1.1 hb.2.1.2 hb.2.2.1 hb.2.2.2 hx₂
    have hcast {a b : ℕ} (h : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rcases eq_or_ne k₁ k₂ with rfl | hk
    · rcases eq_or_ne n₁ n₂ with rfl | hn
      · have h1 := abs_lt.mp (by simpa [ctr] using hcoord hx₁ 2 :
          |x 2 - ((n₁ : ℝ) + (j₁ : ℝ) * (2 * ρ k₁))| < ρ k₁)
        have h2 := abs_lt.mp (by simpa [ctr] using hcoord hx₂ 2 :
          |x 2 - ((n₁ : ℝ) + (j₂ : ℝ) * (2 * ρ k₁))| < ρ k₁)
        rcases lt_or_gt_of_ne (fun h ↦ hne (by subst h; rfl) : j₁ ≠ j₂) with h | h <;>
          [have := hcast h; have := hcast h] <;>
            nlinarith only [h1.1, h1.2, h2.1, h2.2, this, hρ_pos k₁]
      · rcases lt_or_gt_of_ne hn with h | h <;> [have := hcast h; have := hcast h] <;>
          linarith only [hb₁.2.2.2.1, hb₂.2.2.1, hb₂.2.2.2.1, hb₁.2.2.1, this]
    · have hρs {a b : ℕ} (h : a < b) : 2 * ρ b ≤ ρ a := by
        have hle : ρ b ≤ ((2 : ℝ) ^ (a + 3))⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast
          (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (a + 3) ≤ 2 ^ (b + 2)))
        linarith only [hle, show ((2 : ℝ) ^ (a + 3))⁻¹ = ρ a / 2 by simp [ρ, pow_add]; ring]
      rcases lt_or_gt_of_ne hk with h | h <;> [have := hρs h; have := hρs h] <;>
        linarith only [this, hb₁.1, hb₂.2.1, hb₂.1, hb₁.2.1]
  have hsub : (⋃ a ∈ S N, B a.1 a.2.1 a.2.2) ⊆ {x : Space3 | 1 ≤ ‖x‖} := fun x hx ↦ by
    obtain ⟨⟨n, k, j⟩, ha, hxa⟩ := by simpa only [mem_iUnion, exists_prop] using hx
    simp only [S, Finset.mem_sigma, Finset.mem_Icc] at ha
    exact (hball ha.1.1 ha.2.1.1 ha.2.1.2 ha.2.2.1 ha.2.2.2 hxa).2.2.2.2.1
  calc (N : ℝ) * (V₀ / 306) = ∑ _n ∈ Finset.Icc 2 (N + 1), V₀ / 306 := by
        rw [Finset.sum_const, Nat.card_Icc, show N + 1 + 1 - 2 = N by omega, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S N, V₀ * ρ a.2.1 / (34 * ((a.1 : ℝ) + 1) ^ 2) := by
        simp only [S, Finset.sum_sigma]; refine Finset.sum_le_sum fun n hn ↦ ?_
        simp_rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
        rw [Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_ofNat, mul_div_assoc', mul_left_comm,
            h2k_ρ k], Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          Nat.cast_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        nlinarith only [hV₀, show 4 * ((n : ℝ) + 1) ^ 2 ≤ 9 * (n : ℝ) ^ 2 by nlinarith only [hn2]]
    _ ≤ ∑ a ∈ S N, ∫ x in B a.1 a.2.1 a.2.2,
          ymPointwiseInner circleAdInvariantInner 1 (sinFreeForm x) (sinFreeForm x) :=
        Finset.sum_le_sum fun a ha ↦ by
          have ha' := ha; simp only [S, Finset.mem_sigma, Finset.mem_Icc] at ha'
          have hmono := setIntegral_mono_on
            (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
            (hInt.mono_set fun x hx ↦ hsub (mem_biUnion ha hx)) measurableSet_ball
            fun x hx ↦ (hball ha'.1.1 ha'.2.1.1 ha'.2.1.2 ha'.2.2.1 ha'.2.2.2 hx).2.2.2.2.2
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.addHaar_ball volume
            (ctr a.1 a.2.1 a.2.2) (hρ_pos a.2.1).le, finrank_euclideanSpace_fin,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hmono
          refine (le_of_eq (by dsimp [V₀]; rw [Measure.real_def]; field_simp
            [(hρ_pos a.2.1).ne', (by positivity : ((a.1 : ℝ) + 1) ≠ 0)])).trans hmono
    _ ≤ M := (integral_biUnion_finset (S N) (fun _ _ ↦ measurableSet_ball) hdisj
          fun a ha ↦ hInt.mono_set fun x hx ↦ hsub (mem_biUnion ha hx)).symm.le.trans
        (setIntegral_mono_set hInt (Filter.Eventually.of_forall fun x ↦
          ymPointwiseInner_self_nonneg isAdInvariantInnerProduct_circleAdInvariantInner 1 _)
          (Filter.Eventually.of_forall fun _ hx ↦ hsub hx))

/-- Counterexample to `sin θ`-free spherical decay (`SciPostversion2__1_.tex:296-301`). -/
theorem not_integrableOn_of_spherical_decay_without_sin :
    ∃ (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber (𝓡 1) Circle) (C ε : ℝ),
      0 < ε ∧ ContDiff ℝ ∞ α ∧ (∀ (r θ φ : ℝ), 1 ≤ r → Real.sin θ ≠ 0 →
        ‖α (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint t θ φ) r]‖ ≤
          C * r ^ (-(3 / 2 : ℝ) - ε) ∧
        ‖α (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r t φ) θ]‖ ≤ C * r ^ (-(1 / 2 : ℝ) - ε) ∧
        ‖α (sphPoint r θ φ) ![deriv (fun t ↦ sphPoint r θ t) φ]‖ ≤ C * r ^ (-(1 / 2 : ℝ) - ε)) ∧
      ¬ IntegrableOn (fun x ↦ ymPointwiseInner circleAdInvariantInner 1 (α x) (α x))
        {x : Space3 | 1 ≤ ‖x‖} :=
  ⟨sinFreeForm, 1, 1 / 2, by norm_num, sinFreeForm_contDiff, sinFreeForm_spherical,
    sinFreeForm_not_integrableOn⟩

end RadialAndCoordinateDecay

/-! ### Boundary Gauge Orbit Tangent Space and `Ad(G)` Invariance -/

section BoundaryGaugeOrbit

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [CompleteSpace EG]

/-- Local `ContMDiffMul IG 1 G` instance for boundary-orbit differentiation. -/
private local instance instContMDiffMulOneBoundaryOrbit : ContMDiffMul IG 1 G :=
  ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)

/-- Covariant exterior derivative `D_{A_∞} ξ = dξ + [A_∞, ξ]` of an infinitesimal boundary gauge
parameter `ξ : C^∞(S², 𝔤)` along a boundary connection `Ainf ∈ Ω¹(S², 𝔤)`. -/
def boundaryCovariantDeriv [FiniteDimensional ℝ EG]
    (Ainf : SmoothForm (𝓡 2) CompactBoundary3 (AdjointLieFiber IG G) 1)
    (ξ : C^∞⟮𝓡 2, CompactBoundary3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯) :
    SmoothForm (𝓡 2) CompactBoundary3 (AdjointLieFiber IG G) 1 :=
  TauCeti.mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction ξ) +
    SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) Ainf (SmoothForm.ofFunction ξ)

/-- Infinitesimal gauge-orbit differential `ξ ↦ D_{A_∞} ξ` as an `ℝ`-linear map from
`C^∞(S², 𝔤)` to `Ω¹(S², 𝔤)`, whose range is the orbit tangent space `T_{A_∞} 𝒪_{A_∞}`. -/
def boundaryOrbitDifferential [FiniteDimensional ℝ EG]
    (Ainf : SmoothForm (𝓡 2) CompactBoundary3 (AdjointLieFiber IG G) 1) :
    C^∞⟮𝓡 2, CompactBoundary3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯ →ₗ[ℝ]
      SmoothForm (𝓡 2) CompactBoundary3 (AdjointLieFiber IG G) 1 where
  toFun := boundaryCovariantDeriv Ainf
  map_add' ξ₁ ξ₂ := by
    have hof : SmoothForm.ofFunction (ξ₁ + ξ₂) =
        SmoothForm.ofFunction ξ₁ + SmoothForm.ofFunction ξ₂ :=
      Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun _ ↦ by simp)
    simp only [boundaryCovariantDeriv, hof, map_add]; abel
  map_smul' c ξ := by
    have hof : SmoothForm.ofFunction (c • ξ) = c • SmoothForm.ofFunction ξ :=
      Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun _ ↦ by simp)
    simp only [boundaryCovariantDeriv, hof, map_smul, smul_add, RingHom.id_apply]

/-- Whenever `Nontrivial (AdjointLieFiber IG G)` (`dim 𝔤 > 0`), the boundary gauge-orbit tangent
space `LinearMap.range (boundaryOrbitDifferential Ainf)` is nontrivial for every `Ainf`. -/
theorem nontrivial_range_boundaryOrbitDifferential
    [FiniteDimensional ℝ EG] (hG : Nontrivial (AdjointLieFiber IG G))
    (Ainf : SmoothForm (𝓡 2) CompactBoundary3 (AdjointLieFiber IG G) 1) :
    Nontrivial (LinearMap.range (boundaryOrbitDifferential Ainf)) := by
  let _ := hG
  have : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X₀, hX₀⟩ := exists_ne (0 : AdjointLieFiber IG G)
  let L := (ContinuousLinearMap.toSpanSingleton ℝ X₀).comp
    (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ)
  let ξ : C^∞⟮𝓡 2, CompactBoundary3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯ :=
    ⟨fun p : CompactBoundary3 ↦ L p.1, L.contMDiff.comp (contMDiff_coe_sphere (n := 2))⟩
  let p : CompactBoundary3 := ⟨EuclideanSpace.single (1 : Fin 3) 1, by simp [PiLp.norm_single]⟩
  let v : TangentSpace (𝓡 2) p := (TauCeti.sphereTangentEquiv p).symm
    ⟨EuclideanSpace.single (0 : Fin 3) 1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [p, EuclideanSpace.inner_single_left]⟩
  have hbracket : (SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) Ainf
      (SmoothForm.ofFunction ξ)).1 p ![v] = 0 := by
    rw [SmoothForm.wedgeWith_apply_zero_right,
      congrFun (SmoothForm.ofFunction_apply_zero ξ) p,
      show ξ p = 0 by simp [ξ, L, p, PiLp.proj_apply], map_zero]
  have hderiv : (TauCeti.mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction ξ)).1 p ![v] = X₀ := by
    have hd_sub : HasMFDerivAt (𝓡 2) 𝓘(ℝ, Space3) (Subtype.val : CompactBoundary3 → Space3) p
        (mfderiv (𝓡 2) 𝓘(ℝ, Space3) Subtype.val p) :=
      ((contMDiff_coe_sphere (n := 2)).mdifferentiable one_ne_zero p).hasMFDerivAt
    have hd_L : HasMFDerivAt (𝓡 2) 𝓘(ℝ, AdjointLieFiber IG G) (⇑ξ) p
        (L.comp (mfderiv (𝓡 2) 𝓘(ℝ, Space3) Subtype.val p)) :=
      L.hasFDerivAt.hasMFDerivAt.comp p hd_sub
    rw [TauCeti.mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero,
      mvfderiv_apply_eq_mfderiv_apply (⇑ξ) p v, hd_L.mfderiv]
    change L (mfderiv (𝓡 2) 𝓘(ℝ, Space3) ((↑) : CompactBoundary3 → Space3) p v) = X₀
    rw [← TauCeti.coe_sphereTangentEquiv_apply p v]
    simp [v, L, PiLp.proj_apply]
  refine ⟨⟨⟨boundaryOrbitDifferential Ainf ξ, ⟨ξ, rfl⟩⟩, 0, fun hzero ↦ hX₀ ?_⟩⟩
  have heval := congrArg (fun η : SmoothForm (𝓡 2) CompactBoundary3 (AdjointLieFiber IG G) 1 ↦
    η.1 p ![v]) (Subtype.ext_iff.mp hzero)
  change (TauCeti.mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction ξ)).1 p ![v] +
      (SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) Ainf
        (SmoothForm.ofFunction ξ)).1 p ![v] = 0 at heval
  rwa [hderiv, hbracket, add_zero] at heval

/-- Pointwise constant global gauge conjugation `g • A_∞ := Ad_{g⁻¹} ∘ A_∞`. -/
def constGaugeConjugate (g : G)
    (Ainf : CompactBoundary3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (p : CompactBoundary3) : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G :=
  (AdjointLieFiber.adjointCLM IG g⁻¹).compContinuousAlternatingMap (Ainf p)

/-- Infinitesimal constancy along `exp(t X)`: `Ainf` is invariant under constant gauge
transformations `exp(t X)` for all `t ∈ ℝ` if and only if `[X, Ainf(p)(v)] = 0` for all `p ∈ S²`
and `v ∈ ℝ³`. -/
theorem constGaugeConjugate_exp_invariant_iff_bracket_zero
    [FiniteDimensional ℝ EG] (X : GroupLieAlgebra IG G)
    (Ainf : CompactBoundary3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    (∀ t : ℝ, constGaugeConjugate (mulInvariantExp (I := IG) (G := G) (t • X)) Ainf = Ainf) ↔
      ∀ (p : CompactBoundary3) (v : Space3), ⁅X, (Ainf p ![v]).val⁆ = 0 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
  dsimp only; constructor
  · intro hinv p v
    let Y : GroupLieAlgebra IG G := (Ainf p ![v]).val
    have hconst : ∀ t : ℝ, (show EG from Y) = (show EG from TauCeti.Lie.tangentAd (I := IG)
        (mulInvariantExp (I := IG) (G := G) (t • X)) Y) := fun t ↦ by
      have ht := congrArg (fun B ↦ ((B p ![v]).val : EG)) (hinv (-t))
      simp only [constGaugeConjugate, ContinuousLinearMap.compContinuousAlternatingMap_coe,
        Function.comp_apply, AdjointLieFiber.adjointCLM_apply, AdjointLieFiber.val_gsmul,
        neg_smul, mulInvariantExp_neg, inv_inv] at ht
      change TauCeti.Lie.adjointContinuousLinearMap (I := IG) _ Y = Y at ht
      rw [← TauCeti.Lie.tangentAd_apply] at ht
      exact ht.symm
    have h0 := (TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero
      (I := IG) (G := G) X Y).congr_of_eventuallyEq (.of_forall hconst)
    exact h0.unique (hasDerivAt_const (0 : ℝ) (show EG from Y))
  · intro hbr t
    ext p : 1; ext v : 1; apply AdjointLieFiber.ext
    simp only [constGaugeConjugate, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, AdjointLieFiber.adjointCLM_apply, AdjointLieFiber.val_gsmul]
    rw [show v = ![v 0] by ext i; fin_cases i; rfl, ← mulInvariantExp_neg, ← neg_smul,
      ← TauCeti.Lie.tangentAd_apply]
    exact TauCeti.Lie.tangentAd_mulInvariantExp_smul_apply_eq_self_of_lie_eq_zero
      (hbr p (v 0)) (-t)

/-- On a connected Lie group `G`, if `Ainf` takes values in the center of `𝔤`
(`[X, Ainf(p)(v)] = 0` for all `X ∈ 𝔤`), then `Ainf` is invariant under all `g ∈ G`. -/
theorem constGaugeConjugate_invariant_of_bracket_zero
    [FiniteDimensional ℝ EG] [PreconnectedSpace G]
    (Ainf : CompactBoundary3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (hbr : ∀ (X : GroupLieAlgebra IG G) (p : CompactBoundary3) (v : Space3),
      ⁅X, (Ainf p ![v]).val⁆ = 0) (g : G) :
    constGaugeConjugate g Ainf = Ainf := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
  ext p : 1; ext v : 1; apply AdjointLieFiber.ext
  simp only [constGaugeConjugate, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, AdjointLieFiber.adjointCLM_apply, AdjointLieFiber.val_gsmul]
  rw [show v = ![v 0] by ext i; fin_cases i; rfl]
  let Y : GroupLieAlgebra IG G := (Ainf p ![v 0]).val
  let T : G → EG := fun h ↦ TauCeti.Lie.adjointContinuousLinearMap (I := IG) h Y
  have hT : ContMDiff IG 𝓘(ℝ, EG) ∞ T :=
    (TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).clm_apply contMDiff_const
  have hzero : ∀ h : G, mfderiv IG 𝓘(ℝ, EG) T h = 0 := fun h ↦ by
    ext w; obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
    have hchain := HasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero
      ((hT.mdifferentiable (by simp) h).hasMFDerivAt) X
    have hcurve : (fun t : ℝ ↦ T (h * mulInvariantExp (I := IG) (G := G) (t • X))) =
        fun _ : ℝ ↦ T h := funext fun t ↦ by
      dsimp only [T]
      rw [TauCeti.Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]
      simp_rw [← TauCeti.Lie.tangentAd_apply]
      exact congrArg (TauCeti.Lie.tangentAd (I := IG) h)
        (TauCeti.Lie.tangentAd_mulInvariantExp_smul_apply_eq_self_of_lie_eq_zero (hbr X p (v 0)) t)
    rw [hcurve] at hchain; exact hchain.unique (hasDerivAt_const (0 : ℝ) (T h))
  exact ((hT.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hzero g⁻¹ 1).trans
    (by dsimp only [T]; rw [TauCeti.Lie.adjointContinuousLinearMap_one]; rfl)

/-- Triviality of the center of `𝔰𝔲(2)`: an element `X ∈ 𝔰𝔲(2)` satisfies `[X, Y] = 0` for all
`Y ∈ 𝔰𝔲(2)` if and only if `X = 0`. -/
theorem su2_center_eq_bot
    (X : ↥(TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (TauCeti.GLSpecialUnitary (Fin 2) ℂ))) :
    (∀ Y : ↥(TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (TauCeti.GLSpecialUnitary (Fin 2) ℂ)),
      ⁅X, Y⁆ = 0) ↔ X = 0 := by
  constructor
  · intro hbr
    obtain ⟨x, rfl⟩ := TauCeti.SU2.pauliLieAlgebraEquiv.surjective X
    suffices hx : x = 0 by simp [hx]
    have h0 := hbr (TauCeti.SU2.pauliLieAlgebraEquiv ![1, 0, 0])
    have h1 := hbr (TauCeti.SU2.pauliLieAlgebraEquiv ![0, 1, 0])
    rw [TauCeti.SU2.lie_pauliLieAlgebraEquiv, map_eq_zero_iff _
      TauCeti.SU2.pauliLieAlgebraEquiv.injective] at h0 h1
    ext i; fin_cases i
    · simpa [crossProduct] using congrFun h1 2
    · simpa [crossProduct] using congrFun h0 2
    · simpa [crossProduct] using congrFun h0 1
  · rintro rfl _; simp

/-- Global `SU(2)`-invariance forces a boundary connection `Ainf` on `S²` to vanish identically. -/
theorem su2_constGaugeConjugate_invariant_iff_eq_zero
    (Ainf : CompactBoundary3 → Space3 [⋀^Fin 1]→L[ℝ]
      ↥(TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (TauCeti.GLSpecialUnitary (Fin 2) ℂ))) :
    (∀ (g : TauCeti.SU2) (p : CompactBoundary3) (v : Space3),
      TauCeti.SU2.adjointRepresentation g⁻¹ (Ainf p ![v]) = Ainf p ![v]) ↔ Ainf = 0 := by
  constructor
  · intro hinv
    ext p : 1; ext v
    rw [show v = ![v 0] by ext i; fin_cases i; rfl]
    obtain ⟨x, hx⟩ := TauCeti.SU2.pauliLieAlgebraEquiv.surjective (Ainf p ![v 0])
    have hflip (d : Fin 3 → ℝ) (hsq : ∀ i, d i * d i = 1) (hdet : ∏ i, d i = 1) :
        (Matrix.diagonal d).mulVec x = x := by
      have hM1 : Matrix.diagonal d * Matrix.diagonal d = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hsq]
      have hM : Matrix.diagonal d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
        Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨⟨by rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial]
               exact hM1,
            by rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial]
               exact hM1⟩,
           by simp [Matrix.det_diagonal, hdet]⟩
      obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective ⟨Matrix.diagonal d, hM⟩
      have hact := hinv g⁻¹ p (v 0)
      rw [inv_inv, ← hx, TauCeti.SU2.adjointRepresentation_pauliLieAlgebraEquiv, hg] at hact
      exact TauCeti.SU2.pauliLieAlgebraEquiv.injective hact
    have hd1 := hflip ![1, -1, -1] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.prod_univ_three])
    have hd2 := hflip ![-1, 1, -1] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.prod_univ_three])
    have hx0 : x = 0 := by
      ext i; fin_cases i
      · have := congrFun hd2 0; simp [Matrix.mulVec_diagonal] at this; simp; linarith
      · have := congrFun hd1 1; simp [Matrix.mulVec_diagonal] at this; simp; linarith
      · have := congrFun hd1 2; simp [Matrix.mulVec_diagonal] at this; simp; linarith
    simp [← hx, hx0]
  · rintro rfl _ _ _; simp

end BoundaryGaugeOrbit

end Papers.arxiv_2502_16151
