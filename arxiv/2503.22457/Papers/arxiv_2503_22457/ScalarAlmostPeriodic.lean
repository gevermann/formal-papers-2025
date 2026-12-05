module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousMap.Bounded.Star

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Bohr Compactification, Almost Periodic Functions, and Invariant Mean

This module formalizes scalar almost periodic functions on discrete abelian groups, the Bohr
compactification C*-algebra isomorphism, Bohr–Bochner Følner sequences, and the invariant mean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_22457.charTensor`, `Papers.arxiv_2503_22457.charTensorLI`: pure-frequency
  bounded function $\chi \otimes a \in \ell^\infty(\Gamma, Z)$ and its linear isometric embedding.
- `Papers.arxiv_2503_22457.DiscreteDual`, `Papers.arxiv_2503_22457.BohrCompactification`,
  `Papers.arxiv_2503_22457.bohrEmbed`, `Papers.arxiv_2503_22457.denseRange_bohrEmbed`: the
  discrete dual group $\widehat{\Gamma}_\delta$, the Bohr compactification $\Gamma_B$, and the
  dense canonical homomorphism $i_B : \Gamma \to \Gamma_B$.
- `Papers.arxiv_2503_22457.scalarTrigPolySubalgebra`,
  `Papers.arxiv_2503_22457.IsScalarTrigPoly`,
  `Papers.arxiv_2503_22457.almostPeriodicScalarSubalgebra`,
  `Papers.arxiv_2503_22457.IsScalarAlmostPeriodic`,
  `Papers.arxiv_2503_22457.bohrPullback`,
  `Papers.arxiv_2503_22457.bohrLiftStarAlgEquiv`,
  `Papers.arxiv_2503_22457.isScalarAlmostPeriodic_iff_exists_bohrLift`,
  `Papers.arxiv_2503_22457.exists_isScalarAlmostPeriodic_iff_exists_bohrLift`: scalar
  trigonometric polynomials, the C*-subalgebra $\mathrm{AP}(\Gamma, \mathbb{C})$, and its isometric
  $*$-algebra isomorphism with $C(\Gamma_B, \mathbb{C})$.
- `Papers.arxiv_2503_22457.IsBohrBochnerSeq`,
  `Papers.arxiv_2503_22457.exists_isBohrBochnerSeq`,
  `Papers.arxiv_2503_22457.apMean`,
  `Papers.arxiv_2503_22457.tendsto_bohrBochner_avg_apMean`,
  `Papers.arxiv_2503_22457.apMean_rightTranslate`,
  `Papers.arxiv_2503_22457.apMean_charTensor`: Bohr–Bochner sequences on countable discrete
  abelian groups, the translation-invariant mean $M$ on $\mathrm{AP}(\Gamma, \mathbb{C})$, its
  sequence-independent limit formula and Haar integral representation, and character orthogonality.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`
(`\label{s:ap}`, Section 4.1, lines 974–1048, and line 538):
- Pure frequency tensor $\chi \otimes a$ (lines 538, 1064): `charTensor`, `charTensorLI`.
- Section 4.1 (`\label{t:firstapprox}`, `\eqref{setdiffer}`, lines 982–1046):
  `DiscreteDual`, `BohrCompactification`, `bohrEmbed`, `denseRange_bohrEmbed`,
  `scalarTrigPolySubalgebra`, `IsScalarTrigPoly`, `almostPeriodicScalarSubalgebra`,
  `IsScalarAlmostPeriodic`, `bohrPullback`, `bohrLiftStarAlgEquiv`,
  `isScalarAlmostPeriodic_iff_exists_bohrLift`,
  `exists_isScalarAlmostPeriodic_iff_exists_bohrLift`, `IsBohrBochnerSeq`,
  `exists_isBohrBochnerSeq`, `apMean`, `tendsto_bohrBochner_avg_apMean`,
  `apMean_rightTranslate`, `apMean_charTensor`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace Pointwise symmDiff

namespace Papers.arxiv_2503_22457

lemma bcf_sum_apply {α β ι : Type*} [TopologicalSpace α] [SeminormedAddCommGroup β]
    (s : Finset ι) (f : ι → α →ᵇ β) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

/-! ### 1. Pure-Frequency Character Tensors -/

section CharTensor

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Pure-frequency bounded vector-valued function $\chi \otimes a \in \ell^\infty(\Gamma, Z)$
defined by $(\chi \otimes a)(\gamma) = \chi(\gamma) \cdot a$. -/
def charTensor (χ : PontryaginDual (Multiplicative Γ)) (a : Z) : Γ →ᵇ Z :=
  ofNormedAddCommGroupDiscrete (fun γ ↦ (χ (Multiplicative.ofAdd γ) : ℂ) • a) ‖a‖ fun γ ↦ by
    rw [norm_smul, Circle.norm_coe, one_mul]

theorem charTensor_def (χ : PontryaginDual (Multiplicative Γ)) (a : Z) :
    charTensor χ a =
      ofNormedAddCommGroupDiscrete (fun γ ↦ (χ (Multiplicative.ofAdd γ) : ℂ) • a) ‖a‖ fun γ ↦ by
        rw [norm_smul, Circle.norm_coe, one_mul] := rfl

@[simp, grind =]
theorem charTensor_apply (χ : PontryaginDual (Multiplicative Γ)) (a : Z) (γ : Γ) :
    charTensor χ a γ = (χ (Multiplicative.ofAdd γ) : ℂ) • a := rfl

@[simp, grind =]
theorem norm_charTensor (χ : PontryaginDual (Multiplicative Γ)) (a : Z) :
    ‖charTensor χ a‖ = ‖a‖ := by
  refine le_antisymm ((norm_le (norm_nonneg a)).mpr fun γ ↦ ?_) ?_
  · rw [charTensor_apply, norm_smul, Circle.norm_coe, one_mul]
  · calc ‖a‖ = ‖charTensor χ a 0‖ := by
          rw [charTensor_apply, ofAdd_zero, OneHomClass.map_one, Circle.coe_one, one_smul]
      _ ≤ ‖charTensor χ a‖ := norm_coe_le_norm (charTensor χ a) 0

@[simp, grind =]
theorem charTensor_zero (χ : PontryaginDual (Multiplicative Γ)) : charTensor χ (0 : Z) = 0 := by
  ext γ; simp

@[simp]
theorem charTensor_add (χ : PontryaginDual (Multiplicative Γ)) (a b : Z) :
    charTensor χ (a + b) = charTensor χ a + charTensor χ b := by ext γ; simp [smul_add]

@[simp]
theorem charTensor_sub (χ : PontryaginDual (Multiplicative Γ)) (a b : Z) :
    charTensor χ (a - b) = charTensor χ a - charTensor χ b := by ext γ; simp [smul_sub]

@[simp]
theorem charTensor_neg (χ : PontryaginDual (Multiplicative Γ)) (a : Z) :
    charTensor χ (-a) = -charTensor χ a := by ext γ; simp

@[simp]
theorem charTensor_smul (χ : PontryaginDual (Multiplicative Γ)) (c : ℂ) (a : Z) :
    charTensor χ (c • a) = c • charTensor χ a := by
  ext γ; rw [charTensor_apply, smul_apply, charTensor_apply, smul_comm]

/-- Linear isometric embedding $a \mapsto \chi \otimes a$ from $Z$ into $\ell^\infty(\Gamma, Z)$. -/
def charTensorLI (χ : PontryaginDual (Multiplicative Γ)) : Z →ₗᵢ[ℂ] (Γ →ᵇ Z) where
  toFun := charTensor χ
  map_add' := charTensor_add χ
  map_smul' := charTensor_smul χ
  norm_map' := norm_charTensor χ

theorem charTensorLI_def (χ : PontryaginDual (Multiplicative Γ)) :
    charTensorLI (Z := Z) χ =
      ⟨⟨⟨charTensor χ, charTensor_add χ⟩, charTensor_smul χ⟩, norm_charTensor χ⟩ := rfl

@[simp, grind =]
theorem charTensorLI_apply (χ : PontryaginDual (Multiplicative Γ)) (a : Z) :
    charTensorLI χ a = charTensor χ a := rfl

@[simp]
theorem charTensor_one_one :
    charTensor (1 : PontryaginDual (Multiplicative Γ)) (1 : ℂ) = 1 := by ext γ; simp

@[simp]
theorem charTensor_mul_one (χ ψ : PontryaginDual (Multiplicative Γ)) :
    charTensor χ (1 : ℂ) * charTensor ψ (1 : ℂ) = charTensor (χ * ψ) (1 : ℂ) := by ext γ; simp

@[simp]
theorem star_charTensor_one (χ : PontryaginDual (Multiplicative Γ)) :
    star (charTensor χ (1 : ℂ)) = charTensor χ⁻¹ (1 : ℂ) := by
  ext γ
  rw [BoundedContinuousFunction.star_apply, charTensor_apply, charTensor_apply, smul_eq_mul,
    mul_one, smul_eq_mul, mul_one, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]
  rfl

end CharTensor

/-! ### 2. Discrete Dual Group and the Bohr Compactification -/

section BohrCompactification

variable (Γ : Type*) [AddCommGroup Γ] [TopologicalSpace Γ]

/-- The dual group $\widehat{\Gamma}_\delta$ endowed with the discrete topology. -/
structure DiscreteDual where
  /-- Underlying continuous character on `Multiplicative Γ`. -/
  toDual : PontryaginDual (Multiplicative Γ)

namespace DiscreteDual

variable {Γ}

@[ext]
theorem ext {x y : DiscreteDual Γ} (h : x.toDual = y.toDual) : x = y := by
  cases x; cases y; congr

/-- Wrap a character $\chi \in \widehat{\Gamma}$ as an element of $\widehat{\Gamma}_\delta$. -/
def ofDual (χ : PontryaginDual (Multiplicative Γ)) : DiscreteDual Γ := ⟨χ⟩

theorem ofDual_def (χ : PontryaginDual (Multiplicative Γ)) : ofDual χ = ⟨χ⟩ := rfl

@[simp, grind =]
theorem toDual_ofDual (χ : PontryaginDual (Multiplicative Γ)) : (ofDual χ).toDual = χ := rfl

@[simp, grind =]
theorem ofDual_toDual (x : DiscreteDual Γ) : ofDual x.toDual = x := rfl

instance : CommGroup (DiscreteDual Γ) where
  mul x y := ⟨x.toDual * y.toDual⟩
  one := ⟨1⟩
  inv x := ⟨x.toDual⁻¹⟩
  mul_assoc x y z := ext (mul_assoc _ _ _)
  one_mul x := ext (one_mul _)
  mul_one x := ext (mul_one _)
  inv_mul_cancel x := ext (inv_mul_cancel _)
  mul_comm x y := ext (mul_comm _ _)

@[simp, grind =] theorem toDual_one : (1 : DiscreteDual Γ).toDual = 1 := rfl
@[simp, grind =]
theorem toDual_mul (x y : DiscreteDual Γ) : (x * y).toDual = x.toDual * y.toDual := rfl
@[simp, grind =] theorem toDual_inv (x : DiscreteDual Γ) : x⁻¹.toDual = x.toDual⁻¹ := rfl
@[simp] theorem ofDual_one : ofDual (1 : PontryaginDual (Multiplicative Γ)) = 1 := rfl
@[simp]
theorem ofDual_mul (χ ψ : PontryaginDual (Multiplicative Γ)) :
    ofDual (χ * ψ) = ofDual χ * ofDual ψ := rfl
@[simp]
theorem ofDual_inv (χ : PontryaginDual (Multiplicative Γ)) :
    ofDual χ⁻¹ = (ofDual χ)⁻¹ := rfl

instance : TopologicalSpace (DiscreteDual Γ) := ⊥
instance : DiscreteTopology (DiscreteDual Γ) := ⟨rfl⟩
instance : IsTopologicalGroup (DiscreteDual Γ) := ⟨⟩

variable (Γ) in
/-- Multiplicative group isomorphism between $\widehat{\Gamma}_\delta$ and $\widehat{\Gamma}$. -/
def mulEquiv : DiscreteDual Γ ≃* PontryaginDual (Multiplicative Γ) where
  toFun := toDual
  invFun := ofDual
  left_inv := ofDual_toDual
  right_inv := toDual_ofDual
  map_mul' := toDual_mul

@[simp, grind =] theorem mulEquiv_apply (x : DiscreteDual Γ) : mulEquiv Γ x = x.toDual := rfl
@[simp, grind =]
theorem mulEquiv_symm_apply (χ : PontryaginDual (Multiplicative Γ)) :
    (mulEquiv Γ).symm χ = ofDual χ := rfl

end DiscreteDual

/-- The Bohr compactification $\Gamma_B$ of $\Gamma$, defined as the Pontryagin dual of the
discrete dual group $\widehat{\Gamma}_\delta$. -/
abbrev BohrCompactification : Type _ := PontryaginDual (DiscreteDual Γ)

variable {Γ} in
lemma integrable_bohr
    {Z : Type*} [NormedAddCommGroup Z] [MeasurableSpace (BohrCompactification Γ)]
    [BorelSpace (BohrCompactification Γ)] (F : C(BohrCompactification Γ, Z)) :
    Integrable F (TauCeti.haarProb (BohrCompactification Γ)) :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {Γ} [DiscreteTopology Γ]

/-- Natural continuous homomorphism $i_B : \Gamma \to \Gamma_B$ sending $\gamma$ to the evaluation
character $\chi \mapsto \chi(\gamma)$ on $\widehat{\Gamma}_\delta$. -/
def bohrEmbed : Multiplicative Γ →ₜ* BohrCompactification Γ where
  toFun g := ⟨⟨⟨fun d ↦ d.toDual g, rfl⟩, fun _ _ ↦ rfl⟩, continuous_of_discreteTopology⟩
  map_one' := PontryaginDual.ext fun d ↦ OneHomClass.map_one d.toDual
  map_mul' g₁ g₂ := PontryaginDual.ext fun d ↦ MulHomClass.map_mul d.toDual g₁ g₂
  continuous_toFun := continuous_of_discreteTopology

theorem bohrEmbed_def :
    bohrEmbed (Γ := Γ) =
      ⟨⟨⟨fun g ↦ ⟨⟨⟨fun d ↦ d.toDual g, rfl⟩, fun _ _ ↦ rfl⟩, continuous_of_discreteTopology⟩,
         PontryaginDual.ext fun d ↦ OneHomClass.map_one d.toDual⟩,
        fun g₁ g₂ ↦ PontryaginDual.ext fun d ↦ MulHomClass.map_mul d.toDual g₁ g₂⟩,
       continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
theorem bohrEmbed_apply (g : Multiplicative Γ) (d : DiscreteDual Γ) :
    bohrEmbed g d = d.toDual g := rfl

/-- By Pontryagin duality for $\widehat{\Gamma}_\delta$, the image of $i_B : \Gamma \to \Gamma_B$
is dense in the Bohr compactification $\Gamma_B$. -/
theorem denseRange_bohrEmbed : DenseRange (bohrEmbed (Γ := Γ)) := by
  let H : Subgroup (BohrCompactification Γ) :=
    (bohrEmbed (Γ := Γ)).toMonoidHom.range.topologicalClosure
  have hH_closed : IsClosed (H : Set (BohrCompactification Γ)) :=
    Subgroup.isClosed_topologicalClosure _
  intro x
  change x ∈ (H : Set (BohrCompactification Γ))
  by_contra hx
  have hquot_ne : (QuotientGroup.mk x : BohrCompactification Γ ⧸ H) ≠ 1 := by
    rwa [ne_eq, QuotientGroup.eq_one_iff]
  obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_apply_ne_one hquot_ne
  let Φ : PontryaginDual (BohrCompactification Γ) :=
    PontryaginDual.map ⟨QuotientGroup.mk' H, continuous_quot_mk⟩ ψ
  have hΦx : Φ x ≠ 1 := hψ
  let eD := PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ)
  let d : DiscreteDual Γ := eD.symm Φ
  have hd_spec : eD d = Φ := eD.apply_symm_apply Φ
  have hd_one : d = 1 := by
    refine DiscreteDual.ext (PontryaginDual.ext fun g ↦ ?_)
    have hgH : bohrEmbed g ∈ H := Subgroup.le_topologicalClosure _ ⟨g, rfl⟩
    have hΦg : Φ (bohrEmbed g) = 1 := by
      change ψ (QuotientGroup.mk (bohrEmbed g)) = 1
      rw [(QuotientGroup.eq_one_iff _).mpr hgH, OneHomClass.map_one]
    have hev := congrArg (fun Ψ : PontryaginDual (BohrCompactification Γ) ↦ Ψ (bohrEmbed g)) hd_spec
    simpa [eD] using hev.trans hΦg
  rw [hd_one, map_one] at hd_spec
  exact hΦx (by rw [← hd_spec]; rfl)

end BohrCompactification

/-! ### 3. Scalar Almost Periodic Functions and the Bohr C*-Algebra Isomorphism -/

section ScalarAlmostPeriodic

variable (Γ : Type*) [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The unital $*$-subalgebra of scalar trigonometric polynomials on $\Gamma$ inside
$\ell^\infty(\Gamma, \mathbb{C})$. -/
def scalarTrigPolySubalgebra : StarSubalgebra ℂ (Γ →ᵇ ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range fun χ : PontryaginDual (Multiplicative Γ) ↦ charTensor χ (1 : ℂ))

theorem scalarTrigPolySubalgebra_def :
    scalarTrigPolySubalgebra Γ =
      StarAlgebra.adjoin ℂ
        (Set.range fun χ : PontryaginDual (Multiplicative Γ) ↦ charTensor χ (1 : ℂ)) := rfl

/-- The norm-closed C*-subalgebra $\mathrm{AP}(\Gamma, \mathbb{C})$ of complex-valued almost
periodic functions on $\Gamma$. -/
def almostPeriodicScalarSubalgebra : StarSubalgebra ℂ (Γ →ᵇ ℂ) :=
  (scalarTrigPolySubalgebra Γ).topologicalClosure

theorem almostPeriodicScalarSubalgebra_def :
    almostPeriodicScalarSubalgebra Γ = (scalarTrigPolySubalgebra Γ).topologicalClosure := rfl

instance : CompleteSpace (almostPeriodicScalarSubalgebra Γ) :=
  isClosed_closure.completeSpace_coe

variable {Γ}

/-- Predicate stating that $p \in \ell^\infty(\Gamma, \mathbb{C})$ is a scalar trigonometric
polynomial on $\Gamma$. -/
abbrev IsScalarTrigPoly (p : Γ →ᵇ ℂ) : Prop := p ∈ scalarTrigPolySubalgebra Γ

theorem isScalarTrigPoly_def (p : Γ →ᵇ ℂ) :
    IsScalarTrigPoly p ↔ p ∈ scalarTrigPolySubalgebra Γ := Iff.rfl

/-- Predicate stating that $f \in \ell^\infty(\Gamma, \mathbb{C})$ is almost periodic. -/
abbrev IsScalarAlmostPeriodic (f : Γ →ᵇ ℂ) : Prop := f ∈ almostPeriodicScalarSubalgebra Γ

theorem isScalarAlmostPeriodic_def (f : Γ →ᵇ ℂ) :
    IsScalarAlmostPeriodic f ↔ f ∈ almostPeriodicScalarSubalgebra Γ := Iff.rfl

theorem charTensor_one_mem_scalarTrigPoly (χ : PontryaginDual (Multiplicative Γ)) :
    IsScalarTrigPoly (charTensor χ (1 : ℂ)) :=
  StarAlgebra.subset_adjoin ℂ _ ⟨χ, rfl⟩

theorem IsScalarTrigPoly.isScalarAlmostPeriodic {p : Γ →ᵇ ℂ} (hp : IsScalarTrigPoly p) :
    IsScalarAlmostPeriodic p :=
  StarSubalgebra.le_topologicalClosure _ hp

/-- Bundled character $\chi \otimes 1$ as an element of $\mathrm{AP}(\Gamma, \mathbb{C})$. -/
def charScalarAP (χ : PontryaginDual (Multiplicative Γ)) : almostPeriodicScalarSubalgebra Γ :=
  ⟨charTensor χ (1 : ℂ), (charTensor_one_mem_scalarTrigPoly χ).isScalarAlmostPeriodic⟩

theorem charScalarAP_def (χ : PontryaginDual (Multiplicative Γ)) :
    (charScalarAP χ).1 = charTensor χ (1 : ℂ) := rfl

@[simp, grind =]
theorem charScalarAP_apply (χ : PontryaginDual (Multiplicative Γ)) (γ : Γ) :
    (charScalarAP χ).1 γ = (χ (Multiplicative.ofAdd γ) : ℂ) := by
  change charTensor χ (1 : ℂ) γ = _; simp

/-- As a $\mathbb{C}$-submodule, `scalarTrigPolySubalgebra Γ` equals the linear span of pure
characters $\chi \otimes 1$. -/
theorem scalarTrigPolySubalgebra_toSubmodule_eq_span :
    (scalarTrigPolySubalgebra Γ).toSubmodule =
      Submodule.span ℂ
        (Set.range fun χ : PontryaginDual (Multiplicative Γ) ↦ charTensor χ (1 : ℂ)) := by
  let R : Set (Γ →ᵇ ℂ) :=
    Set.range fun χ : PontryaginDual (Multiplicative Γ) ↦ charTensor χ (1 : ℂ)
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hf ↦ StarAlgebra.subset_adjoin ℂ R hf)
  let M : Submodule ℂ (Γ →ᵇ ℂ) := Submodule.span ℂ R
  let S : StarSubalgebra ℂ (Γ →ᵇ ℂ) :=
    { carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change a ∈ M at ha; change b ∈ M at hb
        induction ha using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨χ, rfl⟩
          induction hb using Submodule.span_induction with
          | mem _ hy =>
            rcases hy with ⟨ψ, rfl⟩
            rw [charTensor_mul_one]; exact Submodule.subset_span ⟨χ * ψ, rfl⟩
          | zero => simp
          | add u v _ _ hu hv => rw [mul_add]; exact M.add_mem hu hv
          | smul c u _ hu => rw [mul_smul_comm]; exact M.smul_mem c hu
        | zero => simp
        | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
        | smul c u _ hu => rw [smul_mul_assoc]; exact M.smul_mem c hu
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c (Submodule.subset_span ⟨1, charTensor_one_one⟩)
      star_mem' := fun {a} ha ↦ by
        change a ∈ M at ha
        induction ha using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨χ, rfl⟩
          rw [star_charTensor_one]; exact Submodule.subset_span ⟨χ⁻¹, rfl⟩
        | zero => simp
        | add u v _ _ hu hv => rw [star_add]; exact M.add_mem hu hv
        | smul c u _ hu => rw [star_smul]; exact M.smul_mem (star c) hu }
  exact fun f hf ↦ StarAlgebra.adjoin_le (S := S) (fun _ h ↦ Submodule.subset_span h) hf

/-- Explicit finite-sum characterization $p(\gamma) = \sum_{k=1}^n a_k \chi_k(\gamma)$. -/
theorem isScalarTrigPoly_iff_exists_sum (p : Γ →ᵇ ℂ) :
    IsScalarTrigPoly p ↔
      ∃ (n : ℕ) (a : Fin n → ℂ) (χ : Fin n → PontryaginDual (Multiplicative Γ)),
        p = ∑ k, a k • charTensor (χ k) (1 : ℂ) := by
  constructor
  · intro hp
    change p ∈ (scalarTrigPolySubalgebra Γ).toSubmodule at hp
    rw [scalarTrigPolySubalgebra_toSubmodule_eq_span] at hp
    induction hp using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨χ₀, rfl⟩; exact ⟨1, fun _ ↦ 1, fun _ ↦ χ₀, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨m, a, χ, rfl⟩; rcases hv with ⟨n, b, ψ, rfl⟩
      refine ⟨m + n, Fin.addCases a b, Fin.addCases χ ψ, ?_⟩
      rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]
    | smul c u _ hu =>
      rcases hu with ⟨n, a, χ, rfl⟩
      refine ⟨n, fun k ↦ c * a k, χ, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_smul c (a k) _
  · rintro ⟨n, a, χ, rfl⟩
    exact sum_mem fun k _ ↦ Subalgebra.smul_mem (scalarTrigPolySubalgebra Γ).toSubalgebra
      (charTensor_one_mem_scalarTrigPoly (χ k)) (a k)

/-- Uniform approximation characterization of $\mathrm{AP}(\Gamma, \mathbb{C})$. -/
theorem isScalarAlmostPeriodic_iff_forall_approx (f : Γ →ᵇ ℂ) :
    IsScalarAlmostPeriodic f ↔ ∀ ε : ℝ, 0 < ε → ∃ p : Γ →ᵇ ℂ, IsScalarTrigPoly p ∧ ‖f - p‖ < ε := by
  change f ∈ closure (scalarTrigPolySubalgebra Γ : Set (Γ →ᵇ ℂ)) ↔ _
  rw [Metric.mem_closure_iff]
  simp_rw [dist_eq_norm]; rfl

/-- Pullback $*$-algebra homomorphism $g \mapsto g \circ i_B$ from $C(\Gamma_B, \mathbb{C})$ into
$\ell^\infty(\Gamma, \mathbb{C})$. -/
def bohrPullback : C(BohrCompactification Γ, ℂ) →⋆ₐ[ℂ] (Γ →ᵇ ℂ) where
  toFun g := ofNormedAddCommGroupDiscrete (fun γ ↦ g (bohrEmbed (Multiplicative.ofAdd γ))) ‖g‖
    fun _ ↦ ContinuousMap.norm_coe_le_norm g _
  map_one' := by ext γ; simp
  map_mul' g₁ g₂ := by ext γ; simp
  map_zero' := by ext γ; simp
  map_add' g₁ g₂ := by ext γ; simp
  commutes' c := by ext γ; simp [Algebra.algebraMap_eq_smul_one]
  map_star' g := by ext γ; simp

theorem bohrPullback_def (g : C(BohrCompactification Γ, ℂ)) :
    bohrPullback g =
      ofNormedAddCommGroupDiscrete (fun γ ↦ g (bohrEmbed (Multiplicative.ofAdd γ))) ‖g‖
        (fun _ ↦ ContinuousMap.norm_coe_le_norm g _) := rfl

@[simp, grind =]
theorem bohrPullback_apply (g : C(BohrCompactification Γ, ℂ)) (γ : Γ) :
    bohrPullback g γ = g (bohrEmbed (Multiplicative.ofAdd γ)) := rfl

@[simp, grind =]
theorem norm_bohrPullback (g : C(BohrCompactification Γ, ℂ)) : ‖bohrPullback g‖ = ‖g‖ := by
  refine le_antisymm
    ((norm_le (norm_nonneg g)).mpr fun γ ↦ ContinuousMap.norm_coe_le_norm g _) ?_
  refine (ContinuousMap.norm_le g (norm_nonneg (bohrPullback g))).mpr fun x ↦ ?_
  refine (isClosed_le g.continuous.norm continuous_const).closure_subset_iff.mpr ?_
    (denseRange_bohrEmbed x)
  rintro _ ⟨m, rfl⟩
  simpa using norm_coe_le_norm (bohrPullback g) (Multiplicative.toAdd m)

theorem bohrPullback_injective : Function.Injective (bohrPullback (Γ := Γ)) := by
  let φLI : C(BohrCompactification Γ, ℂ) →ₗᵢ[ℂ] (Γ →ᵇ ℂ) :=
    { toLinearMap := (bohrPullback (Γ := Γ)).toAlgHom.toLinearMap
      norm_map' := norm_bohrPullback }
  exact φLI.injective

@[simp]
private theorem bohrPullback_toContinuousMap_eval (χ : PontryaginDual (Multiplicative Γ)) :
    bohrPullback
      (PontryaginDual.toContinuousMap
        (PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ)
          (DiscreteDual.ofDual χ))) =
      charTensor χ (1 : ℂ) := by ext γ; simp

private theorem bohrPullback_mem_scalarTrigPoly {q : C(BohrCompactification Γ, ℂ)}
    (hq : q ∈ PontryaginDual.trigPolySubalgebra (BohrCompactification Γ)) :
    IsScalarTrigPoly (bohrPullback q) := by
  change q ∈ (PontryaginDual.trigPolySubalgebra (BohrCompactification Γ)).toSubmodule at hq
  rw [PontryaginDual.trigPolySubalgebra_toSubmodule_eq_span] at hq
  induction hq using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨Φ, rfl⟩
    let eD := PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ)
    have hd : eD (eD.symm Φ) = Φ := eD.apply_symm_apply Φ
    rw [← hd, ← DiscreteDual.ofDual_toDual (eD.symm Φ), bohrPullback_toContinuousMap_eval]
    exact charTensor_one_mem_scalarTrigPoly (eD.symm Φ).toDual
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu =>
    rw [map_smul]
    exact Subalgebra.smul_mem (scalarTrigPolySubalgebra Γ).toSubalgebra hu c

theorem bohrPullback_mem_almostPeriodic (g : C(BohrCompactification Γ, ℂ)) :
    IsScalarAlmostPeriodic (bohrPullback g) := by
  rw [isScalarAlmostPeriodic_iff_forall_approx]
  intro ε hε
  have hmem : g ∈ (⊤ : StarSubalgebra ℂ C(BohrCompactification Γ, ℂ)) := trivial
  rw [← PontryaginDual.trigPolySubalgebra_topologicalClosure_eq_top] at hmem
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨bohrPullback q, bohrPullback_mem_scalarTrigPoly hq, ?_⟩
  rwa [← map_sub, norm_bohrPullback, ← dist_eq_norm]

private theorem range_bohrPullback_eq :
    Set.range (bohrPullback (Γ := Γ)) = (almostPeriodicScalarSubalgebra Γ : Set (Γ →ᵇ ℂ)) := by
  refine Subset.antisymm (by rintro _ ⟨g, rfl⟩; exact bohrPullback_mem_almostPeriodic g) ?_
  let φLI : C(BohrCompactification Γ, ℂ) →ₗᵢ[ℂ] (Γ →ᵇ ℂ) :=
    { toLinearMap := (bohrPullback (Γ := Γ)).toAlgHom.toLinearMap
      norm_map' := norm_bohrPullback }
  refine φLI.isometry.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr fun p hp ↦ ?_
  change p ∈ (scalarTrigPolySubalgebra Γ).toSubmodule at hp
  rw [scalarTrigPolySubalgebra_toSubmodule_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨χ, rfl⟩
    exact ⟨PontryaginDual.toContinuousMap
      (PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ)
        (DiscreteDual.ofDual χ)), bohrPullback_toContinuousMap_eval χ⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ hu hv =>
    rcases hu with ⟨u, rfl⟩; rcases hv with ⟨v, rfl⟩; exact ⟨u + v, map_add _ u v⟩
  | smul c _ _ hu => rcases hu with ⟨u, rfl⟩; exact ⟨c • u, map_smul _ c u⟩

/-- Pullback $*$-algebra isomorphism $C(\Gamma_B, \mathbb{C}) \simeq
\mathrm{AP}(\Gamma, \mathbb{C})$. -/
def bohrPullbackStarAlgEquiv :
    C(BohrCompactification Γ, ℂ) ≃⋆ₐ[ℂ] almostPeriodicScalarSubalgebra Γ :=
  let φ : C(BohrCompactification Γ, ℂ) →⋆ₐ[ℂ] almostPeriodicScalarSubalgebra Γ :=
    { toFun := fun g ↦ ⟨bohrPullback g, bohrPullback_mem_almostPeriodic g⟩
      map_one' := Subtype.ext (map_one bohrPullback)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul bohrPullback g₁ g₂)
      map_zero' := Subtype.ext (map_zero bohrPullback)
      map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add bohrPullback g₁ g₂)
      commutes' := fun c ↦ Subtype.ext (AlgHomClass.commutes bohrPullback c)
      map_star' := fun g ↦ Subtype.ext (map_star bohrPullback g) }
  StarAlgEquiv.ofBijective φ
    ⟨fun g₁ g₂ h ↦ bohrPullback_injective (congrArg Subtype.val h),
     fun f ↦ by
      have hf : f.1 ∈ Set.range (bohrPullback (Γ := Γ)) := by
        rw [range_bohrPullback_eq]; exact f.2
      rcases hf with ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩⟩

/-- Canonical C*-algebra isomorphism $i_B : \mathrm{AP}(\Gamma, \mathbb{C}) \simeq
C(\Gamma_B, \mathbb{C})$ sending each almost periodic function $f$ to its unique continuous
extension on the Bohr compactification $\Gamma_B$. -/
def bohrLiftStarAlgEquiv :
    almostPeriodicScalarSubalgebra Γ ≃⋆ₐ[ℂ] C(BohrCompactification Γ, ℂ) :=
  (bohrPullbackStarAlgEquiv (Γ := Γ)).symm

theorem bohrLiftStarAlgEquiv_def :
    bohrLiftStarAlgEquiv (Γ := Γ) = (bohrPullbackStarAlgEquiv (Γ := Γ)).symm := rfl

@[simp, grind =]
theorem bohrPullback_bohrLiftStarAlgEquiv (f : almostPeriodicScalarSubalgebra Γ) :
    bohrPullback (bohrLiftStarAlgEquiv f) = f.1 :=
  congrArg Subtype.val ((bohrPullbackStarAlgEquiv (Γ := Γ)).apply_symm_apply f)

@[simp, grind =]
theorem bohrLiftStarAlgEquiv_bohrEmbed (f : almostPeriodicScalarSubalgebra Γ) (γ : Γ) :
    bohrLiftStarAlgEquiv f (bohrEmbed (Multiplicative.ofAdd γ)) = f.1 γ := by
  rw [← bohrPullback_apply, bohrPullback_bohrLiftStarAlgEquiv]

@[simp, grind =]
theorem bohrLiftStarAlgEquiv_bohrPullback (g : C(BohrCompactification Γ, ℂ)) :
    bohrLiftStarAlgEquiv ⟨bohrPullback g, bohrPullback_mem_almostPeriodic g⟩ = g :=
  (bohrPullbackStarAlgEquiv (Γ := Γ)).symm_apply_apply g

@[simp, grind =]
theorem norm_bohrLiftStarAlgEquiv (f : almostPeriodicScalarSubalgebra Γ) :
    ‖bohrLiftStarAlgEquiv f‖ = ‖f‖ := by
  rw [← norm_bohrPullback, bohrPullback_bohrLiftStarAlgEquiv]; rfl

@[simp, grind =]
theorem bohrLiftStarAlgEquiv_charScalarAP (χ : PontryaginDual (Multiplicative Γ)) :
    bohrLiftStarAlgEquiv (charScalarAP χ) =
      PontryaginDual.toContinuousMap
        (PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ)
          (DiscreteDual.ofDual χ)) := by
  have h := bohrLiftStarAlgEquiv_bohrPullback (Γ := Γ)
    (PontryaginDual.toContinuousMap
      (PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ) (DiscreteDual.ofDual χ)))
  refine (congrArg bohrLiftStarAlgEquiv (Subtype.ext ?_)).trans h
  exact (bohrPullback_toContinuousMap_eval χ).symm

/-- Uniqueness of continuous extensions to $\Gamma_B$ along $i_B$. -/
theorem eq_of_bohrEmbed_eq {g₁ g₂ : C(BohrCompactification Γ, ℂ)}
    (h : ∀ γ : Γ, g₁ (bohrEmbed (Multiplicative.ofAdd γ)) =
      g₂ (bohrEmbed (Multiplicative.ofAdd γ))) :
    g₁ = g₂ :=
  bohrPullback_injective (BoundedContinuousFunction.ext h)

/-- **Bohr compactification characterization of $\mathrm{AP}(\Gamma, \mathbb{C})$** (bounded form):
$f \in \ell^\infty(\Gamma, \mathbb{C})$ is almost periodic if and only if $f = g \circ i_B$ for a
continuous function $g \in C(\Gamma_B, \mathbb{C})$. -/
theorem isScalarAlmostPeriodic_iff_exists_bohrLift (f : Γ →ᵇ ℂ) :
    IsScalarAlmostPeriodic f ↔
      ∃ g : C(BohrCompactification Γ, ℂ),
        ∀ γ : Γ, f γ = g (bohrEmbed (Multiplicative.ofAdd γ)) := by
  refine ⟨fun hf ↦ ⟨bohrLiftStarAlgEquiv ⟨f, hf⟩,
    fun γ ↦ (bohrLiftStarAlgEquiv_bohrEmbed ⟨f, hf⟩ γ).symm⟩, ?_⟩
  rintro ⟨g, hg⟩
  have hfeq : f = bohrPullback g := BoundedContinuousFunction.ext hg
  rw [hfeq]; exact bohrPullback_mem_almostPeriodic g

/-- **Bohr compactification characterization of $\mathrm{AP}(\Gamma, \mathbb{C})$** (unbundled
function form): an arbitrary function $f_0 : \Gamma \to \mathbb{C}$ is uniformly approximable on
$\Gamma$ by trigonometric polynomials if and only if $f_0 = g \circ i_B$ for some
$g \in C(\Gamma_B, \mathbb{C})$. -/
theorem exists_isScalarAlmostPeriodic_iff_exists_bohrLift (f₀ : Γ → ℂ) :
    (∀ ε : ℝ, 0 < ε →
      ∃ p : Γ →ᵇ ℂ, IsScalarTrigPoly p ∧ ∀ γ : Γ, ‖f₀ γ - p γ‖ < ε) ↔
      ∃ g : C(BohrCompactification Γ, ℂ),
        ∀ γ : Γ, f₀ γ = g (bohrEmbed (Multiplicative.ofAdd γ)) := by
  constructor
  · intro happrox
    obtain ⟨p₁, -, hp₁⟩ := happrox 1 one_pos
    let f : Γ →ᵇ ℂ := ofNormedAddCommGroupDiscrete f₀ (‖p₁‖ + 1) fun γ ↦ by
      have h1 : ‖f₀ γ‖ ≤ ‖p₁ γ‖ + ‖f₀ γ - p₁ γ‖ := norm_le_insert' (f₀ γ) (p₁ γ)
      linarith [norm_coe_le_norm p₁ γ, hp₁ γ]
    have hf_ap : IsScalarAlmostPeriodic f := by
      rw [isScalarAlmostPeriodic_iff_forall_approx]
      intro ε hε
      obtain ⟨p, hp, hpε⟩ := happrox (ε / 2) (half_pos hε)
      refine ⟨p, hp, lt_of_le_of_lt ((norm_le (half_pos hε).le).mpr fun γ ↦ (hpε γ).le) ?_⟩
      linarith
    exact (isScalarAlmostPeriodic_iff_exists_bohrLift f).mp hf_ap
  · rintro ⟨g, hg⟩ ε hε
    obtain ⟨p, hp, hpε⟩ := (isScalarAlmostPeriodic_iff_forall_approx (bohrPullback g)).mp
      (bohrPullback_mem_almostPeriodic g) ε hε
    refine ⟨p, hp, fun γ ↦ ?_⟩
    rw [hg γ, ← bohrPullback_apply]
    exact lt_of_le_of_lt (norm_coe_le_norm (bohrPullback g - p) γ) hpε

end ScalarAlmostPeriodic

/-! ### 4. Bohr–Bochner Sequences and the Invariant Mean on $\mathrm{AP}(\Gamma, \mathbb{C})$ -/

section BohrBochnerSeq

variable {Γ : Type*} [AddCommGroup Γ]

/-- A sequence $(H_n)_{n \in \mathbb{N}}$ of finite subsets of $\Gamma$ is a *Bohr–Bochner
sequence* if it is increasing, consists of nonempty sets exhausting $\Gamma$, and satisfies
$\lim_{n \to \infty} |(\gamma + H_n) \cap H_n^c| / |H_n| = 0$ for every $\gamma \in \Gamma$. -/
def IsBohrBochnerSeq (H : ℕ → Finset Γ) : Prop :=
  Monotone H ∧ (∀ n : ℕ, (H n).Nonempty) ∧ (⋃ n : ℕ, (H n : Set Γ)) = Set.univ ∧
    ∀ γ : Γ, Tendsto
      (fun n : ℕ ↦ (((γ +ᵥ (H n : Set Γ)) ∩ (H n : Set Γ)ᶜ).ncard : ℝ) / (H n).card)
      atTop (nhds 0)

theorem isBohrBochnerSeq_def (H : ℕ → Finset Γ) :
    IsBohrBochnerSeq H ↔
      Monotone H ∧ (∀ n : ℕ, (H n).Nonempty) ∧ (⋃ n : ℕ, (H n : Set Γ)) = Set.univ ∧
        ∀ γ : Γ, Tendsto
          (fun n : ℕ ↦ (((γ +ᵥ (H n : Set Γ)) ∩ (H n : Set Γ)ᶜ).ncard : ℝ) / (H n).card)
          atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem isBohrBochnerSeq_iff_finset [DecidableEq Γ] (H : ℕ → Finset Γ) :
    IsBohrBochnerSeq H ↔
      Monotone H ∧ (∀ n : ℕ, (H n).Nonempty) ∧ (⋃ n : ℕ, (H n : Set Γ)) = Set.univ ∧
        ∀ γ : Γ, Tendsto
          (fun n : ℕ ↦ (((γ +ᵥ H n) \ H n).card : ℝ) / (H n).card)
          atTop (nhds 0) := by
  rw [isBohrBochnerSeq_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun γ ↦ ?_
  have heq : ∀ n : ℕ, ((γ +ᵥ (H n : Set Γ)) ∩ (H n : Set Γ)ᶜ).ncard = ((γ +ᵥ H n) \ H n).card := by
    intro n
    have hset : (γ +ᵥ (H n : Set Γ)) ∩ (H n : Set Γ)ᶜ =
        (((γ +ᵥ H n) \ H n : Finset Γ) : Set Γ) := by
      rw [Finset.coe_sdiff, Finset.coe_vadd_finset, Set.sdiff_eq]
    rw [hset, Set.ncard_coe_finset]
  simp_rw [heq]

private lemma exists_large_foelner_finset [Infinite Γ] [DecidableEq Γ]
    (K : Finset Γ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ F : Finset Γ, F.Nonempty ∧ M ≤ F.card ∧
      ∀ γ ∈ K, (((γ +ᵥ F) ∆ F).card : ℝ) < ε * F.card := by
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  have _ : DiscreteTopology (Multiplicative Γ) := ⟨rfl⟩
  obtain ⟨L, hL_card⟩ := Infinite.exists_subset_card_eq Γ (M + 1)
  set δ : ℝ := min ε (1 / ((M : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hε (by positivity)
  let Kmul : Finset (Multiplicative Γ) := (K ∪ L).map Multiplicative.ofAdd.toEmbedding
  obtain ⟨Fmul, hFmul_ne, hFmul⟩ := (TauCeti.hasFoelnerSets_iff (G := Multiplicative Γ)).mp
    (TauCeti.Amenable.hasFoelnerSets (G := Multiplicative Γ)) Kmul δ hδ_pos
  let F : Finset Γ := Fmul.map Multiplicative.toAdd.toEmbedding
  have hF_ne : F.Nonempty := hFmul_ne.map
  have hF_card : F.card = Fmul.card := Finset.card_map _
  have hsymm : ∀ g : Γ, ((g +ᵥ F) ∆ F).card =
      (((Multiplicative.ofAdd g) • Fmul) ∆ Fmul).card := fun g ↦ by
    have hmap : ((g +ᵥ F) ∆ F) =
        (((Multiplicative.ofAdd g) • Fmul) ∆ Fmul).map Multiplicative.toAdd.toEmbedding := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_map, Equiv.coe_toEmbedding,
        Finset.mem_vadd_finset, Finset.mem_smul_finset, F]
      constructor
      · rintro (⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, hnx⟩ | ⟨⟨a, ha, rfl⟩, hnx⟩)
        · refine ⟨Multiplicative.ofAdd g • a, Or.inl ⟨⟨a, ha, rfl⟩, ?_⟩, rfl⟩
          intro hmem
          exact hnx ⟨Multiplicative.ofAdd g • a, hmem, rfl⟩
        · refine ⟨a, Or.inr ⟨ha, fun ⟨b, hb, hba⟩ ↦ hnx ⟨_, ⟨b, hb, rfl⟩, ?_⟩⟩, rfl⟩
          exact congrArg Multiplicative.toAdd hba
      · rintro ⟨w, ⟨⟨a, ha, rfl⟩, hnw⟩ | ⟨hw, hnw⟩, rfl⟩
        · refine Or.inl ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, fun ⟨b, hb, hbw⟩ ↦ hnw ?_⟩
          have hbeq : b = Multiplicative.ofAdd g • a := Multiplicative.toAdd.injective hbw
          exact hbeq ▸ hb
        · refine Or.inr ⟨⟨w, hw, rfl⟩, fun ⟨_, ⟨b, hb, rfl⟩, hbw⟩ ↦ hnw ⟨b, hb, ?_⟩⟩
          exact Multiplicative.toAdd.injective hbw
    rw [hmap, Finset.card_map]
  have hM_le : M ≤ F.card := by
    by_contra hlt; push Not at hlt
    obtain ⟨f₀, hf₀⟩ := hF_ne
    let T : Finset Γ := L.map ⟨fun g ↦ g + f₀, fun _ _ h ↦ add_right_cancel h⟩
    have hnot_sub : ¬ T ⊆ F := fun hsub ↦ by
      have h1 := Finset.card_le_card hsub
      have h2 : T.card = M + 1 := (Finset.card_map _).trans hL_card
      omega
    obtain ⟨_, htT, htF⟩ := Finset.not_subset.mp hnot_sub
    rcases Finset.mem_map.mp htT with ⟨g, hgL, rfl⟩
    have hbound := hFmul (Multiplicative.ofAdd g)
      (Finset.mem_map.mpr ⟨g, Finset.mem_union_right K hgL, rfl⟩)
    rw [← hsymm g, ← hF_card] at hbound
    have hmem_symm : g + f₀ ∈ (g +ᵥ F) ∆ F :=
      Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.vadd_mem_vadd_finset hf₀, htF⟩)
    have h1 : (1 : ℝ) ≤ (((g +ᵥ F) ∆ F).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨g + f₀, hmem_symm⟩
    have hFC : (F.card : ℝ) ≤ M := by exact_mod_cast hlt.le
    have hlt1 : δ * (F.card : ℝ) < 1 :=
      calc δ * (F.card : ℝ)
          ≤ (1 / ((M : ℝ) + 1)) * (M : ℝ) :=
            mul_le_mul (min_le_right _ _) hFC (Nat.cast_nonneg _) (by positivity)
        _ < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
    linarith
  refine ⟨F, hF_ne, hM_le, fun γ hγ ↦ ?_⟩
  calc (((γ +ᵥ F) ∆ F).card : ℝ)
      = ((((Multiplicative.ofAdd γ) • Fmul) ∆ Fmul).card : ℝ) := by rw [hsymm]
    _ < δ * Fmul.card :=
        hFmul _ (Finset.mem_map.mpr ⟨γ, Finset.mem_union_left L hγ, rfl⟩)
    _ ≤ ε * F.card := by
        rw [hF_card]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

/-- Every countable abelian group $\Gamma$ admits a Bohr–Bochner sequence. -/
theorem exists_isBohrBochnerSeq [Countable Γ] : ∃ H : ℕ → Finset Γ, IsBohrBochnerSeq H := by
  classical
  by_cases hfin : Finite Γ
  · let _ : Fintype Γ := Fintype.ofFinite Γ
    refine ⟨fun _ ↦ Finset.univ, (isBohrBochnerSeq_iff_finset _).mpr
      ⟨fun _ _ _ ↦ Subset.rfl, fun _ ↦ Finset.univ_nonempty, ?_, fun γ ↦ ?_⟩⟩
    · exact Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨0, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
    · simp
  · have : Infinite Γ := not_finite_iff_infinite.mp hfin
    obtain ⟨e, he_surj⟩ := exists_surjective_nat Γ
    let prefixSet (n : ℕ) : Finset Γ := (Finset.range (n + 1)).image e
    let stepSet (n : ℕ) (prev : Finset Γ) : Finset Γ :=
      (exists_large_foelner_finset (prefixSet n)
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
        ((n + 1) * (prev.card + 1))).choose ∪ prev ∪ {e (n + 1)}
    let H : ℕ → Finset Γ := fun n ↦ Nat.rec ({e 0}) stepSet n
    have hH_succ : ∀ n : ℕ, H (n + 1) = stepSet n (H n) := fun _ ↦ rfl
    have hmono : Monotone H := monotone_nat_of_le_succ fun n _ hx ↦ by
      rw [hH_succ]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have hne : ∀ n : ℕ, (H n).Nonempty := fun n ↦ by
      induction n with
      | zero => exact Finset.singleton_nonempty (e 0)
      | succ n ih => exact ih.mono (hmono (Nat.le_succ n))
    have hexhaust : (⋃ n : ℕ, (SetLike.coe (H n) : Set Γ)) = Set.univ := by
      refine Set.iUnion_eq_univ_iff.mpr fun γ ↦ ?_
      obtain ⟨k, rfl⟩ := he_surj γ
      exact ⟨k, Finset.mem_coe.mpr (by
        cases k with
        | zero => exact Finset.mem_singleton_self (e 0)
        | succ n => rw [hH_succ]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩
    refine ⟨H, (isBohrBochnerSeq_iff_finset H).mpr ⟨hmono, hne, hexhaust, fun γ ↦ ?_⟩⟩
    obtain ⟨k₀, rfl⟩ := he_surj γ
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨max k₀ N + 1, fun m hm ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hnk₀ : k₀ ≤ n := by omega
    have hnN : N ≤ n := by omega
    let req := exists_large_foelner_finset (prefixSet n)
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) ((n + 1) * ((H n).card + 1))
    set A : Finset Γ := req.choose
    obtain ⟨-, hA_card, hA_foel⟩ := req.choose_spec
    change (n + 1) * ((H n).card + 1) ≤ A.card at hA_card
    let B : Finset Γ := H n ∪ {e (n + 1)}
    have hH_eq : H (n + 1) = A ∪ B := by
      rw [hH_succ]; dsimp [stepSet, A, B]; rw [Finset.union_assoc]
    have hsdiff_sub : (e k₀ +ᵥ (A ∪ B)) \ (A ∪ B) ⊆ ((e k₀ +ᵥ A) ∆ A) ∪ (e k₀ +ᵥ B) := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
      rcases Finset.mem_vadd_finset.mp hx.1 with ⟨y, hy, rfl⟩
      rcases Finset.mem_union.mp hy with hyA | hyB
      · exact Finset.mem_union_left _
          (Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.vadd_mem_vadd_finset hyA, hx.2.1⟩))
      · exact Finset.mem_union_right _ (Finset.vadd_mem_vadd_finset hyB)
    have hcard_sdiff : (((e k₀ +ᵥ H (n + 1)) \ H (n + 1)).card : ℝ) ≤
        (((e k₀ +ᵥ A) ∆ A).card : ℝ) + ((H n).card + 1 : ℝ) := by
      rw [hH_eq]
      have hc1 := (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
      have hcB : (e k₀ +ᵥ B).card ≤ (H n).card + 1 := by
        rw [Finset.card_vadd_finset]; exact (Finset.card_union_le _ _).trans (by simp)
      exact_mod_cast hc1.trans (Nat.add_le_add_left hcB _)
    have hfoel_k₀ : (((e k₀ +ᵥ A) ∆ A).card : ℝ) < (1 / ((n : ℝ) + 1)) * A.card :=
      hA_foel (e k₀) (Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr (by omega), rfl⟩)
    have hAH : (A.card : ℝ) ≤ (H (n + 1)).card := by
      rw [hH_eq]; exact_mod_cast Finset.card_le_card Finset.subset_union_left
    have hB_le : ((H n).card + 1 : ℝ) ≤ (1 / ((n : ℝ) + 1)) * (H (n + 1)).card := by
      have hmul : ((n : ℝ) + 1) * ((H n).card + 1 : ℝ) ≤ A.card := by exact_mod_cast hA_card
      calc ((H n).card + 1 : ℝ)
          ≤ (1 / ((n : ℝ) + 1)) * A.card := by
            rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]; exact hmul
        _ ≤ (1 / ((n : ℝ) + 1)) * (H (n + 1)).card :=
            mul_le_mul_of_nonneg_left hAH (by positivity)
    have hHpos : (0 : ℝ) < (H (n + 1)).card := by exact_mod_cast (hne (n + 1)).card_pos
    have hquot_lt : (((e k₀ +ᵥ H (n + 1)) \ H (n + 1)).card : ℝ) / (H (n + 1)).card <
        2 / ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ hHpos]
      have h1 := lt_of_lt_of_le hfoel_k₀ (mul_le_mul_of_nonneg_left hAH (by positivity))
      have h2 : (1 / ((n : ℝ) + 1)) * (H (n + 1)).card + (1 / ((n : ℝ) + 1)) * (H (n + 1)).card =
          (2 / ((n : ℝ) + 1)) * (H (n + 1)).card := by ring
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    refine lt_trans hquot_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have hNn : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hnN
    have hmul_ε : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith

end BohrBochnerSeq

section ScalarMean

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

omit [DiscreteTopology Γ] in
/-- Direct proof from the Bohr–Bochner boundary condition that the finite averages of a character
$\chi \in \widehat{\Gamma}$ along any Bohr–Bochner sequence converge to $1$ if $\chi = 1$ and $0$
otherwise. -/
theorem tendsto_bohrBochner_avg_char {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (χ : PontryaginDual (Multiplicative Γ)) [Decidable (χ = 1)] :
    Tendsto (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ))
      atTop (nhds (if χ = 1 then 1 else 0)) := by
  classical
  obtain ⟨-, hne, -, hbound⟩ := (isBohrBochnerSeq_iff_finset H).mp hH
  split_ifs with hχ
  · subst hχ
    have heq : (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ •
        ∑ γ ∈ H n, ((1 : PontryaginDual (Multiplicative Γ)) (Multiplicative.ofAdd γ) : ℂ)) =
        fun _ ↦ (1 : ℂ) := by
      ext n
      have hpos : ((H n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne n).card_pos.ne'
      have hsum : ∑ γ ∈ H n,
          ((1 : PontryaginDual (Multiplicative Γ)) (Multiplicative.ofAdd γ) : ℂ) =
          (((H n).card : ℝ) : ℂ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [Complex.real_smul, hsum]
      exact_mod_cast inv_mul_cancel₀ hpos
    rw [heq]; exact tendsto_const_nhds
  · have hex : ∃ γ₀ : Γ, χ (Multiplicative.ofAdd γ₀) ≠ 1 := by
      by_contra hall; push Not at hall
      exact hχ (PontryaginDual.ext fun m ↦ hall (Multiplicative.toAdd m))
    obtain ⟨γ₀, hγ₀⟩ := hex
    let S (n : ℕ) : ℂ := ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ)
    let c : ℂ := (χ (Multiplicative.ofAdd γ₀) : ℂ) - 1
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr fun h ↦ hγ₀ (Circle.ext h)
    have hnorm_prod : ∀ n : ℕ, ‖c * S n‖ ≤
        (((γ₀ +ᵥ H n) \ H n).card : ℝ) / (H n).card +
          ((((-γ₀) +ᵥ H n) \ H n).card : ℝ) / (H n).card := fun n ↦ by
      have hshift : (χ (Multiplicative.ofAdd γ₀) : ℂ) *
          ∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ) =
          ∑ γ ∈ γ₀ +ᵥ H n, (χ (Multiplicative.ofAdd γ) : ℂ) := by
        rw [Finset.mul_sum, Finset.vadd_finset_def, Finset.sum_image]
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          change (χ (Multiplicative.ofAdd γ₀) : ℂ) * (χ (Multiplicative.ofAdd γ) : ℂ) =
            (χ (Multiplicative.ofAdd (γ₀ + γ)) : ℂ)
          rw [ofAdd_add, map_mul, Circle.coe_mul]
        · intro a _ b _ h; exact add_left_cancel h
      have hdiff : (∑ γ ∈ γ₀ +ᵥ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) -
          (∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) =
          (∑ γ ∈ (γ₀ +ᵥ H n) \ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) -
            (∑ γ ∈ H n \ (γ₀ +ᵥ H n), (χ (Multiplicative.ofAdd γ) : ℂ)) := by
        have hu1 := Finset.sum_sdiff (f := fun γ ↦ (χ (Multiplicative.ofAdd γ) : ℂ))
          (Finset.inter_subset_left (s₁ := γ₀ +ᵥ H n) (s₂ := H n))
        have hu2 := Finset.sum_sdiff (f := fun γ ↦ (χ (Multiplicative.ofAdd γ) : ℂ))
          (Finset.inter_subset_right (s₁ := γ₀ +ᵥ H n) (s₂ := H n))
        have hs1 : (γ₀ +ᵥ H n) \ ((γ₀ +ᵥ H n) ∩ H n) = (γ₀ +ᵥ H n) \ H n := by simp
        have hs2 : H n \ ((γ₀ +ᵥ H n) ∩ H n) = H n \ (γ₀ +ᵥ H n) := by ext x; simp
        rw [hs1] at hu1; rw [hs2] at hu2
        linear_combination hu2 - hu1
      have hcard_rev : (H n \ (γ₀ +ᵥ H n)).card = (((-γ₀) +ᵥ H n) \ H n).card := by
        rw [← Finset.card_vadd_finset (-γ₀) (H n \ (γ₀ +ᵥ H n)), Finset.vadd_finset_sdiff,
          neg_vadd_vadd]
      have hprod_eq : c * S n = ((H n).card : ℝ)⁻¹ •
          ((∑ γ ∈ (γ₀ +ᵥ H n) \ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) -
            (∑ γ ∈ H n \ (γ₀ +ᵥ H n), (χ (Multiplicative.ofAdd γ) : ℂ))) := by
        calc c * S n
            = c * (((((H n).card : ℝ)⁻¹ : ℝ) : ℂ) *
                ∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) := by
                simp only [S, Complex.real_smul]
          _ = (((((H n).card : ℝ)⁻¹ : ℝ) : ℂ)) *
                (((χ (Multiplicative.ofAdd γ₀) : ℂ) - 1) *
                  ∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) := by
                dsimp [c]; ring
          _ = (((((H n).card : ℝ)⁻¹ : ℝ) : ℂ)) *
                ((∑ γ ∈ γ₀ +ᵥ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) -
                  (∑ γ ∈ H n, (χ (Multiplicative.ofAdd γ) : ℂ))) := by
                rw [sub_mul, one_mul, hshift]
          _ = ((H n).card : ℝ)⁻¹ •
                ((∑ γ ∈ (γ₀ +ᵥ H n) \ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) -
                  (∑ γ ∈ H n \ (γ₀ +ᵥ H n), (χ (Multiplicative.ofAdd γ) : ℂ))) := by
                rw [hdiff, Complex.real_smul]
      rw [hprod_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
      have hn1 : ‖∑ γ ∈ (γ₀ +ᵥ H n) \ H n, (χ (Multiplicative.ofAdd γ) : ℂ)‖ ≤
          ((γ₀ +ᵥ H n) \ H n).card :=
        (norm_sum_le _ _).trans_eq (by simp [Circle.norm_coe])
      have hn2 : ‖∑ γ ∈ H n \ (γ₀ +ᵥ H n), (χ (Multiplicative.ofAdd γ) : ℂ)‖ ≤
          (((-γ₀) +ᵥ H n) \ H n).card := by
        rw [← hcard_rev]
        exact (norm_sum_le _ _).trans_eq (by simp [Circle.norm_coe])
      calc ((H n).card : ℝ)⁻¹ * ‖(∑ γ ∈ (γ₀ +ᵥ H n) \ H n, (χ (Multiplicative.ofAdd γ) : ℂ)) -
            (∑ γ ∈ H n \ (γ₀ +ᵥ H n), (χ (Multiplicative.ofAdd γ) : ℂ))‖
          ≤ ((H n).card : ℝ)⁻¹ *
            ((((γ₀ +ᵥ H n) \ H n).card : ℝ) + ((((-γ₀) +ᵥ H n) \ H n).card : ℝ)) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hn1 hn2)) (by positivity)
        _ = (((γ₀ +ᵥ H n) \ H n).card : ℝ) / (H n).card +
            ((((-γ₀) +ᵥ H n) \ H n).card : ℝ) / (H n).card := by ring
    have htend_rhs : Tendsto (fun n : ℕ ↦
        (((γ₀ +ᵥ H n) \ H n).card : ℝ) / (H n).card +
          ((((-γ₀) +ᵥ H n) \ H n).card : ℝ) / (H n).card) atTop (nhds 0) := by
      simpa using (hbound γ₀).add (hbound (-γ₀))
    have htend_prod : Tendsto (fun n : ℕ ↦ c * S n) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_prod htend_rhs)
    simpa [S, inv_mul_cancel_left₀ hc_ne] using htend_prod.const_mul c⁻¹

private lemma norm_integral_bohrLift_le [MeasurableSpace (BohrCompactification Γ)]
    [BorelSpace (BohrCompactification Γ)] (f : almostPeriodicScalarSubalgebra Γ) :
    ‖∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
      ∂TauCeti.haarProb (BohrCompactification Γ)‖ ≤ ‖f‖ :=
  calc ‖∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
        ∂TauCeti.haarProb (BohrCompactification Γ)‖
      ≤ ∫ x : BohrCompactification Γ, ‖bohrLiftStarAlgEquiv f x‖
        ∂TauCeti.haarProb (BohrCompactification Γ) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : BohrCompactification Γ, ‖bohrLiftStarAlgEquiv f‖
        ∂TauCeti.haarProb (BohrCompactification Γ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm _ x)
    _ = ‖f‖ := by simp

/-- The invariant mean $M : \mathrm{AP}(\Gamma, \mathbb{C}) \to \mathbb{C}$, constructed via
normalized Haar integration on $\Gamma_B$ and coinciding with the Bohr–Bochner limit along every
Bohr–Bochner sequence. -/
def apMean : almostPeriodicScalarSubalgebra Γ →L[ℂ] ℂ :=
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
          ∂TauCeti.haarProb (BohrCompactification Γ)
      map_add' := fun f₁ f₂ ↦ by
        rw [map_add]
        exact integral_add (integrable_bohr (bohrLiftStarAlgEquiv f₁))
          (integrable_bohr (bohrLiftStarAlgEquiv f₂))
      map_smul' := fun c f ↦ by
        rw [map_smul]; simpa using integral_smul c (fun x ↦ bohrLiftStarAlgEquiv f x) }
    1 fun f ↦ by rw [one_mul]; exact norm_integral_bohrLift_le f

theorem apMean_def (f : almostPeriodicScalarSubalgebra Γ) :
    apMean f =
      (let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
       have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
       ∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
         ∂TauCeti.haarProb (BohrCompactification Γ)) := rfl

/-- Haar integral representation $M(f) = \int_{\Gamma_B} i_B(f)\,d\mu$. -/
theorem apMean_eq_integral_bohrLift [m : MeasurableSpace (BohrCompactification Γ)]
    [hb : BorelSpace (BohrCompactification Γ)] (f : almostPeriodicScalarSubalgebra Γ) :
    apMean f =
      ∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
        ∂TauCeti.haarProb (BohrCompactification Γ) := by
  rcases hb with ⟨rfl⟩; rfl

theorem norm_apMean_le (f : almostPeriodicScalarSubalgebra Γ) : ‖apMean f‖ ≤ ‖f‖ := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift]; exact norm_integral_bohrLift_le f

@[simp, grind =]
theorem apMean_one : apMean (1 : almostPeriodicScalarSubalgebra Γ) = 1 := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift, map_one]; simp

@[simp]
theorem apMean_star (f : almostPeriodicScalarSubalgebra Γ) :
    apMean (star f) = star (apMean f) := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift, apMean_eq_integral_bohrLift, map_star]; exact integral_conj

/-- **Character mean orthogonality**: $M(\chi \otimes 1) = 1$ if $\chi = 1$ and $0$ if
$\chi \ne 1$. -/
@[simp, grind =]
theorem apMean_charTensor (χ : PontryaginDual (Multiplicative Γ)) [Decidable (χ = 1)] :
    apMean (charScalarAP χ) = if χ = 1 then 1 else 0 := by
  classical
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift, bohrLiftStarAlgEquiv_charScalarAP]
  let Φ : PontryaginDual (BohrCompactification Γ) :=
    PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ) (DiscreteDual.ofDual χ)
  simp_rw [PontryaginDual.toContinuousMap_apply]
  rw [PontryaginDual.integral_eq_ite]
  have hiff : Φ = 1 ↔ χ = 1 :=
    ⟨fun hΦ ↦ congrArg DiscreteDual.toDual
      ((PontryaginDual.evalContinuousMulEquivOfDiscrete (DiscreteDual Γ)).injective
        (hΦ.trans (map_one _).symm)),
     by rintro rfl; simp [Φ]⟩
  change (if Φ = 1 then (1 : ℂ) else 0) = if χ = 1 then 1 else 0
  by_cases h : χ = 1
  · have hΦ : Φ = 1 := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hΦ)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
  · have hΦ : Φ ≠ 1 := fun h1 ↦ h (hiff.mp h1)
    rw [ite_eq_right_iff.mpr (fun h1 ↦ False.elim (hΦ h1)),
      ite_eq_right_iff.mpr (fun h1 ↦ False.elim (h h1))]

/-- **Bohr–Bochner limit formula for the mean $M(f)$**, independent of the choice of Bohr–Bochner
sequence $(H_n)$. -/
theorem tendsto_bohrBochner_avg_apMean {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (f : almostPeriodicScalarSubalgebra Γ) :
    Tendsto (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, f.1 γ)
      atTop (nhds (apMean f)) := by
  classical
  have hne : ∀ n : ℕ, (H n).Nonempty := hH.2.1
  let avg (g : Γ →ᵇ ℂ) (n : ℕ) : ℂ := ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, g γ
  have havg_norm : ∀ (g : Γ →ᵇ ℂ) (n : ℕ), ‖avg g n‖ ≤ ‖g‖ := fun g n ↦ by
    change ‖((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, g γ‖ ≤ ‖g‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpos : (0 : ℝ) < (H n).card := by exact_mod_cast (hne n).card_pos
    rw [inv_mul_le_iff₀ hpos]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun γ _ ↦ norm_coe_le_norm g γ).trans_eq (by simp))
  have htrig : ∀ (p : Γ →ᵇ ℂ) (hp : IsScalarTrigPoly p),
      Tendsto (avg p) atTop (nhds (apMean ⟨p, hp.isScalarAlmostPeriodic⟩)) := by
    intro p hp
    rcases (isScalarTrigPoly_iff_exists_sum p).mp hp with ⟨m, a, χ, rfl⟩
    have havg_eq : avg (∑ k, a k • charTensor (χ k) (1 : ℂ)) =
        fun n ↦ ∑ k, a k *
          (((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, (χ k (Multiplicative.ofAdd γ) : ℂ)) := by
      ext n
      simp only [avg, bcf_sum_apply, smul_apply, charTensor_apply, smul_eq_mul, mul_one]
      rw [Finset.sum_comm, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, Complex.real_smul]; ring
    have hmean_eq : apMean ⟨∑ k, a k • charTensor (χ k) (1 : ℂ), hp.isScalarAlmostPeriodic⟩ =
        ∑ k, a k * apMean (charScalarAP (χ k)) := by
      have hsub : (⟨∑ k, a k • charTensor (χ k) (1 : ℂ), hp.isScalarAlmostPeriodic⟩ :
          almostPeriodicScalarSubalgebra Γ) = ∑ k, a k • charScalarAP (χ k) := by
        ext γ; simp [charScalarAP_def]
      rw [hsub, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
    rw [havg_eq, hmean_eq]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    rw [apMean_charTensor]
    exact (tendsto_bohrBochner_avg_char hH (χ k)).const_mul (a k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp, hfp⟩ :=
    (isScalarAlmostPeriodic_iff_forall_approx f.1).mp f.2 (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htrig p hp) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have havg_sub : avg f.1 n - avg p n = avg (f.1 - p) n := by
    change ((H n).card : ℝ)⁻¹ • (∑ γ ∈ H n, f.1 γ) - ((H n).card : ℝ)⁻¹ • (∑ γ ∈ H n, p γ) =
      ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, (f.1 - p) γ
    rw [← smul_sub, ← Finset.sum_sub_distrib]; rfl
  have hd1 : ‖avg f.1 n - avg p n‖ < ε / 3 := by
    rw [havg_sub]; exact lt_of_le_of_lt (havg_norm (f.1 - p) n) hfp
  have hd2 : ‖avg p n - apMean ⟨p, hp.isScalarAlmostPeriodic⟩‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  have hd3 : ‖apMean ⟨p, hp.isScalarAlmostPeriodic⟩ - apMean f‖ < ε / 3 := by
    rw [← map_sub]; refine lt_of_le_of_lt (norm_apMean_le _) ?_
    change ‖p - f.1‖ < ε / 3; rwa [norm_sub_rev]
  have htri1 := norm_add_le
    (avg f.1 n - avg p n + (avg p n - apMean ⟨p, hp.isScalarAlmostPeriodic⟩))
    (apMean ⟨p, hp.isScalarAlmostPeriodic⟩ - apMean f)
  have htri2 := norm_add_le (avg f.1 n - avg p n) (avg p n - apMean ⟨p, hp.isScalarAlmostPeriodic⟩)
  have hsum_eq : avg f.1 n - apMean f =
      (avg f.1 n - avg p n + (avg p n - apMean ⟨p, hp.isScalarAlmostPeriodic⟩)) +
        (apMean ⟨p, hp.isScalarAlmostPeriodic⟩ - apMean f) := by ring
  rw [hsum_eq]; linarith

/-- Right-translation operator $D_{\gamma'} : \ell^\infty(\Gamma, Z) \to \ell^\infty(\Gamma, Z)$,
$(D_{\gamma'} f)(\gamma) = f(\gamma - \gamma')$. -/
def rightTranslate {Z : Type*} [NormedAddCommGroup Z] (γ' : Γ) (f : Γ →ᵇ Z) : Γ →ᵇ Z :=
  ofNormedAddCommGroupDiscrete (fun γ ↦ f (γ - γ')) ‖f‖ fun γ ↦ norm_coe_le_norm f (γ - γ')

theorem rightTranslate_def {Z : Type*} [NormedAddCommGroup Z] (γ' : Γ) (f : Γ →ᵇ Z) :
    rightTranslate γ' f =
      ofNormedAddCommGroupDiscrete (fun γ ↦ f (γ - γ')) ‖f‖
        (fun γ ↦ norm_coe_le_norm f (γ - γ')) := rfl

@[simp, grind =]
theorem rightTranslate_apply {Z : Type*} [NormedAddCommGroup Z] (γ' : Γ) (f : Γ →ᵇ Z) (γ : Γ) :
    rightTranslate γ' f γ = f (γ - γ') := rfl

theorem rightTranslate_mem_almostPeriodicScalar (γ' : Γ) {f : Γ →ᵇ ℂ}
    (hf : IsScalarAlmostPeriodic f) :
    IsScalarAlmostPeriodic (rightTranslate γ' f) := by
  rcases (isScalarAlmostPeriodic_iff_exists_bohrLift f).mp hf with ⟨g, hg⟩
  refine (isScalarAlmostPeriodic_iff_exists_bohrLift _).mpr
    ⟨⟨fun x ↦ g (x * (bohrEmbed (Multiplicative.ofAdd γ'))⁻¹),
      g.continuous.comp (continuous_id.mul continuous_const)⟩, fun γ ↦ ?_⟩
  rw [rightTranslate_apply, hg (γ - γ')]
  change g (bohrEmbed (Multiplicative.ofAdd (γ - γ'))) =
    g (bohrEmbed (Multiplicative.ofAdd γ) * (bohrEmbed (Multiplicative.ofAdd γ'))⁻¹)
  rw [ofAdd_sub, map_div, div_eq_mul_inv]

/-- Translation invariance of the mean: $M(D_{\gamma'} f) = M(f)$. -/
@[simp, grind =]
theorem apMean_rightTranslate (γ' : Γ) (f : almostPeriodicScalarSubalgebra Γ) :
    apMean ⟨rightTranslate γ' f.1, rightTranslate_mem_almostPeriodicScalar γ' f.2⟩ = apMean f := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift, apMean_eq_integral_bohrLift]
  let y₀ : BohrCompactification Γ := (bohrEmbed (Multiplicative.ofAdd γ'))⁻¹
  let Gf := bohrLiftStarAlgEquiv f
  have hlift : bohrLiftStarAlgEquiv
      ⟨rightTranslate γ' f.1, rightTranslate_mem_almostPeriodicScalar γ' f.2⟩ =
      ⟨fun x ↦ Gf (x * y₀), Gf.continuous.comp (continuous_id.mul continuous_const)⟩ := by
    refine eq_of_bohrEmbed_eq fun γ ↦ ?_
    rw [bohrLiftStarAlgEquiv_bohrEmbed, rightTranslate_apply]
    have hsub : bohrEmbed (Multiplicative.ofAdd γ) * y₀ =
        bohrEmbed (Multiplicative.ofAdd (γ - γ')) := by
      rw [ofAdd_sub, map_div, div_eq_mul_inv]
    change f.1 (γ - γ') = Gf (bohrEmbed (Multiplicative.ofAdd γ) * y₀)
    rw [hsub, bohrLiftStarAlgEquiv_bohrEmbed]
  rw [hlift]
  exact integral_mul_right_eq_self (fun x ↦ Gf x) y₀

/-- Positivity of $M$: if $\mathrm{Re}(f(\gamma)) \ge 0$ for all $\gamma \in \Gamma$, then
$\mathrm{Re}(M(f)) \ge 0$. -/
theorem apMean_re_nonneg {f : almostPeriodicScalarSubalgebra Γ}
    (hf : ∀ γ : Γ, 0 ≤ (f.1 γ).re) : 0 ≤ (apMean f).re := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift]
  have hre := (Complex.reCLM.integral_comp_comm
    (integrable_bohr (bohrLiftStarAlgEquiv f))).symm
  change (∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
    ∂TauCeti.haarProb (BohrCompactification Γ)).re =
    ∫ x : BohrCompactification Γ, (bohrLiftStarAlgEquiv f x).re
    ∂TauCeti.haarProb (BohrCompactification Γ) at hre
  rw [hre]
  refine integral_nonneg fun x ↦ ?_
  refine (isClosed_le continuous_const
    (Complex.continuous_re.comp (bohrLiftStarAlgEquiv f).continuous)).closure_subset_iff.mpr ?_
    (denseRange_bohrEmbed x)
  rintro _ ⟨m, rfl⟩
  change 0 ≤ (bohrLiftStarAlgEquiv f (bohrEmbed (Multiplicative.ofAdd (Multiplicative.toAdd m)))).re
  rw [bohrLiftStarAlgEquiv_bohrEmbed]
  exact hf (Multiplicative.toAdd m)

/-- If $f \in \mathrm{AP}(\Gamma, \mathbb{C})$ is real-valued on $\Gamma$, then $M(f)$ is real. -/
theorem apMean_im_eq_zero {f : almostPeriodicScalarSubalgebra Γ}
    (hf : ∀ γ : Γ, (f.1 γ).im = 0) : (apMean f).im = 0 := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apMean_eq_integral_bohrLift]
  have him := (Complex.imCLM.integral_comp_comm
    (integrable_bohr (bohrLiftStarAlgEquiv f))).symm
  change (∫ x : BohrCompactification Γ, bohrLiftStarAlgEquiv f x
    ∂TauCeti.haarProb (BohrCompactification Γ)).im =
    ∫ x : BohrCompactification Γ, (bohrLiftStarAlgEquiv f x).im
    ∂TauCeti.haarProb (BohrCompactification Γ) at him
  rw [him]
  have hzero : ∀ x : BohrCompactification Γ, (bohrLiftStarAlgEquiv f x).im = 0 := fun x ↦ by
    refine (isClosed_eq (Complex.continuous_im.comp (bohrLiftStarAlgEquiv f).continuous)
      continuous_const).closure_subset_iff.mpr ?_ (denseRange_bohrEmbed x)
    rintro _ ⟨m, rfl⟩
    change (bohrLiftStarAlgEquiv f (bohrEmbed (Multiplicative.ofAdd (Multiplicative.toAdd m)))).im
      = 0
    rw [bohrLiftStarAlgEquiv_bohrEmbed]
    exact hf (Multiplicative.toAdd m)
  rw [integral_congr_ae (Eventually.of_forall hzero), integral_zero]

end ScalarMean

end Papers.arxiv_2503_22457
