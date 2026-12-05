module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ModularFunctional
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Topology.UniformSpace.Pi

/-!
# Core Modular, Dual-Pairing, and Elementary-Resistance Definitions

Shared topological-module carriers, finitely-supported dual pairings, elementary resistances, and
finite-subset Moreau--Yosida approximants for *Nonlinear resistance forms* by Simon Puchert and
Marcel Schmidt (`arXiv:2507.03426v1`), proved under standard Lean axioms.

## Main declarations

* **Abstract convex analysis & modular topologies (Section 2)**:
  `Papers.arxiv_2507_03426.SeqLowerSemicontinuous`,
  `Papers.arxiv_2507_03426.IsReflexiveModular`,
  `Papers.arxiv_2507_03426.luxemburgKernelSubmodule`,
  `Papers.arxiv_2507_03426.LuxemburgQuotient`,
  `Papers.arxiv_2507_03426.mkLuxemburgQuotient`,
  `Papers.arxiv_2507_03426.luxemburgQuotientToAmbient`,
  `Papers.arxiv_2507_03426.FormDomainModule`.
* **Function spaces, dual pairing & elementary resistance (Section 3)**:
  `Papers.arxiv_2507_03426.finsuppPairing`, `Papers.arxiv_2507_03426.diracFinsupp`,
  `Papers.arxiv_2507_03426.continuous_linearMap_pi_iff`,
  `Papers.arxiv_2507_03426.finsuppPairing_surjective`,
  `Papers.arxiv_2507_03426.constSubmodule`,
  `Papers.arxiv_2507_03426.elementaryResistance`,
  `Papers.arxiv_2507_03426.elementaryResistanceInfty`,
  `Papers.arxiv_2507_03426.boundaryExtension`,
  `Papers.arxiv_2507_03426.approxForm`, `Papers.arxiv_2507_03426.extendFromFinset`.

## Source correspondence

Read against `25_nonlinear_resistance_forms_2.tex`
(`arXiv:2507.03426v1`):
* Section 2 (`\label{section:convex analysis}`, lines 330--850): sequential lower semicontinuity,
  reflexivity of symmetric modular functionals, Luxemburg kernel quotient space, and the form
  topology $\mathfrak{T}_\varrho$.
* Section 3 (`\label{section:elementary resistance}`, `\label{definition:elementary resistance}`,
  `\label{remark:resistance to boundary point}`, `\label{subsection:finite approximation}`,
  lines 942--1276): pointwise dual pairing with $\mathcal{F}_c(X)$, elementary resistances $R$
  and $R_\infty$, boundary extension $\mathcal{E}_\Delta$, and finite-subset Moreau--Yosida
  approximants $\mathcal{E}_p^{(\alpha, K)}$.

## Formalization notes

Statement discrepancies in Proposition 3.3(a), Lemma 4.8, and Remark 5.12(a) are documented in
`Papers/arxiv_2507_03426/README.md` (`## Formalization Notes`) and proved in
`ElementaryResistance.lean`, `FiniteApproximation.lean`, and `PResistanceExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Section 2 Carriers: Sequential LSC, Reflexivity, Luxemburg Quotient & Form Topology -/

section Section2Defs

/-- Sequential lower semicontinuity of an extended-nonnegative functional
$\varrho : V \to [0,\infty]$: for every sequence $x_n \to x$ in $V$,
$\varrho(x) \le \liminf_{n \to \infty} \varrho(x_n)$. -/
def SeqLowerSemicontinuous {V : Type*} [TopologicalSpace V] (ρ : V → ℝ≥0∞) : Prop :=
  ∀ (u : ℕ → V) (x : V), Tendsto u atTop (𝓝 x) → ρ x ≤ liminf (fun n ↦ ρ (u n)) atTop

theorem seqLowerSemicontinuous_def {V : Type*} [TopologicalSpace V] (ρ : V → ℝ≥0∞) :
    SeqLowerSemicontinuous ρ =
      (∀ (u : ℕ → V) (x : V), Tendsto u atTop (𝓝 x) → ρ x ≤ liminf (fun n ↦ ρ (u n)) atTop) := by
  rfl

@[simp, grind =]
theorem seqLowerSemicontinuous_iff {V : Type*} [TopologicalSpace V] (ρ : V → ℝ≥0∞) :
    SeqLowerSemicontinuous ρ ↔
      ∀ (u : ℕ → V) (x : V), Tendsto u atTop (𝓝 x) → ρ x ≤ liminf (fun n ↦ ρ (u n)) atTop := by
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}

/-- A symmetric grounded convex functional $\varrho$ is *reflexive* if the canonical evaluation map
from $(M(\varrho), \|\cdot\|_L)$ into its strong bidual has dense range. -/
def IsReflexiveModular (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) : Prop :=
  DenseRange (NormedSpace.inclusionInDoubleDual ℝ (hρ.LuxemburgModule hsym))

theorem isReflexiveModular_def (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    IsReflexiveModular hρ hsym =
      DenseRange (NormedSpace.inclusionInDoubleDual ℝ (hρ.LuxemburgModule hsym)) := by
  rfl

@[simp, grind =]
theorem isReflexiveModular_iff (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    IsReflexiveModular hρ hsym ↔
      DenseRange (NormedSpace.inclusionInDoubleDual ℝ (hρ.LuxemburgModule hsym)) := by
  rfl

/-- The kernel $\{x \in V \mid \|x\|_{L,\varrho} = 0\}$ of the Luxemburg seminorm as an
$\mathbb{R}$-submodule of $V$. -/
def luxemburgKernelSubmodule (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    Submodule ℝ V where
  carrier := {x : V | Convex.luxemburgFunctional ρ x = 0}
  zero_mem' := hρ.luxemburgFunctional_zero
  add_mem' {x y} hx hy := by
    change Convex.luxemburgFunctional ρ x = 0 at hx
    change Convex.luxemburgFunctional ρ y = 0 at hy
    exact le_antisymm ((hρ.luxemburgFunctional_add_le x y).trans_eq (by rw [hx, hy, add_zero]))
      bot_le
  smul_mem' a x hx := by
    change Convex.luxemburgFunctional ρ x = 0 at hx
    change Convex.luxemburgFunctional ρ (a • x) = 0
    rw [hρ.luxemburgFunctional_smul_of_symm hsym a x, hx, mul_zero]

@[simp, grind =]
theorem mem_luxemburgKernelSubmodule_iff (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : V) :
    x ∈ luxemburgKernelSubmodule hρ hsym ↔ Convex.luxemburgFunctional ρ x = 0 := by
  rfl

/-- Every element of `luxemburgKernelSubmodule` belongs to `hρ.modularConeSubmodule hsym`. -/
theorem luxemburgKernelSubmodule_le_modularCone (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) :
    luxemburgKernelSubmodule hρ hsym ≤ hρ.modularConeSubmodule hsym := fun x hx ↦ by
  rw [hρ.mem_modularConeSubmodule hsym, ← hρ.luxemburgFunctional_lt_top_iff]
  rw [mem_luxemburgKernelSubmodule_iff] at hx
  rw [hx]
  exact ENNReal.zero_lt_top

/-- The normed quotient space $(M(\varrho) / \ker \|\cdot\|_L, \|\cdot\|_L)$, realized via
`Seminorm.LocalQuotient (hρ.luxemburgSeminorm hsym)`. -/
abbrev LuxemburgQuotient (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) : Type _ :=
  (hρ.luxemburgSeminorm hsym).LocalQuotient

/-- Canonical quotient projection $M(\varrho) \to M(\varrho) / \ker \|\cdot\|_L$. -/
abbrev mkLuxemburgQuotient (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    hρ.modularConeSubmodule hsym →ₗ[ℝ] LuxemburgQuotient hρ hsym :=
  (hρ.luxemburgSeminorm hsym).toLocalQuotient

/-- Surjectivity of `mkLuxemburgQuotient`. -/
theorem surjective_mkLuxemburgQuotient (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Function.Surjective (mkLuxemburgQuotient hρ hsym) :=
  (hρ.luxemburgSeminorm hsym).surjective_toLocalQuotient

@[grind =]
theorem norm_mkLuxemburgQuotient (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    ‖mkLuxemburgQuotient hρ hsym x‖ = (Convex.luxemburgFunctional ρ x.1).toReal :=
  ((hρ.luxemburgSeminorm hsym).norm_toLocalQuotient x).trans (hρ.luxemburgSeminorm_apply hsym x)

@[grind =]
theorem mkLuxemburgQuotient_eq_zero_iff (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    mkLuxemburgQuotient hρ hsym x = 0 ↔ Convex.luxemburgFunctional ρ x.1 = 0 := by
  rw [(hρ.luxemburgSeminorm hsym).toLocalQuotient_eq_zero_iff, hρ.luxemburgSeminorm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hlt : Convex.luxemburgFunctional ρ x.1 < ⊤ :=
    (hρ.luxemburgFunctional_lt_top_iff x.1).mpr ((hρ.mem_modularConeSubmodule hsym).mp x.2)
  exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right hlt.ne

/-- Canonical injective linear map $[x] \mapsto [x]$ from $M(\varrho) / \ker \|\cdot\|_L$ into
$V / \ker \|\cdot\|_L$. -/
def luxemburgQuotientToAmbient (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    LuxemburgQuotient hρ hsym →ₗ[ℝ] V ⧸ luxemburgKernelSubmodule hρ hsym :=
  (Submodule.liftQ (LinearMap.ker (mkLuxemburgQuotient hρ hsym))
    ((luxemburgKernelSubmodule hρ hsym).mkQ.comp (hρ.modularConeSubmodule hsym).subtype)
    fun x hx ↦ by
      rw [LinearMap.mem_ker, mkLuxemburgQuotient_eq_zero_iff] at hx
      exact (Submodule.Quotient.mk_eq_zero (luxemburgKernelSubmodule hρ hsym)).mpr hx).comp
    (LinearMap.quotKerEquivOfSurjective (mkLuxemburgQuotient hρ hsym)
      (surjective_mkLuxemburgQuotient hρ hsym)).symm.toLinearMap

@[simp, grind =]
theorem luxemburgQuotientToAmbient_mk (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    luxemburgQuotientToAmbient hρ hsym (mkLuxemburgQuotient hρ hsym x) =
      Submodule.Quotient.mk x.1 := by
  rw [luxemburgQuotientToAmbient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- Injectivity of `luxemburgQuotientToAmbient`. -/
theorem injective_luxemburgQuotientToAmbient (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Function.Injective (luxemburgQuotientToAmbient hρ hsym) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := surjective_mkLuxemburgQuotient hρ hsym q
  rw [LinearMap.mem_ker, luxemburgQuotientToAmbient_mk, Submodule.Quotient.mk_eq_zero,
    mem_luxemburgKernelSubmodule_iff] at hq
  exact (mkLuxemburgQuotient_eq_zero_iff hρ hsym x).mpr hq

/-- The modular space $M(\varrho)$ equipped with the combined locally convex form topology
$\mathfrak{T}_\varrho$ generated by $\mathfrak{T}|_{M(\varrho)}$ and $\|\cdot\|_{L,\varrho}$. -/
@[ext]
structure FormDomainModule [TopologicalSpace V] [IsTopologicalAddGroup V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) where
  /-- Underlying element of `hρ.modularConeSubmodule hsym`. -/
  toModular : hρ.modularConeSubmodule hsym

section FormDomainTopology

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

instance instZeroFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Zero (FormDomainModule hρ hsym) := ⟨⟨0⟩⟩

instance instAddFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Add (FormDomainModule hρ hsym) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩

instance instNegFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Neg (FormDomainModule hρ hsym) := ⟨fun x ↦ ⟨-x.1⟩⟩

instance instSubFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Sub (FormDomainModule hρ hsym) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩

instance instSMulNatFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : SMul ℕ (FormDomainModule hρ hsym) := ⟨fun n x ↦ ⟨n • x.1⟩⟩

instance instSMulIntFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : SMul ℤ (FormDomainModule hρ hsym) := ⟨fun n x ↦ ⟨n • x.1⟩⟩

instance instSMulRealFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : SMul ℝ (FormDomainModule hρ hsym) := ⟨fun r x ↦ ⟨r • x.1⟩⟩

/-- Additive commutative group structure on `FormDomainModule`. -/
instance instAddCommGroupFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : AddCommGroup (FormDomainModule hρ hsym) where
  add_assoc _ _ _ := FormDomainModule.ext (add_assoc _ _ _)
  zero_add _ := FormDomainModule.ext (zero_add _)
  add_zero _ := FormDomainModule.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := FormDomainModule.ext (zero_smul ℕ _)
  nsmul_succ n _ := FormDomainModule.ext (succ_nsmul _ n)
  zsmul n x := n • x
  zsmul_zero' _ := FormDomainModule.ext (zero_smul ℤ _)
  zsmul_succ' n _ := FormDomainModule.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := FormDomainModule.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := FormDomainModule.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := FormDomainModule.ext (neg_add_cancel _)
  add_comm _ _ := FormDomainModule.ext (add_comm _ _)

/-- Real module structure on `FormDomainModule`. -/
instance instModuleFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Module ℝ (FormDomainModule hρ hsym) where
  one_smul _ := FormDomainModule.ext (one_smul ℝ _)
  mul_smul _ _ _ := FormDomainModule.ext (mul_smul _ _ _)
  smul_zero _ := FormDomainModule.ext (smul_zero _)
  smul_add _ _ _ := FormDomainModule.ext (smul_add _ _ _)
  add_smul _ _ _ := FormDomainModule.ext (add_smul _ _ _)
  zero_smul _ := FormDomainModule.ext (zero_smul ℝ _)

/-- Coercion of `FormDomainModule` into the ambient space $V$. -/
instance instCoeOutFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : CoeOut (FormDomainModule hρ hsym) V :=
  ⟨fun x ↦ x.toModular.1⟩

/-- Linear equivalence identifying `hρ.modularConeSubmodule hsym` with `FormDomainModule`. -/
def toFormDomainModule (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    hρ.modularConeSubmodule hsym ≃ₗ[ℝ] FormDomainModule hρ hsym where
  toFun := FormDomainModule.mk
  invFun := FormDomainModule.toModular
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem coe_toFormDomainModule (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (x : hρ.modularConeSubmodule hsym) :
    ((toFormDomainModule hρ hsym x : FormDomainModule hρ hsym) : V) = x.1 := by
  rfl

@[simp, grind =]
theorem toModular_symm_toFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    (toFormDomainModule hρ hsym).symm x = x.toModular := by
  rfl

/-- Every element of `FormDomainModule` lies in `Convex.modularCone ρ`. -/
theorem coe_formDomainModule_mem (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (x : FormDomainModule hρ hsym) : (x : V) ∈ Convex.modularCone ρ :=
  (hρ.mem_modularConeSubmodule hsym).mp x.toModular.2

private def formDomainEmbedProd (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    FormDomainModule hρ hsym →ₗ[ℝ] V × hρ.LuxemburgModule hsym where
  toFun x := (x.toModular.1, hρ.toLuxemburgModule hsym x.toModular)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Uniformity on `FormDomainModule`: pullback of the product uniformity on
$V \times (M(\varrho), \|\cdot\|_L)$. -/
instance instUniformSpaceFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : UniformSpace (FormDomainModule hρ hsym) :=
  UniformSpace.comap
    (fun x : FormDomainModule hρ hsym ↦ (x.toModular.1, hρ.toLuxemburgModule hsym x.toModular))
    (@instUniformSpaceProd V (hρ.LuxemburgModule hsym)
      (IsTopologicalAddGroup.rightUniformSpace V) inferInstance)

private lemma isUniformInducing_formDomainEmbedProd (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) :
    let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
    IsUniformInducing (formDomainEmbedProd hρ hsym) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  exact ⟨rfl⟩

/-- `FormDomainModule` is a uniform additive group under $\mathfrak{T}_\varrho$. -/
instance instIsUniformAddGroupFormDomainModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : IsUniformAddGroup (FormDomainModule hρ hsym) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  refine ⟨?_⟩
  rw [(isUniformInducing_formDomainEmbedProd hρ hsym).uniformContinuous_iff]
  have h1 : UniformContinuous fun p : FormDomainModule hρ hsym × FormDomainModule hρ hsym ↦
      (formDomainEmbedProd hρ hsym p.1, formDomainEmbedProd hρ hsym p.2) :=
    ((isUniformInducing_formDomainEmbedProd hρ hsym).uniformContinuous.comp
      uniformContinuous_fst).prodMk
      ((isUniformInducing_formDomainEmbedProd hρ hsym).uniformContinuous.comp
        uniformContinuous_snd)
  have heq : (formDomainEmbedProd hρ hsym ∘
      fun p : FormDomainModule hρ hsym × FormDomainModule hρ hsym ↦ p.1 - p.2) =
      (fun q : (V × hρ.LuxemburgModule hsym) × (V × hρ.LuxemburgModule hsym) ↦ q.1 - q.2) ∘
        fun p ↦ (formDomainEmbedProd hρ hsym p.1, formDomainEmbedProd hρ hsym p.2) :=
    funext fun p ↦ (formDomainEmbedProd hρ hsym).map_sub p.1 p.2
  rw [heq]
  exact uniformContinuous_sub.comp h1

/-- Continuous scalar multiplication on `FormDomainModule`. -/
instance instContinuousSMulFormDomainModule [ContinuousSMul ℝ V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    ContinuousSMul ℝ (FormDomainModule hρ hsym) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  constructor
  rw [(isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.continuous_iff]
  have hc : Continuous fun p : ℝ × FormDomainModule hρ hsym ↦
      p.1 • formDomainEmbedProd hρ hsym p.2 :=
    continuous_fst.smul
      ((isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.continuous.comp continuous_snd)
  exact hc.congr fun ⟨r, x⟩ ↦ ((formDomainEmbedProd hρ hsym).map_smul r x).symm

/-- Local convexity of `FormDomainModule` when $V$ is locally convex. -/
instance instLocallyConvexSpaceFormDomainModule [LocallyConvexSpace ℝ V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    LocallyConvexSpace ℝ (FormDomainModule hρ hsym) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have hnhds : 𝓝 (0 : FormDomainModule hρ hsym) =
      Filter.comap (formDomainEmbedProd hρ hsym) (𝓝 (0 : V × hρ.LuxemburgModule hsym)) := by
    simpa using (isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.nhds_eq_comap 0
  have hbas : (𝓝 (0 : FormDomainModule hρ hsym)).HasBasis
      (fun s : Set (V × hρ.LuxemburgModule hsym) ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
      (fun s ↦ (formDomainEmbedProd hρ hsym) ⁻¹' s) := by
    rw [hnhds]
    exact (LocallyConvexSpace.convex_basis_zero ℝ (V × hρ.LuxemburgModule hsym)).comap
      (formDomainEmbedProd hρ hsym)
  exact LocallyConvexSpace.ofBasisZero ℝ (FormDomainModule hρ hsym)
    (fun s : Set (V × hρ.LuxemburgModule hsym) ↦ (formDomainEmbedProd hρ hsym) ⁻¹' s)
    (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s) hbas
    fun _ hU ↦ hU.2.linear_preimage (formDomainEmbedProd hρ hsym)

/-- Hausdorff property of `FormDomainModule` when $V$ is Hausdorff. -/
instance instT2SpaceFormDomainModule [T2Space V] (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : T2Space (FormDomainModule hρ hsym) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have hinj : Function.Injective (formDomainEmbedProd hρ hsym) := fun x y hxy ↦
    FormDomainModule.ext (Subtype.ext (congrArg Prod.fst hxy))
  exact ⟨fun x y hxy ↦ by
    have hcont : Continuous fun z : FormDomainModule hρ hsym ↦ (z : V) :=
      continuous_fst.comp (isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.continuous
    have hne : (x : V) ≠ (y : V) := fun h ↦ hxy (hinj (Prod.ext h
      (by
        have hsub : x.toModular = y.toModular := Subtype.ext h
        exact congrArg (hρ.toLuxemburgModule hsym) hsub)))
    obtain ⟨U, W, hUo, hWo, hxU, hyW, hdisj⟩ := t2_separation hne
    exact ⟨(fun z : FormDomainModule hρ hsym ↦ (z : V)) ⁻¹' U,
      (fun z : FormDomainModule hρ hsym ↦ (z : V)) ⁻¹' W,
      hUo.preimage hcont, hWo.preimage hcont, hxU, hyW, hdisj.preimage _⟩⟩

/-- Continuous linear inclusion `FormDomainModule →L[ℝ] V`. -/
def formDomainToAmbientCLM (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    FormDomainModule hρ hsym →L[ℝ] V where
  toLinearMap :=
    (hρ.modularConeSubmodule hsym).subtype.comp (toFormDomainModule hρ hsym).symm.toLinearMap
  cont := by
    let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
    exact continuous_fst.comp
      (isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.continuous

@[simp, grind =]
theorem formDomainToAmbientCLM_apply (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    formDomainToAmbientCLM hρ hsym x = (x : V) := by
  rfl

/-- Continuous linear projection `FormDomainModule →L[ℝ] hρ.LuxemburgModule hsym`. -/
def formDomainToLuxemburgCLM (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    FormDomainModule hρ hsym →L[ℝ] hρ.LuxemburgModule hsym where
  toLinearMap :=
    (hρ.toLuxemburgModule hsym).toLinearMap.comp (toFormDomainModule hρ hsym).symm.toLinearMap
  cont := by
    let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
    exact continuous_snd.comp
      (isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.continuous

@[simp, grind =]
theorem coe_formDomainToLuxemburgCLM (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    ((formDomainToLuxemburgCLM hρ hsym x : hρ.LuxemburgModule hsym) : V) = (x : V) := by
  simp [formDomainToLuxemburgCLM]

@[grind =]
theorem norm_formDomainToLuxemburgCLM (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    ‖formDomainToLuxemburgCLM hρ hsym x‖ = (Convex.luxemburgFunctional ρ (x : V)).toReal := by
  rw [hρ.norm_luxemburgModule hsym, coe_formDomainToLuxemburgCLM]

/-- Convergence in `FormDomainModule` is equivalent to ambient convergence in $V$ together with
Luxemburg-seminorm convergence. -/
theorem tendsto_formDomainModule_iff {ι : Type*} {l : Filter ι}
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    {u : ι → FormDomainModule hρ hsym} {x : FormDomainModule hρ hsym} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun i ↦ (u i : V)) l (𝓝 (x : V)) ∧
        Tendsto (fun i ↦ formDomainToLuxemburgCLM hρ hsym (u i)) l
          (𝓝 (formDomainToLuxemburgCLM hρ hsym x)) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  rw [(isUniformInducing_formDomainEmbedProd hρ hsym).isInducing.tendsto_nhds_iff,
    Prod.tendsto_iff]
  rfl

/-- Cauchy-filter characterization in `FormDomainModule`: a filter is $\mathfrak{T}_\varrho$-Cauchy
iff its pushforwards to $V$ and to `LuxemburgModule` are both Cauchy. -/
theorem cauchy_formDomainModule_iff (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (l : Filter (FormDomainModule hρ hsym)) :
    let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
    Cauchy l ↔
      Cauchy (l.map (formDomainToAmbientCLM hρ hsym)) ∧
        Cauchy (l.map (formDomainToLuxemburgCLM hρ hsym)) := by
  intro _
  rw [← (isUniformInducing_formDomainEmbedProd hρ hsym).cauchy_map_iff, cauchy_prod_iff,
    Filter.map_map, Filter.map_map]
  rfl

end FormDomainTopology

end Section2Defs

/-! ### 2. Section 3 Carriers: Dual Pairing, Elementary Resistance & Approximants -/

section Section3Defs

/-- Canonical bilinear pairing $(g, f) \mapsto \sum_{x \in \mathrm{supp}(g)} g(x) f(x)$ between
finitely supported functions $\mathcal{F}_c(X) = (X \to_0 \mathbb{R})$ and
$\mathcal{F}(X) = (X \to \mathbb{R})$. -/
def finsuppPairing (X : Type*) : (X →₀ ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ where
  toFun g :=
    { toFun := fun f ↦ g.sum fun x c ↦ c * f x
      map_add' := fun f₁ f₂ ↦ by
        simp only [Finsupp.sum, Pi.add_apply, mul_add]
        exact Finset.sum_add_distrib
      map_smul' := fun r f ↦ by
        simp only [Finsupp.sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' g₁ g₂ := by
    ext f
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun x c₁ c₂ ↦ add_mul c₁ c₂ (f x))
  map_smul' r g := by
    ext f
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem finsuppPairing_apply {X : Type*} (g : X →₀ ℝ) (f : X → ℝ) :
    finsuppPairing X g f = g.sum fun x c ↦ c * f x := by
  rfl

/-- Point-evaluation functional $\delta_x \in \mathcal{F}_c(X)$ supported at $x \in X$. -/
def diracFinsupp {X : Type*} (x : X) : X →₀ ℝ :=
  Finsupp.single x 1

@[simp, grind =]
theorem finsuppPairing_diracFinsupp {X : Type*} (x : X) (f : X → ℝ) :
    finsuppPairing X (diracFinsupp x) f = f x := by
  simp [finsuppPairing_apply, diracFinsupp]

@[grind =]
theorem finsuppPairing_sub_diracFinsupp {X : Type*} (x y : X) (f : X → ℝ) :
    finsuppPairing X (diracFinsupp x - diracFinsupp y) f = f x - f y := by
  rw [map_sub, LinearMap.sub_apply, finsuppPairing_diracFinsupp, finsuppPairing_diracFinsupp]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {F : ι → α → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous fun a ↦ ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Continuity of every `finsuppPairing X g` with respect to the product topology on
$X \to \mathbb{R}$. -/
theorem continuous_finsuppPairing {X : Type*} (g : X →₀ ℝ) :
    Continuous (finsuppPairing X g) := by
  change Continuous fun f : X → ℝ ↦ ∑ x ∈ g.support, g x * f x
  exact continuous_sum_finset g.support fun x _ ↦ continuous_const.mul (continuous_apply x)

/-- Characterization of continuous linear functionals on $\mathcal{F}(X) = (X \to \mathbb{R})$
equipped with the topology of pointwise convergence (Section 3, lines 944--946). -/
theorem continuous_linearMap_pi_iff {X : Type*} (φ : (X → ℝ) →ₗ[ℝ] ℝ) :
    Continuous φ ↔
      ∃ (K : Finset X) (C : ℝ), 0 ≤ C ∧ ∀ f : X → ℝ, |φ f| ≤ C * ∑ x ∈ K, |f x| := by
  classical
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hmem : φ ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : X → ℝ) :=
      hφ.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    rw [nhds_pi, Filter.mem_pi] at hmem
    obtain ⟨K, hK, U, hU, hsub⟩ := hmem
    lift K to Finset X using hK
    have hzero_off : ∀ f : X → ℝ, (∀ x ∈ K, f x = 0) → φ f = 0 := fun f hf ↦ by
      by_contra hne
      have hscaled : ∀ M : ℝ, |M| * |φ f| < 1 := fun M ↦ by
        have hin : M • f ∈ (↑K : Set X).pi U := fun x hx ↦ by
          simpa [Pi.smul_apply, hf x hx] using mem_of_mem_nhds (hU x)
        have hb := hsub hin
        simpa [Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul, abs_mul] using hb
      have hpos : 0 < |φ f| := abs_pos.mpr hne
      have hbad := hscaled ((1 : ℝ) / |φ f|)
      rw [abs_div, abs_one, abs_abs, div_mul_cancel₀ 1 hpos.ne'] at hbad
      exact lt_irrefl (1 : ℝ) hbad
    set C : ℝ := ∑ x ∈ K, |φ (Pi.single x 1)|
    refine ⟨K, C, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun f ↦ ?_⟩
    set fK : X → ℝ := ∑ x ∈ K, f x • Pi.single x 1
    have hdiff : φ (f - fK) = 0 := hzero_off (f - fK) fun x hx ↦ by
      simp [fK, Finset.sum_apply, Pi.single_apply, hx]
    have hφeq : φ f = ∑ x ∈ K, f x * φ (Pi.single x 1) := by
      have : φ f = φ fK := sub_eq_zero.mp (by rwa [← map_sub])
      rw [this, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp
    rw [hφeq]
    calc |∑ x ∈ K, f x * φ (Pi.single x 1)|
      _ ≤ ∑ x ∈ K, |f x| * |φ (Pi.single x 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ x ∈ K, (∑ y ∈ K, |f y|) * |φ (Pi.single x 1)| := by
          refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun y ↦ |f y|) (fun _ _ ↦ abs_nonneg _) hx
      _ = C * ∑ y ∈ K, |f y| := by rw [← Finset.mul_sum, mul_comm]
  · rintro ⟨K, C, _, hbound⟩
    refine continuous_of_continuousAt_zero φ ?_
    rw [ContinuousAt, map_zero]
    have hcont_bound : Continuous fun f : X → ℝ ↦ C * ∑ x ∈ K, |f x| :=
      continuous_const.mul
        (continuous_sum_finset K fun x _ ↦ continuous_abs.comp (continuous_apply x))
    have htend : Tendsto (fun f : X → ℝ ↦ C * ∑ x ∈ K, |f x|) (𝓝 0) (𝓝 0) := by
      simpa using hcont_bound.tendsto 0
    exact squeeze_zero_norm (fun f ↦ by simpa [Real.norm_eq_abs] using hbound f) htend

/-- Every continuous linear functional on $\mathcal{F}(X) = (X \to \mathbb{R})$ is represented by
`finsuppPairing X` against a finitely supported function $g \in (X \to_0 \mathbb{R})$. -/
theorem finsuppPairing_surjective (X : Type*) (ℓ : (X → ℝ) →L[ℝ] ℝ) :
    ∃ g : X →₀ ℝ, ∀ f : X → ℝ, finsuppPairing X g f = ℓ f := by
  classical
  obtain ⟨K, C, _, hbound⟩ := (continuous_linearMap_pi_iff ℓ.toLinearMap).mp ℓ.continuous
  refine ⟨Finsupp.onFinset K (fun x ↦ if x ∈ K then ℓ (Pi.single x 1) else 0)
    (fun x hx ↦ by by_contra hnot; simp [hnot] at hx), fun f ↦ ?_⟩
  set fK : X → ℝ := ∑ x ∈ K, f x • Pi.single x 1
  have hdiff0 : ℓ (f - fK) = 0 := by
    have hb := hbound (f - fK)
    have hsum0 : ∑ x ∈ K, |(f - fK) x| = 0 := Finset.sum_eq_zero fun x hx ↦ by
      simp [fK, Finset.sum_apply, Pi.single_apply, hx]
    rw [hsum0, mul_zero] at hb
    exact abs_nonpos_iff.mp hb
  have hℓeq : ℓ f = ∑ x ∈ K, f x * ℓ (Pi.single x 1) := by
    have : ℓ f = ℓ fK := sub_eq_zero.mp (by rw [← map_sub]; exact hdiff0)
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hℓeq, finsuppPairing_apply, Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset
    _ (fun _ _ ↦ zero_mul _)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp [hx, mul_comm]

/-- Submodule $\mathbb{R} \cdot \mathbf{1} \le (X \to \mathbb{R})$ of constant functions on $X$. -/
def constSubmodule (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ | ∃ c : ℝ, f = Function.const X c}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by ext x; simp [hc₁, hc₂]⟩
  smul_mem' r _ := fun ⟨c, hc⟩ ↦ ⟨r * c, by ext x; simp [hc]⟩

@[simp, grind =]
theorem mem_constSubmodule_iff {X : Type*} (f : X → ℝ) :
    f ∈ constSubmodule X ↔ ∃ c : ℝ, f = Function.const X c := by
  rfl

/-- The elementary resistance
$R_{\mathcal{E}}(x, y) = \sup \{f(x) - f(y) \mid \mathcal{E}(f) \le 1\}$ of a functional
$\mathcal{E} : (X \to \mathbb{R}) \to [0,\infty]$. -/
def elementaryResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (f x - f y)

theorem elementaryResistance_def {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) :
    elementaryResistance ℰ =
      fun x y ↦ ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (f x - f y) := by
  rfl

@[grind =]
theorem elementaryResistance_apply {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    elementaryResistance ℰ x y = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (f x - f y) := by
  rfl

/-- The elementary resistance to infinity
$R_{\infty,\mathcal{E}}(x) = \sup \{f(x) \mid \mathcal{E}(f) \le 1\}$. -/
def elementaryResistanceInfty {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (f x)

theorem elementaryResistanceInfty_def {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) :
    elementaryResistanceInfty ℰ = fun x ↦ ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (f x) := by
  rfl

@[grind =]
theorem elementaryResistanceInfty_apply {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    elementaryResistanceInfty ℰ x = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (f x) := by
  rfl

/-- Boundary-point extension $\mathcal{E}_\Delta(f) = \mathcal{E}(f|_X - f(\Delta))$ on
$\hat{X} = \mathrm{Option}\, X$ with boundary point $\Delta = \mathrm{none}$ (Remark 3.2). -/
def boundaryExtension {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (f : Option X → ℝ) : ℝ≥0∞ :=
  ℰ (fun x ↦ f (some x) - f none)

@[simp, grind =]
theorem boundaryExtension_apply {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (f : Option X → ℝ) :
    boundaryExtension ℰ f = ℰ (fun x ↦ f (some x) - f none) := by
  rfl

/-- Finite-subset Moreau--Yosida approximating functional
$\mathcal{E}_p^{(\alpha, K)}(f) = \inf_{g \in \mathcal{F}(X)} (\mathcal{E}(g) +
\alpha \sum_{x \in K} |f(x) - g(x)|^p)$ (Section 3.3, line 1273). -/
def approxForm {X : Type*} (p α : ℝ) (K : Finset X) (ℰ : (X → ℝ) → ℝ≥0∞) (f : X → ℝ) : ℝ≥0∞ :=
  ⨅ g : X → ℝ, (ℰ g + ENNReal.ofReal (α * ∑ x ∈ K, |f x - g x| ^ p))

theorem approxForm_def {X : Type*} (p α : ℝ) (K : Finset X) (ℰ : (X → ℝ) → ℝ≥0∞) :
    approxForm p α K ℰ =
      fun f ↦ ⨅ g : X → ℝ, (ℰ g + ENNReal.ofReal (α * ∑ x ∈ K, |f x - g x| ^ p)) := by
  rfl

@[grind =]
theorem approxForm_apply {X : Type*} (p α : ℝ) (K : Finset X) (ℰ : (X → ℝ) → ℝ≥0∞) (f : X → ℝ) :
    approxForm p α K ℰ f =
      ⨅ g : X → ℝ, (ℰ g + ENNReal.ofReal (α * ∑ x ∈ K, |f x - g x| ^ p)) := by
  rfl

/-- Zero-extension operator $\iota_K : (K \to \mathbb{R}) \to (X \to \mathbb{R})$ extending a
function on a finite subset $K \subset X$ by $0$ outside $K$ (Section 3.3, line 1275). -/
def extendFromFinset {X : Type*} (K : Finset X) (f : K → ℝ) (x : X) : ℝ := by
  classical exact if hx : x ∈ K then f ⟨x, hx⟩ else 0

@[simp, grind =]
theorem extendFromFinset_of_mem {X : Type*} (K : Finset X) (f : K → ℝ) {x : X} (hx : x ∈ K) :
    extendFromFinset K f x = f ⟨x, hx⟩ := by
  simp [extendFromFinset, hx]

@[simp, grind =]
theorem extendFromFinset_of_notMem {X : Type*} (K : Finset X) (f : K → ℝ) {x : X} (hx : x ∉ K) :
    extendFromFinset K f x = 0 := by
  simp [extendFromFinset, hx]

end Section3Defs

end Papers.arxiv_2507_03426
