module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2507_00399.GaussianKernel
public import Papers.arxiv_2507_00399.WalkingDancing

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Product-Group Harmonic Analysis and Local Limit Theorems

Product-group Pontryagin duality and Haar pushforwards on
$H = A \times \mathbb{Z}^{d_B} \times \mathbb{Z}^{d_C}$, Properties `(P1)` and `(P2)`, Lemmas
4.1–4.4, Corollary 4.5, Lemma 4.6, canonical Haar normalization and dance-function factorization
(`\eqref{eq:LLTLem6}` and Remark 5), Lemma 4.7, and the sharp rank-zero
product local limit theorem (`arXiv:2507.00399v1`), under standard Lean axioms.

## Main declarations
* `ModelGroup`, `abDualEquiv`, `modelDualEquiv`, `map_abDualEquiv_haarProb_prod_torusHaar`,
  `map_modelDualEquiv_haarProb_prod_torusHaar`.
* `HasConstThirdFactor`, `HasFullDimSecondProj`, `projAB`, `projB`, `projA`,
  `fourierTransform_modelDualEquiv_eq`, `mem_omegaSubgroup_modelDualEquiv_iff`,
  `fourierTransform_projAB_add_eq`, `finite_omegaSubgroup_projAB`.
* `natCard_torsion_quotient_walkSubgroup_eq_card_omega_projAB`, `danceFn_modelGroup_eq`,
  `ofReal_danceFn_modelGroup_eq_mul_sum`, `canonicalOmegaMeasure_projAB_eq_count`,
  `canonicalOmegaMeasure_modelGroup_zero_eq_count`.
* `exists_convPow_modelGroup_approx_heatKernel`, `convPow_sub_danceFn_div_card_le_sharp`,
  `convPow_modelGroup_zero_sub_danceFn_div_card_le`.

## Source correspondence
* `arXiv:2507.00399v1`: Section 4, Properties `(P1)`–`(P2)`, Lemmas 4.1–4.4,
  Corollary 4.5, Lemma 4.6, Lemma 4.7, Remark 5, and Case 2 (`d = 0`,
  `\eqref{eq:MainLLT4}`–`\eqref{eq:MainLLT5}`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_00399
open Asymptotics Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal Pointwise Real Topology

/-! ### Product Group `ModelGroup` and Pontryagin Dual Decomposition (Section 4, lines 752–763) -/
/-- Canonical three-factor product group $H = A \times \mathbb{Z}^{d_B} \times \mathbb{Z}^{d_C}$. -/
abbrev ModelGroup (A : Type*) (dB dC : ℕ) := A × (Fin dB → ℤ) × (Fin dC → ℤ)
private instance instAddGroupFGOfFiniteLocal (G : Type*) [AddCommGroup G] [Finite G] :
    AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
private instance instAddGroupFGProdLocal (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    [AddGroup.FG G₁] [AddGroup.FG G₂] : AddGroup.FG (G₁ × G₂) := by
  have : Module.Finite ℤ G₁ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have : Module.Finite ℤ G₂ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  exact Module.Finite.iff_addGroup_fg.mp inferInstance

section DualProd
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [TopologicalSpace G₁] [DiscreteTopology G₁]
  [AddCommGroup G₂] [TopologicalSpace G₂] [DiscreteTopology G₂]
private def prodDualToFun
    (ξ : PontryaginDual (Multiplicative G₁) × PontryaginDual (Multiplicative G₂)) :
    PontryaginDual (Multiplicative (G₁ × G₂)) where
  toFun x := ξ.1 (ofAdd x.toAdd.1) * ξ.2 (ofAdd x.toAdd.2)
  map_one' := by simp
  map_mul' _ _ := by simp [toAdd_mul, ofAdd_add, map_mul, mul_mul_mul_comm]
  continuous_toFun := continuous_of_discreteTopology
@[simp] private lemma prodDualToFun_apply
    (ξ : PontryaginDual (Multiplicative G₁) × PontryaginDual (Multiplicative G₂))
    (x : Multiplicative (G₁ × G₂)) :
    prodDualToFun ξ x = ξ.1 (ofAdd x.toAdd.1) * ξ.2 (ofAdd x.toAdd.2) := rfl
variable (G₁ G₂) in
private def prodDualEquiv :
    PontryaginDual (Multiplicative G₁) × PontryaginDual (Multiplicative G₂) ≃ₜ*
      PontryaginDual (Multiplicative (G₁ × G₂)) where
  toFun := prodDualToFun
  invFun χ := (dualMap (AddMonoidHom.inl G₁ G₂) χ, dualMap (AddMonoidHom.inr G₁ G₂) χ)
  left_inv _ := Prod.ext (PontryaginDual.ext fun x ↦ by rw [← ofAdd_toAdd x, dualMap_apply]; simp)
    (PontryaginDual.ext fun x ↦ by rw [← ofAdd_toAdd x, dualMap_apply]; simp)
  right_inv χ := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x, prodDualToFun_apply, dualMap_apply, dualMap_apply]
    simp [← map_mul, ← ofAdd_add]
  map_mul' _ _ := PontryaginDual.ext fun _ ↦ mul_mul_mul_comm _ _ _ _
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    continuous_prod_of_discrete_right.mpr fun x ↦
      (((continuous_eval_const (F := Multiplicative G₁ →ₜ* Circle) (ofAdd x.toAdd.1)).comp
        continuous_fst).mul
        ((continuous_eval_const (F := Multiplicative G₂ →ₜ* Circle) (ofAdd x.toAdd.2)).comp
          continuous_snd))
  continuous_invFun := (dualMap (AddMonoidHom.inl G₁ G₂)).continuous.prodMk
    (dualMap (AddMonoidHom.inr G₁ G₂)).continuous
@[simp] private lemma prodDualEquiv_apply
    (ξ : PontryaginDual (Multiplicative G₁) × PontryaginDual (Multiplicative G₂))
    (x : Multiplicative (G₁ × G₂)) :
    prodDualEquiv G₁ G₂ ξ x = ξ.1 (ofAdd x.toAdd.1) * ξ.2 (ofAdd x.toAdd.2) := rfl
@[simp] private lemma charEval_prodDualEquiv (ξ₁ : PontryaginDual (Multiplicative G₁))
    (ξ₂ : PontryaginDual (Multiplicative G₂)) (x₁ : G₁) (x₂ : G₂) :
    charEval (prodDualEquiv G₁ G₂ (ξ₁, ξ₂)) (x₁, x₂) = charEval ξ₁ x₁ * charEval ξ₂ x₂ := by
  simp [charEval_def]
end DualProd

private def continuousMulEquivProdCongr {M₁ M₂ N₁ N₂ : Type*} [Monoid M₁] [TopologicalSpace M₁]
    [Monoid M₂] [TopologicalSpace M₂] [Monoid N₁] [TopologicalSpace N₁] [Monoid N₂]
    [TopologicalSpace N₂] (e₁ : M₁ ≃ₜ* N₁) (e₂ : M₂ ≃ₜ* N₂) : M₁ × M₂ ≃ₜ* N₁ × N₂ where
  toMulEquiv := e₁.toMulEquiv.prodCongr e₂.toMulEquiv
  continuous_toFun := e₁.continuous.prodMap e₂.continuous
  continuous_invFun := e₁.symm.continuous.prodMap e₂.symm.continuous
@[simp] private lemma continuousMulEquivProdCongr_apply {M₁ M₂ N₁ N₂ : Type*} [Monoid M₁]
    [TopologicalSpace M₁] [Monoid M₂] [TopologicalSpace M₂] [Monoid N₁] [TopologicalSpace N₁]
    [Monoid N₂] [TopologicalSpace N₂] (e₁ : M₁ ≃ₜ* N₁) (e₂ : M₂ ≃ₜ* N₂) (x : M₁) (y : M₂) :
    continuousMulEquivProdCongr e₁ e₂ (x, y) = (e₁ x, e₂ y) := rfl
/-- Topological group isomorphism $\widehat{A} \times \mathbb{T}^{d_B} \simeq
\widehat{A \times \mathbb{Z}^{d_B}}$. -/
def abDualEquiv (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] (dB : ℕ) :
    PontryaginDual (Multiplicative A) × Multiplicative (Torus dB) ≃ₜ*
      PontryaginDual (Multiplicative (A × (Fin dB → ℤ))) :=
  (continuousMulEquivProdCongr (ContinuousMulEquiv.refl _) (torusDualEquiv dB)).trans
    (prodDualEquiv A (Fin dB → ℤ))
/-- Character evaluation formula for `abDualEquiv` on $\widehat{A} \times \mathbb{T}^{d_B}$. -/
@[simp] theorem charEval_abDualEquiv (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (dB : ℕ) (α : PontryaginDual (Multiplicative A)) (β : Torus dB)
    (a : A) (b : Fin dB → ℤ) :
    charEval (abDualEquiv A dB (α, Multiplicative.ofAdd β)) (a, b) =
      charEval α a * charEval (torusDualEquiv dB (Multiplicative.ofAdd β)) b := by
  simp [abDualEquiv]
/-- Topological group isomorphism $\widehat{A} \times \mathbb{T}^{d_B} \times \mathbb{T}^{d_C}
\simeq \widehat{\mathrm{ModelGroup}\,A\,d_B\,d_C}$. -/
def modelDualEquiv (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (dB dC : ℕ) :
    PontryaginDual (Multiplicative A) × Multiplicative (Torus dB) × Multiplicative (Torus dC) ≃ₜ*
      PontryaginDual (Multiplicative (ModelGroup A dB dC)) :=
  (continuousMulEquivProdCongr (ContinuousMulEquiv.refl _)
    ((continuousMulEquivProdCongr (torusDualEquiv dB) (torusDualEquiv dC)).trans
      (prodDualEquiv (Fin dB → ℤ) (Fin dC → ℤ)))).trans
    (prodDualEquiv A ((Fin dB → ℤ) × (Fin dC → ℤ)))
/-- Character evaluation formula for `modelDualEquiv` on $\widehat{A} \times \mathbb{T}^{d_B}
\times \mathbb{T}^{d_C}$. -/
@[simp] theorem charEval_modelDualEquiv (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (dB dC : ℕ) (α : PontryaginDual (Multiplicative A)) (β : Torus dB)
    (γ : Torus dC) (a : A) (b : Fin dB → ℤ) (c : Fin dC → ℤ) :
    charEval (modelDualEquiv A dB dC (α, Multiplicative.ofAdd β, Multiplicative.ofAdd γ))
        (a, b, c) = charEval α a * charEval (torusDualEquiv dB (Multiplicative.ofAdd β)) b *
        charEval (torusDualEquiv dC (Multiplicative.ofAdd γ)) c := by
  simp [modelDualEquiv, mul_assoc]
/-- Euclidean-angle character evaluation formula for `modelDualEquiv` at `realToTorus` points. -/
theorem charEval_modelDualEquiv_realToTorus (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (dB dC : ℕ) (α : PontryaginDual (Multiplicative A))
    (u : Fin dB → ℝ) (v : Fin dC → ℝ) (a : A) (b : Fin dB → ℤ) (c : Fin dC → ℤ) :
    charEval (modelDualEquiv A dB dC
        (α, Multiplicative.ofAdd (realToTorus u), Multiplicative.ofAdd (realToTorus v))) (a, b, c) =
      charEval α a * Complex.exp (Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((v ⬝ᵥ intCastVec c : ℝ) : ℂ)) := by simp
/-- Pushforward of `haarProb × torusHaar dB` along `abDualEquiv` equals `TauCeti.haarProb`. -/
theorem map_abDualEquiv_haarProb_prod_torusHaar (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (dB : ℕ) :
    ((TauCeti.haarProb (PontryaginDual (Multiplicative A))).prod (torusHaar dB)).map
        (fun q : PontryaginDual (Multiplicative A) × Torus dB ↦
          abDualEquiv A dB (q.1, Multiplicative.ofAdd q.2)) =
      TauCeti.haarProb (PontryaginDual (Multiplicative (A × (Fin dB → ℤ)))) := by
  set φ : PontryaginDual (Multiplicative A) × Torus dB →
      PontryaginDual (Multiplicative (A × (Fin dB → ℤ))) :=
    fun q ↦ abDualEquiv A dB (q.1, Multiplicative.ofAdd q.2)
  have hφ_meas : Measurable φ := ((abDualEquiv A dB).continuous.comp
    (continuous_fst.prodMk (continuous_ofAdd.comp continuous_snd))).measurable
  let ν := (TauCeti.haarProb (PontryaginDual (Multiplicative A))).prod (torusHaar dB)
  have : (ν.map φ).IsMulLeftInvariant := ⟨fun χ ↦ by
    let q₀ := (abDualEquiv A dB).symm χ; let α₀ := q₀.1; let β₀ : Torus dB := toAdd q₀.2
    have hcomp : (χ * ·) ∘ φ = φ ∘ Prod.map (α₀ * ·) (β₀ + ·) := funext fun ⟨α, β⟩ ↦ by
      change χ * abDualEquiv A dB (α, ofAdd β) = abDualEquiv A dB (α₀ * α, ofAdd (β₀ + β))
      have hχ : χ = abDualEquiv A dB (α₀, ofAdd β₀) := by dsimp [α₀, β₀, q₀]; simp
      rw [hχ, ← map_mul]; simp [ofAdd_add]
    have hprod_inv : ν.map (Prod.map (α₀ * ·) (β₀ + ·)) = ν := by
      dsimp only [ν]; rw [← Measure.map_prod_map _ _ (measurable_const_mul α₀)
        (measurable_const_add β₀),
        map_mul_left_eq_self (TauCeti.haarProb (PontryaginDual (Multiplicative A))) α₀,
        map_add_left_eq_self (torusHaar dB) β₀]
    rw [Measure.map_map (measurable_const_mul χ) hφ_meas, hcomp,
      ← Measure.map_map hφ_meas ((measurable_const_mul α₀).prodMap (measurable_const_add β₀)),
      hprod_inv]⟩
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _
    (by rw [Measure.map_apply hφ_meas MeasurableSet.univ]; simp)
/-- Pushforward of `haarProb × torusHaar dB × torusHaar dC` along `modelDualEquiv` equals
`TauCeti.haarProb` on $\widehat{H}$. -/
theorem map_modelDualEquiv_haarProb_prod_torusHaar (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] (dB dC : ℕ) :
    ((TauCeti.haarProb (PontryaginDual (Multiplicative A))).prod
        ((torusHaar dB).prod (torusHaar dC))).map
        (fun q : PontryaginDual (Multiplicative A) × Torus dB × Torus dC ↦
          modelDualEquiv A dB dC (q.1, Multiplicative.ofAdd q.2.1, Multiplicative.ofAdd q.2.2)) =
      TauCeti.haarProb (PontryaginDual (Multiplicative (ModelGroup A dB dC))) := by
  set φ : PontryaginDual (Multiplicative A) × Torus dB × Torus dC →
      PontryaginDual (Multiplicative (ModelGroup A dB dC)) :=
    fun q ↦ modelDualEquiv A dB dC (q.1, Multiplicative.ofAdd q.2.1, Multiplicative.ofAdd q.2.2)
  have hφ_meas : Measurable φ := ((modelDualEquiv A dB dC).continuous.comp (continuous_fst.prodMk
    ((continuous_ofAdd.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_ofAdd.comp (continuous_snd.comp continuous_snd))))).measurable
  let ν := (TauCeti.haarProb (PontryaginDual (Multiplicative A))).prod
    ((torusHaar dB).prod (torusHaar dC))
  have : (ν.map φ).IsMulLeftInvariant := ⟨fun χ ↦ by
    let q₀ := (modelDualEquiv A dB dC).symm χ
    let α₀ := q₀.1; let β₀ : Torus dB := toAdd q₀.2.1; let γ₀ : Torus dC := toAdd q₀.2.2
    have hcomp : (χ * ·) ∘ φ = φ ∘ Prod.map (α₀ * ·) (Prod.map (β₀ + ·) (γ₀ + ·)) :=
      funext fun ⟨α, β, γ⟩ ↦ by
        change χ * modelDualEquiv A dB dC (α, ofAdd β, ofAdd γ) =
          modelDualEquiv A dB dC (α₀ * α, ofAdd (β₀ + β), ofAdd (γ₀ + γ))
        have hχ : χ = modelDualEquiv A dB dC (α₀, ofAdd β₀, ofAdd γ₀) := by
          dsimp [α₀, β₀, γ₀, q₀]; simp
        rw [hχ, ← map_mul]; simp [ofAdd_add]
    have hprod_inv : ν.map (Prod.map (α₀ * ·) (Prod.map (β₀ + ·) (γ₀ + ·))) = ν := by
      dsimp only [ν]; rw [← Measure.map_prod_map _ _ (measurable_const_mul α₀)
        ((measurable_const_add β₀).prodMap (measurable_const_add γ₀)),
        ← Measure.map_prod_map _ _ (measurable_const_add β₀) (measurable_const_add γ₀),
        map_mul_left_eq_self (TauCeti.haarProb (PontryaginDual (Multiplicative A))) α₀,
        map_add_left_eq_self (torusHaar dB) β₀, map_add_left_eq_self (torusHaar dC) γ₀]
    rw [Measure.map_map (measurable_const_mul χ) hφ_meas, hcomp,
      ← Measure.map_map hφ_meas ((measurable_const_mul α₀).prodMap
        ((measurable_const_add β₀).prodMap (measurable_const_add γ₀))), hprod_inv]⟩
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _
    (by rw [Measure.map_apply hφ_meas MeasurableSet.univ]; simp)

/-! ### Properties `(P1)` & `(P2)`, Projections, Lemmas 4.1–4.4, Corollary 4.5 & Lemma 4.6 -/
section ModelGroupAnalysis
variable {A : Type*} {dB dC : ℕ}
/-- Property `(P1)`: `p` is supported on $A \times \mathbb{Z}^{d_B} \times
\{c_0\}$. -/
def HasConstThirdFactor (p : PMF (ModelGroup A dB dC)) (c₀ : Fin dC → ℤ) : Prop :=
  ∀ h ∈ p.support, h.2.2 = c₀
theorem hasConstThirdFactor_def (p : PMF (ModelGroup A dB dC)) (c₀ : Fin dC → ℤ) :
    HasConstThirdFactor p c₀ = ∀ h ∈ p.support, h.2.2 = c₀ := by rfl
@[simp] theorem hasConstThirdFactor_iff (p : PMF (ModelGroup A dB dC)) (c₀ : Fin dC → ℤ) :
    HasConstThirdFactor p c₀ ↔ ∀ h ∈ p.support, h.2.2 = c₀ := by rfl
/-- When $d_C = 0$, Property `(P1)` holds automatically with $c_0 = 0$. -/
theorem hasConstThirdFactor_zero (p : PMF (ModelGroup A dB 0)) : HasConstThirdFactor p 0 :=
  fun _ _ ↦ funext fun i ↦ Fin.elim0 i
/-- Under Property `(P1)`, $p(a, b, c) = 0$ whenever $c \ne c_0$. -/
theorem apply_eq_zero_of_hasConstThirdFactor {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (a : A) (b : Fin dB → ℤ) {c : Fin dC → ℤ} (hc : c ≠ c₀) :
    p (a, b, c) = 0 :=
  not_not.mp ((p.mem_support_iff (a, b, c)).not.mp fun hmem ↦ hc (hc₀ (a, b, c) hmem))
/-- Property `(P2)`: $d_B \ge 1$ and the projection of `p.support` onto
$\mathbb{Z}^{d_B}$ has full affine dimension $d_B$. -/
def HasFullDimSecondProj (p : PMF (ModelGroup A dB dC)) : Prop :=
  1 ≤ dB ∧ IsIntSetOfDim ((fun h : ModelGroup A dB dC ↦ h.2.1) '' p.support) dB
theorem hasFullDimSecondProj_def (p : PMF (ModelGroup A dB dC)) : HasFullDimSecondProj p =
    (1 ≤ dB ∧ IsIntSetOfDim ((fun h : ModelGroup A dB dC ↦ h.2.1) '' p.support) dB) := by rfl
@[simp] theorem hasFullDimSecondProj_iff (p : PMF (ModelGroup A dB dC)) : HasFullDimSecondProj p ↔
    1 ≤ dB ∧ IsIntSetOfDim ((fun h : ModelGroup A dB dC ↦ h.2.1) '' p.support) dB := by rfl

variable [AddCommGroup A]
/-- Additive projection homomorphism $H \to A \times \mathbb{Z}^{d_B}$ sending $(a, b, c) \mapsto
(a, b)$. -/
def projABHom : ModelGroup A dB dC →+ A × (Fin dB → ℤ) :=
  ⟨⟨fun h ↦ (h.1, h.2.1), rfl⟩, fun _ _ ↦ rfl⟩
@[simp] theorem projABHom_apply (h : ModelGroup A dB dC) : projABHom h = (h.1, h.2.1) := by rfl
/-- Additive projection homomorphism $H \to \mathbb{Z}^{d_B}$ sending $(a, b, c) \mapsto b$. -/
def projBHom : ModelGroup A dB dC →+ (Fin dB → ℤ) := ⟨⟨fun h ↦ h.2.1, rfl⟩, fun _ _ ↦ rfl⟩
@[simp] theorem projBHom_apply (h : ModelGroup A dB dC) : projBHom h = h.2.1 := by rfl
/-- Additive projection homomorphism $H \to A$ sending $(a, b, c) \mapsto a$. -/
def projAHom : ModelGroup A dB dC →+ A := AddMonoidHom.fst A _
@[simp] theorem projAHom_apply (h : ModelGroup A dB dC) : projAHom h = h.1 := by rfl
/-- Marginal probability mass function $p_{AB}$ on $A \times \mathbb{Z}^{d_B}$. -/
def projAB (p : PMF (ModelGroup A dB dC)) : PMF (A × (Fin dB → ℤ)) := p.map projABHom
theorem projAB_def (p : PMF (ModelGroup A dB dC)) : projAB p = p.map projABHom := by rfl
/-- Marginal probability mass function $p_B$ on $\mathbb{Z}^{d_B}$. -/
def projB (p : PMF (ModelGroup A dB dC)) : PMF (Fin dB → ℤ) := p.map projBHom
theorem projB_def (p : PMF (ModelGroup A dB dC)) : projB p = p.map projBHom := by rfl
/-- Marginal probability mass function $p_A$ on $A$. -/
def projA (p : PMF (ModelGroup A dB dC)) : PMF A := p.map projAHom
theorem projA_def (p : PMF (ModelGroup A dB dC)) : projA p = p.map (AddMonoidHom.fst A _) := by rfl
/-- Compatibility `projB p = (projAB p).map snd` between the factor projections. -/
theorem projB_eq_map_snd_projAB (p : PMF (ModelGroup A dB dC)) :
    projB p = (projAB p).map (AddMonoidHom.snd A (Fin dB → ℤ)) := by
  rw [projAB_def, projB_def, PMF.map_comp]; rfl
/-- Under Property `(P1)`, $p_{AB}(a, b) = p(a, b, c_0)$ for all $(a, b)$. -/
theorem projAB_apply_of_hasConstThirdFactor {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (a : A) (b : Fin dB → ℤ) : projAB p (a, b) = p (a, b, c₀) := by
  classical
  rw [projAB_def, PMF.map_apply]
  refine (tsum_eq_single (a, b, c₀) fun h hh ↦ ?_).trans (by simp)
  split_ifs with heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (p.mem_support_iff h).not_left.mp fun hmem ↦ hh (Prod.ext rfl (Prod.ext rfl (hc₀ h hmem)))
  · rfl
/-- Under Property `(P1)`, $p_B(b) = \sum_{a \in A} p(a, b, c_0)$ (`\eqref{eq:pBdef}`). -/
theorem projB_apply_of_hasConstThirdFactor {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (b : Fin dB → ℤ) :
    (projB p b).toReal = ∑' a : A, (p (a, b, c₀)).toReal := by
  classical
  have henn : projB p b = ∑' a : A, p (a, b, c₀) := by
    rw [projB_eq_map_snd_projAB, PMF.map_apply, tsum_prod']; refine tsum_congr fun a ↦ ?_
    simp only [AddMonoidHom.coe_snd]; rw [tsum_eq_single b fun b' hb' ↦ by simp [hb'.symm]]
    simp [projAB_apply_of_hasConstThirdFactor hc₀]
  rw [henn, ENNReal.tsum_toReal_eq fun a ↦ p.apply_ne_top (a, b, c₀)]
/-- Under Property `(P1)` with $d_B = 0$, $p_A(a) = p(a, 0, c_0)$ (Section 4, Case 2, line 1358). -/
theorem projA_apply_of_hasConstThirdFactor {p : PMF (ModelGroup A 0 dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (a : A) : projA p a = p (a, 0, c₀) := by
  classical
  rw [projA_def, PMF.map_apply,
    tsum_eq_single (a, (0 : Fin 0 → ℤ), c₀) fun ⟨a', b', c'⟩ hh ↦ ?_]
  · simp [AddMonoidHom.coe_fst]
  · by_cases heq : a = a'
    · subst heq; have hb' : b' = 0 := funext fun i ↦ Fin.elim0 i; subst hb'
      simpa [AddMonoidHom.coe_fst] using (p.mem_support_iff (a, 0, c')).not_left.mp fun hmem ↦
        hh (Prod.ext rfl (Prod.ext rfl (hc₀ (a, 0, c') hmem)))
    · simp [AddMonoidHom.coe_fst, heq]
/-- Iterated convolution powers preserve Property `(P1)` with third coordinate $n \cdot c_0$. -/
theorem hasConstThirdFactor_convPow {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (n : ℕ) : HasConstThirdFactor (convPow p n) (n • c₀) := by
  induction n with
  | zero =>
    intro h hh; rw [convPow_zero, PMF.support_pure, Set.mem_singleton_iff] at hh; subst hh; simp
  | succ n ih =>
    intro h hh; rw [convPow_succ, support_conv] at hh
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hh
    change x.2.2 + y.2.2 = (n + 1) • c₀; rw [ih x hx, hc₀ y hy, succ_nsmul]
/-- Under `(P1)`, $p^{(n)}(a, b, c) = \delta_{c, n c_0} p_{AB}^{(n)}(a, b)$. -/
theorem convPow_modelGroup_eq {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (n : ℕ) (a : A) (b : Fin dB → ℤ) (c : Fin dC → ℤ)
    [Decidable (c = n • c₀)] :
    convPow p n (a, b, c) = if c = n • c₀ then convPow (projAB p) n (a, b) else 0 := by
  have hcn := hasConstThirdFactor_convPow hc₀ n; split_ifs with hc
  · subst c; rw [← projAB_apply_of_hasConstThirdFactor hcn, projAB_def, map_addMonoidHom_convPow,
      ← projAB_def]
  · exact apply_eq_zero_of_hasConstThirdFactor hcn a b hc
/-- Lemma 4.1 (`\label{lem:p_to_pAB}`, Fourier factorization): under `(P1)`,
$\widehat{p}(\alpha, \beta, \gamma) = \widehat{p_{AB}}(\alpha, \beta) e^{i \gamma \cdot c_0}$. -/
theorem fourierTransform_modelDualEquiv_eq [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀)
    (α : PontryaginDual (Multiplicative A)) (β : Torus dB) (γ : Torus dC) :
    fourierTransform p (modelDualEquiv A dB dC
        (α, Multiplicative.ofAdd β, Multiplicative.ofAdd γ)) =
      fourierTransform (projAB p) (abDualEquiv A dB (α, Multiplicative.ofAdd β)) *
        charEval (torusDualEquiv dC (Multiplicative.ofAdd γ)) c₀ := by
  rw [projAB_def, fourierTransform_map_addMonoidHom, fourierTransform_def, fourierTransform_def,
    ← tsum_mul_right]; refine tsum_congr fun ⟨a, b, c⟩ ↦ ?_
  by_cases hh : (a, b, c) ∈ p.support
  · rcases hc₀ (a, b, c) hh with rfl
    rw [charEval_modelDualEquiv, charEval_dualMap, projABHom_apply, charEval_abDualEquiv]; ring
  · simp [not_not.mp ((p.mem_support_iff (a, b, c)).not.mp hh)]
/-- Lemma 4.1 (`\label{lem:p_to_pAB}`, phase subgroup decomposition): under `(P1)`,
$\Omega(p) = \Omega(p_{AB}) \times \mathbb{T}^{d_C}$ via `modelDualEquiv` and `abDualEquiv`. -/
theorem mem_omegaSubgroup_modelDualEquiv_iff [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀)
    (α : PontryaginDual (Multiplicative A)) (β : Torus dB) (γ : Torus dC) :
    modelDualEquiv A dB dC (α, Multiplicative.ofAdd β, Multiplicative.ofAdd γ) ∈ omegaSubgroup p ↔
      abDualEquiv A dB (α, Multiplicative.ofAdd β) ∈ omegaSubgroup (projAB p) := by
  rw [mem_omegaSubgroup, mem_omegaSubgroup, fourierTransform_modelDualEquiv_eq hc₀, norm_mul,
    norm_charEval, mul_one]
/-- Lemma 4.2 (`\label{lem:FTpB}`, torus form): for $(\alpha_0, \beta_0) \in \Omega(p_{AB})$ and
$\eta \in \mathbb{T}^{d_B}$, $\widehat{p_{AB}}(\alpha_0, \beta_0 + \eta) =
\widehat{p_{AB}}(\alpha_0, \beta_0) \widehat{p_B}(\eta)$. -/
theorem fourierTransform_projAB_add_eq [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} {α₀ : PontryaginDual (Multiplicative A)} {β₀ : Torus dB}
    (hω : abDualEquiv A dB (α₀, Multiplicative.ofAdd β₀) ∈ omegaSubgroup (projAB p))
    (η : Torus dB) :
    fourierTransform (projAB p) (abDualEquiv A dB (α₀, Multiplicative.ofAdd (β₀ + η))) =
      fourierTransform (projAB p) (abDualEquiv A dB (α₀, Multiplicative.ofAdd β₀)) *
        fourierTransform (projB p) (torusDualEquiv dB (Multiplicative.ofAdd η)) := by
  set c := fourierTransform (projAB p) (abDualEquiv A dB (α₀, Multiplicative.ofAdd β₀))
  rw [projB_eq_map_snd_projAB, fourierTransform_map_addMonoidHom, fourierTransform_def,
    fourierTransform_def, ← tsum_mul_left]; refine tsum_congr fun ⟨a, b⟩ ↦ ?_
  by_cases hmem : (a, b) ∈ (projAB p).support
  · have hphase : c = charEval (abDualEquiv A dB (α₀, Multiplicative.ofAdd β₀)) (a, b) :=
      fourierTransform_eq_charEval_of_mem_omegaSubgroup hω hmem
    have hsplit : charEval (abDualEquiv A dB (α₀, Multiplicative.ofAdd (β₀ + η))) (a, b) =
        c * charEval (torusDualEquiv dB (Multiplicative.ofAdd η)) b := by
      rw [hphase, charEval_abDualEquiv, charEval_abDualEquiv, ofAdd_add, map_mul, charEval_mul,
        mul_assoc]
    rw [hsplit, charEval_dualMap, AddMonoidHom.coe_snd]; ring
  · simp [not_not.mp (((projAB p).mem_support_iff (a, b)).not.mp hmem)]
/-- Lemma 4.2 (`\label{lem:FTpB}`, Euclidean-angle form): for $(\alpha_0, \beta_0) \in
\Omega(p_{AB})$ and $u \in \mathbb{R}^{d_B}$, $\widehat{p_{AB}}(\alpha_0, \beta_0 + u) =
\widehat{p_{AB}}(\alpha_0, \beta_0) \widehat{p_B}(u)$. -/
theorem fourierTransform_projAB_add_realToTorus_eq [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} {α₀ : PontryaginDual (Multiplicative A)} {β₀ : Torus dB}
    (hω : abDualEquiv A dB (α₀, Multiplicative.ofAdd β₀) ∈ omegaSubgroup (projAB p))
    (u : Fin dB → ℝ) :
    fourierTransform (projAB p)
        (abDualEquiv A dB (α₀, Multiplicative.ofAdd (β₀ + realToTorus u))) =
      fourierTransform (projAB p) (abDualEquiv A dB (α₀, Multiplicative.ofAdd β₀)) *
        fourierTransformIntVec (projB p) u := by
  rw [fourierTransformIntVec_def]; exact fourierTransform_projAB_add_eq hω (realToTorus u)
/-- Lemma 4.3 (second moments): if $p \in \mathcal{M}_2(H)$ with finite $A$, then $p_B \in
\mathcal{M}_2(\mathbb{Z}^{d_B})$. -/
theorem hasFiniteSecondMoment_projB [Finite A] {p : PMF (ModelGroup A dB dC)}
    (hp2 : HasFiniteSecondMoment p) : HasFiniteSecondMoment (projB p) :=
  hp2.map_addMonoidHom projBHom
/-- Lemma 4.3 (full dimensionality): under Property `(P2)`, $p_B$ drives a genuinely
$d_B$-dimensional walk on $\mathbb{Z}^{d_B}$. -/
theorem isGenuinelyFullDimWalk_projB {p : PMF (ModelGroup A dB dC)}
    (hdim : HasFullDimSecondProj p) : IsGenuinelyFullDimWalk (projB p) := by
  rw [isGenuinelyFullDimWalk_iff, projB_def, PMF.support_map]; exact hdim.2
/-- Lemma 4.3 (positive definiteness): under $p \in \mathcal{M}_2(H)$ and `(P2)`, $\Gamma_B$ is
positive definite. -/
theorem posDef_walkCovMatrix_projB [Finite A] {p : PMF (ModelGroup A dB dC)}
    (hp2 : HasFiniteSecondMoment p) (hdim : HasFullDimSecondProj p) :
    (walkCovMatrix (projB p)).PosDef :=
  posDef_walkCovMatrix (hasFiniteSecondMoment_projB hp2) (isGenuinelyFullDimWalk_projB hdim)
/-- Lemma 4.3 (`\eqref{eq:LogExpansion}`): second-order principal-branch logarithm expansion of
$\widehat{p_B}$ near $0$. -/
theorem isLittleO_log_fourierTransformIntVec_projB [Finite A] {p : PMF (ModelGroup A dB dC)}
    (hp2 : HasFiniteSecondMoment p) :
    (fun u : Fin dB → ℝ ↦ Complex.log (fourierTransformIntVec (projB p) u) -
      (Complex.I * ((walkMean (projB p) ⬝ᵥ u : ℝ) : ℂ) -
        ((u ⬝ᵥ walkCovMatrix (projB p) *ᵥ u : ℝ) : ℂ) / 2)) =o[nhds 0]
      (fun u : Fin dB → ℝ ↦ ‖u‖ ^ 2) :=
  isLittleO_log_fourierTransformIntVec (hasFiniteSecondMoment_projB hp2)
/-- Lemma 4.4: under $p \in \mathcal{M}_2(H)$ and `(P2)`, there
is an open box neighborhood $\mathcal{U} = \mathrm{torusBox}(d_B, \delta)$ of $0 \in
\mathbb{T}^{d_B}$ with Gaussian modulus bound and strict sub-unity away from $0$. -/
theorem exists_torusBox_norm_fourierTransform_projB_le [Finite A] {p : PMF (ModelGroup A dB dC)}
    (hp2 : HasFiniteSecondMoment p) (hdim : HasFullDimSecondProj p) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) Real.pi, IsOpen (torusBox dB δ) ∧ (0 : Torus dB) ∈ torusBox dB δ ∧
      (∀ u ∈ euclidBox dB δ,
        ‖fourierTransform (projB p) (torusDualEquiv dB (Multiplicative.ofAdd (realToTorus u)))‖ ≤
          Real.exp (-(u ⬝ᵥ walkCovMatrix (projB p) *ᵥ u) / 4)) ∧
      ∀ η ∈ torusBox dB δ, η ≠ 0 →
        ‖fourierTransform (projB p) (torusDualEquiv dB (Multiplicative.ofAdd η))‖ < 1 := by
  have hpB2 := hasFiniteSecondMoment_projB hp2; have hpBdim := isGenuinelyFullDimWalk_projB hdim
  obtain ⟨δ, ⟨hδ0, hδπ⟩, henv⟩ := exists_euclidBox_norm_fourierTransformIntVec_le hpB2 hpBdim
  refine ⟨δ, ⟨hδ0, hδπ⟩, isOpen_torusBox, zero_mem_torusBox hδ0,
    fun u hu ↦ by simpa only [← fourierTransformIntVec_def] using henv u hu, fun η hη hη0 ↦ ?_⟩
  rw [torusBox_def] at hη; obtain ⟨u, hu, rfl⟩ := hη
  simpa only [← fourierTransformIntVec_def] using
    (norm_fourierTransformIntVec_lt_one_of_ne_zero hpB2 hpBdim
      (fun h0 ↦ hη0 (by simp [h0])) (henv u hu)).2
/-- Lemma 4.6: uniform local Gaussian integral approximation for $p_B$ on
arbitrarily small neighborhoods `torusBox dB δ` of $0 \in \mathbb{T}^{d_B}$. -/
theorem exists_torusBox_projB_local_limit_approx [Finite A] {p : PMF (ModelGroup A dB dC)}
    (hp2 : HasFiniteSecondMoment p) (hdim : HasFullDimSecondProj p)
    {ε δ_max : ℝ} (hε : 0 < ε) (hδ_max : 0 < δ_max) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (min δ_max Real.pi),
      (∀ u ∈ euclidBox dB δ, ‖fourierTransformIntVec (projB p) u‖ ≤
        Real.exp (-(u ⬝ᵥ walkCovMatrix (projB p) *ᵥ u) / 4)) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ b : Fin dB → ℤ,
        ‖(∫ η in torusBox dB δ,
            fourierTransform (projB p) (torusDualEquiv dB (Multiplicative.ofAdd η)) ^ n *
              charEval (torusDualEquiv dB (Multiplicative.ofAdd η)) (-b) ∂(torusHaar dB)) -
          (heatKernel (projB p) n (intCastVec b - (n : ℝ) • walkMean (projB p)) : ℂ)‖ <
            ε / (n : ℝ) ^ ((dB : ℝ) / 2) :=
  exists_torusBox_local_limit_approx hdim.1 (hasFiniteSecondMoment_projB hp2)
    (isGenuinelyFullDimWalk_projB hdim) hε hδ_max
private lemma discreteTopology_pontryaginDual_of_finite (G : Type*) [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] :
    DiscreteTopology (PontryaginDual (Multiplicative G)) := by
  have : Finite (PontryaginDual (Multiplicative G)) :=
    Nat.finite_of_card_ne_zero ((card_pontryaginDual_eq G).trans_ne (Nat.card_pos.ne'))
  exact discreteTopology_iff_forall_isOpen.mpr fun s ↦ isClosed_compl_iff.mp sᶜ.toFinite.isClosed
/-- Corollary 4.5: if $p \in \mathcal{M}_2(H)$ satisfies Property
`(P2)` with $A$ finite, then $\Omega(p_{AB})$ is finite. -/
theorem finite_omegaSubgroup_projAB [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} (hp2 : HasFiniteSecondMoment p)
    (hdim : HasFullDimSecondProj p) : Finite (omegaSubgroup (projAB p)) := by
  have := discreteTopology_pontryaginDual_of_finite A
  obtain ⟨δ, -, hU_open, h0U, _, hlt1⟩ := exists_torusBox_norm_fourierTransform_projB_le hp2 hdim
  have hsing_open (ξ₀ : omegaSubgroup (projAB p)) :
      IsOpen ({ξ₀} : Set (omegaSubgroup (projAB p))) := by
    let q₀ := (abDualEquiv A dB).symm ξ₀.1; let α₀ := q₀.1; let β₀ : Torus dB := toAdd q₀.2
    have hξ₀ : abDualEquiv A dB (α₀, ofAdd β₀) = ξ₀.1 := by dsimp [α₀, β₀, q₀]; simp
    let ψ : PontryaginDual (Multiplicative (A × (Fin dB → ℤ))) →
        PontryaginDual (Multiplicative A) × Torus dB :=
      fun ζ ↦ (((abDualEquiv A dB).symm ζ).1, toAdd (((abDualEquiv A dB).symm ζ).2) - β₀)
    have hψ_cont : Continuous ψ := (continuous_fst.comp (abDualEquiv A dB).symm.continuous).prodMk
      ((continuous_toAdd.comp (continuous_snd.comp (abDualEquiv A dB).symm.continuous)).sub
        continuous_const)
    have hW_open : IsOpen ((Subtype.val : omegaSubgroup (projAB p) → _) ⁻¹'
        (ψ ⁻¹' ({α₀} ×ˢ torusBox dB δ))) :=
      ((IsOpen.prod (isOpen_discrete _) hU_open).preimage hψ_cont).preimage continuous_subtype_val
    suffices hW_eq : ((Subtype.val : omegaSubgroup (projAB p) → _) ⁻¹'
        (ψ ⁻¹' ({α₀} ×ˢ torusBox dB δ))) = {ξ₀} by rwa [← hW_eq]
    ext ξ; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun ⟨hα, hη⟩ ↦ Subtype.ext ?_, fun h ↦ ?_⟩
    · set η : Torus dB := toAdd (((abDualEquiv A dB).symm ξ.1).2) - β₀
      have hξ_rep : ξ.1 = abDualEquiv A dB (α₀, ofAdd (β₀ + η)) := by
        have hpair : (abDualEquiv A dB).symm ξ.1 = (α₀, ofAdd (β₀ + η)) :=
          Prod.ext hα (toAdd.injective (by dsimp [η]; abel))
        rw [← (abDualEquiv A dB).apply_symm_apply ξ.1, hpair]
      have hft := fourierTransform_projAB_add_eq (hξ₀.symm ▸ ξ₀.2) η; rw [← hξ_rep, hξ₀] at hft
      have hnorm : 1 = ‖fourierTransform (projB p) (torusDualEquiv dB (ofAdd η))‖ := by
        have := congrArg (‖·‖) hft
        rwa [norm_mul, (mem_omegaSubgroup _ _).mp ξ.2, (mem_omegaSubgroup _ _).mp ξ₀.2,
          one_mul] at this
      have hη0 : η = 0 := by_contra fun hne ↦ (hlt1 η hη hne).ne' hnorm
      rw [hξ_rep, hη0, add_zero, hξ₀]
    · subst h; exact ⟨rfl, by dsimp [ψ, β₀, q₀]; simpa using h0U⟩
  have : DiscreteTopology (omegaSubgroup (projAB p)) := discreteTopology_iff_forall_isOpen.mpr
    fun s ↦ (show s = ⋃ x ∈ s, ({x} : Set (omegaSubgroup (projAB p))) by ext; simp) ▸
      isOpen_biUnion fun x _ ↦ hsing_open x
  exact Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete

/-! ### Canonical Haar Measure Match, `\eqref{eq:LLTLem6}` & Remark 5 (lines 1183–1203) -/
private def projCHom : ModelGroup A dB dC →+ (Fin dC → ℤ) := ⟨⟨fun h ↦ h.2.2, rfl⟩, fun _ _ ↦ rfl⟩
/-- Under Property `(P1)`, $G_p = G_{p_{AB}} \times \{0\} \le H$. -/
theorem mem_walkSubgroup_modelGroup_iff {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) (a : A) (b : Fin dB → ℤ) (c : Fin dC → ℤ) :
    (a, b, c) ∈ walkSubgroup p ↔ (a, b) ∈ walkSubgroup (projAB p) ∧ c = 0 := by
  let K : AddSubgroup (ModelGroup A dB dC) :=
    (walkSubgroup (projAB p)).comap projABHom ⊓ projCHom.ker
  have hle : walkSubgroup p ≤ K := (walkSubgroup_def p ▸ AddSubgroup.closure_le K).mpr <| by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hxAB : projABHom x ∈ (projAB p).support := by
      rw [projAB_def, PMF.support_map]; exact ⟨x, hx, rfl⟩
    have hyAB : projABHom y ∈ (projAB p).support := by
      rw [projAB_def, PMF.support_map]; exact ⟨y, hy, rfl⟩
    exact ⟨by change projABHom (x - y) ∈ walkSubgroup (projAB p)
              rw [map_sub]; exact sub_mem_walkSubgroup hxAB hyAB,
      by change x.2.2 - y.2.2 = 0; rw [hc₀ x hx, hc₀ y hy, sub_self]⟩
  refine ⟨fun h ↦ hle h, fun ⟨hab, hc⟩ ↦ ?_⟩; subst c; rw [projAB_def, walkSubgroup_map] at hab
  obtain ⟨⟨a', b', c'⟩, hz, heq⟩ := hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rcases (hle hz).2 with rfl; exact hz
private def quotientModelGroupEquiv {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) : (ModelGroup A dB dC ⧸ walkSubgroup p) ≃+
      ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) × (Fin dC → ℤ) := by
  let πH := QuotientAddGroup.mk' (walkSubgroup p)
  let πAB := QuotientAddGroup.mk' (walkSubgroup (projAB p))
  let fwd : (ModelGroup A dB dC ⧸ walkSubgroup p) →+
      ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) × (Fin dC → ℤ) :=
    QuotientAddGroup.lift (walkSubgroup p) ((πAB.comp projABHom).prod projCHom) fun ⟨a, b, c⟩ hh ↦
      let ⟨hab, hc⟩ := (mem_walkSubgroup_modelGroup_iff hc₀ a b c).mp hh
      Prod.ext (by simpa [πAB] using (QuotientAddGroup.eq_zero_iff (a, b)).mpr hab) hc
  let inlAB : A × (Fin dB → ℤ) →+ ModelGroup A dB dC :=
    ⟨⟨fun x ↦ (x.1, x.2, 0), rfl⟩, fun _ _ ↦ by ext <;> simp⟩
  let bwdAB : ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) →+
      (ModelGroup A dB dC ⧸ walkSubgroup p) :=
    QuotientAddGroup.lift (walkSubgroup (projAB p)) (πH.comp inlAB) fun ⟨a, b⟩ hab ↦ by
      simpa [πH, inlAB] using (QuotientAddGroup.eq_zero_iff (a, b, (0 : Fin dC → ℤ))).mpr
        ((mem_walkSubgroup_modelGroup_iff hc₀ a b 0).mpr ⟨hab, rfl⟩)
  let inrC : (Fin dC → ℤ) →+ ModelGroup A dB dC :=
    ⟨⟨fun c ↦ (0, 0, c), rfl⟩, fun _ _ ↦ by ext <;> simp⟩
  exact { toFun := fwd, invFun := bwdAB.coprod (πH.comp inrC), map_add' := map_add fwd
          left_inv := fun q ↦ by
            obtain ⟨⟨a, b, c⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) q
            change πH (a, b, 0) + πH (0, 0, c) = πH (a, b, c); rw [← map_add]; congr 1; ext <;> simp
          right_inv := fun ⟨q, c⟩ ↦ by
            obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup (projAB p)) q
            change fwd (πH (a, b, 0) + πH (0, 0, c)) = (πAB (a, b), c)
            rw [← map_add, show ((a, b, (0 : Fin dC → ℤ)) + (0, 0, c) : ModelGroup A dB dC) =
              (a, b, c) by ext <;> simp]; rfl }
private lemma eq_zero_of_isOfFinAddOrder_intVec {k : ℕ} {c : Fin k → ℤ}
    (hc : IsOfFinAddOrder c) : c = 0 := by
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc; ext i
  have hi : (n : ℤ) * c i = 0 := by simpa [nsmul_eq_mul] using congrFun h0 i
  exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
private def torsionProdIntVecEquiv (Q : Type*) [AddCommGroup Q] (k : ℕ) :
    AddCommGroup.torsion (Q × (Fin k → ℤ)) ≃+ AddCommGroup.torsion Q where
  toFun u := ⟨u.1.1, let ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp u.2
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, congrArg Prod.fst h0⟩⟩
  invFun v := ⟨(v.1, 0), let ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp v.2
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Prod.ext h0 (nsmul_zero n)⟩⟩
  left_inv u := Subtype.ext <| Prod.ext rfl <| (eq_zero_of_isOfFinAddOrder_intVec <|
    let ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp u.2
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, congrArg Prod.snd h0⟩).symm
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
private lemma natCard_torsion_quotient_modelGroup_eq {p : PMF (ModelGroup A dB dC)}
    {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀) :
    Nat.card (AddCommGroup.torsion (ModelGroup A dB dC ⧸ walkSubgroup p)) =
      Nat.card (AddCommGroup.torsion ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p))) := by
  let eQ := quotientModelGroupEquiv hc₀
  let eT : AddCommGroup.torsion (ModelGroup A dB dC ⧸ walkSubgroup p) ≃
      AddCommGroup.torsion (((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) × (Fin dC → ℤ)) :=
    { toFun := fun u ↦ ⟨eQ u.1, let ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp u.2
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩⟩
      invFun := fun v ↦ ⟨eQ.symm v.1, let ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp v.2
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩⟩
      left_inv := fun u ↦ Subtype.ext (eQ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (eQ.apply_symm_apply v.1) }
  exact (Nat.card_congr eT).trans (Nat.card_congr (torsionProdIntVecEquiv _ dC).toEquiv)
/-- Under `(P1)` and finite $\Omega(p_{AB})$, $|\mathrm{Tor}(H / G_p)| = |\Omega(p_{AB})|$. -/
theorem natCard_torsion_quotient_walkSubgroup_eq_card_omega_projAB [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) [Finite (omegaSubgroup (projAB p))] :
    Nat.card (AddCommGroup.torsion (ModelGroup A dB dC ⧸ walkSubgroup p)) =
      Nat.card (omegaSubgroup (projAB p)) := by
  have : Finite ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) :=
    (finite_omegaSubgroup_iff_finite_quotient (projAB p)).mp ‹_›
  have htor : Nat.card (AddCommGroup.torsion ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p))) =
      Nat.card ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) := by
    rw [show AddCommGroup.torsion ((A × (Fin dB → ℤ)) ⧸ walkSubgroup (projAB p)) = ⊤ from
      eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [natCard_torsion_quotient_modelGroup_eq hc₀, htor,
    card_omegaSubgroup_eq_quotient_card (projAB p)]
/-- Under `(P1)` and finite $\Omega(p_{AB})$, $\omega_p(\Omega(p)) = |\Omega(p_{AB})|$. -/
theorem canonicalOmegaMeasure_modelGroup_real_univ [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hc₀ : HasConstThirdFactor p c₀) [Finite (omegaSubgroup (projAB p))] :
    (canonicalOmegaMeasure p).real Set.univ = Nat.card (omegaSubgroup (projAB p)) := by
  rw [canonicalOmegaMeasure_real_univ,
    natCard_torsion_quotient_walkSubgroup_eq_card_omega_projAB hc₀]
/-- Under `(P1)`, $\Theta_p(n, (a, b, c)) = \delta_{c, n c_0} \Theta_{p_{AB}}(n, (a, b))$
(`\eqref{eq:LLTLem6}`). -/
theorem danceFn_modelGroup_eq [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀)
    (n : ℕ) (a : A) (b : Fin dB → ℤ) (c : Fin dC → ℤ) [Decidable (c = n • c₀)] :
    danceFn p n (a, b, c) = if c = n • c₀ then danceFn (projAB p) n (a, b) else 0 := by
  obtain ⟨⟨a₀, b₀, c'⟩, hh₀⟩ := p.support_nonempty; rcases hc₀ (a₀, b₀, c') hh₀ with rfl
  have hab₀ : (a₀, b₀) ∈ (projAB p).support := by
    rw [projAB_def, PMF.support_map]; exact ⟨(a₀, b₀, c'), hh₀, rfl⟩
  rw [danceFn_eq_indicator hh₀, danceFn_eq_indicator hab₀,
    natCard_torsion_quotient_modelGroup_eq hc₀]
  have hmem : (a, b, c) - n • (a₀, b₀, c') ∈ walkSubgroup p ↔
      (a, b) - n • (a₀, b₀) ∈ walkSubgroup (projAB p) ∧ c = n • c' := by
    simpa [sub_eq_zero] using
      mem_walkSubgroup_modelGroup_iff hc₀ (a - n • a₀) (b - n • b₀) (c - n • c')
  split_ifs with hc
  · by_cases hab : (a, b) - n • (a₀, b₀) ∈ walkSubgroup (projAB p)
    · rw [Set.indicator_of_mem (hmem.mpr ⟨hab, hc⟩), Set.indicator_of_mem hab]
    · rw [Set.indicator_of_notMem fun h ↦ hab (hmem.mp h).1, Set.indicator_of_notMem hab]
  · exact Set.indicator_of_notMem (fun h ↦ hc (hmem.mp h).2) _
/-- Character orthogonality $\frac{1}{(2\pi)^d} \int_{\mathbb{T}^d} e^{i \gamma \cdot c}\,d\gamma
= \delta_{c, 0}$ on `Torus d`. -/
theorem integral_torusHaar_charEval {d : ℕ} (c : Fin d → ℤ) [Decidable (c = 0)] :
    ∫ γ : Torus d, charEval (torusDualEquiv d (Multiplicative.ofAdd γ)) c ∂(torusHaar d) =
      if c = 0 then 1 else 0 := by
  classical
  have hcont : Continuous (torusDualEquiv d ∘ Multiplicative.ofAdd) :=
    (torusDualEquiv d).continuous.comp continuous_ofAdd
  have hint := (integral_map hcont.aemeasurable (continuous_charEval c).aestronglyMeasurable
    (μ := torusHaar d)).symm
  rw [map_torusDualEquiv_torusHaar d, integral_charEval_haarProb c] at hint
  split_ifs at hint ⊢ <;> exact hint
/-- Explicit Fourier-sum factorization `\eqref{eq:LLTLem6}` for $\Theta_p(n, (a, b, c))$ when
$\Omega(p_{AB})$ is finite. -/
theorem ofReal_danceFn_modelGroup_eq_mul_sum [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀)
    [Fintype (omegaSubgroup (projAB p))] (n : ℕ) (a : A) (b : Fin dB → ℤ) (c : Fin dC → ℤ) :
    (danceFn p n (a, b, c) : ℂ) =
      (∫ γ : Torus dC, charEval (torusDualEquiv dC (Multiplicative.ofAdd γ)) (n • c₀ - c)
          ∂(torusHaar dC)) *
        ∑ ξ : omegaSubgroup (projAB p),
          fourierTransform (projAB p) ξ.1 ^ n * charEval ξ.1 (-(a, b)) := by
  classical
  rw [danceFn_modelGroup_eq hc₀, integral_torusHaar_charEval, ← ofReal_danceFn_eq_sum]
  by_cases hc : c = n • c₀
  · subst c; simp only [↓reduceIte, sub_self, one_mul]
  · simp only [hc, sub_ne_zero.mpr (Ne.symm hc), ↓reduceIte, zero_mul, Complex.ofReal_zero]
/-- Remark 5 (`\label{rmk:NormalizationH}`, marginal form): under $p \in \mathcal{M}_2(H)$ and
`(P2)`, `canonicalOmegaMeasure (projAB p)` is counting measure on $\Omega(p_{AB})$. -/
theorem canonicalOmegaMeasure_projAB_eq_count [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {p : PMF (ModelGroup A dB dC)} (hp2 : HasFiniteSecondMoment p)
    (hdim : HasFullDimSecondProj p) : canonicalOmegaMeasure (projAB p) = Measure.count := by
  have := finite_omegaSubgroup_projAB hp2 hdim
  exact canonicalOmegaMeasure_eq_count_of_finite (projAB p)
/-- Remark 5 (`\label{rmk:NormalizationH}`, $d_C = 0$ form): for $p \in
\mathcal{M}_2(A \times \mathbb{Z}^{d_B} \times \mathbb{Z}^0)$ satisfying `(P2)`,
`canonicalOmegaMeasure p` is counting measure on $\Omega(p)$. -/
theorem canonicalOmegaMeasure_modelGroup_zero_eq_count [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {p : PMF (ModelGroup A dB 0)} (hp2 : HasFiniteSecondMoment p)
    (hdim : HasFullDimSecondProj p) : canonicalOmegaMeasure p = Measure.count := by
  have : Finite (omegaSubgroup (projAB p)) := finite_omegaSubgroup_projAB hp2 hdim
  let T : ModelGroup A dB 0 ≃+ A × (Fin dB → ℤ) :=
    { toFun := projABHom, invFun := fun x ↦ (x.1, x.2, 0), map_add' := map_add projABHom
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
      right_inv := fun _ ↦ rfl }
  have hpT : p.map T = projAB p := rfl
  have : Finite (omegaSubgroup p) := Finite.of_equiv _ (hpT ▸ omegaEquiv T p).toEquiv
  exact canonicalOmegaMeasure_eq_count_of_finite p

/-! ### Lemma 4.7 (`\label{lem:LLTforH}`, lines 1074–1199) -/
/-- Lemma 4.7: local limit theorem on
$H = A \times \mathbb{Z}^{d_B} \times \mathbb{Z}^{d_C}$ under Properties `(P1)` and `(P2)`. -/
theorem exists_convPow_modelGroup_approx_heatKernel [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {p : PMF (ModelGroup A dB dC)} {c₀ : Fin dC → ℤ}
    (hp2 : HasFiniteSecondMoment p) (hc₀ : HasConstThirdFactor p c₀)
    (hdim : HasFullDimSecondProj p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : ModelGroup A dB dC,
      |(convPow p n h).toReal - danceFn p n h / (Nat.card A : ℝ) *
          heatKernel (projB p) n (intCastVec h.2.1 - (n : ℝ) • walkMean (projB p))| <
        ε / (n : ℝ) ^ ((dB : ℝ) / 2) := by
  classical
  have := discreteTopology_pontryaginDual_of_finite A
  let pAB := projAB p; let pB := projB p
  have : Finite (omegaSubgroup pAB) := finite_omegaSubgroup_projAB hp2 hdim
  cases nonempty_fintype (omegaSubgroup pAB)
  let e : PontryaginDual (Multiplicative A) × Torus dB ≃ₜ
      PontryaginDual (Multiplicative (A × (Fin dB → ℤ))) :=
    ((Homeomorph.refl _).prodCongr ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩).trans
      (abDualEquiv A dB).toHomeomorph
  have he_apply (α : PontryaginDual (Multiplicative A)) (β : Torus dB) :
      e (α, β) = abDualEquiv A dB (α, ofAdd β) := rfl
  let αOf (ξ : omegaSubgroup pAB) := (e.symm ξ.1).1
  let βOf (ξ : omegaSubgroup pAB) := (e.symm ξ.1).2
  let D : Set (Torus dB) := {d | d ≠ 0 ∧ ∃ ξ₁ ξ₂ : omegaSubgroup pAB, d = βOf ξ₁ - βOf ξ₂}
  have hD_fin : D.Finite :=
    (Set.finite_range fun pq : omegaSubgroup pAB × omegaSubgroup pAB ↦ βOf pq.1 - βOf pq.2).subset
      fun _ ⟨_, ξ₁, ξ₂, hd⟩ ↦ ⟨(ξ₁, ξ₂), hd.symm⟩
  have hsub_cont : Continuous (fun uv : (Fin dB → ℝ) × (Fin dB → ℝ) ↦
      realToTorus uv.2 - realToTorus uv.1) :=
    ((continuous_realToTorus dB).comp continuous_snd).sub
      ((continuous_realToTorus dB).comp continuous_fst)
  obtain ⟨δ_max, hδ_max, hballD⟩ := Metric.eventually_nhds_iff.mp
    ((hsub_cont.continuousAt (x := (0, 0))).eventually
      ((isOpen_compl_iff.mpr hD_fin.isClosed).mem_nhds (by simp [D])))
  let K : ℕ := Nat.card (omegaSubgroup pAB)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr Nat.card_pos
  have hcardA_pos : (0 : ℝ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨δ, ⟨hδ0, hδ_lt_min⟩, _, N₁, hN₁⟩ := exists_torusBox_projB_local_limit_approx hp2 hdim
    (by positivity : 0 < (Nat.card A : ℝ) * ε / (2 * (K : ℝ))) hδ_max
  have hδ_lt_max : δ < δ_max := hδ_lt_min.trans_le (min_le_left _ _)
  let O (ξ : omegaSubgroup pAB) : Set (PontryaginDual (Multiplicative (A × (Fin dB → ℤ)))) :=
    e '' ({αOf ξ} ×ˢ ((βOf ξ + ·) '' torusBox dB δ))
  have hO_open (ξ : omegaSubgroup pAB) : IsOpen (O ξ) := e.isOpenMap _ ((isOpen_discrete _).prod
    ((Homeomorph.addLeft (βOf ξ)).isOpenMap _ isOpen_torusBox))
  have hξ_mem (ξ : omegaSubgroup pAB) : ξ.1 ∈ O ξ :=
    ⟨(αOf ξ, βOf ξ), ⟨rfl, 0, zero_mem_torusBox hδ0, add_zero _⟩, e.apply_symm_apply ξ.1⟩
  have hO_disj : Pairwise fun ξ₁ ξ₂ : omegaSubgroup pAB ↦ Disjoint (O ξ₁) (O ξ₂) := by
    intro ξ₁ ξ₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨⟨_, _⟩, ⟨rfl, η₁, hη₁, rfl⟩, hζ⟩ ⟨⟨_, _⟩, ⟨rfl, η₂, hη₂, rfl⟩, rfl⟩
    obtain ⟨hα, hβ⟩ := Prod.mk.inj (e.injective hζ)
    rw [torusBox_def] at hη₁ hη₂; obtain ⟨u, hu, rfl⟩ := hη₁; obtain ⟨v, hv, rfl⟩ := hη₂
    have huv_norm : dist (u, v) (0 : (Fin dB → ℝ) × (Fin dB → ℝ)) < δ_max := by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (((pi_norm_lt_iff hδ0).mpr fun i ↦ by
          rw [Real.norm_eq_abs]; exact abs_lt.mpr (mem_euclidBox.mp hu i)).trans hδ_lt_max)
        (((pi_norm_lt_iff hδ0).mpr fun i ↦ by
          rw [Real.norm_eq_abs]; exact abs_lt.mpr (mem_euclidBox.mp hv i)).trans hδ_lt_max)
    dsimp only at hβ
    have hdiff : βOf ξ₁ - βOf ξ₂ = realToTorus v - realToTorus u := by
      calc βOf ξ₁ - βOf ξ₂
          = (βOf ξ₁ + realToTorus u) - (βOf ξ₂ + realToTorus v) +
              (realToTorus v - realToTorus u) := by abel
        _ = realToTorus v - realToTorus u := by rw [hβ, sub_self, zero_add]
    have hβ_eq : βOf ξ₁ = βOf ξ₂ := by_contra fun hβne ↦
      hballD huv_norm ⟨hdiff ▸ sub_ne_zero.mpr hβne, ξ₁, ξ₂, hdiff.symm⟩
    exact hne (Subtype.ext (e.symm.injective (Prod.ext hα hβ_eq)))
  let U_all : Set (PontryaginDual (Multiplicative (A × (Fin dB → ℤ)))) :=
    ⋃ ξ ∈ (Finset.univ : Finset (omegaSubgroup pAB)), O ξ
  have hU_all_open : IsOpen U_all := isOpen_biUnion fun ξ _ ↦ hO_open ξ
  have hR_rho : ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ ζ ∈ U_allᶜ, ‖fourierTransform pAB ζ‖ ≤ ρ := by
    rcases Set.eq_empty_or_nonempty U_allᶜ with hemp | hne
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun ζ hζ ↦ absurd (hemp ▸ hζ) (Set.notMem_empty ζ)⟩
    · obtain ⟨ζ₀, hζ₀R, hmax⟩ := hU_all_open.isClosed_compl.isCompact.exists_isMaxOn hne
        (continuous_fourierTransform pAB).norm.continuousOn
      have hnotω : ζ₀ ∉ omegaSubgroup pAB := fun hω ↦
        hζ₀R (Set.mem_biUnion (Finset.mem_univ (⟨ζ₀, hω⟩ : omegaSubgroup pAB)) (hξ_mem ⟨ζ₀, hω⟩))
      exact ⟨‖fourierTransform pAB ζ₀‖, ⟨norm_nonneg _,
        lt_of_le_of_ne (norm_fourierTransform_le_one pAB ζ₀)
          ((mem_omegaSubgroup _ _).not.mp hnotω)⟩, fun ζ hζ ↦ hmax hζ⟩
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ_le⟩ := hR_rho
  have hρ_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ dB * ρ ^ n) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn; simp [zero_pow (by omega : n ≠ 0)])
    · simpa [div_eq_mul_inv, inv_pow, inv_inv] using
        tendsto_pow_const_div_const_pow_of_one_lt dB ((one_lt_inv₀ hρ_pos).mpr hρ1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hρ_tendsto.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max 1 (max N₁ N₂), fun n hn ⟨a, b, c⟩ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ ((dB : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  rw [convPow_modelGroup_eq hc₀, danceFn_modelGroup_eq hc₀]
  split_ifs with hc
  · let μAB := TauCeti.haarProb (PontryaginDual (Multiplicative (A × (Fin dB → ℤ))))
    let F : PontryaginDual (Multiplicative (A × (Fin dB → ℤ))) → ℂ :=
      fun ζ ↦ fourierTransform pAB ζ ^ n * charEval ζ (-(a, b))
    have hF_cont : Continuous F :=
      ((continuous_fourierTransform pAB).pow n).mul (continuous_charEval (-(a, b)))
    have hF_norm (ζ : _) : ‖F ζ‖ ≤ 1 := by
      dsimp [F]; rw [norm_mul, norm_pow, norm_charEval, mul_one]
      exact pow_le_one₀ (norm_nonneg _) (norm_fourierTransform_le_one pAB ζ)
    have hF_int : Integrable F μAB :=
      Integrable.of_bound hF_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hF_norm)
    let IB : ℂ := ∫ η in torusBox dB δ,
      fourierTransform pB (torusDualEquiv dB (ofAdd η)) ^ n *
        charEval (torusDualEquiv dB (ofAdd η)) (-b) ∂(torusHaar dB)
    have hO_int (ξ : omegaSubgroup pAB) : (∫ ζ in O ξ, F ζ ∂μAB) =
        (Nat.card A : ℂ)⁻¹ * (fourierTransform pAB ξ.1 ^ n * charEval ξ.1 (-(a, b))) * IB := by
      let Tξ : Set (Torus dB) := (βOf ξ + ·) '' torusBox dB δ
      have hT_open : IsOpen Tξ :=
        (Homeomorph.addLeft (βOf ξ)).isOpenMap _ isOpen_torusBox
      let Sξ : Set (PontryaginDual (Multiplicative A) × Torus dB) := {αOf ξ} ×ˢ Tξ
      have hS_open : IsOpen Sξ := (isOpen_discrete _).prod hT_open
      have hμ_eq : μAB = ((TauCeti.haarProb (PontryaginDual (Multiplicative A))).prod
          (torusHaar dB)).map e := (map_abDualEquiv_haarProb_prod_torusHaar A dB).symm
      rw [← integral_indicator (hO_open ξ).measurableSet, hμ_eq,
        integral_map e.continuous.aemeasurable
          (hF_cont.aestronglyMeasurable.indicator (hO_open ξ).measurableSet)]
      have hind_eq : (fun q ↦ (O ξ).indicator F (e q)) = Sξ.indicator (F ∘ e) := funext fun q ↦ by
        by_cases hq : q ∈ Sξ
        · rw [Set.indicator_of_mem (Set.mem_image_of_mem e hq), Set.indicator_of_mem hq]; rfl
        · rw [Set.indicator_of_notMem (fun h ↦ hq (e.injective.mem_set_image.mp h)),
            Set.indicator_of_notMem hq]
      have hS_int : Integrable (Sξ.indicator (F ∘ e))
          ((TauCeti.haarProb (PontryaginDual (Multiplicative A))).prod (torusHaar dB)) :=
        Integrable.of_bound
          ((hF_cont.comp e.continuous).aestronglyMeasurable.indicator hS_open.measurableSet) 1
          (Filter.Eventually.of_forall fun q ↦ by by_cases hq : q ∈ Sξ <;> simp [hq, hF_norm])
      rw [hind_eq, integral_prod _ hS_int, TauCeti.integral_haarProb_eq_inv_mul_sum,
        card_pontryaginDual_eq A, Finset.sum_eq_single (αOf ξ) (fun α _ hα ↦ by
          have h0 : (fun β ↦ Sξ.indicator (F ∘ e) (α, β)) = fun _ ↦ 0 := funext fun β ↦
            Set.indicator_of_notMem (fun h : (α, β) ∈ Sξ ↦ hα (Set.mem_singleton_iff.mp h.1)) _
          simp [h0]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hslice : (fun β ↦ Sξ.indicator (F ∘ e) (αOf ξ, β)) =
          Tξ.indicator (fun β ↦ F (e (αOf ξ, β))) := funext fun β ↦ by
        by_cases hβ : β ∈ Tξ <;> simp [Sξ, hβ]
      rw [hslice, ← MeasureTheory.integral_add_left_eq_self
        (fun β ↦ Tξ.indicator (fun β ↦ F (e (αOf ξ, β))) β) (βOf ξ) (μ := torusHaar dB)]
      have hshift_ind : (fun η ↦ Tξ.indicator (fun β ↦ F (e (αOf ξ, β))) (βOf ξ + η)) =
          (torusBox dB δ).indicator (fun η ↦ F (e (αOf ξ, βOf ξ + η))) := funext fun η ↦ by
        have hmem_iff : βOf ξ + η ∈ Tξ ↔ η ∈ torusBox dB δ :=
          ⟨fun ⟨η', hη', h⟩ ↦ add_left_cancel h ▸ hη', fun h ↦ ⟨η, h, rfl⟩⟩
        by_cases hη : η ∈ torusBox dB δ
        · rw [Set.indicator_of_mem (hmem_iff.mpr hη), Set.indicator_of_mem hη]
        · rw [Set.indicator_of_notMem (hmem_iff.not.mpr hη), Set.indicator_of_notMem hη]
      rw [hshift_ind, integral_indicator isOpen_torusBox.measurableSet]
      have hξ_eq : abDualEquiv A dB (αOf ξ, ofAdd (βOf ξ)) = ξ.1 := e.apply_symm_apply ξ.1
      have hintegrand : (fun η ↦ F (e (αOf ξ, βOf ξ + η))) = fun η ↦
          (fourierTransform pAB ξ.1 ^ n * charEval ξ.1 (-(a, b))) *
            (fourierTransform pB (torusDualEquiv dB (ofAdd η)) ^ n *
              charEval (torusDualEquiv dB (ofAdd η)) (-b)) := funext fun η ↦ by
        dsimp only [F]; rw [he_apply, fourierTransform_projAB_add_eq (hξ_eq.symm ▸ ξ.2) η, mul_pow,
          show (-(a, b) : A × (Fin dB → ℤ)) = (-a, -b) by rfl, charEval_abDualEquiv, ofAdd_add,
          map_mul, charEval_mul, ← mul_assoc (charEval (αOf ξ) (-a)), ← charEval_abDualEquiv, hξ_eq]
        ring
      rw [hintegrand, integral_const_mul]; dsimp only [IB]; ring
    have hU_int : (∫ ζ in U_all, F ζ ∂μAB) =
        ((danceFn pAB n (a, b) / (Nat.card A : ℝ) : ℝ) : ℂ) * IB := by
      rw [MeasureTheory.integral_biUnion_finset Finset.univ (fun ξ _ ↦ (hO_open ξ).measurableSet)
        (fun ξ₁ _ ξ₂ _ hne ↦ hO_disj hne) (fun ξ _ ↦ hF_int.integrableOn)]
      simp_rw [hO_int]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← ofReal_danceFn_eq_sum pAB n (a, b)]; push_cast; ring
    have hdiff_c : (((convPow pAB n (a, b)).toReal - danceFn pAB n (a, b) / (Nat.card A : ℝ) *
          heatKernel pB n (intCastVec b - (n : ℝ) • walkMean pB) : ℝ) : ℂ) =
        ((danceFn pAB n (a, b) / (Nat.card A : ℝ) : ℝ) : ℂ) *
          (IB - (heatKernel pB n (intCastVec b - (n : ℝ) • walkMean pB) : ℂ)) +
          ∫ ζ in U_allᶜ, F ζ ∂μAB := by
      rw [Complex.ofReal_sub, convPow_toReal_eq_integral_haarProb pAB n (a, b),
        ← integral_add_compl hU_all_open.measurableSet hF_int, hU_int, Complex.ofReal_mul]; ring
    have hrem_norm : ‖∫ ζ in U_allᶜ, F ζ ∂μAB‖ < (ε / 2) / (n : ℝ) ^ ((dB : ℝ) / 2) := by
      have hle_rho : ‖∫ ζ in U_allᶜ, F ζ ∂μAB‖ ≤ ρ ^ n := by
        refine (norm_setIntegral_le_of_norm_le_const (C := ρ ^ n) (measure_lt_top μAB U_allᶜ)
          fun ζ hζ ↦ ?_).trans ?_
        · dsimp [F]; rw [norm_mul, norm_pow, norm_charEval, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (hρ_le ζ hζ) n
        · exact mul_le_of_le_one_right (pow_nonneg hρ0 n) (by
            rw [← probReal_univ (μ := μAB)]
            exact measureReal_mono (Set.subset_univ _) (measure_ne_top μAB _))
      have hrpow_le : (n : ℝ) ^ ((dB : ℝ) / 2) ≤ (n : ℝ) ^ dB := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      rw [lt_div_iff₀ hnd_pos]
      exact (mul_le_mul_of_nonneg_right hle_rho hnd_pos.le).trans_lt <|
        (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hρ0 n)).trans_lt
          (mul_comm (ρ ^ n) ((n : ℝ) ^ dB) ▸ hN₂ n hnN₂)
    have hΘ_le : danceFn pAB n (a, b) ≤ K := by
      have : Finite ((A × (Fin dB → ℤ)) ⧸ walkSubgroup pAB) :=
        (finite_omegaSubgroup_iff_finite_quotient pAB).mp ‹_›
      have htor_eq :
          Nat.card (AddCommGroup.torsion ((A × (Fin dB → ℤ)) ⧸ walkSubgroup pAB)) = K := by
        rw [show AddCommGroup.torsion ((A × (Fin dB → ℤ)) ⧸ walkSubgroup pAB) = ⊤ from
          eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q,
          Nat.card_congr AddSubgroup.topEquiv.toEquiv, ← card_omegaSubgroup_eq_quotient_card pAB]
      exact (danceFn_le_card_torsion_quotient pAB n (a, b)).trans_eq (by exact_mod_cast htor_eq)
    have hmain_term : ‖((danceFn pAB n (a, b) / (Nat.card A : ℝ) : ℝ) : ℂ) *
        (IB - (heatKernel pB n (intCastVec b - (n : ℝ) • walkMean pB) : ℂ))‖ ≤
        (ε / 2) / (n : ℝ) ^ ((dB : ℝ) / 2) := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (danceFn_nonneg pAB n (a, b)) hcardA_pos.le)]
      calc danceFn pAB n (a, b) / (Nat.card A : ℝ) *
              ‖IB - (heatKernel pB n (intCastVec b - (n : ℝ) • walkMean pB) : ℂ)‖
          ≤ (K : ℝ) / (Nat.card A : ℝ) *
              (((Nat.card A : ℝ) * ε / (2 * (K : ℝ))) / (n : ℝ) ^ ((dB : ℝ) / 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hΘ_le hcardA_pos.le) (hN₁ n hnN₁ b).le
              (norm_nonneg _) (by positivity)
        _ = (ε / 2) / (n : ℝ) ^ ((dB : ℝ) / 2) := by field_simp [hcardA_pos.ne', hK_pos.ne']
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact (hdiff_c ▸ norm_add_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt hmain_term hrem_norm).trans_eq (by ring))
  · simp only [ENNReal.toReal_zero, zero_div, zero_mul, sub_zero, abs_zero]
    exact div_pos hε hnd_pos
end ModelGroupAnalysis

/-! ### Sharp Finite-Group & Rank-0 Product LLTs (Section 4, Case 2, lines 1350–1385 & 1411) -/
/-- Sharp finite-group local limit bound with exact prefactor $(|G| - |\Omega(q)|) / |G|$. -/
theorem convPow_sub_danceFn_div_card_le_sharp {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (q : PMF G) (n : ℕ) (x : G) :
    |(convPow q n x).toReal - danceFn q n x / (Nat.card G : ℝ)| ≤
      ((Nat.card G - Nat.card (omegaSubgroup q) : ℕ) : ℝ) / (Nat.card G : ℝ) *
        finiteSpectralRadius q ^ n := by
  classical
  have : CompactSpace (Multiplicative G) := Finite.compactSpace
  let f : PontryaginDual (Multiplicative G) → ℂ :=
    fun ξ ↦ fourierTransform q ξ ^ n * charEval ξ (-x)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ omegaSubgroup q) f).symm
  have homega : ∑ ξ ∈ Finset.univ.filter (· ∈ omegaSubgroup q), f ξ = (danceFn q n x : ℂ) :=
    (Finset.sum_subtype _ (fun ξ ↦ Finset.mem_filter_univ ξ) f).trans
      (ofReal_danceFn_eq_sum q n x).symm
  have hdiff : (((convPow q n x).toReal - danceFn q n x / (Nat.card G : ℝ) : ℝ) : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ ξ ∈ Finset.univ.filter (· ∉ omegaSubgroup q), f ξ := by
    push_cast; rw [convPow_toReal_eq_sum_pontryaginDual q n x, hsplit, homega, mul_add,
      div_eq_inv_mul, add_sub_cancel_left]
  have hcardG : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  let t := Finset.univ.filter fun ξ : PontryaginDual (Multiplicative G) ↦ ξ ∈ omegaSubgroup q
  let s := Finset.univ.filter fun ξ : PontryaginDual (Multiplicative G) ↦ ξ ∉ omegaSubgroup q
  have hpt (ξ : PontryaginDual (Multiplicative G)) (hξ : ξ ∈ s) :
      ‖f ξ‖ ≤ finiteSpectralRadius q ^ n := by
    dsimp [f]; rw [norm_mul, norm_pow, norm_charEval, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_fourierTransform_le_finiteSpectralRadius_of_notMem q (Finset.mem_filter.mp hξ).2) n
  have hsum_le : ‖∑ ξ ∈ s, f ξ‖ ≤ (s.card : ℝ) * finiteSpectralRadius q ^ n :=
    (norm_sum_le s f).trans
      ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hscard : s.card = Nat.card G - Nat.card (omegaSubgroup q) := by
    have hst : s = tᶜ := by ext ξ; simp [s, t]
    have ht_card : t.card = Nat.card (omegaSubgroup q) := by
      rw [← Fintype.card_of_subtype t (fun ξ ↦ Finset.mem_filter_univ ξ), Nat.card_eq_fintype_card]
    rw [hst, Finset.card_compl, ← Nat.card_eq_fintype_card, card_pontryaginDual_eq G, ht_card]
  rw [hscard] at hsum_le
  calc (Nat.card G : ℝ)⁻¹ * ‖∑ ξ ∈ s, f ξ‖
      ≤ (Nat.card G : ℝ)⁻¹ *
          (((Nat.card G - Nat.card (omegaSubgroup q) : ℕ) : ℝ) * finiteSpectralRadius q ^ n) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcardG.le)
    _ = ((Nat.card G - Nat.card (omegaSubgroup q) : ℕ) : ℝ) / (Nat.card G : ℝ) *
          finiteSpectralRadius q ^ n := by ring
private def fstABZeroEquiv (A : Type*) [AddCommGroup A] : A × (Fin 0 → ℤ) ≃+ A where
  toFun x := x.1; invFun a := (a, 0)
  left_inv _ := Prod.ext rfl (funext fun i ↦ Fin.elim0 i); right_inv _ := rfl; map_add' _ _ := rfl
@[simp] private lemma fstABZeroEquiv_apply {A : Type*} [AddCommGroup A] (x : A × (Fin 0 → ℤ)) :
    fstABZeroEquiv A x = x.1 := rfl
/-- Under Property `(P1)` with $d_B = 0$, $|G_p| = |G_{p_A}|$. -/
theorem natCard_walkSubgroup_modelGroup_zero_eq {A : Type*} [AddCommGroup A]
    {dC : ℕ} {p : PMF (ModelGroup A 0 dC)} {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀) :
    Nat.card (walkSubgroup p) = Nat.card (walkSubgroup (p.map (AddMonoidHom.fst A _))) := by
  let pA : PMF A := p.map (AddMonoidHom.fst A _)
  have hpA : (projAB p).map (fstABZeroEquiv A).toAddMonoidHom = pA := by
    dsimp [pA]; rw [projAB_def, PMF.map_comp]; rfl
  have hsubA : walkSubgroup pA =
      (walkSubgroup (projAB p)).map (fstABZeroEquiv A).toAddMonoidHom := by
    rw [← hpA, walkSubgroup_map]
  let e : walkSubgroup p ≃ walkSubgroup pA :=
    { toFun := fun ⟨⟨a, b, c⟩, hh⟩ ↦ ⟨a, by
        rw [hsubA]; exact ⟨(a, b), ((mem_walkSubgroup_modelGroup_iff hc₀ a b c).mp hh).1, rfl⟩⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨(a, 0, 0), by
        rw [hsubA] at ha; obtain ⟨⟨a', b'⟩, hab, rfl⟩ := ha
        have hb' : b' = 0 := funext fun i ↦ Fin.elim0 i
        subst hb'; exact (mem_walkSubgroup_modelGroup_iff hc₀ a' 0 0).mpr ⟨hab, rfl⟩⟩
      left_inv := fun ⟨⟨a, b, c⟩, hh⟩ ↦ by
        have hc0 : c = 0 := ((mem_walkSubgroup_modelGroup_iff hc₀ a b c).mp hh).2
        have hb0 : b = 0 := funext fun i ↦ Fin.elim0 i; subst hb0 hc0; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Nat.card_congr e
/-- Rank-zero product-group local limit theorem (Section 4, Case 2, lines 1350–1385 & 1411): for
$p$ on $A \times \mathbb{Z}^0 \times \mathbb{Z}^{d_C}$ satisfying `(P1)`,
$|p^{(n)}(a, b, c) - \Theta_p(n, (a, b, c)) / |A|| \le \frac{|A| - |\Omega(p_A)|}{|A|} \rho^n$. -/
theorem convPow_modelGroup_zero_sub_danceFn_div_card_le {A : Type*} [AddCommGroup A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] {dC : ℕ} {p : PMF (ModelGroup A 0 dC)}
    {c₀ : Fin dC → ℤ} (hc₀ : HasConstThirdFactor p c₀) (n : ℕ) (a : A) (b : Fin 0 → ℤ)
    (c : Fin dC → ℤ) :
    |(convPow p n (a, b, c)).toReal - danceFn p n (a, b, c) / (Nat.card A : ℝ)| ≤
      ((Nat.card A - Nat.card (omegaSubgroup (p.map (AddMonoidHom.fst A _))) : ℕ) : ℝ) /
        (Nat.card A : ℝ) * finiteSpectralRadius (p.map (AddMonoidHom.fst A _)) ^ n := by
  classical
  let pA : PMF A := p.map (AddMonoidHom.fst A _)
  have hpA_eq : (projAB p).map (fstABZeroEquiv A) = pA := by
    change (projAB p).map (fstABZeroEquiv A).toAddMonoidHom = pA
    dsimp [pA]; rw [projAB_def, PMF.map_comp]; rfl
  rw [convPow_modelGroup_eq hc₀, danceFn_modelGroup_eq hc₀]
  split_ifs with hc
  · have hconv : convPow (projAB p) n (a, b) = convPow pA n a := by
      have hm := congrArg (fun q : PMF A ↦ q a)
        (map_addMonoidHom_convPow (fstABZeroEquiv A).toAddMonoidHom (projAB p) n)
      have hlhs : ((convPow (projAB p) n).map (fstABZeroEquiv A).toAddMonoidHom) a =
          convPow (projAB p) n (a, b) := by
        have hb0 : b = 0 := funext fun i ↦ Fin.elim0 i
        subst hb0; rw [PMF.map_apply, tsum_eq_single (a, (0 : Fin 0 → ℤ)) fun ⟨a', b'⟩ hne ↦ by
          have hb'0 : b' = 0 := funext fun i ↦ Fin.elim0 i; subst hb'0
          have ha' : a ≠ a' := fun h ↦ hne (Prod.ext h.symm rfl)
          change (if a = a' then _ else 0) = 0; simp [ha']]
        change (if a = a then _ else 0) = _; simp
      have hpA_hom : (projAB p).map (fstABZeroEquiv A).toAddMonoidHom = pA := hpA_eq
      rwa [hlhs, hpA_hom] at hm
    have hdance : danceFn (projAB p) n (a, b) = danceFn pA n a := by
      rw [← hpA_eq]; exact (danceFn_map_addEquiv (fstABZeroEquiv A) (projAB p) n (a, b)).symm
    rw [hconv, hdance]; exact convPow_sub_danceFn_div_card_le_sharp pA n a
  · simp only [ENNReal.toReal_zero, zero_div, sub_zero, abs_zero]
    have hρ : 0 ≤ finiteSpectralRadius pA := finiteSpectralRadius_nonneg pA
    positivity

end Papers.arxiv_2507_00399
end
end
