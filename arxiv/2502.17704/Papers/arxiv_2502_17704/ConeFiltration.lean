module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.LazyReduction
public import Papers.arxiv_2502_17704.Setup

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Cone Complex, Contracting-Homotopy Equivalence, and Filtration Reduction Bridge

Formalization of the cone complex construction (`Section 3`, `eq:cone-filtration`) and the
lazy-reduction matrix bridge (`Section 6`) from Tamal K. Dey, Tao Hou, and Dmitriy Morozov,
*Apex Representatives* (`arXiv:2502.17704v1`):

1. **Cone complex $(\hat{K}, \{\omega\})$ (`ConeSimplex`, `ConeChain`, `coneChainComplex`)**:
   base/cone simplices (`base`, `cone`), `coneBaseIn`/`coneApexIn`/`coneBaseOut`/`coneApexOut`/
   `coneBasePart`/`coneApexPart`, `coneBoundary` with `∂ ∘ ∂ = 0`, and explicit boundary formulas.
2. **Cone filtration subcomplexes & contracting-homotopy isomorphism (`eq:cone-filtration`)**:
   `coneSubcomplex K R L`, contractible `coneOnSubcomplex K R L`, and
   `(coneSubcomplex K R L).toChainComplex.homology p ≅ H_p(K, L; R)`.
3. **Cone filtration order, boundary matrix $D$, and lazy reduction $R = DV$**:
   `ConeFiltrationOrder`, `exists_coneFiltrationOrder`, strictly upper-triangular square-zero
   `coneBoundaryMatrix`, `(coneR, coneV)`, homogeneity, pivot/support bounds, and lazy bounds.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u

/-! ### 1. Cone Complex `(K̂, {ω})` (`ConeSimplex`, `ConeChain`, `coneChainComplex`) -/

/-- A `p`-cell of the reduced cone complex `(K̂, {ω})` over `K`: either a base `p`-simplex `σ`
or a cone `p`-simplex `ω * σ` over a `(p - 1)`-simplex `σ`. -/
inductive ConeSimplex (K : ZigzagDeltaComplex.{u}) : ℕ → Type u where
  /-- A base `p`-simplex `σ ∈ K_p`. -/
  | base {p : ℕ} (σ : K.Simplex p) : ConeSimplex K p
  /-- A cone `(p + 1)`-simplex `ω * σ` over `σ ∈ K_p`. -/
  | cone {p : ℕ} (σ : K.Simplex p) : ConeSimplex K (p + 1)

namespace ConeSimplex

/-- Indicator `true` on cone cells `ω * σ` and `false` on base cells `σ`. -/
def isCone {K : ZigzagDeltaComplex.{u}} {p : ℕ} : ConeSimplex K p → Bool
  | .base _ => false | .cone _ => true

/-- Definitional unfolding of `ConeSimplex.isCone`. -/
theorem isCone_def {K : ZigzagDeltaComplex.{u}} {p : ℕ} (c : ConeSimplex K p) :
    c.isCone = match c with | .base _ => false | .cone _ => true := by cases c <;> rw [isCone]

/-- `isCone` on a base cell is `false`. -/
@[simp, grind =] theorem isCone_base {K : ZigzagDeltaComplex.{u}} {p : ℕ} (σ : K.Simplex p) :
    (ConeSimplex.base σ).isCone = false := by rw [isCone]

/-- `isCone` on a cone cell is `true`. -/
@[simp, grind =] theorem isCone_cone {K : ZigzagDeltaComplex.{u}} {p : ℕ} (σ : K.Simplex p) :
    (ConeSimplex.cone σ).isCone = true := by rw [isCone]

/-- A cell with `isCone = false` is a base cell. -/
theorem eq_base_of_isCone_false {K : ZigzagDeltaComplex.{u}} {p : ℕ} {c : ConeSimplex K p}
    (hc : c.isCone = false) : ∃ σ : K.Simplex p, c = .base σ := by
  cases c with | base σ => exact ⟨σ, rfl⟩ | cone _ => simp at hc

/-- A sigma-graded cell with `isCone = true` is a cone cell in successor degree. -/
theorem exists_cone_of_isCone_true {K : ZigzagDeltaComplex.{u}} {x : Σ p : ℕ, ConeSimplex K p}
    (hx : x.2.isCone = true) : ∃ (q : ℕ) (τ : K.Simplex q), x = ⟨q + 1, .cone τ⟩ := by
  rcases x with ⟨_, c⟩; cases c with | base _ => simp at hx | cone τ => exact ⟨_, τ, rfl⟩

end ConeSimplex

/-- Degree-`p` `R`-chains of the reduced cone complex `(K̂, {ω})`. -/
abbrev ConeChain (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (p : ℕ) :
    Type (max u v) :=
  ConeSimplex K p →₀ R

section ConeLinearMaps

variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

private theorem linear_eq_on_single {α M : Type*} [AddCommGroup M] [Module R M]
    (f g : (α →₀ R) →ₗ[R] M) (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1))
    (x : α →₀ R) : f x = g x :=
  LinearMap.congr_fun (Finsupp.lhom_ext fun a r ↦ by
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h a]) x

private lemma cone_base_inj {p : ℕ} {σ τ : K.Simplex p} :
    ConeSimplex.base σ = ConeSimplex.base τ ↔ σ = τ := ⟨fun h ↦ by cases h; rfl, congrArg _⟩

private lemma cone_cone_inj {p : ℕ} {σ τ : K.Simplex p} :
    ConeSimplex.cone σ = ConeSimplex.cone τ ↔ σ = τ := ⟨fun h ↦ by cases h; rfl, congrArg _⟩

/-- Linear embedding of `K`-chains `σ ↦ ConeSimplex.base σ` into cone chains of degree `p`. -/
def coneBaseIn (p : ℕ) : K.Chain R p →ₗ[R] ConeChain K R p :=
  Finsupp.linearCombination R fun σ ↦ Finsupp.single (ConeSimplex.base σ) (1 : R)

/-- Definitional unfolding of `coneBaseIn`. -/
theorem coneBaseIn_def (p : ℕ) : coneBaseIn K R p =
    Finsupp.linearCombination R fun σ ↦ Finsupp.single (ConeSimplex.base σ) (1 : R) := by
  rw [coneBaseIn]

/-- Action of `coneBaseIn` on `Finsupp.single σ r`. -/
@[simp] theorem coneBaseIn_single (p : ℕ) (σ : K.Simplex p) (r : R) :
    coneBaseIn K R p (Finsupp.single σ r) = Finsupp.single (ConeSimplex.base σ) r := by
  rw [coneBaseIn_def, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Coefficient of `coneBaseIn K R p x` on a base cell. -/
@[simp] theorem coneBaseIn_apply_base (p : ℕ) (x : K.Chain R p) (σ : K.Simplex p) :
    coneBaseIn K R p x (ConeSimplex.base σ) = x σ := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp | add y z hy hz => simp [hy, hz]
  | single τ r => simp [Finsupp.single_apply, cone_base_inj K]

/-- Coefficient of `coneBaseIn K R (q + 1) x` on a cone cell vanishes. -/
@[simp] theorem coneBaseIn_apply_cone (q : ℕ) (x : K.Chain R (q + 1)) (τ : K.Simplex q) :
    coneBaseIn K R (q + 1) x (ConeSimplex.cone τ) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp | add y z hy hz => simp [hy, hz]
  | single σ r => rw [coneBaseIn_single]; exact Finsupp.single_eq_of_ne (by intro h; cases h)

/-- Linear embedding of `K`-chains `σ ↦ ConeSimplex.cone σ` into cone chains of degree
`p + 1`. -/
def coneApexIn (p : ℕ) : K.Chain R p →ₗ[R] ConeChain K R (p + 1) :=
  Finsupp.linearCombination R fun σ ↦ Finsupp.single (ConeSimplex.cone σ) (1 : R)

/-- Definitional unfolding of `coneApexIn`. -/
theorem coneApexIn_def (p : ℕ) : coneApexIn K R p =
    Finsupp.linearCombination R fun σ ↦ Finsupp.single (ConeSimplex.cone σ) (1 : R) := by
  rw [coneApexIn]

/-- Action of `coneApexIn` on `Finsupp.single σ r`. -/
@[simp] theorem coneApexIn_single (p : ℕ) (σ : K.Simplex p) (r : R) :
    coneApexIn K R p (Finsupp.single σ r) = Finsupp.single (ConeSimplex.cone σ) r := by
  rw [coneApexIn_def, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Coefficient of `coneApexIn K R p x` on a base cell vanishes. -/
@[simp] theorem coneApexIn_apply_base (p : ℕ) (x : K.Chain R p) (σ : K.Simplex (p + 1)) :
    coneApexIn K R p x (ConeSimplex.base σ) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp | add y z hy hz => simp [hy, hz]
  | single τ r => rw [coneApexIn_single]; exact Finsupp.single_eq_of_ne (by intro h; cases h)

/-- Coefficient of `coneApexIn K R p x` on a cone cell. -/
@[simp] theorem coneApexIn_apply_cone (p : ℕ) (x : K.Chain R p) (τ : K.Simplex p) :
    coneApexIn K R p x (ConeSimplex.cone τ) = x τ := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp | add y z hy hz => simp [hy, hz]
  | single σ r => simp [Finsupp.single_apply, cone_cone_inj K]

/-- Linear restriction `c ↦ c ∩ K` sending a cone `p`-chain to its base `K`-chain. -/
def coneBaseOut (p : ℕ) : ConeChain K R p →ₗ[R] K.Chain R p :=
  Finsupp.linearCombination R fun c : ConeSimplex K p ↦
    match c with | .base σ => Finsupp.single σ (1 : R) | .cone _ => 0

/-- Definitional unfolding of `coneBaseOut`. -/
theorem coneBaseOut_def (p : ℕ) :
    coneBaseOut K R p = Finsupp.linearCombination R fun c : ConeSimplex K p ↦
      match c with | .base σ => Finsupp.single σ (1 : R) | .cone _ => 0 := by
  rw [coneBaseOut]; congr 1

/-- Action of `coneBaseOut` on a single base simplex. -/
@[simp] theorem coneBaseOut_single_base (p : ℕ) (σ : K.Simplex p) (r : R) :
    coneBaseOut K R p (Finsupp.single (ConeSimplex.base σ) r) = Finsupp.single σ r := by
  rw [coneBaseOut_def, Finsupp.linearCombination_single]
  dsimp only; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Action of `coneBaseOut` on a single cone simplex vanishes. -/
@[simp] theorem coneBaseOut_single_cone (q : ℕ) (τ : K.Simplex q) (r : R) :
    coneBaseOut K R (q + 1) (Finsupp.single (ConeSimplex.cone τ) r) = 0 := by
  rw [coneBaseOut_def, Finsupp.linearCombination_single]; exact smul_zero r

/-- Coordinate evaluation of `coneBaseOut`. -/
@[simp] theorem coneBaseOut_apply (p : ℕ) (c : ConeChain K R p) (σ : K.Simplex p) :
    coneBaseOut K R p c σ = c (ConeSimplex.base σ) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp | add x y hx hy => simp [hx, hy]
  | single d r => cases d with
    | cone _ => simp
    | base τ => simp [Finsupp.single_apply, cone_base_inj K]

/-- Linear extraction sending a cone `(p + 1)`-chain to the underlying `K`-chain of its cone
simplices. -/
def coneApexOut (p : ℕ) : ConeChain K R (p + 1) →ₗ[R] K.Chain R p :=
  Finsupp.linearCombination R fun c : ConeSimplex K (p + 1) ↦
    match c with | .base _ => 0 | .cone τ => Finsupp.single τ (1 : R)

/-- Definitional unfolding of `coneApexOut`. -/
theorem coneApexOut_def (p : ℕ) :
    coneApexOut K R p = Finsupp.linearCombination R fun c : ConeSimplex K (p + 1) ↦
      match c with | .base _ => 0 | .cone τ => Finsupp.single τ (1 : R) := by
  rw [coneApexOut]; congr 1

/-- Action of `coneApexOut` on a single base simplex vanishes. -/
@[simp] theorem coneApexOut_single_base (p : ℕ) (σ : K.Simplex (p + 1)) (r : R) :
    coneApexOut K R p (Finsupp.single (ConeSimplex.base σ) r) = 0 := by
  rw [coneApexOut_def, Finsupp.linearCombination_single]; exact smul_zero r

/-- Action of `coneApexOut` on a single cone simplex. -/
@[simp] theorem coneApexOut_single_cone (p : ℕ) (τ : K.Simplex p) (r : R) :
    coneApexOut K R p (Finsupp.single (ConeSimplex.cone τ) r) = Finsupp.single τ r := by
  rw [coneApexOut_def, Finsupp.linearCombination_single]
  change r • Finsupp.single τ 1 = _; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Coordinate evaluation of `coneApexOut`. -/
@[simp] theorem coneApexOut_apply (p : ℕ) (c : ConeChain K R (p + 1)) (τ : K.Simplex p) :
    coneApexOut K R p c τ = c (ConeSimplex.cone τ) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp | add x y hx hy => simp [hx, hy]
  | single d r => cases d with
    | base _ => simp
    | cone σ => simp [Finsupp.single_apply, cone_cone_inj K]

/-- Left inverse `coneBaseOut ∘ coneBaseIn = id`. -/
@[simp] theorem coneBaseOut_coneBaseIn (p : ℕ) (x : K.Chain R p) :
    coneBaseOut K R p (coneBaseIn K R p x) = x := by ext σ; simp

/-- Vanishing `coneBaseOut ∘ coneApexIn = 0`. -/
@[simp] theorem coneBaseOut_coneApexIn (p : ℕ) (x : K.Chain R p) :
    coneBaseOut K R (p + 1) (coneApexIn K R p x) = 0 := by ext σ; simp

/-- Vanishing `coneApexOut ∘ coneBaseIn = 0`. -/
@[simp] theorem coneApexOut_coneBaseIn (p : ℕ) (x : K.Chain R (p + 1)) :
    coneApexOut K R p (coneBaseIn K R (p + 1) x) = 0 := by ext τ; simp

/-- Left inverse `coneApexOut ∘ coneApexIn = id`. -/
@[simp] theorem coneApexOut_coneApexIn (p : ℕ) (x : K.Chain R p) :
    coneApexOut K R p (coneApexIn K R p x) = x := by ext τ; simp

/-- Base projection `c ↦ coneBaseIn (coneBaseOut c)` on degree-`p` cone chains. -/
def coneBasePart (p : ℕ) : ConeChain K R p →ₗ[R] ConeChain K R p :=
  (coneBaseIn K R p).comp (coneBaseOut K R p)

/-- Definitional unfolding of `coneBasePart`. -/
theorem coneBasePart_def (p : ℕ) :
    coneBasePart K R p = (coneBaseIn K R p).comp (coneBaseOut K R p) := by rw [coneBasePart]

/-- Action of `coneBasePart` on a single base simplex. -/
@[simp] theorem coneBasePart_single_base (p : ℕ) (σ : K.Simplex p) (r : R) :
    coneBasePart K R p (Finsupp.single (ConeSimplex.base σ) r) =
      Finsupp.single (ConeSimplex.base σ) r := by simp [coneBasePart_def]

/-- Action of `coneBasePart` on a single cone simplex vanishes. -/
@[simp] theorem coneBasePart_single_cone (q : ℕ) (τ : K.Simplex q) (r : R) :
    coneBasePart K R (q + 1) (Finsupp.single (ConeSimplex.cone τ) r) = 0 := by
  simp [coneBasePart_def]

/-- Coefficient of `coneBasePart` on a base simplex. -/
@[simp] theorem coneBasePart_apply_base (p : ℕ) (c : ConeChain K R p) (σ : K.Simplex p) :
    coneBasePart K R p c (ConeSimplex.base σ) = c (ConeSimplex.base σ) := by
  simp [coneBasePart_def]

/-- Coefficient of `coneBasePart` on a cone simplex vanishes. -/
@[simp] theorem coneBasePart_apply_cone (q : ℕ) (c : ConeChain K R (q + 1)) (τ : K.Simplex q) :
    coneBasePart K R (q + 1) c (ConeSimplex.cone τ) = 0 := by simp [coneBasePart_def]

/-- Cone projection (`0` at degree `0`, `coneApexIn ∘ coneApexOut` at degree `q + 1`). -/
def coneApexPart : (p : ℕ) → ConeChain K R p →ₗ[R] ConeChain K R p
  | 0 => 0
  | q + 1 => (coneApexIn K R q).comp (coneApexOut K R q)

/-- Unfolding of `coneApexPart` at degree `0`. -/
theorem coneApexPart_zero : coneApexPart K R 0 = 0 := by rw [coneApexPart]

/-- Unfolding of `coneApexPart` at degree `q + 1`. -/
theorem coneApexPart_succ (q : ℕ) :
    coneApexPart K R (q + 1) = (coneApexIn K R q).comp (coneApexOut K R q) := by rw [coneApexPart]

/-- Action of `coneApexPart` on a single base simplex vanishes. -/
@[simp] theorem coneApexPart_single_base (p : ℕ) (σ : K.Simplex p) (r : R) :
    coneApexPart K R p (Finsupp.single (ConeSimplex.base σ) r) = 0 := by
  cases p <;> simp [coneApexPart_zero, coneApexPart_succ]

/-- Action of `coneApexPart` on a single cone simplex. -/
@[simp] theorem coneApexPart_single_cone (q : ℕ) (τ : K.Simplex q) (r : R) :
    coneApexPart K R (q + 1) (Finsupp.single (ConeSimplex.cone τ) r) =
      Finsupp.single (ConeSimplex.cone τ) r := by simp [coneApexPart_succ]

/-- Coefficient of `coneApexPart` on a base simplex vanishes. -/
@[simp] theorem coneApexPart_apply_base (p : ℕ) (c : ConeChain K R p) (σ : K.Simplex p) :
    coneApexPart K R p c (ConeSimplex.base σ) = 0 := by
  cases p <;> simp [coneApexPart_zero, coneApexPart_succ]

/-- Coefficient of `coneApexPart` on a cone simplex. -/
@[simp] theorem coneApexPart_apply_cone (q : ℕ) (c : ConeChain K R (q + 1)) (τ : K.Simplex q) :
    coneApexPart K R (q + 1) c (ConeSimplex.cone τ) = c (ConeSimplex.cone τ) := by
  simp [coneApexPart_succ]

/-- Direct-sum decomposition `coneBasePart c + coneApexPart c = c`. -/
@[simp] theorem coneBasePart_add_coneApexPart (p : ℕ) (c : ConeChain K R p) :
    coneBasePart K R p c + coneApexPart K R p c = c := by
  ext d; rw [Finsupp.add_apply]; cases d <;> simp

/-- Base coordinates of `coneBasePart c` equal `coneBaseOut c`. -/
@[simp] theorem coneBaseOut_coneBasePart (p : ℕ) (c : ConeChain K R p) :
    coneBaseOut K R p (coneBasePart K R p c) = coneBaseOut K R p c := by
  rw [coneBasePart_def, LinearMap.comp_apply, coneBaseOut_coneBaseIn]

/-- Cone coordinates of `coneBasePart c` vanish. -/
@[simp] theorem coneApexOut_coneBasePart (q : ℕ) (c : ConeChain K R (q + 1)) :
    coneApexOut K R q (coneBasePart K R (q + 1) c) = 0 := by
  rw [coneBasePart_def, LinearMap.comp_apply, coneApexOut_coneBaseIn]

/-- Base coordinates of `coneApexPart c` vanish. -/
@[simp] theorem coneBaseOut_coneApexPart (p : ℕ) (c : ConeChain K R p) :
    coneBaseOut K R p (coneApexPart K R p c) = 0 := by
  cases p with
  | zero => rw [coneApexPart_zero, LinearMap.zero_apply, map_zero]
  | succ q => rw [coneApexPart_succ, LinearMap.comp_apply, coneBaseOut_coneApexIn]

/-- Cone coordinates of `coneApexPart c` equal `coneApexOut c`. -/
@[simp] theorem coneApexOut_coneApexPart (q : ℕ) (c : ConeChain K R (q + 1)) :
    coneApexOut K R q (coneApexPart K R (q + 1) c) = coneApexOut K R q c := by
  rw [coneApexPart_succ, LinearMap.comp_apply, coneApexOut_coneApexIn]

end ConeLinearMaps

section ConeComplex

variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-- Cellular boundary of a `(p + 1)`-cell of the reduced cone complex `(K̂, {ω})`. -/
def coneBoundaryCell : (p : ℕ) → ConeSimplex K (p + 1) → ConeChain K R p
  | p, .base σ =>
      coneBaseIn K R p (SemiSimplicialSet.boundary K.complex R p (Finsupp.single σ 1))
  | 0, .cone σ => Finsupp.single (ConeSimplex.base σ) 1
  | q + 1, .cone σ => Finsupp.single (ConeSimplex.base σ) 1 -
      coneApexIn K R q (SemiSimplicialSet.boundary K.complex R q (Finsupp.single σ 1))

/-- Evaluation of `coneBoundaryCell` on a base simplex. -/
@[simp] theorem coneBoundaryCell_base (p : ℕ) (σ : K.Simplex (p + 1)) :
    coneBoundaryCell K R p (ConeSimplex.base σ) = coneBaseIn K R p
      (SemiSimplicialSet.boundary K.complex R p (Finsupp.single σ 1)) := by rw [coneBoundaryCell]

/-- Evaluation of `coneBoundaryCell` on a `1`-dimensional cone simplex. -/
@[simp] theorem coneBoundaryCell_cone_zero (σ : K.Simplex 0) :
    coneBoundaryCell K R 0 (ConeSimplex.cone σ) =
      Finsupp.single (ConeSimplex.base σ) 1 := by rw [coneBoundaryCell]

/-- Evaluation of `coneBoundaryCell` on a `(q + 2)`-dimensional cone simplex. -/
@[simp] theorem coneBoundaryCell_cone_succ (q : ℕ) (σ : K.Simplex (q + 1)) :
    coneBoundaryCell K R (q + 1) (ConeSimplex.cone σ) = Finsupp.single (ConeSimplex.base σ) 1 -
      coneApexIn K R q (SemiSimplicialSet.boundary K.complex R q (Finsupp.single σ 1)) := by
  rw [coneBoundaryCell]

/-- Linear boundary operator `∂_p : C_{p+1}(K̂, {ω}; R) →ₗ[R] C_p(K̂, {ω}; R)`. -/
def coneBoundary (p : ℕ) : ConeChain K R (p + 1) →ₗ[R] ConeChain K R p :=
  Finsupp.linearCombination R (coneBoundaryCell K R p)

/-- Definitional unfolding of `coneBoundary`. -/
theorem coneBoundary_def (p : ℕ) :
    coneBoundary K R p = Finsupp.linearCombination R (coneBoundaryCell K R p) := by
  rw [coneBoundary]

/-- Action of `coneBoundary` on `Finsupp.single c r`. -/
@[simp] theorem coneBoundary_single (p : ℕ) (c : ConeSimplex K (p + 1)) (r : R) :
    coneBoundary K R p (Finsupp.single c r) = r • coneBoundaryCell K R p c := by
  rw [coneBoundary_def, Finsupp.linearCombination_single]

/-- Action of `coneBoundary` on `Finsupp.single c 1`. -/
theorem coneBoundary_single_one (p : ℕ) (c : ConeSimplex K (p + 1)) :
    coneBoundary K R p (Finsupp.single c 1) = coneBoundaryCell K R p c := by simp

/-- Boundary of a base chain: `∂(coneBaseIn x) = coneBaseIn (∂_K x)`. -/
theorem coneBoundary_coneBaseIn (p : ℕ) (x : K.Chain R (p + 1)) :
    coneBoundary K R p (coneBaseIn K R (p + 1) x) =
      coneBaseIn K R p (SemiSimplicialSet.boundary K.complex R p x) :=
  linear_eq_on_single R ((coneBoundary K R p).comp (coneBaseIn K R (p + 1)))
    ((coneBaseIn K R p).comp (SemiSimplicialSet.boundary K.complex R p)) (fun σ ↦ by simp) x

/-- Boundary of a `1`-dimensional cone chain: `∂(coneApexIn 0 x) = coneBaseIn 0 x`. -/
theorem coneBoundary_coneApexIn_zero (x : K.Chain R 0) :
    coneBoundary K R 0 (coneApexIn K R 0 x) = coneBaseIn K R 0 x :=
  linear_eq_on_single R ((coneBoundary K R 0).comp (coneApexIn K R 0)) (coneBaseIn K R 0)
    (fun σ ↦ by simp) x

/-- Boundary of a `(q + 2)`-dimensional cone chain:
`∂(coneApexIn (q + 1) x) = coneBaseIn (q + 1) x - coneApexIn q (∂_K x)`. -/
theorem coneBoundary_coneApexIn_succ (q : ℕ) (x : K.Chain R (q + 1)) :
    coneBoundary K R (q + 1) (coneApexIn K R (q + 1) x) = coneBaseIn K R (q + 1) x -
      coneApexIn K R q (SemiSimplicialSet.boundary K.complex R q x) :=
  linear_eq_on_single R ((coneBoundary K R (q + 1)).comp (coneApexIn K R (q + 1)))
    (coneBaseIn K R (q + 1) - (coneApexIn K R q).comp (SemiSimplicialSet.boundary K.complex R q))
    (fun σ ↦ by simp) x

/-- `coneBaseOut (∂(coneApexIn x)) = x`. -/
@[simp] theorem coneBaseOut_coneBoundary_coneApexIn (p : ℕ) (x : K.Chain R p) :
    coneBaseOut K R p (coneBoundary K R p (coneApexIn K R p x)) = x := by
  cases p with
  | zero => rw [coneBoundary_coneApexIn_zero, coneBaseOut_coneBaseIn]
  | succ q => rw [coneBoundary_coneApexIn_succ, map_sub]; simp

/-- Cone cells can only appear in boundaries of cone cells:
`coneApexOut (∂(coneBasePart c)) = 0`. -/
@[simp] theorem coneApexOut_coneBoundary_coneBasePart (q : ℕ) (c : ConeChain K R (q + 2)) :
    coneApexOut K R q (coneBoundary K R (q + 1) (coneBasePart K R (q + 2) c)) = 0 := by
  rw [coneBasePart_def, LinearMap.comp_apply, coneBoundary_coneBaseIn, coneApexOut_coneBaseIn]

/-- `coneApexOut (∂(coneApexIn (q + 1) x)) = -∂_K x`. -/
@[simp] theorem coneApexOut_coneBoundary_coneApexIn (q : ℕ) (x : K.Chain R (q + 1)) :
    coneApexOut K R q (coneBoundary K R (q + 1) (coneApexIn K R (q + 1) x)) =
      -SemiSimplicialSet.boundary K.complex R q x := by
  rw [coneBoundary_coneApexIn_succ, map_sub]; simp

/-- Vanishing of consecutive cone boundary operators: `∂_p ∘ ∂_{p+1} = 0`. -/
@[simp] theorem coneBoundary_comp_coneBoundary (p : ℕ) :
    (coneBoundary K R p).comp (coneBoundary K R (p + 1)) = 0 := by
  refine Finsupp.lhom_ext fun c r ↦ ?_
  rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
    LinearMap.zero_apply, smul_zero, LinearMap.comp_apply, coneBoundary_single_one]
  cases c with
  | base σ =>
      rw [coneBoundaryCell_base, coneBoundary_coneBaseIn,
        SemiSimplicialSet.boundary_boundary_apply, map_zero, smul_zero]
  | cone σ => cases p with
    | zero => rw [coneBoundaryCell_cone_succ, map_sub, ← coneBaseIn_single K R 1 σ 1,
        coneBoundary_coneBaseIn, coneBoundary_coneApexIn_zero, sub_self, smul_zero]
    | succ q => rw [coneBoundaryCell_cone_succ, map_sub, ← coneBaseIn_single K R (q + 2) σ 1,
        coneBoundary_coneBaseIn, coneBoundary_coneApexIn_succ,
        SemiSimplicialSet.boundary_boundary_apply, map_zero, sub_zero, sub_self, smul_zero]

/-- Elementwise vanishing of consecutive cone boundary operators. -/
@[simp] theorem coneBoundary_coneBoundary_apply (p : ℕ) (c : ConeChain K R (p + 2)) :
    coneBoundary K R p (coneBoundary K R (p + 1) c) = 0 :=
  LinearMap.congr_fun (coneBoundary_comp_coneBoundary K R p) c

/-- Cellular chain complex `C_•(K̂, {ω}; R)` of the reduced cone complex. -/
@[reducible, expose]
def coneChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of R (ConeChain K R p))
    (fun p ↦ ModuleCat.ofHom (coneBoundary K R p))
    (fun p ↦ ModuleCat.hom_ext (coneBoundary_comp_coneBoundary K R p))

/-- Degree-`p` module of `coneChainComplex K R`. -/
theorem coneChainComplex_X (p : ℕ) :
    (coneChainComplex K R).X p = ModuleCat.of R (ConeChain K R p) := rfl

/-- Outgoing differential `(p + 1) ⟶ p` of `coneChainComplex K R`. -/
theorem coneChainComplex_d (p : ℕ) :
    (coneChainComplex K R).d (p + 1) p = ModuleCat.ofHom (coneBoundary K R p) :=
  ChainComplex.of_d (fun k ↦ ModuleCat.of R (ConeChain K R k))
    (fun k ↦ ModuleCat.ofHom (coneBoundary K R k)) p

end ConeComplex

/-! ### 2. Cone Filtration Subcomplexes & Contracting-Homotopy Isomorphism -/

section HomotopyHelper

private def coneHomotopyHom {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{max u v} R) ℕ}
    (s : ∀ p : ℕ, C.X p ⟶ C.X (p + 1)) : ∀ p q : ℕ, C.X p ⟶ C.X q
  | _, 0 => 0
  | p, q + 1 => @dite _ (p = q) (Nat.decEq p q) (fun h ↦ h ▸ s p) fun _ ↦ 0

private lemma coneHomotopyHom_succ {R : Type v} [Ring R]
    {C : ChainComplex (ModuleCat.{max u v} R) ℕ} (s : ∀ p : ℕ, C.X p ⟶ C.X (p + 1)) (p : ℕ) :
    coneHomotopyHom s p (p + 1) = s p := by simp [coneHomotopyHom]

private lemma coneHomotopyHom_zero_of_not_rel {R : Type v} [Ring R]
    {C : ChainComplex (ModuleCat.{max u v} R) ℕ} (s : ∀ p : ℕ, C.X p ⟶ C.X (p + 1))
    {p q : ℕ} (hrel : ¬(ComplexShape.down ℕ).Rel q p) : coneHomotopyHom s p q = 0 := by
  simp only [ComplexShape.down_Rel] at hrel; cases q with
  | zero => rfl
  | succ m => rw [coneHomotopyHom]; exact dite_eq_right_iff.mpr fun h ↦ by subst h; omega

end HomotopyHelper

section ConeFiltrationSubcomplexes

variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

private def coneSubPred (L : SemiSimplicialSet.Subcomplex K.complex) :
    {p : ℕ} → ConeSimplex K p → Prop
  | _, .base _ => True | _, .cone τ => τ ∈ L.simplices _

private def coneOnPred (L : SemiSimplicialSet.Subcomplex K.complex) :
    {p : ℕ} → ConeSimplex K p → Prop
  | _, .base σ => σ ∈ L.simplices _ | _, .cone τ => τ ∈ L.simplices _

private theorem coneBoundary_mem_coneSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex)
    (p : ℕ) {x : ConeChain K R (p + 1)}
    (hx : x ∈ Finsupp.supported R R {c : ConeSimplex K (p + 1) | coneSubPred K L c}) :
    coneBoundary K R p x ∈ Finsupp.supported R R {c : ConeSimplex K p | coneSubPred K L c} := by
  rw [coneBoundary_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ ?_
  have hcL : coneSubPred K L c := hx hc
  cases c with
  | base σ =>
      rw [coneBoundaryCell_base, coneBaseIn_def, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun _ _ ↦
        Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 trivial)
  | cone σ => cases p with
    | zero => rw [coneBoundaryCell_cone_zero]; exact Finsupp.single_mem_supported R 1 trivial
    | succ q =>
        rw [coneBoundaryCell_cone_succ]
        refine sub_mem (Finsupp.single_mem_supported R 1 trivial) ?_
        simp only [SemiSimplicialSet.boundary_single_one, map_sum, map_smul, coneApexIn_single]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 (L.face_mem r hcL))

/-- Cone filtration subcomplex `(K ∪ ω * L, {ω})` inside `coneChainComplex K R`, spanned by
`{base σ | σ ∈ K} ∪ {cone σ | σ ∈ L}`. -/
def coneSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex) :
    ChainSubcomplex (coneChainComplex K R) where
  level p := Finsupp.supported R R {c : ConeSimplex K p | coneSubPred K L c}
  d_mem p {_} hx := by rw [coneChainComplex_d]; exact coneBoundary_mem_coneSubcomplex K R L p hx

/-- Characterization of degree-`p` chains in `coneSubcomplex K R L`. -/
theorem mem_coneSubcomplex_level_iff (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ)
    (x : ConeChain K R p) :
    x ∈ (coneSubcomplex K R L).level p ↔
      ∀ c ∈ x.support, match c with | .base _ => True | .cone τ => τ ∈ L.simplices _ := by
  change x ∈ Finsupp.supported R R {c : ConeSimplex K p | coneSubPred K L c} ↔ _
  rw [Finsupp.mem_supported]
  exact ⟨fun h c hc ↦ by cases c <;> exact h hc, fun h c hc ↦ by cases c <;> exact h _ hc⟩

/-- Every degree-`0` cone chain belongs to `coneSubcomplex K R L`. -/
@[simp] theorem coneSubcomplex_level_zero (L : SemiSimplicialSet.Subcomplex K.complex) :
    (coneSubcomplex K R L).level 0 = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_coneSubcomplex_level_iff]; intro c _; cases c; trivial

/-- A `(q + 1)`-chain belongs to `coneSubcomplex K R L` iff its cone part lies in `L`. -/
theorem mem_coneSubcomplex_level_succ_iff (L : SemiSimplicialSet.Subcomplex K.complex) (q : ℕ)
    (x : ConeChain K R (q + 1)) :
    x ∈ (coneSubcomplex K R L).level (q + 1) ↔
      coneApexOut K R q x ∈ (L.chainSubcomplex R).level q := by
  rw [mem_coneSubcomplex_level_iff, SemiSimplicialSet.Subcomplex.chainSubcomplex_level,
    Finsupp.mem_supported']
  refine ⟨fun h τ hτ ↦ ?_, fun h c hc ↦ ?_⟩
  · rw [coneApexOut_apply]; by_contra h0
    exact hτ (h (ConeSimplex.cone τ) (Finsupp.mem_support_iff.mpr h0))
  · cases c with | base _ => trivial | cone τ =>
      by_contra hτ
      exact (Finsupp.mem_support_iff.mp hc) (by simpa [coneApexOut_apply] using h τ hτ)

/-- Any base chain lies in `coneSubcomplex K R L`. -/
theorem coneBaseIn_mem_coneSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ)
    (y : K.Chain R p) : coneBaseIn K R p y ∈ (coneSubcomplex K R L).level p := by
  cases p with
  | zero => simp
  | succ q => rw [mem_coneSubcomplex_level_succ_iff, coneApexOut_coneBaseIn]; simp

private theorem coneBoundary_mem_coneOnSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex)
    (p : ℕ) {x : ConeChain K R (p + 1)}
    (hx : x ∈ Finsupp.supported R R {c : ConeSimplex K (p + 1) | coneOnPred K L c}) :
    coneBoundary K R p x ∈ Finsupp.supported R R {c : ConeSimplex K p | coneOnPred K L c} := by
  rw [coneBoundary_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ ?_
  have hcL : coneOnPred K L c := hx hc
  cases c with
  | base σ =>
      rw [coneBoundaryCell_base]
      simp only [SemiSimplicialSet.boundary_single_one, map_sum, map_smul, coneBaseIn_single]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 (L.face_mem r hcL))
  | cone σ => cases p with
    | zero => rw [coneBoundaryCell_cone_zero]; exact Finsupp.single_mem_supported R 1 hcL
    | succ q =>
        rw [coneBoundaryCell_cone_succ]; refine sub_mem (Finsupp.single_mem_supported R 1 hcL) ?_
        simp only [SemiSimplicialSet.boundary_single_one, map_sum, map_smul, coneApexIn_single]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 (L.face_mem r hcL))

/-- Contractible subcomplex `(L̂, {ω})` spanned by `{base σ, cone σ | σ ∈ L}`. -/
def coneOnSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex) :
    ChainSubcomplex (coneChainComplex K R) where
  level p := Finsupp.supported R R {c : ConeSimplex K p | coneOnPred K L c}
  d_mem p {_} hx := by rw [coneChainComplex_d]; exact coneBoundary_mem_coneOnSubcomplex K R L p hx

/-- Characterization of degree-`p` chains in `coneOnSubcomplex K R L`. -/
theorem mem_coneOnSubcomplex_level_iff (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ)
    (x : ConeChain K R p) :
    x ∈ (coneOnSubcomplex K R L).level p ↔ ∀ c ∈ x.support,
      match c with | .base σ => σ ∈ L.simplices _ | .cone τ => τ ∈ L.simplices _ := by
  change x ∈ Finsupp.supported R R {c : ConeSimplex K p | coneOnPred K L c} ↔ _
  rw [Finsupp.mem_supported]
  exact ⟨fun h c hc ↦ by cases c <;> exact h hc, fun h c hc ↦ by cases c <;> exact h _ hc⟩

/-- Inclusion `coneOnSubcomplex K R L ≤ coneSubcomplex K R L`. -/
theorem coneOnSubcomplex_le_coneSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex) :
    coneOnSubcomplex K R L ≤ coneSubcomplex K R L := fun p x hx ↦
  (mem_coneSubcomplex_level_iff K R L p x).2 fun c hc ↦ by
    have h := (mem_coneOnSubcomplex_level_iff K R L p x).1 hx _ hc
    cases c with | base _ => trivial | cone _ => exact h

/-- Degree-`p` membership in `coneOnSubcomplex` implies `coneBaseOut` lies in `L`. -/
theorem coneBaseOut_mem_of_mem_coneOnSubcomplex (L : SemiSimplicialSet.Subcomplex K.complex)
    (p : ℕ) {x : ConeChain K R p} (hx : x ∈ (coneOnSubcomplex K R L).level p) :
    coneBaseOut K R p x ∈ (L.chainSubcomplex R).level p := by
  rw [mem_coneOnSubcomplex_level_iff] at hx
  rw [SemiSimplicialSet.Subcomplex.chainSubcomplex_level, Finsupp.mem_supported']
  intro σ hσ; rw [coneBaseOut_apply]; by_contra h0
  exact hσ (hx (ConeSimplex.base σ) (Finsupp.mem_support_iff.mpr h0))

/-- A chain in `coneSubcomplex K R L` whose base part lies in `L` belongs to
`coneOnSubcomplex K R L`. -/
theorem mem_coneOnSubcomplex_of_mem_coneSubcomplex_of_base
    (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ) {x : ConeChain K R p}
    (hx : x ∈ (coneSubcomplex K R L).level p)
    (hb : coneBaseOut K R p x ∈ (L.chainSubcomplex R).level p) :
    x ∈ (coneOnSubcomplex K R L).level p := by
  rw [mem_coneSubcomplex_level_iff] at hx
  rw [SemiSimplicialSet.Subcomplex.chainSubcomplex_level, Finsupp.mem_supported'] at hb
  rw [mem_coneOnSubcomplex_level_iff]; intro c hc; cases c with
  | base σ =>
      by_contra hσ
      exact (Finsupp.mem_support_iff.mp hc) (by simpa [coneBaseOut_apply] using hb σ hσ)
  | cone τ => exact hx (ConeSimplex.cone τ) hc

private def coneContractHom (p : ℕ) : ConeChain K R p →ₗ[R] ConeChain K R (p + 1) :=
  (coneApexIn K R p).comp (coneBaseOut K R p)

private theorem coneContractHom_mem (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ)
    {x : ConeChain K R p} (hx : x ∈ (coneOnSubcomplex K R L).level p) :
    coneContractHom K R p x ∈ (coneOnSubcomplex K R L).level (p + 1) := by
  have hb := coneBaseOut_mem_of_mem_coneOnSubcomplex K R L p hx
  rw [SemiSimplicialSet.Subcomplex.chainSubcomplex_level, Finsupp.mem_supported'] at hb
  rw [mem_coneOnSubcomplex_level_iff]
  intro c hc; rw [Finsupp.mem_support_iff, coneContractHom, LinearMap.comp_apply] at hc
  cases c with | base _ => simp at hc | cone τ =>
    rw [coneApexIn_apply_cone] at hc; by_contra hτ; exact hc (hb τ hτ)

private lemma coneBaseOut_coneBoundary (q : ℕ) (x : ConeChain K R (q + 1)) :
    coneBaseOut K R q (coneBoundary K R q x) =
      SemiSimplicialSet.boundary K.complex R q (coneBaseOut K R (q + 1) x) +
        coneApexOut K R q x := by
  conv_lhs => rw [← coneBasePart_add_coneApexPart K R (q + 1) x]
  simp [coneBasePart_def, coneApexPart_succ, coneBoundary_coneBaseIn]

private theorem coneContractHom_zero_eq (x : ConeChain K R 0) :
    coneBoundary K R 0 (coneContractHom K R 0 x) = x := by
  rw [coneContractHom, LinearMap.comp_apply, coneBoundary_coneApexIn_zero,
    ← LinearMap.comp_apply, ← coneBasePart_def]
  simpa [coneApexPart_zero] using coneBasePart_add_coneApexPart K R 0 x

private theorem coneContractHom_succ_eq (q : ℕ) (x : ConeChain K R (q + 1)) :
    coneBoundary K R (q + 1) (coneContractHom K R (q + 1) x) +
      coneContractHom K R q (coneBoundary K R q x) = x := by
  rw [coneContractHom, LinearMap.comp_apply, coneBoundary_coneApexIn_succ, coneContractHom,
    LinearMap.comp_apply, coneBaseOut_coneBoundary, map_add, ← add_assoc, sub_add_cancel,
    ← LinearMap.comp_apply, ← coneBasePart_def, ← LinearMap.comp_apply, ← coneApexPart_succ,
    coneBasePart_add_coneApexPart]

private def coneContractHomotopy (L : SemiSimplicialSet.Subcomplex K.complex) :
    Homotopy (𝟙 (coneOnSubcomplex K R L).toChainComplex) 0 :=
  let s : ∀ p : ℕ, (coneOnSubcomplex K R L).toChainComplex.X p ⟶
      (coneOnSubcomplex K R L).toChainComplex.X (p + 1) := fun p ↦
    ModuleCat.ofHom <|
      ((coneContractHom K R p).comp ((coneOnSubcomplex K R L).level p).subtype).codRestrict _
        fun x ↦ coneContractHom_mem K R L p x.2
  { hom := coneHomotopyHom s
    zero := fun _ _ hrel ↦ coneHomotopyHom_zero_of_not_rel s hrel
    comm := fun p ↦ by
      cases p with
      | zero =>
          rw [dNext_eq_zero (coneHomotopyHom s) 0 (by simp),
            prevD_eq (coneHomotopyHom s) (by simp : (ComplexShape.down ℕ).Rel 1 0),
            zero_add, coneHomotopyHom_succ s 0]
          refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
          simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero,
            ModuleCat.hom_id, LinearMap.id_apply]
          exact (coneContractHom_zero_eq K R x.1).symm
      | succ q =>
          rw [dNext_eq (coneHomotopyHom s) (by simp : (ComplexShape.down ℕ).Rel (q + 1) q),
            prevD_eq (coneHomotopyHom s) (by simp : (ComplexShape.down ℕ).Rel (q + 2) (q + 1)),
            coneHomotopyHom_succ s (q + 1), coneHomotopyHom_succ s q,
            HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, add_comm (_ ≫ s q)]
          refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
          rw [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add, LinearMap.add_apply]
          let a : (coneOnSubcomplex K R L).level (q + 1) := x
          let b : (coneOnSubcomplex K R L).level (q + 1) :=
            (s (q + 1) ≫ (coneOnSubcomplex K R L).toChainComplex.d (q + 2) (q + 1)).hom x
          let c : (coneOnSubcomplex K R L).level (q + 1) :=
            ((coneOnSubcomplex K R L).toChainComplex.d (q + 1) q ≫ s q).hom x
          change a = b + c; refine Subtype.ext ?_; rw [Submodule.coe_add]
          have hb : b.1 = coneBoundary K R (q + 1) (coneContractHom K R (q + 1) a.1) := by
            change ((coneChainComplex K R).d (q + 2) (q + 1)).hom _ = _
            rw [coneChainComplex_d]; rfl
          have hc : c.1 = coneContractHom K R q (coneBoundary K R q a.1) := by
            change coneContractHom K R q (((coneChainComplex K R).d (q + 1) q).hom a.1) = _
            rw [coneChainComplex_d]; rfl
          rw [hb, hc]; exact (coneContractHom_succ_eq K R q a.1).symm }

/-- `coneOnSubcomplex K R L` is acyclic: `(coneOnSubcomplex K R L).toChainComplex.homology p` is
zero for every degree `p`. -/
theorem isZero_coneOnSubcomplex_homology (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ) :
    IsZero ((coneOnSubcomplex K R L).toChainComplex.homology p) := by
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
    ← HomologicalComplex.homologyMap_zero]
  exact (coneContractHomotopy K R L).homologyMap_eq p

private def coneSubcomplexShortComplex (L : SemiSimplicialSet.Subcomplex K.complex) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) where
  X₁ := (coneOnSubcomplex K R L).toChainComplex
  X₂ := (coneSubcomplex K R L).toChainComplex
  X₃ := ChainSubcomplex.relChainComplex ⊤ (L.chainSubcomplex R) le_top
  f := { f := fun p ↦
           ModuleCat.ofHom (Submodule.inclusion (coneOnSubcomplex_le_coneSubcomplex K R L p))
         comm' := fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }
  g :=
    { f := fun p ↦ ModuleCat.ofHom <|
        (Submodule.mkQ (((L.chainSubcomplex R).level p).comap
          ((⊤ : ChainSubcomplex _).level p).subtype)).comp
          (((coneBaseOut K R p).comp ((coneSubcomplex K R L).level p).subtype).codRestrict _
            fun _ ↦ Submodule.mem_top)
      comm' := fun p q hpq ↦ by
        simp only [ComplexShape.down_Rel] at hpq; subst hpq
        refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
        let Q := ((L.chainSubcomplex R).level q).comap ((⊤ : ChainSubcomplex _).level q).subtype
        change Submodule.Quotient.mk (p := Q)
            ⟨((SemiSimplicialSet.chainComplex K.complex R).d (q + 1) q).hom
              (coneBaseOut K R (q + 1) x.1), Submodule.mem_top⟩ =
          Submodule.Quotient.mk (p := Q)
            ⟨coneBaseOut K R q (((coneChainComplex K R).d (q + 1) q).hom x.1), Submodule.mem_top⟩
        rw [coneChainComplex_d, SemiSimplicialSet.chainComplex_d, Submodule.Quotient.eq]
        change SemiSimplicialSet.boundary K.complex R q (coneBaseOut K R (q + 1) x.1) -
          coneBaseOut K R q (coneBoundary K R q x.1) ∈ (L.chainSubcomplex R).level q
        rw [coneBaseOut_coneBoundary, sub_add_cancel_left]
        exact neg_mem ((mem_coneSubcomplex_level_succ_iff K R L q x.1).mp x.2) }
  zero := by
    ext p x; exact (Submodule.Quotient.mk_eq_zero _).2
      (coneBaseOut_mem_of_mem_coneOnSubcomplex K R L p x.2)

private theorem coneSubcomplexShortExact (L : SemiSimplicialSet.Subcomplex K.complex) :
    (coneSubcomplexShortComplex K R L).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro p
  let Q := ((L.chainSubcomplex R).level p).comap ((⊤ : ChainSubcomplex _).level p).subtype
  refine ModuleCat.shortComplex_shortExact _ (fun x ↦ ?_)
    (Submodule.inclusion_injective (coneOnSubcomplex_le_coneSubcomplex K R L p)) fun z ↦ ?_
  · refine ⟨fun hx ↦ ⟨⟨x.1, mem_coneOnSubcomplex_of_mem_coneSubcomplex_of_base K R L p x.2
        ((Submodule.Quotient.mk_eq_zero Q).1 hx)⟩, Subtype.ext rfl⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    rw [← hy]; exact (Submodule.Quotient.mk_eq_zero Q).2
      (coneBaseOut_mem_of_mem_coneOnSubcomplex K R L p y.2)
  · obtain ⟨⟨y, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective Q z
    refine ⟨⟨coneBaseIn K R p y, coneBaseIn_mem_coneSubcomplex K R L p y⟩, ?_⟩
    change Submodule.Quotient.mk (p := Q) ⟨coneBaseOut K R p (coneBaseIn K R p y), _⟩ =
      Submodule.Quotient.mk (p := Q) ⟨y, _⟩; rw [coneBaseOut_coneBaseIn]

/-- Contracting-homotopy relative homology isomorphism (`eq:cone-filtration`):
`H_p(K ∪ ω * L, {ω}; R) ≅ H_p(K, L; R)`. -/
def coneSubcomplexHomologyIso (L : SemiSimplicialSet.Subcomplex K.complex) (p : ℕ) :
    (coneSubcomplex K R L).toChainComplex.homology p ≅
      ChainSubcomplex.relHomology ⊤ (L.chainSubcomplex R) le_top p := by
  let hS := coneSubcomplexShortExact K R L
  have hmono : Mono (HomologicalComplex.homologyMap (coneSubcomplexShortComplex K R L).g p) :=
    (hS.homology_exact₂ p).mono_g ((isZero_coneOnSubcomplex_homology K R L p).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap (coneSubcomplexShortComplex K R L).g p) :=
    match p with
    | 0 => let _ := hS.epi_g; HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)
    | q + 1 => (hS.homology_exact₃ (q + 1) q rfl).epi_f
        ((isZero_coneOnSubcomplex_homology K R L q).eq_of_tgt _ _)
  exact @asIso _ _ _ _ (HomologicalComplex.homologyMap (coneSubcomplexShortComplex K R L).g p)
    (@isIso_of_mono_of_epi _ _ _ _ _ _ hmono hepi)

/-- If `x` is a cycle in `coneSubcomplex K R L`, then `coneBaseOut x` is a relative `p`-cycle in
`(K, L)`. -/
theorem isRelCycle_coneBaseOut_of_cycle {L : SemiSimplicialSet.Subcomplex K.complex} {p : ℕ}
    {x : ConeChain K R p} (hx : x ∈ (coneSubcomplex K R L).level p)
    (hd : ∀ q : ℕ, ((coneChainComplex K R).d p q).hom x = 0) :
    ChainSubcomplex.IsRelCycle ⊤ (L.chainSubcomplex R) p (coneBaseOut K R p x) := by
  cases p with
  | zero => exact (ChainSubcomplex.isRelCycle_zero_iff _ _ _).2 Submodule.mem_top
  | succ q =>
      rw [ChainSubcomplex.isRelCycle_iff_succ]; refine ⟨Submodule.mem_top, ?_⟩
      have h0 : coneBaseOut K R q (coneBoundary K R q x) = 0 := by
        have h := hd q; rw [coneChainComplex_d, ModuleCat.hom_ofHom] at h; rw [h, map_zero]
      rw [coneBaseOut_coneBoundary] at h0
      rw [SemiSimplicialSet.chainComplex_d, ModuleCat.hom_ofHom, eq_neg_of_add_eq_zero_left h0]
      exact neg_mem ((mem_coneSubcomplex_level_succ_iff K R L q x).mp hx)

/-- Evaluation of `coneSubcomplexHomologyIso` on a cycle class of `(coneSubcomplex K R L)`. -/
theorem coneSubcomplexHomologyIso_hom_homologyπ (L : SemiSimplicialSet.Subcomplex K.complex)
    {p : ℕ} {x : ConeChain K R p} (hx : x ∈ (coneSubcomplex K R L).level p)
    (hd : ∀ q : ℕ, ((coneChainComplex K R).d p q).hom x = 0)
    (hcyc : ((coneSubcomplex K R L).toChainComplex.d p ((ComplexShape.down ℕ).next p)).hom
      ⟨x, hx⟩ = 0) :
    (coneSubcomplexHomologyIso K R L p).hom.hom
        (((coneSubcomplex K R L).toChainComplex.homologyπ p).hom
          ((coneSubcomplex K R L).toChainComplex.moduleCatCyclesMk ⟨x, hx⟩
            ((ComplexShape.down ℕ).next p) rfl hcyc)) =
      ChainSubcomplex.relHomologyClass le_top (isRelCycle_coneBaseOut_of_cycle K R hx hd) := by
  let x' : (coneSubcomplexShortComplex K R L).X₂.X p := ⟨x, hx⟩
  refine (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (coneSubcomplexShortComplex K R L).g x' ((ComplexShape.down ℕ).next p) rfl hcyc).trans ?_
  rw [ChainSubcomplex.relHomologyClass_def]; rfl

end ConeFiltrationSubcomplexes

/-! ### 3. Cone Filtration Order, Boundary Matrix `D`, and Lazy Reduction `R = DV` -/

/-- A total filtration ordering of all cells of the reduced cone complex `(K̂, {ω})`: all base
cells precede all cone cells, base cells respect `minTime`, and cone cells respect decreasing
`maxTime` (`eq:cone-filtration`). -/
structure ConeFiltrationOrder (K : ZigzagDeltaComplex.{u}) (N : ℕ) : Type u where
  /-- Bijection indexing the `N` cells of `(K̂, {ω})`. -/
  equiv : Fin N ≃ Σ p : ℕ, ConeSimplex K p
  /-- All base simplices precede all cone simplices. -/
  base_lt_cone : ∀ i j : Fin N,
    (equiv i).2.isCone = false → (equiv j).2.isCone = true → i < j
  /-- Base simplices are ordered by nondecreasing `minTime`. -/
  base_minTime_lt : ∀ i j : Fin N, ∀ {p₁ p₂ : ℕ} {σ₁ : K.Simplex p₁} {σ₂ : K.Simplex p₂},
    equiv i = ⟨p₁, .base σ₁⟩ → equiv j = ⟨p₂, .base σ₂⟩ → K.minTime σ₁ < K.minTime σ₂ → i < j
  /-- Cone simplices are ordered by nonincreasing `maxTime`. -/
  cone_maxTime_lt : ∀ i j : Fin N, ∀ {p₁ p₂ : ℕ} {τ₁ : K.Simplex p₁} {τ₂ : K.Simplex p₂},
    equiv i = ⟨p₁ + 1, .cone τ₁⟩ → equiv j = ⟨p₂ + 1, .cone τ₂⟩ →
    K.maxTime τ₂ < K.maxTime τ₁ → i < j

private def coneSimplexSumEquiv (K : ZigzagDeltaComplex.{u}) :
    (Σ p : ℕ, K.Simplex p) ⊕ (Σ p : ℕ, K.Simplex p) ≃ Σ p : ℕ, ConeSimplex K p where
  toFun | .inl ⟨p, σ⟩ => ⟨p, .base σ⟩ | .inr ⟨p, τ⟩ => ⟨p + 1, .cone τ⟩
  invFun | ⟨p, .base σ⟩ => .inl ⟨p, σ⟩ | ⟨_ + 1, .cone τ⟩ => .inr ⟨_, τ⟩
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | ⟨_, .base _⟩ => rfl | ⟨_, .cone _⟩ => rfl

/-- Any zigzag `Δ`-complex with finitely many simplices admits a `ConeFiltrationOrder`. -/
theorem exists_coneFiltrationOrder (K : ZigzagDeltaComplex.{u})
    [Finite (Σ p : ℕ, K.Simplex p)] : ∃ N : ℕ, Nonempty (ConeFiltrationOrder K N) := by
  classical
  let α := Σ p : ℕ, ConeSimplex K p
  have _ : Finite α := (Equiv.finite_iff (coneSimplexSumEquiv K)).mp inferInstance
  let _ := Fintype.ofFinite α; let N := Fintype.card α; let e₀ : α ≃ Fin N := Fintype.equivFin α
  let key : α → Bool ×ₗ (ℤ ×ₗ Fin N) := fun
    | ⟨_, .base σ⟩ => toLex (false, toLex (K.minTime σ, e₀ ⟨_, .base σ⟩))
    | ⟨_, .cone τ⟩ => toLex (true, toLex (-K.maxTime τ, e₀ ⟨_, .cone τ⟩))
  have hkey_inj : Function.Injective key := fun ⟨_, cx⟩ ⟨_, cy⟩ hxy ↦ by
    cases cx <;> cases cy
    · exact e₀.injective (congrArg (fun z ↦ (ofLex (ofLex z).2).2) hxy)
    · exact absurd (congrArg (fun z ↦ (ofLex z).1) hxy) Bool.false_ne_true
    · exact absurd (congrArg (fun z ↦ (ofLex z).1) hxy) Bool.false_ne_true.symm
    · exact e₀.injective (congrArg (fun z ↦ (ofLex (ofLex z).2).2) hxy)
  let S : Finset (Bool ×ₗ (ℤ ×ₗ Fin N)) := Finset.univ.image key
  have hS : S.card = N := by rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let iso : Fin N ≃o S := S.orderIsoOfFin hS
  let eScore : α ≃ S :=
    { toFun := fun x ↦ ⟨key x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      left_inv := fun x ↦ hkey_inj (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem key (Finset.mem_univ x)))).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  let eqv : Fin N ≃ α := iso.toEquiv.trans eScore.symm
  have heqv_lt : ∀ i j : Fin N, key (eqv i) < key (eqv j) → i < j := fun i j hij ↦ by
    have hk : ∀ k : Fin N, key (eqv k) = (iso k).1 := fun k ↦
      congrArg Subtype.val (eScore.apply_symm_apply (iso k))
    rw [hk i, hk j] at hij; exact iso.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hij)
  refine ⟨N, ⟨{
    equiv := eqv
    base_lt_cone := fun i j hi hj ↦ heqv_lt i j <| by
      rcases hi_eq : eqv i with ⟨_, c₁⟩; rcases hj_eq : eqv j with ⟨_, c₂⟩
      rw [hi_eq] at hi; rw [hj_eq] at hj; cases c₁ <;> cases c₂ <;> simp at hi hj
      exact (Prod.Lex.toLex_lt_toLex).2 (Or.inl Bool.false_lt_true)
    base_minTime_lt := fun i j {p₁ p₂} {σ₁ σ₂} hi hj hlt ↦ heqv_lt i j <| by
      rw [hi, hj]; dsimp only [key]; rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, (Prod.Lex.toLex_lt_toLex).2 (Or.inl hlt)⟩
    cone_maxTime_lt := fun i j {p₁ p₂} {τ₁ τ₂} hi hj hlt ↦ heqv_lt i j <| by
      rw [hi, hj]; dsimp only [key]; rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, (Prod.Lex.toLex_lt_toLex).2 (Or.inl (neg_lt_neg hlt))⟩
  }⟩⟩

section ConeBoundaryMatrix

variable {K : ZigzagDeltaComplex.{u}} {F : Type v} {N : ℕ} (ord : ConeFiltrationOrder K N)

/-- If `i ≤ j` and `i` is a cone cell, then `j` is also a cone cell. -/
theorem ConeFiltrationOrder.isCone_of_le {i j : Fin N} (hij : i ≤ j)
    (hi : (ord.equiv i).2.isCone = true) : (ord.equiv j).2.isCone = true :=
  Bool.eq_true_of_not_eq_false fun hf ↦ not_lt_of_ge hij (ord.base_lt_cone j i hf hi)

/-- If `i ≤ j` and both `i` and `j` are base cells, then `minTime σ₁ ≤ minTime σ₂`. -/
theorem minTime_le_of_base_le {i j : Fin N} {p₁ p₂ : ℕ} {σ₁ : K.Simplex p₁} {σ₂ : K.Simplex p₂}
    (hi : ord.equiv i = ⟨p₁, .base σ₁⟩) (hj : ord.equiv j = ⟨p₂, .base σ₂⟩)
    (hij : i ≤ j) : K.minTime σ₁ ≤ K.minTime σ₂ :=
  le_of_not_gt fun hlt ↦ not_lt_of_ge hij (ord.base_minTime_lt j i hj hi hlt)

/-- If `i ≤ j` and both `i` and `j` are cone cells, then `maxTime τ₂ ≤ maxTime τ₁`. -/
theorem maxTime_ge_of_cone_le {i j : Fin N} {p₁ p₂ : ℕ} {τ₁ : K.Simplex p₁} {τ₂ : K.Simplex p₂}
    (hi : ord.equiv i = ⟨p₁ + 1, .cone τ₁⟩) (hj : ord.equiv j = ⟨p₂ + 1, .cone τ₂⟩)
    (hij : i ≤ j) : K.maxTime τ₂ ≤ K.maxTime τ₁ :=
  le_of_not_gt fun hlt ↦ not_lt_of_ge hij (ord.cone_maxTime_lt j i hj hi hlt)

section RingBridge

variable [Ring F]

private lemma sigma_cast_eq {α : ℕ → Type u} {a : Σ p, α p} {p : ℕ} {x : α p}
    (ha : a = ⟨p, x⟩) (h : a.1 = p) : (h ▸ a.2) = x := by cases a; cases ha; rfl

private lemma dite_single_eq {p : ℕ} {a : Σ k, ConeSimplex K k} {c : ConeSimplex K p}
    (ha : a = ⟨p, c⟩) (r : F) :
    (if h : a.1 = p then Finsupp.single (h ▸ a.2) r else 0) = Finsupp.single c r := by
  subst ha; rw [dite_eq_left rfl]

private lemma dite_single_ne {p q : ℕ} {a : Σ k, ConeSimplex K k} {c : ConeSimplex K q}
    (ha : a = ⟨q, c⟩) (hpq : q ≠ p) (r : F) :
    (if h : a.1 = p then Finsupp.single (h ▸ a.2) r else 0) = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd (by rw [← h, ha]) hpq

/-- Convert a degree-`p` cone chain `c` to a vector `Fin N → F` indexed by `ord`. -/
def coneChainToVec {p : ℕ} (c : ConeChain K F p) : Fin N → F :=
  fun i ↦ if h : (ord.equiv i).1 = p then c (h ▸ (ord.equiv i).2) else 0

/-- Definitional unfolding of `coneChainToVec`. -/
theorem coneChainToVec_def {p : ℕ} (c : ConeChain K F p) (i : Fin N) : coneChainToVec ord c i =
    if h : (ord.equiv i).1 = p then c (h ▸ (ord.equiv i).2) else 0 := by rw [coneChainToVec]

/-- Evaluation of `coneChainToVec` when `ord.equiv i = ⟨p, x⟩`. -/
theorem coneChainToVec_apply_eq {p : ℕ} (c : ConeChain K F p) {i : Fin N}
    {x : ConeSimplex K p} (hi : ord.equiv i = ⟨p, x⟩) : coneChainToVec ord c i = c x := by
  rw [coneChainToVec_def]; split_ifs with h
  · rw [sigma_cast_eq hi h]
  · exact absurd (congrArg Sigma.fst hi) h

/-- `coneChainToVec` vanishes at indices of degree `≠ p`. -/
theorem coneChainToVec_apply_of_ne {p : ℕ} (c : ConeChain K F p) {i : Fin N}
    (hi : (ord.equiv i).1 ≠ p) : coneChainToVec ord c i = 0 := by
  rw [coneChainToVec_def, dite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- Project a vector `v : Fin N → F` to a degree-`p` cone chain via `ord`. -/
def colToConeChain (v : Fin N → F) (p : ℕ) : ConeChain K F p :=
  ∑ i : Fin N, if h : (ord.equiv i).1 = p then
    Finsupp.single (h ▸ (ord.equiv i).2) (v i) else 0

/-- Definitional unfolding of `colToConeChain`. -/
theorem colToConeChain_def (v : Fin N → F) (p : ℕ) : colToConeChain ord v p =
    ∑ i : Fin N, if h : (ord.equiv i).1 = p then
      Finsupp.single (h ▸ (ord.equiv i).2) (v i) else 0 := by rw [colToConeChain]

/-- Coordinate evaluation of `colToConeChain`. -/
@[simp] theorem colToConeChain_apply (v : Fin N → F) (p : ℕ) (x : ConeSimplex K p) :
    colToConeChain ord v p x = v (ord.equiv.symm ⟨p, x⟩) := by
  classical
  rw [colToConeChain_def, ← Finsupp.applyAddHom_apply, map_sum,
    Finset.sum_eq_single (ord.equiv.symm ⟨p, x⟩)]
  · have hi₀ : ord.equiv (ord.equiv.symm ⟨p, x⟩) = ⟨p, x⟩ := ord.equiv.apply_symm_apply _
    rw [Finsupp.applyAddHom_apply]; split_ifs with h
    · rw [sigma_cast_eq hi₀ h, Finsupp.single_eq_same]
    · exact absurd (congrArg Sigma.fst hi₀) h
  · intro i _ hne; rw [Finsupp.applyAddHom_apply]; split_ifs with h1
    · have hne_x : (h1 ▸ (ord.equiv i).2) ≠ x := fun heq ↦ hne <| ord.equiv.injective <| by
        rw [ord.equiv.apply_symm_apply ⟨p, x⟩]; cases h1; exact Sigma.ext rfl (heq_of_eq heq)
      exact Finsupp.single_eq_of_ne hne_x.symm
    · rfl
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Coordinate evaluation of `colToConeChain` using `ord.equiv i = ⟨p, x⟩`. -/
theorem colToConeChain_apply_eq (v : Fin N → F) {p : ℕ} {i : Fin N} {x : ConeSimplex K p}
    (hi : ord.equiv i = ⟨p, x⟩) : colToConeChain ord v p x = v i := by
  rw [colToConeChain_apply, ← hi, ord.equiv.symm_apply_apply]

/-- `colToConeChain` is additive in `v`. -/
theorem colToConeChain_add (v w : Fin N → F) (p : ℕ) :
    colToConeChain ord (v + w) p = colToConeChain ord v p + colToConeChain ord w p := by
  ext x; simp [Pi.add_apply]

/-- `colToConeChain` is linear-homogeneous in `v`. -/
theorem colToConeChain_smul (a : F) (v : Fin N → F) (p : ℕ) :
    colToConeChain ord (a • v) p = a • colToConeChain ord v p := by
  ext x; simp [Pi.smul_apply, smul_eq_mul]

/-- `colToConeChain` sends `0` to `0`. -/
@[simp] theorem colToConeChain_zero (p : ℕ) : colToConeChain ord (0 : Fin N → F) p = 0 := by
  ext x; simp

/-- `colToConeChain` is a left inverse to `coneChainToVec`. -/
@[simp] theorem colToConeChain_coneChainToVec {p : ℕ} (c : ConeChain K F p) :
    colToConeChain ord (coneChainToVec ord c) p = c := by
  ext x; rw [colToConeChain_apply]
  exact coneChainToVec_apply_eq ord c (ord.equiv.apply_symm_apply ⟨p, x⟩)

/-- `coneChainToVec (colToConeChain v p)` recovers `v` on degree-`p` coordinates. -/
theorem coneChainToVec_colToConeChain (v : Fin N → F) (p : ℕ) (i : Fin N) :
    coneChainToVec ord (colToConeChain ord v p) i = if (ord.equiv i).1 = p then v i else 0 := by
  split_ifs with h1
  · rcases hi : ord.equiv i with ⟨q, x⟩; obtain rfl : q = p := by rw [← h1, hi]
    rw [coneChainToVec_apply_eq ord _ hi, colToConeChain_apply_eq ord _ hi]
  · exact coneChainToVec_apply_of_ne ord _ h1

end RingBridge

section BoundaryMatrixDef

variable (K F) [Ring F]

/-- Boundary matrix `D` of the cone complex `(K̂, {ω})` in the filtration order `ord`. -/
def coneBoundaryMatrix : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j ↦ match ord.equiv j with
    | ⟨0, _⟩ => 0
    | ⟨q + 1, c⟩ => coneChainToVec ord (coneBoundary K F q (Finsupp.single c 1)) i

/-- Entry `(i, j)` of `coneBoundaryMatrix` when `ord.equiv j = ⟨0, c⟩`. -/
theorem coneBoundaryMatrix_apply_zero {i j : Fin N} {c : ConeSimplex K 0}
    (hj : ord.equiv j = ⟨0, c⟩) : coneBoundaryMatrix K F ord i j = 0 := by
  simp [coneBoundaryMatrix, hj]

/-- Entry `(i, j)` of `coneBoundaryMatrix` when `ord.equiv i = ⟨p, b⟩` and
`ord.equiv j = ⟨q + 1, c⟩`. -/
theorem coneBoundaryMatrix_apply_succ {i j : Fin N} {p q : ℕ}
    {b : ConeSimplex K p} {c : ConeSimplex K (q + 1)}
    (hi : ord.equiv i = ⟨p, b⟩) (hj : ord.equiv j = ⟨q + 1, c⟩) :
    coneBoundaryMatrix K F ord i j =
      if h : p = q then coneBoundary K F q (Finsupp.single c 1) (h ▸ b) else 0 := by
  simp only [coneBoundaryMatrix, Matrix.of_apply, hj]
  split_ifs with h
  · subst h; exact coneChainToVec_apply_eq ord _ hi
  · exact coneChainToVec_apply_of_ne ord _ (by rw [hi]; exact h)

/-- Entry `(i, j)` of `coneBoundaryMatrix` in matching adjacent degrees `p` and `p + 1`. -/
theorem coneBoundaryMatrix_apply_succ_eq {i j : Fin N} {p : ℕ}
    {b : ConeSimplex K p} {c : ConeSimplex K (p + 1)}
    (hi : ord.equiv i = ⟨p, b⟩) (hj : ord.equiv j = ⟨p + 1, c⟩) :
    coneBoundaryMatrix K F ord i j = coneBoundary K F p (Finsupp.single c 1) b := by
  simp only [coneBoundaryMatrix, Matrix.of_apply, hj]; exact coneChainToVec_apply_eq ord _ hi

/-- Entry `(i, j)` of `coneBoundaryMatrix` vanishes when `p ≠ q`. -/
theorem coneBoundaryMatrix_apply_succ_ne {i j : Fin N} {p q : ℕ}
    {b : ConeSimplex K p} {c : ConeSimplex K (q + 1)}
    (hi : ord.equiv i = ⟨p, b⟩) (hj : ord.equiv j = ⟨q + 1, c⟩) (hpq : p ≠ q) :
    coneBoundaryMatrix K F ord i j = 0 := by
  simp only [coneBoundaryMatrix, Matrix.of_apply, hj]
  exact coneChainToVec_apply_of_ne ord _ (by rw [hi]; exact hpq)

/-- Column `j` of `coneBoundaryMatrix` vanishes when `(ord.equiv j).1 = 0`. -/
theorem coneBoundaryMatrix_col_zero {j : Fin N} (hj : (ord.equiv j).1 = 0) :
    (coneBoundaryMatrix K F ord).col j = 0 := by
  ext i; rcases h : ord.equiv j with ⟨p, c⟩; obtain rfl : p = 0 := by rw [← hj, h]
  exact coneBoundaryMatrix_apply_zero K F ord h

/-- Any nonzero entry `D i j ≠ 0` satisfies `(ord.equiv i).1 + 1 = (ord.equiv j).1`. -/
theorem deg_succ_eq_of_coneBoundaryMatrix_ne_zero {i j : Fin N}
    (hij : coneBoundaryMatrix K F ord i j ≠ 0) :
    (ord.equiv i).1 + 1 = (ord.equiv j).1 := by
  rcases hi : ord.equiv i with ⟨p, b⟩; rcases hj : ord.equiv j with ⟨q, c⟩
  cases q with
  | zero => exact False.elim (hij (coneBoundaryMatrix_apply_zero K F ord hj))
  | succ m => exact if hpm : p = m then by dsimp only; omega
      else False.elim (hij (coneBoundaryMatrix_apply_succ_ne K F ord hi hj hpm))

private lemma exists_face_eq_of_boundary_apply_ne_zero {p : ℕ} {σ : K.Simplex (p + 1)}
    {τ : K.Simplex p}
    (h : (SemiSimplicialSet.boundary K.complex F p (Finsupp.single σ 1)) τ ≠ 0) :
    ∃ r : Fin (p + 2), SemiSimplicialSet.face K.complex r σ = τ := by
  rw [SemiSimplicialSet.boundary_single_one, ← Finsupp.applyAddHom_apply, map_sum] at h
  by_contra hnone; push Not at hnone
  exact h (Finset.sum_eq_zero fun r _ ↦ by
    rw [Finsupp.applyAddHom_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (Ne.symm (hnone r)), smul_zero])

/-- `coneBoundaryMatrix` is strictly upper-triangular: `D i j ≠ 0 → i < j`. -/
theorem coneBoundaryMatrix_strictlyUpperTriangular :
    ∀ i j : Fin N, coneBoundaryMatrix K F ord i j ≠ 0 → i < j := by
  intro i j hij
  have hdeg := deg_succ_eq_of_coneBoundaryMatrix_ne_zero K F ord hij
  rcases hi : ord.equiv i with ⟨p, b⟩; rcases hj : ord.equiv j with ⟨q, c⟩
  have hpq : p + 1 = q := by rw [hi, hj] at hdeg; exact hdeg
  subst hpq; rw [coneBoundaryMatrix_apply_succ_eq K F ord hi hj, coneBoundary_single_one] at hij
  cases c with
  | base σ =>
      rw [coneBoundaryCell_base] at hij; cases b with
      | base τ =>
          rw [coneBaseIn_apply_base] at hij
          obtain ⟨r, hτ⟩ := exists_face_eq_of_boundary_apply_ne_zero K F hij
          exact ord.base_minTime_lt i j hi hj (hτ ▸ K.face_minTime_lt r σ)
      | cone τ => rw [coneBaseIn_apply_cone] at hij; exact False.elim (hij rfl)
  | cone σ => cases b with
    | base τ => exact ord.base_lt_cone i j (by rw [hi]; simp) (by rw [hj]; simp)
    | cone τ =>
        rw [coneBoundaryCell_cone_succ, Finsupp.sub_apply,
          Finsupp.single_eq_of_ne (by intro h; cases h), zero_sub, neg_ne_zero,
          coneApexIn_apply_cone] at hij
        obtain ⟨r, hτ⟩ := exists_face_eq_of_boundary_apply_ne_zero K F hij
        exact ord.cone_maxTime_lt i j hi hj (hτ ▸ K.face_maxTime_lt r σ)

end BoundaryMatrixDef

section CommRingBridge

variable (K : ZigzagDeltaComplex.{u}) (F : Type v) [CommRing F] {N : ℕ}
  (ord : ConeFiltrationOrder K N)

/-- Compatibility between `coneBoundary` and matrix-vector multiplication by
`coneBoundaryMatrix`: `∂(colToConeChain ord v (p + 1)) = colToConeChain ord (D *ᵥ v) p`. -/
theorem coneBoundary_colToConeChain (v : Fin N → F) (p : ℕ) :
    coneBoundary K F p (colToConeChain ord v (p + 1)) =
      colToConeChain ord ((coneBoundaryMatrix K F ord).mulVec v) p := by
  ext x
  let i₀ := ord.equiv.symm ⟨p, x⟩
  have hi₀ : ord.equiv i₀ = ⟨p, x⟩ := ord.equiv.apply_symm_apply ⟨p, x⟩
  rw [colToConeChain_def, map_sum, ← Finsupp.applyAddHom_apply, map_sum, colToConeChain_apply,
    Matrix.mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.row_apply]
  obtain ⟨q, c, hj_eq⟩ : ∃ q c, ord.equiv j = ⟨q, c⟩ := ⟨_, _, rfl⟩
  by_cases hq : q = p + 1
  · subst hq
    have hsmul : Finsupp.single c (v j) = v j • Finsupp.single c (1 : F) := by simp
    rw [dite_single_eq hj_eq (v j), hsmul, map_smul, coneBoundary_single_one,
      Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm,
      coneBoundaryMatrix_apply_succ_eq K F ord hi₀ hj_eq, coneBoundary_single_one]
  · rw [dite_single_ne hj_eq hq (v j), map_zero, Finsupp.applyAddHom_apply, Finsupp.zero_apply]
    cases q with
    | zero => rw [coneBoundaryMatrix_apply_zero K F ord hj_eq, zero_mul]
    | succ m => rw [coneBoundaryMatrix_apply_succ_ne K F ord hi₀ hj_eq (by omega), zero_mul]

/-- The cone boundary matrix satisfies `D * D = 0`. -/
theorem coneBoundaryMatrix_sq :
    coneBoundaryMatrix K F ord * coneBoundaryMatrix K F ord = 0 := by
  classical
  let D := coneBoundaryMatrix K F ord
  ext i j; rw [Matrix.zero_apply, Matrix.mul_apply]
  rcases hi : ord.equiv i with ⟨p, b⟩; rcases hj : ord.equiv j with ⟨q, c⟩
  by_cases hpq : p + 2 = q
  · subst hpq
    have h1 : (∑ k, D i k * D k j) = colToConeChain ord (D.mulVec (D.col j)) p b :=
      (colToConeChain_apply_eq ord (D.mulVec (D.col j)) hi).symm
    have hcol : D.col j = D.mulVec (Pi.single j 1) := by
      ext k; simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.col_apply,
        Pi.single_apply]
    have hpi : colToConeChain ord (Pi.single j (1 : F)) (p + 2) = Finsupp.single c 1 := by
      ext y; rw [colToConeChain_apply]; by_cases hy : y = c
      · subst hy; rw [← hj, ord.equiv.symm_apply_apply, Pi.single_eq_same, Finsupp.single_eq_same]
      · have hne : ord.equiv.symm ⟨p + 2, y⟩ ≠ j := fun h ↦ hy <| by
          have heq := (ord.equiv.symm_apply_eq.mp h).trans hj; cases heq; rfl
        rw [Pi.single_eq_of_ne hne, Finsupp.single_eq_of_ne hy]
    rw [h1, ← coneBoundary_colToConeChain, hcol, ← coneBoundary_colToConeChain, hpi,
      coneBoundary_coneBoundary_apply, Finsupp.zero_apply]
  · refine Finset.sum_eq_zero fun k _ ↦ if hkj : D k j = 0 then mul_eq_zero_of_right _ hkj else
      if hik : D i k = 0 then mul_eq_zero_of_left hik _ else False.elim <| hpq <| by
        have h1 := deg_succ_eq_of_coneBoundaryMatrix_ne_zero K F ord hik
        have h2 := deg_succ_eq_of_coneBoundaryMatrix_ne_zero K F ord hkj
        rw [hi] at h1; rw [hj] at h2; dsimp at h1 h2; omega

end CommRingBridge

section FieldLazyBridge

variable (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
  (ord : ConeFiltrationOrder K N)

/-- Reduced boundary matrix `R = reduceMatrix D` of the cone filtration. -/
def coneR : Matrix (Fin N) (Fin N) F :=
  AlgebraicTopology.reduceMatrix (coneBoundaryMatrix K F ord)

/-- Definitional unfolding of `coneR`. -/
theorem coneR_def :
    coneR K F ord = AlgebraicTopology.reduceMatrix (coneBoundaryMatrix K F ord) := by rw [coneR]

/-- Upper-unitriangular column-operations matrix `V = reduceMatrixV D` satisfying `D * V = R`. -/
def coneV : Matrix (Fin N) (Fin N) F :=
  AlgebraicTopology.reduceMatrixV (coneBoundaryMatrix K F ord)

/-- Definitional unfolding of `coneV`. -/
theorem coneV_def :
    coneV K F ord = AlgebraicTopology.reduceMatrixV (coneBoundaryMatrix K F ord) := by rw [coneV]

/-- Matrix factorization `D * V = R` for the cone filtration boundary matrix. -/
theorem coneBoundaryMatrix_mul_coneV_eq_coneR :
    coneBoundaryMatrix K F ord * coneV K F ord = coneR K F ord :=
  coneV_def K F ord ▸ coneR_def K F ord ▸ AlgebraicTopology.mul_reduceMatrixV_eq _

/-- Chain relation `∂(colToConeChain ord (V.col j) (p + 1)) = colToConeChain ord (R.col j) p`. -/
theorem coneBoundary_V_col_eq_R_col (j : Fin N) (p : ℕ) :
    coneBoundary K F p (colToConeChain ord ((coneV K F ord).col j) (p + 1)) =
      colToConeChain ord ((coneR K F ord).col j) p := by
  rw [coneBoundary_colToConeChain]; congr 1; ext i
  rw [Matrix.col_apply,
    ← congrFun (congrFun (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) i) j,
    Matrix.mulVec, Matrix.mul_apply]; rfl

private lemma reduceColPairFuel_homogeneous
    (R V : Matrix (Fin N) (Fin N) F) (j : Fin N)
    (hR : ∀ k < j, ∀ i, R i k ≠ 0 → (ord.equiv i).1 + 1 = (ord.equiv k).1)
    (hV : ∀ k < j, ∀ i, V i k ≠ 0 → (ord.equiv i).1 = (ord.equiv k).1) :
    ∀ (fuel : ℕ) (r v : Fin N → F),
      (∀ i, r i ≠ 0 → (ord.equiv i).1 + 1 = (ord.equiv j).1) →
      (∀ i, v i ≠ 0 → (ord.equiv i).1 = (ord.equiv j).1) →
      (∀ i, (AlgebraicTopology.reduceColPairFuel R V j r v fuel).1 i ≠ 0 →
        (ord.equiv i).1 + 1 = (ord.equiv j).1) ∧
      (∀ i, (AlgebraicTopology.reduceColPairFuel R V j r v fuel).2 i ≠ 0 →
        (ord.equiv i).1 = (ord.equiv j).1)
  | 0, r, v, hr, hv => by rw [AlgebraicTopology.reduceColPairFuel_zero]; exact ⟨hr, hv⟩
  | fuel + 1, r, v, hr, hv => by
      classical
      rw [AlgebraicTopology.reduceColPairFuel_succ]; dsimp only
      cases hp : AlgebraicTopology.lowPivot? r with
      | none => exact ⟨hr, hv⟩
      | some p₀ =>
          dsimp only
          by_cases hex : ∃ k : Fin N, k < j ∧ AlgebraicTopology.lowPivot? (R.col k) = some p₀
          · rw [dite_eq_left hex]; let k := Classical.choose hex
            obtain ⟨hk_lt, hk_piv⟩ := Classical.choose_spec hex
            have hdeg : (ord.equiv k).1 = (ord.equiv j).1 := by
              have h1 := hr p₀ (AlgebraicTopology.apply_of_lowPivot?_eq_some hp)
              have h2 := hR k hk_lt p₀ (by
                simpa [Matrix.col_apply] using
                  AlgebraicTopology.apply_of_lowPivot?_eq_some hk_piv)
              omega
            refine reduceColPairFuel_homogeneous R V j hR hV fuel _ _ ?_ ?_
            · intro i hi
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hi
              exact if hri : r i = 0 then (hR k hk_lt i fun h0 ↦
                hi (by simp [hri, show R i (Classical.choose hex) = 0 from h0])).trans hdeg
                else hr i hri
            · intro i hi
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hi
              exact if hvi : v i = 0 then (hV k hk_lt i fun h0 ↦
                hi (by simp [hvi, show V i (Classical.choose hex) = 0 from h0])).trans hdeg
                else hv i hvi
          · rw [dite_eq_right hex]; exact ⟨hr, hv⟩

private lemma reducePrefixPair_homogeneous :
    ∀ (m : ℕ) (k i : Fin N),
      ((AlgebraicTopology.reducePrefixPair (coneBoundaryMatrix K F ord) m).1 i k ≠ 0 →
        (ord.equiv i).1 + 1 = (ord.equiv k).1) ∧
      ((AlgebraicTopology.reducePrefixPair (coneBoundaryMatrix K F ord) m).2 i k ≠ 0 →
        (ord.equiv i).1 = (ord.equiv k).1)
  | 0, k, i => by
      rw [AlgebraicTopology.reducePrefixPair_zero]
      refine ⟨fun h ↦ deg_succ_eq_of_coneBoundaryMatrix_ne_zero K F ord h, fun h ↦ ?_⟩
      exact if hik : i = k then hik ▸ rfl else False.elim (h (Matrix.one_apply_ne hik))
  | m + 1, k, i => by
      have ih := reducePrefixPair_homogeneous m
      by_cases hm : m < N
      · rw [AlgebraicTopology.reducePrefixPair_succ_of_lt _ hm]
        let R := (AlgebraicTopology.reducePrefixPair (coneBoundaryMatrix K F ord) m).1
        let V := (AlgebraicTopology.reducePrefixPair (coneBoundaryMatrix K F ord) m).2
        let j₀ : Fin N := ⟨m, hm⟩
        by_cases hkj : k = j₀
        · subst hkj
          have hpair := reduceColPairFuel_homogeneous K F ord R V j₀
            (fun l _ r hlr ↦ (ih l r).1 hlr) (fun l _ r hlr ↦ (ih l r).2 hlr)
            N (R.col j₀) (V.col j₀) (fun r hr ↦ (ih j₀ r).1 hr) (fun r hr ↦ (ih j₀ r).2 hr)
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [AlgebraicTopology.reduceStepPair_fst, AlgebraicTopology.reduceStep_apply,
              ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
              ← AlgebraicTopology.reduceColPair_fst, AlgebraicTopology.reduceColPair_def] at h
            exact hpair.1 i h
          · rw [AlgebraicTopology.reduceStepPair_snd_apply,
              ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
              AlgebraicTopology.reduceColPair_def] at h; exact hpair.2 i h
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [AlgebraicTopology.reduceStepPair_fst, AlgebraicTopology.reduceStep_apply,
              ite_eq_right_iff.mpr (fun heq ↦ absurd heq hkj)] at h; exact (ih k i).1 h
          · rw [AlgebraicTopology.reduceStepPair_snd_apply,
              ite_eq_right_iff.mpr (fun heq ↦ absurd heq hkj)] at h; exact (ih k i).2 h
      · rw [AlgebraicTopology.reducePrefixPair_succ_of_le _ (le_of_not_gt hm)]; exact ih k i

/-- Every nonzero entry `V i j ≠ 0` has `(ord.equiv i).1 = (ord.equiv j).1`. -/
theorem deg_eq_of_coneV_ne_zero {i j : Fin N} (hij : coneV K F ord i j ≠ 0) :
    (ord.equiv i).1 = (ord.equiv j).1 := by
  rw [coneV_def, AlgebraicTopology.reduceMatrixV_def,
    AlgebraicTopology.reduceMatrixPair_def] at hij
  exact (reducePrefixPair_homogeneous K F ord N j i).2 hij

/-- Every nonzero entry `R i j ≠ 0` has `(ord.equiv i).1 + 1 = (ord.equiv j).1`. -/
theorem deg_succ_eq_of_coneR_ne_zero {i j : Fin N} (hij : coneR K F ord i j ≠ 0) :
    (ord.equiv i).1 + 1 = (ord.equiv j).1 := by
  rw [coneR_def, AlgebraicTopology.reduceMatrix_def,
    ← AlgebraicTopology.reducePrefixPair_fst] at hij
  exact (reducePrefixPair_homogeneous K F ord N j i).1 hij

/-- Degree homogeneity of `coneV.col j` and `coneR.col j`: for `(ord.equiv j).1 = p`,
`(coneV.col j) i = 0` whenever `(ord.equiv i).1 ≠ p`, and `(coneR.col j) i = 0` whenever
`(ord.equiv i).1 + 1 ≠ p`. -/
theorem colToConeChain_homogeneous {j : Fin N} {p : ℕ} (hj : (ord.equiv j).1 = p) :
    (∀ i : Fin N, (ord.equiv i).1 ≠ p → (coneV K F ord).col j i = 0) ∧
      (∀ i : Fin N, (ord.equiv i).1 + 1 ≠ p → (coneR K F ord).col j i = 0) :=
  ⟨fun _ hi ↦ by by_contra hne; exact hi ((deg_eq_of_coneV_ne_zero K F ord hne).trans hj),
   fun _ hi ↦ by by_contra hne; exact hi ((deg_succ_eq_of_coneR_ne_zero K F ord hne).trans hj)⟩

/-- Converting `colToConeChain ord (coneV.col j) p` back to a vector recovers `coneV.col j`. -/
theorem coneChainToVec_colToConeChain_coneV {j : Fin N} {p : ℕ} (hj : (ord.equiv j).1 = p) :
    coneChainToVec ord (colToConeChain ord ((coneV K F ord).col j) p) =
      (coneV K F ord).col j := by
  ext i; rw [coneChainToVec_colToConeChain]
  exact ite_eq_left_iff.mpr fun h ↦ ((colToConeChain_homogeneous K F ord hj).1 i h).symm

/-- Converting `colToConeChain ord (coneR.col j) p` back to a vector recovers `coneR.col j`. -/
theorem coneChainToVec_colToConeChain_coneR {j : Fin N} {p : ℕ} (hj : (ord.equiv j).1 = p + 1) :
    coneChainToVec ord (colToConeChain ord ((coneR K F ord).col j) p) =
      (coneR K F ord).col j := by
  ext i; rw [coneChainToVec_colToConeChain]
  exact ite_eq_left_iff.mpr fun h ↦
    ((colToConeChain_homogeneous K F ord hj).2 i (by omega)).symm

/-- Diagonal entries of `coneV` equal `1`. -/
@[simp] theorem coneV_diag (j : Fin N) : coneV K F ord j j = 1 := by
  rw [coneV_def]; exact AlgebraicTopology.diag_reduceMatrixV _ j

/-- In `colToConeChain ord (coneV.col j) p`, the cell at index `j` has coefficient `1`. -/
theorem coeff_self_V_col_eq_one {j : Fin N} {p : ℕ} {c : ConeSimplex K p}
    (hj : ord.equiv j = ⟨p, c⟩) : colToConeChain ord ((coneV K F ord).col j) p c = 1 := by
  rw [colToConeChain_apply_eq ord _ hj, Matrix.col_apply, coneV_diag]

/-- Any nonzero entry `V i j ≠ 0` satisfies `i ≤ j`. -/
theorem le_of_coneV_ne_zero {i j : Fin N} (hij : coneV K F ord i j ≠ 0) : i ≤ j := by
  by_contra hlt; rw [coneV_def] at hij
  exact hij (AlgebraicTopology.isUpperTriangular_reduceMatrixV _ (lt_of_not_ge hlt))

/-- Every cell appearing in `colToConeChain ord (V.col j) p` has filtration index `≤ j`. -/
theorem le_of_mem_V_col {j : Fin N} {p : ℕ} {c : ConeSimplex K p}
    (hc : colToConeChain ord ((coneV K F ord).col j) p c ≠ 0) : ord.equiv.symm ⟨p, c⟩ ≤ j := by
  rw [colToConeChain_apply] at hc; exact le_of_coneV_ne_zero K F ord hc

/-- The low pivot of `coneR.col j` has nonzero entry in `coneR.col j`. -/
theorem coneR_lowPivot_ne_zero {j i : Fin N}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i) :
    coneR K F ord i j ≠ 0 := by
  simpa [Matrix.col_apply] using AlgebraicTopology.apply_of_lowPivot?_eq_some hp

/-- In `colToConeChain ord (R.col j) p`, the low pivot cell has nonzero coefficient. -/
theorem coeff_lowPivot_R_col_ne_zero {j i : Fin N} {p : ℕ} {c : ConeSimplex K p}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨p, c⟩) : colToConeChain ord ((coneR K F ord).col j) p c ≠ 0 := by
  rw [colToConeChain_apply_eq ord _ hi]; exact coneR_lowPivot_ne_zero K F ord hp

/-- Any nonzero entry `R k j ≠ 0` in a column with low pivot `i` satisfies `k ≤ i`. -/
theorem le_of_coneR_ne_zero {j i k : Fin N}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hk : coneR K F ord k j ≠ 0) : k ≤ i :=
  le_of_not_gt fun hlt ↦ hk <| by
    simpa [Matrix.col_apply] using AlgebraicTopology.apply_eq_zero_of_lowPivot?_lt hp hlt

/-- Every cell appearing in `colToConeChain ord (R.col j) p` has filtration index `≤ i`, where `i`
is the low pivot of `R.col j`. -/
theorem le_of_mem_R_col {j i : Fin N} {p : ℕ} {c : ConeSimplex K p}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hc : colToConeChain ord ((coneR K F ord).col j) p c ≠ 0) : ord.equiv.symm ⟨p, c⟩ ≤ i := by
  rw [colToConeChain_apply] at hc; exact le_of_coneR_ne_zero K F ord hp hc

private lemma coneBaseOut_V_col_nested {j i : Fin N} {q : ℕ} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hj : ord.equiv j = ⟨q + 1, .cone τ⟩) {τ' : K.Simplex (q + 1)}
    (hτ' : coneBaseOut K F (q + 1)
      (colToConeChain ord ((coneV K F ord).col j) (q + 1)) τ' ≠ 0) :
    ∃ i₁ : Fin N, i < i₁ ∧ i₁ < ord.equiv.symm ⟨q + 1, .base τ'⟩ := by
  rw [coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply, coneV_def] at hτ'
  rw [coneR_def] at hp
  obtain ⟨i₁, _, hi_lt, hi₁_lt, _⟩ := AlgebraicTopology.lazyReduction_nested_of_ne_zero
    (coneBoundaryMatrix K F ord) (coneBoundaryMatrix_strictlyUpperTriangular K F ord)
    (ord.base_lt_cone _ j (by rw [ord.equiv.apply_symm_apply]; simp) (by rw [hj]; simp))
    hτ' hp
  exact ⟨i₁, hi_lt, hi₁_lt⟩

/-- Lazy-reduction filtration bound (`Section 6.3`, `clm:lazy-V-sup`): if
`lowPivot? (R.col j) = some i` with `i` a base cell `σ` and `j` a cone cell `τ̂`, then every
base cell `τ'` appearing in `V[τ̂]` satisfies `minTime σ ≤ minTime τ'`. -/
theorem coneBaseOut_V_col_lazy_subset {j i : Fin N} {p q : ℕ}
    {σ : K.Simplex p} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨p, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .cone τ⟩)
    {τ' : K.Simplex (q + 1)}
    (hτ' : coneBaseOut K F (q + 1)
      (colToConeChain ord ((coneV K F ord).col j) (q + 1)) τ' ≠ 0) :
    K.minTime σ ≤ K.minTime τ' := by
  obtain ⟨i₁, hi_lt, hi₁_lt⟩ := coneBaseOut_V_col_nested K F ord hp hj hτ'
  exact minTime_le_of_base_le ord hi (ord.equiv.apply_symm_apply _)
    (le_of_lt (hi_lt.trans hi₁_lt))

/-- Lazy-reduction cone-only property (`Section 6.2`, Remark): if `lowPivot? (R.col j) = some i`
with both `i` and `j` cone cells, then `V[τ̂]` consists solely of cone simplices, i.e.,
`coneBaseOut (colToConeChain ord (V.col j) (q + 1)) = 0`. -/
theorem coneBaseOut_V_col_cone_only {j i : Fin N} {p q : ℕ}
    {σ : K.Simplex p} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨p + 1, .cone σ⟩) (hj : ord.equiv j = ⟨q + 1, .cone τ⟩) :
    coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1)) = 0 := by
  ext τ'; rw [Finsupp.zero_apply]; by_contra hτ'
  obtain ⟨i₁, hi_lt, hi₁_lt⟩ := coneBaseOut_V_col_nested K F ord hp hj hτ'
  have hc1 : (ord.equiv i₁).2.isCone = true := ord.isCone_of_le hi_lt.le (by rw [hi]; simp)
  exact not_lt.mpr hi₁_lt.le
    (ord.base_lt_cone _ i₁ (by rw [ord.equiv.apply_symm_apply]; simp) hc1)

end FieldLazyBridge

end ConeBoundaryMatrix

end Papers.arxiv_2502_17704
end
