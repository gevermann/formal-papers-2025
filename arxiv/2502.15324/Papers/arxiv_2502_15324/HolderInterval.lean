module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Holder.Algebra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder Spaces on Closed Real Intervals and Section 2 Estimates

Formalizes the interval Hölder spaces and auxiliary estimates from Section 2 of *Functional
equation arising in behavioral sciences: solvability and collocation scheme in Hölder spaces*:

1. **Anchored Hölder Banach space `H^γ[a, b]`** (`Papers.arxiv_2502_15324.HolderInterval`):
   wrapped around `TauCeti.HolderSpace γ (Set.Icc a b) ℝ` with anchored norm `‖f‖ = |f a| + [f]_γ`
   (`a ≤ b`), carrying `CommRing`, `Algebra ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`,
   `CompleteSpace` (via `HolderInterval.equivHolderSpace`), `ContinuousMul`, `evalCLM`, `const`,
   `holderInterval_iSup_seminorm_eq`, closed subspace `vanishingSubspace` ($H_0^\gamma[a,b]$),
   and closed complete subset `boundarySet` ($D_\gamma^{0,1}[a,b]$).
2. **Differentiable Hölder space `H^{1,γ}[a, b]`** (`Papers.arxiv_2502_15324.C1HolderInterval`):
   pairs `toFun` and `derivFun` in `HolderInterval γ a b` linked by `HasDerivWithinAt` on `[a, b]`
   (`a < b`), with `NormedAddCommGroup`, `NormedSpace ℝ`, `norm_derivFun_le`, `@[ext]` via `toFun`,
   and closed subspace `C1HolderInterval.vanishingSubspace` ($H_0^{1,\gamma}[a,b]$).
3. **Auxiliary estimates and witnesses**: supremum bound, exponent inclusion `ofExponentLe`,
   anchored product bound, `idInterval`, composition operator `compOp`, affine maps
   `affineInterval`, `idC1Interval`, `sqC1Interval`, and vanishing bubble `bubbleC1Interval`.

## Main declarations

* `Papers.arxiv_2502_15324.HolderInterval`,
  `Papers.arxiv_2502_15324.HolderInterval.equivHolderSpace`,
  `Papers.arxiv_2502_15324.HolderInterval.instCompleteSpace`: interval Hölder Banach space.
* `Papers.arxiv_2502_15324.HolderInterval.seminorm`,
  `Papers.arxiv_2502_15324.HolderInterval.supNorm`,
  `Papers.arxiv_2502_15324.holderInterval_iSup_seminorm_eq`: seminorm, sup norm, and iSup formula.
* `Papers.arxiv_2502_15324.vanishingSubspace`, `Papers.arxiv_2502_15324.boundarySet`:
  $H_0^\gamma[a,b]$ and $D_\gamma^{0,1}[a,b]$.
* `Papers.arxiv_2502_15324.C1HolderInterval`,
  `Papers.arxiv_2502_15324.C1HolderInterval.vanishingSubspace`:
  $H^{1,\gamma}[a,b]$ and $H_0^{1,\gamma}[a,b]$.
* `Papers.arxiv_2502_15324.HolderInterval.supNorm_le_max_mul_norm`,
  `Papers.arxiv_2502_15324.HolderInterval.ofExponentLe`,
  `Papers.arxiv_2502_15324.HolderInterval.norm_ofExponentLe_le`,
  `Papers.arxiv_2502_15324.HolderInterval.norm_mul_le_anchored`,
  `Papers.arxiv_2502_15324.idInterval`, `Papers.arxiv_2502_15324.compOp`,
  `Papers.arxiv_2502_15324.norm_compOp_le`,
  `Papers.arxiv_2502_15324.abs_compOp_le_of_map_zero`: Section 2 estimates and operators.
* `Papers.arxiv_2502_15324.affineInterval`, `Papers.arxiv_2502_15324.idC1Interval`,
  `Papers.arxiv_2502_15324.sqC1Interval`: concrete non-degenerate witnesses.

## Source correspondence

Corresponds to Section 2 of `collocationHolder.tex`:
* `H^\gamma[a,b]`, `H_0^\gamma[a,b]`, `D_\gamma^{0,1}[a,b]`, `H^{1,\gamma}[a,b]`,
  `H_0^{1,\gamma}[a,b]`: `HolderInterval`, `vanishingSubspace`, `boundarySet`, `C1HolderInterval`,
  `C1HolderInterval.vanishingSubspace`.
* `\label{lema1}`: `HolderInterval.supNorm_le_max_mul_norm`.
* `\label{lema2}`: `HolderInterval.ofExponentLe`, `HolderInterval.norm_ofExponentLe_le`,
  `HolderInterval.ofExponentLe_injective`, `HolderInterval.toContinuousMap`.
* `\label{lema3}` and `\label{nota1}`: `HolderInterval.seminorm_mul_le`,
  `HolderInterval.norm_mul_le_anchored`.
* `\label{lema4}`: `idInterval`, `idInterval_mem_boundarySet`, `norm_idInterval`.
* `\label{lema5}`: `compOp`, `norm_compOp_le`, `abs_compOp_le_of_map_zero`.

## Formalization Notes

* `\label{nota1}`: The source writes
  `\|f \cdot g\|_\gamma \le \|f\|_\infty (\|g\|_\gamma - |g(0)|)` plus
  `\|g\|_\infty (\|f\|_\gamma - |f(0)|)` after proving `\label{lema3}` on `[a, b]`. This omits
  the anchor product term `|f(a) g(a)|` (e.g., `f = g = 1` gives `1 \le 0`) and evaluates the
  anchor at `0` instead of `a`. The corrected bound is `HolderInterval.norm_mul_le_anchored`.
* `\label{lema5}` (proof): The source proof writes `=` instead of `\le` in item (ii) and divides by
  `|\varphi(t) - \varphi(s)|^\gamma` and `|\varphi(t)|^\gamma` without separating
  `\varphi(t) = \varphi(s)` and `\varphi(t) = 0`; the lemma statements hold unconditionally.
* `H^{1,\gamma}[a,b]`: Section 2 omits the norm formula and `a < b` (needed for derivative
  uniqueness on `[a, b]`); `C1HolderInterval` requires `a < b` with norm `|f(a)| + \|f'\|_\gamma`.
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### 1. The Anchored Hölder Space `HolderInterval γ a b` -/

/-- The space of real-valued `γ`-Hölder functions on `[a, b]`, wrapped around
`TauCeti.HolderSpace γ (Set.Icc a b) ℝ` with anchored norm `‖f‖ = |f a| + [f]_γ` (`a ≤ b`). -/
structure HolderInterval (γ : ℝ≥0) (a b : ℝ) where
  /-- The underlying bounded Hölder function on `Set.Icc a b`. -/
  toHolderSpace : TauCeti.HolderSpace γ (Set.Icc a b) ℝ

namespace HolderInterval

section Basic
variable {γ : ℝ≥0} {a b : ℝ}

/-- Function-like coercion from `HolderInterval γ a b` to `Set.Icc a b → ℝ`. -/
instance : FunLike (HolderInterval γ a b) (Set.Icc a b) ℝ where
  coe f := f.toHolderSpace
  coe_injective f g h := by
    cases f; cases g; congr 1; exact TauCeti.HolderSpace.ext fun t ↦ congrFun h t

/-- Extensionality for `HolderInterval γ a b` by pointwise equality on `Set.Icc a b`. -/
@[ext] theorem ext {f g : HolderInterval γ a b} (h : ∀ t : Set.Icc a b, f t = g t) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem toHolderSpace_apply (f : HolderInterval γ a b) (t : Set.Icc a b) :
    f.toHolderSpace t = f t := rfl
@[simp, grind =] theorem mk_apply (f : TauCeti.HolderSpace γ (Set.Icc a b) ℝ) (t : Set.Icc a b) :
    (⟨f⟩ : HolderInterval γ a b) t = f t := rfl
/-- The projection `toHolderSpace` is injective. -/
theorem toHolderSpace_injective :
    Function.Injective (toHolderSpace : HolderInterval γ a b →
      TauCeti.HolderSpace γ (Set.Icc a b) ℝ) :=
  fun _ _ h ↦ ext fun t ↦ by rw [← toHolderSpace_apply, ← toHolderSpace_apply, h]
/-- Every element of `HolderInterval γ a b` is continuous on `Set.Icc a b`. -/
theorem continuous (f : HolderInterval γ a b) : Continuous (f : Set.Icc a b → ℝ) :=
  f.toHolderSpace.continuous
/-- Every element of `HolderInterval γ a b` satisfies `MemHolder γ` on `Set.Icc a b`. -/
theorem memHolder (f : HolderInterval γ a b) : MemHolder γ (f : Set.Icc a b → ℝ) := by
  have hm := f.toHolderSpace.memHolder
  rw [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] at hm
  obtain ⟨C, hC⟩ := hm
  exact ⟨C, fun t s ↦ by simpa only [edist_dist, toHolderSpace_apply] using hC t s⟩
/-- Every element of `HolderInterval γ a b` is `γ`-Hölder with constant `nnHolderNorm γ f`. -/
theorem holderWith (f : HolderInterval γ a b) :
    HolderWith (nnHolderNorm γ (f : Set.Icc a b → ℝ)) γ (f : Set.Icc a b → ℝ) := by
  have heq : (f.toHolderSpace : Set.Icc a b → ℝ) = f := funext (toHolderSpace_apply f)
  have hw := f.toHolderSpace.holderWith
  rw [heq] at hw; intro t s; simpa only [edist_dist] using hw t s
/-- Construct a `HolderInterval γ a b` from a continuous `γ`-Hölder function on `Set.Icc a b`. -/
def ofContinuousMemHolder (f : Set.Icc a b → ℝ) (hc : Continuous f) (hm : MemHolder γ f) :
    HolderInterval γ a b :=
  ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfCompact ⟨f, hc⟩)
    (by obtain ⟨C, hC⟩ := hm
        exact ⟨C, fun t s ↦ by
          simpa only [edist_dist, BoundedContinuousFunction.mkOfCompact_apply,
            ContinuousMap.coe_mk] using hC t s⟩)⟩
@[simp, grind =] theorem ofContinuousMemHolder_apply (f : Set.Icc a b → ℝ) (hc : Continuous f)
    (hm : MemHolder γ f) (t : Set.Icc a b) : ofContinuousMemHolder f hc hm t = f t :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ t
/-- Construct a `HolderInterval γ a b` from a `HolderWith` estimate with positive exponent. -/
def ofHolderWith (hγ : 0 < γ) {K : ℝ≥0} {f : Set.Icc a b → ℝ} (hf : HolderWith K γ f) :
    HolderInterval γ a b := ofContinuousMemHolder f (hf.continuous hγ) hf.memHolder
@[simp, grind =] theorem ofHolderWith_apply (hγ : 0 < γ) {K : ℝ≥0} {f : Set.Icc a b → ℝ}
    (hf : HolderWith K γ f) (t : Set.Icc a b) : ofHolderWith hγ hf t = f t :=
  ofContinuousMemHolder_apply f _ _ t
/-- Construct a `HolderInterval γ a b` from a `HolderOnWith` estimate on `Set.Icc a b`. -/
def ofHolderOnWith (hγ : 0 < γ) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : HolderOnWith K γ f (Set.Icc a b)) : HolderInterval γ a b :=
  ofHolderWith hγ (hf.holderWith (f := f))
@[simp, grind =] theorem ofHolderOnWith_apply (hγ : 0 < γ) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : HolderOnWith K γ f (Set.Icc a b)) (t : Set.Icc a b) :
    ofHolderOnWith hγ hf t = f t := ofHolderWith_apply hγ _ t
end Basic

section Algebra
variable {γ : ℝ≥0} {a b : ℝ}

/-- Zero element. -/
instance : Zero (HolderInterval γ a b) := ⟨⟨0⟩⟩
/-- Multiplicative unit. -/
instance : One (HolderInterval γ a b) := ⟨⟨1⟩⟩
/-- Pointwise addition. -/
instance : Add (HolderInterval γ a b) := ⟨fun f g ↦ ⟨f.toHolderSpace + g.toHolderSpace⟩⟩
/-- Pointwise negation. -/
instance : Neg (HolderInterval γ a b) := ⟨fun f ↦ ⟨-f.toHolderSpace⟩⟩
/-- Pointwise subtraction. -/
instance : Sub (HolderInterval γ a b) := ⟨fun f g ↦ ⟨f.toHolderSpace - g.toHolderSpace⟩⟩
/-- Pointwise multiplication. -/
instance : Mul (HolderInterval γ a b) := ⟨fun f g ↦ ⟨f.toHolderSpace * g.toHolderSpace⟩⟩
/-- Natural scalar multiplication. -/
instance : SMul ℕ (HolderInterval γ a b) := ⟨fun n f ↦ ⟨n • f.toHolderSpace⟩⟩
/-- Integer scalar multiplication. -/
instance : SMul ℤ (HolderInterval γ a b) := ⟨fun n f ↦ ⟨n • f.toHolderSpace⟩⟩
/-- Natural cast. -/
instance : NatCast (HolderInterval γ a b) :=
  ⟨fun n ↦ ⟨(n : TauCeti.HolderSpace γ (Set.Icc a b) ℝ)⟩⟩
/-- Integer cast. -/
instance : IntCast (HolderInterval γ a b) :=
  ⟨fun n ↦ ⟨(n : TauCeti.HolderSpace γ (Set.Icc a b) ℝ)⟩⟩
/-- Natural powers. -/
instance : Pow (HolderInterval γ a b) ℕ := ⟨fun f n ↦ ⟨f.toHolderSpace ^ n⟩⟩
/-- Real scalar multiplication. -/
instance : SMul ℝ (HolderInterval γ a b) := ⟨fun c f ↦ ⟨c • f.toHolderSpace⟩⟩

@[simp] theorem toHolderSpace_zero : (0 : HolderInterval γ a b).toHolderSpace = 0 := rfl
@[simp] theorem toHolderSpace_one : (1 : HolderInterval γ a b).toHolderSpace = 1 := rfl
@[simp] theorem toHolderSpace_add (f g : HolderInterval γ a b) :
    (f + g).toHolderSpace = f.toHolderSpace + g.toHolderSpace := rfl
@[simp] theorem toHolderSpace_neg (f : HolderInterval γ a b) :
    (-f).toHolderSpace = -f.toHolderSpace := rfl
@[simp] theorem toHolderSpace_sub (f g : HolderInterval γ a b) :
    (f - g).toHolderSpace = f.toHolderSpace - g.toHolderSpace := rfl
@[simp] theorem toHolderSpace_mul (f g : HolderInterval γ a b) :
    (f * g).toHolderSpace = f.toHolderSpace * g.toHolderSpace := rfl
@[simp] theorem toHolderSpace_smul (c : ℝ) (f : HolderInterval γ a b) :
    (c • f).toHolderSpace = c • f.toHolderSpace := rfl

/-- Commutative ring structure on `HolderInterval γ a b` (providing `AddCommGroup`). -/
instance : CommRing (HolderInterval γ a b) :=
  Function.Injective.commRing toHolderSpace toHolderSpace_injective toHolderSpace_zero
    toHolderSpace_one toHolderSpace_add toHolderSpace_mul toHolderSpace_neg toHolderSpace_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Constant function as an element of `HolderInterval γ a b`. -/
def const (c : ℝ) : HolderInterval γ a b := ⟨TauCeti.HolderSpace.const c⟩
@[simp, grind =] theorem const_apply (c : ℝ) (t : Set.Icc a b) :
    (const c : HolderInterval γ a b) t = c := TauCeti.HolderSpace.const_apply c t
@[simp] theorem toHolderSpace_const (c : ℝ) :
    (const c : HolderInterval γ a b).toHolderSpace = TauCeti.HolderSpace.const c := rfl
@[simp] theorem const_zero : (const 0 : HolderInterval γ a b) = 0 :=
  ext fun t ↦ by rw [const_apply, ← toHolderSpace_apply, toHolderSpace_zero]; simp
@[simp] theorem const_one : (const 1 : HolderInterval γ a b) = 1 :=
  ext fun t ↦ by rw [const_apply, ← toHolderSpace_apply, toHolderSpace_one]; simp
@[simp] theorem const_add (c d : ℝ) :
    (const (c + d) : HolderInterval γ a b) = const c + const d :=
  ext fun t ↦ by rw [const_apply, ← toHolderSpace_apply, toHolderSpace_add]; simp
@[simp] theorem const_mul (c d : ℝ) :
    (const (c * d) : HolderInterval γ a b) = const c * const d :=
  ext fun t ↦ by rw [const_apply, ← toHolderSpace_apply, toHolderSpace_mul]; simp

/-- Unital `ℝ`-algebra structure on `HolderInterval γ a b` (providing `Module ℝ`). -/
instance : Algebra ℝ (HolderInterval γ a b) where
  toSMul := inferInstance
  algebraMap :=
    { toFun := const, map_one' := const_one, map_mul' := const_mul,
      map_zero' := const_zero, map_add' := const_add }
  commutes' c f := mul_comm (const c) f
  smul_def' c f := ext fun t ↦ by
    rw [← toHolderSpace_apply, toHolderSpace_smul, ← toHolderSpace_apply, toHolderSpace_mul]; simp

variable (f g : HolderInterval γ a b) (c : ℝ) (n : ℕ) (m : ℤ) (t : Set.Icc a b)
@[simp, grind =] theorem zero_apply : (0 : HolderInterval γ a b) t = 0 :=
  TauCeti.HolderSpace.zero_apply t
@[simp, grind =] theorem one_apply : (1 : HolderInterval γ a b) t = 1 :=
  TauCeti.HolderSpace.one_apply t
@[simp, grind =] theorem add_apply : (f + g) t = f t + g t :=
  TauCeti.HolderSpace.add_apply f.toHolderSpace g.toHolderSpace t
@[simp, grind =] theorem sub_apply : (f - g) t = f t - g t :=
  TauCeti.HolderSpace.sub_apply f.toHolderSpace g.toHolderSpace t
@[simp, grind =] theorem neg_apply : (-f) t = -f t :=
  TauCeti.HolderSpace.neg_apply f.toHolderSpace t
@[simp, grind =] theorem smul_apply : (c • f) t = c * f t :=
  TauCeti.HolderSpace.smul_apply c f.toHolderSpace t
@[simp, grind =] theorem mul_apply : (f * g) t = f t * g t :=
  TauCeti.HolderSpace.mul_apply f.toHolderSpace g.toHolderSpace t
@[simp, grind =] theorem natCast_apply : (n : HolderInterval γ a b) t = n :=
  TauCeti.HolderSpace.natCast_apply n t
@[simp, grind =] theorem intCast_apply : (m : HolderInterval γ a b) t = m :=
  TauCeti.HolderSpace.intCast_apply m t
@[simp, grind =] theorem pow_apply : (f ^ n) t = f t ^ n :=
  TauCeti.HolderSpace.pow_apply f.toHolderSpace n t
@[simp, grind =] theorem algebraMap_apply :
    algebraMap ℝ (HolderInterval γ a b) c t = c := const_apply c t
end Algebra

section SeminormAndNorm
variable {γ : ℝ≥0} {a b : ℝ}

/-- The real-valued `γ`-Hölder seminorm `[f]_γ` on `Set.Icc a b`. -/
def seminorm (f : HolderInterval γ a b) : ℝ := nnHolderNorm γ (f : Set.Icc a b → ℝ)
/-- Definitional formula for `HolderInterval.seminorm`. -/
theorem seminorm_def (f : HolderInterval γ a b) :
    f.seminorm = nnHolderNorm γ (f : Set.Icc a b → ℝ) := rfl
/-- Nonnegativity of `HolderInterval.seminorm`. -/
theorem seminorm_nonneg (f : HolderInterval γ a b) : 0 ≤ f.seminorm := NNReal.coe_nonneg _
/-- Seminorm bound for `ofHolderWith`. -/
theorem seminorm_ofHolderWith_le (hγ : 0 < γ) {K : ℝ≥0} {f : Set.Icc a b → ℝ}
    (hf : HolderWith K γ f) : (ofHolderWith hγ hf).seminorm ≤ K := by
  have heq : (ofHolderWith hγ hf : Set.Icc a b → ℝ) = f := funext (ofHolderWith_apply hγ hf)
  rw [seminorm_def, heq]; exact_mod_cast hf.nnholderNorm_le
@[simp] theorem seminorm_zero : (0 : HolderInterval γ a b).seminorm = 0 := by
  have h0 : ((0 : HolderInterval γ a b) : Set.Icc a b → ℝ) = 0 := funext zero_apply
  rw [seminorm_def, h0, nnHolderNorm_zero, NNReal.coe_zero]
@[simp] theorem seminorm_const (c : ℝ) : (const c : HolderInterval γ a b).seminorm = 0 := by
  have hc : ((const c : HolderInterval γ a b) : Set.Icc a b → ℝ) = Function.const _ c :=
    funext (const_apply c)
  rw [seminorm_def, hc, nnHolderNorm_const, NNReal.coe_zero]
@[simp] theorem seminorm_neg (f : HolderInterval γ a b) : (-f).seminorm = f.seminorm := by
  have hneg : ((-f : HolderInterval γ a b) : Set.Icc a b → ℝ) =
      (-1 : ℝ) • (f : Set.Icc a b → ℝ) := funext fun t ↦ by simp
  rw [seminorm_def, hneg, f.memHolder.nnHolderNorm_smul (-1 : ℝ)]; simp [seminorm_def]
/-- Subadditivity of `HolderInterval.seminorm`. -/
theorem seminorm_add_le (f g : HolderInterval γ a b) :
    (f + g).seminorm ≤ f.seminorm + g.seminorm := by
  have hadd : ((f + g : HolderInterval γ a b) : Set.Icc a b → ℝ) =
      (f : Set.Icc a b → ℝ) + (g : Set.Icc a b → ℝ) := funext (add_apply f g)
  rw [seminorm_def, seminorm_def, seminorm_def, hadd]
  exact_mod_cast f.memHolder.nnHolderNorm_add_le g.memHolder
@[simp] theorem seminorm_smul (c : ℝ) (f : HolderInterval γ a b) :
    (c • f).seminorm = |c| * f.seminorm := by
  have hsmul : ((c • f : HolderInterval γ a b) : Set.Icc a b → ℝ) =
      c • (f : Set.Icc a b → ℝ) := funext (smul_apply f c)
  rw [seminorm_def, seminorm_def, hsmul, f.memHolder.nnHolderNorm_smul c]; simp [NNReal.coe_mul]

/-- The uniform supremum norm `‖f‖_∞ = ⨆ t : Set.Icc a b, |f t|` on `HolderInterval γ a b`. -/
def supNorm (f : HolderInterval γ a b) : ℝ := ⨆ t : Set.Icc a b, |f t|
/-- Definitional formula for `HolderInterval.supNorm`. -/
theorem supNorm_def (f : HolderInterval γ a b) : f.supNorm = ⨆ t : Set.Icc a b, |f t| := rfl
/-- Identification of `supNorm` with the norm of the underlying bounded continuous function. -/
theorem supNorm_eq_norm_toBoundedContinuousFunction (f : HolderInterval γ a b) :
    f.supNorm = ‖f.toHolderSpace.toBoundedContinuousFunction‖ := by
  rw [supNorm_def, BoundedContinuousFunction.norm_eq_iSup_norm]; exact iSup_congr fun t ↦ by simp
/-- Nonnegativity of `HolderInterval.supNorm`. -/
theorem supNorm_nonneg (f : HolderInterval γ a b) : 0 ≤ f.supNorm := by
  rw [supNorm_eq_norm_toBoundedContinuousFunction]; exact norm_nonneg _
/-- Every pointwise value is bounded by `supNorm`. -/
theorem abs_apply_le_supNorm (f : HolderInterval γ a b) (t : Set.Icc a b) : |f t| ≤ f.supNorm := by
  rw [supNorm_eq_norm_toBoundedContinuousFunction]
  simpa using f.toHolderSpace.toBoundedContinuousFunction.norm_coe_le_norm t
/-- Least-upper-bound characterization of `supNorm`. -/
theorem supNorm_le (f : HolderInterval γ a b) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t : Set.Icc a b, |f t| ≤ M) : f.supNorm ≤ M := Real.iSup_le hM hM0
@[simp] theorem supNorm_zero : (0 : HolderInterval γ a b).supNorm = 0 := by
  rw [supNorm_eq_norm_toBoundedContinuousFunction, toHolderSpace_zero,
    TauCeti.HolderSpace.toBoundedContinuousFunction_zero, norm_zero]
@[simp] theorem supNorm_neg (f : HolderInterval γ a b) : (-f).supNorm = f.supNorm := by
  simp [supNorm_def]
@[simp] theorem supNorm_smul (c : ℝ) (f : HolderInterval γ a b) :
    (c • f).supNorm = |c| * f.supNorm := by
  rw [supNorm_eq_norm_toBoundedContinuousFunction, supNorm_eq_norm_toBoundedContinuousFunction,
    toHolderSpace_smul, TauCeti.HolderSpace.toBoundedContinuousFunction_smul, norm_smul,
    Real.norm_eq_abs]
/-- Triangle inequality for `HolderInterval.supNorm`. -/
theorem supNorm_add_le (f g : HolderInterval γ a b) :
    (f + g).supNorm ≤ f.supNorm + g.supNorm := by
  rw [supNorm_eq_norm_toBoundedContinuousFunction, supNorm_eq_norm_toBoundedContinuousFunction,
    supNorm_eq_norm_toBoundedContinuousFunction, toHolderSpace_add,
    TauCeti.HolderSpace.toBoundedContinuousFunction_add]
  exact norm_add_le _ _

/-- Anchored Hölder norm on `HolderInterval γ a b`: `|f a| + [f]_γ` when `a ≤ b` (and `0` on the
empty interval `b < a`). -/
instance instNorm : Norm (HolderInterval γ a b) where
  norm f := by
    classical
    exact (if h : a ≤ b then |f ⟨a, Set.left_mem_Icc.mpr h⟩| else 0) + f.seminorm
/-- Exact formula for the anchored norm on `HolderInterval γ a b` when `a ≤ b`. -/
theorem norm_def (hab : a ≤ b) (f : HolderInterval γ a b) :
    ‖f‖ = |f ⟨a, Set.left_mem_Icc.mpr hab⟩| + (nnHolderNorm γ (f : Set.Icc a b → ℝ) : ℝ) := by
  classical
  change (if h : a ≤ b then |f ⟨a, Set.left_mem_Icc.mpr h⟩| else 0) + f.seminorm = _
  simp only [hab, ↓reduceDIte, seminorm_def]
/-- Anchored norm decomposed as `|f a| + f.seminorm` when `a ≤ b`. -/
theorem norm_eq_abs_left_add_seminorm (hab : a ≤ b) (f : HolderInterval γ a b) :
    ‖f‖ = |f ⟨a, Set.left_mem_Icc.mpr hab⟩| + f.seminorm := norm_def hab f
/-- When `b < a`, the interval is empty and every element has norm `0`. -/
theorem norm_of_not_le (h : ¬ a ≤ b) (f : HolderInterval γ a b) : ‖f‖ = 0 := by
  classical
  have hem : IsEmpty (Set.Icc a b) := ⟨fun t ↦ h (t.2.1.trans t.2.2)⟩
  have hsem : nnHolderNorm γ (f : Set.Icc a b → ℝ) = 0 := by
    rw [← ENNReal.coe_inj, f.memHolder.coe_nnHolderNorm_eq_eHolderNorm,
      eHolderNorm_of_isEmpty, ENNReal.coe_zero]
  change (if h' : a ≤ b then |f ⟨a, Set.left_mem_Icc.mpr h'⟩| else 0) + f.seminorm = 0
  simp only [h, ↓reduceDIte, zero_add, seminorm_def, hsem, NNReal.coe_zero]
/-- Scalar homogeneity of the anchored norm on `HolderInterval γ a b`. -/
theorem norm_smul_eq (c : ℝ) (f : HolderInterval γ a b) : ‖c • f‖ = |c| * ‖f‖ := by
  by_cases hab : a ≤ b
  · rw [norm_eq_abs_left_add_seminorm hab, norm_eq_abs_left_add_seminorm hab, smul_apply, abs_mul,
      seminorm_smul, mul_add]
  · simp [norm_of_not_le hab]
/-- Normed additive commutative group structure on `HolderInterval γ a b`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HolderInterval γ a b) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ by
        by_cases hab : a ≤ b
        · rw [norm_eq_abs_left_add_seminorm hab]; exact add_nonneg (abs_nonneg _) f.seminorm_nonneg
        · rw [norm_of_not_le hab]
      norm_smul := norm_smul_eq
      norm_triangle := fun f g ↦ by
        by_cases hab : a ≤ b
        · rw [norm_eq_abs_left_add_seminorm hab, norm_eq_abs_left_add_seminorm hab,
            norm_eq_abs_left_add_seminorm hab, add_apply]
          linarith [abs_add_le (f ⟨a, Set.left_mem_Icc.mpr hab⟩)
            (g ⟨a, Set.left_mem_Icc.mpr hab⟩), seminorm_add_le f g]
        · simp [norm_of_not_le hab]
      norm_eq_zero_iff := fun f ↦ ⟨fun hf ↦ by
        by_cases hab : a ≤ b
        · rw [norm_eq_abs_left_add_seminorm hab] at hf
          have ha0 : |f ⟨a, Set.left_mem_Icc.mpr hab⟩| = 0 :=
            le_antisymm (by linarith [f.seminorm_nonneg]) (abs_nonneg _)
          have hsem0 : f.seminorm = 0 := le_antisymm
            (by linarith [abs_nonneg (f ⟨a, Set.left_mem_Icc.mpr hab⟩)]) f.seminorm_nonneg
          rw [seminorm_def, NNReal.coe_eq_zero, f.memHolder.nnHolderNorm_eq_zero] at hsem0
          ext t; rw [hsem0 t ⟨a, Set.left_mem_Icc.mpr hab⟩, abs_eq_zero.mp ha0, zero_apply]
        · ext t; exact (hab (t.2.1.trans t.2.2)).elim,
        by rintro rfl; by_cases hab : a ≤ b; · simp [norm_eq_abs_left_add_seminorm hab]
           · exact norm_of_not_le hab 0⟩ }
/-- Normed `ℝ`-vector space structure on `HolderInterval γ a b`. -/
instance instNormedSpace : NormedSpace ℝ (HolderInterval γ a b) :=
  { toModule := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_eq c f).le }
/-- The `γ`-Hölder seminorm is bounded by the anchored norm when `a ≤ b`. -/
theorem seminorm_le_norm (hab : a ≤ b) (f : HolderInterval γ a b) : f.seminorm ≤ ‖f‖ := by
  rw [norm_eq_abs_left_add_seminorm hab]; exact le_add_of_nonneg_left (abs_nonneg _)
/-- Supremum bound in terms of the anchored Hölder norm:
`‖f‖_∞ ≤ max 1 ((b - a) ^ γ) * ‖f‖`. -/
theorem supNorm_le_max_mul_norm (f : HolderInterval γ a b) :
    f.supNorm ≤ max 1 ((b - a) ^ (γ : ℝ)) * ‖f‖ := by
  by_cases hab : a ≤ b
  · refine f.supNorm_le (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg f))
      fun t ↦ ?_
    let ta : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
    have hdist : |f t - f ta| ≤ f.seminorm * |(t : ℝ) - a| ^ (γ : ℝ) := by
      simpa only [Real.dist_eq, Subtype.dist_eq, seminorm_def] using f.holderWith.dist_le t ta
    have hpow : |(t : ℝ) - a| ^ (γ : ℝ) ≤ (b - a) ^ (γ : ℝ) := by
      apply Real.rpow_le_rpow (abs_nonneg _) _ γ.coe_nonneg
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]; linarith [t.2.2]
    have htri : |f t| ≤ |f ta| + |f t - f ta| := by
      simpa only [add_sub_cancel] using abs_add_le (f ta) (f t - f ta)
    have h1 : (1 : ℝ) ≤ max 1 ((b - a) ^ (γ : ℝ)) := le_max_left _ _
    have h2 : (b - a) ^ (γ : ℝ) ≤ max 1 ((b - a) ^ (γ : ℝ)) := le_max_right _ _
    rw [norm_eq_abs_left_add_seminorm hab]
    nlinarith [f.seminorm_nonneg, abs_nonneg (f ta),
      mul_le_mul_of_nonneg_left hpow f.seminorm_nonneg]
  · have hem : IsEmpty (Set.Icc a b) := ⟨fun t ↦ hab (t.2.1.trans t.2.2)⟩
    have hf0 : f = 0 := ext fun t ↦ IsEmpty.elim hem t
    simp [hf0]
/-- On `[0, 1]`, the supremum norm is at most the anchored Hölder norm. -/
theorem supNorm_le_norm (f : HolderInterval γ 0 1) : f.supNorm ≤ ‖f‖ := by
  simpa using f.supNorm_le_max_mul_norm
/-- On `[0, 1]`, pointwise values are bounded by the anchored Hölder norm. -/
theorem abs_apply_le_norm (f : HolderInterval γ 0 1) (t : Set.Icc (0 : ℝ) 1) : |f t| ≤ ‖f‖ :=
  (f.abs_apply_le_supNorm t).trans f.supNorm_le_norm
@[simp] theorem norm_const (hab : a ≤ b) (c : ℝ) :
    ‖(const c : HolderInterval γ a b)‖ = |c| := by simp [norm_eq_abs_left_add_seminorm hab]
/-- The constant function `1` has anchored norm `1` when `a ≤ b`. -/
theorem norm_one (hab : a ≤ b) : ‖(1 : HolderInterval γ a b)‖ = 1 := by
  rw [← const_one, norm_const hab, abs_one]
end SeminormAndNorm

section EquivalenceAndCompleteness
variable {γ : ℝ≥0} {a b : ℝ}

/-- Continuous linear map forgetting the anchored norm in favor of `TauCeti.HolderSpace`. -/
def toHolderSpaceCLM : HolderInterval γ a b →L[ℝ] TauCeti.HolderSpace γ (Set.Icc a b) ℝ :=
  LinearMap.mkContinuous
    { toFun := toHolderSpace, map_add' := toHolderSpace_add,
      map_smul' := fun c f ↦ toHolderSpace_smul c f }
    (max 1 ((b - a) ^ (γ : ℝ)) + 1) fun f ↦ by
      by_cases hab : a ≤ b
      · rw [LinearMap.coe_mk, AddHom.coe_mk, TauCeti.HolderSpace.norm_def,
          TauCeti.HolderSpace.coe_toBoundedContinuousFunction,
          ← supNorm_eq_norm_toBoundedContinuousFunction, add_mul, one_mul]
        exact add_le_add f.supNorm_le_max_mul_norm (f.seminorm_le_norm hab)
      · have hem : IsEmpty (Set.Icc a b) := ⟨fun t ↦ hab (t.2.1.trans t.2.2)⟩
        have hf0 : f = 0 := ext fun t ↦ IsEmpty.elim hem t
        simp [hf0]
@[simp] theorem toHolderSpaceCLM_apply (f : HolderInterval γ a b) :
    toHolderSpaceCLM f = f.toHolderSpace := rfl
/-- Continuous linear map wrapping `TauCeti.HolderSpace` into `HolderInterval`. -/
def ofHolderSpaceCLM : TauCeti.HolderSpace γ (Set.Icc a b) ℝ →L[ℝ] HolderInterval γ a b :=
  LinearMap.mkContinuous
    { toFun := HolderInterval.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hab : a ≤ b
      · rw [norm_def hab, TauCeti.HolderSpace.norm_def,
          TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
        have heq : ((⟨g⟩ : HolderInterval γ a b) : Set.Icc a b → ℝ) = g := funext (mk_apply g)
        rw [heq]; gcongr
        simpa using g.toBoundedContinuousFunction.norm_coe_le_norm ⟨a, Set.left_mem_Icc.mpr hab⟩
      · rw [norm_of_not_le hab]; exact norm_nonneg g
@[simp] theorem ofHolderSpaceCLM_apply (g : TauCeti.HolderSpace γ (Set.Icc a b) ℝ) :
    ofHolderSpaceCLM g = ⟨g⟩ := rfl
/-- Continuous linear equivalence between `HolderInterval γ a b` and
`TauCeti.HolderSpace γ (Set.Icc a b) ℝ`. -/
def equivHolderSpace : HolderInterval γ a b ≃L[ℝ] TauCeti.HolderSpace γ (Set.Icc a b) ℝ :=
  ContinuousLinearEquiv.equivOfInverse toHolderSpaceCLM ofHolderSpaceCLM
    (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem equivHolderSpace_apply (f : HolderInterval γ a b) :
    equivHolderSpace f = f.toHolderSpace := rfl
@[simp] theorem equivHolderSpace_symm_apply (g : TauCeti.HolderSpace γ (Set.Icc a b) ℝ) :
    equivHolderSpace.symm g = ⟨g⟩ := rfl
/-- `HolderInterval γ a b` is a Banach space, transferred via `equivHolderSpace`. -/
instance instCompleteSpace : CompleteSpace (HolderInterval γ a b) :=
  let e : HolderInterval γ a b ≃ᵤ TauCeti.HolderSpace γ (Set.Icc a b) ℝ :=
    { toEquiv := equivHolderSpace.toLinearEquiv.toEquiv
      uniformContinuous_toFun := equivHolderSpace.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := equivHolderSpace.symm.toContinuousLinearMap.uniformContinuous }
  e.completeSpace_iff.mpr inferInstance
/-- Pointwise multiplication on `HolderInterval γ a b` is continuous. -/
instance instContinuousMul : ContinuousMul (HolderInterval γ a b) where
  continuous_mul := by
    have h : (fun p : HolderInterval γ a b × HolderInterval γ a b ↦ p.1 * p.2) =
        fun p ↦ equivHolderSpace.symm (equivHolderSpace p.1 * equivHolderSpace p.2) := by
      ext p t; simp
    rw [h]
    exact equivHolderSpace.symm.continuous.comp
      ((equivHolderSpace.continuous.comp continuous_fst).mul
        (equivHolderSpace.continuous.comp continuous_snd))
/-- Point evaluation at `t ∈ [a, b]` as a continuous linear functional on `HolderInterval γ a b`. -/
def evalCLM (t : Set.Icc a b) : HolderInterval γ a b →L[ℝ] ℝ :=
  (TauCeti.HolderSpace.evalCLM t).comp toHolderSpaceCLM
/-- Definitional formula for `HolderInterval.evalCLM`. -/
theorem evalCLM_def (t : Set.Icc a b) :
    evalCLM (γ := γ) t = (TauCeti.HolderSpace.evalCLM t).comp toHolderSpaceCLM := rfl
@[simp, grind =] theorem evalCLM_apply (t : Set.Icc a b) (f : HolderInterval γ a b) :
    evalCLM t f = f t := by simp [evalCLM_def]
/-- Operator norm bound for point evaluation on `HolderInterval γ a b`. -/
theorem norm_evalCLM_le (t : Set.Icc a b) :
    ‖evalCLM (γ := γ) t‖ ≤ max 1 ((b - a) ^ (γ : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun f ↦ by
    simpa only [evalCLM_apply, Real.norm_eq_abs] using
      (f.abs_apply_le_supNorm t).trans f.supNorm_le_max_mul_norm
/-- Constant-function embedding `ℝ →L[ℝ] HolderInterval γ a b`. -/
def constL : ℝ →L[ℝ] HolderInterval γ a b := ofHolderSpaceCLM.comp TauCeti.HolderSpace.constL
@[simp, grind =] theorem constL_apply (c : ℝ) :
    constL (γ := γ) (a := a) (b := b) c = const c := by ext t; simp [constL]
/-- Continuous inclusion of `HolderInterval γ a b` into `C(Set.Icc a b, ℝ)`. -/
def toContinuousMap (f : HolderInterval γ a b) : C(Set.Icc a b, ℝ) := ⟨f, f.continuous⟩
@[simp, grind =] theorem toContinuousMap_apply (f : HolderInterval γ a b) (t : Set.Icc a b) :
    f.toContinuousMap t = f t := rfl
/-- The inclusion into `C(Set.Icc a b, ℝ)` is injective. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : HolderInterval γ a b → C(Set.Icc a b, ℝ)) :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t
end EquivalenceAndCompleteness

end HolderInterval

/-- Bridges Mathlib's `nnHolderNorm` on `HolderInterval γ a b` to the difference-quotient supremum
`⨆ (t s) (_ : t ≠ s), |f t - f s| / |t - s| ^ γ` via `eHolderNorm_eq_iSup_dist`. -/
theorem holderInterval_iSup_seminorm_eq {γ : ℝ≥0} {a b : ℝ} (f : HolderInterval γ a b) :
    (nnHolderNorm γ (f : Set.Icc a b → ℝ) : ℝ) =
      ⨆ (t : Set.Icc a b) (s : Set.Icc a b) (_ : t ≠ s),
        |f t - f s| / |(t : ℝ) - s| ^ (γ : ℝ) := by
  have hle : ∀ t s : Set.Icc a b, t ≠ s →
      |f t - f s| / |(t : ℝ) - s| ^ (γ : ℝ) ≤ (nnHolderNorm γ (f : Set.Icc a b → ℝ) : ℝ) := by
    intro t s hne
    have hd : 0 < |(t : ℝ) - s| ^ (γ : ℝ) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))) _
    rw [div_le_iff₀ hd]; simpa only [Real.dist_eq, Subtype.dist_eq] using f.holderWith.dist_le t s
  have hsem0 : (0 : ℝ) ≤ nnHolderNorm γ (f : Set.Icc a b → ℝ) := NNReal.coe_nonneg _
  refine le_antisymm ?_ (Real.iSup_le (fun t ↦ Real.iSup_le (fun s ↦
    Real.iSup_le (fun hne ↦ hle t s hne) hsem0) hsem0) hsem0)
  have hBi : ∀ t s : Set.Icc a b,
      BddAbove (Set.range fun _ : t ≠ s ↦ |f t - f s| / |(t : ℝ) - s| ^ (γ : ℝ)) := fun t s ↦
    ⟨nnHolderNorm γ (f : Set.Icc a b → ℝ), by rintro _ ⟨hne, rfl⟩; exact hle t s hne⟩
  have hBm : ∀ t : Set.Icc a b, BddAbove (Set.range fun s : Set.Icc a b ↦
      ⨆ (_ : t ≠ s), |f t - f s| / |(t : ℝ) - s| ^ (γ : ℝ)) := fun t ↦
    ⟨nnHolderNorm γ (f : Set.Icc a b → ℝ), by
      rintro _ ⟨s, rfl⟩; exact Real.iSup_le (fun hne ↦ hle t s hne) hsem0⟩
  have hBo : BddAbove (Set.range fun t : Set.Icc a b ↦
      ⨆ (s : Set.Icc a b) (_ : t ≠ s), |f t - f s| / |(t : ℝ) - s| ^ (γ : ℝ)) :=
    ⟨nnHolderNorm γ (f : Set.Icc a b → ℝ), by
      rintro _ ⟨t, rfl⟩
      exact Real.iSup_le (fun s ↦ Real.iSup_le (fun hne ↦ hle t s hne) hsem0) hsem0⟩
  set S : ℝ := ⨆ (t : Set.Icc a b) (s : Set.Icc a b) (_ : t ≠ s),
    |f t - f s| / |(t : ℝ) - s| ^ (γ : ℝ)
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun t ↦ Real.iSup_nonneg fun s ↦
    Real.iSup_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have he : eHolderNorm γ (f : Set.Icc a b → ℝ) ≤ ENNReal.ofReal S := by
    rw [eHolderNorm_eq_iSup_dist]
    refine iSup_le fun t ↦ iSup_le fun s ↦ iSup_le fun hne ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [Real.dist_eq, Subtype.dist_eq]
    exact (le_ciSup (hBi t s) hne).trans ((le_ciSup (hBm t) s).trans (le_ciSup hBo t))
  rw [← f.memHolder.coe_nnHolderNorm_eq_eHolderNorm, ← ENNReal.ofReal_coe_nnreal] at he
  exact (ENNReal.ofReal_le_ofReal_iff hS0).mp he

/-! ### 2. Closed Boundary Subspaces and Subsets -/

section Subspaces

/-- The closed subspace `H_0^γ[a, b]` of `γ`-Hölder functions vanishing at `a` and `b`. -/
def vanishingSubspace (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) :
    Submodule ℝ (HolderInterval γ a b) where
  carrier := {f | f ⟨a, Set.left_mem_Icc.mpr hab⟩ = 0 ∧ f ⟨b, Set.right_mem_Icc.mpr hab⟩ = 0}
  zero_mem' := by simp
  add_mem' hf hg := by simp [hf.1, hf.2, hg.1, hg.2]
  smul_mem' c f hf := by simp [hf.1, hf.2]
@[simp, grind =] theorem mem_vanishingSubspace_iff {γ : ℝ≥0} {a b : ℝ} {hab : a ≤ b}
    {f : HolderInterval γ a b} :
    f ∈ vanishingSubspace γ a b hab ↔
      f ⟨a, Set.left_mem_Icc.mpr hab⟩ = 0 ∧ f ⟨b, Set.right_mem_Icc.mpr hab⟩ = 0 := Iff.rfl
/-- `vanishingSubspace γ a b hab` is closed in `HolderInterval γ a b`. -/
theorem isClosed_vanishingSubspace (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) :
    IsClosed (vanishingSubspace γ a b hab : Set (HolderInterval γ a b)) := by
  have h : (vanishingSubspace γ a b hab : Set (HolderInterval γ a b)) =
      (HolderInterval.evalCLM ⟨a, Set.left_mem_Icc.mpr hab⟩ ⁻¹' {0}) ∩
        (HolderInterval.evalCLM ⟨b, Set.right_mem_Icc.mpr hab⟩ ⁻¹' {0}) := by ext f; simp
  rw [h]
  exact (isClosed_singleton.preimage (ContinuousLinearMap.continuous _)).inter
    (isClosed_singleton.preimage (ContinuousLinearMap.continuous _))
/-- `vanishingSubspace γ a b hab` is a complete normed space. -/
instance instCompleteSpace_vanishingSubspace (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) :
    CompleteSpace (vanishingSubspace γ a b hab) :=
  (isClosed_vanishingSubspace γ a b hab).completeSpace_coe
/-- On `vanishingSubspace γ a b hab`, the norm equals the `γ`-Hölder seminorm since `f(a) = 0`. -/
theorem norm_coe_eq_seminorm {γ : ℝ≥0} {a b : ℝ} {hab : a ≤ b}
    (f : vanishingSubspace γ a b hab) :
    ‖(f : HolderInterval γ a b)‖ = (f : HolderInterval γ a b).seminorm := by
  rw [HolderInterval.norm_eq_abs_left_add_seminorm hab, f.2.1, abs_zero, zero_add]

/-- The closed complete subset `D_γ^{0,1}[a, b]` of `γ`-Hölder functions satisfying `f(a) = 0`
and `f(b) = 1`. -/
def boundarySet (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) : Set (HolderInterval γ a b) :=
  {f | f ⟨a, Set.left_mem_Icc.mpr hab⟩ = 0 ∧ f ⟨b, Set.right_mem_Icc.mpr hab⟩ = 1}
@[simp, grind =] theorem mem_boundarySet_iff {γ : ℝ≥0} {a b : ℝ} {hab : a ≤ b}
    {f : HolderInterval γ a b} :
    f ∈ boundarySet γ a b hab ↔
      f ⟨a, Set.left_mem_Icc.mpr hab⟩ = 0 ∧ f ⟨b, Set.right_mem_Icc.mpr hab⟩ = 1 := Iff.rfl
/-- `boundarySet γ a b hab` is closed in `HolderInterval γ a b`. -/
theorem isClosed_boundarySet (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) :
    IsClosed (boundarySet γ a b hab) := by
  have h : boundarySet γ a b hab =
      (HolderInterval.evalCLM ⟨a, Set.left_mem_Icc.mpr hab⟩ ⁻¹' {0}) ∩
        (HolderInterval.evalCLM ⟨b, Set.right_mem_Icc.mpr hab⟩ ⁻¹' {1}) := by ext f; simp
  rw [h]
  exact (isClosed_singleton.preimage (ContinuousLinearMap.continuous _)).inter
    (isClosed_singleton.preimage (ContinuousLinearMap.continuous _))
/-- `boundarySet γ a b hab` is complete as a subset of `HolderInterval γ a b`. -/
theorem isComplete_boundarySet (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) :
    IsComplete (boundarySet γ a b hab) := (isClosed_boundarySet γ a b hab).isComplete
/-- `boundarySet γ a b hab` is a complete metric space with the subtype metric. -/
instance instCompleteSpace_boundarySet (γ : ℝ≥0) (a b : ℝ) (hab : a ≤ b) :
    CompleteSpace (boundarySet γ a b hab) := (isClosed_boundarySet γ a b hab).completeSpace_coe
/-- Every element of `boundarySet γ a b hab` has norm equal to its `γ`-Hölder seminorm. -/
theorem norm_eq_seminorm_of_mem_boundarySet {γ : ℝ≥0} {a b : ℝ} {hab : a ≤ b}
    {f : HolderInterval γ a b} (hf : f ∈ boundarySet γ a b hab) : ‖f‖ = f.seminorm := by
  rw [HolderInterval.norm_eq_abs_left_add_seminorm hab, hf.1, abs_zero, zero_add]

end Subspaces

/-! ### 3. Section 2 Estimates, Inclusion, Product, Identity, and Composition -/

namespace HolderInterval

section ExponentInclusion
variable {γ β : ℝ≥0} {a b : ℝ}

/-- Rescaled `γ`-Hölder constant on `[a, b]` for an element of `HolderInterval β a b` (`γ ≤ β`). -/
theorem holderWith_ofExponentLe (hγβ : γ ≤ β) (f : HolderInterval β a b) :
    HolderWith (nnHolderNorm β (f : Set.Icc a b → ℝ) *
      (Real.toNNReal (b - a)) ^ ((β : ℝ) - γ)) γ (f : Set.Icc a b → ℝ) := by
  by_cases hab : a ≤ b
  · refine f.holderWith.of_le (fun t s ↦ ?_) hγβ
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    exact abs_sub_le_of_le_of_le t.2.1 t.2.2 s.2.1 s.2.2
  · have hem : IsEmpty (Set.Icc a b) := ⟨fun t ↦ hab (t.2.1.trans t.2.2)⟩
    exact HolderWith.of_isEmpty

/-- Bounded linear inclusion `H^β[a, b] →L[ℝ] H^γ[a, b]` for `γ ≤ β`. -/
def ofExponentLe (hγβ : γ ≤ β) : HolderInterval β a b →L[ℝ] HolderInterval γ a b :=
  LinearMap.mkContinuous
    { toFun f := ofContinuousMemHolder f f.continuous (f.holderWith_ofExponentLe hγβ).memHolder
      map_add' f g := ext fun t ↦ by simp
      map_smul' c f := ext fun t ↦ by simp }
    (max 1 ((b - a) ^ ((β : ℝ) - γ))) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hab : a ≤ b
      · have heq : (ofContinuousMemHolder (f : Set.Icc a b → ℝ) f.continuous
            (f.holderWith_ofExponentLe hγβ).memHolder : Set.Icc a b → ℝ) = f :=
          funext (ofContinuousMemHolder_apply _ _ _)
        have hsem : (ofContinuousMemHolder (f : Set.Icc a b → ℝ) f.continuous
            (f.holderWith_ofExponentLe hγβ).memHolder).seminorm ≤
            f.seminorm * (b - a) ^ ((β : ℝ) - γ) := by
          have h' : (nnHolderNorm γ (f : Set.Icc a b → ℝ) : ℝ) ≤
              nnHolderNorm β (f : Set.Icc a b → ℝ) *
                (Real.toNNReal (b - a) : ℝ) ^ ((β : ℝ) - γ) := by
            exact_mod_cast (f.holderWith_ofExponentLe hγβ).nnholderNorm_le
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] at h'
          rw [seminorm_def, heq]; simpa only [seminorm_def] using h'
        have h1 : (1 : ℝ) ≤ max 1 ((b - a) ^ ((β : ℝ) - γ)) := le_max_left _ _
        have h2 : (b - a) ^ ((β : ℝ) - γ) ≤ max 1 ((b - a) ^ ((β : ℝ) - γ)) := le_max_right _ _
        rw [norm_eq_abs_left_add_seminorm hab, norm_eq_abs_left_add_seminorm hab,
          ofContinuousMemHolder_apply]
        nlinarith [abs_nonneg (f ⟨a, Set.left_mem_Icc.mpr hab⟩), f.seminorm_nonneg]
      · simp [norm_of_not_le hab]
@[simp, grind =] theorem ofExponentLe_apply (hγβ : γ ≤ β) (f : HolderInterval β a b)
    (t : Set.Icc a b) : ofExponentLe hγβ f t = f t :=
  ofContinuousMemHolder_apply (f : Set.Icc a b → ℝ) f.continuous
    (f.holderWith_ofExponentLe hγβ).memHolder t
/-- Norm estimate for the exponent inclusion `H^β[a, b] ↪ H^γ[a, b]`:
`‖ofExponentLe hγβ f‖ ≤ max 1 ((b - a) ^ (β - γ)) * ‖f‖`. -/
theorem norm_ofExponentLe_le (hγβ : γ ≤ β) (f : HolderInterval β a b) :
    ‖ofExponentLe hγβ f‖ ≤ max 1 ((b - a) ^ ((β : ℝ) - γ)) * ‖f‖ := by
  refine (ofExponentLe (a := a) (b := b) hγβ).le_opNorm f |>.trans ?_
  gcongr; exact LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _
/-- Operator norm bound for `ofExponentLe`. -/
theorem opNorm_ofExponentLe_le (hγβ : γ ≤ β) :
    ‖ofExponentLe (a := a) (b := b) hγβ‖ ≤ max 1 ((b - a) ^ ((β : ℝ) - γ)) :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _
/-- The exponent inclusion `H^β[a, b] →L[ℝ] H^γ[a, b]` is injective. -/
theorem ofExponentLe_injective (hγβ : γ ≤ β) :
    Function.Injective (ofExponentLe (a := a) (b := b) hγβ) := fun _ _ h ↦
  ext fun t ↦ by simpa using DFunLike.congr_fun h t
end ExponentInclusion

section ProductEstimate
variable {γ : ℝ≥0} {a b : ℝ}

/-- Seminorm product estimate: `[f * g]_γ ≤ ‖f‖_∞ * [g]_γ + ‖g‖_∞ * [f]_γ`. -/
theorem seminorm_mul_le (f g : HolderInterval γ a b) :
    (f * g).seminorm ≤ f.supNorm * g.seminorm + g.supNorm * f.seminorm := by
  let Mf := Real.toNNReal f.supNorm; let Mg := Real.toNNReal g.supNorm
  have hM : HolderWith (Mf * nnHolderNorm γ (g : Set.Icc a b → ℝ) +
      Mg * nnHolderNorm γ (f : Set.Icc a b → ℝ)) γ (fun t : Set.Icc a b ↦ f t * g t) := by
    intro t s
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hsplit : f t * g t - f s * g s = f t * (g t - g s) + g s * (f t - f s) := by ring
    have hdg : |g t - g s| ≤ g.seminorm * |(t : ℝ) - s| ^ (γ : ℝ) := by
      simpa only [Real.dist_eq, Subtype.dist_eq, seminorm_def] using g.holderWith.dist_le t s
    have hdf : |f t - f s| ≤ f.seminorm * |(t : ℝ) - s| ^ (γ : ℝ) := by
      simpa only [Real.dist_eq, Subtype.dist_eq, seminorm_def] using f.holderWith.dist_le t s
    calc |f t * g t - f s * g s| ≤ |f t| * |g t - g s| + |g s| * |f t - f s| := by
          rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ f.supNorm * (g.seminorm * |(t : ℝ) - s| ^ (γ : ℝ)) +
            g.supNorm * (f.seminorm * |(t : ℝ) - s| ^ (γ : ℝ)) :=
          add_le_add (mul_le_mul (f.abs_apply_le_supNorm t) hdg (abs_nonneg _) f.supNorm_nonneg)
            (mul_le_mul (g.abs_apply_le_supNorm s) hdf (abs_nonneg _) g.supNorm_nonneg)
      _ = _ := by
          dsimp only [Mf, Mg]
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
            Real.coe_toNNReal _ f.supNorm_nonneg, Real.coe_toNNReal _ g.supNorm_nonneg]
          simp only [seminorm_def]; ring
  have heq : ((f * g : HolderInterval γ a b) : Set.Icc a b → ℝ) = fun t ↦ f t * g t :=
    funext (mul_apply f g)
  rw [← heq] at hM
  have hle : ((f * g).seminorm : ℝ) ≤
      (Mf : ℝ) * (nnHolderNorm γ (g : Set.Icc a b → ℝ) : ℝ) +
        (Mg : ℝ) * (nnHolderNorm γ (f : Set.Icc a b → ℝ) : ℝ) := by
    exact_mod_cast hM.nnholderNorm_le
  dsimp only [Mf, Mg] at hle
  rw [Real.coe_toNNReal _ f.supNorm_nonneg, Real.coe_toNNReal _ g.supNorm_nonneg] at hle
  simpa only [seminorm_def] using hle

/-- Anchored product estimate in `HolderInterval γ a b`:
`‖f * g‖ ≤ |f a * g a| + ‖f‖_∞ * (‖g‖ - |g a|) + ‖g‖_∞ * (‖f‖ - |f a|)`. -/
theorem norm_mul_le_anchored (hab : a ≤ b) (f g : HolderInterval γ a b) :
    ‖f * g‖ ≤ |f ⟨a, Set.left_mem_Icc.mpr hab⟩ * g ⟨a, Set.left_mem_Icc.mpr hab⟩| +
      f.supNorm * (‖g‖ - |g ⟨a, Set.left_mem_Icc.mpr hab⟩|) +
      g.supNorm * (‖f‖ - |f ⟨a, Set.left_mem_Icc.mpr hab⟩|) := by
  have hgsem : ‖g‖ - |g ⟨a, Set.left_mem_Icc.mpr hab⟩| = g.seminorm := by
    rw [norm_eq_abs_left_add_seminorm hab, add_sub_cancel_left]
  have hfsem : ‖f‖ - |f ⟨a, Set.left_mem_Icc.mpr hab⟩| = f.seminorm := by
    rw [norm_eq_abs_left_add_seminorm hab, add_sub_cancel_left]
  rw [hgsem, hfsem, norm_eq_abs_left_add_seminorm hab, mul_apply]
  linarith [seminorm_mul_le f g]
end ProductEstimate

end HolderInterval

section UnitIntervalOperators

/-- The identity mapping `t ↦ t` on `[0, 1]` as an element of `HolderInterval γ 0 1` for
`0 < γ ≤ 1`. -/
def idInterval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : HolderInterval γ 0 1 :=
  HolderInterval.ofHolderWith hγ0 (K := 1) (f := fun t : Set.Icc (0 : ℝ) 1 ↦ (t : ℝ))
    fun t s ↦ by
      rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Subtype.dist_eq, Real.dist_eq]
      have hts : |(t : ℝ) - s| ≤ 1 := by linarith [abs_sub_le_of_le_of_le t.2.1 t.2.2 s.2.1 s.2.2]
      have hpow : |(t : ℝ) - s| ≤ |(t : ℝ) - s| ^ (γ : ℝ) := by
        rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - s)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (NNReal.coe_pos.mpr hγ0).ne']
        · simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpos hts (by exact_mod_cast hγ1 : (γ : ℝ) ≤ 1)
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γ.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hpow
@[simp, grind =] theorem idInterval_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : idInterval γ hγ0 hγ1 t = t :=
  HolderInterval.ofHolderWith_apply hγ0 _ t
/-- The identity mapping on `[0, 1]` lies in `boundarySet γ 0 1 zero_le_one`. -/
theorem idInterval_mem_boundarySet (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    idInterval γ hγ0 hγ1 ∈ boundarySet γ 0 1 zero_le_one := by simp [mem_boundarySet_iff]
/-- The identity mapping on `[0, 1]` has `γ`-Hölder seminorm equal to `1`. -/
@[simp] theorem seminorm_idInterval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (idInterval γ hγ0 hγ1).seminorm = 1 := by
  refine le_antisymm ?_ ?_
  · rw [idInterval]; exact_mod_cast HolderInterval.seminorm_ofHolderWith_le hγ0 _
  · have hd := (idInterval γ hγ0 hγ1).holderWith.dist_le
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have h10 : dist (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1 := by simp [Subtype.dist_eq]
    rw [h10, Real.one_rpow, mul_one, idInterval_apply, idInterval_apply] at hd
    simpa [HolderInterval.seminorm_def] using hd
/-- The identity mapping on `[0, 1]` has anchored `γ`-Hölder norm equal to `1`. -/
@[simp] theorem norm_idInterval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ‖idInterval γ hγ0 hγ1‖ = 1 := by
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, idInterval_apply]; simp

/-- Hölder continuity bound for composition `t ↦ f (φ t)` with `φ ∈ H^1[0, 1]`. -/
theorem holderWith_comp {γ : ℝ≥0} (φ : HolderInterval 1 0 1)
    (hφ : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1) (f : HolderInterval γ 0 1) :
    HolderWith (nnHolderNorm γ (f : Set.Icc (0 : ℝ) 1 → ℝ) *
      Real.toNNReal ((nnHolderNorm 1 (φ : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ^ (γ : ℝ))) γ
      (fun t ↦ f ⟨φ t, hφ t⟩) := by
  intro t s
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf : |f ⟨φ t, hφ t⟩ - f ⟨φ s, hφ s⟩| ≤ f.seminorm * |φ t - φ s| ^ (γ : ℝ) := by
    simpa only [Real.dist_eq, Subtype.dist_eq, HolderInterval.seminorm_def] using
      f.holderWith.dist_le ⟨φ t, hφ t⟩ ⟨φ s, hφ s⟩
  have hphi : |φ t - φ s| ≤ φ.seminorm * dist t s := by
    simpa only [Real.dist_eq, NNReal.coe_one, Real.rpow_one, HolderInterval.seminorm_def] using
      φ.holderWith.dist_le t s
  have hpow : |φ t - φ s| ^ (γ : ℝ) ≤ (φ.seminorm * dist t s) ^ (γ : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) hphi γ.coe_nonneg
  rw [Real.mul_rpow φ.seminorm_nonneg dist_nonneg] at hpow
  calc dist (f ⟨φ t, hφ t⟩) (f ⟨φ s, hφ s⟩) = |f ⟨φ t, hφ t⟩ - f ⟨φ s, hφ s⟩| := Real.dist_eq _ _
    _ ≤ f.seminorm * |φ t - φ s| ^ (γ : ℝ) := hf
    _ ≤ f.seminorm * (φ.seminorm ^ (γ : ℝ) * dist t s ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow f.seminorm_nonneg
    _ = _ := by
        push_cast [HolderInterval.seminorm_def]
        rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]; ring
/-- Seminorm bound `[g]_γ ≤ [f]_γ * [φ]_1 ^ γ` when `g t = f (φ t)`. -/
theorem seminorm_comp_le {γ : ℝ≥0} (φ : HolderInterval 1 0 1)
    (hφ : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1) (f : HolderInterval γ 0 1)
    (g : HolderInterval γ 0 1) (hg : ∀ t, g t = f ⟨φ t, hφ t⟩) :
    g.seminorm ≤ f.seminorm * φ.seminorm ^ (γ : ℝ) := by
  have heq : (g : Set.Icc (0 : ℝ) 1 → ℝ) = fun t ↦ f ⟨φ t, hφ t⟩ := funext hg
  have hw := holderWith_comp φ hφ f
  rw [← heq] at hw
  have hle : (g.seminorm : ℝ) ≤ (nnHolderNorm γ (f : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
      (Real.toNNReal ((nnHolderNorm 1 (φ : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ^ (γ : ℝ)) : ℝ) := by
    exact_mod_cast hw.nnholderNorm_le
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)] at hle
  simpa only [HolderInterval.seminorm_def] using hle

/-- Composition operator `C_φ(f)(t) = f(φ(t))` as a continuous linear map
`HolderInterval γ 0 1 →L[ℝ] HolderInterval γ 0 1` for `φ ∈ H^1[0, 1]` mapping `[0, 1]` into
`[0, 1]`. -/
def compOp {γ : ℝ≥0} (φ : HolderInterval 1 0 1) (hφ : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1) :
    HolderInterval γ 0 1 →L[ℝ] HolderInterval γ 0 1 :=
  LinearMap.mkContinuous
    { toFun f := HolderInterval.ofContinuousMemHolder (fun t ↦ f ⟨φ t, hφ t⟩)
        (f.continuous.comp (φ.continuous.subtype_mk hφ)) (holderWith_comp φ hφ f).memHolder
      map_add' f g := HolderInterval.ext fun t ↦ by simp
      map_smul' c f := HolderInterval.ext fun t ↦ by simp }
    (1 + φ.seminorm ^ (γ : ℝ)) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one,
        HolderInterval.ofContinuousMemHolder_apply]
      have hval : |f ⟨φ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hφ _⟩| ≤ ‖f‖ :=
        f.abs_apply_le_norm _
      have hsem := seminorm_comp_le φ hφ f
        (HolderInterval.ofContinuousMemHolder (fun t ↦ f ⟨φ t, hφ t⟩)
          (f.continuous.comp (φ.continuous.subtype_mk hφ)) (holderWith_comp φ hφ f).memHolder)
        (HolderInterval.ofContinuousMemHolder_apply _ _ _)
      have hsemf : f.seminorm ≤ ‖f‖ := f.seminorm_le_norm zero_le_one
      have hpow0 : 0 ≤ φ.seminorm ^ (γ : ℝ) := Real.rpow_nonneg φ.seminorm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hsemf hpow0]
@[simp, grind =] theorem compOp_apply {γ : ℝ≥0} (φ : HolderInterval 1 0 1)
    (hφ : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1) (f : HolderInterval γ 0 1) (t : Set.Icc (0 : ℝ) 1) :
    compOp φ hφ f t = f ⟨φ t, hφ t⟩ :=
  HolderInterval.ofContinuousMemHolder_apply (fun t ↦ f ⟨φ t, hφ t⟩)
    (f.continuous.comp (φ.continuous.subtype_mk hφ)) (holderWith_comp φ hφ f).memHolder t
/-- Norm estimate for the composition operator:
`‖C_φ f‖_γ ≤ |f(φ(0))| + (‖f‖_γ - |f(0)|) * (‖φ‖_1 - |φ(0)|) ^ γ`. -/
theorem norm_compOp_le {γ : ℝ≥0} (φ : HolderInterval 1 0 1) (hφ : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1)
    (f : HolderInterval γ 0 1) :
    ‖compOp φ hφ f‖ ≤
      |f ⟨φ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩,
        hφ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩| +
        (‖f‖ - |f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩|) *
          (‖φ‖ - |φ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩|) ^ (γ : ℝ) := by
  have hsemf : ‖f‖ - |f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| = f.seminorm := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, add_sub_cancel_left]
  have hsemφ : ‖φ‖ - |φ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| = φ.seminorm := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, add_sub_cancel_left]
  rw [hsemf, hsemφ, HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, compOp_apply]
  exact add_le_add_right (seminorm_comp_le φ hφ f (compOp φ hφ f) (compOp_apply φ hφ f)) _
/-- Pointwise bound for `compOp φ hφ f` when `f(0) = 0`:
`|C_φ f(t)| ≤ ‖f‖_γ * ‖φ‖_1 ^ γ` for all `t ∈ [0, 1]`. -/
theorem abs_compOp_le_of_map_zero {γ : ℝ≥0} (φ : HolderInterval 1 0 1)
    (hφ : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1) (f : HolderInterval γ 0 1)
    (hf0 : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) (t : Set.Icc (0 : ℝ) 1) :
    |compOp φ hφ f t| ≤ ‖f‖ * ‖φ‖ ^ (γ : ℝ) := by
  rw [compOp_apply]
  have hd : |f ⟨φ t, hφ t⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩| ≤
      f.seminorm * |φ t - 0| ^ (γ : ℝ) := by
    simpa only [Real.dist_eq, Subtype.dist_eq, HolderInterval.seminorm_def] using
      f.holderWith.dist_le ⟨φ t, hφ t⟩ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  rw [hf0, sub_zero, sub_zero] at hd
  have hfn : f.seminorm = ‖f‖ := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, hf0, abs_zero, zero_add]
  have hpow : |φ t| ^ (γ : ℝ) ≤ ‖φ‖ ^ (γ : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) (φ.abs_apply_le_norm t) γ.coe_nonneg
  rw [hfn] at hd; exact hd.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg f))

/-- Affine function `t ↦ m * t + c` on `[0, 1]` as an element of `HolderInterval 1 0 1`. -/
def affineInterval (m c : ℝ) : HolderInterval 1 0 1 :=
  HolderInterval.ofHolderWith one_pos (K := ‖m‖₊)
    (f := fun t : Set.Icc (0 : ℝ) 1 ↦ m * t + c) fun t s ↦ by
      rw [edist_dist, edist_dist, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_one,
        ENNReal.rpow_one]
      simp only [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (m * t + c) - (m * s + c) = m * ((t : ℝ) - s) by ring, abs_mul]
@[simp, grind =] theorem affineInterval_apply (m c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    affineInterval m c t = m * t + c := HolderInterval.ofHolderWith_apply one_pos _ t
/-- Exact norm of the affine function `t ↦ m * t + c` in `HolderInterval 1 0 1`: `|c| + |m|`. -/
@[simp] theorem norm_affineInterval (m c : ℝ) : ‖affineInterval m c‖ = |c| + |m| := by
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, affineInterval_apply]
  have hc : |m * ((⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) : ℝ) + c| =
      |c| := by simp
  have hsem : (affineInterval m c).seminorm = |m| := by
    refine le_antisymm ?_ ?_
    · rw [affineInterval]
      exact (HolderInterval.seminorm_ofHolderWith_le (γ := 1) _ _).trans_eq (by simp)
    · have hd := (affineInterval m c).holderWith.dist_le
        ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      have h10 : dist (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1 := by simp [Subtype.dist_eq]
      rw [h10, NNReal.coe_one, Real.rpow_one, mul_one, affineInterval_apply,
        affineInterval_apply] at hd
      simpa [HolderInterval.seminorm_def] using hd
  rw [hc, hsem]
/-- For `0 ≤ α ≤ 1`, the affine map `t ↦ α * t + (1 - α)` maps `[0, 1]` into `[0, 1]`. -/
theorem affineInterval_right_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : affineInterval α (1 - α) t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [affineInterval_apply]; constructor <;> nlinarith [t.2.1, t.2.2]
/-- For `0 ≤ α ≤ 1`, `‖t ↦ α * t + (1 - α)‖_1 = 1` in `HolderInterval 1 0 1`. -/
theorem norm_affineInterval_right {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖affineInterval α (1 - α)‖ = 1 := by
  rw [norm_affineInterval, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]; ring
/-- For `0 ≤ β ≤ 1`, the scaling map `t ↦ β * t` maps `[0, 1]` into `[0, 1]`. -/
theorem affineInterval_left_mem_Icc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : affineInterval β 0 t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [affineInterval_apply, add_zero]; constructor <;> nlinarith [t.2.1, t.2.2]
/-- For `0 ≤ β`, `‖t ↦ β * t‖_1 = β` in `HolderInterval 1 0 1`. -/
theorem norm_affineInterval_left {β : ℝ} (hβ0 : 0 ≤ β) : ‖affineInterval β 0‖ = β := by
  rw [norm_affineInterval, abs_zero, zero_add, abs_of_nonneg hβ0]

end UnitIntervalOperators

/-! ### 4. Differentiable Hölder Space `C1HolderInterval γ hab` -/

/-- The differentiable Hölder space `H^{1, γ}[a, b]` (`a < b`) consisting of `γ`-Hölder
functions `toFun` on `[a, b]` whose within-interval derivative `derivFun` belongs to `H^γ[a, b]`,
equipped with the anchored norm `‖f‖ = |f(a)| + ‖f'‖_γ`. -/
structure C1HolderInterval (γ : ℝ≥0) {a b : ℝ} (hab : a < b) where
  /-- The underlying `γ`-Hölder function on `[a, b]`. -/
  toFun : HolderInterval γ a b
  /-- The `γ`-Hölder derivative on `[a, b]`. -/
  derivFun : HolderInterval γ a b
  /-- Within-interval differentiability relating `toFun` and `derivFun`. -/
  hasDerivWithinAt : ∀ (t : ℝ) (ht : t ∈ Set.Icc a b),
    HasDerivWithinAt (fun x ↦ toFun (Set.projIcc a b hab.le x))
      (derivFun ⟨t, ht⟩) (Set.Icc a b) t

namespace C1HolderInterval

section Basic
variable {γ : ℝ≥0} {a b : ℝ} {hab : a < b}

/-- Function-like coercion from `C1HolderInterval γ hab` to `Set.Icc a b → ℝ`. -/
instance : FunLike (C1HolderInterval γ hab) (Set.Icc a b) ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    have hto : f.toFun = g.toFun := HolderInterval.ext fun t ↦ congrFun h t
    have hder : f.derivFun = g.derivFun := HolderInterval.ext fun t ↦ by
      have hfun : (fun x ↦ f.toFun (Set.projIcc a b hab.le x)) =
          (fun x ↦ g.toFun (Set.projIcc a b hab.le x)) := by funext x; rw [hto]
      have hf := f.hasDerivWithinAt t.1 t.2; rw [hfun] at hf
      exact (uniqueDiffOn_Icc hab t.1 t.2).eq_deriv _ hf (g.hasDerivWithinAt t.1 t.2)
    cases f; cases g; simp only at hto hder; subst hto; subst hder; rfl
/-- Extensionality for `C1HolderInterval γ hab` via `toFun`: since `a < b`, `toFun` uniquely
determines `derivFun` on `[a, b]`. -/
@[ext] theorem ext {f g : C1HolderInterval γ hab} (h : f.toFun = g.toFun) : f = g :=
  DFunLike.ext f g fun t ↦ by change f.toFun t = g.toFun t; rw [h]
/-- Pointwise extensionality for `C1HolderInterval γ hab`. -/
theorem ext_apply {f g : C1HolderInterval γ hab} (h : ∀ t : Set.Icc a b, f t = g t) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem toFun_apply (f : C1HolderInterval γ hab) (t : Set.Icc a b) :
    f.toFun t = f t := rfl
/-- The forgetful map `toFun : C1HolderInterval γ hab → HolderInterval γ a b` is injective. -/
theorem toFun_injective :
    Function.Injective (toFun : C1HolderInterval γ hab → HolderInterval γ a b) :=
  fun _ _ h ↦ ext h
end Basic

section Algebra
variable {γ : ℝ≥0} {a b : ℝ} {hab : a < b}

/-- Zero element. -/
instance : Zero (C1HolderInterval γ hab) :=
  ⟨⟨0, 0, fun t _ ↦ by simpa using hasDerivWithinAt_const t (Set.Icc a b) (0 : ℝ)⟩⟩
/-- Pointwise addition. -/
instance : Add (C1HolderInterval γ hab) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.derivFun + g.derivFun, fun t ht ↦ by
    have hd := (f.hasDerivWithinAt t ht).add (g.hasDerivWithinAt t ht)
    rw [HolderInterval.add_apply]; convert hd using 1⟩⟩
/-- Pointwise negation. -/
instance : Neg (C1HolderInterval γ hab) :=
  ⟨fun f ↦ ⟨-f.toFun, -f.derivFun, fun t ht ↦ by
    have hd := (f.hasDerivWithinAt t ht).neg
    rw [HolderInterval.neg_apply]; convert hd using 1; ext x; simp⟩⟩
/-- Pointwise subtraction. -/
instance : Sub (C1HolderInterval γ hab) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.derivFun - g.derivFun, fun t ht ↦ by
    have hd := (f.hasDerivWithinAt t ht).sub (g.hasDerivWithinAt t ht)
    rw [HolderInterval.sub_apply]; convert hd using 1⟩⟩
/-- Real scalar multiplication. -/
instance : SMul ℝ (C1HolderInterval γ hab) :=
  ⟨fun c f ↦ ⟨c • f.toFun, c • f.derivFun, fun t ht ↦ by
    have hd := (f.hasDerivWithinAt t ht).const_smul c
    rw [HolderInterval.smul_apply]; convert hd using 1⟩⟩
/-- Natural scalar multiplication. -/
instance : SMul ℕ (C1HolderInterval γ hab) :=
  ⟨fun n f ↦ ⟨n • f.toFun, n • f.derivFun, fun t ht ↦ by
    have hfun : (fun x ↦ (n • f.toFun) (Set.projIcc a b hab.le x)) =
        fun x ↦ (n : ℝ) * f.toFun (Set.projIcc a b hab.le x) := by funext x; simp
    have hder : (n • f.derivFun) ⟨t, ht⟩ = (n : ℝ) * f.derivFun ⟨t, ht⟩ := by simp
    rw [hfun, hder]; exact (f.hasDerivWithinAt t ht).const_mul (n : ℝ)⟩⟩
/-- Integer scalar multiplication. -/
instance : SMul ℤ (C1HolderInterval γ hab) :=
  ⟨fun m f ↦ ⟨m • f.toFun, m • f.derivFun, fun t ht ↦ by
    have hfun : (fun x ↦ (m • f.toFun) (Set.projIcc a b hab.le x)) =
        fun x ↦ (m : ℝ) * f.toFun (Set.projIcc a b hab.le x) := by funext x; simp
    have hder : (m • f.derivFun) ⟨t, ht⟩ = (m : ℝ) * f.derivFun ⟨t, ht⟩ := by simp
    rw [hfun, hder]; exact (f.hasDerivWithinAt t ht).const_mul (m : ℝ)⟩⟩

@[simp] theorem toFun_zero : (0 : C1HolderInterval γ hab).toFun = 0 := rfl
@[simp] theorem toFun_add (f g : C1HolderInterval γ hab) :
    (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] theorem toFun_neg (f : C1HolderInterval γ hab) : (-f).toFun = -f.toFun := rfl
@[simp] theorem toFun_sub (f g : C1HolderInterval γ hab) :
    (f - g).toFun = f.toFun - g.toFun := rfl
@[simp] theorem toFun_smul (c : ℝ) (f : C1HolderInterval γ hab) :
    (c • f).toFun = c • f.toFun := rfl

section AlgSimp
variable (f g : C1HolderInterval γ hab) (c : ℝ) (t : Set.Icc a b)
@[simp] theorem derivFun_zero : (0 : C1HolderInterval γ hab).derivFun = 0 := rfl
@[simp] theorem derivFun_add : (f + g).derivFun = f.derivFun + g.derivFun := rfl
@[simp] theorem derivFun_neg : (-f).derivFun = -f.derivFun := rfl
@[simp] theorem derivFun_sub : (f - g).derivFun = f.derivFun - g.derivFun := rfl
@[simp] theorem derivFun_smul : (c • f).derivFun = c • f.derivFun := rfl
@[simp, grind =] theorem zero_apply : (0 : C1HolderInterval γ hab) t = 0 :=
  HolderInterval.zero_apply t
@[simp, grind =] theorem add_apply : (f + g) t = f t + g t :=
  HolderInterval.add_apply f.toFun g.toFun t
@[simp, grind =] theorem sub_apply : (f - g) t = f t - g t :=
  HolderInterval.sub_apply f.toFun g.toFun t
@[simp, grind =] theorem neg_apply : (-f) t = -f t := HolderInterval.neg_apply f.toFun t
@[simp, grind =] theorem smul_apply : (c • f) t = c * f t :=
  HolderInterval.smul_apply f.toFun c t
end AlgSimp

/-- Additive commutative group structure on `C1HolderInterval γ hab`. -/
instance : AddCommGroup (C1HolderInterval γ hab) :=
  Function.Injective.addCommGroup toFun toFun_injective toFun_zero toFun_add toFun_neg toFun_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `ℝ`-module structure on `C1HolderInterval γ hab`. -/
instance : Module ℝ (C1HolderInterval γ hab) :=
  Function.Injective.module ℝ
    ({ toFun := toFun, map_zero' := toFun_zero, map_add' := toFun_add } :
      C1HolderInterval γ hab →+ HolderInterval γ a b)
    toFun_injective toFun_smul
end Algebra

section NormAndSubspace
variable {γ : ℝ≥0} {a b : ℝ} {hab : a < b}

/-- Anchored norm on `C1HolderInterval γ hab`: `‖f‖ = |f(a)| + ‖f'‖_γ`. -/
instance instNorm : Norm (C1HolderInterval γ hab) where
  norm f := |f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| + ‖f.derivFun‖
/-- Defining formula for the norm on `C1HolderInterval γ hab`. -/
theorem norm_def (f : C1HolderInterval γ hab) :
    ‖f‖ = |f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| + ‖f.derivFun‖ := rfl
/-- The `H^γ[a, b]` norm of the derivative is bounded by the `H^{1,γ}[a, b]` norm. -/
theorem norm_derivFun_le (f : C1HolderInterval γ hab) : ‖f.derivFun‖ ≤ ‖f‖ :=
  le_add_of_nonneg_left (abs_nonneg _)
/-- Scalar homogeneity of the anchored norm on `C1HolderInterval γ hab`. -/
theorem norm_smul_eq (c : ℝ) (f : C1HolderInterval γ hab) : ‖c • f‖ = |c| * ‖f‖ := by
  rw [norm_def, norm_def, toFun_smul, derivFun_smul, HolderInterval.smul_apply, abs_mul,
    norm_smul, Real.norm_eq_abs, mul_add]
/-- Normed additive commutative group structure on `C1HolderInterval γ hab`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (C1HolderInterval γ hab) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)
      norm_smul := norm_smul_eq
      norm_triangle := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toFun_add, derivFun_add, HolderInterval.add_apply]
        linarith [abs_add_le (f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩)
          (g.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩), norm_add_le f.derivFun g.derivFun]
      norm_eq_zero_iff := fun f ↦ ⟨fun hf ↦ by
        rw [norm_def] at hf
        have ha0 : |f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| = 0 :=
          le_antisymm (by linarith [norm_nonneg f.derivFun]) (abs_nonneg _)
        have hd0 : ‖f.derivFun‖ = 0 :=
          le_antisymm (by linarith [abs_nonneg (f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩)])
            (norm_nonneg _)
        rw [norm_eq_zero] at hd0
        refine ext_apply fun t ↦ ?_
        have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x ↦ f.toFun (Set.projIcc a b hab.le x))
          (f' := fun x ↦ f.derivFun (Set.projIcc a b hab.le x)) (C := 0)
          (fun x hx ↦ by simpa only [Set.projIcc_of_mem hab.le hx] using f.hasDerivWithinAt x hx)
          (fun x _ ↦ by simp [hd0]) (Set.left_mem_Icc.mpr hab.le) t.2
        rw [Set.projIcc_of_mem hab.le t.2,
          Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le), Real.norm_eq_abs, zero_mul,
          abs_nonpos_iff, sub_eq_zero] at hmvt
        rw [← toFun_apply, hmvt, abs_eq_zero.mp ha0, zero_apply],
        by rintro rfl; simp [norm_def]⟩ }
/-- Normed `ℝ`-vector space structure on `C1HolderInterval γ hab`. -/
instance instNormedSpace : NormedSpace ℝ (C1HolderInterval γ hab) :=
  { toModule := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_eq c f).le }

/-- Pointwise bound on `C1HolderInterval γ hab` via the Mean Value Theorem and Lemma 1. -/
theorem abs_apply_le_mul_norm (f : C1HolderInterval γ hab) (t : Set.Icc a b) :
    |f t| ≤ (1 + (b - a) * max 1 ((b - a) ^ (γ : ℝ))) * ‖f‖ := by
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ f.toFun (Set.projIcc a b hab.le x))
    (f' := fun x ↦ f.derivFun (Set.projIcc a b hab.le x)) (C := f.derivFun.supNorm)
    (fun x hx ↦ by simpa only [Set.projIcc_of_mem hab.le hx] using f.hasDerivWithinAt x hx)
    (fun x _ ↦ f.derivFun.abs_apply_le_supNorm (Set.projIcc a b hab.le x))
    (Set.left_mem_Icc.mpr hab.le) t.2
  rw [Set.projIcc_of_mem hab.le t.2,
    Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le), Real.norm_eq_abs,
    Real.norm_eq_abs] at hmvt
  have hta : |t.1 - a| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]; linarith [t.2.2]
  have hsup : f.derivFun.supNorm ≤ max 1 ((b - a) ^ (γ : ℝ)) * ‖f‖ :=
    f.derivFun.supNorm_le_max_mul_norm.trans
      (mul_le_mul_of_nonneg_left f.norm_derivFun_le (by positivity))
  have ha : |f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| ≤ ‖f‖ := by
    rw [norm_def]; exact le_add_of_nonneg_right (norm_nonneg _)
  have htri : |f t| ≤ |f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| +
      |f.toFun t - f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| := by
    simpa only [add_sub_cancel, toFun_apply] using abs_add_le
      (f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩)
      (f.toFun t - f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩)
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab.le
  calc |f t| ≤ |f.toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩| + f.derivFun.supNorm * |t.1 - a| :=
        htri.trans (add_le_add_right hmvt _)
    _ ≤ ‖f‖ + (max 1 ((b - a) ^ (γ : ℝ)) * ‖f‖) * (b - a) := by gcongr
    _ = (1 + (b - a) * max 1 ((b - a) ^ (γ : ℝ))) * ‖f‖ := by ring

/-- Point evaluation at `t ∈ [a, b]` as a continuous linear map on `C1HolderInterval γ hab`. -/
def evalCLM (t : Set.Icc a b) : C1HolderInterval γ hab →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := f t, map_add' f g := add_apply f g t, map_smul' c f := smul_apply f c t }
    (1 + (b - a) * max 1 ((b - a) ^ (γ : ℝ))) fun f ↦ f.abs_apply_le_mul_norm t
@[simp, grind =] theorem evalCLM_apply (t : Set.Icc a b) (f : C1HolderInterval γ hab) :
    evalCLM t f = f t := rfl

/-- The closed subspace `H_0^{1,γ}[a, b]` of functions in `C1HolderInterval γ hab` vanishing at
both endpoints `a` and `b`. -/
def vanishingSubspace (γ : ℝ≥0) {a b : ℝ} (hab : a < b) :
    Submodule ℝ (C1HolderInterval γ hab) where
  carrier := {f | f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
    f ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0}
  zero_mem' := by simp
  add_mem' hf hg := by simp [hf.1, hf.2, hg.1, hg.2]
  smul_mem' c f hf := by simp [hf.1, hf.2]
@[simp, grind =] theorem mem_vanishingSubspace_iff {f : C1HolderInterval γ hab} :
    f ∈ vanishingSubspace γ hab ↔
      f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
        f ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0 := Iff.rfl
/-- `C1HolderInterval.vanishingSubspace γ hab` is closed in `C1HolderInterval γ hab`. -/
theorem isClosed_vanishingSubspace (γ : ℝ≥0) {a b : ℝ} (hab : a < b) :
    IsClosed (vanishingSubspace γ hab : Set (C1HolderInterval γ hab)) := by
  have h : (vanishingSubspace γ hab : Set (C1HolderInterval γ hab)) =
      (evalCLM ⟨a, Set.left_mem_Icc.mpr hab.le⟩ ⁻¹' {0}) ∩
        (evalCLM ⟨b, Set.right_mem_Icc.mpr hab.le⟩ ⁻¹' {0}) := by ext f; simp
  rw [h]
  exact (isClosed_singleton.preimage (ContinuousLinearMap.continuous _)).inter
    (isClosed_singleton.preimage (ContinuousLinearMap.continuous _))
/-- On `C1HolderInterval.vanishingSubspace`, the norm equals `‖f.derivFun‖`. -/
theorem norm_coe_eq_norm_derivFun (f : vanishingSubspace γ hab) :
    ‖(f : C1HolderInterval γ hab)‖ = ‖(f : C1HolderInterval γ hab).derivFun‖ := by
  rw [norm_def, toFun_apply, f.2.1, abs_zero, zero_add]
end NormAndSubspace

end C1HolderInterval

/-! ### 5. Concrete Non-Degenerate Witnesses in `C1HolderInterval` and `H_0^{1,γ}[0, 1]` -/

/-- The identity map `t ↦ t` on `[0, 1]` as an element of `C1HolderInterval γ zero_lt_one`. -/
def idC1Interval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    C1HolderInterval γ (zero_lt_one' ℝ) where
  toFun := idInterval γ hγ0 hγ1
  derivFun := HolderInterval.const 1
  hasDerivWithinAt t ht := by
    rw [HolderInterval.const_apply]
    refine (hasDerivWithinAt_id t (Set.Icc 0 1)).congr (fun x hx ↦ ?_) ?_
    · rw [idInterval_apply, Set.projIcc_of_mem zero_le_one hx]; rfl
    · rw [idInterval_apply, Set.projIcc_of_mem zero_le_one ht]; rfl
@[simp, grind =] theorem idC1Interval_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : idC1Interval γ hγ0 hγ1 t = t := idInterval_apply γ hγ0 hγ1 t
@[simp] theorem norm_idC1Interval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ‖idC1Interval γ hγ0 hγ1‖ = 1 := by
  rw [C1HolderInterval.norm_def]; dsimp [idC1Interval]
  rw [idInterval_apply, Set.Icc.coe_zero, abs_zero, zero_add]
  exact (HolderInterval.norm_const zero_le_one 1).trans abs_one

/-- The squaring function `t ↦ t^2` on `[0, 1]` in `HolderInterval γ 0 1` (`0 < γ ≤ 1`). -/
def sqInterval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : HolderInterval γ 0 1 :=
  idInterval γ hγ0 hγ1 * idInterval γ hγ0 hγ1
@[simp, grind =] theorem sqInterval_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : sqInterval γ hγ0 hγ1 t = (t : ℝ) ^ 2 := by
  simp [sqInterval, _root_.sq]

/-- The squaring function `t ↦ t^2` on `[0, 1]` as an element of
`C1HolderInterval γ zero_lt_one`. -/
def sqC1Interval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    C1HolderInterval γ (zero_lt_one' ℝ) where
  toFun := sqInterval γ hγ0 hγ1
  derivFun := (2 : ℝ) • idInterval γ hγ0 hγ1
  hasDerivWithinAt t ht := by
    rw [HolderInterval.smul_apply, idInterval_apply]
    have hsq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Set.Icc 0 1) t :=
      (hasDerivAt_pow 2 t).hasDerivWithinAt.congr_deriv (by ring)
    refine hsq.congr (fun x hx ↦ ?_) ?_
    · rw [sqInterval_apply, Set.projIcc_of_mem zero_le_one hx]
    · rw [sqInterval_apply, Set.projIcc_of_mem zero_le_one ht]
@[simp, grind =] theorem sqC1Interval_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : sqC1Interval γ hγ0 hγ1 t = (t : ℝ) ^ 2 :=
  sqInterval_apply γ hγ0 hγ1 t
@[simp] theorem norm_sqC1Interval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ‖sqC1Interval γ hγ0 hγ1‖ = 2 := by
  rw [C1HolderInterval.norm_def]; simp [sqC1Interval, norm_smul]

/-- The quadratic bubble `t ↦ t - t^2` in `H_0^{1, γ}[0, 1]`, witnessing non-triviality of both
`vanishingSubspace` and `C1HolderInterval.vanishingSubspace`. -/
def bubbleC1Interval (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    C1HolderInterval γ (zero_lt_one' ℝ) :=
  idC1Interval γ hγ0 hγ1 - sqC1Interval γ hγ0 hγ1
@[simp, grind =] theorem bubbleC1Interval_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : bubbleC1Interval γ hγ0 hγ1 t = (t : ℝ) - (t : ℝ) ^ 2 := by
  simp [bubbleC1Interval]
/-- `bubbleC1Interval γ hγ0 hγ1` belongs to `C1HolderInterval.vanishingSubspace`. -/
theorem bubbleC1Interval_mem_vanishingSubspace (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    bubbleC1Interval γ hγ0 hγ1 ∈ C1HolderInterval.vanishingSubspace γ (zero_lt_one' ℝ) := by
  simp only [C1HolderInterval.mem_vanishingSubspace_iff, bubbleC1Interval,
    C1HolderInterval.sub_apply, idC1Interval_apply, sqC1Interval_apply]
  simp
/-- The underlying `HolderInterval` function of `bubbleC1Interval` belongs to
`vanishingSubspace γ 0 1 zero_le_one`. -/
theorem bubbleInterval_mem_vanishingSubspace (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (bubbleC1Interval γ hγ0 hγ1).toFun ∈ vanishingSubspace γ 0 1 zero_le_one := by
  simpa only [mem_vanishingSubspace_iff, C1HolderInterval.toFun_apply] using
    (C1HolderInterval.mem_vanishingSubspace_iff.mp
      (bubbleC1Interval_mem_vanishingSubspace γ hγ0 hγ1))

end Papers.arxiv_2502_15324
