module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2511_10663.SymmetricTensors
public import Papers.arxiv_2511_10663.SymmetricPosDef
public import Papers.arxiv_2511_10663.OscillatorGroup
public import Papers.arxiv_2511_10663.AnnihilationSubgroups
public import Papers.arxiv_2511_10663.OscillatorAction
public import Papers.arxiv_2511_10663.GaussianCharacterization
public import Papers.arxiv_2511_10663.GeneratingFunctions

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density

/-!
# Algebraic Renormalization Transform, Scale Semigroups, and Conclusions Diagram

Formalization of Sections 3 (Part 2) and 4 (plus regularized propagator axioms from Sections 1.1
and 3) of Puzio and McCrosson, *Convolutions and Gaussians in Renormalization*
(`arXiv:2511.10663v1`, `main.tex` lines 124–140, 893–898, 1006–1150).

## Source correspondence

* Regularized propagators & heat-kernel cutoff (L124–140, L893–898): `ScalePos`, `ScaleGtOne`,
  `ScaleGeOne`, `RegPropagatorFamily`, `blockDiff_isPosDef`, `invRescaleDiff_isPosDef`,
  `stdHeatKernelCutoff`.
* Semidirect action `eq:WAction` & sections `Ur` (L1006–1017, L1046–1084): `GLSymPosDef`,
  `cgrl`, `cgrl_mul`, `cgrlLeft`, `cgrlLeft_mul`, `urSection`, `GLSymSection`, `urSectionHom`,
  `urSectionPosDef`, `scaleToGLSymPosDef`.
* Renormalization action & flow (L1019–1045, L1086–1113, L1135–1145): `renormTransform`,
  `renormTransform_eq_Wtilde_sub`, `renormTransform_eq_Wtilde_inv`, `renormTransform_mul`,
  `renormActionHom`, `Wtilde_coarseGrain_scale`, `Wtilde_eq_Wtilde_renormTransform`,
  `Wnorm_coarseGrain_rescale`.
* Measure monoid extension for `c ≥ 1` (L1031): `scaleMeasureKernel`, `scaleProbabilityMeasure`,
  `WtildeMeasure`, `renormMeasureTransform`, `renormMeasureTransform_one`,
  `renormMeasureTransform_mul`, `renormMeasureActionHom`.
* Conclusions diagram (L1120–1131): `convEnd`, `actFunPushConj`, `conclusions_left_square`,
  `conclusions_right_square`, `conclusions_right_square_end`, `conclusions_commutative_diagram`.

## Formalization notes

* `eq:WAction` (L1016) writes `ActFun(M, Wtilde[P, I])`, whereas `|det M|` acts on densities, not
  interactions; `eq:renormAction` (L1032) uses pure precomposition `Wtilde[P, I] ∘ M` (`cgrl`).
* At `c = 1`, `P_{L₀} - P_{L₀} = 0 ∉ Sym₂⁺(V)` has no Haar density; `renormTransform` uses
  `ScaleGtOne` (`c > 1`), while `renormMeasureTransform` extends to a monoid on `ScaleGeOne`.
* In Section 4 (L1123), the right vertical arrow is labeled `ActFun ∘ -`, whereas convolution
  equivariance corresponds to conjugation on `End(V → ℝ)` (`actFunPushConj`).
-/

public section

namespace Papers.arxiv_2511_10663

section ScaleWrappers

/-- Strictly positive scale factors `(0, ∞)` under multiplication. -/
@[ext] structure ScalePos where
  /-- Underlying strictly positive real scale parameter. -/
  val : ℝ
  /-- Strict positivity witness `0 < val`. -/
  pos : 0 < val

theorem ScalePos.ne_zero (c : ScalePos) : c.val ≠ 0 := c.pos.ne'
theorem ScalePos.nonneg (c : ScalePos) : 0 ≤ c.val := c.pos.le

/-- Commutative group structure on `ScalePos` under multiplication. -/
noncomputable instance : CommGroup ScalePos where
  mul a b := ⟨a.val * b.val, mul_pos a.pos b.pos⟩
  one := ⟨1, one_pos⟩
  inv a := ⟨a.val⁻¹, inv_pos.mpr a.pos⟩
  mul_assoc a b c := ScalePos.ext (mul_assoc a.val b.val c.val)
  one_mul a := ScalePos.ext (one_mul a.val)
  mul_one a := ScalePos.ext (mul_one a.val)
  inv_mul_cancel a := ScalePos.ext (inv_mul_cancel₀ a.ne_zero)
  mul_comm a b := ScalePos.ext (mul_comm a.val b.val)

@[simp] theorem ScalePos.val_mk (r : ℝ) (hr : 0 < r) : (ScalePos.mk r hr).val = r := (rfl)
@[simp] theorem ScalePos.mul_val (a b : ScalePos) : (a * b).val = a.val * b.val := (rfl)
@[simp] theorem ScalePos.one_val : (1 : ScalePos).val = 1 := (rfl)
@[simp] theorem ScalePos.inv_val (a : ScalePos) : a⁻¹.val = a.val⁻¹ := (rfl)
@[simp] theorem ScalePos.div_val (a b : ScalePos) : (a / b).val = a.val / b.val := by
  rw [div_eq_mul_inv, ScalePos.mul_val, ScalePos.inv_val, div_eq_mul_inv]

/-- Coarse-graining scale factors `(1, ∞)` under multiplication. -/
@[ext] structure ScaleGtOne where
  /-- Underlying real scale factor `c > 1`. -/
  val : ℝ
  /-- Strict lower bound `1 < val`. -/
  one_lt : 1 < val

theorem ScaleGtOne.pos (c : ScaleGtOne) : 0 < c.val := zero_lt_one.trans c.one_lt
theorem ScaleGtOne.one_le (c : ScaleGtOne) : 1 ≤ c.val := c.one_lt.le

/-- Commutative semigroup structure on `ScaleGtOne` under multiplication. -/
instance : CommSemigroup ScaleGtOne where
  mul a b := ⟨a.val * b.val, by nlinarith [a.one_lt, b.one_lt]⟩
  mul_assoc a b c := ScaleGtOne.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := ScaleGtOne.ext (mul_comm a.val b.val)

@[simp] theorem ScaleGtOne.val_mk (r : ℝ) (hr : 1 < r) : (ScaleGtOne.mk r hr).val = r := (rfl)
@[simp] theorem ScaleGtOne.mul_val (a b : ScaleGtOne) : (a * b).val = a.val * b.val := (rfl)

/-- Embed `ScaleGtOne` into `ScalePos`. -/
def ScaleGtOne.toScalePos (c : ScaleGtOne) : ScalePos := ⟨c.val, c.pos⟩
theorem ScaleGtOne.toScalePos_def : ScaleGtOne.toScalePos = fun c ↦ ⟨c.val, c.pos⟩ := (rfl)
@[simp] theorem ScaleGtOne.val_toScalePos (c : ScaleGtOne) : c.toScalePos.val = c.val := (rfl)
@[simp] theorem ScaleGtOne.toScalePos_mul (a b : ScaleGtOne) :
    (a * b).toScalePos = a.toScalePos * b.toScalePos := by ext; simp

/-- Renormalization scale factors `[1, ∞)` under multiplication. -/
@[ext] structure ScaleGeOne where
  /-- Underlying real scale factor `c ≥ 1`. -/
  val : ℝ
  /-- Lower bound `1 ≤ val`. -/
  one_le : 1 ≤ val

theorem ScaleGeOne.pos (c : ScaleGeOne) : 0 < c.val := lt_of_lt_of_le zero_lt_one c.one_le

/-- Commutative monoid structure on `ScaleGeOne` under multiplication. -/
instance : CommMonoid ScaleGeOne where
  mul a b := ⟨a.val * b.val, by nlinarith [a.one_le, b.one_le]⟩
  one := ⟨1, le_rfl⟩
  mul_assoc a b c := ScaleGeOne.ext (mul_assoc a.val b.val c.val)
  one_mul a := ScaleGeOne.ext (one_mul a.val)
  mul_one a := ScaleGeOne.ext (mul_one a.val)
  mul_comm a b := ScaleGeOne.ext (mul_comm a.val b.val)

@[simp] theorem ScaleGeOne.val_mk (r : ℝ) (hr : 1 ≤ r) : (ScaleGeOne.mk r hr).val = r := (rfl)
@[simp] theorem ScaleGeOne.mul_val (a b : ScaleGeOne) : (a * b).val = a.val * b.val := (rfl)
@[simp] theorem ScaleGeOne.one_val : (1 : ScaleGeOne).val = 1 := (rfl)

/-- Embed `ScaleGeOne` into `ScalePos`. -/
def ScaleGeOne.toScalePos (c : ScaleGeOne) : ScalePos := ⟨c.val, c.pos⟩
theorem ScaleGeOne.toScalePos_def : ScaleGeOne.toScalePos = fun c ↦ ⟨c.val, c.pos⟩ := (rfl)
@[simp] theorem ScaleGeOne.val_toScalePos (c : ScaleGeOne) : c.toScalePos.val = c.val := (rfl)
@[simp] theorem ScaleGeOne.toScalePos_one : (1 : ScaleGeOne).toScalePos = 1 := by ext; simp
@[simp] theorem ScaleGeOne.toScalePos_mul (a b : ScaleGeOne) :
    (a * b).toScalePos = a.toScalePos * b.toScalePos := by ext; simp

/-- Embed `ScaleGtOne` into `ScaleGeOne`. -/
def ScaleGtOne.toScaleGeOne (c : ScaleGtOne) : ScaleGeOne := ⟨c.val, c.one_le⟩
theorem ScaleGtOne.toScaleGeOne_def :
    ScaleGtOne.toScaleGeOne = fun c ↦ ⟨c.val, c.one_le⟩ := (rfl)
@[simp] theorem ScaleGtOne.val_toScaleGeOne (c : ScaleGtOne) : c.toScaleGeOne.val = c.val := (rfl)
@[simp] theorem ScaleGtOne.toScaleGeOne_mul (a b : ScaleGtOne) :
    (a * b).toScaleGeOne = a.toScaleGeOne * b.toScaleGeOne := by ext; simp

end ScaleWrappers

section RegularizedPropagators

/-- Regularized family of positive-definite propagators `P_L ∈ Sym₂⁺(V)` indexed by length scales
`L > 0`, equivariant under `T : ScalePos →* GL(V)` and monotone in `L` (L124–140, L893–898). -/
@[ext] structure RegPropagatorFamily (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Scaling representation `T_c ∈ GL(V)` of positive scale factors `c > 0`. -/
  scale : ScalePos →* LinearMap.GeneralLinearGroup ℝ V
  /-- Regularized propagator `P_L ∈ Sym₂(V)` at length scale `L > 0`. -/
  prop : ScalePos → Sym2Tensor V
  /-- Every regularized propagator `P_L` is positive definite. -/
  prop_posDef : ∀ L : ScalePos, (prop L).IsPosDef
  /-- Equivariance `P_{c L} = ActSym(T_c, P_L)` under rescaling. -/
  equivariant : ∀ c L : ScalePos, prop (c * L) = actSym (scale c) (prop L)
  /-- Monotonicity: `P_x - P_y` is positive definite whenever `x < y`. -/
  monotone : ∀ {x y : ScalePos}, x.val < y.val → (prop x - prop y).IsPosDef

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- View `reg.prop L` as an element of `Sym2PosDef V`. -/
noncomputable def RegPropagatorFamily.propPosDef (reg : RegPropagatorFamily V) (L : ScalePos) :
    Sym2PosDef V := ⟨reg.prop L, reg.prop_posDef L⟩
@[simp] theorem RegPropagatorFamily.val_propPosDef (reg : RegPropagatorFamily V) (L : ScalePos) :
    (reg.propPosDef L).val = reg.prop L := (rfl)

/-- For `c > 1`, the coarse-graining block difference `P_{L₀} - P_{c L₀}` is positive definite. -/
theorem RegPropagatorFamily.blockDiff_isPosDef (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) : (reg.prop L₀ - reg.prop (c.toScalePos * L₀)).IsPosDef :=
  reg.monotone (lt_mul_of_one_lt_left L₀.pos c.one_lt)

/-- Positive-definite block difference `P_{L₀} - P_{c L₀}` in `Sym2PosDef V`. -/
noncomputable def RegPropagatorFamily.blockDiffPosDef (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) : Sym2PosDef V :=
  ⟨reg.prop L₀ - reg.prop (c.toScalePos * L₀), reg.blockDiff_isPosDef L₀ c⟩
@[simp] theorem RegPropagatorFamily.val_blockDiffPosDef (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) :
    (reg.blockDiffPosDef L₀ c).val = reg.prop L₀ - reg.prop (c.toScalePos * L₀) := (rfl)

/-- Identity `(T_c⁻¹ ⊗ T_c⁻¹)(P_{L₀} - P_{c L₀}) = (T_c⁻¹ ⊗ T_c⁻¹) P_{L₀} - P_{L₀}`. -/
theorem RegPropagatorFamily.actSym_inv_blockDiff (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) :
    actSym (reg.scale c.toScalePos)⁻¹ (reg.prop L₀ - reg.prop (c.toScalePos * L₀)) =
      actSym (reg.scale c.toScalePos)⁻¹ (reg.prop L₀) - reg.prop L₀ := by
  rw [actSym_sub, reg.equivariant, actSym_inv_actSym]

/-- For `c > 1`, `(T_c⁻¹ ⊗ T_c⁻¹) P_{L₀} - P_{L₀}` is positive definite (`main.tex` L1094). -/
theorem RegPropagatorFamily.invRescaleDiff_isPosDef (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) :
    (actSym (reg.scale c.toScalePos)⁻¹ (reg.prop L₀) - reg.prop L₀).IsPosDef := by
  rw [← reg.actSym_inv_blockDiff L₀ c]
  exact (reg.blockDiff_isPosDef L₀ c).actSym (reg.scale c.toScalePos)⁻¹
end

/-- The rank-one symmetric tensor `1 ⊗ 1` on `ℝ` is positive definite. -/
theorem rankOneSym_one_isPosDef : (rankOneSym (1 : ℝ)).IsPosDef := by
  rw [Sym2Tensor.isPosDef_iff]; intro k hk
  have hk1 : k 1 ≠ 0 := fun h0 ↦ hk <| LinearMap.ext fun x ↦ by
    have hsm : k x = x * k 1 := by simpa [smul_eq_mul] using k.map_smul x (1 : ℝ)
    rw [hsm, h0, mul_zero, LinearMap.zero_apply]
  rw [Sym2Tensor.toBilin_rankOneSym]; exact mul_self_pos.mpr hk1

/-- 1D heat-kernel scaling representation `T_c(v) = c^{-1/2} v` in `GL(ℝ)`. -/
noncomputable def stdHeatKernelScale : ScalePos →* LinearMap.GeneralLinearGroup ℝ ℝ where
  toFun c := Units.mk ((Real.sqrt c.val)⁻¹ • LinearMap.id) ((Real.sqrt c.val) • LinearMap.id)
    (LinearMap.ext fun _ ↦ by simp [smul_smul, (Real.sqrt_pos.mpr c.pos).ne'])
    (LinearMap.ext fun _ ↦ by simp [smul_smul, (Real.sqrt_pos.mpr c.pos).ne'])
  map_one' := Units.ext <| LinearMap.ext fun _ ↦ by simp
  map_mul' a b := Units.ext <| LinearMap.ext fun _ ↦ by simp [Real.sqrt_mul a.nonneg, smul_smul]

theorem stdHeatKernelScale_def : ∀ c : ScalePos,
    (stdHeatKernelScale c).val = (Real.sqrt c.val)⁻¹ • LinearMap.id := fun _ ↦ rfl
@[simp] theorem stdHeatKernelScale_apply (c : ScalePos) (x : ℝ) :
    (stdHeatKernelScale c).val x = (Real.sqrt c.val)⁻¹ * x := by
  simp [stdHeatKernelScale_def, smul_eq_mul]
theorem stdHeatKernelScale_symm_apply (c : ScalePos) (x : ℝ) :
    (stdHeatKernelScale c)⁻¹.val x = Real.sqrt c.val * x := by
  simp [stdHeatKernelScale, smul_eq_mul]

/-- Concrete non-degenerate regularized propagator family on `V = ℝ`, with `P_L = L⁻¹ (1 ⊗ 1)`
and `T_c(v) = c^{-1/2} v` (`main.tex` lines 119–140). -/
noncomputable def stdHeatKernelCutoff : RegPropagatorFamily ℝ where
  scale := stdHeatKernelScale
  prop L := L.val⁻¹ • rankOneSym (1 : ℝ)
  prop_posDef L := rankOneSym_one_isPosDef.smul (inv_pos.mpr L.pos)
  equivariant c L := by
    rw [actSym_smul, actSym_rankOneSym, stdHeatKernelScale_apply,
      ← smul_eq_mul (Real.sqrt c.val)⁻¹ 1, rankOneSym_smul, smul_smul]; congr 1
    rw [← mul_inv, Real.mul_self_sqrt c.nonneg, ScalePos.mul_val, mul_inv, mul_comm]
  monotone {x y} hxy := by
    rw [show x.val⁻¹ • rankOneSym (1 : ℝ) - y.val⁻¹ • rankOneSym (1 : ℝ) =
      (x.val⁻¹ - y.val⁻¹) • rankOneSym (1 : ℝ) by module]
    exact rankOneSym_one_isPosDef.smul (sub_pos.mpr (inv_strictAnti₀ x.pos hxy))

@[simp] theorem stdHeatKernelCutoff_scale :
    stdHeatKernelCutoff.scale = stdHeatKernelScale := (rfl)
@[simp] theorem stdHeatKernelCutoff_prop (L : ScalePos) :
    stdHeatKernelCutoff.prop L = L.val⁻¹ • rankOneSym (1 : ℝ) := (rfl)

end RegularizedPropagators

section SemidirectActionAndSections

/-- The semidirect product semigroup `GL(V) ⋉ Sym₂⁺(V)` with multiplication
`(M₁, P₁) * (M₂, P₂) = (M₁ * M₂, P₁ + ActSym(M₁, P₂))` (`eq:WAction`, `main.tex` line 1015). -/
@[ext] structure GLSymPosDef (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The linear automorphism component in `GL(V)`. -/
  mat : LinearMap.GeneralLinearGroup ℝ V
  /-- The positive-definite symmetric 2-tensor component in `Sym₂⁺(V)`. -/
  sym : Sym2PosDef V

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable instance : Mul (GLSymPosDef V) :=
  ⟨fun g h ↦ ⟨g.mat * h.mat, g.sym + actSymPosDef g.mat h.sym⟩⟩
@[simp] theorem GLSymPosDef.mul_mat (g h : GLSymPosDef V) : (g * h).mat = g.mat * h.mat := (rfl)
@[simp] theorem GLSymPosDef.mul_sym (g h : GLSymPosDef V) :
    (g * h).sym = g.sym + actSymPosDef g.mat h.sym := (rfl)

/-- Semigroup structure on `GLSymPosDef V`. -/
noncomputable instance : Semigroup (GLSymPosDef V) where
  mul_assoc f g h := by
    ext1
    · exact mul_assoc f.mat g.mat h.mat
    · ext1; simp [add_assoc]

/-- Canonical semigroup embedding of `GLSymPosDef V` into `GL(V) ⋉ Sym₂(V)`. -/
noncomputable def GLSymPosDef.toSemidirectHom :
    GLSymPosDef V →ₙ*
      Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V where
  toFun g := ⟨Multiplicative.ofAdd g.sym.val, g.mat⟩
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.ext; simp [glSymMulAut_apply, ofAdd_add]
    · simp

theorem GLSymPosDef.toSemidirectHom_def : (GLSymPosDef.toSemidirectHom (V := V) : _ → _) =
    fun g ↦ ⟨Multiplicative.ofAdd g.sym.val, g.mat⟩ := (rfl)
@[simp] theorem GLSymPosDef.toSemidirectHom_left (g : GLSymPosDef V) :
    (GLSymPosDef.toSemidirectHom g).left = Multiplicative.ofAdd g.sym.val := (rfl)
@[simp] theorem GLSymPosDef.toSemidirectHom_right (g : GLSymPosDef V) :
    (GLSymPosDef.toSemidirectHom g).right = g.mat := (rfl)

theorem GLSymPosDef.toSemidirectHom_injective :
    Function.Injective (GLSymPosDef.toSemidirectHom (V := V)) := by
  intro g h hgh
  have hl : g.sym.val = h.sym.val := by
    simpa using congrArg (fun z ↦ (SemidirectProduct.left z).toAdd) hgh
  exact GLSymPosDef.ext (by simpa using congrArg SemidirectProduct.right hgh) (Sym2PosDef.ext hl)

/-- Group homomorphism `Ur(C) : GL(V) →* GL(V) ⋉ Sym₂(V)` sending `M ↦ (M, C - ActSym(M, C))`
(`main.tex` lines 1046–1052). -/
noncomputable def urSection (C : Sym2Tensor V) :
    LinearMap.GeneralLinearGroup ℝ V →*
      Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V where
  toFun M := ⟨Multiplicative.ofAdd (C - actSym M C), M⟩
  map_one' := by apply SemidirectProduct.ext <;> simp
  map_mul' M₁ M₂ := by
    apply SemidirectProduct.ext
    · apply Multiplicative.ext
      simp only [SemidirectProduct.mul_left, glSymMulAut_apply, toAdd_mul, toAdd_ofAdd,
        actSym_mul, actSym_sub]; abel
    · simp only [SemidirectProduct.mul_right]

theorem urSection_def (C : Sym2Tensor V) :
    (urSection C : _ → _) = fun M ↦ ⟨Multiplicative.ofAdd (C - actSym M C), M⟩ := (rfl)
@[simp] theorem urSection_left (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V) :
    (urSection C M).left = Multiplicative.ofAdd (C - actSym M C) := (rfl)
@[simp] theorem urSection_right (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V) :
    (urSection C M).right = M := (rfl)
theorem urSection_one (C : Sym2Tensor V) : urSection C 1 = 1 := map_one (urSection C)
theorem urSection_mul (C : Sym2Tensor V) (M₁ M₂ : LinearMap.GeneralLinearGroup ℝ V) :
    urSection C (M₁ * M₂) = urSection C M₁ * urSection C M₂ := map_mul (urSection C) M₁ M₂
theorem urSection_proj (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V) :
    SemidirectProduct.rightHom (urSection C M) = M := (rfl)

/-- Pointwise additivity `[Ur(C₁) + Ur(C₂)] = Ur(C₁ + C₂)` (`main.tex` lines 1082–1084). -/
theorem urSection_add (C₁ C₂ : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V) :
    urSection (C₁ + C₂) M = ⟨(urSection C₁ M).left * (urSection C₂ M).left, M⟩ := by
  apply SemidirectProduct.ext
  · apply Multiplicative.ext; simp [toAdd_mul]; abel
  · rfl
end

/-- Group-homomorphism sections `GL(V) →* GL(V) ⋉ Sym₂(V)` of `SemidirectProduct.rightHom`
(`main.tex` line 1083). -/
@[ext] structure GLSymSection (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Underlying group homomorphism `GL(V) →* GL(V) ⋉ Sym₂(V)`. -/
  toFun : LinearMap.GeneralLinearGroup ℝ V →*
    Multiplicative (Sym2Tensor V) ⋊[glSymMulAut V] LinearMap.GeneralLinearGroup ℝ V
  /-- Section condition `SemidirectProduct.rightHom (toFun M) = M`. -/
  proj_comp : ∀ M, SemidirectProduct.rightHom (toFun M) = M

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp] theorem GLSymSection.toFun_right (s : GLSymSection V)
    (M : LinearMap.GeneralLinearGroup ℝ V) : (s.toFun M).right = M := s.proj_comp M

/-- Extract the symmetric 2-tensor cocycle part `GL(V) → Sym2Tensor V` of a section. -/
def GLSymSection.symPart (s : GLSymSection V) (M : LinearMap.GeneralLinearGroup ℝ V) :
    Sym2Tensor V := (s.toFun M).left.toAdd

theorem GLSymSection.symPart_apply (s : GLSymSection V)
    (M : LinearMap.GeneralLinearGroup ℝ V) : s.symPart M = (s.toFun M).left.toAdd := (rfl)
@[simp] theorem GLSymSection.symPart_one (s : GLSymSection V) : s.symPart 1 = 0 := by
  simp [GLSymSection.symPart]
theorem GLSymSection.symPart_mul (s : GLSymSection V)
    (M₁ M₂ : LinearMap.GeneralLinearGroup ℝ V) :
    s.symPart (M₁ * M₂) = s.symPart M₁ + actSym M₁ (s.symPart M₂) := by
  rw [GLSymSection.symPart_apply, GLSymSection.symPart_apply, GLSymSection.symPart_apply,
    s.toFun.map_mul, SemidirectProduct.mul_left, toAdd_mul, glSymMulAut_apply, toAdd_ofAdd,
    s.toFun_right]

theorem GLSymSection.ext_symPart {s₁ s₂ : GLSymSection V} (h : s₁.symPart = s₂.symPart) :
    s₁ = s₂ := by
  apply GLSymSection.ext; apply MonoidHom.ext; intro M; apply SemidirectProduct.ext
  · apply Multiplicative.ext; exact congrFun h M
  · simp

noncomputable instance : Zero (GLSymSection V) :=
  ⟨{ toFun :=
      { toFun := fun M ↦ ⟨Multiplicative.ofAdd 0, M⟩
        map_one' := by apply SemidirectProduct.ext <;> simp
        map_mul' := fun _ _ ↦ by apply SemidirectProduct.ext <;> simp }
     proj_comp := fun _ ↦ rfl }⟩

noncomputable instance : Add (GLSymSection V) :=
  ⟨fun s₁ s₂ ↦
    { toFun :=
        { toFun := fun M ↦ ⟨Multiplicative.ofAdd (s₁.symPart M + s₂.symPart M), M⟩
          map_one' := by apply SemidirectProduct.ext <;> simp
          map_mul' := fun M₁ M₂ ↦ by
            apply SemidirectProduct.ext
            · apply Multiplicative.ext
              simp only [SemidirectProduct.mul_left, glSymMulAut_apply, toAdd_mul, toAdd_ofAdd,
                GLSymSection.symPart_mul, actSym_add]; abel
            · simp only [SemidirectProduct.mul_right] }
      proj_comp := fun _ ↦ rfl }⟩

noncomputable instance : Neg (GLSymSection V) :=
  ⟨fun s ↦
    { toFun :=
        { toFun := fun M ↦ ⟨Multiplicative.ofAdd (-s.symPart M), M⟩
          map_one' := by apply SemidirectProduct.ext <;> simp
          map_mul' := fun M₁ M₂ ↦ by
            apply SemidirectProduct.ext
            · apply Multiplicative.ext
              simp only [SemidirectProduct.mul_left, glSymMulAut_apply, toAdd_mul, toAdd_ofAdd,
                GLSymSection.symPart_mul, actSym_neg]; abel
            · simp only [SemidirectProduct.mul_right] }
      proj_comp := fun _ ↦ rfl }⟩

@[simp] theorem GLSymSection.zero_symPart (M : LinearMap.GeneralLinearGroup ℝ V) :
    (0 : GLSymSection V).symPart M = 0 := (rfl)
@[simp] theorem GLSymSection.add_symPart (s₁ s₂ : GLSymSection V)
    (M : LinearMap.GeneralLinearGroup ℝ V) :
    (s₁ + s₂).symPart M = s₁.symPart M + s₂.symPart M := (rfl)
@[simp] theorem GLSymSection.neg_symPart (s : GLSymSection V)
    (M : LinearMap.GeneralLinearGroup ℝ V) : (-s).symPart M = -s.symPart M := (rfl)

/-- Additive abelian group structure on `GLSymSection V` under pointwise section addition. -/
noncomputable instance : AddCommGroup (GLSymSection V) where
  add_assoc _ _ _ := GLSymSection.ext_symPart (funext fun _ ↦ by simp [add_assoc])
  zero_add _ := GLSymSection.ext_symPart (funext fun _ ↦ by simp)
  add_zero _ := GLSymSection.ext_symPart (funext fun _ ↦ by simp)
  neg_add_cancel _ := GLSymSection.ext_symPart (funext fun _ ↦ by simp)
  add_comm _ _ := GLSymSection.ext_symPart (funext fun _ ↦ by simp [add_comm])
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Additive group homomorphism `Ur : Sym2Tensor V →+ GLSymSection V` (`main.tex` line 1084). -/
noncomputable def urSectionHom : Sym2Tensor V →+ GLSymSection V where
  toFun C := ⟨urSection C, urSection_proj C⟩
  map_zero' := GLSymSection.ext_symPart (funext fun M ↦ by
    rw [GLSymSection.zero_symPart, GLSymSection.symPart_apply]; simp)
  map_add' C₁ C₂ := GLSymSection.ext_symPart (funext fun M ↦ by
    rw [GLSymSection.add_symPart, GLSymSection.symPart_apply, GLSymSection.symPart_apply,
      GLSymSection.symPart_apply]
    simp [actSym_add]; abel)

theorem urSectionHom_def :
    (urSectionHom (V := V) : _ → _) = fun C ↦ ⟨urSection C, urSection_proj C⟩ := (rfl)
@[simp] theorem urSectionHom_toFun (C : Sym2Tensor V) :
    (urSectionHom C).toFun = urSection C := (rfl)

theorem urSectionHom_injective : Function.Injective (urSectionHom (V := V)) := by
  intro C₁ C₂ h
  let twoGL : LinearMap.GeneralLinearGroup ℝ V :=
    Units.mk ((2 : ℝ) • LinearMap.id) ((2 : ℝ)⁻¹ • LinearMap.id)
      (LinearMap.ext fun _ ↦ by simp [smul_smul]) (LinearMap.ext fun _ ↦ by simp [smul_smul])
  have h2 := congrFun (congrArg GLSymSection.symPart h) twoGL
  have hact : ∀ C : Sym2Tensor V, actSym twoGL C = (4 : ℝ) • C := fun C ↦ by
    ext1; simp only [coe_actSym, twoGL, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, TensorProduct.map_id, smul_smul]; norm_num
  simp only [GLSymSection.symPart_apply, urSectionHom_toFun, urSection_left, toAdd_ofAdd, hact]
    at h2
  have hsmul : (-3 : ℝ) • C₁ = (-3 : ℝ) • C₂ := by
    rw [show (-3 : ℝ) • C₁ = C₁ - (4 : ℝ) • C₁ by module,
      show (-3 : ℝ) • C₂ = C₂ - (4 : ℝ) • C₂ by module, h2]
  exact smul_right_injective (Sym2Tensor V) (by norm_num : (-3 : ℝ) ≠ 0) hsmul

/-- Restrict `urSection C M` into `GLSymPosDef V` when `C - ActSym(M, C)` is positive definite. -/
noncomputable def urSectionPosDef (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V)
    (hMC : (C - actSym M C).IsPosDef) : GLSymPosDef V := ⟨M, ⟨C - actSym M C, hMC⟩⟩
theorem urSectionPosDef_def (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V)
    (hMC : (C - actSym M C).IsPosDef) :
    urSectionPosDef C M hMC = ⟨M, ⟨C - actSym M C, hMC⟩⟩ := (rfl)
@[simp] theorem urSectionPosDef_mat (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V)
    (hMC : (C - actSym M C).IsPosDef) : (urSectionPosDef C M hMC).mat = M := (rfl)
@[simp] theorem urSectionPosDef_sym (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V)
    (hMC : (C - actSym M C).IsPosDef) : (urSectionPosDef C M hMC).sym = ⟨C - actSym M C, hMC⟩ :=
  (rfl)
theorem urSectionPosDef_toSemidirect (C : Sym2Tensor V) (M : LinearMap.GeneralLinearGroup ℝ V)
    (hMC : (C - actSym M C).IsPosDef) :
    GLSymPosDef.toSemidirectHom (urSectionPosDef C M hMC) = urSection C M := by
  rw [GLSymPosDef.toSemidirectHom_def, urSectionPosDef_def, urSection_def]

/-- Semigroup homomorphism `ScaleGtOne →ₙ* GLSymPosDef V` sending
`c ↦ (T_c, P_{L₀} - P_{c L₀})` (`eq:RenormSummary`, `main.tex` lines 1043, 1110). -/
noncomputable def scaleToGLSymPosDef (reg : RegPropagatorFamily V) (L₀ : ScalePos) :
    ScaleGtOne →ₙ* GLSymPosDef V where
  toFun c := ⟨reg.scale c.toScalePos, reg.blockDiffPosDef L₀ c⟩
  map_mul' c₁ c₂ := by
    apply GLSymPosDef.ext
    · simp [map_mul]
    · apply Sym2PosDef.ext
      simp only [GLSymPosDef.mul_sym, Sym2PosDef.val_add, RegPropagatorFamily.val_blockDiffPosDef,
        val_actSymPosDef, actSym_sub, ← reg.equivariant, ← mul_assoc, ← ScaleGtOne.toScalePos_mul]
      abel

theorem scaleToGLSymPosDef_def (reg : RegPropagatorFamily V) (L₀ : ScalePos) :
    (scaleToGLSymPosDef reg L₀ : _ → _) =
      fun c ↦ ⟨reg.scale c.toScalePos, reg.blockDiffPosDef L₀ c⟩ := (rfl)
@[simp] theorem scaleToGLSymPosDef_mat (reg : RegPropagatorFamily V) (L₀ : ScalePos)
    (c : ScaleGtOne) : (scaleToGLSymPosDef reg L₀ c).mat = reg.scale c.toScalePos := (rfl)
@[simp] theorem scaleToGLSymPosDef_sym (reg : RegPropagatorFamily V) (L₀ : ScalePos)
    (c : ScaleGtOne) : (scaleToGLSymPosDef reg L₀ c).sym = reg.blockDiffPosDef L₀ c := (rfl)
theorem scaleToGLSymPosDef_toSemidirect (reg : RegPropagatorFamily V) (L₀ : ScalePos)
    (c : ScaleGtOne) :
    GLSymPosDef.toSemidirectHom (scaleToGLSymPosDef reg L₀ c) =
      urSection (reg.prop L₀) (reg.scale c.toScalePos) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.ext; simp [reg.equivariant]
  · rfl
end

end SemidirectActionAndSections

section CoarseGrainAndRenormalization

section Defs
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- Repaired coarse-graining and rescaling right action of `(M, P) ∈ GL(V) ⋉ Sym₂⁺(V)` on
interactions `I : V → ℝ`: `cgrl μ (M, P) I x = Wtilde μ P I (M x)` (`eq:WAction`, L1015). -/
noncomputable def cgrl (μ : MeasureTheory.Measure V) (g : GLSymPosDef V)
    (I : V → ℝ) (x : V) : ℝ := Wtilde μ g.sym.val g.sym.posDef I (g.mat.val x)
theorem cgrl_def (μ : MeasureTheory.Measure V) (g : GLSymPosDef V) (I : V → ℝ) :
    cgrl μ g I = fun x ↦ Wtilde μ g.sym.val g.sym.posDef I (g.mat.val x) := (rfl)
@[simp] theorem cgrl_apply (μ : MeasureTheory.Measure V) (g : GLSymPosDef V) (I : V → ℝ)
    (x : V) : cgrl μ g I x = Wtilde μ g.sym.val g.sym.posDef I (g.mat.val x) := (rfl)

/-- Left-action twin of `cgrl`: `cgrlLeft μ (M, P) I x = Wtilde μ P (I ∘ M⁻¹) x`. -/
noncomputable def cgrlLeft (μ : MeasureTheory.Measure V) (g : GLSymPosDef V)
    (I : V → ℝ) (x : V) : ℝ := Wtilde μ g.sym.val g.sym.posDef (fun y ↦ I (g.mat⁻¹.val y)) x
theorem cgrlLeft_def (μ : MeasureTheory.Measure V) (g : GLSymPosDef V) (I : V → ℝ) :
    cgrlLeft μ g I = Wtilde μ g.sym.val g.sym.posDef (fun y ↦ I (g.mat⁻¹.val y)) := (rfl)
@[simp] theorem cgrlLeft_apply (μ : MeasureTheory.Measure V) (g : GLSymPosDef V) (I : V → ℝ)
    (x : V) : cgrlLeft μ g I x = Wtilde μ g.sym.val g.sym.posDef (fun y ↦ I (g.mat⁻¹.val y)) x :=
  (rfl)

/-- The renormalization transform `R_c` for `c > 1` (`eq:renormAction`, `eq:RenormSummary`). -/
noncomputable def renormTransform (μ : MeasureTheory.Measure V) (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) (I : V → ℝ) : V → ℝ :=
  cgrl μ (scaleToGLSymPosDef reg L₀ c) I
theorem renormTransform_def (μ : MeasureTheory.Measure V) (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) (I : V → ℝ) :
    renormTransform μ reg L₀ c I = cgrl μ (scaleToGLSymPosDef reg L₀ c) I := (rfl)
@[simp] theorem renormTransform_apply (μ : MeasureTheory.Measure V) (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGtOne) (I : V → ℝ) (x : V) :
    renormTransform μ reg L₀ c I x = cgrl μ (scaleToGLSymPosDef reg L₀ c) I x := (rfl)

/-- Explicit block-difference formula `R_c(I)(v) = Wtilde[P_{L₀} - P_{c L₀}, I](T_c v)`
(`eq:renormAction`, `main.tex` line 1032). -/
theorem renormTransform_eq_Wtilde_sub (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne) (I : V → ℝ) :
    renormTransform μ reg L₀ c I = fun v ↦
      Wtilde μ (reg.prop L₀ - reg.prop (c.toScalePos * L₀))
        (reg.blockDiff_isPosDef L₀ c) I ((reg.scale c.toScalePos).val v) := by
  rw [renormTransform_def, cgrl_def]; simp
end Defs

section SemigroupAction
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

private lemma Wtilde_congr (μ : MeasureTheory.Measure V) {P₁ P₂ : Sym2Tensor V} (h : P₁ = P₂)
    (hP₁ : P₁.IsPosDef) (hP₂ : P₂.IsPosDef) (I : V → ℝ) :
    Wtilde μ P₁ hP₁ I = Wtilde μ P₂ hP₂ I := by subst h; rfl

private lemma Wnorm_congr (μ : MeasureTheory.Measure V) {P₁ P₂ : Sym2Tensor V} (h : P₁ = P₂)
    (hP₁ : P₁.IsPosDef) (hP₂ : P₂.IsPosDef) (I : V → ℝ) (J : Module.Dual ℝ V) :
    Wnorm μ P₁ hP₁ I J = Wnorm μ P₂ hP₂ I J := by subst h; rfl

private lemma renormTransform_comp_inv (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne) (I : V → ℝ) :
    (fun φ ↦ renormTransform μ reg L₀ c I ((reg.scale c.toScalePos)⁻¹.val φ)) =
      Wtilde μ (reg.prop L₀ - reg.prop (c.toScalePos * L₀)) (reg.blockDiff_isPosDef L₀ c) I := by
  ext φ; rw [renormTransform_eq_Wtilde_sub]; dsimp only
  rw [show (reg.scale c.toScalePos).val ((reg.scale c.toScalePos)⁻¹.val φ) = φ by
    change (reg.scale c.toScalePos * (reg.scale c.toScalePos)⁻¹).val φ = φ; simp]

variable [BorelSpace V]

private lemma measurable_gl (M : LinearMap.GeneralLinearGroup ℝ V) :
    Measurable (fun x : V ↦ M.val x) := by
  simpa only [← glToCLM_apply] using (glToCLM M).continuous.measurable

theorem measurable_cgrl (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g : GLSymPosDef V) {I : V → ℝ} (hIm : Measurable I) : Measurable (cgrl μ g I) :=
  (measurable_Wtilde μ g.sym.val g.sym.posDef hIm).comp (measurable_gl g.mat)

theorem bddAbove_cgrl (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g : GLSymPosDef V) {I : V → ℝ} (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    BddAbove (Set.range (cgrl μ g I)) := by
  obtain ⟨M, hM⟩ := bddAbove_Wtilde μ g.sym.val g.sym.posDef hIm hIb
  exact ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hM ⟨g.mat.val x, rfl⟩⟩

theorem measurable_cgrlLeft (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g : GLSymPosDef V) {I : V → ℝ} (hIm : Measurable I) : Measurable (cgrlLeft μ g I) :=
  measurable_Wtilde μ g.sym.val g.sym.posDef (hIm.comp (measurable_gl g.mat⁻¹))

theorem bddAbove_cgrlLeft (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g : GLSymPosDef V) {I : V → ℝ} (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    BddAbove (Set.range (cgrlLeft μ g I)) := by
  obtain ⟨M, hM⟩ := hIb
  exact bddAbove_Wtilde μ g.sym.val g.sym.posDef (hIm.comp (measurable_gl g.mat⁻¹))
    ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ hM ⟨g.mat⁻¹.val y, rfl⟩⟩

/-- `cgrl` is a right semigroup action of `GLSymPosDef V` on bounded-above measurable
interactions (`eq:WAction`, `main.tex` line 1015). -/
theorem cgrl_mul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (g₁ g₂ : GLSymPosDef V)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    cgrl μ g₂ (cgrl μ g₁ I) = cgrl μ (g₁ * g₂) I := by
  ext x
  have hcomp := (Wtilde_comp_gl μ (actSym g₁.mat g₂.sym.val) (g₂.sym.posDef.actSym g₁.mat)
    (Wtilde μ g₁.sym.val g₁.sym.posDef I) g₁.mat (g₂.mat.val x)).symm
  have hcongr := congrFun (Wtilde_congr μ (actSym_inv_actSym g₁.mat g₂.sym.val)
    ((g₂.sym.posDef.actSym g₁.mat).actSym g₁.mat⁻¹) g₂.sym.posDef (cgrl μ g₁ I)) (g₂.mat.val x)
  have hadd := congrFun (Wtilde_add μ (actSym g₁.mat g₂.sym.val) g₁.sym.val
    (g₂.sym.posDef.actSym g₁.mat) g₁.sym.posDef I hIm hIb) ((g₁.mat * g₂.mat).val x)
  have hsum := congrFun (Wtilde_congr μ (show actSym g₁.mat g₂.sym.val + g₁.sym.val =
      (g₁ * g₂).sym.val by simp [add_comm])
    ((g₂.sym.posDef.actSym g₁.mat).add g₁.sym.posDef) (g₁ * g₂).sym.posDef I)
    ((g₁.mat * g₂.mat).val x)
  rw [cgrl_apply, ← hcongr, cgrl_def, hcomp,
    show g₁.mat.val (g₂.mat.val x) = (g₁.mat * g₂.mat).val x by simp [Units.val_mul],
    ← hadd, hsum]; rfl

/-- `cgrlLeft` is a left semigroup action of `GLSymPosDef V` on bounded-above measurable
interactions. -/
theorem cgrlLeft_mul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g₁ g₂ : GLSymPosDef V) (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    cgrlLeft μ (g₁ * g₂) I = cgrlLeft μ g₁ (cgrlLeft μ g₂ I) := by
  ext x
  let K : V → ℝ := fun ψ ↦ I (g₂.mat⁻¹.val ψ)
  let J : V → ℝ := fun φ ↦ K (g₁.mat⁻¹.val φ)
  have hKm : Measurable K := hIm.comp (measurable_gl g₂.mat⁻¹)
  have hKb : BddAbove (Set.range K) := by
    obtain ⟨M, hM⟩ := hIb; exact ⟨M, fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ hM ⟨g₂.mat⁻¹.val ψ, rfl⟩⟩
  have hJm : Measurable J := hKm.comp (measurable_gl g₁.mat⁻¹)
  have hJb : BddAbove (Set.range J) := by
    obtain ⟨M, hM⟩ := hKb; exact ⟨M, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hM ⟨g₁.mat⁻¹.val φ, rfl⟩⟩
  have hinner : Wtilde μ (actSym g₁.mat g₂.sym.val) (g₂.sym.posDef.actSym g₁.mat) J =
      fun y ↦ cgrlLeft μ g₂ I (g₁.mat⁻¹.val y) := by
    ext y; exact (congrFun (Wtilde_congr μ (by simp : actSym g₁.mat g₂.sym.val =
      actSym g₁.mat⁻¹⁻¹ g₂.sym.val) _ _ J) y).trans
      (Wtilde_comp_gl μ g₂.sym.val g₂.sym.posDef K g₁.mat⁻¹ y).symm
  rw [cgrlLeft_apply, show (fun φ ↦ I ((g₁ * g₂).mat⁻¹.val φ)) = J by
    ext φ; simp [J, K, mul_inv_rev, Units.val_mul]]
  rw [congrFun (Wtilde_congr μ (by simp :
      (g₁ * g₂).sym.val = g₁.sym.val + actSym g₁.mat g₂.sym.val)
    (g₁ * g₂).sym.posDef (g₁.sym.posDef.add (g₂.sym.posDef.actSym g₁.mat)) J) x,
    Wtilde_add μ g₁.sym.val (actSym g₁.mat g₂.sym.val) g₁.sym.posDef
      (g₂.sym.posDef.actSym g₁.mat) J hJm hJb, hinner]; rfl

/-- Semigroup homomorphism realizing `cgrl` as a right action (`eq:WAction`). -/
noncomputable def cgrlActionHom (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] :
    GLSymPosDef V →ₙ*
      (Function.End { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) })ᵐᵒᵖ where
  toFun g := MulOpposite.op fun I ↦
    ⟨cgrl μ g I.1, measurable_cgrl μ g I.2.1, bddAbove_cgrl μ g I.2.1 I.2.2⟩
  map_mul' g₁ g₂ := by
    apply MulOpposite.unop_injective; funext I
    exact Subtype.ext (cgrl_mul μ g₁ g₂ I.1 I.2.1 I.2.2).symm
@[simp] theorem cgrlActionHom_unop_apply_val (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g : GLSymPosDef V) (I : { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) }) :
    ((cgrlActionHom μ g).unop I).1 = cgrl μ g I.1 := (rfl)

/-- Semigroup homomorphism realizing `cgrlLeft` as a left action. -/
noncomputable def cgrlLeftActionHom (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] :
    GLSymPosDef V →ₙ* Function.End { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) } where
  toFun g I :=
    ⟨cgrlLeft μ g I.1, measurable_cgrlLeft μ g I.2.1, bddAbove_cgrlLeft μ g I.2.1 I.2.2⟩
  map_mul' g₁ g₂ := funext fun I ↦ Subtype.ext (cgrlLeft_mul μ g₁ g₂ I.1 I.2.1 I.2.2)
@[simp] theorem cgrlLeftActionHom_apply_val (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g : GLSymPosDef V) (I : { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) }) :
    (cgrlLeftActionHom μ g I).1 = cgrlLeft μ g I.1 := (rfl)

theorem measurable_renormTransform (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne) {I : V → ℝ}
    (hIm : Measurable I) : Measurable (renormTransform μ reg L₀ c I) :=
  measurable_cgrl μ (scaleToGLSymPosDef reg L₀ c) hIm
theorem bddAbove_renormTransform (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    BddAbove (Set.range (renormTransform μ reg L₀ c I)) :=
  bddAbove_cgrl μ (scaleToGLSymPosDef reg L₀ c) hIm hIb

/-- Rescaled-propagator formula `R_c(I) = Wtilde[(T_c⁻¹ ⊗ T_c⁻¹) P_{L₀} - P_{L₀}, I ∘ T_c]`
(`main.tex` line 1094). -/
theorem renormTransform_eq_Wtilde_inv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne) (I : V → ℝ) :
    renormTransform μ reg L₀ c I =
      Wtilde μ (actSym (reg.scale c.toScalePos)⁻¹ (reg.prop L₀) - reg.prop L₀)
        (reg.invRescaleDiff_isPosDef L₀ c) (fun φ ↦ I ((reg.scale c.toScalePos).val φ)) := by
  ext v; rw [renormTransform_eq_Wtilde_sub]; dsimp only; rw [Wtilde_comp_gl]
  exact congrFun (Wtilde_congr μ (reg.actSym_inv_blockDiff L₀ c) _ _ _) v

/-- Semigroup action law `R_{c'} (R_c I) = R_{c * c'} I` (`lem`, `main.tex` lines 1086–1105). -/
theorem renormTransform_mul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c c' : ScaleGtOne)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    renormTransform μ reg L₀ c' (renormTransform μ reg L₀ c I) =
      renormTransform μ reg L₀ (c * c') I := by
  rw [renormTransform_def, renormTransform_def, cgrl_mul _ _ _ _ hIm hIb, ← map_mul,
    renormTransform_def]

/-- Factorization `eq:RenormSummary` of `renormTransform` through `scaleToGLSymPosDef` and
`cgrlActionHom`. -/
noncomputable def renormActionHom (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) :
    ScaleGtOne →ₙ* (Function.End { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) })ᵐᵒᵖ :=
  (cgrlActionHom μ).comp (scaleToGLSymPosDef reg L₀)
theorem renormActionHom_def (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) :
    renormActionHom μ reg L₀ = (cgrlActionHom μ).comp (scaleToGLSymPosDef reg L₀) := (rfl)
@[simp] theorem renormActionHom_unop_apply_val (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne)
    (I : { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) }) :
    ((renormActionHom μ reg L₀ c).unop I).1 = renormTransform μ reg L₀ c I.1 := (rfl)

/-- Coarse-graining identity `Wtilde[P_{L₀}, I] = Wtilde[P_{c L₀}, I_eff]` (`main.tex` L1139). -/
theorem Wtilde_coarseGrain_scale (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    Wtilde μ (reg.prop L₀) (reg.prop_posDef L₀) I =
      Wtilde μ (reg.prop (c.toScalePos * L₀)) (reg.prop_posDef _)
        (Wtilde μ (reg.prop L₀ - reg.prop (c.toScalePos * L₀))
          (reg.blockDiff_isPosDef L₀ c) I) :=
  Wtilde_coarseGrain μ (reg.prop_posDef L₀) (reg.prop_posDef _) (reg.blockDiff_isPosDef L₀ c)
    (sub_add_cancel (reg.prop L₀) (reg.prop (c.toScalePos * L₀))).symm I hIm hIb

/-- Flow invariance of `Wtilde`: `Wtilde[P_{L₀}, I] = Wtilde[P_{L₀}, R_c I] ∘ T_c⁻¹`
(`main.tex` lines 1020–1024, 1038). -/
theorem Wtilde_eq_Wtilde_renormTransform (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    Wtilde μ (reg.prop L₀) (reg.prop_posDef L₀) I = fun v ↦
      Wtilde μ (reg.prop L₀) (reg.prop_posDef L₀) (renormTransform μ reg L₀ c I)
        ((reg.scale c.toScalePos)⁻¹.val v) := by
  ext v; rw [Wtilde_coarseGrain_scale μ reg L₀ c I hIm hIb, Wtilde_comp_gl,
    renormTransform_comp_inv μ reg L₀ c I]
  have hact : actSym (reg.scale c.toScalePos)⁻¹⁻¹ (reg.prop L₀) =
      reg.prop (c.toScalePos * L₀) := by rw [inv_inv, reg.equivariant]
  exact congrFun (Wtilde_congr μ hact.symm _ _ _) v

/-- Generating-function renormalization identity `W[P_{c L₀}, I_eff](J) = W[P_{L₀}, R_c I](J∘T_c)`
(`main.tex` lines 235, 1143). -/
theorem Wnorm_coarseGrain_rescale (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne)
    (I : V → ℝ) (J : Module.Dual ℝ V) :
    Wnorm μ (reg.prop (c.toScalePos * L₀)) (reg.prop_posDef _)
        (Wtilde μ (reg.prop L₀ - reg.prop (c.toScalePos * L₀))
          (reg.blockDiff_isPosDef L₀ c) I) J =
      Wnorm μ (reg.prop L₀) (reg.prop_posDef L₀) (renormTransform μ reg L₀ c I)
        (dualRightAction J (reg.scale c.toScalePos)) := by
  have h := Wnorm_comp_gl_inv μ (reg.prop L₀) (reg.prop_posDef L₀)
    (renormTransform μ reg L₀ c I) (reg.scale c.toScalePos)⁻¹ J
  rw [inv_inv, renormTransform_comp_inv μ reg L₀ c I] at h
  rw [h]; exact Wnorm_congr μ (reg.equivariant c.toScalePos L₀) _ _ _ J
end SemigroupAction

end CoarseGrainAndRenormalization

section MeasureMonoidExtension

open scoped ENNReal

section MeasureBase
variable {V : Type*} [AddCommGroup V] [MeasurableSpace V]

/-- Effective interaction `WtildeMeasure κ I x = log (∫ t, exp (I (x - t)) ∂κ)` induced by a
probability kernel measure `κ : Measure V`. -/
noncomputable def WtildeMeasure (κ : MeasureTheory.Measure V) (I : V → ℝ) (x : V) : ℝ :=
  Real.log (∫ t, Real.exp (I (x - t)) ∂κ)
theorem WtildeMeasure_def (κ : MeasureTheory.Measure V) (I : V → ℝ) :
    WtildeMeasure κ I = fun x ↦ Real.log (∫ t, Real.exp (I (x - t)) ∂κ) := (rfl)
@[simp] theorem WtildeMeasure_apply (κ : MeasureTheory.Measure V) (I : V → ℝ) (x : V) :
    WtildeMeasure κ I x = Real.log (∫ t, Real.exp (I (x - t)) ∂κ) := (rfl)
end MeasureBase

section MeasureDefs
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- Measure-level kernel extending coarse-graining to `c : ScaleGeOne` (`c ≥ 1`): equals
`Measure.dirac 0` at `c = 1` and `μ.withDensity (𝒩[P_{L₀} - P_{c L₀}])` for `c > 1`. -/
noncomputable def scaleMeasureKernel (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) : MeasureTheory.Measure V :=
  if hc : 1 < c.val then
    let c' : ScaleGtOne := ⟨c.val, hc⟩
    μ.withDensity fun v ↦ ENNReal.ofReal (gaussianDensity μ
      (reg.prop L₀ - reg.prop (c'.toScalePos * L₀)) (reg.blockDiff_isPosDef L₀ c') v)
  else MeasureTheory.Measure.dirac 0

theorem scaleMeasureKernel_def (μ : MeasureTheory.Measure V) (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGeOne) : scaleMeasureKernel μ reg L₀ c =
      if hc : 1 < c.val then let c' : ScaleGtOne := ⟨c.val, hc⟩
        μ.withDensity fun v ↦ ENNReal.ofReal (gaussianDensity μ
          (reg.prop L₀ - reg.prop (c'.toScalePos * L₀)) (reg.blockDiff_isPosDef L₀ c') v)
      else MeasureTheory.Measure.dirac 0 := (rfl)
@[simp] theorem scaleMeasureKernel_one (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) :
    scaleMeasureKernel μ reg L₀ 1 = MeasureTheory.Measure.dirac 0 := by
  rw [scaleMeasureKernel_def]; simp
theorem scaleMeasureKernel_of_one_lt (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne) :
    scaleMeasureKernel μ reg L₀ c.toScaleGeOne = μ.withDensity fun v ↦ ENNReal.ofReal
      (gaussianDensity μ (reg.prop L₀ - reg.prop (c.toScalePos * L₀))
        (reg.blockDiff_isPosDef L₀ c) v) := by
  rw [scaleMeasureKernel_def]; split_ifs with h
  · rfl
  · exact absurd c.one_lt h

/-- Monoid extension of `renormTransform` to all scales `c : ScaleGeOne` (`c ≥ 1`), matching
`main.tex` line 1031. -/
noncomputable def renormMeasureTransform (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) (I : V → ℝ) (x : V) : ℝ :=
  WtildeMeasure (scaleMeasureKernel μ reg L₀ c) I ((reg.scale c.toScalePos).val x)
theorem renormMeasureTransform_def (μ : MeasureTheory.Measure V) (reg : RegPropagatorFamily V)
    (L₀ : ScalePos) (c : ScaleGeOne) (I : V → ℝ) : renormMeasureTransform μ reg L₀ c I =
      fun x ↦ WtildeMeasure (scaleMeasureKernel μ reg L₀ c) I ((reg.scale c.toScalePos).val x) :=
  (rfl)
@[simp] theorem renormMeasureTransform_apply (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) (I : V → ℝ) (x : V) :
    renormMeasureTransform μ reg L₀ c I x =
      WtildeMeasure (scaleMeasureKernel μ reg L₀ c) I ((reg.scale c.toScalePos).val x) := (rfl)
end MeasureDefs

section MeasureProps
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `scaleMeasureKernel` is always a probability measure for every `c ≥ 1`. -/
theorem isProbabilityMeasure_scaleMeasureKernel (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) :
    MeasureTheory.IsProbabilityMeasure (scaleMeasureKernel μ reg L₀ c) := by
  rw [scaleMeasureKernel_def]; split_ifs with hc
  · let c' : ScaleGtOne := ⟨c.val, hc⟩
    let P := reg.prop L₀ - reg.prop (c'.toScalePos * L₀)
    have hP : P.IsPosDef := reg.blockDiff_isPosDef L₀ c'
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.setLIntegral_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrable_gaussianDensity μ P hP)
        (Filter.Eventually.of_forall (gaussianDensity_nonneg μ P hP)),
      integral_gaussianDensity, ENNReal.ofReal_one]
  · exact MeasureTheory.Measure.dirac.isProbabilityMeasure

/-- Package `scaleMeasureKernel` as a `MeasureTheory.ProbabilityMeasure V`. -/
noncomputable def scaleProbabilityMeasure (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) :
    MeasureTheory.ProbabilityMeasure V :=
  ⟨scaleMeasureKernel μ reg L₀ c, isProbabilityMeasure_scaleMeasureKernel μ reg L₀ c⟩
@[simp] theorem coe_scaleProbabilityMeasure (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) :
    (scaleProbabilityMeasure μ reg L₀ c : MeasureTheory.Measure V) =
      scaleMeasureKernel μ reg L₀ c := (rfl)

@[simp] theorem WtildeMeasure_dirac_zero (I : V → ℝ) :
    WtildeMeasure (MeasureTheory.Measure.dirac 0) I = I := by
  ext x; rw [WtildeMeasure_apply, MeasureTheory.integral_dirac, sub_zero, Real.log_exp]

theorem WtildeMeasure_withDensity_gaussianDensity (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) :
    WtildeMeasure (μ.withDensity fun v ↦ ENNReal.ofReal (gaussianDensity μ P hP v)) I =
      Wtilde μ P hP I := by
  ext x; rw [WtildeMeasure_apply, Wtilde_apply, conv_apply]
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (ContDiff.gaussianDensity (n := (⊤ : ℕ∞)) μ P hP).continuous.measurable.aemeasurable
    (Filter.Eventually.of_forall (gaussianDensity_nonneg μ P hP))]
  simp_rw [smul_eq_mul]

/-- At `c = 1`, `renormMeasureTransform` is the identity on all interactions `I : V → ℝ`. -/
@[simp] theorem renormMeasureTransform_one (μ : MeasureTheory.Measure V)
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (I : V → ℝ) :
    renormMeasureTransform μ reg L₀ 1 I = I := by ext x; simp

/-- For `c : ScaleGtOne`, `renormMeasureTransform` agrees identically with `renormTransform`. -/
theorem renormMeasureTransform_eq_renormTransform (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGtOne)
    (I : V → ℝ) :
    renormMeasureTransform μ reg L₀ c.toScaleGeOne I = renormTransform μ reg L₀ c I := by
  ext x; rw [renormMeasureTransform_apply, scaleMeasureKernel_of_one_lt,
    WtildeMeasure_withDensity_gaussianDensity]; rfl

theorem renormMeasureTransform_eq_renormTransform_of_one_lt (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (reg : RegPropagatorFamily V) (L₀ : ScalePos) {c : ScaleGeOne}
    (hc : 1 < c.val) (I : V → ℝ) :
    renormMeasureTransform μ reg L₀ c I = renormTransform μ reg L₀ ⟨c.val, hc⟩ I :=
  renormMeasureTransform_eq_renormTransform μ reg L₀ ⟨c.val, hc⟩ I

theorem measurable_renormMeasureTransform (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) {I : V → ℝ}
    (hIm : Measurable I) : Measurable (renormMeasureTransform μ reg L₀ c I) := by
  by_cases hc : 1 < c.val
  · rw [renormMeasureTransform_eq_renormTransform_of_one_lt μ reg L₀ hc]
    exact measurable_renormTransform μ reg L₀ ⟨c.val, hc⟩ hIm
  · have hc1 : c = 1 := ScaleGeOne.ext (le_antisymm (not_lt.mp hc) c.one_le)
    rwa [hc1, renormMeasureTransform_one]

theorem bddAbove_renormMeasureTransform (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    BddAbove (Set.range (renormMeasureTransform μ reg L₀ c I)) := by
  by_cases hc : 1 < c.val
  · rw [renormMeasureTransform_eq_renormTransform_of_one_lt μ reg L₀ hc]
    exact bddAbove_renormTransform μ reg L₀ ⟨c.val, hc⟩ hIm hIb
  · have hc1 : c = 1 := ScaleGeOne.ext (le_antisymm (not_lt.mp hc) c.one_le)
    rwa [hc1, renormMeasureTransform_one]

/-- Monoid action law on `ScaleGeOne` (`c ≥ 1`, `main.tex` line 1031):
`renormMeasureTransform μ reg L₀ c' (renormMeasureTransform μ reg L₀ c I) =`
`renormMeasureTransform μ reg L₀ (c * c') I` for all `c, c' ≥ 1`. -/
theorem renormMeasureTransform_mul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c c' : ScaleGeOne)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    renormMeasureTransform μ reg L₀ c' (renormMeasureTransform μ reg L₀ c I) =
      renormMeasureTransform μ reg L₀ (c * c') I := by
  by_cases hc : 1 < c.val <;> by_cases hc' : 1 < c'.val
  · have hmul : 1 < (c * c').val := by simp only [ScaleGeOne.mul_val]; nlinarith
    rw [renormMeasureTransform_eq_renormTransform_of_one_lt μ reg L₀ hc,
      renormMeasureTransform_eq_renormTransform_of_one_lt μ reg L₀ hc',
      renormMeasureTransform_eq_renormTransform_of_one_lt μ reg L₀ hmul]
    exact renormTransform_mul μ reg L₀ ⟨c.val, hc⟩ ⟨c'.val, hc'⟩ I hIm hIb
  · have hc1 : c' = 1 := ScaleGeOne.ext (le_antisymm (not_lt.mp hc') c'.one_le)
    rw [hc1, mul_one, renormMeasureTransform_one]
  · have hc0 : c = 1 := ScaleGeOne.ext (le_antisymm (not_lt.mp hc) c.one_le)
    rw [hc0, one_mul, renormMeasureTransform_one]
  · have hc0 : c = 1 := ScaleGeOne.ext (le_antisymm (not_lt.mp hc) c.one_le)
    rw [hc0, one_mul, renormMeasureTransform_one]

/-- Monoid homomorphism realizing `renormMeasureTransform` as a right monoid action of
`ScaleGeOne` (`c ≥ 1`) on bounded-above measurable interactions (`main.tex` line 1031). -/
noncomputable def renormMeasureActionHom (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (reg : RegPropagatorFamily V) (L₀ : ScalePos) :
    ScaleGeOne →* (Function.End { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) })ᵐᵒᵖ where
  toFun c := MulOpposite.op fun I ↦ ⟨renormMeasureTransform μ reg L₀ c I.1,
    measurable_renormMeasureTransform μ reg L₀ c I.2.1,
    bddAbove_renormMeasureTransform μ reg L₀ c I.2.1 I.2.2⟩
  map_one' := by
    apply MulOpposite.unop_injective; funext I
    exact Subtype.ext (renormMeasureTransform_one μ reg L₀ I.1)
  map_mul' c₁ c₂ := by
    apply MulOpposite.unop_injective; funext I
    exact Subtype.ext (renormMeasureTransform_mul μ reg L₀ c₁ c₂ I.1 I.2.1 I.2.2).symm
@[simp] theorem renormMeasureActionHom_unop_apply_val (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (reg : RegPropagatorFamily V) (L₀ : ScalePos) (c : ScaleGeOne)
    (I : { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) }) :
    ((renormMeasureActionHom μ reg L₀ c).unop I).1 =
      renormMeasureTransform μ reg L₀ c I.1 := (rfl)
end MeasureProps

end MeasureMonoidExtension

section ConclusionsDiagram

section EndDefs
/-- Convolution operator `Conv(f) := (g ↦ f ⋆ g)` in `Function.End (V → ℝ)` (`main.tex` L1122). -/
noncomputable def convEnd {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) (f : V → ℝ) : Function.End (V → ℝ) := fun g ↦ conv μ f g
theorem convEnd_def {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) : convEnd μ = fun f g ↦ conv μ f g := (rfl)
@[simp] theorem convEnd_apply {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) (f g : V → ℝ) : convEnd μ f g = conv μ f g := (rfl)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Conjugation action of `M ∈ GL(V)` on `Function.End (V → ℝ)` via `actFunPush M`. -/
noncomputable def actFunPushConj (M : LinearMap.GeneralLinearGroup ℝ V)
    (T : Function.End (V → ℝ)) : Function.End (V → ℝ) :=
  fun g ↦ actFunPush M (T (actFunPush M⁻¹ g))
theorem actFunPushConj_def (M : LinearMap.GeneralLinearGroup ℝ V) :
    actFunPushConj M = fun T g ↦ actFunPush M (T (actFunPush M⁻¹ g)) := (rfl)
@[simp] theorem actFunPushConj_apply (M : LinearMap.GeneralLinearGroup ℝ V)
    (T : Function.End (V → ℝ)) (g : V → ℝ) :
    actFunPushConj M T g = actFunPush M (T (actFunPush M⁻¹ g)) := (rfl)
@[simp] theorem actFunPushConj_one (T : Function.End (V → ℝ)) :
    actFunPushConj (1 : LinearMap.GeneralLinearGroup ℝ V) T = T := by funext g; simp
theorem actFunPushConj_mul (M₁ M₂ : LinearMap.GeneralLinearGroup ℝ V)
    (T : Function.End (V → ℝ)) :
    actFunPushConj (M₁ * M₂) T = actFunPushConj M₁ (actFunPushConj M₂ T) := by
  funext g; simp only [actFunPushConj_apply, mul_inv_rev, actFunPush_mul]
end EndDefs

section GLConvDefs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

/-- Semidirect-product map `(M, C) ↦ (M, gaussianDensityPosDef μ C)` from `GLSymPosDef V` into
`GL(V) × (V → ℝ)` (`eq:ActCom`, `main.tex` lines 811–817). -/
noncomputable def glSymPosDefToGLConv (μ : MeasureTheory.Measure V)
    (g : GLSymPosDef V) : LinearMap.GeneralLinearGroup ℝ V × (V → ℝ) :=
  (g.mat, gaussianDensityPosDef μ g.sym)

theorem glSymPosDefToGLConv_def (μ : MeasureTheory.Measure V) :
    glSymPosDefToGLConv μ = fun g : GLSymPosDef V ↦ (g.mat, gaussianDensityPosDef μ g.sym) :=
  (rfl)

@[simp] theorem glSymPosDefToGLConv_fst (μ : MeasureTheory.Measure V)
    (g : GLSymPosDef V) : (glSymPosDefToGLConv μ g).1 = g.mat := (rfl)

@[simp] theorem glSymPosDefToGLConv_snd (μ : MeasureTheory.Measure V)
    (g : GLSymPosDef V) : (glSymPosDefToGLConv μ g).2 = gaussianDensityPosDef μ g.sym := (rfl)
end GLConvDefs

section DiagramTheorems
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Left commuting square of Section 4 (`main.tex` line 1123):
`actFunPush M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M C) (hC.actSym M)`. -/
theorem conclusions_left_square (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (M : LinearMap.GeneralLinearGroup ℝ V) :
    actFunPush M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M C) (hC.actSym M) :=
  actFunPush_gaussianDensity μ C hC M

/-- Right commuting square of Section 4 in convolution form (`main.tex` line 1123):
`actFunPush M (conv μ f g) = conv μ (actFunPush M f) (actFunPush M g)`. -/
theorem conclusions_right_square (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (f g : V → ℝ) :
    actFunPush M (conv μ f g) = conv μ (actFunPush M f) (actFunPush M g) :=
  actFunPush_conv μ M f g

/-- Right commuting square of Section 4 on `Function.End` (`main.tex` line 1123):
`actFunPushConj M (convEnd μ f) = convEnd μ (actFunPush M f)`. -/
theorem conclusions_right_square_end (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    actFunPushConj M (convEnd μ f) = convEnd μ (actFunPush M f) := by
  funext g
  rw [actFunPushConj_apply, convEnd_apply, actFunPush_conv,
    show actFunPush M (actFunPush M⁻¹ g) = g by
      rw [← actFunPush_mul, mul_inv_cancel, actFunPush_one], convEnd_apply]

/-- Combined commuting diagram of Section 4 (`main.tex` lines 1122–1126). -/
theorem conclusions_commutative_diagram (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (M : LinearMap.GeneralLinearGroup ℝ V) (f g : V → ℝ) :
    actFunPush M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M C) (hC.actSym M) ∧
      actFunPush M (conv μ f g) = conv μ (actFunPush M f) (actFunPush M g) ∧
      actFunPushConj M (convEnd μ (gaussianDensity μ C hC)) =
        convEnd μ (gaussianDensity μ (actSym M C) (hC.actSym M)) :=
  ⟨conclusions_left_square μ C hC M, conclusions_right_square μ M f g,
    by rw [conclusions_right_square_end, conclusions_left_square]⟩

/-- Semidirect-product compatibility of `glSymPosDefToGLConv` (`eq:ActCom`, `main.tex` L811–817):
`glSymPosDefToGLConv μ (g₁ * g₂)` has first component `g₁.mat * g₂.mat` and second component
`conv μ (glSymPosDefToGLConv μ g₁).2` convolved with
`actFunPush (glSymPosDefToGLConv μ g₁).1 (glSymPosDefToGLConv μ g₂).2`. -/
theorem glSymPosDefToGLConv_mul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (g₁ g₂ : GLSymPosDef V) :
    glSymPosDefToGLConv μ (g₁ * g₂) =
      ((glSymPosDefToGLConv μ g₁).1 * (glSymPosDefToGLConv μ g₂).1,
        conv μ (glSymPosDefToGLConv μ g₁).2
          (actFunPush (glSymPosDefToGLConv μ g₁).1 (glSymPosDefToGLConv μ g₂).2)) := by
  ext1
  · rfl
  · exact (gaussianDensityPosDef_semidirect_compat μ g₁.mat g₁.sym g₂.sym).symm

/-- Concrete non-vacuity witness instantiating `stdHeatKernelCutoff : RegPropagatorFamily ℝ`,
`renormMeasureTransform_mul`, and `Wnorm_coarseGrain_rescale` jointly with `volume`. -/
theorem stdHeatKernelCutoff_renorm_nonvacuous :
    let L₀ : ScalePos := 1
    let c : ScaleGeOne := ⟨2, by norm_num⟩
    let c' : ScaleGeOne := ⟨3, by norm_num⟩
    let cgt : ScaleGtOne := ⟨2, by norm_num⟩
    let I : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let J : Module.Dual ℝ ℝ := LinearMap.id
    (stdHeatKernelCutoff.scale ⟨4, by norm_num⟩).val (1 : ℝ) ≠ 1 ∧
      renormMeasureTransform MeasureTheory.volume stdHeatKernelCutoff L₀ c'
          (renormMeasureTransform MeasureTheory.volume stdHeatKernelCutoff L₀ c I) =
        renormMeasureTransform MeasureTheory.volume stdHeatKernelCutoff L₀ (c * c') I ∧
      Wnorm MeasureTheory.volume (stdHeatKernelCutoff.prop (cgt.toScalePos * L₀))
          (stdHeatKernelCutoff.prop_posDef _)
          (Wtilde MeasureTheory.volume
            (stdHeatKernelCutoff.prop L₀ - stdHeatKernelCutoff.prop (cgt.toScalePos * L₀))
            (stdHeatKernelCutoff.blockDiff_isPosDef L₀ cgt) I) J =
        Wnorm MeasureTheory.volume (stdHeatKernelCutoff.prop L₀)
          (stdHeatKernelCutoff.prop_posDef L₀)
          (renormTransform MeasureTheory.volume stdHeatKernelCutoff L₀ cgt I)
          (dualRightAction J (stdHeatKernelCutoff.scale cgt.toScalePos)) := by
  have hIm : Measurable (fun x : ℝ ↦ -(x ^ 2)) :=
    (continuous_neg.comp (continuous_pow 2)).measurable
  have hIb : BddAbove (Set.range (fun x : ℝ ↦ -(x ^ 2))) :=
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ neg_nonpos.mpr (sq_nonneg x)⟩
  refine ⟨?_, renormMeasureTransform_mul MeasureTheory.volume stdHeatKernelCutoff _ _ _ _ hIm hIb,
    Wnorm_coarseGrain_rescale MeasureTheory.volume stdHeatKernelCutoff _ _ _ _⟩
  rw [stdHeatKernelCutoff_scale, stdHeatKernelScale_apply, ScalePos.val_mk,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num
end DiagramTheorems

end ConclusionsDiagram

end Papers.arxiv_2511_10663
