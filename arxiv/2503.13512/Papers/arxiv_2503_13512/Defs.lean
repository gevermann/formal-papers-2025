module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import PaperLib.MeasureTheory.Integral.BathtubPrinciple
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Topology.PL.Map

import PaperLib.Topology.PL.Algebra
import PaperLib.Topology.PL.Lattice
import Mathlib.Basic.Sign.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions: Hinge Functions, Polytopal Sets, and Local Cones

This module develops the foundational objects and basic structural properties for the study of
positivity sets of hinge functions in real normed vector spaces (and in finite-dimensional
Euclidean space `EuclideanSpace ℝ (Fin d)`), formalized under standard Lean axioms.

## Main declarations

* `HingeRepr`, `HingeRepr.eval`, `HingeRepr.nonconst`: explicit representation of a hinge
  function as a base continuous affine map plus a sum of absolute values (valleys) minus a sum of
  absolute values (mountains), together with canonical stripping of constant summands.
* `IsHingeFunction`, `IsMinHingeFunction`, `IsMaxHingeFunction`: hinge-function predicates and
  their mutual equivalences, together with `isHingeFunction_iff_exists_relu_skip` relating hinge
  functions on `EuclideanSpace ℝ (Fin d)` to one-hidden-layer ReLU neural networks with skip
  connections (`TauCeti.Neuromanifold.reluActivation`), and closure under algebraic operations and
  affine precomposition.
* `IsHingeFunction.isPiecewiseAffineOn`: every hinge function is piecewise affine on `Set.univ`
  in the sense of `TauCeti.IsPiecewiseAffineOn`.
* `IsOpenPolyhedron`, `IsPolytopalSet`, `IsCone`, `IsPolytopalCone`: open polyhedra, finite unions
  of open polyhedra, cones, and polytopal cones, including `IsPolytopalCone.eq_univ_of_zero_mem`,
  `IsPolytopalCone.exists_openLinearCones`, and `isCone_positivitySet_of_isPositivelyHomogeneous`.
* `positivitySet`, `IsPositivitySet`, `IsPositivitySet.isPolytopalSet`: positivity sets of hinge
  functions are polytopal sets (hence open).
* `asymSet`, `symBoundary`, `localCone`: the asymmetric part $R_C$, symmetric boundary $G_C$,
  and local cone $C_q$, together with `IsCone.localCone_zero_eq`,
  `IsPolytopalSet.exists_ball_localCone`, and `IsPolytopalSet.isPolytopalCone_localCone`.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* `\label{def:hingemin}` (§1): `IsMinHingeFunction` and `isHingeFunction_iff_isMinHingeFunction`.
* `\label{def:hingemod}` (§1): `HingeRepr`, `IsHingeFunction`, `isHingeFunction_iff_fin`.
* §1 (one-layer ReLU network with skip connections): `isHingeFunction_iff_exists_relu_skip`.
* §1–§2.1 (`TauCeti.IsPiecewiseAffineOn`, polytopal sets, cones, `positivitySet`,
  `IsPositivitySet`): `IsHingeFunction.isPiecewiseAffineOn`, `IsPolytopalSet`, `IsPolytopalCone`,
  `IsPositivitySet.isPolytopalSet`.
* §2.1 ($R_C$, $G_C$, and local cone $C_q$): `asymSet`, `symBoundary`, `localCone`,
  `IsCone.localCone_zero_eq`, `IsPolytopalSet.exists_ball_localCone`,
  `IsPolytopalSet.isPolytopalCone_localCone`.

## Formalization Notes

* In `hinges.tex` (`arXiv:2503.13512v1`, §1, line 93), the text
  writes $\min(x, 0) = (|x| + x)/2$ when explaining the equivalence of `\label{def:hingemin}` and
  `\label{def:hingemod}`. That formula equals $\max(x, 0)$ and fails for $x < 0$ (e.g. $x = -1$);
  the correct identity is $\min(x, 0) = (x - |x|)/2$. Both the counterexample
  `not_forall_min_zero_eq_add_abs_div_two` and the repaired identity `min_zero_eq_sub_abs_div_two`
  are proved below, and `isHingeFunction_iff_isMinHingeFunction` holds via the repaired identity.
-/

public section

open Set

namespace Papers.arxiv_2503_13512

section HingeFunctions

private theorem continuousAffineMap_sum_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → E →ᴬ[ℝ] ℝ) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem continuousAffineMap_decomp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ᴬ[ℝ] ℝ) (x : E) :
    L x = L.contLinear x + L 0 := by
  have h := congrFun L.decomp x
  simpa only [Pi.add_apply, Function.const_apply] using h

private theorem sum_fin_get {α : Type*} (Ls : List α) (f : α → ℝ) :
    (∑ i : Fin Ls.length, f Ls[i]) = (Ls.map f).sum := by
  induction Ls with
  | nil => simp
  | cons a Ls ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun i : Fin (Ls.length + 1) => f (a :: Ls)[i])

/-- An explicit representation of a hinge function on `E` as a base continuous affine map plus
a list of valley absolute-value terms minus a list of mountain absolute-value terms. -/
@[ext]
structure HingeRepr (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The base continuous affine part (skip connection plus constant bias). -/
  base : E →ᴬ[ℝ] ℝ
  /-- The affine functions contributing `+ |L x|` (valleys). -/
  valleys : List (E →ᴬ[ℝ] ℝ)
  /-- The affine functions contributing `- |L x|` (mountains). -/
  mountains : List (E →ᴬ[ℝ] ℝ)

/-- The zero hinge representation. -/
def HingeRepr.zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : HingeRepr E :=
  ⟨0, [], []⟩

/-- A constant hinge representation. -/
def HingeRepr.const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) : HingeRepr E :=
  ⟨ContinuousAffineMap.const ℝ E c, [], []⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace HingeRepr

/-- Evaluate a hinge representation at a point `x : E`. -/
def eval (r : HingeRepr E) (x : E) : ℝ :=
  r.base x + (r.valleys.map fun L => |L x|).sum - (r.mountains.map fun L => |L x|).sum

/-- Definitional unfolding of `HingeRepr.eval`. -/
theorem eval_def (r : HingeRepr E) :
    r.eval = fun x =>
      r.base x + (r.valleys.map fun L => |L x|).sum - (r.mountains.map fun L => |L x|).sum := by
  funext x; rw [eval]

/-- Pointwise evaluation formula for a hinge representation. -/
theorem eval_apply (r : HingeRepr E) (x : E) :
    r.eval x =
      r.base x + (r.valleys.map fun L => |L x|).sum - (r.mountains.map fun L => |L x|).sum := by
  rw [eval]

/-- Evaluation of a hinge representation constructed from components. -/
@[simp]
theorem eval_mk (b : E →ᴬ[ℝ] ℝ) (v m : List (E →ᴬ[ℝ] ℝ)) (x : E) :
    (HingeRepr.mk b v m).eval x =
      b x + (v.map fun L => |L x|).sum - (m.map fun L => |L x|).sum := by
  rw [eval]

/-- A hinge representation evaluates to a continuous function. -/
theorem continuous_eval (r : HingeRepr E) : Continuous r.eval := by
  have hsum : ∀ Ls : List (E →ᴬ[ℝ] ℝ), Continuous fun x => (Ls.map fun L => |L x|).sum := by
    intro Ls
    induction Ls with
    | nil => simpa using continuous_const
    | cons L Ls ih =>
      simp only [List.map_cons, List.sum_cons]
      exact L.continuous.abs.add ih
  rw [eval_def]
  exact (r.base.continuous.add (hsum r.valleys)).sub (hsum r.mountains)

/-- The zero hinge representation evaluates to zero. -/
@[simp] theorem eval_zero (x : E) : (HingeRepr.zero E).eval x = 0 := by rw [zero, eval_mk]; simp

/-- A constant hinge representation evaluates to the constant. -/
@[simp] theorem eval_const (c : ℝ) (x : E) : (HingeRepr.const E c).eval x = c := by
  rw [const, eval_mk]; simp

/-- A hinge representation for a single continuous affine map. -/
def ofAffine (L : E →ᴬ[ℝ] ℝ) : HingeRepr E := ⟨L, [], []⟩

/-- Evaluation of `HingeRepr.ofAffine`. -/
@[simp] theorem eval_ofAffine (L : E →ᴬ[ℝ] ℝ) (x : E) : (HingeRepr.ofAffine L).eval x = L x := by
  rw [ofAffine, eval_mk]; simp

/-- A hinge representation for `|L x|`. -/
def ofAbs (L : E →ᴬ[ℝ] ℝ) : HingeRepr E := ⟨0, [L], []⟩

/-- Evaluation of `HingeRepr.ofAbs`. -/
@[simp] theorem eval_ofAbs (L : E →ᴬ[ℝ] ℝ) (x : E) : (HingeRepr.ofAbs L).eval x = |L x| := by
  rw [ofAbs, eval_mk]; simp

/-- Sum of two hinge representations. -/
def add (r₁ r₂ : HingeRepr E) : HingeRepr E :=
  ⟨r₁.base + r₂.base, r₁.valleys ++ r₂.valleys, r₁.mountains ++ r₂.mountains⟩

/-- Evaluation of the sum of two hinge representations. -/
@[simp]
theorem eval_add (r₁ r₂ : HingeRepr E) (x : E) :
    (r₁.add r₂).eval x = r₁.eval x + r₂.eval x := by
  rw [add]; simp only [eval_apply, ContinuousAffineMap.add_apply, List.map_append, List.sum_append]
  ring

/-- Negation of a hinge representation, exchanging valleys and mountains. -/
def neg (r : HingeRepr E) : HingeRepr E := ⟨-r.base, r.mountains, r.valleys⟩

/-- Evaluation of the negation of a hinge representation. -/
@[simp]
theorem eval_neg (r : HingeRepr E) (x : E) : r.neg.eval x = -r.eval x := by
  rw [neg]; simp only [eval_apply, ContinuousAffineMap.neg_apply]; ring

/-- Difference of two hinge representations. -/
def sub (r₁ r₂ : HingeRepr E) : HingeRepr E := r₁.add r₂.neg

/-- Evaluation of the difference of two hinge representations. -/
@[simp]
theorem eval_sub (r₁ r₂ : HingeRepr E) (x : E) :
    (r₁.sub r₂).eval x = r₁.eval x - r₂.eval x := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

/-- Scalar multiplication of a hinge representation by a real number. -/
noncomputable def smul (c : ℝ) (r : HingeRepr E) : HingeRepr E := by
  classical
  exact if 0 ≤ c then ⟨c • r.base, r.valleys.map (c • ·), r.mountains.map (c • ·)⟩
  else ⟨c • r.base, r.mountains.map ((-c) • ·), r.valleys.map ((-c) • ·)⟩

private theorem sum_map_abs_smul {c : ℝ} (hc : 0 ≤ c) (Ls : List (E →ᴬ[ℝ] ℝ)) (x : E) :
    ((Ls.map (c • ·)).map fun L => |L x|).sum = c * (Ls.map fun L => |L x|).sum := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.sum_cons, ContinuousAffineMap.smul_apply, smul_eq_mul,
      abs_mul, abs_of_nonneg hc, ih, mul_add]

/-- Evaluation of a scalar multiple of a hinge representation. -/
@[simp]
theorem eval_smul (c : ℝ) (r : HingeRepr E) (x : E) :
    (r.smul c).eval x = c * r.eval x := by
  classical
  rw [smul]
  split_ifs with hc
  · simp only [eval_apply, ContinuousAffineMap.smul_apply, smul_eq_mul, sum_map_abs_smul hc]; ring
  · have hneg : 0 ≤ -c := by linarith
    simp only [eval_apply, ContinuousAffineMap.smul_apply, smul_eq_mul, sum_map_abs_smul hneg]; ring

/-- Pullback of a hinge representation along a continuous affine map. -/
def comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : HingeRepr F) (A : E →ᴬ[ℝ] F) : HingeRepr E :=
  ⟨r.base.comp A, r.valleys.map (·.comp A), r.mountains.map (·.comp A)⟩

/-- Evaluation of a pulled-back hinge representation. -/
@[simp]
theorem eval_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : HingeRepr F) (A : E →ᴬ[ℝ] F) (x : E) :
    (r.comp A).eval x = r.eval (A x) := by
  rw [comp]; simp only [eval_apply, ContinuousAffineMap.comp_apply, List.map_map]; rfl

private noncomputable def stripConstList :
    List (E →ᴬ[ℝ] ℝ) → ℝ × List (E →ᴬ[ℝ] ℝ)
  | [] => (0, [])
  | L :: Ls => by
    classical
    let res := stripConstList Ls
    exact if L.contLinear = 0 then (|L 0| + res.1, res.2) else (res.1, L :: res.2)

private theorem stripConstList_sum (Ls : List (E →ᴬ[ℝ] ℝ)) (x : E) :
    (stripConstList Ls).1 + ((stripConstList Ls).2.map fun L => |L x|).sum =
      (Ls.map fun L => |L x|).sum := by
  induction Ls with
  | nil => simp [stripConstList]
  | cons L Ls ih =>
    classical
    dsimp [stripConstList]
    split_ifs with hL
    · have hLx : L x = L 0 := by simpa [hL] using continuousAffineMap_decomp_apply L x
      rw [List.map_cons, List.sum_cons, hLx, add_assoc, ih]
    · simp only [List.map_cons, List.sum_cons]; linarith

private theorem mem_stripConstList_snd (Ls : List (E →ᴬ[ℝ] ℝ)) (L : E →ᴬ[ℝ] ℝ) :
    L ∈ (stripConstList Ls).2 ↔ L ∈ Ls ∧ L.contLinear ≠ 0 := by
  induction Ls with
  | nil => simp [stripConstList]
  | cons M Ls ih =>
    classical
    dsimp [stripConstList]
    split_ifs with hM <;> simp only [List.mem_cons, ih]
    · exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => absurd (h ▸ hM) h2), h2⟩⟩
    · exact ⟨fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ hM⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
        fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hm => Or.inr ⟨hm, h2⟩)⟩

/-- Strip constant affine terms (`L.contLinear = 0`) from the valleys and mountains of `r`
by absorbing their constant absolute values into `r.base`. -/
noncomputable def nonconst (r : HingeRepr E) : HingeRepr E :=
  ⟨r.base + ContinuousAffineMap.const ℝ E
      ((stripConstList r.valleys).1 - (stripConstList r.mountains).1),
    (stripConstList r.valleys).2, (stripConstList r.mountains).2⟩

/-- Stripping constant terms preserves pointwise evaluation. -/
@[simp]
theorem eval_nonconst (r : HingeRepr E) (x : E) : r.nonconst.eval x = r.eval x := by
  have hv := stripConstList_sum r.valleys x
  have hm := stripConstList_sum r.mountains x
  rw [nonconst]
  simp only [eval_apply, ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
    Function.const_apply]
  linarith

/-- Stripping constant terms preserves the evaluated function. -/
theorem nonconst_eval (r : HingeRepr E) : r.nonconst.eval = r.eval := funext r.eval_nonconst

/-- Every valley remaining in `r.nonconst` has nonzero linear part. -/
theorem nonconst_valleys_contLinear_ne_zero (r : HingeRepr E) {L : E →ᴬ[ℝ] ℝ}
    (hL : L ∈ r.nonconst.valleys) : L.contLinear ≠ 0 :=
  ((mem_stripConstList_snd r.valleys L).mp (by rw [nonconst] at hL; exact hL)).2

/-- Every mountain remaining in `r.nonconst` has nonzero linear part. -/
theorem nonconst_mountains_contLinear_ne_zero (r : HingeRepr E) {L : E →ᴬ[ℝ] ℝ}
    (hL : L ∈ r.nonconst.mountains) : L.contLinear ≠ 0 :=
  ((mem_stripConstList_snd r.mountains L).mp (by rw [nonconst] at hL; exact hL)).2

/-- Membership characterization for valleys of `r.nonconst`. -/
theorem mem_nonconst_valleys_iff (r : HingeRepr E) (L : E →ᴬ[ℝ] ℝ) :
    L ∈ r.nonconst.valleys ↔ L ∈ r.valleys ∧ L.contLinear ≠ 0 := by
  rw [nonconst]; exact mem_stripConstList_snd r.valleys L

/-- Membership characterization for mountains of `r.nonconst`. -/
theorem mem_nonconst_mountains_iff (r : HingeRepr E) (L : E →ᴬ[ℝ] ℝ) :
    L ∈ r.nonconst.mountains ↔ L ∈ r.mountains ∧ L.contLinear ≠ 0 := by
  rw [nonconst]; exact mem_stripConstList_snd r.mountains L

/-- Stripping constant terms preserves the linear part of `r.base`. -/
theorem nonconst_base_contLinear (r : HingeRepr E) :
    r.nonconst.base.contLinear = r.base.contLinear := by
  rw [nonconst]; simp [ContinuousAffineMap.add_contLinear, ContinuousAffineMap.const_contLinear]

end HingeRepr

/-- A function `h : E → ℝ` is a *hinge function* if it is realized by some `HingeRepr E`,
i.e. `h(x) = L₀(x) + ∑ |Lᵢ(x)| - ∑ |Mⱼ(x)|` for continuous affine maps `L₀, Lᵢ, Mⱼ`. -/
def IsHingeFunction (h : E → ℝ) : Prop := ∃ r : HingeRepr E, r.eval = h

/-- Definitional characterization of `IsHingeFunction`. -/
theorem isHingeFunction_def (h : E → ℝ) :
    IsHingeFunction h ↔ ∃ r : HingeRepr E, r.eval = h := Iff.rfl

/-- Characterization of `IsHingeFunction` in terms of `HingeRepr`. -/
@[simp, grind =]
theorem isHingeFunction_iff_hingeRepr (h : E → ℝ) :
    IsHingeFunction h ↔ ∃ r : HingeRepr E, r.eval = h := Iff.rfl

/-- Every `HingeRepr` evaluates to a hinge function. -/
theorem HingeRepr.isHingeFunction_eval (r : HingeRepr E) : IsHingeFunction r.eval := ⟨r, rfl⟩

/-- `Fin`-indexed characterization of hinge functions as `L₀ x + ∑ |L₁ i x| - ∑ |L₂ j x|`. -/
theorem isHingeFunction_iff_fin {h : E → ℝ} :
    IsHingeFunction h ↔
      ∃ (s t : ℕ) (L₀ : E →ᴬ[ℝ] ℝ) (L₁ : Fin s → E →ᴬ[ℝ] ℝ) (L₂ : Fin t → E →ᴬ[ℝ] ℝ),
        ∀ x, h x = L₀ x + (∑ i, |L₁ i x|) - (∑ j, |L₂ j x|) := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.valleys.length, r.mountains.length, r.base,
      fun i => r.valleys[i], fun j => r.mountains[j], fun x => ?_⟩
    rw [HingeRepr.eval_apply, ← sum_fin_get r.valleys (fun L => |L x|),
      ← sum_fin_get r.mountains (fun L => |L x|)]
  · rintro ⟨s, t, L₀, L₁, L₂, hh⟩
    refine ⟨⟨L₀, List.ofFn L₁, List.ofFn L₂⟩, funext fun x => ?_⟩
    simp [List.map_ofFn, List.sum_ofFn, hh x]

/-- Min-form hinge function predicate: `L₀ x + ∑ min (L₁ i x) 0 - ∑ min (L₂ j x) 0`. -/
def IsMinHingeFunction (h : E → ℝ) : Prop :=
  ∃ (s t : ℕ) (L₀ : E →ᴬ[ℝ] ℝ) (L₁ : Fin s → E →ᴬ[ℝ] ℝ) (L₂ : Fin t → E →ᴬ[ℝ] ℝ),
    ∀ x, h x = L₀ x + (∑ i, min (L₁ i x) 0) - (∑ j, min (L₂ j x) 0)

/-- Definitional characterization of `IsMinHingeFunction`. -/
theorem isMinHingeFunction_def (h : E → ℝ) :
    IsMinHingeFunction h ↔
      ∃ (s t : ℕ) (L₀ : E →ᴬ[ℝ] ℝ) (L₁ : Fin s → E →ᴬ[ℝ] ℝ) (L₂ : Fin t → E →ᴬ[ℝ] ℝ),
        ∀ x, h x = L₀ x + (∑ i, min (L₁ i x) 0) - (∑ j, min (L₂ j x) 0) := Iff.rfl

/-- Max-form hinge function predicate: `L₀ x + ∑ max (L₁ i x) 0 - ∑ max (L₂ j x) 0`. -/
def IsMaxHingeFunction (h : E → ℝ) : Prop :=
  ∃ (s t : ℕ) (L₀ : E →ᴬ[ℝ] ℝ) (L₁ : Fin s → E →ᴬ[ℝ] ℝ) (L₂ : Fin t → E →ᴬ[ℝ] ℝ),
    ∀ x, h x = L₀ x + (∑ i, max (L₁ i x) 0) - (∑ j, max (L₂ j x) 0)

/-- Definitional characterization of `IsMaxHingeFunction`. -/
theorem isMaxHingeFunction_def (h : E → ℝ) :
    IsMaxHingeFunction h ↔
      ∃ (s t : ℕ) (L₀ : E →ᴬ[ℝ] ℝ) (L₁ : Fin s → E →ᴬ[ℝ] ℝ) (L₂ : Fin t → E →ᴬ[ℝ] ℝ),
        ∀ x, h x = L₀ x + (∑ i, max (L₁ i x) 0) - (∑ j, max (L₂ j x) 0) := Iff.rfl

/-- Corrected identity relating `min x 0` and `|x|`: `min x 0 = (x - |x|) / 2`. -/
theorem min_zero_eq_sub_abs_div_two (x : ℝ) : min x 0 = (x - |x|) / 2 := by
  rcases le_total x 0 with hx | hx
  · rw [min_eq_left hx, abs_of_nonpos hx]; ring
  · rw [min_eq_right hx, abs_of_nonneg hx]; ring

/-- Identity relating `max x 0` and `|x|`: `max x 0 = (x + |x|) / 2`. -/
theorem max_zero_eq_add_abs_div_two (x : ℝ) : max x 0 = (x + |x|) / 2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring

/-- Counterexample showing that `min x 0 = (|x| + x) / 2` fails for negative `x` (such as `-1`),
where `(|x| + x) / 2` instead equals `max x 0`. -/
theorem not_forall_min_zero_eq_add_abs_div_two : ¬ ∀ x : ℝ, min x 0 = (|x| + x) / 2 := by
  intro h; have h1 := h (-1); norm_num at h1

private theorem abs_eq_sub_two_min (u : ℝ) : |u| = u - min ((2 : ℝ) * u) 0 := by
  rw [min_zero_eq_sub_abs_div_two, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

private theorem abs_eq_two_max_sub (u : ℝ) : |u| = max ((2 : ℝ) * u) 0 - u := by
  rw [max_zero_eq_add_abs_div_two, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

private theorem min_eq_half_sub_abs (u : ℝ) :
    min u 0 = (1 / 2 : ℝ) * u - |(1 / 2 : ℝ) * u| := by
  rw [min_zero_eq_sub_abs_div_two, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring

private theorem max_eq_half_add_abs (u : ℝ) :
    max u 0 = (1 / 2 : ℝ) * u + |(1 / 2 : ℝ) * u| := by
  rw [max_zero_eq_add_abs_div_two, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring

/-- A function is a hinge function if and only if it is a min-form hinge function. -/
theorem isHingeFunction_iff_isMinHingeFunction {h : E → ℝ} :
    IsHingeFunction h ↔ IsMinHingeFunction h := by
  rw [isHingeFunction_iff_fin, isMinHingeFunction_def]
  constructor
  · rintro ⟨s, t, L₀, L₁, L₂, hh⟩
    refine ⟨t, s, L₀ + (∑ i, L₁ i) - (∑ j, L₂ j),
      fun j => (2 : ℝ) • L₂ j, fun i => (2 : ℝ) • L₁ i, fun x => ?_⟩
    simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
      continuousAffineMap_sum_apply, ContinuousAffineMap.smul_apply, smul_eq_mul]
    rw [hh x]; simp_rw [abs_eq_sub_two_min, Finset.sum_sub_distrib]; ring
  · rintro ⟨s, t, L₀, L₁, L₂, hh⟩
    refine ⟨t, s, L₀ + ((1 / 2 : ℝ) • ∑ i, L₁ i) - ((1 / 2 : ℝ) • ∑ j, L₂ j),
      fun j => (1 / 2 : ℝ) • L₂ j, fun i => (1 / 2 : ℝ) • L₁ i, fun x => ?_⟩
    simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
      ContinuousAffineMap.smul_apply, continuousAffineMap_sum_apply, smul_eq_mul]
    rw [hh x]; simp_rw [min_eq_half_sub_abs, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- A function is a hinge function if and only if it is a max-form hinge function. -/
theorem isHingeFunction_iff_isMaxHingeFunction {h : E → ℝ} :
    IsHingeFunction h ↔ IsMaxHingeFunction h := by
  rw [isHingeFunction_iff_fin, isMaxHingeFunction_def]
  constructor
  · rintro ⟨s, t, L₀, L₁, L₂, hh⟩
    refine ⟨s, t, L₀ - (∑ i, L₁ i) + (∑ j, L₂ j),
      fun i => (2 : ℝ) • L₁ i, fun j => (2 : ℝ) • L₂ j, fun x => ?_⟩
    simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.sub_apply,
      continuousAffineMap_sum_apply, ContinuousAffineMap.smul_apply, smul_eq_mul]
    rw [hh x]; simp_rw [abs_eq_two_max_sub, Finset.sum_sub_distrib]; ring
  · rintro ⟨s, t, L₀, L₁, L₂, hh⟩
    refine ⟨s, t, L₀ + ((1 / 2 : ℝ) • ∑ i, L₁ i) - ((1 / 2 : ℝ) • ∑ j, L₂ j),
      fun i => (1 / 2 : ℝ) • L₁ i, fun j => (1 / 2 : ℝ) • L₂ j, fun x => ?_⟩
    simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
      ContinuousAffineMap.smul_apply, continuousAffineMap_sum_apply, smul_eq_mul]
    rw [hh x]; simp_rw [max_eq_half_add_abs, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private noncomputable def euclideanAffine {d : ℕ} (w : Fin d → ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ :=
  (∑ j : Fin d, w j • PiLp.proj 2 (fun _ : Fin d => ℝ) j).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) c

private theorem euclideanAffine_apply {d : ℕ} (w : Fin d → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanAffine w c x = (∑ j, w j * x j) + c := by
  simp [euclideanAffine, PiLp.proj_apply]

private theorem euclidean_continuousAffineMap_eq {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    L x = (∑ j, L.contLinear (EuclideanSpace.single j 1) * x j) + L 0 := by
  have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hlin : L.contLinear x = ∑ j, L.contLinear (EuclideanSpace.single j 1) * x j := by
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [continuousAffineMap_decomp_apply L x, hlin]

/-- On `EuclideanSpace ℝ (Fin d)`, hinge functions are precisely the functions realized by a
one-hidden-layer ReLU neural network with skip connection
(`TauCeti.Neuromanifold.reluActivation`). -/
theorem isHingeFunction_iff_exists_relu_skip {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHingeFunction h ↔
      ∃ (k : ℕ) (W : Fin k → Fin d → ℝ) (b : Fin k → ℝ) (a : Fin k → ℝ)
        (w₀ : Fin d → ℝ) (c : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin d),
          h x = (∑ j, w₀ j * x j) + c +
            ∑ i, a i * TauCeti.Neuromanifold.reluActivation ()
              (fun m => (∑ j, W m j * x j) + b m) i := by
  constructor
  · intro hh
    rw [isHingeFunction_iff_isMaxHingeFunction] at hh
    obtain ⟨s, t, L₀, L₁, L₂, hmax⟩ := hh
    refine ⟨s + t,
      Fin.addCases (fun i j => (L₁ i).contLinear (EuclideanSpace.single j 1))
        (fun i j => (L₂ i).contLinear (EuclideanSpace.single j 1)),
      Fin.addCases (fun i => L₁ i 0) (fun i => L₂ i 0),
      Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)),
      fun j => L₀.contLinear (EuclideanSpace.single j 1),
      L₀ 0, fun x => ?_⟩
    simp only [TauCeti.Neuromanifold.reluActivation_apply]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, one_mul, neg_one_mul]
    have hL₁ : ∀ i,
        max 0 ((∑ j, (L₁ i).contLinear (EuclideanSpace.single j 1) * x j) + L₁ i 0) =
          max (L₁ i x) 0 := fun i => by
      rw [← euclidean_continuousAffineMap_eq (L₁ i) x, max_comm]
    have hL₂ : ∀ j,
        max 0 ((∑ k, (L₂ j).contLinear (EuclideanSpace.single k 1) * x k) + L₂ j 0) =
          max (L₂ j x) 0 := fun j => by
      rw [← euclidean_continuousAffineMap_eq (L₂ j) x, max_comm]
    simp_rw [hL₁, hL₂]
    rw [← euclidean_continuousAffineMap_eq L₀ x, hmax x, Finset.sum_neg_distrib]
    ring
  · rintro ⟨k, W, b, a, w₀, c, hrelu⟩
    rw [isHingeFunction_iff_fin]
    let L : Fin k → EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ :=
      fun i => ((a i / 2 : ℝ) • euclideanAffine (W i) (b i))
    refine ⟨k, k, euclideanAffine w₀ c + ∑ i, L i,
      fun i => if 0 ≤ a i then L i else 0,
      fun i => if a i < 0 then -L i else 0, fun x => ?_⟩
    have hterm : ∀ i : Fin k,
        a i * max 0 ((∑ j, W i j * x j) + b i) =
          L i x + |(if 0 ≤ a i then L i else 0) x| - |(if a i < 0 then -L i else 0) x| := by
      intro i
      set u := (∑ j, W i j * x j) + b i
      have hLu : L i x = (a i / 2) * u := by simp [L, euclideanAffine_apply, u]
      have hmax : max 0 u = (u + |u|) / 2 := by rw [max_comm, max_zero_eq_add_abs_div_two]
      rw [hmax, hLu]
      by_cases ha : 0 ≤ a i
      · have hn : ¬ a i < 0 := not_lt.mpr ha
        simp only [ha, hn, ↓reduceIte, ContinuousAffineMap.zero_apply, abs_zero, sub_zero, hLu,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ a i / 2)]; ring
      · have ha' : a i < 0 := lt_of_not_ge ha
        simp only [ha, ha', ↓reduceIte, ContinuousAffineMap.zero_apply, abs_zero, add_zero,
          ContinuousAffineMap.neg_apply, abs_neg, hLu, abs_mul,
          abs_of_neg (by linarith : a i / 2 < 0)]; ring
    simp only [TauCeti.Neuromanifold.reluActivation_apply] at hrelu
    rw [hrelu x]; simp_rw [hterm]
    simp only [ContinuousAffineMap.add_apply, continuousAffineMap_sum_apply, euclideanAffine_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring

/-- The zero function is a hinge function. -/
theorem isHingeFunction_zero : IsHingeFunction (0 : E → ℝ) :=
  ⟨HingeRepr.zero E, funext HingeRepr.eval_zero⟩

/-- Every constant function is a hinge function. -/
theorem isHingeFunction_const (c : ℝ) : IsHingeFunction (fun _ : E => c) :=
  ⟨HingeRepr.const E c, funext (HingeRepr.eval_const c)⟩

/-- Every continuous affine map is a hinge function. -/
theorem isHingeFunction_continuousAffineMap (L : E →ᴬ[ℝ] ℝ) : IsHingeFunction (L : E → ℝ) :=
  ⟨HingeRepr.ofAffine L, funext (HingeRepr.eval_ofAffine L)⟩

/-- The absolute value of a continuous affine map is a hinge function. -/
theorem isHingeFunction_abs_continuousAffineMap (L : E →ᴬ[ℝ] ℝ) :
    IsHingeFunction (fun x => |L x|) :=
  ⟨HingeRepr.ofAbs L, funext (HingeRepr.eval_ofAbs L)⟩

/-- The sum of two hinge functions is a hinge function. -/
theorem IsHingeFunction.add {f g : E → ℝ} (hf : IsHingeFunction f) (hg : IsHingeFunction g) :
    IsHingeFunction (f + g) := by
  obtain ⟨r₁, rfl⟩ := hf; obtain ⟨r₂, rfl⟩ := hg
  exact ⟨r₁.add r₂, funext (HingeRepr.eval_add r₁ r₂)⟩

/-- The negation of a hinge function is a hinge function. -/
theorem IsHingeFunction.neg {f : E → ℝ} (hf : IsHingeFunction f) : IsHingeFunction (-f) := by
  obtain ⟨r, rfl⟩ := hf; exact ⟨r.neg, funext (HingeRepr.eval_neg r)⟩

/-- The difference of two hinge functions is a hinge function. -/
theorem IsHingeFunction.sub {f g : E → ℝ} (hf : IsHingeFunction f) (hg : IsHingeFunction g) :
    IsHingeFunction (f - g) := by
  obtain ⟨r₁, rfl⟩ := hf; obtain ⟨r₂, rfl⟩ := hg
  exact ⟨r₁.sub r₂, funext (HingeRepr.eval_sub r₁ r₂)⟩

/-- A real scalar multiple of a hinge function is a hinge function. -/
theorem IsHingeFunction.smul (c : ℝ) {f : E → ℝ} (hf : IsHingeFunction f) :
    IsHingeFunction (c • f) := by
  obtain ⟨r, rfl⟩ := hf; exact ⟨r.smul c, funext (HingeRepr.eval_smul c r)⟩

/-- Precomposing a hinge function with a continuous affine map yields a hinge function. -/
theorem IsHingeFunction.comp_continuousAffineMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} (hf : IsHingeFunction f) (A : E →ᴬ[ℝ] F) :
    IsHingeFunction (f ∘ A) := by
  obtain ⟨r, rfl⟩ := hf; exact ⟨r.comp A, funext (HingeRepr.eval_comp r A)⟩

/-- Every hinge function is continuous. -/
theorem IsHingeFunction.continuous {h : E → ℝ} (hh : IsHingeFunction h) : Continuous h := by
  obtain ⟨r, rfl⟩ := hh; exact r.continuous_eval

/-- Every hinge function has a hinge representation whose valleys and mountains all have nonzero
linear part. -/
theorem IsHingeFunction.exists_nonconst_hingeRepr {h : E → ℝ} (hh : IsHingeFunction h) :
    ∃ r : HingeRepr E, r.eval = h ∧
      (∀ L ∈ r.valleys, L.contLinear ≠ 0) ∧ (∀ L ∈ r.mountains, L.contLinear ≠ 0) := by
  obtain ⟨r, rfl⟩ := hh
  exact ⟨r.nonconst, r.nonconst_eval, fun _ => r.nonconst_valleys_contLinear_ne_zero,
    fun _ => r.nonconst_mountains_contLinear_ne_zero⟩

end HingeFunctions

section PiecewiseAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isPiecewiseAffineOn_list_abs (Ls : List (E →ᴬ[ℝ] ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x => (Ls.map fun L => |L x|).sum) Set.univ := by
  induction Ls with
  | nil =>
    convert TauCeti.isPiecewiseAffineOn_zero (E := E) (F := ℝ) Set.univ using 1
    ext x; simp
  | cons L Ls ih =>
    have hL : TauCeti.IsPiecewiseAffineOn (fun x => |L x|) Set.univ :=
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap L Set.univ).abs
    convert hL.add ih using 1
    ext x; simp

/-- Every hinge function is globally piecewise affine in the sense of
`TauCeti.IsPiecewiseAffineOn`. -/
theorem IsHingeFunction.isPiecewiseAffineOn {h : E → ℝ} (hh : IsHingeFunction h) :
    TauCeti.IsPiecewiseAffineOn h Set.univ := by
  obtain ⟨r, rfl⟩ := hh
  rw [HingeRepr.eval_def]
  have hbase := TauCeti.isPiecewiseAffineOn_continuousAffineMap r.base Set.univ
  have hv := isPiecewiseAffineOn_list_abs r.valleys
  have hm := isPiecewiseAffineOn_list_abs r.mountains
  convert (hbase.add hv).sub hm using 1

end PiecewiseAffine

section PolytopalSetsAndCones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An *open polyhedron* in `E` is the solution set of finitely many strict continuous affine
inequalities `g i x < 0`. -/
def IsOpenPolyhedron (Q : Set E) : Prop :=
  ∃ (n : ℕ) (g : Fin n → E →ᴬ[ℝ] ℝ), Q = {x | ∀ i, g i x < 0}

/-- Definitional characterization of `IsOpenPolyhedron`. -/
theorem isOpenPolyhedron_def (Q : Set E) :
    IsOpenPolyhedron Q ↔ ∃ (n : ℕ) (g : Fin n → E →ᴬ[ℝ] ℝ), Q = {x | ∀ i, g i x < 0} := Iff.rfl

/-- An arbitrary finite intersection of strict affine half-spaces is an open polyhedron. -/
theorem isOpenPolyhedron_setOf_forall {ι : Type*} [Finite ι] (g : ι → E →ᴬ[ℝ] ℝ) :
    IsOpenPolyhedron {x : E | ∀ i, g i x < 0} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, g ∘ e.symm, by simp [e.symm.forall_congr_left]⟩

/-- The empty set is an open polyhedron. -/
theorem isOpenPolyhedron_empty : IsOpenPolyhedron (∅ : Set E) := ⟨1, fun _ => 0, by ext x; simp⟩

/-- The whole space is an open polyhedron. -/
theorem isOpenPolyhedron_univ : IsOpenPolyhedron (Set.univ : Set E) :=
  ⟨0, Fin.elim0, by ext x; simp⟩

/-- Every open polyhedron is open. -/
theorem IsOpenPolyhedron.isOpen {Q : Set E} (hQ : IsOpenPolyhedron Q) : IsOpen Q := by
  obtain ⟨n, g, rfl⟩ := hQ
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (g i).continuous continuous_const

/-- Every open polyhedron is convex. -/
theorem IsOpenPolyhedron.convex {Q : Set E} (hQ : IsOpenPolyhedron Q) : Convex ℝ Q := by
  obtain ⟨n, g, rfl⟩ := hQ
  rw [Set.ofPred_forall]
  exact convex_iInter fun i => (convex_Iio 0).affine_preimage (g i).toAffineMap

/-- The intersection of two open polyhedra is an open polyhedron. -/
theorem IsOpenPolyhedron.inter {Q₁ Q₂ : Set E} (h₁ : IsOpenPolyhedron Q₁)
    (h₂ : IsOpenPolyhedron Q₂) : IsOpenPolyhedron (Q₁ ∩ Q₂) := by
  obtain ⟨n₁, g₁, rfl⟩ := h₁; obtain ⟨n₂, g₂, rfl⟩ := h₂
  simpa [Sum.forall, Set.ofPred_and] using isOpenPolyhedron_setOf_forall (Sum.elim g₁ g₂)

/-- A *polytopal set* in `E` is a finite union of open polyhedra. -/
def IsPolytopalSet (P : Set E) : Prop :=
  ∃ (m : ℕ) (Q : Fin m → Set E), (∀ j, IsOpenPolyhedron (Q j)) ∧ P = ⋃ j, Q j

/-- Definitional characterization of `IsPolytopalSet`. -/
theorem isPolytopalSet_def (P : Set E) :
    IsPolytopalSet P ↔
      ∃ (m : ℕ) (Q : Fin m → Set E), (∀ j, IsOpenPolyhedron (Q j)) ∧ P = ⋃ j, Q j := Iff.rfl

/-- Any finite union of open polyhedra indexed by an arbitrary finite type is a polytopal set. -/
theorem isPolytopalSet_setOf_iUnion {ι : Type*} [Finite ι] (Q : ι → Set E)
    (hQ : ∀ j, IsOpenPolyhedron (Q j)) : IsPolytopalSet (⋃ j, Q j) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, Q ∘ e.symm, fun j => hQ _, ?_⟩
  ext x; simp [e.symm.exists_congr_left]

/-- Every polytopal set is open. -/
theorem IsPolytopalSet.isOpen {P : Set E} (hP : IsPolytopalSet P) : IsOpen P := by
  obtain ⟨m, Q, hQ, rfl⟩ := hP; exact isOpen_iUnion fun j => (hQ j).isOpen

/-- The empty set is a polytopal set. -/
theorem isPolytopalSet_empty : IsPolytopalSet (∅ : Set E) :=
  ⟨0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- The whole space is a polytopal set. -/
theorem isPolytopalSet_univ : IsPolytopalSet (Set.univ : Set E) :=
  ⟨1, fun _ => Set.univ, fun _ => isOpenPolyhedron_univ, (Set.iUnion_const Set.univ).symm⟩

/-- The union of two polytopal sets is a polytopal set. -/
theorem isPolytopalSet_union {P₁ P₂ : Set E} (h₁ : IsPolytopalSet P₁)
    (h₂ : IsPolytopalSet P₂) : IsPolytopalSet (P₁ ∪ P₂) := by
  obtain ⟨m₁, Q₁, hQ₁, rfl⟩ := h₁; obtain ⟨m₂, Q₂, hQ₂, rfl⟩ := h₂
  convert isPolytopalSet_setOf_iUnion (Sum.elim Q₁ Q₂) (Sum.rec hQ₁ hQ₂) using 1
  ext x; simp [Sum.exists]

/-- The intersection of two polytopal sets is a polytopal set. -/
theorem isPolytopalSet_inter {P₁ P₂ : Set E} (h₁ : IsPolytopalSet P₁)
    (h₂ : IsPolytopalSet P₂) : IsPolytopalSet (P₁ ∩ P₂) := by
  obtain ⟨m₁, Q₁, hQ₁, rfl⟩ := h₁; obtain ⟨m₂, Q₂, hQ₂, rfl⟩ := h₂
  convert isPolytopalSet_setOf_iUnion (fun p : Fin m₁ × Fin m₂ => Q₁ p.1 ∩ Q₂ p.2)
    (fun p => (hQ₁ p.1).inter (hQ₂ p.2)) using 1
  ext x; simp [Set.mem_iUnion, Prod.exists]

/-- A subset `C ⊆ E` is a *cone* if it is closed under positive scalar multiplication. -/
def IsCone (C : Set E) : Prop := ∀ ⦃p⦄, p ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → r • p ∈ C

/-- Definitional characterization of `IsCone`. -/
theorem isCone_def (C : Set E) :
    IsCone C ↔ ∀ ⦃p⦄, p ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → r • p ∈ C := Iff.rfl

/-- Simp/grind characterization of `IsCone`. -/
@[simp, grind =]
theorem isCone_iff (C : Set E) :
    IsCone C ↔ ∀ ⦃p⦄, p ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → r • p ∈ C := Iff.rfl

/-- A cone is closed under positive scaling. -/
theorem IsCone.smul {C : Set E} (hC : IsCone C) {p : E} (hp : p ∈ C) {r : ℝ} (hr : 0 < r) :
    r • p ∈ C := hC hp hr

/-- The empty set is a cone. -/
theorem isCone_empty : IsCone (∅ : Set E) := fun _ hp _ _ => hp.elim

/-- The whole space is a cone. -/
theorem isCone_univ : IsCone (Set.univ : Set E) := fun _ _ _ _ => Set.mem_univ _

/-- The union of two cones is a cone. -/
theorem IsCone.union {C₁ C₂ : Set E} (h₁ : IsCone C₁) (h₂ : IsCone C₂) : IsCone (C₁ ∪ C₂) :=
  fun _ hp _ hr => hp.elim (fun h => Or.inl (h₁ h hr)) (fun h => Or.inr (h₂ h hr))

/-- The intersection of two cones is a cone. -/
theorem IsCone.inter {C₁ C₂ : Set E} (h₁ : IsCone C₁) (h₂ : IsCone C₂) : IsCone (C₁ ∩ C₂) :=
  fun _ hp _ hr => ⟨h₁ hp.1 hr, h₂ hp.2 hr⟩

/-- A *polytopal cone* in `E` is a polytopal set that is also a cone. -/
def IsPolytopalCone (C : Set E) : Prop := IsPolytopalSet C ∧ IsCone C

/-- Definitional characterization of `IsPolytopalCone`. -/
theorem isPolytopalCone_def (C : Set E) :
    IsPolytopalCone C ↔ IsPolytopalSet C ∧ IsCone C := Iff.rfl

/-- Simp/grind characterization of `IsPolytopalCone`. -/
@[simp, grind =]
theorem isPolytopalCone_iff (C : Set E) :
    IsPolytopalCone C ↔ IsPolytopalSet C ∧ IsCone C := Iff.rfl

/-- The empty set is a polytopal cone. -/
theorem isPolytopalCone_empty : IsPolytopalCone (∅ : Set E) := ⟨isPolytopalSet_empty, isCone_empty⟩

/-- The whole space is a polytopal cone. -/
theorem isPolytopalCone_univ : IsPolytopalCone (Set.univ : Set E) :=
  ⟨isPolytopalSet_univ, isCone_univ⟩

/-- Every polytopal cone is a polytopal set. -/
theorem IsPolytopalCone.isPolytopalSet {C : Set E} (hC : IsPolytopalCone C) :
    IsPolytopalSet C := hC.1

/-- Every polytopal cone is a cone. -/
theorem IsPolytopalCone.isCone {C : Set E} (hC : IsPolytopalCone C) :
    IsCone C := hC.2

/-- A polytopal cone is open. -/
theorem IsPolytopalCone.isOpen {C : Set E} (hC : IsPolytopalCone C) : IsOpen C := hC.1.isOpen

/-- Any polytopal cone containing `0` must be the entire space `Set.univ`. -/
theorem IsPolytopalCone.eq_univ_of_zero_mem {C : Set E} (hC : IsPolytopalCone C)
    (h0 : (0 : E) ∈ C) : C = Set.univ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC.isOpen 0 h0
  refine Set.eq_univ_of_forall fun x => ?_
  let t : ℝ := r / (‖x‖ + 1)
  have ht : 0 < t := by positivity
  have htx : t • x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖x‖ + 1)]
    nlinarith [norm_nonneg x]
  simpa [inv_smul_smul₀ ht.ne'] using hC.2 (hball htx) (inv_pos.mpr ht)

/-- A proper polytopal cone does not contain `0`. -/
theorem IsPolytopalCone.notMem_zero {C : Set E} (hC : IsPolytopalCone C) (hne : C ≠ Set.univ) :
    (0 : E) ∉ C := fun h0 => hne (hC.eq_univ_of_zero_mem h0)

/-- Any proper polytopal cone `C ≠ Set.univ` is a finite union of nonempty-constraint open linear
cones `{x | ∀ i, ℓ i x < 0}` whose defining continuous linear functionals are all nonzero. -/
theorem IsPolytopalCone.exists_openLinearCones {C : Set E}
    (hC : IsPolytopalCone C) (hne : C ≠ Set.univ) :
    ∃ (m : ℕ) (L : Fin m → Σ n : ℕ, Fin n → (E →L[ℝ] ℝ)),
      (∀ j i, (L j).2 i ≠ 0) ∧ (∀ j, 0 < (L j).1) ∧
        C = ⋃ j, {x | ∀ i, (L j).2 i x < 0} := by
  classical
  have h0C : (0 : E) ∉ C := hC.notMem_zero hne
  obtain ⟨m₀, Q, hQ, hCeq⟩ := hC.1
  choose n g hg using hQ
  let good (j : Fin m₀) : Prop :=
    (∀ i, g j i 0 ≤ 0) ∧ (∀ i, g j i 0 = 0 → (g j i).contLinear ≠ 0)
  let Kept := {j : Fin m₀ // good j}
  let I (j : Kept) := {i : Fin (n j.1) // g j.1 i 0 = 0}
  let Lkept (j : Kept) : Σ k : ℕ, Fin k → (E →L[ℝ] ℝ) :=
    ⟨Fintype.card (I j), fun a => (g j.1 ((Fintype.equivFin (I j)).symm a).1).contLinear⟩
  obtain ⟨m, ⟨eK⟩⟩ := Finite.exists_equiv_fin Kept
  have hLkept : ∀ (jk : Kept) (a : Fin (Lkept jk).1),
      (Lkept jk).2 a = (g jk.1 ((Fintype.equivFin (I jk)).symm a).1).contLinear :=
    fun _ _ => rfl
  refine ⟨m, Lkept ∘ eK.symm, fun j a => ?_, fun j => ?_, ?_⟩
  · exact (eK.symm j).2.2 _ ((Fintype.equivFin (I (eK.symm j))).symm a).2
  · by_contra hk
    have hIempty : IsEmpty (I (eK.symm j)) :=
      Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hk)
    have h0mem : (0 : E) ∈ Q (eK.symm j).1 := by
      rw [hg]; intro i
      exact lt_of_le_of_ne ((eK.symm j).2.1 i) fun heq => hIempty.false ⟨i, heq⟩
    exact h0C (hCeq ▸ Set.mem_iUnion.mpr ⟨(eK.symm j).1, h0mem⟩)
  · ext x
    rw [hCeq]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j₀, hxQ⟩
      have hxC : x ∈ C := hCeq ▸ Set.mem_iUnion.mpr ⟨j₀, hxQ⟩
      have hray : ∀ k : ℕ, ∃ j : Fin m₀, (1 / ((k : ℝ) + 1)) • x ∈ Q j := fun k =>
        Set.mem_iUnion.mp (hCeq ▸ hC.2 hxC (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      choose f hf using hray
      obtain ⟨j, hjinf⟩ := Finite.exists_infinite_fiber f
      have hjset : (f ⁻¹' {j}).Infinite := Set.infinite_coe_iff.mp hjinf
      have hsmul_val : ∀ (j : Fin m₀) (i : Fin (n j)) (t : ℝ),
          g j i (t • x) = t * (g j i).contLinear x + g j i 0 := fun j i t => by
        rw [continuousAffineMap_decomp_apply (g j i) (t • x), map_smul, smul_eq_mul]
      have hj1 : ∀ i, g j i 0 ≤ 0 := fun i => by
        by_contra hc
        have hpos : 0 < g j i 0 := lt_of_not_ge hc
        obtain ⟨N, hN⟩ := exists_nat_gt (|(g j i).contLinear x| / g j i 0)
        obtain ⟨k, hkf, hNk⟩ := hjset.exists_gt N
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hkmem : (1 / ((k : ℝ) + 1)) • x ∈ Q j := by
          simpa [show f k = j from hkf] using hf k
        have hlt := (hg j ▸ hkmem) i
        rw [hsmul_val] at hlt
        have hNlt : |(g j i).contLinear x| / g j i 0 < (k : ℝ) + 1 :=
          hN.trans (by exact_mod_cast Nat.lt_succ_of_lt hNk)
        have hbound : |(g j i).contLinear x| / ((k : ℝ) + 1) < g j i 0 := by
          rw [div_lt_iff₀ hkpos]; rw [div_lt_iff₀ hpos] at hNlt; linarith
        have hneg : -(g j i 0) < (1 / ((k : ℝ) + 1)) * (g j i).contLinear x :=
          neg_lt_of_abs_lt (by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
            simpa [div_eq_mul_inv, mul_comm] using hbound)
        linarith
      have hjlin : ∀ i, g j i 0 = 0 → (g j i).contLinear x < 0 := fun i hi0 => by
        obtain ⟨k, hkf⟩ := hjset.nonempty
        have hkmem : (1 / ((k : ℝ) + 1)) • x ∈ Q j := by
          simpa [show f k = j from hkf] using hf k
        have hlt := (hg j ▸ hkmem) i
        rw [hsmul_val, hi0, add_zero] at hlt
        have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        nlinarith
      have hj2 : ∀ i, g j i 0 = 0 → (g j i).contLinear ≠ 0 := fun i hi0 hzero => by
        have hlt := hjlin i hi0; simp [hzero] at hlt
      let jk : Kept := ⟨j, ⟨hj1, hj2⟩⟩
      refine ⟨eK jk, ?_⟩
      change ∀ a : Fin (Lkept (eK.symm (eK jk))).1, (Lkept (eK.symm (eK jk))).2 a x < 0
      rw [eK.symm_apply_apply]
      intro a
      exact hjlin _ ((Fintype.equivFin (I jk)).symm a).2
    · rintro ⟨a, ha⟩
      let jk := eK.symm a
      have ha' : ∀ i : Fin (n jk.1), g jk.1 i 0 = 0 → (g jk.1 i).contLinear x < 0 := fun i hi0 =>
        by simpa [hLkept] using ha (Fintype.equivFin (I (eK.symm a)) ⟨i, hi0⟩)
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i : Fin (n jk.1),
          g jk.1 i (t • x) < 0 := by
        rw [Filter.eventually_all]; intro i
        have hd : ∀ t : ℝ, g jk.1 i (t • x) = t * (g jk.1 i).contLinear x + g jk.1 i 0 :=
          fun t => by rw [continuousAffineMap_decomp_apply, map_smul, smul_eq_mul]
        simp_rw [hd]
        rcases (jk.2.1 i).lt_or_eq with hlt | heq
        · have hcont : ContinuousAt (fun t : ℝ => t * (g jk.1 i).contLinear x + g jk.1 i 0) 0 :=
            ((continuous_id.mul continuous_const).add continuous_const).continuousAt
          exact (hcont.eventually_lt continuousAt_const (by simpa using hlt)).filter_mono
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rw [heq, add_zero]; exact mul_neg_of_pos_of_neg ht (ha' i heq)
      obtain ⟨t, htx, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
      have htpos : 0 < t := ht0
      have hmemC : t • x ∈ C := hCeq ▸ Set.mem_iUnion.mpr ⟨jk.1, by rw [hg]; exact htx⟩
      have hxC := hC.2 hmemC (inv_pos.mpr htpos)
      rw [inv_smul_smul₀ htpos.ne'] at hxC
      exact Set.mem_iUnion.mp (hCeq ▸ hxC)

/-- Any open set expressed as a finite union of open linear cones `{x | ∀ i, L j i x < 0}` has its
frontier contained in the union of the hyperplanes `{x | L j i x = 0}`. -/
theorem frontier_subset_iUnion_ker_of_eq_iUnion {C : Set E} (hopen : IsOpen C)
    {m : ℕ} (L : Fin m → Σ n : ℕ, Fin n → (E →L[ℝ] ℝ))
    (hC : C = ⋃ j, {x | ∀ i, (L j).2 i x < 0}) :
    frontier C ⊆ ⋃ j, ⋃ i, {x | (L j).2 i x = 0} := by
  intro x hx
  have hcl : x ∈ closure C := hx.1
  have hnot : x ∉ C := by
    have hnotint : x ∉ interior C := hx.2
    rwa [hopen.interior_eq] at hnotint
  rw [hC, closure_iUnion_of_finite] at hcl
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hcl
  have hclosed : IsClosed {y : E | ∀ i, (L j).2 i y ≤ 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le ((L j).2 i).continuous continuous_const
  have hle : ∀ i, (L j).2 i x ≤ 0 :=
    (hclosed.closure_subset_iff.mpr (fun y hy i => (hy i).le)) hj
  have hnotj : ¬ ∀ i, (L j).2 i x < 0 := fun h => hnot (hC ▸ Set.mem_iUnion.mpr ⟨j, h⟩)
  push Not at hnotj
  obtain ⟨i, hi⟩ := hnotj
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, le_antisymm (hle i) hi⟩⟩

/-- The frontier of any proper polytopal cone is covered by finitely many proper closed
hyperplanes `{x | L i x = 0}` with `L i ≠ 0`. -/
theorem IsPolytopalCone.exists_finite_ker_cover_frontier {C : Set E}
    (hC : IsPolytopalCone C) (hne : C ≠ Set.univ) :
    ∃ (k : ℕ) (L : Fin k → (E →L[ℝ] ℝ)),
      (∀ i, L i ≠ 0) ∧ frontier C ⊆ ⋃ i, {x | L i x = 0} := by
  obtain ⟨m, L, hLne, _, hCeq⟩ := hC.exists_openLinearCones hne
  let ι := Σ j : Fin m, Fin (L j).1
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨k, fun a => (L (e.symm a).1).2 (e.symm a).2, fun a => hLne _ _, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (frontier_subset_iUnion_ker_of_eq_iUnion hC.isOpen L hCeq hx)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hj
  refine Set.mem_iUnion.mpr ⟨e ⟨j, i⟩, ?_⟩
  change (L (e.symm (e ⟨j, i⟩)).1).2 (e.symm (e ⟨j, i⟩)).2 x = 0
  rw [e.symm_apply_apply]; exact hi

end PolytopalSetsAndCones

section PositivitySets

/-- The positivity set of `h : E → ℝ`, consisting of points where `h x > 0`. -/
def positivitySet {E : Type*} (h : E → ℝ) : Set E := {x | 0 < h x}

/-- Definitional unfolding of `positivitySet`. -/
theorem positivitySet_def {E : Type*} (h : E → ℝ) : positivitySet h = {x | 0 < h x} := by
  rw [positivitySet]

/-- Membership in the positivity set of `h`. -/
@[simp, grind =]
theorem mem_positivitySet_iff {E : Type*} (h : E → ℝ) (x : E) :
    x ∈ positivitySet h ↔ 0 < h x := by rw [positivitySet]; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive homogeneity of degree `1` makes the positivity set of `f` a cone. -/
theorem isCone_positivitySet_of_isPositivelyHomogeneous {f : E → ℝ}
    (hf : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) f) :
    IsCone (positivitySet f) := by
  intro p hp r hr
  rw [mem_positivitySet_iff, hf hr p, Real.rpow_one]
  exact mul_pos hr hp

/-- A subset `P ⊆ E` is a *positivity set* if it is `positivitySet h` for some hinge function
`h`. -/
def IsPositivitySet (P : Set E) : Prop := ∃ h, IsHingeFunction h ∧ positivitySet h = P

/-- Definitional unfolding of `IsPositivitySet`. -/
theorem isPositivitySet_def (P : Set E) :
    IsPositivitySet P ↔ ∃ h, IsHingeFunction h ∧ positivitySet h = P := Iff.rfl

/-- Simp/grind characterization of `IsPositivitySet`. -/
@[simp, grind =]
theorem isPositivitySet_iff (P : Set E) :
    IsPositivitySet P ↔ ∃ h, IsHingeFunction h ∧ positivitySet h = P := Iff.rfl

/-- The positivity set of a hinge function is a positivity set. -/
theorem IsHingeFunction.isPositivitySet_positivitySet {h : E → ℝ} (hh : IsHingeFunction h) :
    IsPositivitySet (positivitySet h) := ⟨h, hh, rfl⟩

/-- Every positivity set of a hinge function is a polytopal set (hence open), proved via the open
stars of sign-faces of the hyperplane arrangement of its representation. -/
theorem IsPositivitySet.isPolytopalSet {P : Set E} (hP : IsPositivitySet P) :
    IsPolytopalSet P := by
  classical
  rcases hP with ⟨h, hh, rfl⟩
  rw [isHingeFunction_iff_fin] at hh
  rcases hh with ⟨s, t, L₀, L₁, L₂, hh⟩
  let ι := Fin s ⊕ Fin t
  let L : ι → E →ᴬ[ℝ] ℝ := Sum.elim L₁ L₂
  let boolSign (b : Bool) : ℝ := if b then 1 else -1
  let chamber (τ : ι → Bool) : E →ᴬ[ℝ] ℝ :=
    L₀ + (∑ i : Fin s, boolSign (τ (Sum.inl i)) • L₁ i) -
      (∑ j : Fin t, boolSign (τ (Sum.inr j)) • L₂ j)
  let compat (σ : ι → SignType) (τ : ι → Bool) : Prop :=
    ∀ k, (σ k = SignType.neg → τ k = false) ∧ (σ k = SignType.pos → τ k = true)
  let star (σ : ι → SignType) : Set E :=
    {x | (∀ k : {k | σ k = SignType.neg}, L k.1 x < 0) ∧
         (∀ k : {k | σ k = SignType.pos}, (-L k.1) x < 0) ∧
         (∀ τ : {τ // compat σ τ}, (-chamber τ.1) x < 0)}
  have hstar_poly : ∀ σ, IsOpenPolyhedron (star σ) := fun σ => by
    let ineq : {k | σ k = SignType.neg} ⊕ {k | σ k = SignType.pos} ⊕ {τ // compat σ τ} →
        E →ᴬ[ℝ] ℝ :=
      Sum.elim (fun k => L k.1) (Sum.elim (fun k => -L k.1) (fun τ => -chamber τ.1))
    convert isOpenPolyhedron_setOf_forall ineq using 1
    ext x; simp [star, ineq, Sum.forall]
  have hchamber : ∀ (τ : ι → Bool) (x : E),
      (∀ k, boolSign (τ k) * L k x = |L k x|) → chamber τ x = h x := fun τ x hterm => by
    simp only [chamber, ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
      continuousAffineMap_sum_apply, ContinuousAffineMap.smul_apply, smul_eq_mul]
    have h1 : ∀ i : Fin s, boolSign (τ (Sum.inl i)) * L₁ i x = |L₁ i x| := fun i =>
      hterm (Sum.inl i)
    have h2 : ∀ j : Fin t, boolSign (τ (Sum.inr j)) * L₂ j x = |L₂ j x| := fun j =>
      hterm (Sum.inr j)
    simp_rw [h1, h2, hh x]
  have heq : positivitySet h = ⋃ σ : ι → SignType, star σ := by
    ext x; rw [mem_positivitySet_iff, Set.mem_iUnion]
    constructor
    · intro hx
      let σ : ι → SignType := fun k => SignType.sign (L k x)
      refine ⟨σ, fun k => sign_eq_neg_one_iff.mp k.2,
        fun k => by simpa using sign_eq_one_iff.mp k.2, fun τ => ?_⟩
      have hterm : ∀ k : ι, boolSign (τ.1 k) * L k x = |L k x| := fun k => by
        rcases SignType.trichotomy (σ k) with hk | hk | hk
        · simp [boolSign, (τ.2 k).1 hk, abs_of_neg (sign_eq_neg_one_iff.mp hk)]
        · simp [sign_eq_zero_iff.mp hk]
        · simp [boolSign, (τ.2 k).2 hk, abs_of_pos (sign_eq_one_iff.mp hk)]
      simpa [hchamber τ.1 x hterm] using hx
    · rintro ⟨σ, hneg, hpos, hch⟩
      let τ : ι → Bool := fun k => decide (0 ≤ L k x)
      have hcompat : compat σ τ := fun k =>
        ⟨fun hk => by simp [τ, not_le.mpr (hneg ⟨k, hk⟩)],
         fun hk => by simp [τ, (by simpa using hpos ⟨k, hk⟩ : 0 < L k x).le]⟩
      have hterm : ∀ k : ι, boolSign (τ k) * L k x = |L k x| := fun k => by
        by_cases hk : 0 ≤ L k x
        · simp [τ, boolSign, hk, abs_of_nonneg hk]
        · simp [τ, boolSign, hk, abs_of_neg (lt_of_not_ge hk)]
      simpa [hchamber τ x hterm] using hch ⟨τ, hcompat⟩
  rw [heq]; exact isPolytopalSet_setOf_iUnion star hstar_poly

/-- Every positivity set of a hinge function is open. -/
theorem IsPositivitySet.isOpen {P : Set E} (hP : IsPositivitySet P) : IsOpen P :=
  hP.isPolytopalSet.isOpen

end PositivitySets

section ConeBoundaryAndLocalCones

section AsymAndSymBoundary

/-- The asymmetric part $R_C := \{p \in C \mid -p \notin C\}$ of a set $C$. -/
def asymSet {E : Type*} [Neg E] (C : Set E) : Set E := {p ∈ C | -p ∉ C}

/-- Definitional unfolding of `asymSet`. -/
theorem asymSet_def {E : Type*} [Neg E] (C : Set E) : asymSet C = {p ∈ C | -p ∉ C} := by
  rw [asymSet]

/-- Membership in `asymSet C`. -/
@[simp, grind =]
theorem mem_asymSet_iff {E : Type*} [Neg E] (C : Set E) (p : E) :
    p ∈ asymSet C ↔ p ∈ C ∧ -p ∉ C := by rw [asymSet]; rfl

/-- `asymSet C` is a subset of `C`. -/
theorem asymSet_subset {E : Type*} [Neg E] (C : Set E) : asymSet C ⊆ C := fun _ hp => hp.1

/-- `asymSet ∅ = ∅`. -/
@[simp] theorem asymSet_empty {E : Type*} [Neg E] : asymSet (∅ : Set E) = ∅ := by ext p; simp

/-- `asymSet Set.univ = ∅`. -/
@[simp] theorem asymSet_univ {E : Type*} [Neg E] : asymSet (Set.univ : Set E) = ∅ := by
  ext p; simp

/-- The symmetric boundary $G_C := \{p \in \partial C \mid -p \in \partial C\}$ of a set $C$. -/
def symBoundary {E : Type*} [Neg E] [TopologicalSpace E] (C : Set E) : Set E :=
  {p ∈ frontier C | -p ∈ frontier C}

/-- Definitional unfolding of `symBoundary`. -/
theorem symBoundary_def {E : Type*} [Neg E] [TopologicalSpace E] (C : Set E) :
    symBoundary C = {p ∈ frontier C | -p ∈ frontier C} := by rw [symBoundary]

/-- Membership in `symBoundary C`. -/
@[simp, grind =]
theorem mem_symBoundary_iff {E : Type*} [Neg E] [TopologicalSpace E] (C : Set E) (p : E) :
    p ∈ symBoundary C ↔ p ∈ frontier C ∧ -p ∈ frontier C := by rw [symBoundary]; rfl

/-- `symBoundary C` is contained in `frontier C`. -/
theorem symBoundary_subset_frontier {E : Type*} [Neg E] [TopologicalSpace E] (C : Set E) :
    symBoundary C ⊆ frontier C := fun _ hp => hp.1

/-- Negation preserves `symBoundary C`. -/
theorem neg_mem_symBoundary_iff {E : Type*} [InvolutiveNeg E] [TopologicalSpace E] (C : Set E)
    (p : E) : -p ∈ symBoundary C ↔ p ∈ symBoundary C := by simp [and_comm]

/-- `symBoundary ∅ = ∅`. -/
@[simp]
theorem symBoundary_empty {E : Type*} [Neg E] [TopologicalSpace E] :
    symBoundary (∅ : Set E) = ∅ := by ext p; simp

/-- `symBoundary Set.univ = ∅`. -/
@[simp]
theorem symBoundary_univ {E : Type*} [Neg E] [TopologicalSpace E] :
    symBoundary (Set.univ : Set E) = ∅ := by ext p; simp

end AsymAndSymBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The asymmetric part of a cone is itself a cone. -/
theorem IsCone.isCone_asymSet {C : Set E} (hC : IsCone C) : IsCone (asymSet C) := by
  intro p hp r hr
  refine ⟨hC hp.1 hr, fun hneg => hp.2 ?_⟩
  simpa [smul_neg, inv_smul_smul₀ hr.ne'] using hC hneg (inv_pos.mpr hr)

/-- The *local cone* $C_q$ of a set $P$ at $q \in E$: directions `v` along which `q + t • v ∈ P`
for all sufficiently small `t > 0`. -/
def localCone (P : Set E) (q : E) : Set E :=
  {v : E | ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, q + t • v ∈ P}

/-- Definitional unfolding of `localCone`. -/
theorem localCone_def (P : Set E) (q : E) :
    localCone P q = {v : E | ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, q + t • v ∈ P} := by
  rw [localCone]

/-- Membership characterization for `localCone`. -/
@[simp, grind =]
theorem mem_localCone_iff (P : Set E) (q v : E) :
    v ∈ localCone P q ↔ ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, q + t • v ∈ P := by
  rw [localCone]; rfl

/-- The local cone of any set at any point is a cone. -/
theorem isCone_localCone (P : Set E) (q : E) : IsCone (localCone P q) := by
  rintro v ⟨δ, hδ, hv⟩ r hr
  refine ⟨δ / r, div_pos hδ hr, fun t ht => ?_⟩
  simpa [smul_smul, mul_comm] using
    hv (r * t) ⟨mul_pos hr ht.1, (lt_div_iff₀' hr).mp ht.2⟩

/-- The local cone of a cone at the origin is the cone itself. -/
theorem IsCone.localCone_zero_eq {C : Set E} (hC : IsCone C) : localCone C 0 = C := by
  ext v; rw [mem_localCone_iff]
  constructor
  · rintro ⟨δ, hδ, hv⟩
    have hmem := hv (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    rw [zero_add] at hmem
    have hres := hC hmem (inv_pos.mpr (half_pos hδ))
    rwa [inv_smul_smul₀ (half_pos hδ).ne'] at hres
  · intro hv; exact ⟨1, zero_lt_one, fun t ht => by simpa using hC hv ht.1⟩

private theorem IsPolytopalSet.exists_ball_localCone_aux {P : Set E} (hP : IsPolytopalSet P)
    (q : E) :
    ∃ (m : ℕ) (K : Fin m → Set E) (ε : ℝ),
      0 < ε ∧ (∀ j, IsOpenPolyhedron (K j)) ∧ (∀ j, IsCone (K j)) ∧
        localCone P q = ⋃ j, K j ∧
        localCone P q ∩ Metric.ball 0 ε = {v ∈ Metric.ball 0 ε | q + v ∈ P} := by
  obtain ⟨m, Q, hQ, rfl⟩ := hP
  choose n g hg using hQ
  let active (j : Fin m) : Set E :=
    if ∀ i : Fin (n j), g j i q ≤ 0 then
      {v : E | ∀ i : {i : Fin (n j) // g j i q = 0}, (g j i.1).contLinear v < 0}
    else ∅
  have hactive_poly : ∀ j, IsOpenPolyhedron (active j) := fun j => by
    dsimp [active]; split_ifs
    · exact isOpenPolyhedron_setOf_forall
        fun i : {i : Fin (n j) // g j i q = 0} => (g j i.1).contLinear.toContinuousAffineMap
    · exact isOpenPolyhedron_empty
  have hactive_cone : ∀ j, IsCone (active j) := fun j => by
    dsimp [active]; split_ifs
    · intro v hv r hr i
      simpa [map_smul, smul_eq_mul] using mul_neg_of_pos_of_neg hr (hv i)
    · exact isCone_empty
  let U : Set E :=
    ⋂ (j : Fin m) (i : Fin (n j)),
      if 0 < g j i q then {x | 0 < g j i x} else if g j i q < 0 then {x | g j i x < 0} else Set.univ
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
    split_ifs
    · exact isOpen_lt continuous_const (g j i).continuous
    · exact isOpen_lt (g j i).continuous continuous_const
    · exact isOpen_univ
  have hqU : q ∈ U := by
    simp only [U, Set.mem_iInter]; intro j i
    split_ifs with h1 h2 <;> [exact h1; exact h2; trivial]
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU_open q hqU
  have hequiv : ∀ (j : Fin m) {v : E}, v ∈ Metric.ball (0 : E) ε →
      (q + v ∈ Q j ↔ v ∈ active j) := by
    intro j v hvball
    have hqb : q + v ∈ Metric.ball q ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hvball
    have hqvU := hballU hqb
    simp only [U, Set.mem_iInter] at hqvU
    have hadd_val : ∀ i, g j i (q + v) = (g j i).contLinear v + g j i q := fun i => by
      have hd := continuousAffineMap_decomp_apply (g j i) (q + v)
      have hq0 := continuousAffineMap_decomp_apply (g j i) q
      rw [map_add (g j i).contLinear] at hd
      linarith
    rw [hg j]; dsimp [active]
    split_ifs with hle
    · simp only [Set.mem_ofPred_eq, Subtype.forall]
      refine ⟨fun hvQ i hi0 => by simpa [hadd_val i, hi0] using hvQ i, fun hvA i => ?_⟩
      rcases (hle i).lt_or_eq with hlt | heq
      · simpa [not_lt.mpr (hle i), hlt] using hqvU j i
      · simpa [hadd_val i, heq] using hvA i heq
    · push Not at hle
      obtain ⟨i, hi⟩ := hle
      have hji := hqvU j i
      simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hji
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hmem => (lt_asymm hji (hmem i)).elim
  have hlocal : localCone (⋃ j, Q j) q = ⋃ j, active j := by
    ext v; rw [mem_localCone_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨δ, hδ, hv⟩
      let t : ℝ := min (δ / 2) (ε / (2 * (‖v‖ + 1)))
      have htpos : 0 < t := lt_min (half_pos hδ) (by positivity)
      have htb : t • v ∈ Metric.ball (0 : E) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le]
        have hle : t * ‖v‖ ≤ ε / (2 * (‖v‖ + 1)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)
        have hlt : ε / (2 * (‖v‖ + 1)) * ‖v‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
          nlinarith [norm_nonneg v]
        exact hle.trans_lt hlt
      have htd : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hv t ⟨htpos, htd⟩)
      refine ⟨j, ?_⟩
      have hres := hactive_cone j ((hequiv j htb).mp hj) (inv_pos.mpr htpos)
      rwa [inv_smul_smul₀ htpos.ne'] at hres
    · rintro ⟨j, hj⟩
      refine ⟨ε / (‖v‖ + 1), by positivity, fun t ht => ?_⟩
      have htb : t • v ∈ Metric.ball (0 : E) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        have hlt1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
        have hlt2 : t * (‖v‖ + 1) < ε := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht.2
        exact hlt1.trans_lt hlt2
      exact Set.mem_iUnion.mpr ⟨j, (hequiv j htb).mpr (hactive_cone j hj ht.1)⟩
  refine ⟨m, active, ε, hε, hactive_poly, hactive_cone, hlocal, ?_⟩
  ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hlocal, Set.mem_iUnion]
  exact ⟨fun ⟨⟨j, hj⟩, hb⟩ => ⟨hb, j, (hequiv j hb).mpr hj⟩,
    fun ⟨hb, j, hj⟩ => ⟨⟨j, (hequiv j hb).mp hj⟩, hb⟩⟩

/-- Every local cone of a polytopal set is a polytopal cone. -/
theorem IsPolytopalSet.isPolytopalCone_localCone {P : Set E} (hP : IsPolytopalSet P) (q : E) :
    IsPolytopalCone (localCone P q) := by
  obtain ⟨m, K, _, _, hKpoly, _, hlocal, _⟩ := hP.exists_ball_localCone_aux q
  exact ⟨⟨m, K, hKpoly, hlocal⟩, isCone_localCone P q⟩

/-- Characterization of the local cone of a polytopal set `P` at `q` on a sufficiently small
ball `B_ε(q)`. -/
theorem IsPolytopalSet.exists_ball_localCone {P : Set E} (hP : IsPolytopalSet P) (q : E) :
    ∃ ε > 0,
      (∀ p ∈ P ∩ Metric.ball q ε, ∀ t : ℝ, 0 < t → t • (p - q) ∈ Metric.ball (0 : E) ε →
        q + t • (p - q) ∈ P) ∧
      localCone P q ∩ Metric.ball (0 : E) ε = (fun p => p - q) '' (P ∩ Metric.ball q ε) ∧
      localCone P q ∩ Metric.ball (0 : E) ε = {v ∈ Metric.ball (0 : E) ε | q + v ∈ P} ∧
      localCone P q = {v | ∃ t : ℝ, 0 < t ∧ ∃ p ∈ P ∩ Metric.ball q ε, v = t • (p - q)} := by
  obtain ⟨_, _, ε, hε, _, _, _, hinter⟩ := hP.exists_ball_localCone_aux q
  have himage : (fun p => p - q) '' (P ∩ Metric.ball q ε) =
      {v ∈ Metric.ball (0 : E) ε | q + v ∈ P} := by
    ext v
    simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hpP, hpball⟩, rfl⟩
      rw [dist_eq_norm] at hpball; exact ⟨hpball, by simpa using hpP⟩
    · rintro ⟨hvball, hqvP⟩
      exact ⟨q + v, ⟨hqvP, by simpa [dist_eq_norm] using hvball⟩, add_sub_cancel_left q v⟩
  have hdiff_cone : ∀ p ∈ P ∩ Metric.ball q ε, p - q ∈ localCone P q := by
    intro p ⟨hpP, hpball⟩
    have hmem : p - q ∈ localCone P q ∩ Metric.ball (0 : E) ε := by
      rw [hinter]
      exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hpball, by simpa using hpP⟩
    exact hmem.1
  refine ⟨ε, hε, ?_, hinter.trans himage.symm, hinter, ?_⟩
  · intro p hp t ht htb
    have hmem : t • (p - q) ∈ localCone P q ∩ Metric.ball (0 : E) ε :=
      ⟨isCone_localCone P q (hdiff_cone p hp) ht, htb⟩
    rw [hinter] at hmem; exact hmem.2
  · ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hv
      let t₀ : ℝ := ε / (2 * (‖v‖ + 1))
      have ht₀ : 0 < t₀ := by positivity
      have htb : t₀ • v ∈ Metric.ball (0 : E) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₀.le]
        dsimp [t₀]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
        nlinarith [norm_nonneg v]
      have hmem : t₀ • v ∈ localCone P q ∩ Metric.ball (0 : E) ε :=
        ⟨isCone_localCone P q hv ht₀, htb⟩
      rw [hinter, ← himage] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      dsimp only at hpeq
      exact ⟨t₀⁻¹, inv_pos.mpr ht₀, p, hp, by rw [hpeq, inv_smul_smul₀ ht₀.ne']⟩
    · rintro ⟨t, ht, p, hp, rfl⟩
      exact isCone_localCone P q (hdiff_cone p hp) ht

end ConeBoundaryAndLocalCones

end Papers.arxiv_2503_13512
