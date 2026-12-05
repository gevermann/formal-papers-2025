module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2501_18428.PeriodicModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Semi-Explicit Numerical Scheme, Kernel `L¹` Bounds, and Well-Posedness

Formalizes Section 3.1, Lemma 3, Remarks 4, 5, and 7, and Section 4.1 of `arXiv:2501.18428`
under standard Lean axioms:

1. Mesh/scheme definitions: `gridDt`, `gridDx`, `gridTime`, `gridPoint`, `discreteGrad`
   (`\label{def.dis.grad}`), `posPart`/`negPart`, `sigmaGrid`, `discreteVelocity`
   (`\label{h(x)}`), `schemeIC` (`\label{schemeIC}`), `schemeStepEq`
   (`\label{numerical compacted scheme}`), `IsSchemeSolution`, `discreteTV` (`\label{TVestim}`),
   `linftyAlpha`, `SatisfiesCFLTime`, `SatisfiesCFLRatio` (`\label{delta t}`,
   `\label{delta t over delta x}`), and `alternativeModifiedCellAvg` / `alternativeSigmaGrid`
   (`\label{def.alternative}`).
2. Lemma 3 (`\label{kpdelta less than k}`, `\label{normKPM}`, `\label{Normcesaro}`) and Remark 7
   (`\label{rem.alter1}`): `integral_norm_modifiedPeriodicKernel_le`, `sum_fejerKernel_gridPoint`,
   `sum_abs_sigmaGrid_le`, `abs_discreteVelocity_le`, and `sum_abs_alternativeSigmaGrid_le`.
3. Section 4.1 (`\label{sec.wellpos}`) & Remark 5: `scheme_step_exists_unique`,
   `scheme_step_linfty_step`, `scheme_step_grad_nonneg`, `scheme_step_discreteTV_step`,
   `schemeIC_abs_le`, `schemeIC_grad_nonneg`, `discreteTV_schemeIC_le`, `scheme_wellposed`, and
   `adaptive_scheme_step`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Mesh, Grid, Upwind Splitting, and Scheme Definitions -/

/-- Time step `Δt = T / N_T`. -/
noncomputable def gridDt (T : ℝ) (NT : ℕ) : ℝ := T / NT
theorem gridDt_def (T : ℝ) (NT : ℕ) : gridDt T NT = T / NT := by rfl
theorem gridDt_pos {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT) : 0 < gridDt T NT :=
  div_pos hT (Nat.cast_pos.mpr hNT)
theorem gridDt_nonneg {T : ℝ} (hT : 0 ≤ T) (NT : ℕ) : 0 ≤ gridDt T NT :=
  div_nonneg hT (Nat.cast_nonneg NT)

/-- Spatial mesh size `Δx = P / N`. -/
noncomputable def gridDx (P : ℝ) (N : ℕ) : ℝ := P / N
theorem gridDx_def (P : ℝ) (N : ℕ) : gridDx P N = P / N := by rfl
theorem gridDx_pos {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) : 0 < gridDx P N :=
  div_pos hP (Nat.cast_pos.mpr hN)
theorem gridDx_nonneg {P : ℝ} (hP : 0 ≤ P) (N : ℕ) : 0 ≤ gridDx P N :=
  div_nonneg hP (Nat.cast_nonneg N)

private lemma gridDx_mul_two_nat (P : ℝ) {N : ℕ} (hN : 0 < N) :
    gridDx P N * (2 * N : ℝ) = 2 * P := by
  rw [gridDx_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Discrete time node `t_n = n * Δt`. -/
noncomputable def gridTime (T : ℝ) (NT : ℕ) (n : ℕ) : ℝ := (n : ℝ) * gridDt T NT
theorem gridTime_def (T : ℝ) (NT n : ℕ) : gridTime T NT n = (n : ℝ) * gridDt T NT := by rfl
@[simp, grind =]
theorem gridTime_zero (T : ℝ) (NT : ℕ) : gridTime T NT 0 = 0 := by simp [gridTime]

/-- Discrete spatial grid point `x_i = i.val * Δx` for `i ∈ ℤ / (2 * N) ℤ`. -/
noncomputable def gridPoint (P : ℝ) (N : ℕ) (i : ZMod (2 * N)) : ℝ := (i.val : ℝ) * gridDx P N
theorem gridPoint_def (P : ℝ) (N : ℕ) (i : ZMod (2 * N)) :
    gridPoint P N i = (i.val : ℝ) * gridDx P N := by rfl
@[simp, grind =]
theorem gridPoint_zero (P : ℝ) (N : ℕ) : gridPoint P N 0 = 0 := by simp [gridPoint]
theorem gridPoint_nonneg {P : ℝ} (hP : 0 ≤ P) (N : ℕ) (i : ZMod (2 * N)) :
    0 ≤ gridPoint P N i := mul_nonneg (Nat.cast_nonneg _) (gridDx_nonneg hP N)

theorem gridPoint_lt {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (i : ZMod (2 * N)) :
    gridPoint P N i < 2 * P := by
  let _ : NeZero (2 * N) := ⟨by omega⟩
  rw [gridPoint_def, ← gridDx_mul_two_nat P hN, mul_comm (gridDx P N)]
  simpa using mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (ZMod.val_lt i) :
    (i.val : ℝ) < (2 * N : ℕ)) (gridDx_pos hP hN)

theorem gridPoint_coe_add (P : ℝ) (N : ℕ) (i j : ZMod (2 * N)) :
    (gridPoint P N (i + j) : AddCircle (2 * P)) =
      (gridPoint P N i : AddCircle (2 * P)) + (gridPoint P N j : AddCircle (2 * P)) := by
  by_cases hN : N = 0
  · subst hN; simp [gridPoint, gridDx]
  · let _ : NeZero (2 * N) := ⟨by omega⟩
    have hdivR : (i.val : ℝ) + (j.val : ℝ) =
        ((i + j).val : ℝ) + (((i.val + j.val) / (2 * N) : ℕ) : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast (by rw [ZMod.val_add]; linarith [Nat.div_add_mod (i.val + j.val) (2 * N)])
    have hreal : gridPoint P N i + gridPoint P N j =
        gridPoint P N (i + j) + (((i.val + j.val) / (2 * N) : ℕ) • (2 * P)) := by
      simp only [gridPoint, nsmul_eq_mul, ← add_mul, hdivR]
      rw [add_mul, mul_assoc, mul_comm (2 * (N : ℝ)),
        gridDx_mul_two_nat P (Nat.pos_of_ne_zero hN)]
    rw [← AddCircle.coe_add, hreal, AddCircle.coe_add, AddCircle.coe_nsmul,
      AddCircle.coe_period, nsmul_zero, add_zero]

private noncomputable def gridPointAddHom (P : ℝ) (N : ℕ) :
    ZMod (2 * N) →+ AddCircle (2 * P) where
  toFun i := (gridPoint P N i : AddCircle (2 * P))
  map_zero' := by simp
  map_add' := gridPoint_coe_add P N

theorem gridPoint_coe_sub (P : ℝ) (N : ℕ) (i j : ZMod (2 * N)) :
    (gridPoint P N (i - j) : AddCircle (2 * P)) =
      (gridPoint P N i : AddCircle (2 * P)) - (gridPoint P N j : AddCircle (2 * P)) :=
  (gridPointAddHom P N).map_sub i j

theorem gridPoint_coe_natCast (P : ℝ) {N j : ℕ} (hj : j < 2 * N) :
    gridPoint P N (j : ZMod (2 * N)) = (j : ℝ) * gridDx P N := by
  rw [gridPoint_def, ZMod.val_natCast_of_lt hj]

theorem periodic_gridPoint_add_one {u : ℝ → ℝ} {P : ℝ} (hper : ∀ x, u (x + 2 * P) = u x)
    {N : ℕ} (hN : 0 < N) (i : ZMod (2 * N)) :
    u (gridPoint P N (i + 1)) = u (gridPoint P N i + gridDx P N) := by
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have h1val : (1 : ZMod (2 * N)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (by omega : 1 < 2 * N)
  have hval := ZMod.val_add i 1; rw [h1val] at hval
  have hle : i.val + 1 ≤ 2 * N := ZMod.val_lt i
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [gridPoint_def, gridPoint_def, hval, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    ring_nf
  · rw [gridPoint_def, gridPoint_def, hval, heq, Nat.mod_self, Nat.cast_zero, zero_mul]
    have hiR : (i.val : ℝ) + 1 = 2 * (N : ℝ) := by exact_mod_cast heq
    rw [show (i.val : ℝ) * gridDx P N + gridDx P N = 2 * P by
      rw [← add_one_mul, hiR, mul_comm, gridDx_mul_two_nat P hN], ← hper 0, zero_add]

/-- Discrete forward gradient `θ_{i + 1/2} = (v_{i+1} - v_i) / Δx` (`\label{def.dis.grad}`). -/
noncomputable def discreteGrad (P : ℝ) (N : ℕ) (v : ZMod (2 * N) → ℝ)
    (i : ZMod (2 * N)) : ℝ := (v (i + 1) - v i) / gridDx P N
theorem discreteGrad_def (P : ℝ) (N : ℕ) (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    discreteGrad P N v i = (v (i + 1) - v i) / gridDx P N := by rfl

/-- Positive part `x₊ = (x + |x|) / 2`. -/
noncomputable def posPart (x : ℝ) : ℝ := (x + |x|) / 2
theorem posPart_def (x : ℝ) : posPart x = (x + |x|) / 2 := by rfl

/-- Negative part `x₋ = (|x| - x) / 2`. -/
noncomputable def negPart (x : ℝ) : ℝ := (|x| - x) / 2
theorem negPart_def (x : ℝ) : negPart x = (|x| - x) / 2 := by rfl

@[simp, grind =] theorem posPart_eq_max (x : ℝ) : posPart x = max x 0 := by
  rw [posPart_def]; rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, max_eq_right hx]; ring
  · rw [abs_of_nonneg hx, max_eq_left hx]; ring

@[simp, grind =] theorem negPart_eq_max (x : ℝ) : negPart x = max (-x) 0 := by
  rw [negPart_def]; rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.2 hx)]; ring
  · rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.2 hx)]; ring

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by simp
theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := by simp
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := by simp [hx]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := by simp [hx]
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 := by simp [hx]
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x := by simp [hx]
theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  rw [posPart_def, negPart_def]; ring
theorem posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  rw [posPart_def, negPart_def]; ring
theorem posPart_le_abs (x : ℝ) : posPart x ≤ |x| := by
  linarith [posPart_add_negPart x, negPart_nonneg x]
theorem negPart_le_abs (x : ℝ) : negPart x ≤ |x| := by
  linarith [posPart_add_negPart x, posPart_nonneg x]

theorem abs_posPart_sub_add_abs_negPart_sub (x y : ℝ) :
    |posPart x - posPart y| + |negPart x - negPart y| = |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [posPart_of_nonpos hx, posPart_of_nonpos hy, negPart_of_nonpos hx, negPart_of_nonpos hy,
      sub_self, abs_zero, zero_add, show -x - -y = -(x - y) by ring, abs_neg]
  · rw [posPart_of_nonpos hx, posPart_of_nonneg hy, negPart_of_nonpos hx, negPart_of_nonneg hy,
      zero_sub, sub_zero, abs_neg, abs_neg, abs_of_nonneg hy, abs_of_nonpos hx,
      abs_of_nonpos (by linarith)]; ring
  · rw [posPart_of_nonneg hx, posPart_of_nonpos hy, negPart_of_nonneg hx, negPart_of_nonpos hy,
      sub_zero, zero_sub, abs_neg, abs_neg, abs_of_nonneg hx, abs_of_nonpos hy,
      abs_of_nonneg (by linarith)]; ring
  · rw [posPart_of_nonneg hx, posPart_of_nonneg hy, negPart_of_nonneg hx, negPart_of_nonneg hy,
      sub_self, abs_zero, add_zero]

theorem abs_posPart_sub_le (x y : ℝ) : |posPart x - posPart y| ≤ |x - y| := by
  linarith [abs_posPart_sub_add_abs_negPart_sub x y, abs_nonneg (negPart x - negPart y)]
theorem abs_negPart_sub_le (x y : ℝ) : |negPart x - negPart y| ≤ |x - y| := by
  linarith [abs_posPart_sub_add_abs_negPart_sub x y, abs_nonneg (posPart x - posPart y)]

/-- Discrete kernel value `σ^P_{M, j} = σ^P_M(x_j)`. -/
noncomputable def sigmaGrid (K : ℝ → ℝ) (P : ℝ) (M N : ℕ) (j : ZMod (2 * N)) : ℝ :=
  cesaroRealKernel K P M (gridPoint P N j)
theorem sigmaGrid_def (K : ℝ → ℝ) (P : ℝ) (M N : ℕ) (j : ZMod (2 * N)) :
    sigmaGrid K P M N j = cesaroRealKernel K P M (gridPoint P N j) := by rfl

/-- Discrete nonlocal velocity `λ^M_i[v] = ∑_j Δx σ^P_{M, j} v_{i - j}` (`\label{h(x)}`). -/
noncomputable def discreteVelocity (P : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) : ℝ :=
  ∑ j ∈ Finset.range (2 * N),
    gridDx P N * sigmaGrid K P M N (j : ZMod (2 * N)) * v (i - (j : ZMod (2 * N)))

theorem discreteVelocity_def (P : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    discreteVelocity P K M N v i = ∑ j ∈ Finset.range (2 * N),
      gridDx P N * sigmaGrid K P M N (j : ZMod (2 * N)) * v (i - (j : ZMod (2 * N))) := by rfl

private lemma sum_range_zmod {n : ℕ} [NeZero n] {α : Type*} [AddCommMonoid α]
    (f : ZMod n → α) : ∑ j ∈ Finset.range n, f (j : ZMod n) = ∑ j : ZMod n, f j := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb h; rw [Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · intro b _; exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro _ _; rfl

theorem discreteVelocity_eq_sum (P : ℝ) (K : ℝ → ℝ) (M N : ℕ) [NeZero (2 * N)]
    (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    discreteVelocity P K M N v i =
      ∑ j : ZMod (2 * N), gridDx P N * sigmaGrid K P M N j * v (i - j) :=
  sum_range_zmod fun j ↦ gridDx P N * sigmaGrid K P M N j * v (i - j)

theorem discreteVelocity_sub (P : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (v w : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    discreteVelocity P K M N (v - w) i =
      discreteVelocity P K M N v i - discreteVelocity P K M N w i := by
  simp only [discreteVelocity_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Discretized initial datum `u^{P,0}_i = u_0(x_i)` (`\label{schemeIC}`). -/
noncomputable def schemeIC (u₀ : ℝ → ℝ) (P : ℝ) (N : ℕ) : ZMod (2 * N) → ℝ :=
  fun i ↦ u₀ (gridPoint P N i)
theorem schemeIC_def (u₀ : ℝ → ℝ) (P : ℝ) (N : ℕ) :
    schemeIC u₀ P N = fun i ↦ u₀ (gridPoint P N i) := by rfl
@[simp] theorem schemeIC_apply (u₀ : ℝ → ℝ) (P : ℝ) (N : ℕ) (i : ZMod (2 * N)) :
    schemeIC u₀ P N i = u₀ (gridPoint P N i) := by rfl

/-- One-step semi-explicit equation with arbitrary step size `dt` (for adaptive stepping). -/
def schemeStepEqDt (dt P LP : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) : Prop :=
  ∀ i : ZMod (2 * N), (uNext i - uPrev i) / dt =
    posPart (discreteVelocity P K M N uNext i) * discreteGrad P N uPrev i +
      (-negPart (discreteVelocity P K M N uNext i) * discreteGrad P N uPrev (i - 1)) +
      LP * discreteVelocity P K M N uNext i

@[simp] theorem schemeStepEqDt_iff (dt P LP : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) :
    schemeStepEqDt dt P LP K M N uPrev uNext ↔
      ∀ i : ZMod (2 * N), (uNext i - uPrev i) / dt =
        posPart (discreteVelocity P K M N uNext i) * discreteGrad P N uPrev i +
          (-negPart (discreteVelocity P K M N uNext i) * discreteGrad P N uPrev (i - 1)) +
          LP * discreteVelocity P K M N uNext i := by exact Iff.rfl

/-- One-step semi-explicit scheme equation (`\label{numerical compacted scheme}`). -/
def schemeStepEq (T P LP : ℝ) (K : ℝ → ℝ) (M N NT : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) : Prop :=
  schemeStepEqDt (gridDt T NT) P LP K M N uPrev uNext

@[simp] theorem schemeStepEq_iff (T P LP : ℝ) (K : ℝ → ℝ) (M N NT : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) :
    schemeStepEq T P LP K M N NT uPrev uNext ↔
      ∀ i : ZMod (2 * N), (uNext i - uPrev i) / gridDt T NT =
        posPart (discreteVelocity P K M N uNext i) * discreteGrad P N uPrev i +
          (-negPart (discreteVelocity P K M N uNext i) * discreteGrad P N uPrev (i - 1)) +
          LP * discreteVelocity P K M N uNext i := by exact Iff.rfl

theorem schemeStepEqDt_iff_cases (dt P LP : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) :
    schemeStepEqDt dt P LP K M N uPrev uNext ↔
      ∀ i : ZMod (2 * N), (uNext i - uPrev i) / dt =
        if 0 ≤ discreteVelocity P K M N uNext i then
          discreteVelocity P K M N uNext i * (discreteGrad P N uPrev i + LP)
        else
          discreteVelocity P K M N uNext i * (discreteGrad P N uPrev (i - 1) + LP) := by
  refine forall_congr' fun i ↦ ?_; set v : ℝ := discreteVelocity P K M N uNext i
  by_cases hv : 0 ≤ v
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim, posPart_of_nonneg hv, negPart_of_nonneg hv]
    simp only [neg_zero, zero_mul, add_zero]; ring_nf
  · have hlt : v ≤ 0 := (not_le.mp hv).le
    rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim, posPart_of_nonpos hlt, negPart_of_nonpos hlt]
    simp only [zero_mul, neg_neg, zero_add]; ring_nf

theorem schemeStepEq_iff_cases (T P LP : ℝ) (K : ℝ → ℝ) (M N NT : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) :
    schemeStepEq T P LP K M N NT uPrev uNext ↔
      ∀ i : ZMod (2 * N), (uNext i - uPrev i) / gridDt T NT =
        if 0 ≤ discreteVelocity P K M N uNext i then
          discreteVelocity P K M N uNext i * (discreteGrad P N uPrev i + LP)
        else
          discreteVelocity P K M N uNext i * (discreteGrad P N uPrev (i - 1) + LP) :=
  schemeStepEqDt_iff_cases (gridDt T NT) P LP K M N uPrev uNext

/-- Full discrete trajectory solving the semi-explicit scheme
(`\label{schemeIC}`–`\label{h(x)}`). -/
def IsSchemeSolution (T P LP : ℝ) (K u₀ : ℝ → ℝ) (M N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) : Prop :=
  u 0 = schemeIC u₀ P N ∧
    ∀ n : Fin NT, schemeStepEq T P LP K M N NT (u n.castSucc) (u n.succ)

@[simp] theorem isSchemeSolution_iff (T P LP : ℝ) (K u₀ : ℝ → ℝ) (M N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    IsSchemeSolution T P LP K u₀ M N NT u ↔ u 0 = schemeIC u₀ P N ∧
      ∀ n : Fin NT, schemeStepEq T P LP K M N NT (u n.castSucc) (u n.succ) := by exact Iff.rfl

/-- Discrete total variation `TV(v) = ∑_i |v_{i+1} - v_i|` (`\label{TVestim}`). -/
noncomputable def discreteTV {N : ℕ} (v : ZMod (2 * N) → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 * N), |v ((i : ZMod (2 * N)) + 1) - v (i : ZMod (2 * N))|
theorem discreteTV_def {N : ℕ} (v : ZMod (2 * N) → ℝ) :
    discreteTV v =
      ∑ i ∈ Finset.range (2 * N), |v ((i : ZMod (2 * N)) + 1) - v (i : ZMod (2 * N))| := by rfl
theorem discreteTV_eq_sum {N : ℕ} [NeZero (2 * N)] (v : ZMod (2 * N) → ℝ) :
    discreteTV v = ∑ i : ZMod (2 * N), |v (i + 1) - v i| :=
  sum_range_zmod fun i ↦ |v (i + 1) - v i|
theorem discreteTV_nonneg {N : ℕ} (v : ZMod (2 * N) → ℝ) : 0 ≤ discreteTV v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Uniform-in-time `L^∞` bound `α = ‖u^P_0‖_{L^∞(I_P)} exp(10 L^P T ‖K‖_{L¹})`. -/
noncomputable def linftyAlpha (P LP T : ℝ) (K u₀ : ℝ → ℝ) : ℝ :=
  linftyNormPer P u₀ * Real.exp (10 * LP * T * l1NormReal K)
theorem linftyAlpha_def (P LP T : ℝ) (K u₀ : ℝ → ℝ) :
    linftyAlpha P LP T K u₀ = linftyNormPer P u₀ * Real.exp (10 * LP * T * l1NormReal K) := by
  rfl
theorem linftyAlpha_nonneg (P LP T : ℝ) (K u₀ : ℝ → ℝ) : 0 ≤ linftyAlpha P LP T K u₀ :=
  mul_nonneg (linftyNormPer_nonneg P u₀) (Real.exp_pos _).le

/-- Multiplicative CFL condition on `Δt` (`\label{delta t}`). -/
def SatisfiesCFLTime (T P LP : ℝ) (K u₀ : ℝ → ℝ) (NT : ℕ) : Prop :=
  10 * LP * l1NormReal K * gridDt T NT * (linftyAlpha P LP T K u₀ + 1) < 1
@[simp] theorem satisfiesCFLTime_iff (T P LP : ℝ) (K u₀ : ℝ → ℝ) (NT : ℕ) :
    SatisfiesCFLTime T P LP K u₀ NT ↔
      10 * LP * l1NormReal K * gridDt T NT * (linftyAlpha P LP T K u₀ + 1) < 1 := Iff.rfl

/-- Multiplicative CFL condition on `Δt / Δx` (`\label{delta t over delta x}`). -/
def SatisfiesCFLRatio (T P LP : ℝ) (K u₀ : ℝ → ℝ) (N NT : ℕ) : Prop :=
  10 * l1NormReal K * (gridDt T NT / gridDx P N) * (linftyAlpha P LP T K u₀ + 1) < 1 ∧
    30 * linftyAlpha P LP T K u₀ * l1NormReal K * (gridDt T NT / gridDx P N) < 1
@[simp] theorem satisfiesCFLRatio_iff (T P LP : ℝ) (K u₀ : ℝ → ℝ) (N NT : ℕ) :
    SatisfiesCFLRatio T P LP K u₀ N NT ↔
      10 * l1NormReal K * (gridDt T NT / gridDx P N) * (linftyAlpha P LP T K u₀ + 1) < 1 ∧
        30 * linftyAlpha P LP T K u₀ * l1NormReal K * (gridDt T NT / gridDx P N) < 1 := Iff.rfl

theorem satisfiesCFLTime_of_div {T P LP : ℝ} {K u₀ : ℝ → ℝ} {NT : ℕ}
    (hLP : 0 < LP) (hK : 0 < l1NormReal K)
    (hdiv : gridDt T NT <
      (1 / (10 * LP * l1NormReal K)) * min (1 / (linftyAlpha P LP T K u₀ + 1)) 1) :
    SatisfiesCFLTime T P LP K u₀ NT := by
  have h1 := lt_of_lt_of_le hdiv (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hα := linftyAlpha_nonneg P LP T K u₀
  rw [satisfiesCFLTime_iff, mul_right_comm _ (gridDt T NT)]
  exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq
    (by field_simp [hLP.ne', hK.ne', (by linarith : linftyAlpha P LP T K u₀ + 1 ≠ 0)])

theorem satisfiesCFLRatio_of_div {T P LP : ℝ} {K u₀ : ℝ → ℝ} {N NT : ℕ}
    (hK : 0 < l1NormReal K) (hα : 0 < linftyAlpha P LP T K u₀)
    (hdiv : gridDt T NT / gridDx P N <
      (1 / (10 * l1NormReal K)) *
        min (1 / (linftyAlpha P LP T K u₀ + 1)) (1 / (3 * linftyAlpha P LP T K u₀))) :
    SatisfiesCFLRatio T P LP K u₀ N NT := by
  have h1 := lt_of_lt_of_le hdiv (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have h2 := lt_of_lt_of_le hdiv (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  refine ⟨?_, ?_⟩
  · rw [mul_right_comm _ (gridDt T NT / gridDx P N)]
    exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq
      (by field_simp [hK.ne', (by linarith : linftyAlpha P LP T K u₀ + 1 ≠ 0)])
  · exact (mul_lt_mul_of_pos_left h2 (by positivity)).trans_eq
      (by field_simp [hK.ne', hα.ne']; norm_num)

/-- Cell average `K^P_{M, i}` of `K^P_M` on `[x_{i-1/2}, x_{i+1/2}]`
(`\label{def.alternative}`). -/
noncomputable def alternativeModifiedCellAvg (K : ℝ → ℝ) (P : ℝ) (M N : ℕ)
    (i : ZMod (2 * N)) : ℝ :=
  (gridDx P N)⁻¹ *
    ∫ x in (gridPoint P N i - gridDx P N / 2)..(gridPoint P N i + gridDx P N / 2),
      (modifiedPeriodicKernel K P M (x : AddCircle (2 * P))).re
theorem alternativeModifiedCellAvg_def (K : ℝ → ℝ) (P : ℝ) (M N : ℕ) (i : ZMod (2 * N)) :
    alternativeModifiedCellAvg K P M N i = (gridDx P N)⁻¹ *
      ∫ x in (gridPoint P N i - gridDx P N / 2)..(gridPoint P N i + gridDx P N / 2),
        (modifiedPeriodicKernel K P M (x : AddCircle (2 * P))).re := by rfl

/-- Alternative discrete kernel `σ^P_{M, j}` from cell averages (`\label{def.alternative}`). -/
noncomputable def alternativeSigmaGrid (K : ℝ → ℝ) (P : ℝ) (M N : ℕ)
    (j : ZMod (2 * N)) : ℝ :=
  (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N), gridDx P N *
    (AddCircle.circleFejerKernel (T := 2 * P) M
      (gridPoint P N (j - (i : ZMod (2 * N))) : AddCircle (2 * P))).re *
    alternativeModifiedCellAvg K P M N (i : ZMod (2 * N))
theorem alternativeSigmaGrid_def (K : ℝ → ℝ) (P : ℝ) (M N : ℕ) (j : ZMod (2 * N)) :
    alternativeSigmaGrid K P M N j = (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N), gridDx P N *
      (AddCircle.circleFejerKernel (T := 2 * P) M
        (gridPoint P N (j - (i : ZMod (2 * N))) : AddCircle (2 * P))).re *
      alternativeModifiedCellAvg K P M N (i : ZMod (2 * N)) := by rfl

/-! ### Lemma 3 and Remark 7: Kernel `L¹` and Discrete `ℓ¹` Estimates -/

private lemma periodic_modifiedPeriodicKernel (K : ℝ → ℝ) (P : ℝ) (M : ℕ) :
    Function.Periodic (fun x : ℝ ↦ modifiedPeriodicKernel K P M (x : AddCircle (2 * P)))
      (2 * P) := fun x ↦ by
  dsimp only; rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

private lemma intervalIntegrable_modifiedPeriodicKernel {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ modifiedPeriodicKernel K P M (x : AddCircle (2 * P)))
      volume a b := by
  have hint_P : IntervalIntegrable (fun x : ℝ ↦ modifiedPeriodicKernel K P M
      (x : AddCircle (2 * P))) volume (-P) (-P + 2 * P) := by
    rw [show -P + 2 * P = P by ring, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hpk : IntegrableOn (fun x : ℝ ↦ periodicKernel K P (x : AddCircle (2 * P)))
        (Ioc (-P) P) volume := (hK.ofReal.integrableOn).congr_fun
      (fun x hx ↦ (periodicKernel_coe_apply K hP hx).symm) measurableSet_Ioc
    have hfej : IntegrableOn (fun x : ℝ ↦ ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
        AddCircle.circleFejerKernel (T := 2 * P) (2 * M) (x : AddCircle (2 * P)))
        (Ioc (-P) P) volume :=
      ((continuous_const.mul ((AddCircle.continuous_circleFejerKernel (T := 2 * P) (2 * M)).comp
        continuous_quotient_mk')).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact (hpk.sub hfej).congr_fun
      (fun _ _ ↦ by simp only [modifiedPeriodicKernel_def, Pi.sub_apply]) measurableSet_Ioc
  exact (periodic_modifiedPeriodicKernel K P M).intervalIntegrable (by linarith) hint_P a b

private lemma norm_circleFejerKernel_eq_re {T : ℝ} [Fact (0 < T)] (N : ℕ) (x : AddCircle T) :
    ‖AddCircle.circleFejerKernel N x‖ = (AddCircle.circleFejerKernel N x).re := by
  have hz : ((AddCircle.circleFejerKernel N x).re : ℂ) = AddCircle.circleFejerKernel N x :=
    Complex.ext rfl (AddCircle.circleFejerKernel_im N x).symm
  conv_lhs => rw [← hz]
  rw [Complex.norm_real, Real.norm_of_nonneg (AddCircle.circleFejerKernel_re_nonneg N x)]

private lemma integral_circleFejerKernel_coe_re {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) :
    ∫ x in (-P)..P,
      (AddCircle.circleFejerKernel (T := 2 * P) N (x : AddCircle (2 * P))).re = 2 * P := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hpre0 := AddCircle.integral_preimage (2 * P) (-P)
    (AddCircle.circleFejerKernel (T := 2 * P) N)
  rw [show -P + 2 * P = P by ring] at hpre0
  have hhaar := AddCircle.integral_haarAddCircle (f := AddCircle.circleFejerKernel (T := 2 * P) N)
  rw [AddCircle.integral_circleFejerKernel hN, Complex.real_smul] at hhaar
  have hvol : ∫ y : AddCircle (2 * P),
      AddCircle.circleFejerKernel (T := 2 * P) N y = ((2 * P : ℝ) : ℂ) := by
    have hmul := congrArg (((2 * P : ℝ) : ℂ) * ·) hhaar
    rw [mul_one, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith),
      Complex.ofReal_one, one_mul] at hmul; exact hmul.symm
  have hint_c : IntegrableOn
      (fun x : ℝ ↦ AddCircle.circleFejerKernel (T := 2 * P) N (x : AddCircle (2 * P)))
      (Ioc (-P) P) volume :=
    (((AddCircle.continuous_circleFejerKernel (T := 2 * P) N).comp
      continuous_quotient_mk').continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hre_comm : ∫ x in Ioc (-P) P,
      (AddCircle.circleFejerKernel (T := 2 * P) N (x : AddCircle (2 * P))).re =
      (∫ x in Ioc (-P) P,
        AddCircle.circleFejerKernel (T := 2 * P) N (x : AddCircle (2 * P))).re :=
    Complex.reCLM.integral_comp_comm hint_c
  rw [intervalIntegral.integral_of_le (by linarith), hre_comm, hpre0, hvol, Complex.ofReal_re]

/-- **Lemma 3(a)** (`\label{normKPM}`): `‖K^P_M‖_{L¹(I_P)} ≤ 5 ‖K‖_{L¹(ℝ)}`. -/
theorem integral_norm_modifiedPeriodicKernel_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M : ℕ} (hM : 0 < M) :
    ∫ x in (-P)..P, ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ ≤
      5 * l1NormReal K := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hint_mod := (intervalIntegrable_modifiedPeriodicKernel hK hP M (-P) P).norm
  have hint_pk : IntervalIntegrable
      (fun x : ℝ ↦ ‖periodicKernel K P (x : AddCircle (2 * P))‖) volume (-P) P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hK.abs.integrableOn.congr_fun
      (fun x hx ↦ by rw [periodicKernel_coe_apply K hP hx, Complex.norm_real, Real.norm_eq_abs])
      measurableSet_Ioc
  have hc_nn : 0 ≤ 2 / P * kernelTailMass K P :=
    mul_nonneg (div_nonneg zero_le_two hP.le) (kernelTailMass_nonneg K P)
  have hint_fej : IntervalIntegrable (fun x : ℝ ↦ (2 / P * kernelTailMass K P) *
      (AddCircle.circleFejerKernel (T := 2 * P) (2 * M) (x : AddCircle (2 * P))).re)
      volume (-P) P :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((AddCircle.continuous_circleFejerKernel (T := 2 * P) (2 * M)).comp
        continuous_quotient_mk'))).intervalIntegrable (-P) P
  have hmono : ∫ x in (-P)..P, ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ ≤
      (∫ x in (-P)..P, ‖periodicKernel K P (x : AddCircle (2 * P))‖) +
        (2 / P * kernelTailMass K P) * ∫ x in (-P)..P,
          (AddCircle.circleFejerKernel (T := 2 * P) (2 * M) (x : AddCircle (2 * P))).re := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_pk hint_fej]
    refine intervalIntegral.integral_mono_on (by linarith) hint_mod (hint_pk.add hint_fej)
      fun x _ ↦ ?_
    rw [modifiedPeriodicKernel_def]; refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn, norm_circleFejerKernel_eq_re]
  have hpk_le : ∫ x in (-P)..P, ‖periodicKernel K P (x : AddCircle (2 * P))‖ ≤ l1NormReal K := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [periodicKernel_coe_apply K hP hx, Complex.norm_real, Real.norm_eq_abs],
      l1NormReal_def]
    exact setIntegral_le_integral hK.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [integral_circleFejerKernel_coe_re hP (by omega : 0 < 2 * M)] at hmono
  have htail_eq : (2 / P * kernelTailMass K P) * (2 * P) = 4 * kernelTailMass K P := by
    field_simp [hP.ne']; ring
  linarith [kernelTailMass_le_l1NormReal hK P]

private lemma sum_fourier_gridPoint_range {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N)
    {k : ℤ} (hk_ne : k ≠ 0) (hk_lt : |k| < 2 * N) :
    ∑ j ∈ Finset.range (2 * N),
      fourier (T := 2 * P) k (gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) = 0 := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  set ζ : ℂ := Complex.exp (Real.pi * Complex.I * k / N)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ j ∈ Finset.range (2 * N),
      fourier (T := 2 * P) k (gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) = ζ ^ j := by
    intro j hj; rw [Finset.mem_range] at hj
    rw [gridPoint_coe_natCast P hj, gridDx_def, fourier_coe_apply, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℂ) * ((P : ℂ) / (N : ℂ))) /
        ((2 * P : ℝ) : ℂ) = (j : ℂ) * (Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) by
        push_cast; field_simp [hP.ne', hNne], ← Complex.exp_nat_mul]
  rw [Finset.sum_congr rfl hterm]
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    have hmul := congrArg (· * (N : ℂ)) hn
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')] at hmul
    have hkZ : k = 2 * (N : ℤ) * n := Int.cast_injective
      (mul_left_cancel₀ hpi (by push_cast; linear_combination hmul))
    have hn_ne : n ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hkZ; exact hk_ne hkZ
    have habs : 2 * (N : ℤ) ≤ |k| := by
      rw [hkZ, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (N : ℤ))]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hn_ne)
    omega
  rw [geom_sum_eq hζ_ne (2 * N)]
  have hpow : ζ ^ (2 * N) = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul,
      show ((2 * N : ℕ) : ℂ) * (Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hpow, sub_self, zero_div]

/-- Grid summation of the Fejér kernel (`Finset.range (2 * N)` form). -/
theorem sum_fejerKernel_gridPoint_range {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M)
    (hMN : M ≤ N) (y : AddCircle (2 * P)) :
    ∑ j ∈ Finset.range (2 * N), AddCircle.circleFejerKernel (T := 2 * P) M
      ((gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) - y) = (2 * N : ℂ) := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  change ∑ j ∈ Finset.range (2 * N), AddCircle.circleFejerKernel (T := 2 * P) M
    ((gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) - (t : AddCircle (2 * P))) = _
  simp_rw [AddCircle.circleFejerKernel_def]; rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.Ioo (-(M : ℤ)) M,
      ∑ j ∈ Finset.range (2 * N), ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * fourier (T := 2 * P) k
        ((gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) - (t : AddCircle (2 * P))) =
      if k = 0 then (2 * N : ℂ) else 0 := fun k hk ↦ by
    have heq_sum : ∑ j ∈ Finset.range (2 * N), ((1 - |(k : ℝ)| / M : ℝ) : ℂ) *
        fourier (T := 2 * P) k
          ((gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) - (t : AddCircle (2 * P))) =
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / ((2 * P : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range (2 * N),
            fourier (T := 2 * P) k (gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← AddCircle.coe_sub, fourier_coe_apply, fourier_coe_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          (((gridPoint P N (j : ZMod (2 * N)) - t : ℝ) : ℂ)) / ((2 * P : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (k : ℂ) * (gridPoint P N (j : ZMod (2 * N)) : ℂ) /
            ((2 * P : ℝ) : ℂ) +
            (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / ((2 * P : ℝ) : ℂ)) by
          push_cast; ring, Complex.exp_add]; ring
    rw [heq_sum]
    by_cases hk0 : k = 0
    · subst hk0; simp [fourier_apply]
    · have hk_lt : |k| < 2 * N := by rw [Finset.mem_Ioo] at hk; rw [abs_lt]; constructor <;> omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        sum_fourier_gridPoint_range hP hN hk0 hk_lt, mul_zero]
  have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(M : ℤ)) M := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [h0mem]

/-- Exact grid summation of the Fejér kernel on `ZMod (2 * N)`. -/
theorem sum_fejerKernel_gridPoint {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    [NeZero (2 * N)] (y : AddCircle (2 * P)) :
    ∑ j : ZMod (2 * N), AddCircle.circleFejerKernel (T := 2 * P) M
      ((gridPoint P N j : AddCircle (2 * P)) - y) = (2 * N : ℂ) := by
  rw [← sum_range_zmod]; exact sum_fejerKernel_gridPoint_range hP hM hMN y

/-- Real-part grid summation of the Fejér kernel (`Finset.range (2 * N)` form). -/
theorem sum_fejerKernel_gridPoint_range_re {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M)
    (hMN : M ≤ N) (y : AddCircle (2 * P)) :
    ∑ j ∈ Finset.range (2 * N), (AddCircle.circleFejerKernel (T := 2 * P) M
      ((gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P)) - y)).re = 2 * N := by
  have hsum := congrArg Complex.re (sum_fejerKernel_gridPoint_range hP hM hMN y)
  simpa [Complex.re_sum] using hsum

/-- Real-part grid summation of the Fejér kernel on `ZMod (2 * N)`. -/
theorem sum_fejerKernel_gridPoint_re {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    [NeZero (2 * N)] (y : AddCircle (2 * P)) :
    ∑ j : ZMod (2 * N), (AddCircle.circleFejerKernel (T := 2 * P) M
      ((gridPoint P N j : AddCircle (2 * P)) - y)).re = 2 * N := by
  rw [← sum_range_zmod]; exact sum_fejerKernel_gridPoint_range_re hP hM hMN y

/-- **Lemma 3(b)** (`\label{Normcesaro}`, `Finset.range` form):
`∑_j Δx |σ^P_{M, j}| ≤ 5 ‖K‖_{L¹(ℝ)}`. -/
theorem sum_abs_sigmaGrid_range_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    ∑ j ∈ Finset.range (2 * N), gridDx P N * |sigmaGrid K P M N (j : ZMod (2 * N))| ≤
      5 * l1NormReal K := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hmod_int := integrable_modifiedPeriodicKernel (P := P) hK M
  set F := AddCircle.circleFejerKernel (T := 2 * P) M
  let xj : ℕ → AddCircle (2 * P) := fun j ↦ (gridPoint P N (j : ZMod (2 * N)) : AddCircle (2 * P))
  have hpt : ∀ j ∈ Finset.range (2 * N), gridDx P N * |sigmaGrid K P M N (j : ZMod (2 * N))| ≤
      ∫ y : AddCircle (2 * P), gridDx P N * (F (xj j - y)).re *
        ‖modifiedPeriodicKernel K P M y‖ ∂AddCircle.haarAddCircle := fun j _ ↦ by
    rw [sigmaGrid_def, cesaroRealKernel_def, cesaroKernel_apply_of_pos,
      AddCircle.circleCesaroMean_eq_circleConv M hmod_int, AddCircle.circleConv_eq_swap]
    have hle1 : |(∫ y : AddCircle (2 * P), F (xj j - y) •
        modifiedPeriodicKernel K P M y ∂AddCircle.haarAddCircle).re| ≤
        ∫ y : AddCircle (2 * P),
          ‖F (xj j - y) • modifiedPeriodicKernel K P M y‖ ∂AddCircle.haarAddCircle :=
      (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
    refine (mul_le_mul_of_nonneg_left hle1 (gridDx_nonneg hP.le N)).trans_eq ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [norm_smul, norm_circleFejerKernel_eq_re, mul_assoc])
  have hint_j : ∀ j ∈ Finset.range (2 * N),
      Integrable (fun y : AddCircle (2 * P) ↦ gridDx P N * (F (xj j - y)).re *
        ‖modifiedPeriodicKernel K P M y‖) AddCircle.haarAddCircle := fun j _ ↦ by
    have hcont : Continuous (fun y : AddCircle (2 * P) ↦ gridDx P N * (F (xj j - y)).re) := by
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine (hmod_int.norm.const_mul (max C 0)).mono'
      (hcont.aestronglyMeasurable.mul hmod_int.norm.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_norm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (((Real.norm_eq_abs _).symm.trans_le (hC y (mem_univ y))).trans (le_max_left _ _))
      (norm_nonneg _)
  have hsum_le : ∑ j ∈ Finset.range (2 * N),
      gridDx P N * |sigmaGrid K P M N (j : ZMod (2 * N))| ≤
      ∫ y : AddCircle (2 * P), (gridDx P N * (2 * N : ℝ)) *
        ‖modifiedPeriodicKernel K P M y‖ ∂AddCircle.haarAddCircle := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← integral_finsetSum (Finset.range (2 * N)) hint_j]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun y ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (mul_nonneg (gridDx_nonneg hP.le N) (AddCircle.circleFejerKernel_re_nonneg _ _))
        (norm_nonneg _)) (hmod_int.norm.const_mul _) (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show ∑ j ∈ Finset.range (2 * N), gridDx P N * (F (xj j - y)).re *
        ‖modifiedPeriodicKernel K P M y‖ = (gridDx P N * ∑ j ∈ Finset.range (2 * N),
          (F (xj j - y)).re) * ‖modifiedPeriodicKernel K P M y‖ by
        rw [Finset.mul_sum, Finset.sum_mul], sum_fejerKernel_gridPoint_range_re hP hM hMN y]
  have hpre0 := AddCircle.integral_preimage (2 * P) (-P)
    (fun y : AddCircle (2 * P) ↦ ‖modifiedPeriodicKernel K P M y‖)
  rw [show -P + 2 * P = P by ring] at hpre0
  have hhaar_eq : ∫ y : AddCircle (2 * P), (2 * P) * ‖modifiedPeriodicKernel K P M y‖
      ∂AddCircle.haarAddCircle =
      ∫ x in (-P)..P, ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ := by
    rw [integral_const_mul, AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (by linarith : 2 * P ≠ 0), one_mul,
      intervalIntegral.integral_of_le (by linarith), hpre0]
  rw [gridDx_mul_two_nat P hN, hhaar_eq] at hsum_le
  exact hsum_le.trans (integral_norm_modifiedPeriodicKernel_le hK hP hM)

/-- **Lemma 3(b)** (`\label{Normcesaro}`):
`∑_{j ∈ ℤ/(2N)ℤ} Δx |σ^P_{M, j}| ≤ 5 ‖K‖_{L¹(ℝ)}`. -/
theorem sum_abs_sigmaGrid_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) [NeZero (2 * N)] :
    ∑ j : ZMod (2 * N), gridDx P N * |sigmaGrid K P M N j| ≤ 5 * l1NormReal K := by
  rw [← sum_range_zmod]; exact sum_abs_sigmaGrid_range_le hK hP hM hMN

/-- Pointwise bound on the discrete nonlocal velocity `|λ^M_i[v]| ≤ 5 ‖K‖_{L¹(ℝ)} B`. -/
theorem abs_discreteVelocity_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    {v : ZMod (2 * N) → ℝ} {B : ℝ} (hv : ∀ j, |v j| ≤ B) (i : ZMod (2 * N)) :
    |discreteVelocity P K M N v i| ≤ 5 * l1NormReal K * B := by
  have hB : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0); rw [discreteVelocity_def]
  calc |∑ j ∈ Finset.range (2 * N),
          gridDx P N * sigmaGrid K P M N (j : ZMod (2 * N)) * v (i - (j : ZMod (2 * N)))|
      ≤ ∑ j ∈ Finset.range (2 * N),
          |gridDx P N * sigmaGrid K P M N (j : ZMod (2 * N)) * v (i - (j : ZMod (2 * N)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j ∈ Finset.range (2 * N),
          gridDx P N * |sigmaGrid K P M N (j : ZMod (2 * N))|) * B := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (gridDx_nonneg hP.le N)]
        exact mul_le_mul_of_nonneg_left (hv _) (mul_nonneg (gridDx_nonneg hP.le N) (abs_nonneg _))
    _ ≤ (5 * l1NormReal K) * B :=
        mul_le_mul_of_nonneg_right (sum_abs_sigmaGrid_range_le hK hP hM hMN) hB

/-- **Remark 7** (`\label{rem.alter1}`): discrete `ℓ¹` bound for `alternativeSigmaGrid`. -/
theorem sum_abs_alternativeSigmaGrid_range_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    ∑ j ∈ Finset.range (2 * N),
      gridDx P N * |alternativeSigmaGrid K P M N (j : ZMod (2 * N))| ≤ 5 * l1NormReal K := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have h2P_nn : 0 ≤ (2 * P)⁻¹ := inv_nonneg.2 (by linarith)
  set F := AddCircle.circleFejerKernel (T := 2 * P) M
  have hcell : ∀ i ∈ Finset.range (2 * N),
      gridDx P N * |alternativeModifiedCellAvg K P M N (i : ZMod (2 * N))| ≤
        ∫ x in (gridPoint P N (i : ZMod (2 * N)) - gridDx P N / 2)..
          (gridPoint P N (i : ZMod (2 * N)) + gridDx P N / 2),
          ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ := fun i _ ↦ by
    rw [alternativeModifiedCellAvg_def, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (gridDx_nonneg hP.le N)),
      ← mul_assoc, mul_inv_cancel₀ (gridDx_pos hP hN).ne', one_mul]
    set a := gridPoint P N (i : ZMod (2 * N)) - gridDx P N / 2
    set b := gridPoint P N (i : ZMod (2 * N)) + gridDx P N / 2
    have hab : a ≤ b := by dsimp only [a, b]; linarith [gridDx_nonneg hP.le N]
    have hre : (∫ x in a..b, (modifiedPeriodicKernel K P M (x : AddCircle (2 * P))).re) =
        (∫ x in a..b, modifiedPeriodicKernel K P M (x : AddCircle (2 * P))).re := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact Complex.reCLM.integral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
          (intervalIntegrable_modifiedPeriodicKernel hK hP M a b))
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (intervalIntegral.norm_integral_le_integral_norm hab)
  have hpt : ∀ j ∈ Finset.range (2 * N),
      gridDx P N * |alternativeSigmaGrid K P M N (j : ZMod (2 * N))| ≤
        (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N), gridDx P N *
          (F (gridPoint P N ((j : ZMod (2 * N)) - (i : ZMod (2 * N))) : AddCircle (2 * P))).re *
          (gridDx P N * |alternativeModifiedCellAvg K P M N (i : ZMod (2 * N))|) := fun j _ ↦ by
    rw [alternativeSigmaGrid_def, abs_mul, abs_of_nonneg h2P_nn,
      ← mul_assoc (gridDx P N) (2 * P)⁻¹, mul_comm (gridDx P N) (2 * P)⁻¹, mul_assoc (2 * P)⁻¹]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (gridDx_nonneg hP.le N)).trans_eq ?_) h2P_nn
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (gridDx_nonneg hP.le N),
      abs_of_nonneg (AddCircle.circleFejerKernel_re_nonneg _ _)]; ring
  have hfej_sum : ∀ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N),
      (F (gridPoint P N ((j : ZMod (2 * N)) - (i : ZMod (2 * N))) : AddCircle (2 * P))).re =
      2 * N := fun i _ ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [gridPoint_coe_sub]]
    exact sum_fejerKernel_gridPoint_range_re hP hM hMN _
  have hsum_step : ∑ j ∈ Finset.range (2 * N),
      gridDx P N * |alternativeSigmaGrid K P M N (j : ZMod (2 * N))| ≤
      ∑ i ∈ Finset.range (2 * N),
        gridDx P N * |alternativeModifiedCellAvg K P M N (i : ZMod (2 * N))| := by
    refine (Finset.sum_le_sum hpt).trans_eq ?_; rw [← Finset.mul_sum, Finset.sum_comm]
    have hc : ∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N),
        gridDx P N * (F (gridPoint P N ((j : ZMod (2 * N)) - (i : ZMod (2 * N))) :
          AddCircle (2 * P))).re *
          (gridDx P N * |alternativeModifiedCellAvg K P M N (i : ZMod (2 * N))|) =
        (2 * P) * ∑ i ∈ Finset.range (2 * N),
          gridDx P N * |alternativeModifiedCellAvg K P M N (i : ZMod (2 * N))| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hfej_sum i hi, gridDx_mul_two_nat P hN]
    rw [hc, ← mul_assoc, inv_mul_cancel₀ (by linarith : 2 * P ≠ 0), one_mul]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * gridDx P N - gridDx P N / 2
  have hcongr_int : ∑ i ∈ Finset.range (2 * N),
      ∫ x in (gridPoint P N (i : ZMod (2 * N)) - gridDx P N / 2)..
        (gridPoint P N (i : ZMod (2 * N)) + gridDx P N / 2),
        ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ =
      ∑ i ∈ Finset.range (2 * N),
        ∫ x in a i..a (i + 1), ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [gridPoint_coe_natCast P hi]
      rw [show a (i + 1) = (i : ℝ) * gridDx P N + gridDx P N / 2 by
        dsimp only [a]; push_cast; ring]
  have hper_norm : Function.Periodic
      (fun x : ℝ ↦ ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖) (2 * P) := fun x ↦
    congrArg norm (periodic_modifiedPeriodicKernel K P M x)
  calc ∑ j ∈ Finset.range (2 * N), gridDx P N * |alternativeSigmaGrid K P M N (j : ZMod (2 * N))|
      ≤ ∑ i ∈ Finset.range (2 * N),
          ∫ x in (gridPoint P N (i : ZMod (2 * N)) - gridDx P N / 2)..
            (gridPoint P N (i : ZMod (2 * N)) + gridDx P N / 2),
            ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ :=
        hsum_step.trans (Finset.sum_le_sum hcell)
    _ = ∫ x in (-gridDx P N / 2)..(-gridDx P N / 2 + 2 * P),
          ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ := by
        rw [hcongr_int, intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ ↦ (intervalIntegrable_modifiedPeriodicKernel hK hP M (a k) (a (k + 1))).norm),
          show a 0 = -gridDx P N / 2 by dsimp only [a]; simp; ring,
          show a (2 * N) = -gridDx P N / 2 + 2 * P by
            dsimp only [a]; push_cast
            rw [mul_comm _ (gridDx P N), gridDx_mul_two_nat P hN]; ring]
    _ = ∫ x in (-P)..P, ‖modifiedPeriodicKernel K P M (x : AddCircle (2 * P))‖ := by
        rw [hper_norm.intervalIntegral_add_eq (-gridDx P N / 2) (-P), show -P + 2 * P = P by ring]
    _ ≤ 5 * l1NormReal K := integral_norm_modifiedPeriodicKernel_le hK hP hM

/-- **Remark 7** (`\label{rem.alter1}`): discrete `ℓ¹` bound for `alternativeSigmaGrid`
over `ZMod (2 * N)`. -/
theorem sum_abs_alternativeSigmaGrid_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) [NeZero (2 * N)] :
    ∑ j : ZMod (2 * N), gridDx P N * |alternativeSigmaGrid K P M N j| ≤ 5 * l1NormReal K := by
  rw [← sum_range_zmod]; exact sum_abs_alternativeSigmaGrid_range_le hK hP hM hMN

/-! ### Section 4.1 & Remark 5: Contraction Mapping and Well-Posedness -/

private noncomputable def schemeStepOp (dt P LP : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (uPrev v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) : ℝ :=
  uPrev i + (dt / gridDx P N) *
    (posPart (discreteVelocity P K M N v i) * (uPrev (i + 1) - uPrev i) -
     negPart (discreteVelocity P K M N v i) * (uPrev i - uPrev (i - 1))) +
    dt * LP * discreteVelocity P K M N v i

private lemma schemeStepEqDt_iff_fixedPt {dt P LP : ℝ} (hdt : 0 < dt) {K : ℝ → ℝ}
    {M N : ℕ} (uPrev uNext : ZMod (2 * N) → ℝ) :
    schemeStepEqDt dt P LP K M N uPrev uNext ↔
      schemeStepOp dt P LP K M N uPrev uNext = uNext := by
  rw [schemeStepEqDt_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [discreteGrad_def, discreteGrad_def, sub_add_cancel]; dsimp only [schemeStepOp]
  constructor
  · intro h; have hmul := congrArg (· * dt) h; rw [div_mul_cancel₀ _ hdt.ne'] at hmul
    linear_combination -hmul
  · intro h; rw [← h]; field_simp [hdt.ne']; ring

private lemma abs_four_add_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_schemeStepOp_le {dt P LP B₀ B : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hdt : 0 ≤ dt) (hLP : 0 ≤ LP) {uPrev v : ZMod (2 * N) → ℝ}
    (hu : ∀ i, |uPrev i| ≤ B₀) (hv : ∀ i, |v i| ≤ B)
    (hcflR : 5 * l1NormReal K * (dt / gridDx P N) * B ≤ 1) (i : ZMod (2 * N)) :
    |schemeStepOp dt P LP K M N uPrev v i| ≤
      B₀ + dt * LP * |discreteVelocity P K M N v i| := by
  set vel : ℝ := discreteVelocity P K M N v i
  have hvel : |vel| ≤ 5 * l1NormReal K * B := abs_discreteVelocity_le hK hP hM hMN hv i
  have hratio_nn : 0 ≤ dt / gridDx P N := div_nonneg hdt (gridDx_nonneg hP.le N)
  have hc0 : 0 ≤ 1 - (dt / gridDx P N) * |vel| := sub_nonneg.mpr <|
    (mul_le_mul_of_nonneg_left hvel hratio_nn).trans (by linear_combination hcflR)
  have hc1 : 0 ≤ (dt / gridDx P N) * posPart vel := mul_nonneg hratio_nn (posPart_nonneg _)
  have hc2 : 0 ≤ (dt / gridDx P N) * negPart vel := mul_nonneg hratio_nn (negPart_nonneg _)
  have hconv : schemeStepOp dt P LP K M N uPrev v i =
      (1 - (dt / gridDx P N) * |vel|) * uPrev i +
        (dt / gridDx P N) * posPart vel * uPrev (i + 1) +
        (dt / gridDx P N) * negPart vel * uPrev (i - 1) + dt * LP * vel := by
    dsimp only [schemeStepOp, vel]
    rw [← posPart_add_negPart (discreteVelocity P K M N v i)]; ring
  rw [hconv]; refine (abs_four_add_le _ _ _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_nonneg hc1, abs_mul, abs_of_nonneg hc2,
    abs_mul, abs_of_nonneg (mul_nonneg hdt hLP)]
  have hsum_c : (1 - (dt / gridDx P N) * |vel|) * B₀ + (dt / gridDx P N) * posPart vel * B₀ +
      (dt / gridDx P N) * negPart vel * B₀ = B₀ := by rw [← posPart_add_negPart vel]; ring
  nlinarith [hu i, hu (i + 1), hu (i - 1)]

private lemma abs_schemeStepOp_sub_le {dt P LP B₀ : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hdt : 0 ≤ dt) (hLP : 0 ≤ LP) {uPrev : ZMod (2 * N) → ℝ} (hu : ∀ i, |uPrev i| ≤ B₀)
    (v w : ZMod (2 * N) → ℝ) [NeZero (2 * N)] (i : ZMod (2 * N)) :
    |schemeStepOp dt P LP K M N uPrev v i - schemeStepOp dt P LP K M N uPrev w i| ≤
      (10 * B₀ * (dt / gridDx P N) * l1NormReal K + 5 * dt * LP * l1NormReal K) * dist v w := by
  have hratio_nn : 0 ≤ dt / gridDx P N := div_nonneg hdt (gridDx_nonneg hP.le N)
  set a : ℝ := discreteVelocity P K M N v i; set b : ℝ := discreteVelocity P K M N w i
  have hdiff_eq : schemeStepOp dt P LP K M N uPrev v i - schemeStepOp dt P LP K M N uPrev w i =
      (dt / gridDx P N) * ((posPart a - posPart b) * (uPrev (i + 1) - uPrev i) -
         (negPart a - negPart b) * (uPrev i - uPrev (i - 1))) + dt * LP * (a - b) := by
    dsimp only [schemeStepOp, a, b]; ring
  have hsub1 : |uPrev (i + 1) - uPrev i| ≤ 2 * B₀ :=
    (abs_sub _ _).trans (by linarith [hu (i + 1), hu i])
  have hsub2 : |uPrev i - uPrev (i - 1)| ≤ 2 * B₀ :=
    (abs_sub _ _).trans (by linarith [hu i, hu (i - 1)])
  have hpos_neg : |posPart a - posPart b| * |uPrev (i + 1) - uPrev i| +
      |negPart a - negPart b| * |uPrev i - uPrev (i - 1)| ≤ 2 * B₀ * |a - b| := by
    calc |posPart a - posPart b| * |uPrev (i + 1) - uPrev i| +
            |negPart a - negPart b| * |uPrev i - uPrev (i - 1)|
        ≤ |posPart a - posPart b| * (2 * B₀) + |negPart a - negPart b| * (2 * B₀) := by gcongr
      _ = 2 * B₀ * |a - b| := by rw [← add_mul, abs_posPart_sub_add_abs_negPart_sub, mul_comm]
  have hvel_diff : |a - b| ≤ 5 * l1NormReal K * dist v w := by
    rw [show a - b = discreteVelocity P K M N (v - w) i from
      (discreteVelocity_sub P K M N v w i).symm]
    exact abs_discreteVelocity_le hK hP hM hMN (fun j ↦ by
      rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist v w j) i
  have htri : |schemeStepOp dt P LP K M N uPrev v i - schemeStepOp dt P LP K M N uPrev w i| ≤
      (dt / gridDx P N) * (|posPart a - posPart b| * |uPrev (i + 1) - uPrev i| +
        |negPart a - negPart b| * |uPrev i - uPrev (i - 1)|) + dt * LP * |a - b| := by
    rw [hdiff_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hratio_nn, abs_mul, abs_of_nonneg (mul_nonneg hdt hLP)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by rw [abs_mul, abs_mul])) hratio_nn) le_rfl
  calc |schemeStepOp dt P LP K M N uPrev v i - schemeStepOp dt P LP K M N uPrev w i|
      ≤ (2 * B₀ * (dt / gridDx P N) + dt * LP) * |a - b| := by
        linarith [mul_le_mul_of_nonneg_left hpos_neg hratio_nn]
    _ ≤ (2 * B₀ * (dt / gridDx P N) + dt * LP) * (5 * l1NormReal K * dist v w) :=
        mul_le_mul_of_nonneg_left hvel_diff
          (by have := (abs_nonneg (uPrev 0)).trans (hu 0); positivity)
    _ = (10 * B₀ * (dt / gridDx P N) * l1NormReal K + 5 * dt * LP * l1NormReal K) *
          dist v w := by ring

private lemma scheme_step_exists_unique_core {dt P LP B₀ : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hdt : 0 < dt) (hLP : 0 ≤ LP) {uPrev : ZMod (2 * N) → ℝ} (hu : ∀ i, |uPrev i| ≤ B₀)
    (hcflT : 10 * LP * l1NormReal K * dt * (B₀ + 1) < 1)
    (hcflR : 10 * l1NormReal K * (dt / gridDx P N) * (B₀ + 1) < 1)
    (hc_lt : 10 * B₀ * (dt / gridDx P N) * l1NormReal K + 5 * dt * LP * l1NormReal K < 1) :
    ∃! uNext : ZMod (2 * N) → ℝ,
      (∀ i, |uNext i| ≤ B₀ + 1) ∧ schemeStepEqDt dt P LP K M N uPrev uNext := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have hB₀ : 0 ≤ B₀ := (abs_nonneg (uPrev 0)).trans (hu 0)
  let s : Set (ZMod (2 * N) → ℝ) := Metric.closedBall 0 (B₀ + 1)
  have hs_iff : ∀ v : ZMod (2 * N) → ℝ, v ∈ s ↔ ∀ i, |v i| ≤ B₀ + 1 := fun v ↦ by
    simp only [s, Metric.mem_closedBall, dist_pi_le_iff (by linarith : 0 ≤ B₀ + 1),
      Pi.zero_apply, Real.dist_0_eq_abs]
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  let F := schemeStepOp dt P LP K M N uPrev
  have hsf : MapsTo F s s := fun v hv ↦ (hs_iff _).2 fun i ↦ by
    have hv' := (hs_iff v).1 hv
    have h1 := mul_le_mul_of_nonneg_left (abs_discreteVelocity_le hK hP hM hMN hv' i)
      (mul_nonneg hdt.le hLP)
    exact (abs_schemeStepOp_le hK hP hM hMN hdt.le hLP hu hv' (by linarith) i).trans (by linarith)
  set cReal := 10 * B₀ * (dt / gridDx P N) * l1NormReal K + 5 * dt * LP * l1NormReal K
  have hc_nn : 0 ≤ cReal := by
    have := gridDx_nonneg hP.le N; have := l1NormReal_nonneg K; positivity
  let c : ℝ≥0 := ⟨cReal, hc_nn⟩
  have hcontr_global : ContractingWith c F := by
    refine ⟨Subtype.mk_lt_mk.2 hc_lt, lipschitzWith_iff_dist_le_mul.2 fun v w ↦ ?_⟩
    change dist (F v) (F w) ≤ cReal * dist v w
    rw [dist_pi_le_iff (mul_nonneg hc_nn dist_nonneg)]; intro i; rw [Real.dist_eq]
    exact abs_schemeStepOp_sub_le hK hP hM hMN hdt.le hLP hu v w i
  have hcontr := hcontr_global.restrict hsf
  have h0s : (0 : ZMod (2 * N) → ℝ) ∈ s := Metric.mem_closedBall_self (by linarith)
  set uNext := ContractingWith.efixedPoint' F hsc hsf hcontr 0 h0s (edist_ne_top _ _)
  have huNext_fix : F uNext = uNext :=
    ContractingWith.efixedPoint_isFixedPt' hsc hsf hcontr h0s (edist_ne_top _ _)
  refine ⟨uNext, ⟨(hs_iff uNext).1 (ContractingWith.efixedPoint_mem' hsc hsf hcontr h0s
    (edist_ne_top _ _)), (schemeStepEqDt_iff_fixedPt hdt uPrev uNext).2 huNext_fix⟩, ?_⟩
  rintro w ⟨_, hw_eq⟩
  exact hcontr_global.fixedPoint_unique' ((schemeStepEqDt_iff_fixedPt hdt uPrev w).1 hw_eq)
    huNext_fix

/-- **One-step existence and uniqueness** via Banach's fixed-point theorem
(`\label{sec.wellpos}`). -/
theorem scheme_step_exists_unique {T P LP : ℝ} {K u₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hT : 0 < T) (hNT : 0 < NT) (hLP : 0 ≤ LP)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {uPrev : ZMod (2 * N) → ℝ} (huPrev : ∀ i, |uPrev i| ≤ linftyAlpha P LP T K u₀) :
    ∃! uNext : ZMod (2 * N) → ℝ, (∀ i, |uNext i| ≤ linftyAlpha P LP T K u₀ + 1) ∧
      schemeStepEq T P LP K M N NT uPrev uNext := by
  have hdt := gridDt_pos hT hNT; have hα := linftyAlpha_nonneg P LP T K u₀
  have hnn : 0 ≤ linftyAlpha P LP T K u₀ * (gridDt T NT / gridDx P N) * l1NormReal K := by
    have := gridDx_nonneg hP.le N; have := l1NormReal_nonneg K; positivity
  have hc3 : 5 * gridDt T NT * LP * l1NormReal K < 1 / 2 := by
    have := l1NormReal_nonneg K; have : 0 ≤ 10 * LP * l1NormReal K * gridDt T NT := by positivity
    nlinarith [(satisfiesCFLTime_iff T P LP K u₀ NT).mp hcflT]
  exact scheme_step_exists_unique_core hK hP hM hMN hdt hLP huPrev hcflT hcflR.1
    (by have := hcflR.2; linarith)

/-- One-step `L^∞` propagation estimate. -/
theorem scheme_step_linfty_step {dt P LP : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hdt : 0 < dt) (hLP : 0 ≤ LP) {uPrev uNext : ZMod (2 * N) → ℝ} {B₀ B₁ : ℝ}
    (huPrev : ∀ i, |uPrev i| ≤ B₀) (huNext : ∀ i, |uNext i| ≤ B₁)
    (hcflR : 5 * l1NormReal K * (dt / gridDx P N) * B₁ ≤ 1)
    (hcflT : 5 * LP * dt * l1NormReal K < 1)
    (hstep : schemeStepEqDt dt P LP K M N uPrev uNext) :
    0 < 1 - 5 * LP * dt * l1NormReal K ∧
      ∀ i, |uNext i| ≤ (1 - 5 * LP * dt * l1NormReal K)⁻¹ * B₀ := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN; let _ : NeZero (2 * N) := ⟨by omega⟩
  have hden_pos : 0 < 1 - 5 * LP * dt * l1NormReal K := sub_pos.mpr hcflT
  refine ⟨hden_pos, fun i ↦ ?_⟩
  set MNext := Finset.univ.sup' Finset.univ_nonempty (fun j : ZMod (2 * N) ↦ |uNext j|)
  have hMNext_ge : ∀ j, |uNext j| ≤ MNext :=
    fun j ↦ Finset.le_sup' (fun k : ZMod (2 * N) ↦ |uNext k|) (Finset.mem_univ j)
  have hcflR' : 5 * l1NormReal K * (dt / gridDx P N) * MNext ≤ 1 := by
    have := l1NormReal_nonneg K; have := gridDx_nonneg hP.le N
    exact (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun j _ ↦ huNext j)
      (by positivity)).trans hcflR
  have hfix := (schemeStepEqDt_iff_fixedPt hdt uPrev uNext).1 hstep
  have hMNext_bound : MNext ≤ B₀ + 5 * LP * dt * l1NormReal K * MNext :=
    Finset.sup'_le _ _ fun j _ ↦ by
      have hj := abs_schemeStepOp_le hK hP hM hMN hdt.le hLP huPrev hMNext_ge hcflR' j
      rw [congr_fun hfix j] at hj
      have hvel := abs_discreteVelocity_le hK hP hM hMN hMNext_ge j
      have : 0 ≤ dt * LP := mul_nonneg hdt.le hLP; nlinarith
  have hinv_le : MNext ≤ (1 - 5 * LP * dt * l1NormReal K)⁻¹ * B₀ := by
    have hmul : (1 - 5 * LP * dt * l1NormReal K) * MNext ≤ B₀ := by linarith
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hden_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at this
  exact (hMNext_ge i).trans hinv_le

/-- One-step nonnegativity preservation for `θ_{i+1/2} + L^P` (`\label{theta_convexcombin}`). -/
theorem scheme_step_grad_nonneg {dt P LP : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N) (hdt : 0 < dt)
    {uPrev uNext : ZMod (2 * N) → ℝ} {B : ℝ} (huNext : ∀ i, |uNext i| ≤ B)
    (hcflR : 10 * l1NormReal K * (dt / gridDx P N) * B ≤ 1)
    (hprev : ∀ i, 0 ≤ discreteGrad P N uPrev i + LP)
    (hstep : schemeStepEqDt dt P LP K M N uPrev uNext) :
    ∀ i, 0 ≤ discreteGrad P N uNext i + LP := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hdx := gridDx_pos hP hN; have hratio_nn : 0 ≤ dt / gridDx P N := div_nonneg hdt.le hdx.le
  intro i; have hfix := (schemeStepEqDt_iff_fixedPt hdt uPrev uNext).1 hstep
  set v₀ := discreteVelocity P K M N uNext i; set v₁ := discreteVelocity P K M N uNext (i + 1)
  have hcomb : discreteGrad P N uNext i + LP =
      (1 - (dt / gridDx P N) * (posPart v₀ + negPart v₁)) * (discreteGrad P N uPrev i + LP) +
        (dt / gridDx P N) * posPart v₁ * (discreteGrad P N uPrev (i + 1) + LP) +
        (dt / gridDx P N) * negPart v₀ * (discreteGrad P N uPrev (i - 1) + LP) := by
    rw [discreteGrad_def, ← congr_fun hfix i, ← congr_fun hfix (i + 1)]; dsimp only [schemeStepOp]
    rw [discreteGrad_def, discreteGrad_def, discreteGrad_def, add_sub_cancel_right,
      sub_add_cancel, congrArg (dt * LP * ·) (posPart_sub_negPart v₁).symm,
      congrArg (dt * LP * ·) (posPart_sub_negPart v₀).symm]
    field_simp [hdx.ne']; ring
  have hvel0 := abs_discreteVelocity_le hK hP hM hMN huNext i
  have hvel1 := abs_discreteVelocity_le hK hP hM hMN huNext (i + 1)
  have hc0 : 0 ≤ 1 - (dt / gridDx P N) * (posPart v₀ + negPart v₁) := by
    nlinarith [posPart_le_abs v₀, negPart_le_abs v₁]
  rw [hcomb]
  exact add_nonneg (add_nonneg (mul_nonneg hc0 (hprev i))
    (mul_nonneg (mul_nonneg hratio_nn (posPart_nonneg _)) (hprev (i + 1))))
    (mul_nonneg (mul_nonneg hratio_nn (negPart_nonneg _)) (hprev (i - 1)))

private lemma sum_abs_discreteVelocity_sub_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) [NeZero (2 * N)]
    (v : ZMod (2 * N) → ℝ) :
    ∑ i : ZMod (2 * N), |discreteVelocity P K M N v (i + 1) - discreteVelocity P K M N v i| ≤
      5 * l1NormReal K * discreteTV v := by
  have hpt : ∀ i : ZMod (2 * N),
      |discreteVelocity P K M N v (i + 1) - discreteVelocity P K M N v i| ≤
        ∑ j : ZMod (2 * N), gridDx P N * |sigmaGrid K P M N j| * |v (i + 1 - j) - v (i - j)| := by
    intro i; rw [discreteVelocity_eq_sum, discreteVelocity_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [show gridDx P N * sigmaGrid K P M N j * v (i + 1 - j) -
        gridDx P N * sigmaGrid K P M N j * v (i - j) =
        gridDx P N * sigmaGrid K P M N j * (v (i + 1 - j) - v (i - j)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (gridDx_nonneg hP.le N)]
  have hswap : ∑ i : ZMod (2 * N), ∑ j : ZMod (2 * N),
        gridDx P N * |sigmaGrid K P M N j| * |v (i + 1 - j) - v (i - j)| =
      (∑ j : ZMod (2 * N), gridDx P N * |sigmaGrid K P M N j|) * discreteTV v := by
    rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, discreteTV_eq_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.subRight j) _ _ fun i ↦ by
      simp [sub_add_eq_add_sub])
  refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
  rw [hswap]; exact mul_le_mul_of_nonneg_right (sum_abs_sigmaGrid_le hK hP hM hMN)
    (discreteTV_nonneg v)

/-- One-step discrete total variation propagation estimate. -/
theorem scheme_step_discreteTV_step {dt P LP : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hdt : 0 < dt) (hLP : 0 ≤ LP) {uPrev uNext : ZMod (2 * N) → ℝ} {B : ℝ}
    (huNext : ∀ i, |uNext i| ≤ B) (hcflR : 10 * l1NormReal K * (dt / gridDx P N) * B ≤ 1)
    (hcflT : 5 * LP * dt * l1NormReal K < 1)
    (hstep : schemeStepEqDt dt P LP K M N uPrev uNext) :
    discreteTV uNext ≤ (1 - 5 * LP * dt * l1NormReal K)⁻¹ * discreteTV uPrev := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have hdx := gridDx_pos hP hN; have hratio_nn : 0 ≤ dt / gridDx P N := div_nonneg hdt.le hdx.le
  have hfix := (schemeStepEqDt_iff_fixedPt hdt uPrev uNext).1 hstep
  set vel := discreteVelocity P K M N uNext
  have hpt_le : ∀ i : ZMod (2 * N), |uNext (i + 1) - uNext i| ≤
      (1 - (dt / gridDx P N) * (posPart (vel i) + negPart (vel (i + 1)))) *
        |uPrev (i + 1) - uPrev i| +
      (dt / gridDx P N) * posPart (vel (i + 1)) * |uPrev (i + 1 + 1) - uPrev (i + 1)| +
      (dt / gridDx P N) * negPart (vel i) * |uPrev i - uPrev (i - 1)| +
      dt * LP * |vel (i + 1) - vel i| := fun i ↦ by
    have hdiff_eq : uNext (i + 1) - uNext i =
        (1 - (dt / gridDx P N) * (posPart (vel i) + negPart (vel (i + 1)))) *
          (uPrev (i + 1) - uPrev i) +
          (dt / gridDx P N) * posPart (vel (i + 1)) * (uPrev (i + 1 + 1) - uPrev (i + 1)) +
          (dt / gridDx P N) * negPart (vel i) * (uPrev i - uPrev (i - 1)) +
          dt * LP * (vel (i + 1) - vel i) := by
      rw [← congr_fun hfix i, ← congr_fun hfix (i + 1)]
      dsimp only [schemeStepOp, vel]; rw [add_sub_cancel_right]; field_simp [hdx.ne']; ring
    have hvel0 := abs_discreteVelocity_le hK hP hM hMN huNext i
    have hvel1 := abs_discreteVelocity_le hK hP hM hMN huNext (i + 1)
    have hc0 : 0 ≤ 1 - (dt / gridDx P N) * (posPart (vel i) + negPart (vel (i + 1))) := by
      nlinarith [posPart_le_abs (vel i), negPart_le_abs (vel (i + 1))]
    rw [hdiff_eq]; refine (abs_four_add_le _ _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc0, abs_mul,
      abs_of_nonneg (mul_nonneg hratio_nn (posPart_nonneg _)), abs_mul,
      abs_of_nonneg (mul_nonneg hratio_nn (negPart_nonneg _)), abs_mul,
      abs_of_nonneg (mul_nonneg hdt.le hLP)]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_le i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  have hshift_pos : ∑ i : ZMod (2 * N), (dt / gridDx P N) * posPart (vel (i + 1)) *
        |uPrev (i + 1 + 1) - uPrev (i + 1)| =
      ∑ i : ZMod (2 * N), (dt / gridDx P N) * posPart (vel i) * |uPrev (i + 1) - uPrev i| :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hshift_neg : ∑ i : ZMod (2 * N), (dt / gridDx P N) * negPart (vel i) *
        |uPrev i - uPrev (i - 1)| =
      ∑ i : ZMod (2 * N), (dt / gridDx P N) * negPart (vel (i + 1)) * |uPrev (i + 1) - uPrev i| :=
    (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]).symm
  have hfirst_three : ∑ i : ZMod (2 * N),
      (1 - (dt / gridDx P N) * (posPart (vel i) + negPart (vel (i + 1)))) *
        |uPrev (i + 1) - uPrev i| +
      ∑ i : ZMod (2 * N), (dt / gridDx P N) * posPart (vel (i + 1)) *
        |uPrev (i + 1 + 1) - uPrev (i + 1)| +
      ∑ i : ZMod (2 * N), (dt / gridDx P N) * negPart (vel i) * |uPrev i - uPrev (i - 1)| =
      discreteTV uPrev := by
    rw [hshift_pos, hshift_neg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      discreteTV_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfirst_three, ← discreteTV_eq_sum, ← Finset.mul_sum] at hsum_le
  have hvel_tv := mul_le_mul_of_nonneg_left
    (sum_abs_discreteVelocity_sub_le hK hP hM hMN uNext) (mul_nonneg hdt.le hLP)
  have hden_pos : 0 < 1 - 5 * LP * dt * l1NormReal K := sub_pos.mpr hcflT
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (1 - 5 * LP * dt * l1NormReal K) * discreteTV uNext ≤ discreteTV uPrev)
    (inv_nonneg.2 hden_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hmul

/-- Pointwise `L^∞` bound for `schemeIC u₀ P N` under `(H4)`. -/
theorem schemeIC_abs_le {P LP : ℝ} {u₀ du₀ : ℝ → ℝ} (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀)
    (N : ℕ) (i : ZMod (2 * N)) : |schemeIC u₀ P N i| ≤ linftyNormPer P u₀ := h4.abs_le _

/-- Nonnegativity of `discreteGrad (schemeIC u₀ P N) + LP` under `(H4)`. -/
theorem schemeIC_grad_nonneg {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) {N : ℕ} (hN : 0 < N) (i : ZMod (2 * N)) :
    0 ≤ discreteGrad P N (schemeIC u₀ P N) i + LP := by
  have hdx : 0 < gridDx P N := gridDx_pos h4.P_pos hN
  rw [discreteGrad_def, schemeIC_apply, schemeIC_apply, periodic_gridPoint_add_one h4.per hN i]
  have hmono := h4.ramp_monotone (le_add_of_nonneg_right hdx.le :
    gridPoint P N i ≤ gridPoint P N i + gridDx P N)
  dsimp only at hmono
  rw [show (u₀ (gridPoint P N i + gridDx P N) - u₀ (gridPoint P N i)) / gridDx P N + LP =
      ((u₀ (gridPoint P N i + gridDx P N) - u₀ (gridPoint P N i)) + LP * gridDx P N) /
        gridDx P N by field_simp [hdx.ne']]
  exact div_nonneg (by linarith) hdx.le

private lemma eVariationOn_Icc_periodic_shift {u : ℝ → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hper : ∀ x, u (x + 2 * P) = u x) :
    eVariationOn u (Icc 0 (2 * P)) = eVariationOn u (Icc (-P) P) := by
  have h1 : eVariationOn u (Icc (-P) P) =
      eVariationOn u (Icc (-P) 0) + eVariationOn u (Icc 0 P) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith) hP]
    exact eVariationOn.union u (isGreatest_Icc (by linarith)) (isLeast_Icc hP)
  have h2 : eVariationOn u (Icc 0 (2 * P)) =
      eVariationOn u (Icc 0 P) + eVariationOn u (Icc P (2 * P)) := by
    rw [← Icc_union_Icc_eq_Icc hP (by linarith)]
    exact eVariationOn.union u (isGreatest_Icc hP) (isLeast_Icc (by linarith))
  have hshift : eVariationOn u (Icc P (2 * P)) = eVariationOn u (Icc (-P) 0) := by
    refine le_antisymm (iSup_le ?_) (iSup_le ?_) <;> rintro ⟨n, f, hf_mono, hf_mem⟩
    · have hc : ∑ k ∈ Finset.range n, edist (u (f (k + 1))) (u (f k)) =
          ∑ k ∈ Finset.range n, edist (u (f (k + 1) - 2 * P)) (u (f k - 2 * P)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← hper (f (k + 1) - 2 * P), ← hper (f k - 2 * P), sub_add_cancel, sub_add_cancel]
      rw [hc]; exact eVariationOn.sum_le (u := fun k ↦ f k - 2 * P)
        (fun _ _ hjk ↦ by linarith [hf_mono hjk])
        fun k ↦ ⟨by linarith [(hf_mem k).1], by linarith [(hf_mem k).2]⟩
    · have hc : ∑ k ∈ Finset.range n, edist (u (f (k + 1))) (u (f k)) =
          ∑ k ∈ Finset.range n, edist (u (f (k + 1) + 2 * P)) (u (f k + 2 * P)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hper, hper]
      rw [hc]; exact eVariationOn.sum_le (u := fun k ↦ f k + 2 * P)
        (fun _ _ hjk ↦ by linarith [hf_mono hjk])
        fun k ↦ ⟨by linarith [(hf_mem k).1], by linarith [(hf_mem k).2]⟩
  rw [h1, h2, hshift, add_comm]

private lemma eVariationOn_Icc_ne_top_of_h4 {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) : eVariationOn u₀ (Icc (-P) P) ≠ ⊤ := by
  have hP := h4.P_pos; have hLP := h4.LP_nonneg
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le ?_ :
    eVariationOn u₀ (Icc (-P) P) ≤ ENNReal.ofReal (4 * LP * P))
  rintro ⟨n, f, hf_mono, hf_mem⟩
  have hterm : ∀ k ∈ Finset.range n, edist (u₀ (f (k + 1))) (u₀ (f k)) ≤
      ENNReal.ofReal ((u₀ (f (k + 1)) - u₀ (f k)) + 2 * LP * (f (k + 1) - f k)) := fun k _ ↦ by
    have hk_le := hf_mono (Nat.le_succ k)
    have hm := h4.ramp_monotone hk_le; dsimp only at hm
    have hb_nn : 0 ≤ LP * (f (k + 1) - f k) := mul_nonneg hLP (sub_nonneg.2 hk_le)
    rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (u₀ (f (k + 1)) - u₀ (f k)) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg]; linarith
    · rw [abs_of_nonneg hpos]; linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
    have hk_le := hf_mono (Nat.le_succ k); have hm := h4.ramp_monotone hk_le; dsimp only at hm
    linarith [mul_nonneg hLP (sub_nonneg.2 hk_le)]]
  refine ENNReal.ofReal_le_ofReal ?_
  have htele : ∑ k ∈ Finset.range n, ((u₀ (f (k + 1)) - u₀ (f k)) + 2 * LP * (f (k + 1) - f k)) =
      (u₀ (f n) + 2 * LP * f n) - (u₀ (f 0) + 2 * LP * f 0) := by
    simp_rw [show ∀ k, (u₀ (f (k + 1)) - u₀ (f k)) + 2 * LP * (f (k + 1) - f k) =
      (u₀ (f (k + 1)) + 2 * LP * f (k + 1)) - (u₀ (f k) + 2 * LP * f k) from fun _ ↦ by ring]
    exact Finset.sum_range_sub (fun k ↦ u₀ (f k) + 2 * LP * f k) n
  have hm1 := h4.ramp_monotone (hf_mem n).2; have hm2 := h4.ramp_monotone (hf_mem 0).1
  have hperP : u₀ P = u₀ (-P) := by simpa [show -P + 2 * P = P by ring] using h4.per (-P)
  dsimp only at hm1 hm2
  linarith [hm1, hm2, mul_le_mul_of_nonneg_left (hf_mem n).2 hLP,
    mul_le_mul_of_nonneg_left (hf_mem 0).1 hLP]

/-- Discrete total variation of `schemeIC u₀ P N` is bounded by `periodicTV P u₀` under `(H4)`. -/
theorem discreteTV_schemeIC_le {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) {N : ℕ} (hN : 0 < N) :
    discreteTV (schemeIC u₀ P N) ≤ periodicTV P u₀ := by
  have hdx := gridDx_pos h4.P_pos hN
  rw [periodicTV_def, ← ENNReal.ofReal_le_iff_le_toReal (eVariationOn_Icc_ne_top_of_h4 h4),
    ← eVariationOn_Icc_periodic_shift h4.P_pos.le h4.per, discreteTV_def]
  have hterm_eq : ∀ k ∈ Finset.range (2 * N),
      |schemeIC u₀ P N ((k : ZMod (2 * N)) + 1) - schemeIC u₀ P N (k : ZMod (2 * N))| =
      |u₀ (((k + 1 : ℕ) : ℝ) * gridDx P N) - u₀ ((k : ℝ) * gridDx P N)| := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [schemeIC_apply, schemeIC_apply, periodic_gridPoint_add_one h4.per hN _,
      gridPoint_coe_natCast P hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [Finset.sum_congr rfl hterm_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
    Finset.sum_congr rfl fun _ _ ↦ show ENNReal.ofReal _ = edist _ _ by
      rw [← Real.dist_eq, ← edist_dist]]
  refine eVariationOn.sum_le_of_monotoneOn_Iic
    (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hdx.le) fun k hk ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hdx.le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hdx.le).trans_eq
    (by push_cast; rw [mul_comm, gridDx_mul_two_nat P hN])

private lemma inv_one_sub_pow_le_exp {T LP : ℝ} {K : ℝ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : 2 * r < 1) {n NT : ℕ} (hn : n ≤ NT) (hNT : 0 < NT)
    (hr_eq : r = 5 * LP * (T / NT) * l1NormReal K) :
    (1 - r)⁻¹ ^ n ≤ Real.exp (10 * LP * T * l1NormReal K) := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hinv_le : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    have := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg r] : 1 ≤ (1 + 2 * r) * (1 - r))
      (inv_nonneg.2 h1r_pos.le)
    rwa [one_mul, mul_assoc, mul_inv_cancel₀ h1r_pos.ne', mul_one] at this
  refine (pow_le_pow_left₀ (inv_nonneg.2 h1r_pos.le)
    (hinv_le.trans (add_comm 1 (2 * r) ▸ Real.add_one_le_exp (2 * r))) n).trans ?_
  rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by linarith)).trans_eq
    (by rw [hr_eq]; field_simp [Nat.cast_ne_zero.mpr hNT.ne']; ring)

/-- **Theorem 1, Section 4.1 (Well-posedness, uniform `L^∞`, monotonicity, and `TV` bounds)**
(`\label{thm.scheme}`, `\label{sec.wellpos}`, `\label{Linftybounddis}`, `\label{TVestim}`). -/
theorem scheme_wellposed {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT) :
    ∃! u : Fin (NT + 1) → ZMod (2 * N) → ℝ,
      IsSchemeSolution T P LP K u₀ M N NT u ∧
      (∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) ∧
      (∀ n i, 0 ≤ discreteGrad P N (u n) i + LP) ∧
      (∀ n, discreteTV (u n) ≤ periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) := by
  classical
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hLP := h4.LP_nonneg; have hdt := gridDt_pos hT hNT
  set α := linftyAlpha P LP T K u₀; set r := 5 * LP * gridDt T NT * l1NormReal K
  have hr_nn : 0 ≤ r := by have := l1NormReal_nonneg K; positivity
  have hr_half : 2 * r < 1 := by
    have := l1NormReal_nonneg K; have := linftyAlpha_nonneg P LP T K u₀
    have : 0 ≤ 10 * LP * l1NormReal K * gridDt T NT := by positivity
    dsimp only [r]; nlinarith [(satisfiesCFLTime_iff T P LP K u₀ NT).mp hcflT]
  have hr_lt1 : r < 1 := by linarith
  have hr_eq : r = 5 * LP * (T / NT) * l1NormReal K := by simp only [r, gridDt_def]
  have hcflR_step : 5 * l1NormReal K * (gridDt T NT / gridDx P N) * (α + 1) ≤ 1 := by
    linarith [hcflR.1]
  let stepFn : (ZMod (2 * N) → ℝ) → (ZMod (2 * N) → ℝ) := fun uPrev ↦
    if h : ∀ i, |uPrev i| ≤ α then
      Classical.choose (scheme_step_exists_unique
        hK.integrable hP hM hMN hT hNT hLP hcflT hcflR h)
    else 0
  have hstepFn_eq : ∀ uPrev (hu : ∀ i, |uPrev i| ≤ α),
      (∀ i, |stepFn uPrev i| ≤ α + 1) ∧ schemeStepEq T P LP K M N NT uPrev (stepFn uPrev) := by
    intro uPrev hu
    have h_ex := (Classical.choose_spec
      (scheme_step_exists_unique hK.integrable hP hM hMN hT hNT hLP hcflT hcflR hu)).1
    rwa [show Classical.choose
      (scheme_step_exists_unique hK.integrable hP hM hMN hT hNT hLP hcflT hcflR hu) =
      stepFn uPrev by simp only [stepFn, dite_eq_left hu]] at h_ex
  let seq : ℕ → ZMod (2 * N) → ℝ := Nat.rec (schemeIC u₀ P N) (fun _ uPrev ↦ stepFn uPrev)
  have hseq_prop : ∀ n ≤ NT,
      (∀ i, |seq n i| ≤ (1 - r)⁻¹ ^ n * linftyNormPer P u₀) ∧ (∀ i, |seq n i| ≤ α) ∧
      (∀ i, 0 ≤ discreteGrad P N (seq n) i + LP) ∧
      discreteTV (seq n) ≤ (1 - r)⁻¹ ^ n * periodicTV P u₀ := by
    intro n; induction n with
    | zero =>
      intro _
      have h_linf : ∀ i, |seq 0 i| ≤ (1 - r)⁻¹ ^ 0 * linftyNormPer P u₀ := by
        simpa [seq] using schemeIC_abs_le h4 N
      have h_alpha : ∀ i, |seq 0 i| ≤ α := fun i ↦ (h_linf i).trans <| by
        dsimp only [α]; rw [pow_zero, one_mul, linftyAlpha_def]
        exact le_mul_of_one_le_right (linftyNormPer_nonneg P u₀)
          (Real.one_le_exp (by have := l1NormReal_nonneg K; positivity))
      exact ⟨h_linf, h_alpha, schemeIC_grad_nonneg h4 hN,
        by simpa [seq] using discreteTV_schemeIC_le h4 hN⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨ih_linf, ih_alpha, ih_grad, ih_tv⟩ := ih (Nat.le_of_succ_le hk_le)
      obtain ⟨hnext_bd, hstep⟩ := hstepFn_eq (seq k) ih_alpha
      have h_linf : ∀ i, |seq (k + 1) i| ≤ (1 - r)⁻¹ ^ (k + 1) * linftyNormPer P u₀ := fun i ↦
        ((scheme_step_linfty_step hK.integrable hP hM hMN hdt hLP ih_linf hnext_bd hcflR_step
          hr_lt1 hstep).2 i).trans_eq (by dsimp only [r]; rw [pow_succ', mul_assoc]; ring)
      have h_alpha : ∀ i, |seq (k + 1) i| ≤ α := fun i ↦ (h_linf i).trans <| by
        dsimp only [α]; rw [linftyAlpha_def, mul_comm (linftyNormPer P u₀)]
        exact mul_le_mul_of_nonneg_right (inv_one_sub_pow_le_exp hr_nn hr_half hk_le hNT hr_eq)
          (linftyNormPer_nonneg P u₀)
      have h_tv : discreteTV (seq (k + 1)) ≤ (1 - r)⁻¹ ^ (k + 1) * periodicTV P u₀ :=
        ((scheme_step_discreteTV_step hK.integrable hP hM hMN hdt hLP hnext_bd hcflR.1.le
          hr_lt1 hstep).trans (mul_le_mul_of_nonneg_left ih_tv
          (inv_nonneg.2 (sub_pos.2 hr_lt1).le))).trans_eq
          (by dsimp only [r]; rw [pow_succ', mul_assoc]; ring)
      exact ⟨h_linf, h_alpha, scheme_step_grad_nonneg hK.integrable hP hM hMN hdt hnext_bd
        hcflR.1.le ih_grad hstep, h_tv⟩
  let u : Fin (NT + 1) → ZMod (2 * N) → ℝ := fun n ↦ seq n.1
  have hu_sol : IsSchemeSolution T P LP K u₀ M N NT u :=
    ⟨rfl, fun n ↦ (hstepFn_eq (seq n.1) (hseq_prop n.1 n.2.le).2.1).2⟩
  refine ⟨u, ⟨hu_sol, fun n ↦ (hseq_prop n.1 (Nat.lt_succ_iff.mp n.2)).2.1,
      fun n ↦ (hseq_prop n.1 (Nat.lt_succ_iff.mp n.2)).2.2.1, fun n ↦ ?_⟩, ?_⟩
  · refine (hseq_prop n.1 (Nat.lt_succ_iff.mp n.2)).2.2.2.trans ?_; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (inv_one_sub_pow_le_exp hr_nn hr_half
      (Nat.lt_succ_iff.mp n.2) hNT hr_eq) (periodicTV_nonneg P u₀)
  · rintro w ⟨hw_sol, hw_alpha, _, _⟩; ext ⟨k, hk⟩
    have hw_eq : ∀ m (hm : m < NT + 1), w ⟨m, hm⟩ = u ⟨m, hm⟩ := by
      intro m; induction m with
      | zero =>
        intro hm
        rw [show (⟨0, hm⟩ : Fin (NT + 1)) = 0 from Fin.ext rfl, hw_sol.1, hu_sol.1]
      | succ j ih =>
        intro hj; have hj_lt : j < NT := Nat.lt_of_succ_lt_succ hj
        have h_ex := scheme_step_exists_unique hK.integrable hP hM hMN hT hNT hLP hcflT hcflR
          (fun i ↦ hw_alpha ⟨j, Nat.lt_succ_of_lt hj_lt⟩ i)
        have hu_step : schemeStepEq T P LP K M N NT (w ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
            (u ⟨j + 1, hj⟩) := by rw [ih (Nat.lt_succ_of_lt hj_lt)]; exact hu_sol.2 ⟨j, hj_lt⟩
        exact h_ex.unique
          ⟨fun i ↦ (hw_alpha ⟨j + 1, hj⟩ i).trans (by linarith), hw_sol.2 ⟨j, hj_lt⟩⟩
          ⟨fun i ↦ ((hseq_prop (j + 1) hj_lt).2.1 i).trans (by linarith), hu_step⟩
    exact congrFun (hw_eq k hk) _

/-- **Remark 5**: one-step adaptive well-posedness, gradient nonnegativity, and
`‖u^{n+1}‖_∞ ≤ 2 ‖u^n‖_∞` under the adaptive CFL conditions on `Δt_{n+1}` and `Δt_{n+1} / Δx`. -/
theorem adaptive_scheme_step {dt P LP B : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    (hdt : 0 < dt) (hLP : 0 ≤ LP) {uPrev : ZMod (2 * N) → ℝ} (huPrev : ∀ i, |uPrev i| ≤ B)
    (hcflT : 10 * LP * l1NormReal K * dt * (B + 1) < 1)
    (hcflR : 10 * l1NormReal K * (dt / gridDx P N) * (B + 1) < 1) :
    (∃! uNext : ZMod (2 * N) → ℝ,
      (∀ i, |uNext i| ≤ B + 1) ∧ schemeStepEqDt dt P LP K M N uPrev uNext) ∧
    (∀ uNext : ZMod (2 * N) → ℝ,
      (∀ i, |uNext i| ≤ B + 1) → schemeStepEqDt dt P LP K M N uPrev uNext →
      (∀ i, |uNext i| ≤ 2 * B) ∧
        ((∀ i, 0 ≤ discreteGrad P N uPrev i + LP) →
          ∀ i, 0 ≤ discreteGrad P N uNext i + LP)) := by
  have hB : 0 ≤ B := (abs_nonneg (uPrev 0)).trans (huPrev 0)
  have hB1 : 0 < B + 1 := by linarith
  have hc1 : 10 * B * (dt / gridDx P N) * l1NormReal K ≤ B / (B + 1) := (le_div_iff₀ hB1).2 <| by
    have := mul_le_mul_of_nonneg_left hcflR.le hB; linarith
  have hc2 : 5 * dt * LP * l1NormReal K < 1 / (2 * (B + 1)) := (lt_div_iff₀ (by linarith)).2 <| by
    rw [show 5 * dt * LP * l1NormReal K * (2 * (B + 1)) =
      10 * LP * l1NormReal K * dt * (B + 1) by ring]; exact hcflT
  have hsum_lt : B / (B + 1) + 1 / (2 * (B + 1)) < 1 := by
    rw [div_add_div _ _ hB1.ne' (by linarith : 2 * (B + 1) ≠ 0),
      div_lt_one (mul_pos hB1 (by linarith))]; nlinarith
  refine ⟨scheme_step_exists_unique_core hK hP hM hMN hdt hLP huPrev hcflT hcflR (by linarith),
    fun uNext huNext hstep ↦ ?_⟩
  have hT_half : 5 * LP * dt * l1NormReal K < 1 / 2 := by
    have := l1NormReal_nonneg K; nlinarith
  have hlinf := scheme_step_linfty_step hK hP hM hMN hdt hLP huPrev huNext (by linarith)
    (by linarith) hstep
  have hinv_le : (1 - 5 * LP * dt * l1NormReal K)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hlinf.1]; linarith
  exact ⟨fun i ↦ (hlinf.2 i).trans (mul_le_mul_of_nonneg_right hinv_le hB),
    fun hprev ↦ scheme_step_grad_nonneg hK hP hM hMN hdt huNext hcflR.le hprev hstep⟩

end Papers.arxiv_2501_18428
