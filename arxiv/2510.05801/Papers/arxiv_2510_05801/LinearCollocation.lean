module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import Papers.arxiv_2510_05801.LinearInterpolation
public import Papers.arxiv_2510_05801.OperatorNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous Piecewise Linear Collocation Scheme in Integral Hölder Spaces

Uniform-grid piecewise linear collocation for nonlinear Volterra equations on `unitInterval`,
equivalence with a lower-triangular system on `Fin N → ℝ` (`\eqref{eqn:LinearCollocationScheme}`–
`\eqref{eqn:LinearCollocationSystemCoeff}` in `main.tex`,
`arXiv:2510.05801v1`; lines 557, 566 write `x(t_i)` for `x_h(t_i)`), unique solvability for
`‖G‖ * L < 2 * N`, unrestricted residual bounds (`linearCollocation_error_le_aposteriori`), a priori
`J_{α, β}[0, 1]` convergence (`\label{thm:LinearCollocationConvergence}`,
`\eqref{eqn:LinearCollocationError}`) for `0 < α < β` and `α = β` when `M_G * L ≤ N`, and an
`N = 1` step-size counterexample (`counterexample_thm2_coarse_grid`) under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2510_05801
open Filter IntegralHolder MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
section CollocationScheme
private lemma hatBasis_cell_eval {N : ℕ} (hN : 0 < N) (i : Fin N) {s : ℝ}
    (hs₀ : (i.1 : ℝ) / (N : ℝ) ≤ s) (hs₁ : s ≤ ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :
    hatBasis N i.castSucc s = (N : ℝ) * (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) - s) ∧
      hatBasis N i.succ s = (N : ℝ) * (s - (i.1 : ℝ) / (N : ℝ)) ∧ s ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 1 - |s - (i.1 : ℝ) / N| * N = (N : ℝ) * (((i.1 + 1 : ℕ) : ℝ) / N - s) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs₀)]; push_cast; field_simp; ring
  have h2 : 1 - |s - ((i.1 + 1 : ℕ) : ℝ) / N| * N = (N : ℝ) * (s - (i.1 : ℝ) / N) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hs₁), neg_sub]; push_cast; field_simp; ring
  exact ⟨by rw [hatBasis_def, Fin.val_castSucc, h1, max_eq_right (mul_nonneg hNpos.le
      (sub_nonneg.mpr hs₁))], by rw [hatBasis_def, Fin.val_succ, h2, max_eq_right (mul_nonneg
      hNpos.le (sub_nonneg.mpr hs₀))], (div_nonneg (Nat.cast_nonneg _) hNpos.le).trans hs₀,
    hs₁.trans (div_le_one_of_le₀ (by exact_mod_cast i.2 : ((i.1 + 1 : ℕ) : ℝ) ≤ N) hNpos.le)⟩
/-- Piecewise affine predicate on `unitInterval` over the `N`-cell uniform grid. -/
@[expose] def IsPiecewiseAffineUniform (N : ℕ) (y : C(unitInterval, ℝ)) : Prop :=
  ∀ k : Fin N, ∃ a b : ℝ, ∀ t : unitInterval,
    (k.1 : ℝ) / (N : ℝ) ≤ t.1 → t.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) → y t = a * t.1 + b
@[simp, grind =] theorem isPiecewiseAffineUniform_iff {N : ℕ} {y : C(unitInterval, ℝ)} :
    IsPiecewiseAffineUniform N y ↔ ∀ k : Fin N, ∃ a b : ℝ, ∀ t : unitInterval,
      (k.1 : ℝ) / (N : ℝ) ≤ t.1 → t.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) → y t = a * t.1 + b :=
  Iff.rfl
/-- `IsPiecewiseAffineUniform N y` (`0 < N`) holds iff `linearInterp N hN y = y`. -/
theorem isPiecewiseAffineUniform_iff_eq_linearInterp {N : ℕ} (hN : 0 < N) (y : C(unitInterval, ℝ)) :
    IsPiecewiseAffineUniform N y ↔ linearInterp N hN y = y := by
  refine ⟨fun hy ↦ linearInterp_eq_self_of_piecewiseAffine N hN y hy, fun h k ↦ ?_⟩
  let c0 := y (uniformNodeIcc N hN k.castSucc); let c1 := y (uniformNodeIcc N hN k.succ)
  refine ⟨(N : ℝ) * (c1 - c0), c0 * ((k.1 : ℝ) + 1) - c1 * (k.1 : ℝ), fun t ht₀ ht₁ ↦ ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [← h, linearInterp_eq_on_subinterval N hN y k ht₀ ht₁]; dsimp [c0, c1]; push_cast
  field_simp; ring
/-- Uniform-grid continuous piecewise linear collocation solution `xh : C(unitInterval, ℝ)`. -/
@[expose] def IsLinearCollocationSol (N : ℕ) (hN : 0 < N) (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (xh : C(unitInterval, ℝ)) : Prop := IsPiecewiseAffineUniform N xh ∧
  ∀ n : Fin (N + 1), xh (uniformNodeIcc N hN n) = volterraOp G f xh (uniformNodeIcc N hN n)
@[simp, grind =] theorem isLinearCollocationSol_iff {N : ℕ} {hN : 0 < N}
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)}
    {xh : C(unitInterval, ℝ)} : IsLinearCollocationSol N hN G f xh ↔ IsPiecewiseAffineUniform N xh ∧
      ∀ n : Fin (N + 1), xh (uniformNodeIcc N hN n) = volterraOp G f xh (uniformNodeIcc N hN n) :=
  Iff.rfl
/-- Every continuous piecewise linear collocation solution vanishes at `t = 0`. -/
theorem IsLinearCollocationSol.apply_zero {N : ℕ} {hN : 0 < N}
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)} {xh : C(unitInterval, ℝ)}
    (hxh : IsLinearCollocationSol N hN G f xh) : xh 0 = 0 := by simpa using hxh.2 0
/-- Fixed-point form: `IsLinearCollocationSol N hN G f xh ↔ xh = linearInterp N hN (T xh)`. -/
theorem isLinearCollocationSol_iff_eq_linearInterp_volterraOp {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)}
    {xh : C(unitInterval, ℝ)} :
    IsLinearCollocationSol N hN G f xh ↔ xh = linearInterp N hN (volterraOp G f xh) := by
  refine ⟨fun ⟨hpa, hnod⟩ ↦ ?_, fun hEq ↦ ⟨(isPiecewiseAffineUniform_iff_eq_linearInterp
      hN xh).mpr (by rw [hEq, linearInterp_idem]), fun n ↦ ?_⟩⟩
  · conv_lhs => rw [← (isPiecewiseAffineUniform_iff_eq_linearInterp hN xh).mp hpa]
    ext t; simp only [linearInterp_apply, hnod]
  · conv_lhs => rw [hEq]; exact linearInterp_apply_node (volterraOp G f xh) n
/-- Piecewise linear hat reconstruction `∑ m : Fin N, y m * hatBasis N m.succ t`. -/
noncomputable def nodalHatExtension (N : ℕ) (y : Fin N → ℝ) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ ∑ m : Fin N, y m * hatBasis N m.succ t.1, continuous_finsetSum _ fun m _ ↦
    continuous_const.mul ((continuous_hatBasis N m.succ).comp continuous_subtype_val)⟩
theorem nodalHatExtension_def (N : ℕ) (y : Fin N → ℝ) : nodalHatExtension N y =
    ⟨fun t ↦ ∑ m : Fin N, y m * hatBasis N m.succ t.1, continuous_finsetSum _ fun m _ ↦
      continuous_const.mul ((continuous_hatBasis N m.succ).comp continuous_subtype_val)⟩ := by rfl
@[simp, grind =] theorem nodalHatExtension_apply (N : ℕ) (y : Fin N → ℝ) (t : unitInterval) :
    nodalHatExtension N y t = ∑ m : Fin N, y m * hatBasis N m.succ t.1 := by rfl
/-- `nodalHatExtension N y` vanishes at `0 : unitInterval`. -/
theorem nodalHatExtension_apply_zero (N : ℕ) (y : Fin N → ℝ) : nodalHatExtension N y 0 = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [nodalHatExtension_apply]
  rw [nodalHatExtension_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [show ((0 : unitInterval) : ℝ) = ((0 : Fin (N + 1)).1 : ℝ) / (N : ℝ) by simp,
    hatBasis_apply_node hN m.succ 0]; simp [Fin.succ_ne_zero m]
/-- At each positive grid node `(m + 1) / N`, `nodalHatExtension N y` equals `y m`. -/
theorem nodalHatExtension_apply_succ {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) (m : Fin N) :
    nodalHatExtension N y (uniformNodeIcc N hN m.succ) = y m := by
  rw [nodalHatExtension_apply, coe_uniformNodeIcc]; simp only [hatBasis_apply_node hN,
    Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- `linearInterp N hN` reproduces `nodalHatExtension N y`. -/
theorem linearInterp_nodalHatExtension {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    linearInterp N hN (nodalHatExtension N y) = nodalHatExtension N y := by
  ext t; rw [linearInterp_apply, Fin.sum_univ_succ, uniformNodeIcc_zero,
    nodalHatExtension_apply_zero, zero_mul, zero_add, nodalHatExtension_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [nodalHatExtension_apply_succ hN y m]
/-- `nodalHatExtension N y` is piecewise affine on the `N`-cell uniform partition. -/
theorem isPiecewiseAffineUniform_nodalHatExtension {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    IsPiecewiseAffineUniform N (nodalHatExtension N y) :=
  (isPiecewiseAffineUniform_iff_eq_linearInterp hN _).mpr (linearInterp_nodalHatExtension hN y)
/-- Reconstruction of piecewise affine `xh` (`xh 0 = 0`) from its `N` positive node values. -/
theorem nodalHatExtension_eq_of_isPiecewiseAffineUniform {N : ℕ} (hN : 0 < N)
    {xh : C(unitInterval, ℝ)} (hpa : IsPiecewiseAffineUniform N xh) (h0 : xh 0 = 0) :
    nodalHatExtension N (fun m ↦ xh (uniformNodeIcc N hN m.succ)) = xh := by
  conv_rhs => rw [← (isPiecewiseAffineUniform_iff_eq_linearInterp hN xh).mp hpa]
  ext t; rw [linearInterp_apply, Fin.sum_univ_succ, uniformNodeIcc_zero, h0, zero_mul, zero_add,
    nodalHatExtension_apply]
private lemma fin_cases_zero_castSucc {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    Fin.cases (motive := fun _ ↦ ℝ) (0 : ℝ) y i.castSucc = if i.1 = 0 then 0
      else y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rcases N with _ | m; · exact i.elim0
  cases i using Fin.cases with
  | zero => simp [Fin.castSucc_zero]
  | succ k =>
    rw [show k.succ.castSucc = k.castSucc.succ by rfl, Fin.cases_succ]
    simp only [Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; rfl
/-- Two-term Lagrange hat expansion of `nodalHatExtension N y` on cell `[i / N, (i + 1) / N]`. -/
theorem nodalHatExtension_eq_on_subinterval {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) (i : Fin N)
    {s : unitInterval} (hs₀ : (i.1 : ℝ) / (N : ℝ) ≤ s.1)
    (hs₁ : s.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)) : nodalHatExtension N y s =
      Fin.cases (0 : ℝ) y i.castSucc * hatBasis N i.castSucc s.1 + y i * hatBasis N i.succ s.1 := by
  have hleft : nodalHatExtension N y (uniformNodeIcc N hN i.castSucc) =
      Fin.cases (motive := fun _ ↦ ℝ) (0 : ℝ) y i.castSucc := by
    rcases N with _ | m; · exact i.elim0
    cases i using Fin.cases with
    | zero => rw [Fin.castSucc_zero, uniformNodeIcc_zero, nodalHatExtension_apply_zero]; rfl
    | succ k =>
      rw [show k.succ.castSucc = k.castSucc.succ by rfl, Fin.cases_succ]
      exact nodalHatExtension_apply_succ hN y k.castSucc
  obtain ⟨hb0, hb1, _⟩ := hatBasis_cell_eval hN i hs₀ hs₁
  conv_lhs => rw [← linearInterp_nodalHatExtension hN y]
  rw [linearInterp_eq_on_subinterval _ hN _ i hs₀ hs₁, hleft,
    nodalHatExtension_apply_succ hN y i, hb0, hb1]; ring
/-- Lower-triangular collocation system map on `Fin N → ℝ` summing cell integrals up to `n`. -/
noncomputable def linearCollocationSystemMap (N : ℕ) (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) (f : C(unitInterval × ℝ, ℝ)) (y : Fin N → ℝ) :
    Fin N → ℝ := fun n ↦ ∑ i ∈ Finset.Iic n,
  ∫ s in ((i.1 : ℝ) / (N : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
    G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
      f (unitClampIcc s, nodalHatExtension N y (unitClampIcc s))
theorem linearCollocationSystemMap_def (N : ℕ) (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) (f : C(unitInterval × ℝ, ℝ)) (y : Fin N → ℝ) :
    linearCollocationSystemMap N hN G f y = fun n ↦ ∑ i ∈ Finset.Iic n,
      ∫ s in ((i.1 : ℝ) / (N : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
        G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
          f (unitClampIcc s, nodalHatExtension N y (unitClampIcc s)) := by rfl
@[simp, grind =] theorem linearCollocationSystemMap_apply (N : ℕ) (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) (f : C(unitInterval × ℝ, ℝ))
    (y : Fin N → ℝ) (n : Fin N) : linearCollocationSystemMap N hN G f y n = ∑ i ∈ Finset.Iic n,
      ∫ s in ((i.1 : ℝ) / (N : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
        G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
          f (unitClampIcc s, nodalHatExtension N y (unitClampIcc s)) := by rfl
private lemma sum_Iic_cell_integrals_eq {N : ℕ} {g : ℝ → ℝ} (hg : Continuous g) (n : Fin N) :
    (∑ i ∈ Finset.Iic n, ∫ s in ((i.1 : ℝ) / (N : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)), g s) =
      ∫ s in (0 : ℝ)..(((n.1 + 1 : ℕ) : ℝ) / (N : ℝ)), g s := by
  rw [Finset.sum_bij (s := Finset.Iic n) (t := Finset.range (n.1 + 1))
    (g := fun k ↦ ∫ s in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g s) (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hi : i ≤ n)))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Nat.lt_of_le_of_lt
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) n.2⟩,
      Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩) (fun _ _ ↦ rfl)]
  have hrec : ∀ m : ℕ, (∑ k ∈ Finset.range m,
      ∫ s in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g s) =
        ∫ s in (0 : ℝ)..((m : ℝ) / (N : ℝ)), g s := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 ((m : ℝ) / N))
        (hg.intervalIntegrable ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N))]
  exact hrec (n.1 + 1)
/-- `linearCollocationSystemMap N hN G f y n` equals `volterraOp` at `(n + 1) / N`. -/
theorem linearCollocationSystemMap_eq_volterraOp (N : ℕ) (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) (f : C(unitInterval × ℝ, ℝ))
    (y : Fin N → ℝ) (n : Fin N) : linearCollocationSystemMap N hN G f y n =
      volterraOp G f (nodalHatExtension N y) (uniformNodeIcc N hN n.succ) := by
  have hg : Continuous (fun s : ℝ ↦ G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
      f (unitClampIcc s, nodalHatExtension N y (unitClampIcc s))) :=
    (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
      (f.continuous.comp (continuous_unitClampIcc.prodMk
        ((nodalHatExtension N y).continuous.comp continuous_unitClampIcc)))
  rw [linearCollocationSystemMap_apply, sum_Iic_cell_integrals_eq hg n, volterraOp_apply,
    coe_uniformNodeIcc, Fin.val_succ]
/-- `nodalHatExtension N y` is a collocation solution iff `y` is a system fixed point. -/
theorem nodalHatExtension_isLinearCollocationSol_iff {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)} {y : Fin N → ℝ} :
    IsLinearCollocationSol N hN G f (nodalHatExtension N y) ↔
      y = linearCollocationSystemMap N hN G f y := by
  refine ⟨fun ⟨_, hnod⟩ ↦ funext fun n ↦ by rw [linearCollocationSystemMap_eq_volterraOp,
      ← hnod n.succ, nodalHatExtension_apply_succ hN y n],
    fun hy ↦ ⟨isPiecewiseAffineUniform_nodalHatExtension hN y, Fin.cases ?_ fun n ↦ ?_⟩⟩
  · rw [uniformNodeIcc_zero, nodalHatExtension_apply_zero, volterraOp_apply_zero]
  · rw [nodalHatExtension_apply_succ hN y n, ← linearCollocationSystemMap_eq_volterraOp]
    exact congrFun hy n
/-- Equivalence between collocation solutions and fixed points of `linearCollocationSystemMap`. -/
theorem isLinearCollocationSol_iff_exists_systemFixedPt {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)}
    {xh : C(unitInterval, ℝ)} : IsLinearCollocationSol N hN G f xh ↔
      ∃ y : Fin N → ℝ, y = linearCollocationSystemMap N hN G f y ∧ xh = nodalHatExtension N y := by
  refine ⟨fun hxh ↦ ?_, fun ⟨y, hy, hxh⟩ ↦ hxh ▸
    (nodalHatExtension_isLinearCollocationSol_iff hN).mpr hy⟩
  let y : Fin N → ℝ := fun m ↦ xh (uniformNodeIcc N hN m.succ)
  have hx_eq : xh = nodalHatExtension N y :=
    (nodalHatExtension_eq_of_isPiecewiseAffineUniform hN hxh.1 hxh.apply_zero).symm
  exact ⟨y, (nodalHatExtension_isLinearCollocationSol_iff hN).mp (hx_eq ▸ hxh), hx_eq⟩
end CollocationScheme
section SolvabilityAndConvergence
private lemma integral_hatBasis_cell {N : ℕ} (hN : 0 < N) (k : Fin N) :
    (∫ s in ((k.1 : ℝ) / (N : ℝ))..(((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)), hatBasis N k.castSucc s) =
      1 / (2 * (N : ℝ)) ∧ (∫ s in ((k.1 : ℝ) / (N : ℝ))..(((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
      hatBasis N k.succ s) = 1 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℝ := (k.1 : ℝ) / (N : ℝ); let b : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.1) hNpos.le
  have hd0 : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun r : ℝ ↦ -((N : ℝ) / 2) * ((b - r) * (b - r)))
      ((N : ℝ) * (b - s)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ b - r) (0 - 1) s :=
      (hasDerivAt_const s b).sub (hasDerivAt_id s)
    convert (hsub.mul hsub).const_mul (-((N : ℝ) / 2)) using 1; ring
  have hd1 : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun r : ℝ ↦ ((N : ℝ) / 2) * ((r - a) * (r - a)))
      ((N : ℝ) * (s - a)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - a) (1 - 0) s :=
      (hasDerivAt_id s).sub (hasDerivAt_const s a)
    convert (hsub.mul hsub).const_mul ((N : ℝ) / 2) using 1; ring
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_congr (fun s hs ↦
        (hatBasis_cell_eval hN k (Set.uIcc_of_le hab ▸ hs).1 (Set.uIcc_of_le hab ▸ hs).2).1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd0
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b)]
    dsimp [a, b]; push_cast; field_simp; ring
  · rw [intervalIntegral.integral_congr (fun s hs ↦
        (hatBasis_cell_eval hN k (Set.uIcc_of_le hab ▸ hs).1 (Set.uIcc_of_le hab ▸ hs).2).2.1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)]
    dsimp [a, b]; push_cast; field_simp; ring
private lemma lipschitz_const_nonneg {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|) : 0 ≤ L := by
  have h := hf_lip 0 1 0; simp only [sub_zero, abs_one, mul_one] at h; exact (abs_nonneg _).trans h
private lemma linearCollocationSystemMap_step_sub_le {N : ℕ} (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    {y z : Fin N → ℝ} (n : Fin N) (hprev : ∀ i : Fin N, i.1 < n.1 → y i = z i) :
    |linearCollocationSystemMap N hN G f y n - linearCollocationSystemMap N hN G f z n| ≤
      (‖G‖ * L / (2 * (N : ℝ))) * |y n - z n| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs_eq_of : ∀ i : Fin N, i.1 ≤ n.1 → Fin.cases (motive := fun _ ↦ ℝ) (0 : ℝ) y i.castSucc =
      Fin.cases (motive := fun _ ↦ ℝ) (0 : ℝ) z i.castSucc := fun i hle ↦ by
    rw [fin_cases_zero_castSucc y i, fin_cases_zero_castSucc z i]; split_ifs with hi; · rfl
    exact hprev _ (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hi) zero_lt_one) hle)
  let cellInt (w : Fin N → ℝ) (i : Fin N) : ℝ :=
    ∫ s in ((i.1 : ℝ) / (N : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
      G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
        f (unitClampIcc s, nodalHatExtension N w (unitClampIcc s))
  rw [linearCollocationSystemMap_apply, linearCollocationSystemMap_apply]
  change |∑ i ∈ Finset.Iic n, cellInt y i - ∑ i ∈ Finset.Iic n, cellInt z i| ≤ _
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr le_rfl),
    Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr <| by
      have hle : i ≤ n := Finset.mem_Iic.mp (Finset.mem_of_mem_erase hi : i ∈ Finset.Iic n)
      have hai : (i.1 : ℝ) / N ≤ ((i.1 + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hNpos.le
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hai] at hs
      have hc : (unitClampIcc s : ℝ) = s :=
        unitClampIcc_of_mem (hatBasis_cell_eval hN i hs.1 hs.2).2.2
      rw [nodalHatExtension_eq_on_subinterval hN y i (hc.symm ▸ hs.1) (hc.symm ▸ hs.2),
        nodalHatExtension_eq_on_subinterval hN z i (hc.symm ▸ hs.1) (hc.symm ▸ hs.2),
        hcs_eq_of i hle,
        hprev i (lt_of_le_of_ne hle fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h))], add_zero]
  let a : ℝ := (n.1 : ℝ) / (N : ℝ); let b : ℝ := ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n.1) hNpos.le
  have hcont_w : ∀ w : Fin N → ℝ, Continuous (fun s : ℝ ↦
      G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
        f (unitClampIcc s, nodalHatExtension N w (unitClampIcc s))) := fun w ↦
    (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
      (f.continuous.comp (continuous_unitClampIcc.prodMk
        ((nodalHatExtension N w).continuous.comp continuous_unitClampIcc)))
  dsimp only [cellInt]; rw [← intervalIntegral.integral_sub ((hcont_w y).intervalIntegrable a b)
    ((hcont_w z).intervalIntegrable a b)]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab
      (((hcont_w y).sub (hcont_w z)).abs.intervalIntegrable a b)
      (((continuous_hatBasis N n.succ).const_mul
        (‖G‖ * L * |y n - z n|)).intervalIntegrable a b) fun s hs ↦ ?_).trans ?_)
  · change |G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
        f (unitClampIcc s, nodalHatExtension N y (unitClampIcc s)) -
      G (uniformNodeIcc N hN n.succ, unitClampIcc s) *
        f (unitClampIcc s, nodalHatExtension N z (unitClampIcc s))| ≤ _
    have hclamp : (unitClampIcc s : ℝ) = s :=
      unitClampIcc_of_mem (hatBasis_cell_eval hN n hs.1 hs.2).2.2
    have hdiff_s : |nodalHatExtension N y (unitClampIcc s) -
        nodalHatExtension N z (unitClampIcc s)| = |y n - z n| * hatBasis N n.succ s := by
      rw [nodalHatExtension_eq_on_subinterval hN y n (hclamp.symm ▸ hs.1) (hclamp.symm ▸ hs.2),
        nodalHatExtension_eq_on_subinterval hN z n (hclamp.symm ▸ hs.1) (hclamp.symm ▸ hs.2),
        hcs_eq_of n le_rfl, hclamp, show Fin.cases 0 z n.castSucc * hatBasis N n.castSucc s +
          y n * hatBasis N n.succ s - (Fin.cases 0 z n.castSucc * hatBasis N n.castSucc s +
          z n * hatBasis N n.succ s) = (y n - z n) * hatBasis N n.succ s by ring,
        abs_mul, abs_of_nonneg (hatBasis_nonneg N n.succ s)]
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (abs_kernel_le_norm G (uniformNodeIcc N hN n.succ) (unitClampIcc s))
      ((hf_lip (unitClampIcc s) _ _).trans_eq (by rw [hdiff_s]))
      (abs_nonneg _) (norm_nonneg G)).trans_eq (by ring)
  · rw [intervalIntegral.integral_const_mul, (integral_hatBasis_cell hN n).2]
    exact le_of_eq (by ring)
/-- Unique solvability of `y = linearCollocationSystemMap N hN G f y` when `‖G‖ * L < 2 * N`. -/
theorem existsUnique_fixedPoint_linearCollocationSystemMap {N : ℕ} (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hstep : ‖G‖ * L < 2 * (N : ℝ)) :
    ∃! y : Fin N → ℝ, y = linearCollocationSystemMap N hN G f y := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let q : ℝ := ‖G‖ * L / (2 * (N : ℝ))
  have hq_nn : 0 ≤ q :=
    div_nonneg (mul_nonneg (norm_nonneg G) (lipschitz_const_nonneg hf_lip)) (by positivity)
  have hq_lt : q < 1 := (div_lt_one (by positivity)).mpr hstep
  have hexists_prefix : ∀ m : ℕ, m ≤ N → ∃ y : Fin N → ℝ, ∀ i : Fin N, i.1 < m →
      y i = linearCollocationSystemMap N hN G f y i := fun m hm ↦ by
    induction m with
    | zero => exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hm); let nk : Fin N := ⟨k, hm⟩
      let Φ : ℝ → ℝ := fun u ↦ linearCollocationSystemMap N hN G f (Function.update y₀ nk u) nk
      have hΦ_contr : ContractingWith ⟨q, hq_nn⟩ Φ := ⟨by exact_mod_cast hq_lt,
        LipschitzWith.of_dist_le_mul fun u v ↦ by
          change dist (Φ u) (Φ v) ≤ q * dist u v; rw [Real.dist_eq, Real.dist_eq]
          have hupd : ∀ i : Fin N, i.1 < nk.1 →
              Function.update y₀ nk u i = Function.update y₀ nk v i := fun i hi ↦ by
            simp [Function.update, show i ≠ nk from fun h ↦ hi.ne (congrArg Fin.val h)]
          simpa only [Function.update_self] using
            linearCollocationSystemMap_step_sub_le hN G hf_lip nk hupd⟩
      let uStar : ℝ := ContractingWith.fixedPoint Φ hΦ_contr
      let y₁ : Fin N → ℝ := Function.update y₀ nk uStar
      refine ⟨y₁, fun i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
      · have hne : i ≠ nk := fun h ↦ hilt.ne (congrArg Fin.val h)
        have hprev : ∀ j : Fin N, j.1 < i.1 → y₁ j = y₀ j := fun j hj ↦
          Function.update_of_ne (fun h ↦ (hj.trans hilt).ne (congrArg Fin.val h)) uStar y₀
        have hstep_zero := linearCollocationSystemMap_step_sub_le hN G hf_lip i hprev
        have hij_ne : y₁ i = y₀ i := Function.update_of_ne hne uStar y₀
        rw [hij_ne, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hstep_zero
        rw [hij_ne, hstep_zero, hy₀ i hilt]
      · have h_eq_nk : i = nk := Fin.ext hieq; subst h_eq_nk
        change Function.update y₀ nk uStar nk = Φ uStar
        rw [Function.update_self, hΦ_contr.fixedPoint_isFixedPt]
  obtain ⟨y, hy⟩ := hexists_prefix N le_rfl
  refine ⟨y, funext fun i ↦ hy i i.2, fun z hz ↦ funext fun n ↦ ?_⟩
  have huniq : ∀ m : ℕ, ∀ i : Fin N, i.1 < m → z i = y i := fun m ↦ by
    induction m with
    | zero => exact fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
      · exact ih i hilt
      · have hstep_le := linearCollocationSystemMap_step_sub_le hN G hf_lip i
          (fun j hj ↦ ih j (hieq ▸ hj))
        rw [← congrFun hz i, ← hy i i.2] at hstep_le
        exact sub_eq_zero.mp (abs_nonpos_iff.mp
          (by nlinarith [abs_nonneg (z i - y i), hq_lt, hstep_le]))
  exact huniq N n n.2
/-- Unique existence of `IsLinearCollocationSol N hN G f xh` when `‖G‖ * L < 2 * N`. -/
theorem existsUnique_isLinearCollocationSol {N : ℕ} (hN : 0 < N)
    (G : C(unitInterval × unitInterval, ℝ)) {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hstep : ‖G‖ * L < 2 * (N : ℝ)) :
    ∃! xh : C(unitInterval, ℝ), IsLinearCollocationSol N hN G f xh := by
  obtain ⟨y, hy, hy_uniq⟩ := existsUnique_fixedPoint_linearCollocationSystemMap hN G hf_lip hstep
  refine ⟨nodalHatExtension N y, (nodalHatExtension_isLinearCollocationSol_iff hN).mpr hy,
    fun xh hxh ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (isLinearCollocationSol_iff_exists_systemFixedPt hN).mp hxh
  rw [hy_uniq z hz]
private lemma gronwall_const_unitInterval {e : C(unitInterval, ℝ)} {c R : ℝ} (hc : 0 ≤ c)
    (hR : 0 ≤ R)
    (hineq : ∀ t : unitInterval, e t ≤ c * (∫ s in (0 : ℝ)..(t : ℝ), e (unitClampIcc s)) + R) :
    ∀ t : unitInterval, e t ≤ (1 + c * Real.exp c) * R := by
  let e1 : ℝ → ℝ := fun s ↦ e (unitClampIcc s)
  have he1_cont : Continuous e1 := e.continuous.comp continuous_unitClampIcc
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, e1 s
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * U t - R * t
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Real.exp (-c * t) * (e1 t - c * U t) - R) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    have hU := intervalIntegral.integral_hasDerivAt_right (he1_cont.intervalIntegrable 0 t)
      he1_cont.aestronglyMeasurable.stronglyMeasurableAtFilter he1_cont.continuousAt
    convert (hexp.mul hU).sub (by simpa using (hasDerivAt_id t).const_mul R) using 1; ring
  have hΦ_anti : AntitoneOn Φ (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hΦ_deriv t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro t ht; rw [(hΦ_deriv t).deriv]
    let tI : unitInterval := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
    have ht_clamp : unitClampIcc t = tI := Subtype.ext (unitClampIcc_of_mem ⟨ht.1.le, ht.2.le⟩)
    have hpt : e1 t - c * U t ≤ R := by dsimp only [e1, U]; rw [ht_clamp]; linarith [hineq tI]
    have hexp_le : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    rcases le_or_gt (e1 t - c * U t) 0 with hnp | hpos
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-c * t)) hnp]
    · linarith [mul_le_mul hexp_le hpt hpos.le zero_le_one]
  intro t
  have hΦ_le : Φ (t : ℝ) ≤ 0 :=
    (hΦ_anti (Set.left_mem_Icc.mpr zero_le_one) t.2 t.2.1).trans_eq (by simp [Φ, U])
  have hU_le : Real.exp (-c * (t : ℝ)) * U (t : ℝ) ≤ R :=
    (by linarith [hΦ_le] : Real.exp (-c * (t : ℝ)) * U (t : ℝ) ≤ R * (t : ℝ)).trans
      ((mul_le_mul_of_nonneg_left t.2.2 hR).trans_eq (mul_one R))
  have hU_exp := mul_le_mul_of_nonneg_left hU_le (Real.exp_nonneg (c * (t : ℝ)))
  rw [← mul_assoc, ← Real.exp_add, show c * (t : ℝ) + -c * (t : ℝ) = 0 by ring,
    Real.exp_zero, one_mul] at hU_exp
  have hU_bound : U (t : ℝ) ≤ Real.exp c * R :=
    hU_exp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [t.2.2])) hR)
  linarith [hineq t, mul_le_mul_of_nonneg_left hU_bound hc]
private lemma abs_volterraOp_sub_le_integral {G : C(unitInterval × unitInterval, ℝ)} {M_G : ℝ}
    (hMG : ‖G‖ ≤ M_G) {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (x y : C(unitInterval, ℝ)) (t : unitInterval) : |volterraOp G f x t - volterraOp G f y t| ≤
      (M_G * L) * ∫ s in (0 : ℝ)..(t : ℝ), |x (unitClampIcc s) - y (unitClampIcc s)| := by
  have hMG0 : 0 ≤ M_G := (norm_nonneg G).trans hMG
  rw [← ContinuousMap.sub_apply, volterraOp_sub_apply, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans
    (intervalIntegral.integral_mono_on t.2.1
      (((G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
        ((f.continuous.comp (continuous_unitClampIcc.prodMk
            (x.continuous.comp continuous_unitClampIcc))).sub
          (f.continuous.comp (continuous_unitClampIcc.prodMk
            (y.continuous.comp continuous_unitClampIcc))))).abs.intervalIntegrable 0 t)
      ((continuous_const.mul (((x.continuous.comp continuous_unitClampIcc).sub
        (y.continuous.comp continuous_unitClampIcc)).abs)).intervalIntegrable 0 t) fun s _ ↦ ?_)
  rw [abs_mul]; exact (mul_le_mul ((abs_kernel_le_norm G t (unitClampIcc s)).trans hMG)
    (hf_lip (unitClampIcc s) _ _) (abs_nonneg _) hMG0).trans_eq (by ring)
/-- Uniqueness of continuous Volterra solutions when `f` is `L`-Lipschitz in its state argument. -/
theorem volterraSolution_unique_of_lipschitz (G : C(unitInterval × unitInterval, ℝ))
    {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    {x y : C(unitInterval, ℝ)} (hx : IsVolterraSolution G f x) (hy : IsVolterraSolution G f y) :
    x = y := by
  let e : C(unitInterval, ℝ) := ⟨fun t ↦ |x t - y t|, (x.continuous.sub y.continuous).abs⟩
  have hc : 0 ≤ ‖G‖ * L := mul_nonneg (norm_nonneg G) (lipschitz_const_nonneg hf_lip)
  have hbound := gronwall_const_unitInterval (e := e) hc le_rfl fun t ↦ by
    change |x t - y t| ≤ (‖G‖ * L) * (∫ s in (0 : ℝ)..(t : ℝ),
      |x (unitClampIcc s) - y (unitClampIcc s)|) + 0
    rw [add_zero]; conv_lhs => rw [isVolterraSolution_iff.mp hx, isVolterraSolution_iff.mp hy]
    exact abs_volterraOp_sub_le_integral le_rfl hf_lip x y t
  ext t; exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [e] using hbound t))
/-- Unrestricted a posteriori Grönwall error bound valid for every `0 < N`. -/
theorem linearCollocation_error_le_aposteriori {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {M_G : ℝ} (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    {x xh : C(unitInterval, ℝ)} (hx : IsVolterraSolution G f x)
    (hxh : IsLinearCollocationSol N hN G f xh) : ‖x - xh‖ ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      ‖volterraOp G f xh - linearInterp N hN (volterraOp G f xh)‖ := by
  have hc : 0 ≤ M_G * L := mul_nonneg ((norm_nonneg G).trans hMG) (lipschitz_const_nonneg hf_lip)
  let ρ : C(unitInterval, ℝ) := volterraOp G f xh - linearInterp N hN (volterraOp G f xh)
  let e : C(unitInterval, ℝ) := ⟨fun t ↦ |x t - xh t|, (x.continuous.sub xh.continuous).abs⟩
  have hxh_eq := (isLinearCollocationSol_iff_eq_linearInterp_volterraOp hN).mp hxh
  have hpt := gronwall_const_unitInterval (e := e) hc (norm_nonneg ρ) fun t ↦ by
    have hsplit : x t - xh t = (volterraOp G f x t - volterraOp G f xh t) + ρ t := by
      dsimp only [ρ]; conv_lhs => rw [isVolterraSolution_iff.mp hx, hxh_eq]
      simp only [ContinuousMap.sub_apply]; ring
    exact (hsplit ▸ abs_add_le _ _).trans (add_le_add (abs_volterraOp_sub_le_integral hMG hf_lip
      x xh t) (by simpa only [Real.norm_eq_abs] using ρ.norm_coe_le_norm t))
  exact (x - xh).norm_le (mul_nonneg (by positivity) (norm_nonneg ρ)) |>.mpr fun t ↦ by
    simpa [Real.norm_eq_abs, e, ρ] using hpt t
private lemma one_add_mul_sum_geom (q : ℝ) (r : ℕ) :
    1 + q * (∑ k ∈ Finset.range r, (1 + q) ^ k) = (1 + q) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]; ring
private lemma cell_integral_abs_linearInterp_le {N : ℕ} (hN : 0 < N) (w : C(unitInterval, ℝ))
    (i : Fin N) : ∫ s in ((i.1 : ℝ) / (N : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
      |linearInterp N hN w (unitClampIcc s)| ≤ (1 / (2 * (N : ℝ))) *
        (|w (uniformNodeIcc N hN i.castSucc)| + |w (uniformNodeIcc N hN i.succ)|) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℝ := (i.1 : ℝ) / (N : ℝ); let b : ℝ := ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hNpos.le
  let E0 : ℝ := |w (uniformNodeIcc N hN i.castSucc)|; let E1 : ℝ := |w (uniformNodeIcc N hN i.succ)|
  have h0_int : IntervalIntegrable (fun s ↦ E0 * hatBasis N i.castSucc s) volume a b :=
    ((continuous_hatBasis N i.castSucc).const_mul E0).intervalIntegrable a b
  have h1_int : IntervalIntegrable (fun s ↦ E1 * hatBasis N i.succ s) volume a b :=
    ((continuous_hatBasis N i.succ).const_mul E1).intervalIntegrable a b
  refine (intervalIntegral.integral_mono_on hab
    (((linearInterp N hN w).continuous.comp continuous_unitClampIcc).abs.intervalIntegrable a b)
    (h0_int.add h1_int) fun s hs ↦ ?_).trans_eq ?_
  · change |linearInterp N hN w (unitClampIcc s)| ≤ _
    obtain ⟨hb0, hb1, hs_mem⟩ := hatBasis_cell_eval hN i hs.1 hs.2
    have hclamp : (unitClampIcc s : ℝ) = s := unitClampIcc_of_mem hs_mem
    have hval : linearInterp N hN w (unitClampIcc s) =
        w (uniformNodeIcc N hN i.castSucc) * hatBasis N i.castSucc s +
        w (uniformNodeIcc N hN i.succ) * hatBasis N i.succ s := by
      rw [linearInterp_eq_on_subinterval N hN w i (hclamp.symm ▸ hs.1) (hclamp.symm ▸ hs.2),
        hclamp, hb0, hb1]; ring
    rw [hval]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hatBasis_nonneg N i.castSucc s),
      abs_of_nonneg (hatBasis_nonneg N i.succ s)]
  · rw [intervalIntegral.integral_add h0_int h1_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, (integral_hatBasis_cell hN i).1,
      (integral_hatBasis_cell hN i).2]; ring
private lemma sum_trapezoid_nodal_le {N : ℕ} (E : Fin (N + 1) → ℝ) (hE : ∀ j, 0 ≤ E j)
    (n : Fin N) : (∑ i ∈ Finset.Iic n, (E i.castSucc + E i.succ)) ≤
      2 * (∑ j ∈ Finset.Iio n.succ, E j) + E n.succ := by
  have hsum1 : ∑ i ∈ Finset.Iic n, E i.castSucc = ∑ j ∈ Finset.Iio n.succ, E j := by
    refine Finset.sum_bij (fun i _ ↦ i.castSucc)
      (fun i hi ↦ Finset.mem_Iio.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hi : i ≤ n)))
      (fun _ _ _ _ h ↦ Fin.castSucc_injective N h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    have hjle : j.1 ≤ n.1 := Nat.lt_succ_iff.mp (Finset.mem_Iio.mp hj : j < n.succ)
    exact ⟨⟨j.1, Nat.lt_of_le_of_lt hjle n.2⟩, Finset.mem_Iic.mpr hjle, rfl⟩
  have hsum2 : ∑ i ∈ Finset.Iic n, E i.succ ≤ (∑ j ∈ Finset.Iio n.succ, E j) + E n.succ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr le_rfl), add_comm (E n.succ)]; gcongr
    rw [← Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_injective N h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hE j)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hle : i ≤ n := Finset.mem_Iic.mp (Finset.mem_of_mem_erase hi : i ∈ Finset.Iic n)
    exact Finset.mem_Iio.mpr (Nat.succ_lt_succ
      (lt_of_le_of_ne hle fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)))
  rw [Finset.sum_add_distrib, hsum1]; linarith
private lemma nodal_error_rec_le {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {M_G : ℝ} (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hstep : M_G * L ≤ (N : ℝ)) {x xh : C(unitInterval, ℝ)}
    (hx : IsVolterraSolution G f x) (hxh : IsLinearCollocationSol N hN G f xh) (n : Fin N) :
    let E : Fin (N + 1) → ℝ := fun m ↦ |x (uniformNodeIcc N hN m) - xh (uniformNodeIcc N hN m)|
    E n.succ ≤ 2 * (M_G * L) * ‖x - linearInterp N hN x‖ +
      (2 * (M_G * L) * (1 / (N : ℝ))) * ∑ j ∈ Finset.Iio n.succ, E j := by
  intro E; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := M_G * L; let h : ℝ := 1 / (N : ℝ); let R : ℝ := ‖x - linearInterp N hN x‖
  have hc0 : 0 ≤ c := mul_nonneg ((norm_nonneg G).trans hMG) (lipschitz_const_nonneg hf_lip)
  have hch_le : c * h ≤ 1 := by dsimp only [h]; rw [mul_one_div]; exact (div_le_one hNpos).mpr hstep
  have hxh_pa : linearInterp N hN xh = xh :=
    (isPiecewiseAffineUniform_iff_eq_linearInterp hN xh).mp hxh.1
  let tm := uniformNodeIcc N hN n.succ
  have hnod : E n.succ = |volterraOp G f x tm - volterraOp G f xh tm| := by
    dsimp only [E, tm]; rw [← hxh.2 n.succ]; conv_lhs => rw [isVolterraSolution_iff.mp hx]
  have hv_le := abs_volterraOp_sub_le_integral hMG hf_lip x xh tm
  have hcont_diff : Continuous (fun s : ℝ ↦ |x (unitClampIcc s) - xh (unitClampIcc s)|) :=
    ((x.continuous.comp continuous_unitClampIcc).sub
      (xh.continuous.comp continuous_unitClampIcc)).abs
  rw [show ((tm : ℝ)) = ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ) by rw [coe_uniformNodeIcc, Fin.val_succ],
    ← sum_Iic_cell_integrals_eq hcont_diff n] at hv_le
  have hcell_le : ∀ i ∈ Finset.Iic n, ∫ s in ((i.1 : ℝ) / N)..(((i.1 + 1 : ℕ) : ℝ) / N),
      |x (unitClampIcc s) - xh (unitClampIcc s)| ≤ R * h + (h / 2) * (E i.castSucc + E i.succ) :=
    fun i _ ↦ by
      let a : ℝ := (i.1 : ℝ) / N; let b : ℝ := ((i.1 + 1 : ℕ) : ℝ) / N
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hNpos.le
      let wFun : ℝ → ℝ := fun s ↦ |(linearInterp N hN (x - xh)) (unitClampIcc s)|
      have hw_cont : Continuous wFun :=
        ((linearInterp N hN (x - xh)).continuous.comp continuous_unitClampIcc).abs
      have hpt_le : ∫ s in a..b, |x (unitClampIcc s) - xh (unitClampIcc s)| ≤
          ∫ s in a..b, (R + wFun s) := by
        refine intervalIntegral.integral_mono_on hab (hcont_diff.intervalIntegrable a b)
          ((continuous_const.add hw_cont).intervalIntegrable a b) fun s _ ↦ ?_
        have hR_pt : |(x - linearInterp N hN x) (unitClampIcc s)| ≤ R := by
          simpa only [Real.norm_eq_abs] using
            (x - linearInterp N hN x).norm_coe_le_norm (unitClampIcc s)
        rw [show x (unitClampIcc s) - xh (unitClampIcc s) =
          (x - linearInterp N hN x) (unitClampIcc s) +
            linearInterp N hN (x - xh) (unitClampIcc s) by rw [linearInterp_sub, hxh_pa]; simp]
        exact (abs_add_le _ _).trans (add_le_add hR_pt le_rfl)
      rw [intervalIntegral.integral_add intervalIntegrable_const (hw_cont.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul,
        show b - a = h by dsimp only [a, b, h]; push_cast; ring, mul_comm h R] at hpt_le
      exact hpt_le.trans (add_le_add le_rfl (by
        simpa only [wFun, ContinuousMap.sub_apply, E, h,
          show 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) / 2 by ring] using
          cell_integral_abs_linearInterp_le hN (x - xh) i))
  have hsum_cells : ∑ i ∈ Finset.Iic n, ∫ s in ((i.1 : ℝ) / N)..(((i.1 + 1 : ℕ) : ℝ) / N),
      |x (unitClampIcc s) - xh (unitClampIcc s)| ≤
        R + h * (∑ j ∈ Finset.Iio n.succ, E j) + (h / 2) * E n.succ := by
    refine (Finset.sum_le_sum hcell_le).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, ← Finset.mul_sum]
    have hle1 : ((n.1 + 1 : ℕ) : ℝ) * h ≤ 1 := by
      dsimp only [h]; rw [mul_one_div]; exact (div_le_one hNpos).mpr (by exact_mod_cast n.2)
    have hcard : ((n.1 + 1 : ℕ) : ℝ) * (R * h) ≤ R :=
      (by ring : ((n.1 + 1 : ℕ) : ℝ) * (R * h) = R * (((n.1 + 1 : ℕ) : ℝ) * h)).le.trans
        ((mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)).trans_eq (mul_one R))
    linarith [mul_le_mul_of_nonneg_left (sum_trapezoid_nodal_le E (fun _ ↦ abs_nonneg _) n)
      (half_pos (one_div_pos.mpr hNpos)).le]
  have hE_raw := (hnod.le.trans (hv_le.trans (mul_le_mul_of_nonneg_left hsum_cells hc0))).trans_eq
    (by dsimp only [c]; ring : c * (R + h * (∑ j ∈ Finset.Iio n.succ, E j) + (h / 2) * E n.succ) =
      c * R + c * h * (∑ j ∈ Finset.Iio n.succ, E j) + (c * h / 2) * E n.succ)
  have hhalf_le : (c * h / 2) * E n.succ ≤ (1 / 2) * E n.succ :=
    mul_le_mul_of_nonneg_right (by linarith [hch_le]) (abs_nonneg _)
  dsimp only [c, h, R] at hE_raw hhalf_le ⊢; linarith
/-- A priori uniform error bound in terms of `‖x - linearInterp N hN x‖` under `M_G * L ≤ N`. -/
theorem linearCollocation_error_le_interp {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {M_G : ℝ} (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hstep : M_G * L ≤ (N : ℝ)) {x xh : C(unitInterval, ℝ)}
    (hx : IsVolterraSolution G f x) (hxh : IsLinearCollocationSol N hN G f xh) :
    ‖x - xh‖ ≤ (1 + 2 * (M_G * L) * Real.exp (2 * (M_G * L))) * ‖x - linearInterp N hN x‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := M_G * L; let R : ℝ := ‖x - linearInterp N hN x‖
  have hc0 : 0 ≤ c := mul_nonneg ((norm_nonneg G).trans hMG) (lipschitz_const_nonneg hf_lip)
  let E : Fin (N + 1) → ℝ := fun m ↦ |x (uniformNodeIcc N hN m) - xh (uniformNodeIcc N hN m)|
  let a0 : ℝ := 2 * c * R; let q : ℝ := 2 * c * (1 / (N : ℝ))
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; positivity
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hE_geom : ∀ k : ℕ, ∀ m : Fin (N + 1), m.1 < k → E m ≤ a0 * (1 + q) ^ m.1 := fun k ↦ by
    induction k with
    | zero => exact fun _ hm ↦ absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      intro m hm; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmlt | hmeq
      · exact ih m hmlt
      · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨n, rfl⟩
        · rw [show E 0 = 0 by simp [E, hx.apply_zero, hxh.apply_zero]]; positivity
        · have hsum_le : ∑ j ∈ Finset.Iio n.succ, E j ≤
              ∑ r ∈ Finset.range (n.1 + 1), a0 * (1 + q) ^ r := by
            rw [Finset.sum_bij (s := Finset.Iio n.succ) (t := Finset.range (n.1 + 1))
              (g := fun r ↦ if hr : r < N + 1 then E ⟨r, hr⟩ else 0) (fun j _ ↦ j.1)
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Iio.mp hj : j < n.succ))
              (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans n.succ.2⟩,
                Finset.mem_Iio.mpr (Finset.mem_range.mp hr), rfl⟩) (fun j _ ↦ by simp [j.2])]
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrlt : r < n.1 + 1 := Finset.mem_range.mp hr
            simp only [hrlt.trans n.succ.2, ↓reduceDIte]
            exact ih ⟨r, hrlt.trans n.succ.2⟩ (hmeq ▸ hrlt)
          exact (nodal_error_rec_le hN hMG hf_lip hstep hx hxh n).trans
            ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hq_nn)).trans_eq (by
              rw [← Finset.mul_sum, show a0 + q * (a0 * ∑ r ∈ Finset.range (n.1 + 1),
                (1 + q) ^ r) = a0 * (1 + q * ∑ r ∈ Finset.range (n.1 + 1), (1 + q) ^ r) by ring,
                one_add_mul_sum_geom, Fin.val_succ]))
  have hE_exp : ∀ m : Fin (N + 1), E m ≤ 2 * c * Real.exp (2 * c) * R := fun m ↦ by
    have hmN : (m.1 : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp m.2
    have hpow_exp : (1 + q) ^ m.1 ≤ Real.exp (2 * c) :=
      ((pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp q]) m.1).trans_eq
        (Real.exp_nat_mul q m.1).symm).trans (Real.exp_le_exp.mpr <|
          (mul_le_mul_of_nonneg_right hmN hq_nn).trans_eq <| by dsimp only [q]; field_simp)
    exact (hE_geom (N + 1) m m.2).trans
      ((mul_le_mul_of_nonneg_left hpow_exp ha0_nn).trans_eq (by dsimp only [a0]; ring))
  have htheta_norm : ‖linearInterp N hN x - xh‖ ≤ 2 * c * Real.exp (2 * c) * R := by
    rw [show linearInterp N hN x - xh = linearInterp N hN (x - xh) by
      rw [linearInterp_sub, (isPiecewiseAffineUniform_iff_eq_linearInterp hN xh).mp hxh.1]]
    refine (linearInterp N hN (x - xh)).norm_le (by positivity) |>.mpr fun t ↦ ?_
    rw [linearInterp_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun m ↦
      (2 * c * Real.exp (2 * c) * R) * hatBasis N m t.1) fun m _ ↦ ?_).trans_eq ?_)
    · rw [abs_mul, abs_of_nonneg (hatBasis_nonneg N m t.1)]
      exact mul_le_mul_of_nonneg_right (hE_exp m) (hatBasis_nonneg N m t.1)
    · rw [← Finset.mul_sum, sum_hatBasis_eq_one hN t.2, mul_one]
  exact ((by simpa only [sub_add_sub_cancel] using
    norm_add_le (x - linearInterp N hN x) (linearInterp N hN x - xh) :
      ‖x - xh‖ ≤ ‖x - linearInterp N hN x‖ + ‖linearInterp N hN x - xh‖).trans
        (add_le_add le_rfl htheta_norm)).trans_eq (by dsimp only [R, c]; ring)
/-- Convergence of the piecewise linear collocation scheme in `J_{α, β}[0, 1]` (`0 < α < β`) under
a state-Lipschitz nonlinearity and step-size condition `M_G * L ≤ N`. -/
theorem linearCollocation_convergence {α β : ℝ} [IsIntegralHolderExponent α β] (hαβ : α < β)
    {N : ℕ} (hN : 0 < N) {G : C(unitInterval × unitInterval, ℝ)} {M_G : ℝ} (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hstep : M_G * L ≤ (N : ℝ)) {x : IntegralHolderSpace α β}
    (hx : IsVolterraSolution G f x.toContinuousMap) {xh : C(unitInterval, ℝ)}
    (hxh : IsLinearCollocationSol N hN G f xh) :
    ‖x.toContinuousMap - xh‖ ≤ (1 + 2 * (M_G * L) * Real.exp (2 * (M_G * L))) *
      holderDyadicConst α β * (1 / (N : ℝ)) ^ α *
        ((integralHolderFunctional α β x.toContinuousMap (1 / (N : ℝ))).toReal) ^ (α / β) := by
  have hMG0 : 0 ≤ M_G := (norm_nonneg G).trans hMG
  have hL0 : 0 ≤ L := lipschitz_const_nonneg hf_lip
  exact (linearCollocation_error_le_interp hN hMG hf_lip hstep hx hxh).trans
    ((mul_le_mul_of_nonneg_left (norm_sub_linearInterp_integralHolderSpace_le hαβ hN x)
      (by positivity)).trans_eq (by ring))
/-- Admissible-nonlinearity specialization of `linearCollocation_convergence` (`0 < α < β`) with
`φ d ≤ L * d` (`0 ≤ d`) and `‖G‖ * L ≤ N`. -/
theorem linearCollocation_convergence_of_admissible {α β : ℝ} [IsIntegralHolderExponent α β]
    (hαβ : α < β) {N : ℕ} (hN : 0 < N) {G : C(unitInterval × unitInterval, ℝ)} {φ : ℝ → ℝ}
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f) {L : ℝ}
    (hφL : ∀ d : ℝ, 0 ≤ d → φ d ≤ L * d) (hstep : ‖G‖ * L ≤ (N : ℝ))
    {x : IntegralHolderSpace α β} (hx : IsVolterraSolution G f x.toContinuousMap)
    {xh : C(unitInterval, ℝ)} (hxh : IsLinearCollocationSol N hN G f xh) :
    ‖x.toContinuousMap - xh‖ ≤ (1 + 2 * (‖G‖ * L) * Real.exp (2 * (‖G‖ * L))) *
      holderDyadicConst α β * (1 / (N : ℝ)) ^ α *
        ((integralHolderFunctional α β x.toContinuousMap (1 / (N : ℝ))).toReal) ^ (α / β) :=
  linearCollocation_convergence hαβ hN le_rfl
    (fun s u v ↦ (hf.2 s u v).trans (hφL |u - v| (abs_nonneg _))) hstep hx hxh
/-- Boundary `α = β` (`0 < α ≤ 1`) convergence bound in `J_{α, α}[0, 1]` whenever `‖G‖ * L ≤ N`. -/
theorem linearCollocation_convergence_eq {α : ℝ} [IsIntegralHolderExponent α α] {N : ℕ} (hN : 0 < N)
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)} {L : ℝ}
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hstep : ‖G‖ * L ≤ (N : ℝ)) {x : IntegralHolderSpace α α}
    (hx : IsVolterraSolution G f x.toContinuousMap) {xh : C(unitInterval, ℝ)}
    (hxh : IsLinearCollocationSol N hN G f xh) :
    ‖x.toContinuousMap - xh‖ ≤ (1 + 2 * (‖G‖ * L) * Real.exp (2 * (‖G‖ * L))) *
      (α / ((2 : ℝ) ^ α - 1)) * (1 / (N : ℝ)) ^ α *
        (integralHolderFunctional α α x.toContinuousMap (1 / (N : ℝ))).toReal := by
  have hα : 0 < α := IsIntegralHolderExponent.alpha_pos (α := α) (β := α)
  have hL0 : 0 ≤ L := lipschitz_const_nonneg hf_lip
  exact (linearCollocation_error_le_interp hN le_rfl hf_lip hstep hx hxh).trans
    ((mul_le_mul_of_nonneg_left (norm_sub_linearInterp_integralHolderSpace_eq_le hα hN x)
      (by positivity)).trans_eq (by ring))
private lemma abs_clampUnit_sub_le (u v : ℝ) :
    |max (0 : ℝ) (min 1 u) - max (0 : ℝ) (min 1 v)| ≤ min 1 |u - v| := by grind
/-- Coarse-grid (`N = 1`) counterexample showing that the convergence bound in terms of `ω(x, σ)`
fails without a step-size restriction: with `α = 1 / 2`, `β = 1`, `ρ = id`, `G ≡ 1`, `L = 2`, and
`f(s, u) = 2 * max 0 (min 1 u)`, `x = 0` is the unique Volterra solution while `xh(t) = t` solves
`IsLinearCollocationSol 1 zero_lt_one G f xh` with `‖0 - xh‖ = 1` vs `j_{1/2, 1}(0, [0, 1]) = 0`. -/
theorem counterexample_thm2_coarse_grid :
    let α : ℝ := 1 / 2; let β : ℝ := 1; let ρ : ℝ → ℝ := fun σ ↦ σ
    let G : C(unitInterval × unitInterval, ℝ) := ContinuousMap.const _ 1
    let f : C(unitInterval × ℝ, ℝ) := ⟨fun p ↦ 2 * max (0 : ℝ) (min 1 p.2),
      continuous_const.mul (continuous_const.max (continuous_const.min continuous_snd))⟩
    let φ : ℝ → ℝ := fun d ↦ 2 * min 1 d
    let x : IntegralHolderSpace α β :=
      ⟨0, @memIntegralHolder_zero α β ⟨by norm_num, by norm_num, by norm_num⟩⟩
    let xh : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    IsIntegralHolderExponent α β ∧ α < 1 ∧ α < β ∧ IsModulusOfContinuity ρ ∧
      HasIntegrableModulus α β ρ ∧ IsAdmissibleKernel ρ 1 G ∧ ‖G‖ ≤ 1 ∧
      IsAdmissibleNonlinearity φ f ∧ (∀ d : ℝ, φ d ≤ 2 * d) ∧
      (∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ 2 * |u - v|) ∧
      ((φ 5 + zeroSliceSup f) * volterraNormConst α β 1 1 ρ < 5) ∧
      ((φ (embeddingConst α β * 5) + zeroSliceSup f) * volterraNormConst α β 1 1 ρ < 5) ∧
      (∀ y : C(unitInterval, ℝ), IsVolterraSolution G f y ↔ y = x.toContinuousMap) ∧
      IsLinearCollocationSol 1 zero_lt_one G f xh ∧ ‖x.toContinuousMap - xh‖ = 1 ∧
      ∀ C : ℝ, ¬ (‖x.toContinuousMap - xh‖ ≤ C * holderDyadicConst α β * (1 / (1 : ℝ)) ^ α *
        ((integralHolderFunctional α β x.toContinuousMap (1 / (1 : ℝ))).toReal) ^ (α / β)) := by
  intro α β ρ G f φ x xh
  have hparams : IsIntegralHolderExponent α β := ⟨by norm_num, by norm_num, by norm_num⟩
  have hρ_int : HasIntegrableModulus α β ρ := by
    have hiff := (hasIntegrableModulus_rpow_iff (α := 1 / 2) (β := 1) (γ := 1) (C := 1)
      (by norm_num) zero_lt_one zero_lt_one zero_lt_one).mpr (by norm_num)
    rw [hasIntegrableModulus_iff] at hiff ⊢
    rwa [← setLIntegral_congr_fun (f := fun σ ↦ ENNReal.ofReal
      (σ ^ (-((1 : ℝ) + 1)) * (1 * σ ^ (1 : ℝ)) ^ ((1 : ℝ) / (1 / 2 : ℝ))))
      measurableSet_Ioc fun σ _ ↦ by dsimp only [α, β, ρ]; rw [one_mul, Real.rpow_one]]
  have hG_adm : IsAdmissibleKernel ρ 1 G := by
    rw [isAdmissibleKernel_iff]; refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [memModulusSpace_iff, modulusSemiNorm_def]; simp [G, ρ]
    · rw [modulusNorm_def, modulusSemiNorm_def]; simp [G, ρ]
  have hG_norm : ‖G‖ ≤ 1 := (G.norm_le zero_le_one).mpr fun _ ↦ by simp [G]
  have hf_adm : IsAdmissibleNonlinearity φ f := by
    rw [isAdmissibleNonlinearity_iff]; refine ⟨fun _ _ _ _ h ↦
      mul_le_mul_of_nonneg_left (min_le_min_left 1 h) zero_le_two, fun _ u v ↦ ?_⟩
    change |2 * max (0 : ℝ) (min 1 u) - 2 * max (0 : ℝ) (min 1 v)| ≤ 2 * min 1 |u - v|
    rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le u v) zero_le_two
  have hφ_lin : ∀ d : ℝ, φ d ≤ 2 * d := fun d ↦
    mul_le_mul_of_nonneg_left (min_le_right 1 d) zero_le_two
  have hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ 2 * |u - v| :=
    fun s u v ↦ (hf_adm.2 s u v).trans (hφ_lin |u - v|)
  have hMf : zeroSliceSup f = 0 := zeroSliceSup_eq_zero_of_forall_zero fun _ ↦ by simp [f]
  have hker_val : volterraNormConst α β 1 1 ρ = 2 := by
    have hlint : volterraKernelFactor α β 1 1 ρ 1 = ENNReal.ofReal 4 := by
      rw [volterraKernelFactor_def, setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal 4)
        measurableSet_Ioc fun σ hσ ↦ by
          dsimp only [α, β, ρ]; congr 1; rw [show (1 : ℝ) * σ + σ * 1 = 2 * σ by ring,
            show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.mul_rpow zero_le_two hσ.1.le,
            mul_comm ((2 : ℝ) ^ (2 : ℝ)), ← mul_assoc, ← Real.rpow_add hσ.1,
            show -((1 : ℝ) + 1) + 2 = 0 by norm_num, Real.rpow_zero, one_mul]; norm_num]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [volterraNormConst_def, hlint, ENNReal.toReal_ofReal (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num [α, β]
  have hφ_le_two : ∀ u : ℝ, φ u ≤ 2 := fun u ↦
    (mul_le_mul_of_nonneg_left (min_le_left 1 u) zero_le_two).trans_eq (mul_one 2)
  have hx0_sol : IsVolterraSolution G f x.toContinuousMap := by
    rw [isVolterraSolution_iff]; ext t; simp [volterraOp_apply, G, f, x]
  have hxh_sol : IsLinearCollocationSol 1 zero_lt_one G f xh := by
    rw [isLinearCollocationSol_iff]; refine ⟨fun _ ↦ ⟨1, 0, fun t _ _ ↦ by simp [xh]⟩,
      Fin.cases (by simp [xh]) (Fin.cases ?_ fun i ↦ i.elim0)⟩
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        G (1, unitClampIcc s) * f (unitClampIcc s, xh (unitClampIcc s)) = 2 * s := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp [G, f, xh, unitClampIcc_of_mem hs, min_eq_right hs.2, max_eq_right hs.1]
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, uniformNodeIcc_last, volterraOp_apply,
      show ((1 : unitInterval) : ℝ) = 1 from rfl, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ by simpa using hasDerivAt_pow 2 s :
          ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]; simp [xh]
  have hnorm_err : ‖x.toContinuousMap - xh‖ = 1 := by
    change ‖(0 : C(unitInterval, ℝ)) - xh‖ = 1; rw [zero_sub, norm_neg]
    exact le_antisymm ((xh.norm_le zero_le_one).mpr fun t ↦ by
      simpa [xh, Real.norm_eq_abs, abs_of_nonneg t.2.1] using t.2.2)
      (by simpa [xh] using xh.norm_coe_le_norm 1)
  refine ⟨hparams, by norm_num [α], by norm_num [α, β], isModulusOfContinuity_id, hρ_int, hG_adm,
    hG_norm, hf_adm, hφ_lin, hf_lip, by rw [hMf, add_zero, hker_val]; linarith [hφ_le_two 5],
    by rw [hMf, add_zero, hker_val]; linarith [hφ_le_two (embeddingConst α β * 5)],
    fun y ↦ ⟨fun hy ↦ volterraSolution_unique_of_lipschitz G hf_lip hy hx0_sol,
      fun hy ↦ hy ▸ hx0_sol⟩, hxh_sol, hnorm_err, fun C ↦ ?_⟩
  rw [hnorm_err, show x.toContinuousMap = 0 from rfl, integralHolderFunctional_zero]
  simp [α, β]
end SolvabilityAndConvergence
end Papers.arxiv_2510_05801
