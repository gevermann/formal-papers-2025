module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03455.InterpolationOperators

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Int.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Degree-$(2s - 1)$ Periodic Spline Interpolation $\mathcal{I}_h^{\mathrm{S}}$

This module constructs the concrete degree-$(2s - 1)$ periodic spline interpolation operator
$\mathcal{I}_h^{\mathrm{S}}$ on an arbitrary `PeriodicMesh` ($1 \le s$), proves uniqueness,
linearity, idempotence, and properties `(P1)`, `(P2)` (constant $s!$), and `(P3)` (constant $s!$)
under standard Lean axioms, and verifies `uniformPeriodicMesh` has mesh size $1 / N_x$.

## Main declarations

* `Papers.arxiv_2508_03455.periodicSplineNodalInterp`, `periodicSplineInterp`,
  `periodicSplineInterp_def`, `periodicSplineNodalInterp_gridPoint`,
  `periodicSplineInterp_memPiecewisePolySpace`
* `Papers.arxiv_2508_03455.isPeriodicSplineInterp_periodicSplineInterp`,
  `periodicSplineInterp_eq_of_memPiecewisePolySpace`, `periodicSplineInterp_unique`,
  `isHsProjection_periodicSplineInterp`, `hasOrthogonalSeminorm_periodicSplineInterp`,
  `hasL2InterpBound_periodicSplineInterp`, `hasHsInterpBound_periodicSplineInterp`
* `Papers.arxiv_2508_03455.uniformPeriodicMesh`, `meshSize_uniformPeriodicMesh`

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`), Section 2.
-/
public section
namespace Papers.arxiv_2508_03455
open MeasureTheory Set Polynomial
open scoped ContDiff

/-! ### 1. Polynomial Vanishing Helpers and Periodic Spline Subspace -/
private theorem iterate_derivative_add (k : ℕ) (p q : ℝ[X]) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
  induction k generalizing p q with | zero => rfl | succ j _ => simp
private theorem natDegree_lt_of_iterate_derivative_eq_zero :
    ∀ (s : ℕ) (p : ℝ[X]), derivative^[s] p = 0 → p = 0 ∨ p.natDegree < s
  | 0, p, hp => Or.inl hp
  | s + 1, p, hp => by
    rw [Function.iterate_succ_apply derivative s p] at hp
    rcases natDegree_lt_of_iterate_derivative_eq_zero s (derivative p) hp with hd0 | hdlt
    · rw [eq_C_of_derivative_eq_zero hd0]; exact Or.inr (by simp)
    · by_cases hp0 : p.natDegree = 0
      · exact Or.inr (by omega)
      · rw [natDegree_derivative] at hdlt; exact Or.inr (by omega)
private theorem eq_zero_of_eval_iterate_derivative_eq_zero (a : ℝ) :
    ∀ (s : ℕ) (p : ℝ[X]), (p = 0 ∨ p.natDegree < s) →
      (∀ k < s, (derivative^[k] p).eval a = 0) → p = 0
  | 0, p, hp, _ => hp.resolve_right (by omega)
  | s + 1, p, hp, hev => by
    have hd0 : derivative p = 0 := by
      refine eq_zero_of_eval_iterate_derivative_eq_zero a s (derivative p) ?_ fun k hk ↦ ?_
      · rcases hp with rfl | hlt
        · exact Or.inl (by simp)
        · by_cases hp0 : p.natDegree = 0
          · rw [eq_C_of_natDegree_eq_zero hp0]; exact Or.inl (by simp)
          · exact Or.inr (Nat.lt_of_lt_of_le (natDegree_derivative_lt hp0) (by omega))
      · rw [← Function.iterate_succ_apply derivative k p]; exact hev (k + 1) (Nat.succ_lt_succ hk)
    rw [eq_C_of_derivative_eq_zero hd0] at hev ⊢
    have h0 := hev 0 (Nat.zero_lt_succ s); simp only [Function.iterate_zero, id_eq, eval_C] at h0
    rw [h0, map_zero]
private noncomputable def coeffToPoly {Nx : ℕ} (s : ℕ) (c : Fin Nx → Fin (2 * s) → ℝ) :
    Fin Nx → ℝ[X] := fun m ↦ ((degreeLTEquiv ℝ (2 * s)).symm (c m)).1
private theorem natDegree_coeffToPoly_le {Nx s : ℕ} (hs : 1 ≤ s) (c : Fin Nx → Fin (2 * s) → ℝ)
    (m : Fin Nx) : (coeffToPoly s c m).natDegree ≤ 2 * s - 1 := by
  dsimp only [coeffToPoly]; set q := (degreeLTEquiv ℝ (2 * s)).symm (c m)
  by_cases hq0 : q.1 = 0
  · simp [hq0]
  · have hlt := (natDegree_lt_iff_degree_lt hq0).mpr (mem_degreeLT.mp q.2); omega
private noncomputable def splineJumpMap {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ) :
    (Fin Nx → Fin (2 * s) → ℝ) →ₗ[ℝ] (Fin Nx → Fin (2 * s - 1) → ℝ) where
  toFun c m j :=
    if hm : m.1 + 1 < Nx then
      (derivative^[j.1] (coeffToPoly s c m)).eval (mesh.nodes m.succ) -
        (derivative^[j.1] (coeffToPoly s c ⟨m.1 + 1, hm⟩)).eval
          (mesh.nodes (⟨m.1 + 1, hm⟩ : Fin Nx).castSucc)
    else
      (derivative^[j.1] (coeffToPoly s c ⟨Nx - 1, Nat.sub_lt mesh.pos Nat.zero_lt_one⟩)).eval 1 -
        (derivative^[j.1] (coeffToPoly s c ⟨0, mesh.pos⟩)).eval 0
  map_add' c₁ c₂ := by
    have hcoeff : ∀ m, coeffToPoly s (c₁ + c₂) m = coeffToPoly s c₁ m + coeffToPoly s c₂ m :=
      fun m ↦ by simp [coeffToPoly]
    ext m j; dsimp only [Pi.add_apply]; split_ifs
    · simp only [hcoeff, iterate_derivative_add, eval_add]; ring
    · simp only [hcoeff, iterate_derivative_add, eval_add]; ring
  map_smul' r c := by
    have hcoeff : ∀ m, coeffToPoly s (r • c) m = r • coeffToPoly s c m :=
      fun m ↦ by simp [coeffToPoly]
    ext m j; dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs
    · simp only [hcoeff, iterate_derivative_smul, eval_smul, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [hcoeff, iterate_derivative_smul, eval_smul, smul_eq_mul, RingHom.id_apply]; ring
private theorem mem_ker_splineJumpMap_iff {Nx s : ℕ} (mesh : PeriodicMesh Nx) (hs : 1 ≤ s)
    (c : Fin Nx → Fin (2 * s) → ℝ) :
    c ∈ LinearMap.ker (splineJumpMap mesh s) ↔
      IsPeriodicCompatiblePoly mesh (2 * s - 2) (2 * s - 1) (coeffToPoly s c) := by
  have hpos := mesh.pos; rw [LinearMap.mem_ker, isPeriodicCompatiblePoly_iff]; constructor
  · intro hc
    refine ⟨natDegree_coeffToPoly_le hs c, fun m₁ m₂ hm j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj_lt : j < 2 * s - 1 := by omega
      have h1 : m₁.1 + 1 < Nx := hm ▸ m₂.2
      have hcon := congr_fun (congr_fun hc m₁) ⟨j, hj_lt⟩
      dsimp only [splineJumpMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcon
      split_ifs at hcon
      rw [sub_eq_zero] at hcon
      rwa [show (⟨m₁.1 + 1, h1⟩ : Fin Nx) = m₂ from Fin.ext hm] at hcon
    · have hj_lt : j < 2 * s - 1 := by omega
      let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have hcon := congr_fun (congr_fun hc m_last) ⟨j, hj_lt⟩
      dsimp only [splineJumpMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcon
      have hn : ¬m_last.1 + 1 < Nx := by dsimp [m_last]; omega
      split_ifs at hcon
      exact sub_eq_zero.mp hcon
  · intro ⟨_, hmid, hwrap⟩; ext m j
    dsimp only [splineJumpMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with hm
    · rw [hmid m ⟨m.1 + 1, hm⟩ rfl j.1 (by omega), sub_self]
    · exact sub_eq_zero.mpr (hwrap j.1 (by omega))
private theorem lift_eq_zero_at_nodes {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {e : UnitAddCircle → ℝ} (hnod : ∀ m : Fin Nx, e (mesh.gridPoint m) = 0)
    (i : Fin (Nx + 1)) : periodicLift e (mesh.nodes i) = 0 := by
  have hpos := mesh.pos
  by_cases hi0 : i = 0
  · subst hi0; let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
    have hlast : mesh.nodes m_last.succ = 1 := by
      rw [show m_last.succ = Fin.last Nx by ext; simp [m_last]; omega, mesh.nodes_last]
    have h0 := periodic_periodicLift e 0; rw [zero_add] at h0
    have hml := hnod m_last; rw [mesh.gridPoint_def, hlast, ← periodicLift_apply e 1] at hml
    rw [mesh.nodes_zero, ← h0, hml]
  · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    rw [periodicLift_apply, ← mesh.gridPoint_def, hnod m]
private theorem integral_mul_spline_eq_zero {Nx s : ℕ} {mesh : PeriodicMesh Nx} (hs : 1 ≤ s)
    {e w : UnitAddCircle → ℝ} (he_1 : MemPeriodicHs 1 e) (he_s : MemPeriodicHs s e)
    (hnod : ∀ m : Fin Nx, e (mesh.gridPoint m) = 0)
    (hw : MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) w) :
    ∫ x in (0 : ℝ)..1,
      iteratedDeriv s (periodicLift e) x * iteratedDeriv s (periodicLift w) x = 0 := by
  rcases (memPiecewisePolySpace_iff mesh (2 * s - 2) (2 * s - 1) w).mp hw with ⟨hcd, hcells⟩
  choose P hPdeg hPev using hcells
  have hw_2s1 : MemPeriodicHs (2 * s - 1) w :=
    memPeriodicHs_of_memPiecewisePolySpace (by omega : 1 ≤ 2 * s - 1)
      ((memPiecewisePolySpace_iff mesh (2 * s - 1 - 1) (2 * s - 1) w).mpr
        ⟨by simpa only [show 2 * s - 1 - 1 = 2 * s - 2 by omega] using hcd,
          fun m ↦ ⟨P m, hPdeg m, hPev m⟩⟩)
  have hibp : ∀ k ≤ s - 1, ∫ x in (0 : ℝ)..1,
        iteratedDeriv s (periodicLift e) x * iteratedDeriv s (periodicLift w) x =
      (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
        iteratedDeriv (s - k) (periodicLift e) x *
          iteratedDeriv (s + k) (periodicLift w) x := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      have he_low := (memPeriodicHs_succ_iff (s - (j + 1)) e).mp
        (memPeriodicHs_mono (by omega) he_s)
      have hw_hi := (memPeriodicHs_succ_iff (s + j) w).mp (memPeriodicHs_mono (by omega) hw_2s1)
      set fl := iteratedDeriv (s - (j + 1)) (periodicLift e)
      set fh := iteratedDeriv (s + j) (periodicLift w)
      have hfl_per : fl 1 = fl 0 := by
        simpa using Function.Periodic.iteratedDeriv (periodic_periodicLift e) (s - (j + 1)) 0
      have hfh_per : fh 1 = fh 0 := by
        simpa using Function.Periodic.iteratedDeriv (periodic_periodicLift w) (s + j) 0
      have hstep := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
        (hw_hi.2.1 0 1 zero_le_one) (he_low.2.1 0 1 zero_le_one)
      rw [hfh_per, hfl_per, sub_self, zero_sub] at hstep
      rw [show (fun x ↦ iteratedDeriv (s - j) (periodicLift e) x *
            iteratedDeriv (s + j) (periodicLift w) x) = fun x ↦ fh x * deriv fl x by
          ext x; rw [show s - j = (s - (j + 1)) + 1 by omega, iteratedDeriv_succ, mul_comm],
        hstep, show (fun x ↦ deriv fh x * fl x) = fun x ↦
            iteratedDeriv (s - (j + 1)) (periodicLift e) x *
              iteratedDeriv (s + (j + 1)) (periodicLift w) x by
          ext x; rw [show s + (j + 1) = (s + j) + 1 by omega, iteratedDeriv_succ, mul_comm],
        pow_succ]; ring
  have hibp_top := hibp (s - 1) le_rfl
  rw [show s - (s - 1) = 1 by omega, show s + (s - 1) = 2 * s - 1 by omega] at hibp_top
  have hint_top : IntervalIntegrable
      (fun x ↦ iteratedDeriv 1 (periodicLift e) x *
        iteratedDeriv (2 * s - 1) (periodicLift w) x) volume 0 1 := by
    simpa only [Pi.mul_apply, periodicIteratedDeriv_coe] using
      intervalIntegrable_zero_one_of_integrable
        ((memLp_periodicIteratedDeriv_of_memPeriodicHs he_1).integrable_mul
          (memLp_periodicIteratedDeriv_of_memPeriodicHs hw_2s1))
  rw [hibp_top, mesh.sum_cell_intervalIntegral hint_top, mul_eq_zero]
  right; refine Finset.sum_eq_zero fun m _ ↦ ?_
  set a := mesh.nodes m.castSucc; set b := mesh.nodes m.succ
  have hab : a ≤ b := (mesh.strictMono m.castSucc_lt_succ).le
  have hconst_deg : (derivative^[2 * s - 1] (P m)).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_iterate_derivative (P m) (2 * s - 1)).trans (by have := hPdeg m; omega))
  set c : ℝ := (derivative^[2 * s - 1] (P m)).coeff 0
  have hPm_eq : derivative^[2 * s - 1] (P m) = C c := eq_C_of_natDegree_eq_zero hconst_deg
  have hcongr : ∫ x in a..b,
      iteratedDeriv 1 (periodicLift e) x * iteratedDeriv (2 * s - 1) (periodicLift w) x =
      c * ∫ x in a..b, deriv (periodicLift e) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae' ?_
      (Filter.Eventually.of_forall fun x hx ↦ False.elim (not_lt_of_ge hab (hx.1.trans_le hx.2)))
    have hne_b : ∀ᵐ x : ℝ, x ≠ b := by
      rw [ae_iff, show {x : ℝ | ¬x ≠ b} = ({b} : Set ℝ) by ext; simp]; exact measure_singleton b
    filter_upwards [hne_b] with x hxb hx
    rw [(iteratedDeriv_eq_of_memPiecewisePolySpace (r := 2 * s - 2) hcd (hPev m)).1
      (2 * s - 1) x ⟨hx.1, hx.2.lt_of_ne hxb⟩, hPm_eq, eval_C, iteratedDeriv_one, mul_comm]
  rw [hcongr]
  have hac1 := ((memPeriodicHs_succ_iff 0 e).mp he_1).2.1 a b hab
  rw [iteratedDeriv_zero] at hac1
  rw [hac1.integral_deriv_eq_sub, lift_eq_zero_at_nodes mesh hnod m.succ,
    lift_eq_zero_at_nodes mesh hnod m.castSucc, sub_self, mul_zero]
private theorem eq_zero_of_piecewise_zero_on_nodes {Nx s : ℕ} {mesh : PeriodicMesh Nx}
    (hs : 1 ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) v)
    (hnod : ∀ m : Fin Nx, v (mesh.gridPoint m) = 0) : v = 0 := by
  have hpos := mesh.pos
  rcases (memPiecewisePolySpace_iff mesh (2 * s - 2) (2 * s - 1) v).mp hv with ⟨hcd, hcells⟩
  choose P hPdeg hPev using hcells
  have hs_le_2s2 : s - 1 ≤ 2 * s - 2 := by omega
  have hv_hs : MemPeriodicHs s v :=
    memPeriodicHs_of_memPiecewisePolySpace hs
      ((memPiecewisePolySpace_iff mesh (s - 1) (2 * s - 1) v).mpr
        ⟨hcd.of_le (by exact_mod_cast hs_le_2s2), fun m ↦ ⟨P m, hPdeg m, hPev m⟩⟩)
  have hsq_zero : ∫ x in (0 : ℝ)..1, (iteratedDeriv s (periodicLift v) x) ^ 2 = 0 := by
    simpa only [sq] using
      integral_mul_spline_eq_zero hs (memPeriodicHs_mono hs hv_hs) hv_hs hnod hv
  have hint_sq : IntervalIntegrable (fun x ↦ (iteratedDeriv s (periodicLift v) x) ^ 2)
      volume 0 1 := by
    simpa only [periodicIteratedDeriv_coe] using intervalIntegrable_zero_one_of_integrable
      (memLp_periodicIteratedDeriv_of_memPeriodicHs hv_hs).integrable_sq
  have hcells_zero : ∀ m : Fin Nx,
      ∫ x in mesh.nodes m.castSucc..mesh.nodes m.succ,
        (iteratedDeriv s (periodicLift v) x) ^ 2 = 0 := by
    rw [mesh.sum_cell_intervalIntegral hint_sq] at hsq_zero
    exact fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      intervalIntegral.integral_nonneg (mesh.strictMono m.castSucc_lt_succ).le
        fun _ _ ↦ sq_nonneg _).mp hsq_zero m (Finset.mem_univ m)
  have hderiv_s_zero : ∀ m : Fin Nx, derivative^[s] (P m) = 0 := fun m ↦ by
    set a := mesh.nodes m.castSucc; set b := mesh.nodes m.succ
    have hlt : a < b := mesh.strictMono m.castSucc_lt_succ
    have hpoly_int : ∫ x in a..b, ((derivative^[s] (P m)).eval x) ^ 2 = 0 := by
      rw [← hcells_zero m]
      refine intervalIntegral.integral_congr_ae' ?_
        (Filter.Eventually.of_forall fun x hx ↦
          False.elim (not_lt_of_ge hlt.le (hx.1.trans_le hx.2)))
      have hne_b : ∀ᵐ x : ℝ, x ≠ b := by
        rw [ae_iff, show {x : ℝ | ¬x ≠ b} = ({b} : Set ℝ) by ext; simp]; exact measure_singleton b
      filter_upwards [hne_b] with x hxb hx
      rw [(iteratedDeriv_eq_of_memPiecewisePolySpace (r := 2 * s - 2) hcd (hPev m)).1 s x
        ⟨hx.1, hx.2.lt_of_ne hxb⟩]
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((derivative^[s] (P m)).continuous.pow 2).intervalIntegrable a b)).mp hpoly_int
    have hcont : Continuous fun x ↦ ((derivative^[s] (P m)).eval x) ^ 2 :=
      (derivative^[s] (P m)).continuous.pow 2
    have hvan_oo : ∀ x ∈ Ioo a b, (derivative^[s] (P m)).eval x = 0 := fun x hx ↦ by
      refine sq_eq_zero_iff.mp (by_contra fun hne ↦ ?_)
      have hopen : IsOpen ({y : ℝ | ((derivative^[s] (P m)).eval y) ^ 2 ≠ 0} ∩ Ioo a b) :=
        (isOpen_ne.preimage hcont).inter isOpen_Ioo
      have hpos_m := hopen.measure_pos volume ⟨x, hne, hx⟩
      have hae' : ∀ᵐ y ∂(volume.restrict (Ioc a b ∪ Ioc b a)),
          ((derivative^[s] (P m)).eval y) ^ 2 = 0 := hae
      rw [ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)] at hae'
      have hsub : {y : ℝ | ((derivative^[s] (P m)).eval y) ^ 2 ≠ 0} ∩ Ioo a b ⊆
          {y : ℝ | ¬((y ∈ Ioc a b ∪ Ioc b a) → ((derivative^[s] (P m)).eval y) ^ 2 = 0)} :=
        fun y hy h ↦ hy.1 (h (Or.inl ⟨hy.2.1, hy.2.2.le⟩))
      exact hpos_m.ne' (measure_mono_null hsub (ae_iff.mp hae'))
    exact Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (a := a) (b := b) hlt).mono fun x hx ↦ hvan_oo x hx)
  have hP_lt_s : ∀ m : Fin Nx, P m = 0 ∨ (P m).natDegree < s :=
    fun m ↦ natDegree_lt_of_iterate_derivative_eq_zero s (P m) (hderiv_s_zero m)
  have hP_adj : ∀ (m₁ m₂ : Fin Nx), m₁.1 + 1 = m₂.1 → P m₁ = P m₂ := fun m₁ m₂ hm ↦ by
    rw [← sub_eq_zero]
    have hx₀_eq : mesh.nodes m₁.succ = mesh.nodes m₂.castSucc :=
      congr_arg mesh.nodes (Fin.ext (by simp; omega))
    have hx1 : mesh.nodes m₁.succ ∈ mesh.cell m₁ :=
      (mesh.cell_def m₁).symm ▸ ⟨(mesh.strictMono m₁.castSucc_lt_succ).le, le_rfl⟩
    have hx2 : mesh.nodes m₂.castSucc ∈ mesh.cell m₂ :=
      (mesh.cell_def m₂).symm ▸ ⟨le_rfl, (mesh.strictMono m₂.castSucc_lt_succ).le⟩
    refine eq_zero_of_eval_iterate_derivative_eq_zero (mesh.nodes m₁.succ) s (P m₁ - P m₂) ?_
      fun k hk ↦ ?_
    · by_cases hsub : P m₁ - P m₂ = 0
      · exact Or.inl hsub
      · refine Or.inr ((natDegree_sub_le (P m₁) (P m₂)).trans_lt (max_lt ?_ ?_))
        · rcases hP_lt_s m₁ with h0 | hlt
          · rw [h0, natDegree_zero]; omega
          · exact hlt
        · rcases hP_lt_s m₂ with h0 | hlt
          · rw [h0, natDegree_zero]; omega
          · exact hlt
    · rw [Polynomial.iterate_derivative_sub, eval_sub,
        ← (iteratedDeriv_eq_of_memPiecewisePolySpace (r := 2 * s - 2) hcd (hPev m₁)).2
          k (by omega) _ hx1,
        hx₀_eq,
        ← (iteratedDeriv_eq_of_memPiecewisePolySpace (r := 2 * s - 2) hcd (hPev m₂)).2
          k (by omega) _ hx2, sub_self]
  let m0 : Fin Nx := ⟨0, hpos⟩
  have hP_const : ∀ m : Fin Nx, P m = P m0 := fun m ↦ by
    rcases m with ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ j ih => exact (hP_adj ⟨j, by omega⟩ ⟨j + 1, hk⟩ rfl).symm.trans (ih (by omega))
  set P₀ := P m0
  have hP0_per : P₀.comp (C 1 * X + C 1) = P₀ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_iterate_derivative_eq_zero 0 s (P₀.comp (C 1 * X + C 1) - P₀) ?_
      fun k hk ↦ ?_
    · by_cases hq0 : P₀.comp (C 1 * X + C 1) - P₀ = 0
      · exact Or.inl hq0
      · have hdeg_lt : P₀.natDegree < s := by
          rcases hP_lt_s m0 with h0 | hlt
          · dsimp only [P₀]; rw [h0, natDegree_zero]; omega
          · exact hlt
        refine Or.inr ((natDegree_sub_le _ _).trans_lt (max_lt ?_ hdeg_lt))
        rwa [Polynomial.natDegree_comp_C_mul_X_add_C one_ne_zero]
    · rw [Polynomial.iterate_derivative_sub, eval_sub,
        Polynomial.iterate_derivative_comp_C_mul_X_add_C, eval_mul, eval_C, one_pow, one_mul,
        eval_comp, eval_add, eval_mul, eval_C, eval_X, one_mul, zero_add]
      let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have hlast : mesh.nodes m_last.succ = 1 := by
        rw [show m_last.succ = Fin.last Nx by ext; simp [m_last]; omega, mesh.nodes_last]
      have h1_mem : (1 : ℝ) ∈ mesh.cell m_last :=
        (mesh.cell_def m_last).symm ▸ hlast ▸
          ⟨(mesh.strictMono m_last.castSucc_lt_succ).le, le_rfl⟩
      have h0_mem : (0 : ℝ) ∈ mesh.cell m0 :=
        (mesh.cell_def m0).symm ▸ mesh.nodes_zero ▸
          ⟨le_rfl, (mesh.strictMono m0.castSucc_lt_succ).le⟩
      have h1_eq := (iteratedDeriv_eq_of_memPiecewisePolySpace (r := 2 * s - 2) hcd
        (hPev m_last)).2 k (by omega) 1 h1_mem
      have h0_eq := (iteratedDeriv_eq_of_memPiecewisePolySpace (r := 2 * s - 2) hcd
        (hPev m0)).2 k (by omega) 0 h0_mem
      rw [hP_const m_last] at h1_eq
      have hper_k := Function.Periodic.iteratedDeriv (periodic_periodicLift v) k 0
      rw [zero_add] at hper_k
      rw [← h1_eq, ← h0_eq, hper_k, sub_self]
  have hP0_nat : ∀ n : ℕ, P₀.eval (n : ℝ) = 0 := fun n ↦ by
    induction n with
    | zero =>
      have h0_mem : (0 : ℝ) ∈ mesh.cell m0 :=
        (mesh.cell_def m0).symm ▸ mesh.nodes_zero ▸
          ⟨le_rfl, (mesh.strictMono m0.castSucc_lt_succ).le⟩
      have h0_ev := hPev m0 0 h0_mem; dsimp only [P₀]
      have hlift0 := lift_eq_zero_at_nodes mesh hnod 0
      rw [mesh.nodes_zero, h0_ev] at hlift0; simpa using hlift0
    | succ n ih =>
      have hstep := congrArg (fun q : ℝ[X] ↦ q.eval (n : ℝ)) hP0_per
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, one_mul] at hstep
      push_cast; rw [hstep, ih]
  have hP0_zero : P₀ = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P₀ ?_
    exact (Set.infinite_range_of_injective Nat.cast_injective).mono (s := Set.range ((↑) : ℕ → ℝ))
      fun x hx ↦ by obtain ⟨n, rfl⟩ := hx; exact hP0_nat n
  refine eq_of_periodicLift_eq_on_cells mesh fun m x hx ↦ ?_
  rw [hPev m x hx, hP_const m, hP0_zero, eval_zero, periodicLift_apply, Pi.zero_apply]
private noncomputable def splineNodalEval {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ) :
    LinearMap.ker (splineJumpMap mesh s) →ₗ[ℝ] (Fin Nx → ℝ) where
  toFun c m := (coeffToPoly s c.1 m).eval (mesh.nodes m.succ)
  map_add' c₁ c₂ := by ext m; simp [coeffToPoly]
  map_smul' r c := by ext m; simp [coeffToPoly, Polynomial.eval_smul, smul_eq_mul]
private noncomputable def splineNodalEquiv {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : LinearMap.ker (splineJumpMap mesh s) ≃ₗ[ℝ] (Fin Nx → ℝ) := by
  have hinj : Function.Injective (splineNodalEval mesh s) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    rw [LinearMap.mem_ker] at hc
    have hcomp := (mem_ker_splineJumpMap_iff mesh hs c.1).mp c.2
    have hmem := (memPiecewisePolySpace_periodicGluePoly mesh hcomp).1
    have hnod : ∀ m : Fin Nx, periodicGluePoly mesh (coeffToPoly s c.1) (mesh.gridPoint m) = 0 :=
      fun m ↦ by
        have hcell : mesh.nodes m.succ ∈ mesh.cell m :=
          (mesh.cell_def m).symm ▸ ⟨(mesh.strictMono m.castSucc_lt_succ).le, le_rfl⟩
        have hev := periodicLift_periodicGluePoly_eq_eval mesh hcomp m hcell
        rw [periodicLift_apply] at hev; rw [mesh.gridPoint_def, hev]; exact congr_fun hc m
    have hv0 := eq_zero_of_piecewise_zero_on_nodes hs hmem hnod
    ext m i
    have hp0 : coeffToPoly s c.1 m = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.Ioo_infinite (mesh.strictMono m.castSucc_lt_succ)).mono fun x hx ↦ ?_)
      have hx_mem : x ∈ mesh.cell m := (mesh.cell_def m).symm ▸ Ioo_subset_Icc_self hx
      have hev := periodicLift_periodicGluePoly_eq_eval mesh hcomp m hx_mem
      rw [hv0] at hev; simpa [periodicLift_apply] using hev.symm
    dsimp only [coeffToPoly] at hp0
    have hsub0 : (degreeLTEquiv ℝ (2 * s)).symm (c.1 m) = 0 := Subtype.ext hp0
    exact congr_fun ((degreeLTEquiv ℝ (2 * s)).symm.injective (hsub0.trans (map_zero _).symm)) i
  have hfr_dom : Module.finrank ℝ (Fin Nx → Fin (2 * s) → ℝ) = Nx * (2 * s) := by
    rw [Module.finrank_pi_fintype]; simp
  have hfr_cod : Module.finrank ℝ (Fin Nx → Fin (2 * s - 1) → ℝ) = Nx * (2 * s - 1) := by
    rw [Module.finrank_pi_fintype]; simp
  have hrk := LinearMap.finrank_range_add_finrank_ker (splineJumpMap mesh s)
  rw [hfr_dom] at hrk
  have hrng_le : Module.finrank ℝ (LinearMap.range (splineJumpMap mesh s)) ≤ Nx * (2 * s - 1) :=
    hfr_cod ▸ Submodule.finrank_le _
  have hker_ge : Nx ≤ Module.finrank ℝ (LinearMap.ker (splineJumpMap mesh s)) := by
    have hmul : Nx * (2 * s - 1) + Nx = Nx * (2 * s) := by
      have : 2 * s - 1 + 1 = 2 * s := by omega
      calc Nx * (2 * s - 1) + Nx = Nx * (2 * s - 1 + 1) := by ring
        _ = Nx * (2 * s) := by rw [this]
    omega
  have hker_le : Module.finrank ℝ (LinearMap.ker (splineJumpMap mesh s)) ≤ Nx := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  have hfr : Module.finrank ℝ (LinearMap.ker (splineJumpMap mesh s)) =
      Module.finrank ℝ (Fin Nx → ℝ) := by
    rw [Module.finrank_fin_fun]; omega
  exact LinearEquiv.ofBijective (splineNodalEval mesh s)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-! ### 2. Periodic Spline Operator, Uniqueness, Projection, and Property `(P1)` -/

/-- Nodal periodic spline interpolation operator $\tilde{\mathcal{I}}_h^{\mathrm{S}} :
\mathbb{R}^{N_x} \to V_h^{2s-2, 2s-1}$ of degree $2s - 1$ ($1 \le s$; totalized to $0$ for
$s = 0$). -/
noncomputable def periodicSplineNodalInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (W : Fin Nx → ℝ) : UnitAddCircle → ℝ :=
  if hs : 1 ≤ s then
    periodicGluePoly mesh (coeffToPoly s ((splineNodalEquiv mesh hs).symm W).1)
  else 0

/-- Degree-$(2s - 1)$ periodic spline interpolation operator $\mathcal{I}_h^{\mathrm{S}}$ on
`mesh`, interpolating nodal values $v(x_m)$ ($m = 1, \ldots, N_x$) in $V_h^{2s-2, 2s-1}$. -/
noncomputable def periodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (v : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  periodicSplineNodalInterp mesh s (fun m ↦ v (mesh.gridPoint m))

/-- Unfolding identity for `periodicSplineInterp`. -/
theorem periodicSplineInterp_def {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (v : UnitAddCircle → ℝ) :
    periodicSplineInterp mesh s v =
      periodicSplineNodalInterp mesh s (fun m ↦ v (mesh.gridPoint m)) := by rfl

/-- Nodal interpolation property $\tilde{\mathcal{I}}_h^{\mathrm{S}}[W](x_m) = W_m$ for
$1 \le s$. -/
@[simp]
theorem periodicSplineNodalInterp_gridPoint {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) (W : Fin Nx → ℝ) (m : Fin Nx) :
    periodicSplineNodalInterp mesh s W (mesh.gridPoint m) = W m := by
  rw [periodicSplineNodalInterp]; split_ifs
  set c := (splineNodalEquiv mesh hs).symm W
  have hcomp := (mem_ker_splineJumpMap_iff mesh hs c.1).mp c.2
  have hcell : mesh.nodes m.succ ∈ mesh.cell m :=
    (mesh.cell_def m).symm ▸ ⟨(mesh.strictMono m.castSucc_lt_succ).le, le_rfl⟩
  have hev := periodicLift_periodicGluePoly_eq_eval mesh hcomp m hcell
  rw [periodicLift_apply] at hev; rw [mesh.gridPoint_def, hev]
  exact congr_fun ((splineNodalEquiv mesh hs).apply_symm_apply W) m

/-- `periodicSplineInterp mesh s v` belongs to $V_h^{2s-2, 2s-1}$ for $1 \le s$. -/
theorem periodicSplineInterp_memPiecewisePolySpace {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) (v : UnitAddCircle → ℝ) :
    MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) (periodicSplineInterp mesh s v) := by
  rw [periodicSplineInterp_def, periodicSplineNodalInterp]; split_ifs
  set c := (splineNodalEquiv mesh hs).symm (fun m ↦ v (mesh.gridPoint m))
  exact (memPiecewisePolySpace_periodicGluePoly mesh
    ((mem_ker_splineJumpMap_iff mesh hs c.1).mp c.2)).1

/-- `periodicSplineInterp mesh s` satisfies `IsPeriodicSplineInterp mesh s` for $1 \le s$. -/
theorem isPeriodicSplineInterp_periodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : IsPeriodicSplineInterp mesh s (periodicSplineInterp mesh s) := by
  rw [isPeriodicSplineInterp_iff]
  exact ⟨hs, fun v _ ↦ ⟨periodicSplineInterp_memPiecewisePolySpace mesh hs v,
    fun m ↦ periodicSplineNodalInterp_gridPoint mesh hs _ m⟩⟩

/-- Uniqueness in $V_h^{2s-2, 2s-1}$ from nodal values: any two splines in $V_h^{2s-2, 2s-1}$
agreeing at all grid nodes `mesh.gridPoint m` are equal. -/
theorem periodicSplineInterp_eq_of_memPiecewisePolySpace {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) {w₁ w₂ : UnitAddCircle → ℝ}
    (hw₁ : MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) w₁)
    (hw₂ : MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) w₂)
    (hnod : ∀ m : Fin Nx, w₁ (mesh.gridPoint m) = w₂ (mesh.gridPoint m)) : w₁ = w₂ := by
  have hdiff : MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1)
      (fun x ↦ 1 * w₁ x + (-1) * w₂ x) := memPiecewisePolySpace_linearComb 1 (-1) hw₁ hw₂
  have h0 := eq_zero_of_piecewise_zero_on_nodes hs hdiff fun m ↦ by simp [hnod m]
  ext x; have hx := congr_fun h0 x; simp only [Pi.zero_apply] at hx; linarith

/-- Uniqueness of degree-$(2s - 1)$ periodic spline interpolation on $C(\mathbb{T})$. -/
theorem periodicSplineInterp_unique {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)} (hIh : IsPeriodicSplineInterp mesh s Ih)
    {v : UnitAddCircle → ℝ} (hv : Continuous v) :
    Ih v = periodicSplineInterp mesh s v := by
  rcases (isPeriodicSplineInterp_iff mesh s Ih).mp hIh with ⟨hs, hspec⟩
  exact periodicSplineInterp_eq_of_memPiecewisePolySpace mesh hs (hspec v hv).1
    (periodicSplineInterp_memPiecewisePolySpace mesh hs v) fun m ↦ by
      rw [(hspec v hv).2 m, periodicSplineInterp_def, periodicSplineNodalInterp_gridPoint mesh hs]

/-- `periodicSplineInterp mesh s` is a linear idempotent projection on $H^s(\mathbb{T})$. -/
theorem isHsProjection_periodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : IsHsProjection s (periodicSplineInterp mesh s) := by
  have hmem_hs : ∀ v : UnitAddCircle → ℝ, MemPeriodicHs s (periodicSplineInterp mesh s v) := by
    intro v
    rcases (memPiecewisePolySpace_iff mesh (2 * s - 2) (2 * s - 1) _).mp
      (periodicSplineInterp_memPiecewisePolySpace mesh hs v) with ⟨hcd, hcells⟩
    exact memPeriodicHs_of_memPiecewisePolySpace hs
      ((memPiecewisePolySpace_iff mesh (s - 1) (2 * s - 1) _).mpr
        ⟨hcd.of_le (by exact_mod_cast (by omega : s - 1 ≤ 2 * s - 2)), hcells⟩)
  rw [isHsProjection_iff]
  refine ⟨fun v _ ↦ hmem_hs v, fun a b v w _ _ ↦ ?_, fun v _ ↦ ?_⟩
  · exact periodicSplineInterp_eq_of_memPiecewisePolySpace mesh hs
      (periodicSplineInterp_memPiecewisePolySpace mesh hs _)
      (memPiecewisePolySpace_linearComb a b
        (periodicSplineInterp_memPiecewisePolySpace mesh hs v)
        (periodicSplineInterp_memPiecewisePolySpace mesh hs w)) fun m ↦ by
      simp only [periodicSplineInterp_def, periodicSplineNodalInterp_gridPoint mesh hs]
  · exact periodicSplineInterp_eq_of_memPiecewisePolySpace mesh hs
      (periodicSplineInterp_memPiecewisePolySpace mesh hs _)
      (periodicSplineInterp_memPiecewisePolySpace mesh hs v) fun m ↦ by
      simp only [periodicSplineInterp_def, periodicSplineNodalInterp_gridPoint mesh hs]

/-- Property `(P1)` (`HasOrthogonalSeminorm s`) for `periodicSplineInterp mesh s` ($1 \le s$). -/
theorem hasOrthogonalSeminorm_periodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : HasOrthogonalSeminorm s (periodicSplineInterp mesh s) := by
  have hmap := (isHsProjection_iff s _ |>.mp (isHsProjection_periodicSplineInterp mesh hs)).1
  refine hasOrthogonalSeminorm_of_integral_mul_eq_zero hmap fun v w hv hw ↦ ?_
  set e : UnitAddCircle → ℝ := fun y ↦ v y - periodicSplineInterp mesh s v y
  have he_s : MemPeriodicHs s e := by
    simpa [e, sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hv (hmap v hv)
  refine integral_mul_spline_eq_zero hs (memPeriodicHs_mono hs he_s) he_s (fun m ↦ ?_)
    (periodicSplineInterp_memPiecewisePolySpace mesh hs w)
  simp [e, periodicSplineInterp_def, periodicSplineNodalInterp_gridPoint mesh hs]

/-! ### 3. Periodic Rolle Estimates, Properties `(P2)` and `(P3)`, and Uniform Mesh -/
private theorem int_div_mod_spec (k N : ℤ) (hN : 0 < N) :
    k % N + N * (k / N) = k ∧ 0 ≤ k % N ∧ k % N < N := by
  have h := (Int.ediv_emod_unique'' hN.ne' (a := k) (b := N) (r := k % N) (q := k / N)).mp
    ⟨rfl, rfl⟩
  rwa [abs_of_pos hN] at h
private noncomputable def extNode {Nx : ℕ} (mesh : PeriodicMesh Nx) (k : ℤ) : ℝ :=
  ((k / (Nx : ℤ) : ℤ) : ℝ) +
    mesh.nodes ⟨(k % (Nx : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (Nx : ℤ) := Nat.cast_pos.mpr mesh.pos
      have hdm := int_div_mod_spec k (Nx : ℤ) hpos; omega⟩
private theorem extNode_shift {Nx : ℕ} (mesh : PeriodicMesh Nx) (k : ℤ) :
    extNode mesh (k + (Nx : ℤ)) = extNode mesh k + 1 := by
  have hpos : (0 : ℤ) < (Nx : ℤ) := Nat.cast_pos.mpr mesh.pos
  have hdm := int_div_mod_spec k (Nx : ℤ) hpos
  have hshift := (Int.ediv_emod_unique'' hpos.ne' (a := k + (Nx : ℤ)) (b := (Nx : ℤ))
    (r := k % (Nx : ℤ)) (q := k / (Nx : ℤ) + 1)).mpr
      ⟨by linarith, hdm.2.1, (abs_of_pos hpos).symm ▸ hdm.2.2⟩
  dsimp only [extNode]; simp only [hshift.1, hshift.2, Int.cast_add, Int.cast_one]; ring
private theorem extNode_strictMono {Nx : ℕ} (mesh : PeriodicMesh Nx) :
    StrictMono (extNode mesh) := by
  intro a b hab
  have hpos : (0 : ℤ) < (Nx : ℤ) := Nat.cast_pos.mpr mesh.pos
  have ha := int_div_mod_spec a (Nx : ℤ) hpos; have hb := int_div_mod_spec b (Nx : ℤ) hpos
  dsimp only [extNode]
  rcases lt_trichotomy (a / (Nx : ℤ)) (b / (Nx : ℤ)) with hq | hq | hq
  · have hq1 : ((a / (Nx : ℤ) : ℤ) : ℝ) + 1 ≤ ((b / (Nx : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : a / (Nx : ℤ) + 1 ≤ b / (Nx : ℤ))
    have hlt1 : mesh.nodes ⟨(a % (Nx : ℤ)).toNat, by omega⟩ < 1 :=
      mesh.nodes_last ▸ mesh.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hge0 : (0 : ℝ) ≤ mesh.nodes ⟨(b % (Nx : ℤ)).toNat, by omega⟩ :=
      mesh.nodes_zero ▸ mesh.strictMono.monotone (Fin.zero_le _)
    linarith
  · have hmod_lt : a % (Nx : ℤ) < b % (Nx : ℤ) := by nlinarith
    have hm : mesh.nodes ⟨(a % (Nx : ℤ)).toNat, by omega⟩ <
        mesh.nodes ⟨(b % (Nx : ℤ)).toNat, by omega⟩ :=
      mesh.strictMono (Fin.mk_lt_mk.mpr (by omega))
    rw [hq]; linarith
  · exfalso; nlinarith
private theorem extNode_succ_sub_le {Nx : ℕ} (mesh : PeriodicMesh Nx) (z : ℤ) :
    extNode mesh (z + 1) - extNode mesh z ≤ mesh.meshSize := by
  have hpos : (0 : ℤ) < (Nx : ℤ) := Nat.cast_pos.mpr mesh.pos
  have hz := int_div_mod_spec z (Nx : ℤ) hpos
  set r : ℕ := (z % (Nx : ℤ)).toNat
  have hr_eq : (r : ℤ) = z % (Nx : ℤ) := Int.toNat_of_nonneg hz.2.1
  have hr_lt : r < Nx := by omega
  by_cases hr1 : r + 1 < Nx
  · have h1 := (Int.ediv_emod_unique'' hpos.ne' (a := z + 1) (b := (Nx : ℤ))
      (r := z % (Nx : ℤ) + 1) (q := z / (Nx : ℤ))).mpr
        ⟨by linarith, by omega, by rw [abs_of_pos hpos]; omega⟩
    let m : Fin Nx := ⟨r, hr_lt⟩
    have hle := mesh.cellLen_le_meshSize m; rw [mesh.cellLen_def] at hle
    dsimp only [extNode]; simp only [h1.1, h1.2]
    have hto : (z % (Nx : ℤ) + 1).toNat = r + 1 := by omega
    have hm1 : (⟨(z % (Nx : ℤ) + 1).toNat, by omega⟩ : Fin (Nx + 1)) = m.succ := Fin.ext hto
    have hm0 : (⟨(z % (Nx : ℤ)).toNat, by omega⟩ : Fin (Nx + 1)) = m.castSucc := rfl
    rw [hm1, hm0]; linarith
  · have hr_end : r + 1 = Nx := by omega
    have h1 := (Int.ediv_emod_unique'' hpos.ne' (a := z + 1) (b := (Nx : ℤ))
      (r := 0) (q := z / (Nx : ℤ) + 1)).mpr
        ⟨by linarith, le_rfl, (abs_of_pos hpos).symm ▸ hpos⟩
    let m : Fin Nx := ⟨r, hr_lt⟩
    have hle := mesh.cellLen_le_meshSize m; rw [mesh.cellLen_def] at hle
    have hmsucc : m.succ = Fin.last Nx := Fin.ext hr_end
    dsimp only [extNode]; simp only [h1.1, h1.2, Int.cast_add, Int.cast_one, Int.toNat_zero]
    rw [show (⟨0, Nat.zero_lt_succ Nx⟩ : Fin (Nx + 1)) = 0 from rfl, mesh.nodes_zero]
    have hlast : (1 : ℝ) = mesh.nodes m.succ := by rw [hmsucc, mesh.nodes_last]
    have hm0 : (⟨(z % (Nx : ℤ)).toNat, by omega⟩ : Fin (Nx + 1)) = m.castSucc := rfl
    rw [hm0]; linarith
private theorem extNode_sub_le {Nx : ℕ} (mesh : PeriodicMesh Nx) (i : ℤ) (k : ℕ) :
    extNode mesh (i + (k : ℤ)) - extNode mesh i ≤ (k : ℝ) * mesh.meshSize := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := extNode_succ_sub_le mesh (i + (k : ℤ))
    have heq : i + ((k + 1 : ℕ) : ℤ) = (i + (k : ℤ)) + 1 := by push_cast; ring
    rw [heq]; push_cast; linarith
private theorem exists_periodic_rolle_zeros {Nx s : ℕ} (mesh : PeriodicMesh Nx)
    {e : UnitAddCircle → ℝ} (he_s : MemPeriodicHs s e)
    (hnod : ∀ m : Fin Nx, e (mesh.gridPoint m) = 0) :
    ∀ j < s, ∃ ξ : ℤ → ℝ, StrictMono ξ ∧ (∀ k : ℤ, ξ (k + (Nx : ℤ)) = ξ k + 1) ∧
      (∀ k : ℤ, ξ k ∈ Icc (extNode mesh k) (extNode mesh (k + (j : ℤ)))) ∧
      (∀ k : ℤ, iteratedDeriv j (periodicLift e) (ξ k) = 0) := by
  have hpos : (0 : ℤ) < (Nx : ℤ) := Nat.cast_pos.mpr mesh.pos
  intro j; induction j with
  | zero =>
    intro _; refine ⟨extNode mesh, extNode_strictMono mesh, extNode_shift mesh,
      fun k ↦ by simp, fun k ↦ ?_⟩
    rw [iteratedDeriv_zero]
    have hk := int_div_mod_spec k (Nx : ℤ) hpos; dsimp only [extNode]
    have hper := (periodic_periodicLift e).int_mul (k / (Nx : ℤ))
      (mesh.nodes ⟨(k % (Nx : ℤ)).toNat, by omega⟩)
    rw [mul_one, add_comm] at hper; rw [hper]; exact lift_eq_zero_at_nodes mesh hnod _
  | succ j ih =>
    intro hjs
    obtain ⟨ξ, hξ_mono, hξ_shift, hξ_icc, hξ_zero⟩ := ih (Nat.lt_of_succ_lt hjs)
    have hξ_mul : ∀ (z q : ℤ), ξ (z + (Nx : ℤ) * q) = ξ z + (q : ℝ) := fun z q ↦ by
      induction q using Int.induction_on with
      | zero => simp
      | succ k ihq =>
        rw [show z + (Nx : ℤ) * (k + 1) = (z + (Nx : ℤ) * k) + (Nx : ℤ) by ring,
          hξ_shift, ihq]; push_cast; ring
      | pred k ihq =>
        have h := hξ_shift (z + (Nx : ℤ) * (-k - 1))
        rw [show z + (Nx : ℤ) * (-k - 1) + (Nx : ℤ) = z + (Nx : ℤ) * (-k) by ring] at h
        have h' : ξ (z + (Nx : ℤ) * (-k - 1)) = ξ (z + (Nx : ℤ) * (-k)) - 1 := by linarith
        rw [h', ihq]; push_cast; ring
    have he_j2 : MemPeriodicHs (j + 2) e := memPeriodicHs_mono (by omega) he_s
    have hcd_j1 : ContDiff ℝ (j + 1 : ℕ) (periodicLift e) :=
      ((memPeriodicHs_succ_iff (j + 1) e).mp he_j2).1
    have hcont_j : Continuous (iteratedDeriv j (periodicLift e)) :=
      (by simpa using hcd_j1 : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞ω)
        (periodicLift e)).continuous_iteratedDeriv j (by exact_mod_cast Nat.le_succ j)
    have hrolle : ∀ m : Fin Nx, ∃ η ∈ Ioo (ξ (m.1 : ℤ)) (ξ ((m.1 : ℤ) + 1)),
        iteratedDeriv (j + 1) (periodicLift e) η = 0 := fun m ↦ by
      obtain ⟨η, hη_oo, hη_d⟩ := exists_deriv_eq_zero
        (hξ_mono (by omega : (m.1 : ℤ) < (m.1 : ℤ) + 1)) hcont_j.continuousOn
        ((hξ_zero (m.1 : ℤ)).trans (hξ_zero ((m.1 : ℤ) + 1)).symm)
      exact ⟨η, hη_oo, by rw [iteratedDeriv_succ]; exact hη_d⟩
    choose η hη_oo hη_zero using hrolle
    let ξ' : ℤ → ℝ := fun k ↦
      ((k / (Nx : ℤ) : ℤ) : ℝ) +
        η ⟨(k % (Nx : ℤ)).toNat, by have hk := int_div_mod_spec k (Nx : ℤ) hpos; omega⟩
    have hξ'_oo : ∀ k : ℤ, ξ' k ∈ Ioo (ξ k) (ξ (k + 1)) := fun k ↦ by
      have hk := int_div_mod_spec k (Nx : ℤ) hpos
      set r : ℕ := (k % (Nx : ℤ)).toNat
      have hr_eq : (r : ℤ) = k % (Nx : ℤ) := Int.toNat_of_nonneg hk.2.1
      have hξk : ξ k = ξ (r : ℤ) + ((k / (Nx : ℤ) : ℤ) : ℝ) := by
        conv_lhs => rw [show k = (r : ℤ) + (Nx : ℤ) * (k / (Nx : ℤ)) by linarith]
        exact hξ_mul (r : ℤ) (k / (Nx : ℤ))
      have hξk1 : ξ (k + 1) = ξ ((r : ℤ) + 1) + ((k / (Nx : ℤ) : ℤ) : ℝ) := by
        conv_lhs => rw [show k + 1 = ((r : ℤ) + 1) + (Nx : ℤ) * (k / (Nx : ℤ)) by linarith]
        exact hξ_mul ((r : ℤ) + 1) (k / (Nx : ℤ))
      have hm := hη_oo ⟨r, by omega⟩
      dsimp only [ξ']; rw [hξk, hξk1]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    refine ⟨ξ', fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · exact ((hξ'_oo a).2.trans_le (hξ_mono.monotone (by omega : a + 1 ≤ b))).trans (hξ'_oo b).1
    · have hk := int_div_mod_spec k (Nx : ℤ) hpos
      have hsh := (Int.ediv_emod_unique'' hpos.ne' (a := k + (Nx : ℤ)) (b := (Nx : ℤ))
        (r := k % (Nx : ℤ)) (q := k / (Nx : ℤ) + 1)).mpr
          ⟨by linarith, hk.2.1, (abs_of_pos hpos).symm ▸ hk.2.2⟩
      dsimp only [ξ']; simp only [hsh.1, hsh.2, Int.cast_add, Int.cast_one]; ring
    · refine ⟨(hξ_icc k).1.trans (hξ'_oo k).1.le, (hξ'_oo k).2.le.trans ?_⟩
      rw [show k + ((j + 1 : ℕ) : ℤ) = (k + 1) + (j : ℤ) by push_cast; ring]
      exact (hξ_icc (k + 1)).2
    · have hk := int_div_mod_spec k (Nx : ℤ) hpos
      have hper := (Function.Periodic.iteratedDeriv (periodic_periodicLift e) (j + 1)).int_mul
        (k / (Nx : ℤ)) (η ⟨(k % (Nx : ℤ)).toNat, by omega⟩)
      rw [mul_one, add_comm, add_comm 1 j] at hper
      dsimp only [ξ']; rw [add_comm _ (η _), hper]; exact hη_zero _
private theorem sobolevSeminormT_step_of_rolle {Nx s j : ℕ} (mesh : PeriodicMesh Nx)
    {e : UnitAddCircle → ℝ} (he_s : MemPeriodicHs s e) (hj : j < s)
    (hnod : ∀ m : Fin Nx, e (mesh.gridPoint m) = 0) :
    sobolevSeminormT j 2 e ≤
      ((j + 1 : ℕ) : ℝ) * mesh.meshSize * sobolevSeminormT (j + 1) 2 e := by
  obtain ⟨ξ, hξ_mono, hξ_shift, hξ_icc, hξ_zero⟩ :=
    exists_periodic_rolle_zeros mesh he_s hnod j hj
  have he_j : MemPeriodicHs j e := memPeriodicHs_mono hj.le he_s
  have he_j1 : MemPeriodicHs (j + 1) e := memPeriodicHs_mono (Nat.succ_le_of_lt hj) he_s
  set g := iteratedDeriv j (periodicLift e)
  have hper_g : Function.Periodic (fun x : ℝ ↦ (g x) ^ 2) 1 := fun x ↦ by
    have h := (Function.Periodic.iteratedDeriv (periodic_periodicLift e) j) x
    change (g (x + 1)) ^ 2 = (g x) ^ 2; dsimp [g]; rw [h]
  have hper_dg :
      Function.Periodic (fun x : ℝ ↦ (iteratedDeriv (j + 1) (periodicLift e) x) ^ 2) 1 :=
    fun x ↦ by
      have h := (Function.Periodic.iteratedDeriv (periodic_periodicLift e) (j + 1)) x
      change (iteratedDeriv (j + 1) (periodicLift e) (x + 1)) ^ 2 =
        (iteratedDeriv (j + 1) (periodicLift e) x) ^ 2; rw [h]
  have hint_g0 : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1 := by
    simpa only [g, periodicIteratedDeriv_coe] using intervalIntegrable_zero_one_of_integrable
      (memLp_periodicIteratedDeriv_of_memPeriodicHs he_j).integrable_sq
  have hint_dg0 : IntervalIntegrable
      (fun x ↦ (iteratedDeriv (j + 1) (periodicLift e) x) ^ 2) volume 0 1 := by
    simpa only [periodicIteratedDeriv_coe] using intervalIntegrable_zero_one_of_integrable
      (memLp_periodicIteratedDeriv_of_memPeriodicHs he_j1).integrable_sq
  have hint_g : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume (ξ 0) (ξ (Nx : ℤ)) := by
    have h0N : ξ (Nx : ℤ) = ξ 0 + 1 := by simpa using hξ_shift 0
    rw [h0N]; exact (hper_g.intervalIntegrable (t := 0) one_ne_zero (by simpa using hint_g0)) _ _
  have hint_dg : IntervalIntegrable
      (fun x ↦ (iteratedDeriv (j + 1) (periodicLift e) x) ^ 2) volume (ξ 0) (ξ (Nx : ℤ)) := by
    have h0N : ξ (Nx : ℤ) = ξ 0 + 1 := by simpa using hξ_shift 0
    rw [h0N]
    exact (hper_dg.intervalIntegrable (t := 0) one_ne_zero (by simpa using hint_dg0)) _ _
  have hsum_adj : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume (ξ 0) (ξ (Nx : ℤ)) →
      ∫ x in ξ 0..ξ (Nx : ℤ), f x = ∑ m : Fin Nx, ∫ x in ξ (m.1 : ℤ)..ξ ((m.1 : ℤ) + 1), f x := by
    intro f hf
    have hsub : ∀ k < Nx, IntervalIntegrable f volume (ξ (k : ℤ)) (ξ ((k + 1 : ℕ) : ℤ)) :=
      fun k hk ↦ hf.mono_set <| by
        rw [uIcc_of_le (hξ_mono.monotone (by omega)), uIcc_of_le (hξ_mono.monotone (by omega))]
        exact Icc_subset_Icc (hξ_mono.monotone (by omega)) (hξ_mono.monotone (by omega))
    have hs := intervalIntegral.sum_integral_adjacent_intervals hsub
    rw [Nat.cast_zero] at hs; rw [← hs, ← Fin.sum_univ_eq_sum_range _ Nx]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; push_cast; rfl
  have hpre_eq : ∀ {k : ℕ} (hk : MemPeriodicHs k e),
      ∫ x in ξ 0..ξ (Nx : ℤ), (iteratedDeriv k (periodicLift e) x) ^ 2 =
        sobolevSeminormT k 2 e ^ 2 := fun {k} hk ↦ by
    have h0N : ξ (Nx : ℤ) = ξ 0 + 1 := by simpa using hξ_shift 0
    rw [h0N, sobolevSeminormT_two_sq_eq_intervalIntegral hk]
    have h1 := UnitAddCircle.intervalIntegral_preimage (ξ 0)
      (fun z : UnitAddCircle ↦ (periodicIteratedDeriv k e z) ^ 2)
    have h2 := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
      (fun z : UnitAddCircle ↦ (periodicIteratedDeriv k e z) ^ 2)
    simp only [zero_add, periodicIteratedDeriv_coe] at h1 h2
    exact h1.trans h2.symm
  have hsq_le : sobolevSeminormT j 2 e ^ 2 ≤
      (((j + 1 : ℕ) : ℝ) * mesh.meshSize * sobolevSeminormT (j + 1) 2 e) ^ 2 := by
    rw [← hpre_eq he_j, hsum_adj hint_g, mul_pow, ← hpre_eq he_j1,
      hsum_adj hint_dg, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    set a := ξ (m.1 : ℤ); set b := ξ ((m.1 : ℤ) + 1)
    have hab : a ≤ b := hξ_mono.monotone (by omega)
    have hd_eq : (fun t ↦ (deriv g t) ^ 2) =
        fun t ↦ (iteratedDeriv (j + 1) (periodicLift e) t) ^ 2 := by
      ext t; rw [iteratedDeriv_succ]
    have hd2_int : IntervalIntegrable (fun t ↦ (deriv g t) ^ 2) volume a b := by
      rw [hd_eq]; refine hint_dg.mono_set ?_
      rw [uIcc_of_le hab, uIcc_of_le (hξ_mono.monotone (by omega))]
      exact Icc_subset_Icc (hξ_mono.monotone (by omega)) (hξ_mono.monotone (by omega))
    have hpoinc := intervalIntegral_sq_le_of_eq_zero hab ⟨le_rfl, hab⟩
      (((memPeriodicHs_succ_iff j e).mp he_j1).2.1 a b hab) (hξ_zero (m.1 : ℤ)) hd2_int
    rw [hd_eq] at hpoinc
    have hlen_le : b - a ≤ ((j + 1 : ℕ) : ℝ) * mesh.meshSize := by
      have ha_ge := (hξ_icc (m.1 : ℤ)).1
      have hb_le := (hξ_icc ((m.1 : ℤ) + 1)).2
      rw [show ((m.1 : ℤ) + 1) + (j : ℤ) = (m.1 : ℤ) + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        at hb_le
      exact (sub_le_sub hb_le ha_ge).trans (extNode_sub_le mesh (m.1 : ℤ) (j + 1))
    have hlen_sq : (b - a) ^ 2 ≤ (((j + 1 : ℕ) : ℝ) * mesh.meshSize) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hab) hlen_le 2
    exact hpoinc.trans (mul_le_mul_of_nonneg_right hlen_sq
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _))
  exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) mesh.meshSize_pos.le)
    (sobolevSeminormT_nonneg (j + 1) 2 e))
private theorem prod_sub_le_factorial :
    ∀ (s d : ℕ), d ≤ s → (∏ i ∈ Finset.range d, (s - i)) ≤ s.factorial
  | 0, d, hd => by rcases Nat.eq_zero_of_le_zero hd with rfl; simp
  | s + 1, 0, _ => by rw [Finset.range_zero, Finset.prod_empty]; exact Nat.factorial_pos (s + 1)
  | s + 1, k + 1, hd => by
    rw [Finset.prod_range_succ', Nat.factorial_succ, mul_comm]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    exact Nat.mul_le_mul_left (s + 1) (prod_sub_le_factorial s k (Nat.le_of_succ_le_succ hd))
private theorem sobolevSeminormT_spline_err_le {Nx s d : ℕ} (mesh : PeriodicMesh Nx)
    (hs : 1 ≤ s) (hd : d ≤ s) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    sobolevSeminormT (s - d) 2 (fun x ↦ v x - periodicSplineInterp mesh s v x) ≤
      (s.factorial : ℝ) * mesh.meshSize ^ d *
        sobolevSeminormT s 2 (fun x ↦ v x - periodicSplineInterp mesh s v x) := by
  set e : UnitAddCircle → ℝ := fun x ↦ v x - periodicSplineInterp mesh s v x
  have hmap := (isHsProjection_iff s _ |>.mp (isHsProjection_periodicSplineInterp mesh hs)).1
  have he_s : MemPeriodicHs s e := by
    simpa [e, sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hv (hmap v hv)
  have hnod : ∀ m : Fin Nx, e (mesh.gridPoint m) = 0 := fun m ↦ by
    simp [e, periodicSplineInterp_def, periodicSplineNodalInterp_gridPoint mesh hs]
  have hprod : ∀ k ≤ d, sobolevSeminormT (s - k) 2 e ≤
      (∏ i ∈ Finset.range k, ((s - i : ℕ) : ℝ)) * mesh.meshSize ^ k * sobolevSeminormT s 2 e := by
    intro k hk; induction k with
    | zero => simp
    | succ j ih =>
      have hstep := sobolevSeminormT_step_of_rolle mesh he_s (by omega : s - (j + 1) < s) hnod
      rw [show s - (j + 1) + 1 = s - j by omega] at hstep
      calc sobolevSeminormT (s - (j + 1)) 2 e
          ≤ ((s - j : ℕ) : ℝ) * mesh.meshSize * sobolevSeminormT (s - j) 2 e := hstep
        _ ≤ ((s - j : ℕ) : ℝ) * mesh.meshSize *
              ((∏ i ∈ Finset.range j, ((s - i : ℕ) : ℝ)) * mesh.meshSize ^ j *
                sobolevSeminormT s 2 e) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
              (by have := mesh.meshSize_pos.le; positivity)
        _ = (∏ i ∈ Finset.range (j + 1), ((s - i : ℕ) : ℝ)) *
              mesh.meshSize ^ (j + 1) * sobolevSeminormT s 2 e := by
            rw [Finset.prod_range_succ, pow_succ']; ring
  have hfac : (∏ i ∈ Finset.range d, ((s - i : ℕ) : ℝ)) ≤ (s.factorial : ℝ) := by
    exact_mod_cast prod_sub_le_factorial s d hd
  exact (hprod d le_rfl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (pow_nonneg mesh.meshSize_pos.le d))
    (sobolevSeminormT_nonneg s 2 e))

/-- Property `(P2)` (`HasL2InterpBound s mesh.meshSize s!`) for `periodicSplineInterp mesh s`. -/
theorem hasL2InterpBound_periodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : HasL2InterpBound s mesh.meshSize (s.factorial : ℝ)
      (periodicSplineInterp mesh s) := by
  rw [hasL2InterpBound_iff]; refine ⟨Nat.cast_pos.mpr (Nat.factorial_pos s), fun v hv ↦ ?_⟩
  have h1 := sobolevSeminormT_spline_err_le mesh hs le_rfl hv
  rw [Nat.sub_self, sobolevSeminormT_zero] at h1
  have hpyth := sobolevSeminormT_sq_eq_interp_orth (isHsProjection_periodicSplineInterp mesh hs)
    (hasOrthogonalSeminorm_periodicSplineInterp mesh hs) hv
  have hI_sq := sq_nonneg (sobolevSeminormT s 2 (periodicSplineInterp mesh s v))
  have hse_le : sobolevSeminormT s 2 (fun x ↦ v x - periodicSplineInterp mesh s v x) ≤
      sobolevSeminormT s 2 v := le_of_sq_le_sq (by linarith) (sobolevSeminormT_nonneg s 2 v)
  exact h1.trans (mul_le_mul_of_nonneg_left hse_le
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg mesh.meshSize_pos.le s)))

/-- Property `(P3)` (`HasHsInterpBound s q mesh.meshSize s!`) for `periodicSplineInterp`. -/
theorem hasHsInterpBound_periodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s q : ℕ}
    (hs : 1 ≤ s) (hsq : s < q) (hq2s : q ≤ 2 * s) :
    HasHsInterpBound s q mesh.meshSize (s.factorial : ℝ) (periodicSplineInterp mesh s) := by
  refine hasHsInterpBound_of_seminorm_lowOrder hsq hq2s mesh.meshSize_pos.le
    (Nat.cast_pos.mpr (Nat.factorial_pos s))
    (isHsProjection_periodicSplineInterp mesh hs)
    (hasOrthogonalSeminorm_periodicSplineInterp mesh hs) fun v hv ↦ ?_
  have hlow := sobolevSeminormT_spline_err_le mesh hs (d := q - s) (by omega)
    (memPeriodicHs_mono hsq.le hv)
  rwa [show s - (q - s) = 2 * s - q by omega] at hlow

/-- Uniform spatial partition $x_i = i / N_x$ ($i = 0, \ldots, N_x$) of $[0, 1]$ ($N_x \ge 1$). -/
noncomputable def uniformPeriodicMesh (Nx : ℕ) (hNx : 0 < Nx) : PeriodicMesh Nx where
  nodes i := (i.1 : ℝ) / (Nx : ℝ)
  pos := hNx
  nodes_zero := by simp
  nodes_last := by simp [div_self (Nat.cast_ne_zero.mpr (by omega : Nx ≠ 0) : (Nx : ℝ) ≠ 0)]
  strictMono _ _ hij := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hNx)

/-- The mesh size of `uniformPeriodicMesh Nx hNx` equals $1 / N_x$. -/
@[simp]
theorem meshSize_uniformPeriodicMesh (Nx : ℕ) (hNx : 0 < Nx) :
    (uniformPeriodicMesh Nx hNx).meshSize = 1 / (Nx : ℝ) := by
  rw [PeriodicMesh.meshSize_def]
  have hcell : (uniformPeriodicMesh Nx hNx).cellLen = fun _ : Fin Nx ↦ 1 / (Nx : ℝ) := by
    ext m; rw [PeriodicMesh.cellLen_def]; dsimp only [uniformPeriodicMesh]
    rw [← sub_div]; simp
  rw [hcell, Finset.sup'_const]

end Papers.arxiv_2508_03455
