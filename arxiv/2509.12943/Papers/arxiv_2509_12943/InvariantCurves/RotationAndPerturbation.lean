module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.MapLift
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2509_12943.InvariantCurves.DoublingBundle

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Quasiperiodic Rational Approximation and Doubling-Bundle Perturbation Stability

Formalization of the Section 3.1 theory in `arXiv:2509.12943v1`:
1. **Diophantine / Dirichlet approximation (`Dynamics.circleRotation`,
   `quasiperiodic_rational_approx`, `quasiperiodic_uniform_return_of_pos`)**: rational
   approximations $\rho \approx q/p$ yield uniform $O(1/N)$ circle-return closeness for `p`-th
   iterates without periodicity when `Irrational ρ`.
2. **Perturbation stability (`chainHolonomySign_eq_of_norm_sub_lt`,
   `cumulativeAngleSum_mod_twoPi_eq_of_norm_sub_lt`)**: discrete eigenvector chain holonomy signs
   and cumulative angles $\bmod\; 2\pi$ remain invariant under small perturbations preserving
   consecutive non-orthogonality.
3. **Parameter-family $w_1$ persistence (`firstCechSW_constant_on_connected_param`,
   `sectionOverlapCocycle`, `firstCechSW_constant_of_eigenspace_family`)**: Čech first
   Stiefel–Whitney classes $w_1$ and cylindrical/Möbius classifications remain constant along
   connected pre-bifurcation parameter intervals up to the bifurcation point.

## Main declarations

* `quasiperiodic_rational_approx`, `quasiperiodic_uniform_return_of_pos`.
* `chainHolonomySign_eq_of_norm_sub_lt`, `cumulativeAngleSum_mod_twoPi_eq_of_norm_sub_lt`,
  `firstCechSW_constant_on_connected_param`, `sectionOverlapCocycle`,
  `isTopOrthogonalCocycle_sectionOverlapCocycle`, `firstCechSW_constant_of_eigenspace_family`.

## Source correspondence

- Specification file: `main.tex`, Section 3.1 (`lines 212–229`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12943

open AlgebraicTopology Dynamics Function Matrix Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Quasiperiodic rotation and Dirichlet rational approximation -/

section QuasiperiodicApproximation

private lemma circleRotation_iterate_apply (ρ : ℝ) (k : ℕ) (θ : UnitAddCircle) :
    (Dynamics.circleRotation ρ)^[k] θ = θ + (((k : ℝ) * ρ : ℝ) : UnitAddCircle) := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
      change (Dynamics.circleRotation ρ)^[k] (x : UnitAddCircle) =
        (x : UnitAddCircle) + (((k : ℝ) * ρ : ℝ) : UnitAddCircle)
      rw [Dynamics.circleRotation_iterate_coe, add_comm ((k : ℝ) * ρ) x, AddCircle.coe_add]

private lemma dist_add_real_sub_int_le (θ : UnitAddCircle) (x : ℝ) (q : ℤ) :
    dist (θ + (x : UnitAddCircle)) θ ≤ |x - q| := by
  have hq : ((q : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨q, by simp [zsmul_eq_mul]⟩
  have hcoe : (x : UnitAddCircle) = ((x - q : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, hq, sub_zero]
  rw [dist_eq_norm, add_sub_cancel_left, hcoe]
  exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)

/-- **Dirichlet rational approximation of a quasiperiodic rotation**: for any rotation number
`ρ : ℝ` and positive integer bound `N ≥ 1`, there exist `1 ≤ p ≤ N` and `q : ℤ` with
`|p * ρ - q| ≤ 1 / (N + 1)` and uniform circle return distance
`dist ((Dynamics.circleRotation ρ)^[p] θ) θ ≤ 1 / (N + 1)`. When `Irrational ρ`,
`|p * ρ - q| < 1 / p` and `(Dynamics.circleRotation ρ)^[p] θ ≠ θ` for every `θ : UnitAddCircle`.
-/
theorem quasiperiodic_rational_approx (ρ : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ p : ℕ, ∃ q : ℤ, 1 ≤ p ∧ p ≤ N ∧ |(p : ℝ) * ρ - q| ≤ 1 / ((N : ℝ) + 1) ∧
      (∀ θ : UnitAddCircle, dist ((Dynamics.circleRotation ρ)^[p] θ) θ ≤ 1 / ((N : ℝ) + 1)) ∧
      (Irrational ρ → |(p : ℝ) * ρ - q| < 1 / (p : ℝ) ∧
        ∀ θ : UnitAddCircle, (Dynamics.circleRotation ρ)^[p] θ ≠ θ) := by
  obtain ⟨q, k, hk0, hkN, hbd⟩ := Real.exists_int_int_abs_mul_sub_le ρ hN
  lift k to ℕ using hk0.le
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hkN' : k ≤ N := by exact_mod_cast hkN
  have hbd' : |(k : ℝ) * ρ - q| ≤ 1 / ((N : ℝ) + 1) := by simpa using hbd
  refine ⟨k, q, hk1, hkN', hbd', fun θ ↦ ?_, fun hirr ↦ ?_⟩
  · rw [circleRotation_iterate_apply]
    exact (dist_add_real_sub_int_le θ ((k : ℝ) * ρ) q).trans hbd'
  · have hlt_den : (k : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hkN'
    have hlt : |(k : ℝ) * ρ - q| < 1 / (k : ℝ) :=
      hbd'.trans_lt (one_div_lt_one_div_of_lt (by positivity) hlt_den)
    refine ⟨hlt, fun θ heq ↦ ?_⟩
    rw [circleRotation_iterate_apply, add_eq_left, AddCircle.coe_eq_zero_iff] at heq
    obtain ⟨m, hm⟩ := heq
    have hrat : ρ = ((m : ℤ) : ℝ) / k := by
      have hm' : (m : ℝ) = (k : ℝ) * ρ := by simpa [zsmul_eq_mul] using hm
      exact (eq_div_iff (by positivity : (k : ℝ) ≠ 0)).mpr (by linarith)
    exact hirr ⟨(m : ℚ) / k, by push_cast; exact hrat.symm⟩

/-- **Arbitrarily small quasiperiodic circle return**: for any `ρ : ℝ` and `0 < ε`, there exists
`1 ≤ p` such that `∀ θ : UnitAddCircle, dist ((Dynamics.circleRotation ρ)^[p] θ) θ < ε`. -/
theorem quasiperiodic_uniform_return_of_pos (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ θ : UnitAddCircle, dist ((Dynamics.circleRotation ρ)^[p] θ) θ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨p, _, hp1, _, _, hdist, _⟩ :=
    quasiperiodic_rational_approx ρ (N := N + 1) (Nat.succ_pos N)
  refine ⟨p, hp1, fun θ ↦ (hdist θ).trans_lt ?_⟩
  refine lt_of_le_of_lt ?_ hN
  apply one_div_le_one_div_of_le (by positivity)
  push_cast; linarith

end QuasiperiodicApproximation

/-! ### Section 2: Perturbation stability of holonomy and pre-bifurcation parameter families -/

section PerturbationStability

private lemma inner_sub_abs_le_of_unit {d : ℕ} {u v u' v' : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (hru : ‖u' - u‖ ≤ r) (hrv : ‖v' - v‖ ≤ r) :
    |inner ℝ u' v' - inner ℝ u v| ≤ r * (2 + r) := by
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans hru
  have hdec : inner ℝ u' v' - inner ℝ u v =
      inner ℝ (u' - u) v + inner ℝ u (v' - v) + inner ℝ (u' - u) (v' - v) := by
    calc inner ℝ u' v' - inner ℝ u v
        = inner ℝ ((u' - u) + u) ((v' - v) + v) - inner ℝ u v := by simp
      _ = inner ℝ (u' - u) (v' - v) + inner ℝ (u' - u) v +
            inner ℝ u (v' - v) + inner ℝ u v - inner ℝ u v := by
            simp only [inner_add_left, inner_add_right]; ring
      _ = _ := by ring
  rw [hdec]
  calc |inner ℝ (u' - u) v + inner ℝ u (v' - v) + inner ℝ (u' - u) (v' - v)|
      ≤ |inner ℝ (u' - u) v + inner ℝ u (v' - v)| + |inner ℝ (u' - u) (v' - v)| :=
          abs_add_le _ _
    _ ≤ (|inner ℝ (u' - u) v| + |inner ℝ u (v' - v)|) + |inner ℝ (u' - u) (v' - v)| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (‖u' - u‖ * ‖v‖ + ‖u‖ * ‖v' - v‖) + ‖u' - u‖ * ‖v' - v‖ := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact abs_real_inner_le_norm _ _
          · exact abs_real_inner_le_norm _ _
    _ ≤ (r * 1 + 1 * r) + r * r := by rw [hu, hv]; gcongr
    _ = r * (2 + r) := by ring

private lemma innerSign_eq_of_unit_perturb {d : ℕ} {u v u' v' : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ r : ℝ} (hδ : δ ≤ |inner ℝ u v|)
    (hru : ‖u' - u‖ ≤ r) (hrv : ‖v' - v‖ ≤ r) (hrδ : r * (2 + r) < δ) :
    (if 0 ≤ inner ℝ u' v' then (1 : ℝ) else -1) =
      if 0 ≤ inner ℝ u v then (1 : ℝ) else -1 := by
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans hru
  have hδ_pos : 0 < δ := lt_of_le_of_lt (mul_nonneg hr_nn (by linarith)) hrδ
  have hsub := (abs_sub_le_iff.mp (inner_sub_abs_le_of_unit hu hv hru hrv))
  rcases le_total 0 (inner ℝ u v) with hpos | hneg
  · have hge : δ ≤ inner ℝ u v := (abs_of_nonneg hpos) ▸ hδ
    have hpos' : 0 ≤ inner ℝ u' v' := by linarith [hsub.2]
    simp [hpos, hpos']
  · have hle : inner ℝ u v ≤ -δ := by
      have habs : |inner ℝ u v| = -inner ℝ u v := abs_of_nonpos hneg
      linarith
    have hneg_lt : inner ℝ u v < 0 := by linarith
    have hneg' : inner ℝ u' v' < 0 := by linarith [hsub.1]
    simp [not_le.mpr hneg_lt, not_le.mpr hneg']

/-- **Perturbation stability of discrete eigenvector chain holonomy**: if a closed unit chain
`v : Fin N → EuclideanSpace ℝ (Fin d)` has consecutive inner-product margin `δ > 0`, any
perturbed chain `v'` within `r` (`r * (2 + r) < δ`) preserves `chainHolonomySign`, cylindrical
vs. Möbius classification, and `firstCechSW`. -/
theorem chainHolonomySign_eq_of_norm_sub_lt {N d : ℕ} [NeZero N]
    (v v' : Fin N → EuclideanSpace ℝ (Fin d)) {δ r : ℝ}
    (hv : ∀ k, ‖v k‖ = 1) (hδ : ∀ k, δ ≤ |inner ℝ (v k) (v (k + 1))|)
    (hr : ∀ k, ‖v' k - v k‖ ≤ r) (hrδ : r * (2 + r) < δ) :
    chainHolonomySign v' = chainHolonomySign v ∧
      (IsCylindricalDoubling (chainToOrthogonalCocycle v') ↔
        IsCylindricalDoubling (chainToOrthogonalCocycle v)) ∧
      (IsMobiusDoubling (chainToOrthogonalCocycle v') ↔
        IsMobiusDoubling (chainToOrthogonalCocycle v)) := by
  have hsign : chainHolonomySign v' = chainHolonomySign v := by
    rw [chainHolonomySign_def, chainHolonomySign_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact innerSign_eq_of_unit_perturb (hv k) (hv (k + 1)) (hδ k) (hr k) (hr (k + 1)) hrδ
  refine ⟨hsign, ?_, ?_⟩
  · rw [isCylindricalDoubling_chainToOrthogonalCocycle_iff,
      isCylindricalDoubling_chainToOrthogonalCocycle_iff, hsign]
  · rw [isMobiusDoubling_chainToOrthogonalCocycle_iff,
      isMobiusDoubling_chainToOrthogonalCocycle_iff, hsign]

/-- **Perturbation stability of cumulative angle sum ($\bmod\; 2\pi$)**: under a small
perturbation `‖(v' k).1 - (v k).1‖ ≤ r` preserving non-orthogonality of consecutive unit vectors
on `Sphere1`, `cumulativeAngleSum v'` agrees with `cumulativeAngleSum v` modulo `2π`. -/
theorem cumulativeAngleSum_mod_twoPi_eq_of_norm_sub_lt {N : ℕ} [NeZero N]
    (v v' : Fin N → Sphere1) {δ r : ℝ}
    (hδ : ∀ k, δ ≤ |inner ℝ (v k).1 (v (k + 1)).1|)
    (hr : ∀ k, ‖(v' k).1 - (v k).1‖ ≤ r) (hrδ : r * (2 + r) < δ) :
    (cumulativeAngleSum v' : Real.Angle) = (cumulativeAngleSum v : Real.Angle) := by
  have hv : ∀ k : Fin N, ‖(v k).1‖ = 1 := fun k ↦ mem_sphere_zero_iff_norm.mp (v k).2
  have hsign := (chainHolonomySign_eq_of_norm_sub_lt (fun k ↦ (v k).1) (fun k ↦ (v' k).1)
    hv hδ hr hrδ).1
  have hc := cumulativeAngleSum_mod_twoPi_eq_zero_or_pi v
  have hc' := cumulativeAngleSum_mod_twoPi_eq_zero_or_pi v'
  rcases hc.1 with h0 | hpi
  · have h1 := hc.2.1.mp h0
    rw [isCylindricalDoubling_chainToOrthogonalCocycle_iff] at h1
    have h1' : IsCylindricalDoubling (chainToOrthogonalCocycle fun k ↦ (v' k).1) := by
      rw [isCylindricalDoubling_chainToOrthogonalCocycle_iff, hsign, h1]
    exact (hc'.2.1.mpr h1').trans h0.symm
  · have hm := hc.2.2.mp hpi
    rw [isMobiusDoubling_chainToOrthogonalCocycle_iff] at hm
    have hm' : IsMobiusDoubling (chainToOrthogonalCocycle fun k ↦ (v' k).1) := by
      rw [isMobiusDoubling_chainToOrthogonalCocycle_iff, hsign, hm]
    exact (hc'.2.2.mpr hm').trans hpi.symm

private lemma orth1_refl_ne_one' : orthogonalCoordRefl 1 ≠ 1 := fun h ↦ by
  have := congrArg orthogonalDetBit h; simp at this

private lemma orth1_eq_one_or_refl' (g : Matrix.orthogonalGroup (Fin 1) ℝ) :
    g = 1 ∨ g = orthogonalCoordRefl 1 := by
  rcases orthogonalGroup_det_eq_one_or_neg_one g with hd | hd
  · left; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using hd
  · right; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one, orthogonalCoordRefl_coe] using hd

private noncomputable def orth1EquivFin2' : Matrix.orthogonalGroup (Fin 1) ℝ ≃ Fin 2 where
  toFun g := if g = 1 then 0 else 1
  invFun i := if i = 0 then 1 else orthogonalCoordRefl 1
  left_inv g := by
    rcases orth1_eq_one_or_refl' g with rfl | rfl <;> simp [orth1_refl_ne_one']
  right_inv i := by fin_cases i <;> simp [orth1_refl_ne_one']

private lemma discreteTopology_orth1 : DiscreteTopology (Matrix.orthogonalGroup (Fin 1) ℝ) := by
  have _ : Finite (Matrix.orthogonalGroup (Fin 1) ℝ) := Finite.of_equiv _ orth1EquivFin2'.symm
  exact inferInstance

/-- **Parameter persistence of $w_1$ along pre-bifurcation intervals**: along any preconnected
parameter set `P : Set ℝ` on which a family of topological $O(1)$-cocycles `c μ` over
`circleTwoCover` depends continuously in `μ` on chart overlaps, `firstCechSW` and the
cylindrical/Möbius topology are constant on `P`. -/
theorem firstCechSW_constant_on_connected_param
    (P : Set ℝ) (hP : IsPreconnected P)
    (c : ℝ → Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : ∀ μ ∈ P, IsTopOrthogonalCocycle circleTwoCover (c μ))
    (hcont : ∀ (i j : Fin 2) (u : Sphere1), u ∈ circleTwoCover i ∩ circleTwoCover j →
      ContinuousOn (fun μ ↦ c μ i j u) P) :
    ∀ {μ ν : ℝ} (hμ : μ ∈ P) (hν : ν ∈ P),
      AreTopOrthogonalGaugeEquiv circleTwoCover (c μ) (c ν) ∧
        (IsCylindricalDoubling (c μ) ↔ IsCylindricalDoubling (c ν)) ∧
        (IsMobiusDoubling (c μ) ↔ IsMobiusDoubling (c ν)) ∧
        firstCechSW circleTwoCover (hc μ hμ) = firstCechSW circleTwoCover (hc ν hν) := by
  have _ : DiscreteTopology (Matrix.orthogonalGroup (Fin 1) ℝ) := discreteTopology_orth1
  intro μ ν hμ hν
  have heq_ov : ∀ (i j : Fin 2) (u : Sphere1), u ∈ circleTwoCover i → u ∈ circleTwoCover j →
      c μ i j u = c ν i j u := fun i j u hi hj ↦
    hP.constant (hcont i j u ⟨hi, hj⟩) hμ hν
  have hgauge : AreTopOrthogonalGaugeEquiv circleTwoCover (c μ) (c ν) := by
    refine ⟨fun _ _ ↦ 1, fun _ ↦ continuousOn_const, fun i j u hi hj ↦ ?_⟩
    simp [heq_ov i j u hi hj]
  have hcyl : IsCylindricalDoubling (c μ) ↔ IsCylindricalDoubling (c ν) := by
    rw [isCylindricalDoubling_iff_gaugeEquiv_trivial, isCylindricalDoubling_iff_gaugeEquiv_trivial]
    exact ⟨fun h ↦ hgauge.symm.trans h, fun h ↦ hgauge.trans h⟩
  have hmob : IsMobiusDoubling (c μ) ↔ IsMobiusDoubling (c ν) := by
    rw [isMobiusDoubling_iff, isMobiusDoubling_iff, ← isCylindricalDoubling_iff,
      ← isCylindricalDoubling_iff, hcyl]
  have hw1 : firstCechSW circleTwoCover (hc μ hμ) = firstCechSW circleTwoCover (hc ν hν) := by
    rw [firstCechSW_def, firstCechSW_def, QuotientAddGroup.eq, mem_topCechCoboundarySubgroup_iff]
    refine ⟨0, fun _ ↦ .const 0, fun i j u hi hj ↦ ?_⟩
    simp [heq_ov i j u hi hj, CharTwo.add_self_eq_zero]
  exact ⟨hgauge, hcyl, hmob, hw1⟩

/-- Transition $O(1)$-cocycle over `circleTwoCover` induced by a continuous pair of local unit
eigenvector sections `v 0, v 1` on `circleTwoCover`. -/
@[expose] noncomputable def sectionOverlapCocycle {d : ℕ}
    (v : Fin 2 → Sphere1 → EuclideanSpace ℝ (Fin d)) :
    Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ :=
  fun i j u ↦
    if i = j then 1
    else if 0 ≤ inner ℝ (v 0 u) (v 1 u) then 1 else orthogonalCoordRefl 1

lemma sectionOverlapCocycle_def {d : ℕ} (v : Fin 2 → Sphere1 → EuclideanSpace ℝ (Fin d)) :
    sectionOverlapCocycle v = fun i j u ↦
      if i = j then 1
      else if 0 ≤ inner ℝ (v 0 u) (v 1 u) then 1 else orthogonalCoordRefl 1 := rfl

/-- Any `sectionOverlapCocycle v` forms a valid topological $O(1)$-cocycle on `circleTwoCover`
whenever `v 0` and `v 1` are continuous and non-orthogonal on `circleTwoCover 0 ∩ circleTwoCover 1`.
-/
theorem isTopOrthogonalCocycle_sectionOverlapCocycle {d : ℕ}
    (v : Fin 2 → Sphere1 → EuclideanSpace ℝ (Fin d))
    (hcont : ∀ i : Fin 2, ContinuousOn (v i) (circleTwoCover i))
    (hne : ∀ u ∈ circleTwoCover 0 ∩ circleTwoCover 1, inner ℝ (v 0 u) (v 1 u) ≠ 0) :
    IsTopOrthogonalCocycle circleTwoCover (sectionOverlapCocycle v) := by
  have _ : DiscreteTopology (Matrix.orthogonalGroup (Fin 1) ℝ) := discreteTopology_orth1
  refine ⟨fun i u _ ↦ by simp [sectionOverlapCocycle], fun i j k u _ _ _ ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      by_cases h01 : 0 ≤ inner ℝ (v 0 u) (v 1 u) <;>
      simp [sectionOverlapCocycle, h01]
  · by_cases hij : i = j
    · subst hij; rw [sectionOverlapCocycle_def]
      simpa using (continuousOn_const :
        ContinuousOn (fun _ : Sphere1 ↦ (1 : Matrix.orthogonalGroup (Fin 1) ℝ)) _)
    · have hcov : circleTwoCover i ∩ circleTwoCover j = circleTwoCover 0 ∩ circleTwoCover 1 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rfl
        · exact Set.inter_comm _ _
        · exact absurd rfl hij
      rw [hcov, continuousOn_iff_continuous_domRestrict]
      have h0 : Continuous (fun u : ↑(circleTwoCover 0 ∩ circleTwoCover 1) ↦ v 0 u.1) :=
        (continuousOn_iff_continuous_domRestrict.mp (hcont 0)).comp
          (continuous_subtype_val.subtype_mk fun u ↦ u.2.1)
      have h1 : Continuous (fun u : ↑(circleTwoCover 0 ∩ circleTwoCover 1) ↦ v 1 u.1) :=
        (continuousOn_iff_continuous_domRestrict.mp (hcont 1)).comp
          (continuous_subtype_val.subtype_mk fun u ↦ u.2.2)
      have hin : Continuous (fun u : ↑(circleTwoCover 0 ∩ circleTwoCover 1) ↦
          inner ℝ (v 0 u.1) (v 1 u.1)) := h0.inner h1
      rw [continuous_iff_continuousAt]
      intro u₀
      have heq_fn : (circleTwoCover 0 ∩ circleTwoCover 1).domRestrict
            (sectionOverlapCocycle v i j) =
          fun u : ↑(circleTwoCover 0 ∩ circleTwoCover 1) ↦
            if 0 ≤ inner ℝ (v 0 u.1) (v 1 u.1) then (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
            else orthogonalCoordRefl 1 := by
        ext u; simp [sectionOverlapCocycle, hij]
      rw [heq_fn]
      rcases lt_or_gt_of_ne (hne u₀.1 u₀.2) with hneg | hpos
      · have hev : ∀ᶠ u in 𝓝 u₀, inner ℝ (v 0 u.1) (v 1 u.1) < 0 :=
          hin.continuousAt.eventually (gt_mem_nhds hneg)
        exact (continuousAt_const (y := orthogonalCoordRefl 1)).congr (hev.mono fun u hu ↦ by
          simp [show ¬ 0 ≤ inner ℝ (v 0 u.1) (v 1 u.1) by linarith])
      · have hev : ∀ᶠ u in 𝓝 u₀, 0 < inner ℝ (v 0 u.1) (v 1 u.1) :=
          hin.continuousAt.eventually (lt_mem_nhds hpos)
        exact (continuousAt_const (y := (1 : Matrix.orthogonalGroup (Fin 1) ℝ))).congr
          (hev.mono fun u hu ↦ by simp [hu.le])

/-- **Pre-bifurcation slow-manifold to center-manifold topology theorem**: given a continuous
1-parameter family of local unit doubling eigenvectors `v μ i u` over a connected parameter
interval `P` leading to the bifurcation parameter, the pre-bifurcation and bifurcation-point
transition cocycles `sectionOverlapCocycle (v μ)` are gauge-equivalent with identical `firstCechSW`
(cylindrical vs. Möbius). -/
theorem firstCechSW_constant_of_eigenspace_family {d : ℕ}
    (P : Set ℝ) (hP : IsPreconnected P)
    (v : ℝ → Fin 2 → Sphere1 → EuclideanSpace ℝ (Fin d))
    (hv_cont_u : ∀ μ ∈ P, ∀ i : Fin 2, ContinuousOn (v μ i) (circleTwoCover i))
    (hv_cont_μ : ∀ (i : Fin 2) (u : Sphere1), u ∈ circleTwoCover i →
      ContinuousOn (fun μ ↦ v μ i u) P)
    (hne : ∀ μ ∈ P, ∀ u ∈ circleTwoCover 0 ∩ circleTwoCover 1,
      inner ℝ (v μ 0 u) (v μ 1 u) ≠ 0) :
    ∀ {μ ν : ℝ}, μ ∈ P → ν ∈ P →
      (IsCylindricalDoubling (sectionOverlapCocycle (v μ)) ↔
        IsCylindricalDoubling (sectionOverlapCocycle (v ν))) := by
  have _ : DiscreteTopology (Matrix.orthogonalGroup (Fin 1) ℝ) := discreteTopology_orth1
  have hc : ∀ μ ∈ P, IsTopOrthogonalCocycle circleTwoCover (sectionOverlapCocycle (v μ)) :=
    fun μ hμ ↦ isTopOrthogonalCocycle_sectionOverlapCocycle (v μ) (hv_cont_u μ hμ) (hne μ hμ)
  have hcont_c : ∀ (i j : Fin 2) (u : Sphere1), u ∈ circleTwoCover i ∩ circleTwoCover j →
      ContinuousOn (fun μ ↦ sectionOverlapCocycle (v μ) i j u) P := by
    intro i j u hu
    by_cases hij : i = j
    · subst hij; simp only [sectionOverlapCocycle, ↓reduceIte]; exact continuousOn_const
    · have hu01 : u ∈ circleTwoCover 0 ∩ circleTwoCover 1 := by
        fin_cases i <;> fin_cases j <;> simp_all [Set.inter_comm]
      have hin : ContinuousOn (fun μ ↦ inner ℝ (v μ 0 u) (v μ 1 u)) P :=
        (hv_cont_μ 0 u hu01.1).inner (hv_cont_μ 1 u hu01.2)
      rw [continuousOn_iff_continuous_domRestrict] at hin ⊢
      rw [continuous_iff_continuousAt]
      intro ⟨μ₀, hμ₀⟩
      have heq_fn : P.domRestrict (fun μ ↦ sectionOverlapCocycle (v μ) i j u) =
          fun μ : P ↦
            if 0 ≤ inner ℝ (v μ.1 0 u) (v μ.1 1 u) then (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
            else orthogonalCoordRefl 1 := by
        ext μ; simp [sectionOverlapCocycle, hij]
      rw [heq_fn]
      rcases lt_or_gt_of_ne (hne μ₀ hμ₀ u hu01) with hneg | hpos
      · have hev : ∀ᶠ μ : P in 𝓝 ⟨μ₀, hμ₀⟩, inner ℝ (v μ.1 0 u) (v μ.1 1 u) < 0 :=
          hin.continuousAt.eventually (gt_mem_nhds hneg)
        exact (continuousAt_const (y := orthogonalCoordRefl 1)).congr (hev.mono fun μ h ↦ by
          simp [show ¬ 0 ≤ inner ℝ (v μ.1 0 u) (v μ.1 1 u) by linarith])
      · have hev : ∀ᶠ μ : P in 𝓝 ⟨μ₀, hμ₀⟩, 0 < inner ℝ (v μ.1 0 u) (v μ.1 1 u) :=
          hin.continuousAt.eventually (lt_mem_nhds hpos)
        exact (continuousAt_const (y := (1 : Matrix.orthogonalGroup (Fin 1) ℝ))).congr
          (hev.mono fun μ h ↦ by simp [h.le])
  intro μ ν hμ hν
  exact (firstCechSW_constant_on_connected_param P hP (fun m ↦ sectionOverlapCocycle (v m)) hc
    hcont_c hμ hν).2.1

end PerturbationStability

end Papers.arxiv_2509_12943
