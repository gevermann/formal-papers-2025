module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.CollisionTimes
public import Papers.arxiv_2503_09209.CriticalPoints
public import Papers.arxiv_2503_09209.ParametricReparam
public import Papers.arxiv_2503_09209.RegularSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Collision Interval Decomposition, Arcwise Inverse-Square Law, and Collisional Periodic Orbits

This module formalizes the second part of Section 6 of Urs Frauenfelder, *Periodic orbits in
time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

Building on the conserved first integral `regularizedFirstIntegral` from `CriticalPoints.lean`, it
constructs the sorted adjacent collision-interval decomposition of $S^1 \setminus C$, proves the
arcwise constant inverse-square ODE and endpoint collision-velocity identities yielding
$\mu_j = -2\|z\|^4 |z'(\tau_j^\pm)|^2 = -1$ on every open arc between collisions, defines the
intrinsic `IsCollisionalPeriodicOrbit` predicate, and establishes the forward blow-up theorems for
untwisted and twisted blown-up loops together with equivalence with `IsStarkZeemanPeriodicOrbit` in
the collision-free regime.

## Main declarations

* `Papers.arxiv_2503_09209.CollisionIntervalDecomposition`,
  `Papers.arxiv_2503_09209.exists_collisionIntervalDecomposition_of_finite`,
  `Papers.arxiv_2503_09209.collisionIntervalDecompositionOfFinite`,
  `Papers.arxiv_2503_09209.CollisionIntervalDecomposition.count_pos_of_nonempty`,
  `Papers.arxiv_2503_09209.collisionIntervalDecompositionOfFinite_count_pos`,
  `Papers.arxiv_2503_09209.collisionIntervalDecomposition_open_interval_ne_zero`: sorted
  adjacent collision-interval decomposition and canonical constructor for finite zero sets.
* `Papers.arxiv_2503_09209.circleBeta`,
  `Papers.arxiv_2503_09209.exists_collisionInterval_arcConstant`,
  `Papers.arxiv_2503_09209.collisionInterval_arcConstant_eq_neg_one`: arcwise constant $\mu_j$,
  open-arc inverse-square ODE and delay identities, and endpoint collision-velocity identity
  $\mu_j = -2\|z\|^4 |z'(\tau_j^\pm)|^2 = -1$.
* `Papers.arxiv_2503_09209.IsCollisionalPeriodicOrbit`: intrinsic collisional periodic solution
  predicate.
* `Papers.arxiv_2503_09209.invNormReparamLift_blownUpCurve`,
  `Papers.arxiv_2503_09209.invNormReparamInvLift_blownUpCurve`: Sundman inverse-norm
  reparametrization recovery along isolated-zeros blown-up curves.
* `Papers.arxiv_2503_09209.isCollisionalPeriodicOrbit_collisionalBlowUp`,
  `Papers.arxiv_2503_09209.isCollisionalPeriodicOrbit_twistedCollisionalBlowUp`,
  `Papers.arxiv_2503_09209.isCollisionalPeriodicOrbit_iff_isStarkZeemanPeriodicOrbit`,
  `Papers.arxiv_2503_09209.isCollisionalPeriodicOrbit_keplerTwistedSqrtLoop`: forward blow-up
  theorems, regular equivalence, and non-vacuity benchmark.

## Source correspondence

* Section 6 (`\label{coll}`, eq. `(32)` `\label{inter}`, lines 477–489):
  `CollisionIntervalDecomposition`, `exists_collisionIntervalDecomposition_of_finite`,
  `collisionIntervalDecompositionOfFinite`, `CollisionIntervalDecomposition.count_pos_of_nonempty`,
  `collisionIntervalDecompositionOfFinite_count_pos`, and
  `collisionIntervalDecomposition_open_interval_ne_zero`.
* Section 6 (`\label{coll}`, eqs. `(33)` `\label{muj}`, `(34)` `\label{muj2}`, and `(35)`
  `\label{muj3}`, lines 490–519): `circleBeta`, `exists_collisionInterval_arcConstant`, and
  `collisionInterval_arcConstant_eq_neg_one`.
* Section 6 and Section 7 (eq. `(3)` `\label{ode2}`, Theorem 7.1 `\label{main}`):
  `IsCollisionalPeriodicOrbit`, `invNormReparamLift_blownUpCurve`,
  `invNormReparamInvLift_blownUpCurve`, `isCollisionalPeriodicOrbit_collisionalBlowUp`,
  `isCollisionalPeriodicOrbit_twistedCollisionalBlowUp`, and
  `isCollisionalPeriodicOrbit_iff_isStarkZeemanPeriodicOrbit`.

## Formalization Notes

* Matching `LoopBlowUp.lean` and `CriticalPoints.lean`, the Coulomb term in `delayEqRHS` and
  `regularizedFirstIntegral` uses $+\mathcal{C}(z) = +\|z\|_{L^2}^{-2}$, giving $+1$ in
  `two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero` and
  $\mu_j = -2\|z\|^4|z'(\tau_j^\pm)|^2 = -1$ in `collisionInterval_arcConstant_eq_neg_one`.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

local instance instFactZeroLtOneCollisions : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Calculus Helpers Along Curves -/

private lemma hasDerivAt_norm_sq_complex_curve {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ}
    (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f τ * conj f').re) τ := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s; rw [← normSq_eq_norm_sq, normSq_apply]
  rw [heq]
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hf
  refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
  simp only [mul_re, conj_re, conj_im]
  ring

private lemma hasDerivAt_E_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {γ : ℝ → ℂ} {γ' : ℂ} {θ : ℝ → ℝ} {θ' x : ℝ}
    (hγ : HasDerivAt γ γ' x) (hθ : HasDerivAt θ θ' x) (hmem : γ x ∈ Q₀) :
    HasDerivAt (fun s : ℝ ↦ E (γ s) (θ s : UnitAddCircle))
      ((γ' * conj (complexGrad (electricPotentialAt E (θ x : UnitAddCircle)) (γ x))).re +
        θ' * timeDerivElectric E (θ x) (γ x)) x := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ x, θ x) :=
    (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hmem, trivial⟩)).differentiableAt
      (by simp)
  have hpair : HasDerivAt (fun s : ℝ ↦ (γ s, θ s)) (γ', θ') x :=
    HasDerivAt.prodMk hγ hθ
  have hcomp := hd_pair.hasFDerivAt.comp_hasDerivAt x hpair
  have hinj₁ : HasFDerivAt (fun w : ℂ ↦ (w, θ x)) (ContinuousLinearMap.inl ℝ ℂ ℝ) (γ x) :=
    (hasFDerivAt_id (γ x)).prodMk (hasFDerivAt_const _ _)
  have hpart_q : fderiv ℝ (electricPotentialAt E (θ x : UnitAddCircle)) (γ x) γ' =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ x, θ x) (γ', 0) := by
    have hfn : electricPotentialAt E (θ x : UnitAddCircle) = fun w ↦ E w (θ x : UnitAddCircle) :=
      funext (electricPotentialAt_apply E (θ x : UnitAddCircle))
    rw [hfn]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L γ') (hd_pair.hasFDerivAt.comp (γ x) hinj₁).fderiv
  have hinj₂ : HasDerivAt (fun u : ℝ ↦ (γ x, u)) (0, 1) (θ x) :=
    (hasDerivAt_const (θ x) (γ x)).prodMk (hasDerivAt_id (θ x))
  have hpart_t : timeDerivElectric E (θ x) (γ x) =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ x, θ x) (0, 1) := by
    rw [timeDerivElectric_def]
    exact (hd_pair.hasFDerivAt.comp_hasDerivAt (θ x) hinj₂).deriv
  have hfun : (fun s : ℝ ↦ E (γ s) (θ s : UnitAddCircle)) =
      fun s : ℝ ↦ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ s, θ s) := rfl
  rw [hfun]
  refine hcomp.congr_deriv ?_
  have hdec : (γ', θ') = (γ', (0 : ℝ)) + θ' • ((0 : ℂ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdec, map_add, map_smul, smul_eq_mul, ← hpart_q, ← hpart_t, re_mul_conj_complexGrad]

private lemma hasDerivAt_integral_to_one_curve {g : ℝ → ℝ} (hg : Continuous g) (τ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ σ in u..(1 : ℝ), g σ) (-g τ) τ := by
  have heq : (fun u : ℝ ↦ ∫ σ in u..(1 : ℝ), g σ) = fun u : ℝ ↦ -∫ σ in (1 : ℝ)..u, g σ :=
    funext fun u ↦ intervalIntegral.integral_symm 1 u
  rw [heq]
  exact ((hg.integral_hasStrictDerivAt 1 τ).hasDerivAt).neg

/-! ### 2. Collision Interval Decomposition, $\mu_j = -1$, and Collisional Periodic Orbits -/

/-- Sorted decomposition of the collision times of a continuous curve `q : UnitAddCircle → ℂ`
with finite collision set `C = {t : UnitAddCircle | q t = 0}`: a finite strictly increasing
sequence of lifted times `τ₀ < τ₁ < ⋯ < τₘ = τ₀ + 1` covering the period and avoiding collisions
on every open interval `(τⱼ, τ_{j+1})`. -/
structure CollisionIntervalDecomposition (q : UnitAddCircle → ℂ) where
  /-- Number of collision intervals around $S^1$ when `C` is nonempty (`0` if collision-free). -/
  count : ℕ
  /-- Ordered real lifts `τ₀ < τ₁ < ⋯ < τ_count` with `τ_count = τ₀ + 1` when `0 < count`. -/
  times : Fin (count + 1) → ℝ
  /-- Strict monotonicity of the lifted collision times. -/
  strictMono : StrictMono times
  /-- Periodicity closure `τ_count = τ₀ + 1` when `0 < count`. -/
  period_closure : 0 < count → times ⟨count, Nat.lt_succ_self count⟩ = times 0 + 1
  /-- Every node projects to a collision time when `0 < count`. -/
  node_mem : 0 < count → ∀ j : Fin (count + 1), q (times j : UnitAddCircle) = 0
  /-- Every collision time on `ℝ` lifts to one of the sorted nodes modulo `ℤ`, or `count = 0`
  if collision-free. -/
  mem_iff_zero : ∀ t : ℝ, q (t : UnitAddCircle) = 0 ↔
    0 < count ∧ ∃ (j : Fin count) (m : ℤ), t = times j.castSucc + m

/-- Existence of a sorted collision-interval decomposition for any curve `q : UnitAddCircle → ℂ`
whose zero set `{t : UnitAddCircle | q t = 0}` is finite. -/
theorem exists_collisionIntervalDecomposition_of_finite {q : UnitAddCircle → ℂ}
    (hfin : {t : UnitAddCircle | q t = 0}.Finite) :
    Nonempty (CollisionIntervalDecomposition q) := by
  classical
  let C : Set UnitAddCircle := {t : UnitAddCircle | q t = 0}
  by_cases hC : C = ∅
  · refine ⟨⟨0, fun _ ↦ 0, fun i j hij ↦ absurd (Fin.lt_def.mp hij) (by omega),
      fun h ↦ by omega, fun h _ ↦ by omega, ?_⟩⟩
    intro t
    have hq : q (t : UnitAddCircle) ≠ 0 := fun hz ↦ by
      have hm : (t : UnitAddCircle) ∈ C := hz
      rw [hC] at hm
      exact hm
    refine ⟨fun hz ↦ (hq hz).elim, ?_⟩
    rintro ⟨h0, _⟩
    omega
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hC
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
    let S : Set ℝ := {s ∈ Ico t₀ (t₀ + 1) | q (s : UnitAddCircle) = 0}
    have hcoe_injOn : Set.InjOn ((↑) : ℝ → UnitAddCircle) (Ico t₀ (t₀ + 1)) := by
      intro a ha b hb hab
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hab)
      simp only [zsmul_eq_mul, mul_one] at hm
      have hm_lt : (m : ℝ) < 1 := by linarith [ha.1, hb.2]
      have hm_gt : (-1 : ℝ) < m := by linarith [ha.2, hb.1]
      have hm0 : m = 0 := by
        have h1 : m < 1 := by exact_mod_cast hm_lt
        have h2 : -1 < m := by exact_mod_cast hm_gt
        omega
      rw [hm0] at hm
      simp only [Int.cast_zero] at hm
      linarith
    have hS_fin : S.Finite :=
      Set.Finite.of_finite_image
        (hfin.subset (Set.image_subset_iff.mpr fun _ hs ↦ hs.2))
        (hcoe_injOn.mono fun _ hs ↦ hs.1)
    let F : Finset ℝ := hS_fin.toFinset
    have hF_ne : F.Nonempty := ⟨t₀, hS_fin.mem_toFinset.mpr ⟨⟨le_rfl, by linarith⟩, hx₀⟩⟩
    let k : ℕ := F.card
    have hk_pos : 0 < k := Finset.card_pos.mpr hF_ne
    let emb : Fin k ↪o ℝ := F.orderEmbOfFin rfl
    have hemb0 : emb ⟨0, hk_pos⟩ = t₀ := by
      have h0 : emb ⟨0, hk_pos⟩ = F.min' hF_ne := Finset.orderEmbOfFin_zero rfl hk_pos
      have hmin_le : F.min' hF_ne ≤ t₀ := Finset.min'_le F t₀ (hS_fin.mem_toFinset.mpr
        ⟨⟨le_rfl, by linarith⟩, hx₀⟩)
      have ht₀_le : t₀ ≤ F.min' hF_ne :=
        (hS_fin.mem_toFinset.mp (Finset.min'_mem F hF_ne)).1.1
      exact h0.trans (le_antisymm hmin_le ht₀_le)
    let τ : Fin (k + 1) → ℝ := fun i ↦
      if hi : i.1 < k then emb ⟨i.1, hi⟩ else t₀ + 1
    have hτ_mono : StrictMono τ := by
      intro i j hij
      dsimp only [τ]
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · rw [dite_eq_left hi, dite_eq_left hj]
        exact emb.strictMono (Fin.mk_lt_mk.mpr hij)
      · rw [dite_eq_left hi, dite_eq_right hj]
        exact (hS_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem F rfl ⟨i.1, hi⟩)).1.2
      · omega
      · omega
    have hτ0 : τ 0 = t₀ := by
      change (if h : (0 : ℕ) < k then emb ⟨0, h⟩ else t₀ + 1) = t₀
      rw [dite_eq_left hk_pos]
      exact hemb0
    have hτ_last : 0 < k → τ ⟨k, Nat.lt_succ_self k⟩ = τ 0 + 1 := by
      intro _
      rw [hτ0]
      change (if h : k < k then emb ⟨k, h⟩ else t₀ + 1) = t₀ + 1
      rw [dite_eq_right (lt_irrefl k)]
    have hnode : 0 < k → ∀ j : Fin (k + 1), q (τ j : UnitAddCircle) = 0 := by
      intro _ j
      dsimp only [τ]
      by_cases hj : j.1 < k
      · rw [dite_eq_left hj]
        exact (hS_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem F rfl ⟨j.1, hj⟩)).2
      · rw [dite_eq_right hj, AddCircle.coe_add_period]
        exact hx₀
    have hmem : ∀ t : ℝ, q (t : UnitAddCircle) = 0 ↔
        0 < k ∧ ∃ (j : Fin k) (m : ℤ), t = τ j.castSucc + m := by
      intro t
      constructor
      · intro hqt
        refine ⟨hk_pos, ?_⟩
        let m : ℤ := ⌊t - t₀⌋
        let s : ℝ := t - m
        have hs_mem : s ∈ Ico t₀ (t₀ + 1) := by
          dsimp [s, m]
          constructor <;> linarith [Int.floor_le (t - t₀), Int.lt_floor_add_one (t - t₀)]
        have hs_coe : (s : UnitAddCircle) = (t : UnitAddCircle) := by
          have hdif : t = s + ((m : ℤ) • (1 : ℝ)) := by dsimp [s]; rw [zsmul_eq_mul, mul_one]; ring
          conv_rhs => rw [hdif]
          rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
        have hs_F : s ∈ F := hS_fin.mem_toFinset.mpr ⟨hs_mem, by rwa [hs_coe]⟩
        have hs_range : s ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact hs_F
        obtain ⟨j, hj⟩ := hs_range
        refine ⟨j, m, ?_⟩
        have hτj : τ j.castSucc = emb j := by
          change (if h : j.1 < k then emb ⟨j.1, h⟩ else t₀ + 1) = emb j
          rw [dite_eq_left j.isLt]
        rw [hτj, hj]
        dsimp [s]
        ring
      · rintro ⟨_, j, m, rfl⟩
        have hcoe : ((τ j.castSucc + (m : ℝ) : ℝ) : UnitAddCircle) =
            (τ j.castSucc : UnitAddCircle) := by
          have hadd : τ j.castSucc + (m : ℝ) = τ j.castSucc + ((m : ℤ) • (1 : ℝ)) := by
            rw [zsmul_eq_mul, mul_one]
          rw [hadd, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
            add_zero]
        rw [hcoe]
        exact hnode hk_pos j.castSucc
    exact ⟨⟨k, τ, hτ_mono, hτ_last, hnode, hmem⟩⟩

/-- Canonical choice of sorted collision-interval decomposition for a curve `q : UnitAddCircle → ℂ`
with finite zero set `{t : UnitAddCircle | q t = 0}`. -/
noncomputable def collisionIntervalDecompositionOfFinite {q : UnitAddCircle → ℂ}
    (hfin : {t : UnitAddCircle | q t = 0}.Finite) :
    CollisionIntervalDecomposition q :=
  (exists_collisionIntervalDecomposition_of_finite hfin).some

/-- Any collision-interval decomposition of a curve with at least one collision has a positive
number of intervals (`0 < d.count`). -/
theorem CollisionIntervalDecomposition.count_pos_of_nonempty {q : UnitAddCircle → ℂ}
    (d : CollisionIntervalDecomposition q) (hne : {t : UnitAddCircle | q t = 0}.Nonempty) :
    0 < d.count := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ((d.mem_iff_zero t).mp hx).1

/-- When `{t : UnitAddCircle | q t = 0}` is finite and nonempty,
`collisionIntervalDecompositionOfFinite hfin` has a positive number of intervals. -/
theorem collisionIntervalDecompositionOfFinite_count_pos {q : UnitAddCircle → ℂ}
    (hfin : {t : UnitAddCircle | q t = 0}.Finite)
    (hne : {t : UnitAddCircle | q t = 0}.Nonempty) :
    0 < (collisionIntervalDecompositionOfFinite hfin).count :=
  (collisionIntervalDecompositionOfFinite hfin).count_pos_of_nonempty hne

/-- Every collision-time set `C` of `q` is partitioned into disjoint open intervals `(τⱼ, τ_{j+1})`
between adjacent collisions. -/
theorem collisionIntervalDecomposition_open_interval_ne_zero {q : UnitAddCircle → ℂ}
    (d : CollisionIntervalDecomposition q) (hd_pos : 0 < d.count) (j : Fin d.count)
    {t : ℝ} (ht : t ∈ Ioo (d.times j.castSucc) (d.times j.succ)) :
    q (t : UnitAddCircle) ≠ 0 := by
  intro hz
  obtain ⟨_, i, m, rfl⟩ := (d.mem_iff_zero t).mp hz
  have h1 : d.times 0 ≤ d.times j.castSucc := d.strictMono.monotone (Fin.zero_le _)
  have h2 : d.times j.succ ≤ d.times ⟨d.count, Nat.lt_succ_self d.count⟩ :=
    d.strictMono.monotone (Fin.le_last _)
  have hIoo_period : d.times 0 < d.times i.castSucc + m ∧
      d.times i.castSucc + m < d.times 0 + 1 := by
    rw [← d.period_closure hd_pos]
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hi0 : d.times 0 ≤ d.times i.castSucc := d.strictMono.monotone (Fin.zero_le _)
  have hi1 : d.times i.castSucc < d.times 0 + 1 := by
    rw [← d.period_closure hd_pos]
    exact d.strictMono (by exact Fin.castSucc_lt_last i)
  have hm_lt : (m : ℝ) < 1 := by linarith [hIoo_period.2, hi0]
  have hm_gt : (-1 : ℝ) < m := by linarith [hIoo_period.1, hi1]
  have hm0 : m = 0 := by
    have hlt : m < 1 := by exact_mod_cast hm_lt
    have hgt : -1 < m := by exact_mod_cast hm_gt
    omega
  rw [hm0, Int.cast_zero, add_zero] at ht
  have hi_gt : j.castSucc < i.castSucc := d.strictMono.lt_iff_lt.mp ht.1
  have hi_lt : i.castSucc < j.succ := d.strictMono.lt_iff_lt.mp ht.2
  have hnat_gt : j.1 < i.1 := hi_gt
  have hnat_lt : i.1 < j.1 + 1 := hi_lt
  omega

/-- Auxiliary complex ratio $\beta_q(t) = \frac{\ddot{q}(t) + B(q(t))\,i\,\dot{q}(t) +
\nabla E_t(q(t))}{q(t)}$ along $q : S^1 \to \mathbb{C}$, on real lifts $t \in \mathbb{R}$. -/
noncomputable def circleBeta (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ)
    (t : ℝ) : ℂ :=
  betaFunc B E (fun s : ℝ ↦ q (s : UnitAddCircle)) t

/-- Defining formula for `circleBeta`. -/
theorem circleBeta_def (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ)
    (t : ℝ) :
    circleBeta B E q t = betaFunc B E (fun s : ℝ ↦ q (s : UnitAddCircle)) t := rfl

/-- Intrinsic definition of a **collisional periodic solution** of the time-dependent planar
Stark-Zeeman system on $Q_0$:
1. $q \in C^0(S^1, Q_0)$ with finite collision set $C = \{t \in S^1 : q(t) = 0\}$;
2. $q$ is smooth on $S^1 \setminus C$;
3. at every non-collision time $t \in S^1 \setminus C$, $q$ solves the Stark-Zeeman ODE
   $\ddot{q}(t) + B(q(t))\,i\,\dot{q}(t) + \frac{q(t)}{|q(t)|^3} + \nabla E_t(q(t)) = 0$;
4. at every collision time $t_0 \in C$, the energy-level compatibility and asymptotic velocity
   condition $\lim_{t \to t_0} \bigl(|q(t)| |\dot{q}(t)|^2 / 2\bigr) = 1$ holds;
5. intrinsic Sundman–Levi-Civita collision regularizability: $|q|^{-1}$ is integrable over $[0, 1]$
   and the Sundman-reparametrized curve $\tau \mapsto q(\tau_q^{-1}(\tau))$ admits a smooth complex
   square-root lift $\tau \mapsto z(\tau)$ satisfying $z(\tau)^2 = q(\tau_q^{-1}(\tau))$. -/
def IsCollisionalPeriodicOrbit (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : UnitAddCircle → ℂ) : Prop :=
  Continuous q ∧
    (∀ t : UnitAddCircle, q t ∈ Q₀) ∧
    {t : UnitAddCircle | q t = 0}.Finite ∧
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
      {s : ℝ | q (s : UnitAddCircle) ≠ 0} ∧
    (∀ t : ℝ, q (t : UnitAddCircle) ≠ 0 →
      deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
        (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
          deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
        q (t : UnitAddCircle) / (‖q (t : UnitAddCircle)‖ : ℂ) ^ 3 +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) = 0) ∧
    (∀ t₀ : ℝ, q (t₀ : UnitAddCircle) = 0 →
      Tendsto (fun t : ℝ ↦ ‖q (t : UnitAddCircle)‖ *
        (‖deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t‖ ^ 2 / 2)) (𝓝[≠] t₀) (𝓝 1)) ∧
    IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1 ∧
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧
      ∀ τ : ℝ, (z τ) ^ 2 =
        q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle)

/-- Defining formula for `IsCollisionalPeriodicOrbit`. -/
theorem isCollisionalPeriodicOrbit_def (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : UnitAddCircle → ℂ) :
    IsCollisionalPeriodicOrbit Q₀ B E q =
      (Continuous q ∧
        (∀ t : UnitAddCircle, q t ∈ Q₀) ∧
        {t : UnitAddCircle | q t = 0}.Finite ∧
        ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
          {s : ℝ | q (s : UnitAddCircle) ≠ 0} ∧
        (∀ t : ℝ, q (t : UnitAddCircle) ≠ 0 →
          deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
            (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
              deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
            q (t : UnitAddCircle) / (‖q (t : UnitAddCircle)‖ : ℂ) ^ 3 +
            complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) = 0) ∧
        (∀ t₀ : ℝ, q (t₀ : UnitAddCircle) = 0 →
          Tendsto (fun t : ℝ ↦ ‖q (t : UnitAddCircle)‖ *
            (‖deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t‖ ^ 2 / 2)) (𝓝[≠] t₀) (𝓝 1)) ∧
        IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1 ∧
        ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧
          ∀ τ : ℝ, (z τ) ^ 2 =
            q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle)) :=
  rfl

private lemma countable_zeros_of_norm_add_one {z : ℝ → ℂ} (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    {σ : ℝ | z σ = 0}.Countable := by
  have hshift : ∀ s : ℝ, ∀ k : ℤ, ‖z (s + k)‖ = ‖z s‖ := fun s k ↦ by
    have h := (Periodic.int_mul (f := fun u ↦ ‖z u‖) (c := 1) hper k) s
    rwa [mul_one] at h
  refine (countable_iUnion fun k : ℤ ↦
    (hfin.image fun u : ℝ ↦ u + (k : ℝ)).countable).mono fun σ hσ ↦ ?_
  refine mem_iUnion.mpr ⟨⌊σ⌋, σ - ⌊σ⌋,
    ⟨⟨sub_nonneg.mpr (Int.floor_le σ), by linarith [Int.lt_floor_add_one σ]⟩, ?_⟩,
    sub_add_cancel _ _⟩
  have hnorm := hshift (σ - ⌊σ⌋) ⌊σ⌋
  rw [sub_add_cancel] at hnorm
  exact norm_eq_zero.mp (hnorm.symm.trans (norm_eq_zero.mpr hσ))

private lemma integral_inv_norm_blownUpCurve_reparamLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (τ : ℝ) :
    (∫ s in (0 : ℝ)..(reparamLift z τ), (‖blownUpCurve z s‖)⁻¹) =
      τ * (normSqIntegral z)⁻¹ := by
  let g : ℝ → ℝ := fun s ↦ (‖blownUpCurve z s‖)⁻¹
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := τ) (f := reparamLift z) (g := g)
    (contDiff_reparamLift hz).continuous.continuousOn
    (fun x _ ↦ hasDerivAt_reparamLift hz.continuous x) (fun x _ ↦ div_nonneg (sq_nonneg _) hpos.le)
  rw [reparamLift_zero] at hcov
  have hnull : volume {σ : ℝ | z σ = 0} = 0 :=
    (countable_zeros_of_norm_add_one hper hfin).measure_zero volume
  have hae : (fun σ ↦ (g ∘ reparamLift z) σ * (‖z σ‖ ^ 2 / normSqIntegral z))
      =ᵐ[volume.restrict (uIoc 0 τ)] fun _ ↦ (normSqIntegral z)⁻¹ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with σ hne _
    change (‖blownUpCurve z (reparamLift z σ)‖)⁻¹ * (‖z σ‖ ^ 2 / normSqIntegral z) =
      (normSqIntegral z)⁻¹
    rw [blownUpCurve_apply, reparamInvLift_reparamLift hz hper hpos hfin σ, norm_pow]
    have hz_norm_ne : ‖z σ‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hpos.ne', hz_norm_ne]
  rw [← hcov, intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]

/-- Recovery of `reparamInvLift z` as the forward inverse-norm reparametrization
`invNormReparamLift (blownUpCurve z)` in the isolated-zeros regime. -/
theorem invNormReparamLift_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    invNormReparamLift (blownUpCurve z) = reparamInvLift z := by
  ext t
  conv_lhs => rw [invNormReparamLift_def, ← reparamLift_reparamInvLift hz hper hpos hfin t]
  rw [integral_inv_norm_blownUpCurve_reparamLift hz hper hpos hfin (reparamInvLift z t),
    (integral_inv_norm_blownUpCurve hz hper hpos hfin).2,
    mul_div_cancel_right₀ _ (inv_ne_zero hpos.ne')]

/-- Recovery of `reparamLift z` as `invNormReparamInvLift (blownUpCurve z)` in the isolated-zeros
regime. -/
theorem invNormReparamInvLift_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    invNormReparamInvLift (blownUpCurve z) = reparamLift z := by
  have heq := invNormReparamLift_blownUpCurve hz hper hpos hfin
  have hmono : StrictMono (invNormReparamLift (blownUpCurve z)) :=
    heq ▸ strictMono_reparamInvLift hz hper hpos hfin
  have hsurj : Surjective (invNormReparamLift (blownUpCurve z)) := fun τ ↦
    ⟨reparamLift z τ, heq ▸ reparamInvLift_reparamLift hz hper hpos hfin τ⟩
  have hinv : invNormReparamInvLift (blownUpCurve z) =
      ⇑(StrictMono.orderIsoOfSurjective (invNormReparamLift (blownUpCurve z)) hmono hsurj).symm :=
    by
      rw [invNormReparamInvLift_def]
      split_ifs with h
      · rfl
      · exact (h ⟨hmono, hsurj⟩).elim
  ext τ
  have hval : invNormReparamLift (blownUpCurve z) (reparamLift z τ) = τ :=
    heq ▸ reparamInvLift_reparamLift hz hper hpos hfin τ
  conv_lhs => rw [hinv, ← hval]
  exact StrictMono.orderIsoOfSurjective_symm_apply_self _ hmono hsurj (reparamLift z τ)

private lemma exists_nhds_eq_zero_singleton_curve {z : ℝ → ℂ} {τ₀ : ℝ}
    (hz0 : z τ₀ = 0) (hdz0 : HasDerivAt z (deriv z τ₀) τ₀) (hne : deriv z τ₀ ≠ 0) :
    ∃ U ∈ 𝓝 τ₀, ∀ τ ∈ U, z τ = 0 → τ = τ₀ := by
  have htend : Tendsto (slope z τ₀) (𝓝[≠] τ₀) (𝓝 (deriv z τ₀)) := hdz0.tendsto_slope
  have hmem : {w : ℂ | w ≠ 0} ∈ 𝓝 (deriv z τ₀) := isOpen_ne.mem_nhds hne
  have hev : ∀ᶠ τ in 𝓝[≠] τ₀, slope z τ₀ τ ≠ 0 := htend hmem
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨U, hU_mem, hU⟩ := hev.exists_mem
  refine ⟨U, hU_mem, fun τ hτU hzτ ↦ ?_⟩
  by_contra hne_τ
  have hslope0 : slope z τ₀ τ = 0 := by
    rw [slope_def_module, hzτ, hz0, sub_zero, smul_zero]
  exact (hU τ hτU hne_τ) hslope0

private lemma contDiffOn_blownUpCurve_ne_zero {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    ContDiffOn ℝ ∞ (blownUpCurve z) {t : ℝ | blownUpCurve z t ≠ 0} := by
  intro t ht
  have hne : z (reparamInvLift z t) ≠ 0 := fun h0 ↦
    ht (by rw [blownUpCurve_apply, h0, zero_pow two_ne_zero])
  exact (contDiffAt_blownUpCurve hz hper hpos hfin hne).contDiffWithinAt

private lemma contDiffOn_coe_lift_of_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    {q : UnitAddCircle → ℂ} (hq : ∀ t : ℝ, q (t : UnitAddCircle) = blownUpCurve z t) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
      {s : ℝ | q (s : UnitAddCircle) ≠ 0} := by
  have heq : (fun s : ℝ ↦ q (s : UnitAddCircle)) = blownUpCurve z := funext hq
  have hset : {s : ℝ | q (s : UnitAddCircle) ≠ 0} = {t : ℝ | blownUpCurve z t ≠ 0} := by
    ext s; simp only [Set.mem_ofPred_eq, hq s]
  rw [heq, hset]
  exact contDiffOn_blownUpCurve_ne_zero hz hper hpos hfin

private lemma tendsto_collision_asymptotic_of_norm_vel {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hnorm_vel : ∀ τ₀ : ℝ, z τ₀ = 0 → 2 * normSqIntegral z ^ 2 * ‖deriv z τ₀‖ ^ 2 = 1)
    {q : UnitAddCircle → ℂ} (hq : ∀ t : ℝ, q (t : UnitAddCircle) = blownUpCurve z t)
    {t₀ : ℝ} (hqt₀ : q (t₀ : UnitAddCircle) = 0) :
    Tendsto (fun t : ℝ ↦ ‖q (t : UnitAddCircle)‖ *
      (‖deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t‖ ^ 2 / 2)) (𝓝[≠] t₀) (𝓝 1) := by
  set τ₀ := reparamInvLift z t₀
  have hq_eq : (fun s : ℝ ↦ q (s : UnitAddCircle)) = blownUpCurve z := funext hq
  have hzτ₀ : z τ₀ = 0 := by
    have h0 : blownUpCurve z t₀ = 0 := by rw [← hq t₀, hqt₀]
    rw [blownUpCurve_apply, sq_eq_zero_iff] at h0
    exact h0
  have hval := hnorm_vel τ₀ hzτ₀
  have hdz_ne : deriv z τ₀ ≠ 0 := by
    intro hd0
    rw [hd0, norm_zero] at hval
    norm_num at hval
  have hcont_inv : Continuous (reparamInvLift z) := continuous_reparamInvLift hz hper hpos hfin
  have htend_inv : Tendsto (reparamInvLift z) (𝓝[≠] t₀) (𝓝 τ₀) :=
    hcont_inv.continuousAt.continuousWithinAt.tendsto
  have hcd_dz : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have htend_dz : Tendsto (fun t ↦ deriv z (reparamInvLift z t)) (𝓝[≠] t₀) (𝓝 (deriv z τ₀)) :=
    (hcd_dz.continuous.continuousAt.tendsto).comp htend_inv
  have htend_norm_sq : Tendsto (fun t ↦ 2 * normSqIntegral z ^ 2 *
      ‖deriv z (reparamInvLift z t)‖ ^ 2) (𝓝[≠] t₀)
      (𝓝 (2 * normSqIntegral z ^ 2 * ‖deriv z τ₀‖ ^ 2)) :=
    (tendsto_const_nhds.mul (htend_dz.norm.pow 2))
  rw [hval] at htend_norm_sq
  have hev_ne : ∀ᶠ t in 𝓝[≠] t₀, z (reparamInvLift z t) ≠ 0 := by
    have hdz_at : HasDerivAt z (deriv z τ₀) τ₀ := (hz.differentiable (by simp) τ₀).hasDerivAt
    obtain ⟨U, hU_mem, hU⟩ := exists_nhds_eq_zero_singleton_curve hzτ₀ hdz_at hdz_ne
    have hinv_mem : ∀ᶠ t in 𝓝[≠] t₀, reparamInvLift z t ∈ U := htend_inv hU_mem
    have hne_t : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := eventually_mem_nhdsWithin
    have hstrict_inv : StrictMono (reparamInvLift z) :=
      strictMono_reparamInvLift hz hper hpos hfin
    refine (hinv_mem.and hne_t).mono fun t ⟨htU, ht_ne⟩ hz0 ↦ ?_
    exact ht_ne (hstrict_inv.injective (hU _ htU hz0))
  have hev_eq :
      (fun t : ℝ ↦ 2 * normSqIntegral z ^ 2 * ‖deriv z (reparamInvLift z t)‖ ^ 2) =ᶠ[𝓝[≠] t₀]
      (fun t : ℝ ↦ ‖q (t : UnitAddCircle)‖ *
        (‖deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t‖ ^ 2 / 2)) := by
    refine hev_ne.mono fun t hne ↦ ?_
    dsimp only
    rw [hq_eq, hq t, deriv_blownUpCurve hz hper hpos hfin hne, blownUpCurve_apply]
    have hnorm_q : ‖z (reparamInvLift z t) ^ 2‖ = ‖z (reparamInvLift z t)‖ ^ 2 := by
      rw [norm_pow]
    have hnorm_conj : ‖starRingEnd ℂ (z (reparamInvLift z t))‖ = ‖z (reparamInvLift z t)‖ :=
      Complex.norm_conj _
    have hnorm_dz :
        ‖2 * (normSqIntegral z : ℂ) * deriv z (reparamInvLift z t) /
            starRingEnd ℂ (z (reparamInvLift z t))‖ =
          2 * normSqIntegral z * ‖deriv z (reparamInvLift z t)‖ / ‖z (reparamInvLift z t)‖ := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, hnorm_conj]
    rw [hnorm_q, hnorm_dz]
    have hnorm_ne : ‖z (reparamInvLift z t)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hnorm_ne]
  exact htend_norm_sq.congr' hev_eq

private lemma hasDerivAt_norm_real_curve {f : ℝ → ℂ} {t : ℝ} (hf : HasDerivAt f (deriv f t) t)
    (hne : f t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖f s‖) ((f t * conj (deriv f t)).re / ‖f t‖) t := by
  have hsq_pos : 0 < ‖f t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h := (hasDerivAt_norm_sq_complex_curve hf).sqrt hsq_pos.ne'
  have heq : (fun s : ℝ ↦ √(‖f s‖ ^ 2)) = fun s : ℝ ↦ ‖f s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg (f t))] at h
  refine h.congr_deriv ?_
  have hnorm_ne : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp [hnorm_ne]

private lemma re_mul_conj_lorentz_zero (b : ℝ) (v : ℂ) :
    (v * conj ((b : ℂ) * Complex.I * v)).re = 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma hasDerivAt_energyDelayTerm_curve {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : ℝ → ℂ} (hq_mem : ∀ s, q s ∈ Q₀) {t : ℝ}
    (hq_at : ContDiffAt ℝ ∞ q t) (hcont : Continuous q) :
    HasDerivAt
      (fun s : ℝ ↦
        ‖deriv q s‖ ^ 2 / 2 + E (q s) (s : UnitAddCircle) +
          ∫ u in s..(1 : ℝ), timeDerivElectric E u (q u))
      ((deriv q t *
          conj (deriv (deriv q) t +
            complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t))).re) t := by
  have hdq : HasDerivAt q (deriv q t) t := (hq_at.differentiableAt (by simp)).hasDerivAt
  have hcd_dq : ContDiffAt ℝ ∞ (deriv q) t := hq_at.derivWithin (m := ∞) (by simp)
  have hddq : HasDerivAt (deriv q) (deriv (deriv q) t) t :=
    (hcd_dq.differentiableAt (by simp)).hasDerivAt
  have hkin : HasDerivAt (fun s : ℝ ↦ ‖deriv q s‖ ^ 2 / 2)
      ((deriv q t * conj (deriv (deriv q) t)).re) t :=
    ((hasDerivAt_norm_sq_complex_curve hddq).div_const 2).congr_deriv (by ring)
  have helec := hasDerivAt_E_along hQ₀ hE hdq (hasDerivAt_id t) (hq_mem t)
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have htd_cont : Continuous (fun s : ℝ ↦ timeDerivElectric E s (q s)) := by
    have htd_eq : ∀ s : ℝ, timeDerivElectric E s (q s) =
        fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q s, s) (0, 1) := by
      intro s
      have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q s, s) :=
        (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq_mem s, trivial⟩)).differentiableAt
          (by simp)
      have hinj : HasDerivAt (fun u : ℝ ↦ (q s, u)) (0, 1) s :=
        (hasDerivAt_const s (q s)).prodMk (hasDerivAt_id s)
      rw [timeDerivElectric_def]
      exact (hd_pair.hasFDerivAt.comp_hasDerivAt s hinj).deriv
    rw [funext htd_eq]
    exact (hfd_cd.continuousOn.comp_continuous (hcont.prodMk continuous_id)
      fun s ↦ ⟨hq_mem s, trivial⟩).clm_apply continuous_const
  have hint := hasDerivAt_integral_to_one_curve htd_cont t
  refine ((hkin.add helec).add hint).congr_deriv ?_
  simp only [id_eq]
  rw [map_add, mul_add, add_re, one_mul]
  ring

private lemma circleBeta_mul_norm_sq_of_unreg {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    {q : UnitAddCircle → ℂ} {t : ℝ} (hqt : q (t : UnitAddCircle) ≠ 0)
    (hunreg_t : deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
        (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
          deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) =
      unregularizedDelayRHS E (fun s : ℝ ↦ q (s : UnitAddCircle)) t) :
    let qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
    circleBeta B E q t * (‖qL t‖ ^ 2 : ℂ) =
      (((loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
          (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) -
          (‖deriv qL t‖ ^ 2 / 2 + E (qL t) (t : UnitAddCircle) +
            ∫ u in t..(1 : ℝ), timeDerivElectric E u (qL u)) : ℝ)) : ℂ) := by
  intro qL
  have hnorm_sq : (‖qL t‖ ^ 2 : ℂ) = qL t * starRingEnd ℂ (qL t) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  change deriv (deriv qL) t + (B (qL t) : ℂ) * Complex.I * deriv qL t +
      complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
    unregularizedDelayRHS E qL t at hunreg_t
  rw [circleBeta_def, betaFunc_def, hunreg_t, unregularizedDelayRHS_def, hnorm_sq]
  have hc : starRingEnd ℂ (qL t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hqt
  have hqt' : qL t ≠ 0 := hqt
  have hmul : ∀ X : ℂ,
      (1 / starRingEnd ℂ (qL t) * X) / qL t * (qL t * starRingEnd ℂ (qL t)) = X := by
    intro X; field_simp [hqt', hc]
  rw [hmul _]
  push_cast
  ring

private lemma hasDerivAt_norm_cube_mul_circleBeta_on_Ioo {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : UnitAddCircle → ℂ} (hq_cont : Continuous q) (hq_mem : ∀ s : UnitAddCircle, q s ∈ Q₀)
    (hq_cd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
      {s : ℝ | q (s : UnitAddCircle) ≠ 0})
    (hunreg : ∀ t : ℝ, q (t : UnitAddCircle) ≠ 0 →
      deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
        (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
          deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) =
      unregularizedDelayRHS E (fun s : ℝ ↦ q (s : UnitAddCircle)) t)
    {t : ℝ} (hqt : q (t : UnitAddCircle) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖q (s : UnitAddCircle)‖ ^ 3 * (circleBeta B E q s).re) 0 t := by
  let qL : ℝ → ℂ := fun s : ℝ ↦ q (s : UnitAddCircle)
  have hq_open : IsOpen {s : ℝ | qL s ≠ 0} :=
    isOpen_ne.preimage (hq_cont.comp continuous_quotient_mk')
  have hq_at : ContDiffAt ℝ ∞ qL t := (hq_cd t hqt).contDiffAt (hq_open.mem_nhds hqt)
  have hq_contL : Continuous qL := hq_cont.comp continuous_quotient_mk'
  have hmemL : ∀ s, qL s ∈ Q₀ := fun s ↦ hq_mem (s : UnitAddCircle)
  let C : ℝ :=
    loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
      ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  have hbeta_eq : ∀ s : ℝ, qL s ≠ 0 →
      betaFunc B E qL s * (‖qL s‖ ^ 2 : ℂ) =
        (((C - (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
          ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) : ℝ)) : ℂ) :=
    fun s hqs ↦ circleBeta_mul_norm_sq_of_unreg hqs (hunreg s hqs)
  have hbeta_im : ∀ s : ℝ, qL s ≠ 0 → (betaFunc B E qL s).im = 0 := by
    intro s hqs
    have h := congrArg Complex.im (hbeta_eq s hqs)
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hqs))
  have hbeta_re : ∀ s : ℝ, qL s ≠ 0 →
      (betaFunc B E qL s).re * ‖qL s‖ ^ 2 =
        C - (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
          ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) := by
    intro s hqs
    have h := congrArg Complex.re (hbeta_eq s hqs)
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h
    exact h
  let f : ℝ → ℝ := fun s ↦ (betaFunc B E qL s).re * ‖qL s‖ ^ 2
  have hf_ev : f =ᶠ[𝓝 t] fun s ↦
      C - (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
        ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) := by
    filter_upwards [hq_open.mem_nhds hqt] with s hs
    exact hbeta_re s hs
  have hf_deriv : HasDerivAt f
      (-(betaFunc B E qL t).re * (qL t * conj (deriv qL t)).re) t := by
    refine ((hasDerivAt_const t C).sub
      (hasDerivAt_energyDelayTerm_curve hQ₀ hE hmemL hq_at hq_contL)).congr_of_eventuallyEq
      hf_ev |>.congr_deriv ?_
    have hbi : (betaFunc B E qL t).im = 0 := hbeta_im t hqt
    have hbr : betaFunc B E qL t = ((betaFunc B E qL t).re : ℂ) :=
      Complex.ext rfl (by rw [hbi, Complex.ofReal_im])
    have hbm : deriv (deriv qL) t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
        ((betaFunc B E qL t).re : ℂ) * qL t - (B (qL t) : ℂ) * Complex.I * deriv qL t := by
      have hb := betaFunc_def B E qL t
      rw [hbr, eq_div_iff hqt] at hb
      linear_combination hb.symm
    have hre_in : (deriv qL t * conj (((betaFunc B E qL t).re : ℂ) * qL t)).re =
        (betaFunc B E qL t).re * (qL t * conj (deriv qL t)).re := by
      simp only [map_mul, conj_ofReal, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    rw [hbm, map_sub, mul_sub, sub_re, hre_in, re_mul_conj_lorentz_zero (B (qL t)) (deriv qL t)]
    ring
  have hnorm_d := hasDerivAt_norm_real_curve (hq_at.differentiableAt (by simp)).hasDerivAt hqt
  have hprod := hnorm_d.mul hf_deriv
  have hfn : ((fun s : ℝ ↦ ‖qL s‖) * f) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ‖qL s‖ ^ 3 * (circleBeta B E q s).re := by
    filter_upwards [hq_open.mem_nhds hqt] with s _
    dsimp only [Pi.mul_apply, f, circleBeta]
    ring
  refine (hprod.congr_of_eventuallyEq hfn.symm).congr_deriv ?_
  dsimp only [f]
  have hnorm_ne : ‖qL t‖ ≠ 0 := norm_ne_zero_iff.mpr hqt
  field_simp [hnorm_ne]
  ring

/-- **Arcwise inverse-square ODE and delay identities on open collision intervals**:
for any smooth curve `z` with `0 < normSqIntegral z` solving `SatisfiesDelayEq B E z`, its
blown-up circle curve `q`, and any open collision interval
`Ioo (d.times j.castSucc) (d.times j.succ)` of a decomposition
`d : CollisionIntervalDecomposition q` with `0 < d.count`, there exists a real constant `μ` on that
arc such that `‖q(t)‖ ^ 3 * (circleBeta B E q t).re = μ`, `q` solves the inverse-square ODE with
constant `μ`, and `μ` satisfies both the complex inner-product formula and the real mean-energy
identity. -/
theorem exists_collisionInterval_arcConstant {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdel : SatisfiesDelayEq B E z)
    {q : UnitAddCircle → ℂ} (hq : ∀ t : ℝ, q (t : UnitAddCircle) = blownUpCurve z t)
    (d : CollisionIntervalDecomposition q) (hd : 0 < d.count) (j : Fin d.count) :
    let qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
    ∃ μ : ℝ, ∀ t ∈ Ioo (d.times j.castSucc) (d.times j.succ),
      ‖qL t‖ ^ 3 * (circleBeta B E q t).re = μ ∧
        deriv (deriv qL) t = ((μ : ℂ) * qL t) / (‖qL t‖ : ℂ) ^ 3 -
          (B (qL t) : ℂ) * Complex.I * deriv qL t -
          complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) ∧
        (μ : ℂ) = (‖qL t‖ : ℂ) * starRingEnd ℂ (qL t) *
          (deriv (deriv qL) t + (B (qL t) : ℂ) * Complex.I * deriv qL t +
            complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t)) ∧
        μ = ‖qL t‖ * (loopElectricMean E qL + loopElectricMoment E qL +
          normSqIntegral (deriv qL) / 2 - (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) -
          (∫ u in t..(1 : ℝ), timeDerivElectric E u (qL u)) -
          E (qL t) (t : UnitAddCircle)) - ‖qL t‖ * (‖deriv qL t‖ ^ 2 / 2) := by
  intro qL
  have hfin_Icc : (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite :=
    finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz hpos hm hdel
  have hq_lift : qL = blownUpCurve z := funext hq
  have hq_cont : Continuous q := by
    rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
    exact (show q ∘ ((↑) : ℝ → UnitAddCircle) = blownUpCurve z from hq_lift) ▸
      continuous_blownUpCurve hz hper hpos hfin_Icc
  have hq_mem : ∀ s : UnitAddCircle, q s ∈ Q₀ := by
    intro s; obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [hq u, blownUpCurve_apply]; exact hm _
  have hq_cd : ContDiffOn ℝ ∞ qL {s : ℝ | qL s ≠ 0} :=
    contDiffOn_coe_lift_of_blownUpCurve hz hper hpos hfin_Icc hq
  have hq_unreg : ∀ s : ℝ, qL s ≠ 0 →
      deriv (deriv qL) s + (B (qL s) : ℂ) * Complex.I * deriv qL s +
        complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s) =
      unregularizedDelayRHS E qL s := by
    intro s hqs
    have hne : z (reparamInvLift z s) ≠ 0 := fun h0 ↦
      hqs (show q (s : UnitAddCircle) = 0 by
        rw [hq s, blownUpCurve_apply, h0, zero_pow two_ne_zero])
    have hraw := blownUpCurve_unregularizedDelayEq_at hQ₀ hE hz hper hpos hfin_Icc hm hdel hne
    rwa [← hq_lift] at hraw
  let a := d.times j.castSucc
  let b := d.times j.succ
  have hab : a < b := d.strictMono (Fin.castSucc_lt_succ (n := d.count) (i := j))
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hne_Ioo : ∀ s ∈ Ioo a b, qL s ≠ 0 := fun s hs ↦
    collisionIntervalDecomposition_open_interval_ne_zero d hd j hs
  let μ : ℝ := ‖qL t₀‖ ^ 3 * (circleBeta B E q t₀).re
  have h_deriv_zero : ∀ u ∈ Ioo a b,
      HasDerivAt (fun x : ℝ ↦ ‖qL x‖ ^ 3 * (circleBeta B E q x).re) 0 u := fun u hu ↦
    hasDerivAt_norm_cube_mul_circleBeta_on_Ioo hQ₀ hE hq_cont hq_mem hq_cd hq_unreg
      (hne_Ioo u hu)
  have hconst_μ : ∀ s ∈ Ioo a b, ‖qL s‖ ^ 3 * (circleBeta B E q s).re = μ := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (h_deriv_zero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (h_deriv_zero u hu).deriv) hs ht₀
  refine ⟨μ, fun t ht ↦ ?_⟩
  have hqt : qL t ≠ 0 := hne_Ioo t ht
  have hnorm_ne : ‖qL t‖ ≠ 0 := norm_ne_zero_iff.mpr hqt
  have hnorm_c_ne : (‖qL t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
  have hμt : ‖qL t‖ ^ 3 * (circleBeta B E q t).re = μ := hconst_μ t ht
  have hbeta_mul := circleBeta_mul_norm_sq_of_unreg hqt (hq_unreg t hqt)
  have him_t : (circleBeta B E q t).im = 0 := by
    have h := congrArg Complex.im hbeta_mul
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hnorm_ne)
  have hbeta_t : circleBeta B E q t = ((μ / ‖qL t‖ ^ 3 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, ← hμt]; field_simp [hnorm_ne]
    · rw [him_t, Complex.ofReal_im]
  have hlhs_eq : deriv (deriv qL) t + (B (qL t) : ℂ) * Complex.I * deriv qL t +
      complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
      ((μ : ℂ) * qL t) / (‖qL t‖ : ℂ) ^ 3 := by
    have hb := (circleBeta_def B E q t).trans (betaFunc_def B E qL t)
    rw [hbeta_t, eq_div_iff hqt] at hb
    rw [← hb]; push_cast; ring
  have hode_t : deriv (deriv qL) t = ((μ : ℂ) * qL t) / (‖qL t‖ : ℂ) ^ 3 -
      (B (qL t) : ℂ) * Complex.I * deriv qL t -
      complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) := by
    linear_combination hlhs_eq
  have hμ_cplx : (μ : ℂ) = (‖qL t‖ : ℂ) * starRingEnd ℂ (qL t) *
      (deriv (deriv qL) t + (B (qL t) : ℂ) * Complex.I * deriv qL t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t)) := by
    have hconj_mul : starRingEnd ℂ (qL t) * qL t = (‖qL t‖ : ℂ) ^ 2 := Complex.conj_mul' (qL t)
    rw [hlhs_eq]
    calc (μ : ℂ)
      _ = ((μ : ℂ) * (‖qL t‖ : ℂ) * (‖qL t‖ : ℂ) ^ 2) / (‖qL t‖ : ℂ) ^ 3 := by
          field_simp [hnorm_c_ne]
      _ = ((μ : ℂ) * (‖qL t‖ : ℂ) * (starRingEnd ℂ (qL t) * qL t)) / (‖qL t‖ : ℂ) ^ 3 := by
          rw [hconj_mul]
      _ = (‖qL t‖ : ℂ) * starRingEnd ℂ (qL t) * (((μ : ℂ) * qL t) / (‖qL t‖ : ℂ) ^ 3) := by
          ring
  have hμ_real : μ = ‖qL t‖ * (loopElectricMean E qL + loopElectricMoment E qL +
      normSqIntegral (deriv qL) / 2 - (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) -
      (∫ u in t..(1 : ℝ), timeDerivElectric E u (qL u)) -
      E (qL t) (t : UnitAddCircle)) - ‖qL t‖ * (‖deriv qL t‖ ^ 2 / 2) := by
    have hre := congrArg Complex.re hbeta_mul
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    have hmul_eq : μ = ‖qL t‖ * ((circleBeta B E q t).re * ‖qL t‖ ^ 2) := by
      rw [← hμt]; ring
    rw [hmul_eq, hre]; ring
  exact ⟨hμt, hode_t, hμ_cplx, hμ_real⟩

/-- **Endpoint collision-velocity identity and $\mu_j = -1$ on open collision intervals**:
for each open collision interval `Ioo (d.times j.castSucc) (d.times j.succ)`, the lifted endpoints
`τ_minus = reparamInvLift z (d.times j.castSucc)` and
`τ_plus = reparamInvLift z (d.times j.succ)` are zeros of `z`, and for every `t` in that open
interval the arc constant `μ = ‖q(t)‖ ^ 3 * (circleBeta B E q t).re` satisfies
`μ = -2 * normSqIntegral z ^ 2 * ‖deriv z τ_plus‖ ^ 2 =
-2 * normSqIntegral z ^ 2 * ‖deriv z τ_minus‖ ^ 2 = -1`. -/
theorem collisionInterval_arcConstant_eq_neg_one {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdel : SatisfiesDelayEq B E z)
    {q : UnitAddCircle → ℂ} (hq : ∀ t : ℝ, q (t : UnitAddCircle) = blownUpCurve z t)
    (d : CollisionIntervalDecomposition q) (hd : 0 < d.count) (j : Fin d.count)
    {t : ℝ} (ht : t ∈ Ioo (d.times j.castSucc) (d.times j.succ)) :
    let qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
    let τ_minus : ℝ := reparamInvLift z (d.times j.castSucc)
    let τ_plus : ℝ := reparamInvLift z (d.times j.succ)
    let μ : ℝ := ‖qL t‖ ^ 3 * (circleBeta B E q t).re
    z τ_minus = 0 ∧
      z τ_plus = 0 ∧
      μ = -2 * normSqIntegral z ^ 2 * ‖deriv z τ_plus‖ ^ 2 ∧
      μ = -2 * normSqIntegral z ^ 2 * ‖deriv z τ_minus‖ ^ 2 ∧
      μ = -1 := by
  intro qL τ_minus τ_plus μ
  have hfin_Icc : (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite :=
    finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz hpos hm hdel
  have hqL_cont : Continuous qL := by
    change Continuous (fun s : ℝ ↦ q (s : UnitAddCircle))
    rw [funext hq]
    exact continuous_blownUpCurve hz hper hpos hfin_Icc
  have hq_mem : ∀ s : ℝ, qL s ∈ Q₀ := fun s ↦ by
    change q (s : UnitAddCircle) ∈ Q₀
    rw [hq s, blownUpCurve_apply]; exact hm _
  let a := d.times j.castSucc
  let b := d.times j.succ
  have hab : a < b := d.strictMono (Fin.castSucc_lt_succ (n := d.count) (i := j))
  have ha_zero : q (a : UnitAddCircle) = 0 := d.node_mem hd j.castSucc
  have hb_zero : q (b : UnitAddCircle) = 0 := d.node_mem hd j.succ
  have hz_minus : z τ_minus = 0 := by
    have h0 : blownUpCurve z a = 0 := by rw [← hq a, ha_zero]
    rwa [blownUpCurve_apply, sq_eq_zero_iff] at h0
  have hz_plus : z τ_plus = 0 := by
    have h0 : blownUpCurve z b = 0 := by rw [← hq b, hb_zero]
    rwa [blownUpCurve_apply, sq_eq_zero_iff] at h0
  obtain ⟨μ₀, hμ₀⟩ := exists_collisionInterval_arcConstant hQ₀ hB hE hz hper hpos hm hdel
    hq d hd j
  have hμ_eq : μ = μ₀ := (hμ₀ t ht).1
  have h_lim1 : Tendsto (fun s : ℝ ↦ ‖qL s‖ * (‖deriv qL s‖ ^ 2 / 2)) (𝓝[>] a) (𝓝 1) :=
    (tendsto_collision_asymptotic_of_norm_vel hz hper hpos hfin_Icc
      (fun τ₀ hz0 ↦ two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero
        hQ₀ hE hz hpos hm hdel hz0) hq ha_zero).mono_left
      (nhdsWithin_mono a fun _ hx ↦ ne_of_gt hx)
  let C : ℝ :=
    loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
      ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hE_cont : Continuous (fun s : ℝ ↦ E (qL s) (s : UnitAddCircle)) :=
    hElift.continuousOn.comp_continuous (hqL_cont.prodMk continuous_id)
      fun s ↦ ⟨hq_mem s, trivial⟩
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have htd_cont : Continuous (fun s : ℝ ↦ timeDerivElectric E s (qL s)) := by
    have htd_eq : ∀ s : ℝ, timeDerivElectric E s (qL s) =
        fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (qL s, s) (0, 1) := fun s ↦ by
      have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (qL s, s) :=
        (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds
          ⟨hq_mem s, trivial⟩)).differentiableAt (by simp)
      have hinj : HasDerivAt (fun u : ℝ ↦ (qL s, u)) (0, 1) s :=
        (hasDerivAt_const s (qL s)).prodMk (hasDerivAt_id s)
      rw [timeDerivElectric_def]
      exact (hd_pair.hasFDerivAt.comp_hasDerivAt s hinj).deriv
    rw [funext htd_eq]
    exact (hfd_cd.continuousOn.comp_continuous (hqL_cont.prodMk continuous_id)
      fun s ↦ ⟨hq_mem s, trivial⟩).clm_apply continuous_const
  have hint_cont : Continuous (fun s : ℝ ↦ ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) :=
    Differentiable.continuous fun s ↦
      (hasDerivAt_integral_to_one_curve htd_cont s).differentiableAt
  have hrem_cont : Continuous (fun s : ℝ ↦
      C - (∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) - E (qL s) (s : UnitAddCircle)) :=
    (continuous_const.sub hint_cont).sub hE_cont
  have hnorm_tend : Tendsto (fun s : ℝ ↦ ‖qL s‖) (𝓝[>] a) (𝓝 0) := by
    have h0 : ‖qL a‖ = 0 := by simp [qL, ha_zero]
    rw [← h0]
    exact hqL_cont.norm.continuousAt.continuousWithinAt.tendsto
  have hprod_zero : Tendsto (fun s : ℝ ↦ ‖qL s‖ *
      (C - (∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) - E (qL s) (s : UnitAddCircle)))
      (𝓝[>] a) (𝓝 0) := by
    simpa using hnorm_tend.mul hrem_cont.continuousAt.continuousWithinAt.tendsto
  have hdiff_tend : Tendsto (fun s : ℝ ↦
      ‖qL s‖ * (C - (∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) -
        E (qL s) (s : UnitAddCircle)) - ‖qL s‖ * (‖deriv qL s‖ ^ 2 / 2)) (𝓝[>] a) (𝓝 (-1)) := by
    simpa using hprod_zero.sub h_lim1
  have hconst_tend : Tendsto (fun s : ℝ ↦
      ‖qL s‖ * (C - (∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) -
        E (qL s) (s : UnitAddCircle)) - ‖qL s‖ * (‖deriv qL s‖ ^ 2 / 2)) (𝓝[>] a) (𝓝 μ₀) := by
    refine (tendsto_const_nhds (x := μ₀)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs
    exact (hμ₀ s hs).2.2.2
  have hμ_neg1 : μ = -1 := hμ_eq.trans (tendsto_nhds_unique hconst_tend hdiff_tend)
  have hvel_plus :=
    two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero hQ₀ hE hz hpos hm hdel hz_plus
  have hvel_minus :=
    two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero hQ₀ hE hz hpos hm hdel hz_minus
  exact ⟨hz_minus, hz_plus, by linarith, by linarith, hμ_neg1⟩

private lemma isCollisionalPeriodicOrbit_of_blownUpCurve {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdel : SatisfiesDelayEq B E z)
    {q : UnitAddCircle → ℂ} (hq : ∀ t : ℝ, q (t : UnitAddCircle) = blownUpCurve z t)
    (hq_cont : Continuous q) (hq_fin : {t : UnitAddCircle | q t = 0}.Finite) :
    IsCollisionalPeriodicOrbit Q₀ B E q := by
  have hfin_Icc : (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite :=
    finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz hpos hm hdel
  have hq_mem : ∀ t : UnitAddCircle, q t ∈ Q₀ := by
    intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [hq s, blownUpCurve_apply]
    exact hm _
  have hq_cd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
      {s : ℝ | q (s : UnitAddCircle) ≠ 0} :=
    contDiffOn_coe_lift_of_blownUpCurve hz hper hpos hfin_Icc hq
  have hq_lift : (fun s : ℝ ↦ q (s : UnitAddCircle)) = blownUpCurve z := funext hq
  have hq_unreg : ∀ t : ℝ, q (t : UnitAddCircle) ≠ 0 →
      deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
        (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
          deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) =
      unregularizedDelayRHS E (fun s : ℝ ↦ q (s : UnitAddCircle)) t := by
    intro t hqt
    have hne : z (reparamInvLift z t) ≠ 0 := by
      intro h0
      apply hqt
      rw [hq t, blownUpCurve_apply, h0, zero_pow two_ne_zero]
    have hraw := blownUpCurve_unregularizedDelayEq_at hQ₀ hE hz hper hpos hfin_Icc hm hdel hne
    rwa [← hq_lift] at hraw
  have h_asymp : ∀ t₀ : ℝ, q (t₀ : UnitAddCircle) = 0 →
      Tendsto (fun t : ℝ ↦ ‖q (t : UnitAddCircle)‖ *
        (‖deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t‖ ^ 2 / 2)) (𝓝[≠] t₀) (𝓝 1) :=
    fun t₀ hqt₀ ↦ tendsto_collision_asymptotic_of_norm_vel hz hper hpos hfin_Icc
      (fun τ₀ hz0 ↦ two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero
        hQ₀ hE hz hpos hm hdel hz0) hq hqt₀
  have hq_ode : ∀ t : ℝ, q (t : UnitAddCircle) ≠ 0 →
      deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
        (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
          deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
        q (t : UnitAddCircle) / (‖q (t : UnitAddCircle)‖ : ℂ) ^ 3 +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) = 0 := by
    obtain ⟨d⟩ := exists_collisionIntervalDecomposition_of_finite hq_fin
    by_cases hd0 : d.count = 0
    · have hq_ne_all : ∀ s : UnitAddCircle, q s ≠ 0 := by
        intro s hs
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
        have hmem := (d.mem_iff_zero t).mp hs
        omega
      let q_free : FreeLoop (puncturedDomain Q₀) := FreeLoop.ofPeriodic (blownUpCurve z)
        (by
          rw [contDiff_iff_contDiffAt]
          intro t
          have hqt : q (t : UnitAddCircle) ≠ 0 := hq_ne_all (t : UnitAddCircle)
          have hcd_q : ContDiffAt ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle)) t :=
            (hq_cd t hqt).contDiffAt
              ((isOpen_ne.preimage (hq_cont.comp continuous_quotient_mk')).mem_nhds hqt)
          rwa [hq_lift] at hcd_q)
        (fun s ↦ by rw [← hq (s + 1), ← hq s, AddCircle.coe_add_period])
        (fun s ↦ ⟨by rw [← hq s]; exact hq_mem (s : UnitAddCircle),
          by rw [← hq s]; exact hq_ne_all (s : UnitAddCircle)⟩)
      have hpeq : q_free.periodicLift = fun s : ℝ ↦ q (s : UnitAddCircle) := by
        ext s
        have h1 : q_free.periodicLift = blownUpCurve z := FreeLoop.periodicLift_ofPeriodic _ _ _ _
        rw [h1, hq s]
      have hdel_q : SatisfiesUnregularizedDelayEq B E q_free.periodicLift := by
        rw [satisfiesUnregularizedDelayEq_def, hpeq]
        intro t
        exact hq_unreg t (hq_ne_all _)
      have hsz := isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq hQ₀ hE hdel_q
      have hcoul := (isStarkZeemanPeriodicOrbit_iff_coulomb hQ₀ B hE q_free).mp hsz
      intro t _
      have ht_coul := hcoul (t : UnitAddCircle)
      rw [loopSecondDeriv_coe, loopDeriv_coe, hpeq] at ht_coul
      have hqt_eq : q_free.toFun (t : UnitAddCircle) = q (t : UnitAddCircle) := by
        rw [← FreeLoop.periodicLift_apply, hpeq]
      rw [hqt_eq] at ht_coul
      linear_combination ht_coul
    · have hd_pos : 0 < d.count := Nat.pos_of_ne_zero hd0
      have h_interval : ∀ j : Fin d.count, ∀ t ∈ Ioo (d.times j.castSucc) (d.times j.succ),
          deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
            (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
              deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
            q (t : UnitAddCircle) / (‖q (t : UnitAddCircle)‖ : ℂ) ^ 3 +
            complexGrad (electricPotentialAt E (t : UnitAddCircle))
              (q (t : UnitAddCircle)) = 0 := by
        intro j t ht
        obtain ⟨μ, hμ⟩ := exists_collisionInterval_arcConstant hQ₀ hB hE hz hper hpos hm hdel
          hq d hd_pos j
        obtain ⟨hμ_eq, hode_t, _, _⟩ := hμ t ht
        have hneg1 := (collisionInterval_arcConstant_eq_neg_one hQ₀ hB hE hz hper hpos hm hdel
          hq d hd_pos j ht).2.2.2.2
        have hμ_val : μ = -1 := hμ_eq.symm.trans hneg1
        rw [hμ_val, Complex.ofReal_neg, Complex.ofReal_one] at hode_t
        linear_combination hode_t
      intro t hqt
      let m : ℤ := ⌊t - d.times 0⌋
      let s : ℝ := t - m
      have hs_ge : d.times 0 ≤ s := by
        dsimp [s, m]; linarith [Int.floor_le (t - d.times 0)]
      have hs_lt : s < d.times 0 + 1 := by
        dsimp [s, m]; linarith [Int.lt_floor_add_one (t - d.times 0)]
      have hs_coe : (s : UnitAddCircle) = (t : UnitAddCircle) := by
        have hdif : t = s + ((m : ℤ) • (1 : ℝ)) := by dsimp [s]; rw [zsmul_eq_mul, mul_one]; ring
        conv_rhs => rw [hdif]
        rw [QuotientAddGroup.mk_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
          add_zero]
      have hs_ne0 : s ≠ d.times 0 := by
        intro h0
        apply hqt
        rw [← hs_coe, h0]
        exact d.node_mem hd_pos 0
      have hs_gt : d.times 0 < s := lt_of_le_of_ne hs_ge (Ne.symm hs_ne0)
      have hs_lt_last : s < d.times ⟨d.count, Nat.lt_succ_self d.count⟩ := by
        rwa [d.period_closure hd_pos]
      have hex_j : ∃ j : Fin d.count, s ∈ Ioo (d.times j.castSucc) (d.times j.succ) := by
        let S : Finset (Fin d.count) :=
          Finset.univ.filter fun i : Fin d.count ↦ d.times i.castSucc ≤ s
        have h0_mem : (⟨0, hd_pos⟩ : Fin d.count) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs_gt.le
        have hS_ne : S.Nonempty := ⟨⟨0, hd_pos⟩, h0_mem⟩
        let j : Fin d.count := S.max' hS_ne
        have hj_le : d.times j.castSucc ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hj_ne : s ≠ d.times j.castSucc := by
          intro h0
          apply hqt
          rw [← hs_coe, h0]
          exact d.node_mem hd_pos j.castSucc
        have hj_lt1 : d.times j.castSucc < s := lt_of_le_of_ne hj_le (Ne.symm hj_ne)
        have hj_lt2 : s < d.times j.succ := by
          by_cases hlast : j.1 + 1 = d.count
          · have hsucc_eq : j.succ = ⟨d.count, Nat.lt_succ_self d.count⟩ := by
              ext; exact hlast
            rwa [hsucc_eq]
          · have hj1_lt : j.1 + 1 < d.count := by omega
            let j1 : Fin d.count := ⟨j.1 + 1, hj1_lt⟩
            by_contra hge
            push Not at hge
            have hj1_mem : j1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hge
            have hle := Finset.le_max' S j1 hj1_mem
            have hlt : j < j1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)
            exact absurd hle (not_le_of_gt hlt)
        exact ⟨j, hj_lt1, hj_lt2⟩
      obtain ⟨j, hj⟩ := hex_j
      have hj_ode := h_interval j s hj
      have hshift_fn : (fun u : ℝ ↦ q ((u + (m : ℝ) : ℝ) : UnitAddCircle)) =
          fun u : ℝ ↦ q (u : UnitAddCircle) := by
        ext u
        rw [show u + (m : ℝ) = u + ((m : ℤ) • (1 : ℝ)) by rw [zsmul_eq_mul, mul_one],
          QuotientAddGroup.mk_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
      have hd1_shift : deriv (fun u : ℝ ↦ q (u : UnitAddCircle)) t =
          deriv (fun u : ℝ ↦ q (u : UnitAddCircle)) s := by
        have hcomp := deriv_comp_add_const (fun u : ℝ ↦ q (u : UnitAddCircle)) (m : ℝ) s
        rw [hshift_fn] at hcomp
        have hts : s + (m : ℝ) = t := by dsimp [s]; ring
        rw [hts] at hcomp
        exact hcomp.symm
      have hd2_shift : deriv (deriv (fun u : ℝ ↦ q (u : UnitAddCircle))) t =
          deriv (deriv (fun u : ℝ ↦ q (u : UnitAddCircle))) s := by
        have hd_per : (fun u : ℝ ↦ deriv (fun v : ℝ ↦ q (v : UnitAddCircle)) (u + (m : ℝ))) =
            deriv (fun u : ℝ ↦ q (u : UnitAddCircle)) := by
          ext u
          have hc := deriv_comp_add_const (fun v : ℝ ↦ q (v : UnitAddCircle)) (m : ℝ) u
          rw [hshift_fn] at hc
          exact hc.symm
        have hcomp2 := deriv_comp_add_const (deriv (fun u : ℝ ↦ q (u : UnitAddCircle))) (m : ℝ) s
        rw [hd_per] at hcomp2
        have hts : s + (m : ℝ) = t := by dsimp [s]; ring
        rw [hts] at hcomp2
        exact hcomp2.symm
      rwa [hd2_shift, hd1_shift, ← hs_coe]
  have h_inv_i : IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1 := by
    have hint := (integral_inv_norm_blownUpCurve hz hper hpos hfin_Icc).1
    rwa [← hq_lift] at hint
  have h_lift : ∃ w : ℝ → ℂ, ContDiff ℝ ∞ w ∧
      ∀ τ : ℝ, (w τ) ^ 2 =
        q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle) := by
    refine ⟨z, hz, fun τ ↦ ?_⟩
    rw [hq _, hq_lift, invNormReparamInvLift_blownUpCurve hz hper hpos hfin_Icc,
      blownUpCurve_apply, reparamInvLift_reparamLift hz hper hpos hfin_Icc]
  exact ⟨hq_cont, hq_mem, hq_fin, hq_cd, hq_ode, h_asymp, h_inv_i, h_lift⟩

/-- **Forward collisional periodic orbit theorem for untwisted blown-up loops**:
every smooth untwisted blown-up loop $z \in \mathfrak{L^*Z}_0$ solving the regularized delay
equation maps under $\Sigma$ (`collisionalBlowUp z`) to a collisional periodic solution of the
time-dependent planar Stark-Zeeman system on $Q_0$. -/
theorem isCollisionalPeriodicOrbit_collisionalBlowUp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : BlownUpFreeLoop Q₀}
    (hdel : SatisfiesDelayEq B E z.periodicLift) :
    IsCollisionalPeriodicOrbit Q₀ B E (collisionalBlowUp z) := by
  have hz := z.contDiff_periodicLift
  have hper : ∀ s, ‖z.periodicLift (s + 1)‖ = ‖z.periodicLift s‖ :=
    fun s ↦ by rw [z.periodic_periodicLift s]
  have hpos := z.normSqIntegral_periodicLift_pos
  have hm := z.periodicLift_sq_mem
  have hfin_Icc := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz hpos hm hdel
  have hq : ∀ t : ℝ, collisionalBlowUp z (t : UnitAddCircle) = blownUpCurve z.periodicLift t :=
    fun t ↦ collisionalBlowUp_coe z hfin_Icc t
  have hq_cont : Continuous (collisionalBlowUp z) := by
    have hfun : collisionalBlowUp z ∘ ((↑) : ℝ → UnitAddCircle) = blownUpCurve z.periodicLift :=
      funext hq
    rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff, hfun]
    exact continuous_blownUpCurve hz hper hpos hfin_Icc
  have hq_fin : {t : UnitAddCircle | collisionalBlowUp z t = 0}.Finite := by
    have hC := finite_collisionTimeSet hQ₀ hB hE hdel
    have hsub : {t : UnitAddCircle | collisionalBlowUp z t = 0} ⊆
        (circleReparam z.periodicLift) '' collisionTimeSet z := by
      intro x hx
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      change collisionalBlowUp z (t : UnitAddCircle) = 0 at hx
      have hx0 : blownUpCurve z.periodicLift t = 0 := by rwa [hq t] at hx
      rw [blownUpCurve_apply, sq_eq_zero_iff] at hx0
      refine ⟨(reparamInvLift z.periodicLift t : UnitAddCircle), ?_, ?_⟩
      · rw [mem_collisionTimeSet_iff, ← BlownUpFreeLoop.periodicLift_apply]
        exact hx0
      · rw [circleReparam_coe hz.continuous hper hpos.ne',
          reparamLift_reparamInvLift hz hper hpos hfin_Icc t]
    exact (hC.image _).subset hsub
  exact isCollisionalPeriodicOrbit_of_blownUpCurve hQ₀ hB hE hz hper hpos hm hdel hq hq_cont hq_fin

/-- **Forward collisional periodic orbit theorem for twisted blown-up loops**:
every smooth twisted blown-up loop $z \in \mathfrak{L^*_-Z}_0$ solving the regularized delay
equation maps under $\Sigma$ (`twistedCollisionalBlowUp z`) to a collisional periodic solution of
the time-dependent planar Stark-Zeeman system on $Q_0$. -/
theorem isCollisionalPeriodicOrbit_twistedCollisionalBlowUp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : BlownUpTwistedLoop Q₀}
    (hdel : SatisfiesDelayEq B E z) :
    IsCollisionalPeriodicOrbit Q₀ B E (twistedCollisionalBlowUp z) := by
  have hz := z.contDiff_toFun
  have hper := z.norm_add_one
  have hpos := z.normSqIntegral_pos
  have hm := z.apply_sq_mem
  have hfin_Icc := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz hpos hm hdel
  have hq : ∀ t : ℝ, twistedCollisionalBlowUp z (t : UnitAddCircle) = blownUpCurve z t :=
    fun t ↦ twistedCollisionalBlowUp_coe z hfin_Icc t
  have hq_cont : Continuous (twistedCollisionalBlowUp z) := by
    have hfun : twistedCollisionalBlowUp z ∘ ((↑) : ℝ → UnitAddCircle) = blownUpCurve z :=
      funext hq
    rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff, hfun]
    exact continuous_blownUpCurve hz hper hpos hfin_Icc
  have hq_fin : {t : UnitAddCircle | twistedCollisionalBlowUp z t = 0}.Finite := by
    have hC := finite_twistedCollisionTimeSet hQ₀ hB hE hdel
    have hsub : {t : UnitAddCircle | twistedCollisionalBlowUp z t = 0} ⊆
        (circleReparam z) '' twistedCollisionTimeSet z := by
      intro x hx
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      change twistedCollisionalBlowUp z (t : UnitAddCircle) = 0 at hx
      have hx0 : blownUpCurve z t = 0 := by rwa [hq t] at hx
      rw [blownUpCurve_apply, sq_eq_zero_iff] at hx0
      refine ⟨(reparamInvLift z t : UnitAddCircle), ?_, ?_⟩
      · exact (coe_mem_twistedCollisionTimeSet_iff z _).mpr hx0
      · rw [circleReparam_coe hz.continuous hper hpos.ne',
          reparamLift_reparamInvLift hz hper hpos hfin_Icc t]
    exact (hC.image _).subset hsub
  exact isCollisionalPeriodicOrbit_of_blownUpCurve hQ₀ hB hE hz hper hpos hm hdel hq hq_cont hq_fin

/-- In the collision-free regime (`∀ t, q t ≠ 0`), `IsCollisionalPeriodicOrbit Q₀ B E q` agrees
with `IsStarkZeemanPeriodicOrbit Q₀ B E q`. -/
theorem isCollisionalPeriodicOrbit_iff_isStarkZeemanPeriodicOrbit {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (q : FreeLoop (puncturedDomain Q₀)) :
    IsCollisionalPeriodicOrbit Q₀ B E q ↔ IsStarkZeemanPeriodicOrbit Q₀ B E q := by
  have hne : ∀ t : UnitAddCircle, q t ≠ 0 := fun t ↦ (q.apply_mem t).2
  have hfin : {t : UnitAddCircle | q t = 0}.Finite := by
    have hempty : {t : UnitAddCircle | q t = 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hne
    rw [hempty]
    exact finite_empty
  have hqL_eq : (fun s : ℝ ↦ q (s : UnitAddCircle)) = q.periodicLift :=
    funext fun s ↦ (FreeLoop.periodicLift_apply q s).symm
  have hcd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
      {s : ℝ | q (s : UnitAddCircle) ≠ 0} := by
    rw [hqL_eq]
    exact q.contDiff_periodicLift.contDiffOn
  rw [isCollisionalPeriodicOrbit_def, isStarkZeemanPeriodicOrbit_iff_coulomb hQ₀ B hE q]
  constructor
  · rintro ⟨_, _, _, _, hode, _, _, _⟩ x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have ht := hode t (hne (t : UnitAddCircle))
    rw [loopSecondDeriv_coe, loopDeriv_coe, ← hqL_eq]
    linear_combination ht
  · intro hcoul
    have hq_cd : ContDiff ℝ ∞ q.periodicLift := q.contDiff_periodicLift
    have hq_ne : ∀ s : ℝ, q.periodicLift s ≠ 0 := fun s ↦ (q.periodicLift_mem s).2
    have hq_per : ∀ s : ℝ, ‖q.periodicLift (s + 1)‖ = ‖q.periodicLift s‖ :=
      fun s ↦ by rw [q.periodic_periodicLift s]
    have h_inv_i : IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1 := by
      rw [show (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) =
          fun s : ℝ ↦ (‖q.periodicLift s‖)⁻¹ from rfl]
      exact (hq_cd.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hq_ne s)).intervalIntegrable
        0 1
    have hS_cd : ContDiff ℝ ∞ (invNormReparamInvLift q.periodicLift) := by
      have hpar := (contDiff_parametric_invNormReparamInv (k := 0)
        (Q := fun p : EuclideanSpace ℝ (Fin 0) × ℝ ↦ q.periodicLift p.2)
        (hq_cd.comp contDiff_snd) (fun _ s ↦ hq_ne s) (fun _ s ↦ hq_per s)).2
      exact hpar.comp ((contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contDiff_id)
    have hS_shift : ∀ τ : ℝ,
        invNormReparamInvLift q.periodicLift (τ + 1) =
          invNormReparamInvLift q.periodicLift τ + 1 :=
      (invNormReparamInvLift_spec hq_cd hq_per hq_ne).2.2.2
    let γ : ℝ → ℂ := fun τ ↦ q.periodicLift (invNormReparamInvLift q.periodicLift τ)
    have hγ_cd : ContDiff ℝ ∞ γ := hq_cd.comp hS_cd
    have hγ_per : Periodic γ 1 := fun τ ↦ by
      dsimp only [γ]
      rw [hS_shift τ, q.periodic_periodicLift]
    have hγ_ne : ∀ τ : ℝ, γ τ ≠ 0 := fun τ ↦ hq_ne _
    obtain ⟨z, hz_cd, hz_sq, _⟩ := (exists_contDiff_sqrt_lift hγ_cd hγ_per hγ_ne).1
    refine ⟨q.continuous, fun t ↦ (q.apply_mem t).1, hfin, hcd, ?_, ?_, h_inv_i,
      ⟨z, hz_cd, fun τ ↦ ?_⟩⟩
    · intro t _
      have ht := hcoul (t : UnitAddCircle)
      rw [loopSecondDeriv_coe, loopDeriv_coe, ← hqL_eq] at ht
      linear_combination ht
    · intro t₀ ht₀
      exact absurd ht₀ (hne _)
    · rw [hqL_eq]
      exact hz_sq τ

/-- Non-vacuity benchmark: the Kepler twisted square-root lift `keplerTwistedSqrtLoop` yields
a collisional periodic orbit
`twistedCollisionalBlowUp (BlownUpTwistedLoop.ofTwistedLoop keplerTwistedSqrtLoop)`. -/
theorem isCollisionalPeriodicOrbit_keplerTwistedSqrtLoop :
    IsCollisionalPeriodicOrbit (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (twistedCollisionalBlowUp (BlownUpTwistedLoop.ofTwistedLoop keplerTwistedSqrtLoop)) := by
  have hE : IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) :=
    (isSmoothElectricPotential_iff_contDiffOn isOpen_univ _).mpr contDiffOn_const
  exact isCollisionalPeriodicOrbit_twistedCollisionalBlowUp isOpen_univ continuousOn_const hE
    satisfiesDelayEq_keplerTwistedSqrtLoop.2

end Papers.arxiv_2503_09209
