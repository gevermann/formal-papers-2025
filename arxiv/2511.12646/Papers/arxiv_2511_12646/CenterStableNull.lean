module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12646.KuramotoCalculus
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.LyapunovPerron.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Strict-Saddle Center-Stable Nullity for the Homogeneous Kuramoto Flow

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
for any finite simple graph `G : SimpleGraph V`, the set of initial phases
`θ₀ : EuclideanSpace ℝ V` whose homogeneous Kuramoto trajectory converges as `t → ∞` to a strict
saddle equilibrium (`IsEquilibrium G θstar ∧ ¬ IsSOSP G θstar`) has Lebesgue measure zero.

Because `kuramotoEnergy G` has rotational symmetry (and potentially higher-dimensional center
directions at degenerate equilibria), strict saddles need not be hyperbolic. Instead of invoking an
external center-stable manifold pillar, we establish the measure-zero avoidance property directly
from upstream spectral, ODE, and Haar-measure primitives in four steps:

1. **Shifted Hyperbolic Spectral Splitting**: At any strict saddle `θstar`, the symmetric
   linearized vector field `A₀ = -TauCeti.hessianOperator (kuramotoEnergy G) θstar` admits at least
   one strictly positive eigenvalue. Shifting by half the smallest positive eigenvalue `σ = μ₁ / 2`
   makes `A = A₀ - σ I` strictly hyperbolic, with orthogonal spectral projection `P` onto the
   nonpositive eigenspace of `A₀` having proper range (`LinearMap.range P ≠ ⊤`) and unit-constant
   forward/backward exponential dichotomy bounds at rate `σ`.
2. **Local Lyapunov–Perron Reverse-Lipschitz Projection Bound**: On a sufficiently small closed
   ball `Metric.closedBall θstar r` where the nonlinear remainder has Lipschitz constant `σ / 4`,
   applying the Lyapunov–Perron variation-of-constants identity to the exponentially weighted
   difference `w(t) = exp(-σ t) (γ₁(t) - γ₂(t))` of any two forward-trapped trajectories yields
   `‖θ₁ - θ₂‖ ≤ 2 * ‖P θ₁ - P θ₂‖`.
3. **Nullity of Local Trapped Sets**: The reverse-Lipschitz bound exhibits the local forward-trapped
   set as the image of a `2`-Lipschitz section over a subset of the proper linear subspace
   `LinearMap.range P`, which therefore has Lebesgue measure zero.
4. **Lindelöf Subcover and Lipschitz Backward-Flow Pullback**: Extracting a countable open-ball
   subcover of the strict-saddle locus via `HereditarilyLindelofSpace` and pulling back the null
   local trapped sets along integer-time Kuramoto flow maps (whose inverses are globally Lipschitz
   time-`N` flows of `-kuramotoRHS G`) shows that the entire strict-saddle basin is a countable
   union of Lebesgue null sets.

## Main declarations

- `Papers.arxiv_2511_12646.volume_setOf_exists_tendsto_strictSaddle_eq_zero`: Lebesgue measure
  zero of initial conditions converging to any strict saddle equilibrium of `kuramotoRHS G`.

## Source correspondence

- `01_introduction.tex`: strict-saddle avoidance step underlying the implication from
  second-order global synchronization to almost-everywhere global synchronization in Wu–Brandes
  (`arXiv:2511.12646`, `01_introduction.tex:106-122`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_12646

open Filter MeasureTheory Metric NormedSpace Set
open scoped NNReal Topology

/-! ### Shifted Hyperbolic Spectral Splitting at a Strict Saddle -/

section SpectralSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma repr_sum_smul_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (s : Finset (Fin d)) (c : Fin d → ℝ) (i : Fin d) :
    b.repr (∑ k ∈ s, c k • b k) i = if i ∈ s then c i else 0 := by
  rw [map_sum]
  have happly : (∑ k ∈ s, b.repr (c k • b k)) i = ∑ k ∈ s, b.repr (c k • b k) i :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun k ↦ b.repr (c k • b k)) s
  rw [happly]
  have hterm : ∀ k ∈ s, b.repr (c k • b k) i = if k = i then c k else 0 := by
    intro k _
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_self]
    simp [eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

omit [FiniteDimensional ℝ E] in
private lemma norm_sq_sum_smul_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (s : Finset (Fin d)) (c : Fin d → ℝ) :
    ‖∑ k ∈ s, c k • b k‖ ^ 2 = ∑ k ∈ s, (c k) ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  simp_rw [repr_sum_smul_basis]
  have hsq : ∀ i : Fin d, (if i ∈ s then c i else 0) ^ 2 = if i ∈ s then (c i) ^ 2 else 0 := by
    intro i
    split_ifs <;> ring
  simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma inner_eq_sum_eigenvalues_mul_sq {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (v : E) :
    inner ℝ (A₀ v) v =
      ∑ k : Fin (Module.finrank ℝ E),
        hSymm.eigenvalues rfl k * ((hSymm.eigenvectorBasis rfl).repr v k) ^ 2 := by
  let b := hSymm.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  rw [← b.repr.inner_map_map (A₀ v) v, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have hk := hSymm.eigenvectorBasis_apply_self_apply rfl v k
  change b.repr v k * b.repr ((A₀ : E →ₗ[ℝ] E) v) k = _
  dsimp only [b]
  rw [hk]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

private lemma nonempty_posEigenvalues_of_inner_pos {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) {v₀ : E} (hv₀ : 0 < inner ℝ (A₀ v₀) v₀) :
    (Finset.univ.filter
      fun k : Fin (Module.finrank ℝ E) ↦ 0 < hSymm.eigenvalues rfl k).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hle : ∀ k : Fin (Module.finrank ℝ E), hSymm.eigenvalues rfl k ≤ 0 := by
    intro k
    by_contra hk
    have hmem : k ∈ Finset.univ.filter (fun j ↦ 0 < hSymm.eigenvalues rfl j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_not_ge hk⟩
    rw [hne] at hmem
    exact Finset.notMem_empty k hmem
  have hnonpos : inner ℝ (A₀ v₀) v₀ ≤ 0 := by
    rw [inner_eq_sum_eigenvalues_mul_sq hSymm v₀]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle k) (sq_nonneg _)
  linarith

private noncomputable def centerStableProj {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) : E →L[ℝ] E :=
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := hSymm.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hSymm.eigenvalues rfl
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ev k ≤ 0), b.repr v k • b k
      map_add' := fun x y ↦ by
        simp only [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }

private lemma centerStableProj_apply {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (v : E) :
    centerStableProj hSymm v =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℝ E) ↦ hSymm.eigenvalues rfl k ≤ 0),
        (hSymm.eigenvectorBasis rfl).repr v k • hSymm.eigenvectorBasis rfl k :=
  rfl

private lemma repr_centerStableProj {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (v : E) (i : Fin (Module.finrank ℝ E)) :
    (hSymm.eigenvectorBasis rfl).repr (centerStableProj hSymm v) i =
      if hSymm.eigenvalues rfl i ≤ 0 then (hSymm.eigenvectorBasis rfl).repr v i else 0 := by
  rw [centerStableProj_apply, repr_sum_smul_basis]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sub_centerStableProj_apply {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (v : E) :
    v - centerStableProj hSymm v =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℝ E) ↦ 0 < hSymm.eigenvalues rfl k),
        (hSymm.eigenvectorBasis rfl).repr v k • hSymm.eigenvectorBasis rfl k := by
  let b := hSymm.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hSymm.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hsum : v = ∑ k : Fin (Module.finrank ℝ E), b.repr v k • b k := (b.sum_repr v).symm
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun k ↦ ev k ≤ 0) (fun k ↦ b.repr v k • b k)).symm
  have hnot : Finset.univ.filter (fun k ↦ ¬ ev k ≤ 0) = Finset.univ.filter (fun k ↦ 0 < ev k) := by
    ext k
    simp [not_le]
  rw [hnot] at hpart
  rw [centerStableProj_apply]
  nth_rw 1 [hsum]
  rw [hpart, add_sub_cancel_left]

private lemma isIdempotentElem_centerStableProj {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) :
    IsIdempotentElem (centerStableProj hSymm) := by
  ext v
  apply (hSymm.eigenvectorBasis rfl).repr.injective
  ext i
  simp only [mul_apply_eq_comp, repr_centerStableProj]
  split_ifs <;> rfl

private lemma commute_shifted_centerStableProj {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (σ : ℝ) :
    Commute (A₀ - σ • ContinuousLinearMap.id ℝ E) (centerStableProj hSymm) := by
  let b := hSymm.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hreprA : ∀ (u : E) (i : Fin (Module.finrank ℝ E)),
      b.repr ((A₀ - σ • ContinuousLinearMap.id ℝ E) u) i =
        (hSymm.eigenvalues rfl i - σ) * b.repr u i := by
    intro u i
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hk := hSymm.eigenvectorBasis_apply_self_apply rfl u i
    change b.repr ((A₀ : E →ₗ[ℝ] E) u) i - σ * b.repr u i = _
    dsimp only [b]
    rw [hk]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  change (A₀ - σ • ContinuousLinearMap.id ℝ E) * centerStableProj hSymm =
    centerStableProj hSymm * (A₀ - σ • ContinuousLinearMap.id ℝ E)
  ext v
  apply b.repr.injective
  ext i
  simp only [mul_apply_eq_comp, hreprA]
  dsimp only [b]
  simp only [repr_centerStableProj]
  rw [hreprA]
  split_ifs <;> ring

private lemma range_centerStableProj_ne_top {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) {v₀ : E} (hv₀ : 0 < inner ℝ (A₀ v₀) v₀) :
    LinearMap.range (centerStableProj hSymm : E →ₗ[ℝ] E) ≠ ⊤ := by
  obtain ⟨k₀, hk₀⟩ := nonempty_posEigenvalues_of_inner_pos hSymm hv₀
  have hk₀_pos : 0 < hSymm.eigenvalues rfl k₀ := (Finset.mem_filter.mp hk₀).2
  intro htop
  have hmem : hSymm.eigenvectorBasis rfl k₀ ∈
      LinearMap.range (centerStableProj hSymm : E →ₗ[ℝ] E) := by
    rw [htop]
    exact Submodule.mem_top
  rcases hmem with ⟨v, hv⟩
  have hlhs := repr_centerStableProj hSymm v k₀
  have hnotle : ¬ hSymm.eigenvalues rfl k₀ ≤ 0 := not_le.mpr hk₀_pos
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle] at hlhs
  change (hSymm.eigenvectorBasis rfl).repr (centerStableProj hSymm v) k₀ = 0 at hlhs
  rw [show centerStableProj hSymm v = hSymm.eigenvectorBasis rfl k₀ from hv,
    (hSymm.eigenvectorBasis rfl).repr_self] at hlhs
  simp at hlhs

private lemma exp_smul_shifted_eigenvectorBasis {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (σ t : ℝ) (k : Fin (Module.finrank ℝ E)) :
    exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (hSymm.eigenvectorBasis rfl k) =
      Real.exp (t * (hSymm.eigenvalues rfl k - σ)) • hSymm.eigenvectorBasis rfl k := by
  rw [Real.exp_eq_exp_ℝ]
  refine ContinuousLinearMap.exp_apply_of_apply_eq_smul
    (B := t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) ?_
  have hk : A₀ (hSymm.eigenvectorBasis rfl k) =
      hSymm.eigenvalues rfl k • hSymm.eigenvectorBasis rfl k :=
    hSymm.apply_eigenvectorBasis rfl k
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, hk, smul_sub, smul_smul,
    mul_sub]
  rw [← sub_smul]

private lemma norm_exp_shifted_centerStableProj_le {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) {σ : ℝ} (_hσ : 0 ≤ σ) :
    ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (centerStableProj hSymm v)‖ ≤
        Real.exp (-σ * t) * ‖v‖ := by
  intro t ht v
  let b := hSymm.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hSymm.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let csIdx := Finset.univ.filter (fun k : Fin (Module.finrank ℝ E) ↦ ev k ≤ 0)
  have hexp_sum : exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (centerStableProj hSymm v) =
      ∑ k ∈ csIdx, (b.repr v k * Real.exp (t * (ev k - σ))) • b k := by
    rw [centerStableProj_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, exp_smul_shifted_eigenvectorBasis, smul_smul]
  have hsq : ‖exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (centerStableProj hSymm v)‖ ^ 2 ≤
      (Real.exp (-σ * t) * ‖v‖) ^ 2 := by
    rw [hexp_sum, norm_sq_sum_smul_basis, mul_pow, ← b.repr.norm_map,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    calc ∑ k ∈ csIdx, (b.repr v k * Real.exp (t * (ev k - σ))) ^ 2
        ≤ ∑ k ∈ csIdx, Real.exp (-σ * t) ^ 2 * (b.repr v k) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkev : ev k ≤ 0 := (Finset.mem_filter.mp hk).2
          have hexp_le : Real.exp (t * (ev k - σ)) ≤ Real.exp (-σ * t) := by
            apply Real.exp_le_exp.mpr
            nlinarith
          have hexp_sq : Real.exp (t * (ev k - σ)) ^ 2 ≤ Real.exp (-σ * t) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
          calc (b.repr v k * Real.exp (t * (ev k - σ))) ^ 2
              = Real.exp (t * (ev k - σ)) ^ 2 * (b.repr v k) ^ 2 := by ring
            _ ≤ Real.exp (-σ * t) ^ 2 * (b.repr v k) ^ 2 :=
                mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)
      _ ≤ ∑ k : Fin (Module.finrank ℝ E), Real.exp (-σ * t) ^ 2 * (b.repr v k) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_exp_shifted_sub_centerStableProj_le {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) {σ : ℝ}
    (hgap : ∀ k : Fin (Module.finrank ℝ E),
      0 < hSymm.eigenvalues rfl k → 2 * σ ≤ hSymm.eigenvalues rfl k) :
    ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (v - centerStableProj hSymm v)‖ ≤
        Real.exp (σ * t) * ‖v‖ := by
  intro t ht v
  let b := hSymm.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hSymm.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let posIdx := Finset.univ.filter (fun k : Fin (Module.finrank ℝ E) ↦ 0 < ev k)
  have hexp_sum :
      exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (v - centerStableProj hSymm v) =
        ∑ k ∈ posIdx, (b.repr v k * Real.exp (t * (ev k - σ))) • b k := by
    rw [sub_centerStableProj_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, exp_smul_shifted_eigenvectorBasis, smul_smul]
  have hsq :
      ‖exp (t • (A₀ - σ • ContinuousLinearMap.id ℝ E)) (v - centerStableProj hSymm v)‖ ^ 2 ≤
        (Real.exp (σ * t) * ‖v‖) ^ 2 := by
    rw [hexp_sum, norm_sq_sum_smul_basis, mul_pow, ← b.repr.norm_map,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    calc ∑ k ∈ posIdx, (b.repr v k * Real.exp (t * (ev k - σ))) ^ 2
        ≤ ∑ k ∈ posIdx, Real.exp (σ * t) ^ 2 * (b.repr v k) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkev : 2 * σ ≤ ev k := hgap k (Finset.mem_filter.mp hk).2
          have hexp_le : Real.exp (t * (ev k - σ)) ≤ Real.exp (σ * t) := by
            apply Real.exp_le_exp.mpr
            nlinarith
          have hexp_sq : Real.exp (t * (ev k - σ)) ^ 2 ≤ Real.exp (σ * t) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
          calc (b.repr v k * Real.exp (t * (ev k - σ))) ^ 2
              = Real.exp (t * (ev k - σ)) ^ 2 * (b.repr v k) ^ 2 := by ring
            _ ≤ Real.exp (σ * t) ^ 2 * (b.repr v k) ^ 2 :=
                mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)
      _ ≤ ∑ k : Fin (Module.finrank ℝ E), Real.exp (σ * t) ^ 2 * (b.repr v k) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity
  exact le_of_sq_le_sq hsq (by positivity)

private lemma exists_shifted_hyperbolic_splitting {A₀ : E →L[ℝ] E}
    (hSymm : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∃ v₀ : E, 0 < inner ℝ (A₀ v₀) v₀) :
    ∃ (α : ℝ≥0) (P : E →L[ℝ] E),
      0 < α ∧
      IsIdempotentElem P ∧
      Commute (A₀ - (α : ℝ) • ContinuousLinearMap.id ℝ E) P ∧
      LinearMap.range (P : E →ₗ[ℝ] E) ≠ ⊤ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E,
        ‖exp (t • (A₀ - (α : ℝ) • ContinuousLinearMap.id ℝ E)) (P v)‖ ≤
          (1 : ℝ≥0) * Real.exp (-(α : ℝ) * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E,
        ‖exp (t • (A₀ - (α : ℝ) • ContinuousLinearMap.id ℝ E)) (v - P v)‖ ≤
          (1 : ℝ≥0) * Real.exp ((α : ℝ) * t) * ‖v‖) := by
  rcases hpos with ⟨v₀, hv₀⟩
  let posIdx := Finset.univ.filter
    (fun k : Fin (Module.finrank ℝ E) ↦ 0 < hSymm.eigenvalues rfl k)
  have hpos_ne : posIdx.Nonempty := nonempty_posEigenvalues_of_inner_pos hSymm hv₀
  let μ₁ : ℝ := posIdx.inf' hpos_ne (hSymm.eigenvalues rfl)
  have hμ₁_pos : 0 < μ₁ :=
    (Finset.lt_inf'_iff hpos_ne).mpr fun k hk ↦ (Finset.mem_filter.mp hk).2
  let σ : ℝ := μ₁ / 2
  have hσ_pos : 0 < σ := half_pos hμ₁_pos
  let α : ℝ≥0 := ⟨σ, hσ_pos.le⟩
  have hα_pos : 0 < α := hσ_pos
  have hgap : ∀ k : Fin (Module.finrank ℝ E),
      0 < hSymm.eigenvalues rfl k → 2 * (α : ℝ) ≤ hSymm.eigenvalues rfl k := by
    intro k hk
    have hmem : k ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hle : μ₁ ≤ hSymm.eigenvalues rfl k := Finset.inf'_le (hSymm.eigenvalues rfl) hmem
    change 2 * (μ₁ / 2) ≤ hSymm.eigenvalues rfl k
    linarith
  refine ⟨α, centerStableProj hSymm, hα_pos, isIdempotentElem_centerStableProj hSymm,
    commute_shifted_centerStableProj hSymm α, range_centerStableProj_ne_top hSymm hv₀, ?_, ?_⟩
  · intro t ht v
    simpa only [NNReal.coe_one, one_mul] using
      norm_exp_shifted_centerStableProj_le hSymm (by positivity : (0 : ℝ) ≤ (α : ℝ)) t ht v
  · intro t ht v
    simpa only [NNReal.coe_one, one_mul] using
      norm_exp_shifted_sub_centerStableProj_le hSymm hgap t ht v

end SpectralSplitting

/-! ### Local Trapped Orbits and Reverse-Lipschitz Projection Bound -/

section LocalTrappedEstimate

variable {V : Type*} [Fintype V]

private def localTrapped (G : SimpleGraph V) (θstar : EuclideanSpace ℝ V) (r : ℝ) :
    Set (EuclideanSpace ℝ V) :=
  {θ₀ : EuclideanSpace ℝ V | ∀ t : ℝ, 0 ≤ t →
    ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ t ∈
      Metric.closedBall θstar r}

private lemma exists_shifted_splitting_of_strictSaddle {G : SimpleGraph V}
    {θstar : EuclideanSpace ℝ V} (heq : IsEquilibrium G θstar) (hnsosp : ¬ IsSOSP G θstar) :
    let A₀ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
      -TauCeti.hessianOperator (kuramotoEnergy G) θstar
    ∃ (α : ℝ≥0) (P : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V),
      0 < α ∧
      IsIdempotentElem P ∧
      Commute (A₀ - (α : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) P ∧
      LinearMap.range (P : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) ≠ ⊤ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ V,
        ‖exp (t • (A₀ - (α : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))) (P v)‖ ≤
          (1 : ℝ≥0) * Real.exp (-(α : ℝ) * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : EuclideanSpace ℝ V,
        ‖exp (t • (A₀ - (α : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))) (v - P v)‖ ≤
          (1 : ℝ≥0) * Real.exp ((α : ℝ) * t) * ‖v‖) := by
  have hgrad : gradient (kuramotoEnergy G) θstar = 0 :=
    (isFOSP_iff G).mp ((isEquilibrium_iff_isFOSP G θstar).mp heq)
  have hv₀ : ∃ v₀ : EuclideanSpace ℝ V,
      0 < inner ℝ ((-TauCeti.hessianOperator (kuramotoEnergy G) θstar) v₀) v₀ := by
    rw [isSOSP_iff] at hnsosp
    push Not at hnsosp
    obtain ⟨v₀, hv₀⟩ := hnsosp hgrad
    refine ⟨v₀, ?_⟩
    rw [neg_apply, inner_neg_left]
    linarith
  have hSymm : ((-TauCeti.hessianOperator (kuramotoEnergy G) θstar :
      EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) :
        EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, inner_neg_left,
      inner_neg_right, (hasLipschitzHessian_kuramotoEnergy G).isSymmetric_hessian θstar x y]
  exact exists_shifted_hyperbolic_splitting hSymm hv₀

private lemma kuramotoRHS_eq_linearization_add_remainder (G : SimpleGraph V)
    (θstar x : EuclideanSpace ℝ V) :
    kuramotoRHS G x =
      (-TauCeti.hessianOperator (kuramotoEnergy G) θstar) (x - θstar) +
        TauCeti.negativeGradientRemainder (kuramotoEnergy G) θstar x := by
  have h := TauCeti.neg_gradient_eq_neg_hessianOperator_add_negativeGradientRemainder
    (kuramotoEnergy G) θstar x
  have hgrad : (-gradient (kuramotoEnergy G)) x = kuramotoRHS G x := by
    rw [Pi.neg_apply, gradient_kuramotoEnergy_eq_neg_kuramotoRHS, neg_neg]
  rw [hgrad] at h
  simpa only [neg_apply] using h

private lemma continuous_negativeGradientRemainder_kuramotoEnergy (G : SimpleGraph V)
    (θstar : EuclideanSpace ℝ V) :
    Continuous (TauCeti.negativeGradientRemainder (kuramotoEnergy G) θstar) := by
  have hfun : TauCeti.negativeGradientRemainder (kuramotoEnergy G) θstar =
      fun x ↦ kuramotoRHS G x + TauCeti.hessianOperator (kuramotoEnergy G) θstar (x - θstar) := by
    ext x
    rw [TauCeti.negativeGradientRemainder_apply, Pi.neg_apply,
      gradient_kuramotoEnergy_eq_neg_kuramotoRHS, neg_neg]
  rw [hfun]
  exact (contDiff_kuramotoRHS G).continuous.add
    ((TauCeti.hessianOperator (kuramotoEnergy G) θstar).continuous.comp
      (continuous_id.sub continuous_const))

private lemma hasDerivAt_weightedTrajectoryDiff (G : SimpleGraph V)
    (θstar θ₁ θ₂ : EuclideanSpace ℝ V) (σ t : ℝ) :
    let γ₁ := ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₁
    let γ₂ := ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₂
    let A₀ := -TauCeti.hessianOperator (kuramotoEnergy G) θstar
    let A := A₀ - σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)
    let R := TauCeti.negativeGradientRemainder (kuramotoEnergy G) θstar
    HasDerivAt (fun s ↦ Real.exp (-σ * s) • (γ₁ s - γ₂ s))
      (A (Real.exp (-σ * t) • (γ₁ t - γ₂ t)) +
        Real.exp (-σ * t) • (R (γ₁ t) - R (γ₂ t))) t := by
  intro γ₁ γ₂ A₀ A R
  have hexp : HasDerivAt (fun s ↦ Real.exp (-σ * s)) (Real.exp (-σ * t) * (-σ)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -σ * s) (-σ) t := by
      simpa using (hasDerivAt_id t).const_mul (-σ)
    exact (Real.hasDerivAt_exp (-σ * t)).comp t hlin
  have hdiff : HasDerivAt (fun s ↦ γ₁ s - γ₂ s)
      (kuramotoRHS G (γ₁ t) - kuramotoRHS G (γ₂ t)) t :=
    (ODE.hasDerivAt_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₁ t).sub
      (ODE.hasDerivAt_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₂ t)
  refine (hexp.smul hdiff).congr_deriv ?_
  have hrhs : kuramotoRHS G (γ₁ t) - kuramotoRHS G (γ₂ t) =
      A₀ (γ₁ t - γ₂ t) + (R (γ₁ t) - R (γ₂ t)) := by
    rw [kuramotoRHS_eq_linearization_add_remainder G θstar (γ₁ t),
      kuramotoRHS_eq_linearization_add_remainder G θstar (γ₂ t)]
    dsimp only [A₀, R]
    simp only [neg_apply]
    have hmap : TauCeti.hessianOperator (kuramotoEnergy G) θstar (γ₁ t - γ₂ t) =
        TauCeti.hessianOperator (kuramotoEnergy G) θstar (γ₁ t - θstar) -
          TauCeti.hessianOperator (kuramotoEnergy G) θstar (γ₂ t - θstar) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    rw [hmap]
    abel
  rw [hrhs]
  simp only [A, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_add]
  rw [mul_comm (Real.exp (-σ * t)) (-σ), mul_smul, neg_smul]
  module

private lemma norm_sub_le_two_mul_norm_proj_of_mem_localTrapped (G : SimpleGraph V)
    (θstar : EuclideanSpace ℝ V) {α : ℝ≥0} (hα : 0 < α)
    {P : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V} (hP : IsIdempotentElem P)
    (hAP : Commute (-TauCeti.hessianOperator (kuramotoEnergy G) θstar -
      (α : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ V,
      ‖exp (t • (-TauCeti.hessianOperator (kuramotoEnergy G) θstar -
        (α : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))) (P v)‖ ≤
        (1 : ℝ≥0) * Real.exp (-(α : ℝ) * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : EuclideanSpace ℝ V,
      ‖exp (t • (-TauCeti.hessianOperator (kuramotoEnergy G) θstar -
        (α : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))) (v - P v)‖ ≤
        (1 : ℝ≥0) * Real.exp ((α : ℝ) * t) * ‖v‖)
    {r : ℝ} (_hr : 0 < r)
    (hRLip : LipschitzOnWith ⟨(α : ℝ) / 4, by positivity⟩
      (TauCeti.negativeGradientRemainder (kuramotoEnergy G) θstar) (Metric.closedBall θstar r))
    {θ₁ θ₂ : EuclideanSpace ℝ V} (hθ₁ : θ₁ ∈ localTrapped G θstar r)
    (hθ₂ : θ₂ ∈ localTrapped G θstar r) :
    ‖θ₁ - θ₂‖ ≤ 2 * ‖P θ₁ - P θ₂‖ := by
  let σ : ℝ := α
  have hσ : 0 < σ := NNReal.coe_pos.mpr hα
  let A₀ := -TauCeti.hessianOperator (kuramotoEnergy G) θstar
  let A := A₀ - σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)
  let R := TauCeti.negativeGradientRemainder (kuramotoEnergy G) θstar
  let γ₁ := ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₁
  let γ₂ := ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₂
  let w : ℝ → EuclideanSpace ℝ V := fun t ↦ Real.exp (-σ * t) • (γ₁ t - γ₂ t)
  have hw0 : w 0 = θ₁ - θ₂ := by
    simp [w, γ₁, γ₂, ODE.globalSolution_zero]
  have hw_bdd_2r : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ 2 * r := by
    intro t ht
    have h1 : dist (γ₁ t) θstar ≤ r := Metric.mem_closedBall.mp (hθ₁ t ht)
    have h2 : dist (γ₂ t) θstar ≤ r := Metric.mem_closedBall.mp (hθ₂ t ht)
    have hdist : ‖γ₁ t - γ₂ t‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      calc dist (γ₁ t) (γ₂ t)
          ≤ dist (γ₁ t) θstar + dist θstar (γ₂ t) := dist_triangle _ _ _
        _ = dist (γ₁ t) θstar + dist (γ₂ t) θstar := by rw [dist_comm θstar]
        _ ≤ r + r := add_le_add h1 h2
        _ = 2 * r := by ring
    have hexp_le : Real.exp (-σ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-σ * t) * ‖γ₁ t - γ₂ t‖
        ≤ 1 * (2 * r) := mul_le_mul hexp_le hdist (norm_nonneg _) zero_le_one
      _ = 2 * r := one_mul _
  let S_norm : Set ℝ := (fun t : ℝ ↦ ‖w t‖) '' Set.Ici 0
  have hS_ne : S_norm.Nonempty := ⟨‖w 0‖, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove S_norm := ⟨2 * r, by rintro _ ⟨t, ht, rfl⟩; exact hw_bdd_2r t ht⟩
  let M : ℝ := sSup S_norm
  have hw_le_M : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ M := fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg (w 0)).trans (hw_le_M 0 le_rfl)
  let g : ℝ → EuclideanSpace ℝ V := fun t ↦
    Real.exp (-σ * max t 0) • (R (γ₁ (max t 0)) - R (γ₂ (max t 0)))
  have hmax_cont : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
  have hR_cont : Continuous R := continuous_negativeGradientRemainder_kuramotoEnergy G θstar
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul hmax_cont)).smul
      ((hR_cont.comp ((ODE.continuous_globalSolution_apply _ _ θ₁).comp hmax_cont)).sub
        (hR_cont.comp ((ODE.continuous_globalSolution_apply _ _ θ₂).comp hmax_cont)))
  have hgM : ∀ s : ℝ, ‖g s‖ ≤ (σ / 4) * M := by
    intro s
    let u := max s 0
    have hu0 : 0 ≤ u := le_max_right s 0
    have hR_sub : ‖R (γ₁ u) - R (γ₂ u)‖ ≤ (σ / 4) * ‖γ₁ u - γ₂ u‖ := by
      have hd := hRLip.dist_le_mul (γ₁ u) (hθ₁ u hu0) (γ₂ u) (hθ₂ u hu0)
      rw [dist_eq_norm, dist_eq_norm] at hd
      exact hd
    calc ‖g s‖
        = Real.exp (-σ * u) * ‖R (γ₁ u) - R (γ₂ u)‖ := by
          simp [g, u, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-σ * u) * ((σ / 4) * ‖γ₁ u - γ₂ u‖) :=
          mul_le_mul_of_nonneg_left hR_sub (Real.exp_pos _).le
      _ = (σ / 4) * ‖w u‖ := by
          simp only [w, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          ring
      _ ≤ (σ / 4) * M := mul_le_mul_of_nonneg_left (hw_le_M u hu0) (by positivity)
  let u_lp : ℝ → EuclideanSpace ℝ V := fun t ↦
    exp (t • A) (P (w 0)) + ContinuousLinearMap.lyapunovPerronIntegral A P g t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u_lp (A (u_lp t) + g t) t := by
    intro t
    refine (((hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t (P (w 0)))).add
      (ContinuousLinearMap.hasDerivAt_lyapunovPerronIntegral hu hα hg_cont hgM t)).congr_deriv ?_
    simp only [u_lp, map_add, map_zero, add_zero, mul_apply_eq_comp]
    abel
  let z : ℝ → EuclideanSpace ℝ V := fun t ↦ w t - u_lp t
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((ODE.continuous_globalSolution_apply _ _ θ₁).sub
        (ODE.continuous_globalSolution_apply _ _ θ₂))
  have hz_contOn : ContinuousOn z (Set.Ici 0) :=
    (hw_cont.sub (continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt)).continuousOn
  have hz_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (A (z t)) (Set.Ici t) t := by
    intro t ht
    have hwt := hasDerivAt_weightedTrajectoryDiff G θstar θ₁ θ₂ σ t
    dsimp only [γ₁, γ₂, A₀, A, R] at hwt
    have hgt : Real.exp (-σ * t) • (R (γ₁ t) - R (γ₂ t)) = g t := by
      simp [g, max_eq_left (mem_Ici.mp ht)]
    rw [hgt] at hwt
    refine (hwt.sub (hu_deriv t)).hasDerivWithinAt.congr_deriv ?_
    simp only [z, map_sub]
    abel
  have hz_exp : ∀ t : ℝ, 0 ≤ t → z t = exp (t • A) (z 0) := fun t ht ↦
    ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_contOn hz_deriv ht
  have hzP0 : P (z 0) = 0 := by
    have hint := ContinuousLinearMap.apply_lyapunovPerronIntegral_zero (g := g) hP hAP
    have hPP : P (P (w 0)) = P (w 0) := by
      simpa only [mul_apply_eq_comp] using congrArg (fun L ↦ L (w 0)) hP.eq
    simp only [z, u_lp, zero_smul, exp_zero, one_apply_eq_self, map_sub, map_add, hPP]
    dsimp only [A]
    rw [hint, add_zero, sub_self]
  have hexp_Pw0 : ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) (P (w 0))‖ ≤ ‖P (w 0)‖ := by
    intro t ht
    have hPP : P (P (w 0)) = P (w 0) := by
      simpa only [mul_apply_eq_comp] using congrArg (fun L ↦ L (w 0)) hP.eq
    have h1 := hs t ht (P (w 0))
    rw [hPP, NNReal.coe_one, one_mul] at h1
    have hexp_le : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact h1.trans ((mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans_eq (one_mul _))
  have hz0 : z 0 = 0 := by
    refine ContinuousLinearMap.eq_zero_of_norm_exp_smul_apply_le hu hα hAP hzP0
      (C := M + (‖P (w 0)‖ + 2 * (1 : ℝ≥0) * ((σ / 4) * M) / σ)) fun t ht ↦ ?_
    rw [← hz_exp t ht]
    refine (norm_sub_le _ _).trans (add_le_add (hw_le_M t ht) ((norm_add_le _ _).trans
      (add_le_add (hexp_Pw0 t ht)
        (ContinuousLinearMap.norm_lyapunovPerronIntegral_le hs hu hα hgM ht))))
  have hw_eq_u : ∀ t : ℝ, 0 ≤ t → w t = u_lp t := by
    intro t ht
    have h := hz_exp t ht
    rw [hz0, map_zero] at h
    exact sub_eq_zero.mp h
  have hM_bound : M ≤ ‖P (w 0)‖ + M / 2 := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨t, ht, rfl⟩
    change ‖w t‖ ≤ _
    rw [hw_eq_u t ht]
    refine (norm_add_le _ _).trans ?_
    have hlp := ContinuousLinearMap.norm_lyapunovPerronIntegral_le hs hu hα hgM ht
    have hsimp : 2 * ((1 : ℝ≥0) : ℝ) * ((σ / 4) * M) / σ = M / 2 := by
      rw [NNReal.coe_one]
      have hne : σ ≠ 0 := hσ.ne'
      field_simp [hne]
      ring
    change ‖exp (t • A) (P (w 0))‖ + ‖ContinuousLinearMap.lyapunovPerronIntegral A P g t‖ ≤ _
    exact add_le_add (hexp_Pw0 t ht) (hlp.trans_eq hsimp)
  have hM_le : M ≤ 2 * ‖P (w 0)‖ := by linarith
  calc ‖θ₁ - θ₂‖
      = ‖w 0‖ := by rw [hw0]
    _ ≤ M := hw_le_M 0 le_rfl
    _ ≤ 2 * ‖P (w 0)‖ := hM_le
    _ = 2 * ‖P θ₁ - P θ₂‖ := by rw [hw0, map_sub]

end LocalTrappedEstimate

/-! ### Measure-Zero of Proper-Subspace Lipschitz Graphs and Flow Pullbacks -/

section NullityAndPullback

variable {V : Type*} [Fintype V]

private lemma volume_eq_zero_of_norm_sub_le_two_mul_proj
    {P : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V}
    (hrange : LinearMap.range (P : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) ≠ ⊤)
    {S : Set (EuclideanSpace ℝ V)}
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 2 * ‖P x - P y‖) :
    volume S = 0 := by
  classical
  let img : Set (EuclideanSpace ℝ V) := P '' S
  have himg_sub : img ⊆ (LinearMap.range (P : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) :
      Set (EuclideanSpace ℝ V)) := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hvol_range : volume (LinearMap.range (P : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) :
      Set (EuclideanSpace ℝ V)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume
      (LinearMap.range (P : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V)) hrange
  have hvol_img : volume img = 0 := measure_mono_null himg_sub hvol_range
  let Ψ : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun y ↦ if hy : y ∈ img then hy.choose else 0
  have hΨ_spec : ∀ {y : EuclideanSpace ℝ V} (hy : y ∈ img), Ψ y ∈ S ∧ P (Ψ y) = y := by
    intro y hy
    have heq : Ψ y = hy.choose := by simp only [Ψ, hy, ↓reduceDIte]
    rw [heq]
    exact hy.choose_spec
  have hS_sub : S ⊆ Ψ '' img := by
    intro x hx
    have hy : P x ∈ img := ⟨x, hx, rfl⟩
    refine ⟨P x, hy, ?_⟩
    have hspec := hΨ_spec hy
    have hle := hbound (Ψ (P x)) hspec.1 x hx
    rw [hspec.2, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hΨ_lip : LipschitzOnWith 2 Ψ img := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have h₁ := hΨ_spec hy₁
    have h₂ := hΨ_spec hy₂
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    calc ‖Ψ y₁ - Ψ y₂‖
        ≤ 2 * ‖P (Ψ y₁) - P (Ψ y₂)‖ := hbound (Ψ y₁) h₁.1 (Ψ y₂) h₂.1
      _ = 2 * ‖y₁ - y₂‖ := by rw [h₁.2, h₂.2]
  have hvol_Ψimg : volume (Ψ '' img) = 0 :=
    hΨ_lip.addHaar_image_eq_zero volume volume le_rfl hvol_img
  exact measure_mono_null hS_sub hvol_Ψimg

private lemma exists_pos_volume_localTrapped_eq_zero {G : SimpleGraph V}
    {θstar : EuclideanSpace ℝ V} (heq : IsEquilibrium G θstar) (hnsosp : ¬ IsSOSP G θstar) :
    ∃ r > 0, volume (localTrapped G θstar r) = 0 := by
  obtain ⟨α, P, hα, hP, hAP, hrange, hs, hu⟩ :=
    exists_shifted_splitting_of_strictSaddle heq hnsosp
  have hσ_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα
  let ε : ℝ≥0 := ⟨(α : ℝ) / 4, by positivity⟩
  have hε_pos : 0 < ε := show (0 : ℝ) < (α : ℝ) / 4 by positivity
  obtain ⟨r, hr_pos, hRLip⟩ :=
    ContDiffAt.exists_lipschitzOnWith_negativeGradientRemainder
      ((contDiff_kuramotoEnergy G).contDiffAt.of_le le_top) ε hε_pos
  refine ⟨r, hr_pos, volume_eq_zero_of_norm_sub_le_two_mul_proj hrange fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  exact norm_sub_le_two_mul_norm_proj_of_mem_localTrapped G θstar hα hP hAP hs hu hr_pos hRLip
    hθ₁ hθ₂

private lemma volume_preimage_globalSolution_eq_zero (G : SimpleGraph V) (t : ℝ)
    {Z : Set (EuclideanSpace ℝ V)} (hZ : volume Z = 0) :
    volume ((fun θ₀ ↦ ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ t) ⁻¹'
      Z) = 0 := by
  let hLip := lipschitzWith_kuramotoRHS G
  let Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun θ₀ ↦ ODE.globalSolution (kuramotoRHS G) hLip θ₀ t
  let Φ_inv : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun y ↦ ODE.globalSolution (fun z ↦ -kuramotoRHS G z) hLip.neg y t
  have hleft : ∀ θ₀ : EuclideanSpace ℝ V, Φ_inv (Φ θ₀) = θ₀ := by
    intro θ₀
    dsimp only [Φ, Φ_inv]
    rw [← ODE.globalSolution_neg (kuramotoRHS G) hLip (Φ θ₀) t,
      ← ODE.globalSolution_add (kuramotoRHS G) hLip θ₀ t (-t), add_neg_cancel,
      ODE.globalSolution_zero]
  have hsub : Φ ⁻¹' Z ⊆ Φ_inv '' Z := fun θ₀ hθ₀ ↦ ⟨Φ θ₀, hθ₀, hleft θ₀⟩
  let L : ℝ≥0 := ⟨Real.exp ((Fintype.card V : ℝ≥0) * |t|), (Real.exp_pos _).le⟩
  have hΦ_inv_lip : LipschitzOnWith L Φ_inv Z := by
    refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
    have hd := ODE.dist_globalSolution_le (fun z ↦ -kuramotoRHS G z) hLip.neg x y t
    dsimp only [Φ_inv, L]
    rw [mul_comm] at hd
    exact hd
  have hvol_img : volume (Φ_inv '' Z) = 0 :=
    hΦ_inv_lip.addHaar_image_eq_zero volume volume le_rfl hZ
  exact measure_mono_null hsub hvol_img

end NullityAndPullback

/-! ### Global Lindelöf Subcover and Strict-Saddle Basin Nullity -/

section GlobalStrictSaddleBasin

variable {V : Type*} [Fintype V]

private lemma exists_nat_globalSolution_mem_localTrapped_of_tendsto {G : SimpleGraph V}
    {θ₀ θstar x : EuclideanSpace ℝ V} {r : ℝ}
    (htend : Tendsto (ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀)
      atTop (nhds θstar))
    (hr : 0 < r) (hx : θstar ∈ Metric.ball x (r / 2)) :
    ∃ N : ℕ, ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ (N : ℝ) ∈
      localTrapped G x r := by
  have hball : Metric.ball θstar (r / 2) ∈ nhds θstar :=
    Metric.ball_mem_nhds θstar (half_pos hr)
  have hev : ∀ᶠ t : ℝ in atTop,
      ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ t ∈
        Metric.ball θstar (r / 2) :=
    htend.eventually hball
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N, hN⟩ := exists_nat_ge T₀
  refine ⟨N, fun s hs ↦ ?_⟩
  rw [← ODE.globalSolution_add (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ (N : ℝ) s,
    Metric.mem_closedBall]
  have ht_ge : T₀ ≤ (N : ℝ) + s := by linarith
  have h1 : dist (ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀
      ((N : ℝ) + s)) θstar < r / 2 :=
    Metric.mem_ball.mp (hT₀ ((N : ℝ) + s) ht_ge)
  have h2 : dist θstar x < r / 2 := Metric.mem_ball.mp hx
  calc dist (ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ ((N : ℝ) + s)) x
      ≤ dist (ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀
          ((N : ℝ) + s)) θstar + dist θstar x := dist_triangle _ _ _
    _ ≤ r / 2 + r / 2 := add_le_add h1.le h2.le
    _ = r := add_halves r

/-- For any finite simple graph `G`, the set of initial phases `θ₀ : EuclideanSpace ℝ V` whose
homogeneous Kuramoto trajectory converges as `t → ∞` to a strict saddle equilibrium
(`IsEquilibrium G θstar ∧ ¬ IsSOSP G θstar`) has Lebesgue measure zero. -/
theorem volume_setOf_exists_tendsto_strictSaddle_eq_zero (G : SimpleGraph V) :
    volume {θ₀ : EuclideanSpace ℝ V |
      ∃ θstar : EuclideanSpace ℝ V, IsEquilibrium G θstar ∧ ¬ IsSOSP G θstar ∧
        Tendsto (ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀)
          atTop (nhds θstar)} = 0 := by
  classical
  let Saddles : Set (EuclideanSpace ℝ V) :=
    {θstar : EuclideanSpace ℝ V | IsEquilibrium G θstar ∧ ¬ IsSOSP G θstar}
  have hex : ∀ x : Saddles, ∃ r > 0, volume (localTrapped G x.1 r) = 0 :=
    fun x ↦ exists_pos_volume_localTrapped_eq_zero x.2.1 x.2.2
  choose r hr_pos hr_vol using hex
  let U : Saddles → Set (EuclideanSpace ℝ V) := fun x ↦ Metric.ball x.1 (r x / 2)
  obtain ⟨C, hC_count, hC_union⟩ := eq_open_union_countable U fun _ ↦ Metric.isOpen_ball
  let Basin := {θ₀ : EuclideanSpace ℝ V |
    ∃ θstar : EuclideanSpace ℝ V, IsEquilibrium G θstar ∧ ¬ IsSOSP G θstar ∧
      Tendsto (ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀)
        atTop (nhds θstar)}
  have hsub : Basin ⊆ ⋃ x ∈ C, ⋃ N : ℕ,
      (fun θ₀ ↦ ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ (N : ℝ)) ⁻¹'
        localTrapped G x.1 (r x) := by
    rintro θ₀ ⟨θstar, heq, hnsosp, htend⟩
    let s₀ : Saddles := ⟨θstar, heq, hnsosp⟩
    have hmem_iUnion : θstar ∈ ⋃ x : Saddles, U x :=
      mem_iUnion.mpr ⟨s₀, Metric.mem_ball_self (half_pos (hr_pos s₀))⟩
    rw [← hC_union, mem_iUnion₂] at hmem_iUnion
    rcases hmem_iUnion with ⟨x, hxC, hxball⟩
    obtain ⟨N, hN⟩ :=
      exists_nat_globalSolution_mem_localTrapped_of_tendsto htend (hr_pos x) hxball
    exact mem_iUnion₂.mpr ⟨x, hxC, mem_iUnion.mpr ⟨N, hN⟩⟩
  have hnull_union : volume (⋃ x ∈ C, ⋃ N : ℕ,
      (fun θ₀ ↦ ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀ (N : ℝ)) ⁻¹'
        localTrapped G x.1 (r x)) = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff hC_count).mpr fun x _ ↦ ?_
    exact measure_iUnion_null fun N ↦ volume_preimage_globalSolution_eq_zero G (N : ℝ) (hr_vol x)
  exact measure_mono_null hsub hnull_union

end GlobalStrictSaddleBasin

end Papers.arxiv_2511_12646
