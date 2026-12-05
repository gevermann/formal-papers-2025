module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Eduardo Lucas,
   Javier Martín Goñi, "A discrete approach to Zhang's projection inequality",
   arXiv:2509.14986 (v1), https://arxiv.org/abs/2509.14986v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14986.DiscreteCovariogramBallBodies
public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic

import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.DiscreteBerwald
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Inclusion Relations for Discrete-Covariogram Ball Bodies

Continuation of `Papers.arxiv_2509_14986.DiscreteCovariogramBallBodies` formalizing the
second half of Section 6 (`sec:BallBodies`) of Alonso-Gutiérrez, Lucas, and Martín Goñi,
*A discrete approach to Zhang's projection inequality* (`arXiv:2509.14986`, v1): star-shapedness
of $(K \cap \mathbb{Z}^n) - K$, the $(1/n)$-affine comparison profile and crossing-point lemma,
the Keith Ball body inclusion theorem for $\tilde{g}_K$, the difference-body inclusion corollary
as $q \to \infty$, and intended-domain inhabitation witnesses.

## Source correspondence (`arXiv:2509.14986`, v1)

- `\label{rmk:RadialFunctionKcapZn-K}`: `mem_inter_int_sub_iff_one_le_discreteCovariogram`,
  `starConvex_inter_int_sub`, `radialFun_inter_int_sub`
- `\label{lem:r_0}`: `discreteCovariogramScale`, `discreteCovariogramModel`,
  `discreteCovariogramScale_pos`, `realBinom_mul_integral_discreteCovariogramModel`,
  `radialFun_inter_int_sub_le_scale`, `exists_crossing_discrete_covariogram`
- `\label{thm:InclusionBallBodiesDiscreteCovariogram}`:
  `radialFun_ballBody_discreteCovariogram_inclusion`, `ballBody_discreteCovariogram_inclusion`
- `\label{cor:DifferenceBody}`: `tendsto_radialFun_ballBody_discreteCovariogram`,
  `inter_int_sub_subset_ballBody_discreteCovariogram`
- Intended-domain witnesses: `discreteCovariogram_symmUnitCube_witness`,
  `discreteCovariogram_remarkTriangle_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14986

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

/-! ### Private analytic and lattice helpers -/

private lemma integrableOn_Ioc_mul_rpow_sub_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Ioc 0 R) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith))).const_mul p

private lemma integral_Ioc_mul_rpow_sub_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    ∫ t in Ioc (0 : ℝ) R, p * t ^ (p - 1) = R ^ p := by
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero,
    mul_div_cancel₀ _ hp.ne']

private lemma rpow_one_div_pow_nat {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / (n : ℝ))) ^ n = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)), Real.rpow_one]

private lemma rpow_mul_one_div_cancel {a p : ℝ} (ha : 0 ≤ a) (hp : p ≠ 0) :
    (a ^ p) ^ (1 / p) = a := by
  rw [← Real.rpow_mul ha, mul_one_div_cancel hp, Real.rpow_one]

private lemma ne_zero_of_mem_sphere {E : Type*} [SeminormedAddCommGroup E] {θ : E}
    (hθ : θ ∈ sphere (0 : E) 1) : θ ≠ 0 := fun h ↦ by
  have := mem_sphere_zero_iff_norm.mp hθ; simp [h] at this

private lemma isBounded_add_cube {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAb : Bornology.IsBounded A) : Bornology.IsBounded (A + Convex.openSymmUnitCube n) :=
  hAb.add (Convex.isBounded_openSymmUnitCube n)

private lemma measurableSet_add_cube {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (A + Convex.openSymmUnitCube n) :=
  (Convex.isOpen_openSymmUnitCube n).add_left.measurableSet

private lemma zero_mem_add_cube {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ A + Convex.openSymmUnitCube n :=
  ⟨0, h0A, 0, Convex.zero_mem_openSymmUnitCube n, add_zero 0⟩

private lemma cast_latticePointCount_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAb : Bornology.IsBounded A) (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) :
    (0 : ℝ) < Convex.latticePointCount n A :=
  Nat.cast_pos.mpr ((Convex.latticePointCount_pos_iff hAb).mpr ⟨0, by simpa using h0A⟩)

private lemma mul_rpow_sub_one_nonneg {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    0 ≤ p * r ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg hr _)

private lemma one_le_discreteCovariogram_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    1 ≤ discreteCovariogram n A x ↔ 0 < Convex.latticePointCount n (A ∩ (x +ᵥ A)) := by
  rw [discreteCovariogram_def, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.cast_le,
    Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-! ### 1. Star-Shapedness of $(K \cap \mathbb{Z}^n) - K$ and Crossing Point (`lem:r_0`) -/

section CrossingPoint

section StarShapedness

variable {n : ℕ} {A K : Set (EuclideanSpace ℝ (Fin n))}

/-- For bounded $A \subseteq \mathbb{R}^n$,
$x \in (A \cap \mathbb{Z}^n) - A \iff 1 \le \tilde{g}_A(x)$. -/
theorem mem_inter_int_sub_iff_one_le_discreteCovariogram (hAb : Bornology.IsBounded A)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (A ∩ Convex.euclideanIntPoints n) - A ↔ 1 ≤ discreteCovariogram n A x := by
  rw [one_le_discreteCovariogram_iff,
    Convex.latticePointCount_pos_iff (hAb.subset inter_subset_left)]
  constructor
  · rintro ⟨_, ⟨hyA, z, rfl⟩, a, haA, hya⟩
    exact ⟨z, hyA, a, haA, by change x + a = _; rw [← hya, sub_add_cancel]⟩
  · rintro ⟨z, hzA, a, haA, hza⟩
    exact ⟨Convex.intVecToEuclidean n z, ⟨hzA, z, rfl⟩, a, haA,
      sub_eq_iff_eq_add.mpr (show Convex.intVecToEuclidean n z = x + a from hza.symm)⟩

/-- For convex $A \subseteq \mathbb{R}^n$, $(A \cap \mathbb{Z}^n) - A$ is star-shaped at $0$. -/
theorem starConvex_inter_int_sub (hAc : Convex ℝ A) :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) ((A ∩ Convex.euclideanIntPoints n) - A) := by
  rw [starConvex_zero_iff]
  rintro x ⟨y, ⟨hyA, hyZ⟩, k, hkA, rfl⟩ a ha0 ha1
  exact ⟨y, ⟨hyA, hyZ⟩, (1 - a) • y + a • k,
    hAc hyA hkA (sub_nonneg.mpr ha1) ha0 (sub_add_cancel 1 a), by module⟩

/-- Radial function of $(A \cap \mathbb{Z}^n) - A$ (`rmk:RadialFunctionKcapZn-K`):
$\rho_{(A \cap \mathbb{Z}^n) - A}(u) = \sup \{r \ge 0 \mid 1 \le \tilde{g}_A(r u)\}$. -/
theorem radialFun_inter_int_sub (hAb : Bornology.IsBounded A) (u : EuclideanSpace ℝ (Fin n)) :
    Convex.radialFun ((A ∩ Convex.euclideanIntPoints n) - A) u =
      sSup {r : ℝ | 0 ≤ r ∧ 1 ≤ discreteCovariogram n A (r • u)} := by
  rw [Convex.radialFun_def]; congr 1; ext r
  simp only [mem_ofPred_eq, mem_inter_int_sub_iff_one_le_discreteCovariogram hAb]

private lemma isCompact_inter_int_sub (hKcp : IsCompact K) :
    IsCompact ((K ∩ Convex.euclideanIntPoints n) - K) := by
  have hfin : (K ∩ Convex.euclideanIntPoints n).Finite :=
    ((Convex.finite_preimage_intVecToEuclidean_of_isBounded hKcp.isBounded).image
      (Convex.intVecToEuclidean n)).subset (by rintro _ ⟨hxK, z, rfl⟩; exact ⟨z, hxK, rfl⟩)
  rw [sub_eq_add_neg]; exact hfin.isCompact.add hKcp.neg

private lemma one_le_discreteCovariogram_of_le_radialFun (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ) :
    1 ≤ discreteCovariogram n K (r • θ) :=
  (mem_inter_int_sub_iff_one_le_discreteCovariogram hK.isBounded).mp
    ((Convex.smul_mem_iff_le_radialFun (isCompact_inter_int_sub hK.isCompact)
      (starConvex_inter_int_sub hK.convex) ⟨0, ⟨h0K, 0, map_zero _⟩, 0, h0K, sub_self 0⟩
      hθ hr0).mpr hrM)

private lemma bddAbove_radialSet_inter_int_sub (hAb : Bornology.IsBounded A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    BddAbove {r : ℝ | 0 ≤ r ∧ 1 ≤ discreteCovariogram n A (r • u)} := by
  obtain ⟨R, hR⟩ := ((hAb.subset inter_subset_left).sub hAb).exists_norm_le
  refine ⟨R / ‖u‖, fun r ⟨hr0, hr1⟩ ↦ ?_⟩
  have hnorm := hR _ ((mem_inter_int_sub_iff_one_le_discreteCovariogram hAb).mpr hr1)
  rw [norm_smul, Real.norm_of_nonneg hr0] at hnorm
  exact (le_div_iff₀ (norm_pos_iff.mpr hu)).mpr hnorm

private lemma discreteCovariogram_eq_zero_of_gt_radialFun (hAb : Bornology.IsBounded A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) {r : ℝ}
    (hr : Convex.radialFun ((A ∩ Convex.euclideanIntPoints n) - A) u < r) :
    discreteCovariogram n A (r • u) = 0 := by
  by_contra hne
  have hle : r ≤ Convex.radialFun ((A ∩ Convex.euclideanIntPoints n) - A) u := by
    rw [radialFun_inter_int_sub hAb u]
    exact le_csSup (bddAbove_radialSet_inter_int_sub hAb hu)
      ⟨(Convex.radialFun_nonneg _ _).trans hr.le, one_le_discreteCovariogram_iff.mpr
        (Nat.pos_of_ne_zero (by simpa [discreteCovariogram_def] using hne))⟩
  linarith

private lemma exists_right_const_discreteCovariogram_add_cube (hKc : Convex ℝ K)
    (hKb : Bornology.IsBounded K) (θ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∃ δ > 0, ∀ r : ℝ, r₀ ≤ r → r < r₀ + δ →
      discreteCovariogram n (K + Convex.openSymmUnitCube n) (r • θ) =
        discreteCovariogram n (K + Convex.openSymmUnitCube n) (r₀ • θ) := by
  set U := K + Convex.openSymmUnitCube n
  have hUb := isBounded_add_cube hKb
  have hfin := Convex.finite_preimage_intVecToEuclidean_of_isBounded
    (hUb.subset (inter_subset_left (t := r₀ • θ +ᵥ U)))
  let V : Set ℝ := ⋂ z ∈ hfin.toFinset, {r : ℝ | Convex.intVecToEuclidean n z - r • θ ∈ U}
  have hVo : IsOpen V := isOpen_biInter_finset fun _ _ ↦
    (Convex.isOpen_openSymmUnitCube n).add_left.preimage
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hr₀V : r₀ ∈ V := mem_iInter₂.mpr fun z hz ↦ by
    have hv := ((Set.Finite.mem_toFinset _).mp hz).2
    rwa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hv
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hVo r₀ hr₀V
  refine ⟨δ, hδ_pos, fun r hr_ge hr_lt ↦ le_antisymm
    (antitoneOn_discreteCovariogram_ray (hKc.add (Convex.convex_openSymmUnitCube n))
      hUb θ hr₀ (hr₀.trans hr_ge) hr_ge) ?_⟩
  have hrV : r ∈ V :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [discreteCovariogram_def, discreteCovariogram_def, Convex.latticePointCount_def,
    Convex.latticePointCount_def]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz ↦ ⟨hz.1, by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      exact mem_iInter₂.mp hrV z ((Set.Finite.mem_toFinset _).mpr hz)⟩)
    (Convex.finite_preimage_intVecToEuclidean_of_isBounded (hUb.subset inter_subset_left)))

end StarShapedness

/-- Scale parameter $m_{p, \theta} = \bigl(\binom{n + p}{n} G_n(K)^{-1} \int_0^\infty p r^{p - 1}
\tilde{g}_{K + C_n}(r \theta)\,dr\bigr)^{1/p}$. -/
noncomputable def discreteCovariogramScale (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Convex.realBinom n p / (Convex.latticePointCount n K : ℝ)) *
    ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) *
      discreteCovariogram n (K + Convex.openSymmUnitCube n) (r • θ)) ^ (1 / p)

/-- Definitional unfolding of `discreteCovariogramScale`. -/
theorem discreteCovariogramScale_def (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    discreteCovariogramScale n K p θ =
      ((Convex.realBinom n p / (Convex.latticePointCount n K : ℝ)) *
        ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) *
          discreteCovariogram n (K + Convex.openSymmUnitCube n) (r • θ)) ^ (1 / p) := by rfl

/-- The $(1/n)$-affine comparison profile $g_{p, \theta}(r) = (1 - r / m_{p, \theta})^n G_n(K)$ on
$[0, m_{p, \theta}]$ and $0$ otherwise. -/
noncomputable def discreteCovariogramModel (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  (Icc (0 : ℝ) (discreteCovariogramScale n K p θ)).indicator
    (fun t ↦ (1 - t / discreteCovariogramScale n K p θ) ^ n * (Convex.latticePointCount n K : ℝ)) r

/-- Definitional unfolding of `discreteCovariogramModel`. -/
theorem discreteCovariogramModel_def (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    discreteCovariogramModel n K p θ r =
      (Icc (0 : ℝ) (discreteCovariogramScale n K p θ)).indicator
        (fun t ↦ (1 - t / discreteCovariogramScale n K p θ) ^ n *
          (Convex.latticePointCount n K : ℝ)) r := by rfl

private lemma discreteCovariogramModel_nonneg (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {p : ℝ} {θ : EuclideanSpace ℝ (Fin n)} (hm : 0 < discreteCovariogramScale n K p θ) (r : ℝ) :
    0 ≤ discreteCovariogramModel n K p θ r :=
  Set.indicator_nonneg (fun _ (ht : _ ∈ Icc (0 : ℝ) (discreteCovariogramScale n K p θ)) ↦
    mul_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr ht.2)) n) (Nat.cast_nonneg _)) r

private lemma antitoneOn_discreteCovariogramModel (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {p : ℝ} {θ : EuclideanSpace ℝ (Fin n)} (hm : 0 < discreteCovariogramScale n K p θ) :
    AntitoneOn (discreteCovariogramModel n K p θ) (Ici 0) := fun r₁ hr₁ r₂ hr₂ h12 ↦ by
  rw [discreteCovariogramModel_def, discreteCovariogramModel_def]
  by_cases h2 : r₂ ≤ discreteCovariogramScale n K p θ
  · rw [indicator_of_mem (show r₂ ∈ Icc 0 _ from ⟨hr₂, h2⟩),
      indicator_of_mem (show r₁ ∈ Icc 0 _ from ⟨hr₁, h12.trans h2⟩)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hm).mpr h2))
        (sub_le_sub_left (div_le_div_of_nonneg_right h12 hm.le) 1) n) (Nat.cast_nonneg _)
  · rw [indicator_of_notMem (show r₂ ∉ Icc 0 _ from fun h ↦ h2 h.2)]
    exact discreteCovariogramModel_nonneg n K hm r₁

section ModelAndCrossing

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Strict positivity $m_{p, \theta} > 0$ for convex body $K \ni 0$, $p > 0$, $\theta \ne 0$. -/
theorem discreteCovariogramScale_pos (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) : 0 < discreteCovariogramScale n K p θ := by
  set U := K + Convex.openSymmUnitCube n
  have hUb := isBounded_add_cube hK.isBounded
  obtain ⟨δ, hδ_pos, hconst⟩ :=
    exists_right_const_discreteCovariogram_add_cube hK.convex hK.isBounded θ le_rfl
  have hIoc_pos : 0 < ∫ r in Ioc (0 : ℝ) (δ / 2),
      p * r ^ (p - 1) * discreteCovariogram n U (r • θ) := by
    rw [show ∫ r in Ioc (0 : ℝ) (δ / 2), p * r ^ (p - 1) * discreteCovariogram n U (r • θ) =
        discreteCovariogram n U 0 * ∫ r in Ioc (0 : ℝ) (δ / 2), p * r ^ (p - 1) by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          have heq := hconst r hr.1.le (by linarith [hr.2])
          rw [zero_smul] at heq; rw [heq, mul_comm],
      integral_Ioc_mul_rpow_sub_one hp (half_pos hδ_pos).le]
    exact mul_pos (discreteCovariogram_zero_pos hUb (zero_mem_add_cube h0K))
      (Real.rpow_pos_of_pos (half_pos hδ_pos) p)
  have hint_pos := hIoc_pos.trans_le (setIntegral_mono_set
    (integrableOn_rpow_mul_discreteCovariogram hUb (measurableSet_add_cube K) hp hθ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ mul_nonneg
      (mul_rpow_sub_one_nonneg hp (mem_Ioi.mp hr).le) (discreteCovariogram_nonneg n U _))
    (Eventually.of_forall Ioc_subset_Ioi_self))
  exact Real.rpow_pos_of_pos (mul_pos (div_pos (Convex.realBinom_pos n (by linarith))
    (cast_latticePointCount_pos hK.isBounded h0K)) hint_pos) _

/-- Cone-moment identity:
$\binom{n + q}{n} G_n(K)^{-1} \int_0^\infty q r^{q - 1} g_{p, \theta}(r)\,dr = m_{p, \theta}^q$. -/
theorem realBinom_mul_integral_discreteCovariogramModel (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    (Convex.realBinom n q / (Convex.latticePointCount n K : ℝ)) *
      ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * discreteCovariogramModel n K p θ r =
      (discreteCovariogramScale n K p θ) ^ q := by
  set m := discreteCovariogramScale n K p θ
  have hm := discreteCovariogramScale_pos hK h0K hp hθ
  have hcongr : ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * discreteCovariogramModel n K p θ r =
      (Convex.latticePointCount n K : ℝ) * ∫ r in Ioi (0 : ℝ),
        (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [discreteCovariogramModel_def]
    by_cases hmem : r ∈ Icc (0 : ℝ) m
    · rw [indicator_of_mem hmem, indicator_of_mem (show r ∈ Icc 0 _ from hmem)]; ring
    · rw [indicator_of_notMem hmem, indicator_of_notMem (show r ∉ Icc 0 _ from hmem), mul_zero,
        mul_zero]
  rw [hcongr, div_mul_eq_mul_div, mul_comm (Convex.realBinom n q), mul_assoc,
    mul_div_cancel_left₀ _ (cast_latticePointCount_pos hK.isBounded h0K).ne', mul_comm,
    Convex.realBinom_mul_integral_scaled_cone n hq hm]

private lemma integrableOn_rpow_mul_discreteCovariogramModel (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ q * r ^ (q - 1) * discreteCovariogramModel n K p θ r) (Ioi 0) := by
  set m := discreteCovariogramScale n K p θ
  have hm := discreteCovariogramScale_pos hK h0K hp hθ
  have hwt : IntegrableOn (fun r : ℝ ↦ (Ioc (0 : ℝ) m).indicator
      (fun r ↦ q * r ^ (q - 1) * (Convex.latticePointCount n K : ℝ)) r) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact (integrableOn_Ioc_mul_rpow_sub_one hq hm.le).mul_const _
  refine hwt.mono' ((measurable_const.mul (measurable_id.pow_const _)).mul
    ((((measurable_const.sub (measurable_id.div_const m)).pow_const n).mul
      measurable_const).indicator measurableSet_Icc)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp : 0 < r := mem_Ioi.mp hr
  rw [Real.norm_of_nonneg (mul_nonneg (mul_rpow_sub_one_nonneg hq hrp.le)
    (discreteCovariogramModel_nonneg n K hm r)), discreteCovariogramModel_def]
  by_cases hle : r ≤ m
  · rw [indicator_of_mem (show r ∈ Ioc 0 m from ⟨hrp, hle⟩),
      indicator_of_mem (show r ∈ Icc 0 (discreteCovariogramScale n K p θ) from ⟨hrp.le, hle⟩)]
    have hpow1 : (1 - r / m) ^ n * (Convex.latticePointCount n K : ℝ) ≤
        (Convex.latticePointCount n K : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (sub_nonneg.mpr ((div_le_one hm).mpr hle))
          (sub_le_self 1 (div_nonneg hrp.le hm.le))) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hpow1 (mul_rpow_sub_one_nonneg hq hrp.le)
  · rw [indicator_of_notMem (show r ∉ Ioc 0 m from fun h ↦ hle h.2),
      indicator_of_notMem (show r ∉ Icc 0 (discreteCovariogramScale n K p θ) from fun h ↦ hle h.2),
      mul_zero]

private lemma integral_rpow_mul_discreteCovariogramModel_eq (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * discreteCovariogramModel n K p θ r =
      ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) *
        discreteCovariogram n (K + Convex.openSymmUnitCube n) (r • θ) := by
  have hcoef := div_pos (Convex.realBinom_pos n (by linarith))
    (cast_latticePointCount_pos hK.isBounded h0K)
  have hint_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) *
      discreteCovariogram n (K + Convex.openSymmUnitCube n) (r • θ) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg
      (mul_rpow_sub_one_nonneg hp (mem_Ioi.mp hr).le) (discreteCovariogram_nonneg n _ _)
  have h1 := realBinom_mul_integral_discreteCovariogramModel hK h0K hp hp hθ
  rw [discreteCovariogramScale_def, one_div,
    Real.rpow_inv_rpow (mul_nonneg hcoef.le hint_nn) hp.ne'] at h1
  exact mul_left_cancel₀ hcoef.ne' h1

private lemma discrete_brunn_minkowski_ray_step [NeZero n] (hK : Convex.IsConvexBody K)
    {θ : EuclideanSpace ℝ (Fin n)} {lam s : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs1 : 1 ≤ discreteCovariogram n K (s • θ)) :
    (1 - lam) * (Convex.latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) +
      lam * (discreteCovariogram n K (s • θ)) ^ (1 / (n : ℝ)) ≤
      (discreteCovariogram n (K + Convex.openSymmUnitCube n) ((lam * s) • θ)) ^
        (1 / (n : ℝ)) := by
  have hKs_ne : (K ∩ (s • θ +ᵥ K)).Nonempty :=
    let ⟨z, hz⟩ := (Convex.latticePointCount_pos_iff
      (hK.isBounded.subset inter_subset_left)).mp (one_le_discreteCovariogram_iff.mp hs1)
    ⟨Convex.intVecToEuclidean n z, hz⟩
  have hsub : (1 - lam) • K + lam • (K ∩ (s • θ +ᵥ K)) + Convex.openSymmUnitCube n ⊆
      (K + Convex.openSymmUnitCube n) ∩ ((lam * s) • θ +ᵥ (K + Convex.openSymmUnitCube n)) := by
    rintro u ⟨_, ⟨_, ⟨a, haK, rfl⟩, _, ⟨b, ⟨hbK, b', hb'K, hbb'⟩, rfl⟩, rfl⟩, c, hcC, rfl⟩
    refine ⟨⟨_, hK.convex haK hbK (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam), c, hcC, rfl⟩,
      ((1 - lam) • a + lam • b') + c,
      ⟨_, hK.convex haK hb'K (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam), c, hcC, rfl⟩, ?_⟩
    change (lam * s) • θ + (((1 - lam) • a + lam • b') + c) = ((1 - lam) • a + lam • b) + c
    rw [show b = s • θ + b' from hbb'.symm, smul_add, smul_smul]; abel
  rw [discreteCovariogram_def, discreteCovariogram_def]
  exact (Convex.discrete_brunn_minkowski_of_le (Nat.pos_of_ne_zero (NeZero.ne n)) hlam0 hlam1
    hK.nonempty hK.isBounded hKs_ne (hK.isBounded.subset inter_subset_left)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Convex.latticePointCount_mono hsub
      ((isBounded_add_cube hK.isBounded).subset inter_subset_left))) (by positivity))

/-- Radial support bound $M_\theta = \rho_{(K \cap \mathbb{Z}^n) - K}(\theta) \le m_{p, \theta}$. -/
theorem radialFun_inter_int_sub_le_scale [NeZero n] (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ ≤
      discreteCovariogramScale n K p θ := by
  set U := K + Convex.openSymmUnitCube n; have hUb := isBounded_add_cube hK.isBounded
  set M := Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ
  set M' := Convex.radialFun ((U ∩ Convex.euclideanIntPoints n) - U) θ
  set m := discreteCovariogramScale n K p θ; set g := discreteCovariogramModel n K p θ
  set fU : ℝ → ℝ := fun r ↦ discreteCovariogram n U (r • θ)
  have hm_pos := discreteCovariogramScale_pos hK h0K hp hθ
  by_contra hlt; push Not at hlt
  have hM_le_M' : M ≤ M' := by
    dsimp only [M, M']; rw [radialFun_inter_int_sub hK.isBounded θ, radialFun_inter_int_sub hUb θ]
    exact csSup_le_csSup (bddAbove_radialSet_inter_int_sub hUb hθ)
      ⟨0, le_rfl, one_le_discreteCovariogram_iff.mpr (by
        simpa using latticePointCount_pos_of_zero_mem hK.isBounded h0K)⟩
      fun r ⟨hr0, hr1⟩ ↦ ⟨hr0, hr1.trans (discreteCovariogram_le_add_openSymmUnitCube
        hK.isBounded (r • θ))⟩
  have hm_lt_M' : m < M' := hlt.trans_le hM_le_M'
  have hm_mem := one_le_discreteCovariogram_of_le_radialFun hK h0K hθ hm_pos.le hlt.le
  have hdom : ∀ r : ℝ, 0 ≤ r → r ≤ m → g r ≤ fU r := fun r hr0 hrm ↦ by
    have hbm := discrete_brunn_minkowski_ray_step hK (div_nonneg hr0 hm_pos.le)
      ((div_le_one hm_pos).mpr hrm) hm_mem
    rw [div_mul_cancel₀ r hm_pos.ne'] at hbm
    have hlow : (1 - r / m) * (Convex.latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) ≤
        (fU r) ^ (1 / (n : ℝ)) := by
      have : 0 ≤ (r / m) * (discreteCovariogram n K (m • θ)) ^ (1 / (n : ℝ)) := mul_nonneg
        (div_nonneg hr0 hm_pos.le) (Real.rpow_nonneg (discreteCovariogram_nonneg _ _ _) _)
      linarith
    have hpow := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr hrm))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlow n
    rw [mul_pow, rpow_one_div_pow_nat (Nat.cast_nonneg _),
      rpow_one_div_pow_nat (discreteCovariogram_nonneg n U _)] at hpow
    rwa [show g r = _ from indicator_of_mem (show r ∈ Icc 0 m from ⟨hr0, hrm⟩) _]
  have hge1_U : ∀ r ∈ Ioo m M', 1 ≤ fU r := fun r hr ↦ by
    have hne : {t : ℝ | 0 ≤ t ∧ 1 ≤ fU t}.Nonempty := ⟨0, le_rfl, one_le_discreteCovariogram_iff.mpr
      (by simpa [fU] using latticePointCount_pos_of_zero_mem hUb (zero_mem_add_cube h0K))⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hrt⟩ := exists_lt_of_lt_csSup hne
      (show r < sSup {t : ℝ | 0 ≤ t ∧ 1 ≤ fU t} by rw [← radialFun_inter_int_sub hUb θ]; exact hr.2)
    exact ht1.trans (antitoneOn_discreteCovariogram_ray
      (hK.convex.add (Convex.convex_openSymmUnitCube n)) hUb θ (hm_pos.trans hr.1).le ht0 hrt.le)
  have hintU := integrableOn_rpow_mul_discreteCovariogram hUb (measurableSet_add_cube K) hp hθ
  have hintg := integrableOn_rpow_mul_discreteCovariogramModel hK h0K hp hp hθ
  have hIoo_sub : Ioo m M' ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hm_pos.trans hr.1
  have htail_pos : 0 < ∫ r in Ioo m M', (p * r ^ (p - 1) * fU r - p * r ^ (p - 1) * g r) := by
    have hlow_int : IntegrableOn (fun r : ℝ ↦ p * r ^ (p - 1)) (Ioo m M') := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_lt_M'.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith))).const_mul p
    have hlow_val : ∫ r in Ioo m M', p * r ^ (p - 1) = M' ^ p - m ^ p := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hm_lt_M'.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        mul_div_cancel₀ _ hp.ne']
    refine (sub_pos.mpr (Real.rpow_lt_rpow hm_pos.le hm_lt_M' hp)).trans_le
      (hlow_val ▸ setIntegral_mono_on hlow_int ((hintU.sub hintg).mono_set hIoo_sub)
        measurableSet_Ioo fun r hr ↦ ?_)
    have hg0 : g r = 0 :=
      indicator_of_notMem (show r ∉ Icc 0 m from fun h ↦ not_lt_of_ge h.2 hr.1) _
    rw [hg0, mul_zero, sub_zero]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hge1_U r hr)
      (mul_rpow_sub_one_nonneg hp (hm_pos.trans hr.1).le)
  have hle_zero : ∫ r in Ioo m M', (p * r ^ (p - 1) * fU r - p * r ^ (p - 1) * g r) ≤ 0 := by
    refine (setIntegral_mono_set (hintU.sub hintg)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (by
          by_cases hrm : r ≤ m
          · exact hdom r (mem_Ioi.mp hr).le hrm
          · rw [discreteCovariogramModel_def,
              indicator_of_notMem (show r ∉ Icc 0 m from fun h ↦ hrm h.2)]
            exact discreteCovariogram_nonneg n U _)
          (mul_rpow_sub_one_nonneg hp (mem_Ioi.mp hr).le)))
      (Eventually.of_forall hIoo_sub)).trans_eq ?_
    dsimp only [Pi.sub_apply]
    rw [integral_sub hintU hintg, integral_rpow_mul_discreteCovariogramModel_eq hK h0K hp hθ,
      sub_self]
  linarith

/-- Crossing-point lemma (`lem:r_0`): for convex body $K \ni 0$, $p > 0$, and $\theta \in S^{n-1}$,
there exists $r_0 \ge 0$ with $g_{p, \theta}(r) \le \tilde{g}_{K + C_n}(r \theta)$ on $[0, r_0)$
and $\tilde{g}_K(r \theta) \le g_{p, \theta}(r)$ on $[r_0, \infty)$. -/
theorem exists_crossing_discrete_covariogram [NeZero n] (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧
      (∀ r : ℝ, 0 ≤ r → r < r₀ →
        discreteCovariogramModel n K p θ r ≤
          discreteCovariogram n (K + Convex.openSymmUnitCube n) (r • θ)) ∧
      (∀ r : ℝ, r₀ ≤ r →
        discreteCovariogram n K (r • θ) ≤ discreteCovariogramModel n K p θ r) := by
  have hθ_ne := ne_zero_of_mem_sphere hθ
  set U := K + Convex.openSymmUnitCube n; have hUb := isBounded_add_cube hK.isBounded
  set m := discreteCovariogramScale n K p θ; set g := discreteCovariogramModel n K p θ
  set fU : ℝ → ℝ := fun r ↦ discreteCovariogram n U (r • θ)
  have hm_pos := discreteCovariogramScale_pos hK h0K hp hθ_ne
  set M := Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ
  have hM_le_m := radialFun_inter_int_sub_le_scale hK h0K hp hθ_ne
  set S : Set ℝ := {r : ℝ | 0 < r ∧ fU r ≤ g r}
  have hS_ne : S.Nonempty := ⟨Convex.radialFun ((U ∩ Convex.euclideanIntPoints n) - U) θ + 1,
    add_pos_of_nonneg_of_pos (Convex.radialFun_nonneg _ _) zero_lt_one, by
      dsimp only [fU]
      rw [discreteCovariogram_eq_zero_of_gt_radialFun hUb hθ_ne (lt_add_one _)]
      exact discreteCovariogramModel_nonneg n K hm_pos _⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  set r₀ : ℝ := sInf S
  obtain ⟨δ₀, hδ₀_pos, hconst0⟩ :=
    exists_right_const_discreteCovariogram_add_cube hK.convex hK.isBounded θ le_rfl
  have hr₀_pos : 0 < r₀ := by
    refine (lt_min hδ₀_pos hm_pos).trans_le (le_csInf hS_ne fun r hr ↦ ?_)
    by_contra hlt; push Not at hlt
    have hU_eq : fU r = discreteCovariogram n U 0 := by
      simpa [fU] using hconst0 r hr.1.le (by linarith [hlt.trans_le (min_le_left _ _)])
    have hg_lt : g r < (Convex.latticePointCount n K : ℝ) := by
      rw [show g r = _ from
        indicator_of_mem (show r ∈ Icc 0 m from ⟨hr.1.le, (hlt.trans_le (min_le_right _ _)).le⟩) _]
      simpa only [one_mul] using mul_lt_mul_of_pos_right (pow_lt_one₀
        (sub_nonneg.mpr ((div_le_one hm_pos).mpr (hlt.trans_le (min_le_right _ _)).le))
        (by linarith [div_pos hr.1 hm_pos]) (NeZero.ne n))
        (cast_latticePointCount_pos hK.isBounded h0K)
    have hGK_le : (Convex.latticePointCount n K : ℝ) ≤ fU r := by
      rw [hU_eq, ← discreteCovariogram_zero n K]
      exact discreteCovariogram_le_add_openSymmUnitCube hK.isBounded 0
    linarith [hr.2]
  have h_before : ∀ r : ℝ, 0 ≤ r → r < r₀ → g r ≤ fU r := fun r hr0 hlt ↦
    hr0.eq_or_lt.elim (fun h0 ↦ by
      subst h0; rw [show g 0 = _ from indicator_of_mem (show (0 : ℝ) ∈ Icc 0 m from
        ⟨le_rfl, hm_pos.le⟩) _, zero_div, sub_zero, one_pow, one_mul]
      simpa [fU] using discreteCovariogram_le_add_openSymmUnitCube hK.isBounded 0) fun hr_pos ↦ by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge (csInf_le hS_bdd ⟨hr_pos, hgt.le⟩) hlt
  have h_at_r₀ : fU r₀ ≤ g r₀ := by
    obtain ⟨δ', hδ'_pos, hconst'⟩ :=
      exists_right_const_discreteCovariogram_add_cube hK.convex hK.isBounded θ hr₀_pos.le
    obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne (show r₀ < r₀ + δ' by linarith)
    have hr_ge : r₀ ≤ r := csInf_le hS_bdd hrS
    exact ((hconst' r hr_ge hr_lt).symm.trans_le hrS.2).trans
      (antitoneOn_discreteCovariogramModel n K hm_pos hr₀_pos.le (hr₀_pos.le.trans hr_ge) hr_ge)
  refine ⟨r₀, hr₀_pos.le, h_before, fun r hr_ge ↦ hr_ge.eq_or_lt.elim
    (fun h ↦ h ▸ (discreteCovariogram_le_add_openSymmUnitCube hK.isBounded _).trans h_at_r₀)
    fun hr_gt ↦ ?_⟩
  by_cases hrM : r ≤ M
  · have hr_pos : 0 < r := hr₀_pos.trans hr_gt; have hrm : r ≤ m := hrM.trans hM_le_m
    set lam : ℝ := r₀ / r
    have hbm := discrete_brunn_minkowski_ray_step hK (div_nonneg hr₀_pos.le hr_pos.le)
      ((div_le_one hr_pos).mpr hr_gt.le)
      (one_le_discreteCovariogram_of_le_radialFun hK h0K hθ_ne hr_pos.le hrM)
    rw [div_mul_cancel₀ r₀ hr_pos.ne'] at hbm
    have hroot_eq : ∀ t : ℝ, 0 ≤ t → t ≤ m → (g t) ^ (1 / (n : ℝ)) =
        (1 - t / m) * (Convex.latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) := fun t ht0 htm ↦ by
      rw [show g t = _ from indicator_of_mem (show t ∈ Icc 0 m from ⟨ht0, htm⟩) _,
        Real.mul_rpow (pow_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr htm)) n)
          (Nat.cast_nonneg _), ← Real.rpow_natCast (1 - t / m) n,
        rpow_mul_one_div_cancel (sub_nonneg.mpr ((div_le_one hm_pos).mpr htm))
          (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    have haff : (g r₀) ^ (1 / (n : ℝ)) =
        (1 - lam) * (Convex.latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) +
          lam * (g r) ^ (1 / (n : ℝ)) := by
      rw [hroot_eq r₀ hr₀_pos.le (hr_gt.le.trans hrm), hroot_eq r hr_pos.le hrm,
        show 1 - r₀ / m = (1 - lam) + lam * (1 - r / m) by
          dsimp [lam]; field_simp [hm_pos.ne', hr_pos.ne']; ring, add_mul, mul_assoc]
    have hroot_le : (discreteCovariogram n K (r • θ)) ^ (1 / (n : ℝ)) ≤ (g r) ^ (1 / (n : ℝ)) := by
      have := hbm.trans ((Real.rpow_le_rpow (discreteCovariogram_nonneg n U _) h_at_r₀
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))).trans_eq haff)
      nlinarith [div_pos hr₀_pos hr_pos]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (discreteCovariogram_nonneg n K _) _)
      hroot_le n
    rwa [rpow_one_div_pow_nat (discreteCovariogram_nonneg n K _),
      rpow_one_div_pow_nat (discreteCovariogramModel_nonneg n K hm_pos r)] at hpow
  · rw [discreteCovariogram_eq_zero_of_gt_radialFun hK.isBounded hθ_ne (not_le.mp hrM)]
    exact discreteCovariogramModel_nonneg n K hm_pos r

end ModelAndCrossing

end CrossingPoint

/-! ### 2. Inclusion Theorem (`thm:InclusionBallBodiesDiscreteCovariogram`) and Difference Body -/

section InclusionAndDifferenceBody

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

private lemma subset_smul_ballBody_of_radialFun_le
    {A B : Set (EuclideanSpace ℝ (Fin n))} {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B) (hBb : Bornology.IsBounded B)
    (hA_mem : ∀ x ∈ A, 0 < ‖x‖ → ∀ θ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      θ ≠ 0 → ‖x‖ • θ = x →
      ‖x‖ ≤ β * Convex.radialFun (Convex.ballBody p (discreteCovariogram n B)) θ) :
    A ⊆ β • Convex.ballBody p (discreteCovariogram n B) := fun x hx ↦ by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, Convex.zero_mem_ballBody hp _, smul_zero _⟩
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set θ : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hθ_sph : θ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'])
    have hθ_ne := ne_zero_of_mem_sphere hθ_sph
    have hx_eq : ‖x‖ • θ = x := by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    rw [mem_smul_set_iff_inv_smul_mem₀ hβ.ne', ← hx_eq, smul_smul]
    exact (Convex.smul_mem_ballBody_iff_le_radialFun hp (discreteCovariogram_zero_pos hBb h0B)
      (ballBodyIntegral_discreteCovariogram_lt_top hBb hp hθ_ne)
      (mul_nonneg (inv_nonneg.mpr hβ.le) hxn.le)).mpr
      ((inv_mul_le_iff₀ hβ).mpr (hA_mem x hx hxn θ hθ_sph hθ_ne hx_eq))

/-- Directional radial-function form of `thm:InclusionBallBodiesDiscreteCovariogram`: for
$0 < p < q$ and $\theta \in S^{n - 1}$, $\binom{n + q}{n}^{1/q} \rho_{K_q(\tilde{g}_K)}(\theta)
\le \binom{n + p}{n}^{1/p} (G_n(K + C_n) / G_n(K))^{1/p}
\rho_{K_p(\tilde{g}_{K + C_n})}(\theta)$. -/
theorem radialFun_ballBody_discreteCovariogram_inclusion [NeZero n] (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (Convex.realBinom n q) ^ (1 / q) *
        Convex.radialFun (Convex.ballBody q (discreteCovariogram n K)) θ ≤
      ((Convex.realBinom n p) ^ (1 / p) *
        ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
          (Convex.latticePointCount n K : ℝ)) ^ (1 / p)) *
        Convex.radialFun
          (Convex.ballBody p (discreteCovariogram n (K + Convex.openSymmUnitCube n))) θ := by
  have hq : 0 < q := hp.trans hpq; have hθ_ne := ne_zero_of_mem_sphere hθ
  set U := K + Convex.openSymmUnitCube n; have hUb := isBounded_add_cube hK.isBounded
  have hUm := measurableSet_add_cube K; have h0U := zero_mem_add_cube h0K
  obtain ⟨r₀, hr₀_nn, h_before, h_after⟩ := exists_crossing_discrete_covariogram hK h0K hp hθ
  set C : ℝ := (q / p) * r₀ ^ (q - p)
  have hpw : ∀ r ∈ Ioi (0 : ℝ),
      q * r ^ (q - 1) * discreteCovariogram n K (r • θ) -
        q * r ^ (q - 1) * discreteCovariogramModel n K p θ r ≤
      C * (p * r ^ (p - 1) * discreteCovariogram n U (r • θ) -
        p * r ^ (p - 1) * discreteCovariogramModel n K p θ r) := fun r hr ↦ by
    have hrp : 0 < r := mem_Ioi.mp hr
    have hsplit : q * r ^ (q - 1) = (q / p) * r ^ (q - p) * (p * r ^ (p - 1)) := by
      rw [show r ^ (q - 1) = r ^ (q - p) * r ^ (p - 1) by rw [← Real.rpow_add hrp]; congr 1; ring]
      field_simp [hp.ne']
    set a := discreteCovariogram n K (r • θ) - discreteCovariogramModel n K p θ r
    set b := discreteCovariogram n U (r • θ) - discreteCovariogramModel n K p θ r
    have hab : a ≤ b :=
      sub_le_sub_right (discreteCovariogram_le_add_openSymmUnitCube hK.isBounded _) _
    have hpr : 0 ≤ p * r ^ (p - 1) := mul_rpow_sub_one_nonneg hp hrp.le
    have hqp : 0 ≤ q / p := (div_pos hq hp).le
    rw [← mul_sub, ← mul_sub, hsplit]
    by_cases hlt : r < r₀
    · calc (q / p) * r ^ (q - p) * (p * r ^ (p - 1)) * a
          ≤ (q / p) * r ^ (q - p) * (p * r ^ (p - 1)) * b := mul_le_mul_of_nonneg_left hab
              (mul_nonneg (mul_nonneg hqp (Real.rpow_nonneg hrp.le _)) hpr)
        _ ≤ C * (p * r ^ (p - 1) * b) := by
            rw [mul_assoc ((q / p) * r ^ (q - p))]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hrp.le hlt.le (sub_pos.mpr hpq).le) hqp)
              (mul_nonneg hpr (sub_nonneg.mpr (h_before r hrp.le hlt)))
    · push Not at hlt
      calc (q / p) * r ^ (q - p) * (p * r ^ (p - 1)) * a
          ≤ C * (p * r ^ (p - 1) * a) := by
            rw [mul_assoc ((q / p) * r ^ (q - p))]
            have hle := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hr₀_nn hlt (sub_pos.mpr hpq).le) hqp
            nlinarith [mul_nonpos_of_nonneg_of_nonpos hpr (sub_nonpos.mpr (h_after r hlt))]
        _ ≤ C * (p * r ^ (p - 1) * b) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hab hpr) (mul_nonneg hqp (Real.rpow_nonneg hr₀_nn _))
  have hintKq := integrableOn_rpow_mul_discreteCovariogram hK.isBounded hK.measurableSet hq hθ_ne
  have hintgq := integrableOn_rpow_mul_discreteCovariogramModel hK h0K hp hq hθ_ne
  have hintUp := integrableOn_rpow_mul_discreteCovariogram hUb hUm hp hθ_ne
  have hintgp := integrableOn_rpow_mul_discreteCovariogramModel hK h0K hp hp hθ_ne
  have hq_int_le : ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * discreteCovariogram n K (r • θ) ≤
      ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * discreteCovariogramModel n K p θ r := by
    have hmono := setIntegral_mono_on (hintKq.sub hintgq) ((hintUp.sub hintgp).const_mul C)
      measurableSet_Ioi hpw
    dsimp only [Pi.sub_apply] at hmono
    rwa [integral_sub hintKq hintgq, integral_const_mul, integral_sub hintUp hintgp,
      integral_rpow_mul_discreteCovariogramModel_eq hK h0K hp hθ_ne, sub_self, mul_zero,
      sub_nonpos] at hmono
  have hGK_pos := cast_latticePointCount_pos hK.isBounded h0K
  have hGKC_pos := cast_latticePointCount_pos hUb h0U
  have hbinq_pos : 0 < Convex.realBinom n q := Convex.realBinom_pos n (by linarith)
  have hbinp_pos : 0 < Convex.realBinom n p := Convex.realBinom_pos n (by linarith)
  have hpow_le : Convex.realBinom n q *
      Convex.radialFun (Convex.ballBody q (discreteCovariogram n K)) θ ^ q ≤
      (discreteCovariogramScale n K p θ) ^ q := by
    rw [radialFun_ballBody_discreteCovariogram_rpow hK.isBounded hK.measurableSet h0K hq hθ_ne,
      ← realBinom_mul_integral_discreteCovariogramModel hK h0K hp hq hθ_ne,
      mul_div_assoc', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_int_le hbinq_pos.le) hGK_pos.le
  have hlhs_rpow := Real.rpow_le_rpow
    (mul_nonneg hbinq_pos.le (Real.rpow_nonneg (Convex.radialFun_nonneg _ _) q)) hpow_le
    (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [Real.mul_rpow hbinq_pos.le (Real.rpow_nonneg (Convex.radialFun_nonneg _ _) q),
    rpow_mul_one_div_cancel (Convex.radialFun_nonneg _ _) hq.ne',
    rpow_mul_one_div_cancel (discreteCovariogramScale_pos hK h0K hp hθ_ne).le hq.ne'] at hlhs_rpow
  refine hlhs_rpow.trans_eq ?_
  have hIntU_eq : ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * discreteCovariogram n U (r • θ) =
      (Convex.latticePointCount n U : ℝ) *
        Convex.radialFun (Convex.ballBody p (discreteCovariogram n U)) θ ^ p := by
    rw [radialFun_ballBody_discreteCovariogram_rpow hUb hUm h0U hp hθ_ne,
      mul_div_cancel₀ _ hGKC_pos.ne']
  rw [discreteCovariogramScale_def, hIntU_eq,
    show Convex.realBinom n p / (Convex.latticePointCount n K : ℝ) *
        ((Convex.latticePointCount n U : ℝ) *
          Convex.radialFun (Convex.ballBody p (discreteCovariogram n U)) θ ^ p) =
      (Convex.realBinom n p *
        ((Convex.latticePointCount n U : ℝ) / (Convex.latticePointCount n K : ℝ))) *
        Convex.radialFun (Convex.ballBody p (discreteCovariogram n U)) θ ^ p by ring,
    Real.mul_rpow (mul_nonneg hbinp_pos.le (div_nonneg hGKC_pos.le hGK_pos.le))
      (Real.rpow_nonneg (Convex.radialFun_nonneg _ _) p),
    Real.mul_rpow hbinp_pos.le (div_nonneg hGKC_pos.le hGK_pos.le),
    rpow_mul_one_div_cancel (Convex.radialFun_nonneg _ _) hp.ne']

/-- **Inclusion relation for Ball bodies of the discrete covariogram**
(`thm:InclusionBallBodiesDiscreteCovariogram`): for $0 < p < q$,
$\binom{n + q}{n}^{1/q} K_q(\tilde{g}_K) \subseteq \binom{n + p}{n}^{1/p}
(G_n(K + C_n) / G_n(K))^{1/p} K_p(\tilde{g}_{K + C_n})$. -/
theorem ballBody_discreteCovariogram_inclusion [NeZero n] (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (Convex.realBinom n q) ^ (1 / q) • Convex.ballBody q (discreteCovariogram n K) ⊆
      ((Convex.realBinom n p) ^ (1 / p) *
        ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
          (Convex.latticePointCount n K : ℝ)) ^ (1 / p)) •
        Convex.ballBody p (discreteCovariogram n (K + Convex.openSymmUnitCube n)) := by
  have hq : 0 < q := hp.trans hpq; have hUb := isBounded_add_cube hK.isBounded
  have h0U := zero_mem_add_cube h0K; set α : ℝ := (Convex.realBinom n q) ^ (1 / q)
  have hα : 0 < α := Real.rpow_pos_of_pos (Convex.realBinom_pos n (by linarith)) _
  have hβ : 0 < (Convex.realBinom n p) ^ (1 / p) *
      ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
        (Convex.latticePointCount n K : ℝ)) ^ (1 / p) :=
    mul_pos (Real.rpow_pos_of_pos (Convex.realBinom_pos n (by linarith)) _)
      (Real.rpow_pos_of_pos (div_pos (cast_latticePointCount_pos hUb h0U)
        (cast_latticePointCount_pos hK.isBounded h0K)) _)
  refine subset_smul_ballBody_of_radialFun_le hp hβ h0U hUb fun x hx hxn θ hθ_sph hθ_ne hx_eq ↦ ?_
  rw [mem_smul_set_iff_inv_smul_mem₀ hα.ne', ← hx_eq, smul_smul] at hx
  exact ((inv_mul_le_iff₀ hα).mp ((Convex.smul_mem_ballBody_iff_le_radialFun hq
    (discreteCovariogram_zero_pos hK.isBounded h0K)
    (ballBodyIntegral_discreteCovariogram_lt_top hK.isBounded hq hθ_ne)
    (mul_nonneg (inv_nonneg.mpr hα.le) hxn.le)).mp hx)).trans
    (radialFun_ballBody_discreteCovariogram_inclusion hK h0K hp hpq hθ_sph)

/-- Asymptotic limit $\lim_{q \to \infty} \rho_{K_q(\tilde{g}_K)}(\theta) =
\rho_{(K \cap \mathbb{Z}^n) - K}(\theta)$. -/
theorem tendsto_radialFun_ballBody_discreteCovariogram (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    Tendsto (fun q : ℝ ↦ Convex.radialFun (Convex.ballBody q (discreteCovariogram n K)) θ)
      atTop (𝓝 (Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ)) := by
  set M := Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ
  set f : ℝ → ℝ := fun r ↦ discreteCovariogram n K (r • θ)
  have hGK_pos := cast_latticePointCount_pos hK.isBounded h0K
  rcases (Convex.radialFun_nonneg ((K ∩ Convex.euclideanIntPoints n) - K) θ).eq_or_lt with
      hM0 | hM_pos
  · have hM0' : M = 0 := hM0.symm
    rw [hM0']; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hint0 : ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * f r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        rw [show f r = 0 from discreteCovariogram_eq_zero_of_gt_radialFun hK.isBounded hθ
          (by rw [show Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ = 0 from hM0'];
              exact mem_Ioi.mp hr), mul_zero]
    have hrad := radialFun_ballBody_discreteCovariogram_rpow hK.isBounded hK.measurableSet h0K hq hθ
    rw [hint0, zero_div] at hrad; by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (Convex.radialFun_nonneg _ _) hne) q).ne' hrad
  · have hlow_tend : Tendsto (fun q : ℝ ↦ (Convex.latticePointCount n K : ℝ) ^ (-(1 / q)) * M)
        atTop (𝓝 M) := by
      have hexp : Tendsto (fun q : ℝ ↦ -(Real.log (Convex.latticePointCount n K : ℝ) / q))
          atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := Real.log _)).div_atTop tendsto_id).neg
      have h1 : Tendsto (fun q : ℝ ↦ (Convex.latticePointCount n K : ℝ) ^ (-(1 / q)))
          atTop (𝓝 1) := by
        simpa only [Real.exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp hexp).congr
          fun q ↦ (by rw [Real.rpow_def_of_pos hGK_pos]; congr 1; ring :
            Real.exp (-(Real.log (Convex.latticePointCount n K : ℝ) / q)) =
              (Convex.latticePointCount n K : ℝ) ^ (-(1 / q)))
      simpa only [one_mul] using h1.mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have hrad :=
        radialFun_ballBody_discreteCovariogram_rpow hK.isBounded hK.measurableSet h0K hq hθ
      have hintK := integrableOn_rpow_mul_discreteCovariogram hK.isBounded hK.measurableSet hq hθ
      have hle_int : M ^ q ≤ ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * f r :=
        calc M ^ q = ∫ r in Ioc (0 : ℝ) M, q * r ^ (q - 1) :=
              (integral_Ioc_mul_rpow_sub_one hq hM_pos.le).symm
          _ ≤ ∫ r in Ioc (0 : ℝ) M, q * r ^ (q - 1) * f r :=
              setIntegral_mono_on (integrableOn_Ioc_mul_rpow_sub_one hq hM_pos.le)
                (hintK.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ by
                  simpa only [mul_one] using mul_le_mul_of_nonneg_left
                    (one_le_discreteCovariogram_of_le_radialFun hK h0K hθ hr.1.le hr.2)
                    (mul_rpow_sub_one_nonneg hq hr.1.le)
          _ ≤ ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * f r :=
              setIntegral_mono_set hintK (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
                mul_nonneg (mul_rpow_sub_one_nonneg hq (mem_Ioi.mp hr).le)
                  (discreteCovariogram_nonneg n K _)) (Eventually.of_forall Ioc_subset_Ioi_self)
      have hr := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hM_pos.le q) hGK_pos.le)
        (hrad ▸ div_le_div_of_nonneg_right hle_int hGK_pos.le) (by positivity : (0 : ℝ) ≤ 1 / q)
      rw [Real.div_rpow (Real.rpow_nonneg hM_pos.le q) hGK_pos.le,
        rpow_mul_one_div_cancel hM_pos.le hq.ne',
        rpow_mul_one_div_cancel (Convex.radialFun_nonneg _ _) hq.ne'] at hr
      rwa [Real.rpow_neg hGK_pos.le, inv_mul_eq_div]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have hrad :=
        radialFun_ballBody_discreteCovariogram_rpow hK.isBounded hK.measurableSet h0K hq hθ
      have hintK := integrableOn_rpow_mul_discreteCovariogram hK.isBounded hK.measurableSet hq hθ
      have hcut_eq : ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * f r =
          ∫ r in Ioc (0 : ℝ) M, q * r ^ (q - 1) * f r := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        by_cases hr : 0 < r
        · by_cases hle : r ≤ M
          · rw [indicator_of_mem (mem_Ioi.mpr hr),
              indicator_of_mem (show r ∈ Ioc 0 M from ⟨hr, hle⟩)]
          · rw [indicator_of_mem (mem_Ioi.mpr hr),
              indicator_of_notMem (show r ∉ Ioc 0 M from fun h ↦ hle h.2),
              show f r = 0 from discreteCovariogram_eq_zero_of_gt_radialFun hK.isBounded hθ
                (not_le.mp hle), mul_zero]
        · simp [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
            indicator_of_notMem (show r ∉ Ioc 0 M from fun h ↦ hr h.1)]
      have hle_int : ∫ r in Ioi (0 : ℝ), q * r ^ (q - 1) * f r ≤
          M ^ q * (Convex.latticePointCount n K : ℝ) := by
        rw [hcut_eq, ← integral_Ioc_mul_rpow_sub_one hq hM_pos.le, ← integral_mul_const]
        refine setIntegral_mono_on (hintK.mono_set Ioc_subset_Ioi_self)
          ((integrableOn_Ioc_mul_rpow_sub_one hq hM_pos.le).mul_const _) measurableSet_Ioc
          fun r hr ↦ mul_le_mul_of_nonneg_left
            (discreteCovariogram_zero n K ▸ discreteCovariogram_le_zero hK.isBounded (r • θ))
            (mul_rpow_sub_one_nonneg hq hr.1.le)
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (Convex.radialFun_nonneg _ _) q)
        (hrad ▸ (div_le_iff₀ hGK_pos).mpr hle_int) (by positivity : (0 : ℝ) ≤ 1 / q)
      rwa [rpow_mul_one_div_cancel (Convex.radialFun_nonneg _ _) hq.ne',
        rpow_mul_one_div_cancel hM_pos.le hq.ne'] at hr

/-- **Difference-body inclusion corollary** (`cor:DifferenceBody`): for $p > 0$,
$(K \cap \mathbb{Z}^n) - K \subseteq \binom{n + p}{n}^{1/p} (G_n(K + C_n) / G_n(K))^{1/p}
K_p(\tilde{g}_{K + C_n})$. -/
theorem inter_int_sub_subset_ballBody_discreteCovariogram [NeZero n] (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p) :
    (K ∩ Convex.euclideanIntPoints n) - K ⊆
      ((Convex.realBinom n p) ^ (1 / p) *
        ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
          (Convex.latticePointCount n K : ℝ)) ^ (1 / p)) •
        Convex.ballBody p (discreteCovariogram n (K + Convex.openSymmUnitCube n)) := by
  have hUb := isBounded_add_cube hK.isBounded; have h0U := zero_mem_add_cube h0K
  have hβ : 0 < (Convex.realBinom n p) ^ (1 / p) *
      ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
        (Convex.latticePointCount n K : ℝ)) ^ (1 / p) :=
    mul_pos (Real.rpow_pos_of_pos (Convex.realBinom_pos n (by linarith)) _)
      (Real.rpow_pos_of_pos (div_pos (cast_latticePointCount_pos hUb h0U)
        (cast_latticePointCount_pos hK.isBounded h0K)) _)
  refine subset_smul_ballBody_of_radialFun_le hp hβ h0U hUb fun x hx hxn θ hθ_sph hθ_ne hx_eq ↦ ?_
  have hnorm_le := (Convex.smul_mem_iff_le_radialFun (isCompact_inter_int_sub hK.isCompact)
    (starConvex_inter_int_sub hK.convex) ⟨0, ⟨h0K, 0, map_zero _⟩, 0, h0K, sub_self 0⟩
    hθ_ne hxn.le).mp (hx_eq.symm ▸ hx)
  have htend : Tendsto (fun q : ℝ ↦ (Convex.realBinom n q) ^ (1 / q) *
      Convex.radialFun (Convex.ballBody q (discreteCovariogram n K)) θ)
      atTop (𝓝 (Convex.radialFun ((K ∩ Convex.euclideanIntPoints n) - K) θ)) := by
    simpa only [one_mul] using (Convex.tendsto_realBinom_rpow_inv_atTop n).mul
      (tendsto_radialFun_ballBody_discreteCovariogram hK h0K hθ_ne)
  exact hnorm_le.trans (le_of_tendsto htend (by
    filter_upwards [eventually_gt_atTop p] with q hq
    exact radialFun_ballBody_discreteCovariogram_inclusion hK h0K hp hq hθ_sph))

end InclusionAndDifferenceBody

/-! ### 3. Intended-Domain Inhabitation Witnesses -/

section Witnesses

/-- Intended-domain witness on the symmetric unit cube $K = [-1, 1]^n$ ($n \ge 1$):
simultaneously inhabits the volume identity, convex-hull inclusion, Ball-body inclusion, and
difference-body corollary on a genuine full-dimensional convex body. -/
theorem discreteCovariogram_symmUnitCube_witness (n : ℕ) [NeZero n] :
    let K := Convex.symmUnitCube n
    volume.real (Convex.ballBody (n : ℝ) (discreteCovariogram n K)) = (2 : ℝ) ^ n ∧
      convexHull ℝ (Convex.ballBody 1 (discreteCovariogram n K)) ⊆
        (((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
          (Convex.latticePointCount n K : ℝ)) ^ (1 / (1 : ℝ))) •
          Convex.ballBody 1 (discreteCovariogram n (K + Convex.openSymmUnitCube n)) ∧
      (Convex.realBinom n 2) ^ (1 / (2 : ℝ)) • Convex.ballBody 2 (discreteCovariogram n K) ⊆
        ((Convex.realBinom n 1) ^ (1 / (1 : ℝ)) *
          ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
            (Convex.latticePointCount n K : ℝ)) ^ (1 / (1 : ℝ))) •
          Convex.ballBody 1 (discreteCovariogram n (K + Convex.openSymmUnitCube n)) ∧
      (K ∩ Convex.euclideanIntPoints n) - K ⊆
        ((Convex.realBinom n 1) ^ (1 / (1 : ℝ)) *
          ((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
            (Convex.latticePointCount n K : ℝ)) ^ (1 / (1 : ℝ))) •
          Convex.ballBody 1 (discreteCovariogram n (K + Convex.openSymmUnitCube n)) := by
  intro K
  have hK := Convex.isConvexBody_symmUnitCube n; have h0K := Convex.zero_mem_symmUnitCube n
  exact ⟨by rw [volume_real_ballBody_discreteCovariogram hK h0K, Convex.volumeReal_symmUnitCube n],
    convexHull_ballBody_discreteCovariogram_subset hK h0K zero_lt_one,
    ballBody_discreteCovariogram_inclusion hK h0K zero_lt_one one_lt_two,
    inter_int_sub_subset_ballBody_discreteCovariogram hK h0K zero_lt_one⟩

/-- Intended-domain witness on the non-symmetric planar triangle `remarkTriangle`:
confirms non-vacuity of the main theorems on a non-symmetric convex body with
$K \cap \mathbb{Z}^2 = \{0\}$ and positive volume. -/
theorem discreteCovariogram_remarkTriangle_witness :
    Convex.ballBody 2 (discreteCovariogram 2 remarkTriangle) = -remarkTriangle ∧
      volume.real (Convex.ballBody 2 (discreteCovariogram 2 remarkTriangle)) =
        volume.real remarkTriangle ∧ 0 < volume.real remarkTriangle ∧
      (remarkTriangle ∩ Convex.euclideanIntPoints 2) - remarkTriangle ⊆
        ((Convex.realBinom 2 1) ^ (1 / (1 : ℝ)) *
          ((Convex.latticePointCount 2 (remarkTriangle + Convex.openSymmUnitCube 2) : ℝ) /
            (Convex.latticePointCount 2 remarkTriangle : ℝ)) ^ (1 / (1 : ℝ))) •
          Convex.ballBody 1
            (discreteCovariogram 2 (remarkTriangle + Convex.openSymmUnitCube 2)) :=
  ⟨ballBody_discreteCovariogram_eq_neg_of_inter_int_eq_zero isConvexBody_remarkTriangle.convex
      isConvexBody_remarkTriangle.isCompact remarkTriangle_inter_int_eq_zero two_pos,
    by simpa using
      volume_real_ballBody_discreteCovariogram isConvexBody_remarkTriangle zero_mem_remarkTriangle,
    isConvexBody_remarkTriangle.volumeReal_pos,
    inter_int_sub_subset_ballBody_discreteCovariogram isConvexBody_remarkTriangle
      zero_mem_remarkTriangle zero_lt_one⟩

end Witnesses

end Papers.arxiv_2509_14986
