module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "General
   Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
   Superiorization", arXiv:2507.00717, https://arxiv.org/abs/2507.00717. Original paper
   copyright (c) 2025 Kay Barshad, Yair Censor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2507_00717.Superiorization

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Examples, Inconsistent Joint Non-Vacuity, and Counterexample for GDSA and Superiorization

Formalization of the concrete operator-theoretic and Hilbert-space examples in Sections 2–4 of
Kay Barshad and Yair Censor, *"General Perturbation Resilient Dynamic String-Averaging for
Inconsistent Problems with Superiorization"* (`arXiv:2507.00717`), together with an inconsistent
two-line joint non-vacuity witness and a counterexample demonstrating the necessity of a tail
fixed-point or $\limsup$-admissibility hypothesis in the strict Fejér monotonicity alternatives
theorem, under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_00717`:

- Coherent but not strongly coherent cutter sequence on $\mathbb{R}$: `brzCutterSeq`,
  `brzCutterSeq_def`, `brzCutterSeq_apply`, `brzCutterSeq_fixedPoints`,
  `iInter_fixedPoints_brzCutterSeq`, `brzCutterSeq_isCutter`, `brzCutterSeq_isCoherent`,
  `brzCutterSeq_not_isStronglyCoherent`.
- $\ell_2$ bounded-regularity and local-compactness examples: `L2Seq`, `l2Basis`, `l2Basis_def`,
  `l2Basis_apply`, `norm_l2Basis`, `inner_l2Basis`, `l2TailSubspace`, `l2TailSubspace_def`,
  `l2TailSubspace_nonempty`, `l2TailSubspace_isClosed`, `l2TailSubspace_convex`,
  `iInter_l2TailSubspace`, `l2TailSubspace_not_isBoundedlyRegular`, `l2LineSubspace`,
  `l2LineSubspace_def`, `l2LineSubspace_nonempty`, `l2LineSubspace_isClosed`,
  `l2LineSubspace_convex`, `iInter_l2LineSubspace`, `l2LineSubspace_locallyCompactSpace`,
  `l2LineSubspace_isBoundedlyRegular`, `l2ShrinkBall`, `l2ShrinkBall_def`,
  `l2ShrinkBall_nonempty`, `l2ShrinkBall_isClosed`, `l2ShrinkBall_convex`, `iInter_l2ShrinkBall`,
  `l2ShrinkBall_isBoundedlyRegular`, `l2ShrinkBall_not_locallyCompactSpace`.
- Approximately shrinking projections and piecewise ball-projection counterexample:
  `metricProj_isApproximatelyShrinking`, `piecewiseBallProj`, `piecewiseBallProj_def`,
  `piecewiseBallProj_apply`, `piecewiseBallProj_fixedPoints`,
  `piecewiseBallProj_isQuasiNonexpansive`, `piecewiseBallProj_not_isApproximatelyShrinking`.
- Simultaneous GDSA and simultaneous metric projection method: `simPro_gdsaOp_eq`,
  `simPro_isLimsupAdmissible`, `simPro_weak_conv`, `simProjProximity`, `simProjProximity_def`,
  `simProjProximity_apply`, `fixedPoints_simProj_eq_isMinOn`, `simProj_weak_conv`,
  `simProj_strong_conv`.
- Inconsistent two-line joint non-vacuity witness and strict Fejér counterexample on
  `EuclideanSpace ℝ (Fin 2)`: `E2`, `lineUpper`, `lineUpper_def`, `mem_lineUpper_iff`,
  `lineLower`, `lineLower_def`, `mem_lineLower_iff`, `U_lines`, `U_lines_def`, `U_lines_apply`,
  `lineUpper_nonempty`, `lineUpper_isClosed`, `lineUpper_convex`, `lineLower_nonempty`,
  `lineLower_isClosed`, `lineLower_convex`, `disjoint_fixedPoints_U_lines`,
  `U_lines_isRelaxedFirmlyNonexpansive`, `inconsistent_gdsa_sup_joint_witness`, `ω_ce`,
  `ω_ce_def`, `ω_ce_apply`, `strictFejer_without_admissibility_counterexample`.

## Source correspondence

Anchored to `GDSA_revised-JOTA-150625.tex`:

- Remark 2.27 / BRZ Example 3.3 (lines 767–771): `brzCutterSeq` and coherence results.
- Example 3.4 ($\ell_2$ three-part example, lines 1043–1074): `l2TailSubspace`,
  `l2LineSubspace`, and `l2ShrinkBall`.
- Example 3.6 (lines 1087–1096): `metricProj_isApproximatelyShrinking` and
  `piecewiseBallProj`.
- Example 4.10 (lines 1478–1516): `simPro_gdsaOp_eq`, `simPro_isLimsupAdmissible`,
  `simPro_weak_conv`, `simProjProximity`, `fixedPoints_simProj_eq_isMinOn`, `simProj_weak_conv`,
  and `simProj_strong_conv`.
- Subsection 4.1 and Section 5 (Theorem 5.4 and Remark 5.5, lines 1717–1793):
  `inconsistent_gdsa_sup_joint_witness` and `strictFejer_without_admissibility_counterexample`.

## Formalization notes

In Theorem 5.4 (lines 1717–1788) and Remark 5.5 (lines 1791–1793), no admissibility or tail
fixed-point condition is imposed on $\{T_{(\Omega_k, \omega_k)}\}_{k=0}^\infty$.
`strictFejer_without_admissibility_counterexample` exhibits an inconsistent two-line instance on
$\mathbb{R}^2$ satisfying every standing assumption of Subsection 4.1 and Section 5 and every
hypothesis of Theorem 5.4 whose superiorized GDSA sequence converges strongly to
$y_* = (11/12, 0) \in C \setminus C_{\min}$, yet fails both strict and ordinary Fejér
monotonicity with respect to $C_{\min} = \{0\}$ on every tail $k \ge k_0$.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2507_00717

/-! ### Coherent but Not Strongly Coherent Cutter Sequence -/

section CoherentNotStronglyCoherent

/-- Cutter sequence on $\mathbb{R}$ taking value $1 - \lfloor\sqrt{k + 1}\rfloor^{-1}$ at $x = 1$
and $0$ elsewhere, providing a coherent sequence of cutters that is not strongly coherent. -/
noncomputable def brzCutterSeq (k : ℕ) (x : ℝ) : ℝ :=
  if x = 1 then 1 - (Nat.sqrt (k + 1) : ℝ)⁻¹ else 0

/-- Definitional equality for `brzCutterSeq`. -/
theorem brzCutterSeq_def (k : ℕ) :
    brzCutterSeq k = fun x : ℝ ↦ if x = 1 then 1 - (Nat.sqrt (k + 1) : ℝ)⁻¹ else 0 := rfl

/-- Pointwise evaluation formula for `brzCutterSeq`. -/
@[simp, grind =]
theorem brzCutterSeq_apply (k : ℕ) (x : ℝ) :
    brzCutterSeq k x = if x = 1 then 1 - (Nat.sqrt (k + 1) : ℝ)⁻¹ else 0 := rfl

private lemma one_le_sqrt_succ (k : ℕ) : (1 : ℝ) ≤ (Nat.sqrt (k + 1) : ℝ) := by
  exact_mod_cast Nat.sqrt_pos.mpr (Nat.succ_pos k)

/-- Each operator `brzCutterSeq k` has unique fixed point $0$. -/
theorem brzCutterSeq_fixedPoints (k : ℕ) : Function.fixedPoints (brzCutterSeq k) = {0} := by
  ext x; simp only [Function.mem_fixedPoints_iff, brzCutterSeq_apply, mem_singleton_iff]
  by_cases hx : x = 1
  · subst hx
    have hpos : 0 < (Nat.sqrt (k + 1) : ℝ)⁻¹ := inv_pos.mpr (by linarith [one_le_sqrt_succ k])
    simp only [↓reduceIte]; constructor <;> intro h <;> linarith
  · simp only [hx, ↓reduceIte, eq_comm]

/-- The common fixed-point set of `brzCutterSeq` is $\{0\}$. -/
theorem iInter_fixedPoints_brzCutterSeq :
    (⋂ k : ℕ, Function.fixedPoints (brzCutterSeq k)) = {0} := by
  simp only [brzCutterSeq_fixedPoints, iInter_const]

/-- Every operator `brzCutterSeq k` is a cutter on $\mathbb{R}$. -/
theorem brzCutterSeq_isCutter (k : ℕ) : IsCutter (brzCutterSeq k) := by
  rw [isCutter_iff_inner]; intro x z hz
  rw [brzCutterSeq_fixedPoints, mem_singleton_iff] at hz; subst hz
  by_cases hx : x = 1
  · subst hx
    have hr_pos : 0 < (Nat.sqrt (k + 1) : ℝ)⁻¹ := inv_pos.mpr (by linarith [one_le_sqrt_succ k])
    have hr_le : (Nat.sqrt (k + 1) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt_succ k)
    rw [brzCutterSeq_apply, ite_eq_left rfl, RCLike.inner_apply, conj_trivial]; nlinarith
  · rw [brzCutterSeq_apply, ite_eq_right hx, sub_zero, inner_zero_left]

/-- The cutter sequence `brzCutterSeq` is coherent. -/
theorem brzCutterSeq_isCoherent : IsCoherent brzCutterSeq := by
  intro z _ hsum_z hsum_T
  have hlim_z : Tendsto (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) atTop (𝓝 0) :=
    hsum_z.tendsto_atTop_zero
  have hlim_T : Tendsto (fun k ↦ ‖brzCutterSeq k (z k) - z k‖ ^ 2) atTop (𝓝 0) :=
    hsum_T.tendsto_atTop_zero
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim_z (1 / 4) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hlim_T (1 / 4) (by norm_num)
  let K : ℕ := max K₁ K₂
  have hsmall : ∀ k ≥ K, |z (k + 1) - z k| < 1 / 2 ∧ (z k = 1 ∨ |z k| < 1 / 2) := by
    intro k hk
    have h1 := hK₁ k ((le_max_left K₁ K₂).trans hk)
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    have h1' : |z (k + 1) - z k| ^ 2 < (1 / 2) ^ 2 := by rw [sq_abs]; linarith
    refine ⟨by nlinarith [abs_nonneg (z (k + 1) - z k)], ?_⟩
    by_cases hzk : z k = 1
    · exact Or.inl hzk
    · right
      have h2 := hK₂ k ((le_max_right K₁ K₂).trans hk)
      rw [Real.dist_eq, sub_zero, brzCutterSeq_apply, ite_eq_right hzk, zero_sub, norm_neg,
        Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)] at h2
      have h2' : |z k| ^ 2 < (1 / 2) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (z k)]
  have hequiv : ∀ k ≥ K, z k = 1 ↔ z (k + 1) = 1 := fun k hk ↦ by
    obtain ⟨hdiff, hzk⟩ := hsmall k hk
    obtain ⟨_, hzk1⟩ := hsmall (k + 1) (by omega)
    constructor
    · intro h1
      rcases hzk1 with hsucc | hlt
      · exact hsucc
      · rw [h1] at hdiff
        have := abs_add_le (1 - z (k + 1)) (z (k + 1))
        rw [sub_add_cancel, abs_one, abs_sub_comm] at this
        linarith
    · intro hsucc
      rcases hzk with h1 | hlt
      · exact h1
      · rw [hsucc] at hdiff
        have := abs_add_le (1 - z k) (z k)
        rw [sub_add_cancel, abs_one] at this
        linarith
  have hshift_iff : ∀ d : ℕ, z (d + K) = 1 ↔ z K = 1 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show d + 1 + K = (d + K) + 1 by omega, ← hequiv (d + K) (by omega), ih]
  by_cases hzK : z K = 1
  · exfalso
    have hsum_shift := (summable_nat_add_iff K).mpr hsum_T
    have hle : ∀ d : ℕ, 1 / ((d + (K + 1) : ℕ) : ℝ) ≤
        ‖brzCutterSeq (d + K) (z (d + K)) - z (d + K)‖ ^ 2 := fun d ↦ by
      rw [(hshift_iff d).mpr hzK, brzCutterSeq_apply, ite_eq_left rfl,
        show (1 - (Nat.sqrt (d + K + 1) : ℝ)⁻¹) - 1 = -(Nat.sqrt (d + K + 1) : ℝ)⁻¹ by ring,
        norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_pow,
        one_div]
      have hsq_pos : (0 : ℝ) < (Nat.sqrt (d + K + 1) : ℝ) ^ 2 := by
        have := one_le_sqrt_succ (d + K); positivity
      have hsq_le : (Nat.sqrt (d + K + 1) : ℝ) ^ 2 ≤ ((d + (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Nat.add_assoc, sq] using Nat.sqrt_le (d + K + 1))
      exact inv_anti₀ hsq_pos hsq_le
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (K + 1)).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        hle hsum_shift))
  · have hzero : Tendsto z atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hT_norm : Tendsto (fun k ↦ ‖brzCutterSeq k (z k) - z k‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hlim_T
      refine hT_norm.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hne : z (K + d) ≠ 1 := fun h1 ↦ hzK ((hshift_iff d).mp (by simpa [add_comm] using h1))
      rw [brzCutterSeq_apply, ite_eq_right hne, zero_sub, norm_neg]
    rintro w ⟨φ, hφ, hw⟩
    rw [iInter_fixedPoints_brzCutterSeq, mem_singleton_iff]
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
      (ContinuousLinearMap.id ℝ ℝ)
    simp only [ContinuousLinearMap.id_apply] at heval
    exact tendsto_nhds_unique heval (hzero.comp hφ.tendsto_atTop)

/-- The cutter sequence `brzCutterSeq` is not strongly coherent, as witnessed by the constant
sequence `z k = 1`. -/
theorem brzCutterSeq_not_isStronglyCoherent : ¬ IsStronglyCoherent brzCutterSeq := by
  intro hsc
  let z : ℕ → ℝ := fun _ ↦ 1
  have hbdd : Bornology.IsBounded (Set.range z) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; simp [z]⟩
  have hres : Tendsto (fun k ↦ brzCutterSeq k (z k) - z k) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ (Nat.sqrt (k + 1) : ℝ)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨(M + 1) ^ 2, fun k hk ↦ ?_⟩
      have hsqrt_ge : M + 1 ≤ Nat.sqrt (k + 1) := by rw [Nat.le_sqrt]; nlinarith
      have hge_real : (M : ℝ) + 1 ≤ (Nat.sqrt (k + 1) : ℝ) := by exact_mod_cast hsqrt_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact (inv_anti₀ (by positivity) hge_real).trans_lt (by simpa [one_div] using hM)
    simpa [z, brzCutterSeq_apply] using hnorm.neg
  have hmem := hsc z hbdd (by simp [z]) hres ⟨id, strictMono_id, tendsto_const_nhds⟩
  rw [iInter_fixedPoints_brzCutterSeq, mem_singleton_iff] at hmem
  exact one_ne_zero hmem

end CoherentNotStronglyCoherent

/-! ### Bounded Regularity and Local Compactness in $\ell_2$ -/

section L2BoundedRegularityExamples

/-- The Hilbert sequence space $\ell_2 = \ell_2(\mathbb{N}, \mathbb{R})$. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The $k$-th standard unit coordinate vector $e^k \in \ell_2$. -/
noncomputable def l2Basis (k : ℕ) : L2Seq := lp.single 2 k 1

/-- Definitional equality for `l2Basis`. -/
theorem l2Basis_def (k : ℕ) : l2Basis k = lp.single 2 k 1 := rfl

/-- Coordinate evaluation formula for `l2Basis`. -/
@[simp, grind =]
theorem l2Basis_apply (k n : ℕ) : l2Basis k n = if n = k then 1 else 0 := by
  rw [l2Basis_def, lp.single_apply, Pi.single_apply]

/-- Every standard unit vector `l2Basis k` has unit norm. -/
theorem norm_l2Basis (k : ℕ) : ‖l2Basis k‖ = 1 := by
  rw [l2Basis_def, lp.norm_single (by norm_num), norm_one]

/-- Orthonormality of the standard unit basis vectors `l2Basis`. -/
theorem inner_l2Basis (m k : ℕ) : ⟪l2Basis m, l2Basis k⟫_ℝ = if m = k then 1 else 0 := by
  rw [l2Basis_def, lp.inner_single_left, l2Basis_apply, RCLike.inner_apply, conj_trivial,
    mul_one, eq_comm]

private lemma norm_sub_l2Basis {m k : ℕ} (hmk : m ≠ k) : ‖l2Basis m - l2Basis k‖ = √2 := by
  have hsq : ‖l2Basis m - l2Basis k‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_l2Basis, norm_l2Basis, inner_l2Basis, ite_eq_right hmk]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- The closed linear span $C_n := \overline{\mathrm{sp}}\{e^k \mid k \ge n\}$ of tail basis
vectors in $\ell_2$. -/
noncomputable def l2TailSubspace (n : ℕ) : Set L2Seq :=
  (Submodule.topologicalClosure (Submodule.span ℝ (Set.range fun k ↦ l2Basis (n + k))) :
    Set L2Seq)

/-- Definitional equality for `l2TailSubspace`. -/
theorem l2TailSubspace_def (n : ℕ) :
    l2TailSubspace n =
      (Submodule.topologicalClosure (Submodule.span ℝ (Set.range fun k ↦ l2Basis (n + k))) :
        Set L2Seq) := rfl

/-- Each tail subspace `l2TailSubspace n` is nonempty. -/
theorem l2TailSubspace_nonempty (n : ℕ) : (l2TailSubspace n).Nonempty := ⟨0, Submodule.zero_mem _⟩

/-- Each tail subspace `l2TailSubspace n` is closed. -/
theorem l2TailSubspace_isClosed (n : ℕ) : IsClosed (l2TailSubspace n) :=
  Submodule.isClosed_topologicalClosure _

/-- Each tail subspace `l2TailSubspace n` is convex. -/
theorem l2TailSubspace_convex (n : ℕ) : Convex ℝ (l2TailSubspace n) := Submodule.convex _

/-- The intersection of all tail subspaces `l2TailSubspace n` is $\{0\}$. -/
theorem iInter_l2TailSubspace : (⋂ n : ℕ, l2TailSubspace n) = {0} := by
  ext x; simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hx; ext m
    let K : Submodule ℝ L2Seq := LinearMap.ker (innerSL ℝ (l2Basis m)).toLinearMap
    have hK_closed : IsClosed (K : Set L2Seq) :=
      isClosed_eq (innerSL ℝ (l2Basis m)).continuous continuous_const
    have hspan_le : Submodule.span ℝ (Set.range fun k ↦ l2Basis (m + 1 + k)) ≤ K := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      change ⟪l2Basis m, l2Basis (m + 1 + k)⟫_ℝ = 0
      rw [inner_l2Basis, ite_eq_right (by omega)]
    have hxK : x ∈ K := (Submodule.topologicalClosure_minimal _ hspan_le hK_closed) (hx (m + 1))
    change ⟪l2Basis m, x⟫_ℝ = 0 at hxK
    simpa only [l2Basis_def, lp.inner_single_left, RCLike.inner_apply, conj_trivial,
      mul_one, lp.coeFn_zero, Pi.zero_apply] using hxK
  · rintro rfl n; exact Submodule.zero_mem _

/-- The family of closed tail subspaces `l2TailSubspace` in $\ell_2$ is not boundedly regular. -/
theorem l2TailSubspace_not_isBoundedlyRegular : ¬ IsBoundedlyRegular l2TailSubspace := by
  intro hreg
  have hbdd : Bornology.IsBounded (Set.range l2Basis) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (norm_l2Basis k).le⟩
  have hdist : ∀ n : ℕ, Tendsto (fun k ↦ Metric.infDist (l2Basis k) (l2TailSubspace n))
      atTop (𝓝 0) := fun n ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk ↦ by
      have hmem : l2Basis k ∈ l2TailSubspace n := Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨k - n, by simp [Nat.add_sub_of_le hk]⟩)
      exact (Metric.infDist_zero_of_mem hmem).symm⟩)
  have hinter := hreg.tendsto_infDist_iInter hbdd hdist
  have hconst : (fun k ↦ Metric.infDist (l2Basis k) (⋂ n : ℕ, l2TailSubspace n)) = fun _ ↦ 1 :=
    funext fun k ↦ by
      rw [iInter_l2TailSubspace, Metric.infDist_singleton, dist_zero_right, norm_l2Basis]
  rw [hconst] at hinter
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hinter)

/-- The one-dimensional coordinate line $C_n := \mathrm{sp}\{e^n\} \subseteq \ell_2$. -/
noncomputable def l2LineSubspace (n : ℕ) : Set L2Seq :=
  (Submodule.span ℝ {l2Basis n} : Set L2Seq)

/-- Definitional equality for `l2LineSubspace`. -/
theorem l2LineSubspace_def (n : ℕ) :
    l2LineSubspace n = (Submodule.span ℝ {l2Basis n} : Set L2Seq) := rfl

/-- Each coordinate line `l2LineSubspace n` is nonempty. -/
theorem l2LineSubspace_nonempty (n : ℕ) : (l2LineSubspace n).Nonempty := ⟨0, Submodule.zero_mem _⟩

/-- Each coordinate line `l2LineSubspace n` is closed. -/
theorem l2LineSubspace_isClosed (n : ℕ) : IsClosed (l2LineSubspace n) := by
  have : Module.Finite ℝ (Submodule.span ℝ ({l2Basis n} : Set L2Seq)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_singleton (l2Basis n))
  exact (Submodule.span ℝ ({l2Basis n} : Set L2Seq)).isClosed_of_finiteDimensional

/-- Each coordinate line `l2LineSubspace n` is convex. -/
theorem l2LineSubspace_convex (n : ℕ) : Convex ℝ (l2LineSubspace n) := Submodule.convex _

/-- The intersection of the coordinate lines `l2LineSubspace n` is $\{0\}$. -/
theorem iInter_l2LineSubspace : (⋂ n : ℕ, l2LineSubspace n) = {0} := by
  ext x; simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hx
    have hx0 : x ∈ Submodule.span ℝ ({l2Basis 0} : Set L2Seq) := hx 0
    have hx1 : x ∈ Submodule.span ℝ ({l2Basis 1} : Set L2Seq) := hx 1
    rw [Submodule.mem_span_singleton] at hx0 hx1
    obtain ⟨c₀, rfl⟩ := hx0; obtain ⟨c₁, hc₁⟩ := hx1
    have hcoord : (c₀ • l2Basis 0) 0 = (c₁ • l2Basis 1) 0 := congrArg (fun f : L2Seq ↦ f 0) hc₁.symm
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l2Basis_apply, ↓reduceIte, mul_one,
      zero_ne_one, mul_zero] at hcoord
    rw [hcoord, zero_smul]
  · rintro rfl n; exact Submodule.zero_mem _

/-- Each one-dimensional coordinate line `l2LineSubspace n` is locally compact. -/
theorem l2LineSubspace_locallyCompactSpace (n : ℕ) : LocallyCompactSpace (l2LineSubspace n) := by
  change LocallyCompactSpace (Submodule.span ℝ ({l2Basis n} : Set L2Seq))
  have : Module.Finite ℝ (Submodule.span ℝ ({l2Basis n} : Set L2Seq)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_singleton (l2Basis n))
  have : ProperSpace (Submodule.span ℝ ({l2Basis n} : Set L2Seq)) :=
    FiniteDimensional.proper ℝ (Submodule.span ℝ ({l2Basis n} : Set L2Seq))
  infer_instance

/-- The family of coordinate lines `l2LineSubspace` in $\ell_2$ is boundedly regular. -/
theorem l2LineSubspace_isBoundedlyRegular : IsBoundedlyRegular l2LineSubspace :=
  IsBoundedlyRegular.of_exists_locallyCompactSpace l2LineSubspace_nonempty
    l2LineSubspace_isClosed l2LineSubspace_convex ⟨0, iInter_l2LineSubspace ▸ rfl⟩
    ⟨0, l2LineSubspace_locallyCompactSpace 0⟩

/-- The shrinking closed ball $C_n := \overline{B}(0, (n + 1)^{-1})$ around the origin in
$\ell_2$. -/
noncomputable def l2ShrinkBall (n : ℕ) : Set L2Seq :=
  Metric.closedBall 0 (1 / ((n : ℝ) + 1))

/-- Definitional equality for `l2ShrinkBall`. -/
theorem l2ShrinkBall_def (n : ℕ) :
    l2ShrinkBall n = Metric.closedBall 0 (1 / ((n : ℝ) + 1)) := rfl

/-- Each shrinking closed ball `l2ShrinkBall n` is nonempty. -/
theorem l2ShrinkBall_nonempty (n : ℕ) : (l2ShrinkBall n).Nonempty :=
  ⟨0, Metric.mem_closedBall_self (by positivity)⟩

/-- Each shrinking closed ball `l2ShrinkBall n` is closed. -/
theorem l2ShrinkBall_isClosed (n : ℕ) : IsClosed (l2ShrinkBall n) := Metric.isClosed_closedBall

/-- Each shrinking closed ball `l2ShrinkBall n` is convex. -/
theorem l2ShrinkBall_convex (n : ℕ) : Convex ℝ (l2ShrinkBall n) := convex_closedBall 0 _

/-- The intersection of all shrinking closed balls `l2ShrinkBall n` is $\{0\}$. -/
theorem iInter_l2ShrinkBall : (⋂ n : ℕ, l2ShrinkBall n) = {0} := by
  ext x; simp only [mem_iInter, l2ShrinkBall_def, Metric.mem_closedBall, dist_zero_right,
    mem_singleton_iff]
  constructor
  · intro hx; rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg x)
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt; exact absurd (hx n) hn.not_ge
  · rintro rfl n; rw [norm_zero]; positivity

/-- The family of shrinking closed balls `l2ShrinkBall` in $\ell_2$ is boundedly regular even
though none of its members are locally compact. -/
theorem l2ShrinkBall_isBoundedlyRegular : IsBoundedlyRegular l2ShrinkBall := by
  refine ⟨⟨0⟩, ⟨0, iInter_l2ShrinkBall ▸ rfl⟩, fun x _ hx_dist ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hx_dist n) (δ / 2) (half_pos hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hnorm_le : ‖x k‖ ≤ Metric.infDist (x k) (l2ShrinkBall n) + 1 / ((n : ℝ) + 1) := by
    have hle : ‖x k‖ - 1 / ((n : ℝ) + 1) ≤ Metric.infDist (x k) (l2ShrinkBall n) := by
      refine (Metric.le_infDist (l2ShrinkBall_nonempty n)).mpr fun y hy ↦ ?_
      rw [l2ShrinkBall_def, Metric.mem_closedBall, dist_zero_right] at hy; rw [dist_eq_norm]
      linarith [show ‖x k‖ ≤ ‖x k - y‖ + ‖y‖ by
        simpa only [sub_add_cancel] using norm_add_le (x k - y) y]
    linarith
  have hdist_k : Metric.infDist (x k) (l2ShrinkBall n) < δ / 2 := by
    have h := hK k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  have hinter : Metric.infDist (x k) (⋂ m : ℕ, l2ShrinkBall m) = ‖x k‖ := by
    rw [iInter_l2ShrinkBall, Metric.infDist_singleton, dist_zero_right]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, hinter]; linarith

/-- None of the shrinking closed balls `l2ShrinkBall n` in $\ell_2$ is locally compact. -/
theorem l2ShrinkBall_not_locallyCompactSpace (n : ℕ) : ¬ LocallyCompactSpace (l2ShrinkBall n) := by
  intro hlc
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hcomp := isCompact_closedBall_inter_of_locallyCompactSpace_convex
    (l2ShrinkBall_isClosed n) (l2ShrinkBall_convex n) hlc 0 r
  rw [show Metric.closedBall (0 : L2Seq) r ∩ l2ShrinkBall n = l2ShrinkBall n by
    ext y; simp [r, l2ShrinkBall_def]] at hcomp
  let u : ℕ → L2Seq := fun k ↦ (r / 2) • l2Basis k
  have hu_mem : ∀ k : ℕ, u k ∈ l2ShrinkBall n := fun k ↦ by
    rw [l2ShrinkBall_def, Metric.mem_closedBall, dist_zero_right]
    change ‖(r / 2) • l2Basis k‖ ≤ r
    rw [norm_smul_of_nonneg (by positivity), norm_l2Basis, mul_one]; linarith
  obtain ⟨w, -, φ, hφ, hw⟩ := hcomp.isSeqCompact hu_mem
  have hdiff : Tendsto (fun k ↦ dist (u (φ (k + 1))) (u (φ k))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ dist (u (φ (k + 1))) w + dist (u (φ k)) w) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_iff_dist_tendsto_zero.mp (hw.comp (tendsto_add_atTop_nat 1))).add
          (tendsto_iff_dist_tendsto_zero.mp hw)
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle_right (u (φ (k + 1))) (u (φ k)) w).trans_eq (by ring)) h0
  have hconst : ∀ k : ℕ, dist (u (φ (k + 1))) (u (φ k)) = (r / 2) * √2 := fun k ↦ by
    have hne : φ (k + 1) ≠ φ k := (hφ (Nat.lt_succ_self k)).ne'; rw [dist_eq_norm]
    change ‖(r / 2) • l2Basis (φ (k + 1)) - (r / 2) • l2Basis (φ k)‖ = (r / 2) * √2
    rw [← smul_sub, norm_smul_of_nonneg (by positivity), norm_sub_l2Basis hne]
  have hzero : (r / 2) * √2 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr (fun k ↦ (hconst k).symm)) hdiff
  linarith [mul_pos (half_pos hr_pos) (Real.sqrt_pos.mpr two_pos)]

end L2BoundedRegularityExamples

/-! ### Approximately Shrinking Operators and Metric Projection Example -/

section ApproximatelyShrinkingExamples

/-- In a real Hilbert space, the metric projection onto any nonempty closed convex subset is
approximately shrinking. -/
theorem metricProj_isApproximatelyShrinking {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsApproximatelyShrinking (Optimization.metricProj C) := by
  refine ⟨(Optimization.lipschitzWith_one_metricProj C).isQuasiNonexpansive,
    (metricProj_fixedPoints_eq hC_ne hC_closed hC_conv).symm ▸ hC_ne, fun x _ hx_res ↦ ?_⟩
  rw [metricProj_fixedPoints_eq hC_ne hC_closed hC_conv]
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hx_res
  simpa only [dist_eq_norm, norm_sub_rev] using
    Metric.infDist_le_dist_of_mem (x := x k) (Optimization.metricProj_mem hC_ne hC_closed hC_conv _)

/-- Piecewise projection onto $\overline{B}(0, 2)$ outside $\overline{B}(0, 2)$ and onto
$\overline{B}(0, 1)$ inside $\overline{B}(0, 2)$, giving a quasi-nonexpansive operator that is
not approximately shrinking. -/
noncomputable def piecewiseBallProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : H :=
  @ite H (x ∉ Metric.closedBall 0 2) (Classical.propDecidable _)
    (Optimization.metricProj (Metric.closedBall 0 2) x)
    (Optimization.metricProj (Metric.closedBall 0 1) x)

/-- Definitional equality for `piecewiseBallProj`. -/
theorem piecewiseBallProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (piecewiseBallProj : H → H) = fun x ↦ @ite H
      (x ∉ Metric.closedBall 0 2) (Classical.propDecidable _)
      (Optimization.metricProj (Metric.closedBall 0 2) x)
      (Optimization.metricProj (Metric.closedBall 0 1) x) := rfl

/-- Pointwise evaluation formula for `piecewiseBallProj`. -/
@[simp, grind =]
theorem piecewiseBallProj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : piecewiseBallProj x = @ite H (x ∉ Metric.closedBall 0 2)
      (Classical.propDecidable _) (Optimization.metricProj (Metric.closedBall 0 2) x)
      (Optimization.metricProj (Metric.closedBall 0 1) x) := rfl

private lemma metricProj_closedBall_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} (hr : 0 < r) {x : H} (hx : r < ‖x‖) :
    Optimization.metricProj (Metric.closedBall 0 r) x = (r / ‖x‖) • x := by
  have hx_pos : 0 < ‖x‖ := hr.trans hx
  let p : H := (r / ‖x‖) • x
  have hp_mem : p ∈ Metric.closedBall (0 : H) r := by
    rw [Metric.mem_closedBall, dist_zero_right,
      norm_smul_of_nonneg (div_nonneg hr.le hx_pos.le), div_mul_cancel₀ r hx_pos.ne']
  refine ((Optimization.eq_metricProj_iff ⟨0, Metric.mem_closedBall_self hr.le⟩
    Metric.isClosed_closedBall (convex_closedBall 0 r)).mpr ⟨hp_mem, fun y hy ↦ ?_⟩).symm
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hxp : x - p = ((‖x‖ - r) / ‖x‖) • x := by
    dsimp [p]
    calc x - (r / ‖x‖) • x = (1 : ℝ) • x - (r / ‖x‖) • x := by rw [one_smul]
      _ = (1 - r / ‖x‖) • x := (sub_smul _ _ _).symm
      _ = ((‖x‖ - r) / ‖x‖) • x := by rw [one_sub_div hx_pos.ne']
  have hinner_yp : ⟪x, y - p⟫_ℝ ≤ 0 := by
    have hpp : ⟪x, p⟫_ℝ = r * ‖x‖ := by
      dsimp [p]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hx_pos.ne']
    rw [inner_sub_right, hpp]
    linarith [(real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))]
  rw [hxp, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hx.le) hx_pos.le) hinner_yp

/-- The fixed-point set of `piecewiseBallProj` is the closed unit ball $\overline{B}(0, 1)$. -/
theorem piecewiseBallProj_fixedPoints {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    Function.fixedPoints (piecewiseBallProj (H := H)) = Metric.closedBall 0 1 := by
  ext x; rw [Function.mem_fixedPoints_iff, piecewiseBallProj_apply]
  constructor
  · intro hx
    by_cases h2 : x ∉ Metric.closedBall 0 2
    · rw [ite_eq_left h2] at hx
      have hmem := Optimization.metricProj_mem ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
        Metric.isClosed_closedBall (convex_closedBall 0 2) x
      rw [hx] at hmem; exact False.elim (h2 hmem)
    · rw [ite_eq_right h2] at hx
      exact (Optimization.metricProj_eq_self_iff ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        Metric.isClosed_closedBall (convex_closedBall 0 1)).mp hx
  · intro hx
    rw [ite_eq_right (not_not.mpr (Metric.closedBall_subset_closedBall (by norm_num) hx)),
      Optimization.metricProj_eq_self hx]

/-- The piecewise ball projection operator `piecewiseBallProj` is quasi-nonexpansive. -/
theorem piecewiseBallProj_isQuasiNonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    MonotoneOperator.IsQuasiNonexpansive (piecewiseBallProj (H := H)) := by
  classical
  intro x y hy
  rw [piecewiseBallProj_fixedPoints] at hy
  rw [piecewiseBallProj_apply]
  by_cases h2 : x ∉ Metric.closedBall 0 2
  · rw [ite_eq_left h2]
    exact (Optimization.lipschitzWith_one_metricProj _).isQuasiNonexpansive x y
      (Optimization.metricProj_eq_self (Metric.closedBall_subset_closedBall (by norm_num) hy))
  · rw [ite_eq_right h2]
    exact (Optimization.lipschitzWith_one_metricProj _).isQuasiNonexpansive x y
      (Optimization.metricProj_eq_self hy)

/-- In any nontrivial real Hilbert space, `piecewiseBallProj` is not approximately shrinking. -/
theorem piecewiseBallProj_not_isApproximatelyShrinking {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ¬ IsApproximatelyShrinking (piecewiseBallProj (H := H)) := by
  intro hshrink
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let e : H := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let x : ℕ → H := fun k ↦ (2 + 1 / ((k : ℝ) + 1)) • e
  have hx_norm : ∀ k : ℕ, ‖x k‖ = 2 + 1 / ((k : ℝ) + 1) := fun k ↦ by
    dsimp only [x]; rw [norm_smul_of_nonneg (by positivity), he_norm, mul_one]
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨3, by
      rintro _ ⟨k, rfl⟩; rw [hx_norm k]
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)]⟩
  have hx_out : ∀ k : ℕ, x k ∉ Metric.closedBall 0 2 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hx_norm k]
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hproj_eq : ∀ k : ℕ, piecewiseBallProj (x k) = (2 : ℝ) • e := fun k ↦ by
    have hgt : 2 < ‖x k‖ := by
      rw [hx_norm k]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    rw [piecewiseBallProj_apply, ite_eq_left (hx_out k), metricProj_closedBall_eq_smul two_pos hgt]
    change (2 / ‖x k‖) • ((2 + 1 / ((k : ℝ) + 1)) • e) = (2 : ℝ) • e
    rw [hx_norm k, smul_smul, div_mul_cancel₀ _ (by positivity)]
  have hres : Tendsto (fun k ↦ ‖piecewiseBallProj (x k) - x k‖) atTop (𝓝 0) := by
    have heq : (fun k ↦ ‖piecewiseBallProj (x k) - x k‖) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      funext k; rw [hproj_eq k]
      change ‖(2 : ℝ) • e - (2 + 1 / ((k : ℝ) + 1)) • e‖ = 1 / ((k : ℝ) + 1)
      rw [← sub_smul, show (2 : ℝ) - (2 + 1 / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) by ring,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), he_norm, mul_one]
    rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hinf_lim := hshrink.tendsto_infDist_fixedPoints hx_bdd hres
  have hinf_ge : ∀ k : ℕ, 1 ≤ Metric.infDist (x k) (Function.fixedPoints piecewiseBallProj) :=
    fun k ↦ by
      rw [piecewiseBallProj_fixedPoints]
      refine (Metric.le_infDist ⟨0, Metric.mem_closedBall_self zero_le_one⟩).mpr fun y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy; rw [dist_eq_norm]
      have htri : ‖x k‖ ≤ ‖x k - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x k - y) y
      have h2 : 2 < ‖x k‖ := by
        rw [hx_norm k]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      linarith
  linarith [ge_of_tendsto hinf_lim (Eventually.of_forall hinf_ge)]

end ApproximatelyShrinkingExamples

/-! ### Simultaneous GDSA and Simultaneous Projection Method -/

section SimultaneousProjectionExample

private lemma sum_finOne_eq {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) (x : H) :
    (∑ t : Fin 1 → Fin m, w (t 0) • stringOp U t x) = ∑ i : Fin m, w i • U i x :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ (fun i ↦ w i • U i x) fun _ ↦ rfl

/-- For unit string lengths $q_k = 1$, full string index set $\Omega_k = \{1, \dots, m\}^{\{1\}}$,
and stationary weights $\omega_k(t) = w(t(0))$, the dynamic string-averaging operator reduces to
the simultaneous convex combination $\sum_{i} w_i U_i$. -/
theorem simPro_gdsaOp_eq {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (w : Fin m → ℝ) (k : ℕ) (x : H) :
    gdsaOp U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) k x =
      ∑ i : Fin m, w i • U i x := by
  rw [gdsaOp_apply]; exact sum_finOne_eq U w x

/-- The stationary simultaneous GDSA operator sequence is $\limsup$-admissible. -/
theorem simPro_isLimsupAdmissible {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) :
    IsLimsupAdmissible (gdsaOp U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0))) := by
  have hconst : ∀ k : ℕ,
      gdsaOp U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) k =
        fun x ↦ ∑ i : Fin m, w i • U i x := fun k ↦ funext fun x ↦ simPro_gdsaOp_eq U w k x
  rw [isLimsupAdmissible_iff]
  refine ⟨fun k ↦ ?_, fun S hS ↦ ?_⟩
  · rw [limsupSet_singleton_iff]; intro n
    exact ⟨max k n, le_max_right k n, by rw [hconst (max k n), hconst k]⟩
  · rw [limsupSet_singleton_iff] at hS; obtain ⟨k₀, -, rfl⟩ := hS 0
    exact ⟨1, zero_lt_one, fun k ↦ ⟨k, ⟨le_rfl, Nat.lt_succ_self k⟩, by rw [hconst k, hconst k₀]⟩⟩

private lemma simPro_clusterOps_eq {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) :
    clusterOps U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) =
      {fun x ↦ ∑ i : Fin m, w i • U i x} := by
  ext T; rw [mem_clusterOps_iff, mem_singleton_iff]
  constructor
  · intro h; obtain ⟨k, -, rfl⟩ := h 0; exact funext fun x ↦ simPro_gdsaOp_eq U w k x
  · rintro rfl n; exact ⟨n, le_rfl, funext fun x ↦ simPro_gdsaOp_eq U w n x⟩

private lemma simPro_clusterFixedSet_eq {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) :
    clusterFixedSet U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) =
      Function.fixedPoints (fun x ↦ ∑ i : Fin m, w i • U i x) := by
  rw [clusterFixedSet_def, simPro_clusterOps_eq]
  simp only [mem_singleton_iff, iInter_iInter_eq_left]

private lemma maxStringLen_const_one : maxStringLen (fun _ : ℕ ↦ 1) = 1 := by
  rw [maxStringLen_def, Set.range_const, csSup_singleton]

private lemma sum_finOne_weights {m : ℕ} (w : Fin m → ℝ) :
    (∑ t : Fin 1 → Fin m, w (t 0)) = ∑ i : Fin m, w i :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ w fun _ ↦ rfl

/-- Weak convergence of the general fully simultaneous GDSA method to a fixed point of the
averaged operator $\sum_i w_i U_i$. -/
theorem simPro_weak_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {w : Fin m → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1)
    (hne : (Function.fixedPoints (fun x ↦ ∑ i : Fin m, w i • U i x)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily 1 hm α - ε))
    {x : ℕ → H}
    (hx : IsGDSASeq U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) lam x) :
    ∃ z ∈ Function.fixedPoints (fun x ↦ ∑ i : Fin m, w i • U i x),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hfix := simPro_clusterFixedSet_eq U w
  have hlam' : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen (fun _ : ℕ ↦ 1)) hm α - ε) := by
    rw [maxStringLen_const_one]; exact hlam
  rw [← hfix]
  exact gdsa_weak_conv hm hα hU (fun _ ↦ le_rfl)
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ (fun _ ↦ ⟨fun _ ↦ ⟨0, hm⟩, Finset.mem_univ _⟩)
    (fun _ t _ ↦ hw_nonneg (t 0)) (fun _ ↦ by simpa only [sum_finOne_weights] using hw_sum)
    (hfix.symm ▸ hne) (simPro_isLimsupAdmissible U w) hε hlam' hx

/-- The proximity function $f(x) := \frac{1}{2} \sum_{i} w_i \|P_{C_i}(x) - x\|^2$ for the
simultaneous metric projection method. -/
noncomputable def simProjProximity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (w : Fin m → ℝ) (C : Fin m → Set H) (x : H) : ℝ :=
  (1 / 2) * ∑ i : Fin m, w i * ‖Optimization.metricProj (C i) x - x‖ ^ 2

/-- Definitional equality for `simProjProximity`. -/
theorem simProjProximity_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (w : Fin m → ℝ) (C : Fin m → Set H) :
    simProjProximity w C = fun x ↦
      (1 / 2) * ∑ i : Fin m, w i * ‖Optimization.metricProj (C i) x - x‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `simProjProximity`. -/
@[simp, grind =]
theorem simProjProximity_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (w : Fin m → ℝ) (C : Fin m → Set H) (x : H) :
    simProjProximity w C x =
      (1 / 2) * ∑ i : Fin m, w i * ‖Optimization.metricProj (C i) x - x‖ ^ 2 := rfl

/-- The fixed points of the weighted simultaneous metric projection operator
$x \mapsto \sum_i w_i P_{C_i}(x)$ coincide with the global minimizers of `simProjProximity w C`.
-/
theorem fixedPoints_simProj_eq_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ} {C : Fin m → Set H}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) {w : Fin m → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin m, w i = 1) :
    Function.fixedPoints (fun x ↦ ∑ i : Fin m, w i • Optimization.metricProj (C i) x) =
      {x | IsMinOn (simProjProximity w C) Set.univ x} := by
  ext x; rw [Function.mem_fixedPoints_iff, mem_ofPred_eq, isMinOn_univ_iff]
  let P : Fin m → H → H := fun i ↦ Optimization.metricProj (C i)
  let T : H → H := fun z ↦ ∑ i : Fin m, w i • P i z
  have hsum_sub : ∀ z : H, ∑ i : Fin m, w i • (P i z - z) = T z - z := fun z ↦ by
    simp only [T, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  constructor
  · intro hx y
    change simProjProximity w C x ≤ simProjProximity w C y
    rw [simProjProximity_apply, simProjProximity_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpt : ∀ i : Fin m, ‖P i x - x‖ ^ 2 ≤
        ‖P i y - y‖ ^ 2 + 2 * ⟪P i x - x, y - x⟫_ℝ := fun i ↦ by
      have hvi := Optimization.inner_sub_metricProj_le_zero (hC_ne i) (hC_closed i) (hC_conv i) x
        (Optimization.metricProj_mem (hC_ne i) (hC_closed i) (hC_conv i) y)
      rw [show P i y - y = (P i x - x) + ((P i y - P i x) - (y - x)) by abel,
        norm_add_sq_real, inner_sub_right]
      have hflip : ⟪P i x - x, P i y - P i x⟫_ℝ = -⟪x - P i x, P i y - P i x⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      linarith [sq_nonneg ‖(P i y - P i x) - (y - x)‖]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ)
      fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hw_nonneg i)
    have hinner_zero : ∑ i : Fin m, w i * (2 * ⟪P i x - x, y - x⟫_ℝ) = 0 := by
      have hlin : ∑ i : Fin m, w i * (2 * ⟪P i x - x, y - x⟫_ℝ) =
          2 * ⟪∑ i : Fin m, w i • (P i x - x), y - x⟫_ℝ := by
        rw [sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
      rw [hlin, hsum_sub x, show T x - x = 0 from sub_eq_zero.mpr hx, inner_zero_left, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib, hinner_zero, add_zero] at hsum_le
    exact hsum_le
  · intro hmin
    let y : H := T x
    have hle := hmin y; rw [simProjProximity_apply, simProjProximity_apply] at hle
    have hproj_le : ∀ i : Fin m, ‖P i y - y‖ ^ 2 ≤ ‖P i x - y‖ ^ 2 := fun i ↦ by
      have hvi := Optimization.inner_sub_metricProj_le_zero (hC_ne i) (hC_closed i) (hC_conv i) y
        (Optimization.metricProj_mem (hC_ne i) (hC_closed i) (hC_conv i) x)
      calc ‖P i y - y‖ ^ 2 = ‖y - P i y‖ ^ 2 := by rw [norm_sub_rev]
        _ ≤ ‖P i x - P i y‖ ^ 2 - 2 * ⟪P i x - P i y, y - P i y⟫_ℝ + ‖y - P i y‖ ^ 2 := by
            rw [real_inner_comm] at hvi; linarith [sq_nonneg ‖P i x - P i y‖]
        _ = ‖(P i x - P i y) - (y - P i y)‖ ^ 2 := (norm_sub_sq_real _ _).symm
        _ = ‖P i x - y‖ ^ 2 := by rw [show (P i x - P i y) - (y - P i y) = P i x - y by abel]
    have hsum_proj := Finset.sum_le_sum (s := Finset.univ)
      fun i _ ↦ mul_le_mul_of_nonneg_left (hproj_le i) (hw_nonneg i)
    have hsum_expand : ∑ i : Fin m, w i * ‖P i x - y‖ ^ 2 =
        (∑ i : Fin m, w i * ‖P i x - x‖ ^ 2) - ‖y - x‖ ^ 2 := by
      have hterm : ∀ i : Fin m, w i * ‖P i x - y‖ ^ 2 =
          w i * ‖P i x - x‖ ^ 2 - 2 * ⟪w i • (P i x - x), y - x⟫_ℝ + w i * ‖y - x‖ ^ 2 :=
        fun i ↦ by
          rw [show P i x - y = (P i x - x) - (y - x) by abel, norm_sub_sq_real,
            real_inner_smul_left]; ring
      calc ∑ i : Fin m, w i * ‖P i x - y‖ ^ 2
          = (∑ i : Fin m, w i * ‖P i x - x‖ ^ 2) - 2 * ⟪∑ i : Fin m, w i • (P i x - x), y - x⟫_ℝ
              + (∑ i : Fin m, w i) * ‖y - x‖ ^ 2 := by
            simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul, sum_inner]
        _ = (∑ i : Fin m, w i * ‖P i x - x‖ ^ 2) - ‖y - x‖ ^ 2 := by
            rw [hsum_sub x, hw_sum, one_mul]; change _ - 2 * ⟪y - x, y - x⟫_ℝ + ‖y - x‖ ^ 2 = _
            rw [real_inner_self_eq_norm_sq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - x)]))

/-- Weak convergence of the simultaneous metric projection method to a global minimizer of the
proximity function `simProjProximity w C`. -/
theorem simProj_weak_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {C : Fin m → Set H} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    {w : Fin m → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1)
    (hne : ({x | IsMinOn (simProjProximity w C) Set.univ x}).Nonempty)
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    {x : ℕ → H} (hx : IsGDSASeq (fun i ↦ Optimization.metricProj (C i))
      (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) lam x) :
    ∃ z, IsMinOn (simProjProximity w C) Set.univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp at hw_sum
  let U : Fin m → H → H := fun i ↦ Optimization.metricProj (C i)
  have hU : ∀ i : Fin m, IsRelaxedFirmlyNonexpansive 1 (U i) := fun i ↦
    ⟨by norm_num, U i, metricProj_isFirmlyNonexpansive (C i), (krasnoselskiiAvg_one (U i)).symm⟩
  have hfix := fixedPoints_simProj_eq_isMinOn hC_ne hC_closed hC_conv hw_nonneg hw_sum
  have hrho : rhoFamily 1 hm (fun _ : Fin m ↦ (1 : ℝ)) = 1 :=
    gdsa_rhoFamily_eq_one hm zero_lt_one fun _ ↦ by norm_num
  have hlam' : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily 1 hm (fun _ : Fin m ↦ (1 : ℝ)) - ε) := by
    rw [hrho]; intro k; simpa only [show (1 : ℝ) + 1 - ε = 2 - ε by ring] using hlam k
  obtain ⟨z, hz_mem, hz_lim⟩ := simPro_weak_conv hm (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) hU
    hw_nonneg hw_sum (hfix ▸ hne) hε hlam' hx
  rw [hfix] at hz_mem; exact ⟨z, hz_mem, hz_lim⟩

/-- Strong convergence of the simultaneous metric projection method to a global minimizer of
`simProjProximity w C` whenever the averaged projection operator is approximately shrinking. -/
theorem simProj_strong_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {C : Fin m → Set H} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    {w : Fin m → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1)
    (hne : ({x | IsMinOn (simProjProximity w C) Set.univ x}).Nonempty)
    (hshrink : IsApproximatelyShrinking
      (fun x ↦ ∑ i : Fin m, w i • Optimization.metricProj (C i) x))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    {x : ℕ → H} (hx : IsGDSASeq (fun i ↦ Optimization.metricProj (C i))
      (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) lam x) :
    ∃ z, IsMinOn (simProjProximity w C) Set.univ z ∧ Tendsto x atTop (𝓝 z) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp at hw_sum
  let U : Fin m → H → H := fun i ↦ Optimization.metricProj (C i)
  have hU : ∀ i : Fin m, IsRelaxedFirmlyNonexpansive 1 (U i) := fun i ↦
    ⟨by norm_num, U i, metricProj_isFirmlyNonexpansive (C i), (krasnoselskiiAvg_one (U i)).symm⟩
  have hcl_ops := simPro_clusterOps_eq U w
  have hcl_fix : clusterFixedSet U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)) =
      {z | IsMinOn (simProjProximity w C) Set.univ z} := by
    rw [simPro_clusterFixedSet_eq]
    exact fixedPoints_simProj_eq_isMinOn hC_ne hC_closed hC_conv hw_nonneg hw_sum
  have hsub : Subsingleton
      (clusterOps U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0))) :=
    ⟨fun a b ↦ Subtype.ext ((mem_singleton_iff.mp (Eq.mp (congrArg (a.1 ∈ ·) hcl_ops) a.2)).trans
      (mem_singleton_iff.mp (Eq.mp (congrArg (b.1 ∈ ·) hcl_ops) b.2)).symm)⟩
  have : Nonempty (clusterOps U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0))) :=
    ⟨⟨_, hcl_ops ▸ mem_singleton _⟩⟩
  have hshrink' : ∀ T : clusterOps U (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ t ↦ w (t 0)),
      IsApproximatelyShrinking T.1 := fun T ↦ by
    rwa [mem_singleton_iff.mp (Eq.mp (congrArg (T.1 ∈ ·) hcl_ops) T.2)]
  have hrho : rhoFamily (maxStringLen (fun _ : ℕ ↦ 1)) hm (fun _ : Fin m ↦ (1 : ℝ)) = 1 := by
    rw [maxStringLen_const_one]; exact gdsa_rhoFamily_eq_one hm zero_lt_one fun _ ↦ by norm_num
  have hlam' : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen (fun _ : ℕ ↦ 1)) hm
      (fun _ : Fin m ↦ (1 : ℝ)) - ε) := by
    rw [hrho]; intro k; simpa only [show (1 : ℝ) + 1 - ε = 2 - ε by ring] using hlam k
  obtain ⟨z, hz_mem, hz_lim⟩ :=
    gdsa_strong_conv hm (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) hU (fun _ ↦ le_rfl)
      ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ (fun _ ↦ ⟨fun _ ↦ ⟨0, hm⟩, Finset.mem_univ _⟩)
      (fun _ t _ ↦ hw_nonneg (t 0)) (fun _ ↦ by simpa only [sum_finOne_weights] using hw_sum)
      (hcl_fix.symm ▸ hne) (simPro_isLimsupAdmissible U w) hε hlam' hshrink'
      (isBoundedlyRegular_of_subsingleton fun T ↦ (hshrink' T).2.1) hx
  rw [hcl_fix] at hz_mem; exact ⟨z, hz_mem, hz_lim⟩

end SimultaneousProjectionExample

/-! ### Inconsistent Two-Line Witness and Strict Fejér Counterexample -/

section InconsistentWitnessAndCounterexample

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The upper horizontal line $\{x \in \mathbb{R}^2 \mid x_1 = 1\}$. -/
def lineUpper : Set E2 := {x : E2 | x 1 = 1}

/-- Definitional equality for `lineUpper`. -/
theorem lineUpper_def : lineUpper = {x : E2 | x 1 = 1} := rfl

/-- Membership characterization for `lineUpper`. -/
@[simp, grind =]
theorem mem_lineUpper_iff {x : E2} : x ∈ lineUpper ↔ x 1 = 1 := Iff.rfl

/-- The lower horizontal line $\{x \in \mathbb{R}^2 \mid x_1 = -1\}$. -/
def lineLower : Set E2 := {x : E2 | x 1 = -1}

/-- Definitional equality for `lineLower`. -/
theorem lineLower_def : lineLower = {x : E2 | x 1 = -1} := rfl

/-- Membership characterization for `lineLower`. -/
@[simp, grind =]
theorem mem_lineLower_iff {x : E2} : x ∈ lineLower ↔ x 1 = -1 := Iff.rfl

/-- The two-operator metric projection family onto the disjoint parallel lines `lineUpper` ($i = 0$)
and `lineLower` ($i = 1$). -/
noncomputable def U_lines (i : Fin 2) (x : E2) : E2 :=
  Optimization.metricProj (if i = 0 then lineUpper else lineLower) x

/-- Definitional equality for `U_lines`. -/
theorem U_lines_def (i : Fin 2) :
    U_lines i = fun x ↦ Optimization.metricProj (if i = 0 then lineUpper else lineLower) x := rfl

/-- Pointwise evaluation formula for `U_lines`. -/
@[simp, grind =]
theorem U_lines_apply (i : Fin 2) (x : E2) :
    U_lines i x = Optimization.metricProj (if i = 0 then lineUpper else lineLower) x := rfl

/-- `lineUpper` is nonempty. -/
theorem lineUpper_nonempty : lineUpper.Nonempty := ⟨!₂[0, 1], rfl⟩

/-- `lineUpper` is closed in `E2`. -/
theorem lineUpper_isClosed : IsClosed lineUpper :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

/-- `lineUpper` is convex in `E2`. -/
theorem lineUpper_convex : Convex ℝ lineUpper := fun x hx y hy a b _ _ hab ↦ by
  rw [mem_lineUpper_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy, mul_one]; exact hab

/-- `lineLower` is nonempty. -/
theorem lineLower_nonempty : lineLower.Nonempty := ⟨!₂[0, -1], rfl⟩

/-- `lineLower` is closed in `E2`. -/
theorem lineLower_isClosed : IsClosed lineLower :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

/-- `lineLower` is convex in `E2`. -/
theorem lineLower_convex : Convex ℝ lineLower := fun x hx y hy a b _ _ hab ↦ by
  rw [mem_lineLower_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy, mul_neg_one]; linarith

private lemma metricProj_lineUpper_eq (x : E2) :
    Optimization.metricProj lineUpper x = !₂[x 0, 1] := by
  refine ((Optimization.eq_metricProj_iff lineUpper_nonempty lineUpper_isClosed
    lineUpper_convex).mpr ⟨rfl, fun y hy ↦ ?_⟩).symm
  rw [mem_lineUpper_iff] at hy; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hy]

private lemma metricProj_lineLower_eq (x : E2) :
    Optimization.metricProj lineLower x = !₂[x 0, -1] := by
  refine ((Optimization.eq_metricProj_iff lineLower_nonempty lineLower_isClosed
    lineLower_convex).mpr ⟨rfl, fun y hy ↦ ?_⟩).symm
  rw [mem_lineLower_iff] at hy; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hy]

/-- The fixed-point sets of `U_lines 0` and `U_lines 1` are disjoint, making the two-line
feasibility problem genuinely inconsistent. -/
theorem disjoint_fixedPoints_U_lines :
    Function.fixedPoints (U_lines 0) ∩ Function.fixedPoints (U_lines 1) = ∅ := by
  ext x; simp only [mem_inter_iff, Function.mem_fixedPoints_iff, U_lines_apply, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, mem_empty_iff_false, iff_false]
  intro ⟨h0, h1⟩
  have hx0 := (Optimization.metricProj_eq_self_iff lineUpper_nonempty lineUpper_isClosed
    lineUpper_convex).mp h0
  have hx1 := (Optimization.metricProj_eq_self_iff lineLower_nonempty lineLower_isClosed
    lineLower_convex).mp h1
  rw [mem_lineUpper_iff] at hx0; rw [mem_lineLower_iff] at hx1; linarith

/-- Each operator `U_lines i` is $1$-relaxed firmly nonexpansive. -/
theorem U_lines_isRelaxedFirmlyNonexpansive (i : Fin 2) :
    IsRelaxedFirmlyNonexpansive 1 (U_lines i) :=
  ⟨by norm_num, U_lines i, metricProj_isFirmlyNonexpansive _, (krasnoselskiiAvg_one _).symm⟩

private lemma norm_xAxis_point {r : ℝ} (hr : 0 ≤ r) : ‖(!₂[r, 0] : E2)‖ = r := by
  have hsq : ‖(!₂[r, 0] : E2)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr]

private lemma phiSq0_convex_cont :
    ConvexOn ℝ Set.univ (fun x : E2 ↦ (x 0) ^ 2) ∧ Continuous (fun x : E2 ↦ (x 0) ^ 2) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
      a * b * (x 0 - y 0) ^ 2 := by
    calc a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2
        = (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - (a * x 0 + b * y 0) ^ 2 := by
            rw [hab, one_mul]
      _ = a * b * (x 0 - y 0) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]

private lemma hilbertSubdiff_phiSq0_eq (x : E2) :
    Optimization.hilbertSubdiff (fun z : E2 ↦ (z 0) ^ 2) x = {!₂[2 * x 0, 0]} := by
  ext v; rw [Optimization.mem_hilbertSubdiff_iff, mem_singleton_iff]
  constructor
  · intro hv
    have htest := hv (x + !₂[(v 0 - 2 * x 0) / 2, v 1])
    rw [PiLp.inner_apply, Fin.sum_univ_two] at htest
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at htest
    have hsq : ((v 0 - 2 * x 0) / 2) ^ 2 + (v 1) ^ 2 ≤ 0 := by linarith
    ext i; fin_cases i
    · simp; nlinarith [sq_nonneg (v 1)]
    · simp; nlinarith [sq_nonneg ((v 0 - 2 * x 0) / 2)]
  · rintro rfl y; rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (y 0 - x 0)]

private lemma twoLine_isSupGDSASeq {ω : ℕ → (Fin 1 → Fin 2) → ℝ} {y : ℕ → E2}
    (hy_pos : ∀ k, 0 < y k 0)
    (hy_step : ∀ k, y (k + 1) = gdsaOp U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω k
        (y k + (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) • !₂[-1, 0])) :
    IsSupGDSASeq U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω (fun x ↦ (x 0) ^ 2)
      (fun _ ↦ 1) (fun k _ ↦ (2 : ℝ) ^ (-(2 * (k : ℤ) + 4))) (fun _ ↦ 1) y := by
  classical
  refine ⟨fun k _ ↦ !₂[2 * y k 0, 0], fun _ _ ↦ !₂[-1, 0], fun k n ↦ ?_, fun k ↦ ?_⟩
  · fin_cases n; simp only [supPrefix_zero, add_zero]
    have hs_mem : !₂[2 * y k 0, 0] ∈
        Optimization.hilbertSubdiff (fun z : E2 ↦ (z 0) ^ 2) (y k) := by
      rw [hilbertSubdiff_phiSq0_eq, mem_singleton_iff]
    refine ⟨hs_mem, ?_⟩
    have hnot0 : (0 : E2) ∉ Optimization.hilbertSubdiff (fun z : E2 ↦ (z 0) ^ 2) (y k) := by
      rw [hilbertSubdiff_phiSq0_eq, mem_singleton_iff]; intro h0
      have h0' := congrFun (congrArg WithLp.ofLp h0) 0
      simp only [PiLp.zero_apply, Matrix.cons_val_zero] at h0'; linarith [hy_pos k]
    rw [ite_eq_right hnot0, norm_xAxis_point (by linarith [hy_pos k])]
    have hne : y k 0 ≠ 0 := (hy_pos k).ne'
    ext i; fin_cases i
    · dsimp; simp; field_simp
    · dsimp; simp
  · rw [Fin.sum_univ_one, krasnoselskiiAvg_one]; exact hy_step k

private lemma x0_seq_formula (k : ℕ) :
    1 - (1 - (1 / 4 : ℝ) ^ k) / 12 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) =
      1 - (1 - (1 / 4 : ℝ) ^ (k + 1)) / 12 := by
  have hzpow : (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [show -(2 * (k : ℤ) + 4) = -((2 * k + 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, show (2 : ℝ) ^ 4 = 16 by norm_num,
      mul_inv, ← inv_pow, ← one_div, ← one_div]
    ring
  rw [hzpow]; ring

private lemma x0_seq_gt_half (k : ℕ) : (1 / 2 : ℝ) < 1 - (1 - (1 / 4 : ℝ) ^ k) / 12 := by
  have h1 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  have h2 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  linarith

private lemma beta_summable :
    Summable (fun k : ℕ ↦ ∑ _n : Fin 1, (2 : ℝ) ^ (-(2 * (k : ℤ) + 4))) := by
  have heq : (fun k : ℕ ↦ ∑ _n : Fin 1, (2 : ℝ) ^ (-(2 * (k : ℤ) + 4))) =
      fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := funext fun k ↦ by
    rw [Finset.sum_const, Finset.card_fin, one_smul,
      show -(2 * (k : ℤ) + 4) = -((2 * k + 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, show (2 : ℝ) ^ 4 = 16 by norm_num,
      mul_inv, ← inv_pow, ← one_div, ← one_div]
    ring
  rw [heq]; exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (1 / 16)

private lemma x0_seq_tendsto :
    Tendsto (fun k : ℕ ↦ 1 - (1 - (1 / 4 : ℝ) ^ k) / 12) atTop (𝓝 (11 / 12)) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const 12) using 1
  norm_num

private lemma gdsaOp_U_lines_half (k : ℕ) (x : E2) :
    gdsaOp U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) (fun _ _ ↦ (1 / 2 : ℝ)) k x =
      !₂[x 0, 0] := by
  rw [simPro_gdsaOp_eq U_lines (fun _ ↦ 1 / 2) k x, Fin.sum_univ_two]
  simp only [U_lines_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    metricProj_lineUpper_eq, metricProj_lineLower_eq]
  ext i; fin_cases i <;> simp; ring

private lemma twoLine_clusterFixedSet_eq {ω : ℕ → (Fin 1 → Fin 2) → ℝ}
    (hcl : clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω =
      {fun z : E2 ↦ !₂[z 0, 0]}) :
    clusterFixedSet U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω = {z : E2 | z 1 = 0} := by
  rw [clusterFixedSet_def, hcl]; simp only [mem_singleton_iff, iInter_iInter_eq_left]
  ext z; rw [Function.mem_fixedPoints_iff, mem_ofPred_eq]
  refine ⟨fun hz ↦ by simpa using (congrFun (congrArg WithLp.ofLp hz) 1).symm, fun hz ↦ ?_⟩
  ext i; fin_cases i
  · exact rfl
  · simpa using hz.symm

private lemma twoLine_constrainedMinSet_eq {ω : ℕ → (Fin 1 → Fin 2) → ℝ}
    (hcl_fix : clusterFixedSet U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω =
      {z : E2 | z 1 = 0}) :
    constrainedMinSet (clusterFixedSet U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω)
      (fun z : E2 ↦ (z 0) ^ 2) = {0} := by
  rw [hcl_fix]; ext z; rw [mem_constrainedMinSet_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hz1, hzmin⟩
    have hz0sq : (z 0) ^ 2 ≤ 0 := by simpa using hzmin 0 rfl
    have hz0 : z 0 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [hz0, hz1]
  · rintro rfl; exact ⟨rfl, fun z _ ↦ by simpa using sq_nonneg (z 0)⟩

private lemma twoLine_shrink_and_breg {ω : ℕ → (Fin 1 → Fin 2) → ℝ}
    (hcl : clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω =
      {fun z : E2 ↦ !₂[z 0, 0]}) :
    (∀ T : clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω,
      IsApproximatelyShrinking T.1) ∧
    IsBoundedlyRegular (fun T : clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω ↦
      Function.fixedPoints T.1) := by
  have hsub : Subsingleton (clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω) :=
    ⟨fun a b ↦ Subtype.ext ((mem_singleton_iff.mp (Eq.mp (congrArg (a.1 ∈ ·) hcl) a.2)).trans
      (mem_singleton_iff.mp (Eq.mp (congrArg (b.1 ∈ ·) hcl) b.2)).symm)⟩
  have hne : ({z : E2 | z 1 = 0}).Nonempty := ⟨0, rfl⟩
  have hcl_set : IsClosed {z : E2 | z 1 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hconv : Convex ℝ {z : E2 | z 1 = 0} := fun a ha b hb s t _ _ _ ↦ by
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb]; ring
  have hproj : (fun x : E2 ↦ !₂[x 0, 0]) = Optimization.metricProj {z : E2 | z 1 = 0} := by
    funext x; rw [Optimization.eq_metricProj_iff hne hcl_set hconv]
    refine ⟨rfl, fun y hy ↦ ?_⟩
    rw [mem_ofPred_eq] at hy; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hy]
  have : Nonempty (clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω) :=
    ⟨⟨_, hcl ▸ mem_singleton _⟩⟩
  have hsh : ∀ T : clusterOps U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω,
      IsApproximatelyShrinking T.1 := fun T ↦ by
    rw [mem_singleton_iff.mp (Eq.mp (congrArg (T.1 ∈ ·) hcl) T.2), hproj]
    exact metricProj_isApproximatelyShrinking hne hcl_set hconv
  exact ⟨hsh, isBoundedlyRegular_of_subsingleton fun T ↦ (hsh T).2.1⟩

private lemma twoLine_lam_mem :
    ∀ _k : ℕ, (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ)
      (1 + rhoFamily (maxStringLen (fun _ : ℕ ↦ 1)) Nat.two_pos
        (fun _ : Fin 2 ↦ (1 : ℝ)) - 1 / 2) := by
  have hrho : rhoFamily (maxStringLen (fun _ : ℕ ↦ 1)) Nat.two_pos
      (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    rw [maxStringLen_const_one]
    exact gdsa_rhoFamily_eq_one Nat.two_pos zero_lt_one fun _ ↦ by norm_num
  rw [hrho]; intro _; norm_num

private lemma twoLine_not_min {C : Set E2}
    (hcmin : constrainedMinSet C (fun z : E2 ↦ (z 0) ^ 2) = {0}) :
    !₂[(11 / 12 : ℝ), 0] ∉ constrainedMinSet C (fun z : E2 ↦ (z 0) ^ 2) := by
  rw [hcmin, mem_singleton_iff]; intro h0
  have h0' := congrFun (congrArg WithLp.ofLp h0) 0; norm_num at h0'

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the inconsistent
two-line projection problem, simultaneously satisfying all hypotheses of `gdsa_weak_conv`,
`gdsa_strong_conv`, `supGDSA_weak_conv`, `supGDSA_strong_conv`,
`supGDSA_admissible_strong_alternatives`, and `supGDSA_strict_fejer_alternatives` and realizing
alternative (ii) with strict Fejér monotonicity toward `C_min = {0}`. -/
theorem inconsistent_gdsa_sup_joint_witness :
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let q : ℕ → ℕ := fun _ ↦ 1
    let Ω : ∀ k, Finset (Fin (q k) → Fin 2) := fun _ ↦ Finset.univ
    let ω : ∀ k, (Fin (q k) → Fin 2) → ℝ := fun _ _ ↦ 1 / 2
    let φ : E2 → ℝ := fun x ↦ (x 0) ^ 2
    let N : ℕ → ℕ := fun _ ↦ 1
    let β : ∀ k, Fin (N k) → ℝ := fun k _ ↦ (2 : ℝ) ^ (-(2 * (k : ℤ) + 4))
    let lam : ℕ → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 2
    let y₀ : E2 := !₂[1, 0]
    ∃ x y : ℕ → E2,
      Function.fixedPoints (U_lines 0) ∩ Function.fixedPoints (U_lines 1) = ∅ ∧
      IsFit 2 (Finset.univ : Finset (Fin 1 → Fin 2)) ∧
      (∀ i, α i ∈ Set.Ioc (0 : ℝ) 2) ∧
      (∀ i, IsRelaxedFirmlyNonexpansive (α i) (U_lines i)) ∧
      ((∀ k, 1 ≤ q k) ∧ BddAbove (Set.range q)) ∧
      (∀ k, (Ω k).Nonempty) ∧
      ((∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) ∧ (∀ k, ∑ t ∈ Ω k, ω k t = 1)) ∧
      (clusterFixedSet U_lines q Ω ω).Nonempty ∧
      IsLimsupAdmissible (gdsaOp U_lines q Ω ω) ∧
      0 < ε ∧
      (∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) Nat.two_pos α - ε)) ∧
      (∀ T : clusterOps U_lines q Ω ω, IsApproximatelyShrinking T.1) ∧
      IsBoundedlyRegular (fun T : clusterOps U_lines q Ω ω ↦ Function.fixedPoints T.1) ∧
      (ConvexOn ℝ Set.univ φ ∧ Continuous φ) ∧
      ((∀ k, 1 ≤ N k) ∧ (∀ k (n : Fin (N k)), 0 < β k n) ∧
        Summable (fun k ↦ ∑ n : Fin (N k), β k n)) ∧
      clusterOps U_lines q Ω ω = {fun z : E2 ↦ !₂[z 0, 0]} ∧
      clusterFixedSet U_lines q Ω ω = {z : E2 | z 1 = 0} ∧
      constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ = {0} ∧
      (∃ k₁ : ℕ, ∀ k ≥ k₁,
        clusterFixedSet U_lines q Ω ω ⊆ Function.fixedPoints (gdsaOp U_lines q Ω ω k)) ∧
      x 0 = y₀ ∧ IsGDSASeq U_lines q Ω ω lam x ∧
      y 0 = y₀ ∧ IsSupGDSASeq U_lines q Ω ω φ N β lam y ∧
      Tendsto y atTop (𝓝 !₂[11 / 12, 0]) ∧
      !₂[11 / 12, 0] ∈ clusterFixedSet U_lines q Ω ω ∧
      !₂[11 / 12, 0] ∉ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ ∧
      IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ) y ∧
      (∃ z ∈ clusterFixedSet U_lines q Ω ω,
        Tendsto (fun k ↦ toWeakSpace ℝ E2 (x k)) atTop (𝓝 (toWeakSpace ℝ E2 z))) ∧
      (∃ z ∈ clusterFixedSet U_lines q Ω ω, Tendsto x atTop (𝓝 z)) ∧
      (∃ z ∈ clusterFixedSet U_lines q Ω ω,
        Tendsto (fun k ↦ toWeakSpace ℝ E2 (y k)) atTop (𝓝 (toWeakSpace ℝ E2 z))) ∧
      (∃ z ∈ clusterFixedSet U_lines q Ω ω, Tendsto y atTop (𝓝 z)) ∧
      (∃ y_star ∈ clusterFixedSet U_lines q Ω ω, Tendsto y atTop (𝓝 y_star) ∧
        Xor (y_star ∈ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ)
          (y_star ∉ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ ∧
            ∃ k₀ : ℕ,
              IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ)
                (fun k ↦ y (k₀ + k)) ∧
              ∃ u : ℕ → ℝ, (∀ k ≥ k₀, 0 < u k) ∧
                ∀ z ∈ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ, ∀ k ≥ k₀,
                  ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 - u k)) ∧
      Xor (!₂[11 / 12, 0] ∈ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ)
        (!₂[11 / 12, 0] ∉ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ ∧
          ∃ k₀ : ℕ,
            IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ)
              (fun k ↦ y (k₀ + k)) ∧
            ∃ u : ℕ → ℝ, (∀ k ≥ k₀, 0 < u k) ∧
              ∀ z ∈ constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ, ∀ k ≥ k₀,
                ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 - u k) := by
  intro α q Ω ω φ N β lam ε y₀
  let x : ℕ → E2 := fun _ ↦ y₀
  let y : ℕ → E2 := fun k ↦ !₂[1 - (1 - (1 / 4 : ℝ) ^ k) / 12, 0]
  have hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2 := fun _ ↦ ⟨zero_lt_one, by norm_num⟩
  have hU := U_lines_isRelaxedFirmlyNonexpansive
  have hq_pos : ∀ k, 1 ≤ q k := fun _ ↦ le_rfl
  have hq_bdd : BddAbove (Set.range q) := ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hΩ_ne : ∀ k, (Ω k).Nonempty := fun _ ↦ ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  have hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t := fun _ _ _ ↦ by norm_num [ω]
  have hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1 := fun k ↦ by
    simp only [ω, Ω, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  have hw_eq : ω = fun _ t ↦ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (t 0) := rfl
  have hcl_ops : clusterOps U_lines q Ω ω = {fun z : E2 ↦ !₂[z 0, 0]} := by
    rw [hw_eq, simPro_clusterOps_eq U_lines (fun _ ↦ 1 / 2)]; ext T; simp only [mem_singleton_iff]
    constructor <;> rintro rfl <;> funext z
    · rw [← simPro_gdsaOp_eq U_lines (fun _ ↦ 1 / 2) 0 z]; exact gdsaOp_U_lines_half 0 z
    · rw [← simPro_gdsaOp_eq U_lines (fun _ ↦ 1 / 2) 0 z]; exact (gdsaOp_U_lines_half 0 z).symm
  have hcl_fix := twoLine_clusterFixedSet_eq hcl_ops
  have hne : (clusterFixedSet U_lines q Ω ω).Nonempty := ⟨0, by rw [hcl_fix]; rfl⟩
  have hadm := simPro_isLimsupAdmissible U_lines (fun _ ↦ 1 / 2)
  have hε : 0 < ε := by norm_num [ε]
  have hlam := twoLine_lam_mem
  obtain ⟨hshrink, hbreg⟩ := twoLine_shrink_and_breg hcl_ops
  have hN : ∀ k, 1 ≤ N k := fun _ ↦ le_rfl
  have hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n := fun k _ ↦ by dsimp [β]; positivity
  have hβ_sum := beta_summable
  have hcmin := twoLine_constrainedMinSet_eq hcl_fix
  have htail_fix : ∃ k₁ : ℕ, ∀ k ≥ k₁,
      clusterFixedSet U_lines q Ω ω ⊆ Function.fixedPoints (gdsaOp U_lines q Ω ω k) :=
    ⟨0, fun k _ z hz ↦ by
      rw [hcl_fix, mem_ofPred_eq] at hz
      rw [Function.mem_fixedPoints_iff, gdsaOp_U_lines_half]; ext i; fin_cases i <;> simp [hz]⟩
  have hx_seq : IsGDSASeq U_lines q Ω ω lam x := fun k ↦ by
    change y₀ = y₀ + (1 : ℝ) • (gdsaOp U_lines q Ω ω k y₀ - y₀)
    rw [gdsaOp_U_lines_half]; ext i; fin_cases i <;> simp [y₀]
  have hy_seq : IsSupGDSASeq U_lines q Ω ω φ N β lam y :=
    twoLine_isSupGDSASeq (fun k ↦ by
      change 0 < 1 - (1 - (1 / 4 : ℝ) ^ k) / 12; linarith [x0_seq_gt_half k]) fun k ↦ by
      rw [gdsaOp_U_lines_half]; ext i; fin_cases i
      · change 1 - (1 - (1 / 4 : ℝ) ^ (k + 1)) / 12 =
            1 - (1 - (1 / 4 : ℝ) ^ k) / 12 + (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) * (-1)
        linarith [x0_seq_formula k]
      · simp [y]
  have hy_lim : Tendsto y atTop (𝓝 !₂[11 / 12, 0]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using x0_seq_tendsto
    · simp
  have hyC : !₂[(11 / 12 : ℝ), 0] ∈ clusterFixedSet U_lines q Ω ω := by
    rw [hcl_fix, mem_ofPred_eq]; rfl
  have hy_fejer :
      IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U_lines q Ω ω) φ) y := by
    rw [hcmin]; rintro z hz k; rw [mem_singleton_iff] at hz; subst hz; rw [sub_zero, sub_zero]
    rw [show y (k + 1) = !₂[1 - (1 - (1 / 4 : ℝ) ^ (k + 1)) / 12, 0] from rfl,
      show y k = !₂[1 - (1 - (1 / 4 : ℝ) ^ k) / 12, 0] from rfl,
      norm_xAxis_point (by linarith [x0_seq_gt_half (k + 1)]),
      norm_xAxis_point (by linarith [x0_seq_gt_half k]), pow_succ]
    linarith [show 0 < (1 / 4 : ℝ) ^ k by positivity]
  exact ⟨x, y, disjoint_fixedPoints_U_lines, fun i ↦ ⟨fun _ ↦ i, Finset.mem_univ _, 0, rfl⟩,
    hα, hU, ⟨hq_pos, hq_bdd⟩, hΩ_ne, ⟨hω_nonneg, hω_sum⟩, hne, hadm, hε, hlam, hshrink, hbreg,
    phiSq0_convex_cont, ⟨hN, hβ_pos, hβ_sum⟩, hcl_ops, hcl_fix, hcmin, htail_fix, rfl, hx_seq,
    by ext i; fin_cases i <;> simp [y, y₀], hy_seq, hy_lim, hyC, twoLine_not_min hcmin, hy_fejer,
    gdsa_weak_conv Nat.two_pos hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam hx_seq,
    gdsa_strong_conv Nat.two_pos hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam
      hshrink hbreg hx_seq,
    supGDSA_weak_conv Nat.two_pos hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam
      hN hβ_pos hβ_sum hy_seq,
    supGDSA_strong_conv Nat.two_pos hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam
      hshrink hbreg hN hβ_pos hβ_sum hy_seq,
    supGDSA_admissible_strong_alternatives Nat.two_pos hα hU hq_pos hq_bdd hΩ_ne hω_nonneg
      hω_sum phiSq0_convex_cont.2 hne hadm hN hβ_pos hβ_sum hε hlam hshrink hbreg hy_seq,
    supGDSA_strict_fejer_alternatives Nat.two_pos hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum
      phiSq0_convex_cont.2 hN hβ_pos hβ_sum hε hlam hy_seq hyC hy_lim htail_fix⟩

/-- Weight sequence on `Fin 1 → Fin 2` alternating between equal weights `1 / 2` on odd steps and
asymmetric positive weights `1 / 2 ± 2^(-(k/2 + 2))` on even steps. -/
noncomputable def ω_ce (k : ℕ) (t : Fin 1 → Fin 2) : ℝ :=
  if Even k then if t 0 = 0 then 1 / 2 + (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 2)
    else 1 / 2 - (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 2) else 1 / 2

/-- Definitional equality for `ω_ce`. -/
theorem ω_ce_def (k : ℕ) :
    ω_ce k = fun t : Fin 1 → Fin 2 ↦ if Even k then if t 0 = 0 then
      1 / 2 + (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 2) else
      1 / 2 - (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 2) else 1 / 2 := rfl

/-- Pointwise evaluation formula for `ω_ce`. -/
@[simp, grind =]
theorem ω_ce_apply (k : ℕ) (t : Fin 1 → Fin 2) :
    ω_ce k t = if Even k then if t 0 = 0 then
      1 / 2 + (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 2) else
      1 / 2 - (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 2) else 1 / 2 := rfl

private lemma two_zpow_bound (n : ℕ) :
    0 < (2 : ℝ) ^ (-(n : ℤ) - 2) ∧ (2 : ℝ) ^ (-(n : ℤ) - 2) ≤ 1 / 4 := by
  have heq : (2 : ℝ) ^ (-(n : ℤ) - 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    rw [show -(n : ℤ) - 2 = -((n + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_add,
      show (2 : ℝ) ^ 2 = 4 by norm_num, mul_inv, ← inv_pow, ← one_div, ← one_div]; ring
  have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  rw [heq]; exact ⟨by positivity, by linarith⟩

private lemma gdsaOp_ce_eq (k : ℕ) (x : E2) :
    gdsaOp U_lines (fun _ ↦ 1) (fun _ ↦ Finset.univ) ω_ce k x =
      if Even k then !₂[x 0, (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 1)] else !₂[x 0, 0] := by
  rw [gdsaOp_apply]
  have hsum : (∑ t : Fin 1 → Fin 2, ω_ce k t • stringOp U_lines t x) =
      ω_ce k (fun _ ↦ 0) • U_lines 0 x + ω_ce k (fun _ ↦ 1) • U_lines 1 x := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
      (fun t ↦ ω_ce k t • stringOp U_lines t x) (fun i ↦ ω_ce k (fun _ ↦ i) • U_lines i x)
      (fun t ↦ by rw [show t = fun _ ↦ t 0 by ext j; fin_cases j; rfl]; rfl), Fin.sum_univ_two]
  rw [hsum]; simp only [U_lines_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    metricProj_lineUpper_eq, metricProj_lineLower_eq, ω_ce_apply]
  split_ifs with heven
  · rcases heven with ⟨m, rfl⟩; rw [show (m + m) / 2 = m by omega]
    have hpow : 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) = (2 : ℝ) ^ (-(m : ℤ) - 1) := by
      rw [show -(m : ℤ) - 2 = -((m + 2 : ℕ) : ℤ) by omega,
        show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]; field_simp
    ext i; fin_cases i
    · simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 / 2 + (2 : ℝ) ^ (-(m : ℤ) - 2)) * 1 +
          (1 / 2 - (2 : ℝ) ^ (-(m : ℤ) - 2)) * (-1) = (2 : ℝ) ^ (-(m : ℤ) - 1); linarith
  · ext i; fin_cases i <;> simp; ring

/-- Counterexample demonstrating that the strict Fejér monotonicity alternatives theorem fails
without an admissibility or tail fixed-point hypothesis on $\{T_{(\Omega_k, \omega_k)}\}$: on
the inconsistent two-line projection problem in `E2`, every standing assumption and every other
hypothesis hold, $y_k \to y_* = (11/12, 0) \in C \setminus C_{\min}$, yet every tail of
$\{y_k\}$ fails both strict and ordinary Fejér monotonicity with respect to $C_{\min} = \{0\}$. -/
theorem strictFejer_without_admissibility_counterexample :
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let q : ℕ → ℕ := fun _ ↦ 1
    let Ω : ∀ k, Finset (Fin (q k) → Fin 2) := fun _ ↦ Finset.univ
    let φ : E2 → ℝ := fun x ↦ (x 0) ^ 2
    let N : ℕ → ℕ := fun _ ↦ 1
    let β : ∀ k, Fin (N k) → ℝ := fun k _ ↦ (2 : ℝ) ^ (-(2 * (k : ℤ) + 4))
    let lam : ℕ → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 2
    ∃ y : ℕ → E2,
      (∀ i, α i ∈ Set.Ioc (0 : ℝ) 2) ∧
      (∀ i, IsRelaxedFirmlyNonexpansive (α i) (U_lines i)) ∧
      ((∀ k, 1 ≤ q k) ∧ BddAbove (Set.range q)) ∧
      (∀ k, (Ω k).Nonempty) ∧
      ((∀ k, ∀ t ∈ Ω k, ω_ce k t ∈ Set.Ioc (0 : ℝ) 1) ∧
        (∀ k, ∑ t ∈ Ω k, ω_ce k t = 1)) ∧
      IsFit 2 (Finset.univ : Finset (Fin 1 → Fin 2)) ∧
      (ConvexOn ℝ Set.univ φ ∧ Continuous φ) ∧
      ((∀ k, 1 ≤ N k) ∧ (∀ k (n : Fin (N k)), 0 < β k n) ∧
        Summable (fun k ↦ ∑ n : Fin (N k), β k n)) ∧
      0 < ε ∧
      (∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) Nat.two_pos α - ε)) ∧
      (∀ T : clusterOps U_lines q Ω ω_ce, IsApproximatelyShrinking T.1) ∧
      IsBoundedlyRegular (fun T : clusterOps U_lines q Ω ω_ce ↦ Function.fixedPoints T.1) ∧
      y 0 = !₂[1, 0] ∧
      IsSupGDSASeq U_lines q Ω ω_ce φ N β lam y ∧
      clusterOps U_lines q Ω ω_ce = {fun z : E2 ↦ !₂[z 0, 0]} ∧
      clusterFixedSet U_lines q Ω ω_ce = {z : E2 | z 1 = 0} ∧
      constrainedMinSet (clusterFixedSet U_lines q Ω ω_ce) φ = {0} ∧
      Tendsto y atTop (𝓝 !₂[11 / 12, 0]) ∧
      !₂[11 / 12, 0] ∈ clusterFixedSet U_lines q Ω ω_ce ∧
      !₂[11 / 12, 0] ∉ constrainedMinSet (clusterFixedSet U_lines q Ω ω_ce) φ ∧
      (∀ k₀ : ℕ, ‖y (2 * k₀) - 0‖ ^ 2 < ‖y (2 * k₀ + 1) - 0‖ ^ 2) ∧
      (∀ k₀ : ℕ, ¬ IsStrictlyFejerMonotone
        (constrainedMinSet (clusterFixedSet U_lines q Ω ω_ce) φ) (fun k ↦ y (k₀ + k))) ∧
      (∀ k₀ : ℕ, ¬ Metric.IsFejerMonotone
        (constrainedMinSet (clusterFixedSet U_lines q Ω ω_ce) φ) (fun k ↦ y (k₀ + k))) := by
  intro α q Ω φ N β lam ε
  let y : ℕ → E2 := fun k ↦
    !₂[1 - (1 - (1 / 4 : ℝ) ^ k) / 12,
      if Even k then 0 else (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 1)]
  have hω_Ioc : ∀ k, ∀ t ∈ Ω k, ω_ce k t ∈ Set.Ioc (0 : ℝ) 1 := fun k t _ ↦ by
    rw [ω_ce_apply]; obtain ⟨_, _⟩ := two_zpow_bound (k / 2); split_ifs <;> constructor <;> linarith
  have hω_sum : ∀ k, ∑ t ∈ Ω k, ω_ce k t = 1 := fun k ↦ by
    change (∑ t : Fin 1 → Fin 2, ω_ce k t) = 1
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) (fun t ↦ ω_ce k t)
      (fun i ↦ ω_ce k (fun _ ↦ i))
      (fun t ↦ by rw [show t = fun _ ↦ t 0 by ext j; fin_cases j; rfl]; rfl),
      Fin.sum_univ_two]
    simp only [ω_ce_apply, one_ne_zero, ↓reduceIte]; split_ifs <;> ring
  have hcl_ops : clusterOps U_lines q Ω ω_ce = {fun z : E2 ↦ !₂[z 0, 0]} := by
    ext T; rw [mem_clusterOps_iff, mem_singleton_iff]
    constructor
    · intro hT; by_contra hne; obtain ⟨k₁, -, hk₁_eq⟩ := hT 0
      by_cases heven₁ : Even k₁
      · obtain ⟨k₂, hk₂_ge, hk₂_eq⟩ := hT (k₁ + 1)
        have heval := congrFun (congrArg WithLp.ofLp (congrFun (hk₂_eq.trans hk₁_eq.symm) 0)) 1
        rw [gdsaOp_ce_eq, gdsaOp_ce_eq, ite_eq_left heven₁] at heval
        split_ifs at heval with heven₂
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at heval
          have hne_zpow : ∀ a b : ℕ, a < b →
              (2 : ℝ) ^ (-(b : ℤ) - 1) < (2 : ℝ) ^ (-(a : ℤ) - 1) :=
            fun a b hab ↦ zpow_lt_zpow_right₀ one_lt_two (by omega)
          have hdiv_eq : k₂ / 2 = k₁ / 2 := by
            rcases lt_trichotomy (k₁ / 2) (k₂ / 2) with hlt | heq | hgt
            · exact False.elim ((hne_zpow (k₁ / 2) (k₂ / 2) hlt).ne heval)
            · exact heq.symm
            · exact False.elim ((hne_zpow (k₂ / 2) (k₁ / 2) hgt).ne heval.symm)
          rcases heven₁ with ⟨m₁, rfl⟩; rcases heven₂ with ⟨m₂, rfl⟩; omega
        · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k₁ / 2 : ℕ) : ℤ) - 1) := by
            rw [show -((k₁ / 2 : ℕ) : ℤ) - 1 = -((k₁ / 2 + 1 : ℕ) : ℤ) by omega]; positivity
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at heval; linarith
      · apply hne; rw [← hk₁_eq]; funext x; rw [gdsaOp_ce_eq, ite_eq_right heven₁]
    · rintro rfl n; exact ⟨2 * n + 1, by omega,
        funext fun x ↦ by rw [gdsaOp_ce_eq, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨n, rfl⟩)]⟩
  have hcl_fix := twoLine_clusterFixedSet_eq hcl_ops
  have hcmin := twoLine_constrainedMinSet_eq hcl_fix
  obtain ⟨hshrink, hbreg⟩ := twoLine_shrink_and_breg hcl_ops
  have hy_seq : IsSupGDSASeq U_lines q Ω ω_ce φ N β lam y :=
    twoLine_isSupGDSASeq (fun k ↦ by
      change 0 < 1 - (1 - (1 / 4 : ℝ) ^ k) / 12; linarith [x0_seq_gt_half k]) fun k ↦ by
      rw [gdsaOp_ce_eq]
      have hfst : ((y k + (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) • !₂[-1, 0] : E2)) 0 =
          1 - (1 - (1 / 4 : ℝ) ^ (k + 1)) / 12 := by
        change 1 - (1 - (1 / 4 : ℝ) ^ k) / 12 + (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) * (-1) = _
        linarith [x0_seq_formula k]
      rw [hfst]
      by_cases heven : Even k
      · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using heven
        have hdiv : (k + 1) / 2 = k / 2 := by rcases heven with ⟨m, rfl⟩; omega
        simp only [ite_eq_left heven, ite_eq_right hodd, hdiv, y]
      · simp only [ite_eq_right heven, ite_eq_left ((Nat.even_add_one).mpr heven), y]
  have hy_lim : Tendsto y atTop (𝓝 !₂[11 / 12, 0]) := by
    have h1_lim : Tendsto (fun k : ℕ ↦
        if Even k then (0 : ℝ) else (2 : ℝ) ^ (-((k / 2 : ℕ) : ℤ) - 1)) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k / 2 + 1)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) δ hδ
        refine ⟨2 * M, fun k hk ↦ ?_⟩
        have hnn : (0 : ℝ) ≤ (1 / 2) ^ (k / 2 + 1) := by positivity
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hM (k / 2 + 1) (by omega)
      refine squeeze_zero (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hgeom
      split_ifs
      · positivity
      · rw [show -((k / 2 : ℕ) : ℤ) - 1 = -((k / 2 + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, one_div]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using x0_seq_tendsto
    · simpa using h1_lim
  have hyC : !₂[(11 / 12 : ℝ), 0] ∈ clusterFixedSet U_lines q Ω ω_ce := by
    rw [hcl_fix, mem_ofPred_eq]; rfl
  have hincr : ∀ k₀ : ℕ, ‖y (2 * k₀) - 0‖ ^ 2 < ‖y (2 * k₀ + 1) - 0‖ ^ 2 := fun k₀ ↦ by
    let a : ℝ := 1 - (1 - (1 / 4 : ℝ) ^ (2 * k₀)) / 12
    let b : ℝ := (1 / 16 : ℝ) ^ (k₀ + 1); let c : ℝ := (1 / 2 : ℝ) ^ (k₀ + 1)
    have ha_pos : 0 < a := by dsimp only [a]; linarith [x0_seq_gt_half (2 * k₀)]
    have ha_le : a ≤ 1 := by
      dsimp only [a]; have h0 : 0 ≤ (1 / 4 : ℝ) ^ (2 * k₀) := by positivity
      linarith [show (1 / 4 : ℝ) ^ (2 * k₀) ≤ 1 from pow_le_one₀ (by positivity) (by norm_num)]
    have hb_eq : (2 : ℝ) ^ (-(2 * ((2 * k₀ : ℕ) : ℤ) + 4)) = b := by
      dsimp only [b]; rw [show -(2 * ((2 * k₀ : ℕ) : ℤ) + 4) = -((4 * (k₀ + 1) : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num, ← inv_pow, ← one_div]
    have hc_eq : (2 : ℝ) ^ (-(((2 * k₀ + 1) / 2 : ℕ) : ℤ) - 1) = c := by
      dsimp only [c]; rw [show (((2 * k₀ + 1) / 2 : ℕ) : ℤ) = (k₀ : ℤ) by omega,
        show -(k₀ : ℤ) - 1 = -((k₀ + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
        one_div]
    have hy2k : ‖y (2 * k₀) - 0‖ ^ 2 = a ^ 2 := by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [y, a]
    have hy2k1 : ‖y (2 * k₀ + 1) - 0‖ ^ 2 = (a - b) ^ 2 + c ^ 2 := by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hfst : y (2 * k₀ + 1) 0 = a - b := by
        change (1 - (1 - (1 / 4 : ℝ) ^ (2 * k₀ + 1)) / 12) = a - b
        rw [← x0_seq_formula (2 * k₀), hb_eq]
      have hsnd : y (2 * k₀ + 1) 1 = c := by
        dsimp only [y]; change (if Even (2 * k₀ + 1) then (0 : ℝ)
          else (2 : ℝ) ^ (-(((2 * k₀ + 1) / 2 : ℕ) : ℤ) - 1)) = c
        rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k₀, rfl⟩), hc_eq]
      simp [hfst, hsnd]
    have hbc : b = c ^ 4 := by
      dsimp only [b, c]; rw [← pow_mul, mul_comm (k₀ + 1) 4, pow_mul]; norm_num
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hc_le : c ≤ 1 / 2 := by
      dsimp only [c]; rw [pow_succ']
      linarith [show (1 / 2 : ℝ) ^ k₀ ≤ 1 from pow_le_one₀ (by positivity) (by norm_num)]
    have hcsq_le : c ^ 2 ≤ 1 / 4 := by nlinarith
    have hc4 : c ^ 4 ≤ (1 / 4) * c ^ 2 := by nlinarith
    have hquad : 2 * a * b < c ^ 2 := by
      rw [hbc]
      nlinarith [pow_pos hc_pos 2, mul_nonneg (sub_nonneg.mpr ha_le) (sq_nonneg (c ^ 2))]
    rw [hy2k, hy2k1]; nlinarith [sq_nonneg b]
  have hnot_fejer : ∀ k₀ : ℕ, ¬ Metric.IsFejerMonotone
      (constrainedMinSet (clusterFixedSet U_lines q Ω ω_ce) φ) (fun k ↦ y (k₀ + k)) := by
    intro k₀ hfejer
    have h0_mem : (0 : E2) ∈ constrainedMinSet (clusterFixedSet U_lines q Ω ω_ce) φ := by
      rw [hcmin, mem_singleton_iff]
    have hle := (Metric.isFejerMonotone_iff.mp hfejer) 0 h0_mem k₀
    rw [dist_eq_norm, dist_eq_norm, show k₀ + (k₀ + 1) = 2 * k₀ + 1 by omega,
      show k₀ + k₀ = 2 * k₀ by omega] at hle
    linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, hincr k₀]
  exact ⟨y, fun _ ↦ ⟨zero_lt_one, by norm_num⟩, U_lines_isRelaxedFirmlyNonexpansive,
    ⟨fun _ ↦ le_rfl, ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩,
    fun _ ↦ ⟨fun _ ↦ 0, Finset.mem_univ _⟩, ⟨hω_Ioc, hω_sum⟩,
    fun i ↦ ⟨fun _ ↦ i, Finset.mem_univ _, 0, rfl⟩,
    phiSq0_convex_cont, ⟨fun _ ↦ le_rfl, fun k _ ↦ by dsimp [β]; positivity, beta_summable⟩,
    by norm_num, twoLine_lam_mem, hshrink, hbreg, by ext i; fin_cases i <;> simp [y], hy_seq,
    hcl_ops, hcl_fix, hcmin, hy_lim, hyC, twoLine_not_min hcmin, hincr,
    fun k₀ hs ↦ hnot_fejer k₀ hs.isFejerMonotone, hnot_fejer⟩

end InconsistentWitnessAndCounterexample

end Papers.arxiv_2507_00717
