module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_05055.NehariFixedPoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2.2: Recovery of the Classical Variational Nehari Manifold Method

This module formalizes Section 2.2 (and Section 1 Nehari preliminaries) of Radu Precup and Andrei
Stan, *A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), under standard
Lean axioms. Given normalization $\theta$, single-valued $J : X \simeq_t X^*$, and $E \in C^1(X)$
with $E(0) = 0$, $T(u) = J^{-1}(Ju - E'(u))$ and $\mathcal{F}(u, v, w) = \langle Jv - Ju, w\rangle$
recover $\mathcal{E}(v)(t) = E(tv)$, $\mathcal{N}$, and critical points in $U_b \subseteq K_{rR}$.

## Source correspondence (`sn-article.tex`)

- Lines 178–216: `classicalNehariManifold`, `mem_classicalNehariManifold_of_fderiv_eq_zero`,
  `mem_classicalNehariManifold_iff_deriv_ray`, `classicalNehariManifold_eq_ray_set`.
- Lines 733–769: `IsNormalizationFunction`, `isNormalizationFunction_id`,
  `isNormalizationFunction_rpow`, `dualityMappingSet`, `dualityMappingSet_nonempty`,
  `IsSingleValuedDualityHomeomorph` (`.smul_apply_self`, `.map_smul_of_mul`,
  `.sub_apply_sub_eq_zero_iff`), `isSingleValuedDualityHomeomorph_toDual`.
- Lines 770–810: `variationalOperator`, `variationalPotential`, `eq_intervalIntegral_fderiv_ray`,
  `radialEnergy_variational`, `nehariManifold_variational_subset_classicalNehariManifold`.
- Lines 813–876 (`\label{corolar}`): `norm_le_variationalOperator_of_mem_nehariManifold`,
  `hasPositiveManifoldInf_variational`, `hasRayZeroEqOne_variational`,
  `variational_nehari_critical_point`, `variational_nehari_critical_point_univ`,
  `not_variational_nehari_without_compactness`.

## Formalization notes

Line 760 ($J(\lambda x) = \theta(\lambda) J(x)$) holds functionally for multiplicative $\theta$
(`IsSingleValuedDualityHomeomorph.map_smul_of_mul`), whereas the ray pairing
$\langle J(tx), x\rangle = \theta(t\|x\|)\|x\|$ (`IsSingleValuedDualityHomeomorph.smul_apply_self`)
holds for every $\theta$ and suffices for `(h3)`. In `\label{corolar}`, complete continuity of $T$
is inherited from line 365 (`not_variational_nehari_without_compactness` shows it cannot be omitted
on $L^2(0, 1)$), and the statement holds in all dimensions without cone admissibility.
-/

public section

namespace Papers.arxiv_2512_05055

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Normalization Functions and Duality Mappings -/

/-- Normalization function $\theta : \mathbb{R} \to \mathbb{R}$: continuous and strictly increasing
on $[0, \infty)$, with $\theta(0) = 0$, $\theta(1) = 1$, and $\theta(t) \to \infty$. -/
def IsNormalizationFunction (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Set.Ici 0) ∧ StrictMonoOn θ (Set.Ici 0) ∧
    θ 0 = 0 ∧ θ 1 = 1 ∧ Tendsto θ atTop atTop

lemma isNormalizationFunction_def (θ : ℝ → ℝ) : IsNormalizationFunction θ =
    (ContinuousOn θ (Set.Ici 0) ∧ StrictMonoOn θ (Set.Ici 0) ∧
      θ 0 = 0 ∧ θ 1 = 1 ∧ Tendsto θ atTop atTop) := by rfl

@[simp, grind =] lemma isNormalizationFunction_iff {θ : ℝ → ℝ} : IsNormalizationFunction θ ↔
    ContinuousOn θ (Set.Ici 0) ∧ StrictMonoOn θ (Set.Ici 0) ∧
      θ 0 = 0 ∧ θ 1 = 1 ∧ Tendsto θ atTop atTop := by rfl

/-- Nonnegativity of a normalization function on $[0, \infty)$. -/
lemma IsNormalizationFunction.nonneg {θ : ℝ → ℝ} (hθ : IsNormalizationFunction θ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ θ t := hθ.2.2.1 ▸ hθ.2.1.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- Strict positivity of a normalization function on $(0, \infty)$. -/
lemma IsNormalizationFunction.pos {θ : ℝ → ℝ} (hθ : IsNormalizationFunction θ) {t : ℝ}
    (ht : 0 < t) : 0 < θ t := hθ.2.2.1 ▸ hθ.2.1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

/-- Order-reflection equivalence $\theta(a) \le \theta(b) \iff a \le b$ on $[0, \infty)$. -/
lemma IsNormalizationFunction.le_iff_le {θ : ℝ → ℝ} (hθ : IsNormalizationFunction θ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : θ a ≤ θ b ↔ a ≤ b := hθ.2.1.le_iff_le ha hb

/-- The identity map is a normalization function. -/
lemma isNormalizationFunction_id : IsNormalizationFunction (id : ℝ → ℝ) :=
  ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl, rfl, tendsto_id⟩

/-- For $p > 1$, $t \mapsto t^{p - 1}$ is a normalization function. -/
lemma isNormalizationFunction_rpow {p : ℝ} (hp : 1 < p) :
    IsNormalizationFunction (fun t : ℝ ↦ t ^ (p - 1)) := by
  have hp0 : 0 < p - 1 := sub_pos.mpr hp
  exact ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le,
    Real.strictMonoOn_rpow_Ici_of_exponent_pos hp0, Real.zero_rpow hp0.ne', Real.one_rpow _,
    tendsto_rpow_atTop hp0⟩

section DualityMapping
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Set-valued duality mapping $Jx = \{\varphi \in X^* : \varphi(x) = \theta(\|x\|)\|x\|,\
\|\varphi\| = \theta(\|x\|)\}$. -/
def dualityMappingSet (θ : ℝ → ℝ) (x : X) : Set (StrongDual ℝ X) :=
  {φ | φ x = θ ‖x‖ * ‖x‖ ∧ ‖φ‖ = θ ‖x‖}

lemma dualityMappingSet_def (θ : ℝ → ℝ) (x : X) :
    dualityMappingSet θ x = {φ | φ x = θ ‖x‖ * ‖x‖ ∧ ‖φ‖ = θ ‖x‖} := by rfl

@[simp, grind =] lemma mem_dualityMappingSet_iff {θ : ℝ → ℝ} {x : X} {φ : StrongDual ℝ X} :
    φ ∈ dualityMappingSet θ x ↔ φ x = θ ‖x‖ * ‖x‖ ∧ ‖φ‖ = θ ‖x‖ := by rfl

/-- By the Hahn–Banach theorem, `dualityMappingSet θ x` is nonempty for every $x \in X$. -/
theorem dualityMappingSet_nonempty {θ : ℝ → ℝ} (hθ : IsNormalizationFunction θ) (x : X) :
    (dualityMappingSet θ x).Nonempty := by
  by_cases hx : x = 0
  · subst hx; exact ⟨0, by simp [hθ.2.2.1]⟩
  · obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    refine ⟨θ ‖x‖ • g, ?_⟩
    rw [mem_dualityMappingSet_iff, smul_apply, smul_eq_mul, hg_apply, norm_smul,
      Real.norm_of_nonneg (hθ.nonneg (norm_nonneg x)), hg_norm, mul_one]
    exact ⟨rfl, rfl⟩

/-- Single-valued homeomorphic duality mapping $J : X \simeq_t X^*$ (`Jx = {J x}`). -/
def IsSingleValuedDualityHomeomorph (θ : ℝ → ℝ) (J : X ≃ₜ StrongDual ℝ X) : Prop :=
  ∀ x : X, dualityMappingSet θ x = {J x}

lemma isSingleValuedDualityHomeomorph_def (θ : ℝ → ℝ) (J : X ≃ₜ StrongDual ℝ X) :
    IsSingleValuedDualityHomeomorph θ J = (∀ x : X, dualityMappingSet θ x = {J x}) := by rfl

@[simp, grind =] lemma isSingleValuedDualityHomeomorph_iff {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X} :
    IsSingleValuedDualityHomeomorph θ J ↔ ∀ x : X, dualityMappingSet θ x = {J x} := by rfl

/-- Uniqueness characterization: $\varphi \in Jx \implies \varphi = J(x)$. -/
lemma IsSingleValuedDualityHomeomorph.eq_of_mem {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) {x : X} {φ : StrongDual ℝ X}
    (hφ : φ ∈ dualityMappingSet θ x) : φ = J x := by rwa [hJ x, mem_singleton_iff] at hφ

/-- Diagonal pairing identity $\langle Jx, x\rangle = \theta(\|x\|)\|x\|$. -/
lemma IsSingleValuedDualityHomeomorph.apply_self {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) (x : X) : (J x) x = θ ‖x‖ * ‖x‖ :=
  ((hJ x).symm ▸ mem_singleton (J x)).1

/-- Norm identity $\|Jx\| = \theta(\|x\|)$. -/
lemma IsSingleValuedDualityHomeomorph.norm_apply {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) (x : X) : ‖J x‖ = θ ‖x‖ :=
  ((hJ x).symm ▸ mem_singleton (J x)).2

/-- A single-valued duality mapping sends $0$ to $0$. -/
lemma IsSingleValuedDualityHomeomorph.map_zero {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) (hθ : IsNormalizationFunction θ) : J 0 = 0 :=
  (hJ.eq_of_mem (by simp [hθ.2.2.1])).symm

/-- Ray pairing $\langle J(tx), x\rangle = \theta(t\|x\|)\|x\|$ for all $t \ge 0$. -/
theorem IsSingleValuedDualityHomeomorph.smul_apply_self {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) (hθ : IsNormalizationFunction θ) {t : ℝ}
    (ht : 0 ≤ t) (x : X) : (J (t • x)) x = θ (t * ‖x‖) * ‖x‖ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hJ.map_zero hθ, hθ.2.2.1]
  · have hpair := hJ.apply_self (t • x)
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht] at hpair
    exact mul_left_cancel₀ ht_pos.ne' (by linear_combination hpair)

/-- Homogeneous scaling $J(tx) = \theta(t) J(x)$ for $t \ge 0$ when $\theta$ is multiplicative. -/
theorem IsSingleValuedDualityHomeomorph.map_smul_of_mul {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) (hθ : IsNormalizationFunction θ)
    (hmul : ∀ a ≥ 0, ∀ b ≥ 0, θ (a * b) = θ a * θ b) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    J (t • x) = θ t • J x := by
  symm; refine hJ.eq_of_mem ?_
  have htx : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
  rw [mem_dualityMappingSet_iff, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hJ.apply_self x,
    htx, norm_smul, Real.norm_of_nonneg (hθ.nonneg ht), hJ.norm_apply x,
    hmul t ht ‖x‖ (norm_nonneg x)]
  exact ⟨by ring, rfl⟩

/-- Bound $(\theta(\|u\|) - \theta(\|w\|))(\|u\| - \|w\|) \le \langle Ju - Jw, u - w\rangle$. -/
theorem IsSingleValuedDualityHomeomorph.mul_sub_norm_le {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hJ : IsSingleValuedDualityHomeomorph θ J) (u w : X) :
    (θ ‖u‖ - θ ‖w‖) * (‖u‖ - ‖w‖) ≤ (J u - J w) (u - w) := by
  have huw : (J u) w ≤ θ ‖u‖ * ‖w‖ :=
    (le_abs_self _).trans ((J u).le_opNorm w |>.trans_eq (by rw [hJ.norm_apply u]))
  have hwu : (J w) u ≤ θ ‖w‖ * ‖u‖ :=
    (le_abs_self _).trans ((J w).le_opNorm u |>.trans_eq (by rw [hJ.norm_apply w]))
  have hexp : (J u - J w) (u - w) = (J u) u - (J u) w - (J w) u + (J w) w := by simp [map_sub]; ring
  rw [hexp, hJ.apply_self u, hJ.apply_self w]; nlinarith

/-- **Strict monotonicity**: $\langle Ju - Jw, u - w\rangle = 0 \iff u = w$. -/
theorem IsSingleValuedDualityHomeomorph.sub_apply_sub_eq_zero_iff {θ : ℝ → ℝ}
    {J : X ≃ₜ StrongDual ℝ X} (hJ : IsSingleValuedDualityHomeomorph θ J)
    (hθ : IsNormalizationFunction θ) (u w : X) : (J u - J w) (u - w) = 0 ↔ u = w := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by subst h; simp⟩
  have hprod_le : (θ ‖u‖ - θ ‖w‖) * (‖u‖ - ‖w‖) ≤ 0 := hzero ▸ hJ.mul_sub_norm_le u w
  have hnorm_eq : ‖u‖ = ‖w‖ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [mul_pos_of_neg_of_neg
        (sub_neg.mpr (hθ.2.1 (norm_nonneg u) (norm_nonneg w) hlt)) (sub_neg.mpr hlt)]
    · linarith [mul_pos
        (sub_pos.mpr (hθ.2.1 (norm_nonneg w) (norm_nonneg u) hgt)) (sub_pos.mpr hgt)]
  by_cases hu0 : u = 0
  · subst hu0; exact (norm_eq_zero.mp (by simpa using hnorm_eq.symm)).symm
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have huw_le : (J u) w ≤ θ ‖u‖ * ‖u‖ :=
      (le_abs_self _).trans ((J u).le_opNorm w |>.trans_eq (by rw [hJ.norm_apply u, hnorm_eq]))
    have hwu_le : (J w) u ≤ θ ‖u‖ * ‖u‖ :=
      (le_abs_self _).trans ((J w).le_opNorm u |>.trans_eq (by rw [hJ.norm_apply w, ← hnorm_eq]))
    have hexp : (J u - J w) (u - w) = 2 * (θ ‖u‖ * ‖u‖) - (J u) w - (J w) u := by
      have h1 : (J u - J w) (u - w) = (J u) u - (J u) w - (J w) u + (J w) w := by
        simp [map_sub]; ring
      rw [h1, hJ.apply_self u, hJ.apply_self w, ← hnorm_eq]; ring
    have hJuw : (J u) w = θ ‖u‖ * ‖u‖ := by linarith
    let z : X := (1 / 2 : ℝ) • (u + w)
    have hz_le : ‖z‖ ≤ ‖u‖ := by
      calc ‖z‖ = (1 / 2 : ℝ) * ‖u + w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖u‖ + ‖w‖) := mul_le_mul_of_nonneg_left (norm_add_le u w) (by norm_num)
        _ = ‖u‖ := by linarith
    have hJuz : (J u) z = θ ‖u‖ * ‖u‖ := by
      dsimp [z]; rw [map_smul, map_add, smul_eq_mul, hJ.apply_self u, hJuw]; ring
    have hz_ge : ‖u‖ ≤ ‖z‖ := le_of_mul_le_mul_left
      (by calc θ ‖u‖ * ‖u‖ = (J u) z := hJuz.symm
            _ ≤ ‖J u‖ * ‖z‖ := (le_abs_self _).trans ((J u).le_opNorm z)
            _ = θ ‖u‖ * ‖z‖ := by rw [hJ.norm_apply u]) (hθ.pos hu_pos)
    have huz : u = z := J.injective <| hJ.eq_of_mem <| by
      rw [mem_dualityMappingSet_iff, le_antisymm hz_le hz_ge, hJuz, hJ.norm_apply u]
      exact ⟨rfl, rfl⟩
    have hsub : (1 / 2 : ℝ) • (u - w) = 0 := by
      calc (1 / 2 : ℝ) • (u - w) = u - z := by dsimp [z]; module
        _ = 0 := sub_eq_zero.mpr huz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

end DualityMapping

/-- On any real Hilbert space $H$, `InnerProductSpace.toDual ℝ H` is a single-valued homeomorphic
duality mapping with $\theta = \mathrm{id}$. -/
theorem isSingleValuedDualityHomeomorph_toDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsSingleValuedDualityHomeomorph (id : ℝ → ℝ) (InnerProductSpace.toDual ℝ H).toHomeomorph := by
  intro x; ext φ
  simp only [mem_dualityMappingSet_iff, id_eq, mem_singleton_iff,
    LinearIsometryEquiv.coe_toHomeomorph]
  refine ⟨fun ⟨happly, hnorm⟩ ↦ ?_, fun h ↦ ?_⟩
  · let y : H := (InnerProductSpace.toDual ℝ H).symm φ
    have hφ : φ = InnerProductSpace.toDual ℝ H y :=
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply φ).symm
    have hy_norm : ‖y‖ = ‖x‖ := ((InnerProductSpace.toDual ℝ H).symm.norm_map φ).trans hnorm
    have hyx : ⟪y, x⟫ = ‖x‖ * ‖x‖ := by rwa [hφ, InnerProductSpace.toDual_apply_apply] at happly
    have hsq : ‖y - x‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hy_norm, hyx]; ring
    rw [hφ, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))]
  · subst h; rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_mul_norm,
      LinearIsometryEquiv.norm_map]; exact ⟨rfl, rfl⟩

/-! ### 2. Classical Nehari Manifold and Variational Recovery -/

section VariationalFramework
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical Nehari manifold $\{u \in X \setminus \{0\} : \langle E'(u), u\rangle = 0\}$. -/
def classicalNehariManifold (E : X → ℝ) : Set X := {u : X | u ≠ 0 ∧ (fderiv ℝ E u) u = 0}

lemma classicalNehariManifold_def (E : X → ℝ) :
    classicalNehariManifold E = {u : X | u ≠ 0 ∧ (fderiv ℝ E u) u = 0} := by rfl

@[simp, grind =] lemma mem_classicalNehariManifold_iff {E : X → ℝ} {u : X} :
    u ∈ classicalNehariManifold E ↔ u ≠ 0 ∧ (fderiv ℝ E u) u = 0 := by rfl

/-- Every nonzero critical point of $E$ belongs to `classicalNehariManifold E`. -/
lemma mem_classicalNehariManifold_of_fderiv_eq_zero {E : X → ℝ} {u : X} (hu : u ≠ 0)
    (hcrit : fderiv ℝ E u = 0) : u ∈ classicalNehariManifold E := ⟨hu, by simp [hcrit]⟩

/-- Derivative of the radial profile $s \mapsto E(s v)$ at $s = t$. -/
lemma hasDerivAt_ray {E : X → ℝ} {v : X} {t : ℝ} (hE : DifferentiableAt ℝ E (t • v)) :
    HasDerivAt (fun s : ℝ ↦ E (s • v)) ((fderiv ℝ E (t • v)) v) t :=
  hE.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const v)

/-- Ray-derivative characterization of `classicalNehariManifold E`. -/
theorem mem_classicalNehariManifold_iff_deriv_ray {E : X → ℝ} (hE : Differentiable ℝ E) {u : X} :
    u ∈ classicalNehariManifold E ↔
      u ≠ 0 ∧ deriv (fun s : ℝ ↦ E (s • (‖u‖⁻¹ • u))) ‖u‖ = 0 := by
  rw [mem_classicalNehariManifold_iff]; refine and_congr_right fun hu0 ↦ ?_
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hd : deriv (fun s : ℝ ↦ E (s • (‖u‖⁻¹ • u))) ‖u‖ = ‖u‖⁻¹ * (fderiv ℝ E u) u := by
    rw [(hasDerivAt_ray (hE (‖u‖ • (‖u‖⁻¹ • u)))).deriv, smul_inv_smul₀ hu_pos.ne' u,
      map_smul, smul_eq_mul]
  rw [hd, mul_eq_zero, inv_eq_zero, or_iff_right hu_pos.ne']

/-- Ray parametrization $\mathcal{N} = \{t(v) v : \|v\| = 1\}$ when each unit ray has a unique
positive critical point $t(v) > 0$. -/
theorem classicalNehariManifold_eq_ray_set {E : X → ℝ} (hE : Differentiable ℝ E)
    {t : X → ℝ} (ht_pos : ∀ v : X, ‖v‖ = 1 → 0 < t v)
    (ht_crit : ∀ v : X, ‖v‖ = 1 → ∀ s > (0 : ℝ),
      deriv (fun τ : ℝ ↦ E (τ • v)) s = 0 ↔ s = t v) :
    classicalNehariManifold E = {u : X | ∃ v : X, ‖v‖ = 1 ∧ u = t v • v} := by
  ext u; rw [mem_classicalNehariManifold_iff_deriv_ray hE]
  refine ⟨fun ⟨hu0, hderiv⟩ ↦ ?_, ?_⟩
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hv_norm : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu_pos).le, inv_mul_cancel₀ hu_pos.ne']
    have hnorm_eq : ‖u‖ = t (‖u‖⁻¹ • u) := (ht_crit (‖u‖⁻¹ • u) hv_norm ‖u‖ hu_pos).mp hderiv
    exact ⟨‖u‖⁻¹ • u, hv_norm, by rw [← hnorm_eq, smul_inv_smul₀ hu_pos.ne']⟩
  · rintro ⟨v, hv_norm, rfl⟩
    have htv_pos : 0 < t v := ht_pos v hv_norm
    have hu_norm : ‖t v • v‖ = t v := by
      rw [norm_smul, Real.norm_of_nonneg htv_pos.le, hv_norm, mul_one]
    rw [show ‖t v • v‖⁻¹ • (t v • v) = v by rw [hu_norm, inv_smul_smul₀ htv_pos.ne'], hu_norm]
    exact ⟨norm_pos_iff.mp (hu_norm.symm ▸ htv_pos), (ht_crit v hv_norm (t v) htv_pos).mpr rfl⟩

/-- Variational fixed-point operator $T(u) = J^{-1}(Ju - E'(u))$ associated with $J$ and $E$. -/
noncomputable def variationalOperator (J : X ≃ₜ StrongDual ℝ X) (E : X → ℝ) (u : X) : X :=
  J.symm (J u - fderiv ℝ E u)

lemma variationalOperator_def (J : X ≃ₜ StrongDual ℝ X) (E : X → ℝ) (u : X) :
    variationalOperator J E u = J.symm (J u - fderiv ℝ E u) := by rfl

@[simp] lemma variationalOperator_apply (J : X ≃ₜ StrongDual ℝ X) (E : X → ℝ) (u : X) :
    variationalOperator J E u = J.symm (J u - fderiv ℝ E u) := by rfl

/-- Applying $J$ to `variationalOperator J E u` recovers $Ju - E'(u)$. -/
lemma apply_variationalOperator (J : X ≃ₜ StrongDual ℝ X) (E : X → ℝ) (u : X) :
    J (variationalOperator J E u) = J u - fderiv ℝ E u := J.apply_symm_apply _

/-- Fixed points of `variationalOperator J E` coincide with critical points of $E$. -/
theorem variationalOperator_eq_self_iff (J : X ≃ₜ StrongDual ℝ X) (E : X → ℝ) (u : X) :
    variationalOperator J E u = u ↔ fderiv ℝ E u = 0 := by
  rw [← J.injective.eq_iff, apply_variationalOperator, sub_eq_self]

/-- Continuity of `variationalOperator J E` when $E$ is $C^1$. -/
lemma continuous_variationalOperator (J : X ≃ₜ StrongDual ℝ X) {E : X → ℝ} (hE : ContDiff ℝ 1 E) :
    Continuous (variationalOperator J E) :=
  J.continuous_symm.comp (J.continuous.sub (hE.continuous_fderiv one_ne_zero))

/-- Variational radial potential $\mathcal{F}(u, v, w) = \langle Jv - Ju, w\rangle$. -/
def variationalPotential (J : X ≃ₜ StrongDual ℝ X) (u v w : X) : ℝ := (J v - J u) w

lemma variationalPotential_def (J : X ≃ₜ StrongDual ℝ X) (u v w : X) :
    variationalPotential J u v w = (J v - J u) w := by rfl

@[simp] lemma variationalPotential_apply (J : X ≃ₜ StrongDual ℝ X) (u v w : X) :
    variationalPotential J u v w = (J v - J u) w := by rfl

/-- Joint continuity of `variationalPotential J` on $X \times X \times X$. -/
lemma continuous_variationalPotential (J : X ≃ₜ StrongDual ℝ X) :
    Continuous (fun p : X × X × X ↦ variationalPotential J p.1 p.2.1 p.2.2) :=
  isBoundedBilinearMap_apply.continuous.comp
    (((J.continuous.comp (continuous_fst.comp continuous_snd)).sub
      (J.continuous.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd))

/-- Fundamental theorem of calculus along rays: $E(tu) = \int_0^t \langle E'(su), u\rangle\,ds$. -/
theorem eq_intervalIntegral_fderiv_ray {E : X → ℝ} (hE : ContDiff ℝ 1 E) (hE0 : E 0 = 0)
    (u : X) (t : ℝ) : E (t • u) = ∫ s in (0 : ℝ)..t, (fderiv ℝ E (s • u)) u := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ ↦ E (τ • u)) ((fderiv ℝ E (s • u)) u) s :=
    fun s _ ↦ hasDerivAt_ray ((hE.differentiable one_ne_zero) (s • u))
  have hcont : Continuous (fun s : ℝ ↦ (fderiv ℝ E (s • u)) u) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hE.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).prodMk
        continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t),
    zero_smul, hE0, sub_zero]

/-- **Variational energy recovery**: $\mathcal{E}(v)(t) = E(tv)$ when $E \in C^1$ and $E(0) = 0$. -/
@[simp] theorem radialEnergy_variational (J : X ≃ₜ StrongDual ℝ X) {E : X → ℝ}
    (hE : ContDiff ℝ 1 E) (hE0 : E 0 = 0) (v : X) (t : ℝ) :
    radialEnergy (variationalPotential J) (variationalOperator J E) v t = E (t • v) := by
  rw [radialEnergy_def, eq_intervalIntegral_fderiv_ray hE hE0 v t]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp

/-- Inclusion $U_b \subseteq \mathcal{N}$ into `classicalNehariManifold E`. -/
theorem nehariManifold_variational_subset_classicalNehariManifold {K : Set X}
    {J : X ≃ₜ StrongDual ℝ X} {E : X → ℝ} {r : ℝ} {R : EReal}
    (hK : IsNondegenerateCone K) (hTK : MapsTo (variationalOperator J E) K K) (hE : ContDiff ℝ 1 E)
    (h1 : HasUniqueRadialMax K (variationalPotential J) (variationalOperator J E) r R) :
    nehariManifold K (variationalPotential J) (variationalOperator J E) r R ⊆
      classicalNehariManifold E := fun u hu ↦ by
  obtain ⟨_, hu0, _⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hpot := potential_eq_zero_of_mem_nehariManifold hK hTK
    (continuous_variationalOperator J hE).continuousOn
    (continuous_variationalPotential J).continuousOn h1 hu
  simp only [variationalPotential_apply, apply_variationalOperator, sub_sub_cancel,
    map_smul, smul_eq_mul, mul_eq_zero, inv_eq_zero, hu_pos.ne', false_or] at hpot
  exact ⟨hu0, hpot⟩

end VariationalFramework

/-! ### 3. Critical Points in Conical Annuli and Necessity of Complete Continuity -/

section VariationalCriticalPoints
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Expansiveness $\|u\| \le \|T(u)\|$ of `variationalOperator J E` on $U_b$. -/
theorem norm_le_variationalOperator_of_mem_nehariManifold {K : Set X} {θ : ℝ → ℝ}
    {J : X ≃ₜ StrongDual ℝ X} {E : X → ℝ} {r : ℝ} {R : EReal}
    (hθ : IsNormalizationFunction θ) (hJ : IsSingleValuedDualityHomeomorph θ J)
    (hK : IsNondegenerateCone K) (hTK : MapsTo (variationalOperator J E) K K) (hE : ContDiff ℝ 1 E)
    (h1 : HasUniqueRadialMax K (variationalPotential J) (variationalOperator J E) r R)
    {u : X} (hu : u ∈ nehariManifold K (variationalPotential J) (variationalOperator J E) r R) :
    ‖u‖ ≤ ‖variationalOperator J E u‖ := by
  obtain ⟨hu0, hcrit_ray⟩ :=
    nehariManifold_variational_subset_classicalNehariManifold hK hTK hE h1 hu
  let w : X := variationalOperator J E u
  have hJwu : (J w) u = θ ‖u‖ * ‖u‖ := by
    calc (J w) u = (J u) u - (fderiv ℝ E u) u := by rw [apply_variationalOperator]; rfl
      _ = θ ‖u‖ * ‖u‖ := by rw [hJ.apply_self u, hcrit_ray, sub_zero]
  have hθ_le : θ ‖u‖ * ‖u‖ ≤ θ ‖w‖ * ‖u‖ :=
    hJwu.symm.trans_le (((le_abs_self _).trans ((J w).le_opNorm u)).trans_eq
      (by rw [hJ.norm_apply w]))
  exact (hθ.le_iff_le (norm_nonneg u) (norm_nonneg w)).mp
    (le_of_mul_le_mul_right hθ_le (norm_pos_iff.mpr hu0))

/-- Verification of `HasPositiveManifoldInf` for `variationalOperator J E`. -/
theorem hasPositiveManifoldInf_variational {K : Set X} {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    {E : X → ℝ} {r : ℝ} {R : EReal}
    (hθ : IsNormalizationFunction θ) (hJ : IsSingleValuedDualityHomeomorph θ J)
    (hK : IsNondegenerateCone K) (hTK : MapsTo (variationalOperator J E) K K) (hE : ContDiff ℝ 1 E)
    (h1 : HasUniqueRadialMax K (variationalPotential J) (variationalOperator J E) r R) :
    HasPositiveManifoldInf K (variationalPotential J) (variationalOperator J E) r R := by
  rw [hasPositiveManifoldInf_iff_exists_pos_le hK]
  obtain ⟨r₀, _, hr₀_pos, _, _, _, hspec⟩ := h1.exists_bounds
  refine ⟨r₀, hr₀_pos, fun u hu ↦ ?_⟩
  obtain ⟨v, hv, h_eq⟩ := mem_nehariManifold_iff.mp hu
  have htv := (hspec v hv).1
  have hnorm : ‖u‖ = radialMaxPoint K (variationalPotential J) (variationalOperator J E) r R v := by
    rw [h_eq, norm_smul, Real.norm_of_nonneg (hr₀_pos.trans htv).le,
      (mem_coneSphere_iff.mp hv).2, mul_one]
  exact (hnorm.symm ▸ htv.le).trans
    (norm_le_variationalOperator_of_mem_nehariManifold hθ hJ hK hTK hE h1 hu)

/-- Verification of `HasRayZeroEqOne` for `variationalPotential J` on any cone $K$. -/
theorem hasRayZeroEqOne_variational {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    (hθ : IsNormalizationFunction θ) (hJ : IsSingleValuedDualityHomeomorph θ J) (K : Set X) :
    HasRayZeroEqOne K (variationalPotential J) := by
  rw [hasRayZeroEqOne_iff]; intro u _ hu0 t ht hpot
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  simp only [variationalPotential_apply, map_smul, sub_apply,
    smul_eq_mul, hJ.apply_self u, hJ.smul_apply_self hθ ht.le u] at hpot
  have hθ_eq : θ ‖u‖ = θ (t * ‖u‖) := by
    have hmul : ‖u‖⁻¹ * (θ ‖u‖ - θ (t * ‖u‖)) * ‖u‖ = 0 := by linear_combination hpot
    rcases mul_eq_zero.mp hmul with h2 | h2
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (inv_ne_zero hu_pos.ne'))
    · exfalso; exact hu_pos.ne' h2
  have hnorm_eq : ‖u‖ = t * ‖u‖ := hθ.2.1.injOn hu_pos.le (mul_nonneg ht.le hu_pos.le) hθ_eq
  exact mul_right_cancel₀ hu_pos.ne' (by linarith)

end VariationalCriticalPoints

section VariationalMainCorollary
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def coneSubmoduleOfSymmetric {K : Set X} (hK : IsNondegenerateCone K)
    (hsym : ∀ v ∈ K, -v ∈ K) : Submodule ℝ X where
  carrier := K
  zero_mem' := hK.zero_mem
  add_mem' {x y} hx hy := by
    simpa [smul_add, smul_smul] using hK.smul_mem (by norm_num : (0 : ℝ) ≤ 2)
      (hK.convex hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num))
  smul_mem' c {x} hx := by
    rcases le_or_gt 0 c with hc | hc
    · exact hK.smul_mem hc hx
    · simpa [smul_neg, neg_smul] using hK.smul_mem (neg_nonneg.mpr hc.le) (hsym x hx)

/-- **Variational Nehari critical-point and localization theorem**: for $E \in C^1(X)$ with
$E(0) = 0$ and any nondegenerate cone $K \subseteq X$ (in any dimension) such that
`variationalOperator J E` maps $K$ into $K$ and is completely continuous on $K$ and
`HasUniqueRadialMax` holds on `[r, R]`, $E$ admits a critical point $u \in U_b$ maximizing the ray
energy along $u / \|u\|$. -/
theorem variational_nehari_critical_point {K : Set X} {θ : ℝ → ℝ} {J : X ≃ₜ StrongDual ℝ X}
    {E : X → ℝ} {r : ℝ} {R : EReal}
    (hθ : IsNormalizationFunction θ) (hJ : IsSingleValuedDualityHomeomorph θ J)
    (hE : ContDiff ℝ 1 E) (hE0 : E 0 = 0) (hK : IsNondegenerateCone K)
    (hTK : MapsTo (variationalOperator J E) K K)
    (hT : IsCompletelyContinuousOn (variationalOperator J E) K)
    (h1 : HasUniqueRadialMax K (variationalPotential J) (variationalOperator J E) r R) :
    ∃ u ∈ nehariManifold K (variationalPotential J) (variationalOperator J E) r R,
      u ∈ K ∧ ‖u‖ ∈ openAnnularInterval r R ∧ fderiv ℝ E u = 0 ∧
      IsMaxOn (fun t ↦ E (t • (‖u‖⁻¹ • u))) (annularInterval r R) ‖u‖ ∧
      IsMaxOn (fun t ↦ E (t • (‖u‖⁻¹ • u))) (openAnnularInterval r R) ‖u‖ := by
  have hfun : ∀ w : X, radialEnergy (variationalPotential J) (variationalOperator J E) w =
      fun t ↦ E (t • w) := fun w ↦ funext (radialEnergy_variational J hE hE0 w)
  by_cases hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K)
  · have hcond : HasNehariFixedPointConditions K (variationalPotential J)
        (variationalOperator J E) r R := hasNehariFixedPointConditions_iff.mpr <| Or.inl
      ⟨hasPositiveManifoldInf_variational hθ hJ hK hTK hE h1, hasRayZeroEqOne_variational hθ hJ K⟩
    obtain ⟨u, hu, hfix, hmax_cl, hmax_op⟩ := nehari_fixedPt_in_manifold hK hK_adm hTK hT
      (continuous_variationalPotential J).continuousOn h1 hcond
    rw [hfun] at hmax_cl hmax_op
    exact ⟨u, hu, ((mem_nehariManifold_iff_norm hK h1).mp hu).1,
      norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu,
      (variationalOperator_eq_self_iff J E u).mp hfix, hmax_cl, hmax_op⟩
  · push Not at hK_adm; obtain ⟨hsym, hfin_span⟩ := hK_adm
    let L : Submodule ℝ X := coneSubmoduleOfSymmetric hK hsym
    have hspan_eq : Submodule.span ℝ K = L := by
      change Submodule.span ℝ (L : Set X) = L; exact Submodule.span_eq L
    have : FiniteDimensional ℝ L := by rwa [hspan_eq] at hfin_span
    have : ProperSpace L := FiniteDimensional.proper ℝ L
    obtain ⟨r₀, R₀, hr₀_pos, hr_le, _, hR₀_le, hspec⟩ := h1.exists_bounds
    let S : Set L := {x : L | r₀ ≤ ‖(x : X)‖ ∧ ‖(x : X)‖ ≤ R₀}
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).inter
        (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const))
      (isBounded_iff_forall_norm_le.mpr ⟨R₀, fun _ hx ↦ hx.2⟩)
    obtain ⟨v₀, hv₀⟩ := coneSphere_nonempty hK zero_lt_one
    let t₀ := radialMaxPoint K (variationalPotential J) (variationalOperator J E) r R v₀
    have ht₀_Ioo : t₀ ∈ Set.Ioo r₀ R₀ := hspec v₀ hv₀
    have hv₀_norm : ‖t₀ • v₀‖ = t₀ := by
      rw [norm_smul, Real.norm_of_nonneg (hr₀_pos.trans ht₀_Ioo.1).le,
        (mem_coneSphere_iff.mp hv₀).2, mul_one]
    have hS_ne : S.Nonempty :=
      ⟨⟨t₀ • v₀, hK.smul_mem (hr₀_pos.trans ht₀_Ioo.1).le (mem_coneSphere_iff.mp hv₀).1⟩,
        hv₀_norm.symm ▸ ht₀_Ioo.1.le, hv₀_norm.symm ▸ ht₀_Ioo.2.le⟩
    obtain ⟨x_star, hx_star_S, hx_star_max⟩ := hS_comp.exists_isMaxOn hS_ne
      (hE.continuous.comp continuous_subtype_val).continuousOn
    let u : X := x_star.1; have huK : u ∈ K := x_star.2
    have hu_pos : 0 < ‖u‖ := hr₀_pos.trans_le hx_star_S.1
    have hu0 : u ≠ 0 := norm_pos_iff.mp hu_pos
    let v : X := ‖u‖⁻¹ • u
    have hv : v ∈ coneSphere K 1 := norm_inv_smul_mem_coneSphere hK huK hu0
    let tv : ℝ := radialMaxPoint K (variationalPotential J) (variationalOperator J E) r R v
    have htv_Ioo : tv ∈ Set.Ioo r₀ R₀ := hspec v hv
    have htv_pos : 0 < tv := hr₀_pos.trans htv_Ioo.1
    have htv_norm : ‖tv • v‖ = tv := by
      rw [norm_smul, Real.norm_of_nonneg htv_pos.le, (mem_coneSphere_iff.mp hv).2, mul_one]
    let y_tv : L := ⟨tv • v, hK.smul_mem htv_pos.le (mem_coneSphere_iff.mp hv).1⟩
    have hE_tv_le : E (tv • v) ≤ E u := hx_star_max
      (show y_tv ∈ S from ⟨htv_norm.symm ▸ htv_Ioo.1.le, htv_norm.symm ▸ htv_Ioo.2.le⟩)
    have hu_mem_ann : ‖u‖ ∈ annularInterval r R := mem_annularInterval_iff.mpr
      ⟨hr_le.trans hx_star_S.1, (EReal.coe_le_coe_iff.mpr hx_star_S.2).trans hR₀_le⟩
    have hu_eq_tv : ‖u‖ = tv := by
      refine radialMaxPoint_unique h1 hv hu_mem_ann fun t ht ↦ ?_
      change radialEnergy (variationalPotential J) (variationalOperator J E) v t ≤
        radialEnergy (variationalPotential J) (variationalOperator J E) v ‖u‖
      have hmax_tv := isMaxOn_radialMaxPoint h1 hv ht
      change radialEnergy (variationalPotential J) (variationalOperator J E) v t ≤
        radialEnergy (variationalPotential J) (variationalOperator J E) v tv at hmax_tv
      rw [radialEnergy_variational J hE hE0, radialEnergy_variational J hE hE0] at hmax_tv ⊢
      rw [show ‖u‖ • v = u from smul_inv_smul₀ hu_pos.ne' u]; exact hmax_tv.trans hE_tv_le
    have hu_manifold : u ∈ nehariManifold K (variationalPotential J)
        (variationalOperator J E) r R :=
      (mem_nehariManifold_iff_norm hK h1).mpr ⟨huK, hu0, hu_eq_tv⟩
    let S_open : Set L := {x : L | r₀ < ‖(x : X)‖ ∧ ‖(x : X)‖ < R₀}
    have hS_open : IsOpen S_open :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
    have hloc_L : IsLocalMax (fun x : L ↦ E x.1) x_star :=
      (hx_star_max.of_subset (s := S_open) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩).isLocalMax
        (hS_open.mem_nhds ⟨hu_eq_tv ▸ htv_Ioo.1, hu_eq_tv ▸ htv_Ioo.2⟩)
    have hfderiv_K : ∀ h ∈ K, (fderiv ℝ E u) h = 0 := fun h hh ↦ by
      let y : L := ⟨h, hh⟩
      have hcurve_cont : ContinuousAt (fun s : ℝ ↦ x_star + s • y) 0 := by fun_prop
      have hloc_s : IsLocalMax (fun s : ℝ ↦ E (u + s • h)) 0 :=
        (((show x_star + (0 : ℝ) • y = x_star by simp) ▸ hcurve_cont.tendsto).eventually
          hloc_L).mono fun s hs ↦ by simpa using hs
      have hlin : HasDerivAt (fun s : ℝ ↦ u + s • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u
      have hu_zero : u + (0 : ℝ) • h = u := by simp
      have hdE : HasFDerivAt E (fderiv ℝ E u) (u + (0 : ℝ) • h) :=
        hu_zero.symm ▸ (hE.differentiable one_ne_zero u).hasFDerivAt
      exact hloc_s.hasDerivAt_eq_zero (HasFDerivAt.comp_hasDerivAt (l := E) 0 hdE hlin)
    let w : X := variationalOperator J E u
    have hJ_zero : (J u - J w) (u - w) = 0 := by
      rw [show J u - J w = fderiv ℝ E u by simp [w], hfderiv_K (u - w) (L.sub_mem huK (hTK huK))]
    have hcrit : fderiv ℝ E u = 0 := (variationalOperator_eq_self_iff J E u).mp
      ((hJ.sub_apply_sub_eq_zero_iff hθ u w).mp hJ_zero).symm
    have hmax_cl := isMaxOn_radialEnergy_of_mem_nehariManifold hK h1 hu_manifold
    have hmax_op := isMaxOn_openAnnularInterval_of_mem_nehariManifold hK h1 hu_manifold
    rw [hfun] at hmax_cl hmax_op
    exact ⟨u, hu_manifold, huK,
      norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu_manifold, hcrit, hmax_cl, hmax_op⟩

/-- Whole-space specialization ($K = X$) of `variational_nehari_critical_point`. -/
theorem variational_nehari_critical_point_univ [Nontrivial X] {θ : ℝ → ℝ}
    {J : X ≃ₜ StrongDual ℝ X} {E : X → ℝ} {r : ℝ} {R : EReal}
    (hθ : IsNormalizationFunction θ) (hJ : IsSingleValuedDualityHomeomorph θ J)
    (hE : ContDiff ℝ 1 E) (hE0 : E 0 = 0)
    (hT : IsCompletelyContinuousOn (variationalOperator J E) Set.univ)
    (h1 : HasUniqueRadialMax Set.univ (variationalPotential J) (variationalOperator J E) r R) :
    ∃ u ∈ nehariManifold Set.univ (variationalPotential J) (variationalOperator J E) r R,
      ‖u‖ ∈ openAnnularInterval r R ∧ fderiv ℝ E u = 0 ∧
      IsMaxOn (fun t ↦ E (t • (‖u‖⁻¹ • u))) (annularInterval r R) ‖u‖ ∧
      IsMaxOn (fun t ↦ E (t • (‖u‖⁻¹ • u))) (openAnnularInterval r R) ‖u‖ := by
  obtain ⟨u, hu, _, hIoo, hcrit, hmax_cl, hmax_op⟩ :=
    variational_nehari_critical_point hθ hJ hE hE0 isNondegenerateCone_univ (mapsTo_univ _ _) hT h1
  exact ⟨u, hu, hIoo, hcrit, hmax_cl, hmax_op⟩

end VariationalMainCorollary

/-- **Necessity of complete continuity in infinite dimensions**: on $H = L^2((0, 1))$ with
$\theta = \mathrm{id}$, Riesz duality $J$, $(Mu)(x) = (2 + x) u(x)$, and
$E(u) = \frac{1}{2}\langle Mu, u\rangle - \frac{1}{4}\|u\|^4$, all hypotheses of
`variational_nehari_critical_point` on $[0, \infty)$ hold except complete continuity of
`variationalOperator J E`, yet $0$ is the unique critical point of $E$. -/
theorem not_variational_nehari_without_compactness :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let H := Lp ℝ 2 μ; let J : H ≃ₜ StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toHomeomorph
    ∃ M : H →L[ℝ] H, (∀ u : H, (M u : ℝ → ℝ) =ᵐ[μ] fun x ↦ (2 + x) * u x) ∧
      let E : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪M u, u⟫ - (1 / 4 : ℝ) * ⟪u, u⟫ ^ 2
      IsNormalizationFunction (id : ℝ → ℝ) ∧ IsSingleValuedDualityHomeomorph (id : ℝ → ℝ) J ∧
        ContDiff ℝ 1 E ∧ E 0 = 0 ∧ IsNondegenerateCone (Set.univ : Set H) ∧
        MapsTo (variationalOperator J E) Set.univ Set.univ ∧
        HasUniqueRadialMax (Set.univ : Set H) (variationalPotential J)
          (variationalOperator J E) 0 ⊤ ∧ ¬ IsCompletelyContinuousOn (variationalOperator J E)
          Set.univ ∧ (∀ u : H, fderiv ℝ E u = 0 → u = 0) ∧ ¬ ∃ u ∈ nehariManifold
          (Set.univ : Set H) (variationalPotential J) (variationalOperator J E) 0 ⊤,
          fderiv ℝ E u = 0 := by
  intro μ H J
  have hvol_Ioo : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  have : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨hvol_Ioo ▸ ENNReal.one_lt_top⟩
  have hmem_sym : MemLp (fun x : ℝ ↦ 2 + x) ∞ μ := memLp_top_of_bound (by fun_prop) 3 <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  let a : Lp ℝ ∞ μ := hmem_sym.toLp (fun x : ℝ ↦ 2 + x)
  let M : H →L[ℝ] H := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL μ ∞ 2 2 a
  have hM_ae : ∀ u : H, (M u : ℝ → ℝ) =ᵐ[μ] fun x ↦ (2 + x) * u x := fun u ↦ by
    have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2) a u
    change ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holder 2 a u : ℝ → ℝ) =ᵐ[μ] _
    filter_upwards [h1, hmem_sym.coeFn_toLp] with x hx1 hx2
    change a x = 2 + x at hx2
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hx2] at hx1; exact hx1
  refine ⟨M, hM_ae, ?_⟩; intro E
  have hE_smooth : ContDiff ℝ 1 E :=
    (contDiff_const.mul (contDiff_inner.comp (M.contDiff.prodMk contDiff_id))).sub
      (contDiff_const.mul ((contDiff_inner.comp (contDiff_id.prodMk contDiff_id)).pow 2))
  have hE0 : E 0 = 0 := by simp [E]
  have : Nontrivial H := by
    let u₁ : H := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hu₁_inner : ⟪u₁, u₁⟫ = 1 := by
      rw [L2.inner_def]
      have hae : (fun x : ℝ ↦ ⟪u₁ x, u₁ x⟫) =ᵐ[μ] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx
        change u₁ x = 1 at hx; simp [hx]
      rw [integral_congr_ae hae, integral_const, Measure.real,
        Measure.restrict_apply_univ, hvol_Ioo, ENNReal.toReal_one, one_smul]
    exact ⟨⟨u₁, 0, fun h0 ↦ by rw [h0, inner_zero_left] at hu₁_inner; norm_num at hu₁_inner⟩⟩
  have hM_symm : ∀ u w : H, ⟪M u, w⟫ = ⟪u, M w⟫ := fun u w ↦ by
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hM_ae u, hM_ae w] with x hxu hxw
    simp only [RCLike.inner_apply, conj_trivial, hxu, hxw]; ring
  have hM_bounds : ∀ v : H, ‖v‖ = 1 → 2 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ 3 := fun v hv ↦ by
    have hvv : ∫ x, ⟪v x, v x⟫ ∂μ = 1 := by
      rw [← L2.inner_def, real_inner_self_eq_norm_mul_norm, hv, mul_one]
    have hint_vv : Integrable (fun x ↦ ⟪v x, v x⟫) μ := L2.integrable_inner v v
    have hint_Mv : Integrable (fun x ↦ ⟪M v x, v x⟫) μ := L2.integrable_inner (M v) v
    rw [L2.inner_def]; refine ⟨?_, ?_⟩
    · calc (2 : ℝ) = ∫ x, 2 * ⟪v x, v x⟫ ∂μ := by rw [integral_const_mul, hvv, mul_one]
        _ ≤ ∫ x, ⟪M v x, v x⟫ ∂μ := by
          refine integral_mono_ae (hint_vv.const_mul 2) hint_Mv ?_
          filter_upwards [hM_ae v, ae_restrict_mem measurableSet_Ioo] with x hxv hxI
          simp only [RCLike.inner_apply, conj_trivial, hxv]; nlinarith [sq_nonneg (v x), hxI.1]
    · refine (integral_mono_ae hint_Mv (hint_vv.const_mul 3) ?_).trans_eq
        (by rw [integral_const_mul, hvv, mul_one])
      filter_upwards [hM_ae v, ae_restrict_mem measurableSet_Ioo] with x hxv hxI
      simp only [RCLike.inner_apply, conj_trivial, hxv]; nlinarith [sq_nonneg (v x), hxI.2]
  have h1 : HasUniqueRadialMax (Set.univ : Set H) (variationalPotential J)
      (variationalOperator J E) 0 ⊤ := by
    rw [hasUniqueRadialMax_iff]
    refine ⟨le_rfl, 1, 2, zero_lt_one, zero_le_one, one_lt_two, le_top, fun v hv ↦ ?_⟩
    have hv_norm : ‖v‖ = 1 := (mem_coneSphere_iff.mp hv).2
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hv_norm, mul_one]
    let α : ℝ := ⟪M v, v⟫; obtain ⟨hα2, hα3⟩ := hM_bounds v hv_norm
    have hα_nn : 0 ≤ α := by linarith
    have hgt : 1 < Real.sqrt α := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hlt : Real.sqrt α < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt hα_nn (by linarith)
    have hE_ray : ∀ t : ℝ, E (t • v) = α ^ 2 / 4 - (1 / 4 : ℝ) * (t ^ 2 - α) ^ 2 := fun t ↦ by
      dsimp [E, α]
      rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, hvv]; ring
    refine ⟨Real.sqrt α, ⟨hgt, hlt⟩, fun t _ ↦ ?_, fun t ht ht_max ↦ ?_⟩
    · change radialEnergy (variationalPotential J) (variationalOperator J E) v t ≤
        radialEnergy (variationalPotential J) (variationalOperator J E) v (Real.sqrt α)
      rw [radialEnergy_variational J hE_smooth hE0, radialEnergy_variational J hE_smooth hE0,
        hE_ray t, hE_ray (Real.sqrt α), Real.sq_sqrt hα_nn]; nlinarith [sq_nonneg (t ^ 2 - α)]
    · have ht0 : 0 ≤ t := by simpa using ht
      have hm := ht_max (show Real.sqrt α ∈ annularInterval 0 ⊤ by simp [Real.sqrt_nonneg α])
      change radialEnergy (variationalPotential J) (variationalOperator J E) v (Real.sqrt α) ≤
        radialEnergy (variationalPotential J) (variationalOperator J E) v t at hm
      rw [radialEnergy_variational J hE_smooth hE0, radialEnergy_variational J hE_smooth hE0,
        hE_ray (Real.sqrt α), hE_ray t, Real.sq_sqrt hα_nn] at hm
      have hsq_zero : t ^ 2 - α = 0 := by nlinarith [sq_nonneg (t ^ 2 - α)]
      have hdiff_sq : (t - Real.sqrt α) * (t + Real.sqrt α) = 0 := by
        calc (t - Real.sqrt α) * (t + Real.sqrt α) = t ^ 2 - (Real.sqrt α) ^ 2 := by ring
          _ = 0 := by rw [Real.sq_sqrt hα_nn, hsq_zero]
      rcases mul_eq_zero.mp hdiff_sq with hsub | _
      · exact sub_eq_zero.mp hsub
      · exfalso; linarith [Real.sqrt_nonneg α]
  have hcrit_zero : ∀ u : H, fderiv ℝ E u = 0 → u = 0 := fun u hcrit ↦ by
    have horth : ∀ h : H, ⟪M u - ⟪u, u⟫ • u, h⟫ = 0 := fun h ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ u + s • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u
      have hu_zero : u + (0 : ℝ) • h = u := by simp
      have hdE : HasFDerivAt E (fderiv ℝ E u) (u + (0 : ℝ) • h) :=
        hu_zero.symm ▸ (hE_smooth.differentiable one_ne_zero u).hasFDerivAt
      have hd1 : HasDerivAt (fun s : ℝ ↦ E (u + s • h)) ((fderiv ℝ E u) h) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := E) 0 hdE hlin
      have hMlin : HasDerivAt (fun s : ℝ ↦ M (u + s • h)) (M h) 0 :=
        M.hasFDerivAt.comp_hasDerivAt 0 hlin
      have hd_M : HasDerivAt (fun s : ℝ ↦ ⟪M (u + s • h), u + s • h⟫) (2 * ⟪M u, h⟫) 0 := by
        convert hMlin.inner ℝ hlin using 1; rw [hu_zero, hM_symm h u, real_inner_comm h (M u)]; ring
      have hd_n : HasDerivAt (fun s : ℝ ↦ ⟪u + s • h, u + s • h⟫) (2 * ⟪u, h⟫) 0 := by
        convert hlin.inner ℝ hlin using 1; rw [hu_zero, real_inner_comm h u]; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ E (u + s • h)) (⟪M u, h⟫ - ⟪u, u⟫ * ⟪u, h⟫) 0 := by
        dsimp [E]
        convert (hd_M.const_mul (1 / 2 : ℝ)).sub ((hd_n.pow 2).const_mul (1 / 4 : ℝ)) using 1
        rw [hu_zero]; ring
      have heq : ⟪M u, h⟫ - ⟪u, u⟫ * ⟪u, h⟫ = 0 := by simpa [hcrit] using hd2.unique hd1
      rw [inner_sub_left, inner_smul_left, conj_trivial, heq]
    let c : ℝ := ⟪u, u⟫
    have hae_eq : (M u : ℝ → ℝ) =ᵐ[μ] (c • u : H) := by
      rw [sub_eq_zero.mp (inner_self_eq_zero.mp (horth (M u - ⟪u, u⟫ • u)))]
    have hne_pt : ∀ᵐ x ∂μ, x ≠ c - 2 := by
      rw [ae_iff, show {x : ℝ | ¬ x ≠ c - 2} = {c - 2} by ext x; simp]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
    refine Lp.ext ?_
    filter_upwards [hM_ae u, hae_eq, Lp.coeFn_smul c u, Lp.coeFn_zero ℝ 2 μ, hne_pt] with
      x hxM hxc hx_smul hx0 hne
    have h1 : (2 + x) * u x = c * u x := hxM.symm.trans (hxc.trans (by simpa using hx_smul))
    exact ((mul_eq_zero.mp (by linarith : (2 + x - c) * u x = 0)).resolve_left
      fun h ↦ hne (by linarith)).trans hx0.symm
  have hno_nehari : ¬ ∃ u ∈ nehariManifold (Set.univ : Set H) (variationalPotential J)
      (variationalOperator J E) 0 ⊤, fderiv ℝ E u = 0 := fun ⟨u, hu, hcrit⟩ ↦
    ((mem_nehariManifold_iff_norm isNondegenerateCone_univ h1).mp hu).2.1 (hcrit_zero u hcrit)
  have hnot_cc : ¬ IsCompletelyContinuousOn (variationalOperator J E) Set.univ := fun hcc ↦ by
    obtain ⟨u, hu, _, hcrit, _, _⟩ := variational_nehari_critical_point_univ
      isNormalizationFunction_id isSingleValuedDualityHomeomorph_toDual hE_smooth hE0 hcc h1
    exact hno_nehari ⟨u, hu, hcrit⟩
  exact ⟨isNormalizationFunction_id, isSingleValuedDualityHomeomorph_toDual, hE_smooth, hE0,
    isNondegenerateCone_univ, mapsTo_univ _ _, h1, hnot_cc, hcrit_zero, hno_nehari⟩

end Papers.arxiv_2512_05055
