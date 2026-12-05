module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.MDP
public import PaperLib.Optimization.FirstOrder.SimplexMixture.MultiplicativeIter
public import Mathlib.Analysis.MeanInequalitiesPow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Bregman Mirror Maps on the Probability Simplex, Three-Point Descent, and Projection Lemmas

Sections 1, 2.2, 3, and 3.2.1 mirror-descent infrastructure for *Policy Mirror Descent with
Temporal Difference Learning: Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`):

- Probability simplex `simplex A`, compactness, convexity, and `PMF` bridges.
- $\ell_p$ norms (`lpNorm`) and Hölder / sup-norm comparison bounds for $p \in [1, \infty]$.
- `MirrorMap A`: convex essentially-smooth mirror map on $\Delta(\mathcal{A})$, Bregman divergence
  `bregmanDiv`, existence and uniqueness of `pmdUpdate`, and the three-point descent lemma.
- `IsStronglyConvexMirrorMap`: $\lambda$-strong convexity w.r.t. $\ell_p$,
  Bregman lower bound, and the repaired policy-shift lemma together with a standing-assumption
  counterexample to the literal
  single-state RHS formulation on line 439 of `manuscript.tex`.
- Canonical instantiations: `euclideanMirrorMap` ($\frac{1}{2}\|p\|_2^2$, $\lambda = 1$ in $\ell_2$)
  and `negEntropyMirrorMap` ($\sum_a p(a)\log p(a)$, $\lambda = 1$ in $\ell_1$ via Pinsker's
  inequality).
- Euclidean simplex projection `simplexProj`, characterization `\label{lem:proj-property}`, and
  identification `pmdUpdate_euclidean_eq_simplexProj`.

## Source correspondence

- `manuscript.tex`:
  - Eq. `\label{eq:AC-PMD-policy-update}`: `pmdUpdate`, `policyMirrorStep`.
  - Lemma `\label{lem:three-point-descent-lemma}`: `pmdUpdate_mem_rintDom`, `three_point_descent`.
  - Assumption `\label{ass:h}` & Eq. `\label{eq:Bregman-lower-bound}`: `IsStronglyConvexMirrorMap`,
    `norm_sub_sq_le_bregmanDiv`.
  - Lemma `\label{lem:policy-shift}`: `lpNorm_pmdUpdate_sub_le`, `norm_policyMirrorStep_sub_le`,
    and `policyShift_raw_counterexample` (see `README.md#formalization-notes`).
  - Lemma `\label{lem:proj-property}`: `simplexProj_eq_zero_on_compl_iff`.

## Formalization Notes

See `README.md#formalization-notes` and `policyShift_raw_counterexample` for
`\label{lem:policy-shift}` (`manuscript.tex`, line 439).
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Probability Simplex and $\ell_p$ Norms -/

section SimplexAndLp

/-- The standard probability simplex $\Delta(\mathcal{A}) \subseteq \mathbb{R}^{\mathcal{A}}$. -/
def simplex (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1}

lemma simplex_def (A : Type*) [Fintype A] :
    simplex A = {p | (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1} := rfl

@[simp, grind =]
lemma mem_simplex_iff {A : Type*} [Fintype A] {p : A → ℝ} :
    p ∈ simplex A ↔ (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1 := Iff.rfl

lemma mem_simplex_iff_isProbDist {A : Type*} [Fintype A] {p : A → ℝ} :
    p ∈ simplex A ↔ IsProbDist p :=
  ⟨fun ⟨hn, hs⟩ ↦ ⟨hn, hs⟩, fun hp ↦ ⟨hp.nonneg, hp.sum_eq_one⟩⟩

lemma isCompact_simplex (A : Type*) [Fintype A] : IsCompact (simplex A) := by
  have hclosed : IsClosed (simplex A) := by
    have heq : simplex A =
        (⋂ a : A, {p : A → ℝ | 0 ≤ p a}) ∩ {p : A → ℝ | ∑ a : A, p a = 1} := by
      ext p; simp [simplex]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a)
        continuous_const)
  have hsub : simplex A ⊆ Set.pi Set.univ (fun _ : A ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp a _
    exact ⟨hp.1 a, (single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)).trans_eq hp.2⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

lemma convex_simplex (A : Type*) [Fintype A] : Convex ℝ (simplex A) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hp.2, hq.2, mul_one, hab]

variable {A : Type*} [Fintype A]

lemma nonempty_simplex [Nonempty A] : (simplex A).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let _ : DecidableEq A := Classical.decEq A
  exact ⟨Pi.single a₀ 1, (mem_simplex_iff_isProbDist).mpr (isProbDist_pi_single a₀)⟩

/-- Convert a `PMF A` into a vector in `simplex A`. -/
noncomputable def pmfToVec (p : PMF A) : A → ℝ := fun a ↦ (p a).toReal

omit [Fintype A] in
@[simp, grind =]
lemma pmfToVec_apply (p : PMF A) (a : A) : pmfToVec p a = (p a).toReal := rfl

lemma pmfToVec_mem_simplex (p : PMF A) : pmfToVec p ∈ simplex A :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one p⟩

/-- Convert a vector `p ∈ simplex A` into a `PMF A`. -/
noncomputable def vecToPMF {p : A → ℝ} (hp : p ∈ simplex A) : PMF A :=
  ((mem_simplex_iff_isProbDist).mp hp).toPMF

@[simp]
lemma vecToPMF_apply {p : A → ℝ} (hp : p ∈ simplex A) (a : A) :
    vecToPMF hp a = ENNReal.ofReal (p a) :=
  IsProbDist.toPMF_apply ((mem_simplex_iff_isProbDist).mp hp) a

@[simp]
lemma pmfToVec_vecToPMF {p : A → ℝ} (hp : p ∈ simplex A) :
    pmfToVec (vecToPMF hp) = p := by
  ext a
  simp [pmfToVec, vecToPMF_apply, ENNReal.toReal_ofReal (hp.1 a)]

@[simp]
lemma vecToPMF_pmfToVec (p : PMF A) :
    vecToPMF (pmfToVec_mem_simplex p) = p := by
  ext a
  rw [vecToPMF_apply, pmfToVec_apply, ENNReal.ofReal_toReal (PMF.apply_ne_top p a)]

/-- The $\ell_p$ norm on `A → ℝ` for $p \in [1, \infty]$, delegating to Mathlib's `PiLp p`. -/
noncomputable def lpNorm (p : ℝ≥0∞) (v : A → ℝ) : ℝ := ‖WithLp.toLp p v‖

lemma lpNorm_def (p : ℝ≥0∞) (v : A → ℝ) : lpNorm p v = ‖WithLp.toLp p v‖ := rfl

lemma lpNorm_nonneg (p : ℝ≥0∞) (v : A → ℝ) : 0 ≤ lpNorm p v := by
  rw [lpNorm_def]
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

lemma lpNorm_neg (p : ℝ≥0∞) (v : A → ℝ) : lpNorm p (-v) = lpNorm p v := by
  rw [lpNorm_def, lpNorm_def]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp [PiLp.norm_eq_ciSup]
  · simp [PiLp.norm_eq_sum hp]

lemma lpNorm_top_eq (v : A → ℝ) : lpNorm ⊤ v = ‖v‖ := by
  rw [lpNorm_def, PiLp.norm_toLp]

lemma lpNorm_one_eq (v : A → ℝ) : lpNorm 1 v = vecL1Norm v := by
  rw [lpNorm_def, PiLp.norm_eq_of_L1, vecL1Norm_def]
  simp [Real.norm_eq_abs]

lemma lpNorm_two_sq_eq (v : A → ℝ) : lpNorm 2 v ^ 2 = ∑ a : A, (v a) ^ 2 := by
  rw [lpNorm_def, PiLp.norm_eq_of_L2]
  rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]

lemma norm_le_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (v : A → ℝ) : ‖v‖ ≤ lpNorm p v := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [lpNorm_top_eq]
  · have hpr : 0 < p.toReal := by
      have hp1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hptop hp
      linarith
    rw [pi_norm_le_iff_of_nonneg (lpNorm_nonneg p v)]
    intro a
    rw [Real.norm_eq_abs, lpNorm_def, PiLp.norm_eq_sum hpr]
    calc |v a|
        = (|v a| ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one]
      _ ≤ (∑ b : A, |v b| ^ p.toReal) ^ (1 / p.toReal) := by
          gcongr
          exact single_le_sum (fun b _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ a)
      _ = (∑ b : A, ‖WithLp.toLp p v b‖ ^ p.toReal) ^ (1 / p.toReal) := by
          simp [Real.norm_eq_abs]

lemma vecL1Norm_le_card_mul_norm (v : A → ℝ) : vecL1Norm v ≤ (Fintype.card A : ℝ) * ‖v‖ := by
  calc vecL1Norm v
      = ∑ a : A, |v a| := vecL1Norm_def v
    _ ≤ ∑ _a : A, ‖v‖ := sum_le_sum fun a _ ↦ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v a
    _ = (Fintype.card A : ℝ) * ‖v‖ := by simp [sum_const, nsmul_eq_mul]

lemma vecL1Norm_le_card_mul_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (v : A → ℝ) :
    vecL1Norm v ≤ (Fintype.card A : ℝ) * lpNorm p v :=
  (vecL1Norm_le_card_mul_norm v).trans
    (mul_le_mul_of_nonneg_left (norm_le_lpNorm hp v) (Nat.cast_nonneg _))

lemma abs_dotProduct_le_lpNorm_mul_vecL1Norm {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : A → ℝ) :
    |dotProduct u v| ≤ lpNorm p u * vecL1Norm v := by
  calc |dotProduct u v|
      = |dotProduct v u| := by rw [dotProduct_comm]
    _ ≤ vecL1Norm v * ‖u‖ := by
        by_cases hA : Nonempty A
        · exact abs_dotProduct_le_vecL1Norm_mul_norm v u
        · have : IsEmpty A := not_nonempty_iff.mp hA
          rw [vecL1Norm_def]
          simp [dotProduct]
    _ ≤ vecL1Norm v * lpNorm p u :=
        mul_le_mul_of_nonneg_left (norm_le_lpNorm hp u) (vecL1Norm_nonneg v)
    _ = lpNorm p u * vecL1Norm v := mul_comm _ _

end SimplexAndLp

/-! ### 2. Mirror Maps, Bregman Divergence, and Three-Point Descent -/

/-- Linear functional $v \mapsto \langle g, v \rangle$ as a continuous linear map on `A → ℝ`. -/
noncomputable def gradCLM {A : Type*} [Fintype A] (g : A → ℝ) : (A → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dotProduct g v
      map_add' := fun u v ↦ dotProduct_add _ _ _
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }

@[simp]
lemma gradCLM_apply {A : Type*} [Fintype A] (g v : A → ℝ) : gradCLM g v = dotProduct g v := rfl

/-- A convex, essentially-smooth mirror map $h : \mathbb{R}^{\mathcal{A}} \to \mathbb{R}$ on
$\Delta(\mathcal{A})$ with open interior domain `rintDom` intersecting $\Delta(\mathcal{A})$,
continuous and strictly convex on $\Delta(\mathcal{A})$, differentiable on `rintDom`, and
satisfying boundary steepness so every PMD step stays in `rintDom ∩ simplex A`. -/
structure MirrorMap (A : Type*) [Fintype A] where
  /-- Mirror potential $h$. -/
  h : (A → ℝ) → ℝ
  /-- Gradient $\nabla h$ on `rintDom`. -/
  grad : (A → ℝ) → (A → ℝ)
  /-- Open relative-interior domain where $h$ is differentiable. -/
  rintDom : Set (A → ℝ)
  isOpen_rintDom : IsOpen rintDom
  nonempty_rintDom_inter_simplex : (rintDom ∩ simplex A).Nonempty
  continuousOn_h : ContinuousOn h (simplex A)
  convexOn_h : ConvexOn ℝ (simplex A) h
  strictConvexOn_h : StrictConvexOn ℝ (simplex A) h
  hasFDerivAt_h : ∀ q ∈ rintDom, HasFDerivAt h (gradCLM (grad q)) q
  /-- Essential-smoothness boundary steepness: approaching `q ∈ simplex A \ rintDom` from
  `p ∈ rintDom ∩ simplex A` has arbitrarily negative directional slope. -/
  boundary_steepness : ∀ q ∈ simplex A \ rintDom, ∀ p ∈ rintDom ∩ simplex A, ∀ C : ℝ,
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, h ((1 - t) • q + t • p) - h q < C * t

section BregmanAndDescent

variable {A : Type*} [Fintype A]

/-- Bregman divergence $D_h(p \| q) = h(p) - h(q) - \langle \nabla h(q), p - q \rangle$. -/
def bregmanDiv (M : MirrorMap A) (p q : A → ℝ) : ℝ :=
  M.h p - M.h q - dotProduct (M.grad q) (p - q)

lemma bregmanDiv_def (M : MirrorMap A) (p q : A → ℝ) :
    bregmanDiv M p q = M.h p - M.h q - dotProduct (M.grad q) (p - q) := rfl

@[simp, grind =]
lemma bregmanDiv_self (M : MirrorMap A) (p : A → ℝ) : bregmanDiv M p p = 0 := by
  simp [bregmanDiv]

lemma bregmanDiv_three_point (M : MirrorMap A) (p q r : A → ℝ) :
    bregmanDiv M p r = bregmanDiv M p q + bregmanDiv M q r +
      dotProduct (M.grad q - M.grad r) (p - q) := by
  simp only [bregmanDiv, dotProduct_sub, sub_dotProduct]
  ring

lemma hasDerivAt_lineMap_of_hasFDerivAt (M : MirrorMap A) {x v : A → ℝ} {t₀ : ℝ}
    (hx : x + t₀ • v ∈ M.rintDom) :
    HasDerivAt (fun t : ℝ ↦ M.h (x + t • v)) (dotProduct (M.grad (x + t₀ • v)) v) t₀ := by
  have h1 : HasFDerivAt M.h (gradCLM (M.grad (x + t₀ • v))) (x + t₀ • v) :=
    M.hasFDerivAt_h (x + t₀ • v) hx
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ := by
    have hs : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) t₀ :=
      (hasDerivAt_id t₀).smul_const v
    simpa only [one_smul] using hs.const_add x
  have hcomp := h1.comp_hasDerivAt t₀ h2
  change HasDerivAt (fun t : ℝ ↦ M.h (x + t • v)) (gradCLM (M.grad (x + t₀ • v)) v) t₀ at hcomp
  rwa [gradCLM_apply] at hcomp

lemma bregmanDiv_nonneg (M : MirrorMap A) {p q : A → ℝ}
    (hp : p ∈ simplex A) (hq : q ∈ M.rintDom ∩ simplex A) :
    0 ≤ bregmanDiv M p q := by
  have hdir : HasDerivAt (fun t : ℝ ↦ M.h ((1 - t) • q + t • p))
      (dotProduct (M.grad q) (p - q)) 0 := by
    have heq : (fun t : ℝ ↦ M.h ((1 - t) • q + t • p)) =
        (fun t : ℝ ↦ M.h (q + t • (p - q))) := by
      ext t; congr 1; ext a; simp; ring
    rw [heq]
    have hq0 : q + (0 : ℝ) • (p - q) ∈ M.rintDom := by simpa using hq.1
    simpa using hasDerivAt_lineMap_of_hasFDerivAt M hq0
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (M.h (q + t • (p - q)) - M.h q) / t ≤ M.h p - M.h q := by
    intro t ht
    have hconv := M.convexOn_h.2 hq.2 hp (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have heq : q + t • (p - q) = (1 - t) • q + t • p := by ext a; simp; ring
    rw [heq]
    have hle : M.h ((1 - t) • q + t • p) - M.h q ≤ t * (M.h p - M.h q) := by
      simp only [smul_eq_mul] at hconv
      linarith
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have htend : Tendsto (fun t : ℝ ↦ (M.h ((1 - t) • q + t • p) - M.h q) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (dotProduct (M.grad q) (p - q))) := by
    have hderiv := hasDerivAt_iff_tendsto_slope.mp hdir
    have hderiv' := hderiv.mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ)
      (fun t (ht : (0 : ℝ) < t) ↦ ht.ne'))
    refine hderiv'.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field]
  have hle : dotProduct (M.grad q) (p - q) ≤ M.h p - M.h q := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have heq : (1 - t) • q + t • p = q + t • (p - q) := by ext a; simp; ring
    rw [heq]
    exact hslope t ht
  rw [bregmanDiv_def]
  linarith

lemma bregmanDiv_pos_of_ne (M : MirrorMap A) {p q : A → ℝ}
    (hp : p ∈ simplex A) (hq : q ∈ M.rintDom ∩ simplex A) (hne : p ≠ q) :
    0 < bregmanDiv M p q := by
  let m : A → ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm : m ∈ simplex A :=
    convex_simplex A hp hq.2 (by norm_num) (by norm_num) (by norm_num)
  have hbm : 0 ≤ bregmanDiv M m q := bregmanDiv_nonneg M hm hq
  have hsc := M.strictConvexOn_h.2 hq.2 hp hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p = m := by ext a; simp [m]; ring
  rw [heq] at hsc
  have hm_sub : m - q = (1 / 2 : ℝ) • (p - q) := by ext a; simp [m]; ring
  rw [bregmanDiv_def, hm_sub, dotProduct_smul, smul_eq_mul] at hbm
  rw [bregmanDiv_def]
  simp only [smul_eq_mul] at hsc
  linarith

lemma continuousOn_bregmanDiv_left (M : MirrorMap A) (q : A → ℝ) :
    ContinuousOn (fun p ↦ bregmanDiv M p q) (simplex A) := by
  unfold bregmanDiv
  refine (M.continuousOn_h.sub continuousOn_const).sub ?_
  exact Continuous.continuousOn
    (continuous_finsetSum Finset.univ fun a _ ↦
      continuous_const.mul ((continuous_apply a).sub continuous_const))

/-- PMD proximal objective at state vector `q_vec : A → ℝ` from `π₀`:
$p \mapsto D_h(p \| \pi_0) - \eta \langle p, q_{\mathrm{vec}} \rangle$ over $\Delta(\mathcal{A})$.
-/
def pmdObj (M : MirrorMap A) (η : ℝ) (q_vec π₀ p : A → ℝ) : ℝ :=
  bregmanDiv M p π₀ - η * dotProduct p q_vec

lemma continuousOn_pmdObj (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ) :
    ContinuousOn (pmdObj M η q_vec π₀) (simplex A) := by
  refine (continuousOn_bregmanDiv_left M π₀).sub ?_
  exact Continuous.continuousOn
    (continuous_const.mul
      (continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).mul continuous_const))

lemma existsUnique_isMinOn_pmdObj [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec : A → ℝ)
    {π₀ : A → ℝ} :
    ∃! p₀ ∈ simplex A, IsMinOn (pmdObj M η q_vec π₀) (simplex A) p₀ := by
  obtain ⟨p₁, hp₁, hmin⟩ := (isCompact_simplex A).exists_isMinOn nonempty_simplex
    (continuousOn_pmdObj M η q_vec π₀)
  refine ⟨p₁, ⟨hp₁, hmin⟩, fun p₂ ⟨hp₂, hmin₂⟩ ↦ ?_⟩
  by_contra hne
  let mid : A → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hmid : mid ∈ simplex A :=
    convex_simplex A hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hne' : p₁ ≠ p₂ := Ne.symm hne
  have hsc := M.strictConvexOn_h.2 hp₁ hp₂ hne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hobj : pmdObj M η q_vec π₀ mid < (1 / 2 : ℝ) * pmdObj M η q_vec π₀ p₁ +
      (1 / 2 : ℝ) * pmdObj M η q_vec π₀ p₂ := by
    have hmid_sub : mid - π₀ = (1 / 2 : ℝ) • (p₁ - π₀) + (1 / 2 : ℝ) • (p₂ - π₀) := by
      ext a; simp [mid]; ring
    have hmid_q : dotProduct mid q_vec =
        (1 / 2 : ℝ) * dotProduct p₁ q_vec + (1 / 2 : ℝ) * dotProduct p₂ q_vec := by
      simp [mid, add_dotProduct, smul_dotProduct]
    simp only [pmdObj, bregmanDiv]
    rw [hmid_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, hmid_q]
    simp only [smul_eq_mul] at hsc ⊢
    linarith
  have hle1 : pmdObj M η q_vec π₀ p₁ ≤ pmdObj M η q_vec π₀ mid := hmin hmid
  have hle2 : pmdObj M η q_vec π₀ p₂ ≤ pmdObj M η q_vec π₀ p₁ := hmin₂ hp₁
  have hle3 : pmdObj M η q_vec π₀ p₁ ≤ pmdObj M η q_vec π₀ p₂ := hmin hp₂
  linarith

/-- The Policy Mirror Descent update $\pi^+(\cdot \mid s) = \arg\max_{p \in \Delta(\mathcal{A})}
\{\eta \langle p, Q(s,\cdot)\rangle - D_h(p \| \pi_0)\}$. -/
noncomputable def pmdUpdate [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ) : A → ℝ :=
  Classical.choose (existsUnique_isMinOn_pmdObj M η q_vec (π₀ := π₀)).exists

lemma pmdUpdate_mem_simplex [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ) :
    pmdUpdate M η q_vec π₀ ∈ simplex A :=
  (Classical.choose_spec (existsUnique_isMinOn_pmdObj M η q_vec (π₀ := π₀)).exists).1

lemma isMinOn_pmdUpdate [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ) :
    IsMinOn (pmdObj M η q_vec π₀) (simplex A) (pmdUpdate M η q_vec π₀) :=
  (Classical.choose_spec (existsUnique_isMinOn_pmdObj M η q_vec (π₀ := π₀)).exists).2

lemma pmdUpdate_eq_of_isMinOn [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ)
    {p : A → ℝ} (hp : p ∈ simplex A) (hmin : IsMinOn (pmdObj M η q_vec π₀) (simplex A) p) :
    p = pmdUpdate M η q_vec π₀ :=
  (existsUnique_isMinOn_pmdObj M η q_vec (π₀ := π₀)).unique ⟨hp, hmin⟩
    ⟨pmdUpdate_mem_simplex M η q_vec π₀, isMinOn_pmdUpdate M η q_vec π₀⟩

/-- **Three-point descent lemma, Part I**:
the PMD minimizer always lies in $\mathrm{rint\,dom}(h) \cap \Delta(\mathcal{A})$. -/
theorem pmdUpdate_mem_rintDom [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ) :
    pmdUpdate M η q_vec π₀ ∈ M.rintDom ∩ simplex A := by
  refine ⟨?_, pmdUpdate_mem_simplex M η q_vec π₀⟩
  by_contra hnot
  obtain ⟨p_int, hp_int⟩ := M.nonempty_rintDom_inter_simplex
  set q := pmdUpdate M η q_vec π₀
  have hq : q ∈ simplex A := pmdUpdate_mem_simplex M η q_vec π₀
  let C : ℝ := dotProduct (M.grad π₀) (p_int - q) + η * dotProduct (p_int - q) q_vec - 1
  obtain ⟨t, ht, hsteep⟩ := M.boundary_steepness q ⟨hq, hnot⟩ p_int hp_int C
  let qt : A → ℝ := (1 - t) • q + t • p_int
  have hqt : qt ∈ simplex A :=
    convex_simplex A hq hp_int.2 (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hmin := isMinOn_pmdUpdate M η q_vec π₀ hqt
  have hqt_sub : qt - q = t • (p_int - q) := by ext a; simp [qt]; ring
  have hgrad : dotProduct (M.grad π₀) (qt - π₀) - dotProduct (M.grad π₀) (q - π₀) =
      t * dotProduct (M.grad π₀) (p_int - q) := by
    rw [← dotProduct_sub]
    have hsub : (qt - π₀) - (q - π₀) = t • (p_int - q) := by
      rw [← hqt_sub]; ext a; simp
    rw [hsub, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct qt q_vec - dotProduct q q_vec = t * dotProduct (p_int - q) q_vec := by
    rw [← sub_dotProduct, hqt_sub, smul_dotProduct, smul_eq_mul]
  have hdiff_obj : pmdObj M η q_vec π₀ qt - pmdObj M η q_vec π₀ q =
      (M.h qt - M.h q) -
        t * (dotProduct (M.grad π₀) (p_int - q) + η * dotProduct (p_int - q) q_vec) := by
    have hsplit : pmdObj M η q_vec π₀ qt - pmdObj M η q_vec π₀ q =
        (M.h qt - M.h q) -
          (dotProduct (M.grad π₀) (qt - π₀) - dotProduct (M.grad π₀) (q - π₀)) -
          η * (dotProduct qt q_vec - dotProduct q q_vec) := by
      simp only [pmdObj, bregmanDiv]; ring
    rw [hsplit, hgrad, hdot]; ring
  have hlt : pmdObj M η q_vec π₀ qt - pmdObj M η q_vec π₀ q < -t := by
    rw [hdiff_obj]
    have hC : C * t =
        t * (dotProduct (M.grad π₀) (p_int - q) +
          η * dotProduct (p_int - q) q_vec) - t := by
      simp only [C]; ring
    linarith
  have hneg : pmdObj M η q_vec π₀ qt < pmdObj M η q_vec π₀ q := by linarith [ht.1]
  exact hneg.not_ge hmin

/-- **Three-point descent lemma, Part II**:
for all $p \in \Delta(\mathcal{A})$,
$\eta \langle \pi^+ - p, q_{\mathrm{vec}} \rangle \ge
D_h(\pi^+ \| \pi_0) + D_h(p \| \pi^+) - D_h(p \| \pi_0)$. -/
theorem three_point_descent [Nonempty A] (M : MirrorMap A) (η : ℝ) (q_vec π₀ : A → ℝ)
    {p : A → ℝ} (hp : p ∈ simplex A) :
    η * dotProduct (pmdUpdate M η q_vec π₀ - p) q_vec ≥
      bregmanDiv M (pmdUpdate M η q_vec π₀) π₀ +
        bregmanDiv M p (pmdUpdate M η q_vec π₀) - bregmanDiv M p π₀ := by
  set q := pmdUpdate M η q_vec π₀
  have hq_mem := pmdUpdate_mem_rintDom M η q_vec π₀
  have hdir : HasDerivAt (fun t : ℝ ↦ pmdObj M η q_vec π₀ ((1 - t) • q + t • p))
      (dotProduct (M.grad q - M.grad π₀) (p - q) - η * dotProduct (p - q) q_vec) 0 := by
    have heq : (fun t : ℝ ↦ pmdObj M η q_vec π₀ ((1 - t) • q + t • p)) =
        fun t : ℝ ↦ M.h (q + t • (p - q)) - M.h π₀ -
          (dotProduct (M.grad π₀) (q - π₀) + t * dotProduct (M.grad π₀) (p - q)) -
          η * (dotProduct q q_vec + t * dotProduct (p - q) q_vec) := by
      ext t
      have h1 : (1 - t) • q + t • p = q + t • (p - q) := by ext a; simp; ring
      have h2 : q + t • (p - q) - π₀ = (q - π₀) + t • (p - q) := by ext a; simp; ring
      have h3 : dotProduct (M.grad π₀) (q + t • (p - q) - π₀) =
          dotProduct (M.grad π₀) (q - π₀) + t * dotProduct (M.grad π₀) (p - q) := by
        rw [h2, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h4 : dotProduct (q + t • (p - q)) q_vec =
          dotProduct q q_vec + t * dotProduct (p - q) q_vec := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp only [pmdObj, bregmanDiv, h1, h3, h4]
    rw [heq]
    have hq0 : q + (0 : ℝ) • (p - q) ∈ M.rintDom := by simpa using hq_mem.1
    have dh : HasDerivAt (fun t : ℝ ↦ M.h (q + t • (p - q)))
        (dotProduct (M.grad q) (p - q)) 0 := by
      simpa using hasDerivAt_lineMap_of_hasFDerivAt M hq0
    have d1 : HasDerivAt (fun _ : ℝ ↦ M.h π₀) 0 0 := hasDerivAt_const 0 _
    have d2 : HasDerivAt
        (fun t : ℝ ↦ dotProduct (M.grad π₀) (q - π₀) + t * dotProduct (M.grad π₀) (p - q))
        (dotProduct (M.grad π₀) (p - q)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * dotProduct (M.grad π₀) (p - q))
          ((1 : ℝ) * dotProduct (M.grad π₀) (p - q)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const _
      simpa only [one_mul] using hlin.const_add (dotProduct (M.grad π₀) (q - π₀))
    have d3 : HasDerivAt
        (fun t : ℝ ↦ η * (dotProduct q q_vec + t * dotProduct (p - q) q_vec))
        (η * dotProduct (p - q) q_vec) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * dotProduct (p - q) q_vec)
          ((1 : ℝ) * dotProduct (p - q) q_vec) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const _
      have hadd := hlin.const_add (dotProduct q q_vec)
      simpa only [one_mul] using hadd.const_mul η
    have hcomb := ((dh.sub d1).sub d2).sub d3
    have hdval : dotProduct (M.grad q) (p - q) - 0 - dotProduct (M.grad π₀) (p - q) -
        η * dotProduct (p - q) q_vec =
        dotProduct (M.grad q - M.grad π₀) (p - q) - η * dotProduct (p - q) q_vec := by
      simp only [sub_dotProduct]; ring
    rwa [hdval] at hcomb
  have htend : Tendsto (fun t : ℝ ↦
      (pmdObj M η q_vec π₀ ((1 - t) • q + t • p) - pmdObj M η q_vec π₀ q) / t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (dotProduct (M.grad q - M.grad π₀) (p - q) - η * dotProduct (p - q) q_vec)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp hdir
    have hd' := hd.mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ)
      (fun t (ht : (0 : ℝ) < t) ↦ ht.ne'))
    refine hd'.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field]
  have hnonneg : 0 ≤ dotProduct (M.grad q - M.grad π₀) (p - q) - η * dotProduct (p - q) q_vec := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hqt : (1 - t) • q + t • p ∈ simplex A :=
      convex_simplex A hq_mem.2 hp (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    exact div_nonneg (sub_nonneg.mpr (isMinOn_pmdUpdate M η q_vec π₀ hqt)) ht.1.le
  have h3 := bregmanDiv_three_point M p q π₀
  have hneg : dotProduct (q - p) q_vec = -dotProduct (p - q) q_vec := by
    simp only [sub_dotProduct]; ring
  have hη_neg : η * dotProduct (q - p) q_vec = -(η * dotProduct (p - q) q_vec) := by
    rw [hneg, mul_neg]
  linarith

/-! ### 3. Strong Convexity and Policy Shift -/

/-- Assumption `\label{ass:h}`: the mirror map $h$ is $\lambda$-strongly convex with respect to
the $\ell_p$ norm ($p \in [1, \infty]$, $\lambda > 0$) over $\Delta(\mathcal{A})$:
$\frac{\lambda}{2} \|x - y\|_p^2 \le D_h(x \| y)$ for all $x \in \Delta(\mathcal{A})$ and
$y \in \mathrm{rint\,dom}(h) \cap \Delta(\mathcal{A})$. -/
structure IsStronglyConvexMirrorMap (M : MirrorMap A) (p : ℝ≥0∞) (lam : ℝ) : Prop where
  p_ge_one : 1 ≤ p
  lam_pos : 0 < lam
  bregmanDiv_ge : ∀ x ∈ simplex A, ∀ y ∈ M.rintDom ∩ simplex A,
    (lam / 2) * lpNorm p (x - y) ^ 2 ≤ bregmanDiv M x y

lemma bregmanDiv_ge_half_lam_mul_norm_sq {M : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hM : IsStronglyConvexMirrorMap M p lam) {x y : A → ℝ}
    (hx : x ∈ simplex A) (hy : y ∈ M.rintDom ∩ simplex A) :
    (lam / 2) * ‖x - y‖ ^ 2 ≤ bregmanDiv M x y := by
  have h1 : ‖x - y‖ ^ 2 ≤ lpNorm p (x - y) ^ 2 := by
    have hle := norm_le_lpNorm hM.p_ge_one (x - y)
    exact sq_le_sq' (by linarith [norm_nonneg (x - y), lpNorm_nonneg p (x - y)]) hle
  exact (mul_le_mul_of_nonneg_left h1 (by linarith [hM.lam_pos])).trans (hM.bregmanDiv_ge x hx y hy)

lemma bregmanDiv_ge_vecL1Norm_sq {M : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hM : IsStronglyConvexMirrorMap M p lam) [Nonempty A] {x y : A → ℝ}
    (hx : x ∈ simplex A) (hy : y ∈ M.rintDom ∩ simplex A) :
    lam / (2 * (Fintype.card A : ℝ) ^ 2) * vecL1Norm (x - y) ^ 2 ≤ bregmanDiv M x y := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hl1 := vecL1Norm_le_card_mul_norm (x - y)
  have hsq : vecL1Norm (x - y) ^ 2 ≤ (Fintype.card A : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    have h1 := mul_self_le_mul_self (vecL1Norm_nonneg _) hl1
    nlinarith
  have hdiv : vecL1Norm (x - y) ^ 2 / (Fintype.card A : ℝ) ^ 2 ≤ ‖x - y‖ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hcard)).mpr (by linarith)
  calc lam / (2 * (Fintype.card A : ℝ) ^ 2) * vecL1Norm (x - y) ^ 2
      = (lam / 2) * (vecL1Norm (x - y) ^ 2 / (Fintype.card A : ℝ) ^ 2) := by ring
    _ ≤ (lam / 2) * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdiv (by linarith [hM.lam_pos])
    _ ≤ bregmanDiv M x y := bregmanDiv_ge_half_lam_mul_norm_sq hM hx hy

/-- **Policy shift bound (pointwise form, repaired `\label{lem:policy-shift}`)** (`manuscript.tex`
Eq. 457): at each state, $\|\pi^+ - \pi_0\|_p \le \frac{\|Q(s,\cdot)\|_1}{\lambda} \eta$. -/
theorem lpNorm_pmdUpdate_sub_le [Nonempty A] {M : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hM : IsStronglyConvexMirrorMap M p lam) {η : ℝ} (hη : 0 ≤ η) (q_vec : A → ℝ)
    {π₀ : A → ℝ} (hπ₀ : π₀ ∈ M.rintDom ∩ simplex A) :
    lpNorm p (pmdUpdate M η q_vec π₀ - π₀) ≤ vecL1Norm q_vec / lam * η := by
  set q := pmdUpdate M η q_vec π₀
  have hq := pmdUpdate_mem_rintDom M η q_vec π₀
  have h3 := three_point_descent M η q_vec π₀ hπ₀.2
  rw [bregmanDiv_self M π₀, sub_zero] at h3
  have hdiv1 := hM.bregmanDiv_ge q hq.2 π₀ hπ₀
  have hdiv2 := hM.bregmanDiv_ge π₀ hπ₀.2 q hq
  have hneg : lpNorm p (π₀ - q) = lpNorm p (q - π₀) := by
    rw [← neg_sub q π₀, lpNorm_neg]
  rw [hneg] at hdiv2
  have hsum : lam * lpNorm p (q - π₀) ^ 2 ≤ η * dotProduct (q - π₀) q_vec := by
    change η * dotProduct (q - π₀) q_vec ≥ bregmanDiv M q π₀ + bregmanDiv M π₀ q at h3
    linarith
  have hhold : dotProduct (q - π₀) q_vec ≤ lpNorm p (q - π₀) * vecL1Norm q_vec :=
    (le_abs_self _).trans (abs_dotProduct_le_lpNorm_mul_vecL1Norm hM.p_ge_one (q - π₀) q_vec)
  have hprod : lam * lpNorm p (q - π₀) ^ 2 ≤ η * (lpNorm p (q - π₀) * vecL1Norm q_vec) :=
    hsum.trans (mul_le_mul_of_nonneg_left hhold hη)
  by_cases hzero : lpNorm p (q - π₀) = 0
  · rw [hzero]
    exact mul_nonneg (div_nonneg (vecL1Norm_nonneg _) hM.lam_pos.le) hη
  · have hpos : 0 < lpNorm p (q - π₀) :=
      lt_of_le_of_ne (lpNorm_nonneg p (q - π₀)) (Ne.symm hzero)
    have h1 : lam * lpNorm p (q - π₀) ≤ η * vecL1Norm q_vec := by nlinarith
    calc lpNorm p (q - π₀)
        ≤ (η * vecL1Norm q_vec) / lam := (le_div_iff₀ hM.lam_pos).mpr (by linarith)
      _ = vecL1Norm q_vec / lam * η := by ring

/-- Policy-level PMD update $\pi^+(\cdot \mid s)$ for every state $s \in \mathcal{S}$. -/
noncomputable def policyMirrorStep {S : Type*} [Nonempty A]
    (M : MirrorMap A) (η : ℝ) (Q : S × A → ℝ) (π : S → PMF A) : S → PMF A :=
  fun s ↦ vecToPMF (pmdUpdate_mem_simplex M η (fun a ↦ Q (s, a)) (pmfToVec (π s)))

lemma policyProb_policyMirrorStep {S : Type*} [Nonempty A]
    (M : MirrorMap A) (η : ℝ) (Q : S × A → ℝ) (π : S → PMF A) (s : S) (a : A) :
    policyProb (policyMirrorStep M η Q π) (s, a) =
      pmdUpdate M η (fun b ↦ Q (s, b)) (pmfToVec (π s)) a := by
  rw [policyProb_apply, policyMirrorStep]
  change pmfToVec (vecToPMF _) a = _
  rw [pmfToVec_vecToPMF]

lemma pmfToVec_policyMirrorStep {S : Type*} [Nonempty A]
    (M : MirrorMap A) (η : ℝ) (Q : S × A → ℝ) (π : S → PMF A) (s : S) :
    pmfToVec (policyMirrorStep M η Q π s) =
      pmdUpdate M η (fun a ↦ Q (s, a)) (pmfToVec (π s)) := by
  rw [policyMirrorStep, pmfToVec_vecToPMF]

/-- **Global policy shift bound (repaired `\label{lem:policy-shift}`)** (`manuscript.tex`,
line 439): $\|\pi^+ - \pi\|_\infty \le \frac{\max_s \|Q(s,\cdot)\|_1}{\lambda} \eta$. -/
theorem norm_policyMirrorStep_sub_le {S : Type*} [Fintype S] [Nonempty S] [Nonempty A]
    {M : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ} (hM : IsStronglyConvexMirrorMap M p lam)
    {η : ℝ} (hη : 0 ≤ η) (Q : S × A → ℝ) (π : S → PMF A)
    (hπ : ∀ s, pmfToVec (π s) ∈ M.rintDom) :
    ‖policyProb (policyMirrorStep M η Q π) - policyProb π‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q (s, a)))) /
        lam * η := by
  have hrhs_nn :
      0 ≤ (Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q (s, a)))) /
        lam * η := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have h0 :
        0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q (s, a))) :=
      (vecL1Norm_nonneg _).trans
        (le_sup' (fun s : S ↦ vecL1Norm (fun a ↦ Q (s, a))) (Finset.mem_univ s₀))
    exact mul_nonneg (div_nonneg h0 hM.lam_pos.le) hη
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro ⟨s, a⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, policyProb_policyMirrorStep, policyProb_apply]
  have h1 : |pmdUpdate M η (fun b ↦ Q (s, b)) (pmfToVec (π s)) a - pmfToVec (π s) a| ≤
      ‖pmdUpdate M η (fun b ↦ Q (s, b)) (pmfToVec (π s)) - pmfToVec (π s)‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (pmdUpdate M η (fun b ↦ Q (s, b)) (pmfToVec (π s)) - pmfToVec (π s)) a
  calc |pmdUpdate M η (fun b ↦ Q (s, b)) (pmfToVec (π s)) a - (π s a).toReal|
      ≤ lpNorm p (pmdUpdate M η (fun b ↦ Q (s, b)) (pmfToVec (π s)) - pmfToVec (π s)) :=
        h1.trans (norm_le_lpNorm hM.p_ge_one _)
    _ ≤ vecL1Norm (fun b ↦ Q (s, b)) / lam * η :=
        lpNorm_pmdUpdate_sub_le hM hη (fun b ↦ Q (s, b)) ⟨hπ s, pmfToVec_mem_simplex (π s)⟩
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun s' : S ↦ vecL1Norm (fun b ↦ Q (s', b)))) /
          lam * η := by
        gcongr
        · exact hM.lam_pos.le
        · exact le_sup' (fun s' : S ↦ vecL1Norm (fun b ↦ Q (s', b))) (Finset.mem_univ s)

end BregmanAndDescent

/-! ### 4. Canonical Mirror Maps: Squared $\ell_2$ and Negative Entropy -/

section CanonicalMirrorMaps

/-- Squared Euclidean mirror map $h(p) = \frac{1}{2} \|p\|_2^2$ on $\Delta(\mathcal{A})$. -/
noncomputable def euclideanMirrorMap (A : Type*) [Fintype A] [Nonempty A] : MirrorMap A where
  h p := (1 / 2 : ℝ) * ∑ a : A, p a ^ 2
  grad p := p
  rintDom := Set.univ
  isOpen_rintDom := isOpen_univ
  nonempty_rintDom_inter_simplex := by
    obtain ⟨p, hp⟩ := nonempty_simplex (A := A)
    exact ⟨p, trivial, hp⟩
  continuousOn_h := Continuous.continuousOn
    (continuous_const.mul (continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).pow 2))
  convexOn_h := by
    refine ⟨convex_simplex A, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i : A,
        (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 ≤
          a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2) := fun i ↦ by
      have hid : a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2) -
          (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 = (1 / 2 : ℝ) * a * b * (x i - y i) ^ 2 := by
        calc a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2) -
              (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2
            = (1 / 2 : ℝ) * ((a + b) * (a * x i ^ 2 + b * y i ^ 2) - (a * x i + b * y i) ^ 2) := by
              rw [hab, one_mul]; ring
          _ = (1 / 2 : ℝ) * a * b * (x i - y i) ^ 2 := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * (x i - y i) ^ 2 := by positivity
      linarith [hid]
    calc (1 / 2 : ℝ) * ∑ i : A, (a * x i + b * y i) ^ 2
        = ∑ i : A, (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 := mul_sum ..
      _ ≤ ∑ i : A, (a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2)) :=
          sum_le_sum fun i _ ↦ hterm i
      _ = ∑ i : A, a * ((1 / 2 : ℝ) * x i ^ 2) + ∑ i : A, b * ((1 / 2 : ℝ) * y i ^ 2) :=
          sum_add_distrib
      _ = a * ((1 / 2 : ℝ) * ∑ i : A, x i ^ 2) + b * ((1 / 2 : ℝ) * ∑ i : A, y i ^ 2) := by
          simp_rw [← mul_sum]
  strictConvexOn_h := by
    refine ⟨convex_simplex A, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff : ∃ i₀ : A, x i₀ ≠ y i₀ := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    have hid : ∀ i : A,
        a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2) -
          (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 = (1 / 2 : ℝ) * a * b * (x i - y i) ^ 2 := by
      intro i
      calc a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2) -
            (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2
          = (1 / 2 : ℝ) * ((a + b) * (a * x i ^ 2 + b * y i ^ 2) - (a * x i + b * y i) ^ 2) := by
            rw [hab, one_mul]; ring
        _ = (1 / 2 : ℝ) * a * b * (x i - y i) ^ 2 := by ring
    have hterm : ∀ i : A,
        (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 ≤
          a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2) := fun i ↦ by
      have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * (x i - y i) ^ 2 := by positivity
      linarith [hid i]
    have hstrict : (1 / 2 : ℝ) * (a * x i₀ + b * y i₀) ^ 2 <
        a * ((1 / 2 : ℝ) * x i₀ ^ 2) + b * ((1 / 2 : ℝ) * y i₀ ^ 2) := by
      have hpos : 0 < (1 / 2 : ℝ) * a * b * (x i₀ - y i₀) ^ 2 :=
        mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
      linarith [hid i₀]
    calc (1 / 2 : ℝ) * ∑ i : A, (a * x i + b * y i) ^ 2
        = ∑ i : A, (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 := mul_sum ..
      _ < ∑ i : A, (a * ((1 / 2 : ℝ) * x i ^ 2) + b * ((1 / 2 : ℝ) * y i ^ 2)) :=
          sum_lt_sum (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hstrict⟩
      _ = ∑ i : A, a * ((1 / 2 : ℝ) * x i ^ 2) + ∑ i : A, b * ((1 / 2 : ℝ) * y i ^ 2) :=
          sum_add_distrib
      _ = a * ((1 / 2 : ℝ) * ∑ i : A, x i ^ 2) + b * ((1 / 2 : ℝ) * ∑ i : A, y i ^ 2) := by
          simp_rw [← mul_sum]
  hasFDerivAt_h := fun q _ ↦ by
    let pr : A → (A → ℝ) →L[ℝ] ℝ := fun a ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := A) (φ := fun _ ↦ ℝ) a : (A → ℝ) →L[ℝ] ℝ)
    have hfun : (fun x : A → ℝ ↦ (1 / 2 : ℝ) * ∑ a : A, x a ^ 2) =
        (fun x : A → ℝ ↦ (1 / 2 : ℝ) * ∑ a : A, x a * x a) := by
      ext x; congr 1; exact sum_congr rfl fun a _ ↦ sq (x a)
    rw [hfun]
    have hsum : HasFDerivAt (fun x : A → ℝ ↦ (1 / 2 : ℝ) * ∑ a : A, x a * x a)
        ((1 / 2 : ℝ) • ∑ a : A, (q a • pr a + q a • pr a)) q :=
      HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun a _ ↦
        (pr a).hasFDerivAt.mul (pr a).hasFDerivAt) (1 / 2 : ℝ)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, add_apply, smul_eq_mul,
      gradCLM_apply, dotProduct, pr, ContinuousLinearMap.proj_apply]
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  boundary_steepness := fun q ⟨_, hnot⟩ ↦ absurd trivial hnot

@[simp]
lemma bregmanDiv_euclideanMirrorMap {A : Type*} [Fintype A] [Nonempty A] (p q : A → ℝ) :
    bregmanDiv (euclideanMirrorMap A) p q = (1 / 2 : ℝ) * ∑ a : A, (p a - q a) ^ 2 := by
  change (1 / 2 : ℝ) * ∑ a : A, p a ^ 2 - (1 / 2 : ℝ) * ∑ a : A, q a ^ 2 -
      dotProduct q (p - q) = (1 / 2 : ℝ) * ∑ a : A, (p a - q a) ^ 2
  simp only [dotProduct, Pi.sub_apply]
  calc (1 / 2 : ℝ) * ∑ a : A, p a ^ 2 - (1 / 2 : ℝ) * ∑ a : A, q a ^ 2 -
        ∑ a : A, q a * (p a - q a)
      = ∑ a : A, ((1 / 2 : ℝ) * p a ^ 2 - (1 / 2 : ℝ) * q a ^ 2 - q a * (p a - q a)) := by
        simp_rw [mul_sum, ← sum_sub_distrib]
    _ = ∑ a : A, (1 / 2 : ℝ) * (p a - q a) ^ 2 := sum_congr rfl fun a _ ↦ by ring
    _ = (1 / 2 : ℝ) * ∑ a : A, (p a - q a) ^ 2 := (mul_sum ..).symm

lemma isStronglyConvex_euclideanMirrorMap (A : Type*) [Fintype A] [Nonempty A] :
    IsStronglyConvexMirrorMap (euclideanMirrorMap A) 2 1 := by
  refine ⟨by norm_num, zero_lt_one, fun x _ y _ ↦ ?_⟩
  rw [bregmanDiv_euclideanMirrorMap, lpNorm_two_sq_eq]
  norm_num

/-- Negative Shannon entropy mirror map $h(p) = \sum_{a \in \mathcal{A}} p(a) \log p(a)$ on
$\Delta(\mathcal{A})$, with open relative interior `rintDom = {p | ∀ a, 0 < p a}`. -/
noncomputable def negEntropyMirrorMap (A : Type*) [Fintype A] [Nonempty A] : MirrorMap A where
  h p := ∑ a : A, p a * Real.log (p a)
  grad p := fun a ↦ Real.log (p a) + 1
  rintDom := {p | ∀ a : A, 0 < p a}
  isOpen_rintDom := by
    have heq : {p : A → ℝ | ∀ a : A, 0 < p a} =
        ⋂ a ∈ (Finset.univ : Finset A), {p : A → ℝ | 0 < p a} := by
      ext p; simp
    rw [heq]
    exact isOpen_biInter_finset fun a _ ↦
      isOpen_lt continuous_const (continuous_apply a)
  nonempty_rintDom_inter_simplex := by
    have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ ↦ (Fintype.card A : ℝ)⁻¹, fun _ ↦ inv_pos.mpr hcard,
      fun _ ↦ (inv_pos.mpr hcard).le, ?_⟩
    simp [sum_const, nsmul_eq_mul]
  continuousOn_h := Continuous.continuousOn
    (continuous_finsetSum Finset.univ fun a _ ↦ Real.continuous_mul_log.comp (continuous_apply a))
  convexOn_h := by
    refine ⟨convex_simplex A, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ Real.convexOn_mul_log.2 (hx.1 i) (hy.1 i) ha hb hab
  strictConvexOn_h := by
    refine ⟨convex_simplex A, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : A, x i₀ ≠ y i₀ := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    have hle : ∀ i : A,
        (a * x i + b * y i) * Real.log (a * x i + b * y i) ≤
          a * (x i * Real.log (x i)) + b * (y i * Real.log (y i)) := fun i ↦
      Real.convexOn_mul_log.2 (hx.1 i) (hy.1 i) ha.le hb.le hab
    have hlt : (a * x i₀ + b * y i₀) * Real.log (a * x i₀ + b * y i₀) <
        a * (x i₀ * Real.log (x i₀)) + b * (y i₀ * Real.log (y i₀)) :=
      Real.strictConvexOn_mul_log.2 (hx.1 i₀) (hy.1 i₀) hi₀ ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  hasFDerivAt_h := fun q hq ↦ by
    let pr : A → (A → ℝ) →L[ℝ] ℝ := fun a ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := A) (φ := fun _ ↦ ℝ) a : (A → ℝ) →L[ℝ] ℝ)
    have hsum : HasFDerivAt (fun x : A → ℝ ↦ ∑ a : A, x a * Real.log (x a))
        (∑ a : A, (Real.log (q a) + 1) • pr a) q := by
      refine HasFDerivAt.fun_sum fun a _ ↦ ?_
      have hd : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log (q a) + 1) (q a) := by
        simpa [add_comm] using Real.hasDerivAt_mul_log (hq a).ne'
      have hc := hd.comp_hasFDerivAt q (pr a).hasFDerivAt
      refine hc.congr_fderiv ?_
      ext v
      simp [pr, mul_comm]
    refine hsum.congr_fderiv ?_
    ext v
    simp [sum_apply, smul_apply, pr, gradCLM_apply, dotProduct, mul_comm]
  boundary_steepness := fun q ⟨hq_sim, hq_not⟩ p ⟨hp_pos, hp_sim⟩ C ↦ by
    classical
    simp only [mem_ofPred_eq, not_forall, not_lt] at hq_not
    obtain ⟨a₀, ha₀_le⟩ := hq_not
    have ha₀ : q a₀ = 0 := le_antisymm ha₀_le (hq_sim.1 a₀)
    have hother : ∀ a : A, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) * q a + t * p a ≤ 1 ∧
        (((1 - t) * q a + t * p a) * Real.log ((1 - t) * q a + t * p a) - q a * Real.log (q a)) ≤
          t * (p a * Real.log (p a) - q a * Real.log (q a)) := by
      intro a t ht
      refine ⟨?_, ?_⟩
      · have hqle : q a ≤ 1 :=
          (single_le_sum (fun b _ ↦ hq_sim.1 b) (Finset.mem_univ a)).trans_eq hq_sim.2
        have hple : p a ≤ 1 :=
          (single_le_sum (fun b _ ↦ hp_sim.1 b) (Finset.mem_univ a)).trans_eq hp_sim.2
        nlinarith [ht.1, ht.2]
      · have hc := Real.convexOn_mul_log.2 (hq_sim.1 a) (hp_sim.1 a)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul] at hc
        linarith
    let M₀ : ℝ := ∑ a ∈ Finset.univ.erase a₀, |p a * Real.log (p a) - q a * Real.log (q a)|
    have hpa₀ : 0 < p a₀ := hp_pos a₀
    let thresh : ℝ := Real.exp ((C - M₀ - 1) / p a₀ - Real.log (p a₀))
    have hthresh_pos : 0 < thresh := Real.exp_pos _
    let t : ℝ := min (1 / 2 : ℝ) (thresh / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hthresh_pos)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_lt_thresh : t < thresh := (min_le_right _ _).trans_lt (half_lt_self hthresh_pos)
    refine ⟨t, ⟨ht_pos, ht_lt_one⟩, ?_⟩
    have hsplit : ∑ a : A, (((1 - t) * q a + t * p a) * Real.log ((1 - t) * q a + t * p a) -
          q a * Real.log (q a)) =
        (((1 - t) * q a₀ + t * p a₀) * Real.log ((1 - t) * q a₀ + t * p a₀) -
          q a₀ * Real.log (q a₀)) +
        ∑ a ∈ Finset.univ.erase a₀,
          (((1 - t) * q a + t * p a) * Real.log ((1 - t) * q a + t * p a) -
            q a * Real.log (q a)) :=
      (add_sum_erase _ _ (Finset.mem_univ a₀)).symm
    have ha₀_term : ((1 - t) * q a₀ + t * p a₀) * Real.log ((1 - t) * q a₀ + t * p a₀) -
        q a₀ * Real.log (q a₀) = t * (p a₀ * (Real.log t + Real.log (p a₀))) := by
      rw [ha₀, mul_zero, zero_add, zero_mul, sub_zero,
        Real.log_mul ht_pos.ne' hpa₀.ne']
      ring
    have hlog_t : Real.log t < (C - M₀ - 1) / p a₀ - Real.log (p a₀) := by
      calc Real.log t < Real.log thresh := Real.log_lt_log ht_pos ht_lt_thresh
        _ = (C - M₀ - 1) / p a₀ - Real.log (p a₀) := Real.log_exp _
    have hmain : t * (p a₀ * (Real.log t + Real.log (p a₀))) < t * (C - M₀ - 1) := by
      refine mul_lt_mul_of_pos_left ?_ ht_pos
      have hmul := mul_lt_mul_of_pos_left
        (by linarith : Real.log t + Real.log (p a₀) < (C - M₀ - 1) / p a₀) hpa₀
      rwa [mul_div_cancel₀ _ hpa₀.ne'] at hmul
    have hrest : ∑ a ∈ Finset.univ.erase a₀,
        (((1 - t) * q a + t * p a) * Real.log ((1 - t) * q a + t * p a) -
          q a * Real.log (q a)) ≤ t * M₀ := by
      calc ∑ a ∈ Finset.univ.erase a₀,
              (((1 - t) * q a + t * p a) * Real.log ((1 - t) * q a + t * p a) -
                q a * Real.log (q a))
          ≤ ∑ a ∈ Finset.univ.erase a₀, t * (p a * Real.log (p a) - q a * Real.log (q a)) :=
            sum_le_sum fun a _ ↦ (hother a t ⟨ht_pos, ht_lt_one⟩).2
        _ ≤ ∑ a ∈ Finset.univ.erase a₀, t * |p a * Real.log (p a) - q a * Real.log (q a)| :=
            sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
        _ = t * M₀ := (mul_sum ..).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib]
    rw [hsplit, ha₀_term]
    linarith

lemma bregmanDiv_negEntropyMirrorMap {A : Type*} [Fintype A] [Nonempty A] {p q : A → ℝ}
    (hp : p ∈ simplex A) (hq : q ∈ (negEntropyMirrorMap A).rintDom ∩ simplex A) :
    bregmanDiv (negEntropyMirrorMap A) p q = ∑ a : A, p a * Real.log (p a / q a) := by
  change ∑ a : A, p a * Real.log (p a) - ∑ a : A, q a * Real.log (q a) -
      dotProduct (fun a ↦ Real.log (q a) + 1) (p - q) = ∑ a : A, p a * Real.log (p a / q a)
  simp only [dotProduct, Pi.sub_apply]
  have hterm : ∀ a : A,
      p a * Real.log (p a) - q a * Real.log (q a) - (Real.log (q a) + 1) * (p a - q a) =
        p a * Real.log (p a / q a) - (p a - q a) := by
    intro a
    rcases (hp.1 a).eq_or_lt with hpa0 | hpa_pos
    · rw [← hpa0]
      simp [zero_div]
      ring
    · rw [Real.log_div hpa_pos.ne' (hq.1 a).ne']
      ring
  calc ∑ a : A, p a * Real.log (p a) - ∑ a : A, q a * Real.log (q a) -
        ∑ a : A, (Real.log (q a) + 1) * (p a - q a)
      = ∑ a : A, (p a * Real.log (p a) - q a * Real.log (q a) -
          (Real.log (q a) + 1) * (p a - q a)) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
    _ = ∑ a : A, (p a * Real.log (p a / q a) - (p a - q a)) :=
        sum_congr rfl fun a _ ↦ hterm a
    _ = ∑ a : A, p a * Real.log (p a / q a) - (∑ a : A, p a - ∑ a : A, q a) := by
        rw [sum_sub_distrib, sum_sub_distrib]
    _ = ∑ a : A, p a * Real.log (p a / q a) := by rw [hp.2, hq.2.2, sub_self, sub_zero]

/-- Negative entropy is $1$-strongly convex w.r.t. $\ell_1$ over $\Delta(\mathcal{A})$ by
Pinsker's inequality (`TauCeti.two_mul_sq_measureReal_sub_le_klDiv`). -/
lemma isStronglyConvex_negEntropyMirrorMap (A : Type*) [Fintype A] [Nonempty A] :
    IsStronglyConvexMirrorMap (negEntropyMirrorMap A) 1 1 := by
  classical
  refine ⟨le_rfl, zero_lt_one, fun x hx y hy ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ a : A, x a * Real.log (x a / y a) := by
    rw [← bregmanDiv_negEntropyMirrorMap hx hy]
    exact bregmanDiv_nonneg (negEntropyMirrorMap A) hx hy
  rw [bregmanDiv_negEntropyMirrorMap hx hy, lpNorm_one_eq, vecL1Norm_def]
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  have hx_prob : IsProbDist x := (mem_simplex_iff_isProbDist).mp hx
  have hy_prob : IsProbDist y := (mem_simplex_iff_isProbDist).mp hy.2
  have habs : ∀ a, y a = 0 → x a = 0 := fun a hya ↦ absurd hya (hy.1 a).ne'
  let S_pos : Finset A := Finset.univ.filter (fun a ↦ y a ≤ x a)
  have hsum_eq : ∑ a : A, (x a - y a) = 0 := by rw [sum_sub_distrib, hx.2, hy.2.2, sub_self]
  have hpos_part : ∑ a ∈ S_pos, |x a - y a| = ∑ a ∈ S_pos, (x a - y a) :=
    sum_congr rfl fun a ha ↦ abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ha).2)
  have hneg_part : ∑ a ∈ S_posᶜ, |x a - y a| = -∑ a ∈ S_posᶜ, (x a - y a) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a ha ↦ abs_of_neg
      (sub_neg.mpr (not_le.mp fun h ↦ (mem_compl.mp ha) (mem_filter.mpr ⟨Finset.mem_univ a, h⟩)))
  have hcomp : ∑ a ∈ S_posᶜ, (x a - y a) = -∑ a ∈ S_pos, (x a - y a) := by
    linarith [sum_add_sum_compl S_pos (fun a ↦ x a - y a)]
  have hL1 : ∑ a : A, |x a - y a| = 2 * (∑ a ∈ S_pos, x a - ∑ a ∈ S_pos, y a) := by
    rw [← sum_add_sum_compl S_pos (fun a ↦ |x a - y a|), hpos_part, hneg_part, hcomp, neg_neg,
      sum_sub_distrib]
    ring
  have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := hx_prob.toPMF.toMeasure) (ν := hy_prob.toPMF.toMeasure) (s := (S_pos : Set A))
    (Finset.measurableSet S_pos)
  rw [PaperLib.Optimization.SimplexMixture.klDiv_toPMF_toMeasure_eq_ofReal_sum
    hy_prob hx_prob habs] at hpin
  have hmeas_x : hx_prob.toPMF.toMeasure.real (S_pos : Set A) = ∑ a ∈ S_pos, x a := by
    rw [Measure.real, PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun a _ ↦
      PMF.apply_ne_top _ a)]
    exact sum_congr rfl fun a _ ↦ by
      rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hx.1 a)]
  have hmeas_y : hy_prob.toPMF.toMeasure.real (S_pos : Set A) = ∑ a ∈ S_pos, y a := by
    rw [Measure.real, PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun a _ ↦
      PMF.apply_ne_top _ a)]
    exact sum_congr rfl fun a _ ↦ by
      rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hy.2.1 a)]
  rw [hmeas_x, hmeas_y] at hpin
  have hreal : 2 * (∑ a ∈ S_pos, x a - ∑ a ∈ S_pos, y a) ^ 2 ≤
      ∑ a : A, x a * Real.log (x a / y a) := by
    rw [← ENNReal.ofReal_le_ofReal_iff hsum_nn]
    simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow (sub_nonneg.mpr
      (sum_le_sum fun a ha ↦ (mem_filter.mp ha).2))] using hpin
  calc (1 : ℝ) / 2 * (∑ i : A, |(x - y) i|) ^ 2
      = (1 / 2 : ℝ) * (∑ a : A, |x a - y a|) ^ 2 := by simp only [Pi.sub_apply]
    _ = 2 * (∑ a ∈ S_pos, x a - ∑ a ∈ S_pos, y a) ^ 2 := by rw [hL1]; ring
    _ ≤ ∑ a : A, x a * Real.log (x a / y a) := hreal

end CanonicalMirrorMaps

/-! ### 5. Euclidean Simplex Projection -/

section SimplexProj

variable {A : Type*} [Fintype A]

/-- Euclidean projection $\mathrm{Proj}_{\Delta(\mathcal{A})}(p)$ onto the probability simplex. -/
noncomputable def simplexProj [Nonempty A] (p : A → ℝ) : A → ℝ :=
  pmdUpdate (euclideanMirrorMap A) 1 p 0

lemma simplexProj_mem_simplex [Nonempty A] (p : A → ℝ) : simplexProj p ∈ simplex A :=
  pmdUpdate_mem_simplex (euclideanMirrorMap A) 1 p 0

lemma isMinOn_simplexProj [Nonempty A] (p : A → ℝ) :
    IsMinOn (fun x : A → ℝ ↦ ∑ a : A, (x a - p a) ^ 2) (simplex A) (simplexProj p) := by
  intro x hx
  have hmin := isMinOn_pmdUpdate (euclideanMirrorMap A) 1 p 0 hx
  simp only [pmdObj, bregmanDiv_euclideanMirrorMap, Pi.zero_apply, sub_zero,
    one_mul, dotProduct] at hmin
  change (1 / 2 : ℝ) * ∑ a : A, simplexProj p a ^ 2 - ∑ a : A, simplexProj p a * p a ≤
    (1 / 2 : ℝ) * ∑ a : A, x a ^ 2 - ∑ a : A, x a * p a at hmin
  have hconst : ∀ y : A → ℝ, ∑ a : A, (y a - p a) ^ 2 =
      2 * ((1 / 2 : ℝ) * ∑ a : A, y a ^ 2 - ∑ a : A, y a * p a) + ∑ a : A, p a ^ 2 := by
    intro y
    rw [mul_sub, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  change ∑ a : A, (simplexProj p a - p a) ^ 2 ≤ ∑ a : A, (x a - p a) ^ 2
  rw [hconst (simplexProj p), hconst x]
  linarith

lemma simplexProj_eq_of_isMinOn [Nonempty A] (p x : A → ℝ) (hx : x ∈ simplex A)
    (hmin : IsMinOn (fun y : A → ℝ ↦ ∑ a : A, (y a - p a) ^ 2) (simplex A) x) :
    x = simplexProj p := by
  refine pmdUpdate_eq_of_isMinOn (euclideanMirrorMap A) 1 p 0 hx fun y hy ↦ ?_
  have hxy : ∑ a : A, (x a - p a) ^ 2 ≤ ∑ a : A, (y a - p a) ^ 2 := hmin hy
  simp only [pmdObj, bregmanDiv_euclideanMirrorMap, Pi.zero_apply, sub_zero,
    one_mul, dotProduct]
  have hconst : ∀ z : A → ℝ, (1 / 2 : ℝ) * ∑ a : A, z a ^ 2 - ∑ a : A, z a * p a =
      (1 / 2 : ℝ) * (∑ a : A, (z a - p a) ^ 2 - ∑ a : A, p a ^ 2) := by
    intro z
    calc (1 / 2 : ℝ) * ∑ a : A, z a ^ 2 - ∑ a : A, z a * p a
        = ∑ a : A, ((1 / 2 : ℝ) * z a ^ 2 - z a * p a) := by rw [mul_sum, ← sum_sub_distrib]
      _ = ∑ a : A, (1 / 2 : ℝ) * ((z a - p a) ^ 2 - p a ^ 2) :=
          sum_congr rfl fun a _ ↦ by ring
      _ = (1 / 2 : ℝ) * (∑ a : A, (z a - p a) ^ 2 - ∑ a : A, p a ^ 2) := by
          rw [← mul_sum, ← sum_sub_distrib]
  change (1 / 2 : ℝ) * ∑ a : A, x a ^ 2 - ∑ a : A, x a * p a ≤
    (1 / 2 : ℝ) * ∑ a : A, y a ^ 2 - ∑ a : A, y a * p a
  rw [hconst x, hconst y]
  linarith

/-- Identification of the Euclidean PMD update with `simplexProj`:
$\arg\max_{y \in \Delta(\mathcal{A})} \{\eta \langle y, Q \rangle - \frac{1}{2}\|y - \pi_0\|_2^2\} =
\mathrm{Proj}_{\Delta(\mathcal{A})}(\pi_0 + \eta Q)$. -/
theorem pmdUpdate_euclidean_eq_simplexProj [Nonempty A] (η : ℝ) (q_vec π₀ : A → ℝ) :
    pmdUpdate (euclideanMirrorMap A) η q_vec π₀ = simplexProj (π₀ + η • q_vec) := by
  symm
  refine (simplexProj_eq_of_isMinOn (π₀ + η • q_vec) _
    (pmdUpdate_mem_simplex (euclideanMirrorMap A) η q_vec π₀) fun y hy ↦ ?_).symm
  have hmin := isMinOn_pmdUpdate (euclideanMirrorMap A) η q_vec π₀ hy
  change bregmanDiv (euclideanMirrorMap A) (pmdUpdate (euclideanMirrorMap A) η q_vec π₀) π₀ -
      η * dotProduct (pmdUpdate (euclideanMirrorMap A) η q_vec π₀) q_vec ≤
    bregmanDiv (euclideanMirrorMap A) y π₀ - η * dotProduct y q_vec at hmin
  simp only [bregmanDiv_euclideanMirrorMap, dotProduct] at hmin
  have hconst : ∀ z : A → ℝ,
      ∑ a : A, (z a - (π₀ + η • q_vec) a) ^ 2 =
        2 * ((1 / 2 : ℝ) * ∑ a : A, (z a - π₀ a) ^ 2 - η * ∑ a : A, z a * q_vec a) +
          ∑ a : A, (2 * η * π₀ a * q_vec a + η ^ 2 * q_vec a ^ 2) := by
    intro z
    calc ∑ a : A, (z a - (π₀ + η • q_vec) a) ^ 2
        = ∑ a : A, ((z a - π₀ a) ^ 2 - 2 * η * (z a * q_vec a) +
            (2 * η * π₀ a * q_vec a + η ^ 2 * q_vec a ^ 2)) :=
          sum_congr rfl fun a _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = ∑ a : A, (z a - π₀ a) ^ 2 - 2 * η * ∑ a : A, z a * q_vec a +
            ∑ a : A, (2 * η * π₀ a * q_vec a + η ^ 2 * q_vec a ^ 2) := by
          simp_rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = 2 * ((1 / 2 : ℝ) * ∑ a : A, (z a - π₀ a) ^ 2 - η * ∑ a : A, z a * q_vec a) +
            ∑ a : A, (2 * η * π₀ a * q_vec a + η ^ 2 * q_vec a ^ 2) := by ring
  change ∑ a : A, (pmdUpdate (euclideanMirrorMap A) η q_vec π₀ a - (π₀ + η • q_vec) a) ^ 2 ≤
    ∑ a : A, (y a - (π₀ + η • q_vec) a) ^ 2
  rw [hconst _, hconst y]
  linarith

/-- First-order variational characterization of `simplexProj`:
`y = simplexProj p` iff `y ∈ simplex A` and
`∀ z ∈ simplex A, ∑ a, (y a - p a) * (z a - y a) ≥ 0`. -/
lemma simplexProj_kkt [Nonempty A] (p z : A → ℝ) (hz : z ∈ simplex A) :
    0 ≤ ∑ a : A, (simplexProj p a - p a) * (z a - simplexProj p a) := by
  have h3 := three_point_descent (euclideanMirrorMap A) 1 p 0 hz
  change 1 * dotProduct (simplexProj p - z) p ≥
    bregmanDiv (euclideanMirrorMap A) (simplexProj p) 0 +
      bregmanDiv (euclideanMirrorMap A) z (simplexProj p) -
        bregmanDiv (euclideanMirrorMap A) z 0 at h3
  simp only [bregmanDiv_euclideanMirrorMap, Pi.zero_apply, sub_zero, one_mul, dotProduct] at h3
  have hid : ∑ a : A, (simplexProj p a - p a) * (z a - simplexProj p a) =
      (1 / 2 : ℝ) * ∑ a : A, (z a) ^ 2 - (1 / 2 : ℝ) * ∑ a : A, (simplexProj p a) ^ 2 -
        (1 / 2 : ℝ) * ∑ a : A, (z a - simplexProj p a) ^ 2 -
          ∑ a : A, (z a - simplexProj p a) * p a := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  have hneg : ∑ a : A, (simplexProj p a - z a) * p a =
      -∑ a : A, (z a - simplexProj p a) * p a := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [hid]
  simp only [Pi.sub_apply] at h3
  linarith

/-- **Simplex projection support characterization** (`\label{lem:proj-property}`, Liu et al.
Lemma 7): for disjoint nonempty sets $B, C$ partitioning $\mathcal{A}$,
$(\forall a' \in C,\; \mathrm{Proj}_{\Delta(\mathcal{A})}(p)_{a'} = 0) \iff
1 \le \sum_{a \in B} \max(p_a - \max_{a' \in C} p_{a'}, 0)$. -/
theorem simplexProj_eq_zero_on_compl_iff [Nonempty A] [DecidableEq A] (B C : Finset A)
    (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint B C) (hunion : B ∪ C = Finset.univ)
    (p : A → ℝ) :
    (∀ a' ∈ C, simplexProj p a' = 0) ↔
      1 ≤ ∑ a ∈ B, max (p a - C.sup' hC p) 0 := by
  set y := simplexProj p
  have hy := simplexProj_mem_simplex p
  let M_C : ℝ := C.sup' hC p
  constructor
  · intro hyC
    have hsumB : ∑ a ∈ B, y a = 1 := by
      have htot := hy.2
      rw [← hunion, sum_union hdisj] at htot
      have hC0 : ∑ a' ∈ C, y a' = 0 := sum_eq_zero fun a' ha' ↦ hyC a' ha'
      linarith
    obtain ⟨c₀, hc₀C, hc₀_eq⟩ := exists_mem_eq_sup' hC p
    have hMC_eq : M_C = p c₀ := hc₀_eq
    have hy_le : ∀ a ∈ B, y a > 0 → p a - M_C ≥ y a := by
      intro a ha hya
      let z : A → ℝ := fun b ↦ if b = a then 0 else if b = c₀ then y c₀ + y a else y b
      have hac : a ≠ c₀ := fun heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hc₀C)
      have hz : z ∈ simplex A := by
        refine ⟨fun b ↦ ?_, ?_⟩
        · by_cases h1 : b = a
          · simp [z, h1]
          · by_cases h2 : b = c₀
            · subst h2
              simp only [z, hac.symm, ↓reduceIte]
              exact add_nonneg (hy.1 b) (hy.1 a)
            · simp only [z, h1, ↓reduceIte, h2]
              exact hy.1 b
        · have hsub : ∑ b : A, z b = ∑ b : A, y b := by
            have hz_add :
                ∑ b : A, z b = z a + z c₀ + ∑ b ∈ (Finset.univ.erase a).erase c₀, z b := by
              rw [← add_sum_erase _ _ (Finset.mem_univ a),
                ← add_sum_erase _ _ (mem_erase.mpr ⟨hac.symm, Finset.mem_univ c₀⟩)]
              ring
            have hy_add :
                ∑ b : A, y b = y a + y c₀ + ∑ b ∈ (Finset.univ.erase a).erase c₀, y b := by
              rw [← add_sum_erase _ _ (Finset.mem_univ a),
                ← add_sum_erase _ _ (mem_erase.mpr ⟨hac.symm, Finset.mem_univ c₀⟩)]
              ring
            rw [hz_add, hy_add]
            have hza : z a = 0 := by simp [z]
            have hzc : z c₀ = y c₀ + y a := by simp [z, hac.symm]
            have hrest : ∑ b ∈ (Finset.univ.erase a).erase c₀, z b =
                ∑ b ∈ (Finset.univ.erase a).erase c₀, y b := by
              refine sum_congr rfl fun b hb ↦ ?_
              have hb1 : b ≠ a := (mem_erase.mp (mem_erase.mp hb).2).1
              have hb2 : b ≠ c₀ := (mem_erase.mp hb).1
              simp [z, hb1, hb2]
            rw [hza, hzc, hrest]; ring
          rw [hsub, hy.2]
      have hkkt := simplexProj_kkt p z hz
      have hterm : ∑ b : A, (y b - p b) * (z b - y b) =
          ((y a - p a) * (0 - y a) + (y c₀ - p c₀) * y a) := by
        have h1 : ∀ b ∈ (Finset.univ.erase a).erase c₀, (y b - p b) * (z b - y b) = 0 := by
          intro b hb
          have hb1 : b ≠ a := (mem_erase.mp (mem_erase.mp hb).2).1
          have hb2 : b ≠ c₀ := (mem_erase.mp hb).1
          simp [z, hb1, hb2]
        rw [← add_sum_erase _ _ (Finset.mem_univ a),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hac.symm, Finset.mem_univ c₀⟩),
          sum_eq_zero h1, add_zero]
        have hza : z a = 0 := by simp [z]
        have hzc : z c₀ = y c₀ + y a := by simp [z, hac.symm]
        rw [hza, hzc]; ring
      change ∑ b : A, (y b - p b) * (z b - y b) ≥ 0 at hkkt
      rw [hterm, hyC c₀ hc₀C, ← hMC_eq] at hkkt
      have hmul : y a * (p a - M_C - y a) ≥ 0 := by linarith
      nlinarith
    calc (1 : ℝ) = ∑ a ∈ B, y a := hsumB.symm
      _ ≤ ∑ a ∈ B, max (p a - M_C) 0 := by
          refine sum_le_sum fun a ha ↦ ?_
          rcases (hy.1 a).eq_or_lt with h0 | hpos
          · change 0 = y a at h0
            rw [← h0]
            exact le_max_right _ _
          · exact (hy_le a ha hpos).trans (le_max_left _ _)
  · intro hsum_ge
    have hB_nonempty : Nonempty B := ⟨hB.choose, hB.choose_spec⟩
    let pB : B → ℝ := fun a ↦ p a.1
    let yB := simplexProj pB
    have hyB := simplexProj_mem_simplex pB
    let y_ext : A → ℝ := fun a ↦ if ha : a ∈ B then yB ⟨a, ha⟩ else 0
    have hy_ext_sim : y_ext ∈ simplex A := by
      refine ⟨fun a ↦ ?_, ?_⟩
      · by_cases ha : a ∈ B
        · simp only [y_ext, ha, ↓reduceDIte]
          exact hyB.1 ⟨a, ha⟩
        · simp only [y_ext, ha, ↓reduceDIte, le_rfl]
      · rw [← hunion, sum_union hdisj]
        have hBsum : ∑ a ∈ B, y_ext a = 1 := by
          calc ∑ a ∈ B, y_ext a = ∑ a ∈ B.attach, yB a := by
                rw [← Finset.sum_attach (f := y_ext)]
                exact sum_congr rfl fun a _ ↦ by simp [y_ext, a.2]
            _ = ∑ a : B, yB a := rfl
            _ = 1 := hyB.2
        have hCsum : ∑ a ∈ C, y_ext a = 0 := sum_eq_zero fun a ha ↦ by
          have hna : a ∉ B := Finset.disjoint_right.mp hdisj ha
          simp [y_ext, hna]
        linarith
    have hB_kkt : ∀ z : B → ℝ, z ∈ simplex B →
        0 ≤ ∑ b : B, (yB b - pB b) * (z b - yB b) :=
      fun z hz ↦ simplexProj_kkt pB z hz
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun b : B ↦ yB b - pB b)
    have hμ_le : ∀ b : B, μ ≤ yB b - pB b := fun b ↦ inf'_le _ (Finset.mem_univ b)
    have hμ_eq : ∀ b : B, 0 < yB b → yB b - pB b = μ := by
      intro b hb_pos
      obtain ⟨b₁, _, hb₁⟩ :=
        exists_mem_eq_inf' Finset.univ_nonempty (fun b' : B ↦ yB b' - pB b')
      have hle_b : μ ≤ yB b - pB b := hμ_le b
      by_contra hne
      have hlt : μ < yB b - pB b := lt_of_le_of_ne hle_b (Ne.symm hne)
      have hbb₁ : b ≠ b₁ := by intro heq; rw [heq, ← hb₁] at hlt; exact lt_irrefl _ hlt
      let zB : B → ℝ := fun x ↦ if x = b then 0 else if x = b₁ then yB b₁ + yB b else yB x
      have hzB : zB ∈ simplex B := by
        refine ⟨fun x ↦ ?_, ?_⟩
        · by_cases h1 : x = b
          · simp [zB, h1]
          · by_cases h2 : x = b₁
            · subst h2
              simp only [zB, hbb₁.symm, ↓reduceIte]
              exact add_nonneg (hyB.1 x) (hyB.1 b)
            · simp only [zB, h1, ↓reduceIte, h2]
              exact hyB.1 x
        · have hz_add :
              ∑ x : B, zB x = zB b + zB b₁ + ∑ x ∈ (Finset.univ.erase b).erase b₁, zB x := by
            rw [← add_sum_erase _ _ (Finset.mem_univ b),
              ← add_sum_erase _ _ (mem_erase.mpr ⟨hbb₁.symm, Finset.mem_univ b₁⟩)]
            ring
          have hy_add :
              ∑ x : B, yB x = yB b + yB b₁ + ∑ x ∈ (Finset.univ.erase b).erase b₁, yB x := by
            rw [← add_sum_erase _ _ (Finset.mem_univ b),
              ← add_sum_erase _ _ (mem_erase.mpr ⟨hbb₁.symm, Finset.mem_univ b₁⟩)]
            ring
          rw [hz_add, ← hyB.2, hy_add]
          have hzb : zB b = 0 := by simp [zB]
          have hzb1 : zB b₁ = yB b₁ + yB b := by simp [zB, hbb₁.symm]
          have hrest : ∑ x ∈ (Finset.univ.erase b).erase b₁, zB x =
              ∑ x ∈ (Finset.univ.erase b).erase b₁, yB x := by
            refine sum_congr rfl fun x hx ↦ ?_
            have h1 : x ≠ b := (mem_erase.mp (mem_erase.mp hx).2).1
            have h2 : x ≠ b₁ := (mem_erase.mp hx).1
            simp [zB, h1, h2]
          rw [hzb, hzb1, hrest]; ring
      have hkkt := hB_kkt zB hzB
      have hterm : ∑ x : B, (yB x - pB x) * (zB x - yB x) =
          (yB b - pB b) * (0 - yB b) + (yB b₁ - pB b₁) * yB b := by
        have h1 : ∀ x ∈ (Finset.univ.erase b).erase b₁, (yB x - pB x) * (zB x - yB x) = 0 := by
          intro x hx
          have hx1 : x ≠ b := (mem_erase.mp (mem_erase.mp hx).2).1
          have hx2 : x ≠ b₁ := (mem_erase.mp hx).1
          simp [zB, hx1, hx2]
        rw [← add_sum_erase _ _ (Finset.mem_univ b),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hbb₁.symm, Finset.mem_univ b₁⟩),
          sum_eq_zero h1, add_zero]
        have hzb : zB b = 0 := by simp [zB]
        have hzb1 : zB b₁ = yB b₁ + yB b := by simp [zB, hbb₁.symm]
        rw [hzb, hzb1]; ring
      rw [hterm, ← hb₁] at hkkt
      nlinarith [hb_pos]
    have hμ_le_neg_MC : μ ≤ -M_C := by
      by_contra hgt
      push Not at hgt
      have hle_max : ∀ b : B, max (p b.1 - M_C) 0 ≤ yB b := by
        intro b
        rcases (hyB.1 b).eq_or_lt with h0 | hpos
        · change 0 = yB b at h0
          have hle : μ ≤ -p b.1 := by
            have hb := hμ_le b
            change μ ≤ yB b - p b.1 at hb
            rw [← h0, zero_sub] at hb
            exact hb
          have hlt0 : p b.1 - M_C < 0 := by linarith
          rw [← h0, max_eq_right hlt0.le]
        · have heq := hμ_eq b hpos
          have h1 : p b.1 - M_C < yB b := by linarith
          exact max_le h1.le hpos.le
      obtain ⟨b₀, _, hb₀⟩ : ∃ b₀ ∈ (Finset.univ : Finset B), 0 < yB b₀ := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ b : B, yB b = 0 :=
          sum_eq_zero fun b hb ↦ le_antisymm (hall b hb) (hyB.1 b)
        linarith [hyB.2]
      have hlt_b₀ : max (p b₀.1 - M_C) 0 < yB b₀ := by
        have heq := hμ_eq b₀ hb₀
        exact max_lt (by linarith) hb₀
      have hsum_lt : ∑ b : B, max (p b.1 - M_C) 0 < ∑ b : B, yB b :=
        sum_lt_sum (fun b _ ↦ hle_max b) ⟨b₀, Finset.mem_univ b₀, hlt_b₀⟩
      have hB_sum_eq : ∑ a ∈ B, max (p a - M_C) 0 = ∑ b : B, max (p b.1 - M_C) 0 := by
        rw [← Finset.sum_attach (f := fun a ↦ max (p a - M_C) 0)]
        rfl
      change 1 ≤ ∑ a ∈ B, max (p a - M_C) 0 at hsum_ge
      rw [hB_sum_eq] at hsum_ge
      linarith [hyB.2]
    have hy_ext_min : IsMinOn (fun x : A → ℝ ↦ ∑ a : A, (x a - p a) ^ 2) (simplex A) y_ext := by
      intro z hz
      have hterm : ∀ a : A, (y_ext a - p a) * (z a - y_ext a) ≥ μ * (z a - y_ext a) := by
        intro a
        by_cases ha : a ∈ B
        · have hdiff : y_ext a - p a = yB ⟨a, ha⟩ - pB ⟨a, ha⟩ := by simp [y_ext, ha, pB]
          rw [hdiff]
          rcases (hyB.1 ⟨a, ha⟩).eq_or_lt with h0 | hpos
          · change 0 = yB ⟨a, ha⟩ at h0
            have hy0 : y_ext a = 0 := by simp [y_ext, ha, ← h0]
            have hza : 0 ≤ z a - y_ext a := by rw [hy0, sub_zero]; exact hz.1 a
            exact mul_le_mul_of_nonneg_right (hμ_le ⟨a, ha⟩) hza
          · rw [hμ_eq ⟨a, ha⟩ hpos]
        · have haC : a ∈ C := by
            have := Finset.mem_univ a
            rw [← hunion, Finset.mem_union] at this
            exact this.resolve_left ha
          have hya0 : y_ext a = 0 := by simp [y_ext, ha]
          rw [hya0, zero_sub, sub_zero]
          have hpa_le : p a ≤ M_C := le_sup' p haC
          have hneg_le : μ ≤ -p a := hμ_le_neg_MC.trans (neg_le_neg hpa_le)
          exact mul_le_mul_of_nonneg_right hneg_le (hz.1 a)
      have hkkt_ext : 0 ≤ ∑ a : A, (y_ext a - p a) * (z a - y_ext a) := by
        calc (0 : ℝ) = μ * (∑ a : A, z a - ∑ a : A, y_ext a) := by
              rw [hz.2, hy_ext_sim.2, sub_self, mul_zero]
          _ = ∑ a : A, μ * (z a - y_ext a) := by rw [← sum_sub_distrib, mul_sum]
          _ ≤ ∑ a : A, (y_ext a - p a) * (z a - y_ext a) := sum_le_sum fun a _ ↦ hterm a
      have hexp : ∑ a : A, (z a - p a) ^ 2 =
          ∑ a : A, (y_ext a - p a) ^ 2 + 2 * ∑ a : A, (y_ext a - p a) * (z a - y_ext a) +
            ∑ a : A, (z a - y_ext a) ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
      have hsq : 0 ≤ ∑ a : A, (z a - y_ext a) ^ 2 := sum_nonneg fun a _ ↦ sq_nonneg _
      change ∑ a : A, (y_ext a - p a) ^ 2 ≤ ∑ a : A, (z a - p a) ^ 2
      linarith
    have heq_y : y_ext = y := simplexProj_eq_of_isMinOn p y_ext hy_ext_sim hy_ext_min
    intro a' ha'
    rw [← heq_y]
    have hna : a' ∉ B := Finset.disjoint_right.mp hdisj ha'
    simp [y_ext, hna]

end SimplexProj

/-! ### 6. Counterexample to Raw Single-State `\label{lem:policy-shift}` (`manuscript.tex` L439) -/

section ErrataCounterexample

/-- Concrete 2-state, 2-action MDP counterexample to the literal formulation of
`\label{lem:policy-shift}` (`manuscript.tex`, line 439): under uniform transitions (`IsPrimitive`)
and uniform behavior policy (`min_{(s,a)} \pi_b(a|s) = 1/2 > 0`), with Euclidean mirror map
(`λ = 1`), at `s = 0` we can have `Q(0, ·) = 0` while `Q(1, 0) > 0`, making `‖π⁺ - π‖_∞ > 0`
strictly greater than `(‖Q(0, ·)‖₁ / λ) η = 0`. -/
theorem policyShift_raw_counterexample :
    ∃ (M : FiniteMDP (Fin 2) (Fin 2)) (πb π₀ : Fin 2 → PMF (Fin 2))
      (Q : Fin 2 × Fin 2 → ℝ) (η : ℝ) (s : Fin 2),
      0 < η ∧
      (∀ s' a', 0 < (πb s' a').toReal) ∧
      (stateTransitionMatrix M πb).IsPrimitive ∧
      (∀ s' a', 0 ≤ Q (s', a') ∧ Q (s', a') ≤ (1 - M.γ)⁻¹) ∧
      (∀ s', pmfToVec (π₀ s') ∈ (euclideanMirrorMap (Fin 2)).rintDom) ∧
      vecL1Norm (fun a ↦ Q (s, a)) / (1 : ℝ) * η <
        ‖policyProb (policyMirrorStep (euclideanMirrorMap (Fin 2)) η Q π₀) - policyProb π₀‖ := by
  let unif : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  let M : FiniteMDP (Fin 2) (Fin 2) :=
    { P := fun _ _ ↦ unif
      r := fun s a ↦ if s = 1 ∧ a = 0 then 1 else 0
      γ := 1 / 2
      r_nonneg := fun s a ↦ by split_ifs <;> norm_num
      r_le_one := fun s a ↦ by split_ifs <;> norm_num
      gamma_nonneg := by norm_num
      gamma_lt_one := by norm_num }
  let πb : Fin 2 → PMF (Fin 2) := fun _ ↦ unif
  let Q : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa = (1, 0) then 1 / 2 else 0
  have hunif_apply : ∀ i : Fin 2, (unif i).toReal = 1 / 2 := fun i ↦ by
    simp [unif, PMF.ofFintype_apply]
  refine ⟨M, πb, πb, Q, 1 / 2, 0, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro s' a'; rw [hunif_apply]; norm_num
  · refine ⟨fun i j ↦ ?_, 1, Nat.one_pos, fun i j ↦ ?_⟩
    · exact (isStochasticMatrix_stateTransitionMatrix M πb).nonneg i j
    · dsimp only [πb, M]
      simp only [pow_one, stateTransitionMatrix_apply, Fin.sum_univ_two, hunif_apply]
      norm_num
  · intro s' a'
    refine ⟨by dsimp [Q]; split_ifs <;> norm_num, ?_⟩
    dsimp [Q, M]
    split_ifs <;> norm_num
  · intro _; trivial
  · have hQ0 : vecL1Norm (fun a ↦ Q (0, a)) / (1 : ℝ) * (1 / 2) = 0 := by
      rw [vecL1Norm_def]
      simp [Q]
    rw [hQ0]
    let π₁ := policyMirrorStep (euclideanMirrorMap (Fin 2)) (1 / 2) Q πb
    have hnot_eq : policyProb π₁ (1, 0) ≠ policyProb πb (1, 0) := by
      intro heq
      have h10 : policyProb π₁ (1, 0) = 1 / 2 := by
        simpa [πb, policyProb_apply, hunif_apply] using heq
      have hsum1 : policyProb π₁ (1, 0) + policyProb π₁ (1, 1) = 1 := by
        have hs := sum_policyProb π₁ 1
        rwa [Fin.sum_univ_two] at hs
      have h11 : policyProb π₁ (1, 1) = 1 / 2 := by linarith
      let z : Fin 2 → ℝ := fun a ↦ if a = 0 then 5 / 8 else 3 / 8
      have hz : z ∈ simplex (Fin 2) := ⟨fun a ↦ by fin_cases a <;> norm_num [z], by
        norm_num [Fin.sum_univ_two, z]⟩
      have hmin := isMinOn_pmdUpdate (euclideanMirrorMap (Fin 2)) (1 / 2) (fun b ↦ Q (1, b))
        (pmfToVec (πb 1)) hz
      have hval1 : pmdUpdate (euclideanMirrorMap (Fin 2)) (1 / 2) (fun b ↦ Q (1, b))
          (pmfToVec (πb 1)) 0 = 1 / 2 := by
        rw [← policyProb_policyMirrorStep (euclideanMirrorMap (Fin 2)) (1 / 2) Q πb 1 0]
        exact h10
      have hval2 : pmdUpdate (euclideanMirrorMap (Fin 2)) (1 / 2) (fun b ↦ Q (1, b))
          (pmfToVec (πb 1)) 1 = 1 / 2 := by
        rw [← policyProb_policyMirrorStep (euclideanMirrorMap (Fin 2)) (1 / 2) Q πb 1 1]
        exact h11
      have hπb0 : (πb 1 0).toReal = 1 / 2 := hunif_apply 0
      have hπb1 : (πb 1 1).toReal = 1 / 2 := hunif_apply 1
      simp only [pmdObj, bregmanDiv_euclideanMirrorMap, dotProduct, Fin.sum_univ_two, hval1, hval2,
        pmfToVec_apply, hπb0, hπb1, z] at hmin
      norm_num [Q] at hmin
    have hdiff_pos : 0 < |policyProb π₁ (1, 0) - policyProb πb (1, 0)| :=
      abs_pos.mpr (sub_ne_zero.mpr hnot_eq)
    have hle_norm : |policyProb π₁ (1, 0) - policyProb πb (1, 0)| ≤
        ‖policyProb π₁ - policyProb πb‖ := by
      have h := norm_le_pi_norm (policyProb π₁ - policyProb πb) (1, 0)
      rwa [Pi.sub_apply, Real.norm_eq_abs] at h
    exact hdiff_pos.trans_le hle_norm

end ErrataCounterexample

end Papers.arxiv_2512_24056
