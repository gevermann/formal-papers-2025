module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.L2
public import Papers.arxiv_2503_09397.H2Embedding
public import Papers.arxiv_2503_09397.WaveRegularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Banach Space $C^1([0,T]; \mathbb{C}^n)$ and $L^2 \to C \to C^1$ Smoothing

Volterra kernel extension, $L^2$ control operator $W_{\mathrm{v}}^T$, the Banach space
$C^1([0,T]; \mathbb{C}^n)$, and the first two smoothing operators for Theorem 3 of
`arXiv:2503.09397`:
* Square extension `kernelASq T q x s := wOp (cutoffPotential T q) (min x s) s` on
  $[0, T] \times [0, T]$, the Volterra $L^2$ operator `AL2`, `oneAddAL2CLE`, and `WT_vL2CLE`.
* Banach subspace `IntervalC1 n T` of `WithLp ⊤ (C(Icc 0 T, Vec n) × C(Icc 0 T, Vec n))`
  characterized by the exact FTC relation, with continuous embedding `IntervalH2.toIntervalC1L`.
* First two bounded smoothing operators: `AL2ToContL : IntervalL2 → C` and
  `AContToC1L : C → IntervalC1`, together with shared Fubini and $q$-cutoff integrability lemmas.

## Main declarations

* `Papers.arxiv_2503_09397.kernelASq`, `Papers.arxiv_2503_09397.AL2`,
  `Papers.arxiv_2503_09397.oneAddAL2CLE`, `Papers.arxiv_2503_09397.WT_vL2CLE`.
* `Papers.arxiv_2503_09397.IntervalC1Submodule`, `Papers.arxiv_2503_09397.IntervalC1`,
  `Papers.arxiv_2503_09397.IntervalC1.valL`, `Papers.arxiv_2503_09397.IntervalC1.derivL`,
  `Papers.arxiv_2503_09397.IntervalH2.toIntervalC1L`.
* `Papers.arxiv_2503_09397.AL2ToContL`, `Papers.arxiv_2503_09397.ACont_of_C`,
  `Papers.arxiv_2503_09397.AContDeriv_of_C`, `Papers.arxiv_2503_09397.AContToC1L`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 5,
  Theorem 3 (`\label{theorem isomorphism}`, lines 691--788).

## Formalization Notes

None (the second-derivative sign discrepancy at lines 740--741 is repaired and witnessed in
`SobolevIsomorphism.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

/-! ### 1. Volterra Kernel Square Extension and $L^2$ Control Operator $W_{\mathrm{v}}^T$ -/

/-- Extension of the Volterra kernel `(x, s) ↦ wOp (cutoffPotential T q) x s` from
`spacetimeTri T` to the square `[0, T] × [0, T]` via `min x s`. -/
def kernelASq {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (x s : ℝ) : OpMat n :=
  wOp (cutoffPotential T q) (min x s) s

theorem kernelASq_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (x s : ℝ) :
    kernelASq T q x s = wOp (cutoffPotential T q) (min x s) s := by
  rfl

@[simp, grind =]
theorem kernelASq_apply {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (x s : ℝ) :
    kernelASq T q x s = wOp (cutoffPotential T q) (min x s) s := by
  rfl

theorem kernelASq_of_le {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x s : ℝ} (hxs : x ≤ s) :
    kernelASq T q x s = wOp (cutoffPotential T q) x s := by
  rw [kernelASq_apply, min_eq_left hxs]

theorem kernelASq_of_le_of_locallySummable {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {x s : ℝ}
    (hx : 0 ≤ x) (hxs : x ≤ s) (hsT : s ≤ T) :
    kernelASq T q x s = wOp q x s := by
  rw [kernelASq_of_le T q hxs, wOp_cutoffPotential T q ⟨hx, hxs, hsT⟩]

/-- Joint continuity of `kernelASq T q` on `[0, T] × [0, T]` whenever `q ∈ L^2([0,T])`. -/
theorem continuousOn_kernelASq {n : ℕ} (T : ℝ) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    ContinuousOn (Function.uncurry (kernelASq T q)) (Icc 0 T ×ˢ Icc 0 T) := by
  have hqc := isLocallySummablePotential_cutoffPotential hq
  have hcont := continuousOn_wOp hqc T
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (min p.1 p.2, p.2)) :=
    (continuous_fst.min continuous_snd).prodMk continuous_snd
  refine (hcont.comp hmap.continuousOn fun p hp ↦ ?_).congr fun p _ ↦ rfl
  exact ⟨le_min hp.1.1 hp.2.1, min_le_right p.1 p.2, hp.2.2⟩

/-- The Volterra integral operator $A^T_{\mathcal{L}}$ acting on `IntervalL2 n T`. -/
def AL2 {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalL2 n T →L[ℂ] IntervalL2 n T :=
  volterraUpperL2L (kernelASq T q) hT.le (continuousOn_kernelASq T hq)

theorem AL2_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    AL2 hT hq = volterraUpperL2L (kernelASq T q) hT.le (continuousOn_kernelASq T hq) := by
  rfl

theorem coeFn_AL2 {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (f : IntervalL2 n T) :
    (AL2 hT hq f : ℝ → Vec n) =ᵐ[volume.restrict (Ioo 0 T)]
      fun x ↦ ∫ s in x..T, wOp (cutoffPotential T q) x s ((f : ℝ → Vec n) s) := by
  filter_upwards [coeFn_volterraUpperL2L hT.le (continuousOn_kernelASq T hq) f,
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [AL2_def, hx, volterraUpperFun_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hmem.2.le] at hs
  rw [kernelASq_of_le T q hs.1]

/-- Continuous linear automorphism $I + A^T_{\mathcal{L}}$ on `IntervalL2 n T`. -/
def oneAddAL2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalL2 n T ≃L[ℂ] IntervalL2 n T :=
  oneAddVolterraUpperL2CLE (kernelASq T q) hT.le (continuousOn_kernelASq T hq)

theorem oneAddAL2CLE_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    oneAddAL2CLE hT hq =
      oneAddVolterraUpperL2CLE (kernelASq T q) hT.le (continuousOn_kernelASq T hq) := by
  rfl

@[simp, grind =]
theorem oneAddAL2CLE_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (f : IntervalL2 n T) :
    oneAddAL2CLE hT hq f = f + AL2 hT hq f :=
  oneAddVolterraUpperL2CLE_apply (kernelASq T q) hT.le (continuousOn_kernelASq T hq) f

theorem coe_oneAddAL2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    (oneAddAL2CLE hT hq : IntervalL2 n T →L[ℂ] IntervalL2 n T) = 1 + AL2 hT hq :=
  coe_oneAddVolterraUpperL2CLE (kernelASq T q) hT.le (continuousOn_kernelASq T hq)

theorem coe_oneAddAL2CLE_symm {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    ((oneAddAL2CLE hT hq).symm : IntervalL2 n T →L[ℂ] IntervalL2 n T) =
      Ring.inverse (1 + AL2 hT hq) :=
  coe_oneAddVolterraUpperL2CLE_symm (kernelASq T q) hT.le (continuousOn_kernelASq T hq)

/-- Control operator $W_{\mathrm{v}}^T = (I + A^T_{\mathcal{L}}) Y^T$ as a continuous linear
equivalence on `IntervalL2 n T`. -/
def WT_vL2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalL2 n T ≃L[ℂ] IntervalL2 n T :=
  (reflectL2LIE n T).toContinuousLinearEquiv.trans (oneAddAL2CLE hT hq)

theorem WT_vL2CLE_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    WT_vL2CLE hT hq = (reflectL2LIE n T).toContinuousLinearEquiv.trans (oneAddAL2CLE hT hq) := by
  rfl

@[simp, grind =]
theorem WT_vL2CLE_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (f : IntervalL2 n T) :
    WT_vL2CLE hT hq f = reflectL2LIE n T f + AL2 hT hq (reflectL2LIE n T f) := by
  rw [WT_vL2CLE_def, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, oneAddAL2CLE_apply]

theorem coeFn_WT_vL2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (f : IntervalL2 n T) :
    (WT_vL2CLE hT hq f : ℝ → Vec n) =ᵐ[volume.restrict (Ioo 0 T)]
      fun x ↦ (f : ℝ → Vec n) (T - x) +
        ∫ s in x..T, wOp (cutoffPotential T q) x s ((f : ℝ → Vec n) (T - s)) := by
  have hAL2 := coeFn_AL2 hT hq (reflectL2LIE n T f)
  have href := coeFn_reflectL2LIE f
  have hadd := Lp.coeFn_add (reflectL2LIE n T f) (AL2 hT hq (reflectL2LIE n T f))
  filter_upwards [hadd, href, hAL2, ae_restrict_mem measurableSet_Ioo] with x hxadd hxref hxA hmem
  have hx_le : x ≤ T := hmem.2.le
  have hneT : ∀ᵐ s : ℝ, s ≠ T := ae_iff.mpr (by simp)
  have hae_s : ∀ᵐ s ∂volume, s ∈ Ι x T →
      ((reflectL2LIE n T f : ℝ → Vec n) s) = (f : ℝ → Vec n) (T - s) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp href, hneT] with s hs hne hs_mem
    rw [uIoc_of_le hx_le] at hs_mem
    exact hs ⟨hmem.1.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hne⟩
  have hint : ∫ s in x..T, wOp (cutoffPotential T q) x s ((reflectL2LIE n T f : ℝ → Vec n) s) =
      ∫ s in x..T, wOp (cutoffPotential T q) x s ((f : ℝ → Vec n) (T - s)) :=
    intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hs_mem ↦ by rw [hs hs_mem])
  rw [WT_vL2CLE_apply, hxadd, Pi.add_apply, hxref, hxA, hint]

/-! ### 2. Banach Space $C^1([0, T]; \mathbb{C}^n)$ and $\mathcal{H}^2 \hookrightarrow C^1$ -/

/-- Ambient sup-norm Banach space $C([0,T]; \mathbb{C}^n) \times C([0,T]; \mathbb{C}^n)$
for $C^1([0,T]; \mathbb{C}^n)$. -/
abbrev IntervalC1Ambient (n : ℕ) (T : ℝ) :=
  WithLp ⊤ (C(Icc 0 T, Vec n) × C(Icc 0 T, Vec n))

/-- Closed complex subspace of $C([0,T]; \mathbb{C}^n) \times C([0,T]; \mathbb{C}^n)$
consisting of pairs $(g, g')$ satisfying the exact FTC relation
$g(x) - g(0) = \int_0^x g'(s)\,ds$. -/
def IntervalC1Submodule (n : ℕ) (T : ℝ) : Submodule ℂ (IntervalC1Ambient n T) where
  carrier := {p : IntervalC1Ambient n T |
    ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      p.ofLp.1 ⟨x, hx⟩ - p.ofLp.1 ⟨0, left_mem_Icc.mpr (hx.1.trans hx.2)⟩ =
        ∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T (hx.1.trans hx.2) s)}
  zero_mem' x hx := by simp
  add_mem' {p q} hp hq x hx := by
    have hT0 : 0 ≤ T := hx.1.trans hx.2
    have h1 : IntervalIntegrable (fun s ↦ p.ofLp.2 (Set.projIcc 0 T hT0 s)) volume 0 x :=
      (p.ofLp.2.continuous.comp continuous_projIcc).intervalIntegrable 0 x
    have h2 : IntervalIntegrable (fun s ↦ q.ofLp.2 (Set.projIcc 0 T hT0 s)) volume 0 x :=
      (q.ofLp.2.continuous.comp continuous_projIcc).intervalIntegrable 0 x
    change (p.ofLp.1 ⟨x, hx⟩ + q.ofLp.1 ⟨x, hx⟩) -
        (p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩ + q.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩) =
      ∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T hT0 s) + q.ofLp.2 (Set.projIcc 0 T hT0 s)
    rw [intervalIntegral.integral_add h1 h2, ← hp x hx, ← hq x hx]
    abel
  smul_mem' c p hp x hx := by
    have hT0 : 0 ≤ T := hx.1.trans hx.2
    change c • p.ofLp.1 ⟨x, hx⟩ - c • p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩ =
      ∫ s in (0 : ℝ)..x, c • p.ofLp.2 (Set.projIcc 0 T hT0 s)
    rw [intervalIntegral.integral_smul, ← smul_sub, hp x hx]

@[simp]
theorem mem_intervalC1Submodule_iff {n : ℕ} {T : ℝ} (p : IntervalC1Ambient n T) :
    p ∈ IntervalC1Submodule n T ↔
      ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
        p.ofLp.1 ⟨x, hx⟩ - p.ofLp.1 ⟨0, left_mem_Icc.mpr (hx.1.trans hx.2)⟩ =
          ∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T (hx.1.trans hx.2) s) :=
  Iff.rfl

/-- Banach space $C^1([0, T]; \mathbb{C}^n)$. -/
abbrev IntervalC1 (n : ℕ) (T : ℝ) := IntervalC1Submodule n T

private def intervalC1DefectCLM {n : ℕ} {T : ℝ} (x : ℝ) (hx : x ∈ Icc 0 T) :
    IntervalC1Ambient n T →L[ℂ] Vec n :=
  let hT0 : 0 ≤ T := hx.1.trans hx.2
  LinearMap.mkContinuous
    { toFun := fun p ↦ (p.ofLp.1 ⟨x, hx⟩ - p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩) -
        ∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T hT0 s)
      map_add' := fun p q ↦ by
        have hi : ∀ u : IntervalC1Ambient n T,
            IntervalIntegrable (fun s ↦ u.ofLp.2 (Set.projIcc 0 T hT0 s)) volume 0 x :=
          fun u ↦ (u.ofLp.2.continuous.comp continuous_projIcc).intervalIntegrable 0 x
        change ((p.ofLp.1 ⟨x, hx⟩ + q.ofLp.1 ⟨x, hx⟩) -
            (p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩ + q.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩)) -
          ∫ s in (0 : ℝ)..x,
            (p.ofLp.2 (Set.projIcc 0 T hT0 s) + q.ofLp.2 (Set.projIcc 0 T hT0 s)) = _
        rw [intervalIntegral.integral_add (hi p) (hi q)]; abel
      map_smul' := fun c p ↦ by
        change (c • p.ofLp.1 ⟨x, hx⟩ - c • p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩) -
          ∫ s in (0 : ℝ)..x, c • p.ofLp.2 (Set.projIcc 0 T hT0 s) = _
        rw [intervalIntegral.integral_smul, RingHom.id_apply, ← smul_sub, ← smul_sub] }
    (2 + T)
    fun p ↦ by
      have h1 : ‖p.ofLp.1 ⟨x, hx⟩‖ ≤ ‖p‖ :=
        (p.ofLp.1.norm_coe_le_norm _).trans (WithLp.norm_fst_le _ p)
      have h2 : ‖p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩‖ ≤ ‖p‖ :=
        (p.ofLp.1.norm_coe_le_norm _).trans (WithLp.norm_fst_le _ p)
      have h3 : ‖∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T hT0 s)‖ ≤ T * ‖p‖ := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
          (f := fun s ↦ p.ofLp.2 (Set.projIcc 0 T hT0 s)) (C := ‖p.ofLp.2‖)
          fun s _ ↦ p.ofLp.2.norm_coe_le_norm _
        rw [sub_zero, abs_of_nonneg hx.1] at hb
        exact hb.trans ((mul_le_mul (WithLp.norm_snd_le _ p) hx.2 hx.1 (norm_nonneg _)).trans_eq
          (mul_comm _ _))
      calc ‖(p.ofLp.1 ⟨x, hx⟩ - p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩) -
              ∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T hT0 s)‖
          ≤ (‖p.ofLp.1 ⟨x, hx⟩‖ + ‖p.ofLp.1 ⟨0, left_mem_Icc.mpr hT0⟩‖) +
              ‖∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T hT0 s)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (2 + T) * ‖p‖ := by nlinarith

theorem isClosed_intervalC1Submodule (n : ℕ) (T : ℝ) :
    IsClosed (IntervalC1Submodule n T : Set (IntervalC1Ambient n T)) := by
  have heq : (IntervalC1Submodule n T : Set (IntervalC1Ambient n T)) =
      ⋂ (x : Icc 0 T), intervalC1DefectCLM x.1 x.2 ⁻¹' {(0 : Vec n)} := by
    ext p
    simp only [SetLike.mem_coe, mem_intervalC1Submodule_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, Subtype.forall]
    refine forall₂_congr fun x hx ↦ ?_
    change _ ↔ (p.ofLp.1 ⟨x, hx⟩ - p.ofLp.1 ⟨0, left_mem_Icc.mpr (hx.1.trans hx.2)⟩) -
      ∫ s in (0 : ℝ)..x, p.ofLp.2 (Set.projIcc 0 T (hx.1.trans hx.2) s) = 0
    rw [sub_eq_zero]
  rw [heq]
  exact isClosed_iInter fun x ↦
    isClosed_singleton.preimage (intervalC1DefectCLM x.1 x.2).continuous

instance instCompleteSpaceIntervalC1 (n : ℕ) (T : ℝ) : CompleteSpace (IntervalC1 n T) :=
  (isClosed_intervalC1Submodule n T).completeSpace_coe

namespace IntervalC1

/-- Continuous linear projection onto the value component $g \in C([0,T]; \mathbb{C}^n)$. -/
def valL (n : ℕ) (T : ℝ) : IntervalC1 n T →L[ℂ] C(Icc 0 T, Vec n) :=
  (WithLp.fstL ⊤ ℂ (C(Icc 0 T, Vec n)) (C(Icc 0 T, Vec n))).comp
    (IntervalC1Submodule n T).subtypeL

/-- Continuous linear projection onto the derivative component $g' \in C([0,T]; \mathbb{C}^n)$. -/
def derivL (n : ℕ) (T : ℝ) : IntervalC1 n T →L[ℂ] C(Icc 0 T, Vec n) :=
  (WithLp.sndL ⊤ ℂ (C(Icc 0 T, Vec n)) (C(Icc 0 T, Vec n))).comp
    (IntervalC1Submodule n T).subtypeL

theorem valL_def (n : ℕ) (T : ℝ) (u : IntervalC1 n T) :
    valL n T u = u.1.ofLp.1 := by
  rfl

theorem derivL_def (n : ℕ) (T : ℝ) (u : IntervalC1 n T) :
    derivL n T u = u.1.ofLp.2 := by
  rfl

theorem norm_valL_le {n : ℕ} {T : ℝ} (u : IntervalC1 n T) :
    ‖valL n T u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le _ u.1

theorem norm_derivL_le {n : ℕ} {T : ℝ} (u : IntervalC1 n T) :
    ‖derivL n T u‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le _ u.1

theorem norm_le_iff {n : ℕ} {T : ℝ} (u : IntervalC1 n T) {M : ℝ} :
    ‖u‖ ≤ M ↔ ‖valL n T u‖ ≤ M ∧ ‖derivL n T u‖ ≤ M := by
  rw [← Submodule.norm_coe, WithLp.prod_norm_eq_sup, max_le_iff]
  rfl

theorem ftc_integral {n : ℕ} {T : ℝ} (u : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    valL n T u ⟨x, hx⟩ - valL n T u ⟨0, left_mem_Icc.mpr (hx.1.trans hx.2)⟩ =
      ∫ s in (0 : ℝ)..x, derivL n T u (Set.projIcc 0 T (hx.1.trans hx.2) s) :=
  (mem_intervalC1Submodule_iff u.1).mp u.2 x hx

theorem ftc_integral_sub {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : IntervalC1 n T)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    valL n T u ⟨b, hb⟩ - valL n T u ⟨a, ha⟩ =
      ∫ s in a..b, derivL n T u (Set.projIcc 0 T hT s) := by
  have hint : IntervalIntegrable (fun s ↦ derivL n T u (Set.projIcc 0 T hT s)) volume 0 T :=
    ((derivL n T u).continuous.comp continuous_projIcc).intervalIntegrable 0 T
  have ha' : a ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
  have hb' : b ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
  have hsub := intervalIntegral.integral_interval_sub_left
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hb'))
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc ha'))
  rw [← sub_sub_sub_cancel_right (valL n T u ⟨b, hb⟩) (valL n T u ⟨a, ha⟩)
    (valL n T u ⟨0, left_mem_Icc.mpr hT⟩), ftc_integral u hb, ftc_integral u ha]
  convert hsub

@[ext]
theorem ext {n : ℕ} {T : ℝ} {u v : IntervalC1 n T}
    (h1 : valL n T u = valL n T v) (h2 : derivL n T u = derivL n T v) : u = v :=
  Subtype.ext (WithLp.ofLp_injective ⊤ (Prod.ext h1 h2))

theorem eq_of_valL_eq {n : ℕ} {T : ℝ} (hT : 0 < T) {u v : IntervalC1 n T}
    (h : valL n T u = valL n T v) : u = v := by
  refine ext h (ContinuousMap.ext fun x ↦ ?_)
  let F : ℝ → Vec n := fun s ↦ (derivL n T u - derivL n T v) (Set.projIcc 0 T hT.le s)
  have hFc : Continuous F := (derivL n T u - derivL n T v).continuous.comp continuous_projIcc
  have hF0 : ∀ y ∈ Ioo 0 T, F y = 0 := fun y hy ↦ by
    have hprim : HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, F s) (F y) y :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 y)
        (hFc.stronglyMeasurableAtFilter volume (𝓝 y)) hFc.continuousAt
    have hconst : (fun z ↦ ∫ s in (0 : ℝ)..z, F s) =ᶠ[𝓝 y] fun _ ↦ (0 : Vec n) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      have hint : ∀ w : IntervalC1 n T,
          IntervalIntegrable (fun s ↦ derivL n T w (Set.projIcc 0 T hT.le s)) volume 0 z :=
        fun w ↦ ((derivL n T w).continuous.comp continuous_projIcc).intervalIntegrable 0 z
      simp only [F, ContinuousMap.sub_apply]
      rw [intervalIntegral.integral_sub (hint u) (hint v),
        ← ftc_integral u (Ioo_subset_Icc_self hz), ← ftc_integral v (Ioo_subset_Icc_self hz),
        h, sub_self]
    exact hprim.unique ((hasDerivAt_const y (0 : Vec n)).congr_of_eventuallyEq hconst)
  have hx0 := (Set.EqOn.of_subset_closure (fun _ hy ↦ hF0 _ hy) hFc.continuousOn
    continuousOn_const Ioo_subset_Icc_self (closure_Ioo hT.ne).ge) x.2
  simp only [F, ContinuousMap.sub_apply, Set.projIcc_val, sub_eq_zero] at hx0
  exact hx0

/-- Constructor for `IntervalC1 n T` from `g, g' ∈ C([0, T]; ℂ^n)` satisfying the FTC integral
identity from `0`. -/
def mk {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (g g' : C(Icc 0 T, Vec n))
    (hg : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      g ⟨x, hx⟩ - g ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, g' (Set.projIcc 0 T hT s)) :
    IntervalC1 n T :=
  ⟨WithLp.toLp ⊤ (g, g'), (mem_intervalC1Submodule_iff _).mpr hg⟩

@[simp, grind =]
theorem valL_mk {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (g g' : C(Icc 0 T, Vec n))
    (hg : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      g ⟨x, hx⟩ - g ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, g' (Set.projIcc 0 T hT s)) :
    valL n T (mk hT g g' hg) = g := by
  rfl

@[simp, grind =]
theorem derivL_mk {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (g g' : C(Icc 0 T, Vec n))
    (hg : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      g ⟨x, hx⟩ - g ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, g' (Set.projIcc 0 T hT s)) :
    derivL n T (mk hT g g' hg) = g' := by
  rfl

end IntervalC1

namespace IntervalH2

/-- Continuous linear Sobolev embedding $\mathcal{H}^2([0, T]; \mathbb{C}^n) \hookrightarrow
C^1([0, T]; \mathbb{C}^n)$. -/
def toIntervalC1L (n : ℕ) {T : ℝ} (hT : 0 < T) : IntervalH2 n T →L[ℂ] IntervalC1 n T :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        IntervalC1.mk hT.le (evalContL n hT u) (derivContL n hT u)
          fun x hx ↦ evalContL_sub_eq_integral_derivContL hT u (left_mem_Icc.mpr hT.le) hx
      map_add' := fun u v ↦ IntervalC1.ext (by simp) (by simp)
      map_smul' := fun c u ↦ IntervalC1.ext (by simp) (by simp) }
    ((Real.sqrt T)⁻¹ + Real.sqrt T)
    fun u ↦ (IntervalC1.norm_le_iff _).mpr
      ⟨((evalContL n hT).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (norm_evalContL_le hT) (norm_nonneg u)),
        ((derivContL n hT).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (norm_derivContL_le hT) (norm_nonneg u))⟩

theorem toIntervalC1L_def (n : ℕ) {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    toIntervalC1L n hT u =
      IntervalC1.mk hT.le (evalContL n hT u) (derivContL n hT u)
        fun _ hx ↦ evalContL_sub_eq_integral_derivContL hT u (left_mem_Icc.mpr hT.le) hx := by
  dsimp only [toIntervalC1L]; rw [LinearMap.mkContinuous_apply]; rfl

@[simp, grind =]
theorem valL_toIntervalC1L {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    IntervalC1.valL n T (toIntervalC1L n hT u) = evalContL n hT u := by
  rw [toIntervalC1L_def, IntervalC1.valL_mk]

@[simp, grind =]
theorem derivL_toIntervalC1L {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    IntervalC1.derivL n T (toIntervalC1L n hT u) = derivContL n hT u := by
  rw [toIntervalC1L_def, IntervalC1.derivL_mk]

end IntervalH2

/-! ### 3. Smoothing Step 1: $A^T_{\mathcal{L}} : L^2([0,T]; \mathbb{C}^n) \to
C([0,T]; \mathbb{C}^n)$ -/

/-- Step 1 smoothing operator mapping $L^2((0,T); \mathbb{C}^n)$ continuously into
$C([0,T]; \mathbb{C}^n)$. -/
def AL2ToContL {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalL2 n T →L[ℂ] C(Icc 0 T, Vec n) :=
  volterraUpperToContinuousMapL (kernelASq T q) hT.le (continuousOn_kernelASq T hq)

theorem AL2ToContL_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    AL2ToContL hT hq =
      volterraUpperToContinuousMapL (kernelASq T q) hT.le (continuousOn_kernelASq T hq) := by
  rfl

@[simp, grind =]
theorem AL2ToContL_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (f : IntervalL2 n T) (x : Icc 0 T) :
    AL2ToContL hT hq f x = ∫ s in (x : ℝ)..T, kernelASq T q x s ((f : ℝ → Vec n) s) := by
  rw [AL2ToContL_def, volterraUpperToContinuousMapL_apply, volterraUpperFun_apply]

theorem AL2ToContL_apply_eq_wOp {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (f : IntervalL2 n T) (x : Icc 0 T) :
    AL2ToContL hT hq f x =
      ∫ s in (x : ℝ)..T, wOp (cutoffPotential T q) x.1 s ((f : ℝ → Vec n) s) := by
  rw [AL2ToContL_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le x.2.2] at hs
  rw [kernelASq_of_le T q hs.1]

theorem continuousMapIccToLpL_AL2ToContL {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (f : IntervalL2 n T) :
    MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (AL2ToContL hT hq f) = AL2 hT hq f := by
  rw [AL2ToContL_def, AL2_def, volterraUpperL2L_def]

/-! ### 4. Smoothing Step 2: $A^T : C([0,T]; \mathbb{C}^n) \to C^1([0,T]; \mathbb{C}^n)$ -/

theorem integrable_qCLM_cutoffPotential {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    Integrable (qCLM (cutoffPotential T q)) volume := by
  have heq : qCLM (cutoffPotential T q) = (Icc 0 T).indicator (qCLM q) :=
    funext (qCLM_cutoffPotential T q)
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hq.integrableOn_Icc

private lemma measurePreserving_smul_haar (a : ℝ) (ha : a ≠ 0) :
    MeasurePreserving (a • · : ℝ → ℝ) volume (ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ)) :=
  ⟨measurable_const_smul _, by rw [Measure.map_addHaar_smul volume ha]; simp⟩

private lemma integrable_affine_comp {F : Type*} [NormedAddCommGroup F]
    {f : ℝ × ℝ → F} (hf : Integrable f volume) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.2, a * p.1 + b * p.2)) volume := by
  have hf' : Integrable f (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hmp1 := (measurePreserving_smul_haar a ha).prod (measurePreserving_smul_haar b hb)
  have hmp2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, p.2 + p.1))
      (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_prod_add (volume : Measure ℝ) volume).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hmp3 : MeasurePreserving (fun p : ℝ × ℝ ↦ (b⁻¹ * p.1, p.2)) (volume.prod volume)
      ((ENNReal.ofReal |b⁻¹|⁻¹ • (volume : Measure ℝ)).prod volume) :=
    (measurePreserving_smul_haar b⁻¹ (inv_ne_zero hb)).prod (MeasurePreserving.id _)
  have hf_s3 : Integrable f ((ENNReal.ofReal |b⁻¹|⁻¹ • (volume : Measure ℝ)).prod volume) := by
    rw [Measure.prod_smul_left]; exact hf'.smul_measure ENNReal.ofReal_ne_top
  have hf1 := hmp2.integrable_comp_of_integrable (hmp3.integrable_comp_of_integrable hf_s3)
  have hf1_s : Integrable (fun p : ℝ × ℝ ↦ f (b⁻¹ * p.2, p.2 + p.1))
      ((ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ)).prod
        (ENNReal.ofReal |b|⁻¹ • (volume : Measure ℝ))) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    exact hf1.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hfin := hmp1.integrable_comp_of_integrable hf1_s
  rw [Measure.volume_eq_prod]
  exact hfin.congr (Eventually.of_forall fun p ↦ by
    dsimp [Function.comp_apply, Prod.map]; congr 2 <;> [field_simp; ring])

private lemma integrableOn_qCLM_half_pair {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D)
    (hD_sub : D ⊆ Ioo 0 T ×ˢ Ioo 0 T) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM (cutoffPotential T q) ((p.2 + p.1) / 2)) D volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM (cutoffPotential T q) ((p.2 - p.1) / 2)) D volume := by
  let fT : ℝ × ℝ → OpMat n :=
    fun z ↦ (Ioo (0 : ℝ) T).indicator (fun _ ↦ (1 : ℝ)) z.1 • qCLM (cutoffPotential T q) z.2
  have hfT : Integrable fT volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).smul_prod
      (integrable_qCLM_cutoffPotential hq)
  have hp1 := (integrable_affine_comp hfT (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num)).integrableOn (s := D)
  have hp2 := (integrable_affine_comp hfT (a := -(1 / 2)) (b := 1 / 2)
    (by norm_num) (by norm_num)).integrableOn (s := D)
  refine ⟨hp1.congr_fun (fun p hp ↦ ?_) hD_meas, hp2.congr_fun (fun p hp ↦ ?_) hD_meas⟩
  · have hs : p.2 ∈ Ioo (0 : ℝ) T := (hD_sub hp).2
    dsimp [fT]
    rw [indicator_of_mem hs, one_smul,
      show (1 / 2 : ℝ) * p.1 + 1 / 2 * p.2 = (p.2 + p.1) / 2 by ring]
  · have hs : p.2 ∈ Ioo (0 : ℝ) T := (hD_sub hp).2
    dsimp [fT]
    rw [indicator_of_mem hs, one_smul,
      show -(1 / 2 : ℝ) * p.1 + 1 / 2 * p.2 = (p.2 - p.1) / 2 by ring]

theorem intervalIntegrable_qCLM_cutoff_affine {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {a b α c : ℝ} (hα : α ≠ 0) :
    IntervalIntegrable (fun s ↦ qCLM (cutoffPotential T q) (α * s + c)) volume a b := by
  have h1 : IntervalIntegrable (qCLM (cutoffPotential T q)) volume (α * a + c) (α * b + c) :=
    (integrable_qCLM_cutoffPotential hq).intervalIntegrable
  have h2 := (h1.comp_add_right c).comp_mul_left (c := α)
  have he1 : (α * a + c - c) / α = a := by field_simp; ring
  have he2 : (α * b + c - c) / α = b := by field_simp; ring
  rwa [he1, he2] at h2

theorem intervalIntegrable_qCLM_affine_vec {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {a b α c : ℝ} (hab : a ≤ b) (hα : α ≠ 0)
    {v : ℝ → Vec n} (hv : Continuous v) :
    IntervalIntegrable (fun s ↦ qCLM (cutoffPotential T q) (α * s + c) (v s)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  have hq_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_qCLM_cutoff_affine hq (a := a) (b := b) (c := c) hα)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (hq_on.norm.mul_const (max M 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hq_on.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0))
      (norm_nonneg _))

theorem continuousOn_qCLM_intervalIntegral {n : ℕ} {T : ℝ}
    {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hab : ∀ x ∈ Icc 0 T, a x ≤ b x) {H : ℝ → ℝ → Vec n}
    (hH : Continuous (Function.uncurry H)) {M : ℝ} (hHM : ∀ x σ, ‖H x σ‖ ≤ M) :
    ContinuousOn
      (fun x ↦ ∫ σ in (a x)..(b x), qCLM (cutoffPotential T q) σ (H x σ)) (Icc 0 T) := by
  let qc := cutoffPotential T q
  have hqInt := integrable_qCLM_cutoffPotential hq
  let F : ℝ → ℝ → Vec n := fun x ↦ (Ioc (a x) (b x)).indicator fun σ ↦ qCLM qc σ (H x σ)
  have heq : ∀ x ∈ Icc 0 T, ∫ σ in (a x)..(b x), qCLM qc σ (H x σ) = ∫ σ, F x σ := by
    intro x hx
    rw [intervalIntegral.integral_of_le (hab x hx),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  intro x₀ hx₀
  rw [ContinuousWithinAt, heq x₀ hx₀]
  have hF_meas : ∀ᶠ x in 𝓝[Icc 0 T] x₀, AEStronglyMeasurable (F x) volume := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hH_x : Continuous (fun σ ↦ H x σ) := hH.comp (continuous_const.prodMk continuous_id)
    exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hqInt.aestronglyMeasurable.prodMk hH_x.aestronglyMeasurable)).indicator
      measurableSet_Ioc
  have hbound : ∀ᶠ x in 𝓝[Icc 0 T] x₀, ∀ᵐ σ ∂volume,
      ‖F x σ‖ ≤ ‖qCLM qc σ‖ * max M 0 := by
    refine Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun σ ↦ ?_
    refine (norm_indicator_le_norm_self _ _).trans ?_
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hHM x σ).trans (le_max_left M 0)) (norm_nonneg _))
  have hne : ∀ c : ℝ, ∀ᵐ σ ∂volume, σ ≠ c := fun c ↦ ae_iff.mpr (by simp)
  have hlim : ∀ᵐ σ ∂volume, Tendsto (fun x ↦ F x σ) (𝓝[Icc 0 T] x₀) (𝓝 (F x₀ σ)) := by
    filter_upwards [hne (a x₀), hne (b x₀)] with σ hnea hneb
    by_cases hσ : σ ∈ Ioc (a x₀) (b x₀)
    · have ha' : ∀ᶠ x in 𝓝[Icc 0 T] x₀, a x < σ :=
        (ha x₀ hx₀).tendsto.eventually (Iio_mem_nhds hσ.1)
      have hb' : ∀ᶠ x in 𝓝[Icc 0 T] x₀, σ < b x :=
        (hb x₀ hx₀).tendsto.eventually (Ioi_mem_nhds (lt_of_le_of_ne hσ.2 hneb))
      have hH_tend : Tendsto (fun x ↦ H x σ) (𝓝[Icc 0 T] x₀) (𝓝 (H x₀ σ)) :=
        ((hH.comp (continuous_id.prodMk continuous_const)).tendsto x₀).mono_left
          nhdsWithin_le_nhds
      rw [show F x₀ σ = qCLM qc σ (H x₀ σ) from indicator_of_mem hσ _]
      refine ((qCLM qc σ).continuous.tendsto (H x₀ σ) |>.comp hH_tend).congr' ?_
      filter_upwards [ha', hb'] with x hxa hxb
      dsimp only [F]
      exact (indicator_of_mem (s := Ioc (a x) (b x)) ⟨hxa, hxb.le⟩ fun σ ↦
        qCLM qc σ (H x σ)).symm
    · rw [show F x₀ σ = (0 : Vec n) from indicator_of_notMem hσ _]
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hnea with hlt | hgt
      · filter_upwards [(ha x₀ hx₀).tendsto.eventually (Ioi_mem_nhds hlt)] with x hxa
        exact (indicator_of_notMem
          (fun h : σ ∈ Ioc (a x) (b x) ↦ not_lt.mpr hxa.le h.1) _).symm
      · have hgt' : b x₀ < σ := (lt_or_gt_of_ne hneb).resolve_left fun hle ↦ hσ ⟨hgt, hle.le⟩
        filter_upwards [(hb x₀ hx₀).tendsto.eventually (Iio_mem_nhds hgt')] with x hxb
        exact (indicator_of_notMem
          (fun h : σ ∈ Ioc (a x) (b x) ↦ not_lt.mpr h.2 hxb) _).symm
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun σ ↦ ‖qCLM qc σ‖ * max M 0) hF_meas hbound (hqInt.norm.mul_const (max M 0)) hlim
  exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (heq x hx).symm)

/-- Value formula for $\mathcal{A}$ on $g \in C([0,T]; \mathbb{C}^n)$. -/
def ACont_of_C {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) (x : ℝ) : Vec n :=
  ∫ s in x..T, wOp (cutoffPotential T q) x s (g (Set.projIcc 0 T hT.le s))

theorem ACont_of_C_def {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) :
    ACont_of_C hT q g =
      fun x ↦ ∫ s in x..T, wOp (cutoffPotential T q) x s (g (Set.projIcc 0 T hT.le s)) := by
  rfl

@[simp, grind =]
theorem ACont_of_C_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) (x : ℝ) :
    ACont_of_C hT q g x =
      ∫ s in x..T, wOp (cutoffPotential T q) x s (g (Set.projIcc 0 T hT.le s)) := by
  rfl

theorem ACont_of_C_eq_AL2ToContL {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) (x : Icc 0 T) :
    ACont_of_C hT q g x.1 =
      AL2ToContL hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g) x := by
  rw [ACont_of_C_apply, AL2ToContL_apply_eq_wOp]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).mp
    (MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le g)
  have hneT : ∀ᵐ s : ℝ, s ≠ T := ae_iff.mpr (by simp)
  filter_upwards [hae, hneT] with s hs hne hs_mem
  rw [uIoc_of_le x.2.2] at hs_mem
  rw [hs ⟨x.2.1.trans_lt hs_mem.1, lt_of_le_of_ne hs_mem.2 hne⟩]

theorem integral_qCLM_affine_plus {n : ℕ} {T : ℝ} (q : ℝ → Mat n) (v : ℝ → Vec n) (x : ℝ) :
    (1 / 2 : ℂ) •
        ∫ σ in x..((T + x) / 2), qCLM (cutoffPotential T q) σ (v (2 * σ - x)) =
      (1 / 4 : ℂ) • ∫ s in x..T, qCLM (cutoffPotential T q) ((s + x) / 2) (v s) := by
  let qc := cutoffPotential T q
  let h : ℝ → Vec n := fun σ ↦ qCLM qc σ (v (2 * σ - x))
  have hcov := intervalIntegral.integral_comp_div_add (f := h) (a := x) (b := T)
    two_ne_zero (x / 2)
  have hcongr : ∫ s in x..T, h (s / 2 + x / 2) =
      ∫ s in x..T, qCLM qc ((s + x) / 2) (v s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      have h1 : s / 2 + x / 2 = (s + x) / 2 := by ring
      have h2 : 2 * ((s + x) / 2) - x = s := by ring
      simp only [h, h1, h2]
  have hcoef : (1 / 4 : ℂ) * algebraMap ℝ ℂ 2 = (1 / 2 : ℂ) := by norm_num
  rw [← hcongr, hcov, show x / 2 + x / 2 = x by ring, show T / 2 + x / 2 = (T + x) / 2 by ring,
    ← algebraMap_smul ℂ (2 : ℝ), smul_smul, hcoef]

theorem integral_qCLM_affine_minus {n : ℕ} {T : ℝ} (q : ℝ → Mat n) (v : ℝ → Vec n) (x : ℝ) :
    (1 / 2 : ℂ) •
        ∫ σ in (0 : ℝ)..((T - x) / 2), qCLM (cutoffPotential T q) σ (v (2 * σ + x)) =
      (1 / 4 : ℂ) • ∫ s in x..T, qCLM (cutoffPotential T q) ((s - x) / 2) (v s) := by
  let qc := cutoffPotential T q
  let h : ℝ → Vec n := fun σ ↦ qCLM qc σ (v (2 * σ + x))
  have hcov := intervalIntegral.integral_comp_div_sub (f := h) (a := x) (b := T)
    two_ne_zero (x / 2)
  have hcongr : ∫ s in x..T, h (s / 2 - x / 2) =
      ∫ s in x..T, qCLM qc ((s - x) / 2) (v s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      have h1 : s / 2 - x / 2 = (s - x) / 2 := by ring
      have h2 : 2 * ((s - x) / 2) + x = s := by ring
      simp only [h, h1, h2]
  have hcoef : (1 / 4 : ℂ) * algebraMap ℝ ℂ 2 = (1 / 2 : ℂ) := by norm_num
  rw [← hcongr, hcov, sub_self, show T / 2 - x / 2 = (T - x) / 2 by ring,
    ← algebraMap_smul ℂ (2 : ℝ), smul_smul, hcoef]

private lemma norm_integral_qCLM_sub_le {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {v : ℝ → Vec n} (hv : Continuous v) {M : ℝ} (hvM : ∀ σ, ‖v σ‖ ≤ M) (hM : 0 ≤ M) :
    ‖∫ σ in a..b, qCLM (cutoffPotential T q) σ (v σ)‖ ≤
      (∫ τ in (0 : ℝ)..T, ‖qCLM (cutoffPotential T q) τ‖) * M := by
  let qc := cutoffPotential T q
  have hint : IntervalIntegrable (fun σ ↦ qCLM qc σ (v σ)) volume a b := by
    have hq_on := (integrable_qCLM_cutoffPotential hq).integrableOn (s := Ioc a b)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (hq_on.norm.mul_const M).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hq_on.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) ?_
    filter_upwards with σ
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hvM σ) (norm_nonneg _))
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun σ ↦ qCLM qc σ (v σ)) hab
  have hq_norm : IntervalIntegrable (fun σ ↦ ‖qCLM qc σ‖) volume a b :=
    (integrable_qCLM_cutoffPotential hq).norm.intervalIntegrable
  have h2 : ∫ σ in a..b, ‖qCLM qc σ (v σ)‖ ≤ ∫ σ in a..b, ‖qCLM qc σ‖ * M :=
    intervalIntegral.integral_mono_on hab hint.norm (hq_norm.mul_const M)
      fun σ _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hvM σ) (norm_nonneg _))
  rw [intervalIntegral.integral_mul_const] at h2
  have h3 : ∫ σ in a..b, ‖qCLM qc σ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖qCLM qc τ‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_set (integrable_qCLM_cutoffPotential hq).norm.integrableOn
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc ha hb))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM))

theorem continuousOn_and_norm_qCLM_half_plus {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (v : C(Icc 0 T, Vec n)) :
    ContinuousOn (fun x ↦ (1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2),
      qCLM (cutoffPotential T q) σ (v (Set.projIcc 0 T hT.le (2 * σ - x)))) (Icc 0 T) ∧
    ∀ x ∈ Icc 0 T, ‖(1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2),
      qCLM (cutoffPotential T q) σ (v (Set.projIcc 0 T hT.le (2 * σ - x)))‖ ≤
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..T, ‖qCLM (cutoffPotential T q) τ‖) * ‖v‖ := by
  let vext : ℝ → Vec n := fun s ↦ v (Set.projIcc 0 T hT.le s)
  have hv_cont : Continuous vext := v.continuous.comp continuous_projIcc
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact (continuousOn_qCLM_intervalIntegral hq (a := fun x ↦ x) (b := fun x ↦ (T + x) / 2)
      continuousOn_id ((continuousOn_const.add continuousOn_id).div_const 2)
      (fun _ hx ↦ by linarith [hx.2]) (H := fun x σ ↦ vext (2 * σ - x))
      (hv_cont.comp (by fun_prop)) (fun _ _ ↦ v.norm_coe_le_norm _)).const_smul (1 / 2 : ℂ)
  · rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_integral_qCLM_sub_le hT hq hx.1 (by linarith [hx.2])
      (by linarith [hx.2]) (hv_cont.comp (by fun_prop)) (fun _ ↦ v.norm_coe_le_norm _)
      (norm_nonneg v)) (by norm_num)

theorem continuousOn_and_norm_qCLM_half_minus {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (v : C(Icc 0 T, Vec n)) :
    ContinuousOn (fun x ↦ (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2),
      qCLM (cutoffPotential T q) σ (v (Set.projIcc 0 T hT.le (2 * σ + x)))) (Icc 0 T) ∧
    ∀ x ∈ Icc 0 T, ‖(1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2),
      qCLM (cutoffPotential T q) σ (v (Set.projIcc 0 T hT.le (2 * σ + x)))‖ ≤
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..T, ‖qCLM (cutoffPotential T q) τ‖) * ‖v‖ := by
  let vext : ℝ → Vec n := fun s ↦ v (Set.projIcc 0 T hT.le s)
  have hv_cont : Continuous vext := v.continuous.comp continuous_projIcc
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact (continuousOn_qCLM_intervalIntegral hq (a := fun _ ↦ (0 : ℝ))
      (b := fun x ↦ (T - x) / 2) continuousOn_const
      ((continuousOn_const.sub continuousOn_id).div_const 2)
      (fun _ hx ↦ by linarith [hx.2]) (H := fun x σ ↦ vext (2 * σ + x))
      (hv_cont.comp (by fun_prop)) (fun _ _ ↦ v.norm_coe_le_norm _)).const_smul (1 / 2 : ℂ)
  · rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_integral_qCLM_sub_le hT hq le_rfl (by linarith [hx.2])
      (by linarith [hx.1]) (hv_cont.comp (by fun_prop)) (fun _ ↦ v.norm_coe_le_norm _)
      (norm_nonneg v)) (by norm_num)

/-- Derivative formula for $(\mathcal{A} g)'$ when $g \in C([0,T]; \mathbb{C}^n)$. -/
def AContDeriv_of_C {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) (x : ℝ) : Vec n :=
  let qc := cutoffPotential T q
  let gext : ℝ → Vec n := fun s ↦ g (Set.projIcc 0 T hT.le s)
  ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (gext x) +
    (∫ s in x..T, wtX qc x s (gext s)) -
    ((1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2), qCLM qc σ (gext (2 * σ - x))) -
    ((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ (gext (2 * σ + x)))

theorem AContDeriv_of_C_def {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) :
    AContDeriv_of_C hT q g = fun x ↦
      let qc := cutoffPotential T q
      let gext : ℝ → Vec n := fun s ↦ g (Set.projIcc 0 T hT.le s)
      ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (gext x) +
        (∫ s in x..T, wtX qc x s (gext s)) -
        ((1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2), qCLM qc σ (gext (2 * σ - x))) -
        ((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ (gext (2 * σ + x))) := by
  rfl

@[simp, grind =]
theorem AContDeriv_of_C_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) (x : ℝ) :
    AContDeriv_of_C hT q g x =
      ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ)
          (g (Set.projIcc 0 T hT.le x)) +
        (∫ s in x..T, wtX (cutoffPotential T q) x s (g (Set.projIcc 0 T hT.le s))) -
        ((1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2),
          qCLM (cutoffPotential T q) σ (g (Set.projIcc 0 T hT.le (2 * σ - x)))) -
        ((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2),
          qCLM (cutoffPotential T q) σ (g (Set.projIcc 0 T hT.le (2 * σ + x)))) := by
  rfl

theorem AContDeriv_of_C_eq_split {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : C(Icc 0 T, Vec n)) (x : ℝ) :
    AContDeriv_of_C hT q g x =
      ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ)
          (g (Set.projIcc 0 T hT.le x)) +
        (∫ s in x..T, wtX (cutoffPotential T q) x s (g (Set.projIcc 0 T hT.le s))) -
        ((1 / 4 : ℂ) • ∫ s in x..T,
          qCLM (cutoffPotential T q) ((s + x) / 2) (g (Set.projIcc 0 T hT.le s))) -
        ((1 / 4 : ℂ) • ∫ s in x..T,
          qCLM (cutoffPotential T q) ((s - x) / 2) (g (Set.projIcc 0 T hT.le s))) := by
  rw [AContDeriv_of_C_apply,
    integral_qCLM_affine_plus (T := T) q (fun s ↦ g (Set.projIcc 0 T hT.le s)) x,
    integral_qCLM_affine_minus (T := T) q (fun s ↦ g (Set.projIcc 0 T hT.le s)) x]

private lemma continuousOn_wtX_right {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {x a b : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hbT : b ≤ T) :
    ContinuousOn (fun s ↦ wtX (cutoffPotential T q) x s) (Icc a b) := by
  have hqc := isLocallySummablePotential_cutoffPotential hq
  exact ((continuousOn_wtX hqc T).comp (s := Icc a b) (f := fun s : ℝ ↦ (x, s))
    (by fun_prop) fun _ hs ↦ ⟨hx, hxa.trans hs.1, hs.2.trans hbT⟩).congr fun _ _ ↦ rfl

private lemma continuousOn_wtX_left {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {s a b : ℝ} (hs : s ≤ T) (ha : 0 ≤ a) (hbs : b ≤ s) :
    ContinuousOn (fun y ↦ wtX (cutoffPotential T q) y s) (Icc a b) := by
  have hqc := isLocallySummablePotential_cutoffPotential hq
  exact ((continuousOn_wtX hqc T).comp (s := Icc a b) (f := fun y : ℝ ↦ (y, s))
    (by fun_prop) fun _ hy ↦ ⟨ha.trans hy.1, hy.2.trans hbs, hs⟩).congr fun _ _ ↦ rfl

theorem AContDeriv_of_C_eq_main {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) {x : ℝ} (hx : x ∈ Icc 0 T) :
    AContDeriv_of_C hT q g x =
      ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ)
          (g (Set.projIcc 0 T hT.le x)) +
        ∫ s in x..T,
          (wtX (cutoffPotential T q) x s -
            (1 / 4 : ℂ) • (qCLM (cutoffPotential T q) ((s + x) / 2) +
              qCLM (cutoffPotential T q) ((s - x) / 2))) (g (Set.projIcc 0 T hT.le s)) := by
  let qc := cutoffPotential T q
  let gext : ℝ → Vec n := fun s ↦ g (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := g.continuous.comp continuous_projIcc
  have hwt_int : IntervalIntegrable (fun s ↦ wtX qc x s (gext s)) volume x T :=
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((continuousOn_wtX_right hq hx.1 le_rfl le_rfl).prodMk
        hg_cont.continuousOn)).intervalIntegrable_of_Icc hx.2
  have hp₀ : IntervalIntegrable (fun s ↦ qCLM qc ((s + x) / 2) (gext s)) volume x T := by
    simpa only [show ∀ s : ℝ, (1 / 2 : ℝ) * s + x / 2 = (s + x) / 2 by intro; ring] using
      intervalIntegrable_qCLM_affine_vec hq hx.2 (by norm_num : (1 / 2 : ℝ) ≠ 0) hg_cont
        (c := x / 2)
  have hm₀ : IntervalIntegrable (fun s ↦ qCLM qc ((s - x) / 2) (gext s)) volume x T := by
    simpa only [show ∀ s : ℝ, (1 / 2 : ℝ) * s + -(x / 2) = (s - x) / 2 by intro; ring] using
      intervalIntegrable_qCLM_affine_vec hq hx.2 (by norm_num : (1 / 2 : ℝ) ≠ 0) hg_cont
        (c := -(x / 2))
  have hp_int : IntervalIntegrable (fun s ↦ (1 / 4 : ℂ) • qCLM qc ((s + x) / 2) (gext s))
      volume x T := hp₀.smul (1 / 4 : ℂ)
  have hm_int : IntervalIntegrable (fun s ↦ (1 / 4 : ℂ) • qCLM qc ((s - x) / 2) (gext s))
      volume x T := hm₀.smul (1 / 4 : ℂ)
  rw [AContDeriv_of_C_eq_split]
  change ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (gext x) +
      (∫ s in x..T, wtX qc x s (gext s)) -
      ((1 / 4 : ℂ) • ∫ s in x..T, qCLM qc ((s + x) / 2) (gext s)) -
      ((1 / 4 : ℂ) • ∫ s in x..T, qCLM qc ((s - x) / 2) (gext s)) = _
  rw [add_sub_assoc, add_sub_assoc,
    ← intervalIntegral.integral_smul (1 / 4 : ℂ) (fun s ↦ qCLM qc ((s + x) / 2) (gext s)),
    ← intervalIntegral.integral_smul (1 / 4 : ℂ) (fun s ↦ qCLM qc ((s - x) / 2) (gext s)),
    ← intervalIntegral.integral_sub hwt_int hp_int,
    ← intervalIntegral.integral_sub (hwt_int.sub hp_int) hm_int]
  dsimp only [qc, gext]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [sub_apply, smul_apply, add_apply]
  module

theorem continuousOn_AContDeriv_of_C {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) :
    ContinuousOn (AContDeriv_of_C hT q g) (Icc 0 T) := by
  let qc := cutoffPotential T q
  let gext : ℝ → Vec n := fun s ↦ g (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := g.continuous.comp continuous_projIcc
  have hqInt := integrable_qCLM_cutoffPotential hq
  have hqc := isLocallySummablePotential_cutoffPotential hq
  have hT1 : ContinuousOn
      (fun x ↦ ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (gext x)) (Icc 0 T) := by
    have hP : ContinuousOn (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, qCLM qc τ) (Icc 0 T) := by
      have hp := intervalIntegral.continuousOn_primitive_interval'
        (b₁ := (0 : ℝ)) (b₂ := T) (hqInt.intervalIntegrable (a := 0) (b := T)) left_mem_uIcc
      rwa [uIcc_of_le hT.le] at hp
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((hP.const_smul (1 / 2 : ℂ)).prodMk hg_cont.continuousOn)
  have hT2 : ContinuousOn (fun x ↦ ∫ s in x..T, wtX qc x s (gext s)) (Icc 0 T) := by
    obtain ⟨B₂, hB₂⟩ := (isCompact_spacetimeTri T).exists_bound_of_continuousOn
      (continuousOn_wtX hqc T)
    let F : ℝ → ℝ → Vec n := fun x ↦ (Ioc x T).indicator fun s ↦ wtX qc x s (gext s)
    have heq : ∀ x ∈ Icc 0 T, ∫ s in x..T, wtX qc x s (gext s) = ∫ s, F x s := fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hx.2,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
    intro x₀ hx₀
    rw [ContinuousWithinAt, heq x₀ hx₀]
    have hF_meas : ∀ᶠ x in 𝓝[Icc 0 T] x₀, AEStronglyMeasurable (F x) volume := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hc : ContinuousOn (fun s ↦ wtX qc x s (gext s)) (Ioc x T) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (((continuousOn_wtX_right hq hx.1 le_rfl le_rfl).mono Ioc_subset_Icc_self).prodMk
            hg_cont.continuousOn)
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        (hc.aestronglyMeasurable measurableSet_Ioc)
    have hbound : ∀ᶠ x in 𝓝[Icc 0 T] x₀, ∀ᵐ s ∂volume,
        ‖F x s‖ ≤ (Ioc (0 : ℝ) T).indicator (fun _ ↦ max B₂ 0 * ‖g‖) s := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      refine Filter.Eventually.of_forall fun s ↦ ?_
      by_cases hs : s ∈ Ioc x T
      · have hs0 : s ∈ Ioc 0 T := ⟨hx.1.trans_lt hs.1, hs.2⟩
        rw [show F x s = wtX qc x s (gext s) from indicator_of_mem hs _, indicator_of_mem hs0]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          ((hB₂ (x, s) ⟨hx.1, hs.1.le, hs.2⟩).trans (le_max_left B₂ 0))
          (g.norm_coe_le_norm _) (norm_nonneg _) (le_max_right B₂ 0))
      · rw [show F x s = 0 from indicator_of_notMem hs _, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg (le_max_right B₂ 0) (norm_nonneg _)) _
    have hbound_int : Integrable
        ((Ioc (0 : ℝ) T).indicator (fun _ ↦ max B₂ 0 * ‖g‖)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hne : ∀ c : ℝ, ∀ᵐ s ∂volume, s ≠ c := fun c ↦ ae_iff.mpr (by simp)
    have hlim : ∀ᵐ s ∂volume, Tendsto (fun x ↦ F x s) (𝓝[Icc 0 T] x₀) (𝓝 (F x₀ s)) := by
      filter_upwards [hne x₀, hne T] with s hne0 hneT
      by_cases hs : s ∈ Ioc x₀ T
      · have hs' : ∀ᶠ x in 𝓝[Icc 0 T] x₀, x < s :=
          nhdsWithin_le_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds hs.1)
        have hpair : Tendsto (fun x ↦ (x, s)) (𝓝[Icc 0 T] x₀) (𝓝[spacetimeTri T] (x₀, s)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.prodMk continuous_const).tendsto x₀).mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin, hs'] with x hx hxs
          exact ⟨hx.1, hxs.le, hs.2⟩
        have hwt := ((continuousOn_wtX hqc T (x₀, s) ⟨hx₀.1, hs.1.le, hs.2⟩).tendsto.comp hpair)
        rw [show F x₀ s = wtX qc x₀ s (gext s) from indicator_of_mem hs _]
        refine ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (hwt.prodMk_nhds tendsto_const_nhds)).congr' ?_
        filter_upwards [hs'] with x hxs
        dsimp only [Function.comp_apply, F]
        exact (indicator_of_mem (s := Ioc x T) ⟨hxs, hs.2⟩ fun s ↦ wtX qc x s (gext s)).symm
      · rw [show F x₀ s = (0 : Vec n) from indicator_of_notMem hs _]
        refine tendsto_const_nhds.congr' ?_
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds
              hlt)] with x hxs
          exact (indicator_of_notMem (fun h : s ∈ Ioc x T ↦ not_lt.mpr hxs.le h.1) _).symm
        · have hgtT : T < s := (lt_or_gt_of_ne hneT).resolve_left fun hle ↦ hs ⟨hgt, hle.le⟩
          exact Filter.Eventually.of_forall fun x ↦
            (indicator_of_notMem (fun h : s ∈ Ioc x T ↦ not_lt.mpr h.2 hgtT) _).symm
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      _ hF_meas hbound hbound_int hlim
    exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (heq x hx).symm)
  have hT3 := (continuousOn_and_norm_qCLM_half_plus hT hq g).1
  have hT4 := (continuousOn_and_norm_qCLM_half_minus hT hq g).1
  exact (((hT1.add hT2).sub hT3).sub hT4).congr fun x _ ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply, qc, gext]
    rw [AContDeriv_of_C_apply]

private lemma norm_integral_kernel_le {n : ℕ} {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ → OpMat n}
    (hK : ContinuousOn (Function.uncurry K) (spacetimeTri T)) :
    ∃ B ≥ 0, ∀ (g : C(Icc 0 T, Vec n)) {x : ℝ}, x ∈ Icc 0 T →
      ‖∫ s in x..T, K x s (g (Set.projIcc 0 T hT.le s))‖ ≤ B * T * ‖g‖ := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_spacetimeTri T).exists_bound_of_continuousOn hK
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun g x hx ↦ ?_⟩
  have hb : ‖∫ s in x..T, K x s (g (Set.projIcc 0 T hT.le s))‖ ≤ max B₀ 0 * ‖g‖ * |T - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le hx.2] at hs
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hB₀ (x, s) ⟨hx.1, hs.1.le, hs.2⟩).trans (le_max_left B₀ 0))
          (g.norm_coe_le_norm _) (norm_nonneg _) (le_max_right B₀ 0))
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (show T - x ≤ T by linarith [hx.1])
    (by positivity)).trans_eq (by ring))

private lemma norm_ACont_of_C_le {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Icc 0 T, Vec n)) {x : ℝ}, x ∈ Icc 0 T →
      ‖ACont_of_C hT q g x‖ ≤ C * ‖g‖ := by
  obtain ⟨B₁, hB₁, hb⟩ := norm_integral_kernel_le hT
    (continuousOn_wOp (isLocallySummablePotential_cutoffPotential hq) T)
  exact ⟨B₁ * T, mul_nonneg hB₁ hT.le, fun g x hx ↦ hb g hx⟩

private lemma norm_AContDeriv_of_C_le {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Icc 0 T, Vec n)) {x : ℝ}, x ∈ Icc 0 T →
      ‖AContDeriv_of_C hT q g x‖ ≤ C * ‖g‖ := by
  let qc := cutoffPotential T q
  obtain ⟨B₂, hB₂, h2⟩ := norm_integral_kernel_le hT
    (continuousOn_wtX (isLocallySummablePotential_cutoffPotential hq) T)
  let I : ℝ := ∫ τ in (0 : ℝ)..T, ‖qCLM qc τ‖
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
  refine ⟨(3 / 2 : ℝ) * I + B₂ * T, by positivity, fun g x hx ↦ ?_⟩
  have h1 : ‖((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ)
      (g (Set.projIcc 0 T hT.le x))‖ ≤ (1 / 2 : ℝ) * I * ‖g‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hnorm : ‖∫ τ in (0 : ℝ)..x, qCLM qc τ‖ ≤ I := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
      dsimp only [I]
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hT.le]
      exact setIntegral_mono_set (integrable_qCLM_cutoffPotential hq).norm.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by norm_num))
      (g.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  have h3 := (continuousOn_and_norm_qCLM_half_plus hT hq g).2 x hx
  have h4 := (continuousOn_and_norm_qCLM_half_minus hT hq g).2 x hx
  have htri : ∀ a b c d : Vec n, ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      (norm_add_le _ _) le_rfl)) le_rfl)
  rw [AContDeriv_of_C_apply]
  calc ‖_‖ ≤ ‖((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (g (Set.projIcc 0 T hT.le x))‖ +
          ‖∫ s in x..T, wtX qc x s (g (Set.projIcc 0 T hT.le s))‖ +
          ‖(1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2),
            qCLM qc σ (g (Set.projIcc 0 T hT.le (2 * σ - x)))‖ +
          ‖(1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2),
            qCLM qc σ (g (Set.projIcc 0 T hT.le (2 * σ + x)))‖ := htri _ _ _ _
    _ ≤ (1 / 2 : ℝ) * I * ‖g‖ + B₂ * T * ‖g‖ + (1 / 2 : ℝ) * I * ‖g‖ +
          (1 / 2 : ℝ) * I * ‖g‖ := add_le_add (add_le_add (add_le_add h1 (h2 g hx)) h3) h4
    _ = ((3 / 2 : ℝ) * I + B₂ * T) * ‖g‖ := by ring

private def evalOpMatCLM {n : ℕ} (v : Vec n) : OpMat n →L[ℂ] Vec n :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖v‖
    fun A ↦ by simpa [mul_comm] using A.le_opNorm v

private lemma evalOpMatCLM_apply {n : ℕ} (v : Vec n) (A : OpMat n) :
    evalOpMatCLM v A = A v := by
  dsimp only [evalOpMatCLM]; rw [LinearMap.mkContinuous_apply]; rfl

theorem intervalIntegral_opMat_apply_const {n : ℕ} {f : ℝ → OpMat n} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (v : Vec n) :
    (∫ s in a..b, f s v) = (∫ s in a..b, f s) v := by
  simpa only [evalOpMatCLM_apply] using (evalOpMatCLM v).intervalIntegral_comp_comm hf

theorem fubini_split_tri_rect {n : ℕ} {T x : ℝ} (hx : x ∈ Icc 0 T) (F : ℝ → ℝ → Vec n)
    (hT1 : IntegrableOn (Function.uncurry F)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ p.1 < p.2 ∧ p.2 < x} volume)
    (hR1 : IntegrableOn (Function.uncurry F) (Ioo 0 x ×ˢ Ioo x T) volume)
    (hy_int : ∀ y ∈ Icc 0 x,
      IntervalIntegrable (F y) volume y x ∧ IntervalIntegrable (F y) volume x T) :
    IntervalIntegrable (fun y ↦ ∫ s in y..T, F y s) volume 0 x ∧
    IntervalIntegrable (fun s ↦ ∫ y in (0 : ℝ)..s, F y s) volume 0 x ∧
    IntervalIntegrable (fun s ↦ ∫ y in (0 : ℝ)..x, F y s) volume x T ∧
    (∫ y in (0 : ℝ)..x, ∫ s in y..T, F y s) =
      (∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..s, F y s) +
      (∫ s in x..T, ∫ y in (0 : ℝ)..x, F y s) := by
  let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ p.1 < p.2 ∧ p.2 < x}
  have hT1_meas : MeasurableSet T1 := measurableSet_Ioo_region continuous_id continuous_const
  have hT1_box : T1 ⊆ Ioo 0 x ×ˢ Ioo 0 x :=
    fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩⟩
  have hF_T1 := fubini_intervalIntegral_region (a := 0) (b := x) (u := 0) (v := x)
    hx.1 hx.1 (c := fun y ↦ y) (d := fun _ ↦ x) (e := fun _ ↦ 0) (f := fun s ↦ s)
    (fun _ hy ↦ hy.2.le) (fun _ hs ↦ hs.1.le) hT1_meas hT1_box
    (fun y hy τ ↦ ⟨fun hp ↦ ⟨hp.2.2.1, hp.2.2.2⟩, fun hτ ↦ ⟨hy.1, hy.2, hτ.1, hτ.2⟩⟩)
    (fun s hs y ↦ ⟨fun hp ↦ ⟨hp.1, hp.2.2.1⟩, fun hy ↦ ⟨hy.1, hy.2.trans hs.2, hy.2, hs.2⟩⟩)
    hT1
  have hF_R1 := fubini_intervalIntegral_region (a := 0) (b := x) (u := x) (v := T)
    hx.1 hx.2 (c := fun _ ↦ x) (d := fun _ ↦ T) (e := fun _ ↦ 0) (f := fun _ ↦ x)
    (fun _ _ ↦ hx.2) (fun _ _ ↦ hx.1) (measurableSet_Ioo.prod measurableSet_Ioo) Subset.rfl
    (fun y hy s ↦ ⟨fun hp ↦ hp.2, fun hs ↦ ⟨hy, hs⟩⟩)
    (fun s hs y ↦ ⟨fun hp ↦ hp.1, fun hy ↦ ⟨hy, hs⟩⟩)
    hR1
  simp_rw [Function.uncurry_apply_pair] at hF_T1 hF_R1
  have heq : ∀ y ∈ uIcc 0 x, (∫ s in y..x, F y s) + (∫ s in x..T, F y s) =
      ∫ s in y..T, F y s := fun y hy ↦ by
    rw [uIcc_of_le hx.1] at hy
    exact intervalIntegral.integral_add_adjacent_intervals (hy_int y hy).1 (hy_int y hy).2
  refine ⟨(hF_T1.1.add hF_R1.1).congr fun y hy ↦ heq y (uIoc_subset_uIcc hy),
    hF_T1.2.1, hF_R1.2.1, ?_⟩
  rw [← intervalIntegral.integral_congr fun y hy ↦ heq y hy,
    intervalIntegral.integral_add hF_T1.1 hF_R1.1, hF_T1.2.2, hF_R1.2.2]

private lemma integrableOn_wtX_apply_tri {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (v : ℝ → Vec n) (hv : Continuous v)
    {D : Set (ℝ × ℝ)} (hD : D ⊆ spacetimeTri T) :
    IntegrableOn (fun p : ℝ × ℝ ↦ wtX (cutoffPotential T q) p.1 p.2 (v p.2)) D volume := by
  have hqc := isLocallySummablePotential_cutoffPotential hq
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ wtX (cutoffPotential T q) p.1 p.2 (v p.2))
      (spacetimeTri T) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((continuousOn_wtX hqc T).prodMk (hv.comp continuous_snd).continuousOn)
  exact (hc.integrableOn_compact (isCompact_spacetimeTri T)).mono_set hD

private lemma integrableOn_qCLM_half_apply {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (v : ℝ → Vec n) (hv : Continuous v)
    {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D) (hD_sub : D ⊆ Ioo 0 T ×ˢ Ioo 0 T) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM (cutoffPotential T q) ((p.2 + p.1) / 2) (v p.2))
      D volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM (cutoffPotential T q) ((p.2 - p.1) / 2) (v p.2))
      D volume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hv.comp continuous_snd).continuousOn (s := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T))
  have hp := integrableOn_qCLM_half_pair hq hD_meas hD_sub
  have hdom : ∀ {F : ℝ × ℝ → OpMat n}, IntegrableOn F D volume →
      IntegrableOn (fun p : ℝ × ℝ ↦ F p (v p.2)) D volume := fun hF ↦ by
    refine (hF.norm.mul_const (max M 0)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hF.aestronglyMeasurable.prodMk (hv.comp continuous_snd).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hD_meas] with p hp_mem
    have hp_cc : p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T :=
      ⟨Ioo_subset_Icc_self (hD_sub hp_mem).1, Ioo_subset_Icc_self (hD_sub hp_mem).2⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hM p hp_cc).trans (le_max_left M 0)) (norm_nonneg _))
  exact ⟨hdom hp.1, hdom hp.2⟩

private lemma integral_qCLM_half_sum_zero {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (s b : ℝ) :
    (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..b, qCLM (cutoffPotential T q) ((s + y) / 2)) +
      (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..b, qCLM (cutoffPotential T q) ((s - y) / 2)) =
      (1 / 2 : ℂ) • ∫ τ in ((s - b) / 2)..((s + b) / 2), qCLM (cutoffPotential T q) τ := by
  let qc := cutoffPotential T q
  have hqInt := integrable_qCLM_cutoffPotential hq
  have hp_cov : ∫ y in (0 : ℝ)..b, qCLM qc ((s + y) / 2) =
      (2 : ℝ) • ∫ τ in (s / 2)..((s + b) / 2), qCLM qc τ := by
    have hcov := intervalIntegral.integral_comp_div_add (f := qCLM qc) (a := (0 : ℝ)) (b := b)
      two_ne_zero (s / 2)
    rw [zero_div, zero_add, show b / 2 + s / 2 = (s + b) / 2 by ring] at hcov
    simpa only [show ∀ y : ℝ, y / 2 + s / 2 = (s + y) / 2 by intro; ring] using hcov
  have hm_cov : ∫ y in (0 : ℝ)..b, qCLM qc ((s - y) / 2) =
      (2 : ℝ) • ∫ τ in ((s - b) / 2)..(s / 2), qCLM qc τ := by
    have hcov := intervalIntegral.integral_comp_sub_div (f := qCLM qc) (a := (0 : ℝ)) (b := b)
      two_ne_zero (s / 2)
    rw [zero_div, sub_zero, show s / 2 - b / 2 = (s - b) / 2 by ring] at hcov
    simpa only [show ∀ y : ℝ, s / 2 - y / 2 = (s - y) / 2 by intro; ring] using hcov
  have hadd_q := intervalIntegral.integral_add_adjacent_intervals
    (hqInt.intervalIntegrable (a := (s - b) / 2) (b := s / 2))
    (hqInt.intervalIntegrable (a := s / 2) (b := (s + b) / 2))
  have hcoef : (1 / 4 : ℂ) * algebraMap ℝ ℂ 2 = (1 / 2 : ℂ) := by norm_num
  rw [hp_cov, hm_cov]
  simp_rw [← algebraMap_smul ℂ (2 : ℝ), smul_smul, hcoef]
  rw [← smul_add, add_comm (∫ τ in (s / 2)..((s + b) / 2), qCLM qc τ), hadd_q]

theorem ACont_of_C_sub_zero_eq_integral_AContDeriv_of_C {n : ℕ} {T : ℝ} (hT : 0 < T)
    {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n))
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    ACont_of_C hT q g x - ACont_of_C hT q g 0 =
      ∫ y in (0 : ℝ)..x, AContDeriv_of_C hT q g y := by
  let qc := cutoffPotential T q
  let gext : ℝ → Vec n := fun s ↦ g (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := g.continuous.comp continuous_projIcc
  have hqc := isLocallySummablePotential_cutoffPotential hq
  have hqInt := integrable_qCLM_cutoffPotential hq
  have h0 : ACont_of_C hT q g 0 = 0 := by
    rw [ACont_of_C_apply]
    exact (intervalIntegral.integral_congr fun s _ ↦ by simp [wOp_zero_left]).trans
      intervalIntegral.integral_zero
  rw [h0, sub_zero]
  let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ p.1 < p.2 ∧ p.2 < x}
  let R1 : Set (ℝ × ℝ) := Ioo 0 x ×ˢ Ioo x T
  have hT1_sq : T1 ⊆ Ioo 0 T ×ˢ Ioo 0 T :=
    fun p hp ↦ ⟨⟨hp.1, hp.2.1.trans_le hx.2⟩, ⟨hp.1.trans hp.2.2.1, hp.2.2.2.trans_le hx.2⟩⟩
  have hR1_sq : R1 ⊆ Ioo 0 T ×ˢ Ioo 0 T :=
    Set.prod_mono (Ioo_subset_Ioo_right hx.2) (Ioo_subset_Ioo_left hx.1)
  have hwt := fubini_split_tri_rect hx (fun y s ↦ wtX qc y s (gext s))
    (integrableOn_wtX_apply_tri hq gext hg_cont
      fun p hp ↦ ⟨hp.1.le, hp.2.2.1.le, hp.2.2.2.le.trans hx.2⟩)
    (integrableOn_wtX_apply_tri hq gext hg_cont
      fun p hp ↦ ⟨hp.1.1.le, hp.1.2.le.trans hp.2.1.le, hp.2.2.le⟩)
    fun y hy ↦ by
      have hc : ∀ {a b : ℝ}, y ≤ a → a ≤ b → b ≤ T →
          IntervalIntegrable (fun s ↦ wtX qc y s (gext s)) volume a b := fun hya hab hbT ↦
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((continuousOn_wtX_right hq hy.1 hya hbT).prodMk
            hg_cont.continuousOn)).intervalIntegrable_of_Icc hab
      exact ⟨hc le_rfl hy.2 hx.2, hc hy.2 hx.2 le_rfl⟩
  have hqT1 := integrableOn_qCLM_half_apply hq gext hg_cont
    (measurableSet_Ioo_region continuous_id continuous_const) hT1_sq
  have hqR1 := integrableOn_qCLM_half_apply hq gext hg_cont
    (measurableSet_Ioo.prod measurableSet_Ioo) hR1_sq
  have h_half : ∀ (y : ℝ) {a b : ℝ}, a ≤ b →
      IntervalIntegrable (fun s ↦ qCLM qc ((s + y) / 2) (gext s)) volume a b ∧
      IntervalIntegrable (fun s ↦ qCLM qc ((s - y) / 2) (gext s)) volume a b := fun y _ _ hab ↦
    ⟨by
      have h := intervalIntegrable_qCLM_affine_vec hq hab (by norm_num : (1 / 2 : ℝ) ≠ 0) hg_cont
        (c := y / 2)
      simpa only [show ∀ s : ℝ, (1 / 2 : ℝ) * s + y / 2 = (s + y) / 2 by intro; ring] using h,
     by
      have h := intervalIntegrable_qCLM_affine_vec hq hab (by norm_num : (1 / 2 : ℝ) ≠ 0) hg_cont
        (c := -(y / 2))
      simpa only [show ∀ s : ℝ, (1 / 2 : ℝ) * s + -(y / 2) = (s - y) / 2 by intro; ring] using h⟩
  have hqp := fubini_split_tri_rect hx (fun y s ↦ qCLM qc ((s + y) / 2) (gext s)) hqT1.1 hqR1.1
    fun y hy ↦ ⟨(h_half y hy.2).1, (h_half y hx.2).1⟩
  have hqm := fubini_split_tri_rect hx (fun y s ↦ qCLM qc ((s - y) / 2) (gext s)) hqT1.2 hqR1.2
    fun y hy ↦ ⟨(h_half y hy.2).2, (h_half y hx.2).2⟩
  have hi_T1 : IntervalIntegrable
      (fun y ↦ ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM qc τ) (gext y)) volume 0 x := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (b₁ := (0 : ℝ)) (b₂ := x) (hqInt.intervalIntegrable (a := 0) (b := x)) left_mem_uIcc
    rw [uIcc_of_le hx.1] at hp
    exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((hp.const_smul (1 / 2 : ℂ)).prodMk hg_cont.continuousOn)).intervalIntegrable_of_Icc hx.1
  have hsplit_all : ∫ y in (0 : ℝ)..x, AContDeriv_of_C hT q g y =
      (∫ y in (0 : ℝ)..x, ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM qc τ) (gext y)) +
      (∫ y in (0 : ℝ)..x, ∫ s in y..T, wtX qc y s (gext s)) -
      ((1 / 4 : ℂ) • ∫ y in (0 : ℝ)..x, ∫ s in y..T, qCLM qc ((s + y) / 2) (gext s)) -
      ((1 / 4 : ℂ) • ∫ y in (0 : ℝ)..x, ∫ s in y..T, qCLM qc ((s - y) / 2) (gext s)) := by
    have hcongr_split : ∫ y in (0 : ℝ)..x, AContDeriv_of_C hT q g y =
        ∫ y in (0 : ℝ)..x, ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM qc τ) (gext y) +
          (∫ s in y..T, wtX qc y s (gext s)) -
          ((1 / 4 : ℂ) • ∫ s in y..T, qCLM qc ((s + y) / 2) (gext s)) -
          ((1 / 4 : ℂ) • ∫ s in y..T, qCLM qc ((s - y) / 2) (gext s)) :=
      intervalIntegral.integral_congr fun y _ ↦ AContDeriv_of_C_eq_split hT q g y
    have hqp1 : IntervalIntegrable
        (fun y ↦ (1 / 4 : ℂ) • ∫ s in y..T, qCLM qc ((s + y) / 2) (gext s)) volume 0 x :=
      hqp.1.smul (1 / 4 : ℂ)
    have hqm1 : IntervalIntegrable
        (fun y ↦ (1 / 4 : ℂ) • ∫ s in y..T, qCLM qc ((s - y) / 2) (gext s)) volume 0 x :=
      hqm.1.smul (1 / 4 : ℂ)
    rw [hcongr_split, intervalIntegral.integral_sub ((hi_T1.add hwt.1).sub hqp1) hqm1,
      intervalIntegral.integral_sub (hi_T1.add hwt.1) hqp1,
      intervalIntegral.integral_add hi_T1 hwt.1,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hwt_T1_zero : (∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..s, wtX qc y s (gext s)) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hx.1] at hs
    have hcw := continuousOn_wtX_left hq (hs.2.trans hx.2) le_rfl le_rfl
    rw [intervalIntegral_opMat_apply_const (hcw.intervalIntegrable_of_Icc hs.1) (gext s),
      ← wtOp_eq_integral_wtX hqc hs.1 le_rfl, wtOp_diag, zero_apply]
  have hwt_R1_eq : (∫ s in x..T, ∫ y in (0 : ℝ)..x, wtX qc y s (gext s)) =
      ∫ s in x..T, wtOp qc x s (gext s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      have hcw := continuousOn_wtX_left hq hs.2 le_rfl hs.1
      rw [intervalIntegral_opMat_apply_const (hcw.intervalIntegrable_of_Icc hx.1) (gext s),
        ← wtOp_eq_integral_wtX hqc hx.1 hs.1]
  have haff_pair : ∀ (b s : ℝ),
      IntervalIntegrable (fun y ↦ qCLM qc ((s + y) / 2)) volume 0 b ∧
      IntervalIntegrable (fun y ↦ qCLM qc ((s - y) / 2)) volume 0 b := fun b s ↦
    ⟨by
      have h := intervalIntegrable_qCLM_cutoff_affine hq (a := 0) (b := b) (α := 1 / 2)
        (c := s / 2) (by norm_num)
      simpa only [show ∀ y : ℝ, (1 / 2 : ℝ) * y + s / 2 = (s + y) / 2 by intro; ring] using h,
     by
      have h := intervalIntegrable_qCLM_cutoff_affine hq (a := 0) (b := b) (α := -(1 / 2))
        (c := s / 2) (by norm_num)
      simpa only [show ∀ y : ℝ, -(1 / 2 : ℝ) * y + s / 2 = (s - y) / 2 by intro; ring] using h⟩
  have hq_T1_eq :
      (1 / 4 : ℂ) • (∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..s, qCLM qc ((s + y) / 2) (gext s)) +
      (1 / 4 : ℂ) • (∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..s, qCLM qc ((s - y) / 2) (gext s)) =
      ∫ s in (0 : ℝ)..x, ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..s, qCLM qc τ) (gext s) := by
    have hqp2 : IntervalIntegrable
        (fun s ↦ (1 / 4 : ℂ) • ∫ y in (0 : ℝ)..s, qCLM qc ((s + y) / 2) (gext s)) volume 0 x :=
      hqp.2.1.smul (1 / 4 : ℂ)
    have hqm2 : IntervalIntegrable
        (fun s ↦ (1 / 4 : ℂ) • ∫ y in (0 : ℝ)..s, qCLM qc ((s - y) / 2) (gext s)) volume 0 x :=
      hqm.2.1.smul (1 / 4 : ℂ)
    rw [← intervalIntegral.integral_smul (1 / 4 : ℂ) (fun s ↦ ∫ y in (0 : ℝ)..s, _),
      ← intervalIntegral.integral_smul (1 / 4 : ℂ) (fun s ↦ ∫ y in (0 : ℝ)..s, _),
      ← intervalIntegral.integral_add hqp2 hqm2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral_opMat_apply_const (haff_pair s s).1,
      intervalIntegral_opMat_apply_const (haff_pair s s).2, ← smul_apply, ← smul_apply,
      ← add_apply, integral_qCLM_half_sum_zero hq s s, sub_self, zero_div, add_self_div_two]
  have hq_R1_eq :
      (1 / 4 : ℂ) • (∫ s in x..T, ∫ y in (0 : ℝ)..x, qCLM qc ((s + y) / 2) (gext s)) +
      (1 / 4 : ℂ) • (∫ s in x..T, ∫ y in (0 : ℝ)..x, qCLM qc ((s - y) / 2) (gext s)) =
      -(∫ s in x..T, wZeroOp qc x s (gext s)) := by
    have hqp3 : IntervalIntegrable
        (fun s ↦ (1 / 4 : ℂ) • ∫ y in (0 : ℝ)..x, qCLM qc ((s + y) / 2) (gext s)) volume x T :=
      hqp.2.2.1.smul (1 / 4 : ℂ)
    have hqm3 : IntervalIntegrable
        (fun s ↦ (1 / 4 : ℂ) • ∫ y in (0 : ℝ)..x, qCLM qc ((s - y) / 2) (gext s)) volume x T :=
      hqm.2.2.1.smul (1 / 4 : ℂ)
    rw [← intervalIntegral.integral_smul (1 / 4 : ℂ) (fun s ↦ ∫ y in (0 : ℝ)..x, _),
      ← intervalIntegral.integral_smul (1 / 4 : ℂ) (fun s ↦ ∫ y in (0 : ℝ)..x, _),
      ← intervalIntegral.integral_add hqp3 hqm3, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral_opMat_apply_const (haff_pair x s).1,
      intervalIntegral_opMat_apply_const (haff_pair x s).2, ← smul_apply, ← smul_apply,
      ← add_apply, ← neg_apply, integral_qCLM_half_sum_zero hq s x, wZeroOp_def, vZeroOp_def]
    congr 1; module
  have hwt_op_sum :
      (∫ s in x..T, wtOp qc x s (gext s)) + (∫ s in x..T, wZeroOp qc x s (gext s)) =
      ACont_of_C hT q g x := by
    have hint_op : ∀ {K : ℝ → ℝ → OpMat n}, ContinuousOn (Function.uncurry K) (spacetimeTri T) →
        IntervalIntegrable (fun s ↦ K x s (gext s)) volume x T := fun hK ↦
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (((hK.comp (s := Icc x T) (f := fun s : ℝ ↦ (x, s)) (by fun_prop)
          fun _ hs ↦ ⟨hx.1, hs.1, hs.2⟩).congr fun _ _ ↦ rfl).prodMk
          hg_cont.continuousOn)).intervalIntegrable_of_Icc hx.2
    rw [← intervalIntegral.integral_add (hint_op (continuousOn_wtOp hqc T))
      (hint_op (continuousOn_wZeroOp hqc T)), ACont_of_C_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.2] at hs
    rw [wOp_eq_wZeroOp_add_wtOp hqc hx.1 hs.1, add_apply, add_comm]
  symm
  rw [hsplit_all, hwt.2.2.2, hqp.2.2.2, hqm.2.2.2, hwt_T1_zero, zero_add, hwt_R1_eq]
  simp only [smul_add]
  have hrearr : ∀ a b c d e f : Vec n,
      (a + b - (c + d) - (e + f) : Vec n) = (a - (c + e)) + (b - (d + f)) := fun _ _ _ _ _ _ ↦ by
    abel
  rw [hrearr, hq_T1_eq, hq_R1_eq, sub_self, zero_add, sub_neg_eq_add, hwt_op_sum]

private def AContToC1Fun {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) : IntervalC1 n T :=
  IntervalC1.mk hT.le
    (AL2ToContL hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g))
    ⟨fun x ↦ AContDeriv_of_C hT q g x.1,
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_AContDeriv_of_C hT hq g)⟩
    fun x hx ↦ by
      rw [← ACont_of_C_eq_AL2ToContL hT hq g ⟨x, hx⟩,
        ← ACont_of_C_eq_AL2ToContL hT hq g ⟨0, left_mem_Icc.mpr hT.le⟩,
        ACont_of_C_sub_zero_eq_integral_AContDeriv_of_C hT hq g hx]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs
      change AContDeriv_of_C hT q g s = AContDeriv_of_C hT q g (Set.projIcc 0 T hT.le s).1
      rw [Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans hx.2⟩]

/-- Step 2 smoothing operator $A^T : C([0,T]; \mathbb{C}^n) \to C^1([0,T]; \mathbb{C}^n)$. -/
def AContToC1L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    C(Icc 0 T, Vec n) →L[ℂ] IntervalC1 n T :=
  let h0 := norm_ACont_of_C_le hT hq
  let h1 := norm_AContDeriv_of_C_le hT hq
  LinearMap.mkContinuous
    { toFun := AContToC1Fun hT hq
      map_add' := fun g₁ g₂ ↦ IntervalC1.eq_of_valL_eq hT <| ContinuousMap.ext fun x ↦ by
        simp only [AContToC1Fun, IntervalC1.valL_mk, map_add, ContinuousMap.add_apply]
      map_smul' := fun c g ↦ IntervalC1.eq_of_valL_eq hT <| ContinuousMap.ext fun x ↦ by
        simp only [AContToC1Fun, IntervalC1.valL_mk, map_smul, RingHom.id_apply,
          ContinuousMap.smul_apply] }
    (max h0.choose h1.choose)
    fun g ↦ by
      have hM : 0 ≤ max h0.choose h1.choose * ‖g‖ :=
        mul_nonneg (le_max_of_le_left h0.choose_spec.1) (norm_nonneg g)
      refine (IntervalC1.norm_le_iff _).mpr ⟨(ContinuousMap.norm_le _ hM).mpr fun x ↦ ?_,
        (ContinuousMap.norm_le _ hM).mpr fun x ↦ ?_⟩
      · change ‖AL2ToContL hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g) x‖ ≤ _
        rw [← ACont_of_C_eq_AL2ToContL hT hq g x]
        exact (h0.choose_spec.2 g x.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g))
      · change ‖AContDeriv_of_C hT q g x.1‖ ≤ _
        exact (h1.choose_spec.2 g x.2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g))

@[simp, grind =]
theorem valL_AContToC1L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) :
    IntervalC1.valL n T (AContToC1L hT hq g) =
      AL2ToContL hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g) := by
  dsimp only [AContToC1L]; rw [LinearMap.mkContinuous_apply]; rfl

theorem valL_AContToC1L_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) (x : Icc 0 T) :
    IntervalC1.valL n T (AContToC1L hT hq g) x = ACont_of_C hT q g x.1 := by
  rw [valL_AContToC1L, ← ACont_of_C_eq_AL2ToContL hT hq g x]

@[simp, grind =]
theorem derivL_AContToC1L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) (x : Icc 0 T) :
    IntervalC1.derivL n T (AContToC1L hT hq g) x = AContDeriv_of_C hT q g x.1 := by
  dsimp only [AContToC1L]; rw [LinearMap.mkContinuous_apply]; rfl

theorem continuousMapIccToLpL_valL_AContToC1L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : C(Icc 0 T, Vec n)) :
    MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le
        (IntervalC1.valL n T (AContToC1L hT hq g)) =
      AL2 hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g) := by
  rw [valL_AContToC1L, continuousMapIccToLpL_AL2ToContL]

end Papers.arxiv_2503_09397
