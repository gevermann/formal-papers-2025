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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Carriers, Potentials, Controls, and Sobolev Spaces

Canonical carriers and shared definitions for the formalization of `arXiv:2503.09397`:
* Euclidean space $\mathbb{C}^n$ (`Vec n`) and $n \times n$ complex matrices (`Mat n`) acting as
  bounded operators via `Matrix.toEuclideanCLM`.
* Half-line Hilbert space $\mathcal{H} = L^2((0,\infty);\mathbb{C}^n)$ (`HalfLineL2 n`) and
  finite-horizon control space $L^2((0,T);\mathbb{C}^n)$ (`IntervalL2 n T`).
* Locally summable and Hermitian matrix potentials (`IsLocallySummablePotential`,
  `IsL2PotentialOn`, `IsHermitianPotential`).
* Smooth controls vanishing near $t = 0$ (`IsSmoothControl`, `zeroExtendHalfLine`).
* Second-order Sobolev spaces $W^2_1([a,b];\mathbb{C}^n)$ (`IsInW21On`,
  `HasClassicalW21DerivsOn`) and the complex Hilbert Sobolev space
  $\mathcal{H}^2([0,T];\mathbb{C}^n)$ (`IntervalH2 n T`) built on `TauCeti.HasWeakLineDerivOn`
  and `TauCeti.WeakDerivStep`.

## Main declarations

* `Papers.arxiv_2503_09397.Vec`, `Papers.arxiv_2503_09397.Mat`,
  `Papers.arxiv_2503_09397.HalfLineL2`, `Papers.arxiv_2503_09397.IntervalL2`.
* `Papers.arxiv_2503_09397.IsLocallySummablePotential`,
  `Papers.arxiv_2503_09397.IsL2PotentialOn`,
  `Papers.arxiv_2503_09397.IsHermitianPotential`.
* `Papers.arxiv_2503_09397.IsSmoothControl`,
  `Papers.arxiv_2503_09397.zeroExtendHalfLine`,
  `Papers.arxiv_2503_09397.contDiff_zeroExtendHalfLine`.
* `Papers.arxiv_2503_09397.IsInW21On`, `Papers.arxiv_2503_09397.HasClassicalW21DerivsOn`,
  `Papers.arxiv_2503_09397.IntervalH2Submodule`, `Papers.arxiv_2503_09397.IntervalH2`,
  `Papers.arxiv_2503_09397.IntervalH2.valL`, `Papers.arxiv_2503_09397.IntervalH2.derivL`,
  `Papers.arxiv_2503_09397.IntervalH2.secondDerivL`,
  `Papers.arxiv_2503_09397.IntervalH2.mk`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`):
  Sections 1–2, Theorem 1, and
  Theorem 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

/-! ### 1. Euclidean Vector, Matrix, and $L^2$ Spaces -/

/-- Complex Euclidean $n$-space $\mathbb{C}^n$. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Square complex matrices $\mathbb{M}^n_{\mathbb{C}}$. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Half-line Hilbert space $\mathcal{H} = L^2((0,\infty); \mathbb{C}^n)$. -/
abbrev HalfLineL2 (n : ℕ) := Lp (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))

/-- Finite-interval Hilbert space $L^2((0,T); \mathbb{C}^n)$. -/
abbrev IntervalL2 (n : ℕ) (T : ℝ) := Lp (Vec n) 2 (volume.restrict (Ioo (0 : ℝ) T))

/-- Operator action of a matrix potential `q x` as a continuous linear endomorphism on `Vec n`. -/
abbrev qCLM {n : ℕ} (q : ℝ → Mat n) (x : ℝ) : Vec n →L[ℂ] Vec n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (q x)

@[simp]
theorem qCLM_apply {n : ℕ} (q : ℝ → Mat n) (x : ℝ) (v : Vec n) :
    qCLM q x v = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (q x) v := rfl

/-! ### 2. Locally Summable, $L^2$, and Hermitian Matrix Potentials -/

/-- A matrix-valued potential $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$:
its operator representation `x ↦ Matrix.toEuclideanCLM (q x)` is Bochner integrable on every
bounded interval `[0, T]` with `T ≥ 0`. -/
def IsLocallySummablePotential {n : ℕ} (q : ℝ → Mat n) : Prop :=
  ∀ T : ℝ, 0 ≤ T → IntegrableOn (qCLM q) (Icc 0 T) volume

theorem isLocallySummablePotential_def {n : ℕ} (q : ℝ → Mat n) :
    IsLocallySummablePotential q =
      (∀ T : ℝ, 0 ≤ T → IntegrableOn (qCLM q) (Icc 0 T) volume) := rfl

@[simp, grind =]
theorem isLocallySummablePotential_iff {n : ℕ} (q : ℝ → Mat n) :
    IsLocallySummablePotential q ↔
      ∀ T : ℝ, 0 ≤ T → IntegrableOn (qCLM q) (Icc 0 T) volume := Iff.rfl

theorem IsLocallySummablePotential.integrableOn_Icc {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IntegrableOn (qCLM q) (Icc a b) volume :=
  (hq b (ha.trans hb)).mono_set (Icc_subset_Icc_left ha)

theorem IsLocallySummablePotential.intervalIntegrable {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (qCLM q) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      ((hq b hb).mono_set (Icc_subset_Icc_left ha))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).2
      ((hq a ha).mono_set (Icc_subset_Icc_left hb))).symm

/-- Equivalence between `IsLocallySummablePotential q` and `LocallyIntegrableOn` on `[0, ∞)`. -/
theorem isLocallySummablePotential_iff_locallyIntegrableOn {n : ℕ} (q : ℝ → Mat n) :
    IsLocallySummablePotential q ↔ LocallyIntegrableOn (qCLM q) (Ici 0) volume := by
  constructor
  · intro hq x hx
    refine ⟨Icc 0 (x + 1), ?_, hq (x + 1) (by linarith [show (0 : ℝ) ≤ x from hx])⟩
    exact mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, by simp,
      fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  · intro hq T _
    exact hq.integrableOn_compact_subset (fun _ hx ↦ hx.1) isCompact_Icc

/-- Square-integrable matrix potential $q \in L^2([0, T]; \mathbb{M}^n_{\mathbb{C}})$ on
`[0, T]`. -/
def IsL2PotentialOn {n : ℕ} (T : ℝ) (q : ℝ → Mat n) : Prop :=
  MemLp (qCLM q) 2 (volume.restrict (Ioo 0 T))

theorem isL2PotentialOn_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) :
    IsL2PotentialOn T q = MemLp (qCLM q) 2 (volume.restrict (Ioo 0 T)) := rfl

@[simp, grind =]
theorem isL2PotentialOn_iff {n : ℕ} (T : ℝ) (q : ℝ → Mat n) :
    IsL2PotentialOn T q ↔ MemLp (qCLM q) 2 (volume.restrict (Ioo 0 T)) := Iff.rfl

theorem IsL2PotentialOn.integrableOn_Icc {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) : IntegrableOn (qCLM q) (Icc 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hIoo : IntegrableOn (qCLM q) (Ioo 0 T) volume := hq.integrable one_le_two
  exact hIoo.congr_set_ae Ioo_ae_eq_Icc.symm

/-- Almost-everywhere Hermitian potential $q(x)^* = q(x)$ on $(0, \infty)$. -/
def IsHermitianPotential {n : ℕ} (q : ℝ → Mat n) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (q x).IsHermitian

theorem isHermitianPotential_def {n : ℕ} (q : ℝ → Mat n) :
    IsHermitianPotential q = (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (q x).IsHermitian) := rfl

@[simp, grind =]
theorem isHermitianPotential_iff {n : ℕ} (q : ℝ → Mat n) :
    IsHermitianPotential q ↔ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (q x).IsHermitian := Iff.rfl

theorem IsHermitianPotential.isSelfAdjoint_ae {n : ℕ} {q : ℝ → Mat n}
    (hq : IsHermitianPotential q) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), IsSelfAdjoint (qCLM q x) := by
  filter_upwards [hq] with x hx
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hx) u v

/-! ### 3. Smooth Controls Vanishing Near Zero -/

/-- Smooth boundary control $f \in C^\infty([0,\infty); \mathbb{C}^n)$ with support
$\mathrm{supp}\,f \subset (0,\infty)$, i.e., $f$ is smooth on $[0, \infty)$ and vanishes on
$[0, \delta]$ for some $\delta > 0$. -/
def IsSmoothControl {n : ℕ} (f : ℝ → Vec n) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0

theorem isSmoothControl_def {n : ℕ} (f : ℝ → Vec n) :
    IsSmoothControl f =
      (ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0) := rfl

@[simp, grind =]
theorem isSmoothControl_iff {n : ℕ} (f : ℝ → Vec n) :
    IsSmoothControl f ↔
      ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0 := Iff.rfl

/-- Extension of a half-line control by zero to $(-\infty, 0)$. -/
def zeroExtendHalfLine {E : Type*} [Zero E] (f : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then f t else 0

@[simp]
theorem zeroExtendHalfLine_of_nonneg {E : Type*} [Zero E] (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    zeroExtendHalfLine f t = f t := by simp [zeroExtendHalfLine, ht]

@[simp]
theorem zeroExtendHalfLine_of_neg {E : Type*} [Zero E] (f : ℝ → E) {t : ℝ} (ht : t < 0) :
    zeroExtendHalfLine f t = 0 := by simp [zeroExtendHalfLine, not_le.mpr ht]

theorem zeroExtendHalfLine_eq_zero_of_le {n : ℕ} {f : ℝ → Vec n} (hf : IsSmoothControl f) :
    ∃ δ > 0, ∀ t ≤ δ, zeroExtendHalfLine f t = 0 := by
  obtain ⟨_, δ, hδ, hzero⟩ := hf
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact zeroExtendHalfLine_of_neg f ht0
  · rw [zeroExtendHalfLine_of_nonneg f ht0]
    exact hzero t ⟨ht0, ht⟩

/-- Extending a smooth control by zero to $(-\infty, 0)$ yields a globally $C^\infty$ function
on $\mathbb{R}$. -/
theorem contDiff_zeroExtendHalfLine {n : ℕ} {f : ℝ → Vec n} (hf : IsSmoothControl f) :
    ContDiff ℝ (⊤ : ℕ∞) (zeroExtendHalfLine f) := by
  obtain ⟨hc, δ, hδ, hzero⟩ := hf
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (δ / 2) with ht | ht
  · have hmem : Iio (δ / 2) ∈ 𝓝 t := Iio_mem_nhds ht
    refine (contDiffAt_const (c := (0 : Vec n))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with s hs
    rcases lt_or_ge s 0 with hs0 | hs0
    · exact zeroExtendHalfLine_of_neg f hs0
    · rw [zeroExtendHalfLine_of_nonneg f hs0]
      exact hzero s ⟨hs0, le_of_lt (lt_trans hs (half_lt_self hδ))⟩
  · have hpos : 0 < t := lt_of_lt_of_le (half_pos hδ) ht
    have hIoi : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hpos
    have hcont : ContDiffAt ℝ (⊤ : ℕ∞) f t :=
      (hc.mono Ioi_subset_Ici_self).contDiffAt hIoi
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [hIoi] with s hs
    exact zeroExtendHalfLine_of_nonneg f (le_of_lt hs)

private lemma contDiff_iteratedDeriv_vanish {n : ℕ} {g : ℝ → Vec n}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∃ δ > 0, ∀ t ≤ δ, g t = 0) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) ∧ ∃ δ > 0, ∀ t ≤ δ, iteratedDeriv k g t = 0 := by
  induction k with
  | zero => simpa using ⟨hg, h0⟩
  | succ k ih =>
    rcases ih with ⟨hk, δ, hδ, hzero⟩
    refine ⟨?_, δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
    · rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp hk).2
    · have hnhds : Iio δ ∈ 𝓝 t := Iio_mem_nhds (lt_of_le_of_lt ht (half_lt_self hδ))
      have heq : iteratedDeriv k g =ᶠ[𝓝 t] fun _ ↦ (0 : Vec n) := by
        filter_upwards [hnhds] with s hs
        exact hzero s (le_of_lt hs)
      rw [iteratedDeriv_succ, heq.deriv_eq, deriv_const]

theorem contDiff_deriv_zeroExtendHalfLine {n : ℕ} {f : ℝ → Vec n} (hf : IsSmoothControl f) :
    IsSmoothControl (deriv (zeroExtendHalfLine f)) := by
  obtain ⟨hC, δ, hδ, hzero⟩ := contDiff_iteratedDeriv_vanish (contDiff_zeroExtendHalfLine hf)
    (zeroExtendHalfLine_eq_zero_of_le hf) 1
  simp only [iteratedDeriv_one] at hC hzero
  exact ⟨hC.contDiffOn, δ, hδ, fun t ht ↦ hzero t ht.2⟩

theorem contDiff_iteratedDeriv_zeroExtendHalfLine {n : ℕ} {f : ℝ → Vec n}
    (hf : IsSmoothControl f) (k : ℕ) :
    IsSmoothControl (iteratedDeriv k (zeroExtendHalfLine f)) := by
  obtain ⟨hC, δ, hδ, hzero⟩ := contDiff_iteratedDeriv_vanish (contDiff_zeroExtendHalfLine hf)
    (zeroExtendHalfLine_eq_zero_of_le hf) k
  exact ⟨hC.contDiffOn, δ, hδ, fun t ht ↦ hzero t ht.2⟩

/-! ### 4. Second-Order Sobolev Spaces $W^2_1([a,b]; \mathbb{C}^n)$ and $\mathcal{H}^2$ -/

/-- Weak second-order $L^1$ Sobolev membership $u \in W^2_1([a, b]; \mathbb{C}^n)$ on `(a, b)`,
defined using `TauCeti.HasWeakLineDerivOn`. -/
def IsInW21On {n : ℕ} (a b : ℝ) (u : ℝ → Vec n) : Prop :=
  ∃ u' u'' : ℝ → Vec n,
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u' u'' 1 ∧
    IntegrableOn u (Ioo a b) volume ∧
    IntegrableOn u' (Ioo a b) volume ∧
    IntegrableOn u'' (Ioo a b) volume

theorem isInW21On_def {n : ℕ} (a b : ℝ) (u : ℝ → Vec n) :
    IsInW21On a b u =
      (∃ u' u'' : ℝ → Vec n,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u' u'' 1 ∧
        IntegrableOn u (Ioo a b) volume ∧
        IntegrableOn u' (Ioo a b) volume ∧
        IntegrableOn u'' (Ioo a b) volume) := rfl

/-- Classical $C^1([a, b]; \mathbb{C}^n)$ characterization of $W^2_1([a, b]; \mathbb{C}^n)$ with
explicit derivatives `(u', u'')` satisfying exact FTC identities on `[a, b]`. -/
def HasClassicalW21DerivsOn {n : ℕ} (a b : ℝ) (u u' u'' : ℝ → Vec n) : Prop :=
  a ≤ b ∧
  ContinuousOn u (Icc a b) ∧
  ContinuousOn u' (Icc a b) ∧
  IntegrableOn u'' (Ioo a b) volume ∧
  (∀ x ∈ Icc a b, u x - u a = ∫ s in a..x, u' s) ∧
  (∀ x ∈ Icc a b, u' x - u' a = ∫ s in a..x, u'' s)

theorem HasClassicalW21DerivsOn.isInW21On {n : ℕ} {a b : ℝ} {u u' u'' : ℝ → Vec n}
    (h : HasClassicalW21DerivsOn a b u u' u'') : IsInW21On a b u := by
  rcases h with ⟨_, hcu, hcu', hiu'', hftc, hftc'⟩
  have hIoo_u : IntegrableOn u (Ioo a b) volume :=
    hcu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hIoo_u' : IntegrableOn u' (Ioo a b) volume :=
    hcu'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 := by
    refine (((TauCeti.hasWeakLineDerivOn_const (u a)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hIoo_u')).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add u'))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (eq_add_of_sub_eq' (hftc x (Ioo_subset_Icc_self hx))).symm
  have h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u' u'' 1 := by
    refine (((TauCeti.hasWeakLineDerivOn_const (u' a)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hiu'')).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add u''))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (eq_add_of_sub_eq' (hftc' x (Ioo_subset_Icc_self hx))).symm
  exact ⟨u', u'', h1, h2, hIoo_u, hIoo_u', hiu''⟩

/-- Ambient Hilbert jet space $L^2((0,T);\mathbb{C}^n) \times (L^2((0,T);\mathbb{C}^n) \times
L^2((0,T);\mathbb{C}^n))$ carrying the Euclidean $H^2$ norm
$\|u\|_{H^2}^2 = \|u\|_{L^2}^2 + \|u'\|_{L^2}^2 + \|u''\|_{L^2}^2$. -/
abbrev H2AmbientJet (n : ℕ) (T : ℝ) :=
  WithLp 2 (IntervalL2 n T × WithLp 2 (IntervalL2 n T × IntervalL2 n T))

private abbrev jetFst {n : ℕ} {T : ℝ} (J : H2AmbientJet n T) : IntervalL2 n T :=
  WithLp.fst J

private abbrev jetSnd {n : ℕ} {T : ℝ} (J : H2AmbientJet n T) : IntervalL2 n T :=
  WithLp.fst (WithLp.snd J)

private abbrev jetTrd {n : ℕ} {T : ℝ} (J : H2AmbientJet n T) : IntervalL2 n T :=
  WithLp.snd (WithLp.snd J)

private def pairToWeakStepJet {n : ℕ} (T : ℝ) :
    WithLp 2 (IntervalL2 n T × IntervalL2 n T) →L[ℝ]
      TauCeti.WeakDerivStepJetLp volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 (IntervalL2 n T) (Vec n) :=
  let toCLM : Vec n →L[ℝ] (ℝ →L[ℝ] Vec n) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ (Vec n)).toLinearIsometry.toContinuousLinearMap
  let compCLM : IntervalL2 n T →L[ℝ] Lp (ℝ →L[ℝ] Vec n) 2 (volume.restrict (Ioo 0 T)) :=
    toCLM.compLpL 2 (volume.restrict (Ioo 0 T))
  let idL : IntervalL2 n T →L[ℝ] IntervalL2 n T := ContinuousLinearMap.id ℝ (IntervalL2 n T)
  (WithLp.prodContinuousLinearEquiv 2 ℝ (IntervalL2 n T)
      (Lp (ℝ →L[ℝ] Vec n) 2 (volume.restrict (Ioo 0 T)))).symm.toContinuousLinearMap.comp
    (idL.prodMap compCLM |>.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

private lemma mem_pairToWeakStepJet_preimage_iff {n : ℕ} (T : ℝ)
    (u v : IntervalL2 n T) :
    pairToWeakStepJet T (WithLp.toLp 2 (u, v)) ∈
      TauCeti.weakDerivStepSubmodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
        (ContinuousLinearMap.id ℝ (IntervalL2 n T)) ↔
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u v 1 := by
  have : IsLocallyFiniteMeasure
      (volume.restrict ((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := inferInstance
  rw [TauCeti.mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, TauCeti.hasWeakFDerivOn_iff]
  have happly :
      ∀ w : ℝ, (fun x : ℝ ↦
        ((WithLp.snd (pairToWeakStepJet T (WithLp.toLp 2 (u, v))) :
          Lp (ℝ →L[ℝ] Vec n) 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ →L[ℝ] Vec n) x w) =ᵐ[
          volume.restrict (Ioo 0 T)] fun x ↦ w • (v : ℝ → Vec n) x := by
    intro w
    have hcomp :
        (((ContinuousLinearMap.toSpanSingletonLIE ℝ (Vec n)).toLinearIsometry.toContinuousLinearMap
          ).compLp v : ℝ → ℝ →L[ℝ] Vec n) =ᵐ[volume.restrict (Ioo 0 T)]
          fun x ↦ (ContinuousLinearMap.toSpanSingletonLIE ℝ (Vec n)) (v x) :=
      ContinuousLinearMap.coeFn_compLp _ v
    filter_upwards [hcomp] with x hx
    have hsnd :
        (WithLp.snd (pairToWeakStepJet T (WithLp.toLp 2 (u, v))) :
          Lp (ℝ →L[ℝ] Vec n) 2 (volume.restrict (Ioo 0 T))) =
        ((ContinuousLinearMap.toSpanSingletonLIE ℝ (Vec n)).toLinearIsometry.toContinuousLinearMap
          ).compLp v := rfl
    rw [hsnd, hx]
    simp [ContinuousLinearMap.toSpanSingletonLIE_apply]
  have hfst :
      (WithLp.fst (pairToWeakStepJet T (WithLp.toLp 2 (u, v))) : IntervalL2 n T) = u := rfl
  constructor
  · intro h
    have h1 := h 1
    rw [hfst, ContinuousLinearMap.id_apply] at h1
    exact h1.congr_ae_deriv ((happly 1).mono fun x hx ↦ by simpa only [one_smul] using hx)
  · intro h1 w
    have hw := h1.smul_direction w
    rw [hfst, ContinuousLinearMap.id_apply]
    simpa only [smul_eq_mul, mul_one] using
      hw.congr_ae_deriv ((happly w).symm.mono fun x hx ↦ by simpa only [Pi.smul_apply] using hx)

/-- The complex Hilbert Sobolev space $\mathcal{H}^2([0,T]; \mathbb{C}^n)$ as the closed
complex subspace of $L^2((0,T); \mathbb{C}^n) \times L^2((0,T); \mathbb{C}^n) \times
L^2((0,T); \mathbb{C}^n)$ where the second and third components are the weak derivatives of the
first and second components on $(0, T)$. -/
def IntervalH2Submodule (n : ℕ) (T : ℝ) : Submodule ℂ (H2AmbientJet n T) where
  carrier := {J : H2AmbientJet n T |
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (J.ofLp.1 : ℝ → Vec n) (J.ofLp.2.ofLp.1 : ℝ → Vec n) 1 ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (J.ofLp.2.ofLp.1 : ℝ → Vec n) (J.ofLp.2.ofLp.2 : ℝ → Vec n) 1}
  zero_mem' := by
    have hz : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        ((0 : IntervalL2 n T) : ℝ → Vec n) ((0 : IntervalL2 n T) : ℝ → Vec n) 1 :=
      (TauCeti.hasWeakLineDerivOn_zero.congr_ae
        (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioo 0 T))).symm).congr_ae_deriv
        (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioo 0 T))).symm
    exact ⟨hz, hz⟩
  add_mem' := by
    rintro J K ⟨hJ1, hJ2⟩ ⟨hK1, hK2⟩
    have hf : ((J + K).ofLp.1 : ℝ → Vec n) =ᵐ[volume.restrict (Ioo 0 T)]
        fun x ↦ (J.ofLp.1 x) + (K.ofLp.1 x) := Lp.coeFn_add J.ofLp.1 K.ofLp.1
    have hs : ((J + K).ofLp.2.ofLp.1 : ℝ → Vec n) =ᵐ[volume.restrict (Ioo 0 T)]
        fun x ↦ (J.ofLp.2.ofLp.1 x) + (K.ofLp.2.ofLp.1 x) :=
      Lp.coeFn_add J.ofLp.2.ofLp.1 K.ofLp.2.ofLp.1
    have ht : ((J + K).ofLp.2.ofLp.2 : ℝ → Vec n) =ᵐ[volume.restrict (Ioo 0 T)]
        fun x ↦ (J.ofLp.2.ofLp.2 x) + (K.ofLp.2.ofLp.2 x) :=
      Lp.coeFn_add J.ofLp.2.ofLp.2 K.ofLp.2.ofLp.2
    exact ⟨((hJ1.add hK1).congr_ae hf.symm).congr_ae_deriv hs.symm,
      ((hJ2.add hK2).congr_ae hs.symm).congr_ae_deriv ht.symm⟩
  smul_mem' := by
    intro c J ⟨hJ1, hJ2⟩
    let L : Vec n →L[ℝ] Vec n := (c • ContinuousLinearMap.id ℂ (Vec n)).restrictScalars ℝ
    have hc_smul : ∀ (f g : IntervalL2 n T),
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f g 1 →
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          ((c • f : IntervalL2 n T) : ℝ → Vec n)
          ((c • g : IntervalL2 n T) : ℝ → Vec n) 1 := by
      intro f g hfg
      have hcomp := hfg.clm_comp L
      have hLf : (fun x ↦ L (f x)) =ᵐ[volume.restrict (Ioo 0 T)]
          ((c • f : IntervalL2 n T) : ℝ → Vec n) := (Lp.coeFn_smul c f).symm
      have hLg : (fun x ↦ L (g x)) =ᵐ[volume.restrict (Ioo 0 T)]
          ((c • g : IntervalL2 n T) : ℝ → Vec n) := (Lp.coeFn_smul c g).symm
      exact (hcomp.congr_ae hLf).congr_ae_deriv hLg
    exact ⟨hc_smul J.ofLp.1 J.ofLp.2.ofLp.1 hJ1,
      hc_smul J.ofLp.2.ofLp.1 J.ofLp.2.ofLp.2 hJ2⟩

/-- Membership characterization for `IntervalH2Submodule n T`. -/
@[simp]
theorem mem_intervalH2Submodule_iff {n : ℕ} {T : ℝ} (J : H2AmbientJet n T) :
    J ∈ IntervalH2Submodule n T ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (J.ofLp.1 : ℝ → Vec n) (J.ofLp.2.ofLp.1 : ℝ → Vec n) 1 ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (J.ofLp.2.ofLp.1 : ℝ → Vec n) (J.ofLp.2.ofLp.2 : ℝ → Vec n) 1 := Iff.rfl

/-- The Hilbert Sobolev space $\mathcal{H}^2([0, T]; \mathbb{C}^n)$. -/
abbrev IntervalH2 (n : ℕ) (T : ℝ) := IntervalH2Submodule n T

theorem isClosed_intervalH2Submodule (n : ℕ) (T : ℝ) :
    IsClosed (IntervalH2Submodule n T : Set (H2AmbientJet n T)) := by
  let S : Set (TauCeti.WeakDerivStepJetLp volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
      (IntervalL2 n T) (Vec n)) :=
    (TauCeti.weakDerivStepSubmodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
      (ContinuousLinearMap.id ℝ (IntervalL2 n T))).toSubmodule
  have hS : IsClosed S :=
    (TauCeti.weakDerivStepSubmodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
      (ContinuousLinearMap.id ℝ (IntervalL2 n T))).isClosed
  let π1 : H2AmbientJet n T →L[ℝ] WithLp 2 (IntervalL2 n T × IntervalL2 n T) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((WithLp.fstL 2 ℝ _ _).prod
        ((WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)))
  let π2 : H2AmbientJet n T →L[ℝ] WithLp 2 (IntervalL2 n T × IntervalL2 n T) :=
    WithLp.sndL 2 ℝ _ _
  have heq : (IntervalH2Submodule n T : Set (H2AmbientJet n T)) =
      ((pairToWeakStepJet T).comp π1 ⁻¹' S) ∩ ((pairToWeakStepJet T).comp π2 ⁻¹' S) := by
    ext J
    simp only [SetLike.mem_coe, mem_intervalH2Submodule_iff, Set.mem_inter_iff, Set.mem_preimage,
      ContinuousLinearMap.comp_apply, S]
    have hπ1 : π1 J = WithLp.toLp 2 (J.ofLp.1, J.ofLp.2.ofLp.1) := rfl
    have hπ2 : π2 J = WithLp.toLp 2 (J.ofLp.2.ofLp.1, J.ofLp.2.ofLp.2) := rfl
    rw [hπ1, hπ2]
    exact and_congr (mem_pairToWeakStepJet_preimage_iff T _ _).symm
      (mem_pairToWeakStepJet_preimage_iff T _ _).symm
  rw [heq]
  exact (hS.preimage ((pairToWeakStepJet T).comp π1).continuous).inter
    (hS.preimage ((pairToWeakStepJet T).comp π2).continuous)

instance instCompleteSpaceIntervalH2 (n : ℕ) (T : ℝ) : CompleteSpace (IntervalH2 n T) :=
  (isClosed_intervalH2Submodule n T).completeSpace_coe

namespace IntervalH2

/-- Continuous linear projection from `IntervalH2 n T` to the value $L^2$ component. -/
def valL (n : ℕ) (T : ℝ) : IntervalH2 n T →L[ℂ] IntervalL2 n T :=
  (WithLp.fstL 2 ℂ (IntervalL2 n T) (WithLp 2 (IntervalL2 n T × IntervalL2 n T))).comp
    (IntervalH2Submodule n T).subtypeL

/-- Continuous linear projection from `IntervalH2 n T` to the first-derivative $L^2$ component. -/
def derivL (n : ℕ) (T : ℝ) : IntervalH2 n T →L[ℂ] IntervalL2 n T :=
  ((WithLp.fstL 2 ℂ (IntervalL2 n T) (IntervalL2 n T)).comp
    (WithLp.sndL 2 ℂ (IntervalL2 n T) (WithLp 2 (IntervalL2 n T × IntervalL2 n T)))).comp
    (IntervalH2Submodule n T).subtypeL

/-- Continuous linear projection from `IntervalH2 n T` to the second-derivative $L^2$ component. -/
def secondDerivL (n : ℕ) (T : ℝ) : IntervalH2 n T →L[ℂ] IntervalL2 n T :=
  ((WithLp.sndL 2 ℂ (IntervalL2 n T) (IntervalL2 n T)).comp
    (WithLp.sndL 2 ℂ (IntervalL2 n T) (WithLp 2 (IntervalL2 n T × IntervalL2 n T)))).comp
    (IntervalH2Submodule n T).subtypeL

theorem hasWeakLineDerivOn_first {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (valL n T u) (derivL n T u) 1 :=
  ((mem_intervalH2Submodule_iff u.1).mp u.2).1

theorem hasWeakLineDerivOn_second {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (derivL n T u) (secondDerivL n T u) 1 :=
  ((mem_intervalH2Submodule_iff u.1).mp u.2).2

@[ext]
theorem ext {n : ℕ} {T : ℝ} {u v : IntervalH2 n T} (h : valL n T u = valL n T v) : u = v := by
  have hu1 := hasWeakLineDerivOn_first u
  have hv1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (valL n T u) (derivL n T v) 1 := by simpa only [← h] using hasWeakLineDerivOn_first v
  have hderiv : derivL n T u = derivL n T v := Lp.ext (hu1.ae_eq hv1)
  have hu2 := hasWeakLineDerivOn_second u
  have hv2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (derivL n T u) (secondDerivL n T v) 1 := by
    simpa only [← hderiv] using hasWeakLineDerivOn_second v
  have hsecond : secondDerivL n T u = secondDerivL n T v := Lp.ext (hu2.ae_eq hv2)
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  refine Prod.ext h (WithLp.ofLp_injective 2 (Prod.ext hderiv hsecond))

/-- Constructor for `IntervalH2 n T` from $L^2$ value, first derivative, and second derivative. -/
def mk {n : ℕ} {T : ℝ} (u u' u'' : IntervalL2 n T)
    (h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1) :
    IntervalH2 n T :=
  ⟨WithLp.toLp 2 (u, WithLp.toLp 2 (u', u'')), (mem_intervalH2Submodule_iff _).mpr ⟨h1, h2⟩⟩

@[simp]
theorem valL_mk {n : ℕ} {T : ℝ} (u u' u'' : IntervalL2 n T)
    (h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1) :
    valL n T (mk u u' u'' h1 h2) = u := rfl

@[simp]
theorem derivL_mk {n : ℕ} {T : ℝ} (u u' u'' : IntervalL2 n T)
    (h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1) :
    derivL n T (mk u u' u'' h1 h2) = u' := rfl

@[simp]
theorem secondDerivL_mk {n : ℕ} {T : ℝ} (u u' u'' : IntervalL2 n T)
    (h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1) :
    secondDerivL n T (mk u u' u'' h1 h2) = u'' := rfl

theorem norm_sq_eq {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    ‖u‖ ^ 2 = ‖valL n T u‖ ^ 2 + ‖derivL n T u‖ ^ 2 + ‖secondDerivL n T u‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = ‖valL n T u‖ ^ 2 + ‖WithLp.snd u.1‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    exact WithLp.prod_norm_sq_eq_of_L2 u.1
  have h2 : ‖WithLp.snd u.1‖ ^ 2 = ‖derivL n T u‖ ^ 2 + ‖secondDerivL n T u‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.snd u.1)
  linarith

end IntervalH2

end Papers.arxiv_2503_09397
