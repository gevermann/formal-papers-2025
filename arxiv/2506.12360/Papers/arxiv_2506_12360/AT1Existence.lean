module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import TauCeti.Analysis.Sobolev.W1p.Basic
import PaperLib.Analysis.Variational.WeakStarCompactness
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Classical `AT1` Regularized Fracture Energy, Direct-Method Existence, and Sobolev Subspaces

This module formalizes under standard Lean axioms the classical two-field Ambrosio–Tortorelli
(`AT1`) regularized fracture energy functional, direct-method existence of global minimizers under
inhomogeneous Dirichlet boundary conditions and damage irreversibility, and the continuous Sobolev
trial and test subspaces on planar domains $\Omega \subseteq \mathbb{R}^2$:

1. **Regularized stiffness degradation and two-field `AT1` energy**: `degradationWeight`,
   `at1RegEnergy`, and the pointwise a.e. damage-irreversibility constraint set
   `irreversiblePhaseSet` (including non-emptiness, transitivity, convexity, and norm-closedness).
2. **Direct-method existence of global minimizers**: `exists_minimizer_at1RegEnergy` via weak
   Hilbert compactness, local Rellich–Kondrachov $L^2_{\mathrm{loc}}$ diagonal extraction, and
   weighted lower semicontinuity, together with specializations to $W^{1,2}_0(\Omega)$
   (`exists_minimizer_at1RegEnergy_w1p0`), mixed Dirichlet boundaries $\Gamma_D \subseteq
   \partial\Omega$ (`exists_minimizer_at1RegEnergy_mixedDirichlet`), and the intact zero-energy
   ground state (`at1RegEnergy_zero_const_one`).
3. **Continuous Sobolev subspaces and crack sublevel zone**: `contDirichletSubspace`
   ($\mathcal{V}_d$), `contInhomDirichletSet` ($\mathcal{V}_f$), `crackSublevelSet` ($CR(t_j)$),
   and the norm-closed crack-vanishing subspace `contCrackSubspace` ($\mathcal{V}_c$).

## Main declarations

* `Papers.«arxiv-2506.12360».degradationWeight`, `Papers.«arxiv-2506.12360».at1RegEnergy`,
  `Papers.«arxiv-2506.12360».irreversiblePhaseSet`.
* `Papers.«arxiv-2506.12360».exists_minimizer_at1RegEnergy`,
  `Papers.«arxiv-2506.12360».exists_minimizer_at1RegEnergy_w1p0`,
  `Papers.«arxiv-2506.12360».exists_minimizer_at1RegEnergy_mixedDirichlet`,
  `Papers.«arxiv-2506.12360».at1RegEnergy_zero_const_one`.
* `Papers.«arxiv-2506.12360».contDirichletSubspace`,
  `Papers.«arxiv-2506.12360».contInhomDirichletSet`,
  `Papers.«arxiv-2506.12360».crackSublevelSet`,
  `Papers.«arxiv-2506.12360».contCrackSubspace`.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`):
* Subsection 2.2, lines 295–319 (`\label{reg:energy}`, `\label{min:ene:formulation}`):
  `degradationWeight`, `at1RegEnergy`, `irreversiblePhaseSet`, `exists_minimizer_at1RegEnergy`,
  `exists_minimizer_at1RegEnergy_w1p0`, `exists_minimizer_at1RegEnergy_mixedDirichlet`,
  `at1RegEnergy_zero_const_one`.
* Subsection 2.2, lines 331–344 (`\label{eq:Vd_def_rephrased}`, `\label{eq:Vc_def_rephrased}`,
  `\label{eq:Vf_def_rephrased}`, `\label{eq:CR_def_rephrased}`):
  `contDirichletSubspace`, `contCrackSubspace`, `contInhomDirichletSet`, `crackSublevelSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-- Regularized quadratic material stiffness degradation weight $(1 - \eta) s^2 + \eta$. -/
def degradationWeight (η s : ℝ) : ℝ :=
  (1 - η) * s ^ 2 + η

/-- Definitional unfolding of `degradationWeight`. -/
theorem degradationWeight_def (η s : ℝ) :
    degradationWeight η s = (1 - η) * s ^ 2 + η := by
  rfl

@[simp, grind =]
theorem degradationWeight_zero (η : ℝ) :
    degradationWeight η 0 = η := by
  simp [degradationWeight]

@[simp, grind =]
theorem degradationWeight_one (η : ℝ) :
    degradationWeight η 1 = 1 := by
  simp [degradationWeight]

/-- For $\eta \le 1$, the regularized stiffness weight is bounded below by the residual parameter
$\eta$. -/
theorem le_degradationWeight {η : ℝ} (hη : η ≤ 1) (s : ℝ) :
    η ≤ degradationWeight η s := by
  rw [degradationWeight_def]
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη
  have h2 : 0 ≤ (1 - η) * s ^ 2 := mul_nonneg h1 (sq_nonneg s)
  linarith

/-- For $\eta \le 1$ and $|s| \le 1$, the regularized stiffness weight satisfies
`degradationWeight η s ≤ 1`. -/
theorem degradationWeight_le_one {η s : ℝ} (hη1 : η ≤ 1) (hs : |s| ≤ 1) :
    degradationWeight η s ≤ 1 := by
  rw [degradationWeight_def]
  have hsq : s ^ 2 ≤ 1 := by
    have h1 : |s| ≤ |1| := by simpa using hs
    simpa using sq_le_sq.mpr h1
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have hmul : (1 - η) * s ^ 2 ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left hsq h1
  linarith

/-- Exact Fréchet/scalar derivative of `s ↦ degradationWeight η s`. -/
theorem hasDerivAt_degradationWeight (η s : ℝ) :
    HasDerivAt (degradationWeight η) (2 * (1 - η) * s) s := by
  unfold degradationWeight
  have h : HasDerivAt (fun t : ℝ ↦ (1 - η) * t ^ 2 + η) ((1 - η) * (2 * s ^ (2 - 1)) + 0) s :=
    ((hasDerivAt_pow 2 s).const_mul (1 - η)).add (hasDerivAt_const s η)
  convert h using 1
  ring

/-- Continuity of `s ↦ degradationWeight η s`. -/
theorem continuous_degradationWeight (η : ℝ) :
    Continuous (degradationWeight η) := by
  unfold degradationWeight
  fun_prop

/-! ### Classical 2-Field AT1 Regularized Energy and Irreversibility Constraint -/

/-- Classical two-field `AT1` Ambrosio–Tortorelli regularized fracture energy on a two-dimensional
open domain $\Omega \subseteq \mathbb{R}^2$:
$$E_\xi(u, v) = \int_\Omega ((1 - \eta) v^2 + \eta) \|\nabla u\|^2 \, dx
  + \frac{G_c}{c_v} \int_\Omega \left(\frac{1 - v}{\xi} + \xi \|\nabla v\|^2\right) dx.$$ -/
def at1RegEnergy (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv η ξ : ℝ)
    (u v : TauCeti.W1p volume Ω 2) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value v x) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) +
    (Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ((1 - TauCeti.W1p.value v x) / ξ + ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume

/-- Definitional unfolding of `at1RegEnergy`. -/
theorem at1RegEnergy_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv η ξ : ℝ)
    (u v : TauCeti.W1p volume Ω 2) :
    at1RegEnergy Ω Gc cv η ξ u v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          degradationWeight η (TauCeti.W1p.value v x) *
            ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) +
        (Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ((1 - TauCeti.W1p.value v x) / ξ + ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume := by
  rfl

/-- Pointwise a.e. irreversible phase-field constraint set
$\{v \in W^{1,2}(\Omega) : 0 \le v(x) \le v_{\mathrm{prev}}(x) \text{ a.e. on } \Omega\}$. -/
def irreversiblePhaseSet (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev : TauCeti.W1p volume Ω 2) : Set (TauCeti.W1p volume Ω 2) :=
  {v | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ TauCeti.W1p.value vPrev x}

/-- Definitional unfolding of `irreversiblePhaseSet`. -/
theorem irreversiblePhaseSet_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev : TauCeti.W1p volume Ω 2) :
    irreversiblePhaseSet Ω vPrev =
      {v | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ TauCeti.W1p.value vPrev x} := by
  rfl

@[simp, grind =]
theorem mem_irreversiblePhaseSet_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev v : TauCeti.W1p volume Ω 2) :
    v ∈ irreversiblePhaseSet Ω vPrev ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ TauCeti.W1p.value vPrev x := by
  rfl

/-- Whenever $0 \le v_{\mathrm{prev}}$ a.e. on $\Omega$, the fully damaged state $0$ belongs to
`irreversiblePhaseSet Ω vPrev`. -/
theorem zero_mem_irreversiblePhaseSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {vPrev : TauCeti.W1p volume Ω 2}
    (hv0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vPrev x) :
    0 ∈ irreversiblePhaseSet Ω vPrev := by
  rw [mem_irreversiblePhaseSet_iff]
  have hz : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [hv0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx h0
  rw [hz, h0, Pi.zero_apply]
  exact ⟨le_rfl, hx⟩

/-- Whenever $0 \le v_{\mathrm{prev}}$ a.e. on $\Omega$, $v_{\mathrm{prev}}$ itself belongs to
`irreversiblePhaseSet Ω vPrev`. -/
theorem self_mem_irreversiblePhaseSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {vPrev : TauCeti.W1p volume Ω 2}
    (hv0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vPrev x) :
    vPrev ∈ irreversiblePhaseSet Ω vPrev := by
  rw [mem_irreversiblePhaseSet_iff]
  filter_upwards [hv0] with x hx
  exact ⟨hx, le_rfl⟩

/-- Multi-step transitivity of damage irreversibility across load steps: if
$v_2 \in \mathrm{irreversiblePhaseSet}\ \Omega\ v_1$ and
$v_1 \in \mathrm{irreversiblePhaseSet}\ \Omega\ v_0$, then
$v_2 \in \mathrm{irreversiblePhaseSet}\ \Omega\ v_0$. -/
theorem mem_irreversiblePhaseSet_trans {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {v₀ v₁ v₂ : TauCeti.W1p volume Ω 2}
    (h21 : v₂ ∈ irreversiblePhaseSet Ω v₁) (h10 : v₁ ∈ irreversiblePhaseSet Ω v₀) :
    v₂ ∈ irreversiblePhaseSet Ω v₀ := by
  rw [mem_irreversiblePhaseSet_iff] at h21 h10 ⊢
  filter_upwards [h21, h10] with x hx21 hx10
  exact ⟨hx21.1, hx21.2.trans hx10.2⟩

/-- Convexity of the pointwise a.e. irreversible phase constraint set `irreversiblePhaseSet`. -/
theorem convex_irreversiblePhaseSet (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev : TauCeti.W1p volume Ω 2) :
    Convex ℝ (irreversiblePhaseSet Ω vPrev) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_irreversiblePhaseSet_iff] at hv₁ hv₂ ⊢
  filter_upwards [hv₁, hv₂, TauCeti.W1p.value_add_ae (a • v₁) (b • v₂),
    TauCeti.W1p.value_smul_ae a v₁, TauCeti.W1p.value_smul_ae b v₂] with x h1 h2 hadd hsm1 hsm2
  rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1)
  · calc
      a * TauCeti.W1p.value v₁ x + b * TauCeti.W1p.value v₂ x
        ≤ a * TauCeti.W1p.value vPrev x + b * TauCeti.W1p.value vPrev x :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
      _ = (a + b) * TauCeti.W1p.value vPrev x := by ring
      _ = TauCeti.W1p.value vPrev x := by rw [hab, one_mul]

/-- Norm-closedness of `irreversiblePhaseSet Ω vPrev` in `TauCeti.W1p volume Ω 2`. -/
theorem isClosed_irreversiblePhaseSet (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev : TauCeti.W1p volume Ω 2) :
    IsClosed (irreversiblePhaseSet Ω vPrev) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro seq v hmem hconv
  have hval : Tendsto (fun n ↦ TauCeti.W1p.value (seq n)) atTop (𝓝 (TauCeti.W1p.value v)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto v).comp hconv
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ n, 0 ≤ TauCeti.W1p.value (seq (φ n)) x ∧
        TauCeti.W1p.value (seq (φ n)) x ≤ TauCeti.W1p.value vPrev x :=
    ae_all_iff.mpr fun n ↦ hmem (φ n)
  rw [mem_irreversiblePhaseSet_iff]
  filter_upwards [hae, hall] with x hx hxn
  exact ⟨ge_of_tendsto' hx fun n ↦ (hxn n).1, le_of_tendsto' hx fun n ↦ (hxn n).2⟩

/-! ### Direct-Method Existence of Minimizers for `at1RegEnergy` -/

section DirectMethodHelpers

private theorem exists_ae_subseq_of_weak_tendsto_w1p
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {v : ℕ → TauCeti.W1p volume Ω 2} {vStar : TauCeti.W1p volume Ω 2}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (v k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) vStar))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Tendsto (fun k ↦ TauCeti.W1p.value (v (φ k)) x)
          atTop (𝓝 (TauCeti.W1p.value vStar x)) := by
  have : LocallyCompactSpace (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Ω.isOpen.locallyCompactSpace
  obtain ⟨L, hLc, hLΩ, hLmono, hLsup⟩ :=
    Ω.isOpen.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  have hUnion : (⋃ m : ℕ, L m) = (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Subset.antisymm (iUnion_subset hLΩ)
    intro x hx
    obtain ⟨m, hm⟩ := hLsup {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    exact mem_iUnion.mpr ⟨m, hm (mem_singleton x)⟩
  have hL_tend : ∀ m : ℕ,
      Tendsto (fun k ↦ eLpNorm
        ((TauCeti.W1p.value (v k) : EuclideanSpace ℝ (Fin 2) → ℝ) -
          (TauCeti.W1p.value vStar : EuclideanSpace ℝ (Fin 2) → ℝ))
        2 (volume.restrict (L m))) atTop (𝓝 0) := by
    intro m
    obtain ⟨r, hr, hth⟩ := (hLc m).exists_cthickening_subset_open Ω.isOpen (hLΩ m)
    let V : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨thickening (r / 2) (L m), isOpen_thickening⟩
    have hV_cl : closure (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (closure_thickening_subset_cthickening (r / 2) (L m)).trans
        ((cthickening_mono (by linarith) (L m)).trans hth)
    have hV_cpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((hLc m).isBounded.cthickening.isCompact_closure).of_isClosed_subset isClosed_closure
        ((closure_thickening_subset_cthickening (r / 2) (L m)).trans subset_closure)
    have hVΩ : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hV_cl)
    let T : TauCeti.W1p volume Ω 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (TauCeti.W1p.valueL (mu := volume) (Omega := V) (p := 2)).comp
        (TauCeti.W1p.restrictL (mu := volume) (p := 2) hVΩ)
    have hT_cpt : IsCompactOperator T :=
      TauCeti.W1p.isCompactOperator_valueL_restrictL hV_cpt hV_cl
    have hT_tend : Tendsto (fun k ↦ T (v k)) atTop (𝓝 (T vStar)) :=
      ContinuousLinearMap.isDunfordPettis_def.mp hT_cpt.isDunfordPettis hw
    have hT_eLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k ↦ T (v k)) (T vStar)).mp hT_tend
    have hLV : L m ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
      self_subset_thickening (half_pos hr) (L m)
    have hT_ae (w : TauCeti.W1p volume Ω 2) :
        (T w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (V : Set (EuclideanSpace ℝ (Fin 2)))] TauCeti.W1p.value w := by
      have h0 : T w = TauCeti.W1p.value (TauCeti.W1p.restrictL hVΩ w) := by
        simp only [T, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
      rw [h0]
      exact TauCeti.W1p.value_restrictL_ae hVΩ w
    have hV_eLp : Tendsto (fun k ↦ eLpNorm
        ((TauCeti.W1p.value (v k) : EuclideanSpace ℝ (Fin 2) → ℝ) -
          (TauCeti.W1p.value vStar : EuclideanSpace ℝ (Fin 2) → ℝ))
        2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin 2))))) atTop (𝓝 0) := by
      refine hT_eLp.congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [hT_ae (v k), hT_ae vStar] with x hx1 hx2
      simp [hx1, hx2]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV_eLp
      (fun _ ↦ zero_le) fun k ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hLV le_rfl)
  have hstep : ∀ (k n : ℕ), ∃ m > n,
      eLpNorm ((TauCeti.W1p.value (v m) : EuclideanSpace ℝ (Fin 2) → ℝ) -
        (TauCeti.W1p.value vStar : EuclideanSpace ℝ (Fin 2) → ℝ))
        2 (volume.restrict (L k)) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := fun k n ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hL_tend k).eventually (Iio_mem_nhds hpos))
    exact ⟨max (n + 1) N, by omega, hN _ (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (k + 1) prev).choose
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (φ k)).choose_spec.1
  have hφ_bound (k : ℕ) :
      eLpNorm ((TauCeti.W1p.value (v (φ k)) : EuclideanSpace ℝ (Fin 2) → ℝ) -
        (TauCeti.W1p.value vStar : EuclideanSpace ℝ (Fin 2) → ℝ))
        2 (volume.restrict (L k)) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ k => exact (hstep (k + 1) (φ k)).choose_spec.2
  have hae_L (m : ℕ) : ∀ᵐ x ∂volume.restrict (L m),
      Tendsto (fun k ↦ TauCeti.W1p.value (v (φ k)) x)
        atTop (𝓝 (TauCeti.W1p.value vStar x)) := by
    let g_k : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun k x ↦
      ‖TauCeti.W1p.value (v (φ (k + m))) x - TauCeti.W1p.value vStar x‖ₑ ^ (2 : ℝ)
    have haesm_diff (k : ℕ) : AEStronglyMeasurable
        ((TauCeti.W1p.value (v (φ (k + m))) : EuclideanSpace ℝ (Fin 2) → ℝ) -
          (TauCeti.W1p.value vStar : EuclideanSpace ℝ (Fin 2) → ℝ))
        (volume.restrict (L m)) :=
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value (v (φ (k + m))))).sub
        (Lp.aestronglyMeasurable (TauCeti.W1p.value vStar))).mono_measure
        (Measure.restrict_mono (hLΩ m) le_rfl)
    have hg_meas (k : ℕ) : AEMeasurable (g_k k) (volume.restrict (L m)) :=
      (haesm_diff k).eNorm.pow_const (2 : ℝ)
    have hlint_lt : ∫⁻ x, (∑' k : ℕ, g_k k x) ∂volume.restrict (L m) < ⊤ := by
      rw [lintegral_tsum hg_meas]
      have hterm (k : ℕ) :
          ∫⁻ x, g_k k x ∂volume.restrict (L m) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
        have hsub : L m ⊆ L (k + m) := hLmono (Nat.le_add_left m k)
        have hle1 : eLpNorm
            ((TauCeti.W1p.value (v (φ (k + m))) : EuclideanSpace ℝ (Fin 2) → ℝ) -
              (TauCeti.W1p.value vStar : EuclideanSpace ℝ (Fin 2) → ℝ))
            2 (volume.restrict (L m)) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m)) :=
          (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hφ_bound (k + m)).le
        have hpow := ENNReal.rpow_le_rpow hle1 (by norm_num : (0 : ℝ) ≤ 2)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) (haesm_diff k),
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
        have hr1 : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m)) ^ (2 : ℝ) ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((2 : ℝ)⁻¹ ^ (k + m)) ^ (2 : ℝ)
              ≤ (2 : ℝ)⁻¹ ^ (k + m) := Real.rpow_le_self_of_le_one (by positivity)
                (pow_le_one₀ (by positivity) (by norm_num)) (by norm_num)
            _ ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one (by positivity) (by norm_num)
                (Nat.le_add_right k m)
        exact hpow.trans hr1
      calc (∑' k : ℕ, ∫⁻ x, g_k k x ∂volume.restrict (L m))
          ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := tsum_le_tsum hterm
        _ < ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by positivity) (by norm_num))]
            exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) hlint_lt.ne] with x hx
    have h0 : Tendsto (fun k ↦ g_k k x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have h0' : Tendsto (fun k ↦ (g_k k x) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp h0
      simpa only [Function.comp_def,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hcont
    have hdist : Tendsto (fun k ↦
        ‖TauCeti.W1p.value (v (φ (k + m))) x - TauCeti.W1p.value vStar x‖ₑ) atTop (𝓝 0) := by
      refine h0'.congr fun k ↦ ?_
      dsimp only [g_k]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hshift : Tendsto (fun k ↦ TauCeti.W1p.value (v (φ (k + m))) x)
        atTop (𝓝 (TauCeti.W1p.value vStar x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdist
      simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using htoReal
    exact (tendsto_add_atTop_iff_nat m).mp hshift
  refine ⟨φ, hφ_strict, ?_⟩
  have h_ae : ∀ᵐ x ∂volume.restrict (⋃ m : ℕ, L m),
      Tendsto (fun k ↦ TauCeti.W1p.value (v (φ k)) x)
        atTop (𝓝 (TauCeti.W1p.value vStar x)) :=
    (ae_restrict_iUnion_iff _ _).mpr hae_L
  rwa [hUnion] at h_ae

private theorem norm_sq_weak_liminf_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℕ → E} {gStar : E}
    (hw : ∀ ψ : E, Tendsto (fun k ↦ ⟪g k, ψ⟫_ℝ) atTop (𝓝 ⟪gStar, ψ⟫_ℝ))
    {L : ℝ} (hL : Tendsto (fun k ↦ ‖g k‖ ^ 2) atTop (𝓝 L)) :
    ‖gStar‖ ^ 2 ≤ L := by
  have hnonneg : ∀ k, 0 ≤ ‖g k - gStar‖ ^ 2 := fun k ↦ sq_nonneg _
  have hexp : ∀ k, ‖g k - gStar‖ ^ 2 = ‖g k‖ ^ 2 - 2 * ⟪g k, gStar⟫_ℝ + ‖gStar‖ ^ 2 :=
    fun k ↦ norm_sub_sq_real (g k) gStar
  have htend : Tendsto (fun k ↦ ‖g k - gStar‖ ^ 2) atTop
      (𝓝 (L - 2 * ⟪gStar, gStar⟫_ℝ + ‖gStar‖ ^ 2)) := by
    simp_rw [hexp]
    exact (hL.sub ((hw gStar).const_mul 2)).add tendsto_const_nhds
  have hge := ge_of_tendsto' htend hnonneg
  rw [real_inner_self_eq_norm_sq] at hge
  linarith

private theorem memLp_weighted_l2 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {a : α → ℝ} (f : Lp E 2 μ)
    (ha_meas : AEStronglyMeasurable a μ) {C : ℝ}
    (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) :
    MemLp (fun x ↦ a x • f x) 2 μ := by
  refine MemLp.of_le_mul (Lp.memLp f) (ha_meas.smul (Lp.aestronglyMeasurable f)) (c := C) ?_
  filter_upwards [ha_bdd] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

private theorem tendsto_inner_weighted_l2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {a : ℕ → α → ℝ} {aStar : α → ℝ}
    (ha_meas : ∀ k, AEStronglyMeasurable (a k) μ)
    (haStar_meas : AEStronglyMeasurable aStar μ)
    (ha_bdd : ∀ k, ∀ᵐ x ∂μ, |a k x| ≤ 1)
    (haStar_bdd : ∀ᵐ x ∂μ, |aStar x| ≤ 1)
    (ha_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ a k x) atTop (𝓝 (aStar x)))
    {g : ℕ → Lp E 2 μ} {gStar : Lp E 2 μ}
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖g k‖ ≤ M)
    (hg_weak : ∀ ψ : Lp E 2 μ, Tendsto (fun k ↦ ⟪g k, ψ⟫_ℝ) atTop (𝓝 ⟪gStar, ψ⟫_ℝ))
    (ψ : Lp E 2 μ) :
    Tendsto
      (fun k ↦ ⟪(memLp_weighted_l2 (g k) (ha_meas k) (ha_bdd k)).toLp
        (fun x ↦ a k x • g k x), ψ⟫_ℝ)
      atTop
      (𝓝 ⟪(memLp_weighted_l2 gStar haStar_meas haStar_bdd).toLp
        (fun x ↦ aStar x • gStar x), ψ⟫_ℝ) := by
  obtain ⟨M, _, hM⟩ := hg_bdd
  have hmem_aStar_psi : MemLp (fun x ↦ aStar x • ψ x) 2 μ :=
    memLp_weighted_l2 ψ haStar_meas haStar_bdd
  let ψStar : Lp E 2 μ := hmem_aStar_psi.toLp _
  have hdiff_bdd (k : ℕ) : ∀ᵐ x ∂μ, |a k x - aStar x| ≤ 2 := by
    filter_upwards [ha_bdd k, haStar_bdd] with x hx1 hx2
    exact (abs_sub (a k x) (aStar x)).trans (by linarith)
  have hmem_diff_psi (k : ℕ) : MemLp (fun x ↦ (a k x - aStar x) • ψ x) 2 μ :=
    memLp_weighted_l2 ψ ((ha_meas k).sub haStar_meas) (hdiff_bdd k)
  let δψ : ℕ → Lp E 2 μ := fun k ↦ (hmem_diff_psi k).toLp _
  have hδ_norm_sq : Tendsto (fun k ↦ ‖δψ k‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ k, ‖δψ k‖ ^ 2 = ∫ x, |a k x - aStar x| ^ 2 * ‖ψ x‖ ^ 2 ∂μ := by
      intro k
      rw [MemLp.norm_toLp_sq]
      refine integral_congr_ae ?_
      filter_upwards [] with x
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
    simp_rw [heq]
    have hdom : Integrable (fun x ↦ (4 : ℝ) * ‖ψ x‖ ^ 2) μ :=
      ((Lp.memLp ψ).norm.integrable_sq).const_mul 4
    have htend := tendsto_integral_of_dominated_convergence (fun x ↦ (4 : ℝ) * ‖ψ x‖ ^ 2)
      (fun k ↦ (((ha_meas k).sub haStar_meas).norm.pow 2).mul
        ((Lp.aestronglyMeasurable ψ).norm.pow 2))
      hdom
      (fun k ↦ by
        filter_upwards [hdiff_bdd k] with x hx
        change ‖(|a k x - aStar x|) ^ 2 * ‖ψ x‖ ^ 2‖ ≤ 4 * ‖ψ x‖ ^ 2
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hsq : |a k x - aStar x| ^ 2 ≤ 4 := by
          calc |a k x - aStar x| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
      (by
        filter_upwards [ha_ae] with x hx
        change Tendsto (fun k ↦ |a k x - aStar x| ^ 2 * ‖ψ x‖ ^ 2) atTop (𝓝 0)
        have h1 : Tendsto (fun k ↦ |a k x - aStar x| ^ 2 * ‖ψ x‖ ^ 2) atTop
            (𝓝 (|aStar x - aStar x| ^ 2 * ‖ψ x‖ ^ 2)) :=
          (((continuous_abs.tendsto _).comp (hx.sub_const _)).pow 2).mul_const _
        simpa using h1)
    simpa using htend
  have hδ_norm : Tendsto (fun k ↦ ‖δψ k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hδ_norm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hstrong_term : Tendsto (fun k ↦ ⟪g k, δψ k⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hδ_norm.const_mul M)
    rw [sub_zero, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
  have hsplit : ∀ k,
      ⟪(memLp_weighted_l2 (g k) (ha_meas k) (ha_bdd k)).toLp
        (fun x ↦ a k x • g k x), ψ⟫_ℝ = ⟪g k, δψ k⟫_ℝ + ⟪g k, ψStar⟫_ℝ := by
    intro k
    rw [← inner_add_right, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_weighted_l2 (g k) (ha_meas k) (ha_bdd k)).coeFn_toLp,
      Lp.coeFn_add (δψ k) ψStar, (hmem_diff_psi k).coeFn_toLp,
      hmem_aStar_psi.coeFn_toLp] with x hgk hadd hδ haS
    rw [hgk, hadd, Pi.add_apply, hδ, haS, ← add_smul, sub_add_cancel, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
  have hgStar_psi :
      ⟪(memLp_weighted_l2 gStar haStar_meas haStar_bdd).toLp
          (fun x ↦ aStar x • gStar x), ψ⟫_ℝ = ⟪gStar, ψStar⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_weighted_l2 gStar haStar_meas haStar_bdd).coeFn_toLp,
      hmem_aStar_psi.coeFn_toLp] with x hgS haS
    rw [hgS, haS, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hgStar_psi]
  simpa [hsplit] using hstrong_term.add (hg_weak ψStar)

private theorem tendsto_inner_gradient_of_weak_w1p
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ℕ → TauCeti.W1p volume Ω 2} {uStar : TauCeti.W1p volume Ω 2}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) uStar)))
    (ψ : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    Tendsto (fun k ↦ ⟪TauCeti.W1p.gradient (u k), ψ⟫_ℝ)
      atTop (𝓝 ⟪TauCeti.W1p.gradient uStar, ψ⟫_ℝ) := by
  let f : StrongDual ℝ (TauCeti.W1p volume Ω 2) :=
    (innerSL ℝ ψ).comp TauCeti.W1p.gradientL
  have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) f
  have h_app (w : TauCeti.W1p volume Ω 2) : f w = ⟪TauCeti.W1p.gradient w, ψ⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, innerSL_apply_apply,
      real_inner_comm]
  simpa only [h_app] using hf

private theorem weighted_grad_sq_liminf_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {u v : ℕ → TauCeti.W1p volume Ω 2} {uStar vStar : TauCeti.W1p volume Ω 2}
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖TauCeti.W1p.gradient (u k)‖ ≤ M)
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) uStar)))
    (hv_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value (v k) x ∧ TauCeti.W1p.value (v k) x ≤ 1)
    (hvStar_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vStar x ∧ TauCeti.W1p.value vStar x ≤ 1)
    (hv_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun k ↦ TauCeti.W1p.value (v k) x) atTop (𝓝 (TauCeti.W1p.value vStar x)))
    {L : ℝ} (hL : Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value (v k) x) *
        ‖TauCeti.W1p.gradient (u k) x‖ ^ 2 ∂volume) atTop (𝓝 L)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value vStar x) *
        ‖TauCeti.W1p.gradient uStar x‖ ^ 2 ∂volume) ≤ L := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let a : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ Real.sqrt (degradationWeight η (TauCeti.W1p.value (v k) x))
  let aStar : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ Real.sqrt (degradationWeight η (TauCeti.W1p.value vStar x))
  have ha_bdd (k : ℕ) : ∀ᵐ x ∂μΩ, |a k x| ≤ 1 := by
    filter_upwards [hv_bdd k] with x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact degradationWeight_le_one hη1 (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have haStar_bdd : ∀ᵐ x ∂μΩ, |aStar x| ≤ 1 := by
    filter_upwards [hvStar_bdd] with x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact degradationWeight_le_one hη1 (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have ha_meas (k : ℕ) : AEStronglyMeasurable (a k) μΩ :=
    (Real.continuous_sqrt.comp (continuous_degradationWeight η)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (v k)))
  have haStar_meas : AEStronglyMeasurable aStar μΩ :=
    (Real.continuous_sqrt.comp (continuous_degradationWeight η)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value vStar))
  have ha_ae : ∀ᵐ x ∂μΩ, Tendsto (fun k ↦ a k x) atTop (𝓝 (aStar x)) := by
    filter_upwards [hv_ae] with x hx
    exact ((Real.continuous_sqrt.comp (continuous_degradationWeight η)).continuousAt.tendsto).comp
      hx
  let gk : ℕ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μΩ :=
    fun k ↦ (memLp_weighted_l2 (TauCeti.W1p.gradient (u k)) (ha_meas k) (ha_bdd k)).toLp _
  let gStar : Lp (EuclideanSpace ℝ (Fin 2)) 2 μΩ :=
    (memLp_weighted_l2 (TauCeti.W1p.gradient uStar) haStar_meas haStar_bdd).toLp _
  have hgk_norm (k : ℕ) : ‖gk k‖ ^ 2 = ∫ x in (Ω : Set _),
      degradationWeight η (TauCeti.W1p.value (v k) x) *
        ‖TauCeti.W1p.gradient (u k) x‖ ^ 2 ∂volume := by
    rw [MemLp.norm_toLp_sq]
    refine integral_congr_ae ?_
    filter_upwards [] with x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt ((le_degradationWeight hη1 _).trans' hη0.le)]
  have hgStar_norm : ‖gStar‖ ^ 2 = ∫ x in (Ω : Set _),
      degradationWeight η (TauCeti.W1p.value vStar x) *
        ‖TauCeti.W1p.gradient uStar x‖ ^ 2 ∂volume := by
    rw [MemLp.norm_toLp_sq]
    refine integral_congr_ae ?_
    filter_upwards [] with x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt ((le_degradationWeight hη1 _).trans' hη0.le)]
  rw [← hgStar_norm]
  exact norm_sq_weak_liminf_le (g := gk) (gStar := gStar)
    (tendsto_inner_weighted_l2 ha_meas haStar_meas ha_bdd haStar_bdd ha_ae hu_bdd
      (tendsto_inner_gradient_of_weak_w1p hu_weak))
    (by simp_rw [hgk_norm]; exact hL)

private theorem integrable_at1_elastic {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : ℝ} {u v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ 1) :
    Integrable (fun x ↦ degradationWeight η (TauCeti.W1p.value v x) *
      ‖TauCeti.W1p.gradient u x‖ ^ 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let C := |1 - η| + |η|
  refine (((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq).const_mul C).mono' ?_ ?_
  · exact ((continuous_degradationWeight η).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value v))).mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).norm.pow 2)
  · filter_upwards [hv] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖TauCeti.W1p.gradient u x‖)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [degradationWeight_def]
    have hsq : (TauCeti.W1p.value v x) ^ 2 ≤ 1 := by
      have h1 : |TauCeti.W1p.value v x| ≤ |1| := by simpa using hx
      simpa using sq_le_sq.mpr h1
    calc |(1 - η) * (TauCeti.W1p.value v x) ^ 2 + η|
        ≤ |(1 - η) * (TauCeti.W1p.value v x) ^ 2| + |η| := abs_add_le _ _
      _ = |1 - η| * (TauCeti.W1p.value v x) ^ 2 + |η| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (TauCeti.W1p.value v x))]
      _ ≤ |1 - η| * 1 + |η| :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) le_rfl
      _ = C := by simp [C]

private theorem completeSpace_w1p (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    CompleteSpace (TauCeti.W1p volume Ω 2) :=
  (TauCeti.w1pSubmodule volume Ω 2).isClosed.completeSpace_coe

private theorem exists_weak_subseq_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → H} (hu : IsBounded (range u)) :
    ∃ u₀ : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H u₀)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu
  obtain ⟨u₀, -, φ, hφ, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun k ↦ hC (u k) (mem_range_self k))
  exact ⟨u₀, φ, hφ, hlim⟩

private theorem mem_submodule_sub_of_weak_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {a : ℕ → E} {aStar b : E} (hab : ∀ k, a k - b ∈ S)
    (hwk : Tendsto (fun k ↦ toWeakSpace ℝ E (a k)) atTop (𝓝 (toWeakSpace ℝ E aStar))) :
    aStar - b ∈ S := by
  by_contra hnot
  obtain ⟨f, r, hfr, hfa⟩ := geometric_hahn_banach_closed_point S.convex hS hnot
  have hf_zero : ∀ w ∈ S, f w = 0 := by
    intro w hw
    by_contra hne
    let c : ℝ := (|r| + 1) / f w
    have hlt := hfr (c • w) (S.smul_mem c hw)
    rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith [le_abs_self r]
  have hf_tend : Tendsto (fun k ↦ f (a k)) atTop (𝓝 (f aStar)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hwk) f
  have hf_const : ∀ k, f (a k) = f b := fun k ↦
    sub_eq_zero.mp ((f.map_sub (a k) b).symm.trans (hf_zero _ (hab k)))
  have hfa_eq : f aStar = f b := tendsto_nhds_unique hf_tend (by simp [hf_const])
  have hdiff_zero : f (aStar - b) = 0 := by rw [f.map_sub, hfa_eq, sub_self]
  have hr_pos : 0 < r := by simpa only [f.map_zero] using hfr 0 S.zero_mem
  linarith

private theorem mem_irreversiblePhaseSet_of_ae_tendsto
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {vPrev : TauCeti.W1p volume Ω 2} {w : ℕ → TauCeti.W1p volume Ω 2}
    {wStar : TauCeti.W1p volume Ω 2}
    (hw : ∀ k, w k ∈ irreversiblePhaseSet Ω vPrev)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun k ↦ TauCeti.W1p.value (w k) x) atTop (𝓝 (TauCeti.W1p.value wStar x))) :
    wStar ∈ irreversiblePhaseSet Ω vPrev := by
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ k, 0 ≤ TauCeti.W1p.value (w k) x ∧
        TauCeti.W1p.value (w k) x ≤ TauCeti.W1p.value vPrev x :=
    ae_all_iff.mpr hw
  rw [mem_irreversiblePhaseSet_iff]
  filter_upwards [hae, hall] with x hx hxk
  exact ⟨ge_of_tendsto' hx fun k ↦ (hxk k).1, le_of_tendsto' hx fun k ↦ (hxk k).2⟩

private theorem at1_surface_split {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (ξ : ℝ) (v : TauCeti.W1p volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ((1 - TauCeti.W1p.value v x) / ξ + ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) =
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (1 - TauCeti.W1p.value v x) / ξ ∂volume) + ξ * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hv_int : Integrable (TauCeti.W1p.value v) μΩ :=
    (Lp.memLp (TauCeti.W1p.value v)).integrable (by norm_num)
  have hint1 : Integrable (fun x ↦ (1 - TauCeti.W1p.value v x) / ξ) μΩ :=
    ((integrable_const (1 : ℝ)).sub hv_int).div_const ξ
  have hint2 : Integrable (fun x ↦ ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) μΩ :=
    ((Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq).const_mul ξ
  rw [integral_add hint1 hint2, integral_const_mul,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

private theorem at1_elastic_lower {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : ℝ} (hη1 : η ≤ 1) (u v : TauCeti.W1p volume Ω 2)
    (hv_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ 1) :
    η * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        degradationWeight η (TauCeti.W1p.value v x) *
          ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
  refine integral_mono_ae (((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq).const_mul η)
    (integrable_at1_elastic hv_abs) ?_
  filter_upwards [] with x
  exact mul_le_mul_of_nonneg_right (le_degradationWeight hη1 _) (sq_nonneg _)

private theorem at1_coercivity_bounds
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    {Gc cv η ξ M : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    {Vd : Submodule ℝ (TauCeti.W1p volume Ω 2)} {Cp : ℝ} (hCp0 : 0 ≤ Cp)
    (hCp : ∀ w ∈ Vd, ‖w‖ ≤ Cp * ‖TauCeti.W1p.gradient w‖)
    {uD : TauCeti.W1p volume Ω 2} {uSeq vSeq : ℕ → TauCeti.W1p volume Ω 2}
    (hu_adm : ∀ k, uSeq k - uD ∈ Vd)
    (hv_unit : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value (vSeq k) x ∧ TauCeti.W1p.value (vSeq k) x ≤ 1)
    (hE_le : ∀ k, at1RegEnergy Ω Gc cv η ξ (uSeq k) (vSeq k) ≤ M) :
    (∀ k, ‖TauCeti.W1p.gradient (uSeq k)‖ ≤ Real.sqrt (M / η)) ∧
      IsBounded (range uSeq) ∧ IsBounded (range vSeq) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hv_abs (k : ℕ) : ∀ᵐ x ∂μΩ, |TauCeti.W1p.value (vSeq k) x| ≤ 1 := by
    filter_upwards [hv_unit k] with x hx
    rw [abs_of_nonneg hx.1]; exact hx.2
  have h1_nn (k : ℕ) : 0 ≤ ∫ x in (Ω : Set _), (1 - TauCeti.W1p.value (vSeq k) x) / ξ ∂volume :=
    integral_nonneg_of_ae ((hv_unit k).mono fun _ hx ↦ div_nonneg (sub_nonneg.mpr hx.2) hξ.le)
  have hgrad_u_bdd : ∀ k, ‖TauCeti.W1p.gradient (uSeq k)‖ ≤ Real.sqrt (M / η) := by
    intro k
    have hsurf_nn : 0 ≤ (Gc / cv) *
        ((∫ x in (Ω : Set _), (1 - TauCeti.W1p.value (vSeq k) x) / ξ ∂volume) +
          ξ * ‖TauCeti.W1p.gradient (vSeq k)‖ ^ 2) :=
      mul_nonneg (div_nonneg hGc.le hcv.le)
        (add_nonneg (h1_nn k) (mul_nonneg hξ.le (sq_nonneg _)))
    have hE := hE_le k
    rw [at1RegEnergy_def, at1_surface_split ξ (vSeq k)] at hE
    have helast_le : η * ‖TauCeti.W1p.gradient (uSeq k)‖ ^ 2 ≤ M := by
      linarith [at1_elastic_lower hη1 (uSeq k) (vSeq k) (hv_abs k)]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hη0).mpr helast_le)
  have huSeq_bdd : IsBounded (range uSeq) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨‖uD‖ + Cp * (Real.sqrt (M / η) + ‖TauCeti.W1p.gradient uD‖), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hw_norm : ‖uSeq k - uD‖ ≤ Cp * ‖TauCeti.W1p.gradient (uSeq k - uD)‖ :=
      hCp _ (hu_adm k)
    have hgrad_sub : ‖TauCeti.W1p.gradient (uSeq k - uD)‖ ≤
        Real.sqrt (M / η) + ‖TauCeti.W1p.gradient uD‖ := by
      rw [TauCeti.W1p.gradient_sub]
      exact (norm_sub_le _ _).trans (add_le_add_left (hgrad_u_bdd k) _)
    calc ‖uSeq k‖ = ‖uD + (uSeq k - uD)‖ := by abel_nf
      _ ≤ ‖uD‖ + ‖uSeq k - uD‖ := norm_add_le _ _
      _ ≤ ‖uD‖ + Cp * (Real.sqrt (M / η) + ‖TauCeti.W1p.gradient uD‖) :=
        add_le_add_right (hw_norm.trans (mul_le_mul_of_nonneg_left hgrad_sub hCp0)) _
  have hvSeq_bdd : IsBounded (range vSeq) := by
    have hGcv_pos : 0 < Gc / cv := div_pos hGc hcv
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (μΩ.real univ) + Real.sqrt (M / ((Gc / cv) * ξ)), ?_⟩
    rintro _ ⟨k, rfl⟩
    have helast_nn : 0 ≤ ∫ x in (Ω : Set _),
        degradationWeight η (TauCeti.W1p.value (vSeq k) x) *
          ‖TauCeti.W1p.gradient (uSeq k) x‖ ^ 2 ∂volume :=
      (mul_nonneg hη0.le (sq_nonneg _)).trans (at1_elastic_lower hη1 (uSeq k) (vSeq k) (hv_abs k))
    have hE := hE_le k
    rw [at1RegEnergy_def, at1_surface_split ξ (vSeq k)] at hE
    have hmul_nn : 0 ≤ (Gc / cv) *
        ∫ x in (Ω : Set _), (1 - TauCeti.W1p.value (vSeq k) x) / ξ ∂volume :=
      mul_nonneg hGcv_pos.le (h1_nn k)
    have hgrad_v : ‖TauCeti.W1p.gradient (vSeq k)‖ ≤ Real.sqrt (M / ((Gc / cv) * ξ)) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' (mul_pos hGcv_pos hξ)).mpr (by linarith))
    have hval_v_sq : ‖TauCeti.W1p.value (vSeq k)‖ ^ 2 ≤ μΩ.real univ := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      have hle1 : ∀ᵐ x ∂μΩ, (TauCeti.W1p.value (vSeq k) x) ^ 2 ≤ (1 : ℝ) := by
        filter_upwards [hv_abs k] with x hx
        have h1 : |TauCeti.W1p.value (vSeq k) x| ≤ |1| := by simpa using hx
        simpa using sq_le_sq.mpr h1
      calc (∫ x, (TauCeti.W1p.value (vSeq k) x) ^ 2 ∂μΩ)
          ≤ ∫ _, (1 : ℝ) ∂μΩ :=
            integral_mono_ae ((Lp.memLp (TauCeti.W1p.value (vSeq k))).integrable_sq)
              (integrable_const 1) hle1
        _ = μΩ.real univ := by simp
    exact (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans
      (add_le_add (Real.le_sqrt_of_sq_le hval_v_sq) hgrad_v)
  exact ⟨hgrad_u_bdd, huSeq_bdd, hvSeq_bdd⟩

private theorem at1_energy_liminf_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    {Gc cv η ξ m : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    {uSeq vSeq : ℕ → TauCeti.W1p volume Ω 2}
    {uStar vStar : TauCeti.W1p volume Ω 2}
    (hu_grad_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖TauCeti.W1p.gradient (uSeq k)‖ ≤ M)
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (uSeq k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) uStar)))
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (vSeq k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) vStar)))
    (hv_unit : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value (vSeq k) x ∧ TauCeti.W1p.value (vSeq k) x ≤ 1)
    (hvStar_unit : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vStar x ∧ TauCeti.W1p.value vStar x ≤ 1)
    (hv_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun k ↦ TauCeti.W1p.value (vSeq k) x) atTop (𝓝 (TauCeti.W1p.value vStar x)))
    (hE_tend : Tendsto (fun k ↦ at1RegEnergy Ω Gc cv η ξ (uSeq k) (vSeq k)) atTop (𝓝 m))
    (hE_top : ∀ k, at1RegEnergy Ω Gc cv η ξ (uSeq k) (vSeq k) ≤ m + 1) :
    at1RegEnergy Ω Gc cv η ξ uStar vStar ≤ m := by
  let I₁ : ℕ → ℝ := fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    degradationWeight η (TauCeti.W1p.value (vSeq k) x) *
      ‖TauCeti.W1p.gradient (uSeq k) x‖ ^ 2 ∂volume
  let I₂ : ℕ → ℝ := fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    (1 - TauCeti.W1p.value (vSeq k) x) / ξ ∂volume
  let I₃ : ℕ → ℝ := fun k ↦ ‖TauCeti.W1p.gradient (vSeq k)‖ ^ 2
  have hv_abs (k : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value (vSeq k) x| ≤ 1 :=
    (hv_unit k).mono fun _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2
  have hI₂_tend : Tendsto I₂ atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (1 - TauCeti.W1p.value vStar x) / ξ ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ) / ξ)
      (fun k ↦ by
        have hm : AEStronglyMeasurable
            (fun x ↦ (1 - TauCeti.W1p.value (vSeq k) x) * ξ⁻¹)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (aestronglyMeasurable_const.sub
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (vSeq k)))).mul_const ξ⁻¹
        simpa only [div_eq_mul_inv] using hm)
      (integrable_const (1 / ξ))
      (fun k ↦ by
        filter_upwards [hv_unit k] with x hx
        change ‖(1 - TauCeti.W1p.value (vSeq k) x) / ξ‖ ≤ 1 / ξ
        rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hξ.le)]
        exact div_le_div_of_nonneg_right (by linarith [hx.1]) hξ.le)
      (by filter_upwards [hv_ae] with x hx; exact (tendsto_const_nhds.sub hx).div_const ξ)
  have hI₁_bdd : ∀ k, I₁ k ∈ Icc 0 (m + 1) := by
    intro k
    have hnn : 0 ≤ I₁ k := (mul_nonneg hη0.le (sq_nonneg _)).trans
      (at1_elastic_lower hη1 (uSeq k) (vSeq k) (hv_abs k))
    have h2 : 0 ≤ I₂ k :=
      integral_nonneg_of_ae ((hv_unit k).mono fun _ hx ↦ div_nonneg (sub_nonneg.mpr hx.2) hξ.le)
    have hsurf_nn : 0 ≤ (Gc / cv) * (I₂ k + ξ * I₃ k) :=
      mul_nonneg (div_nonneg hGc.le hcv.le) (add_nonneg h2 (mul_nonneg hξ.le (sq_nonneg _)))
    have hbound := hE_top k
    rw [at1RegEnergy_def, at1_surface_split ξ (vSeq k)] at hbound
    exact ⟨hnn, by linarith⟩
  obtain ⟨L₁, -, ρ₁, hρ₁, hI₁_conv⟩ := isCompact_Icc.tendsto_subseq hI₁_bdd
  have hI₃_bdd : ∀ k, I₃ (ρ₁ k) ∈ Icc 0 ((m + 1) / ((Gc / cv) * ξ)) := by
    intro k
    have h1_nn : 0 ≤ I₁ (ρ₁ k) := (hI₁_bdd (ρ₁ k)).1
    have h2_nn : 0 ≤ (Gc / cv) * I₂ (ρ₁ k) := mul_nonneg (div_nonneg hGc.le hcv.le)
      (integral_nonneg_of_ae
        ((hv_unit (ρ₁ k)).mono fun _ hx ↦ div_nonneg (sub_nonneg.mpr hx.2) hξ.le))
    have hbound := hE_top (ρ₁ k)
    rw [at1RegEnergy_def, at1_surface_split ξ (vSeq (ρ₁ k))] at hbound
    refine ⟨sq_nonneg _, (le_div_iff₀' (mul_pos (div_pos hGc hcv) hξ)).mpr ?_⟩
    linarith
  obtain ⟨L₃, -, ρ₂, hρ₂, hI₃_conv⟩ := isCompact_Icc.tendsto_subseq hI₃_bdd
  have hτ : StrictMono (ρ₁ ∘ ρ₂) := hρ₁.comp hρ₂
  obtain ⟨Mg, hMg0, hMg⟩ := hu_grad_bdd
  have hL₁_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value vStar x) *
        ‖TauCeti.W1p.gradient uStar x‖ ^ 2 ∂volume) ≤ L₁ :=
    weighted_grad_sq_liminf_le hη0 hη1
      ⟨Mg, hMg0, fun k ↦ hMg (ρ₁ (ρ₂ k))⟩
      (hu_weak.comp hτ.tendsto_atTop)
      (fun k ↦ hv_unit (ρ₁ (ρ₂ k)))
      hvStar_unit
      (hv_ae.mono fun x hx ↦ hx.comp hτ.tendsto_atTop)
      (hI₁_conv.comp hρ₂.tendsto_atTop)
  have hL₃_le : ‖TauCeti.W1p.gradient vStar‖ ^ 2 ≤ L₃ :=
    norm_sq_weak_liminf_le
      (tendsto_inner_gradient_of_weak_w1p (hv_weak.comp hτ.tendsto_atTop))
      hI₃_conv
  have hE_τ_lim : Tendsto
      (fun k ↦ at1RegEnergy Ω Gc cv η ξ (uSeq (ρ₁ (ρ₂ k))) (vSeq (ρ₁ (ρ₂ k)))) atTop
      (𝓝 (L₁ + (Gc / cv) *
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (1 - TauCeti.W1p.value vStar x) / ξ ∂volume) + ξ * L₃))) := by
    have heq : ∀ k, at1RegEnergy Ω Gc cv η ξ (uSeq (ρ₁ (ρ₂ k))) (vSeq (ρ₁ (ρ₂ k))) =
        I₁ (ρ₁ (ρ₂ k)) + (Gc / cv) * (I₂ (ρ₁ (ρ₂ k)) + ξ * I₃ (ρ₁ (ρ₂ k))) :=
      fun k ↦ by rw [at1RegEnergy_def, at1_surface_split ξ (vSeq (ρ₁ (ρ₂ k)))]
    simp_rw [heq]
    exact (hI₁_conv.comp hρ₂.tendsto_atTop).add
      (((hI₂_tend.comp hτ.tendsto_atTop).add (hI₃_conv.const_mul ξ)).const_mul (Gc / cv))
  have hm_eq : m = L₁ + (Gc / cv) *
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (1 - TauCeti.W1p.value vStar x) / ξ ∂volume) + ξ * L₃) :=
    tendsto_nhds_unique (hE_tend.comp hτ.tendsto_atTop) hE_τ_lim
  rw [at1RegEnergy_def, at1_surface_split ξ vStar, hm_eq]
  exact add_le_add hL₁_le (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL₃_le hξ.le)) (div_nonneg hGc.le hcv.le))

private theorem exists_minimizing_seq_at1RegEnergy
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    {Gc cv η ξ : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    (Vd : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (uD vPrev : TauCeti.W1p volume Ω 2)
    (hvPrev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vPrev x ∧ TauCeti.W1p.value vPrev x ≤ 1) :
    ∃ (m : ℝ) (uSeq vSeq : ℕ → TauCeti.W1p volume Ω 2),
      (∀ u v, u - uD ∈ Vd → v ∈ irreversiblePhaseSet Ω vPrev →
        m ≤ at1RegEnergy Ω Gc cv η ξ u v) ∧
      (∀ k, uSeq k - uD ∈ Vd) ∧
      (∀ k, vSeq k ∈ irreversiblePhaseSet Ω vPrev) ∧
      Tendsto (fun k ↦ at1RegEnergy Ω Gc cv η ξ (uSeq k) (vSeq k)) atTop (𝓝 m) ∧
      (∀ k, at1RegEnergy Ω Gc cv η ξ (uSeq k) (vSeq k) ≤ m + 1) := by
  let S : Set ℝ :=
    {y | ∃ u v : TauCeti.W1p volume Ω 2,
      u - uD ∈ Vd ∧ v ∈ irreversiblePhaseSet Ω vPrev ∧ at1RegEnergy Ω Gc cv η ξ u v = y}
  have hS_ne : S.Nonempty :=
    ⟨at1RegEnergy Ω Gc cv η ξ uD vPrev, uD, vPrev, by simp,
      self_mem_irreversiblePhaseSet (hvPrev.mono fun _ h ↦ h.1), rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, v, -, hv, rfl⟩
    rw [at1RegEnergy_def, at1_surface_split ξ v]
    have hv_unit : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1 := by
      filter_upwards [hv, hvPrev] with x hx1 hx2
      exact ⟨hx1.1, hx1.2.trans hx2.2⟩
    have hv_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        |TauCeti.W1p.value v x| ≤ 1 :=
      hv_unit.mono fun _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2
    have h1 : 0 ≤ ∫ x in (Ω : Set _), degradationWeight η (TauCeti.W1p.value v x) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume :=
      (mul_nonneg hη0.le (sq_nonneg _)).trans (at1_elastic_lower hη1 u v hv_abs)
    have h2 : 0 ≤ ∫ x in (Ω : Set _), (1 - TauCeti.W1p.value v x) / ξ ∂volume :=
      integral_nonneg_of_ae (hv_unit.mono fun _ hx ↦ div_nonneg (sub_nonneg.mpr hx.2) hξ.le)
    exact add_nonneg h1
      (mul_nonneg (div_nonneg hGc.le hcv.le) (add_nonneg h2 (mul_nonneg hξ.le (sq_nonneg _))))
  have hex : ∀ k : ℕ, ∃ u v : TauCeti.W1p volume Ω 2,
      u - uD ∈ Vd ∧ v ∈ irreversiblePhaseSet Ω vPrev ∧
        at1RegEnergy Ω Gc cv η ξ u v < sInf S + 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨u, v, hu, hv, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hpos)
    exact ⟨u, v, hu, hv, hy⟩
  choose uSeq vSeq hu_adm hv_adm hlt using hex
  have hm_le : ∀ k, sInf S ≤ at1RegEnergy Ω Gc cv η ξ (uSeq k) (vSeq k) :=
    fun k ↦ csInf_le hS_bdd ⟨uSeq k, vSeq k, hu_adm k, hv_adm k, rfl⟩
  refine ⟨sInf S, uSeq, vSeq, fun u v hu hv ↦ csInf_le hS_bdd ⟨u, v, hu, hv, rfl⟩,
    hu_adm, hv_adm, ?_, fun k ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      hm_le fun k ↦ (hlt k).le
  · have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hlt k]

private theorem isFiniteMeasure_restrict_of_isBounded
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top (μ := volume)⟩

end DirectMethodHelpers

/-- **Direct-method existence of global minimizers for the two-field `AT1` regularized fracture
energy.** Let $\Omega \subseteq \mathbb{R}^2$ be a bounded open domain, $0 < \eta \le 1$,
$\xi > 0$, $G_c > 0$, $c_v > 0$, $V_d \le W^{1,2}(\Omega)$ a norm-closed linear subspace satisfying
a Poincaré inequality $\|w\|_{W^{1,2}} \le C \|\nabla w\|_{L^2}$, $u_D \in W^{1,2}(\Omega)$ an
inhomogeneous Dirichlet lift, and $v_{\mathrm{prev}} \in W^{1,2}(\Omega)$ a previous phase-field
satisfying $0 \le v_{\mathrm{prev}} \le 1$ a.e. on $\Omega$. Then there exists an admissible pair
$(u_*, v_*)$ with $u_* - u_D \in V_d$ and $v_* \in \mathrm{irreversiblePhaseSet}\ \Omega\
v_{\mathrm{prev}}$ globally minimizing `at1RegEnergy Ω Gc cv η ξ` among all admissible pairs. -/
theorem exists_minimizer_at1RegEnergy
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Gc cv η ξ : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    (Vd : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (hVd_closed : IsClosed (Vd : Set (TauCeti.W1p volume Ω 2)))
    (hPoincare : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Vd, ‖w‖ ≤ C * ‖TauCeti.W1p.gradient w‖)
    (uD vPrev : TauCeti.W1p volume Ω 2)
    (hvPrev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vPrev x ∧ TauCeti.W1p.value vPrev x ≤ 1) :
    ∃ uStar vStar : TauCeti.W1p volume Ω 2,
      uStar - uD ∈ Vd ∧
      vStar ∈ irreversiblePhaseSet Ω vPrev ∧
      ∀ u v : TauCeti.W1p volume Ω 2,
        u - uD ∈ Vd → v ∈ irreversiblePhaseSet Ω vPrev →
          at1RegEnergy Ω Gc cv η ξ uStar vStar ≤ at1RegEnergy Ω Gc cv η ξ u v := by
  have hv_unit : ∀ {v : TauCeti.W1p volume Ω 2}, v ∈ irreversiblePhaseSet Ω vPrev →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1 := by
    intro v hv
    filter_upwards [hv, hvPrev] with x hx1 hx2
    exact ⟨hx1.1, hx1.2.trans hx2.2⟩
  have hmin := @exists_minimizing_seq_at1RegEnergy Ω (isFiniteMeasure_restrict_of_isBounded hΩ)
    Gc cv η ξ hGc hcv hη0 hη1 hξ Vd uD vPrev hvPrev
  let m := hmin.choose
  let uSeq := hmin.choose_spec.choose
  let vSeq := hmin.choose_spec.choose_spec.choose
  have hm_spec := hmin.choose_spec.choose_spec.choose_spec
  have hm_inf := hm_spec.1
  have hu_adm := hm_spec.2.1
  have hv_adm := hm_spec.2.2.1
  have hE_tend := hm_spec.2.2.2.1
  have hE_top_bound := hm_spec.2.2.2.2
  have hcoerc := @at1_coercivity_bounds Ω (isFiniteMeasure_restrict_of_isBounded hΩ)
    Gc cv η ξ (m + 1) hGc hcv hη0 hη1 hξ Vd hPoincare.choose hPoincare.choose_spec.1
    hPoincare.choose_spec.2 uD uSeq vSeq hu_adm (fun k ↦ hv_unit (hv_adm k)) hE_top_bound
  have hwk1 := @exists_weak_subseq_hilbert _ _ _ (completeSpace_w1p Ω) _ hcoerc.2.1
  let uStar := hwk1.choose
  let φ₁ := hwk1.choose_spec.choose
  have hφ₁ := hwk1.choose_spec.choose_spec.1
  have hu_weak₁ := hwk1.choose_spec.choose_spec.2
  have hwk2 := @exists_weak_subseq_hilbert _ _ _ (completeSpace_w1p Ω) _
    (hcoerc.2.2.subset (range_comp_subset_range φ₁ vSeq))
  let vStar := hwk2.choose
  let φ₂ := hwk2.choose_spec.choose
  have hφ₂ := hwk2.choose_spec.choose_spec.1
  have hv_weak₂ := hwk2.choose_spec.choose_spec.2
  have hae3 := exists_ae_subseq_of_weak_tendsto_w1p hv_weak₂
  let φ₃ := hae3.choose
  have hφ₃ := hae3.choose_spec.1
  have hv_ae := hae3.choose_spec.2
  have hψ : StrictMono (φ₁ ∘ φ₂ ∘ φ₃) := hφ₁.comp (hφ₂.comp hφ₃)
  have hu_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (uSeq (φ₁ (φ₂ (φ₃ k)))))
        atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) uStar)) :=
    hu_weak₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hv_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (vSeq (φ₁ (φ₂ (φ₃ k)))))
        atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) vStar)) :=
    hv_weak₂.comp hφ₃.tendsto_atTop
  have huStar_adm : uStar - uD ∈ Vd :=
    mem_submodule_sub_of_weak_tendsto Vd hVd_closed
      (fun k ↦ hu_adm (φ₁ (φ₂ (φ₃ k)))) hu_weak
  have hvStar_adm : vStar ∈ irreversiblePhaseSet Ω vPrev :=
    mem_irreversiblePhaseSet_of_ae_tendsto
      (fun k ↦ hv_adm (φ₁ (φ₂ (φ₃ k)))) hv_ae
  have hStar_le_m : at1RegEnergy Ω Gc cv η ξ uStar vStar ≤ m :=
    @at1_energy_liminf_le Ω (isFiniteMeasure_restrict_of_isBounded hΩ)
      Gc cv η ξ m hGc hcv hη0 hη1 hξ
      (fun k ↦ uSeq (φ₁ (φ₂ (φ₃ k)))) (fun k ↦ vSeq (φ₁ (φ₂ (φ₃ k)))) uStar vStar
      ⟨Real.sqrt ((m + 1) / η), Real.sqrt_nonneg _, fun k ↦ hcoerc.1 (φ₁ (φ₂ (φ₃ k)))⟩
      hu_weak hv_weak
      (fun k ↦ hv_unit (hv_adm (φ₁ (φ₂ (φ₃ k)))))
      (hv_unit hvStar_adm)
      hv_ae
      (hE_tend.comp hψ.tendsto_atTop)
      (fun k ↦ hE_top_bound (φ₁ (φ₂ (φ₃ k))))
  exact ⟨uStar, vStar, huStar_adm, hvStar_adm, fun u v hu hv ↦ hStar_le_m.trans (hm_inf u v hu hv)⟩

/-- Concrete specialization of `exists_minimizer_at1RegEnergy` to the homogeneous zero-trace
Sobolev subspace $V_d = W^{1,2}_0(\Omega)$ on any bounded open domain
$\Omega \subseteq \mathbb{R}^2$, using the `TauCeti` Poincaré inequality on `W1p0`. -/
theorem exists_minimizer_at1RegEnergy_w1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Gc cv η ξ : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    (uD vPrev : TauCeti.W1p volume Ω 2)
    (hvPrev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vPrev x ∧ TauCeti.W1p.value vPrev x ≤ 1) :
    ∃ uStar vStar : TauCeti.W1p volume Ω 2,
      uStar - uD ∈ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule ∧
      vStar ∈ irreversiblePhaseSet Ω vPrev ∧
      ∀ u v : TauCeti.W1p volume Ω 2,
        u - uD ∈ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule →
          v ∈ irreversiblePhaseSet Ω vPrev →
            at1RegEnergy Ω Gc cv η ξ uStar vStar ≤ at1RegEnergy Ω Gc cv η ξ u v := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let R' := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hΩ_ball : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) (R' + 1) :=
    hR.trans (ball_subset_ball (by linarith [le_max_left R 0]))
  have hPoincare : ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule,
        ‖w‖ ≤ C * ‖TauCeti.W1p.gradient w‖ := by
    refine ⟨2 * (R' + 1) + 1, by positivity, fun w hw ↦ ?_⟩
    have hval := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (n := 1) hΩ_ball hw
    calc ‖w‖ ≤ ‖TauCeti.W1p.value w‖ + ‖TauCeti.W1p.gradient w‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient w
      _ ≤ 2 * (R' + 1) * ‖TauCeti.W1p.gradient w‖ + ‖TauCeti.W1p.gradient w‖ :=
          add_le_add hval le_rfl
      _ = (2 * (R' + 1) + 1) * ‖TauCeti.W1p.gradient w‖ := by ring
  exact exists_minimizer_at1RegEnergy hΩ hGc hcv hη0 hη1 hξ
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule
    (TauCeti.w1p0Submodule volume Ω 2).isClosed
    hPoincare uD vPrev hvPrev

/-- On a finite-measure domain $\Omega \subseteq \mathbb{R}^2$, at zero displacement $u = 0$ and
intact constant phase field $v = 1$, the `AT1` regularized fracture energy vanishes identically,
and $(0, 1)$ is a global minimizer for zero boundary loading $u_D = 0$ and intact initial phase
$v_{\mathrm{prev}} = 1$. -/
theorem at1RegEnergy_zero_const_one
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    {Gc cv η ξ : ℝ} (hGc : 0 ≤ Gc) (hcv : 0 ≤ cv) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    (Vd : Submodule ℝ (TauCeti.W1p volume Ω 2)) :
    let vOne : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const 1
    at1RegEnergy Ω Gc cv η ξ 0 vOne = 0 ∧
      ((0 : TauCeti.W1p volume Ω 2) - 0 ∈ Vd ∧ vOne ∈ irreversiblePhaseSet Ω vOne) ∧
      ∀ u v : TauCeti.W1p volume Ω 2,
        v ∈ irreversiblePhaseSet Ω vOne →
          at1RegEnergy Ω Gc cv η ξ 0 vOne ≤ at1RegEnergy Ω Gc cv η ξ u v := by
  intro vOne
  let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hvOne_ae : ∀ᵐ x ∂μΩ, TauCeti.W1p.value vOne x = 1 := by
    rw [TauCeti.W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 μΩ (1 : ℝ)] with x hx
    exact hx
  have hzero : at1RegEnergy Ω Gc cv η ξ 0 vOne = 0 := by
    rw [at1RegEnergy_def]
    have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    have hg1 : TauCeti.W1p.gradient vOne = 0 := TauCeti.W1p.gradient_const 1
    have hint1 : (∫ x in (Ω : Set _), degradationWeight η (TauCeti.W1p.value vOne x) *
        ‖TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) x‖ ^ 2 ∂volume) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 μΩ] with x hx
      rw [hg0, hx, Pi.zero_apply, norm_zero]
      simp
    have hint2 : (∫ x in (Ω : Set _), ((1 - TauCeti.W1p.value vOne x) / ξ +
        ξ * ‖TauCeti.W1p.gradient vOne x‖ ^ 2) ∂volume) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hvOne_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 μΩ] with x hv hx
      rw [hv, hg1, hx, Pi.zero_apply, norm_zero]
      simp
    rw [hint1, hint2, mul_zero, add_zero]
  refine ⟨hzero, ⟨by simp, self_mem_irreversiblePhaseSet ?_⟩, ?_⟩
  · filter_upwards [hvOne_ae] with x hx
    linarith
  · intro u v hv
    rw [hzero, at1RegEnergy_def]
    have hv_bdd : ∀ᵐ x ∂μΩ, 0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1 := by
      filter_upwards [hv, hvOne_ae] with x hx h1
      exact ⟨hx.1, hx.2.trans_eq h1⟩
    have h1 : 0 ≤ ∫ x in (Ω : Set _), degradationWeight η (TauCeti.W1p.value v x) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [] with x
      exact mul_nonneg (hη0.trans (le_degradationWeight hη1 _)) (sq_nonneg _)
    have h2 : 0 ≤ ∫ x in (Ω : Set _), ((1 - TauCeti.W1p.value v x) / ξ +
        ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hv_bdd] with x hx
      exact add_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hξ.le) (mul_nonneg hξ.le (sq_nonneg _))
    exact add_nonneg h1 (mul_nonneg (div_nonneg hGc hcv) h2)


/-! ### Continuous Sobolev Subspaces and Mixed-Dirichlet Existence -/

/-- Continuous homogeneous mixed-Dirichlet Sobolev test subspace
$\mathcal{V}_d = \{\varphi \in H^1(\Omega) : \varphi|_{\Omega_d} = 0\}$ on a bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^2$, reusing
`TauCeti.PDE.scalarMixedDirichletSubmodule`. -/
def contDirichletSubspace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) : Submodule ℝ (TauCeti.W1p volume Ω 2) :=
  TauCeti.PDE.scalarMixedDirichletSubmodule (by decide : 0 < 2) hΩ Ωd

/-- Definitional unfolding of `contDirichletSubspace`. -/
theorem contDirichletSubspace_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) :
    contDirichletSubspace hΩ Ωd =
      TauCeti.PDE.scalarMixedDirichletSubmodule (by decide : 0 < 2) hΩ Ωd := by
  rfl

@[simp, grind =]
theorem mem_contDirichletSubspace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) (φ : TauCeti.W1p volume Ω 2) :
    φ ∈ contDirichletSubspace hΩ Ωd ↔
      TauCeti.PDE.partialBoundaryTraceL (by decide : 0 < 2) hΩ Ωd φ = 0 := by
  rfl

/-- Norm-closedness of `contDirichletSubspace hΩ Ωd` in $H^1(\Omega)$. -/
theorem isClosed_contDirichletSubspace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (contDirichletSubspace hΩ Ωd : Set (TauCeti.W1p volume Ω 2)) :=
  TauCeti.PDE.isClosed_scalarMixedDirichletSubmodule (by decide : 0 < 2) hΩ Ωd

/-- Complete Hilbert space structure on `contDirichletSubspace hΩ Ωd`. -/
instance instCompleteSpaceContDirichletSubspace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) :
    CompleteSpace (contDirichletSubspace hΩ Ωd) :=
  TauCeti.PDE.completeSpace_scalarMixedDirichletSubmodule (by decide : 0 < 2) hΩ Ωd

/-- Continuous inhomogeneous Dirichlet trial affine set
$\mathcal{V}_f = \{\varphi \in H^1(\Omega) : \varphi|_{\Omega_d} = f|_{\Omega_d}\}$ for a
Dirichlet lift $f \in H^1(\Omega)$. -/
def contInhomDirichletSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) (f : TauCeti.W1p volume Ω 2) :
    Set (TauCeti.W1p volume Ω 2) :=
  {φ | φ - f ∈ contDirichletSubspace hΩ Ωd}

/-- Definitional unfolding of `contInhomDirichletSet`. -/
theorem contInhomDirichletSet_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) (f : TauCeti.W1p volume Ω 2) :
    contInhomDirichletSet hΩ Ωd f = {φ | φ - f ∈ contDirichletSubspace hΩ Ωd} := by
  rfl

@[simp, grind =]
theorem mem_contInhomDirichletSet_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) (f φ : TauCeti.W1p volume Ω 2) :
    φ ∈ contInhomDirichletSet hΩ Ωd f ↔
      TauCeti.PDE.partialBoundaryTraceL (by decide : 0 < 2) hΩ Ωd φ =
        TauCeti.PDE.partialBoundaryTraceL (by decide : 0 < 2) hΩ Ωd f := by
  rw [contInhomDirichletSet_def, Set.mem_ofPred_eq, mem_contDirichletSubspace_iff,
    map_sub, sub_eq_zero]

/-- The Dirichlet lift $f$ belongs to `contInhomDirichletSet hΩ Ωd f`. -/
theorem self_mem_contInhomDirichletSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Ωd : Set (EuclideanSpace ℝ (Fin 2))) (f : TauCeti.W1p volume Ω 2) :
    f ∈ contInhomDirichletSet hΩ Ωd f := by
  simp

/-- Direct-method existence of global minimizers for `at1RegEnergy` on a connected bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^2$ under mixed Dirichlet boundary conditions on
$\Omega_d$ with $\sigma_\partial(\Omega_d) > 0$. -/
theorem exists_minimizer_at1RegEnergy_mixedDirichlet
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Ωd : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩd : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Ωd)
    {Gc cv η ξ : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    (uD vPrev : TauCeti.W1p volume Ω 2)
    (hvPrev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value vPrev x ∧ TauCeti.W1p.value vPrev x ≤ 1) :
    ∃ uStar vStar : TauCeti.W1p volume Ω 2,
      uStar ∈ contInhomDirichletSet hΩ Ωd uD ∧
      vStar ∈ irreversiblePhaseSet Ω vPrev ∧
      ∀ u v : TauCeti.W1p volume Ω 2,
        u ∈ contInhomDirichletSet hΩ Ωd uD →
          v ∈ irreversiblePhaseSet Ω vPrev →
            at1RegEnergy Ω Gc cv η ξ uStar vStar ≤ at1RegEnergy Ω Gc cv η ξ u v := by
  obtain ⟨C, hC_pos, hC_ineq⟩ :=
    TauCeti.PDE.exists_poincare_scalarMixedDirichlet (by decide : 0 < 2) hΩ hconn hΩd
  have hPoincare : ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ w ∈ contDirichletSubspace hΩ Ωd, ‖w‖ ≤ Cp * ‖TauCeti.W1p.gradient w‖ := by
    refine ⟨1 / Real.sqrt C, by positivity, fun w hw ↦ ?_⟩
    have hsq := hC_ineq w hw
    have hnorm : Real.sqrt C * ‖w‖ ≤ ‖TauCeti.W1p.gradient w‖ := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul hC_pos.le, Real.sqrt_sq (norm_nonneg w),
        Real.sqrt_sq (norm_nonneg _)] at h1
    rw [one_div_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hC_pos)]
    exact hnorm
  exact exists_minimizer_at1RegEnergy (isBoundedLipschitzDomain_iff.mp hΩ).1
    hGc hcv hη0 hη1 hξ (contDirichletSubspace hΩ Ωd) (isClosed_contDirichletSubspace hΩ Ωd)
    hPoincare uD vPrev hvPrev

/-- Irreversible crack sublevel zone
$CR(t_j) = \{x \in \overline{\mathcal{D}} : v(x) < \mathrm{tol}\}$ determined by a phase-field
profile $v : \mathbb{R}^2 \to \mathbb{R}$ and tolerance $\mathrm{tol} \in \mathbb{R}$. -/
def crackSublevelSet (D : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ closure D | v x < tol}

/-- Definitional unfolding of `crackSublevelSet`. -/
theorem crackSublevelSet_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) :
    crackSublevelSet D v tol = {x ∈ closure D | v x < tol} := by
  rfl

@[simp, grind =]
theorem mem_crackSublevelSet_iff (D : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ crackSublevelSet D v tol ↔ x ∈ closure D ∧ v x < tol := by
  rfl

/-- Continuous Sobolev crack-vanishing subspace
$\mathcal{V}_c = \{\varphi \in H^1(\Omega) : \varphi = 0 \text{ a.e. on } \Omega \cap CR\}$.
-/
def contCrackSubspace (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (CR : Set (EuclideanSpace ℝ (Fin 2))) : Submodule ℝ (TauCeti.W1p volume Ω 2) where
  carrier := {φ | ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict CR,
    TauCeti.W1p.value φ x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict CR,
      TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) x = 0
    have hz : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    filter_upwards [ae_restrict_of_ae
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))] with x hx
    rw [hz, hx, Pi.zero_apply]
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    change ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict CR,
      TauCeti.W1p.value (φ₁ + φ₂) x = 0
    filter_upwards [ae_restrict_of_ae (TauCeti.W1p.value_add_ae φ₁ φ₂), h₁, h₂] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply, hx₁, hx₂, add_zero]
  smul_mem' c {φ} hφ := by
    change ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict CR,
      TauCeti.W1p.value (c • φ) x = 0
    filter_upwards [ae_restrict_of_ae (TauCeti.W1p.value_smul_ae c φ), hφ] with x hsm hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hx, mul_zero]

/-- Membership characterization for `contCrackSubspace`. -/
@[simp, grind =]
theorem mem_contCrackSubspace_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (CR : Set (EuclideanSpace ℝ (Fin 2))) (φ : TauCeti.W1p volume Ω 2) :
    φ ∈ contCrackSubspace Ω CR ↔
      ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict CR,
        TauCeti.W1p.value φ x = 0 := by
  rfl

/-- For an empty crack set $CR = \emptyset$, `contCrackSubspace Ω ∅` is the entire Sobolev space
$H^1(\Omega)$. -/
@[simp]
theorem contCrackSubspace_empty (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    contCrackSubspace Ω ∅ = ⊤ := by
  ext φ
  simp

/-- Norm-closedness of `contCrackSubspace Ω CR` in $H^1(\Omega)$. -/
theorem isClosed_contCrackSubspace (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (CR : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (contCrackSubspace Ω CR : Set (TauCeti.W1p volume Ω 2)) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro seq φ hmem hconv
  have hval : Tendsto (fun n ↦ TauCeti.W1p.value (seq n)) atTop (𝓝 (TauCeti.W1p.value φ)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto φ).comp hconv
  obtain ⟨ψ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict CR,
      ∀ n, TauCeti.W1p.value (seq (ψ n)) x = 0 :=
    ae_all_iff.mpr fun n ↦ hmem (ψ n)
  rw [SetLike.mem_coe, mem_contCrackSubspace_iff]
  filter_upwards [ae_restrict_of_ae hae, hall] with x hx hxn
  exact tendsto_nhds_unique hx (by simpa only [hxn] using tendsto_const_nhds)

/-- Complete Hilbert space structure on `contCrackSubspace Ω CR`. -/
instance instCompleteSpaceContCrackSubspace (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (CR : Set (EuclideanSpace ℝ (Fin 2))) :
    CompleteSpace (contCrackSubspace Ω CR) :=
  (isClosed_contCrackSubspace Ω CR).completeSpace_coe

end Papers.arxiv_2506_12360
end
end
