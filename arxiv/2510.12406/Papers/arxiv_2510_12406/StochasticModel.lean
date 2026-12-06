module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Hien Quoc Ngo, Ardavan
   Rahimian, Anvar Tukmanov, David Townend, Michail Matthaiou, Simon L. Cotton, "Hybrid
   centralized-distributed precoding in fronthaul-constrained CF-mMIMO systems",
   arXiv:2510.12406 (v1), https://arxiv.org/abs/2510.12406v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_12406.SystemModel
public import Papers.arxiv_2510_12406.UserGrouping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Expectation Model, Canonical Inner-Product Bridges, and ZF Interference Cancellation

This module bridges the finite-dimensional channel and large-scale fading definitions of
`arXiv:2510.12406v1` to Mathlib's canonical `EuclideanSpace` and `Matrix.dotProduct` APIs,
characterizes zero cosine distance, proves direct zero-forcing interference cancellation in the
downlink received signal decomposition, and formalizes the measure-theoretic expectations for
local ZF precoder normalization, centralized precoder energy $\mu_{mt}$, and expected per-AP
transmit power $\mathbb{E}\{\mathbf{s}_m^H \mathbf{s}_m\}$ under standard Lean axioms.

## Main declarations

* `hermInner_eq_dotProduct`, `hermInner_eq_inner_euclideanSpace`,
  `vecNormSq_eq_norm_sq_euclideanSpace`, `lsfDot_eq_inner_euclideanSpace`,
  `lsfNorm_eq_norm_euclideanSpace`, `cosineDistance_eq_euclideanSpace`: bridges between the
  paper's Hermitian and real Euclidean operations and Mathlib's `EuclideanSpace` and `dotProduct`.
* `cosineDistance_eq_zero_iff`: exact characterization of vanishing cosine distance on nonzero
  real feature vectors as positive collinearity.
* `centralizedInterferenceTerm_centralizedZF_eq_zero`, `desiredSignalTerm_centralizedZF_eq`,
  `distributedInterferenceTerm_localZF_eq_zero`: direct cancellation of intra-group interference
  and unit coherent signal gain in the received signal decomposition.
* `localZFVecStochastic`, `integrable_vecNormSq_localZFVecStochastic`,
  `integral_vecNormSq_localZFVecStochastic`, `localZFVecStochastic_cancels_local_interference`:
  measure-theoretic local ZF normalization with unit expected squared norm and pointwise local
  interference cancellation.
* `muExp`, `integral_vecNormSq_transmittedSignalCentralized_eq_apTransmitPower`: measure-theoretic
  derivation of $\mathbb{E}\{\|\mathbf{s}_m\|^2\} = \sum_{k \in \mathcal{K}_{\mathrm{c}}}
  \eta_k^{\mathrm{c}} \mu_{mk} + \sum_{k \in \mathcal{K}_{\mathrm{d}}} \eta_{mk}^{\mathrm{d}}$.
* `stochastic_apTransmitPower_nonvacuous`: concrete probability-space witness jointly satisfying
  the hypotheses of the stochastic normalization and expected transmit power theorems.

## Source correspondence

* `Final_Submission.tex`, Section II-A, lines 321–364, Equations (1)–(3): hybrid precoded
  signal, received signal decomposition,
  centralized and local ZF precoding, and AP-independent centralized power allocation.
* `Final_Submission.tex`, Section II-B, line 387: expected centralized precoder energy
  $\mu_{mt} = \mathbb{E}\{\|\mathbf{w}_{mt}^{\mathrm{c}}\|^2\}$.
* `Final_Submission.tex`, Section III, lines 422–423: expected AP transmit power
  $\mathbb{E}\{\mathbf{s}_m^H \mathbf{s}_m\}$.
* `Final_Submission.tex`, Section III-A, lines 452–459: cosine distance similarity metric on
  large-scale fading feature vectors.
-/

public section

namespace Papers.arxiv_2510_12406

open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### Canonical `EuclideanSpace` and `dotProduct` Bridges -/

/-- The Hermitian inner product `hermInner u v` coincides with Mathlib's matrix dot product
`star u ⬝ᵥ v`. -/
theorem hermInner_eq_dotProduct {L : ℕ} (u v : Fin L → ℂ) :
    hermInner u v = star u ⬝ᵥ v := by
  rw [hermInner_def]
  rfl

/-- The Hermitian inner product `hermInner u v` coincides with the standard inner product on
Mathlib's `EuclideanSpace ℂ (Fin L)`. -/
theorem hermInner_eq_inner_euclideanSpace {L : ℕ} (u v : Fin L → ℂ) :
    hermInner u v =
      @inner ℂ (EuclideanSpace ℂ (Fin L)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [hermInner_def, PiLp.inner_apply]
  refine sum_congr rfl fun l _ ↦ ?_
  simp [mul_comm]

/-- The squared Euclidean norm `vecNormSq u` equals `‖WithLp.toLp 2 u‖ ^ 2` on
`EuclideanSpace ℂ (Fin L)`. -/
theorem vecNormSq_eq_norm_sq_euclideanSpace {L : ℕ} (u : Fin L → ℂ) :
    vecNormSq u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [vecNormSq_def, EuclideanSpace.norm_sq_eq]

/-- The real Euclidean inner product `lsfDot u v` coincides with the standard inner product on
Mathlib's `EuclideanSpace ℝ (Fin M)`. -/
theorem lsfDot_eq_inner_euclideanSpace {M : ℕ} (u v : Fin M → ℝ) :
    lsfDot u v =
      @inner ℝ (EuclideanSpace ℝ (Fin M)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [lsfDot_def, PiLp.inner_apply]
  refine sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

/-- The real Euclidean norm `lsfNorm u` coincides with the standard norm on
`EuclideanSpace ℝ (Fin M)`. -/
theorem lsfNorm_eq_norm_euclideanSpace {M : ℕ} (u : Fin M → ℝ) :
    lsfNorm u = ‖WithLp.toLp 2 u‖ := by
  rw [lsfNorm_def, EuclideanSpace.norm_eq]
  congr 1
  rw [lsfDot_def]
  refine sum_congr rfl fun m _ ↦ ?_
  simp [sq, Real.norm_eq_abs]

/-- The cosine distance `cosineDistance u v` expressed directly via the canonical inner product
and norm on `EuclideanSpace ℝ (Fin M)`. -/
theorem cosineDistance_eq_euclideanSpace {M : ℕ} (u v : Fin M → ℝ) :
    cosineDistance u v =
      1 - @inner ℝ (EuclideanSpace ℝ (Fin M)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) /
        (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
  rw [cosineDistance_def, lsfDot_eq_inner_euclideanSpace, lsfNorm_eq_norm_euclideanSpace,
    lsfNorm_eq_norm_euclideanSpace]

/-! ### Exact Characterization of Zero Cosine Distance -/

/-- Two nonzero real feature vectors have cosine distance $0$ if and only if one is a strictly
positive scalar multiple of the other. -/
theorem cosineDistance_eq_zero_iff {M : ℕ} {u v : Fin M → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cosineDistance u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ v = fun m ↦ c * u m := by
  constructor
  · intro hDist
    have hNormU : 0 < lsfNorm u := (lsfNorm_pos_iff u).mpr hu
    have hNormV : 0 < lsfNorm v := (lsfNorm_pos_iff v).mpr hv
    have hProdPos : 0 < lsfNorm u * lsfNorm v := mul_pos hNormU hNormV
    rw [cosineDistance_def, sub_eq_zero] at hDist
    have hDotEq : lsfDot u v = lsfNorm u * lsfNorm v := by
      have hDiv : lsfDot u v / (lsfNorm u * lsfNorm v) = 1 := hDist.symm
      rwa [div_eq_one_iff_eq (ne_of_gt hProdPos)] at hDiv
    have hDotPos : 0 < lsfDot u v := by
      rw [hDotEq]
      exact hProdPos
    have hDotUU : 0 < lsfDot u u := (lsfDot_self_pos_iff u).mpr hu
    have hSqEq : lsfDot u v ^ 2 = lsfDot u u * lsfDot v v := by
      rw [hDotEq, mul_pow, lsfNorm_sq, lsfNorm_sq]
    have hLagZero : ∑ m : Fin M, ∑ n : Fin M, (u m * v n - u n * v m) ^ 2 = 0 := by
      rw [← lsfDot_lagrange_identity, hSqEq, sub_self, mul_zero]
    have hOuter := (sum_eq_zero_iff_of_nonneg fun m _ ↦
      sum_nonneg fun n _ ↦ sq_nonneg (u m * v n - u n * v m)).mp hLagZero
    have hCross : ∀ m n : Fin M, u m * v n = u n * v m := by
      intro m n
      have hInner := (sum_eq_zero_iff_of_nonneg fun k _ ↦
        sq_nonneg (u m * v k - u k * v m)).mp (hOuter m (mem_univ m))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hInner n (mem_univ n)))
    refine ⟨lsfDot u v / lsfDot u u, div_pos hDotPos hDotUU, ?_⟩
    ext n
    have hSumEq : lsfDot u u * v n = u n * lsfDot u v := by
      rw [lsfDot_def, lsfDot_def, sum_mul, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      calc
        u m * u m * v n = u m * (u m * v n) := by ring
        _ = u m * (u n * v m) := by rw [hCross m n]
        _ = u n * (u m * v m) := by ring
    have hNe : lsfDot u u ≠ 0 := ne_of_gt hDotUU
    calc
      v n = (lsfDot u u * v n) / lsfDot u u := by rw [mul_div_cancel_left₀ _ hNe]
      _ = (u n * lsfDot u v) / lsfDot u u := by rw [hSumEq]
      _ = lsfDot u v / lsfDot u u * u n := by ring
  · rintro ⟨c, hc, rfl⟩
    exact cosineDistance_of_collinear hu hc

/-! ### Direct Zero-Forcing Interference Cancellation in the Downlink Signal -/

/-- Under centralized zero-forcing precoding with AP-independent power allocation
$\eta_{mk}^{\mathrm{c}} = \eta_k^{\mathrm{c}}$ and channels equal to the collective estimate on
$\mathcal{K}_{\mathrm{c}}$, the centralized intra-group interference term in the received signal
vanishes identically for every centralized user $k \in \mathcal{K}_{\mathrm{c}}$. -/
theorem centralizedInterferenceTerm_centralizedZF_eq_zero {M K L : ℕ} {Kc : Finset (Fin K)}
    (Gc : Fin M → Matrix (Fin L) Kc ℂ)
    (hInv : IsUnit ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc).det)
    (g wc : Fin M → Fin K → Fin L → ℂ) (ηc : Fin K → ℝ) (x : Fin K → ℂ)
    {k : Fin K} (hk : k ∈ Kc)
    (hg : ∀ m : Fin M, g m k = fun l ↦ Gc m l ⟨k, hk⟩)
    (hwc : ∀ m : Fin M, ∀ k' (hk' : k' ∈ Kc), wc m k' = centralizedZFVec Gc m ⟨k', hk'⟩) :
    centralizedInterferenceTerm Kc g (fun _ k' ↦ ηc k') wc x k = 0 := by
  rw [centralizedInterferenceTerm_def, sum_comm]
  refine sum_eq_zero fun k' hk' ↦ ?_
  have hk'Mem : k' ∈ Kc := mem_of_mem_erase hk'
  have hkNe : (⟨k, hk⟩ : Kc) ≠ ⟨k', hk'Mem⟩ := by
    intro hEq
    exact (ne_of_mem_erase hk') (congrArg Subtype.val hEq).symm
  have hFactor :
      (∑ m : Fin M, (Real.sqrt (ηc k') : ℂ) * hermInner (g m k) (wc m k') * x k') =
        (Real.sqrt (ηc k') : ℂ) * x k' *
          ∑ m : Fin M,
            hermInner (fun l ↦ Gc m l ⟨k, hk⟩) (centralizedZFVec Gc m ⟨k', hk'Mem⟩) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m, hwc m k' hk'Mem]
    ring
  rw [hFactor, centralizedZF_cancels_interference Gc hInv hkNe, mul_zero]

/-- Under centralized zero-forcing precoding with AP-independent power allocation
$\eta_{mk}^{\mathrm{c}} = \eta_k^{\mathrm{c}}$ and estimated channels, the desired signal term
for a centralized user $k \in \mathcal{K}_{\mathrm{c}}$ collapses to
$\sqrt{\eta_k^{\mathrm{c}}} x_k$. -/
theorem desiredSignalTerm_centralizedZF_eq {M K L : ℕ} {Kc : Finset (Fin K)}
    (Gc : Fin M → Matrix (Fin L) Kc ℂ)
    (hInv : IsUnit ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc).det)
    (g wc : Fin M → Fin K → Fin L → ℂ) (ηc : Fin K → ℝ) (x : Fin K → ℂ)
    {k : Fin K} (hk : k ∈ Kc)
    (hg : ∀ m : Fin M, g m k = fun l ↦ Gc m l ⟨k, hk⟩)
    (hwc : ∀ m : Fin M, wc m k = centralizedZFVec Gc m ⟨k, hk⟩) :
    desiredSignalTerm g (fun _ k' ↦ ηc k') wc x k = (Real.sqrt (ηc k) : ℂ) * x k := by
  rw [desiredSignalTerm_def]
  have hFactor :
      (∑ m : Fin M, (Real.sqrt (ηc k) : ℂ) * hermInner (g m k) (wc m k) * x k) =
        (Real.sqrt (ηc k) : ℂ) * x k *
          ∑ m : Fin M, hermInner (fun l ↦ Gc m l ⟨k, hk⟩) (centralizedZFVec Gc m ⟨k, hk⟩) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m, hwc m]
    ring
  rw [hFactor, centralizedZF_desired_gain Gc hInv ⟨k, hk⟩, mul_one]

/-- Under local zero-forcing precoding at each AP $m$ with invertible local Gram matrix and
channels equal to the local estimate on $\mathcal{K}_{\mathrm{d}}$, the distributed intra-group
interference term vanishes identically for every distributed user
$k \in \mathcal{K}_{\mathrm{d}}$, even with AP-dependent power allocation $\eta_{mk}^{\mathrm{d}}$.
-/
theorem distributedInterferenceTerm_localZF_eq_zero {M K L : ℕ} {Kd : Finset (Fin K)}
    (Gmd : Fin M → Matrix (Fin L) Kd ℂ) (normSqExp : Fin M → Kd → ℝ)
    (hInv : ∀ m : Fin M, IsUnit ((Gmd m)ᴴ * Gmd m).det)
    (g wd : Fin M → Fin K → Fin L → ℂ) (ηd : Fin M → Fin K → ℝ) (x : Fin K → ℂ)
    {k : Fin K} (hk : k ∈ Kd)
    (hg : ∀ m : Fin M, g m k = fun l ↦ Gmd m l ⟨k, hk⟩)
    (hwd : ∀ m : Fin M, ∀ k' (hk' : k' ∈ Kd),
      wd m k' = localZFVec (Gmd m) (normSqExp m) ⟨k', hk'⟩) :
    distributedInterferenceTerm Kd g ηd wd x k = 0 := by
  rw [distributedInterferenceTerm_def]
  refine sum_eq_zero fun m _ ↦ ?_
  refine sum_eq_zero fun k' hk' ↦ ?_
  have hk'Mem : k' ∈ Kd := mem_of_mem_erase hk'
  have hkNe : (⟨k, hk⟩ : Kd) ≠ ⟨k', hk'Mem⟩ := by
    intro hEq
    exact (ne_of_mem_erase hk') (congrArg Subtype.val hEq).symm
  rw [hg m, hwd m k' hk'Mem,
    localZF_cancels_local_interference (Gmd m) (normSqExp m) (hInv m) hkNe, mul_zero, zero_mul]

/-! ### Measure-Theoretic Local ZF Normalization and Expected AP Transmit Power -/

/-- Measure-theoretic local zero-forcing precoding vector
$\mathbf{w}_{mj}^{\mathrm{d}}(\omega) =
\frac{\widehat{\mathbf{G}}_m^{\mathrm{d}}(\omega)
((\widehat{\mathbf{G}}_m^{\mathrm{d}}(\omega))^H
\widehat{\mathbf{G}}_m^{\mathrm{d}}(\omega))^{-1} \boldsymbol{\pi}_j}
{\sqrt{\mathbb{E}\{\|\widehat{\mathbf{G}}_m^{\mathrm{d}}
((\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}})^{-1}
\boldsymbol{\pi}_j\|^2\}}}$
normalized by the Bochner expectation over the probability space $(\Omega, P)$. -/
noncomputable def localZFVecStochastic {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    (j : J) (ω : Ω) : Fin L → ℂ :=
  localZFVec (Gmd ω) (fun j' ↦ ∫ ω', vecNormSq (localZFRawVec (Gmd ω') j') ∂P) j

theorem localZFVecStochastic_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    (j : J) (ω : Ω) :
    localZFVecStochastic Gmd P j ω =
      localZFVec (Gmd ω) (fun j' ↦ ∫ ω', vecNormSq (localZFRawVec (Gmd ω') j') ∂P) j := by
  rfl

@[simp, grind =]
theorem localZFVecStochastic_apply {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    (j : J) (ω : Ω) (l : Fin L) :
    localZFVecStochastic Gmd P j ω l =
      localZFRawMatrix (Gmd ω) l j /
        (Real.sqrt (∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P) : ℂ) := by
  rw [localZFVecStochastic_def, localZFVec_apply, localZFRawVec_apply]

private theorem vecNormSq_localZFVecStochastic_eq {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    (j : J) (hNonneg : 0 ≤ ∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P) (ω : Ω) :
    vecNormSq (localZFVecStochastic Gmd P j ω) =
      (∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P)⁻¹ *
        vecNormSq (localZFRawVec (Gmd ω) j) := by
  have hScale :
      localZFVecStochastic Gmd P j ω =
        fun l ↦ ((Real.sqrt (∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P) : ℂ)⁻¹) *
          localZFRawVec (Gmd ω) j l := by
    ext l
    rw [localZFVecStochastic_def, localZFVec_apply, div_eq_inv_mul]
  rw [hScale, vecNormSq_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hNonneg]

/-- Integrability of the squared norm of `localZFVecStochastic` follows from integrability of the
unnormalized local ZF squared norm. -/
theorem integrable_vecNormSq_localZFVecStochastic {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    (j : J) (hInt : Integrable (fun ω ↦ vecNormSq (localZFRawVec (Gmd ω) j)) P) :
    Integrable (fun ω ↦ vecNormSq (localZFVecStochastic Gmd P j ω)) P := by
  have hNonneg : 0 ≤ ∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P :=
    integral_nonneg fun ω' ↦ vecNormSq_nonneg _
  have hEq :
      (fun ω ↦ vecNormSq (localZFVecStochastic Gmd P j ω)) =
        fun ω ↦ (∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P)⁻¹ *
          vecNormSq (localZFRawVec (Gmd ω) j) := by
    ext ω
    exact vecNormSq_localZFVecStochastic_eq Gmd P j hNonneg ω
  rw [hEq]
  exact hInt.const_mul _

/-- Under positive expected unnormalized squared norm, the measure-theoretic local ZF precoder
`localZFVecStochastic` has unit expected squared Euclidean norm:
$\mathbb{E}\{\|\mathbf{w}_{mj}^{\mathrm{d}}\|^2\} = 1$. -/
theorem integral_vecNormSq_localZFVecStochastic {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    (j : J) (hPos : 0 < ∫ ω, vecNormSq (localZFRawVec (Gmd ω) j) ∂P) :
    ∫ ω, vecNormSq (localZFVecStochastic Gmd P j ω) ∂P = 1 := by
  have hEq :
      (fun ω ↦ vecNormSq (localZFVecStochastic Gmd P j ω)) =
        fun ω ↦ (∫ ω', vecNormSq (localZFRawVec (Gmd ω') j) ∂P)⁻¹ *
          vecNormSq (localZFRawVec (Gmd ω) j) := by
    ext ω
    exact vecNormSq_localZFVecStochastic_eq Gmd P j (le_of_lt hPos) ω
  rw [hEq, integral_const_mul, inv_mul_cancel₀ (ne_of_gt hPos)]

/-- Pointwise at any realization $\omega$ with invertible local Gram matrix, the stochastically
normalized local ZF precoder cancels local estimated intra-group interference for $j \neq j'$. -/
theorem localZFVecStochastic_cancels_local_interference {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] (Gmd : Ω → Matrix (Fin L) J ℂ) (P : Measure Ω)
    {ω : Ω} (hInv : IsUnit ((Gmd ω)ᴴ * Gmd ω).det) {j j' : J} (hne : j ≠ j') :
    hermInner (fun l ↦ Gmd ω l j) (localZFVecStochastic Gmd P j' ω) = 0 := by
  rw [localZFVecStochastic_def]
  exact localZF_cancels_local_interference (Gmd ω) _ hInv hne

/-- Expected squared Euclidean norm $\mu_{mt} = \mathbb{E}\{\|\mathbf{w}_{mt}^{\mathrm{c}}\|^2\}$
of the centralized precoding vector at AP $m$ for user $t$. -/
noncomputable def muExp {Ω : Type*} [MeasurableSpace Ω] {M K L : ℕ} (P : Measure Ω)
    (wc : Ω → Fin M → Fin K → Fin L → ℂ) (m : Fin M) (t : Fin K) : ℝ :=
  ∫ ω, vecNormSq (wc ω m t) ∂P

theorem muExp_def {Ω : Type*} [MeasurableSpace Ω] {M K L : ℕ} (P : Measure Ω)
    (wc : Ω → Fin M → Fin K → Fin L → ℂ) (m : Fin M) (t : Fin K) :
    muExp P wc m t = ∫ ω, vecNormSq (wc ω m t) ∂P := by
  rfl

theorem muExp_nonneg {Ω : Type*} [MeasurableSpace Ω] {M K L : ℕ} (P : Measure Ω)
    (wc : Ω → Fin M → Fin K → Fin L → ℂ) (m : Fin M) (t : Fin K) :
    0 ≤ muExp P wc m t :=
  integral_nonneg fun ω ↦ vecNormSq_nonneg (wc ω m t)

private theorem norm_hermInner_le_avg_vecNormSq {L : ℕ} (u v : Fin L → ℂ) :
    ‖hermInner u v‖ ≤ (vecNormSq u + vecNormSq v) / 2 := by
  rw [hermInner_def, vecNormSq_def, vecNormSq_def, ← sum_add_distrib, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖u l‖ - ‖v l‖)]

private theorem norm_star_mul_le_avg_sq (z w : ℂ) :
    ‖star z * w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private noncomputable def scaledPrecoder {M K L : ℕ} (Kc : Finset (Fin K))
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (m : Fin M)
    (p : (Fin M → Fin K → Fin L → ℂ) × (Fin M → Fin K → Fin L → ℂ))
    (k : Fin K) : Fin L → ℂ :=
  if k ∈ Kc then fun l ↦ (Real.sqrt (ηc k) : ℂ) * p.1 m k l
  else fun l ↦ (Real.sqrt (ηd m k) : ℂ) * p.2 m k l

private theorem continuous_hermInner_scaledPrecoder {M K L : ℕ} (Kc : Finset (Fin K))
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (m : Fin M) (k k' : Fin K) :
    Continuous (fun p : (Fin M → Fin K → Fin L → ℂ) × (Fin M → Fin K → Fin L → ℂ) ↦
      hermInner (scaledPrecoder Kc ηc ηd m p k) (scaledPrecoder Kc ηc ηd m p k')) := by
  simp only [hermInner_def]
  have hCont : ∀ j : Fin K, ∀ l : Fin L,
      Continuous (fun p : (Fin M → Fin K → Fin L → ℂ) × (Fin M → Fin K → Fin L → ℂ) ↦
        scaledPrecoder Kc ηc ηd m p j l) := by
    intro j l
    unfold scaledPrecoder
    split_ifs <;> fun_prop
  fun_prop

private theorem vecNormSq_scaledPrecoder_of_mem {M K L : ℕ} {Kc : Finset (Fin K)}
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (m : Fin M)
    (wc wd : Fin M → Fin K → Fin L → ℂ) {k : Fin K} (hk : k ∈ Kc) (hηc : 0 ≤ ηc k) :
    vecNormSq (scaledPrecoder Kc ηc ηd m (wc, wd) k) = ηc k * vecNormSq (wc m k) := by
  have hv : scaledPrecoder Kc ηc ηd m (wc, wd) k = fun l ↦ (Real.sqrt (ηc k) : ℂ) * wc m k l := by
    ext l; simp [scaledPrecoder, hk]
  rw [hv, vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hηc]

private theorem vecNormSq_scaledPrecoder_of_notMem {M K L : ℕ} {Kc : Finset (Fin K)}
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (m : Fin M)
    (wc wd : Fin M → Fin K → Fin L → ℂ) {k : Fin K} (hk : k ∉ Kc) (hηd : 0 ≤ ηd m k) :
    vecNormSq (scaledPrecoder Kc ηc ηd m (wc, wd) k) = ηd m k * vecNormSq (wd m k) := by
  have hv : scaledPrecoder Kc ηc ηd m (wc, wd) k =
      fun l ↦ (Real.sqrt (ηd m k) : ℂ) * wd m k l := by
    ext l; simp [scaledPrecoder, hk]
  rw [hv, vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hηd]

private theorem vecNormSq_transmittedSignalCentralized_eq_double_sum {M K L : ℕ}
    {Kc Kd : Finset (Fin K)} (hDisj : Disjoint Kc Kd) (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (m : Fin M) :
    (vecNormSq (transmittedSignalCentralized Kc Kd ηc ηd wc wd x m) : ℂ) =
      ∑ k ∈ Kc ∪ Kd, ∑ k' ∈ Kc ∪ Kd,
        (star (x k) * x k') *
          hermInner (scaledPrecoder Kc ηc ηd m (wc, wd) k)
            (scaledPrecoder Kc ηc ηd m (wc, wd) k') := by
  have hSig :
      transmittedSignalCentralized Kc Kd ηc ηd wc wd x m =
        fun l ↦ ∑ k ∈ Kc ∪ Kd, scaledPrecoder Kc ηc ηd m (wc, wd) k l * x k := by
    ext l
    rw [transmittedSignalCentralized_def, transmittedSignal_apply, sum_union hDisj]
    congr 1
    · refine sum_congr rfl fun k hk ↦ ?_; simp [scaledPrecoder, hk]
    · refine sum_congr rfl fun k hk ↦ ?_
      simp [scaledPrecoder, Finset.disjoint_right.mp hDisj hk]
  rw [← hermInner_self_eq_vecNormSq, hSig, hermInner_sum_left]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hermInner_sum_right]
  refine sum_congr rfl fun k' _ ↦ ?_
  have hL :
      (fun l ↦ scaledPrecoder Kc ηc ηd m (wc, wd) k l * x k) =
        fun l ↦ x k * scaledPrecoder Kc ηc ηd m (wc, wd) k l := by ext l; ring
  have hR :
      (fun l ↦ scaledPrecoder Kc ηc ηd m (wc, wd) k' l * x k') =
        fun l ↦ x k' * scaledPrecoder Kc ηc ηd m (wc, wd) k' l := by ext l; ring
  rw [hL, hR, hermInner_smul_left, hermInner_smul_right]
  ring

/-- Measure-theoretic derivation of the expected AP transmit power: when the information symbol
vector $\mathbf{x}$ is independent of the random precoders $(\mathbf{w}^{\mathrm{c}},
\mathbf{w}^{\mathrm{d}})$, the symbols are pairwise independent with zero mean and unit energy,
and each distributed precoder has unit expected squared norm, the expected squared norm of the
precoded signal $\mathbf{s}_m$ equals
$\sum_{k \in \mathcal{K}_{\mathrm{c}}} \eta_k^{\mathrm{c}} \mu_{mk} +
\sum_{k \in \mathcal{K}_{\mathrm{d}}} \eta_{mk}^{\mathrm{d}}$. -/
theorem integral_vecNormSq_transmittedSignalCentralized_eq_apTransmitPower
    {Ω : Type*} [MeasurableSpace Ω] {M K L : ℕ} (P : Measure Ω)
    {Kc Kd : Finset (Fin K)} (hDisj : Disjoint Kc Kd)
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ)
    (wc wd : Ω → Fin M → Fin K → Fin L → ℂ) (x : Ω → Fin K → ℂ) (m : Fin M)
    (hηc : ∀ k ∈ Kc, 0 ≤ ηc k) (hηd : ∀ k ∈ Kd, 0 ≤ ηd m k)
    (hIndep : IndepFun x (fun ω ↦ (wc ω, wd ω)) P)
    (hIndepX : ∀ k ∈ Kc ∪ Kd, ∀ k' ∈ Kc ∪ Kd, k ≠ k' →
      IndepFun (fun ω ↦ x ω k) (fun ω ↦ x ω k') P)
    (hMeasX : ∀ k ∈ Kc ∪ Kd, AEStronglyMeasurable (fun ω ↦ x ω k) P)
    (hMeasWc : ∀ k ∈ Kc, ∀ l : Fin L, AEStronglyMeasurable (fun ω ↦ wc ω m k l) P)
    (hMeasWd : ∀ k ∈ Kd, ∀ l : Fin L, AEStronglyMeasurable (fun ω ↦ wd ω m k l) P)
    (hZeroMeanX : ∀ k ∈ Kc ∪ Kd, ∫ ω, x ω k ∂P = 0)
    (hUnitX : ∀ k ∈ Kc ∪ Kd, ∫ ω, ‖x ω k‖ ^ 2 ∂P = 1)
    (hIntX : ∀ k ∈ Kc ∪ Kd, Integrable (fun ω ↦ ‖x ω k‖ ^ 2) P)
    (hIntWc : ∀ k ∈ Kc, Integrable (fun ω ↦ vecNormSq (wc ω m k)) P)
    (hIntWd : ∀ k ∈ Kd, Integrable (fun ω ↦ vecNormSq (wd ω m k)) P)
    (hUnitWd : ∀ k ∈ Kd, ∫ ω, vecNormSq (wd ω m k) ∂P = 1) :
    ∫ ω, vecNormSq (transmittedSignalCentralized Kc Kd ηc ηd (wc ω) (wd ω) (x ω) m) ∂P =
      apTransmitPower Kc Kd (muExp P wc) ηd ηc m := by
  let v : Ω → Fin K → Fin L → ℂ := fun ω k ↦ scaledPrecoder Kc ηc ηd m (wc ω, wd ω) k
  have hOfReal : ∀ f : Ω → ℝ, ((∫ ω, f ω ∂P : ℝ) : ℂ) = ∫ ω, (f ω : ℂ) ∂P :=
    fun f ↦ (integral_ofReal (𝕜 := ℂ) (f := f)).symm
  have hMeasV : ∀ k ∈ Kc ∪ Kd, ∀ l : Fin L, AEStronglyMeasurable (fun ω ↦ v ω k l) P := by
    intro k hk l
    rcases mem_union.mp hk with hkC | hkD
    · have hEq : (fun ω ↦ v ω k l) = fun ω ↦ (Real.sqrt (ηc k) : ℂ) * wc ω m k l := by
        ext ω; simp [v, scaledPrecoder, hkC]
      rw [hEq]; exact (hMeasWc k hkC l).const_mul _
    · have hNotC : k ∉ Kc := Finset.disjoint_right.mp hDisj hkD
      have hEq : (fun ω ↦ v ω k l) = fun ω ↦ (Real.sqrt (ηd m k) : ℂ) * wd ω m k l := by
        ext ω; simp [v, scaledPrecoder, hNotC]
      rw [hEq]; exact (hMeasWd k hkD l).const_mul _
  have hIntVNorm : ∀ k ∈ Kc ∪ Kd, Integrable (fun ω ↦ vecNormSq (v ω k)) P := by
    intro k hk
    rcases mem_union.mp hk with hkC | hkD
    · simp_rw [v, vecNormSq_scaledPrecoder_of_mem ηc ηd m _ _ hkC (hηc k hkC)]
      exact (hIntWc k hkC).const_mul _
    · have hNotC : k ∉ Kc := Finset.disjoint_right.mp hDisj hkD
      simp_rw [v, vecNormSq_scaledPrecoder_of_notMem ηc ηd m _ _ hNotC (hηd k hkD)]
      exact (hIntWd k hkD).const_mul _
  have hIndepPair : ∀ k k' : Fin K,
      IndepFun (fun ω ↦ star (x ω k) * x ω k') (fun ω ↦ hermInner (v ω k) (v ω k')) P := by
    intro k k'
    have hF : Continuous (fun z : Fin K → ℂ ↦ star (z k) * z k') := by fun_prop
    have hG := continuous_hermInner_scaledPrecoder (L := L) Kc ηc ηd m k k'
    exact hIndep.comp hF.measurable hG.measurable
  have hIntXPair : ∀ k ∈ Kc ∪ Kd, ∀ k' ∈ Kc ∪ Kd,
      Integrable (fun ω ↦ star (x ω k) * x ω k') P := fun k hk k' hk' ↦
    Integrable.mono' (((hIntX k hk).add (hIntX k' hk')).div_const 2)
      ((continuous_star.comp_aestronglyMeasurable (hMeasX k hk)).mul (hMeasX k' hk'))
      (Filter.Eventually.of_forall fun ω ↦ norm_star_mul_le_avg_sq (x ω k) (x ω k'))
  have hIntVPair : ∀ k ∈ Kc ∪ Kd, ∀ k' ∈ Kc ∪ Kd,
      Integrable (fun ω ↦ hermInner (v ω k) (v ω k')) P := by
    intro k hk k' hk'
    refine Integrable.mono' (((hIntVNorm k hk).add (hIntVNorm k' hk')).div_const 2) ?_
      (Filter.Eventually.of_forall fun ω ↦ norm_hermInner_le_avg_vecNormSq (v ω k) (v ω k'))
    have hHerm : (fun ω ↦ hermInner (v ω k) (v ω k')) =
        fun ω ↦ ∑ l : Fin L, star (v ω k l) * v ω k' l := by ext ω; rw [hermInner_def]
    rw [hHerm]
    exact Finset.aestronglyMeasurable_fun_sum univ fun l _ ↦
      (continuous_star.comp_aestronglyMeasurable (hMeasV k hk l)).mul (hMeasV k' hk' l)
  have hIntProd : ∀ k ∈ Kc ∪ Kd, ∀ k' ∈ Kc ∪ Kd,
      Integrable (fun ω ↦ (star (x ω k) * x ω k') * hermInner (v ω k) (v ω k')) P :=
    fun k hk k' hk' ↦
      (hIndepPair k k').integrable_mul (hIntXPair k hk k' hk') (hIntVPair k hk k' hk')
  apply Complex.ofReal_injective
  rw [hOfReal]
  have hRewrite :
      (fun ω ↦ (vecNormSq (transmittedSignalCentralized Kc Kd ηc ηd (wc ω) (wd ω) (x ω) m) : ℂ)) =
        fun ω ↦ ∑ k ∈ Kc ∪ Kd, ∑ k' ∈ Kc ∪ Kd,
          (star (x ω k) * x ω k') * hermInner (v ω k) (v ω k') := by
    ext ω
    exact vecNormSq_transmittedSignalCentralized_eq_double_sum hDisj ηc ηd (wc ω) (wd ω) (x ω) m
  rw [hRewrite, integral_finsetSum _ fun k hk ↦
    integrable_finsetSum _ fun k' hk' ↦ hIntProd k hk k' hk']
  have hTerm : ∀ k ∈ Kc ∪ Kd,
      (∫ ω, ∑ k' ∈ Kc ∪ Kd, (star (x ω k) * x ω k') * hermInner (v ω k) (v ω k') ∂P) =
        ((∫ ω, vecNormSq (v ω k) ∂P : ℝ) : ℂ) := by
    intro k hk
    rw [integral_finsetSum _ fun k' hk' ↦ hIntProd k hk k' hk', sum_eq_single k]
    · rw [(hIndepPair k k).integral_fun_mul_eq_mul_integral
        (hIntXPair k hk k hk).aestronglyMeasurable (hIntVPair k hk k hk).aestronglyMeasurable]
      have hXSelf : (∫ ω, star (x ω k) * x ω k ∂P) = 1 := by
        have hEq : (fun ω ↦ star (x ω k) * x ω k) = fun ω ↦ ((‖x ω k‖ ^ 2 : ℝ) : ℂ) := by
          ext ω
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [hEq, ← hOfReal, hUnitX k hk, Complex.ofReal_one]
      have hVSelf :
          (∫ ω, hermInner (v ω k) (v ω k) ∂P) = ((∫ ω, vecNormSq (v ω k) ∂P : ℝ) : ℂ) := by
        have hEq : (fun ω ↦ hermInner (v ω k) (v ω k)) = fun ω ↦ (vecNormSq (v ω k) : ℂ) := by
          ext ω; exact hermInner_self_eq_vecNormSq (v ω k)
        rw [hEq, ← hOfReal]
      rw [hXSelf, hVSelf, one_mul]
    · intro k' hk' hne
      rw [(hIndepPair k k').integral_fun_mul_eq_mul_integral
        (hIntXPair k hk k' hk').aestronglyMeasurable (hIntVPair k hk k' hk').aestronglyMeasurable]
      have hIndepStar : IndepFun (fun ω ↦ star (x ω k)) (fun ω ↦ x ω k') P :=
        (hIndepX k hk k' hk' (Ne.symm hne)).comp continuous_star.measurable measurable_id
      have hXZero : (∫ ω, star (x ω k) * x ω k' ∂P) = 0 := by
        rw [hIndepStar.integral_fun_mul_eq_mul_integral
          (continuous_star.comp_aestronglyMeasurable (hMeasX k hk)) (hMeasX k' hk'),
          hZeroMeanX k' hk', mul_zero]
      rw [hXZero, zero_mul]
    · intro hkNot; exact absurd hk hkNot
  rw [sum_congr rfl hTerm, apTransmitPower_def, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_sum, sum_union hDisj]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    simp_rw [v, vecNormSq_scaledPrecoder_of_mem ηc ηd m _ _ hk (hηc k hk),
      integral_const_mul, muExp_def]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hNotC : k ∉ Kc := Finset.disjoint_right.mp hDisj hk
    simp_rw [v, vecNormSq_scaledPrecoder_of_notMem ηc ηd m _ _ hNotC (hηd k hk),
      integral_const_mul, hUnitWd k hk, mul_one]

/-! ### Joint Non-Vacuity Witness -/

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.count

private theorem isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoinMeasure := by
  constructor
  rw [fairCoinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private theorem integral_fairCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (2 : ℝ)⁻¹ • (f false + f true) := by
  rw [fairCoinMeasure, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [ENNReal.toReal_inv, add_comm]

/-- Concrete finite probability space (`(Bool × Bool) × Bool` with product uniform probability
measure, independent BPSK symbols $\pm 1$ driven by $\omega.1$, $M = 1, K = 2, L = 2$,
$\mathcal{K}_{\mathrm{c}} = \{0\}$, $\mathcal{K}_{\mathrm{d}} = \{1\}$, and genuinely random
non-constant invertible channel matrices and precoders driven by $\omega.2$ independently of the
symbols) jointly witnessing all hypotheses, non-constancy, and conclusions of both
`integral_vecNormSq_localZFVecStochastic` and
`integral_vecNormSq_transmittedSignalCentralized_eq_apTransmitPower`. -/
theorem stochastic_apTransmitPower_nonvacuous :
    ∃ (P : Measure ((Bool × Bool) × Bool)) (_ : IsProbabilityMeasure P)
      (Kc Kd : Finset (Fin 2)) (ηc : Fin 2 → ℝ) (ηd : Fin 1 → Fin 2 → ℝ)
      (Gmd : ((Bool × Bool) × Bool) → Matrix (Fin 2) Kd ℂ)
      (wc wd : ((Bool × Bool) × Bool) → Fin 1 → Fin 2 → Fin 2 → ℂ)
      (x : ((Bool × Bool) × Bool) → Fin 2 → ℂ),
      Disjoint Kc Kd ∧
      (∀ k ∈ Kc, 0 ≤ ηc k) ∧
      (∀ k ∈ Kd, 0 ≤ ηd 0 k) ∧
      (∃ ω₁ ω₂, Gmd ω₁ ≠ Gmd ω₂) ∧
      (∃ ω₁ ω₂, wc ω₁ ≠ wc ω₂) ∧
      (∃ ω₁ ω₂, wd ω₁ ≠ wd ω₂) ∧
      (∀ j : Kd, 0 < ∫ ω, vecNormSq (localZFRawVec (Gmd ω) j) ∂P) ∧
      (∀ j : Kd, ∫ ω, vecNormSq (localZFVecStochastic Gmd P j ω) ∂P = 1) ∧
      IndepFun x (fun ω ↦ (wc ω, wd ω)) P ∧
      (∀ k ∈ Kc ∪ Kd, ∀ k' ∈ Kc ∪ Kd, k ≠ k' →
        IndepFun (fun ω ↦ x ω k) (fun ω ↦ x ω k') P) ∧
      (∀ k ∈ Kc ∪ Kd, ∫ ω, x ω k ∂P = 0) ∧
      (∀ k ∈ Kc ∪ Kd, ∫ ω, ‖x ω k‖ ^ 2 ∂P = 1) ∧
      (∀ k ∈ Kd, ∫ ω, vecNormSq (wd ω 0 k) ∂P = 1) ∧
      (∫ ω, vecNormSq (transmittedSignalCentralized Kc Kd ηc ηd (wc ω) (wd ω) (x ω) 0) ∂P =
        apTransmitPower Kc Kd (muExp P wc) ηd ηc 0) := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoin
  let P1 : Measure (Bool × Bool) := fairCoinMeasure.prod fairCoinMeasure
  have : IsProbabilityMeasure P1 := inferInstance
  let P : Measure ((Bool × Bool) × Bool) := P1.prod fairCoinMeasure
  have hProb : IsProbabilityMeasure P := inferInstance
  let Kc : Finset (Fin 2) := {0}
  let Kd : Finset (Fin 2) := {1}
  have hDisj : Disjoint Kc Kd := by decide
  let ηc : Fin 2 → ℝ := fun _ ↦ 3
  let ηd : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 2
  let GmdBase : Bool → Matrix (Fin 2) Kd ℂ :=
    fun b l _ ↦ if l = 0 then (if b then (2 : ℂ) else 4) else 0
  let Gmd : ((Bool × Bool) × Bool) → Matrix (Fin 2) Kd ℂ :=
    fun ω l _ ↦ if l = 0 then (if ω.2 then (2 : ℂ) else 4) else 0
  let wcBase : Bool → Fin 1 → Fin 2 → Fin 2 → ℂ :=
    fun b _ _ l ↦ if l = 0 then (if b then (1 : ℂ) else 2) else 0
  let wc : ((Bool × Bool) × Bool) → Fin 1 → Fin 2 → Fin 2 → ℂ :=
    fun ω _ _ l ↦ if l = 0 then (if ω.2 then (1 : ℂ) else 2) else 0
  let wd : ((Bool × Bool) × Bool) → Fin 1 → Fin 2 → Fin 2 → ℂ :=
    fun ω _ k ↦ if hk : k ∈ Kd then localZFVecStochastic Gmd P ⟨k, hk⟩ ω else 0
  let wdBase : Bool → Fin 1 → Fin 2 → Fin 2 → ℂ :=
    fun b _ k ↦ if hk : k ∈ Kd then
      localZFVec (GmdBase b)
        (fun j' ↦ ∫ ω', vecNormSq (localZFRawVec (Gmd ω') j') ∂P) ⟨k, hk⟩
    else 0
  let bpsk : Bool → ℂ := fun b ↦ if b then 1 else -1
  let xBase : (Bool × Bool) → Fin 2 → ℂ :=
    fun p k ↦ if k = 0 then bpsk p.1 else bpsk p.2
  let x : ((Bool × Bool) × Bool) → Fin 2 → ℂ :=
    fun ω k ↦ if k = 0 then bpsk ω.1.1 else bpsk ω.1.2
  have hRawNorm : ∀ (j : Kd) (ω : (Bool × Bool) × Bool),
      vecNormSq (localZFRawVec (Gmd ω) j) = if ω.2 then (1 / 4 : ℝ) else 1 / 16 := by
    intro j ω
    have hGram : (Gmd ω)ᴴ * Gmd ω =
        Matrix.of fun _ _ ↦ (if ω.2 then (4 : ℂ) else 16) := by
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply]
      cases h2 : ω.2 <;> simp [Gmd, h2] <;> norm_num
    have hDet : ((Gmd ω)ᴴ * Gmd ω).det = if ω.2 then (4 : ℂ) else 16 := by
      have : Unique Kd := ⟨⟨j⟩, fun a ↦ Subtype.ext <|
        (Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp j.2).symm⟩
      rw [hGram, Matrix.det_unique]
      simp
    have hInv : IsUnit ((Gmd ω)ᴴ * Gmd ω).det := by
      rw [hDet]
      cases ω.2 <;> exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hOrth := localZFRaw_desired_gain (Gmd ω) hInv j
    have h1 : localZFRawVec (Gmd ω) j 1 = 0 := by
      rw [localZFRawVec_apply, localZFRawMatrix_def, Matrix.mul_apply]
      refine sum_eq_zero fun a _ ↦ ?_
      simp [Gmd]
    cases h2 : ω.2
    · have hEntry0 : hermInner (fun l ↦ Gmd ω l j) (localZFRawVec (Gmd ω) j) =
          4 * localZFRawVec (Gmd ω) j 0 := by
        rw [hermInner_def, Fin.sum_univ_two]
        simp [Gmd, h2]
      have h0 : localZFRawVec (Gmd ω) j 0 = 1 / 4 := by
        rw [hEntry0] at hOrth
        linear_combination hOrth / 4
      rw [vecNormSq_def, Fin.sum_univ_two, h0, h1]
      norm_num
    · have hEntry0 : hermInner (fun l ↦ Gmd ω l j) (localZFRawVec (Gmd ω) j) =
          2 * localZFRawVec (Gmd ω) j 0 := by
        rw [hermInner_def, Fin.sum_univ_two]
        simp [Gmd, h2]
      have h0 : localZFRawVec (Gmd ω) j 0 = 1 / 2 := by
        rw [hEntry0] at hOrth
        linear_combination hOrth / 2
      rw [vecNormSq_def, Fin.sum_univ_two, h0, h1]
      norm_num
  have hRawInt : ∀ j : Kd,
      ∫ ω, vecNormSq (localZFRawVec (Gmd ω) j) ∂P = 5 / 32 := by
    intro j
    simp_rw [hRawNorm j]
    change ∫ ω : (Bool × Bool) × Bool,
      (if ω.2 then (1 / 4 : ℝ) else 1 / 16) ∂(P1.prod fairCoinMeasure) = 5 / 32
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_fairCoin, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    rw [integral_const]
    simp
    norm_num
  have hRawPos : ∀ j : Kd, 0 < ∫ ω, vecNormSq (localZFRawVec (Gmd ω) j) ∂P := by
    intro j
    rw [hRawInt j]
    norm_num
  have hStochUnit : ∀ j : Kd, ∫ ω, vecNormSq (localZFVecStochastic Gmd P j ω) ∂P = 1 :=
    fun j ↦ integral_vecNormSq_localZFVecStochastic Gmd P j (hRawPos j)
  have hGmdNC : ∃ ω₁ ω₂, Gmd ω₁ ≠ Gmd ω₂ := by
    refine ⟨((false, false), true), ((false, false), false), fun hEq ↦ ?_⟩
    have h0 := congrFun (congrFun hEq 0) ⟨1, by simp [Kd]⟩
    simp [Gmd] at h0
  have hWcNC : ∃ ω₁ ω₂, wc ω₁ ≠ wc ω₂ := by
    refine ⟨((false, false), true), ((false, false), false), fun hEq ↦ ?_⟩
    have h0 := congrFun (congrFun (congrFun hEq 0) 0) 0
    simp [wc] at h0
  have hWdNC : ∃ ω₁ ω₂, wd ω₁ ≠ wd ω₂ := by
    refine ⟨((false, false), true), ((false, false), false), fun hEq ↦ ?_⟩
    have h1Mem : (1 : Fin 2) ∈ Kd := by simp [Kd]
    let j1 : Kd := ⟨1, h1Mem⟩
    have hVecEq : wd ((false, false), true) 0 1 = wd ((false, false), false) 0 1 :=
      congrFun (congrFun hEq 0) 1
    have hNormEq : vecNormSq (wd ((false, false), true) 0 1) =
        vecNormSq (wd ((false, false), false) 0 1) := congrArg vecNormSq hVecEq
    simp only [wd, h1Mem, ↓reduceDIte] at hNormEq
    rw [vecNormSq_localZFVecStochastic_eq Gmd P j1 (le_of_lt (hRawPos j1)),
      vecNormSq_localZFVecStochastic_eq Gmd P j1 (le_of_lt (hRawPos j1)),
      hRawInt j1, hRawNorm j1, hRawNorm j1] at hNormEq
    norm_num at hNormEq
  have hIndepMain : IndepFun x (fun ω ↦ (wc ω, wd ω)) P := by
    have hProd : IndepFun (fun ω : (Bool × Bool) × Bool ↦ xBase ω.1)
        (fun ω ↦ (wcBase ω.2, wdBase ω.2)) (P1.prod fairCoinMeasure) :=
      indepFun_prod (X := xBase) (Y := fun b ↦ (wcBase b, wdBase b))
        Measurable.of_discrete Measurable.of_discrete
    have hXEq : x = fun ω ↦ xBase ω.1 := rfl
    have hWEq : (fun ω ↦ (wc ω, wd ω)) = fun ω ↦ (wcBase ω.2, wdBase ω.2) := by
      ext ω
      · rfl
      · rfl
    rw [hXEq, hWEq]
    exact hProd
  have hIndepPairX : ∀ k ∈ Kc ∪ Kd, ∀ k' ∈ Kc ∪ Kd, k ≠ k' →
      IndepFun (fun ω ↦ x ω k) (fun ω ↦ x ω k') P := by
    intro k _ k' _ hne
    have hFstSnd1 : IndepFun (fun p : Bool × Bool ↦ bpsk p.1) (fun p ↦ bpsk p.2) P1 :=
      indepFun_prod Measurable.of_discrete Measurable.of_discrete
    have hFstSnd : IndepFun (fun ω : (Bool × Bool) × Bool ↦ bpsk ω.1.1)
        (fun ω ↦ bpsk ω.1.2) P := by
      refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
      have h1 := indepFun_iff_measure_inter_preimage_eq_mul.mp hFstSnd1 s t hs ht
      have hPre : ∀ A : Set (Bool × Bool), P (Prod.fst ⁻¹' A) = P1 A := fun A ↦ by
        have hEq : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Bool) := by
          ext ⟨a, b⟩
          simp
        rw [hEq, Measure.prod_prod, measure_univ, mul_one]
      have hInter :
          (fun ω : (Bool × Bool) × Bool ↦ bpsk ω.1.1) ⁻¹' s ∩
              (fun ω : (Bool × Bool) × Bool ↦ bpsk ω.1.2) ⁻¹' t =
            Prod.fst ⁻¹' ((fun p : Bool × Bool ↦ bpsk p.1) ⁻¹' s ∩
              (fun p : Bool × Bool ↦ bpsk p.2) ⁻¹' t) := rfl
      have hS : (fun ω : (Bool × Bool) × Bool ↦ bpsk ω.1.1) ⁻¹' s =
          Prod.fst ⁻¹' ((fun p : Bool × Bool ↦ bpsk p.1) ⁻¹' s) := rfl
      have hT : (fun ω : (Bool × Bool) × Bool ↦ bpsk ω.1.2) ⁻¹' t =
          Prod.fst ⁻¹' ((fun p : Bool × Bool ↦ bpsk p.2) ⁻¹' t) := rfl
      rw [hInter, hS, hT, hPre, hPre, hPre]
      exact h1
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hne
    · exact hFstSnd
    · exact hFstSnd.symm
    · exact absurd rfl hne
  have hZeroMeanX : ∀ k ∈ Kc ∪ Kd, ∫ ω, x ω k ∂P = 0 := by
    intro k _
    fin_cases k
    · change ∫ ω : (Bool × Bool) × Bool, bpsk ω.1.1 ∂(P1.prod fairCoinMeasure) = 0
      rw [integral_prod _ Integrable.of_finite]
      simp only [integral_const, probReal_univ, one_smul]
      change ∫ p : Bool × Bool, bpsk p.1 ∂(fairCoinMeasure.prod fairCoinMeasure) = 0
      rw [integral_prod _ Integrable.of_finite]
      simp [integral_fairCoin, bpsk]
    · change ∫ ω : (Bool × Bool) × Bool, bpsk ω.1.2 ∂(P1.prod fairCoinMeasure) = 0
      rw [integral_prod _ Integrable.of_finite]
      simp only [integral_const, probReal_univ, one_smul]
      change ∫ p : Bool × Bool, bpsk p.2 ∂(fairCoinMeasure.prod fairCoinMeasure) = 0
      rw [integral_prod _ Integrable.of_finite]
      simp [integral_fairCoin, bpsk]
  have hUnitX : ∀ k ∈ Kc ∪ Kd, ∫ ω, ‖x ω k‖ ^ 2 ∂P = 1 := by
    intro k _
    have hNorm : ∀ ω : (Bool × Bool) × Bool, ‖x ω k‖ ^ 2 = 1 := by
      rintro ⟨⟨b1, b2⟩, b3⟩
      fin_cases k <;> cases b1 <;> cases b2 <;> simp [x, bpsk]
    simp_rw [hNorm]
    rw [integral_const]
    simp
  have hUnitWd : ∀ k ∈ Kd, ∫ ω, vecNormSq (wd ω 0 k) ∂P = 1 := by
    intro k hk
    have hEq : (fun ω ↦ vecNormSq (wd ω 0 k)) =
        fun ω ↦ vecNormSq (localZFVecStochastic Gmd P ⟨k, hk⟩ ω) := by
      ext ω; simp [wd, hk]
    rw [hEq]
    exact hStochUnit ⟨k, hk⟩
  have hηcPos : ∀ k ∈ Kc, 0 ≤ ηc k := fun _ _ ↦ by norm_num [ηc]
  have hηdPos : ∀ k ∈ Kd, 0 ≤ ηd 0 k := fun _ _ ↦ by norm_num [ηd]
  have hPower :=
    integral_vecNormSq_transmittedSignalCentralized_eq_apTransmitPower P hDisj ηc ηd wc wd x 0
      hηcPos hηdPos hIndepMain hIndepPairX
      (fun _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
      (fun _ _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
      (fun _ _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
      hZeroMeanX hUnitX
      (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite)
      hUnitWd
  exact ⟨P, hProb, Kc, Kd, ηc, ηd, Gmd, wc, wd, x, hDisj, hηcPos, hηdPos,
    hGmdNC, hWcNC, hWdNC, hRawPos, hStochUnit, hIndepMain, hIndepPairX,
    hZeroMeanX, hUnitX, hUnitWd, hPower⟩

attribute [nolint defsWithUnderscore] localZFVecStochastic muExp

end Papers.arxiv_2510_12406
