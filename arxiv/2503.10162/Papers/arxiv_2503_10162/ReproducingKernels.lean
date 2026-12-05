module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana, Hunduma
   Legesse Geleta, "Bounded Composition Operators on Hilbert Space of Complex-Valued Harmonic
   Functions", arXiv:2503.10162 (v1), https://arxiv.org/abs/2503.10162. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10162.PoissonBounds

/-!
# Reproducing-Kernel Norm Bounds and Characterization on $H_h^2(\mathbb{D})$

Formalizes Lemma 3.7, Theorem 3.8, Corollary 3.9, and Theorem 3.10 of Gebrehana and Geleta
(`arXiv:2503.10162v1`, `main.tex:420-493`) under standard Lean axioms: the adjoint formula
$C_\phi^* K_\alpha = K_{\phi(\alpha)}$, the two-sided operator norm estimate
$(1 - |\phi(0)|^2)^{-1/2} \le \|C_\phi\|_{H_h^2(\mathbb{D})} \le 4(1 - |\phi(0)|^2)^{-1/2}$,
and the sharp reproducing-kernel characterization of composition operators on $H_h^2(\mathbb{D})$
together with the $\mathbb{C}$-linear reflection counterexample $(Tf)(z) = f(\bar{z})$.

## Main declarations

* `Papers.arxiv_2503_10162.adjoint_compOp_reproducingKernel`: Lemma 3.7,
  $C_\phi^* K_\alpha = K_{\phi(\alpha)}$.
* `Papers.arxiv_2503_10162.norm_compOp_bounds`,
  `Papers.arxiv_2503_10162.norm_compOp_bounds_of_apply_zero`: Theorem 3.8 and Corollary 3.9,
  two-sided operator norm estimate $(1 - |\phi(0)|^2)^{-1/2} \le \|C_\phi\| \le
  4(1 - |\phi(0)|^2)^{-1/2}$ and specialization at $\phi(0) = 0$.
* `Papers.arxiv_2503_10162.isCompositionOperator_iff_adjoint_reproducingKernel`,
  `Papers.arxiv_2503_10162.isCompositionOperator_iff_adjoint_componentKernels`,
  `Papers.arxiv_2503_10162.exists_nonidentity_isCompositionOperator`,
  `Papers.arxiv_2503_10162.hardyReflect`, `Papers.arxiv_2503_10162.conjReflectOp`,
  `Papers.arxiv_2503_10162.not_isCompositionOperator_conjReflectOp`,
  `Papers.arxiv_2503_10162.not_exists_comp_eval_conjReflectOp`,
  `Papers.arxiv_2503_10162.not_forall_isCompositionOperator_iff_adjoint_reproducingKernel`:
  Theorem 3.10, sharp reproducing-kernel characterization of composition operators on
  $H_h^2(\mathbb{D})$, concrete non-identity composition operator witness, and the
  $\mathbb{C}$-linear unitary reflection counterexample $(Tf)(z) = f(\bar{z})$.

## Source correspondence

In `main.tex` (`arXiv:2503.10162v1`, Section 3.2):
- Lemma 3.7 (`main.tex:420-422`): `adjoint_compOp_reproducingKernel`.
- Theorem 3.8 (`main.tex:423-466`): `le_norm_compOp`, `norm_compOp_le_four_div`,
  `norm_compOp_bounds`.
- Corollary 3.9 (`main.tex:467-469`): `norm_compOp_bounds_of_apply_zero`.
- Theorem 3.10 (`main.tex:472-493`): `isCompositionOperator_iff_adjoint_reproducingKernel`,
  `isCompositionOperator_iff_adjoint_componentKernels`,
  `exists_nonidentity_isCompositionOperator`,
  `adjoint_conjReflectOp_reproducingKernel`, `not_isCompositionOperator_conjReflectOp`,
  `not_exists_comp_eval_conjReflectOp`,
  `not_forall_isCompositionOperator_iff_adjoint_reproducingKernel`.

## Formalization notes

In Theorem 3.10 (`main.tex:472-493`), invariance of the diagonal reproducing-kernel family
$\{K_\alpha : \alpha \in \mathbb{D}\}$ under $T^*$ is necessary but not sufficient for a
bounded $\mathbb{C}$-linear operator $T$ on $H_h^2(\mathbb{D})$ to be a composition operator,
even among unitary operators commuting with the anti-unitary swap involution $J(h, g) = (g, h)$:
indeed, the $\mathbb{C}$-linear reflection $(Tf)(z) = f(\bar{z})$ (`conjReflectOp`) satisfies
$T^* K_\alpha = K_{\bar{\alpha}}$ and $T \circ J = J \circ T$, yet $T(z) = \bar{z}$ is not
analytic (`not_isCompositionOperator_conjReflectOp`, `not_exists_comp_eval_conjReflectOp`).
Requiring additionally that $T$ preserves the holomorphic subspace $H^2(\mathbb{D}) \oplus \{0\}$
and commutes pointwise with $J$ (or equivalently that $T^*$ preserves the component kernels
$(k_\alpha, 0)$ and $(0, k_\alpha)$ with a common target parameter $\alpha'$) yields the sharp
equivalences.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10162

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Adjoint Action on Reproducing Kernels and Norm Bounds (Lemma 3.7 – Cor. 3.9) -/

/-- Lemma 3.7: For every analytic self-map $\phi : \mathbb{D} \to \mathbb{D}$ and $\alpha \in
\mathbb{D}$, $C_\phi^* K_\alpha = K_{\phi(\alpha)}$. -/
theorem adjoint_compOp_reproducingKernel {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (α : Metric.ball (0 : ℂ) 1) :
    ContinuousLinearMap.adjoint (compOp hφ hmaps) (reproducingKernel α) =
      reproducingKernel ⟨φ α, hmaps α.property⟩ := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    inner_reproducingKernel, eval_compOp hφ hmaps f α.property]

/-- Lower operator norm bound in Theorem 3.8:
$\frac{1}{\sqrt{1 - |\phi(0)|^2}} \le \|C_\phi\|_{H_h^2(\mathbb{D})}$. -/
theorem le_norm_compOp {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    1 / Real.sqrt (1 - ‖φ 0‖ ^ 2) ≤ ‖compOp hφ hmaps‖ := by
  let α₀ : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hadj := adjoint_compOp_reproducingKernel hφ hmaps α₀
  have hnorm_eq :
      ‖reproducingKernel ⟨φ 0, hmaps α₀.property⟩‖ =
        ‖ContinuousLinearMap.adjoint (compOp hφ hmaps) (reproducingKernel α₀)‖ :=
    congrArg norm hadj.symm
  have hle := (ContinuousLinearMap.adjoint (compOp hφ hmaps)).le_opNorm (reproducingKernel α₀)
  rw [ContinuousLinearMap.adjoint.norm_map] at hle
  rw [norm_reproducingKernel] at hnorm_eq hle
  simp only [α₀, norm_zero, sq, mul_zero, sub_zero, Real.sqrt_one, div_one] at hle
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 2 / Real.sqrt (1 - ‖φ 0‖ ^ 2) ≤ ‖compOp hφ hmaps‖ * Real.sqrt 2 := by
    linarith [hnorm_eq, hle]
  have hden : 0 < Real.sqrt (1 - ‖φ 0‖ ^ 2) := by
    have h0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (Metric.mem_ball_self zero_lt_one))
    exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (φ 0)])
  rw [div_le_iff₀ hden]
  rw [div_le_iff₀ hden] at h1
  nlinarith

/-- Upper operator norm bound in Theorem 3.8:
$\|C_\phi\|_{H_h^2(\mathbb{D})} \le \frac{4}{\sqrt{1 - |\phi(0)|^2}}$. -/
theorem norm_compOp_le_four_div {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ‖compOp hφ hmaps‖ ≤ 4 / Real.sqrt (1 - ‖φ 0‖ ^ 2) := by
  have hφ0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (Metric.mem_ball_self zero_lt_one))
  have hsub : 0 < 1 - ‖φ 0‖ := by linarith
  have hadd : 0 < 1 + ‖φ 0‖ := by linarith [norm_nonneg (φ 0)]
  have hsq : 0 < 1 - ‖φ 0‖ ^ 2 := by nlinarith [norm_nonneg (φ 0)]
  have hratio : (1 + ‖φ 0‖) / (1 - ‖φ 0‖) = (1 + ‖φ 0‖) ^ 2 / (1 - ‖φ 0‖ ^ 2) := by
    have hfac : 1 - ‖φ 0‖ ^ 2 = (1 - ‖φ 0‖) * (1 + ‖φ 0‖) := by ring
    rw [hfac]
    field_simp [hsub.ne', hadd.ne']
  have hsqrt : Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ≤ 2 / Real.sqrt (1 - ‖φ 0‖ ^ 2) := by
    rw [hratio, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hadd.le]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  calc ‖compOp hφ hmaps‖
      ≤ 2 * Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := norm_compOp_le hφ hmaps
    _ ≤ 2 * (2 / Real.sqrt (1 - ‖φ 0‖ ^ 2)) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = 4 / Real.sqrt (1 - ‖φ 0‖ ^ 2) := by ring

/-- Theorem 3.8: Two-sided operator norm estimate
$\frac{1}{\sqrt{1 - |\phi(0)|^2}} \le \|C_\phi\|_{H_h^2(\mathbb{D})} \le
\frac{4}{\sqrt{1 - |\phi(0)|^2}}$. -/
theorem norm_compOp_bounds {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    1 / Real.sqrt (1 - ‖φ 0‖ ^ 2) ≤ ‖compOp hφ hmaps‖ ∧
      ‖compOp hφ hmaps‖ ≤ 4 / Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
  ⟨le_norm_compOp hφ hmaps, norm_compOp_le_four_div hφ hmaps⟩

/-- Corollary 3.9: If $\phi(0) = 0$, then $1 \le \|C_\phi\|_{H_h^2(\mathbb{D})} \le 4$. -/
theorem norm_compOp_bounds_of_apply_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (h0 : φ 0 = 0) :
    1 ≤ ‖compOp hφ hmaps‖ ∧ ‖compOp hφ hmaps‖ ≤ 4 := by
  have hb := norm_compOp_bounds hφ hmaps
  rw [h0, norm_zero] at hb
  norm_num at hb
  exact hb

/-! ### 2. Reproducing-Kernel Characterization of Composition Operators (Theorem 3.10) -/

private lemma harmonicHardySpace_split (f : HarmonicHardySpace) :
    f = ofPair (holoPart f) 0 + ofPair 0 (antiHoloPart f) := by
  rw [ofPair_add, add_zero, zero_add]
  exact harmonicHardySpace_ext (holoPart_ofPair _ _).symm (antiHoloPart_ofPair _ _).symm

/-- Theorem 3.10 (sharp reproducing-kernel characterization): a bounded $\mathbb{C}$-linear
operator $T$ on $H_h^2(\mathbb{D})$ is a composition operator $C_\phi$ if and only if:
(1) $T^*$ maps $\{K_\alpha : \alpha \in \mathbb{D}\}$ into itself,
(2) $T$ preserves the holomorphic subspace $H^2(\mathbb{D}) \oplus \{0\}$, and
(3) $T$ commutes pointwise with the anti-unitary swap involution $J(h, g) = (g, h)$. -/
theorem isCompositionOperator_iff_adjoint_reproducingKernel
    (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace) :
    IsCompositionOperator T ↔
      (∀ α : Metric.ball (0 : ℂ) 1, ∃ α' : Metric.ball (0 : ℂ) 1,
        ContinuousLinearMap.adjoint T (reproducingKernel α) = reproducingKernel α') ∧
      (∀ h : TauCeti.HardySpace, antiHoloPart (T (ofPair h 0)) = 0) ∧
      (∀ f : HarmonicHardySpace, T (conjugationSwap f) = conjugationSwap (T f)) := by
  rw [isCompositionOperator_iff]
  constructor
  · rintro ⟨φ, hφ, hmaps, rfl⟩
    refine ⟨fun α ↦ ⟨⟨φ α, hmaps α.property⟩, adjoint_compOp_reproducingKernel hφ hmaps α⟩, ?_, ?_⟩
    · intro h
      simp [antiHoloPart_compOp]
    · intro f
      exact compOp_comm_conjugationSwap hφ hmaps f
  · rintro ⟨hk, hholo, hcomm⟩
    let f₁ : HarmonicHardySpace := ofPair (TauCeti.hardyBasis 1) 0
    let φ : ℂ → ℂ := fun z ↦ (holoPart (T f₁)).diskFunction z
    have hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      (holoPart (T f₁)).differentiableOn_diskFunction
    have hφ_mem : ∀ α : Metric.ball (0 : ℂ) 1,
        ∃ α' : Metric.ball (0 : ℂ) 1,
          ContinuousLinearMap.adjoint T (reproducingKernel α) = reproducingKernel α' ∧
            φ α = (α' : ℂ) := by
      intro α
      obtain ⟨α', hα'⟩ := hk α
      refine ⟨α', hα', ?_⟩
      have h1 := inner_reproducingKernel α (T f₁)
      rw [← ContinuousLinearMap.adjoint_inner_left, hα', inner_reproducingKernel] at h1
      have hlhs : eval (T f₁) α = φ α := by
        rw [eval_def, hholo (TauCeti.hardyBasis 1), TauCeti.HardySpace.diskFunction_zero,
          map_zero, add_zero]
      have hrhs : eval f₁ α' = (α' : ℂ) := by
        simp [f₁, eval_ofPair, TauCeti.HardySpace.diskFunction_hardyBasis]
      rw [hlhs, hrhs] at h1
      exact h1.symm
    have hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      obtain ⟨α', _, hval⟩ := hφ_mem ⟨z, hz⟩
      rw [hval]
      exact α'.property
    have hφ_spec : ∀ α : Metric.ball (0 : ℂ) 1,
        ContinuousLinearMap.adjoint T (reproducingKernel α) =
          reproducingKernel ⟨φ α, hmaps α.property⟩ := by
      intro α
      obtain ⟨α', hα', hval⟩ := hφ_mem α
      have hsub : (⟨φ α, hmaps α.property⟩ : Metric.ball (0 : ℂ) 1) = α' := Subtype.ext hval
      rwa [hsub]
    refine ⟨φ, hφ, hmaps, ?_⟩
    have hT_holo : ∀ h : TauCeti.HardySpace,
        T (ofPair h 0) = compOp hφ hmaps (ofPair h 0) := by
      intro h
      apply harmonicHardySpace_ext
      · apply sub_eq_zero.mp
        rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
        intro z hz
        have hsub_disk :
            (holoPart (T (ofPair h 0)) - holoPart (compOp hφ hmaps (ofPair h 0))).diskFunction z =
              (holoPart (T (ofPair h 0))).diskFunction z -
                (holoPart (compOp hφ hmaps (ofPair h 0))).diskFunction z := by
          have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [sub_eq_add_neg, ← neg_one_smul ℂ,
            TauCeti.HardySpace.diskFunction_add _ _ hz',
            TauCeti.HardySpace.diskFunction_smul]
          ring
        rw [hsub_disk, Pi.zero_apply, sub_eq_zero]
        have h1 := inner_reproducingKernel ⟨z, hz⟩ (T (ofPair h 0))
        rw [← ContinuousLinearMap.adjoint_inner_left, hφ_spec ⟨z, hz⟩,
          inner_reproducingKernel] at h1
        simp only [eval_ofPair, TauCeti.HardySpace.diskFunction_zero, map_zero, add_zero] at h1
        rw [eval_def, hholo h, TauCeti.HardySpace.diskFunction_zero, map_zero, add_zero] at h1
        rw [← h1, holoPart_compOp, holoPart_ofPair, diskFunction_compHardySpace hφ hmaps h hz]
      · rw [hholo h, antiHoloPart_compOp, antiHoloPart_ofPair, map_zero]
    ext f : 1
    have hswap_anti : ofPair 0 (antiHoloPart f) =
        conjugationSwap (ofPair (antiHoloPart f) 0) :=
      (conjugationSwap_ofPair (antiHoloPart f) 0).symm
    rw [harmonicHardySpace_split f, map_add, map_add, hT_holo (holoPart f), hswap_anti,
      hcomm (ofPair (antiHoloPart f) 0), hT_holo (antiHoloPart f), compOp_comm_conjugationSwap]

/-- Equivalent componentwise kernel characterization of composition operators on
$H_h^2(\mathbb{D})$: $T = C_\phi$ if and only if for every $\alpha \in \mathbb{D}$, there exists
$\alpha' \in \mathbb{D}$ such that $T^*(k_\alpha, 0) = (k_{\alpha'}, 0)$ and
$T^*(0, k_\alpha) = (0, k_{\alpha'})$. -/
theorem isCompositionOperator_iff_adjoint_componentKernels
    (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace) :
    IsCompositionOperator T ↔
      ∀ α : Metric.ball (0 : ℂ) 1, ∃ α' : Metric.ball (0 : ℂ) 1,
        ContinuousLinearMap.adjoint T
            (ofPair (TauCeti.HardySpace.reproducingKernel α) 0) =
          ofPair (TauCeti.HardySpace.reproducingKernel α') 0 ∧
        ContinuousLinearMap.adjoint T
            (ofPair 0 (TauCeti.HardySpace.reproducingKernel α)) =
          ofPair 0 (TauCeti.HardySpace.reproducingKernel α') := by
  constructor
  · rw [isCompositionOperator_iff]
    rintro ⟨φ, hφ, hmaps, rfl⟩ α
    refine ⟨⟨φ α, hmaps α.property⟩, ?_, ?_⟩
    · refine ext_inner_right ℂ fun f ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_eq, inner_eq,
        holoPart_ofPair, antiHoloPart_ofPair, holoPart_ofPair, antiHoloPart_ofPair,
        holoPart_compOp, antiHoloPart_compOp]
      simp only [inner_zero_right, add_zero, TauCeti.HardySpace.inner_reproducingKernel,
        diskFunction_compHardySpace hφ hmaps (holoPart f) α.property]
    · refine ext_inner_right ℂ fun f ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_eq, inner_eq,
        holoPart_ofPair, antiHoloPart_ofPair, holoPart_ofPair, antiHoloPart_ofPair,
        holoPart_compOp, antiHoloPart_compOp, inner_zero_left, inner_zero_left, zero_add, zero_add]
      rw [← inner_conj_symm (compHardySpace hφ hmaps (antiHoloPart f))
          (TauCeti.HardySpace.reproducingKernel α),
        TauCeti.HardySpace.inner_reproducingKernel,
        diskFunction_compHardySpace hφ hmaps (antiHoloPart f) α.property,
        ← inner_conj_symm (antiHoloPart f)
          (TauCeti.HardySpace.reproducingKernel ⟨φ α, hmaps α.property⟩),
        TauCeti.HardySpace.inner_reproducingKernel]
  · intro hk
    rw [isCompositionOperator_iff_adjoint_reproducingKernel]
    refine ⟨?_, ?_, ?_⟩
    · intro α
      obtain ⟨α', h1, h2⟩ := hk α
      refine ⟨α', ?_⟩
      have hsum : reproducingKernel α =
          ofPair (TauCeti.HardySpace.reproducingKernel α) 0 +
            ofPair 0 (TauCeti.HardySpace.reproducingKernel α) := by
        apply harmonicHardySpace_ext <;> simp
      have hsum' : reproducingKernel α' =
          ofPair (TauCeti.HardySpace.reproducingKernel α') 0 +
            ofPair 0 (TauCeti.HardySpace.reproducingKernel α') := by
        apply harmonicHardySpace_ext <;> simp
      rw [hsum, map_add, h1, h2, ← hsum']
    · intro h
      apply sub_eq_zero.mp
      rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
      intro z hz
      obtain ⟨α', _, h2⟩ := hk ⟨z, hz⟩
      have hinner :
          ⟪ofPair 0 (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩), T (ofPair h 0)⟫_ℂ =
            starRingEnd ℂ ((antiHoloPart (T (ofPair h 0))).diskFunction z) := by
        rw [inner_eq, holoPart_ofPair, antiHoloPart_ofPair, inner_zero_left, zero_add,
          ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel]
      rw [← ContinuousLinearMap.adjoint_inner_left, h2, inner_eq,
        holoPart_ofPair, antiHoloPart_ofPair] at hinner
      simp only [inner_zero_left, add_zero] at hinner
      simpa using congrArg (starRingEnd ℂ) hinner.symm
    · intro f
      apply harmonicHardySpace_ext
      · apply sub_eq_zero.mp
        rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
        intro z hz
        obtain ⟨α', h1, h2⟩ := hk ⟨z, hz⟩
        have hsub_disk :
            (holoPart (T (conjugationSwap f)) -
              holoPart (conjugationSwap (T f))).diskFunction z =
              (holoPart (T (conjugationSwap f))).diskFunction z -
                (holoPart (conjugationSwap (T f))).diskFunction z := by
          have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [sub_eq_add_neg, ← neg_one_smul ℂ,
            TauCeti.HardySpace.diskFunction_add _ _ hz',
            TauCeti.HardySpace.diskFunction_smul]
          ring
        rw [hsub_disk, Pi.zero_apply, sub_eq_zero, holoPart_conjugationSwap]
        have hlhs :
            ⟪ofPair (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩) 0,
              T (conjugationSwap f)⟫_ℂ =
              (holoPart (T (conjugationSwap f))).diskFunction z := by
          rw [inner_eq, holoPart_ofPair, antiHoloPart_ofPair, inner_zero_right, add_zero,
            TauCeti.HardySpace.inner_reproducingKernel]
        have hrhs :
            ⟪ofPair 0 (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩), T f⟫_ℂ =
              starRingEnd ℂ ((antiHoloPart (T f)).diskFunction z) := by
          rw [inner_eq, holoPart_ofPair, antiHoloPart_ofPair, inner_zero_left, zero_add,
            ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel]
        rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_eq,
          holoPart_ofPair, antiHoloPart_ofPair, inner_zero_right, add_zero,
          TauCeti.HardySpace.inner_reproducingKernel, holoPart_conjugationSwap] at hlhs
        rw [← ContinuousLinearMap.adjoint_inner_left, h2, inner_eq,
          holoPart_ofPair, antiHoloPart_ofPair, inner_zero_left, zero_add,
          ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel] at hrhs
        have hrhs' : (antiHoloPart (T f)).diskFunction z = (antiHoloPart f).diskFunction α' := by
          have hconj := congrArg (starRingEnd ℂ) hrhs
          simpa using hconj.symm
        rw [← hlhs, hrhs']
      · apply sub_eq_zero.mp
        rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
        intro z hz
        obtain ⟨α', h1, h2⟩ := hk ⟨z, hz⟩
        have hsub_disk :
            (antiHoloPart (T (conjugationSwap f)) -
              antiHoloPart (conjugationSwap (T f))).diskFunction z =
              (antiHoloPart (T (conjugationSwap f))).diskFunction z -
                (antiHoloPart (conjugationSwap (T f))).diskFunction z := by
          have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [sub_eq_add_neg, ← neg_one_smul ℂ,
            TauCeti.HardySpace.diskFunction_add _ _ hz',
            TauCeti.HardySpace.diskFunction_smul]
          ring
        rw [hsub_disk, Pi.zero_apply, sub_eq_zero, antiHoloPart_conjugationSwap]
        have hlhs :
            ⟪ofPair 0 (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩),
              T (conjugationSwap f)⟫_ℂ =
              starRingEnd ℂ ((antiHoloPart (T (conjugationSwap f))).diskFunction z) := by
          rw [inner_eq, holoPart_ofPair, antiHoloPart_ofPair, inner_zero_left, zero_add,
            ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel]
        have hrhs :
            ⟪ofPair (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩) 0, T f⟫_ℂ =
              (holoPart (T f)).diskFunction z := by
          rw [inner_eq, holoPart_ofPair, antiHoloPart_ofPair, inner_zero_right, add_zero,
            TauCeti.HardySpace.inner_reproducingKernel]
        rw [← ContinuousLinearMap.adjoint_inner_left, h2, inner_eq,
          holoPart_ofPair, antiHoloPart_ofPair, inner_zero_left, zero_add,
          ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
          antiHoloPart_conjugationSwap] at hlhs
        rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_eq,
          holoPart_ofPair, antiHoloPart_ofPair, inner_zero_right, add_zero,
          TauCeti.HardySpace.inner_reproducingKernel] at hrhs
        have hlhs' : (antiHoloPart (T (conjugationSwap f))).diskFunction z =
            (holoPart f).diskFunction α' := by
          have hconj := congrArg (starRingEnd ℂ) hlhs
          simpa using hconj.symm
        rw [hlhs', ← hrhs]

/-- Non-vacuity witness for Theorem 3.10: the composition operator $C_\phi$ induced by
$\phi(z) = \frac{1}{2} z$ is a non-identity bounded composition operator on
$H_h^2(\mathbb{D})$. -/
theorem exists_nonidentity_isCompositionOperator :
    ∃ T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace,
      IsCompositionOperator T ∧ T ≠ ContinuousLinearMap.id ℂ HarmonicHardySpace := by
  let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z
  have hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    ((differentiable_const (1 / 2 : ℂ)).mul differentiable_id).differentiableOn
  have hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [φ]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  refine ⟨compOp hφ hmaps, (isCompositionOperator_iff _).mpr ⟨φ, hφ, hmaps, rfl⟩, fun hEq ↦ ?_⟩
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h1 := congrArg (fun S : HarmonicHardySpace →L[ℂ] HarmonicHardySpace ↦
    eval (S (ofPair (TauCeti.hardyBasis 1) 0)) (1 / 2 : ℂ)) hEq
  rw [eval_compOp hφ hmaps _ hz, ContinuousLinearMap.id_apply] at h1
  simp only [φ, eval_ofPair, TauCeti.HardySpace.diskFunction_zero, map_zero, add_zero,
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_one] at h1
  norm_num at h1

/-- Anti-unitary reflection involution $x(z) \mapsto \overline{x(\bar{z})}$ on
`TauCeti.HardySpace`, transported from `Complex.DiskHardySpace.conjInvolution 2`. -/
def hardyReflect : TauCeti.HardySpace ≃ₗᵢ⋆[ℂ] TauCeti.HardySpace :=
  toDiskHardySpace.trans ((Complex.DiskHardySpace.conjInvolution 2).trans toDiskHardySpace.symm)

@[simp]
theorem diskFunction_hardyReflect (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (hardyReflect x).diskFunction z = starRingEnd ℂ (x.diskFunction (starRingEnd ℂ z)) := by
  have hstar : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_conj]
    exact mem_ball_zero_iff.mp hz
  simp only [hardyReflect, LinearIsometryEquiv.trans_apply, diskFunction_toDiskHardySpace_symm _ hz,
    Complex.DiskHardySpace.conjInvolution_apply, Complex.star_def,
    toDiskHardySpace_apply_of_mem _ hstar]

@[simp]
theorem hardyReflect_hardyBasis (n : ℕ) :
    hardyReflect (TauCeti.hardyBasis n) = TauCeti.hardyBasis n := by
  apply sub_eq_zero.mp
  rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, ← neg_one_smul ℂ,
    TauCeti.HardySpace.diskFunction_add _ _ hz',
    TauCeti.HardySpace.diskFunction_smul,
    diskFunction_hardyReflect _ hz,
    TauCeti.HardySpace.diskFunction_hardyBasis,
    TauCeti.HardySpace.diskFunction_hardyBasis]
  simp

/-- Bounded $\mathbb{C}$-linear unitary reflection operator $(T f)(z) = f(\bar{z})$ on
$H_h^2(\mathbb{D})$, acting as $(h, g) \mapsto (S g, S h)$ where
$(S x)(z) = \overline{x(\bar{z})}$. -/
def conjReflectOp : HarmonicHardySpace →L[ℂ] HarmonicHardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofPair (hardyReflect (antiHoloPart f)) (hardyReflect (holoPart f))
      map_add' := fun f₁ f₂ ↦ by
        apply harmonicHardySpace_ext <;> simp [map_add]
      map_smul' := fun c f ↦ by
        apply harmonicHardySpace_ext
        · simp [holoPart_smul, antiHoloPart_smul, map_smulₛₗ]
        · simp [holoPart_smul, antiHoloPart_smul, map_smulₛₗ] }
    1
    (fun f ↦ by
      simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖ofPair (hardyReflect (antiHoloPart f)) (hardyReflect (holoPart f))‖ ^ 2 =
          ‖f‖ ^ 2 := by
        simp only [norm_sq_eq, holoPart_ofPair, antiHoloPart_ofPair, LinearIsometryEquiv.norm_map]
        ring
      have hA := norm_nonneg (ofPair (hardyReflect (antiHoloPart f)) (hardyReflect (holoPart f)))
      have hB := norm_nonneg f
      exact ((sq_eq_sq₀ hA hB).mp hsq).le)

theorem conjReflectOp_apply (f : HarmonicHardySpace) :
    conjReflectOp f = ofPair (hardyReflect (antiHoloPart f)) (hardyReflect (holoPart f)) := by
  simp only [conjReflectOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem holoPart_conjReflectOp (f : HarmonicHardySpace) :
    holoPart (conjReflectOp f) = hardyReflect (antiHoloPart f) := by
  rw [conjReflectOp_apply, holoPart_ofPair]

@[simp]
theorem antiHoloPart_conjReflectOp (f : HarmonicHardySpace) :
    antiHoloPart (conjReflectOp f) = hardyReflect (holoPart f) := by
  rw [conjReflectOp_apply, antiHoloPart_ofPair]

@[simp]
theorem eval_conjReflectOp (f : HarmonicHardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (conjReflectOp f) z = eval f (starRingEnd ℂ z) := by
  rw [eval_def, holoPart_conjReflectOp, antiHoloPart_conjReflectOp,
    diskFunction_hardyReflect _ hz, diskFunction_hardyReflect _ hz, eval_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, add_comm]

/-- The adjoint of `conjReflectOp` maps $K_\alpha$ to $K_{\bar{\alpha}}$ for every
$\alpha \in \mathbb{D}$. -/
theorem adjoint_conjReflectOp_reproducingKernel (α : Metric.ball (0 : ℂ) 1) :
    ContinuousLinearMap.adjoint conjReflectOp (reproducingKernel α) =
      reproducingKernel
        ⟨starRingEnd ℂ (α : ℂ), by
          rw [mem_ball_zero_iff, Complex.norm_conj]
          exact mem_ball_zero_iff.mp α.property⟩ := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    eval_conjReflectOp f α.property, inner_reproducingKernel]

/-- `conjReflectOp` commutes pointwise with the swap involution `conjugationSwap`. -/
theorem conjReflectOp_comm_conjugationSwap (f : HarmonicHardySpace) :
    conjReflectOp (conjugationSwap f) = conjugationSwap (conjReflectOp f) := by
  apply harmonicHardySpace_ext <;> simp

/-- `conjReflectOp` sends the holomorphic coordinate $z \mapsto z$ to $\bar{z}$. -/
theorem conjReflectOp_apply_hardyBasis_one :
    conjReflectOp (ofPair (TauCeti.hardyBasis 1) 0) = ofPair 0 (TauCeti.hardyBasis 1) := by
  apply harmonicHardySpace_ext
  · simp [holoPart_conjReflectOp]
  · simp [antiHoloPart_conjReflectOp]

/-- Counterexample to the unguarded statement of Theorem 3.10 (`main.tex:472-493`): the bounded
$\mathbb{C}$-linear reflection operator $(Tf)(z) = f(\bar{z})$ (`conjReflectOp`) satisfies
$T^* K_\alpha = K_{\bar{\alpha}}$ for every $\alpha \in \mathbb{D}$ (and commutes with
`conjugationSwap`), yet $T$ is not a composition operator. -/
theorem not_isCompositionOperator_conjReflectOp :
    ¬ IsCompositionOperator conjReflectOp := by
  rw [isCompositionOperator_iff]
  rintro ⟨φ, hφ, hmaps, hT⟩
  have h1 := congrArg (fun S : HarmonicHardySpace →L[ℂ] HarmonicHardySpace ↦
    antiHoloPart (S (ofPair (TauCeti.hardyBasis 1) 0))) hT
  rw [conjReflectOp_apply_hardyBasis_one, antiHoloPart_ofPair, antiHoloPart_compOp,
    antiHoloPart_ofPair, map_zero] at h1
  have hnorm : ‖TauCeti.hardyBasis 1‖ = ‖(0 : TauCeti.HardySpace)‖ := congrArg norm h1
  rw [norm_zero, TauCeti.hardyBasis.orthonormal.1 1] at hnorm
  exact one_ne_zero hnorm

/-- `conjReflectOp` cannot agree on pointwise evaluations with composition by any complex
differentiable self-map on $\mathbb{D}$. -/
theorem not_exists_comp_eval_conjReflectOp :
    ¬ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      ∀ (f : HarmonicHardySpace) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        eval (conjReflectOp f) z = eval f (φ z) := by
  rintro ⟨φ, hφ, _, hev⟩
  have hagree : Set.EqOn φ (starRingEnd ℂ) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have h1 := hev (ofPair (TauCeti.hardyBasis 1) 0) hz
    rw [eval_conjReflectOp _ hz, eval_ofPair, eval_ofPair] at h1
    simp only [TauCeti.HardySpace.diskFunction_zero, map_zero, add_zero,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_one] at h1
    exact h1.symm
  have hdiff0 : DifferentiableAt ℂ (starRingEnd ℂ) 0 :=
    (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one)) fun z hz ↦ (hagree hz).symm)
  obtain ⟨d, hd⟩ := hdiff0
  have hfdR : HasFDerivAt (starRingEnd ℂ) (d.restrictScalars ℝ) 0 := hd.restrictScalars ℝ
  have hconjR : HasFDerivAt (starRingEnd ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have heq_fderiv := hfdR.unique hconjR
  have h1 : d 1 = 1 := by simpa using DFunLike.congr_fun heq_fderiv (1 : ℂ)
  have hI : d Complex.I = -Complex.I := by simpa using DFunLike.congr_fun heq_fderiv Complex.I
  rw [show d Complex.I = Complex.I • d 1 from by rw [← map_smul, smul_eq_mul, mul_one],
    h1, smul_eq_mul, mul_one] at hI
  have him := congrArg Complex.im hI
  norm_num at him

/-- Explicit negation of the unguarded equivalence claiming that every bounded $\mathbb{C}$-linear
operator whose adjoint preserves `{reproducingKernel α}` is a composition operator. -/
theorem not_forall_isCompositionOperator_iff_adjoint_reproducingKernel :
    ¬ ∀ T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace,
      (IsCompositionOperator T ↔
        ∀ α : Metric.ball (0 : ℂ) 1, ∃ α' : Metric.ball (0 : ℂ) 1,
          ContinuousLinearMap.adjoint T (reproducingKernel α) = reproducingKernel α') := by
  intro hall
  have hT := (hall conjReflectOp).mpr fun α ↦
    ⟨⟨starRingEnd ℂ (α : ℂ), by
        rw [mem_ball_zero_iff, Complex.norm_conj]
        exact mem_ball_zero_iff.mp α.property⟩,
      adjoint_conjReflectOp_reproducingKernel α⟩
  exact not_isCompositionOperator_conjReflectOp hT

end Papers.arxiv_2503_10162
