module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15556.Defs
public import Papers.arxiv_2502_15556.ChebyshevMatrix
public import Papers.arxiv_2502_15556.PiThirdSearch
public import Papers.arxiv_2502_15556.FixedPoint
public import Papers.arxiv_2502_15556.LowerBound
public import Papers.arxiv_2502_15556.CircuitAndApplications

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses jointly satisfying
all hypotheses of the headline definitions and theorems of `arXiv:2502.15556`:

- `witness_fixedPointSearch_csp`: Continuous search on $A = [0, 4] \subset \mathbb{R}$,
  $Q = [0, 1]$, $\lambda = 1/4$, $\delta = 1/4$, $q = 2$ invoking
  `fixedPointSearch_csp_query_complexity`.
- `witness_theorem1_lowerBound`: Non-trivial $1$-query Grover `QueryAlgorithm` on
  $A = [0, 1] \subset \mathbb{R}$ achieving exact success probability $p = 1$ on every measurable
  $Q \subseteq [0, 1]$ of relative measure $1/4$, jointly witnessing all hypotheses of
  `theorem1_lowerBound_ceil` and `theorem1_lowerBound_exact_overlap`.
- `witness_piThirdSearch`: $\pi/3$ fixed-point search on $A = [0, 4]$, $Q = [0, 1]$, $\delta = 1/4$,
  $m = 2$ ($q_2 = 4$ queries) witnessing `piThirdSearch_successProb`, `piThirdSearch_query_suff`,
  and `piThirdSearch_query_lower`.
- `witness_rosenbrock_and_noise`: Concrete Rosenbrock disk ($A = \{x_1^2 + x_2^2 \le 2\}$, area
  $2\pi$, minimizer $(1, 1) \in A$, $\mathrm{vol}(Q) > 0$) and noisy depolarizing state witness
  using `Cslib.Quantum.IsDensityMatrix`.
- `witness_spectralSearch_continuous_and_discrete`: Continuous-spectrum ($E(\alpha) = \alpha$ on
  $[0, 4]$) and discrete-spectrum ($E : \mathrm{Fin}\, 4 \to \mathbb{R}$ on `Measure.count`)
  eigenstate amplification witnesses, plus a concrete cubic-phase generator witness.
-/

public section

namespace Papers.arxiv_2502_15556

open MeasureTheory Complex Cslib.Quantum
open scoped InnerProductSpace ENNReal

/-- Joint intended-domain witness for `fixedPointSearch_csp_query_complexity` (Eq. (4),
`main.tex:200-204`): on $A = [0, 4] \subset \mathbb{R}$, $Q = [0, 1]$, $\delta = 1/4$, $q = 2$,
the uniform initial state has overlap $\lambda = 1/4$ and fixed-point search achieves fidelity
$\ge 3/4$. -/
theorem witness_fixedPointSearch_csp :
    let A : Set ℝ := Set.Icc 0 4
    let Q : Set ℝ := Set.Icc 0 1
    let hA : MeasurableSet A := measurableSet_Icc
    let hQ : MeasurableSet Q := measurableSet_Icc
    let hA_lt : volume A ≠ ∞ := by simp [A, Real.volume_Icc]
    let φ : Lp ℂ 2 (volume : Measure ℝ) := uniformState volume A hA hA_lt
    let δ : ℝ := 1 / 4
    let q : ℕ := 2
    targetOverlap Q hQ φ = 1 / 4 ∧
      ∃ (hφ : ‖φ‖ = 1) (hlam0 : 0 < targetOverlap Q hQ φ),
        1 - δ ≤ ‖⟪targetState Q hQ φ,
          groverSeq hφ (norm_targetState hQ hlam0)
            (fun j ↦ ylcAlpha q δ (j + 1)) (fun j ↦ ylcBeta q δ (j + 1)) q φ⟫_ℂ‖ ^ 2 := by
  intro A Q hA hQ hA_lt φ δ q
  have hvolA : volume A = 4 := by simp [A, Real.volume_Icc]
  have hvolQ : volume Q = 1 := by simp [Q, Real.volume_Icc]
  have hA_pos : 0 < volume A := by rw [hvolA]; norm_num
  have hQA : Q ⊆ A := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hlam : targetOverlap Q hQ φ = 1 / 4 := by
    rw [targetOverlap_uniformState volume hA hQ hQA hA_pos hA_lt]
    simp [Measure.real, hvolA, hvolQ]
  have hφ : ‖φ‖ = 1 := norm_uniformState volume hA hA_pos hA_lt
  have hlam0 : 0 < targetOverlap Q hQ φ := by rw [hlam]; norm_num
  have hlam1 : targetOverlap Q hQ φ < 1 := by rw [hlam]; norm_num
  refine ⟨hlam, hφ, hlam0, ?_⟩
  refine fixedPointSearch_csp_query_complexity hQ hφ hlam0 hlam1 (by norm_num [δ])
    (by norm_num [δ]) ?_
  rw [hlam]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show δ = 1 / 4 from rfl, hsqrt]
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    have h4 : (2 / (1 / 2 : ℝ)) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num
    linarith
  norm_num [q]
  linarith

/-- Joint intended-domain witness for `QueryAlgorithm`, `theorem1_lowerBound_ceil`, and
`theorem1_lowerBound_exact_overlap` (Theorem 1, `main.tex:270-277`): a concrete $1$-query Grover
algorithm on $A = [0, 1] \subset \mathbb{R}$ achieves exact success probability $p = 1$ on every
measurable $Q \subseteq [0, 1]$ with relative measure $\lambda = 1/4$ ($n = 4$), jointly satisfying
all hypotheses of both Theorem 1 variants with $q = 1 \ge 1 / \sqrt{2}$. -/
theorem witness_theorem1_lowerBound :
    let A : Set ℝ := Set.Icc 0 1
    let lam : ℝ := 1 / 4
    let p : ℝ := 1
    MeasurableSet A ∧ 0 < volume A ∧ volume A ≠ ∞ ∧
      ∃ alg : QueryAlgorithm (volume : Measure ℝ) 1,
        (∀ (Q : Set ℝ) (hQ : MeasurableSet Q), Q ⊆ A →
          volume.real Q / volume.real A = lam →
          p ≤ ‖indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ)‖ ^ 2) ∧
        (1 / (2 * Real.sqrt 2)) *
            ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt (Nat.ceil (1 / lam) : ℕ) - 2) ≤
          (1 : ℝ) ∧
        (1 / (2 * Real.sqrt 2)) *
            ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt (Nat.floor (1 / lam) : ℕ) - 2) ≤
          (1 : ℝ) := by
  intro A lam p
  have hA : MeasurableSet A := measurableSet_Icc
  have hvolA : volume A = 1 := by simp [A, Real.volume_Icc]
  have hA_pos : 0 < volume A := by simp [hvolA]
  have hA_lt : volume A ≠ ∞ := by simp [hvolA]
  let φ : Lp ℂ 2 (volume : Measure ℝ) := uniformState volume A hA hA_lt
  have hφ : ‖φ‖ = 1 := norm_uniformState volume hA hA_pos hA_lt
  let alg : QueryAlgorithm (volume : Measure ℝ) 1 :=
    { unitaries := ![LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)),
        phaseInversionEquiv hφ Real.pi]
      phases := ![Real.pi]
      source := φ
      norm_source := hφ }
  have hsolve : ∀ (Q : Set ℝ) (hQ : MeasurableSet Q), Q ⊆ A →
      volume.real Q / volume.real A = lam →
      p ≤ ‖indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ)‖ ^ 2 := by
    intro Q hQ hQA hratio
    have hlam : targetOverlap Q hQ φ = 1 / 4 := by
      rw [targetOverlap_uniformState volume hA hQ hQA hA_pos hA_lt, hratio]
    have hlam0 : 0 < targetOverlap Q hQ φ := by rw [hlam]; norm_num
    have hlam1 : targetOverlap Q hQ φ < 1 := by rw [hlam]; norm_num
    have hdecomp := initialState_decomp hQ hφ hlam0 hlam1
    have ht : ‖targetState Q hQ φ‖ = 1 := norm_targetState hQ hlam0
    have htbar : ‖nonTargetState Q hQ φ‖ = 1 := norm_nonTargetState hQ hφ hlam1
    have horth : ⟪nonTargetState Q hQ φ, targetState Q hQ φ⟫_ℂ = 0 :=
      inner_nonTargetState_targetState Q hQ φ
    have heval_eq : evalWithOracle alg Q hQ =
        groverSeq hφ ht (fun _ ↦ Real.pi) (fun _ ↦ Real.pi) 1 φ := by
      have h1 : evalWithOracle alg Q hQ =
          phaseInversionEquiv hφ Real.pi (phaseOracle volume Q hQ Real.pi φ) := by
        rw [evalWithOracle_one]
        rfl
      have h2 : groverSeq hφ ht (fun _ ↦ Real.pi) (fun _ ↦ Real.pi) 1 φ =
          phaseInversion φ Real.pi (phaseInversion (targetState Q hQ φ) Real.pi φ) := by
        rw [groverSeq_succ_apply, groverSeq_zero, groverIter_apply]
        rfl
      rw [h1, h2, phaseInversionEquiv_apply]
      congr 1
      let v₀ : Fin 2 → ℂ :=
        ![((Real.sqrt (1 - targetOverlap Q hQ φ) : ℝ) : ℂ),
          ((Real.sqrt (targetOverlap Q hQ φ) : ℝ) : ℂ)]
      have hφv : φ = fromTwoDimCoords (nonTargetState Q hQ φ) (targetState Q hQ φ) v₀ := by
        rw [fromTwoDimCoords_eq]
        simpa [v₀] using hdecomp
      conv_lhs => arg 2; rw [hφv]
      conv_rhs => arg 2; rw [hφv]
      exact phaseOracle_eq_phaseInversion_on_twoDim hQ hlam0 Real.pi v₀
    have hprob : ‖⟪targetState Q hQ φ, evalWithOracle alg Q hQ⟫_ℂ‖ ^ 2 = 1 := by
      rw [heval_eq, standardGrover_successProb htbar ht hφ horth hlam0.le hlam1.le hdecomp 1,
        hlam]
      have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have harcsin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
        rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])]
      rw [hsqrt, harcsin, Nat.cast_one]
      have harg : (2 * (1 : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two, one_pow]
    have hcs : ‖⟪targetState Q hQ φ, evalWithOracle alg Q hQ⟫_ℂ‖ ≤
        ‖indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ)‖ := by
      have hinner_eq : ⟪targetState Q hQ φ, evalWithOracle alg Q hQ⟫_ℂ =
          ⟪targetState Q hQ φ,
            indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ)⟫_ℂ := by
        rw [← inner_indicatorProj_left, indicatorProj_targetState]
      rw [hinner_eq]
      have h := norm_inner_le_norm (𝕜 := ℂ) (targetState Q hQ φ)
        (indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ))
      simpa [ht] using h
    have hsq := mul_self_le_mul_self (norm_nonneg _) hcs
    simp only [← sq, hprob] at hsq
    exact hsq
  have hceil : (1 / (2 * Real.sqrt 2)) *
      ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt (Nat.ceil (1 / lam) : ℕ) - 2) ≤
      (1 : ℝ) := by
    have h4 : Nat.ceil (1 / lam) = 4 := by
      rw [show 1 / lam = (4 : ℕ) by norm_num [lam], Nat.ceil_natCast]
    have hsolve' : ∀ (Q : Set ℝ) (hQ : MeasurableSet Q), Q ⊆ A →
        volume.real Q / volume.real A = 1 / (Nat.ceil (1 / lam) : ℝ) →
        p ≤ ‖indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ)‖ ^ 2 := by
      intro Q hQ hQA hr
      rw [h4] at hr
      exact hsolve Q hQ hQA (by simpa [lam] using hr)
    simpa using theorem1_lowerBound_ceil volume hA hA_pos hA_lt (by norm_num [lam])
      (by norm_num [p]) alg hsolve'
  have hfloor : (1 / (2 * Real.sqrt 2)) *
      ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt (Nat.floor (1 / lam) : ℕ) - 2) ≤
      (1 : ℝ) := by
    simpa using theorem1_lowerBound_exact_overlap volume hA hA_pos hA_lt (by norm_num [lam])
      (by norm_num [lam]) (by norm_num [p]) alg hsolve
  exact ⟨hA, hA_pos, hA_lt, alg, hsolve, hceil, hfloor⟩

/-- Joint intended-domain witness for Appendix A (`piThirdSearch_successProb`,
`piThirdSearch_query_suff`, `piThirdSearch_query_lower`, `main.tex:437-469`):
on $A = [0, 4], Q = [0, 1]$ ($\lambda = 1/4$), $\delta = 1/4$, $m = 2$ ($q_2 = 4$ queries),
the $\pi/3$ search achieves exact probability $1 - (3/4)^9 \ge 3/4$. -/
theorem witness_piThirdSearch :
    let A : Set ℝ := Set.Icc 0 4
    let Q : Set ℝ := Set.Icc 0 1
    let hA : MeasurableSet A := measurableSet_Icc
    let hQ : MeasurableSet Q := measurableSet_Icc
    let hA_lt : volume A ≠ ∞ := by simp [A, Real.volume_Icc]
    let φ : Lp ℂ 2 (volume : Measure ℝ) := uniformState volume A hA hA_lt
    ∃ (hφ : ‖φ‖ = 1) (ht : ‖targetState Q hQ φ‖ = 1),
      piThirdQueryCount 2 = 4 ∧
      ‖⟪targetState Q hQ φ,
        piThirdUnitary (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ))) hφ ht 2 φ⟫_ℂ‖ ^ 2
        = 1 - (3 / 4 : ℝ) ^ 9 ∧
      (3 / 4 : ℝ) ≤ ‖⟪targetState Q hQ φ,
        piThirdUnitary (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ))) hφ ht 2 φ⟫_ℂ‖ ^ 2
      := by
  intro A Q hA hQ hA_lt φ
  have hvolA : volume A = 4 := by simp [A, Real.volume_Icc]
  have hvolQ : volume Q = 1 := by simp [Q, Real.volume_Icc]
  have hA_pos : 0 < volume A := by rw [hvolA]; norm_num
  have hQA : Q ⊆ A := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hlam : targetOverlap Q hQ φ = 1 / 4 := by
    rw [targetOverlap_uniformState volume hA hQ hQA hA_pos hA_lt]
    simp [Measure.real, hvolA, hvolQ]
  have hφ : ‖φ‖ = 1 := norm_uniformState volume hA hA_pos hA_lt
  have hlam0 : 0 < targetOverlap Q hQ φ := by rw [hlam]; norm_num
  have ht : ‖targetState Q hQ φ‖ = 1 := norm_targetState hQ hlam0
  refine ⟨hφ, ht, ?_, ?_, ?_⟩
  · have hq := two_mul_piThirdQueryCount_add_one 2
    omega
  · rw [piThirdSearch_successProb]
    change 1 - (1 - ‖⟪targetState Q hQ φ, φ⟫_ℂ‖ ^ 2) ^ (3 ^ 2) = 1 - (3 / 4 : ℝ) ^ 9
    rw [norm_sq_inner_targetState hQ hlam0, hlam]
    norm_num
  · rw [piThirdSearch_successProb]
    change (3 / 4 : ℝ) ≤ 1 - (1 - ‖⟪targetState Q hQ φ, φ⟫_ℂ‖ ^ 2) ^ (3 ^ 2)
    rw [norm_sq_inner_targetState hQ hlam0, hlam]
    norm_num

/-- Joint intended-domain witness for Section 4 (`rosenbrockDomain`, `rosenbrockTarget`,
`depolarizingChannel`, `noisySearchState_eq`, `main.tex:352-370`): verifies the Rosenbrock area
$2\pi$, minimizer $(1, 1) \in A$, strictly positive target measure $\mathrm{vol}(Q) > 0$, and
density-matrix preservation under $\eta = 1/100$ depolarizing noise. -/
theorem witness_rosenbrock_and_noise :
    let xstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ψ₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (3 / 4) : ℝ) : ℂ), ((Real.sqrt (1 / 4) : ℝ) : ℂ)]
    volume rosenbrockDomain = ENNReal.ofReal (2 * Real.pi) ∧
      xstar ∈ rosenbrockDomain ∧
      rosenbrock xstar = 0 ∧
      0 < volume rosenbrockTarget ∧
      IsDensityMatrix (depolarizingChannel (1 / 100) (pureState ψ₀)) := by
  intro xstar ψ₀
  have hnorm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    nlinarith [norm_nonneg ψ₀]
  refine ⟨volume_rosenbrockDomain, ?_, ?_, volume_rosenbrockTarget_pos, ?_⟩
  · rw [mem_rosenbrockDomain_iff]
    norm_num [xstar]
  · rw [rosenbrock_eq_zero_iff]
    norm_num [xstar]
  · exact isDensityMatrix_depolarizingChannel (by norm_num) (by norm_num)
      (isDensityMatrix_pureState hnorm)

/-- Joint intended-domain witness for Section 5 (`spectralSearch_query_complexity`,
`spectralSearch_discrete`, `cubicPhase_conjugation_deriv`, `main.tex:380-418`):
verifies continuous-spectrum amplification ($E(\alpha) = \alpha$ on $[0, 4]$), discrete-spectrum
amplification ($E : \mathrm{Fin}\, 4 \to \mathbb{R}$ on `Measure.count`), and the cubic-phase
conjugation identity on $\psi(x) = e^{i x}$. -/
theorem witness_spectralSearch_and_cubicPhase :
    let E_cont : ℝ → ℝ := id
    let A_cont : Set ℝ := Set.Icc 0 4
    let hA_cont_lt : (volume : Measure ℝ) A_cont ≠ ∞ := by simp [A_cont, Real.volume_Icc]
    let φ_cont : Lp ℂ 2 (volume : Measure ℝ) :=
      uniformState volume A_cont measurableSet_Icc hA_cont_lt
    let hQ_cont := measurableSet_spectralTarget (measurable_id : Measurable E_cont) 0 1
    let E_disc : Fin 4 → ℝ := fun i ↦ (i.val : ℝ)
    let A_disc : Set (Fin 4) := Set.univ
    let φ_disc : Lp ℂ 2 (Measure.count : Measure (Fin 4)) :=
      uniformState Measure.count A_disc MeasurableSet.univ (by simp [A_disc])
    let hQ_disc := measurableSet_spectralTarget (measurable_of_finite E_disc) 0 0
    (∃ (hφ : ‖φ_cont‖ = 1)
        (hlam0 : 0 < targetOverlap (spectralTarget E_cont 0 1) hQ_cont φ_cont),
      3 / 4 ≤ ‖⟪targetState (spectralTarget E_cont 0 1) hQ_cont φ_cont,
        groverSeq hφ (norm_targetState hQ_cont hlam0)
          (fun j ↦ ylcAlpha 2 (1 / 4) (j + 1)) (fun j ↦ ylcBeta 2 (1 / 4) (j + 1)) 2 φ_cont⟫_ℂ‖ ^ 2)
      ∧
    (∃ (hφ : ‖φ_disc‖ = 1) (hlam0 : 0 < targetOverlap (spectralTarget E_disc 0 0) hQ_disc φ_disc),
      3 / 4 ≤ ‖⟪targetState (spectralTarget E_disc 0 0) hQ_disc φ_disc,
        groverSeq hφ (norm_targetState hQ_disc hlam0)
          (fun j ↦ ylcAlpha 2 (1 / 4) (j + 1)) (fun j ↦ ylcBeta 2 (1 / 4) (j + 1)) 2 φ_disc⟫_ℂ‖ ^ 2)
      ∧
    Complex.exp (-(Complex.I * ((2 * (1 : ℝ) ^ 3 : ℝ) : ℂ))) *
      (-Complex.I * deriv (fun s : ℝ ↦
        Complex.exp (Complex.I * ((2 * s ^ 3 : ℝ) : ℂ)) * Complex.exp (Complex.I * (s : ℂ))) 1) =
      (7 : ℂ) * Complex.exp Complex.I := by
  intro E_cont A_cont hA_cont_lt φ_cont hQ_cont E_disc A_disc φ_disc hQ_disc
  have hq_bound : (Real.log (2 / Real.sqrt (1 / 4 : ℝ)) / Real.sqrt (1 / 4 : ℝ) - 1) / 2 ≤
      (2 : ℕ) := by
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
      have h4 : (2 / (1 / 2 : ℝ)) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      norm_num
      linarith
    norm_num
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hA_pos : 0 < (volume : Measure ℝ) A_cont := by simp [A_cont, Real.volume_Icc]
    have hφ : ‖φ_cont‖ = 1 := norm_uniformState volume measurableSet_Icc hA_pos hA_cont_lt
    have hset : spectralTarget E_cont 0 1 = Set.Icc (0 : ℝ) 1 := by
      ext x; rw [mem_spectralTarget_iff]; rfl
    have hsub : spectralTarget E_cont 0 1 ⊆ A_cont := by
      rw [hset]; exact Set.Icc_subset_Icc_right (by norm_num)
    have hlam : targetOverlap (spectralTarget E_cont 0 1) hQ_cont φ_cont = 1 / 4 := by
      rw [targetOverlap_uniformState volume measurableSet_Icc hQ_cont hsub hA_pos hA_cont_lt, hset]
      simp [Measure.real, Real.volume_Icc]
    have hlam0 : 0 < targetOverlap (spectralTarget E_cont 0 1) hQ_cont φ_cont := by
      rw [hlam]; norm_num
    have hlam1 : targetOverlap (spectralTarget E_cont 0 1) hQ_cont φ_cont < 1 := by
      rw [hlam]; norm_num
    refine ⟨hφ, hlam0, ?_⟩
    have hmain := spectralSearch_query_complexity (measurable_id : Measurable E_cont) 0 1 hφ
      hlam0 hlam1 (δ := 1 / 4) (by norm_num) (by norm_num) (q := 2) (by rw [hlam]; exact hq_bound)
    norm_num at hmain
    exact hmain
  · have hA_pos : 0 < (Measure.count : Measure (Fin 4)) A_disc := by simp [A_disc]
    have hA_lt : (Measure.count : Measure (Fin 4)) A_disc ≠ ∞ := by simp [A_disc]
    have hφ : ‖φ_disc‖ = 1 := norm_uniformState Measure.count MeasurableSet.univ hA_pos hA_lt
    have hset : spectralTarget E_disc 0 0 = {0} := by
      ext i
      rw [mem_spectralTarget_iff]
      fin_cases i <;> simp [E_disc]
    have hlam : targetOverlap (spectralTarget E_disc 0 0) hQ_disc φ_disc = 1 / 4 := by
      rw [targetOverlap_uniformState Measure.count MeasurableSet.univ hQ_disc (Set.subset_univ _)
        hA_pos hA_lt, hset]
      simp [Measure.real]
    have hlam0 : 0 < targetOverlap (spectralTarget E_disc 0 0) hQ_disc φ_disc := by
      rw [hlam]; norm_num
    have hlam1 : targetOverlap (spectralTarget E_disc 0 0) hQ_disc φ_disc < 1 := by
      rw [hlam]; norm_num
    refine ⟨hφ, hlam0, ?_⟩
    have hmain := spectralSearch_discrete E_disc (measurable_of_finite E_disc) 0 0 hφ hlam0 hlam1
      (δ := 1 / 4) (by norm_num) (by norm_num) (q := 2) (by rw [hlam]; exact hq_bound)
    norm_num at hmain
    exact hmain
  · have hψ : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (1 : ℂ))) 1 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I 1 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    have hc := cubicPhase_conjugation_deriv 2 hψ
    rw [hc]
    have hI : -Complex.I * (Complex.I * Complex.exp (Complex.I * (1 : ℂ))) =
        Complex.exp Complex.I := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_one]
    rw [hI]
    simp only [Complex.ofReal_one, mul_one]
    push_cast
    ring

end Papers.arxiv_2502_15556

end
