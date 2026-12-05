module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17308.QuantumWalk
public import Papers.arxiv_2503_17308.WeakOnline

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Unconditional, concrete, non-degenerate intended-domain witnesses demonstrating joint
satisfiability of the hypotheses of all headline structures and theorems formalized from
*On Quantum Perceptron Learning via Quantum Search* (`arXiv:2503.17308`).

## Main results

* `Papers.arxiv_2503_17308.witness_section3_nondegenerate`: concrete `D = 3`, `N = 3`
  linearly separable normalized dataset (`mohriHardDataset 3`) instantiating `IsMarginSeparator`,
  `lemma_1`, `lemma_2`, `theorem_1`, and `mohriHardDataset_margin_le`.
* `Papers.arxiv_2503_17308.witness_weakOnline_nondegenerate`: concrete `D = 3`, `N = 3`
  non-empty valid ellipsoid cut sequence (`ValidEllipsoidCuts`) and cutting-plane body
  instantiating `ellipsoidTrace_invariant`, `algorithm_1_ellipsoid_termination`, and
  `cuttingPlaneOracle_eq_false_iff`.
* `Papers.arxiv_2503_17308.witness_quantumWalk_nondegenerate`: concrete 2-state lazy
  reversible Markov chain (`P = [[3/4, 1/4], [1/4, 3/4]]`, `π = (1/2, 1/2)`, spectral gap `1/2`),
  quantum update unitary, Szegedy eigenvectors, nested 3-state uniform quantum sample chain
  (`r = 2`, overlap `≥ 1 / 2`), and swap-test acceptance probability.
-/

public section

namespace Papers.arxiv_2503_17308

open scoped RealInnerProductSpace InnerProductSpace
open MeasureTheory ProbabilityTheory Matrix

/-- Non-degenerate Section 3 witness (`D = 3`, `N = 3`): `mohriHardDataset 3` admits a unit
margin separator `(u, γ)` with `0 < γ ≤ 1 / 4`, strictly positive Gaussian version-space
probability `0 < γ² / (2π) ≤ Pr[w ∈ 𝒱𝒮]`, and exact volume-ratio equality. -/
theorem witness_section3_nondegenerate :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (γ : ℝ),
      IsMarginSeparator (mohriHardDataset 3) u γ ∧
      0 < γ ∧ γ ≤ 1 / 4 ∧
      0 < (stdGaussian (EuclideanSpace ℝ (Fin 3))).real (versionSpace (mohriHardDataset 3)) ∧
      γ ^ 2 / (2 * Real.pi) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin 3))).real (versionSpace (mohriHardDataset 3)) := by
  obtain ⟨u, γ, hsep⟩ := mohriHardDataset_separable (D := 3) (by omega)
  have hγ0 : 0 < γ := hsep.margin_pos
  have hmargin := (mohriHardDataset_margin_le (D := 3) (by omega) hsep).1
  have hthm := theorem_1 (D := 3) (N := 3) (by omega) (by omega) hsep
  have hlb : γ ^ 2 / (2 * Real.pi) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).real (versionSpace (mohriHardDataset 3)) := by
    have h1 := hthm.2.1
    have heq : (Real.pi * ((3 : ℝ) - 1)) = 2 * Real.pi := by ring
    simpa [heq] using h1
  have hpos :
      0 < (stdGaussian (EuclideanSpace ℝ (Fin 3))).real (versionSpace (mohriHardDataset 3)) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hγ0) (mul_pos two_pos Real.pi_pos)) hlb
  refine ⟨u, γ, hsep, hγ0, ?_, hpos, hlb⟩
  norm_num at hmargin
  exact hmargin

/-- Non-degenerate Section 4 witness (`D = 3`, `N = 3`): starting from `w_0 = 0`, example `0`
of `mohriHardDataset 3` is misclassified, giving a valid non-empty ellipsoid cut `[0]` whose
length `1` is strictly below the Algorithm 1 stopping bound `⌈2 * 3² * ln(3 / γ)⌉`, and a
corresponding cutting-plane body whose membership oracle `𝒪_{𝒫_1}` accepts the separator `u`. -/
theorem witness_weakOnline_nondegenerate :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (γ : ℝ),
      IsMarginSeparator (mohriHardDataset 3) u γ ∧
      ValidEllipsoidCuts (mohriHardDataset 3) [0] ∧
      1 < ⌈2 * (3 : ℝ) ^ 2 * Real.log ((3 : ℝ) / γ)⌉₊ ∧
      cuttingPlaneOracle (mohriHardDataset 3) [(0, 0)] u = false := by
  obtain ⟨u, γ, hsep⟩ := mohriHardDataset_separable (D := 3) (by omega)
  have hmis0 : misclassified (mohriHardDataset 3) (WithLp.toLp 2 (ellipsoidTrace
      (mohriHardDataset 3) []).2) 0 = true := by
    rw [misclassified_eq_true_iff, ellipsoidTrace_nil]
    simp
  have hvalid : ValidEllipsoidCuts (mohriHardDataset 3) [0] :=
    (validEllipsoidCuts_cons_iff _ _ _).mpr ⟨validEllipsoidCuts_nil _, hmis0⟩
  have hterm := algorithm_1_ellipsoid_termination (D := 3) (N := 3) (by omega) (by omega)
    hsep [0] hvalid
  have hmem_body : u ∈ cuttingPlaneBody (mohriHardDataset 3) [(0, 0)] := by
    have hsub := boundedVersionSpace_subset_cuttingPlaneBody (mohriHardDataset 3) [(0, 0)]
      (fun c hc ↦ by
        simp only [List.mem_singleton] at hc
        subst hc
        rw [misclassified_eq_true_iff]
        simp)
    exact hsub (mem_boundedVersionSpace_iff.mpr
      ⟨mem_versionSpace_iff.mp hsep.mem_versionSpace, hsep.norm_eq_one.le⟩)
  have horacle : cuttingPlaneOracle (mohriHardDataset 3) [(0, 0)] u = false :=
    (cuttingPlaneOracle_eq_false_iff (mohriHardDataset 3) [(0, 0)] u).mpr hmem_body
  exact ⟨u, γ, hsep, hvalid, by simpa using hterm, horacle⟩

/-- Non-degenerate Section 5 witness: the lazy 2-state symmetric reversible Markov chain
`P = [[3/4, 1/4], [1/4, 3/4]]` with stationary distribution `π = (1/2, 1/2)` and discriminant
eigenvalue `λ = 1/2` (spectral gap `δ = 1/2`), together with a quantum update unitary `U`,
nontrivial Szegedy eigenvectors with phase gap `≥ 2√(1/2)`, a nested `r = 2` uniform sample
chain over `Fin 3` with overlaps `2/3` and `1/2`, and a concrete swap-test probability `3/4`. -/
theorem witness_quantumWalk_nondegenerate :
    ∃ (M : ReversibleMarkovChain (Fin 2))
      (U : EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)),
      IsQuantumUpdate M 0 U ∧
      szegedyWalk 0 U (stationaryState M 0) = stationaryState M 0 ∧
      (∃ ηPlus ηMinus : EuclideanSpace ℂ (Fin 2 × Fin 2),
        ηPlus ≠ 0 ∧ ηMinus ≠ 0 ∧
        szegedyWalk 0 U ηPlus = Complex.exp (-2 * Complex.I * (Real.arccos (1 / 2) : ℂ)) • ηPlus ∧
        szegedyWalk 0 U ηMinus =
          Complex.exp (2 * Complex.I * (Real.arccos (1 / 2) : ℂ)) • ηMinus) ∧
      2 * Real.sqrt (1 / 2) ≤
        min (2 * Real.arccos (1 / 2)) (2 * Real.pi - 2 * Real.arccos (1 / 2)) ∧
      ‖⟪uniformQuantumSample (Finset.univ : Finset (Fin 3)),
          uniformQuantumSample ({0, 1} : Finset (Fin 3))⟫_ℂ‖ ^ 2 = 2 / 3 ∧
      Cslib.Quantum.measureProb
          (swapTestOp (Fin 2)
            (swapTestInput (uniformQuantumSample (Finset.univ : Finset (Fin 2)))
              (uniformQuantumSample ({0} : Finset (Fin 2)))))
          (Finset.univ.filter fun p : Bool × Fin 2 × Fin 2 ↦ p.1 = false) = 3 / 4 := by
  let M : ReversibleMarkovChain (Fin 2) :=
    { P := fun i j ↦ if i = j then 3 / 4 else 1 / 4
      π := fun _ ↦ 1 / 2
      P_nonneg := fun i j ↦ by split_ifs <;> norm_num
      P_sum_one := fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
      π_nonneg := fun _ ↦ by norm_num
      π_sum_one := by simp
      detailed_balance := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num }
  obtain ⟨U, hU⟩ := exists_quantumUpdate M 0
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [v] at h
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heig : M.discriminant *ᵥ v = (1 / 2 : ℝ) • v := by
    ext i
    fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ReversibleMarkovChain.discriminant_apply, M, v, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero]; norm_num; rw [h9, h16]; norm_num)
  have hstat := (szegedyWalk_stationaryState hU).2
  have heigs := szegedyWalk_eigenvector_of_discriminant hU hv_ne (by norm_num) (by norm_num) heig
  have hgap := (szegedy_phase_gap_ge (lam := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hover : ‖⟪uniformQuantumSample (Finset.univ : Finset (Fin 3)),
      uniformQuantumSample ({0, 1} : Finset (Fin 3))⟫_ℂ‖ ^ 2 = 2 / 3 := by
    have h1 := uniformQuantumSample_overlap (P_curr := (Finset.univ : Finset (Fin 3)))
      (P_next := ({0, 1} : Finset (Fin 3))) (by simp) (Finset.subset_univ _)
    simpa using h1
  have hswap :
      Cslib.Quantum.measureProb
          (swapTestOp (Fin 2)
            (swapTestInput (uniformQuantumSample (Finset.univ : Finset (Fin 2)))
              (uniformQuantumSample ({0} : Finset (Fin 2)))))
          (Finset.univ.filter fun p : Bool × Fin 2 × Fin 2 ↦ p.1 = false) = 3 / 4 := by
    have hφ : ‖uniformQuantumSample (Finset.univ : Finset (Fin 2))‖ = 1 :=
      norm_uniformQuantumSample (by simp)
    have hψ : ‖uniformQuantumSample ({0} : Finset (Fin 2))‖ = 1 :=
      norm_uniformQuantumSample (by simp)
    rw [swapTest_prob_zero hφ hψ]
    have h2 : ‖⟪uniformQuantumSample (Finset.univ : Finset (Fin 2)),
        uniformQuantumSample ({0} : Finset (Fin 2))⟫_ℂ‖ ^ 2 = 1 / 2 := by
      have h := uniformQuantumSample_overlap (P_curr := (Finset.univ : Finset (Fin 2)))
        (P_next := ({0} : Finset (Fin 2))) (by simp) (Finset.subset_univ _)
      simpa using h
    rw [h2]
    norm_num
  exact ⟨M, U, hU, hstat, heigs, hgap, hover, hswap⟩

end Papers.arxiv_2503_17308
