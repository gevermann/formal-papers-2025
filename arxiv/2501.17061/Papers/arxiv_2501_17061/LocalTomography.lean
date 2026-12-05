module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17061.QubitTomography

/-!
# Two-Local-Measurement-Bases Pure-State Quantum Tomography

This module formalizes the two-local-measurement-bases tomography scheme and its informational
completeness results on W-like and GHZ-like algebraic pure states from Feng et al.
(`arXiv:2501.17061v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `TauCeti.linearIndependent_exp`:

1. **Two-local-measurement-bases scheme**: single-qubit phase gate `phaseGateMat2`, local
   product phase unitary `localPhaseTensorEquiv` and its equivalence with `qubitDiagPhaseEquiv
   (localInducedAngles α)`, local two-basis scheme `localTwoBases`, grouped-phase trigonometric
   vanishing `localTwoBases_grouped_trig_vanishing`, its concrete instantiation on geometric
   power-of-three local angles (`localTwoBases_grouped_trig_vanishing_geomAngleThree`), and the
   sparse support criterion `localTwoBases_isInfoCompleteOn_support`.
2. **W-like and GHZ-like multi-qubit algebraic states**: `oneHotBitstring`, `wLikeState`,
   `IsWLikeState`, `wLikeAlgebraicStates`, `ghzLikeState`, `IsGHZLikeState`,
   `ghzLikeAlgebraicStates`, and informational completeness of `localTwoBases n α` on both
   families (`localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates`,
   `localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates`, and the single-qubit rotation
   specialization `localTwoBases_singleQubit_isInfoCompleteWrt_ghzLikeAlgebraicStates`).

## Main declarations

- `Papers.arxiv_2501_17061.phaseGateMat2`,
  `Papers.arxiv_2501_17061.localInducedAngles`,
  `Papers.arxiv_2501_17061.localPhaseTensorEquiv`,
  `Papers.arxiv_2501_17061.localSecondUnitary`,
  `Papers.arxiv_2501_17061.localSecondBasis`,
  `Papers.arxiv_2501_17061.localTwoBases`: two-local-measurement-bases scheme.
- `Papers.arxiv_2501_17061.localRelPhases`,
  `Papers.arxiv_2501_17061.localGroupedCosCoeff`,
  `Papers.arxiv_2501_17061.localGroupedSinCoeff`,
  `Papers.arxiv_2501_17061.localTwoBases_secondBasis_diff_eq_grouped_sum`,
  `Papers.arxiv_2501_17061.localTwoBases_grouped_trig_vanishing`,
  `Papers.arxiv_2501_17061.localTwoBases_grouped_trig_vanishing_geomAngleThree`,
  `Papers.arxiv_2501_17061.localTwoBases_isInfoCompleteOn_support`: grouped-phase expansions,
  trigonometric vanishing, and sparse support criterion.
- `Papers.arxiv_2501_17061.oneHotBitstring`,
  `Papers.arxiv_2501_17061.wLikeState`,
  `Papers.arxiv_2501_17061.wLikeAlgebraicStates`,
  `Papers.arxiv_2501_17061.localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates`,
  `Papers.arxiv_2501_17061.ghzLikeState`,
  `Papers.arxiv_2501_17061.ghzLikeAlgebraicStates`,
  `Papers.arxiv_2501_17061.localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates`,
  `Papers.arxiv_2501_17061.localTwoBases_singleQubit_isInfoCompleteWrt_ghzLikeAlgebraicStates`:
  W-like and GHZ-like algebraic states and local two-basis informational completeness.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Section II (lines 509–578) and Supplementary Information Section III (`\label{local}`, lines
    2174–2322): `phaseGateMat2`, `localInducedAngles`,
    `localPhaseTensorEquiv`, `localPhaseTensorEquiv_eq_qubitDiagPhaseEquiv`, `localSecondUnitary`,
    `localTwoBases`, `localRelPhases`, `localGroupedCosCoeff`, `localGroupedSinCoeff`,
    `localTwoBases_grouped_trig_vanishing`, `localTwoBases_grouped_trig_vanishing_geomAngleThree`,
    `localTwoBases_isInfoCompleteOn_support`,
    `localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates`,
    `localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates`,
    `localTwoBases_singleQubit_isInfoCompleteWrt_ghzLikeAlgebraicStates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped BigOperators InnerProductSpace Matrix

section LocalTwoBasesScheme

/-- Single-qubit phase gate $R(\alpha) = \begin{pmatrix} 1 & 0 \\ 0 & e^{i\alpha} \end{pmatrix}$. -/
noncomputable def phaseGateMat2 (α : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    if a = b then (if a then Complex.exp (Complex.I * (α : ℂ)) else 1) else 0
/-- Entry evaluation of `phaseGateMat2`. -/
@[simp, grind =]
lemma phaseGateMat2_apply (α : ℝ) (a b : Bool) :
    phaseGateMat2 α a b =
      if a = b then (if a then Complex.exp (Complex.I * (α : ℂ)) else 1) else 0 := rfl
/-- Unitarity of the single-qubit phase gate ($R(\alpha)^\dagger R(\alpha) = I_2$). -/
lemma phaseGateMat2_conjTranspose_mul_self (α : ℝ) :
    (phaseGateMat2 α)ᴴ * phaseGateMat2 α = 1 := by
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (α : ℂ))) *
      Complex.exp (Complex.I * (α : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hzero : starRingEnd ℂ (Complex.I * (α : ℂ)) + Complex.I * (α : ℂ) = 0 := by simp
    rw [hzero, Complex.exp_zero]
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, phaseGateMat2_apply, hexp]

/-- Induced collective phase angle $\alpha'_x = \sum_{p=0}^{n-1} \alpha_p \delta_{x_p, 1}$. -/
def localInducedAngles {n : ℕ} (α : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ p : Fin n, if x p then α p else 0
/-- Evaluation lemma for `localInducedAngles`. -/
@[simp, grind =]
lemma localInducedAngles_apply {n : ℕ} (α : Fin n → ℝ) (x : Fin n → Bool) :
    localInducedAngles α x = ∑ p : Fin n, if x p then α p else 0 := rfl

/-- Sequential product of single-qubit local phase gates $\bigotimes_{i=0}^{n-1} R(\alpha_i)$. -/
noncomputable def localPhaseTensorLinearMap (n : ℕ) (α : Fin n → ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((List.finRange n).map (fun i ↦ singleQubitGateOp n i (phaseGateMat2 (α i)))).foldr
    LinearMap.comp LinearMap.id
private lemma singleQubitGateOp_phaseGateMat2_apply (n : ℕ) (i : Fin n) (α : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (singleQubitGateOp n i (phaseGateMat2 α) ψ).ofLp x =
      Complex.exp (Complex.I * ((if x i then α else 0 : ℝ) : ℂ)) * ψ.ofLp x := by
  rw [singleQubitGateOp_apply, Fintype.sum_bool]
  cases hx : x i
  · have hupd : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
    simp [phaseGateMat2_apply, hupd]
  · have hupd : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
    simp [phaseGateMat2_apply, hupd]
private lemma localPhaseList_apply (n : ℕ) (α : Fin n → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    ∀ l : List (Fin n),
      (((l.map (fun i ↦ singleQubitGateOp n i (phaseGateMat2 (α i)))).foldr
        LinearMap.comp LinearMap.id) ψ).ofLp x =
        Complex.exp (Complex.I * (((l.map (fun i ↦ if x i then α i else 0)).sum : ℝ) : ℂ)) *
          ψ.ofLp x
  | [] => by simp
  | i :: rest => by
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, List.sum_cons]
    rw [singleQubitGateOp_phaseGateMat2_apply, localPhaseList_apply n α ψ x rest,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- The product of local single-qubit phase gates equals the diagonal phase operator
`diagPhaseLinearMap (localInducedAngles α)`. -/
theorem localPhaseTensorLinearMap_eq_diagPhaseLinearMap (n : ℕ) (α : Fin n → ℝ) :
    localPhaseTensorLinearMap n α = diagPhaseLinearMap (localInducedAngles α) := by
  ext ψ x
  rw [localPhaseTensorLinearMap, localPhaseList_apply, diagPhaseLinearMap_apply,
    localInducedAngles_apply, Fin.sum_univ_def]
private lemma localInducedAngles_neg {n : ℕ} (α : Fin n → ℝ) :
    localInducedAngles (fun i ↦ -α i) = fun x ↦ -localInducedAngles α x := by
  ext x; simp only [localInducedAngles_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring

/-- Local product phase unitary $\bigotimes_{i=0}^{n-1} R(\alpha_i)$ as an isometric equivalence. -/
noncomputable def localPhaseTensorEquiv (n : ℕ) (α : Fin n → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (localPhaseTensorLinearMap n α)
      (localPhaseTensorLinearMap n (fun i ↦ -α i))
      (by
        rw [localPhaseTensorLinearMap_eq_diagPhaseLinearMap,
          localPhaseTensorLinearMap_eq_diagPhaseLinearMap, localInducedAngles_neg]
        exact diagPhaseLinearMap_self_comp_neg (localInducedAngles α))
      (by
        rw [localPhaseTensorLinearMap_eq_diagPhaseLinearMap,
          localPhaseTensorLinearMap_eq_diagPhaseLinearMap, localInducedAngles_neg]
        exact diagPhaseLinearMap_neg_comp_self (localInducedAngles α))
  norm_map' ψ := by
    change ‖localPhaseTensorLinearMap n α ψ‖ = ‖ψ‖
    rw [localPhaseTensorLinearMap_eq_diagPhaseLinearMap]
    exact norm_diagPhaseLinearMap (localInducedAngles α) ψ

/-- `localPhaseTensorEquiv n α` equals the sequential product of single-qubit local gates
`singleQubitGateOp n i (phaseGateMat2 (α i))` over `i : Fin n`. -/
theorem localPhaseTensorEquiv_toLinearMap (n : ℕ) (α : Fin n → ℝ) :
    (localPhaseTensorEquiv n α).toLinearEquiv.toLinearMap =
      ((List.finRange n).map (fun i ↦ singleQubitGateOp n i (phaseGateMat2 (α i)))).foldr
        LinearMap.comp LinearMap.id := LinearMap.ext fun _ ↦ rfl

/-- `localPhaseTensorEquiv n α` equals the multi-qubit diagonal phase unitary
`qubitDiagPhaseEquiv (localInducedAngles α)`. -/
theorem localPhaseTensorEquiv_eq_qubitDiagPhaseEquiv (n : ℕ) (α : Fin n → ℝ) :
    localPhaseTensorEquiv n α = qubitDiagPhaseEquiv (localInducedAngles α) := by
  ext ψ x
  change (localPhaseTensorLinearMap n α ψ).ofLp x = _
  rw [localPhaseTensorLinearMap_eq_diagPhaseLinearMap]; rfl

/-- The local second measurement unitary $S'_q = \bigotimes_{j=0}^{n-1} (R(\alpha_j) H)$. -/
noncomputable def localSecondUnitary (n : ℕ) (α : Fin n → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (hadamardTensorEquiv n).trans (localPhaseTensorEquiv n α)

/-- Definitional unfolding of `localSecondUnitary`. -/
lemma localSecondUnitary_def (n : ℕ) (α : Fin n → ℝ) :
    localSecondUnitary n α = (hadamardTensorEquiv n).trans (localPhaseTensorEquiv n α) := rfl

/-- Factorization of `localSecondUnitary n α` into single-qubit local rotations
$S'_q = (R_n H) \otimes \cdots \otimes (R_1 H)$. -/
theorem localSecondUnitary_toLinearMap_eq_prod_local (n : ℕ) (α : Fin n → ℝ) :
    (localSecondUnitary n α).toLinearEquiv.toLinearMap =
      ((List.finRange n).map
        (fun i ↦ singleQubitGateOp n i (phaseGateMat2 (α i) * hadamardMat2))).foldr
        LinearMap.comp LinearMap.id := by
  rw [gateList_prod_mul n (fun i ↦ phaseGateMat2 (α i)) (fun _ ↦ hadamardMat2)
    (List.finRange n) (List.nodup_finRange n)]
  exact LinearMap.ext fun _ ↦ rfl

/-- The second orthonormal measurement basis $\mathcal{B}_2 = \{S'_q |j\rangle\}$ of the
two-local-measurement-bases scheme. -/
noncomputable def localSecondBasis (n : ℕ) (α : Fin n → ℝ) :
    OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n) :=
  unitaryBasis (stdBasis (Fin n → Bool)) (localSecondUnitary n α)

/-- Definitional unfolding of `localSecondBasis`. -/
lemma localSecondBasis_def (n : ℕ) (α : Fin n → ℝ) :
    localSecondBasis n α = unitaryBasis (stdBasis (Fin n → Bool)) (localSecondUnitary n α) := rfl

/-- The two-local-measurement-bases family $(\mathcal{B}_1, \mathcal{B}_2)$. -/
noncomputable def localTwoBases (n : ℕ) (α : Fin n → ℝ) :
    Fin 2 → OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n)
  | 0 => stdBasis (Fin n → Bool)
  | 1 => localSecondBasis n α

/-- Definitional unfolding of `localTwoBases`. -/
lemma localTwoBases_def (n : ℕ) (α : Fin n → ℝ) :
    localTwoBases n α =
      (fun k : Fin 2 ↦ match k with
        | 0 => stdBasis (Fin n → Bool)
        | 1 => localSecondBasis n α) := by
  ext k; fin_cases k <;> rfl

/-- The first basis of `localTwoBases n α` is the computational basis. -/
@[simp, grind =]
lemma localTwoBases_zero (n : ℕ) (α : Fin n → ℝ) :
    localTwoBases n α 0 = stdBasis (Fin n → Bool) := rfl

/-- The second basis of `localTwoBases n α` is `localSecondBasis n α`. -/
@[simp, grind =]
lemma localTwoBases_one (n : ℕ) (α : Fin n → ℝ) :
    localTwoBases n α 1 = localSecondBasis n α := rfl

/-- Identification of `localTwoBases n α` with `qubitTwoBases n (localInducedAngles α)`. -/
theorem localTwoBases_eq_qubitTwoBases (n : ℕ) (α : Fin n → ℝ) :
    localTwoBases n α = qubitTwoBases n (localInducedAngles α) := by
  ext k; fin_cases k
  · rfl
  · simp [localTwoBases_one, qubitTwoBases_one, localSecondBasis_def, qubitSecondBasis_def,
      localSecondUnitary_def, qubitSecondUnitary_def,
      localPhaseTensorEquiv_eq_qubitDiagPhaseEquiv]

/-- The finite set of distinct relative phases $\Delta = \alpha'_s - \alpha'_l$ for ordered pairs
$s < l$ in $V$. -/
noncomputable def localRelPhases {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ) : Finset ℝ := by
  classical
  exact (qubitOrderedPairs instLO V).image
    (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2)

/-- Definitional unfolding of `localRelPhases`. -/
lemma localRelPhases_def {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ) :
    localRelPhases instLO V α =
      @Finset.image _ _ (Classical.decEq ℝ)
        (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2)
        (qubitOrderedPairs instLO V) := rfl

/-- Membership characterization for `localRelPhases`. -/
@[simp, grind =]
lemma mem_localRelPhases_iff {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ) (Δ : ℝ) :
    Δ ∈ localRelPhases instLO V α ↔
      ∃ s ∈ V, ∃ l ∈ V, instLO.lt s l ∧
        localInducedAngles α s - localInducedAngles α l = Δ := by
  classical
  simp only [localRelPhases, Finset.mem_image, Prod.exists, mem_qubitOrderedPairs_iff]
  constructor
  · rintro ⟨s, l, ⟨hs, hl, hlt⟩, hΔ⟩; exact ⟨s, hs, l, hl, hlt, hΔ⟩
  · rintro ⟨s, hs, l, hl, hlt, hΔ⟩; exact ⟨s, l, ⟨hs, hl, hlt⟩, hΔ⟩

/-- Grouped cosine coefficient $f_1(j \mid \Delta)$ collecting pairs with $\alpha'_s - \alpha'_l =
\Delta$. -/
noncomputable def localGroupedCosCoeff {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace n) (j : Fin n → Bool) (Δ : ℝ) : ℝ := by
  classical
  exact (2 / (2 ^ n : ℝ)) *
    ∑ p ∈ (qubitOrderedPairs instLO V).filter
        (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2 = Δ),
      (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
        (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
          ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).re

/-- Definitional unfolding of `localGroupedCosCoeff`. -/
lemma localGroupedCosCoeff_def {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace n) (j : Fin n → Bool) (Δ : ℝ) :
    localGroupedCosCoeff instLO V α ψ₁ ψ₂ j Δ =
      (2 / (2 ^ n : ℝ)) *
        ∑ p ∈ @Finset.filter _
            (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2 = Δ)
            (fun _ ↦ Classical.propDecidable _) (qubitOrderedPairs instLO V),
          (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
            (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
              ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).re := rfl

/-- Grouped sine coefficient $f_2(j \mid \Delta)$ collecting pairs with $\alpha'_s - \alpha'_l =
\Delta$. -/
noncomputable def localGroupedSinCoeff {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace n) (j : Fin n → Bool) (Δ : ℝ) : ℝ := by
  classical
  exact (2 / (2 ^ n : ℝ)) *
    ∑ p ∈ (qubitOrderedPairs instLO V).filter
        (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2 = Δ),
      (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
        (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
          ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).im

/-- Definitional unfolding of `localGroupedSinCoeff`. -/
lemma localGroupedSinCoeff_def {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace n) (j : Fin n → Bool) (Δ : ℝ) :
    localGroupedSinCoeff instLO V α ψ₁ ψ₂ j Δ =
      (2 / (2 ^ n : ℝ)) *
        ∑ p ∈ @Finset.filter _
            (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2 = Δ)
            (fun _ ↦ Classical.propDecidable _) (qubitOrderedPairs instLO V),
          (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
            (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
              ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).im := rfl

/-- Polar-coordinate expression for `localGroupedCosCoeff`. -/
theorem localGroupedCosCoeff_polar {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ) (r φ₁ φ₂ : (Fin n → Bool) → ℝ)
    (j : Fin n → Bool) (Δ : ℝ) :
    localGroupedCosCoeff instLO V α
        (WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ₁ k : ℂ))))
        (WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ₂ k : ℂ)))) j Δ =
      (2 / (2 ^ n : ℝ)) *
        ∑ p ∈ @Finset.filter _
            (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2 = Δ)
            (fun _ ↦ Classical.propDecidable _) (qubitOrderedPairs instLO V),
          (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
            (Real.cos (φ₁ p.1 - φ₁ p.2) - Real.cos (φ₂ p.1 - φ₂ p.2)) := by
  classical
  simp only [localGroupedCosCoeff]
  refine congrArg ((2 / (2 ^ n : ℝ)) * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [Complex.sub_re, (re_im_polar_mul_conj (r p.1) (r p.2) (φ₁ p.1) (φ₁ p.2)).1,
    (re_im_polar_mul_conj (r p.1) (r p.2) (φ₂ p.1) (φ₂ p.2)).1]; ring

/-- Polar-coordinate expression for `localGroupedSinCoeff`. -/
theorem localGroupedSinCoeff_polar {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ) (r φ₁ φ₂ : (Fin n → Bool) → ℝ)
    (j : Fin n → Bool) (Δ : ℝ) :
    localGroupedSinCoeff instLO V α
        (WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ₁ k : ℂ))))
        (WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ₂ k : ℂ)))) j Δ =
      (2 / (2 ^ n : ℝ)) *
        ∑ p ∈ @Finset.filter _
            (fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2 = Δ)
            (fun _ ↦ Classical.propDecidable _) (qubitOrderedPairs instLO V),
          (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
            (Real.sin (φ₁ p.1 - φ₁ p.2) - Real.sin (φ₂ p.1 - φ₂ p.2)) := by
  classical
  simp only [localGroupedSinCoeff]
  refine congrArg ((2 / (2 ^ n : ℝ)) * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [Complex.sub_im, (re_im_polar_mul_conj (r p.1) (r p.2) (φ₁ p.1) (φ₁ p.2)).2,
    (re_im_polar_mul_conj (r p.1) (r p.2) (φ₂ p.1) (φ₂ p.2)).2]; ring

/-- Grouped-phase expansion of the second-basis probability difference
$\Delta Q_j = Q_j(\psi_1) - Q_j(\psi_2) =
\sum_{\Delta} (f_1(j \mid \Delta)\cos\Delta + f_2(j \mid \Delta)\sin\Delta)$. -/
theorem localTwoBases_secondBasis_diff_eq_grouped_sum (n : ℕ)
    (instLO : LinearOrder (Fin n → Bool)) (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace n)
    (hsupp₁ : ∀ k, ψ₁.ofLp k ≠ 0 → k ∈ V) (hsupp₂ : ∀ k, ψ₂.ofLp k ≠ 0 → k ∈ V)
    (hnorm : ∀ k, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖) (j : Fin n → Bool) :
    basisProb (localSecondBasis n α) ψ₁ j - basisProb (localSecondBasis n α) ψ₂ j =
      ∑ Δ ∈ localRelPhases instLO V α,
        (localGroupedCosCoeff instLO V α ψ₁ ψ₂ j Δ * Real.cos Δ +
          localGroupedSinCoeff instLO V α ψ₁ ψ₂ j Δ * Real.sin Δ) := by
  classical
  have hprob_eq : ∀ ψ : QuantumInformation.QubitSpace n,
      basisProb (localSecondBasis n α) ψ j =
        basisProb (qubitSecondBasis n (localInducedAngles α)) ψ j := fun ψ ↦
    congrFun (congrArg (fun B ↦ basisProb B ψ) (congrFun (localTwoBases_eq_qubitTwoBases n α) 1)) j
  rw [hprob_eq ψ₁, hprob_eq ψ₂,
    basisProb_qubitSecondBasis_of_support instLO V (localInducedAngles α) ψ₁ hsupp₁ j,
    basisProb_qubitSecondBasis_of_support instLO V (localInducedAngles α) ψ₂ hsupp₂ j]
  have hdiag : (∑ k ∈ V, ‖ψ₁.ofLp k‖ ^ 2) = ∑ k ∈ V, ‖ψ₂.ofLp k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hnorm k]
  rw [hdiag, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  let P := qubitOrderedPairs instLO V
  let g : (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun p ↦ localInducedAngles α p.1 - localInducedAngles α p.2
  let term : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun p ↦
    (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
      ((ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
          ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).re * Real.cos (g p) +
        (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
          ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).im * Real.sin (g p))
  have hdiff_sum : ∀ p ∈ P,
      (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
          ((ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2)).re * Real.cos (g p) +
            (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2)).im * Real.sin (g p)) -
        (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
          ((ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).re * Real.cos (g p) +
            (ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)).im * Real.sin (g p)) = term p :=
    fun p _ ↦ by simp only [term, Complex.sub_re, Complex.sub_im]; ring
  rw [Finset.sum_congr rfl hdiff_sum,
    ← Finset.sum_fiberwise_of_maps_to (fun _ hp ↦ Finset.mem_image_of_mem g hp) term,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Δ _ ↦ ?_
  simp only [localGroupedCosCoeff, localGroupedSinCoeff, P, g, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hgp : g p = Δ := (Finset.mem_filter.mp hp).2
  simp only [term, hgp]; ring
private lemma isAlgebraic_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isAlgebraic_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma isAlgebraic_localGroupedCoeffs {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (hψ₁ : IsAlgebraicState ψ₁) (hψ₂ : IsAlgebraicState ψ₂)
    (j : Fin n → Bool) (Δ : ℝ) :
    IsAlgebraic ℚ (localGroupedCosCoeff instLO V α ψ₁ ψ₂ j Δ) ∧
      IsAlgebraic ℚ (localGroupedSinCoeff instLO V α ψ₁ ψ₂ j Δ) := by
  classical
  have htwo : IsAlgebraic ℚ (2 / (2 ^ n : ℝ)) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).pow n).inv
  have hdiff : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      IsAlgebraic ℚ (ψ₁.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.2) -
        ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₂.ofLp p.2)) := fun p ↦
    ((hψ₁ p.1).mul (isAlgebraic_star_iff.mpr (hψ₁ p.2))).sub
      ((hψ₂ p.1).mul (isAlgebraic_star_iff.mpr (hψ₂ p.2)))
  exact ⟨htwo.mul (isAlgebraic_sum _ fun p _ ↦
      ((isAlgebraic_one.neg).pow _).mul (isAlgebraic_iff_re_im.mp (hdiff p)).1),
    htwo.mul (isAlgebraic_sum _ fun p _ ↦
      ((isAlgebraic_one.neg).pow _).mul (isAlgebraic_iff_re_im.mp (hdiff p)).2)⟩

/-- **Grouped-phase trigonometric vanishing theorem**: when all distinct relative phases
$\Delta \in \mathrm{localRelPhases}\,V\,\alpha$ among pairs in $V$ are algebraic, nonzero, and
have pairwise distinct magnitudes $|\Delta_1| \ne |\Delta_2|$, agreement of `localTwoBases n α`
measurement outcomes on two algebraic pure states supported on $V$ forces both grouped
trigonometric sums $f_1(j \mid \Delta)$ and $f_2(j \mid \Delta)$ to vanish for every $j$ and
$\Delta$. -/
theorem localTwoBases_grouped_trig_vanishing (n : ℕ) (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (α : Fin n → ℝ)
    (hT_alg : ∀ Δ ∈ localRelPhases instLO V α, IsAlgebraic ℚ Δ)
    (hT_ne : ∀ Δ ∈ localRelPhases instLO V α, Δ ≠ 0)
    (hT_abs : ∀ Δ₁ ∈ localRelPhases instLO V α, ∀ Δ₂ ∈ localRelPhases instLO V α,
      Δ₁ ≠ Δ₂ → |Δ₁| ≠ |Δ₂|)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (hψ₁ : ψ₁ ∈ qubitSupportedAlgebraicPureStates V)
    (hψ₂ : ψ₂ ∈ qubitSupportedAlgebraicPureStates V)
    (hsame : SameMeasurementOutcomes (localTwoBases n α) ψ₁ ψ₂)
    (j : Fin n → Bool) :
    ∀ Δ ∈ localRelPhases instLO V α,
      localGroupedCosCoeff instLO V α ψ₁ ψ₂ j Δ = 0 ∧
        localGroupedSinCoeff instLO V α ψ₁ ψ₂ j Δ = 0 := by
  have hnorm : ∀ k : Fin n → Bool, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖ :=
    norm_ofLp_eq_of_same_stdBasis fun k ↦ hsame 0 k
  have h1 : basisProb (localSecondBasis n α) ψ₁ j = basisProb (localSecondBasis n α) ψ₂ j :=
    hsame 1 j
  have hsum :
      ∑ Δ ∈ localRelPhases instLO V α,
        (localGroupedCosCoeff instLO V α ψ₁ ψ₂ j Δ * Real.cos Δ +
          localGroupedSinCoeff instLO V α ψ₁ ψ₂ j Δ * Real.sin Δ) = 0 := by
    rw [← localTwoBases_secondBasis_diff_eq_grouped_sum n instLO V α ψ₁ ψ₂ hψ₁.2 hψ₂.2 hnorm j,
      sub_eq_zero.mpr h1]
  exact grouped_trig_vanishing (localRelPhases instLO V α) hT_alg hT_ne hT_abs
    (fun Δ _ ↦ (isAlgebraic_localGroupedCoeffs instLO V α hψ₁.1.2 hψ₂.1.2 j Δ).1)
    (fun Δ _ ↦ (isAlgebraic_localGroupedCoeffs instLO V α hψ₁.1.2 hψ₂.1.2 j Δ).2) hsum

/-- Ternary integer key $\sum_{i=0}^{n-1} 3^i x_i$ of an $n$-bit string $x$. -/
def ternaryBitstringKey {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 3 ^ i.val else 0

/-- Evaluation of `ternaryBitstringKey`. -/
@[simp, grind =]
lemma ternaryBitstringKey_apply {n : ℕ} (x : Fin n → Bool) :
    ternaryBitstringKey x = ∑ i : Fin n, if x i then 3 ^ i.val else 0 := rfl

/-- `ternaryBitstringKey` is injective on `Fin n → Bool`, proved via `ternary_sum_ne_zero`. -/
lemma ternaryBitstringKey_injective (n : ℕ) :
    Function.Injective (@ternaryBitstringKey n) := by
  intro x y hxy
  by_contra hne
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra h; push Not at h; exact hne (funext h)
  let v : Fin n → ℤ := fun i ↦ (if x i then 1 else 0) - (if y i then 1 else 0)
  have hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ) := fun i ↦ by
    dsimp [v]; cases x i <;> cases y i <;> simp
  have hv_ne : ∃ i, v i ≠ 0 := by
    obtain ⟨i, hi⟩ := hex; refine ⟨i, ?_⟩
    dsimp [v]; cases hx : x i <;> cases hy : y i <;> simp_all
  have hzero : ∑ i : Fin n, (v i : ℝ) * geomAngleThree 1 i = 0 := by
    have hcast : (ternaryBitstringKey x : ℝ) = (ternaryBitstringKey y : ℝ) := by
      exact_mod_cast hxy
    have hdiff : ∑ i : Fin n, (v i : ℝ) * geomAngleThree 1 i =
        (ternaryBitstringKey x : ℝ) - (ternaryBitstringKey y : ℝ) := by
      simp only [ternaryBitstringKey_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [v]; cases x i <;> cases y i <;> simp
    rw [hdiff, hcast, sub_self]
  exact ternary_sum_ne_zero 1 one_ne_zero v hv hv_ne hzero

/-- Reverse-lexicographic linear order on `Fin n → Bool` induced by `ternaryBitstringKey`. -/
@[instance_reducible]
def ternaryBitstringOrder (n : ℕ) : LinearOrder (Fin n → Bool) :=
  LinearOrder.lift' ternaryBitstringKey (ternaryBitstringKey_injective n)

/-- Concrete instantiation of `localTwoBases_grouped_trig_vanishing` for geometric power-of-three
local angles $\alpha_i = 3^i z_0$ ($z_0 \in \overline{\mathbb{Q}} \setminus \{0\}$) on any support
$V \subseteq \mathrm{Fin}\,n \to \mathrm{Bool}$ (in particular $V = \mathrm{Finset.univ}$),
witnessing that all relative phases are algebraic, nonzero, and pairwise distinct in magnitude. -/
theorem localTwoBases_grouped_trig_vanishing_geomAngleThree (n : ℕ)
    (V : Finset (Fin n → Bool)) (z₀ : ℝ)
    (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (hψ₁ : ψ₁ ∈ qubitSupportedAlgebraicPureStates V)
    (hψ₂ : ψ₂ ∈ qubitSupportedAlgebraicPureStates V)
    (hsame : SameMeasurementOutcomes
      (localTwoBases n (fun i : Fin n ↦ geomAngleThree z₀ i)) ψ₁ ψ₂)
    (j : Fin n → Bool) :
    ∀ Δ ∈ localRelPhases (ternaryBitstringOrder n) V (fun i : Fin n ↦ geomAngleThree z₀ i),
      localGroupedCosCoeff (ternaryBitstringOrder n) V
          (fun i : Fin n ↦ geomAngleThree z₀ i) ψ₁ ψ₂ j Δ = 0 ∧
        localGroupedSinCoeff (ternaryBitstringOrder n) V
          (fun i : Fin n ↦ geomAngleThree z₀ i) ψ₁ ψ₂ j Δ = 0 := by
  let α : Fin n → ℝ := fun i ↦ geomAngleThree z₀ i
  have hind : ∀ x : Fin n → Bool,
      localInducedAngles α x = (ternaryBitstringKey x : ℝ) * z₀ := fun x ↦ by
    simp only [localInducedAngles_apply, ternaryBitstringKey_apply, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp [α, geomAngleThree_apply]
  let pairVec : (Fin n → Bool) → (Fin n → Bool) → Fin n → ℤ := fun s l i ↦
    (if s i then 1 else 0) - (if l i then 1 else 0)
  have hpair_mem : ∀ s l i, pairVec s l i ∈ ({-1, 0, 1} : Set ℤ) := fun s l i ↦ by
    dsimp [pairVec]; cases s i <;> cases l i <;> simp
  have hpair_sum : ∀ s l : Fin n → Bool,
      localInducedAngles α s - localInducedAngles α l =
        ∑ i : Fin n, (pairVec s l i : ℝ) * geomAngleThree z₀ i := fun s l ↦ by
    simp only [localInducedAngles_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [pairVec]; cases s i <;> cases l i <;> simp [α]
  refine localTwoBases_grouped_trig_vanishing n (ternaryBitstringOrder n) V α ?_ ?_ ?_
    hψ₁ hψ₂ hsame j
  · intro Δ hΔ
    obtain ⟨s, _, l, _, _, rfl⟩ := (mem_localRelPhases_iff _ _ _ _).mp hΔ
    rw [hind s, hind l, ← sub_mul]
    exact ((isAlgebraic_natCast (R := ℚ) (A := ℝ) _).sub
      (isAlgebraic_natCast (R := ℚ) (A := ℝ) _)).mul hz₀_alg
  · intro Δ hΔ
    obtain ⟨s, _, l, _, hlt, rfl⟩ := (mem_localRelPhases_iff _ _ _ _).mp hΔ
    have hne : s ≠ l := fun h ↦ lt_irrefl (ternaryBitstringKey s) (h ▸ hlt)
    have hex : ∃ i, pairVec s l i ≠ 0 := by
      by_contra h; push Not at h
      refine hne (funext fun i ↦ ?_)
      have hi := h i; dsimp [pairVec] at hi
      cases hs : s i <;> cases hl : l i <;> simp_all
    rw [hpair_sum s l]
    exact (ternary_sum_injective_abs z₀ hz₀_ne (pairVec s l) (pairVec s l)
      (hpair_mem s l) (hpair_mem s l) hex).1
  · intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne habs
    obtain ⟨s₁, _, l₁, _, hlt₁, rfl⟩ := (mem_localRelPhases_iff _ _ _ _).mp hΔ₁
    obtain ⟨s₂, _, l₂, _, hlt₂, rfl⟩ := (mem_localRelPhases_iff _ _ _ _).mp hΔ₂
    have hlt1R : (ternaryBitstringKey s₁ : ℝ) < (ternaryBitstringKey l₁ : ℝ) := by
      exact_mod_cast hlt₁
    have hlt2R : (ternaryBitstringKey s₂ : ℝ) < (ternaryBitstringKey l₂ : ℝ) := by
      exact_mod_cast hlt₂
    have hex₁ : ∃ i, pairVec s₁ l₁ i ≠ 0 := by
      by_contra h; push Not at h
      have heq : s₁ = l₁ := funext fun i ↦ by
        have hi := h i; dsimp [pairVec] at hi
        cases hs : s₁ i <;> cases hl : l₁ i <;> simp_all
      exact lt_irrefl _ (heq ▸ hlt1R)
    rw [hpair_sum s₁ l₁, hpair_sum s₂ l₂] at habs
    rcases (ternary_sum_injective_abs z₀ hz₀_ne (pairVec s₁ l₁) (pairVec s₂ l₂)
        (hpair_mem s₁ l₁) (hpair_mem s₂ l₂) hex₁).2 habs with hveq | hvneg
    · exact hne (by rw [hpair_sum s₁ l₁, hpair_sum s₂ l₂, hveq])
    · have hnegΔ : localInducedAngles α s₁ - localInducedAngles α l₁ =
          -(localInducedAngles α s₂ - localInducedAngles α l₂) := by
        rw [hpair_sum s₁ l₁, hpair_sum s₂ l₂, hvneg]
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      rw [hind s₁, hind l₁, hind s₂, hind l₂, ← sub_mul, ← sub_mul, ← neg_mul] at hnegΔ
      have hmul := mul_right_cancel₀ hz₀_ne hnegΔ
      linarith

/-- **General sparse support criterion for two local measurement bases**: whenever the induced
collective phase angles `localInducedAngles α` satisfy `NonDegenerateQubitAnglesOn V`, the
two-local-measurement-bases scheme `localTwoBases n α` is informationally complete on all
algebraic pure states supported on $V$. -/
theorem localTwoBases_isInfoCompleteOn_support (n : ℕ) (V : Finset (Fin n → Bool))
    (α : Fin n → ℝ) (hα : NonDegenerateQubitAnglesOn V (localInducedAngles α)) :
    IsInfoCompleteOn (localTwoBases n α) (qubitSupportedAlgebraicPureStates V)
      (algebraicPureStates (Fin n → Bool)) := by
  rw [localTwoBases_eq_qubitTwoBases]
  exact qubitTwoBases_isInfoCompleteOn_support n V (localInducedAngles α) hα

end LocalTwoBasesScheme

section WLikeAndGHZLikeStates

/-- The $j$-th one-hot $n$-bit string having `true` at coordinate $j$ and `false` elsewhere. -/
def oneHotBitstring {n : ℕ} (j : Fin n) : Fin n → Bool := fun i ↦ decide (i = j)
/-- Evaluation of `oneHotBitstring j` at index $i$. -/
@[simp, grind =]
lemma oneHotBitstring_apply {n : ℕ} (j i : Fin n) : oneHotBitstring j i = decide (i = j) := rfl
/-- `oneHotBitstring` is injective on `Fin n`. -/
lemma oneHotBitstring_injective (n : ℕ) : Function.Injective (@oneHotBitstring n) := by
  intro j₁ j₂ h; have hj := congr_fun h j₁
  simp only [oneHotBitstring_apply, decide_true] at hj; exact of_decide_eq_true hj.symm
/-- Evaluating `localInducedAngles α` on the $j$-th one-hot bitstring extracts $\alpha_j$. -/
lemma localInducedAngles_oneHotBitstring {n : ℕ} (α : Fin n → ℝ) (j : Fin n) :
    localInducedAngles α (oneHotBitstring j) = α j := by
  rw [localInducedAngles_apply, Finset.sum_eq_single j]
  · simp [oneHotBitstring_apply]
  · intro i _ hij; simp [oneHotBitstring_apply, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- General $n$-qubit W-like state
$|\text{W-like}\rangle = \sum_{j=0}^{n-1} r_j e^{i\varphi_j}
|0\rangle^{\otimes j} \otimes |1\rangle \otimes |0\rangle^{\otimes (n-1-j)}$. -/
noncomputable def wLikeState {n : ℕ} (r φ : Fin n → ℝ) : QuantumInformation.QubitSpace n :=
  ∑ j : Fin n, ((r j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ))) •
    QuantumInformation.ket (oneHotBitstring j)
/-- Coordinate evaluation of `wLikeState r φ` at the $j$-th one-hot bitstring. -/
@[simp, grind =]
lemma wLikeState_apply_oneHotBitstring {n : ℕ} (r φ : Fin n → ℝ) (j : Fin n) :
    (wLikeState r φ).ofLp (oneHotBitstring j) =
      (r j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) := by
  rw [wLikeState, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [QuantumInformation.ket_apply]
  · intro k _ hkj
    have hne : oneHotBitstring j ≠ oneHotBitstring k :=
      fun h ↦ hkj ((oneHotBitstring_injective n h).symm)
    simp [QuantumInformation.ket_apply, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj
/-- Coordinate evaluation of `wLikeState r φ` outside the one-hot bitstrings vanishes. -/
lemma wLikeState_apply_of_not_oneHot {n : ℕ} (r φ : Fin n → ℝ) {x : Fin n → Bool}
    (hx : ∀ j : Fin n, x ≠ oneHotBitstring j) : (wLikeState r φ).ofLp x = 0 := by
  rw [wLikeState, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [QuantumInformation.ket_apply, hx j]

/-- Predicate characterizing $n$-qubit W-like state vectors supported on one-hot bitstrings. -/
def IsWLikeState {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : Prop :=
  ∀ x, ψ.ofLp x ≠ 0 → ∃ j : Fin n, x = oneHotBitstring j
/-- Logical unfolding characterization of `IsWLikeState`. -/
@[simp, grind =]
lemma isWLikeState_iff {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    IsWLikeState ψ ↔ ∀ x, ψ.ofLp x ≠ 0 → ∃ j : Fin n, x = oneHotBitstring j := Iff.rfl
/-- Every `wLikeState r φ` satisfies `IsWLikeState`. -/
lemma isWLikeState_wLikeState {n : ℕ} (r φ : Fin n → ℝ) : IsWLikeState (wLikeState r φ) := by
  intro x hx; by_contra hnot; push Not at hnot
  exact hx (wLikeState_apply_of_not_oneHot r φ hnot)

/-- The set of normalized $n$-qubit W-like algebraic pure states. -/
def wLikeAlgebraicStates (n : ℕ) : Set (QuantumInformation.QubitSpace n) :=
  {ψ ∈ algebraicPureStates (Fin n → Bool) | IsWLikeState ψ}
/-- Membership characterization for `wLikeAlgebraicStates`. -/
@[simp, grind =]
lemma mem_wLikeAlgebraicStates_iff (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    ψ ∈ wLikeAlgebraicStates n ↔ ψ ∈ algebraicPureStates (Fin n → Bool) ∧ IsWLikeState ψ :=
  Iff.rfl
private def wLikeSupport (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.image oneHotBitstring
private lemma wLikeAlgebraicStates_subset_supported (n : ℕ) :
    wLikeAlgebraicStates n ⊆ qubitSupportedAlgebraicPureStates (wLikeSupport n) := by
  intro ψ ⟨hψ_alg, hψ_w⟩; refine ⟨hψ_alg, fun x hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hψ_w x hx; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

/-- **Informational completeness of two local measurement bases for W-like algebraic states**:
whenever the single-qubit angles $\alpha : \mathrm{Fin}\,n \to \mathbb{R}$ satisfy
`NonDegenerateAngles α`, `localTwoBases n α` is informationally complete with respect to all
$n$-qubit W-like algebraic pure states. -/
theorem localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates (n : ℕ) (α : Fin n → ℝ)
    (hα : NonDegenerateAngles α) :
    IsInfoCompleteWrt (localTwoBases n α) (wLikeAlgebraicStates n) := by
  obtain ⟨halg, hne, habs⟩ := (nonDegenerateAngles_iff_pairwise α).mp hα
  have hsupp_ang : NonDegenerateQubitAnglesOn (wLikeSupport n) (localInducedAngles α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [localInducedAngles_oneHotBitstring]; exact halg j
    · intro x hx y hy hxy
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hy
      rw [localInducedAngles_oneHotBitstring, localInducedAngles_oneHotBitstring]
      exact hne j₁ j₂ fun h ↦ hxy (congrArg oneHotBitstring h)
    · intro x hx y hy x' hx' y' hy' hxy hx'y' hpair
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j₁', _, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨j₂', _, rfl⟩ := Finset.mem_image.mp hy'
      rw [localInducedAngles_oneHotBitstring, localInducedAngles_oneHotBitstring,
        localInducedAngles_oneHotBitstring, localInducedAngles_oneHotBitstring]
      refine habs j₁ j₂ j₁' j₂' (fun h ↦ hxy (congrArg oneHotBitstring h))
        (fun h ↦ hx'y' (congrArg oneHotBitstring h)) fun heq ↦ hpair ?_
      have hset : ∀ a b : Fin n, ({oneHotBitstring a, oneHotBitstring b} : Finset (Fin n → Bool)) =
          ({a, b} : Finset (Fin n)).image oneHotBitstring := fun a b ↦ by simp
      rw [hset j₁ j₂, hset j₁' j₂', heq]
  exact IsInfoCompleteOn.mono (wLikeAlgebraicStates_subset_supported n) (fun _ h ↦ h.1)
    (localTwoBases_isInfoCompleteOn_support n (wLikeSupport n) α hsupp_ang)

/-- Explicit geometric power-of-two instantiation $\alpha_k = 2^k z_0$ ($z_0 \ne 0$ algebraic)
for two-local-basis tomography of W-like algebraic states. -/
theorem localTwoBases_geomAngleTwo_isInfoCompleteWrt_wLikeAlgebraicStates (n : ℕ) (z₀ : ℝ)
    (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    IsInfoCompleteWrt (localTwoBases n (fun k : Fin n ↦ geomAngleTwo z₀ k))
      (wLikeAlgebraicStates n) :=
  localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates n _
    (nonDegenerateAngles_geomAngleTwo n z₀ hz₀_alg hz₀_ne)

/-- Explicit prime square-root instantiation $\alpha_k = \sqrt{p_k}$ for any injective family
$p : \mathrm{Fin}\,n \to \mathbb{N}$ of primes on W-like algebraic states. -/
theorem localTwoBases_primeSqrt_isInfoCompleteWrt_wLikeAlgebraicStates (n : ℕ) (p : Fin n → ℕ)
    (hp : ∀ k, Nat.Prime (p k)) (hp_inj : Function.Injective p) :
    IsInfoCompleteWrt (localTwoBases n (primeSqrtAngle p)) (wLikeAlgebraicStates n) :=
  localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates n (primeSqrtAngle p)
    (nonDegenerateAngles_primeSqrt p hp hp_inj)

/-- General $n$-qubit GHZ-like state
$|\text{GHZ-like}\rangle = r_0 |0\rangle^{\otimes n} + r_1 e^{i\varphi} |1\rangle^{\otimes n}$. -/
noncomputable def ghzLikeState (n : ℕ) (r₀ r₁ φ : ℝ) : QuantumInformation.QubitSpace n :=
  (r₀ : ℂ) • QuantumInformation.ket (fun _ ↦ false) +
    ((r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • QuantumInformation.ket (fun _ ↦ true)
/-- For $n > 0$, evaluating `ghzLikeState n r₀ r₁ φ` at $|0\rangle^{\otimes n}$ gives $r_0$. -/
lemma ghzLikeState_apply_false {n : ℕ} (hn : 0 < n) (r₀ r₁ φ : ℝ) :
    (ghzLikeState n r₀ r₁ φ).ofLp (fun _ ↦ false) = (r₀ : ℂ) := by
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦
    Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  simp [ghzLikeState, QuantumInformation.ket_apply, hne]
/-- For $n > 0$, evaluating `ghzLikeState n r₀ r₁ φ` at $|1\rangle^{\otimes n}$ gives
$r_1 e^{i\varphi}$. -/
lemma ghzLikeState_apply_true {n : ℕ} (hn : 0 < n) (r₀ r₁ φ : ℝ) :
    (ghzLikeState n r₀ r₁ φ).ofLp (fun _ ↦ true) =
      (r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  have hne : (fun _ : Fin n ↦ true) ≠ (fun _ : Fin n ↦ false) := fun h ↦
    Bool.false_ne_true (congr_fun h ⟨0, hn⟩).symm
  simp [ghzLikeState, QuantumInformation.ket_apply, hne]
/-- Coordinate evaluation of `ghzLikeState n r₀ r₁ φ` outside $\{|0\rangle^{\otimes n},
|1\rangle^{\otimes n}\}$ vanishes. -/
lemma ghzLikeState_apply_of_ne (n : ℕ) (r₀ r₁ φ : ℝ) {x : Fin n → Bool}
    (hx₀ : x ≠ fun _ ↦ false) (hx₁ : x ≠ fun _ ↦ true) :
    (ghzLikeState n r₀ r₁ φ).ofLp x = 0 := by
  simp [ghzLikeState, QuantumInformation.ket_apply, hx₀, hx₁]

/-- Predicate characterizing $n$-qubit GHZ-like state vectors supported on
$\{|0\rangle^{\otimes n}, |1\rangle^{\otimes n}\}$. -/
def IsGHZLikeState {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : Prop :=
  ∀ x, ψ.ofLp x ≠ 0 → x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)
/-- Logical unfolding characterization of `IsGHZLikeState`. -/
@[simp, grind =]
lemma isGHZLikeState_iff {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    IsGHZLikeState ψ ↔ ∀ x, ψ.ofLp x ≠ 0 → x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := Iff.rfl
/-- Every `ghzLikeState n r₀ r₁ φ` satisfies `IsGHZLikeState`. -/
lemma isGHZLikeState_ghzLikeState (n : ℕ) (r₀ r₁ φ : ℝ) :
    IsGHZLikeState (ghzLikeState n r₀ r₁ φ) := by
  intro x hx; by_contra hnot; push Not at hnot
  exact hx (ghzLikeState_apply_of_ne n r₀ r₁ φ hnot.1 hnot.2)

/-- The set of normalized $n$-qubit GHZ-like algebraic pure states. -/
def ghzLikeAlgebraicStates (n : ℕ) : Set (QuantumInformation.QubitSpace n) :=
  {ψ ∈ algebraicPureStates (Fin n → Bool) | IsGHZLikeState ψ}
/-- Membership characterization for `ghzLikeAlgebraicStates`. -/
@[simp, grind =]
lemma mem_ghzLikeAlgebraicStates_iff (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    ψ ∈ ghzLikeAlgebraicStates n ↔ ψ ∈ algebraicPureStates (Fin n → Bool) ∧ IsGHZLikeState ψ :=
  Iff.rfl
private def ghzLikeSupport (n : ℕ) : Finset (Fin n → Bool) := {fun _ ↦ false, fun _ ↦ true}
private lemma ghzLikeAlgebraicStates_subset_supported (n : ℕ) :
    ghzLikeAlgebraicStates n ⊆ qubitSupportedAlgebraicPureStates (ghzLikeSupport n) := by
  intro ψ ⟨hψ_alg, hψ_ghz⟩; refine ⟨hψ_alg, fun x hx ↦ ?_⟩
  rcases hψ_ghz x hx with rfl | rfl <;> simp [ghzLikeSupport]
private lemma pair_eq_of_mem_pair {α : Type*} [DecidableEq α] {a b x y : α}
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hxy : x ≠ y) :
    ({x, y} : Finset α) = {a, b} := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · rfl
  · exact Finset.pair_comm _ _
  · exact False.elim (hxy rfl)

/-- **Informational completeness of two local measurement bases for GHZ-like algebraic states**:
whenever the total local phase $\sum_{j=0}^{n-1} \alpha_j$ is algebraic over $\mathbb{Q}$ and
nonzero, `localTwoBases n α` is informationally complete with respect to all $n$-qubit GHZ-like
algebraic pure states. -/
theorem localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates (n : ℕ) (α : Fin n → ℝ)
    (hα_alg : IsAlgebraic ℚ (∑ j : Fin n, α j)) (hα_ne : ∑ j : Fin n, α j ≠ 0) :
    IsInfoCompleteWrt (localTwoBases n α) (ghzLikeAlgebraicStates n) := by
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hx₀_ang : localInducedAngles α x₀ = 0 := by simp [localInducedAngles_apply, x₀]
  have hx₁_ang : localInducedAngles α x₁ = ∑ j : Fin n, α j := by
    simp [localInducedAngles_apply, x₁]
  have hsupp_ang : NonDegenerateQubitAnglesOn (ghzLikeSupport n) (localInducedAngles α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; simp only [ghzLikeSupport, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · change IsAlgebraic ℚ (localInducedAngles α x₀); rw [hx₀_ang]; exact isAlgebraic_zero
      · change IsAlgebraic ℚ (localInducedAngles α x₁); rw [hx₁_ang]; exact hα_alg
    · intro x hx y hy hxy
      simp only [ghzLikeSupport, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · change localInducedAngles α x₀ ≠ localInducedAngles α x₁
        rw [hx₀_ang, hx₁_ang]; exact hα_ne.symm
      · change localInducedAngles α x₁ ≠ localInducedAngles α x₀
        rw [hx₀_ang, hx₁_ang]; exact hα_ne
      · exact False.elim (hxy rfl)
    · intro x hx y hy x' hx' y' hy' hxy hx'y' hpair
      simp only [ghzLikeSupport, Finset.mem_insert, Finset.mem_singleton] at hx hy hx' hy'
      exact False.elim (hpair
        ((pair_eq_of_mem_pair hx hy hxy).trans (pair_eq_of_mem_pair hx' hy' hx'y').symm))
  exact IsInfoCompleteOn.mono (ghzLikeAlgebraicStates_subset_supported n) (fun _ h ↦ h.1)
    (localTwoBases_isInfoCompleteOn_support n (ghzLikeSupport n) α hsupp_ang)
private lemma sum_geomAngleTwo_ne_zero {n : ℕ} [NeZero n] {z₀ : ℝ} (hz₀_ne : z₀ ≠ 0) :
    ∑ j : Fin n, geomAngleTwo z₀ j ≠ 0 := by
  have hsum : ∑ j : Fin n, geomAngleTwo z₀ j = (∑ j : Fin n, (2 : ℝ) ^ j.val) * z₀ := by
    simp only [geomAngleTwo_apply, Finset.sum_mul]
  rw [hsum]; refine mul_ne_zero (ne_of_gt ?_) hz₀_ne
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (0 : Fin n).val := by positivity
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j : Fin n ↦ (2 : ℝ) ^ j.val)
      (fun j _ ↦ by positivity) (Finset.mem_univ (0 : Fin n)))

/-- Explicit geometric power-of-two instantiation $\alpha_k = 2^k z_0$ ($z_0 \ne 0$ algebraic,
$n \ge 1$) for two-local-basis tomography of GHZ-like algebraic states. -/
theorem localTwoBases_geomAngleTwo_isInfoCompleteWrt_ghzLikeAlgebraicStates (n : ℕ) [NeZero n]
    (z₀ : ℝ) (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    IsInfoCompleteWrt (localTwoBases n (fun k : Fin n ↦ geomAngleTwo z₀ k))
      (ghzLikeAlgebraicStates n) :=
  localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates n _
    (isAlgebraic_sum Finset.univ fun j _ ↦
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).pow j.val).mul hz₀_alg)
    (sum_geomAngleTwo_ne_zero hz₀_ne)

/-- Explicit prime square-root instantiation $\alpha_k = \sqrt{p_k}$ for any family
$p : \mathrm{Fin}\,n \to \mathbb{N}$ of primes ($n \ge 1$) on GHZ-like algebraic states. -/
theorem localTwoBases_primeSqrt_isInfoCompleteWrt_ghzLikeAlgebraicStates (n : ℕ) [NeZero n]
    (p : Fin n → ℕ) (hp : ∀ k, Nat.Prime (p k)) :
    IsInfoCompleteWrt (localTwoBases n (primeSqrtAngle p)) (ghzLikeAlgebraicStates n) := by
  have halg_sqrt : ∀ k : Fin n, IsAlgebraic ℚ (primeSqrtAngle p k) := fun k ↦ by
    have hsq : IsAlgebraic ℚ (primeSqrtAngle p k ^ 2) := by
      rw [primeSqrtAngle_apply, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact isAlgebraic_natCast (p k)
    exact hsq.of_pow two_pos
  have hpos : (0 : ℝ) < primeSqrtAngle p 0 := by
    rw [primeSqrtAngle_apply]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp 0).pos)
  exact localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates n (primeSqrtAngle p)
    (isAlgebraic_sum Finset.univ fun k _ ↦ halg_sqrt k)
    (ne_of_gt (lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := primeSqrtAngle p)
        (fun k _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ (0 : Fin n)))))

/-- Single-qubit-rotation instantiation $R_1 \otimes I^{\otimes (n-1)}$ ($\alpha_0 \ne 0$
algebraic and $\alpha_j = 0$ for all $j \ne 0$, $n \ge 1$) for two-local-basis tomography of
GHZ-like algebraic states. -/
theorem localTwoBases_singleQubit_isInfoCompleteWrt_ghzLikeAlgebraicStates (n : ℕ) [NeZero n]
    (α : Fin n → ℝ) (h0_alg : IsAlgebraic ℚ (α 0)) (h0_ne : α 0 ≠ 0)
    (hrest : ∀ j : Fin n, j ≠ 0 → α j = 0) :
    IsInfoCompleteWrt (localTwoBases n α) (ghzLikeAlgebraicStates n) := by
  have hsum : ∑ j : Fin n, α j = α 0 :=
    Finset.sum_eq_single 0 (fun j _ hj ↦ hrest j hj) (fun h ↦ absurd (Finset.mem_univ 0) h)
  exact localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates n α
    (hsum ▸ h0_alg) (hsum ▸ h0_ne)

end WLikeAndGHZLikeStates

end Papers.arxiv_2501_17061
