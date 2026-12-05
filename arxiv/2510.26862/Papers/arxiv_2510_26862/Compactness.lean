module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "Positivity-preserving Well-balanced PAMPA Schemes with Global Flux quadrature for
   One-dimensional Shallow Water Models", arXiv:2510.26862 (v1),
   https://arxiv.org/abs/2510.26862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26862.Positivity

/-!
# Quasi-Conservative Global Flux, Upwind Consistency, and Scheme Compactness

Continuous global flux derivatives, upwind Jacobian sign matrices and quadratic residual
consistency, compactness, locality, and basepoint-anchor invariance of the blended PAMPA scheme,
and near-dry desingularized velocity filter properties for `arXiv:2510.26862v1` under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `continuousGlobalFlux_basepoint_shift`,
  `continuousGlobalFlux_hasDerivAt`, `continuousGlobalFlux_deriv_eq_zero_iff`,
  `continuousGlobalFlux_eq_const_of_steady`, `svSignMatrixPos_add_neg`,
  `svSignMatrixWith_commute_jacobian`, `svSignMatrixPos_commute_jacobian`,
  `svSignMatrixNeg_commute_jacobian`, `rswSignMatrixPos_add_neg`, `fdDerivLeftBiased_quadratic`,
  `fdDerivRightBiased_quadratic`, `highRes_consistency_quadratic`,
  `svLowFluxRight_sub_svLowFluxLeft`, `rswLowFluxRight_sub_rswLowFluxLeft`, `svDeltaGLeft_local`,
  `svDeltaGRight_local`, `rswDeltaGLeft_local`, `rswDeltaGRight_local`,
  `fdDerivLeftBiased_local_diff`, `fdDerivRightBiased_local_diff`, `fdDerivLeftBiased_source_local`,
  `fdDerivRightBiased_source_local`, `cumulativeIntSum_anchor_diff`, `ppTheta_anchor_invariant`,
  `svBlendedFluxPair`, `rswBlendedFluxPair`, `svBlendedResPair`, `rswBlendedResPair`,
  `svScheme_anchor_invariant`, `rswScheme_anchor_invariant`, `svCellAvg_compact_stencil`,
  `rswCellAvg_compact_stencil`, `svNode_compact_stencil`, `rswNode_compact_stencil`,
  `filterPoly_factor`, `filterPoly_zero`, `filterPoly_self`, `filterPoly_nonneg`,
  `denom_pos_of_filterPoly`, `continuousAt_filteredVelocity`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Equations `\label{1.2}`–`\label{1.2b}` (L80–95): `continuousGlobalFlux_basepoint_shift`,
    `continuousGlobalFlux_hasDerivAt`, `continuousGlobalFlux_deriv_eq_zero_iff`,
    `continuousGlobalFlux_eq_const_of_steady`.
  - Equations `\label{2.6b}`–`\label{2.6c}` & upwind sign matrices (L662–673, L687–706):
    `svSignMatrixPos_add_neg`, `svSignMatrixWith_commute_jacobian`,
    `svSignMatrixPos_commute_jacobian`, `svSignMatrixNeg_commute_jacobian`,
    `rswSignMatrixPos_add_neg`, `fdDerivLeftBiased_quadratic`, `fdDerivRightBiased_quadratic`,
    `highRes_consistency_quadratic`.
  - Proposition 2.2 `\label{compactness}` (L708–751): `svLowFluxRight_sub_svLowFluxLeft`,
    `rswLowFluxRight_sub_rswLowFluxLeft`, `svDeltaGLeft_local`, `svDeltaGRight_local`,
    `rswDeltaGLeft_local`, `rswDeltaGRight_local`, `fdDerivLeftBiased_local_diff`,
    `fdDerivRightBiased_local_diff`, `fdDerivLeftBiased_source_local`,
    `fdDerivRightBiased_source_local`, `cumulativeIntSum_anchor_diff`, `ppTheta_anchor_invariant`,
    `svBlendedFluxPair`, `rswBlendedFluxPair`, `svBlendedResPair`, `rswBlendedResPair`,
    `svScheme_anchor_invariant`, `rswScheme_anchor_invariant`, `svCellAvg_compact_stencil`,
    `rswCellAvg_compact_stencil`, `svNode_compact_stencil`, `rswNode_compact_stencil`.
  - Remark 2.4 near-dry velocity filter (L1024–1034): `filterPoly_factor`, `filterPoly_zero`,
    `filterPoly_self`, `filterPoly_nonneg`, `denom_pos_of_filterPoly`,
    `continuousAt_filteredVelocity`.
-/

public section

namespace Papers.arxiv_2510_26862

open MeasureTheory Filter Topology

/-! ### 1. Quasi-Conservative Continuous Global Flux -/

/-- Basepoint shift identity for `continuousGlobalFlux`. -/
theorem continuousGlobalFlux_basepoint_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : E → ℝ → E) (xHat₁ xHat₂ : ℝ) (u : ℝ → E) (x : ℝ)
    (h12 : IntervalIntegrable (fun ξ ↦ S (u ξ) ξ) volume xHat₁ xHat₂)
    (h2x : IntervalIntegrable (fun ξ ↦ S (u ξ) ξ) volume xHat₂ x) :
    continuousGlobalFlux f S xHat₁ u x =
      continuousGlobalFlux f S xHat₂ u x - ∫ ξ in xHat₁..xHat₂, S (u ξ) ξ := by
  rw [continuousGlobalFlux_apply, continuousGlobalFlux_apply,
    ← intervalIntegral.integral_add_adjacent_intervals h12 h2x]; abel

/-- Fundamental-theorem derivative $\partial_x \mathbf{G}(\mathbf{u}, x) =
\partial_x \mathbf{f}(\mathbf{u}(x)) - \mathbf{S}(\mathbf{u}(x), x)$. -/
theorem continuousGlobalFlux_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) (S : E → ℝ → E) (xHat : ℝ) (u : ℝ → E) (df : E) (x : ℝ)
    (hf : HasDerivAt (fun ξ ↦ f (u ξ)) df x)
    (hint : IntervalIntegrable (fun ξ ↦ S (u ξ) ξ) volume xHat x)
    (hmeas : StronglyMeasurableAtFilter (fun ξ ↦ S (u ξ) ξ) (𝓝 x))
    (hcont : ContinuousAt (fun ξ ↦ S (u ξ) ξ) x) :
    HasDerivAt (continuousGlobalFlux f S xHat u) (df - S (u x) x) x := by
  rw [continuousGlobalFlux_def]
  exact hf.sub (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont)

/-- Pointwise steady-state characterization $\partial_x \mathbf{G}(\mathbf{u}, x) = 0$. -/
theorem continuousGlobalFlux_deriv_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) (S : E → ℝ → E) (xHat : ℝ) (u : ℝ → E) (df : E) (x : ℝ)
    (hf : HasDerivAt (fun ξ ↦ f (u ξ)) df x)
    (hint : IntervalIntegrable (fun ξ ↦ S (u ξ) ξ) volume xHat x)
    (hmeas : StronglyMeasurableAtFilter (fun ξ ↦ S (u ξ) ξ) (𝓝 x))
    (hcont : ContinuousAt (fun ξ ↦ S (u ξ) ξ) x) :
    deriv (continuousGlobalFlux f S xHat u) x = 0 ↔ df = S (u x) x := by
  rw [(continuousGlobalFlux_hasDerivAt f S xHat u df x hf hint hmeas hcont).deriv, sub_eq_zero]

/-- On any convex interval $s$, a smooth steady state has constant global flux. -/
theorem continuousGlobalFlux_eq_const_of_steady {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) (S : E → ℝ → E) (xHat : ℝ) (u : ℝ → E) {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt (fun ξ ↦ f (u ξ)) (S (u x) x) x)
    (hint : ∀ x ∈ s, IntervalIntegrable (fun ξ ↦ S (u ξ) ξ) volume xHat x)
    (hmeas : ∀ x ∈ s, StronglyMeasurableAtFilter (fun ξ ↦ S (u ξ) ξ) (𝓝 x))
    (hcont : ∀ x ∈ s, ContinuousAt (fun ξ ↦ S (u ξ) ξ) x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    continuousGlobalFlux f S xHat u x = continuousGlobalFlux f S xHat u y := by
  have hder : ∀ z ∈ s, HasFDerivWithinAt (continuousGlobalFlux f S xHat u) (0 : ℝ →L[ℝ] E) s z :=
    fun z hz ↦ by
      have hd := continuousGlobalFlux_hasDerivAt f S xHat u (S (u z) z) z
        (hf z hz) (hint z hz) (hmeas z hz) (hcont z hz)
      rw [sub_self] at hd; simpa using hd.hasFDerivAt.hasFDerivWithinAt
  simpa [sub_eq_zero] using
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hder (C := 0) (fun _ _ ↦ by simp) hy hx

/-! ### 2. Upwind Jacobian Sign Matrices and Quadratic Residual Consistency -/

private lemma eigSignPos_add_neg_of_ne_zero {lam : ℝ} (h : lam ≠ 0) :
    eigSignPos lam + eigSignNeg lam = 1 := by
  rw [eigSignPos_apply, eigSignNeg_apply]; rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte, zero_add]
  · exact absurd rfl h
  · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte, add_zero]

/-- Partition of unity $\widetilde{J}^+(\mathbf{u}) + \widetilde{J}^-(\mathbf{u}) = I_2$ for SV. -/
theorem svSignMatrixPos_add_neg (g : ℝ) (u : Fin 2 → ℝ) (hg : 0 < g) (hh : 0 < u 0)
    (hcrit : |svVelocity u| ≠ Real.sqrt (g * u 0)) :
    svSignMatrixPos g u + svSignMatrixNeg g u = 1 := by
  have hc : 0 < Real.sqrt (g * u 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have hs1 := eigSignPos_add_neg_of_ne_zero fun (h0 : svVelocity u - Real.sqrt (g * u 0) = 0) ↦
    hcrit (by rw [sub_eq_zero.mp h0, abs_of_pos hc])
  have hs2 := eigSignPos_add_neg_of_ne_zero fun (h0 : svVelocity u + Real.sqrt (g * u 0) = 0) ↦
    hcrit (by rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_of_pos hc])
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, svSignMatrixPos_apply, svSignMatrixNeg_apply,
      svSignMatrixWith_apply, hc.ne', ↓reduceIte, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero] <;> field_simp <;>
    simp only [eq_sub_of_add_eq' hs1, eq_sub_of_add_eq' hs2] <;> ring

/-- Any spectral-function matrix `svSignMatrixWith sgn g u` commutes with `svJacobian g u`. -/
theorem svSignMatrixWith_commute_jacobian (sgn : ℝ → ℝ) (g : ℝ) (u : Fin 2 → ℝ)
    (hgu : 0 ≤ g * u 0) :
    svSignMatrixWith sgn g u * svJacobian g u = svJacobian g u * svSignMatrixWith sgn g u := by
  by_cases hc0 : Real.sqrt (g * u 0) = 0
  · have hmat : svSignMatrixWith sgn g u = sgn (svVelocity u) • 1 := by
      ext i j; simp only [svSignMatrixWith_apply, hc0, ↓reduceIte]
    rw [hmat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · have hcsq : Real.sqrt (g * u 0) ^ 2 = g * u 0 := Real.sq_sqrt hgu
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, svSignMatrixWith_apply, hc0, ↓reduceIte,
        svJacobian_apply, Fin.zero_eta, Fin.mk_one] <;>
      field_simp <;> (try simp only [hcsq]) <;> ring

/-- Positive upwind sign matrix $\widetilde{J}^+(\mathbf{u})$ commutes with $J(\mathbf{u})$. -/
theorem svSignMatrixPos_commute_jacobian (g : ℝ) (u : Fin 2 → ℝ) (hgu : 0 ≤ g * u 0) :
    svSignMatrixPos g u * svJacobian g u = svJacobian g u * svSignMatrixPos g u := by
  rw [show svSignMatrixPos g u = svSignMatrixWith eigSignPos g u by
    ext i j; simp only [svSignMatrixPos_apply]]
  exact svSignMatrixWith_commute_jacobian eigSignPos g u hgu

/-- Negative upwind sign matrix $\widetilde{J}^-(\mathbf{u})$ commutes with $J(\mathbf{u})$. -/
theorem svSignMatrixNeg_commute_jacobian (g : ℝ) (u : Fin 2 → ℝ) (hgu : 0 ≤ g * u 0) :
    svSignMatrixNeg g u * svJacobian g u = svJacobian g u * svSignMatrixNeg g u := by
  rw [show svSignMatrixNeg g u = svSignMatrixWith eigSignNeg g u by
    ext i j; simp only [svSignMatrixNeg_apply]]
  exact svSignMatrixWith_commute_jacobian eigSignNeg g u hgu

/-- Partition of unity $\widetilde{J}^+(\mathbf{u}) + \widetilde{J}^-(\mathbf{u}) = I_3$ for RSW. -/
theorem rswSignMatrixPos_add_neg (g : ℝ) (u : Fin 3 → ℝ) (hg : 0 < g) (hh : 0 < u 0)
    (hu0 : rswVelocityU u ≠ 0) (hcrit : |rswVelocityU u| ≠ Real.sqrt (g * u 0)) :
    rswSignMatrixPos g u + rswSignMatrixNeg g u = 1 := by
  have hc : 0 < Real.sqrt (g * u 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have hs1 := eigSignPos_add_neg_of_ne_zero fun (h0 : rswVelocityU u - Real.sqrt (g * u 0) = 0) ↦
    hcrit (by rw [sub_eq_zero.mp h0, abs_of_pos hc])
  have hs2 := eigSignPos_add_neg_of_ne_zero hu0
  have hs3 := eigSignPos_add_neg_of_ne_zero fun (h0 : rswVelocityU u + Real.sqrt (g * u 0) = 0) ↦
    hcrit (by rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_of_pos hc])
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, rswSignMatrixPos_apply, rswSignMatrixNeg_apply,
      rswSignMatrixWith_apply, hc.ne', ↓reduceIte, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, add_zero] <;> field_simp <;>
    simp only [eq_sub_of_add_eq' hs1, eq_sub_of_add_eq' hs2, eq_sub_of_add_eq' hs3] <;> ring

/-- Left-biased stencil $\partial_x^+ \mathbf{G}_j$ reproduces $\mathbf{g}_1$ on quadratics. -/
theorem fdDerivLeftBiased_quadratic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dx : ℝ) (G₀ g₁ g₂ : E) (j : ℤ) (hdx : dx ≠ 0) :
    let G := fun x ↦ G₀ + (x - gridNode x₀ dx j) • g₁ + ((x - gridNode x₀ dx j) ^ 2) • g₂
    fdDerivLeftBiased dx (fun k ↦ G (gridNode x₀ dx k)) (fun k ↦ G (cellMidpoint x₀ dx k)) j =
      g₁ := by
  intro G
  have hL : gridNode x₀ dx (j - 1) - gridNode x₀ dx j = -dx := by
    simp only [gridNode_apply, Int.cast_sub, Int.cast_one]; ring
  have hM : cellMidpoint x₀ dx (j - 1) - gridNode x₀ dx j = -(dx / 2) := by
    simp only [cellMidpoint_apply, gridNode_apply, Int.cast_sub, Int.cast_one]; ring
  simp only [fdDerivLeftBiased_apply, G, hL, hM, sub_self, zero_smul, add_zero,
    zero_pow two_ne_zero]
  rw [show G₀ + -dx • g₁ + (-dx) ^ 2 • g₂ -
      (4 : ℝ) • (G₀ + -(dx / 2) • g₁ + (-(dx / 2)) ^ 2 • g₂) + (3 : ℝ) • G₀ = dx • g₁ by module,
    inv_smul_smul₀ hdx]

/-- Right-biased stencil $\partial_x^- \mathbf{G}_j$ reproduces $\mathbf{g}_1$ on quadratics. -/
theorem fdDerivRightBiased_quadratic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dx : ℝ) (G₀ g₁ g₂ : E) (j : ℤ) (hdx : dx ≠ 0) :
    let G := fun x ↦ G₀ + (x - gridNode x₀ dx j) • g₁ + ((x - gridNode x₀ dx j) ^ 2) • g₂
    fdDerivRightBiased dx (fun k ↦ G (gridNode x₀ dx k)) (fun k ↦ G (cellMidpoint x₀ dx k)) j =
      g₁ := by
  intro G
  have hM : cellMidpoint x₀ dx j - gridNode x₀ dx j = dx / 2 := by
    simp only [cellMidpoint_apply, gridNode_apply]; ring
  have hR : gridNode x₀ dx (j + 1) - gridNode x₀ dx j = dx := by
    simp only [gridNode_apply, Int.cast_add, Int.cast_one]; ring
  simp only [fdDerivRightBiased_apply, G, sub_self, hM, hR, zero_smul, add_zero,
    zero_pow two_ne_zero]
  rw [show (-3 : ℝ) • G₀ + (4 : ℝ) • (G₀ + (dx / 2) • g₁ + (dx / 2) ^ 2 • g₂) -
      (G₀ + dx • g₁ + dx ^ 2 • g₂) = dx • g₁ by module, inv_smul_smul₀ hdx]

/-- Upwind high-order residual consistency on quadratic global flux profiles. -/
theorem highRes_consistency_quadratic {n : ℕ} (jSignPos jSignNeg : Matrix (Fin n) (Fin n) ℝ)
    (hsum : jSignPos + jSignNeg = 1) (x₀ dx : ℝ) (G₀ g₁ g₂ : Fin n → ℝ) (j : ℤ) (hdx : dx ≠ 0) :
    let G := fun x ↦ G₀ + (x - gridNode x₀ dx j) • g₁ + ((x - gridNode x₀ dx j) ^ 2) • g₂
    highResRight jSignPos dx (fun k ↦ G (gridNode x₀ dx k)) (fun k ↦ G (cellMidpoint x₀ dx k)) j +
      highResLeft jSignNeg dx (fun k ↦ G (gridNode x₀ dx k))
        (fun k ↦ G (cellMidpoint x₀ dx k)) j = g₁ := by
  intro G
  rw [highResRight_apply, highResLeft_apply, fdDerivLeftBiased_quadratic x₀ dx G₀ g₁ g₂ j hdx,
    fdDerivRightBiased_quadratic x₀ dx G₀ g₁ g₂ j hdx, ← Matrix.add_mulVec, hsum,
    Matrix.one_mulVec]

/-! ### 3. Compactness, Locality, and Anchor Independence -/

/-- Cancellation of $\mathbf{R}_{j+1/2}$ in $\widetilde{\mathbf{G}}_{j+1} -
\widetilde{\mathbf{G}}_j$ for SV. -/
theorem svLowFluxRight_sub_svLowFluxLeft (g n dx : ℝ) (αInt : ℤ → ℝ) (uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) :
    svLowFluxRight g n dx αInt uAvg bAvg rHalf j - svLowFluxLeft g n dx αInt uAvg bAvg rHalf j =
    svLowFluxRight g n dx αInt uAvg bAvg 0 j - svLowFluxLeft g n dx αInt uAvg bAvg 0 j := by
  simp only [svLowFluxRight_apply, svLowFluxLeft_apply, Pi.zero_apply]; abel

/-- Cancellation of $\mathbf{R}_{j+1/2}$ in $\widetilde{\mathbf{G}}_{j+1} -
\widetilde{\mathbf{G}}_j$ for RSW. -/
theorem rswLowFluxRight_sub_rswLowFluxLeft (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) :
    rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j -
      rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j =
    rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg 0 j -
      rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg 0 j := by
  simp only [rswLowFluxRight_apply, rswLowFluxLeft_apply, Pi.zero_apply]; abel

/-- Cell-local increment formula for $\Delta \mathbf{G}_j$ in SV. -/
theorem svDeltaGLeft_local (g n dx : ℝ) (αInt : ℤ → ℝ) (uNode uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) :
    highGlobalFlux (svFlux g) (uNode j) (rNode j) - svLowFluxLeft g n dx αInt uAvg bAvg rHalf j =
    (rHalf j - rNode j) + (highGlobalFlux (svFlux g) (uNode j) 0 -
      svLowFluxLeft g n dx αInt uAvg bAvg 0 j) := by
  simp only [highGlobalFlux_apply, svLowFluxLeft_apply, Pi.zero_apply]; abel

/-- Cell-local increment formula for $\Delta \mathbf{G}_{j+1}$ in SV. -/
theorem svDeltaGRight_local (g n dx : ℝ) (αInt : ℤ → ℝ) (uNode uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) :
    highGlobalFlux (svFlux g) (uNode (j + 1)) (rNode (j + 1)) -
      svLowFluxRight g n dx αInt uAvg bAvg rHalf j =
    (rHalf j - rNode (j + 1)) + (highGlobalFlux (svFlux g) (uNode (j + 1)) 0 -
      svLowFluxRight g n dx αInt uAvg bAvg 0 j) := by
  simp only [highGlobalFlux_apply, svLowFluxRight_apply, Pi.zero_apply]; abel

/-- Cell-local increment formula for $\Delta \mathbf{G}_j$ in RSW. -/
theorem rswDeltaGLeft_local (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) :
    highGlobalFlux (rswFlux g) (uNode j) (rNode j) -
      rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j =
    (rHalf j - rNode j) + (highGlobalFlux (rswFlux g) (uNode j) 0 -
      rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg 0 j) := by
  simp only [highGlobalFlux_apply, rswLowFluxLeft_apply, Pi.zero_apply]; abel

/-- Cell-local increment formula for $\Delta \mathbf{G}_{j+1}$ in RSW. -/
theorem rswDeltaGRight_local (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) :
    highGlobalFlux (rswFlux g) (uNode (j + 1)) (rNode (j + 1)) -
      rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j =
    (rHalf j - rNode (j + 1)) + (highGlobalFlux (rswFlux g) (uNode (j + 1)) 0 -
      rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg 0 j) := by
  simp only [highGlobalFlux_apply, rswLowFluxRight_apply, Pi.zero_apply]; abel

/-- Local difference recasting of $\partial_x^+ \mathbf{G}_j$. -/
theorem fdDerivLeftBiased_local_diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (j : ℤ) :
    fdDerivLeftBiased dx gNode gHalf j =
      (4 / dx) • (gNode j - gHalf (j - 1)) - (1 / dx) • (gNode j - gNode (j - 1)) := by
  rw [fdDerivLeftBiased_apply]; module

/-- Symmetric local difference recasting of $\partial_x^- \mathbf{G}_j$. -/
theorem fdDerivRightBiased_local_diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (j : ℤ) :
    fdDerivRightBiased dx gNode gHalf j =
      (4 / dx) • (gHalf j - gNode j) - (1 / dx) • (gNode (j + 1) - gNode j) := by
  rw [fdDerivRightBiased_apply]; module

/-- Local flux-plus-source-increment decomposition of $\partial_x^+ \mathbf{G}_j$ for
$\mathbf{G} = \mathbf{f}(\mathbf{u}) - \mathbf{R}$. -/
theorem fdDerivLeftBiased_source_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (f : E → E) (uNode uHalf rNode rHalf : ℤ → E) (j : ℤ) :
    fdDerivLeftBiased dx (fun k ↦ highGlobalFlux f (uNode k) (rNode k))
        (fun k ↦ highGlobalFlux f (uHalf k) (rHalf k)) j =
      fdDerivLeftBiased dx (fun k ↦ f (uNode k)) (fun k ↦ f (uHalf k)) j -
        (3 / dx) • (rNode j - rNode (j - 1)) + (4 / dx) • (rHalf (j - 1) - rNode (j - 1)) := by
  simp only [fdDerivLeftBiased_apply, highGlobalFlux_apply]; module

/-- Symmetric local flux-plus-source-increment decomposition of $\partial_x^- \mathbf{G}_j$ for
$\mathbf{G} = \mathbf{f}(\mathbf{u}) - \mathbf{R}$. -/
theorem fdDerivRightBiased_source_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (f : E → E) (uNode uHalf rNode rHalf : ℤ → E) (j : ℤ) :
    fdDerivRightBiased dx (fun k ↦ highGlobalFlux f (uNode k) (rNode k))
        (fun k ↦ highGlobalFlux f (uHalf k) (rHalf k)) j =
      fdDerivRightBiased dx (fun k ↦ f (uNode k)) (fun k ↦ f (uHalf k)) j +
        (1 / dx) • (rNode (j + 1) - rNode j) - (4 / dx) • (rHalf j - rNode j) := by
  simp only [fdDerivRightBiased_apply, highGlobalFlux_apply]; module

private lemma int_rec_shift_of_step {E : Type*} [AddCommGroup E] (δ : ℤ → E) (f g : ℤ → E)
    (hf : ∀ k, f (k + 1) = f k + δ k) (hg : ∀ k, g (k + 1) = g k + δ k) (j₁ : ℤ) (C : E)
    (h0 : f j₁ = g j₁ + C) (k : ℤ) : f k = g k + C := by
  have hpos : ∀ n : ℕ, f (j₁ + n) = g (j₁ + n) + C := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hk : j₁ + ((n + 1 : ℕ) : ℤ) = (j₁ + n) + 1 := by push_cast; ring
      rw [hk, hf, hg, ih]; abel
  have hneg : ∀ n : ℕ, f (j₁ - n) = g (j₁ - n) + C := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hk : (j₁ - ((n + 1 : ℕ) : ℤ)) + 1 = j₁ - n := by push_cast; ring
      have h1 := hf (j₁ - ((n + 1 : ℕ) : ℤ)); have h2 := hg (j₁ - ((n + 1 : ℕ) : ℤ))
      rw [hk, ih] at h1; rw [hk] at h2
      exact add_right_cancel (by rw [← h1, h2]; abel :
        f (j₁ - ((n + 1 : ℕ) : ℤ)) + δ (j₁ - ((n + 1 : ℕ) : ℤ)) =
          (g (j₁ - ((n + 1 : ℕ) : ℤ)) + C) + δ (j₁ - ((n + 1 : ℕ) : ℤ)))
  by_cases hle : j₁ ≤ k
  · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    rw [(by omega : k = j₁ + n)]; exact hpos n
  · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge hle))
    rw [(by omega : k = j₁ - n)]; exact hneg n

/-- Anchor independence of `cumulativeIntSum` under $(j_0, \mathbf{R}_0) \mapsto
(j_1, \mathbf{R}_1)$. -/
theorem cumulativeIntSum_anchor_diff {E : Type*} [AddCommGroup E] (δ : ℤ → E)
    (j₀ j₁ : ℤ) (R₀ R₁ : E) :
    ∃ C : E, ∀ k : ℤ, cumulativeIntSum δ j₁ R₁ k = cumulativeIntSum δ j₀ R₀ k + C :=
  ⟨R₁ - cumulativeIntSum δ j₀ R₀ j₁, int_rec_shift_of_step δ _ _ (cumulativeIntSum_add_one δ j₁ R₁)
    (cumulativeIntSum_add_one δ j₀ R₀) j₁ _ (by rw [cumulativeIntSum_self]; abel)⟩

private lemma fdDerivLeftBiased_shift_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (C : E) (j : ℤ) :
    fdDerivLeftBiased dx (fun k ↦ gNode k - C) (fun k ↦ gHalf k - C) j =
      fdDerivLeftBiased dx gNode gHalf j := by
  rw [fdDerivLeftBiased_apply, fdDerivLeftBiased_apply]; module

private lemma fdDerivRightBiased_shift_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (C : E) (j : ℤ) :
    fdDerivRightBiased dx (fun k ↦ gNode k - C) (fun k ↦ gHalf k - C) j =
      fdDerivRightBiased dx gNode gHalf j := by
  rw [fdDerivRightBiased_apply, fdDerivRightBiased_apply]; module

private lemma blendedFluxPP_shift_const {m : ℕ} [NeZero m] (θOE α hP hM uR uL : ℝ)
    (gLow gHigh C : Fin m → ℝ) :
    blendedFluxPP θOE α hP hM uR uL (gLow - C) (gHigh - C) =
      blendedFluxPP θOE α hP hM uR uL gLow gHigh - C := by
  have hd : (gHigh - C) 0 - (gLow - C) 0 = gHigh 0 - gLow 0 := by simp
  simp only [blendedFluxPP_apply, blendedValue_apply, hd]; abel

/-- Anchor independence of `fluxPPTheta`, `repairedNodePPThetaRight`,
and `repairedNodePPThetaLeft`. -/
theorem ppTheta_anchor_invariant {m : ℕ} [NeZero m] (f : (Fin m → ℝ) → (Fin m → ℝ)) (dx : ℝ)
    (uNode uMid : ℤ → Fin m → ℝ) (lowL lowR : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (hLowL : ∀ r C j, lowL (fun k ↦ r k + C) j = lowL r j - C)
    (hLowR : ∀ r C j, lowR (fun k ↦ r k + C) j = lowR r j - C)
    (cellHalf cellFull : ℤ → Fin m → ℝ) (j₀ j₁ : ℤ) (R₀ R₁ : Fin m → ℝ)
    (αInt αSubL αSubR hP hM hSLM hSRP uR uL uAL uAC : ℤ → ℝ)
    (lowResR lowResL : ℤ → Fin m → ℝ) (jPos jNeg : ℤ → Matrix (Fin m) (Fin m) ℝ) (j : ℤ) :
    let r₀ := cumulativeIntSum cellFull j₀ R₀; let h₀ := fun k ↦ r₀ k + cellHalf k
    let r₁ := cumulativeIntSum cellFull j₁ R₁; let h₁ := fun k ↦ r₁ k + cellHalf k
    fluxPPTheta (αInt j) (hP j) (hM j) (uR j) (uL j)
        ((highGlobalFlux f (uNode j) (r₁ j) - lowL h₁ j) 0) =
      fluxPPTheta (αInt j) (hP j) (hM j) (uR j) (uL j)
        ((highGlobalFlux f (uNode j) (r₀ j) - lowL h₀ j) 0) ∧
    fluxPPTheta (αInt (j + 1)) (hP (j + 1)) (hM (j + 1)) (uR (j + 1)) (uL (j + 1))
        ((highGlobalFlux f (uNode (j + 1)) (r₁ (j + 1)) - lowR h₁ j) 0) =
      fluxPPTheta (αInt (j + 1)) (hP (j + 1)) (hM (j + 1)) (uR (j + 1)) (uL (j + 1))
        ((highGlobalFlux f (uNode (j + 1)) (r₀ (j + 1)) - lowR h₀ j) 0) ∧
    repairedNodePPThetaRight dx (αSubL j) (hSLM j) (uAL j)
        ((highResRight (jPos j) dx (fun k ↦ highGlobalFlux f (uNode k) (r₁ k))
          (fun k ↦ highGlobalFlux f (uMid k) (h₁ k)) j - lowResR j) 0) =
      repairedNodePPThetaRight dx (αSubL j) (hSLM j) (uAL j)
        ((highResRight (jPos j) dx (fun k ↦ highGlobalFlux f (uNode k) (r₀ k))
          (fun k ↦ highGlobalFlux f (uMid k) (h₀ k)) j - lowResR j) 0) ∧
    repairedNodePPThetaLeft dx (αSubR j) (hSRP j) (uAC j)
        ((highResLeft (jNeg j) dx (fun k ↦ highGlobalFlux f (uNode k) (r₁ k))
          (fun k ↦ highGlobalFlux f (uMid k) (h₁ k)) j - lowResL j) 0) =
      repairedNodePPThetaLeft dx (αSubR j) (hSRP j) (uAC j)
        ((highResLeft (jNeg j) dx (fun k ↦ highGlobalFlux f (uNode k) (r₀ k))
          (fun k ↦ highGlobalFlux f (uMid k) (h₀ k)) j - lowResL j) 0) := by
  intro r₀ h₀ r₁ h₁; obtain ⟨C, hC⟩ := cumulativeIntSum_anchor_diff cellFull j₀ j₁ R₀ R₁
  have hh₁ : h₁ = fun k ↦ h₀ k + C := funext fun k ↦ by simp only [h₁, h₀, r₁, r₀, hC k]; abel
  have hgH : ∀ k, highGlobalFlux f (uNode k) (r₁ k) = highGlobalFlux f (uNode k) (r₀ k) - C :=
    fun k ↦ by simp only [highGlobalFlux_apply, r₁, r₀, hC k]; abel
  have hgM : (fun k ↦ highGlobalFlux f (uMid k) (h₁ k)) =
      fun k ↦ highGlobalFlux f (uMid k) (h₀ k) - C :=
    funext fun k ↦ by simp only [highGlobalFlux_apply, h₁, h₀, r₁, r₀, hC k]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show highGlobalFlux f (uNode j) (r₁ j) - lowL h₁ j =
      highGlobalFlux f (uNode j) (r₀ j) - lowL h₀ j by rw [hh₁, hLowL, hgH]; abel]
  · rw [show highGlobalFlux f (uNode (j + 1)) (r₁ (j + 1)) - lowR h₁ j =
      highGlobalFlux f (uNode (j + 1)) (r₀ (j + 1)) - lowR h₀ j by rw [hh₁, hLowR, hgH]; abel]
  · simp only [highResRight_apply]; rw [funext hgH, hgM, fdDerivLeftBiased_shift_const]
  · simp only [highResLeft_apply]; rw [funext hgH, hgM, fdDerivRightBiased_shift_const]

private noncomputable def blendedFluxPairGen {m : ℕ} [NeZero m] (f : (Fin m → ℝ) → (Fin m → ℝ))
    (vel : (Fin m → ℝ) → ℝ) (lowL lowR : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (αInt : ℤ → ℝ) (uNode uAvg : ℤ → Fin m → ℝ) (bAvg : ℤ → ℝ)
    (rNode rHalf : ℤ → Fin m → ℝ) (θOEFlux : ℤ → ℝ) (j : ℤ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  let hAvg := fun k ↦ uAvg k 0
  (blendedFluxPP (θOEFlux j) (αInt j) (hInterfacePlus hAvg bAvg j) (hInterfaceMinus hAvg bAvg j)
      (vel (uAvg j)) (vel (uAvg (j - 1))) (lowL rHalf j) (highGlobalFlux f (uNode j) (rNode j)),
   blendedFluxPP (θOEFlux (j + 1)) (αInt (j + 1)) (hInterfacePlus hAvg bAvg (j + 1))
      (hInterfaceMinus hAvg bAvg (j + 1)) (vel (uAvg (j + 1))) (vel (uAvg j))
      (lowR rHalf j) (highGlobalFlux f (uNode (j + 1)) (rNode (j + 1))))

/-- Positivity-limited cell-interface flux pair $(\widehat{\mathbf{G}}_j,
\widehat{\mathbf{G}}_{j+1})$ for Saint–Venant. -/
noncomputable def svBlendedFluxPair (g n dx : ℝ) (αInt : ℤ → ℝ) (uNode uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 2 → ℝ) (θOEFlux : ℤ → ℝ) (j : ℤ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  blendedFluxPairGen (svFlux g) svVelocity (svLowFluxLeft g n dx αInt uAvg bAvg)
    (svLowFluxRight g n dx αInt uAvg bAvg) αInt uNode uAvg bAvg rNode rHalf θOEFlux j

/-- Positivity-limited cell-interface flux pair $(\widehat{\mathbf{G}}_j,
\widehat{\mathbf{G}}_{j+1})$ for RSW. -/
noncomputable def rswBlendedFluxPair (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 3 → ℝ)
    (θOEFlux : ℤ → ℝ) (j : ℤ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  blendedFluxPairGen (rswFlux g) rswVelocityU (rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg)
    (rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg) αInt uNode uAvg bAvg rNode rHalf θOEFlux j

private noncomputable def blendedResPairGen {m : ℕ} [NeZero m] (f : (Fin m → ℝ) → (Fin m → ℝ))
    (vel : (Fin m → ℝ) → ℝ) (jPos jNeg : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lowResR lowResL : ℤ → Fin m → ℝ) (dx : ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode uAvg uMid : ℤ → Fin m → ℝ) (bNode bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin m → ℝ)
    (θOEResR θOEResL : ℤ → ℝ) (j : ℤ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  let hAvg := fun k ↦ uAvg k 0
  let gHigh := fun k ↦ highGlobalFlux f (uNode k) (rNode k)
  let gHalf := fun k ↦ highGlobalFlux f (uMid k) (rHalf k)
  (blendedResRightPP dx (θOEResR j) (αSubL j) (hSubcellLeftMinus bNode hAvg bAvg j)
      (vel (uAvg (j - 1))) (lowResR j) (highResRight (jPos j) dx gHigh gHalf j),
   blendedResLeftPP dx (θOEResL j) (αSubR j) (hSubcellRightPlus bNode hAvg bAvg j)
      (vel (uAvg j)) (lowResL j) (highResLeft (jNeg j) dx gHigh gHalf j))

/-- Positivity-limited nodal residual pair $(\widehat{\overrightarrow{\mathbf{\Phi}}}_{j-1/2},
\widehat{\overleftarrow{\mathbf{\Phi}}}_{j+1/2})$ for SV. -/
noncomputable def svBlendedResPair (g n dx : ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode uAvg uMid : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 2 → ℝ)
    (θOEResR θOEResL : ℤ → ℝ) (j : ℤ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  blendedResPairGen (svFlux g) svVelocity (fun k ↦ svSignMatrixPos g (uNode k))
    (fun k ↦ svSignMatrixNeg g (uNode k)) (svLowResRight g n dx αSubL uNode uAvg bNode bAvg)
    (svLowResLeft g n dx αSubR uNode uAvg bNode bAvg) dx αSubL αSubR uNode uAvg uMid
    bNode bAvg rNode rHalf θOEResR θOEResL j

/-- Positivity-limited nodal residual pair $(\widehat{\overrightarrow{\mathbf{\Phi}}}_{j-1/2},
\widehat{\overleftarrow{\mathbf{\Phi}}}_{j+1/2})$ for RSW. -/
noncomputable def rswBlendedResPair (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode uAvg uMid : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (rNode rHalf : ℤ → Fin 3 → ℝ)
    (θOEResR θOEResL : ℤ → ℝ) (j : ℤ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  blendedResPairGen (rswFlux g) rswVelocityU (fun k ↦ rswSignMatrixPos g (uNode k))
    (fun k ↦ rswSignMatrixNeg g (uNode k))
    (rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg)
    (rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg) dx αSubL αSubR uNode uAvg uMid
    bNode bAvg rNode rHalf θOEResR θOEResL j

private def SchemeUpdatesEq {m : ℕ} (dt dx : ℝ) (uNode uAvg : ℤ → Fin m → ℝ)
    (g₀ g₁ p₀ p₁ : ℤ → (Fin m → ℝ) × (Fin m → ℝ)) : Prop :=
  (∀ j, cellAvgSemiDiscreteRHS dx (g₁ j).1 (g₁ j).2 =
    cellAvgSemiDiscreteRHS dx (g₀ j).1 (g₀ j).2) ∧
  (∀ j, cellAvgEulerStep dt dx (uAvg j) (g₁ j).1 (g₁ j).2 =
    cellAvgEulerStep dt dx (uAvg j) (g₀ j).1 (g₀ j).2) ∧
  (∀ j, nodeSemiDiscreteRHS (p₁ j).1 (p₁ j).2 = nodeSemiDiscreteRHS (p₀ j).1 (p₀ j).2) ∧
  (∀ j, nodeEulerStep dt (uNode j) (p₁ j).1 (p₁ j).2 =
    nodeEulerStep dt (uNode j) (p₀ j).1 (p₀ j).2)

private lemma scheme_anchor_invariant_gen {m : ℕ} [NeZero m] (f : (Fin m → ℝ) → (Fin m → ℝ))
    (vel : (Fin m → ℝ) → ℝ) (jPos jNeg : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lowL lowR : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (hLowL : ∀ r C j, lowL (fun k ↦ r k + C) j = lowL r j - C)
    (hLowR : ∀ r C j, lowR (fun k ↦ r k + C) j = lowR r j - C)
    (lowResR lowResL : ℤ → Fin m → ℝ) (dt dx : ℝ) (αInt αSubL αSubR : ℤ → ℝ)
    (uNode uAvg uMid : ℤ → Fin m → ℝ) (bNode bAvg : ℤ → ℝ)
    (θOEFlux θOEResR θOEResL : ℤ → ℝ) (cellHalf cellFull : ℤ → Fin m → ℝ)
    (j₀ j₁ : ℤ) (R₀ R₁ : Fin m → ℝ) :
    let r₀ := cumulativeIntSum cellFull j₀ R₀; let h₀ := fun k ↦ r₀ k + cellHalf k
    let r₁ := cumulativeIntSum cellFull j₁ R₁; let h₁ := fun k ↦ r₁ k + cellHalf k
    SchemeUpdatesEq dt dx uNode uAvg
      (blendedFluxPairGen f vel lowL lowR αInt uNode uAvg bAvg r₀ h₀ θOEFlux)
      (blendedFluxPairGen f vel lowL lowR αInt uNode uAvg bAvg r₁ h₁ θOEFlux)
      (blendedResPairGen f vel jPos jNeg lowResR lowResL dx αSubL αSubR uNode uAvg uMid
        bNode bAvg r₀ h₀ θOEResR θOEResL)
      (blendedResPairGen f vel jPos jNeg lowResR lowResL dx αSubL αSubR uNode uAvg uMid
        bNode bAvg r₁ h₁ θOEResR θOEResL) := by
  intro r₀ h₀ r₁ h₁; obtain ⟨C, hC⟩ := cumulativeIntSum_anchor_diff cellFull j₀ j₁ R₀ R₁
  have hh₁ : h₁ = fun k ↦ h₀ k + C := funext fun k ↦ by simp only [h₁, h₀, r₁, r₀, hC k]; abel
  have hgH : ∀ k, highGlobalFlux f (uNode k) (r₁ k) = highGlobalFlux f (uNode k) (r₀ k) - C :=
    fun k ↦ by simp only [highGlobalFlux_apply, r₁, r₀, hC k]; abel
  have hgM : (fun k ↦ highGlobalFlux f (uMid k) (h₁ k)) =
      fun k ↦ highGlobalFlux f (uMid k) (h₀ k) - C :=
    funext fun k ↦ by simp only [highGlobalFlux_apply, h₁, h₀, r₁, r₀, hC k]; abel
  have hg1 : ∀ j, (blendedFluxPairGen f vel lowL lowR αInt uNode uAvg bAvg r₁ h₁ θOEFlux j).1 =
      (blendedFluxPairGen f vel lowL lowR αInt uNode uAvg bAvg r₀ h₀ θOEFlux j).1 - C := fun j ↦ by
    simp only [blendedFluxPairGen, hh₁, hLowL, hgH, blendedFluxPP_shift_const]
  have hg2 : ∀ j, (blendedFluxPairGen f vel lowL lowR αInt uNode uAvg bAvg r₁ h₁ θOEFlux j).2 =
      (blendedFluxPairGen f vel lowL lowR αInt uNode uAvg bAvg r₀ h₀ θOEFlux j).2 - C := fun j ↦ by
    simp only [blendedFluxPairGen, hh₁, hLowR, hgH, blendedFluxPP_shift_const]
  have hp : ∀ j, blendedResPairGen f vel jPos jNeg lowResR lowResL dx αSubL αSubR uNode uAvg uMid
      bNode bAvg r₁ h₁ θOEResR θOEResL j =
      blendedResPairGen f vel jPos jNeg lowResR lowResL dx αSubL αSubR uNode uAvg uMid
      bNode bAvg r₀ h₀ θOEResR θOEResL j := fun j ↦ by
    simp only [blendedResPairGen, highResRight_apply, highResLeft_apply]
    rw [funext hgH, hgM, fdDerivLeftBiased_shift_const, fdDerivRightBiased_shift_const]
  exact ⟨fun j ↦ by simp only [cellAvgSemiDiscreteRHS_apply, hg1 j, hg2 j]; abel,
    fun j ↦ by simp only [cellAvgEulerStep_apply, hg1 j, hg2 j]; abel,
    fun j ↦ by simp only [nodeSemiDiscreteRHS_apply, hp j],
    fun j ↦ by simp only [nodeEulerStep_apply, hp j]⟩

/-- Anchor independence of the blended Saint–Venant PAMPA scheme. -/
theorem svScheme_anchor_invariant (g n dt dx : ℝ) (αInt αSubL αSubR : ℤ → ℝ)
    (uNode uAvg uMid : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ)
    (θOEFlux θOEResR θOEResL : ℤ → ℝ) (cellHalf cellFull : ℤ → Fin 2 → ℝ)
    (j₀ j₁ : ℤ) (R₀ R₁ : Fin 2 → ℝ) :
    let r₀ := cumulativeIntSum cellFull j₀ R₀; let h₀ := fun k ↦ r₀ k + cellHalf k
    let r₁ := cumulativeIntSum cellFull j₁ R₁; let h₁ := fun k ↦ r₁ k + cellHalf k
    let g₀ := svBlendedFluxPair g n dx αInt uNode uAvg bAvg r₀ h₀ θOEFlux
    let g₁ := svBlendedFluxPair g n dx αInt uNode uAvg bAvg r₁ h₁ θOEFlux
    let p₀ := svBlendedResPair g n dx αSubL αSubR uNode uAvg uMid bNode bAvg r₀ h₀ θOEResR θOEResL
    let p₁ := svBlendedResPair g n dx αSubL αSubR uNode uAvg uMid bNode bAvg r₁ h₁ θOEResR θOEResL
    (∀ j, cellAvgSemiDiscreteRHS dx (g₁ j).1 (g₁ j).2 =
      cellAvgSemiDiscreteRHS dx (g₀ j).1 (g₀ j).2) ∧
    (∀ j, cellAvgEulerStep dt dx (uAvg j) (g₁ j).1 (g₁ j).2 =
      cellAvgEulerStep dt dx (uAvg j) (g₀ j).1 (g₀ j).2) ∧
    (∀ j, nodeSemiDiscreteRHS (p₁ j).1 (p₁ j).2 = nodeSemiDiscreteRHS (p₀ j).1 (p₀ j).2) ∧
    (∀ j, nodeEulerStep dt (uNode j) (p₁ j).1 (p₁ j).2 =
      nodeEulerStep dt (uNode j) (p₀ j).1 (p₀ j).2) :=
  scheme_anchor_invariant_gen (svFlux g) svVelocity
    (fun k ↦ svSignMatrixPos g (uNode k)) (fun k ↦ svSignMatrixNeg g (uNode k))
    (svLowFluxLeft g n dx αInt uAvg bAvg) (svLowFluxRight g n dx αInt uAvg bAvg)
    (fun _ _ _ ↦ by simp only [svLowFluxLeft_apply]; abel)
    (fun _ _ _ ↦ by simp only [svLowFluxRight_apply]; abel)
    (svLowResRight g n dx αSubL uNode uAvg bNode bAvg)
    (svLowResLeft g n dx αSubR uNode uAvg bNode bAvg)
    dt dx αInt αSubL αSubR uNode uAvg uMid bNode bAvg θOEFlux θOEResR θOEResL
    cellHalf cellFull j₀ j₁ R₀ R₁

/-- Anchor independence of the blended rotating shallow water PAMPA scheme. -/
theorem rswScheme_anchor_invariant (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ) (αInt αSubL αSubR : ℤ → ℝ)
    (uNode uAvg uMid : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ)
    (θOEFlux θOEResR θOEResL : ℤ → ℝ) (cellHalf cellFull : ℤ → Fin 3 → ℝ)
    (j₀ j₁ : ℤ) (R₀ R₁ : Fin 3 → ℝ) :
    let r₀ := cumulativeIntSum cellFull j₀ R₀; let h₀ := fun k ↦ r₀ k + cellHalf k
    let r₁ := cumulativeIntSum cellFull j₁ R₁; let h₁ := fun k ↦ r₁ k + cellHalf k
    let g₀ := rswBlendedFluxPair g x₀ dx fCor αInt uNode uAvg bAvg r₀ h₀ θOEFlux
    let g₁ := rswBlendedFluxPair g x₀ dx fCor αInt uNode uAvg bAvg r₁ h₁ θOEFlux
    let p₀ := rswBlendedResPair g x₀ dx fCor αSubL αSubR uNode uAvg uMid bNode bAvg r₀ h₀
      θOEResR θOEResL
    let p₁ := rswBlendedResPair g x₀ dx fCor αSubL αSubR uNode uAvg uMid bNode bAvg r₁ h₁
      θOEResR θOEResL
    (∀ j, cellAvgSemiDiscreteRHS dx (g₁ j).1 (g₁ j).2 =
      cellAvgSemiDiscreteRHS dx (g₀ j).1 (g₀ j).2) ∧
    (∀ j, cellAvgEulerStep dt dx (uAvg j) (g₁ j).1 (g₁ j).2 =
      cellAvgEulerStep dt dx (uAvg j) (g₀ j).1 (g₀ j).2) ∧
    (∀ j, nodeSemiDiscreteRHS (p₁ j).1 (p₁ j).2 = nodeSemiDiscreteRHS (p₀ j).1 (p₀ j).2) ∧
    (∀ j, nodeEulerStep dt (uNode j) (p₁ j).1 (p₁ j).2 =
      nodeEulerStep dt (uNode j) (p₀ j).1 (p₀ j).2) :=
  scheme_anchor_invariant_gen (rswFlux g) rswVelocityU
    (fun k ↦ rswSignMatrixPos g (uNode k)) (fun k ↦ rswSignMatrixNeg g (uNode k))
    (rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg) (rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg)
    (fun _ _ _ ↦ by simp only [rswLowFluxLeft_apply]; abel)
    (fun _ _ _ ↦ by simp only [rswLowFluxRight_apply]; abel)
    (rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg)
    (rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg)
    dt dx αInt αSubL αSubR uNode uAvg uMid bNode bAvg θOEFlux θOEResR θOEResL
    cellHalf cellFull j₀ j₁ R₀ R₁

private lemma svInterface_eq {u₁ u₂ : ℤ → Fin 2 → ℝ} {b₁ b₂ : ℤ → ℝ} {k : ℤ}
    (huL : u₁ (k - 1) = u₂ (k - 1)) (huR : u₁ k = u₂ k)
    (hbL : b₁ (k - 1) = b₂ (k - 1)) (hbR : b₁ k = b₂ k) :
    svInterfaceStatePlus u₁ b₁ k = svInterfaceStatePlus u₂ b₂ k ∧
    svInterfaceStateMinus u₁ b₁ k = svInterfaceStateMinus u₂ b₂ k :=
  ⟨by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, svInterfaceStatePlus_zero,
      svInterfaceStatePlus_one, hInterfacePlus_apply, bInterfacePlus_apply, huR, hbL, hbR],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, svInterfaceStateMinus_zero,
      svInterfaceStateMinus_one, hInterfaceMinus_apply, bInterfaceMinus_apply, huL, hbL, hbR]⟩

private lemma rswInterface_eq {u₁ u₂ : ℤ → Fin 3 → ℝ} {b₁ b₂ : ℤ → ℝ} {k : ℤ}
    (huL : u₁ (k - 1) = u₂ (k - 1)) (huR : u₁ k = u₂ k)
    (hbL : b₁ (k - 1) = b₂ (k - 1)) (hbR : b₁ k = b₂ k) :
    rswInterfaceStatePlus u₁ b₁ k = rswInterfaceStatePlus u₂ b₂ k ∧
    rswInterfaceStateMinus u₁ b₁ k = rswInterfaceStateMinus u₂ b₂ k :=
  ⟨by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rswInterfaceStatePlus_zero, rswInterfaceStatePlus_one, rswInterfaceStatePlus_two,
      hInterfacePlus_apply, bInterfacePlus_apply, huR, hbL, hbR],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rswInterfaceStateMinus_zero, rswInterfaceStateMinus_one, rswInterfaceStateMinus_two,
      hInterfaceMinus_apply, bInterfaceMinus_apply, huL, hbL, hbR]⟩

private lemma cellAvg_compact_stencil_gen {m : ℕ} [NeZero m] (f : (Fin m → ℝ) → (Fin m → ℝ))
    (vel : (Fin m → ℝ) → ℝ)
    (lowL₁ lowL₂ lowR₁ lowR₂ : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (dt dx : ℝ) (αInt : ℤ → ℝ) (uNode₁ uNode₂ uAvg₁ uAvg₂ : ℤ → Fin m → ℝ) (bAvg₁ bAvg₂ : ℤ → ℝ)
    (θOEFlux : ℤ → ℝ) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → Fin m → ℝ)
    (j₀ : ℤ) (R₀ : Fin m → ℝ) (j : ℤ)
    (huAvg : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uAvg₁ k = uAvg₂ k)
    (hbAvg : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), bAvg₁ k = bAvg₂ k)
    (huNode : ∀ k ∈ ({j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (hHalf : cellHalf₁ j = cellHalf₂ j) (hFull : cellFull₁ j = cellFull₂ j)
    (hLowL : ∀ r₁ r₂ C, r₁ j = r₂ j + C → lowL₁ r₁ j = lowL₂ r₂ j - C)
    (hLowR : ∀ r₁ r₂ C, r₁ j = r₂ j + C → lowR₁ r₁ j = lowR₂ r₂ j - C) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    let g₁ := blendedFluxPairGen f vel lowL₁ lowR₁ αInt uNode₁ uAvg₁ bAvg₁ r₁ h₁ θOEFlux j
    let g₂ := blendedFluxPairGen f vel lowL₂ lowR₂ αInt uNode₂ uAvg₂ bAvg₂ r₂ h₂ θOEFlux j
    cellAvgSemiDiscreteRHS dx g₁.1 g₁.2 = cellAvgSemiDiscreteRHS dx g₂.1 g₂.2 ∧
    cellAvgEulerStep dt dx (uAvg₁ j) g₁.1 g₁.2 = cellAvgEulerStep dt dx (uAvg₂ j) g₂.1 g₂.2 := by
  intro r₁ h₁ r₂ h₂ g₁ g₂
  have huL := huAvg (j - 1) (by simp); have huC := huAvg j (by simp)
  have huR := huAvg (j + 1) (by simp); have hbL := hbAvg (j - 1) (by simp)
  have hbC := hbAvg j (by simp); have hbR := hbAvg (j + 1) (by simp)
  set C := r₁ j - r₂ j
  have hrJ : r₁ j = r₂ j + C := by simp [C]
  have hhJ : h₁ j = h₂ j + C := by simp only [h₁, h₂, hrJ, hHalf]; abel
  have hrR : r₁ (j + 1) = r₂ (j + 1) + C := by
    simp only [r₁, r₂, cumulativeIntSum_add_one] at hrJ ⊢; rw [hrJ, hFull]; abel
  have hlL := hLowL h₁ h₂ C hhJ; have hlR := hLowR h₁ h₂ C hhJ
  have hgL : highGlobalFlux f (uNode₁ j) (r₁ j) = highGlobalFlux f (uNode₂ j) (r₂ j) - C := by
    simp only [highGlobalFlux_apply, huNode j (by simp), hrJ]; abel
  have hgR : highGlobalFlux f (uNode₁ (j + 1)) (r₁ (j + 1)) =
      highGlobalFlux f (uNode₂ (j + 1)) (r₂ (j + 1)) - C := by
    simp only [highGlobalFlux_apply, huNode (j + 1) (by simp), hrR]; abel
  have hg1 : g₁.1 = g₂.1 - C := by
    simp only [g₁, g₂, blendedFluxPairGen, hInterfacePlus_apply, hInterfaceMinus_apply,
      bInterfacePlus_apply, bInterfaceMinus_apply, huL, huC, hbL, hbC, hlL, hgL,
      blendedFluxPP_shift_const]
  have hg2 : g₁.2 = g₂.2 - C := by
    simp only [g₁, g₂, blendedFluxPairGen, hInterfacePlus_apply, hInterfaceMinus_apply,
      bInterfacePlus_apply, bInterfaceMinus_apply, Int.add_sub_cancel, huC, huR, hbC, hbR,
      hlR, hgR, blendedFluxPP_shift_const]
  exact ⟨by simp only [cellAvgSemiDiscreteRHS_apply, hg1, hg2]; abel,
    by simp only [cellAvgEulerStep_apply, hg1, hg2, huC]; abel⟩

/-- Compact three-cell stencil of the blended cell-average update for Saint–Venant. -/
theorem svCellAvg_compact_stencil (g n dt dx : ℝ) (αInt : ℤ → ℝ)
    (uNode₁ uNode₂ uAvg₁ uAvg₂ : ℤ → Fin 2 → ℝ) (bAvg₁ bAvg₂ : ℤ → ℝ)
    (θOEFlux : ℤ → ℝ) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → Fin 2 → ℝ)
    (j₀ : ℤ) (R₀ : Fin 2 → ℝ) (j : ℤ)
    (huAvg : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uAvg₁ k = uAvg₂ k)
    (hbAvg : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), bAvg₁ k = bAvg₂ k)
    (huNode : ∀ k ∈ ({j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (hHalf : cellHalf₁ j = cellHalf₂ j) (hFull : cellFull₁ j = cellFull₂ j) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    let g₁ := svBlendedFluxPair g n dx αInt uNode₁ uAvg₁ bAvg₁ r₁ h₁ θOEFlux j
    let g₂ := svBlendedFluxPair g n dx αInt uNode₂ uAvg₂ bAvg₂ r₂ h₂ θOEFlux j
    cellAvgSemiDiscreteRHS dx g₁.1 g₁.2 = cellAvgSemiDiscreteRHS dx g₂.1 g₂.2 ∧
    cellAvgEulerStep dt dx (uAvg₁ j) g₁.1 g₁.2 = cellAvgEulerStep dt dx (uAvg₂ j) g₂.1 g₂.2 := by
  have huL := huAvg (j - 1) (by simp); have huC := huAvg j (by simp)
  have huR := huAvg (j + 1) (by simp); have hbL := hbAvg (j - 1) (by simp)
  have hbC := hbAvg j (by simp); have hbR := hbAvg (j + 1) (by simp)
  obtain ⟨hIPL, hIML⟩ := svInterface_eq huL huC hbL hbC
  obtain ⟨hIPR, hIMR⟩ := svInterface_eq (by simpa using huC) huR (by simpa using hbC) hbR
  exact cellAvg_compact_stencil_gen (svFlux g) svVelocity
    (svLowFluxLeft g n dx αInt uAvg₁ bAvg₁) (svLowFluxLeft g n dx αInt uAvg₂ bAvg₂)
    (svLowFluxRight g n dx αInt uAvg₁ bAvg₁) (svLowFluxRight g n dx αInt uAvg₂ bAvg₂)
    dt dx αInt uNode₁ uNode₂ uAvg₁ uAvg₂ bAvg₁ bAvg₂ θOEFlux
    cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ j₀ R₀ j huAvg hbAvg huNode hHalf hFull
    (fun _ _ _ hh ↦ by
      simp only [svLowFluxLeft_apply, hIPL, hIML, bInterfacePlus_apply, huC, hbL, hbC, hh]; abel)
    (fun _ _ _ hh ↦ by
      simp only [svLowFluxRight_apply, hIPR, hIMR, bInterfaceMinus_apply, Int.add_sub_cancel,
        huC, hbC, hbR, hh]; abel)

/-- Compact three-cell stencil of the blended cell-average update for rotating shallow water. -/
theorem rswCellAvg_compact_stencil (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uNode₁ uNode₂ uAvg₁ uAvg₂ : ℤ → Fin 3 → ℝ) (bAvg₁ bAvg₂ : ℤ → ℝ)
    (θOEFlux : ℤ → ℝ) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → Fin 3 → ℝ)
    (j₀ : ℤ) (R₀ : Fin 3 → ℝ) (j : ℤ)
    (huAvg : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uAvg₁ k = uAvg₂ k)
    (hbAvg : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), bAvg₁ k = bAvg₂ k)
    (huNode : ∀ k ∈ ({j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (hHalf : cellHalf₁ j = cellHalf₂ j) (hFull : cellFull₁ j = cellFull₂ j) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    let g₁ := rswBlendedFluxPair g x₀ dx fCor αInt uNode₁ uAvg₁ bAvg₁ r₁ h₁ θOEFlux j
    let g₂ := rswBlendedFluxPair g x₀ dx fCor αInt uNode₂ uAvg₂ bAvg₂ r₂ h₂ θOEFlux j
    cellAvgSemiDiscreteRHS dx g₁.1 g₁.2 = cellAvgSemiDiscreteRHS dx g₂.1 g₂.2 ∧
    cellAvgEulerStep dt dx (uAvg₁ j) g₁.1 g₁.2 = cellAvgEulerStep dt dx (uAvg₂ j) g₂.1 g₂.2 := by
  have huL := huAvg (j - 1) (by simp); have huC := huAvg j (by simp)
  have huR := huAvg (j + 1) (by simp); have hbL := hbAvg (j - 1) (by simp)
  have hbC := hbAvg j (by simp); have hbR := hbAvg (j + 1) (by simp)
  obtain ⟨hIPL, hIML⟩ := rswInterface_eq huL huC hbL hbC
  obtain ⟨hIPR, hIMR⟩ := rswInterface_eq (by simpa using huC) huR (by simpa using hbC) hbR
  exact cellAvg_compact_stencil_gen (rswFlux g) rswVelocityU
    (rswLowFluxLeft g x₀ dx fCor αInt uAvg₁ bAvg₁)
    (rswLowFluxLeft g x₀ dx fCor αInt uAvg₂ bAvg₂)
    (rswLowFluxRight g x₀ dx fCor αInt uAvg₁ bAvg₁)
    (rswLowFluxRight g x₀ dx fCor αInt uAvg₂ bAvg₂)
    dt dx αInt uNode₁ uNode₂ uAvg₁ uAvg₂ bAvg₁ bAvg₂ θOEFlux
    cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ j₀ R₀ j huAvg hbAvg huNode hHalf hFull
    (fun _ _ _ hh ↦ by
      simp only [rswLowFluxLeft_apply, hIPL, hIML, bInterfacePlus_apply, huC, hbL, hbC, hh]; abel)
    (fun _ _ _ hh ↦ by
      simp only [rswLowFluxRight_apply, hIPR, hIMR, bInterfaceMinus_apply, Int.add_sub_cancel,
        huC, hbC, hbR, hh]; abel)

private lemma fdDeriv_compact_local {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E)
    (dx : ℝ) (uNode₁ uNode₂ uMid₁ uMid₂ : ℤ → E) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → E)
    (j₀ : ℤ) (R₀ : E) (j : ℤ)
    (huNode : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (huMid : ∀ k ∈ ({j - 1, j} : Finset ℤ), uMid₁ k = uMid₂ k)
    (hHalf : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellHalf₁ k = cellHalf₂ k)
    (hFull : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellFull₁ k = cellFull₂ k) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    fdDerivLeftBiased dx (fun k ↦ highGlobalFlux f (uNode₁ k) (r₁ k))
        (fun k ↦ highGlobalFlux f (uMid₁ k) (h₁ k)) j =
      fdDerivLeftBiased dx (fun k ↦ highGlobalFlux f (uNode₂ k) (r₂ k))
        (fun k ↦ highGlobalFlux f (uMid₂ k) (h₂ k)) j ∧
    fdDerivRightBiased dx (fun k ↦ highGlobalFlux f (uNode₁ k) (r₁ k))
        (fun k ↦ highGlobalFlux f (uMid₁ k) (h₁ k)) j =
      fdDerivRightBiased dx (fun k ↦ highGlobalFlux f (uNode₂ k) (r₂ k))
        (fun k ↦ highGlobalFlux f (uMid₂ k) (h₂ k)) j := by
  intro r₁ h₁ r₂ h₂
  have huNL := huNode (j - 1) (by simp); have huNC := huNode j (by simp)
  have huNR := huNode (j + 1) (by simp); have huML := huMid (j - 1) (by simp)
  have huMC := huMid j (by simp); have hHL := hHalf (j - 1) (by simp)
  have hHC := hHalf j (by simp); have hFL := hFull (j - 1) (by simp)
  have hFC := hFull j (by simp)
  set C := r₁ (j - 1) - r₂ (j - 1)
  have hrNL : r₁ (j - 1) = r₂ (j - 1) + C := by simp [C]
  have hrNC : r₁ j = r₂ j + C := by
    have h1 := cumulativeIntSum_add_one cellFull₁ j₀ R₀ (j - 1)
    have h2 := cumulativeIntSum_add_one cellFull₂ j₀ R₀ (j - 1)
    simp only [sub_add_cancel] at h1 h2
    change r₁ j = r₁ (j - 1) + cellFull₁ (j - 1) at h1
    change r₂ j = r₂ (j - 1) + cellFull₂ (j - 1) at h2
    rw [h1, h2, hrNL, hFL]; abel
  have hrNR : r₁ (j + 1) = r₂ (j + 1) + C := by
    simp only [r₁, r₂, cumulativeIntSum_add_one] at hrNC ⊢; rw [hrNC, hFC]; abel
  have hhHL : h₁ (j - 1) = h₂ (j - 1) + C := by simp only [h₁, h₂, hrNL, hHL]; abel
  have hhHC : h₁ j = h₂ j + C := by simp only [h₁, h₂, hrNC, hHC]; abel
  exact ⟨by simp only [fdDerivLeftBiased_apply, highGlobalFlux_apply, huNL, huNC, huML,
      hrNL, hrNC, hhHL]; module,
    by simp only [fdDerivRightBiased_apply, highGlobalFlux_apply, huNC, huNR, huMC,
      hrNC, hrNR, hhHC]; module⟩

private lemma svSubcell_eq {uN₁ uN₂ uA₁ uA₂ : ℤ → Fin 2 → ℝ} {bN₁ bN₂ bA₁ bA₂ : ℤ → ℝ} {j : ℤ}
    (huNC : uN₁ j = uN₂ j) (huAL : uA₁ (j - 1) = uA₂ (j - 1)) (huAC : uA₁ j = uA₂ j)
    (hbN : bN₁ j = bN₂ j) (hbAL : bA₁ (j - 1) = bA₂ (j - 1)) (hbAC : bA₁ j = bA₂ j) :
    svSubcellLeftPlus uN₁ bN₁ bA₁ j = svSubcellLeftPlus uN₂ bN₂ bA₂ j ∧
    svSubcellLeftMinus uA₁ bN₁ bA₁ j = svSubcellLeftMinus uA₂ bN₂ bA₂ j ∧
    svSubcellRightPlus uA₁ bN₁ bA₁ j = svSubcellRightPlus uA₂ bN₂ bA₂ j ∧
    svSubcellRightMinus uN₁ bN₁ bA₁ j = svSubcellRightMinus uN₂ bN₂ bA₂ j :=
  ⟨by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, svSubcellLeftPlus_zero,
      svSubcellLeftPlus_one, hSubcellLeftPlus_apply, bSubcellLeftPlus_apply, huNC, hbN, hbAL],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, svSubcellLeftMinus_zero,
      svSubcellLeftMinus_one, hSubcellLeftMinus_apply, bSubcellLeftMinus_apply, huAL, hbN, hbAL],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, svSubcellRightPlus_zero,
      svSubcellRightPlus_one, hSubcellRightPlus_apply, bSubcellRightPlus_apply, huAC, hbN, hbAC],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, svSubcellRightMinus_zero,
      svSubcellRightMinus_one, hSubcellRightMinus_apply, bSubcellRightMinus_apply,
      huNC, hbN, hbAC]⟩

private lemma rswSubcell_eq {uN₁ uN₂ uA₁ uA₂ : ℤ → Fin 3 → ℝ} {bN₁ bN₂ bA₁ bA₂ : ℤ → ℝ} {j : ℤ}
    (huNC : uN₁ j = uN₂ j) (huAL : uA₁ (j - 1) = uA₂ (j - 1)) (huAC : uA₁ j = uA₂ j)
    (hbN : bN₁ j = bN₂ j) (hbAL : bA₁ (j - 1) = bA₂ (j - 1)) (hbAC : bA₁ j = bA₂ j) :
    rswSubcellLeftPlus uN₁ bN₁ bA₁ j = rswSubcellLeftPlus uN₂ bN₂ bA₂ j ∧
    rswSubcellLeftMinus uA₁ bN₁ bA₁ j = rswSubcellLeftMinus uA₂ bN₂ bA₂ j ∧
    rswSubcellRightPlus uA₁ bN₁ bA₁ j = rswSubcellRightPlus uA₂ bN₂ bA₂ j ∧
    rswSubcellRightMinus uN₁ bN₁ bA₁ j = rswSubcellRightMinus uN₂ bN₂ bA₂ j :=
  ⟨by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rswSubcellLeftPlus_zero, rswSubcellLeftPlus_one, rswSubcellLeftPlus_two,
      hSubcellLeftPlus_apply, bSubcellLeftPlus_apply, huNC, hbN, hbAL],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rswSubcellLeftMinus_zero, rswSubcellLeftMinus_one, rswSubcellLeftMinus_two,
      hSubcellLeftMinus_apply, bSubcellLeftMinus_apply, huAL, hbN, hbAL],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rswSubcellRightPlus_zero, rswSubcellRightPlus_one, rswSubcellRightPlus_two,
      hSubcellRightPlus_apply, bSubcellRightPlus_apply, huAC, hbN, hbAC],
   by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rswSubcellRightMinus_zero, rswSubcellRightMinus_one, rswSubcellRightMinus_two,
      hSubcellRightMinus_apply, bSubcellRightMinus_apply, huNC, hbN, hbAC]⟩

private lemma node_compact_stencil_gen {m : ℕ} [NeZero m] (f : (Fin m → ℝ) → (Fin m → ℝ))
    (vel : (Fin m → ℝ) → ℝ) (jPos₁ jPos₂ jNeg₁ jNeg₂ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lowResR₁ lowResR₂ lowResL₁ lowResL₂ : ℤ → Fin m → ℝ) (dt dx : ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode₁ uNode₂ uAvg₁ uAvg₂ uMid₁ uMid₂ : ℤ → Fin m → ℝ) (bNode₁ bNode₂ bAvg₁ bAvg₂ : ℤ → ℝ)
    (θOEResR θOEResL : ℤ → ℝ) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → Fin m → ℝ)
    (j₀ : ℤ) (R₀ : Fin m → ℝ) (j : ℤ)
    (huAvg : ∀ k ∈ ({j - 1, j} : Finset ℤ), uAvg₁ k = uAvg₂ k)
    (hbAvg : ∀ k ∈ ({j - 1, j} : Finset ℤ), bAvg₁ k = bAvg₂ k)
    (huNode : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (huMid : ∀ k ∈ ({j - 1, j} : Finset ℤ), uMid₁ k = uMid₂ k)
    (hbNode : bNode₁ j = bNode₂ j)
    (hHalf : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellHalf₁ k = cellHalf₂ k)
    (hFull : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellFull₁ k = cellFull₂ k)
    (hjPos : jPos₁ j = jPos₂ j) (hjNeg : jNeg₁ j = jNeg₂ j)
    (hLowResR : lowResR₁ j = lowResR₂ j) (hLowResL : lowResL₁ j = lowResL₂ j) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    let p₁ := blendedResPairGen f vel jPos₁ jNeg₁ lowResR₁ lowResL₁ dx αSubL αSubR
      uNode₁ uAvg₁ uMid₁ bNode₁ bAvg₁ r₁ h₁ θOEResR θOEResL j
    let p₂ := blendedResPairGen f vel jPos₂ jNeg₂ lowResR₂ lowResL₂ dx αSubL αSubR
      uNode₂ uAvg₂ uMid₂ bNode₂ bAvg₂ r₂ h₂ θOEResR θOEResL j
    nodeSemiDiscreteRHS p₁.1 p₁.2 = nodeSemiDiscreteRHS p₂.1 p₂.2 ∧
    nodeEulerStep dt (uNode₁ j) p₁.1 p₁.2 = nodeEulerStep dt (uNode₂ j) p₂.1 p₂.2 := by
  intro r₁ h₁ r₂ h₂ p₁ p₂
  have huAL := huAvg (j - 1) (by simp); have huAC := huAvg j (by simp)
  have hbAL := hbAvg (j - 1) (by simp); have hbAC := hbAvg j (by simp)
  have huNC := huNode j (by simp)
  obtain ⟨hfdL, hfdR⟩ := fdDeriv_compact_local f dx uNode₁ uNode₂ uMid₁ uMid₂
    cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ j₀ R₀ j huNode huMid hHalf hFull
  have hp : p₁ = p₂ := by
    simp only [p₁, p₂, blendedResPairGen, hSubcellLeftMinus_apply, bSubcellLeftMinus_apply,
      hSubcellRightPlus_apply, bSubcellRightPlus_apply, highResRight_apply, highResLeft_apply,
      huAL, huAC, hbAL, hbAC, hbNode, hjPos, hjNeg, hLowResR, hLowResL]
    dsimp only [r₁, h₁, r₂, h₂]; rw [hfdL, hfdR]
  exact ⟨by simp only [nodeSemiDiscreteRHS_apply, hp], by simp only [nodeEulerStep_apply, hp, huNC]⟩

/-- Compact two-cell stencil of the blended point-value update for Saint–Venant. -/
theorem svNode_compact_stencil (g n dt dx : ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode₁ uNode₂ uAvg₁ uAvg₂ uMid₁ uMid₂ : ℤ → Fin 2 → ℝ) (bNode₁ bNode₂ bAvg₁ bAvg₂ : ℤ → ℝ)
    (θOEResR θOEResL : ℤ → ℝ) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → Fin 2 → ℝ)
    (j₀ : ℤ) (R₀ : Fin 2 → ℝ) (j : ℤ)
    (huAvg : ∀ k ∈ ({j - 1, j} : Finset ℤ), uAvg₁ k = uAvg₂ k)
    (hbAvg : ∀ k ∈ ({j - 1, j} : Finset ℤ), bAvg₁ k = bAvg₂ k)
    (huNode : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (huMid : ∀ k ∈ ({j - 1, j} : Finset ℤ), uMid₁ k = uMid₂ k)
    (hbNode : bNode₁ j = bNode₂ j)
    (hHalf : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellHalf₁ k = cellHalf₂ k)
    (hFull : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellFull₁ k = cellFull₂ k) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    let p₁ := svBlendedResPair g n dx αSubL αSubR uNode₁ uAvg₁ uMid₁ bNode₁ bAvg₁ r₁ h₁
      θOEResR θOEResL j
    let p₂ := svBlendedResPair g n dx αSubL αSubR uNode₂ uAvg₂ uMid₂ bNode₂ bAvg₂ r₂ h₂
      θOEResR θOEResL j
    nodeSemiDiscreteRHS p₁.1 p₁.2 = nodeSemiDiscreteRHS p₂.1 p₂.2 ∧
    nodeEulerStep dt (uNode₁ j) p₁.1 p₁.2 = nodeEulerStep dt (uNode₂ j) p₂.1 p₂.2 := by
  have huAL := huAvg (j - 1) (by simp); have huAC := huAvg j (by simp)
  have hbAL := hbAvg (j - 1) (by simp); have hbAC := hbAvg j (by simp)
  have huNC := huNode j (by simp)
  obtain ⟨hLP, hLM, hRP, hRM⟩ := svSubcell_eq huNC huAL huAC hbNode hbAL hbAC
  exact node_compact_stencil_gen (svFlux g) svVelocity
    (fun k ↦ svSignMatrixPos g (uNode₁ k)) (fun k ↦ svSignMatrixPos g (uNode₂ k))
    (fun k ↦ svSignMatrixNeg g (uNode₁ k)) (fun k ↦ svSignMatrixNeg g (uNode₂ k))
    (svLowResRight g n dx αSubL uNode₁ uAvg₁ bNode₁ bAvg₁)
    (svLowResRight g n dx αSubL uNode₂ uAvg₂ bNode₂ bAvg₂)
    (svLowResLeft g n dx αSubR uNode₁ uAvg₁ bNode₁ bAvg₁)
    (svLowResLeft g n dx αSubR uNode₂ uAvg₂ bNode₂ bAvg₂)
    dt dx αSubL αSubR uNode₁ uNode₂ uAvg₁ uAvg₂ uMid₁ uMid₂ bNode₁ bNode₂ bAvg₁ bAvg₂
    θOEResR θOEResL cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ j₀ R₀ j
    huAvg hbAvg huNode huMid hbNode hHalf hFull (by rw [huNC]) (by rw [huNC])
    (by simp only [svLowResRight_apply, hLP, hLM, bSubcellLeftPlus_apply, huNC, hbNode, hbAL])
    (by simp only [svLowResLeft_apply, hRP, hRM, bSubcellRightMinus_apply, huNC, hbNode, hbAC])

/-- Compact two-cell stencil of the blended point-value update for rotating shallow water. -/
theorem rswNode_compact_stencil (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode₁ uNode₂ uAvg₁ uAvg₂ uMid₁ uMid₂ : ℤ → Fin 3 → ℝ) (bNode₁ bNode₂ bAvg₁ bAvg₂ : ℤ → ℝ)
    (θOEResR θOEResL : ℤ → ℝ) (cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ : ℤ → Fin 3 → ℝ)
    (j₀ : ℤ) (R₀ : Fin 3 → ℝ) (j : ℤ)
    (huAvg : ∀ k ∈ ({j - 1, j} : Finset ℤ), uAvg₁ k = uAvg₂ k)
    (hbAvg : ∀ k ∈ ({j - 1, j} : Finset ℤ), bAvg₁ k = bAvg₂ k)
    (huNode : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), uNode₁ k = uNode₂ k)
    (huMid : ∀ k ∈ ({j - 1, j} : Finset ℤ), uMid₁ k = uMid₂ k)
    (hbNode : bNode₁ j = bNode₂ j)
    (hHalf : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellHalf₁ k = cellHalf₂ k)
    (hFull : ∀ k ∈ ({j - 1, j} : Finset ℤ), cellFull₁ k = cellFull₂ k) :
    let r₁ := cumulativeIntSum cellFull₁ j₀ R₀; let h₁ := fun k ↦ r₁ k + cellHalf₁ k
    let r₂ := cumulativeIntSum cellFull₂ j₀ R₀; let h₂ := fun k ↦ r₂ k + cellHalf₂ k
    let p₁ := rswBlendedResPair g x₀ dx fCor αSubL αSubR uNode₁ uAvg₁ uMid₁ bNode₁ bAvg₁ r₁ h₁
      θOEResR θOEResL j
    let p₂ := rswBlendedResPair g x₀ dx fCor αSubL αSubR uNode₂ uAvg₂ uMid₂ bNode₂ bAvg₂ r₂ h₂
      θOEResR θOEResL j
    nodeSemiDiscreteRHS p₁.1 p₁.2 = nodeSemiDiscreteRHS p₂.1 p₂.2 ∧
    nodeEulerStep dt (uNode₁ j) p₁.1 p₁.2 = nodeEulerStep dt (uNode₂ j) p₂.1 p₂.2 := by
  have huAL := huAvg (j - 1) (by simp); have huAC := huAvg j (by simp)
  have hbAL := hbAvg (j - 1) (by simp); have hbAC := hbAvg j (by simp)
  have huNC := huNode j (by simp)
  obtain ⟨hLP, hLM, hRP, hRM⟩ := rswSubcell_eq huNC huAL huAC hbNode hbAL hbAC
  exact node_compact_stencil_gen (rswFlux g) rswVelocityU
    (fun k ↦ rswSignMatrixPos g (uNode₁ k)) (fun k ↦ rswSignMatrixPos g (uNode₂ k))
    (fun k ↦ rswSignMatrixNeg g (uNode₁ k)) (fun k ↦ rswSignMatrixNeg g (uNode₂ k))
    (rswLowResRight g x₀ dx fCor αSubL uNode₁ uAvg₁ bNode₁ bAvg₁)
    (rswLowResRight g x₀ dx fCor αSubL uNode₂ uAvg₂ bNode₂ bAvg₂)
    (rswLowResLeft g x₀ dx fCor αSubR uNode₁ uAvg₁ bNode₁ bAvg₁)
    (rswLowResLeft g x₀ dx fCor αSubR uNode₂ uAvg₂ bNode₂ bAvg₂)
    dt dx αSubL αSubR uNode₁ uNode₂ uAvg₁ uAvg₂ uMid₁ uMid₂ bNode₁ bNode₂ bAvg₁ bAvg₂
    θOEResR θOEResL cellHalf₁ cellHalf₂ cellFull₁ cellFull₂ j₀ R₀ j
    huAvg hbAvg huNode huMid hbNode hHalf hFull (by rw [huNC]) (by rw [huNC])
    (by simp only [rswLowResRight_apply, hLP, hLM, bSubcellLeftPlus_apply, huNC, hbNode, hbAL])
    (by simp only [rswLowResLeft_apply, hRP, hRM, bSubcellRightMinus_apply, huNC, hbNode, hbAC])

/-! ### 4. Near-Dry Desingularized Velocity Filter -/

/-- Factored form $f_{\mathrm{filt}}(h) = (1 - h/h_0)^2 (1 + 2(h/h_0))$. -/
theorem filterPoly_factor (h₀ h : ℝ) : filterPoly h₀ h = (1 - h / h₀) ^ 2 * (1 + 2 * (h / h₀)) := by
  rw [filterPoly_apply]; ring

/-- At zero depth $h = 0$, the cubic filter satisfies $f_{\mathrm{filt}}(0) = 1$. -/
theorem filterPoly_zero (h₀ : ℝ) : filterPoly h₀ 0 = 1 := by rw [filterPoly_apply]; ring

/-- At threshold depth $h = h_0 \ne 0$, the cubic filter vanishes: $f_{\mathrm{filt}}(h_0) = 0$. -/
theorem filterPoly_self (h₀ : ℝ) (hh₀ : h₀ ≠ 0) : filterPoly h₀ h₀ = 0 := by
  rw [filterPoly_apply, div_self hh₀]; ring

/-- Non-negativity $f_{\mathrm{filt}}(h) \ge 0$ for all $h \in [0, h_0]$ when $h_0 > 0$. -/
theorem filterPoly_nonneg {h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : h ∈ Set.Icc (0 : ℝ) h₀) :
    0 ≤ filterPoly h₀ h := by
  rw [filterPoly_factor]; exact mul_nonneg (sq_nonneg _) (by linarith [div_nonneg hh.1 hh₀.le])

/-- Strict positivity $h^2 + f_{\mathrm{filt}}(h)\,\varepsilon > 0$ for all $h \in [0, h_0]$. -/
theorem denom_pos_of_filterPoly {h₀ ε h : ℝ} (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hh : h ∈ Set.Icc (0 : ℝ) h₀) : 0 < h ^ 2 + filterPoly h₀ h * ε := by
  by_cases h0 : h = 0
  · subst h0; simp [hε]
  · linarith [sq_pos_of_ne_zero h0, mul_nonneg (filterPoly_nonneg hh₀ hh) hε.le]

/-- Continuity of the desingularized velocity $h \mapsto u_{\mathrm{filt}}(h, hu)$ at $h = h_0$. -/
theorem continuousAt_filteredVelocity {hDry h₀ ε hu : ℝ} (hdry : hDry < h₀) (hh₀ : 0 < h₀) :
    ContinuousAt (fun h ↦ filteredVelocity hDry h₀ ε h hu) h₀ := by
  have hh₀0 : h₀ ≠ 0 := hh₀.ne'
  have hval : filteredVelocity hDry h₀ ε h₀ hu = hu / h₀ := by
    simp [filteredVelocity_apply, not_le.mpr hdry]
  let g₁ : ℝ → ℝ := fun h ↦ hu * h / (h ^ 2 + filterPoly h₀ h * ε)
  let g₂ : ℝ → ℝ := fun h ↦ hu / h
  have hg₁_val : g₁ h₀ = hu / h₀ := by
    simp only [g₁, filterPoly_self h₀ hh₀0, zero_mul, add_zero]; field_simp
  have hg₁ : ContinuousAt g₁ h₀ := by
    have hpoly : ContinuousAt (fun h ↦ filterPoly h₀ h) h₀ := by
      simp only [filterPoly_def]; fun_prop
    have hden : h₀ ^ 2 + filterPoly h₀ h₀ * ε ≠ 0 := by rw [filterPoly_self h₀ hh₀0]; simp [hh₀0]
    exact (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_id.pow 2).add (hpoly.mul continuousAt_const)) hden
  have hg₂ : ContinuousAt g₂ h₀ := continuousAt_const.div continuousAt_id hh₀0
  have hleft : ContinuousWithinAt (fun h ↦ filteredVelocity hDry h₀ ε h hu) (Set.Iic h₀) h₀ := by
    refine (hg₁.continuousWithinAt).congr_of_eventuallyEq ?_ (hval.trans hg₁_val.symm)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hdry), self_mem_nhdsWithin] with h hgt hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · simp [filteredVelocity_apply, not_le.mpr hgt, hlt, g₁]
    · exact hval.trans hg₁_val.symm
  have hright : ContinuousWithinAt (fun h ↦ filteredVelocity hDry h₀ ε h hu) (Set.Ici h₀) h₀ := by
    refine (hg₂.continuousWithinAt).congr_of_eventuallyEq ?_ hval
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hdry), self_mem_nhdsWithin] with h hgt hge
    simp [filteredVelocity_apply, not_le.mpr hgt, not_lt.mpr hge, g₂]
  simpa only [Set.Iic_union_Ici, continuousWithinAt_univ] using hleft.union hright

end Papers.arxiv_2510_26862
