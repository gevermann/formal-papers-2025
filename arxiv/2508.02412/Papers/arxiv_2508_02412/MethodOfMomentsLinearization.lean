module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.MethodOfMomentsJointLimit

/-!
# Sample Method-of-Moments Linearization

This module formalizes Section 8.1 of Una Radojičić,
Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using skewness*,
`arXiv:2508.02412v1`:

* `momThirdMomentJacobian`, `momSampleLinearizationMatrix`: Jacobian matrices linearizing
  `ĥ` and `θ̂_M` in terms of `(vec(Ĉ₂ - C₂), ĉ₃ - c₃)`.
* `tendsto_prob_momPopMatrix_sample_posDef`: asymptotic positive definiteness of
  `Ĉ₂ - β^{1/3} γ^{-2/3} ‖ĉ₃‖^{-4/3} ĉ₃ ĉ₃ᵀ`.
* `methodOfMoments_sample_linearization`: main stochastic linearization.

## Source correspondence

Formalizes `main.tex` (`arXiv:2508.02412v1`), Section 8.1
(`lines 839–875`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace

private theorem isLittleOInProb_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {ι : Type*} [Fintype ι] {f : ι → (n : ℕ) → Ω n → ℝ}
    (hf : ∀ j : ι, IsLittleOInProb P (f j)) :
    IsLittleOInProb P (fun n ω ↦ ∑ j : ι, f j n ω) := by
  classical
  suffices hs : ∀ s : Finset ι, IsLittleOInProb P (fun n ω ↦ ∑ j ∈ s, f j n ω) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa using (IsLittleOInProb.zero : IsLittleOInProb P (fun (_ : ℕ) (_ : _) ↦ (0 : ℝ)))
  | insert j s' hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih


/-! ### 3. Sample Method-of-Moments Linearization -/

section MethodOfMomentsSample

/-- Jacobian matrix
$\mathbf{A} := \beta^{-1/3}\gamma^{-1/3}\|\mathbf{c}_3\|^{-2/3}
  (\mathbf{I}_p - \frac{2}{3}\|\mathbf{h}\|^{-2}\mathbf{h}\mathbf{h}^\top)$
of the third-moment separation estimator $\hat{\mathbf{h}} =
\beta^{-1/3}\gamma^{-1/3}\|\hat{\mathbf{c}}_3\|^{-2/3}\hat{\mathbf{c}}_3$ at $\mathbf{c}_3$. -/
noncomputable def momThirdMomentJacobian {p : ℕ} (β γ : ℝ) (h c₃ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) •
    ((1 : Matrix (Fin p) (Fin p) ℝ) -
      ((2 : ℝ) / 3 * (‖h‖ ^ 2)⁻¹) • Matrix.vecMulVec h.ofLp h.ofLp)

theorem momThirdMomentJacobian_def {p : ℕ} (β γ : ℝ) (h c₃ : EuclideanSpace ℝ (Fin p)) :
    momThirdMomentJacobian β γ h c₃ =
      (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) -
          ((2 : ℝ) / 3 * (‖h‖ ^ 2)⁻¹) • Matrix.vecMulVec h.ofLp h.ofLp) := by
  unfold momThirdMomentJacobian; rfl

private theorem momThirdMomentScalar_eq_inv {p : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0) :
    let c₃ := (β * γ * ‖h‖ ^ 2) • h
    β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3) =
      (β * γ * ‖h‖ ^ 2)⁻¹ := by
  dsimp only
  set c₃ := (β * γ * ‖h‖ ^ 2) • h
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hc_pos : 0 < β * γ * ‖h‖ ^ 2 := by positivity
  have hnc₃ : ‖c₃‖ = β * γ * ‖h‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; ring
  rw [hnc₃, Real.mul_rpow (mul_nonneg hβ.le hγ.le) (pow_nonneg hh_pos.le 3),
    Real.mul_rpow hβ.le hγ.le, ← Real.rpow_natCast ‖h‖ 3, ← Real.rpow_mul hh_pos.le]
  have h1 : β ^ (-(1 : ℝ) / 3) * β ^ (-(2 : ℝ) / 3) = β⁻¹ := by
    rw [← Real.rpow_add hβ, ← Real.rpow_neg_one]; norm_num
  have h2 : γ ^ (-(1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) = γ⁻¹ := by
    rw [← Real.rpow_add hγ, ← Real.rpow_neg_one]; norm_num
  have h3 : ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)) = (‖h‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_neg hh_pos.le]; norm_num
  calc β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) *
        (β ^ (-(2 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)))
      = (β ^ (-(1 : ℝ) / 3) * β ^ (-(2 : ℝ) / 3)) *
          (γ ^ (-(1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3)) *
          ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)) := by ring
    _ = β⁻¹ * γ⁻¹ * (‖h‖ ^ 2)⁻¹ := by rw [h1, h2, h3]
    _ = (β * γ * ‖h‖ ^ 2)⁻¹ := by ring

private theorem momThirdMomentJacobian_eq_rpow_proj {p : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0) :
    let c₃ := (β * γ * ‖h‖ ^ 2) • h
    momThirdMomentJacobian β γ h c₃ =
      (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) -
          ((2 : ℝ) / 3) • (‖c₃‖ ^ 2)⁻¹ • Matrix.vecMulVec c₃.ofLp c₃.ofLp) := by
  dsimp only
  set c₃ := (β * γ * ‖h‖ ^ 2) • h
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hc_pos : 0 < β * γ * ‖h‖ ^ 2 := by positivity
  have hnc₃ : ‖c₃‖ = β * γ * ‖h‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; ring
  have hvec : Matrix.vecMulVec c₃.ofLp c₃.ofLp =
      (β * γ * ‖h‖ ^ 2) ^ 2 • Matrix.vecMulVec h.ofLp h.ofLp := by
    ext i j; simp [c₃, Matrix.vecMulVec_apply, smul_eq_mul]; ring
  have hproj : ((2 : ℝ) / 3) • (‖c₃‖ ^ 2)⁻¹ • Matrix.vecMulVec c₃.ofLp c₃.ofLp =
      ((2 : ℝ) / 3 * (‖h‖ ^ 2)⁻¹) • Matrix.vecMulVec h.ofLp h.ofLp := by
    rw [hvec, hnc₃, smul_smul, smul_smul]; congr 1
    field_simp [hβ.ne', hγ.ne', hh_pos.ne']
  rw [momThirdMomentJacobian_def, hproj]

/-- Joint Jacobian matrix
$\mathbf{J}_{\mathrm{M}} =
  \begin{pmatrix}
    -(\boldsymbol{\theta}^\top \otimes \boldsymbol{\Sigma}^{-1}) &
    \{(1 + \beta\tau)\boldsymbol{\Sigma}^{-1} + \beta\boldsymbol{\theta}\boldsymbol{\theta}^\top\}
      \mathbf{A}
  \end{pmatrix}$
linearizing $\hat{\boldsymbol{\theta}}_{\mathrm{M}}$ in terms of
$(\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2), \hat{\mathbf{c}}_3 - \mathbf{c}_3)$
(Lemma `\label{lem:method_of_moments_sample}`). -/
noncomputable def momSampleLinearizationMatrix {p : ℕ} (β γ : ℝ)
    (h : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) ((Fin p × Fin p) ⊕ Fin p) ℝ :=
  let θ := discriminantDir h S
  let τ := mahalanobisTau h S
  let c₃ := (β * γ * ‖h‖ ^ 2) • h
  let A := momThirdMomentJacobian β γ h c₃
  let R := ((1 + β * τ) • S⁻¹ + β • Matrix.vecMulVec θ.ofLp θ.ofLp) * A
  Matrix.of fun i a ↦
    match a with
    | Sum.inl kl => -(θ.ofLp kl.1 * S⁻¹ i kl.2)
    | Sum.inr j => R i j

theorem momSampleLinearizationMatrix_def {p : ℕ} (β γ : ℝ)
    (h : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    momSampleLinearizationMatrix β γ h S =
      let θ := discriminantDir h S
      let τ := mahalanobisTau h S
      let c₃ := (β * γ * ‖h‖ ^ 2) • h
      let A := momThirdMomentJacobian β γ h c₃
      let R := ((1 + β * τ) • S⁻¹ + β • Matrix.vecMulVec θ.ofLp θ.ofLp) * A
      Matrix.of fun i a ↦
        match a with
        | Sum.inl kl => -(θ.ofLp kl.1 * S⁻¹ i kl.2)
        | Sum.inr j => R i j := by
  unfold momSampleLinearizationMatrix; rfl

/-- Kronecker action identity
$((\boldsymbol{\theta}^\top \otimes \boldsymbol{\Sigma}^{-1}) \mathrm{vec}(\Delta\mathbf{C}))_i =
  (\boldsymbol{\Sigma}^{-1} \Delta\mathbf{C} \boldsymbol{\theta})_i$. -/
theorem kronecker_rowVec_inv_mulVec_vec {p : ℕ} (θ : EuclideanSpace ℝ (Fin p))
    (Sinv ΔC : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    (((Matrix.of fun (_ : Fin 1) ↦ θ.ofLp) ⊗ₖ Sinv) *ᵥ ΔC.vec) (0, i) =
      ((Sinv * ΔC) *ᵥ θ.ofLp) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.of_apply,
    ← Matrix.coe_vecLinearEquiv, Matrix.vecLinearEquiv_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem momSampleLinearizationMatrix_toEuclideanLin_packVecPair {p : ℕ} (β γ : ℝ)
    (h : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (ΔC : Matrix (Fin p) (Fin p) ℝ) (Δc : EuclideanSpace ℝ (Fin p)) :
    (momSampleLinearizationMatrix β γ h S).toEuclideanLin (packVecPair ΔC Δc) =
      -S⁻¹.toEuclideanLin (ΔC.toEuclideanLin (discriminantDir h S)) +
        (((1 + β * mahalanobisTau h S) • S⁻¹ +
          β • Matrix.vecMulVec (discriminantDir h S).ofLp (discriminantDir h S).ofLp) *
          momThirdMomentJacobian β γ h ((β * γ * ‖h‖ ^ 2) • h)).toEuclideanLin Δc := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.add_apply, PiLp.neg_apply, momSampleLinearizationMatrix_def, Matrix.of_apply,
    Fintype.sum_sum_type, packVecPair_apply_inl, packVecPair_apply_inr, neg_mul,
    Finset.sum_neg_distrib]
  congr 1
  rw [neg_inj]
  have hk := kronecker_rowVec_inv_mulVec_vec (discriminantDir h S) S⁻¹ ΔC i
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.of_apply,
    ← Matrix.coe_vecLinearEquiv, Matrix.vecLinearEquiv_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul] at hk ⊢
  rw [hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private theorem exists_entry_abs_sub_lt_posDef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix (Fin p) (Fin p) ℝ,
      M.IsSymm → (∀ i j, |M i j - S i j| < δ) → M.PosDef := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨1, zero_lt_one, fun M _ _ ↦ ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i; exact Fin.elim0 i), fun x hx ↦ ?_⟩
    exact False.elim (hx (funext fun i ↦ Fin.elim0 i))
  · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp)
    let K : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1
    have hK_ne : K.Nonempty := ⟨EuclideanSpace.single (Classical.arbitrary (Fin p)) 1, by simp [K]⟩
    let q : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)
    have hq_cont : Continuous q := by dsimp only [q, dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨v₀, hv₀K, hv₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hK_ne hq_cont.continuousOn
    have hv₀_ne : v₀.ofLp ≠ 0 := fun hz ↦ by
      have h1 : ‖v₀‖ = 1 := by simpa [K] using hv₀K
      have hv₀0 : v₀ = 0 := WithLp.ofLp_injective _ hz
      simp [hv₀0] at h1
    have hm_pos : 0 < q v₀ := by simpa [q] using hS.dotProduct_mulVec_pos hv₀_ne
    let δ : ℝ := q v₀ / ((p : ℝ) ^ 2 + 1)
    refine ⟨δ, by positivity, fun M hM_symm hM_close ↦ ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, fun x hx ↦ ?_⟩
    let vx : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hvx_ne : vx ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hnvx_pos : 0 < ‖vx‖ := norm_pos_iff.mpr hvx_ne
    let u : EuclideanSpace ℝ (Fin p) := ‖vx‖⁻¹ • vx
    have huK : u ∈ K := by
      simp only [K, Metric.mem_sphere, dist_zero_right, u, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnvx_pos.le), inv_mul_cancel₀ hnvx_pos.ne']
    have hqu : q v₀ ≤ q u := hv₀_min huK
    have hdiff : |u.ofLp ⬝ᵥ ((M - S) *ᵥ u.ofLp)| ≤ (p : ℝ) ^ 2 * δ := by
      have hsub_quad : u.ofLp ⬝ᵥ ((M - S) *ᵥ u.ofLp) =
          ∑ i : Fin p, ∑ j : Fin p, u i * (M i j - S i j) * u j := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_quad]
      calc |∑ i : Fin p, ∑ j : Fin p, u i * (M i j - S i j) * u j|
          ≤ ∑ i : Fin p, |∑ j : Fin p, u i * (M i j - S i j) * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, |u i * (M i j - S i j) * u j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, δ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hui : |u i| ≤ 1 := by
              have h1 : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
              have hu1 : ‖u‖ = 1 := by simpa [K] using huK
              linarith
            have huj : |u j| ≤ 1 := by
              have h1 : |u j| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j
              have hu1 : ‖u‖ = 1 := by simpa [K] using huK
              linarith
            rw [abs_mul, abs_mul]
            calc |u i| * |M i j - S i j| * |u j| ≤ 1 * δ * 1 := by gcongr; exact (hM_close i j).le
              _ = δ := by ring
        _ = (p : ℝ) ^ 2 * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hlt_q : (p : ℝ) ^ 2 * δ < q v₀ := by
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hm_pos]
    have huM_pos : 0 < u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
      have hdecomp : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) =
          q u + u.ofLp ⬝ᵥ ((M - S) *ᵥ u.ofLp) := by
        simp only [q, dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [neg_le_of_abs_le hdiff]
    have hxM : x ⬝ᵥ (M *ᵥ x) = ‖vx‖ ^ 2 * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) := by
      have hx_eq : x = ‖vx‖ • u.ofLp := by
        ext i; simp [u, vx, mul_inv_cancel_left₀ hnvx_pos.ne']
      conv_lhs => rw [hx_eq]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [star_trivial, hxM]; exact mul_pos (sq_pos_of_pos hnvx_pos) huM_pos

private theorem nullMeasurableSet_momPopMatrix_sample_posDef {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β γ : ℝ) {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    NullMeasurableSet {ω |
      (momPopMatrix β γ
        (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω))
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω))).PosDef} P := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    TopologicalSpace.pseudoMetrizableSpace_pi
  let S_hat := fun ω ↦ momPopMatrix β γ (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω))
    (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω))
  have hS_hat_symm (ω : Ω) : (S_hat ω).IsSymm := by
    rw [Matrix.IsSymm.ext_iff]; intro k l
    simp only [S_hat, momPopMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [(isSymm_sampleCovMatrix _).apply k l, mul_comm ((sampleThirdMomentVec _).ofLp k)]
  have hopen : IsOpen {M : Matrix (Fin p) (Fin p) ℝ | M.IsSymm → M.PosDef} := by
    rw [isOpen_iff_mem_nhds]; intro M hM
    by_cases hMsymm : M.IsSymm
    · obtain ⟨ε, hε_pos, hε⟩ := exists_entry_abs_sub_lt_posDef (hM hMsymm)
      have hbox : {N : Matrix (Fin p) (Fin p) ℝ | ∀ i j, |N i j - M i j| < ε} ∈ 𝓝 M := by
        have ho : IsOpen {N : Matrix (Fin p) (Fin p) ℝ | ∀ i j, |N i j - M i j| < ε} := by
          have heq : {N : Matrix (Fin p) (Fin p) ℝ | ∀ i j, |N i j - M i j| < ε} =
              ⋂ i : Fin p, ⋂ j : Fin p, {N | |N i j - M i j| < ε} := by ext N; simp
          rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
            isOpen_lt (by fun_prop) continuous_const
        exact ho.mem_nhds fun i j ↦ by simp [hε_pos]
      exact Filter.mem_of_superset hbox fun N hN hNsymm ↦ hε N hNsymm hN
    · have hclosed : IsClosed {N : Matrix (Fin p) (Fin p) ℝ | N.IsSymm} := by
        have heq : {N : Matrix (Fin p) (Fin p) ℝ | N.IsSymm} =
            ⋂ i : Fin p, ⋂ j : Fin p, {N | N j i = N i j} := by
          ext N; simp [Matrix.IsSymm.ext_iff]
        rw [heq]; exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (by fun_prop) (by fun_prop)
      exact Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hMsymm) fun N hN hNsymm ↦
        False.elim (hN hNsymm)
  have hS_hat_aemeas : AEMeasurable S_hat P := by
    have hsample : AEMeasurable (fun ω ↦ (fun i : Fin n ↦ X i.1 ω)) P :=
      aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.1
    have hmeas_fun : Measurable fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
        momPopMatrix β γ (sampleCovMatrix y) (sampleThirdMomentVec y) := by
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      simp only [momPopMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_sampleCovMatrix)).sub
        ((measurable_const.mul ((continuous_norm.measurable.comp
          measurable_sampleThirdMomentVec).pow_const _)).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
            measurable_sampleThirdMomentVec).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
              measurable_sampleThirdMomentVec)))
    exact hmeas_fun.comp_aemeasurable hsample
  have heq_set : {ω | (S_hat ω).PosDef} =
      S_hat ⁻¹' {M : Matrix (Fin p) (Fin p) ℝ | M.IsSymm → M.PosDef} := by
    ext ω; simp [hS_hat_symm ω]
  rw [heq_set]; exact hS_hat_aemeas.nullMeasurable hopen.measurableSet

/-- **Asymptotic positive definiteness of $\hat{\mathbf{C}}_2 - \beta^{1/3}\gamma^{-2/3}
\|\hat{\mathbf{c}}_3\|^{-4/3}\hat{\mathbf{c}}_3\hat{\mathbf{c}}_3^\top$**: the sample
covariance estimator matrix is positive definite (hence nonsingular) with probability tending to `1`
as $n \to \infty$. -/
theorem tendsto_prob_momPopMatrix_sample_posDef {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S X) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (momPopMatrix (mixtureBeta α₁ α₂) (mixtureGamma α₁ α₂)
        (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω))
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω))).PosDef}) atTop (𝓝 1) := by
  let β := mixtureBeta α₁ α₂
  let γ := mixtureGamma α₁ α₂
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂.le hsum (-α₂ • h) (α₁ • h) S
  let C₂ := popCovMatrix μ_mix
  let c₃ := popThirdMomentVec μ_mix
  have hdiff : α₁ • h - (-α₂ • h) = h := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination h i * hsum
  have hne : -α₂ • h ≠ α₁ • h := fun hEq ↦ hh (by rw [← hdiff, hEq, sub_self])
  have hc₃_ne : c₃ ≠ 0 := norm_ne_zero_iff.mp
    (norm_popThirdMomentVec_gaussianLocationMixture_pos hα₂ hα hsum hne hS.posSemidef).ne'
  have hS_rec : momPopMatrix β γ C₂ c₃ = S :=
    momPopMatrix_eq_cov hα₂ hα hsum hne hS.posSemidef
  have hV_psd := posSemidef_momJointLimitingCov hα₁ hα₂.le hsum h hS.posSemidef
  have hP'_prob : IsProbabilityMeasure (multivariateGaussian 0 (momJointLimitingCov α₁ α₂ h S)) :=
    inferInstance
  have hbigO := IsBigOInProb.of_tendstoInDistribution
    (joint_limiting_moments hα₁ hα₂.le hsum h hS.posSemidef hX
      (HasLaw.id (μ := multivariateGaussian 0 (momJointLimitingCov α₁ α₂ h S))))
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hjoint_o := IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hbigO
  have hC2_o (k l : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) k l - C₂ k l := by
    dsimp only [C₂, μ_mix]
    simpa using hjoint_o.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (l, k)))
  let proj3 : EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.of fun (i : Fin p) (a : (Fin p × Fin p) ⊕ Fin p) ↦
      match a with
      | Sum.inr j => if i = j then (1 : ℝ) else 0
      | _ => 0).toEuclideanLin.toContinuousLinearMap
  have hc3_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) - c₃ := by
    dsimp only [c₃, μ_mix]
    refine (hjoint_o.continuousLinearMap_comp proj3).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    ext i
    simp [proj3, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  have hS_entry_o (k l : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      momPopMatrix β γ (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω))
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω)) k l - S k l := by
    let g_kl : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦
      (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖v‖ ^ (-(4 : ℝ) / 3)) * (v k * v l)
    have hg_cont : ContinuousAt g_kl c₃ :=
      (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hc₃_ne)))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.mul
          (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.continuousAt)
    refine ((hC2_o k l).sub (hc3_o.continuousAt_comp hg_cont)).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    conv_rhs => rw [← hS_rec]
    simp only [momPopMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, g_kl]; ring
  obtain ⟨δ, hδ_pos, hδ_pd⟩ := exists_entry_abs_sub_lt_posDef hS
  let S_hat := fun n ω ↦ momPopMatrix β γ (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω))
    (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω))
  have hS_hat_symm (n : ℕ) (ω : Ω) : (S_hat n ω).IsSymm := by
    rw [Matrix.IsSymm.ext_iff]; intro k l
    simp only [S_hat, momPopMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [(isSymm_sampleCovMatrix _).apply k l, mul_comm ((sampleThirdMomentVec _).ofLp k)]
  have hcompl_zero : Tendsto (fun n : ℕ ↦ P.real {ω | ¬ (S_hat n ω).PosDef}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (((isLittleOInProb_iff (fun _ : ℕ ↦ P) _).mp (isLittleOInProb_sum fun kl : Fin p × Fin p ↦
        isLittleOInProb_norm_iff.mpr (hS_entry_o kl.1 kl.2))) δ hδ_pos)
    refine measureReal_mono (fun ω hnot ↦ ?_) (measure_ne_top P _)
    change δ ≤ ‖∑ kl : Fin p × Fin p, ‖S_hat n ω kl.1 kl.2 - S kl.1 kl.2‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    by_contra! hlt
    refine hnot (hδ_pd (S_hat n ω) (hS_hat_symm n ω) fun i j ↦ ?_)
    have hle : |S_hat n ω i j - S i j| ≤
        ∑ ab : Fin p × Fin p, ‖S_hat n ω ab.1 ab.2 - S ab.1 ab.2‖ := by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun ab _ ↦ norm_nonneg (S_hat n ω ab.1 ab.2 - S ab.1 ab.2))
          (Finset.mem_univ (i, j))
    exact hle.trans_lt hlt
  have hmeas_pd (n : ℕ) : NullMeasurableSet {ω | (S_hat n ω).PosDef} P :=
    nullMeasurableSet_momPopMatrix_sample_posDef β γ
      (fun i ↦ (((isIIDGaussianLocationMixture_iff _ _ _ _ _ _ X).mp hX).2 i).aemeasurable) n
  have hprob_eq (n : ℕ) : P.real {ω | (S_hat n ω).PosDef} =
      1 - P.real {ω | ¬ (S_hat n ω).PosDef} := by
    obtain ⟨t, ht_meas, ht_ae⟩ := hmeas_pd n
    have h1 : P.real {ω | (S_hat n ω).PosDef} = P.real t := measureReal_congr ht_ae
    have h2 : P.real {ω | ¬ (S_hat n ω).PosDef} = P.real tᶜ :=
      measureReal_congr ht_ae.compl
    rw [h2, probReal_compl_eq_one_sub ht_meas, ← h1]; linarith
  have hfun_eq : (fun n ↦ P.real {ω | (S_hat n ω).PosDef}) =
      fun n ↦ 1 - P.real {ω | ¬ (S_hat n ω).PosDef} := funext hprob_eq
  rw [hfun_eq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_zero

private lemma sum_mul_matrix_sandwich_eq {p : ℕ}
    (Sinv ΔS : Matrix (Fin p) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (∑ l : Fin p, h l * (Sinv * ΔS * Sinv) i l) =
      ∑ lkr : Fin p × Fin p × Fin p,
        (Sinv i lkr.2.1 * Sinv lkr.2.2 lkr.1 * h lkr.1) * ΔS lkr.2.1 lkr.2.2 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sum_triple_symm_rankOne_eq {p : ℕ}
    (Sinv : Matrix (Fin p) (Fin p) ℝ) (_hSinv : ∀ a b, Sinv a b = Sinv b a)
    (h u : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (∑ lkr : Fin p × Fin p × Fin p,
      (Sinv i lkr.2.1 * Sinv lkr.2.2 lkr.1 * h lkr.1) *
        (u lkr.2.1 * h lkr.2.2 + h lkr.2.1 * u lkr.2.2)) =
    (h.ofLp ⬝ᵥ (Sinv *ᵥ h.ofLp)) * (Sinv *ᵥ u.ofLp) i +
      ((Sinv *ᵥ h.ofLp) i) * ((Sinv *ᵥ h.ofLp) ⬝ᵥ u.ofLp) := by
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  congr 1
  · calc (∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin p,
            (Sinv i k * Sinv r l * h l) * (u k * h r))
        = (∑ r : Fin p, h r * ∑ l : Fin p, Sinv r l * h l) *
            ∑ k : Fin p, Sinv i k * u k := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (h.ofLp ⬝ᵥ (Sinv *ᵥ h.ofLp)) * (Sinv *ᵥ u.ofLp) i := by
          simp only [dotProduct, Matrix.mulVec]
  · calc (∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin p,
            (Sinv i k * Sinv r l * h l) * (h k * u r))
        = (∑ k : Fin p, Sinv i k * h k) *
            ∑ r : Fin p, (∑ l : Fin p, Sinv r l * h l) * u r := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => enter [2, k, 2, r]; rw [Finset.mul_sum]
          conv_lhs =>
            rw [Finset.sum_comm]
            arg 2; ext k
            rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ((Sinv *ᵥ h.ofLp) i) * ((Sinv *ᵥ h.ofLp) ⬝ᵥ u.ofLp) := by
          simp only [dotProduct, Matrix.mulVec]

/-- **Sample method-of-moments linearization**: under the
centered two-component Gaussian location mixture,
$\sqrt{n}(\hat{\boldsymbol{\theta}}_{\mathrm{M}} - \boldsymbol{\theta}) =
  -(\boldsymbol{\theta}^\top \otimes \boldsymbol{\Sigma}^{-1})\sqrt{n}
    \{\mathrm{vec}(\hat{\mathbf{C}}_2) - \mathrm{vec}(\mathbf{C}_2)\} +
  \{(1 + \beta\tau)\boldsymbol{\Sigma}^{-1} + \beta\boldsymbol{\theta}\boldsymbol{\theta}^\top\}
    \mathbf{A}\sqrt{n}(\hat{\mathbf{c}}_3 - \mathbf{c}_3) + o_P(1)$. -/
theorem methodOfMoments_sample_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S X) :
    IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n •
        (momSampleEstimator (mixtureBeta α₁ α₂) (mixtureGamma α₁ α₂)
          (fun i : Fin n ↦ X i.1 ω) - discriminantDir h S) -
      (momSampleLinearizationMatrix (mixtureBeta α₁ α₂) (mixtureGamma α₁ α₂) h S).toEuclideanLin
        (Real.sqrt n • packVecPair
          (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) -
            popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
          (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) -
            popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))) := by
  let β := mixtureBeta α₁ α₂
  let γ := mixtureGamma α₁ α₂
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂.le hsum (-α₂ • h) (α₁ • h) S
  let C₂ := popCovMatrix μ_mix
  let c₃ := popThirdMomentVec μ_mix
  let θ := discriminantDir h S
  let A := momThirdMomentJacobian β γ h ((β * γ * ‖h‖ ^ 2) • h)
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ : 0 < γ := mixtureGamma_pos hα
  have hdiff : α₁ • h - (-α₂ • h) = h := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination h i * hsum
  have hne : -α₂ • h ≠ α₁ • h := fun hEq ↦ hh (by rw [← hdiff, hEq, sub_self])
  have hc₃_eq : c₃ = (β * γ * ‖h‖ ^ 2) • h :=
    popThirdMomentVec_gaussianLocationMixture_centered hα₁ hα₂.le hsum h hS.posSemidef
  have hc₃_ne : c₃ ≠ 0 := norm_ne_zero_iff.mp
    (norm_popThirdMomentVec_gaussianLocationMixture_pos hα₂ hα hsum hne hS.posSemidef).ne'
  have hV_psd := posSemidef_momJointLimitingCov hα₁ hα₂.le hsum h hS.posSemidef
  have hP'_prob : IsProbabilityMeasure (multivariateGaussian 0 (momJointLimitingCov α₁ α₂ h S)) :=
    inferInstance
  have hbigO := IsBigOInProb.of_tendstoInDistribution
    (joint_limiting_moments hα₁ hα₂.le hsum h hS.posSemidef hX
      (HasLaw.id (μ := multivariateGaussian 0 (momJointLimitingCov α₁ α₂ h S))))
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let C_hat := fun n ω ↦ sampleCovMatrix (fun i : Fin n ↦ X i.1 ω)
  let c_hat := fun n ω ↦ sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω)
  have hC2_entry_O (k l : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n * (C_hat n ω k l - C₂ k l) := by
    dsimp only [C_hat, C₂, μ_mix]
    simpa [PiLp.smul_apply, smul_eq_mul] using
      hbigO.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (l, k)))
  let proj3 : EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.of fun (i : Fin p) (a : (Fin p × Fin p) ⊕ Fin p) ↦
      match a with
      | Sum.inr j => if i = j then (1 : ℝ) else 0
      | _ => 0).toEuclideanLin.toContinuousLinearMap
  have hc3_O : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦ Real.sqrt n • (c_hat n ω - c₃) := by
    refine (hbigO.continuousLinearMap_comp proj3).congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    dsimp only [c_hat, c₃, μ_mix]
    ext i
    simp [proj3, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, PiLp.smul_apply, smul_eq_mul]
  let s₀ : ℝ := β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3)
  let h_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ (s₀ * ‖c_hat n ω‖ ^ (-(2 : ℝ) / 3)) • c_hat n ω
  have hh_pop : (s₀ * ‖c₃‖ ^ (-(2 : ℝ) / 3)) • c₃ = h := by
    have hs : s₀ * ‖c₃‖ ^ (-(2 : ℝ) / 3) = (β * γ * ‖h‖ ^ 2)⁻¹ := by
      dsimp only [s₀]; rw [hc₃_eq]; exact momThirdMomentScalar_eq_inv hβ hγ hh
    rw [hs, hc₃_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hfderiv_h : HasFDerivAt (fun c : EuclideanSpace ℝ (Fin p) ↦
      (s₀ * ‖c‖ ^ (-(2 : ℝ) / 3)) • c) A.toEuclideanLin.toContinuousLinearMap c₃ := by
    refine (((hasFDerivAt_norm_rpow_smul hc₃_ne).const_smul s₀).congr_fderiv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun c ↦ (smul_smul _ _ _).symm)
    ext v i
    have hA_eq : A = s₀ • (‖c₃‖ ^ (-(2 : ℝ) / 3) • ((1 : Matrix (Fin p) (Fin p) ℝ) -
        ((2 : ℝ) / 3) • (‖c₃‖ ^ 2)⁻¹ • Matrix.vecMulVec c₃.ofLp c₃.ofLp)) := by
      dsimp only [A, s₀]
      rw [hc₃_eq, momThirdMomentJacobian_eq_rpow_proj hβ hγ hh, smul_smul, ← smul_smul]
    rw [hA_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, smul_eq_mul]
  have hh_lin : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n • (h_hat n ω - h) - A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃)) := by
    simpa [h_hat, hh_pop] using isLittleOInProb_smul_sub_fderiv_of_isBigOInProb hr hc3_O hfderiv_h
  have hh_O : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦ Real.sqrt n • (h_hat n ω - h) := by
    simpa using (IsBigOInProb.of_isLittleOInProb hh_lin).add
      (hc3_O.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap)
  have hh_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦ h_hat n ω - h :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hh_O
  let S_hat := fun n ω ↦ momPopMatrix β γ (C_hat n ω) (c_hat n ω)
  have hS_hat_eq (n : ℕ) (ω : Ω) : S_hat n ω =
      C_hat n ω - β • Matrix.vecMulVec (h_hat n ω).ofLp (h_hat n ω).ofLp := by
    ext k l
    simp only [S_hat, momPopMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, h_hat, PiLp.smul_apply, s₀]
    have hs_sq : β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖c_hat n ω‖ ^ (-(4 : ℝ) / 3) =
        β * (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c_hat n ω‖ ^ (-(2 : ℝ) / 3)) ^ 2 := by
      have hb : β * (β ^ (-(1 : ℝ) / 3)) ^ 2 = β ^ ((1 : ℝ) / 3) := by
        nth_rw 1 [← Real.rpow_one β]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]; norm_num
      have hg : (γ ^ (-(1 : ℝ) / 3)) ^ 2 = γ ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ.le]; norm_num
      have hc : (‖c_hat n ω‖ ^ (-(2 : ℝ) / 3)) ^ 2 = ‖c_hat n ω‖ ^ (-(4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      calc β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖c_hat n ω‖ ^ (-(4 : ℝ) / 3)
          = (β * (β ^ (-(1 : ℝ) / 3)) ^ 2) * (γ ^ (-(1 : ℝ) / 3)) ^ 2 *
              (‖c_hat n ω‖ ^ (-(2 : ℝ) / 3)) ^ 2 := by rw [hb, hg, hc]
        _ = β * (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c_hat n ω‖ ^ (-(2 : ℝ) / 3)) ^ 2 := by
            ring
    rw [hs_sq]; ring
  have hS_eq : S = C₂ - β • Matrix.vecMulVec h.ofLp h.ofLp := by
    dsimp only [C₂, μ_mix, β]
    rw [cov_x hα₁ hα₂.le hsum h hS.posSemidef]
    ext a b; simp [Matrix.add_apply, Matrix.sub_apply]
  have hh_coord_lin (r : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n * (h_hat n ω r - h r) - A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃)) r := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      hh_lin.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r)
  have hh_coord_O (r : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n * (h_hat n ω r - h r) := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      hh_O.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r)
  have hS_entry_lin (k l : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n * (S_hat n ω k l - S k l) -
        (Real.sqrt n * (C_hat n ω k l - C₂ k l) -
          β * (A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃)) k * h l +
            h k * A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃)) l)) := by
    have hl_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦ h_hat n ω l - h l := by
      simpa [PiLp.sub_apply] using hh_o.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
    have hcomb := (((hh_coord_lin k).const_smul (h l)).add
      ((hh_coord_lin l).const_smul (h k))).add ((hh_coord_O k).mul_isLittleOInProb hl_o)
    refine (hcomb.const_smul (-β)).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    simp only [hS_hat_eq, hS_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]; ring
  have hS_entry_O (k l : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n * (S_hat n ω k l - S k l) := by
    have hA_O := hc3_O.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap
    have hAk := hA_O.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k)
    have hAl := hA_O.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
    refine ((IsBigOInProb.of_isLittleOInProb (hS_entry_lin k l)).add
      ((hC2_entry_O k l).sub
        (((hAk.const_smul (h l)).add (hAl.const_smul (h k))).const_smul β))).congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    simp [smul_eq_mul]; ring
  have hS_entry_o (k l : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      S_hat n ω k l - S k l :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (by simpa [smul_eq_mul] using hS_entry_O k l)
  have hS_inv_entry_o (k l : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      (S_hat n ω)⁻¹ k l - S⁻¹ k l := by
    let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin p) ℝ) :=
      TopologicalSpace.pseudoMetrizableSpace_pi
    let inv_kl : EuclideanSpace ℝ (Fin p × Fin p) → ℝ := fun v ↦
      (Matrix.of fun r s ↦ v (r, s))⁻¹ k l
    have hcont_inv :
        ContinuousAt (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) S := by
      have hfun : (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) =
          fun M ↦ M.det⁻¹ • M.adjugate := by ext M r s; simp [Matrix.inv_def]
      rw [hfun]
      have hdet : Continuous (Matrix.det : Matrix (Fin p) (Fin p) ℝ → ℝ) := by
        have hd : (Matrix.det : Matrix (Fin p) (Fin p) ℝ → ℝ) =
            fun M ↦ ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, M (σ i) i :=
          funext Matrix.det_apply
        rw [hd]; fun_prop
      have hadj :
          Continuous (Matrix.adjugate : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) :=
        continuous_pi fun r ↦ continuous_pi fun s ↦ by simp only [Matrix.adjugate_apply]; fun_prop
      exact (hdet.continuousAt.inv₀ hS.det_pos.ne').smul hadj.continuousAt
    have hcont_kl : ContinuousAt inv_kl (WithLp.toLp 2 fun rs : Fin p × Fin p ↦ S rs.1 rs.2) := by
      have hof : Continuous (fun v : EuclideanSpace ℝ (Fin p × Fin p) ↦
          Matrix.of fun r s ↦ v (r, s)) :=
        continuous_pi fun r ↦ continuous_pi fun s ↦ by
          simpa using (EuclideanSpace.proj (𝕜 := ℝ) (r, s)).continuous
      have hof_at : ContinuousAt (fun v : EuclideanSpace ℝ (Fin p × Fin p) ↦
          Matrix.of fun r s ↦ v (r, s)) (WithLp.toLp 2 fun rs : Fin p × Fin p ↦ S rs.1 rs.2) :=
        hof.continuousAt
      exact ((continuous_apply l).comp (continuous_apply k)).continuousAt.comp
        (hcont_inv.comp hof_at)
    have hvec_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
        (WithLp.toLp 2 fun rs : Fin p × Fin p ↦ S_hat n ω rs.1 rs.2) -
          (WithLp.toLp 2 fun rs : Fin p × Fin p ↦ S rs.1 rs.2) := by
      refine (isLittleOInProb_sum fun rs : Fin p × Fin p ↦
        isLittleOInProb_norm_iff.mpr (hS_entry_o rs.1 rs.2)).of_norm_le zero_le_one
        (Eventually.of_forall fun n ω ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
      let f : Fin p × Fin p → ℝ := fun rs ↦
        ‖((WithLp.toLp 2 fun rs' : Fin p × Fin p ↦ S_hat n ω rs'.1 rs'.2) -
          (WithLp.toLp 2 fun rs' : Fin p × Fin p ↦ S rs'.1 rs'.2)) rs‖
      change ∑ rs ∈ Finset.univ, f rs ^ 2 ≤ (∑ rs ∈ Finset.univ, f rs) ^ 2
      have hf : ∀ rs, 0 ≤ f rs := fun _ ↦ norm_nonneg _
      induction (Finset.univ : Finset (Fin p × Fin p)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        have h1 : 0 ≤ 2 * f a * ∑ x ∈ s, f x :=
          mul_nonneg (mul_nonneg zero_le_two (hf a)) (Finset.sum_nonneg fun _ _ ↦ hf _)
        linarith
    have hcomp := hvec_o.continuousAt_comp hcont_kl
    exact hcomp
  have hS_inv_entry_O (k l : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      (S_hat n ω)⁻¹ k l := by
    simpa using (IsBigOInProb.of_isLittleOInProb (hS_inv_entry_o k l)).add
      (IsBigOInProb.const (S⁻¹ k l))
  have hpd_lim := tendsto_prob_momPopMatrix_sample_posDef hα₂ hα hsum hh hS hX
  have hS_inv_lin (k l : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n * ((S_hat n ω)⁻¹ k l - S⁻¹ k l) -
        (-(S⁻¹ * (Real.sqrt n • (S_hat n ω - S)) * S⁻¹) k l) := by
    have hquad_sum : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
        ∑ abcd : (Fin p × Fin p) × (Fin p × Fin p),
          (S⁻¹ k abcd.1.1 * S⁻¹ abcd.1.2 abcd.2.1) *
            ((Real.sqrt n * (S_hat n ω abcd.1.1 abcd.1.2 - S abcd.1.1 abcd.1.2)) *
              ((S_hat n ω abcd.2.1 abcd.2.2 - S abcd.2.1 abcd.2.2) *
                (S_hat n ω)⁻¹ abcd.2.2 l)) :=
      isLittleOInProb_sum fun abcd ↦
        ((hS_entry_O abcd.1.1 abcd.1.2).mul_isLittleOInProb
          ((hS_entry_o abcd.2.1 abcd.2.2).mul_of_isBigOInProb
            (hS_inv_entry_O abcd.2.2 l))).const_smul _
    rw [isLittleOInProb_def]; intro ε hε
    rw [Metric.tendsto_nhds]; intro η hη
    rw [isLittleOInProb_def] at hquad_sum
    have hq_ev := (hquad_sum ε hε).eventually (gt_mem_nhds (half_pos hη))
    have hpd_ev := hpd_lim.eventually (lt_mem_nhds (sub_lt_self 1 (half_pos hη)))
    filter_upwards [hq_ev, hpd_ev] with n hqn hpdn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | ε ≤ ‖Real.sqrt n * ((S_hat n ω)⁻¹ k l - S⁻¹ k l) -
          (-(S⁻¹ * (Real.sqrt n • (S_hat n ω - S)) * S⁻¹) k l)‖} ⊆
        {ω | ¬ (S_hat n ω).PosDef} ∪
          {ω | ε ≤ ‖∑ abcd : (Fin p × Fin p) × (Fin p × Fin p),
            (S⁻¹ k abcd.1.1 * S⁻¹ abcd.1.2 abcd.2.1) *
              ((Real.sqrt n * (S_hat n ω abcd.1.1 abcd.1.2 - S abcd.1.1 abcd.1.2)) *
                ((S_hat n ω abcd.2.1 abcd.2.2 - S abcd.2.1 abcd.2.2) *
                  (S_hat n ω)⁻¹ abcd.2.2 l))‖} := by
      intro ω hω
      by_cases hpd : (S_hat n ω).PosDef
      · refine Or.inr ?_
        have hmul_inv : S_hat n ω * (S_hat n ω)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ hpd.det_pos.ne'.isUnit
        have hS_inv_mul : S⁻¹ * S = 1 :=
          Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit
        have hinner : (S_hat n ω)⁻¹ - S⁻¹ = -S⁻¹ * (S_hat n ω - S) * (S_hat n ω)⁻¹ := by
          calc (S_hat n ω)⁻¹ - S⁻¹
              = S⁻¹ * (S * (S_hat n ω)⁻¹ - S_hat n ω * (S_hat n ω)⁻¹) := by
                rw [hmul_inv, Matrix.mul_sub, ← Matrix.mul_assoc, hS_inv_mul,
                  Matrix.one_mul, Matrix.mul_one]
            _ = -S⁻¹ * (S_hat n ω - S) * (S_hat n ω)⁻¹ := by
                rw [← Matrix.sub_mul, ← Matrix.mul_assoc, ← neg_sub (S_hat n ω) S,
                  Matrix.mul_neg, ← Matrix.neg_mul]
        have hres : (S_hat n ω)⁻¹ - S⁻¹ =
            -S⁻¹ * (S_hat n ω - S) * S⁻¹ +
              S⁻¹ * (S_hat n ω - S) * S⁻¹ * (S_hat n ω - S) * (S_hat n ω)⁻¹ := by
          calc (S_hat n ω)⁻¹ - S⁻¹
              = -S⁻¹ * (S_hat n ω - S) * (S⁻¹ + ((S_hat n ω)⁻¹ - S⁻¹)) := by
                rw [add_sub_cancel]; exact hinner
            _ = -S⁻¹ * (S_hat n ω - S) * S⁻¹ +
                  S⁻¹ * (S_hat n ω - S) * S⁻¹ * (S_hat n ω - S) * (S_hat n ω)⁻¹ := by
                rw [Matrix.mul_add, hinner]
                simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        have hentry : Real.sqrt n * ((S_hat n ω)⁻¹ k l - S⁻¹ k l) -
              (-(S⁻¹ * (Real.sqrt n • (S_hat n ω - S)) * S⁻¹) k l) =
            ∑ abcd : (Fin p × Fin p) × (Fin p × Fin p),
              (S⁻¹ k abcd.1.1 * S⁻¹ abcd.1.2 abcd.2.1) *
                ((Real.sqrt n * (S_hat n ω abcd.1.1 abcd.1.2 - S abcd.1.1 abcd.1.2)) *
                  ((S_hat n ω abcd.2.1 abcd.2.2 - S abcd.2.1 abcd.2.2) *
                    (S_hat n ω)⁻¹ abcd.2.2 l)) := by
          have hkl := congrFun (congrFun hres k) l
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
            Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
            Fintype.sum_prod_type] at hkl ⊢
          have hcancel : Real.sqrt n * ∑ x : Fin p, ∑ x_1 : Fin p,
                -S⁻¹ k x_1 * (S_hat n ω x_1 x - S x_1 x) * S⁻¹ x l -
              -∑ x : Fin p, ∑ x_1 : Fin p,
                S⁻¹ k x_1 * (Real.sqrt n * (S_hat n ω x_1 x - S x_1 x)) * S⁻¹ x l = 0 := by
            simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun x _ ↦
              Finset.sum_eq_zero fun x_1 _ ↦ by ring
          rw [hkl, mul_add, add_sub_right_comm, hcancel, zero_add, Finset.mul_sum]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hs1 : ∀ x₁ : Fin p,
              (∑ x : Fin p, ∑ x_2 : Fin p, ∑ i : Fin p,
                Real.sqrt n * (S⁻¹ k i * (S_hat n ω i x_2 - S i x_2) * S⁻¹ x_2 x₁ *
                  (S_hat n ω x₁ x - S x₁ x) * (S_hat n ω)⁻¹ x l)) =
              ∑ x_2 : Fin p, ∑ i : Fin p, ∑ x : Fin p,
                Real.sqrt n * (S⁻¹ k i * (S_hat n ω i x_2 - S i x_2) * S⁻¹ x_2 x₁ *
                  (S_hat n ω x₁ x - S x₁ x) * (S_hat n ω)⁻¹ x l) := fun x₁ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x_2 _ ↦ Finset.sum_comm
          simp_rw [hs1]
          have hs2 : ∀ x₁ : Fin p,
              (∑ x₂ : Fin p, ∑ i : Fin p, ∑ x : Fin p,
                Real.sqrt n * (S⁻¹ k i * (S_hat n ω i x₂ - S i x₂) * S⁻¹ x₂ x₁ *
                  (S_hat n ω x₁ x - S x₁ x) * (S_hat n ω)⁻¹ x l)) =
              ∑ i : Fin p, ∑ x₂ : Fin p, ∑ x : Fin p,
                Real.sqrt n * (S⁻¹ k i * (S_hat n ω i x₂ - S i x₂) * S⁻¹ x₂ x₁ *
                  (S_hat n ω x₁ x - S x₁ x) * (S_hat n ω)⁻¹ x l) := fun _ ↦ Finset.sum_comm
          simp_rw [hs2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
            Finset.sum_congr rfl fun d _ ↦ by ring
        change ε ≤ ‖_‖
        rw [← hentry]
        exact hω
      · exact Or.inl hpd
    have hcompl_lt : P.real {ω | ¬ (S_hat n ω).PosDef} < η / 2 := by
      obtain ⟨t, ht_meas, ht_ae⟩ := nullMeasurableSet_momPopMatrix_sample_posDef β γ
        (fun i ↦ (((isIIDGaussianLocationMixture_iff _ _ _ _ _ _ X).mp hX).2 i).aemeasurable) n
      have h1 : P.real {ω | (S_hat n ω).PosDef} = P.real t := measureReal_congr ht_ae
      have h2 : P.real {ω | ¬ (S_hat n ω).PosDef} = P.real tᶜ :=
        measureReal_congr ht_ae.compl
      rw [h2, probReal_compl_eq_one_sub ht_meas, ← h1]; linarith
    have hq_lt : P.real {ω | ε ≤ ‖∑ abcd : (Fin p × Fin p) × (Fin p × Fin p),
          (S⁻¹ k abcd.1.1 * S⁻¹ abcd.1.2 abcd.2.1) *
            ((Real.sqrt n * (S_hat n ω abcd.1.1 abcd.1.2 - S abcd.1.1 abcd.1.2)) *
              ((S_hat n ω abcd.2.1 abcd.2.2 - S abcd.2.1 abcd.2.2) *
                (S_hat n ω)⁻¹ abcd.2.2 l))‖} < η / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hqn
    exact ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans_lt
      (by linarith)
  have hcoord_lin (i : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      (Real.sqrt n •
        (momSampleEstimator β γ (fun k : Fin n ↦ X k.1 ω) - θ) -
      (momSampleLinearizationMatrix β γ h S).toEuclideanLin
        (Real.sqrt n • packVecPair (C_hat n ω - C₂) (c_hat n ω - c₃))) i := by
    have hsum1 := isLittleOInProb_sum fun l : Fin p ↦ (hS_inv_lin i l).const_smul (h l)
    have hsum2 := (isLittleOInProb_sum fun lkr : Fin p × Fin p × Fin p ↦
      (hS_entry_lin lkr.2.1 lkr.2.2).const_smul
        (S⁻¹ i lkr.2.1 * S⁻¹ lkr.2.2 lkr.1 * h lkr.1)).neg
    have hsum3 := isLittleOInProb_sum fun l : Fin p ↦ (hh_coord_lin l).const_smul (S⁻¹ i l)
    have hsum4 := isLittleOInProb_sum fun l : Fin p ↦
      (hS_inv_entry_o i l).mul_of_isBigOInProb (hh_coord_O l)
    refine (((hsum1.add hsum2).add hsum3).add hsum4).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    have hJ_app := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i)
      (momSampleLinearizationMatrix_toEuclideanLin_packVecPair β γ h S
        (Real.sqrt n • (C_hat n ω - C₂)) (Real.sqrt n • (c_hat n ω - c₃)))
    have hpack_smul : Real.sqrt n • packVecPair (C_hat n ω - C₂) (c_hat n ω - c₃) =
        packVecPair (Real.sqrt n • (C_hat n ω - C₂)) (Real.sqrt n • (c_hat n ω - c₃)) := by
      ext a; rcases a with kl | j <;> simp
    rw [hpack_smul]
    have hest : momSampleEstimator β γ (fun k : Fin n ↦ X k.1 ω) =
        (S_hat n ω)⁻¹.toEuclideanLin (h_hat n ω) := by
      rw [momSampleEstimator_def, momPopEstimator_def]
    have hSinv_symm : ∀ a b : Fin p, S⁻¹ a b = S⁻¹ b a :=
      fun a b ↦ ((Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).apply a b).symm
    let ΔS := Real.sqrt n • (S_hat n ω - S)
    let ΔC := Real.sqrt n • (C_hat n ω - C₂)
    let Δc := Real.sqrt n • (c_hat n ω - c₃)
    let u := A.toEuclideanLin Δc
    have hC_term :
        (S⁻¹.toEuclideanLin (ΔC.toEuclideanLin (discriminantDir h S))).ofLp i =
          ∑ lkr : Fin p × Fin p × Fin p,
            (S⁻¹ i lkr.2.1 * S⁻¹ lkr.2.2 lkr.1 * h lkr.1) * ΔC lkr.2.1 lkr.2.2 := by
      have hmul : (S⁻¹.toEuclideanLin (ΔC.toEuclideanLin (discriminantDir h S))).ofLp i =
          ((S⁻¹ * ΔC * S⁻¹) *ᵥ h.ofLp) i := by
        simp only [Matrix.toLpLin_apply, discriminantDir_ofLp]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hmul, Matrix.mulVec, dotProduct, ← sum_mul_matrix_sandwich_eq S⁻¹ ΔC h i]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hA_term :
        ((((1 + β * mahalanobisTau h S) • S⁻¹ +
          β • Matrix.vecMulVec (discriminantDir h S).ofLp (discriminantDir h S).ofLp) *
          A).toEuclideanLin Δc).ofLp i =
          (∑ l : Fin p, S⁻¹ i l * u l) +
            β * ∑ lkr : Fin p × Fin p × Fin p,
              (S⁻¹ i lkr.2.1 * S⁻¹ lkr.2.2 lkr.1 * h lkr.1) *
                (u lkr.2.1 * h lkr.2.2 + h lkr.2.1 * u lkr.2.2) := by
      have hu_ofLp : u.ofLp = A *ᵥ Δc.ofLp := by
        simp only [u, Matrix.toLpLin_apply]
      have hmul :
          ((((1 + β * mahalanobisTau h S) • S⁻¹ +
            β • Matrix.vecMulVec (discriminantDir h S).ofLp (discriminantDir h S).ofLp) *
            A).toEuclideanLin Δc).ofLp i =
          (S⁻¹ *ᵥ u.ofLp) i +
            β * ((h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)) * (S⁻¹ *ᵥ u.ofLp) i +
              ((S⁻¹ *ᵥ h.ofLp) i) * ((S⁻¹ *ᵥ h.ofLp) ⬝ᵥ u.ofLp)) := by
        simp only [Matrix.toLpLin_apply]
        rw [← Matrix.mulVec_mulVec, ← hu_ofLp]
        simp only [add_smul, one_smul, Matrix.add_mulVec, Pi.add_apply,
          Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, add_assoc]
        congr 1
        simp only [mahalanobisTau_def, discriminantDir_ofLp, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
          Finset.sum_congr rfl fun x₂ _ ↦ by ring
      rw [hmul, ← sum_triple_symm_rankOne_eq S⁻¹ hSinv_symm h u i]
      simp only [Matrix.mulVec, dotProduct]
    have hθ_term :
        (Real.sqrt n • ((S_hat n ω)⁻¹.toEuclideanLin (h_hat n ω) - θ)).ofLp i =
          (∑ l : Fin p, h l * (Real.sqrt n * ((S_hat n ω)⁻¹ i l - S⁻¹ i l))) +
          (∑ l : Fin p, S⁻¹ i l * (Real.sqrt n * (h_hat n ω l - h l))) +
          (∑ l : Fin p, ((S_hat n ω)⁻¹ i l - S⁻¹ i l) * (Real.sqrt n * (h_hat n ω l - h l))) := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, θ, discriminantDir_def,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hS_term :
        (∑ l : Fin p, h l * (Real.sqrt n * ((S_hat n ω)⁻¹ i l - S⁻¹ i l) -
          (-(S⁻¹ * ΔS * S⁻¹) i l))) =
        (∑ l : Fin p, h l * (Real.sqrt n * ((S_hat n ω)⁻¹ i l - S⁻¹ i l))) +
          ∑ lkr : Fin p × Fin p × Fin p,
            (S⁻¹ i lkr.2.1 * S⁻¹ lkr.2.2 lkr.1 * h lkr.1) * ΔS lkr.2.1 lkr.2.2 := by
      simp only [sub_neg_eq_add, mul_add, Finset.sum_add_distrib,
        sum_mul_matrix_sandwich_eq S⁻¹ ΔS h i]
    dsimp only [ΔS, ΔC, Δc, u] at hC_term hA_term hS_term
    simp only [PiLp.sub_apply, smul_eq_mul]
    rw [hJ_app, PiLp.add_apply, PiLp.neg_apply, hest, hC_term, hA_term, hθ_term, hS_term]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hdiff_sum :
        (∑ x : Fin p × Fin p × Fin p,
          S⁻¹ i x.2.1 * S⁻¹ x.2.2 x.1 * h.ofLp x.1 *
            (β * ((A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃))).ofLp x.2.1 * h.ofLp x.2.2 +
              h.ofLp x.2.1 * (A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃))).ofLp x.2.2))) =
        ∑ x : Fin p × Fin p × Fin p,
          β * (S⁻¹ i x.2.1 * S⁻¹ x.2.2 x.1 * h.ofLp x.1 *
            ((A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃))).ofLp x.2.1 * h.ofLp x.2.2 +
              h.ofLp x.2.1 * (A.toEuclideanLin (Real.sqrt n • (c_hat n ω - c₃))).ofLp x.2.2)) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdiff_sum]; ring
  refine (isLittleOInProb_sum fun i : Fin p ↦
    isLittleOInProb_norm_iff.mpr (hcoord_lin i)).of_norm_le zero_le_one
    (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  let f : Fin p → ℝ := fun i ↦
    ‖(Real.sqrt n •
      (momSampleEstimator β γ (fun k : Fin n ↦ X k.1 ω) - θ) -
    (momSampleLinearizationMatrix β γ h S).toEuclideanLin
      (Real.sqrt n • packVecPair (C_hat n ω - C₂) (c_hat n ω - c₃))) i‖
  change ∑ i ∈ Finset.univ, f i ^ 2 ≤ (∑ i ∈ Finset.univ, f i) ^ 2
  have hf : ∀ i, 0 ≤ f i := fun _ ↦ norm_nonneg _
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 : 0 ≤ 2 * f a * ∑ x ∈ s, f x :=
      mul_nonneg (mul_nonneg zero_le_two (hf a)) (Finset.sum_nonneg fun _ _ ↦ hf _)
    linarith

end MethodOfMomentsSample

end Papers.arxiv_2508_02412
