module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Srivastava, Victor Jimenez-Fernandez,
   Louis Cattafesta, Scott Dawson, "Operator theoretic causality analysis of fluid flows using
   linearized dynamics", arXiv:2506.08118 (v3), https://arxiv.org/abs/2506.08118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2506_08118.LyapunovAndGraph

/-!
# Gramian Balancing, DMD Generator Error Bounds, and Couette Kinetic-Energy Inner Product

Formalization of balanced-truncation simultaneous congruence diagonalization (`sec:bt`),
first-order DMD continuous-time generator approximation and stability (`sec:causal-inference`), and
the planar Couette flow base profile and kinetic-energy inner product (`sec:resultsCouette`,
`eq:IP`) from `arXiv:2506.08118v3`.

## Main declarations

- `Papers.arxiv_2506_08118.exists_balancing_congruence`: simultaneous congruence diagonalization
  of two symmetric positive-definite Gramians $\mathsfbi{W}_c, \mathsfbi{W}_o$ with positive
  Hankel singular values $\sigma_i > 0$.
- `Papers.arxiv_2506_08118.norm_dmdGeneratorEst_sub_le`: first-order approximation bound
  $\|\mathsfbi{A}_{\mathrm{est}} - \mathsfbi{A}\| \le
  \|\Delta t\| \|\mathsfbi{A}\|^2 \exp(\|\Delta t\| \|\mathsfbi{A}\|)$.
- `Papers.arxiv_2506_08118.isHurwitzStable_dmdExampleOne`: Hurwitz stability of
  $\mathsfbi{A}^{(1)}$.
- `Papers.arxiv_2506_08118.isHurwitzStable_dmdExampleTwo`: Hurwitz stability of
  $\mathsfbi{A}^{(2)}$.
- `Papers.arxiv_2506_08118.couetteBaseVelocity`: laminar Couette velocity profile $U(y) = y$.
- `Papers.arxiv_2506_08118.couetteEnergyInnerProduct`: velocity-vorticity kinetic-energy
  inner product (`eq:IP`).
- `Papers.arxiv_2506_08118.couetteEnergyInnerProduct_eq_ibp`: integration-by-parts energy
  identity and non-negativity under wall Dirichlet boundary conditions.

## Source correspondence

- `sec:bt` (`main.tex`): balanced truncation coordinate transformation.
- `sec:causal-inference` (`eq:DMD`, `eq:exampleA`, `main.tex`): DMD generator estimate and
  stability.
- `sec:resultsCouette` (`eq:IP`, `main.tex`): Couette baseflow and kinetic-energy inner product.
-/

namespace Papers.arxiv_2506_08118

open Matrix NormedSpace MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator

public section

/-- Section 3.4 (`sec:bt`, `main.tex`): simultaneous congruence balancing
transformation: for any two symmetric positive-definite matrices $\mathsfbi{W}_c, \mathsfbi{W}_o \in
\mathbb{R}^{n \times n}$, there exist an invertible coordinate transformation $\mathsfbi{T}$ and
positive Hankel singular values $\sigma : n \to \mathbb{R}$ ($\forall i,\; 0 < \sigma_i$) such that
$\mathsfbi{T}\mathsfbi{W}_c\mathsfbi{T}^T = \mathrm{diagonal}(\sigma)$ and
$(\mathsfbi{T}^{-1})^T \mathsfbi{W}_o \mathsfbi{T}^{-1} = \mathrm{diagonal}(\sigma)$. -/
theorem exists_balancing_congruence {n : Type*} [Fintype n] [DecidableEq n]
    {Wc Wo : Matrix n n ℝ} (hWc : Wc.PosDef) (hWo : Wo.PosDef) :
    ∃ (T : Matrix n n ℝ) (σ : n → ℝ),
      IsUnit T ∧
      (∀ i : n, 0 < σ i) ∧
      T * Wc * Tᵀ = Matrix.diagonal σ ∧
      T⁻¹ᵀ * Wo * T⁻¹ = Matrix.diagonal σ := by
  let Uc : Matrix n n ℝ := (hWc.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let dc : n → ℝ := hWc.isHermitian.eigenvalues
  have hdc_pos : ∀ i : n, 0 < dc i := fun i ↦ hWc.eigenvalues_pos i
  have hUc_orth : Ucᵀ * Uc = 1 := by
    have h := Unitary.coe_star_mul_self hWc.isHermitian.eigenvectorUnitary
    simpa [Uc, Matrix.star_eq_conjTranspose] using h
  have hUc_orth' : Uc * Ucᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hWc.isHermitian.eigenvectorUnitary
    simpa [Uc, Matrix.star_eq_conjTranspose] using h
  have hWc_diag : Ucᵀ * Wc * Uc = Matrix.diagonal dc := by
    have h := hWc.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Uc, dc, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h
  let Lc : Matrix n n ℝ := Uc * Matrix.diagonal (fun i ↦ Real.sqrt (dc i))
  let LcInv : Matrix n n ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹) * Ucᵀ
  have hLc_inv : LcInv * Lc = 1 := by
    have hsqrt_ne : ∀ i : n, Real.sqrt (dc i) ≠ 0 :=
      fun i ↦ ne_of_gt (Real.sqrt_pos.mpr (hdc_pos i))
    calc
      LcInv * Lc = Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹) * (Ucᵀ * Uc) *
          Matrix.diagonal (fun i ↦ Real.sqrt (dc i)) := by
        simp only [Lc, LcInv, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹ * Real.sqrt (dc i)) := by
        rw [hUc_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [inv_mul_cancel₀ (hsqrt_ne i)]
        · simp [hij]
  have hLc_inv' : Lc * LcInv = 1 := by
    have hsqrt_ne : ∀ i : n, Real.sqrt (dc i) ≠ 0 :=
      fun i ↦ ne_of_gt (Real.sqrt_pos.mpr (hdc_pos i))
    calc
      Lc * LcInv = Uc * (Matrix.diagonal (fun i ↦ Real.sqrt (dc i)) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹)) * Ucᵀ := by
        simp only [Lc, LcInv, Matrix.mul_assoc]
      _ = Uc * Matrix.diagonal (fun i ↦ Real.sqrt (dc i) * (Real.sqrt (dc i))⁻¹) * Ucᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
      _ = Uc * Ucᵀ := by
        have hd1 : Matrix.diagonal (fun i : n ↦ Real.sqrt (dc i) * (Real.sqrt (dc i))⁻¹) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [mul_inv_cancel₀ (hsqrt_ne i)]
          · simp [hij]
        rw [hd1, Matrix.mul_one]
      _ = 1 := hUc_orth'
  have hLc_unit : IsUnit Lc := ⟨⟨Lc, LcInv, hLc_inv', hLc_inv⟩, rfl⟩
  have hWc_fac : Lc * Lcᵀ = Wc := by
    have hWc_eq : Wc = Uc * Matrix.diagonal dc * Ucᵀ := by
      calc
        Wc = (Uc * Ucᵀ) * Wc * (Uc * Ucᵀ) := by rw [hUc_orth', one_mul, mul_one]
        _ = Uc * (Ucᵀ * Wc * Uc) * Ucᵀ := by simp only [Matrix.mul_assoc]
        _ = Uc * Matrix.diagonal dc * Ucᵀ := by rw [hWc_diag]
    calc
      Lc * Lcᵀ = Uc * (Matrix.diagonal (fun i ↦ Real.sqrt (dc i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (dc i))) * Ucᵀ := by
        simp only [Lc, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Uc * Matrix.diagonal (fun i ↦ Real.sqrt (dc i) * Real.sqrt (dc i)) * Ucᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
      _ = Uc * Matrix.diagonal dc * Ucᵀ := by
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Real.mul_self_sqrt (le_of_lt (hdc_pos i))]
        · simp [hij]
      _ = Wc := hWc_eq.symm
  let H : Matrix n n ℝ := Lcᵀ * Wo * Lc
  have hH_posDef : H.PosDef := by
    have hH_symm : H.IsHermitian := by
      ext i j
      have hWoT : Woᵀ = Wo := hWo.isHermitian.eq
      have hsym : (Lcᵀ * Wo * Lc).IsSymm := by
        simp [Matrix.IsSymm, Matrix.transpose_mul, hWoT, Matrix.mul_assoc]
      have h := congrFun (congrFun hsym i) j
      simpa [H, Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_symm fun x hx ↦ ?_
    have hLcx_ne : Lc *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc
        x = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (LcInv * Lc) *ᵥ x := by rw [hLc_inv]
        _ = LcInv *ᵥ (Lc *ᵥ x) := (Matrix.mulVec_mulVec x LcInv Lc).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hquad : x ⬝ᵥ (H *ᵥ x) = (Lc *ᵥ x) ⬝ᵥ (Wo *ᵥ (Lc *ᵥ x)) := by
      dsimp [H]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simpa [hquad] using hWo.dotProduct_mulVec_pos hLcx_ne
  let Uh : Matrix n n ℝ := (hH_posDef.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let dh : n → ℝ := hH_posDef.isHermitian.eigenvalues
  have hdh_pos : ∀ i : n, 0 < dh i := fun i ↦ hH_posDef.eigenvalues_pos i
  have hUh_orth : Uhᵀ * Uh = 1 := by
    have h := Unitary.coe_star_mul_self hH_posDef.isHermitian.eigenvectorUnitary
    simpa [Uh, Matrix.star_eq_conjTranspose] using h
  have hUh_orth' : Uh * Uhᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH_posDef.isHermitian.eigenvectorUnitary
    simpa [Uh, Matrix.star_eq_conjTranspose] using h
  have hH_diag : Uhᵀ * H * Uh = Matrix.diagonal dh := by
    have h := hH_posDef.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Uh, dh, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h
  let σ : n → ℝ := fun i ↦ Real.sqrt (dh i)
  have hσ_pos : ∀ i : n, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hdh_pos i)
  let T : Matrix n n ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uhᵀ * LcInv
  let TInv : Matrix n n ℝ := Lc * Uh * Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  have hsqrtσ_ne : ∀ i : n, Real.sqrt (σ i) ≠ 0 :=
    fun i ↦ ne_of_gt (Real.sqrt_pos.mpr (hσ_pos i))
  have hTTInv : T * TInv = 1 := by
    calc
      T * TInv =
          Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uhᵀ * (LcInv * Lc) * Uh *
            Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) := by
        simp only [T, TInv, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (Uhᵀ * Uh) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) := by
        rw [hLc_inv, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (σ i) * (Real.sqrt (σ i))⁻¹) := by
        rw [hUh_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [mul_inv_cancel₀ (hsqrtσ_ne i)]
        · simp [hij]
  have hTInvT : TInv * T = 1 := by
    calc
      TInv * T =
          Lc * Uh * (Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) *
            Matrix.diagonal (fun i ↦ Real.sqrt (σ i))) * Uhᵀ * LcInv := by
        simp only [T, TInv, Matrix.mul_assoc]
      _ = Lc * (Uh * Uhᵀ) * LcInv := by
        have hd1 : Matrix.diagonal (fun i : n ↦ (Real.sqrt (σ i))⁻¹ * Real.sqrt (σ i)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [inv_mul_cancel₀ (hsqrtσ_ne i)]
          · simp [hij]
        rw [Matrix.diagonal_mul_diagonal, hd1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUh_orth', Matrix.mul_one, hLc_inv']
  have hT_unit : IsUnit T := ⟨⟨T, TInv, hTTInv, hTInvT⟩, rfl⟩
  have hT_inv_eq : T⁻¹ = TInv := Matrix.inv_eq_right_inv hTTInv
  have hLcInv_Wc : LcInv * Wc * LcInvᵀ = 1 := by
    calc
      LcInv * Wc * LcInvᵀ = (LcInv * Lc) * (Lcᵀ * LcInvᵀ) := by
        rw [← hWc_fac]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hLc_inv, ← Matrix.transpose_mul, hLc_inv, Matrix.transpose_one, mul_one]
  refine ⟨T, σ, hT_unit, hσ_pos, ?_, ?_⟩
  · calc
      T * Wc * Tᵀ =
          Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uhᵀ * (LcInv * Wc * LcInvᵀ) * Uh *
            Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) := by
        simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (Uhᵀ * Uh) *
            Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) := by
        rw [hLcInv_Wc, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (σ i) * Real.sqrt (σ i)) := by
        rw [hUh_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = Matrix.diagonal σ := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Real.mul_self_sqrt (le_of_lt (hσ_pos i))]
        · simp [hij]
  · rw [hT_inv_eq]
    calc
      TInvᵀ * Wo * TInv =
          Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) * (Uhᵀ * H * Uh) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) := by
        simp only [TInv, H, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹ * dh i * (Real.sqrt (σ i))⁻¹) := by
        rw [hH_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      _ = Matrix.diagonal σ := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          have hdh_eq : dh i = (Real.sqrt (σ i) ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt (hσ_pos i)), Real.sq_sqrt (le_of_lt (hdh_pos i))]
          rw [hdh_eq]
          field_simp [hsqrtσ_ne i]
          exact Real.sq_sqrt (le_of_lt (hσ_pos i))
        · simp [hij]

/-- Section 4 (`sec:causal-inference`, `eq:DMD`, `main.tex`): when $\mathsfbi{A}_{\mathrm{DMD}} =
\exp(\Delta t\,\mathsfbi{A})$ with $\Delta t \neq 0$, the first-order continuous-time generator
estimate $\mathsfbi{A}_{\mathrm{est}} = (\mathsfbi{A}_{\mathrm{DMD}} - \mathsfbi{I})/\Delta t$
approximates $\mathsfbi{A}$ to first order in $\Delta t$:
$\|\mathsfbi{A}_{\mathrm{est}} - \mathsfbi{A}\| \le
\|\Delta t\| \|\mathsfbi{A}\|^2 \exp(\|\Delta t\| \|\mathsfbi{A}\|)$. -/
theorem norm_dmdGeneratorEst_sub_le {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] (A : Matrix m m 𝕜) (X₁ X₂ : Matrix m N 𝕜) {dt : 𝕜}
    (hdt : dt ≠ 0) (hexact : X₂ = exp (dt • A) * X₁)
    (hsurj : Function.Surjective X₁.toEuclideanLin) :
    ‖dmdGeneratorEst X₁ X₂ dt - A‖ ≤ ‖dt‖ * ‖A‖ ^ 2 * Real.exp (‖dt‖ * ‖A‖) := by
  rw [dmdGeneratorEst_def, dmdOperator_eq_of_exact_snapshots (exp (dt • A)) X₁ X₂ hexact hsurj]
  have hsum : Summable (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ • (dt • A) ^ k) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖dt • A‖) fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      by_cases hm : Nonempty m
      · simp
      · have hEmp : IsEmpty m := not_nonempty_iff.mp hm
        simp [Subsingleton.elim (1 : Matrix m m 𝕜) 0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hkpos) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsplit := hsum.tsum_eq_zero_add
  have hsum1 : Summable (fun k : ℕ ↦ ((k + 1).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsplit2 := hsum1.tsum_eq_zero_add
  have hexp :
      exp (dt • A) =
        1 + dt • A + ∑' k : ℕ, ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := 𝕜)]
    dsimp only
    rw [hsplit, hsplit2]
    simp [add_assoc]
  have hrem :
      dt⁻¹ • (exp (dt • A) - 1) - A =
        dt⁻¹ • ∑' k : ℕ, ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2) := by
    rw [hexp]
    have hsub :
        1 + dt • A + (∑' k : ℕ, ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2)) - 1 =
          dt • A + ∑' k : ℕ, ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2) := by
      abel
    rw [hsub, smul_add, smul_smul, inv_mul_cancel₀ hdt, one_smul, add_sub_cancel_left]
  rw [hrem, norm_smul, norm_inv]
  have hsum2 : Summable (fun k : ℕ ↦ ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hmaj : Summable (fun k : ℕ ↦ (‖dt‖ * ‖A‖) ^ (k + 2) / (k.factorial : ℝ)) := by
    have h1 := Real.summable_pow_div_factorial (‖dt‖ * ‖A‖)
    have h2 :
        (fun k : ℕ ↦ (‖dt‖ * ‖A‖) ^ (k + 2) / (k.factorial : ℝ)) =
          fun k : ℕ ↦ (‖dt‖ * ‖A‖) ^ 2 * ((‖dt‖ * ‖A‖) ^ k / (k.factorial : ℝ)) := by
      ext k
      rw [pow_add]
      ring
    rw [h2]
    exact h1.mul_left _
  have htsum_norm :
      ‖∑' k : ℕ, ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2)‖ ≤
        ∑' k : ℕ, (‖dt‖ * ‖A‖) ^ (k + 2) / (k.factorial : ℝ) := by
    refine (norm_tsum_le_tsum_norm hsum2.norm).trans (hsum2.norm.tsum_le_tsum (fun k ↦ ?_) hmaj)
    rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
    have hpow_le : ‖(dt • A) ^ (k + 2)‖ ≤ (‖dt‖ * ‖A‖) ^ (k + 2) := by
      calc
        ‖(dt • A) ^ (k + 2)‖ ≤ ‖dt • A‖ ^ (k + 2) := norm_pow_le' _ (by omega)
        _ = (‖dt‖ * ‖A‖) ^ (k + 2) := by rw [norm_smul]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hinv_le : (((k + 2).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos hfac
    exact mul_le_mul hinv_le hpow_le (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hmaj_eq :
      (∑' k : ℕ, (‖dt‖ * ‖A‖) ^ (k + 2) / (k.factorial : ℝ)) =
        (‖dt‖ * ‖A‖) ^ 2 * Real.exp (‖dt‖ * ‖A‖) := by
    have h2 :
        (fun k : ℕ ↦ (‖dt‖ * ‖A‖) ^ (k + 2) / (k.factorial : ℝ)) =
          fun k : ℕ ↦ (‖dt‖ * ‖A‖) ^ 2 * ((‖dt‖ * ‖A‖) ^ k / (k.factorial : ℝ)) := by
      ext k
      rw [pow_add]
      ring
    rw [h2, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hdt_pos : 0 < ‖dt‖ := norm_pos_iff.mpr hdt
  calc
    ‖dt‖⁻¹ * ‖∑' k : ℕ, ((k + 2).factorial : 𝕜)⁻¹ • (dt • A) ^ (k + 2)‖ ≤
        ‖dt‖⁻¹ * ((‖dt‖ * ‖A‖) ^ 2 * Real.exp (‖dt‖ * ‖A‖)) := by
      gcongr
      exact htsum_norm.trans_eq hmaj_eq
    _ = ‖dt‖ * ‖A‖ ^ 2 * Real.exp (‖dt‖ * ‖A‖) := by
      have hdt_ne : ‖dt‖ ≠ 0 := ne_of_gt hdt_pos
      field_simp [hdt_ne]

/-- Section 4 (`sec:causal-inference`, `eq:exampleA`, `main.tex`): the first $3\times 3$ DMD
example matrix $\mathsfbi{A}^{(1)}$ is Hurwitz stable (with eigenvalues $-1, -2, -3$). -/
theorem isHurwitzStable_dmdExampleOne : dmdExampleOne.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.det_fin_three,
    dmdExampleOne_apply]
  norm_num

/-- Section 4 (`sec:causal-inference`, `eq:exampleA`, `main.tex`): the second $3\times 3$ DMD
example matrix $\mathsfbi{A}^{(2)}$ (with feedback $A^{(2)}_{31} = 0.5$) is Hurwitz stable. -/
theorem isHurwitzStable_dmdExampleTwo : dmdExampleTwo.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.det_fin_three,
    dmdExampleTwo_apply]
  norm_num

/-- Section 5 (`sec:resultsCouette`, `main.tex`): laminar planar Couette base velocity profile
$U(y) = y$ on $[-1, 1]$. -/
def couetteBaseVelocity (y : ℝ) : ℝ := y

theorem couetteBaseVelocity_properties :
    couetteBaseVelocity (-1) = -1 ∧
      couetteBaseVelocity 1 = 1 ∧
      (∀ y : ℝ, deriv couetteBaseVelocity y = 1) ∧
      (∀ y : ℝ, deriv (deriv couetteBaseVelocity) y = 0) := by
  refine ⟨rfl, rfl, fun y ↦ ?_, fun y ↦ ?_⟩
  · change deriv (id : ℝ → ℝ) y = 1
    simp
  · have h1 : deriv couetteBaseVelocity = fun _ : ℝ ↦ (1 : ℝ) := by
      ext x
      change deriv (id : ℝ → ℝ) x = 1
      simp
    rw [h1]
    simp

/-- Section 5 (`sec:resultsCouette`, `eq:IP`, `main.tex`): kinetic-energy inner product for
wall-normal
velocity and vorticity Fourier modes $(\hat{v}_1, \hat{\eta}_1)$ and $(\hat{v}_2, \hat{\eta}_2)$
on $[-1, 1]$ with horizontal wavenumber squared $k^2 = k_x^2 + k_z^2$:
$\langle (\hat{v}_1,\hat{\eta}_1), (\hat{v}_2,\hat{\eta}_2) \rangle =
\frac{1}{k^2} \int_{-1}^1 (-\overline{\hat{v}_1(y)} (\hat{v}_2''(y) - k^2 \hat{v}_2(y)) +
\overline{\hat{\eta}_1(y)} \hat{\eta}_2(y))\,dy$. -/
noncomputable def couetteEnergyInnerProduct (kx kz : ℝ)
    (v₁ η₁ v₂ ddv₂ η₂ : ℝ → ℂ) : ℂ :=
  ((1 / (kx ^ 2 + kz ^ 2) : ℝ) : ℂ) *
    ∫ y in (-1 : ℝ)..(1 : ℝ),
      (-star (v₁ y) * (ddv₂ y - (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * v₂ y)) + star (η₁ y) * η₂ y)

theorem couetteEnergyInnerProduct_def (kx kz : ℝ)
    (v₁ η₁ v₂ ddv₂ η₂ : ℝ → ℂ) :
    couetteEnergyInnerProduct kx kz v₁ η₁ v₂ ddv₂ η₂ =
      ((1 / (kx ^ 2 + kz ^ 2) : ℝ) : ℂ) *
        ∫ y in (-1 : ℝ)..(1 : ℝ),
          (-star (v₁ y) * (ddv₂ y - (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * v₂ y)) +
            star (η₁ y) * η₂ y) := by
  unfold couetteEnergyInnerProduct
  rfl

/-- Section 5 (`sec:resultsCouette`, `eq:IP`): integration by parts on $[-1, 1]$ with
no-slip/clamped wall boundary
conditions $\hat{v}_1(-1) = \hat{v}_1(1) = 0$ transforms `couetteEnergyInnerProduct` into the
manifestly Hermitian, positive-semidefinite energy form
$\frac{1}{k_x^2 + k_z^2} \int_{-1}^1 (\overline{\hat{v}_1'}\hat{v}_2' +
(k_x^2 + k_z^2)\overline{\hat{v}_1}\hat{v}_2 + \overline{\hat{\eta}_1}\hat{\eta}_2)\,dy$. -/
theorem couetteEnergyInnerProduct_eq_ibp (kx kz : ℝ)
    {v₁ dv₁ η₁ v₂ dv₂ ddv₂ η₂ : ℝ → ℂ}
    (hv₁_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v₁ (dv₁ y) y)
    (hdv₂_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dv₂ (ddv₂ y) y)
    (hdv₁_int : IntervalIntegrable dv₁ volume (-1) 1)
    (hddv₂_int : IntervalIntegrable ddv₂ volume (-1) 1)
    (hv₁_cont : ContinuousOn v₁ (Set.uIcc (-1 : ℝ) 1))
    (hv₂_cont : ContinuousOn v₂ (Set.uIcc (-1 : ℝ) 1))
    (hdv₂_cont : ContinuousOn dv₂ (Set.uIcc (-1 : ℝ) 1))
    (hη_int : IntervalIntegrable (fun y ↦ star (η₁ y) * η₂ y) volume (-1) 1)
    (hv₁_bc_neg : v₁ (-1) = 0) (hv₁_bc_pos : v₁ 1 = 0) :
    couetteEnergyInnerProduct kx kz v₁ η₁ v₂ ddv₂ η₂ =
      ((1 / (kx ^ 2 + kz ^ 2) : ℝ) : ℂ) *
        ∫ y in (-1 : ℝ)..(1 : ℝ),
          (star (dv₁ y) * dv₂ y + (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v₁ y) * v₂ y)) +
            star (η₁ y) * η₂ y) := by
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hstar_deriv :
      ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t ↦ star (v₁ t)) (star (dv₁ y)) y :=
    fun y hy ↦ conjL.hasFDerivAt.comp_hasDerivAt y (hv₁_deriv y hy)
  have hstar_dv₁_int : IntervalIntegrable (fun y ↦ star (dv₁ y)) volume (-1) 1 :=
    ⟨⟨conjL.continuous.comp_aestronglyMeasurable hdv₁_int.1.1,
      by simpa only [HasFiniteIntegral, ← ofReal_norm, norm_star] using hdv₁_int.1.2⟩,
     ⟨conjL.continuous.comp_aestronglyMeasurable hdv₁_int.2.1,
      by simpa only [HasFiniteIntegral, ← ofReal_norm, norm_star] using hdv₁_int.2.2⟩⟩
  have hibp := integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := fun t ↦ star (v₁ t)) (v := dv₂) (u' := fun t ↦ star (dv₁ t)) (v' := ddv₂)
    hstar_deriv hdv₂_deriv hstar_dv₁_int hddv₂_int
  have hbc : star (v₁ 1) * dv₂ 1 - star (v₁ (-1)) * dv₂ (-1) = 0 := by
    simp [hv₁_bc_pos, hv₁_bc_neg]
  rw [hbc, zero_sub] at hibp
  have hint_eq :
      (∫ y in (-1 : ℝ)..(1 : ℝ), -(star (v₁ y) * ddv₂ y)) =
        ∫ y in (-1 : ℝ)..(1 : ℝ), star (dv₁ y) * dv₂ y := by
    rw [intervalIntegral.integral_neg]
    linear_combination -hibp
  have hprod1 : IntervalIntegrable (fun y ↦ -(star (v₁ y) * ddv₂ y)) volume (-1) 1 :=
    (IntervalIntegrable.continuousOn_mul hddv₂_int (hv₁_cont.star)).neg
  have hprod2 : IntervalIntegrable (fun y ↦ star (dv₁ y) * dv₂ y) volume (-1) 1 :=
    IntervalIntegrable.mul_continuousOn hstar_dv₁_int hdv₂_cont
  have hrest_int :
      IntervalIntegrable
        (fun y ↦ (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v₁ y) * v₂ y)) + star (η₁ y) * η₂ y)
        volume (-1) 1 :=
    (((hv₁_cont.star.mul hv₂_cont).const_mul _).intervalIntegrable).add hη_int
  rw [couetteEnergyInnerProduct_def]
  congr 1
  simp only [add_assoc]
  have hrewrite :
      (fun y : ℝ ↦
        -star (v₁ y) * (ddv₂ y - (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * v₂ y)) + star (η₁ y) * η₂ y) =
      fun y : ℝ ↦
        -(star (v₁ y) * ddv₂ y) +
          ((((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v₁ y) * v₂ y)) + star (η₁ y) * η₂ y) := by
    ext y
    ring
  rw [hrewrite, intervalIntegral.integral_add hprod1 hrest_int, hint_eq,
    intervalIntegral.integral_add hprod2 hrest_int]

/-- Section 5 (`sec:resultsCouette`, `eq:IP`): for nonzero horizontal wavenumber
($k_x^2 + k_z^2 > 0$) and wall-vanishing
velocity perturbation $\hat{v}(\pm 1) = 0$, the diagonal kinetic-energy inner product
$\langle (\hat{v}, \hat{\eta}), (\hat{v}, \hat{\eta}) \rangle$ has non-negative real part. -/
theorem couetteEnergyInnerProduct_re_nonneg {kx kz : ℝ} (hk : 0 < kx ^ 2 + kz ^ 2)
    {v dv ddv η : ℝ → ℂ}
    (hv_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v (dv y) y)
    (hdv_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dv (ddv y) y)
    (hdv_int : IntervalIntegrable dv volume (-1) 1)
    (hddv_int : IntervalIntegrable ddv volume (-1) 1)
    (hv_cont : ContinuousOn v (Set.uIcc (-1 : ℝ) 1))
    (hdv_cont : ContinuousOn dv (Set.uIcc (-1 : ℝ) 1))
    (hη_int : IntervalIntegrable (fun y ↦ star (η y) * η y) volume (-1) 1)
    (hv_bc_neg : v (-1) = 0) (hv_bc_pos : v 1 = 0) :
    0 ≤ (couetteEnergyInnerProduct kx kz v η v ddv η).re := by
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  rw [couetteEnergyInnerProduct_eq_ibp kx kz hv_deriv hdv_deriv hdv_int hddv_int
    hv_cont hv_cont hdv_cont hη_int hv_bc_neg hv_bc_pos]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
  refine mul_nonneg (one_div_nonneg.mpr (le_of_lt hk)) ?_
  have hstar_dv_int : IntervalIntegrable (fun y ↦ star (dv y)) volume (-1) 1 :=
    ⟨⟨conjL.continuous.comp_aestronglyMeasurable hdv_int.1.1,
      by simpa only [HasFiniteIntegral, ← ofReal_norm, norm_star] using hdv_int.1.2⟩,
     ⟨conjL.continuous.comp_aestronglyMeasurable hdv_int.2.1,
      by simpa only [HasFiniteIntegral, ← ofReal_norm, norm_star] using hdv_int.2.2⟩⟩
  have hprod2 : IntervalIntegrable (fun y ↦ star (dv y) * dv y) volume (-1) 1 :=
    IntervalIntegrable.mul_continuousOn hstar_dv_int hdv_cont
  have hrest :
      IntervalIntegrable
        (fun y ↦ (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v y) * v y)) + star (η y) * η y)
        volume (-1) 1 :=
    (((hv_cont.star.mul hv_cont).const_mul _).intervalIntegrable).add hη_int
  have hsum_int :
      IntervalIntegrable
        (fun y ↦
          star (dv y) * dv y + (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v y) * v y)) +
            star (η y) * η y)
        volume (-1) 1 := by
    simpa only [add_assoc] using hprod2.add hrest
  have hre_int :
      (∫ y in (-1 : ℝ)..(1 : ℝ),
        (star (dv y) * dv y + (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v y) * v y)) +
          star (η y) * η y)).re =
      ∫ y in (-1 : ℝ)..(1 : ℝ),
        (star (dv y) * dv y + (((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * (star (v y) * v y)) +
          star (η y) * η y).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hsum_int).symm
  rw [hre_int]
  refine integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun y _ ↦ ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  have h1 : 0 ≤ (dv y).re * (dv y).re - -(dv y).im * (dv y).im := by
    ring_nf
    positivity
  have h2 : 0 ≤ (v y).re * (v y).re - -(v y).im * (v y).im := by
    ring_nf
    positivity
  have h3 : 0 ≤ (η y).re * (η y).re - -(η y).im * (η y).im := by
    ring_nf
    positivity
  nlinarith

end

end Papers.arxiv_2506_08118
