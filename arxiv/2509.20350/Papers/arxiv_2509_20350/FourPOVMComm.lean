module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.MatrixRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Error Near-Commutation for Four-Outcome POVMs (`arXiv:2509.20350`)

This module establishes a linear-error commutator bound for any four-element POVM decomposition
`A + B + C + D = 1` whose two marginal sums `A + B` and `A + C` are `δ`-close in normalized
Frobenius norm to orthogonal projectors `P` and `Q`:

* `normFrob_proj_mul_psd_mul_proj_sq_le`: `‖U M V‖_2² ≤ ‖U M U‖_2 · ‖V M V‖_2` for `0 ≤ M ≤ 1`
  and projectors `U, V`.
* `four_povm_projector_comm_bound`: `‖[P, Q]‖_2 ≤ 46 δ`.
* `four_povm_marginals_comm_bound`: `‖[(A + B) - (C + D), (A + C) - (B + D)]‖_2 ≤ 200 δ`.

This provides the exact linear-error commutation step used in the 2-out-of-`n` CHSH, Magic
Square, and 2-out-of-`n` Magic Square rigidity proofs.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

section FourPOVMComm

variable {ι : Type*}

/-- Helper: every orthogonal projector is positive semidefinite. -/
private theorem isProjector_posSemidef [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) : P.PosSemidef := by
  have heq : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.mul_self]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self P

/-- Cauchy–Schwarz sandwich inequality for a PSD contraction `M` and orthogonal projectors `U, V`:
`‖U M V‖_2² ≤ ‖U M U‖_2 · ‖V M V‖_2`. -/
theorem normFrob_proj_mul_psd_mul_proj_sq_le [Fintype ι] [DecidableEq ι]
    {M U V : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hU : IsProjector U) (hV : IsProjector V) :
    normFrob (U * M * V) ^ 2 ≤ normFrob (U * M * U) * normFrob (V * M * V) := by
  set R := CFC.sqrt M
  have hRo : IsObservable R := isObservable_sqrt_of_posSemidef_le_one hM0 hM1
  have hR2 : R * R = M := CFC.sqrt_mul_sqrt_self M hM0.nonneg
  have hRU_herm : (R * U * R).IsHermitian := by
    change (R * U * R)ᴴ = R * U * R
    simp only [conjTranspose_mul, hRo.isHermitian.eq, hU.isHermitian.eq, Matrix.mul_assoc]
  have hRV_herm : (R * V * R).IsHermitian := by
    change (R * V * R)ᴴ = R * V * R
    simp only [conjTranspose_mul, hRo.isHermitian.eq, hV.isHermitian.eq, Matrix.mul_assoc]
  have hUMV_sq : normFrob (U * M * V) ^ 2 = (hsInner (R * U * R) (R * V * R)).re := by
    rw [normFrob_sq, hsInner_eq, hsInner_eq, hRU_herm.eq, conjTranspose_mul, conjTranspose_mul,
      hU.isHermitian.eq, hV.isHermitian.eq, hM0.isHermitian.eq]
    congr 1
    calc normTrace (V * (M * U) * (U * M * V))
        = normTrace (V * M * (U * U) * M * V) := by simp only [Matrix.mul_assoc]
      _ = normTrace (V * (M * U * M * V)) := by rw [hU.mul_self]; simp only [Matrix.mul_assoc]
      _ = normTrace (M * U * M * (V * V)) := by
          rw [normTrace_mul_comm V]; simp only [Matrix.mul_assoc]
      _ = normTrace ((R * R) * U * (R * R) * V) := by rw [hV.mul_self, hR2]
      _ = normTrace (R * (R * U * R * (R * V))) := by simp only [Matrix.mul_assoc]
      _ = normTrace (R * U * R * (R * V * R)) := by
          rw [normTrace_mul_comm R]; simp only [Matrix.mul_assoc]
  have hRUR_eq (W : Matrix ι ι ℂ) (hW : IsProjector W) :
      normFrob (R * W * R) = normFrob (W * M * W) := by
    rw [← sq_eq_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_sq, normFrob_sq,
      hsInner_eq, hsInner_eq]
    have h1 : (R * W * R)ᴴ = R * W * R := by
      simp only [conjTranspose_mul, hRo.isHermitian.eq, hW.isHermitian.eq, Matrix.mul_assoc]
    have h2 : (W * M * W)ᴴ = W * M * W := by
      simp only [conjTranspose_mul, hW.isHermitian.eq, hM0.isHermitian.eq, Matrix.mul_assoc]
    rw [h1, h2]
    congr 1
    calc normTrace (R * W * R * (R * W * R))
        = normTrace (R * (W * (R * R) * W * R)) := by simp only [Matrix.mul_assoc]
      _ = normTrace ((W * (R * R) * W * R) * R) := normTrace_mul_comm R _
      _ = normTrace (W * (R * R) * W * (R * R)) := by rw [Matrix.mul_assoc (W * (R * R) * W) R R]
      _ = normTrace (W * M * W * M) := by rw [hR2]
      _ = normTrace ((W * W) * M * W * M) := by rw [hW.mul_self]
      _ = normTrace (W * (W * M * W * M)) := by simp only [Matrix.mul_assoc]
      _ = normTrace ((W * M * W * M) * W) := normTrace_mul_comm W _
      _ = normTrace (W * M * (W * W) * M * W) := by rw [hW.mul_self]
      _ = normTrace ((W * M * W) * (W * M * W)) := by simp only [Matrix.mul_assoc]
  rw [hUMV_sq, ← hRUR_eq U hU, ← hRUR_eq V hV]
  exact (le_abs_self _).trans (re_hsInner_le _ _)

/-- Helper: if `0 ≤ M ≤ N` (i.e., `M` and `N - M` are PSD), then `normFrob M ≤ normFrob N`. -/
private theorem normFrob_le_of_posSemidef_sub [Fintype ι]
    {M N : Matrix ι ι ℂ} (hM : M.PosSemidef) (hNM : (N - M).PosSemidef) :
    normFrob M ≤ normFrob N := by
  have heq : N = M + (N - M) := by abel
  rw [heq]
  exact normFrob_le_normFrob_add_of_posSemidef hM hNM

/-- Helper: spectral splitting of `H = P Q P` at threshold `1/2` (either `≥ 1/2` or `> 1/2`),
with respect to a chosen Hermiticity proof `hH : (P * Q * P).IsHermitian`. -/
private theorem projector_half_split [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : IsProjector P) (hQ : IsProjector Q)
    (hH : (P * Q * P).IsHermitian) (strict : Bool) :
    ∃ E₁ E₂ : Matrix ι ι ℂ,
      let W : Matrix ι ι ℂ := ↑hH.eigenvectorUnitary
      let lam : ι → ℝ := hH.eigenvalues
      let pred : ℝ → Prop := fun r => if strict then (1 / 2 : ℝ) < r else (1 / 2 : ℝ) ≤ r
      IsProjector E₁ ∧ IsProjector E₂ ∧
      E₁ + E₂ = P ∧
      P * E₁ = E₁ ∧ E₁ * P = E₁ ∧ P * E₂ = E₂ ∧ E₂ * P = E₂ ∧
      E₁ * (P * Q * P) = (P * Q * P) * E₁ ∧ E₂ * (P * Q * P) = (P * Q * P) * E₂ ∧
      ((2 : ℂ) • (E₁ * (P * Q * P - P * Q * P * (P * Q * P)) * E₁) -
        E₁ * (P * (1 - Q) * P) * E₁).PosSemidef ∧
      ((2 : ℂ) • (E₂ * (P * Q * P - P * Q * P * (P * Q * P)) * E₂) -
        E₂ * (P * Q * P) * E₂).PosSemidef ∧
      (∀ i, ¬ pred (lam i) → ∀ j, (Wᴴ * E₁ * W) i j = 0) ∧
      (∀ i, pred (lam i) → ∀ j, (Wᴴ * E₂ * W) i j = 0) := by
  classical
  set H := P * Q * P
  set W : Matrix ι ι ℂ := ↑hH.eigenvectorUnitary
  set lam : ι → ℝ := hH.eigenvalues
  set pred : ℝ → Prop := fun r => if strict then (1 / 2 : ℝ) < r else (1 / 2 : ℝ) ≤ r
  let chi : ι → ℂ := fun i => if pred (lam i) then (1 : ℂ) else 0
  set D : Matrix ι ι ℂ := diagonal chi
  set E₁ : Matrix ι ι ℂ := W * D * Wᴴ
  set E₂ : Matrix ι ι ℂ := P - E₁
  have hW : W ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.property
  have hWW : W * Wᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW
  have hWHW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
  have hspec : H = W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hH.spectral_theorem
  have hdiag_eq (f g : ι → ℂ) (h : ∀ j, f j = g j) :
      W * diagonal f * Wᴴ = W * diagonal g * Wᴴ := by
    rw [funext h]
  have hdiag_mul (f g : ι → ℂ) :
      (W * diagonal f * Wᴴ) * (W * diagonal g * Wᴴ) = W * diagonal (fun j => f j * g j) * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul, ← Matrix.mul_assoc (diagonal f),
      diagonal_mul_diagonal]
  have hdiag_sub (f g : ι → ℂ) :
      W * diagonal f * Wᴴ - W * diagonal g * Wᴴ = W * diagonal (fun j => f j - g j) * Wᴴ := by
    rw [← sub_mul, ← mul_sub]
    congr 2; ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.sub_apply, diagonal_apply_eq]
    · simp only [Matrix.sub_apply, diagonal_apply_ne _ hab, sub_zero]
  have hdiag_smul (c : ℂ) (f : ι → ℂ) :
      c • (W * diagonal f * Wᴴ) = W * diagonal (fun j => c * f j) * Wᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    · simp only [Matrix.smul_apply, diagonal_apply_ne _ hab, smul_zero]
  have hH_psd : H.PosSemidef := by
    simpa only [H, hP.isHermitian.eq] using (isProjector_posSemidef hQ).mul_mul_conjTranspose_same P
  have h1subH_psd : (1 - H).PosSemidef := by
    have h1 : (1 - P).PosSemidef := isProjector_posSemidef hP.one_sub
    have h2 : (P * (1 - Q) * P).PosSemidef := by
      simpa only [hP.isHermitian.eq] using
        (isProjector_posSemidef hQ.one_sub).mul_mul_conjTranspose_same P
    have heq : 1 - H = (1 - P) + P * (1 - Q) * P := by
      simp only [H, mul_sub, sub_mul, Matrix.mul_one, hP.mul_self]; abel
    rw [heq]; exact h1.add h2
  have hlam_bounds (i : ι) : 0 ≤ lam i ∧ lam i ≤ 1 := by
    refine ⟨hH_psd.eigenvalues_nonneg i, ?_⟩
    have hpsd : (Wᴴ * (1 - H) * W).PosSemidef := by
      simpa only [conjTranspose_conjTranspose] using h1subH_psd.mul_mul_conjTranspose_same Wᴴ
    have hdiag : Wᴴ * (1 - H) * W = diagonal (fun j => ((1 - lam j : ℝ) : ℂ)) := by
      rw [mul_sub, sub_mul, Matrix.mul_one, hWHW, hspec]
      have h1 : Wᴴ * (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) * W =
          diagonal (fun j => (lam j : ℂ)) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul,
          Matrix.mul_one]
      rw [h1]; ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hdiag] at hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
    have hval : (star (Pi.single i (1 : ℂ)) ⬝ᵥ
        (diagonal (fun j => ((1 - lam j : ℝ) : ℂ)) *ᵥ Pi.single i 1)).re = 1 - lam i := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_one, one_mul, mul_one,
        Complex.ofReal_re]
    have hre := (Complex.nonneg_iff.mp hnn).1
    rw [hval] at hre; linarith
  have hpred_pos (i : ι) (hi : pred (lam i)) : 0 < lam i := by
    dsimp only [pred] at hi
    split_ifs at hi <;> linarith
  have hE1_proj : IsProjector E₁ := by
    refine ⟨?_, ?_⟩
    · change (W * D * Wᴴ)ᴴ = W * D * Wᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
      have hDh : Dᴴ = D := by
        ext a b; by_cases hab : a = b
        · subst hab; simp only [D, chi, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
        · simp [D, conjTranspose_apply, diagonal_apply_ne, hab, Ne.symm hab]
      rw [hDh]
    · simp only [E₁, D, hdiag_mul]
      exact hdiag_eq _ _ fun j => by simp only [chi]; split_ifs <;> simp
  have hPE1 : P * E₁ = E₁ := by
    let fInv : ι → ℂ := fun i => if pred (lam i) then ((lam i : ℝ) : ℂ)⁻¹ else 0
    have hHD : H * (W * diagonal fInv * Wᴴ) = E₁ := by
      rw [hspec, hdiag_mul]
      refine hdiag_eq _ _ fun j => ?_
      simp only [fInv, chi]
      by_cases hj : pred (lam j)
      · have hne : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpred_pos j hj).ne'
        simp [hj, mul_inv_cancel₀ hne]
      · simp [hj]
    have hPH : P * H = H := by simp only [H, ← Matrix.mul_assoc, hP.mul_self]
    rw [← hHD, ← Matrix.mul_assoc, hPH]
  have hE1P : E₁ * P = E₁ := by
    have h := congrArg Matrix.conjTranspose hPE1
    rw [conjTranspose_mul, hE1_proj.isHermitian.eq, hP.isHermitian.eq] at h
    exact h
  have hE2_proj : IsProjector E₂ := by
    refine ⟨hP.isHermitian.sub hE1_proj.isHermitian, ?_⟩
    simp only [E₂, mul_sub, sub_mul, hP.mul_self, hPE1, hE1P, hE1_proj.mul_self]; abel
  have hPE2 : P * E₂ = E₂ := by simp only [E₂, mul_sub, hP.mul_self, hPE1]
  have hE2P : E₂ * P = E₂ := by simp only [E₂, sub_mul, hP.mul_self, hE1P]
  have hE1H_eq : E₁ * H = W * diagonal (fun j => chi j * (lam j : ℂ)) * Wᴴ := by
    rw [hspec]; exact hdiag_mul chi (fun j => (lam j : ℂ))
  have hHE1_eq : H * E₁ = W * diagonal (fun j => chi j * (lam j : ℂ)) * Wᴴ := by
    rw [hspec, hdiag_mul]; exact hdiag_eq _ _ fun j => by ring
  have hE1H : E₁ * H = H * E₁ := hE1H_eq.trans hHE1_eq.symm
  have hPH : P * H = H := by simp only [H, ← Matrix.mul_assoc, hP.mul_self]
  have hHP : H * P = H := by simp only [H, Matrix.mul_assoc, hP.mul_self]
  have hE2H : E₂ * H = H * E₂ := by simp only [E₂, sub_mul, mul_sub, hPH, hHP, hE1H]
  have hH2 : H * H = W * diagonal (fun j => (lam j : ℂ) * (lam j : ℂ)) * Wᴴ := by
    rw [hspec]; exact hdiag_mul _ _
  have hHmH2 : H - H * H =
    W * diagonal (fun j => (lam j : ℂ) - (lam j : ℂ) * (lam j : ℂ)) * Wᴴ := by
    rw [hH2, hspec]; exact hdiag_sub _ _
  have hpsd1 : ((2 : ℂ) • (E₁ * (H - H * H) * E₁) - E₁ * (P * (1 - Q) * P) * E₁).PosSemidef := by
    have hPQ'P : E₁ * (P * (1 - Q) * P) * E₁ = E₁ - E₁ * H := by
      have h1 : P * (1 - Q) * P = P - H := by
        simp only [H, mul_sub, sub_mul, Matrix.mul_one, hP.mul_self]
      rw [h1, mul_sub, sub_mul, hE1P, hE1_proj.mul_self, hE1H, Matrix.mul_assoc H E₁ E₁,
        hE1_proj.mul_self]
    have hE1Hm : E₁ * (H - H * H) * E₁ =
        W * diagonal (fun j => chi j * ((lam j : ℂ) - (lam j : ℂ) * (lam j : ℂ)) * chi j) *
          Wᴴ := by
      rw [hHmH2, show E₁ = W * diagonal chi * Wᴴ from rfl, hdiag_mul, hdiag_mul]
    have hdiff : (2 : ℂ) • (E₁ * (H - H * H) * E₁) - E₁ * (P * (1 - Q) * P) * E₁ =
        W * diagonal (fun i => if pred (lam i) then
          (((2 * lam i - 1) * (1 - lam i) : ℝ) : ℂ) else 0) * Wᴴ := by
      rw [hE1Hm, hPQ'P, hE1H_eq, show E₁ = W * diagonal chi * Wᴴ from rfl, hdiag_smul, hdiag_sub,
        hdiag_sub]
      exact hdiag_eq _ _ fun j => by simp only [chi]; split_ifs <;> (push_cast; ring)
    rw [hdiff]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same W
    change (0 : ℂ) ≤ _
    split_ifs with hi
    · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      have hge : (1 / 2 : ℝ) ≤ lam i := by
        dsimp only [pred] at hi; split_ifs at hi <;> linarith
      exact ⟨mul_nonneg (by linarith) (by linarith [(hlam_bounds i).2]), rfl⟩
    · exact le_rfl
  have hpsd2 : ((2 : ℂ) • (E₂ * (H - H * H) * E₂) - E₂ * H * E₂).PosSemidef := by
    have hE2H_eq : E₂ * H * E₂ =
        W * diagonal (fun j => (lam j : ℂ) - chi j * (lam j : ℂ)) * Wᴴ := by
      have h1 : E₂ * H * E₂ = H - E₁ * H := by
        rw [hE2H, Matrix.mul_assoc, hE2_proj.mul_self]
        simp only [E₂, mul_sub, hHP, hE1H]
      rw [h1, hE1H_eq, hspec]; exact hdiag_sub _ _
    have hE2Hm : E₂ * (H - H * H) * E₂ =
        W * diagonal (fun j => ((lam j : ℂ) - (lam j : ℂ) * (lam j : ℂ)) -
          chi j * ((lam j : ℂ) - (lam j : ℂ) * (lam j : ℂ))) * Wᴴ := by
      have h1 : E₂ * (H - H * H) * E₂ = (H - H * H) - E₁ * (H - H * H) := by
        have hc : E₂ * (H - H * H) = (H - H * H) * E₂ := by
          calc E₂ * (H - H * H) = E₂ * H - E₂ * H * H := by simp only [mul_sub, Matrix.mul_assoc]
            _ = H * E₂ - H * E₂ * H := by rw [hE2H]
            _ = H * E₂ - H * (H * E₂) := by rw [Matrix.mul_assoc H E₂ H, hE2H]
            _ = (H - H * H) * E₂ := by simp only [sub_mul, Matrix.mul_assoc]
        have hE1HH : E₁ * (H * H) = H * H * E₁ := by
          calc E₁ * (H * H) = (E₁ * H) * H := (Matrix.mul_assoc _ _ _).symm
            _ = (H * E₁) * H := by rw [hE1H]
            _ = H * (E₁ * H) := Matrix.mul_assoc _ _ _
            _ = H * (H * E₁) := by rw [hE1H]
            _ = H * H * E₁ := (Matrix.mul_assoc _ _ _).symm
        have hHmP : (H - H * H) * P = H - H * H := by
          rw [sub_mul, hHP, Matrix.mul_assoc H H P, hHP]
        have hHmE1 : (H - H * H) * E₁ = E₁ * (H - H * H) := by
          rw [sub_mul, mul_sub, ← hE1H, ← hE1HH]
        calc E₂ * (H - H * H) * E₂ = (H - H * H) * (E₂ * E₂) := by rw [hc, Matrix.mul_assoc]
          _ = (H - H * H) * (P - E₁) := by rw [hE2_proj.mul_self]
          _ = (H - H * H) * P - (H - H * H) * E₁ := by rw [mul_sub]
          _ = (H - H * H) - E₁ * (H - H * H) := by rw [hHmP, hHmE1]
      have hE1_sub : E₁ * (H - H * H) =
          W * diagonal (fun j => chi j * ((lam j : ℂ) - (lam j : ℂ) * (lam j : ℂ))) * Wᴴ := by
        rw [hHmH2, show E₁ = W * diagonal chi * Wᴴ from rfl]; exact hdiag_mul _ _
      rw [h1, hE1_sub, hHmH2]; exact hdiag_sub _ _
    have hdiff : (2 : ℂ) • (E₂ * (H - H * H) * E₂) - E₂ * H * E₂ =
        W * diagonal (fun i => if pred (lam i) then 0 else
          ((lam i * (1 - 2 * lam i) : ℝ) : ℂ)) * Wᴴ := by
      rw [hE2Hm, hE2H_eq, hdiag_smul, hdiag_sub]
      exact hdiag_eq _ _ fun j => by simp only [chi]; split_ifs <;> (push_cast; ring)
    rw [hdiff]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same W
    change (0 : ℂ) ≤ _
    split_ifs with hi
    · exact le_rfl
    · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      have hle : lam i ≤ 1 / 2 := by
        dsimp only [pred] at hi; split_ifs at hi <;> linarith
      exact ⟨mul_nonneg (hlam_bounds i).1 (by linarith), rfl⟩
  refine ⟨E₁, E₂, hE1_proj, hE2_proj, by simp only [E₂]; abel, hPE1, hE1P, hPE2, hE2P, hE1H,
    hE2H, hpsd1, hpsd2, ?_, ?_⟩
  · intro i hi j
    have hD : Wᴴ * E₁ * W = D := by
      simp only [E₁, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul, Matrix.mul_one]
    rw [hD]; by_cases hij : i = j
    · subst hij; simp [D, chi, hi]
    · simp [D, diagonal_apply_ne, hij]
  · intro i hi j
    have hE1E2 : E₁ * E₂ = 0 := by simp only [E₂, mul_sub, hE1P, hE1_proj.mul_self, sub_self]
    have h0 : Wᴴ * (E₁ * E₂) * W = 0 := by rw [hE1E2, Matrix.mul_zero, Matrix.zero_mul]
    have h1 : Wᴴ * (E₁ * E₂) * W = D * (Wᴴ * E₂ * W) := by
      simp only [E₁, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul]
    have hij := congrFun (congrFun (h1.symm.trans h0) i) j
    simpa [D, chi, diagonal_mul, hi] using hij

/-- Helper: joint spectral block decomposition of `X = P Q (1 - P)` into two cross-diagonal
blocks `E₁ X F₂` and `E₂ X F₁` whose complementary blocks `E₁ X F₁` and `E₂ X F₂` vanish and
which enjoy Loewner domination of `Q` and `1 - Q`. -/
private theorem projector_cross_split [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : IsProjector P) (hQ : IsProjector Q) :
    ∃ E₁ E₂ F₁ F₂ : Matrix ι ι ℂ,
      IsProjector E₁ ∧ IsProjector E₂ ∧ IsProjector F₁ ∧ IsProjector F₂ ∧
      E₁ + E₂ = P ∧ F₁ + F₂ = 1 - P ∧
      P * E₁ = E₁ ∧ E₁ * P = E₁ ∧ P * E₂ = E₂ ∧ E₂ * P = E₂ ∧
      (1 - P) * F₁ = F₁ ∧ F₁ * (1 - P) = F₁ ∧ (1 - P) * F₂ = F₂ ∧ F₂ * (1 - P) = F₂ ∧
      E₁ * (P * Q * (1 - P)) * F₁ = 0 ∧
      E₂ * (P * Q * (1 - P)) * F₂ = 0 ∧
      ((2 : ℂ) • (E₁ * (P * Q * P - P * Q * P * (P * Q * P)) * E₁) -
        E₁ * (P * (1 - Q) * P) * E₁).PosSemidef ∧
      ((2 : ℂ) • (E₂ * (P * Q * P - P * Q * P * (P * Q * P)) * E₂) -
        E₂ * (P * Q * P) * E₂).PosSemidef ∧
      ((2 : ℂ) • (F₁ * ((1 - P) * Q * (1 - P) -
          (1 - P) * Q * (1 - P) * ((1 - P) * Q * (1 - P))) * F₁) -
        F₁ * ((1 - P) * (1 - Q) * (1 - P)) * F₁).PosSemidef ∧
      ((2 : ℂ) • (F₂ * ((1 - P) * Q * (1 - P) -
          (1 - P) * Q * (1 - P) * ((1 - P) * Q * (1 - P))) * F₂) -
        F₂ * ((1 - P) * Q * (1 - P)) * F₂).PosSemidef := by
  classical
  set P' := 1 - P
  have hP' : IsProjector P' := hP.one_sub
  set H := P * Q * P
  set K := P' * Q * P'
  set X := P * Q * P'
  have hHh : H.IsHermitian := by
    change (P * Q * P)ᴴ = P * Q * P
    simp only [conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq, Matrix.mul_assoc]
  have hKh : K.IsHermitian := by
    change (P' * Q * P')ᴴ = P' * Q * P'
    simp only [conjTranspose_mul, hP'.isHermitian.eq, hQ.isHermitian.eq, Matrix.mul_assoc]
  obtain ⟨E₁, E₂, hE1, hE2, hEsum, hPE1, hE1P, hPE2, hE2P, hE1H, hE2H, hE1_psd, hE2_psd,
    hW_E1_zero, hW_E2_zero⟩ := projector_half_split hP hQ hHh false
  obtain ⟨F₁, F₂, hF1, hF2, hFsum, hP'F1, hF1P', hP'F2, hF2P', hF1K, hF2K, hF1_psd, hF2_psd,
    hW'_F1_zero, hW'_F2_zero⟩ := projector_half_split hP' hQ hKh true
  set W : Matrix ι ι ℂ := ↑hHh.eigenvectorUnitary
  set lam : ι → ℝ := hHh.eigenvalues
  set W' : Matrix ι ι ℂ := ↑hKh.eigenvectorUnitary
  set lam' : ι → ℝ := hKh.eigenvalues
  have hWW : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using
      (mem_unitaryGroup_iff).mp hHh.eigenvectorUnitary.property
  have hWHW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using
      (mem_unitaryGroup_iff').mp hHh.eigenvectorUnitary.property
  have hW'W' : W' * W'ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using
      (mem_unitaryGroup_iff).mp hKh.eigenvectorUnitary.property
  have hW'HW' : W'ᴴ * W' = 1 := by
    simpa only [star_eq_conjTranspose] using
      (mem_unitaryGroup_iff').mp hKh.eigenvectorUnitary.property
  have hHX_XK : H * X + X * K = X := by
    have h1 : H * X = P * Q * P * Q * P' := by
      simp only [H, X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P, hP.mul_self]
    have h2 : X * K = P * Q * P' * Q * P' := by
      simp only [K, X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc P' P', hP'.mul_self]
    rw [h1, h2]
    calc P * Q * P * Q * P' + P * Q * P' * Q * P'
        = P * Q * (P + P') * Q * P' := by simp only [mul_add, add_mul, Matrix.mul_assoc]
      _ = P * (Q * Q) * P' := by
          have : P + P' = 1 := by simp only [P']; abel
          rw [this, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hQ.mul_self]
  have hspecH : Wᴴ * H * W = diagonal (fun i => (lam i : ℂ)) := by
    have hs : H = W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        star_eq_conjTranspose] using hHh.spectral_theorem
    rw [hs]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul, Matrix.mul_one]
  have hspecK : W'ᴴ * K * W' = diagonal (fun i => (lam' i : ℂ)) := by
    have hs : K = W' * diagonal (fun i => (lam' i : ℂ)) * W'ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        star_eq_conjTranspose] using hKh.spectral_theorem
    rw [hs]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W'ᴴ W', hW'HW', Matrix.one_mul, Matrix.mul_one]
  have hcross_eq (U V : Matrix ι ι ℂ) (hUH : U * H = H * U) (hVK : V * K = K * V) :
      ∀ i j, (((lam i + lam' j - 1 : ℝ) : ℂ)) * (Wᴴ * (U * X * V) * W') i j = 0 := by
    intro i j
    set Z := Wᴴ * (U * X * V) * W'
    have hHZ : diagonal (fun a => (lam a : ℂ)) * Z + Z * diagonal (fun b => (lam' b : ℂ)) = Z := by
      have hL : diagonal (fun a => (lam a : ℂ)) * Z = Wᴴ * (U * (H * X) * V) * W' := by
        rw [← hspecH]; simp only [Z, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul, ← Matrix.mul_assoc H U, ← hUH]
        simp only [Matrix.mul_assoc]
      have hR : Z * diagonal (fun b => (lam' b : ℂ)) = Wᴴ * (U * (X * K) * V) * W' := by
        rw [← hspecK]; simp only [Z, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc W' W'ᴴ, hW'W', Matrix.one_mul, ← Matrix.mul_assoc V K, hVK]
        simp only [Matrix.mul_assoc]
      rw [hL, hR]
      calc Wᴴ * (U * (H * X) * V) * W' + Wᴴ * (U * (X * K) * V) * W'
          = Wᴴ * (U * (H * X + X * K) * V) * W' := by simp only [mul_add, add_mul]
        _ = Z := by rw [hHX_XK]
    have hij := congrFun (congrFun hHZ i) j
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal] at hij
    push_cast; linear_combination hij
  have hcol_zero (F : Matrix ι ι ℂ) (hF : IsProjector F) (j : ι)
      (hrow : ∀ k, (W'ᴴ * F * W') j k = 0) : ∀ k, (W'ᴴ * F * W') k j = 0 := fun k => by
    have hh : (W'ᴴ * F * W')ᴴ = W'ᴴ * F * W' := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hF.isHermitian.eq,
        Matrix.mul_assoc]
    have hjk := congrFun (congrFun hh j) k
    rw [hrow k] at hjk
    simpa [conjTranspose_apply] using hjk
  have hvanish (U V : Matrix ι ι ℂ) (hV : IsProjector V) (hUH : U * H = H * U)
      (hVK : V * K = K * V)
      (hcond : ∀ i j, (∀ k, (Wᴴ * U * W) i k = 0) ∨ (∀ k, (W'ᴴ * V * W') j k = 0) ∨
        lam i + lam' j ≠ 1) :
      U * X * V = 0 := by
    set Z := Wᴴ * (U * X * V) * W'
    have hZ0 : Z = 0 := by
      ext i j
      rcases hcond i j with hUrow | hVrow | hne
      · have hL : Z = (Wᴴ * U * W) * (Wᴴ * (X * V) * W') := by
          simp only [Z, Matrix.mul_assoc]; rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul]
        rw [hL, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hUrow k, zero_mul]
      · have hR : Z = (Wᴴ * (U * X) * W') * (W'ᴴ * V * W') := by
          simp only [Z, Matrix.mul_assoc]; rw [← Matrix.mul_assoc W' W'ᴴ, hW'W', Matrix.one_mul]
        rw [hR, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hcol_zero V hV j hVrow k, mul_zero]
      · have hneC : (((lam i + lam' j - 1 : ℝ) : ℂ)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
        exact (mul_eq_zero.mp (hcross_eq U V hUH hVK i j)).resolve_left hneC
    calc U * X * V = (W * Wᴴ) * (U * X * V) * (W' * W'ᴴ) := by
          rw [hWW, hW'W', Matrix.one_mul, Matrix.mul_one]
      _ = W * Z * W'ᴴ := by simp only [Z, Matrix.mul_assoc]
      _ = 0 := by rw [hZ0, Matrix.mul_zero, Matrix.zero_mul]
  have hE1XF1 : E₁ * X * F₁ = 0 := hvanish E₁ F₁ hF1 hE1H hF1K fun i j => by
    by_cases hi : (1 / 2 : ℝ) ≤ lam i
    · by_cases hj : (1 / 2 : ℝ) < lam' j
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (hW'_F1_zero j (by simpa using hj)))
    · exact Or.inl (hW_E1_zero i (by simpa using hi))
  have hE2XF2 : E₂ * X * F₂ = 0 := hvanish E₂ F₂ hF2 hE2H hF2K fun i j => by
    by_cases hi : (1 / 2 : ℝ) ≤ lam i
    · exact Or.inl (hW_E2_zero i (by simpa using hi))
    · by_cases hj : (1 / 2 : ℝ) < lam' j
      · exact Or.inr (Or.inl (hW'_F2_zero j (by simpa using hj)))
      · exact Or.inr (Or.inr (by linarith))
  exact ⟨E₁, E₂, F₁, F₂, hE1, hE2, hF1, hF2, hEsum, hFsum, hPE1, hE1P, hPE2, hE2P,
    hP'F1, hF1P', hP'F2, hF2P', hE1XF1, hE2XF2, hE1_psd, hE2_psd, hF1_psd, hF2_psd⟩

/-- Helper: single cross-block norm bound `‖U Q V‖_2 ≤ 16 δ` under Loewner domination of
`U (1 - Q) U` and `V Q V` by `2 Y Yᴴ` and `2 Yᴴ Y` (with `Y = U Q V`). -/
private theorem block_norm_le_16 [Fintype ι] [DecidableEq ι]
    {A B C D P Q U V : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA0 : A.PosSemidef) (hB0 : B.PosSemidef) (hC0 : C.PosSemidef) (hD0 : D.PosSemidef)
    (hsum : A + B + C + D = 1)
    (hP : IsProjector P) (hQ : IsProjector Q)
    (hABP : normFrob (A + B - P) ≤ δ) (hACQ : normFrob (A + C - Q) ≤ δ)
    (hU : IsProjector U) (hV : IsProjector V)
    (hUP : U * P = U) (hVP' : V * (1 - P) = V)
    (hLoewU : ((2 : ℂ) • ((U * Q * V) * (U * Q * V)ᴴ) - U * (1 - Q) * U).PosSemidef)
    (hLoewV : ((2 : ℂ) • ((U * Q * V)ᴴ * (U * Q * V)) - V * Q * V).PosSemidef) :
    normFrob (U * Q * V) ≤ 16 * δ := by
  set P' := 1 - P
  set Q' := 1 - Q
  set Y := U * Q * V
  set t := normFrob Y
  have ht_nn : 0 ≤ t := normFrob_nonneg _
  have hPP' : P * P' = 0 := by simp [P', mul_sub, hP.mul_self]
  have hP'P : P' * P = 0 := by simp [P', sub_mul, hP.mul_self]
  have hUP' : U * P' = 0 := by rw [← hUP, Matrix.mul_assoc, hPP', Matrix.mul_zero]
  have hVP : V * P = 0 := by rw [← hVP', Matrix.mul_assoc, hP'P, Matrix.mul_zero]
  have hP'V : P' * V = V := by
    have h := congrArg Matrix.conjTranspose hVP'
    rw [conjTranspose_mul, hV.isHermitian.eq, hP.one_sub.isHermitian.eq] at h; exact h
  have hB1 : (1 - B).PosSemidef := by
    have : 1 - B = A + C + D := by rw [← hsum]; abel
    rw [this]; exact (hA0.add hC0).add hD0
  have hC1 : (1 - C).PosSemidef := by
    have : 1 - C = A + B + D := by rw [← hsum]; abel
    rw [this]; exact (hA0.add hB0).add hD0
  have hCDP' : normFrob (C + D - P') ≤ δ := by
    have : C + D - P' = -(A + B - P) := by
      have : C + D = 1 - (A + B) := by rw [← hsum]; abel
      rw [this]; simp only [P']; abel
    rw [this, normFrob_neg]; exact hABP
  have hBDQ' : normFrob (B + D - Q') ≤ δ := by
    have : B + D - Q' = -(A + C - Q) := by
      have : B + D = 1 - (A + C) := by rw [← hsum]; abel
      rw [this]; simp only [Q']; abel
    rw [this, normFrob_neg]; exact hACQ
  have hproj (M W₁ W₂ : Matrix ι ι ℂ) (h1 : IsProjector W₁) (h2 : IsProjector W₂) :
      normFrob (W₁ * M * W₂) ≤ normFrob M :=
    (normFrob_mul_le_of_isObservable_right h2.isObservable _).trans
      (normFrob_mul_le_of_isObservable_left h1.isObservable _)
  have hnorm_YYh : normFrob (Y * Yᴴ) ≤ t := by
    rw [conjTranspose_mul, conjTranspose_mul, hU.isHermitian.eq, hQ.isHermitian.eq,
      hV.isHermitian.eq]
    calc normFrob (U * Q * V * (V * (Q * U)))
        = normFrob (U * Q * V * V * Q * U) := by simp only [Matrix.mul_assoc]
      _ ≤ normFrob (U * Q * V * V * Q) := normFrob_mul_le_of_isObservable_right hU.isObservable _
      _ ≤ normFrob (U * Q * V * V) := normFrob_mul_le_of_isObservable_right hQ.isObservable _
      _ ≤ normFrob (U * Q * V) := normFrob_mul_le_of_isObservable_right hV.isObservable _
  have hamgm (x : ℝ) (hx : 0 ≤ x) (hsq : x ^ 2 ≤ (2 * t + δ) * δ) :
      x ≤ (1 / 4 : ℝ) * t + 3 * δ := by
    have h1 : (2 * t + δ) * δ ≤ ((1 / 4 : ℝ) * t + 3 * δ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * t - 2 * δ)]
    exact (sq_le_sq₀ hx (by positivity)).mp (hsq.trans h1)
  have hUPV : U * P * V = 0 := by
    rw [hUP, ← hP'V, ← Matrix.mul_assoc, hUP', Matrix.zero_mul]
  have hsplit : Y = U * (Q - (A + C)) * V + U * (A + B - P) * V - U * B * V + U * C * V := by
    have h1 : U * (Q - (A + C)) * V + U * (A + B - P) * V - U * B * V + U * C * V =
        U * Q * V - U * P * V := by simp only [mul_add, mul_sub, add_mul, sub_mul]; abel
    rw [h1, hUPV, sub_zero]
  have hB_V : normFrob (V * B * V) ≤ δ := by
    have h1 : normFrob (V * B * V) ≤ normFrob (V * (A + B) * V) :=
      normFrob_le_of_posSemidef_sub
        (by simpa [hV.isHermitian.eq] using hB0.mul_mul_conjTranspose_same V)
        (by
          have : V * (A + B) * V - V * B * V = V * A * V := by simp only [mul_add, add_mul]; abel
          rw [this]; simpa [hV.isHermitian.eq] using hA0.mul_mul_conjTranspose_same V)
    have h2 : V * (A + B) * V = V * (A + B - P) * V := by
      rw [mul_sub, sub_mul, hVP, Matrix.zero_mul, sub_zero]
    exact h1.trans (h2 ▸ (hproj _ V V hV hV).trans hABP)
  have hB_U : normFrob (U * B * U) ≤ 2 * t + δ := by
    have h1 : normFrob (U * B * U) ≤ normFrob (U * (B + D) * U) :=
      normFrob_le_of_posSemidef_sub
        (by simpa [hU.isHermitian.eq] using hB0.mul_mul_conjTranspose_same U)
        (by
          have : U * (B + D) * U - U * B * U = U * D * U := by simp only [mul_add, add_mul]; abel
          rw [this]; simpa [hU.isHermitian.eq] using hD0.mul_mul_conjTranspose_same U)
    have h2 : U * (B + D) * U = U * Q' * U + U * (B + D - Q') * U := by
      simp only [mul_sub, sub_mul]; abel
    have h3 : normFrob (U * Q' * U) ≤ 2 * t := by
      have hle := normFrob_le_of_posSemidef_sub
        (by simpa [hU.isHermitian.eq] using
          (isProjector_posSemidef hQ.one_sub).mul_mul_conjTranspose_same U)
        hLoewU
      rw [normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hnorm_YYh (by norm_num))
    exact h1.trans (h2 ▸ (normFrob_add_le _ _).trans
      (add_le_add h3 ((hproj _ U U hU hU).trans hBDQ')))
  have hUBV : normFrob (U * B * V) ≤ (1 / 4 : ℝ) * t + 3 * δ :=
    hamgm _ (normFrob_nonneg _) <|
      (normFrob_proj_mul_psd_mul_proj_sq_le hB0 hB1 hU hV).trans
        (mul_le_mul hB_U hB_V (normFrob_nonneg _) (by positivity))
  have hC_U : normFrob (U * C * U) ≤ δ := by
    have h1 : normFrob (U * C * U) ≤ normFrob (U * (C + D) * U) :=
      normFrob_le_of_posSemidef_sub
        (by simpa [hU.isHermitian.eq] using hC0.mul_mul_conjTranspose_same U)
        (by
          have : U * (C + D) * U - U * C * U = U * D * U := by simp only [mul_add, add_mul]; abel
          rw [this]; simpa [hU.isHermitian.eq] using hD0.mul_mul_conjTranspose_same U)
    have h2 : U * (C + D) * U = U * (C + D - P') * U := by
      rw [mul_sub, sub_mul, hUP', Matrix.zero_mul, sub_zero]
    exact h1.trans (h2 ▸ (hproj _ U U hU hU).trans hCDP')
  have hC_V : normFrob (V * C * V) ≤ 2 * t + δ := by
    have h1 : normFrob (V * C * V) ≤ normFrob (V * (A + C) * V) :=
      normFrob_le_of_posSemidef_sub
        (by simpa [hV.isHermitian.eq] using hC0.mul_mul_conjTranspose_same V)
        (by
          have : V * (A + C) * V - V * C * V = V * A * V := by simp only [mul_add, add_mul]; abel
          rw [this]; simpa [hV.isHermitian.eq] using hA0.mul_mul_conjTranspose_same V)
    have h2 : V * (A + C) * V = V * Q * V + V * (A + C - Q) * V := by
      simp only [mul_sub, sub_mul]; abel
    have h3 : normFrob (V * Q * V) ≤ 2 * t := by
      have hle := normFrob_le_of_posSemidef_sub
        (by
          simpa [hV.isHermitian.eq] using
            (isProjector_posSemidef hQ).mul_mul_conjTranspose_same V) hLoewV
      rw [normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        normFrob_conjTranspose_mul_self_eq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hnorm_YYh (by norm_num))
    exact h1.trans (h2 ▸ (normFrob_add_le _ _).trans
      (add_le_add h3 ((hproj _ V V hV hV).trans hACQ)))
  have hUCV : normFrob (U * C * V) ≤ (1 / 4 : ℝ) * t + 3 * δ :=
    hamgm _ (normFrob_nonneg _) <|
      (normFrob_proj_mul_psd_mul_proj_sq_le hC0 hC1 hU hV).trans
        (by have h := mul_le_mul hC_U hC_V (normFrob_nonneg _) hδ; linarith)
  have ht1 : normFrob (U * (Q - (A + C)) * V) ≤ δ := by
    have : Q - (A + C) = -(A + C - Q) := by abel
    rw [this, Matrix.mul_neg, Matrix.neg_mul, normFrob_neg]
    exact (hproj _ U V hU hV).trans hACQ
  have ht2 : normFrob (U * (A + B - P) * V) ≤ δ := (hproj _ U V hU hV).trans hABP
  have htot : t ≤ δ + δ + ((1 / 4 : ℝ) * t + 3 * δ) + ((1 / 4 : ℝ) * t + 3 * δ) := by
    calc t = normFrob (U * (Q - (A + C)) * V + U * (A + B - P) * V - U * B * V + U * C * V) := by
            rw [← hsplit]
      _ ≤ normFrob (U * (Q - (A + C)) * V + U * (A + B - P) * V - U * B * V) +
            normFrob (U * C * V) := normFrob_add_le _ _
      _ ≤ normFrob (U * (Q - (A + C)) * V + U * (A + B - P) * V) +
            normFrob (-(U * B * V)) + normFrob (U * C * V) := by
            rw [sub_eq_add_neg]; exact add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ normFrob (U * (Q - (A + C)) * V) + normFrob (U * (A + B - P) * V) +
            normFrob (U * B * V) + normFrob (U * C * V) := by
            rw [normFrob_neg]; exact add_le_add (add_le_add (normFrob_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by linarith
  linarith

/-- **Four-effect projector near-commutation**: if `A, B, C, D` are PSD matrices summing to `1`
and `P, Q` are orthogonal projectors with `‖(A + B) - P‖_2 ≤ δ` and `‖(A + C) - Q‖_2 ≤ δ`, then
`‖[P, Q]‖_2 ≤ 46 δ`. -/
theorem four_povm_projector_comm_bound [Fintype ι] [DecidableEq ι]
    {A B C D P Q : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA0 : A.PosSemidef) (hB0 : B.PosSemidef) (hC0 : C.PosSemidef) (hD0 : D.PosSemidef)
    (hsum : A + B + C + D = 1)
    (hP : IsProjector P) (hQ : IsProjector Q)
    (hABP : normFrob (A + B - P) ≤ δ)
    (hACQ : normFrob (A + C - Q) ≤ δ) :
    normFrob (matComm P Q) ≤ 46 * δ := by
  set P' := 1 - P
  have hP' : IsProjector P' := hP.one_sub
  have hPP' : P * P' = 0 := by simp [P', mul_sub, hP.mul_self]
  set H := P * Q * P
  set K := P' * Q * P'
  set X := P * Q * P'
  obtain ⟨E₁, E₂, F₁, F₂, hE1, hE2, hF1, hF2, hEsum, hFsum, hPE1, hE1P, hPE2, hE2P,
    hP'F1, hF1P', hP'F2, hF2P', hE1XF1, hE2XF2, hE1_psd, hE2_psd, hF1_psd, hF2_psd⟩ :=
    projector_cross_split hP hQ
  have hXh : Xᴴ = P' * Q * P := by
    simp only [X, conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq, hP'.isHermitian.eq,
      Matrix.mul_assoc]
  have hXXh : X * Xᴴ = H - H * H := by
    rw [hXh]
    calc P * Q * P' * (P' * Q * P)
        = P * Q * (P' * P') * Q * P := by simp only [Matrix.mul_assoc]
      _ = P * Q * (1 - P) * Q * P := by rw [hP'.mul_self]
      _ = P * (Q * Q) * P - P * Q * P * Q * P := by
          simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = H - H * H := by
          rw [hQ.mul_self]; simp only [H, Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P,
            hP.mul_self]
  have hXhX : Xᴴ * X = K - K * K := by
    rw [hXh]
    calc P' * Q * P * (P * Q * P')
        = P' * Q * (P * P) * Q * P' := by simp only [Matrix.mul_assoc]
      _ = P' * Q * (1 - P') * Q * P' := by rw [hP.mul_self]; simp [P']
      _ = P' * (Q * Q) * P' - P' * Q * P' * Q * P' := by
          simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = K - K * K := by
          rw [hQ.mul_self]; simp only [K, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P' P', hP'.mul_self]
  have hX1_eq : E₁ * X * F₂ = E₁ * Q * F₂ := by
    calc E₁ * (P * Q * P') * F₂ = (E₁ * P) * Q * (P' * F₂) := by simp only [Matrix.mul_assoc]
      _ = E₁ * Q * F₂ := by rw [hE1P, hP'F2]
  have hX2_eq : E₂ * X * F₁ = E₂ * Q * F₁ := by
    calc E₂ * (P * Q * P') * F₁ = (E₂ * P) * Q * (P' * F₁) := by simp only [Matrix.mul_assoc]
      _ = E₂ * Q * F₁ := by rw [hE2P, hP'F1]
  have hX1_sqL : E₁ * (H - H * H) * E₁ = (E₁ * Q * F₂) * (E₁ * Q * F₂)ᴴ := by
    have hE1X : E₁ * X = E₁ * Q * F₂ := by
      rw [← hX1_eq]
      calc E₁ * X = E₁ * X * P' := by simp only [X, Matrix.mul_assoc, hP'.mul_self]
        _ = E₁ * X * (F₁ + F₂) := by rw [hFsum]
        _ = E₁ * X * F₂ := by rw [mul_add, hE1XF1, zero_add]
    calc E₁ * (H - H * H) * E₁ = E₁ * (X * Xᴴ) * E₁ := by rw [hXXh]
      _ = (E₁ * X) * (E₁ * X)ᴴ := by
          rw [conjTranspose_mul E₁ X, hE1.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = (E₁ * Q * F₂) * (E₁ * Q * F₂)ᴴ := by rw [hE1X]
  have hX1_sqR : F₂ * (K - K * K) * F₂ = (E₁ * Q * F₂)ᴴ * (E₁ * Q * F₂) := by
    have hXF2 : X * F₂ = E₁ * Q * F₂ := by
      rw [← hX1_eq]
      calc X * F₂ = P * X * F₂ := by simp only [X, ← Matrix.mul_assoc, hP.mul_self]
        _ = (E₁ + E₂) * X * F₂ := by rw [hEsum]
        _ = E₁ * X * F₂ := by rw [add_mul, add_mul, hE2XF2, add_zero]
    calc F₂ * (K - K * K) * F₂ = F₂ * (Xᴴ * X) * F₂ := by rw [hXhX]
      _ = (X * F₂)ᴴ * (X * F₂) := by
          rw [conjTranspose_mul X F₂, hF2.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = (E₁ * Q * F₂)ᴴ * (E₁ * Q * F₂) := by rw [hXF2]
  have hX1_bound : normFrob (E₁ * X * F₂) ≤ 16 * δ := by
    rw [hX1_eq]
    have hLoewU : ((2 : ℂ) • ((E₁ * Q * F₂) * (E₁ * Q * F₂)ᴴ) - E₁ * (1 - Q) * E₁).PosSemidef := by
      rw [← hX1_sqL]
      have : E₁ * (1 - Q) * E₁ = E₁ * (P * (1 - Q) * P) * E₁ := by
        calc E₁ * (1 - Q) * E₁ = (E₁ * P) * (1 - Q) * (P * E₁) := by rw [hE1P, hPE1]
          _ = E₁ * (P * (1 - Q) * P) * E₁ := by simp only [Matrix.mul_assoc]
      rw [this]; exact hE1_psd
    have hLoewV : ((2 : ℂ) • ((E₁ * Q * F₂)ᴴ * (E₁ * Q * F₂)) - F₂ * Q * F₂).PosSemidef := by
      rw [← hX1_sqR]
      have : F₂ * Q * F₂ = F₂ * K * F₂ := by
        calc F₂ * Q * F₂ = (F₂ * P') * Q * (P' * F₂) := by rw [hF2P', hP'F2]
          _ = F₂ * K * F₂ := by simp only [K, Matrix.mul_assoc]
      rw [this]; exact hF2_psd
    exact block_norm_le_16 hδ hA0 hB0 hC0 hD0 hsum hP hQ hABP hACQ hE1 hF2 hE1P hF2P' hLoewU
      hLoewV
  have hX2_neg : E₂ * (1 - Q) * F₁ = -(E₂ * Q * F₁) := by
    have hE2F1 : E₂ * F₁ = 0 := by
      rw [← hE2P, ← hP'F1, Matrix.mul_assoc, ← Matrix.mul_assoc P P', hPP', Matrix.zero_mul,
        Matrix.mul_zero]
    simp only [mul_sub, sub_mul, Matrix.mul_one, hE2F1, zero_sub]
  have hX2_sqL : E₂ * (H - H * H) * E₂ = (E₂ * (1 - Q) * F₁) * (E₂ * (1 - Q) * F₁)ᴴ := by
    have hE2X : E₂ * X = E₂ * Q * F₁ := by
      rw [← hX2_eq]
      calc E₂ * X = E₂ * X * P' := by simp only [X, Matrix.mul_assoc, hP'.mul_self]
        _ = E₂ * X * (F₁ + F₂) := by rw [hFsum]
        _ = E₂ * X * F₁ := by rw [mul_add, hE2XF2, add_zero]
    rw [hX2_neg, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc E₂ * (H - H * H) * E₂ = E₂ * (X * Xᴴ) * E₂ := by rw [hXXh]
      _ = (E₂ * X) * (E₂ * X)ᴴ := by
          rw [conjTranspose_mul E₂ X, hE2.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = (E₂ * Q * F₁) * (E₂ * Q * F₁)ᴴ := by rw [hE2X]
  have hX2_sqR : F₁ * (K - K * K) * F₁ = (E₂ * (1 - Q) * F₁)ᴴ * (E₂ * (1 - Q) * F₁) := by
    have hXF1 : X * F₁ = E₂ * Q * F₁ := by
      rw [← hX2_eq]
      calc X * F₁ = P * X * F₁ := by simp only [X, ← Matrix.mul_assoc, hP.mul_self]
        _ = (E₁ + E₂) * X * F₁ := by rw [hEsum]
        _ = E₂ * X * F₁ := by rw [add_mul, add_mul, hE1XF1, zero_add]
    rw [hX2_neg, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc F₁ * (K - K * K) * F₁ = F₁ * (Xᴴ * X) * F₁ := by rw [hXhX]
      _ = (X * F₁)ᴴ * (X * F₁) := by
          rw [conjTranspose_mul X F₁, hF1.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = (E₂ * Q * F₁)ᴴ * (E₂ * Q * F₁) := by rw [hXF1]
  have hX2_bound : normFrob (E₂ * X * F₁) ≤ 16 * δ := by
    rw [hX2_eq, ← normFrob_neg, ← hX2_neg]
    have hsum' : B + A + D + C = 1 := by rw [← hsum]; abel
    have hBAP : normFrob (B + A - P) ≤ δ := by rw [add_comm B A]; exact hABP
    have hBDQ' : normFrob (B + D - (1 - Q)) ≤ δ := by
      have : B + D - (1 - Q) = -(A + C - Q) := by
        have : B + D = 1 - (A + C) := by rw [← hsum]; abel
        rw [this]; abel
      rw [this, normFrob_neg]; exact hACQ
    have hLoewU : ((2 : ℂ) • ((E₂ * (1 - Q) * F₁) * (E₂ * (1 - Q) * F₁)ᴴ) -
        E₂ * (1 - (1 - Q)) * E₂).PosSemidef := by
      rw [← hX2_sqL, sub_sub_cancel]
      have : E₂ * Q * E₂ = E₂ * H * E₂ := by
        calc E₂ * Q * E₂ = (E₂ * P) * Q * (P * E₂) := by rw [hE2P, hPE2]
          _ = E₂ * H * E₂ := by simp only [H, Matrix.mul_assoc]
      rw [this]; exact hE2_psd
    have hLoewV : ((2 : ℂ) • ((E₂ * (1 - Q) * F₁)ᴴ * (E₂ * (1 - Q) * F₁)) -
        F₁ * (1 - Q) * F₁).PosSemidef := by
      rw [← hX2_sqR]
      have : F₁ * (1 - Q) * F₁ = F₁ * (P' * (1 - Q) * P') * F₁ := by
        calc F₁ * (1 - Q) * F₁ = (F₁ * P') * (1 - Q) * (P' * F₁) := by rw [hF1P', hP'F1]
          _ = F₁ * (P' * (1 - Q) * P') * F₁ := by simp only [Matrix.mul_assoc]
      rw [this]; exact hF1_psd
    exact block_norm_le_16 hδ hB0 hA0 hD0 hC0 hsum' hP hQ.one_sub hBAP hBDQ' hE2 hF1 hE2P hF1P'
      hLoewU hLoewV
  have hX_split : X = E₁ * X * F₂ + E₂ * X * F₁ := by
    calc X = P * X * P' := by
          simp only [X, Matrix.mul_assoc, hP'.mul_self]; rw [← Matrix.mul_assoc P P, hP.mul_self]
      _ = (E₁ + E₂) * X * (F₁ + F₂) := by rw [hEsum, hFsum]
      _ = E₁ * X * F₁ + E₁ * X * F₂ + E₂ * X * F₁ + E₂ * X * F₂ := by
          simp only [add_mul, mul_add]; abel
      _ = E₁ * X * F₂ + E₂ * X * F₁ := by rw [hE1XF1, hE2XF2, zero_add, add_zero]
  have hX_norm : normFrob X ≤ 32 * δ := by
    rw [hX_split]; exact (normFrob_add_le _ _).trans (by linarith)
  have hcomm_eq : matComm P Q = X - Xᴴ := by
    rw [matComm_eq, hXh]
    simp only [X, P', mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have hcomm_sq : normFrob (matComm P Q) ^ 2 = 2 * normFrob X ^ 2 := by
    have horth : hsInner X Xᴴ = 0 := by
      rw [hsInner_eq, hXh]
      have h0 : P' * Q * P * (P' * Q * P) = 0 := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P', hPP', Matrix.zero_mul,
          Matrix.mul_zero, Matrix.mul_zero]
      rw [h0, normTrace_zero]
    rw [hcomm_eq, normFrob_sub_sq, normFrob_conjTranspose, horth, Complex.zero_re]
    ring
  rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity), hcomm_sq]
  have hX2 : normFrob X ^ 2 ≤ (32 * δ) ^ 2 :=
    (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hX_norm
  nlinarith

/-- **Four-effect marginal observable near-commutation**: if `A, B, C, D` are PSD matrices summing
to `1` and `P, Q` are orthogonal projectors with `‖(A + B) - P‖_2 ≤ δ` and `‖(A + C) - Q‖_2 ≤ δ`,
then the two marginal observables `R₁ = (A + B) - (C + D)` and `R₂ = (A + C) - (B + D)` satisfy
`‖[R₁, R₂]‖_2 ≤ 200 δ`. -/
theorem four_povm_marginals_comm_bound [Fintype ι] [DecidableEq ι]
    {A B C D P Q : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA0 : A.PosSemidef) (hB0 : B.PosSemidef) (hC0 : C.PosSemidef) (hD0 : D.PosSemidef)
    (hsum : A + B + C + D = 1)
    (hP : IsProjector P) (hQ : IsProjector Q)
    (hABP : normFrob (A + B - P) ≤ δ)
    (hACQ : normFrob (A + C - Q) ≤ δ) :
    normFrob (matComm ((A + B) - (C + D)) ((A + C) - (B + D))) ≤ 200 * δ := by
  have hcommPQ := four_povm_projector_comm_bound hδ hA0 hB0 hC0 hD0 hsum hP hQ hABP hACQ
  have hAB_obs : IsObservable (A + B) := by
    refine isObservable_of_posSemidef_le_one (hA0.add hB0) ?_
    have : 1 - (A + B) = C + D := by rw [← hsum]; abel
    rw [this]; exact hC0.add hD0
  have hAC_obs : IsObservable (A + C) := by
    refine isObservable_of_posSemidef_le_one (hA0.add hC0) ?_
    have : 1 - (A + C) = B + D := by rw [← hsum]; abel
    rw [this]; exact hB0.add hD0
  have hm1 := fact_approx_multiply (B₁ := A + C) (A₂ := P) hAB_obs hQ.isObservable
  have hm2 := fact_approx_multiply (B₁ := A + B) (A₂ := Q) hAC_obs hP.isObservable
  have hcomm_AB_AC : normFrob (matComm (A + B) (A + C)) ≤ 50 * δ := by
    have hsplit : matComm (A + B) (A + C) =
        ((A + B) * (A + C) - P * Q) - ((A + C) * (A + B) - Q * P) + matComm P Q := by
      rw [matComm_eq, matComm_eq]; abel
    rw [hsplit]
    calc normFrob (((A + B) * (A + C) - P * Q) - ((A + C) * (A + B) - Q * P) + matComm P Q)
        ≤ normFrob (((A + B) * (A + C) - P * Q) - ((A + C) * (A + B) - Q * P)) +
            normFrob (matComm P Q) := normFrob_add_le _ _
      _ ≤ normFrob ((A + B) * (A + C) - P * Q) + normFrob (-((A + C) * (A + B) - Q * P)) +
            normFrob (matComm P Q) := by
            rw [sub_eq_add_neg]; exact add_le_add (normFrob_add_le _ _) le_rfl
      _ = normFrob ((A + B) * (A + C) - P * Q) + normFrob ((A + C) * (A + B) - Q * P) +
            normFrob (matComm P Q) := by rw [normFrob_neg]
      _ ≤ (δ + δ) + (δ + δ) + 46 * δ := by linarith
      _ = 50 * δ := by ring
  have hR_eq : matComm ((A + B) - (C + D)) ((A + C) - (B + D)) =
      (4 : ℂ) • matComm (A + B) (A + C) := by
    have h1 : (A + B) - (C + D) = (2 : ℂ) • (A + B) - 1 := by
      have hCD : C + D = 1 - (A + B) := by rw [← hsum]; abel
      rw [hCD]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    have h2 : (A + C) - (B + D) = (2 : ℂ) • (A + C) - 1 := by
      have hBD : B + D = 1 - (A + C) := by rw [← hsum]; abel
      rw [hBD]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [h1, h2, matComm_eq, matComm_eq]
    simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hR_eq, normFrob_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  linarith

end FourPOVMComm

end Papers.arxiv_2509_20350
