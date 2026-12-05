module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
   "Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for
   Lindblad Equations with Time-dependent Hamiltonian", arXiv:2511.12012 (v1),
   https://arxiv.org/abs/2511.12012. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2511_12012.NestedPicardScheme

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Arbitrary-Order Local Truncation Error Analysis for Nested Picard Iterative Schemes

Formalizes the Section 2.1 arbitrary-order local truncation error induction and recursive
multi-stage tower for Nested Picard Iterative (NPI) schemes (`arXiv:2511.12012v1`, Section 2.1,
`\label{eq:NPI_general}`, lines 116–124; Sections 2.2–2.3, lines 128–190):
- Recursive order-$m$ NPI tower (`npiTower`) and positive semidefiniteness (`posSemidef_npiTower`).
- Operator-norm conjugation (`norm_conj_sub_conj_le`) and one-step $O(\Delta t^{k+2})$ error
  (`norm_npiStageUpdate_sub_exact_le`, `exists_const_norm_npiStageUpdate_sub_le`).
- Arbitrary-order $O(\Delta t^{m+1})$ induction (`exists_const_norm_npiTower_sub_le`) and
  non-degenerate `Fin 2` single-qubit decay witness (`exists_npi_local_truncation_error_witness`).

## Main declarations

- `npiTower`, `npiTower_zero`, `npiTower_succ`, `posSemidef_npiTower`
- `norm_conjTranspose_le`, `norm_conj_sub_conj_le`, `norm_krausJumpMap_le`
- `norm_npiStageUpdate_sub_exact_le`, `exists_const_norm_npiStageUpdate_sub_le`,
  `exists_const_norm_npiTower_sub_le`, `exists_npi_local_truncation_error_witness`

## Source correspondence

Cites `KrausKing_NestedPicardIteration.tex`:
- Section 2.1 (`\label{sec: NPI}`, `\label{eq:NPI_general}`, lines 116–124) & Sections 2.2–2.3
  (lines 128–190): `npiTower`, `posSemidef_npiTower`, `norm_npiStageUpdate_sub_exact_le`,
  `exists_const_norm_npiStageUpdate_sub_le`, `exists_const_norm_npiTower_sub_le`, and
  `exists_npi_local_truncation_error_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Set intervalIntegral
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12012

/-! ### Recursive Order-m Nested Picard Iterative Tower and Positivity Preservation -/

section RecursiveTower

/-- Recursive $m$-th order Nested Picard Iterative (NPI) approximation advancing $\rho_0$ from
$t_0$ to $t_0 + \Delta t$. -/
@[expose] def npiTower {n ι : Type*} [Fintype n] [Fintype ι]
    {Nq : ℕ → ℕ} (Q : (k : ℕ) → Quadrature.UnitRule (Nq k))
    (L : ι → Matrix n n ℂ) (Uapprox : ℕ → ℝ → ℝ → Matrix n n ℂ) :
    ℕ → ℝ → ℝ → Matrix n n ℂ → Matrix n n ℂ
  | 0, _, _, ρ₀ => ρ₀
  | m + 1, t₀, dt, ρ₀ =>
      npiStageUpdate dt (Q m) L (Uapprox (m + 1) (t₀ + dt) t₀)
        (fun j ↦ Uapprox m (t₀ + dt) (t₀ + dt * (Q m).nodes j))
        (fun j ↦ npiTower Q L Uapprox m t₀ (dt * (Q m).nodes j) ρ₀) ρ₀

@[simp]
theorem npiTower_zero {n ι : Type*} [Fintype n] [Fintype ι]
    {Nq : ℕ → ℕ} (Q : (k : ℕ) → Quadrature.UnitRule (Nq k))
    (L : ι → Matrix n n ℂ) (Uapprox : ℕ → ℝ → ℝ → Matrix n n ℂ) (t₀ dt : ℝ)
    (ρ₀ : Matrix n n ℂ) : npiTower Q L Uapprox 0 t₀ dt ρ₀ = ρ₀ := rfl

theorem npiTower_succ {n ι : Type*} [Fintype n] [Fintype ι]
    {Nq : ℕ → ℕ} (Q : (k : ℕ) → Quadrature.UnitRule (Nq k))
    (L : ι → Matrix n n ℂ) (Uapprox : ℕ → ℝ → ℝ → Matrix n n ℂ) (m : ℕ) (t₀ dt : ℝ)
    (ρ₀ : Matrix n n ℂ) :
    npiTower Q L Uapprox (m + 1) t₀ dt ρ₀ =
      npiStageUpdate dt (Q m) L (Uapprox (m + 1) (t₀ + dt) t₀)
        (fun j ↦ Uapprox m (t₀ + dt) (t₀ + dt * (Q m).nodes j))
        (fun j ↦ npiTower Q L Uapprox m t₀ (dt * (Q m).nodes j) ρ₀) ρ₀ := rfl

/-- **Positive semidefiniteness of the order-$m$ NPI tower** for $\Delta t \ge 0$, nonnegative
quadrature weights, and nodes in $[0, 1]$. -/
theorem posSemidef_npiTower {n ι : Type*} [Fintype n] [Fintype ι]
    {Nq : ℕ → ℕ} (Q : (k : ℕ) → Quadrature.UnitRule (Nq k))
    (hQ_pos : ∀ k, ∀ j, 0 ≤ (Q k).weights j) (hQ_mem : ∀ k, (Q k).IsInUnitInterval)
    (L : ι → Matrix n n ℂ) (Uapprox : ℕ → ℝ → ℝ → Matrix n n ℂ)
    {t₀ dt : ℝ} (hdt : 0 ≤ dt) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (m : ℕ) :
    (npiTower Q L Uapprox m t₀ dt ρ₀).PosSemidef := by
  induction m generalizing dt with
  | zero => rw [npiTower_zero]; exact hρ₀
  | succ m ih =>
      rw [npiTower_succ]
      exact posSemidef_npiStageUpdate hdt (Q m) (hQ_pos m) L _ _
        (fun j ↦ ih (mul_nonneg hdt ((hQ_mem m j).1))) hρ₀

end RecursiveTower

/-! ### Operator-Norm Error Analysis and Arbitrary-Order Local Truncation Error Induction -/

section OperatorNormErrorAnalysis

open scoped Matrix.Norms.Operator Topology NNReal
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma norm_mul3_le {l m p q : Type*} [Fintype l] [Fintype m] [Fintype p] [Fintype q]
    (A : Matrix l m ℂ) (B : Matrix m p ℂ) (C : Matrix p q ℂ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))

/-- Under the `ℓ∞` matrix operator norm, $\|A^*\| \le m \|A\|$ for
$A \in M_{m \times n}(\mathbb{C})$. -/
theorem norm_conjTranspose_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖Aᴴ‖ ≤ (Fintype.card m : ℝ) * ‖A‖ := by
  have hnn : ‖Aᴴ‖₊ ≤ (Fintype.card m : ℝ≥0) * ‖A‖₊ := by
    rw [linfty_opNNNorm_def]
    refine Finset.sup_le fun j _ ↦ ?_
    calc ∑ i : m, ‖Aᴴ j i‖₊ = ∑ i : m, ‖A i j‖₊ := by simp [conjTranspose_apply]
      _ ≤ ∑ _i : m, ‖A‖₊ := Finset.sum_le_sum fun i _ ↦ nnNorm_apply_le_linfty_opNNNorm A i j
      _ = (Fintype.card m : ℝ≥0) * ‖A‖₊ := by simp
  exact_mod_cast hnn

/-- Conjugation perturbation estimate under the `ℓ∞` matrix operator norm. -/
theorem norm_conj_sub_conj_le {n : Type*} [Fintype n] (A B X Y : Matrix n n ℂ) :
    ‖A * X * Aᴴ - B * Y * Bᴴ‖ ≤
      ‖A - B‖ * ‖X‖ * ‖Aᴴ‖ + ‖B‖ * ‖X - Y‖ * ‖Aᴴ‖ +
        (Fintype.card n : ℝ) * ‖B‖ * ‖Y‖ * ‖A - B‖ := by
  have hid : A * X * Aᴴ - B * Y * Bᴴ =
      (A - B) * X * Aᴴ + B * (X - Y) * Aᴴ + B * Y * (A - B)ᴴ := by
    simp only [sub_mul, mul_sub, conjTranspose_sub]; abel
  have h3 : ‖B * Y * (A - B)ᴴ‖ ≤ (Fintype.card n : ℝ) * ‖B‖ * ‖Y‖ * ‖A - B‖ :=
    (norm_mul3_le B Y (A - B)ᴴ).trans ((mul_le_mul_of_nonneg_left (norm_conjTranspose_le (A - B))
      (mul_nonneg (norm_nonneg B) (norm_nonneg Y))).trans_eq (by ring))
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_mul3_le _ _ _) (norm_mul3_le _ _ _))) h3)

/-- Operator-norm bound for the Kraus jump map. -/
theorem norm_krausJumpMap_le {n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    ‖krausJumpMap L X‖ ≤ (∑ α : ι, ‖L α‖ * ‖(L α)ᴴ‖) * ‖X‖ := by
  rw [krausJumpMap_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun α _ ↦ (norm_mul3_le (L α) X (L α)ᴴ).trans_eq (by ring))

/-- **One-step NPI local truncation error induction step** with explicit step-independent constant
for $0 \le \Delta t \le h_0$. -/
theorem norm_npiStageUpdate_sub_exact_le {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {Nq k : ℕ} {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t)
    {Q : Quadrature.UnitRule Nq} (hQ_mem : Q.IsInUnitInterval) (hQ_deg : Q.IsExactOfDegree k)
    {t₀ dt h₀ : ℝ} (hdt : 0 ≤ dt) (hdt_le : dt ≤ h₀)
    {Uhom : Matrix n n ℂ} {Uquad ρStage : Fin Nq → Matrix n n ℂ}
    {M_U M_ρ B C_hom C_q C_ρ : ℝ} (hC_hom : 0 ≤ C_hom) (hC_q : 0 ≤ C_q) (hC_ρ : 0 ≤ C_ρ)
    (hU_bound : ∀ t ∈ Icc t₀ (t₀ + dt), ∀ s ∈ Icc t₀ (t₀ + dt),
      ‖TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s‖ ≤ M_U)
    (hρ_bound : ∀ s ∈ Icc t₀ (t₀ + dt), ‖ρ s‖ ≤ M_ρ)
    (hg_smooth : ContDiffOn ℝ (k + 1)
      (fun s ↦ TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + dt) s *
        krausJumpMap L (ρ s) *
        (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + dt) s)ᴴ)
      (Icc t₀ (t₀ + dt)))
    (hg_bound : ∀ s ∈ Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (k + 1)
        (fun u ↦ TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (t₀ + dt) u *
          krausJumpMap L (ρ u) *
          (TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (t₀ + dt) u)ᴴ)
        (Icc t₀ (t₀ + dt)) s‖ ≤ B)
    (hUhom : ‖Uhom - TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + dt) t₀‖ ≤
      C_hom * dt ^ (k + 2))
    (hUquad : ∀ j : Fin Nq,
      ‖Uquad j - TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + dt)
        (t₀ + dt * Q.nodes j)‖ ≤ C_q * dt ^ (k + 1))
    (hStage : ∀ j : Fin Nq, ‖ρStage j - ρ (t₀ + dt * Q.nodes j)‖ ≤ C_ρ * dt ^ (k + 1)) :
    ‖npiStageUpdate dt Q L Uhom Uquad ρStage (ρ t₀) - ρ (t₀ + dt)‖ ≤
      ((Fintype.card n : ℝ) * M_ρ * ((M_U + C_hom * h₀ ^ (k + 2)) + M_U) * C_hom +
        (1 + Q.weightNorm) * B / ((k + 1).factorial : ℝ) +
        Q.weightNorm * (Fintype.card n : ℝ) * (∑ α : ι, ‖L α‖ * ‖(L α)ᴴ‖) *
          (C_q * (M_ρ + C_ρ * h₀ ^ (k + 1)) * (M_U + C_q * h₀ ^ (k + 1)) +
            M_U * C_ρ * (M_U + C_q * h₀ ^ (k + 1)) + M_U * M_ρ * C_q)) * dt ^ (k + 2) := by
  set J : ℝ → Matrix n n ℂ := fun u ↦ effectiveGenerator (H u) L
  set U : ℝ → ℝ → Matrix n n ℂ := TauCeti.linearPropagator J
  set g : ℝ → Matrix n n ℂ := fun s ↦ U (t₀ + dt) s * krausJumpMap L (ρ s) * (U (t₀ + dt) s)ᴴ
  have ht₀_mem : t₀ ∈ Icc t₀ (t₀ + dt) := ⟨le_rfl, le_add_of_nonneg_right hdt⟩
  have ht₁_mem : t₀ + dt ∈ Icc t₀ (t₀ + dt) := ⟨le_add_of_nonneg_right hdt, le_rfl⟩
  have hM_U : 0 ≤ M_U := (norm_nonneg _).trans (hU_bound t₀ ht₀_mem t₀ ht₀_mem)
  have hM_ρ : 0 ≤ M_ρ := (norm_nonneg _).trans (hρ_bound t₀ ht₀_mem)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg_bound t₀ ht₀_mem)
  rcases eq_or_lt_of_le hdt with rfl | hdt_pos
  · have hJ : Continuous J := by
      simp_rw [J, effectiveGenerator_eq]; exact (hH.const_smul (-Complex.I)).sub continuous_const
    have hUhom_eq : Uhom = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa [U, TauCeti.linearPropagator_self hJ t₀] using hUhom))
    rw [show npiStageUpdate 0 Q L Uhom Uquad ρStage (ρ t₀) - ρ (t₀ + 0) = 0 by
      rw [npiStageUpdate_def, hUhom_eq]; simp, norm_zero]
    simp
  · have hh₀ : 0 ≤ h₀ := hdt.trans hdt_le
    have hduh := duhamel_of_hasDerivAt_gklsGenerator hH hHerm L hρ (t₀ + dt) t₀
    have hsplit : npiStageUpdate dt Q L Uhom Uquad ρStage (ρ t₀) - ρ (t₀ + dt) =
        (Uhom * ρ t₀ * Uhomᴴ - U (t₀ + dt) t₀ * ρ t₀ * (U (t₀ + dt) t₀)ᴴ) +
        (Q.evalInterval t₀ dt g - ∫ s in t₀..(t₀ + dt), g s) +
        dt • ∑ j : Fin Nq, Q.weights j •
          (Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ - g (t₀ + dt * Q.nodes j)) := by
      rw [npiStageUpdate_eq_add_real_smul, Quadrature.UnitRule.evalInterval_apply, hduh]
      simp only [smul_sub, Finset.sum_sub_distrib]; abel
    have hU_ex : ‖U (t₀ + dt) t₀‖ ≤ M_U := hU_bound (t₀ + dt) ht₁_mem t₀ ht₀_mem
    have hρ₀ : ‖ρ t₀‖ ≤ M_ρ := hρ_bound t₀ ht₀_mem
    have hUhom_norm : ‖Uhom‖ ≤ M_U + C_hom * h₀ ^ (k + 2) :=
      (add_sub_cancel (U (t₀ + dt) t₀) Uhom ▸ norm_add_le _ _).trans
        ((add_le_add hU_ex hUhom).trans (by gcongr))
    have hterm1 :
        ‖Uhom * ρ t₀ * Uhomᴴ - U (t₀ + dt) t₀ * ρ t₀ * (U (t₀ + dt) t₀)ᴴ‖ ≤
          ((Fintype.card n : ℝ) * M_ρ * ((M_U + C_hom * h₀ ^ (k + 2)) + M_U) * C_hom) *
            dt ^ (k + 2) := by
      refine (norm_conj_sub_conj_le Uhom (U (t₀ + dt) t₀) (ρ t₀) (ρ t₀)).trans ?_
      have hUhomH : ‖Uhomᴴ‖ ≤ (Fintype.card n : ℝ) * (M_U + C_hom * h₀ ^ (k + 2)) :=
        (norm_conjTranspose_le Uhom).trans (by gcongr)
      simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero]
      calc ‖Uhom - U (t₀ + dt) t₀‖ * ‖ρ t₀‖ * ‖Uhomᴴ‖ +
              (Fintype.card n : ℝ) * ‖U (t₀ + dt) t₀‖ * ‖ρ t₀‖ * ‖Uhom - U (t₀ + dt) t₀‖
          ≤ (C_hom * dt ^ (k + 2)) * M_ρ * ((Fintype.card n : ℝ) * (M_U + C_hom * h₀ ^ (k + 2))) +
              (Fintype.card n : ℝ) * M_U * M_ρ * (C_hom * dt ^ (k + 2)) := by gcongr
        _ = ((Fintype.card n : ℝ) * M_ρ * ((M_U + C_hom * h₀ ^ (k + 2)) + M_U) * C_hom) *
              dt ^ (k + 2) := by ring
    have hterm2 : ‖Q.evalInterval t₀ dt g - ∫ s in t₀..(t₀ + dt), g s‖ ≤
        ((1 + Q.weightNorm) * B / ((k + 1).factorial : ℝ)) * dt ^ (k + 2) := by
      rw [norm_sub_rev]
      exact Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
        hQ_mem hQ_deg hdt_pos hg_smooth hg_bound
    set K_L : ℝ := ∑ α : ι, ‖L α‖ * ‖(L α)ᴴ‖
    have hK_L : 0 ≤ K_L := Finset.sum_nonneg fun α _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    set M_Uq : ℝ := M_U + C_q * h₀ ^ (k + 1)
    set M_ρq : ℝ := M_ρ + C_ρ * h₀ ^ (k + 1)
    have hM_Uq : 0 ≤ M_Uq := add_nonneg hM_U (mul_nonneg hC_q (pow_nonneg hh₀ _))
    have hM_ρq : 0 ≤ M_ρq := add_nonneg hM_ρ (mul_nonneg hC_ρ (pow_nonneg hh₀ _))
    have hΔ_bound : ∀ j : Fin Nq,
        ‖Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ - g (t₀ + dt * Q.nodes j)‖ ≤
          ((Fintype.card n : ℝ) * K_L *
            (C_q * M_ρq * M_Uq + M_U * C_ρ * M_Uq + M_U * M_ρ * C_q)) * dt ^ (k + 1) := by
      intro j
      set t_j : ℝ := t₀ + dt * Q.nodes j
      have ht_j : t_j ∈ Icc t₀ (t₀ + dt) :=
        ⟨by nlinarith [(hQ_mem j).1], by nlinarith [(hQ_mem j).2]⟩
      have hU_j : ‖U (t₀ + dt) t_j‖ ≤ M_U := hU_bound (t₀ + dt) ht₁_mem t_j ht_j
      have hρ_j : ‖ρ t_j‖ ≤ M_ρ := hρ_bound t_j ht_j
      have hUq_norm : ‖Uquad j‖ ≤ M_Uq :=
        (add_sub_cancel (U (t₀ + dt) t_j) (Uquad j) ▸ norm_add_le _ _).trans
          ((add_le_add hU_j (hUquad j)).trans (by dsimp only [M_Uq]; gcongr))
      have hρq_norm : ‖ρStage j‖ ≤ M_ρq :=
        (add_sub_cancel (ρ t_j) (ρStage j) ▸ norm_add_le _ _).trans
          ((add_le_add hρ_j (hStage j)).trans (by dsimp only [M_ρq]; gcongr))
      change ‖Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ - g t_j‖ ≤ _
      dsimp only [g]
      refine (norm_conj_sub_conj_le (Uquad j) (U (t₀ + dt) t_j)
        (krausJumpMap L (ρStage j)) (krausJumpMap L (ρ t_j))).trans ?_
      have hUqh : ‖(Uquad j)ᴴ‖ ≤ (Fintype.card n : ℝ) * M_Uq :=
        (norm_conjTranspose_le (Uquad j)).trans (by gcongr)
      have hKs : ‖krausJumpMap L (ρStage j)‖ ≤ K_L * M_ρq :=
        (norm_krausJumpMap_le L (ρStage j)).trans (by gcongr)
      have hKe : ‖krausJumpMap L (ρ t_j)‖ ≤ K_L * M_ρ :=
        (norm_krausJumpMap_le L (ρ t_j)).trans (by gcongr)
      have hKd : ‖krausJumpMap L (ρStage j) - krausJumpMap L (ρ t_j)‖ ≤
          K_L * (C_ρ * dt ^ (k + 1)) := by
        rw [← map_sub]
        exact (norm_krausJumpMap_le L (ρStage j - ρ t_j)).trans (by gcongr; exact hStage j)
      calc ‖Uquad j - U (t₀ + dt) t_j‖ * ‖krausJumpMap L (ρStage j)‖ * ‖(Uquad j)ᴴ‖ +
              ‖U (t₀ + dt) t_j‖ * ‖krausJumpMap L (ρStage j) - krausJumpMap L (ρ t_j)‖ *
                ‖(Uquad j)ᴴ‖ +
              (Fintype.card n : ℝ) * ‖U (t₀ + dt) t_j‖ * ‖krausJumpMap L (ρ t_j)‖ *
                ‖Uquad j - U (t₀ + dt) t_j‖
          ≤ (C_q * dt ^ (k + 1)) * (K_L * M_ρq) * ((Fintype.card n : ℝ) * M_Uq) +
              M_U * (K_L * (C_ρ * dt ^ (k + 1))) * ((Fintype.card n : ℝ) * M_Uq) +
              (Fintype.card n : ℝ) * M_U * (K_L * M_ρ) * (C_q * dt ^ (k + 1)) := by
            gcongr <;> exact hUquad j
        _ = ((Fintype.card n : ℝ) * K_L *
              (C_q * M_ρq * M_Uq + M_U * C_ρ * M_Uq + M_U * M_ρ * C_q)) * dt ^ (k + 1) := by ring
    have hterm3 :
        ‖dt • ∑ j : Fin Nq, Q.weights j •
            (Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ - g (t₀ + dt * Q.nodes j))‖ ≤
          (Q.weightNorm * (Fintype.card n : ℝ) * K_L *
            (C_q * M_ρq * M_Uq + M_U * C_ρ * M_Uq + M_U * M_ρ * C_q)) * dt ^ (k + 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt]
      calc dt * ‖∑ j : Fin Nq, Q.weights j •
              (Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ - g (t₀ + dt * Q.nodes j))‖
          ≤ dt * ∑ j : Fin Nq, |Q.weights j| *
              ‖Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ - g (t₀ + dt * Q.nodes j)‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hdt
            simp_rw [norm_smul, Real.norm_eq_abs, le_rfl]
        _ ≤ dt * ∑ j : Fin Nq, |Q.weights j| * (((Fintype.card n : ℝ) * K_L *
              (C_q * M_ρq * M_Uq + M_U * C_ρ * M_Uq + M_U * M_ρ * C_q)) * dt ^ (k + 1)) := by
            gcongr with j; exact hΔ_bound j
        _ = (Q.weightNorm * (Fintype.card n : ℝ) * K_L *
              (C_q * M_ρq * M_Uq + M_U * C_ρ * M_Uq + M_U * M_ρ * C_q)) * dt ^ (k + 2) := by
            rw [← Finset.sum_mul, Quadrature.UnitRule.weightNorm_apply]; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hterm1 hterm2)) hterm3).trans_eq (by ring))

/-- **Uniform-in-step NPI local truncation error step** on $\Delta t \in [0, h_0]$. -/
theorem exists_const_norm_npiStageUpdate_sub_le {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {Nq k : ℕ} {H : ℝ → Matrix n n ℂ} (hH : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian) (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t)
    {Q : Quadrature.UnitRule Nq} (hQ_mem : Q.IsInUnitInterval) (hQ_deg : Q.IsExactOfDegree k)
    {t₀ h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    {Uhom : ℝ → Matrix n n ℂ} {Uquad ρStage : ℝ → Fin Nq → Matrix n n ℂ}
    {B C_hom C_q C_ρ : ℝ} (hB : 0 ≤ B) (hC_hom : 0 ≤ C_hom) (hC_q : 0 ≤ C_q) (hC_ρ : 0 ≤ C_ρ)
    (hg_smooth : ∀ τ ∈ Ioc 0 h₀, ContDiffOn ℝ (k + 1)
      (fun s ↦ TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + τ) s *
        krausJumpMap L (ρ s) *
        (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + τ) s)ᴴ)
      (Icc t₀ (t₀ + τ)))
    (hg_bound : ∀ τ ∈ Ioc 0 h₀, ∀ s ∈ Icc t₀ (t₀ + τ),
      ‖iteratedDerivWithin (k + 1)
        (fun u ↦ TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (t₀ + τ) u *
          krausJumpMap L (ρ u) *
          (TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (t₀ + τ) u)ᴴ)
        (Icc t₀ (t₀ + τ)) s‖ ≤ B)
    (hUhom : ∀ dt ∈ Icc 0 h₀,
      ‖Uhom dt - TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + dt) t₀‖ ≤
        C_hom * dt ^ (k + 2))
    (hUquad : ∀ dt ∈ Icc 0 h₀, ∀ j : Fin Nq,
      ‖Uquad dt j - TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + dt)
        (t₀ + dt * Q.nodes j)‖ ≤ C_q * dt ^ (k + 1))
    (hStage : ∀ dt ∈ Icc 0 h₀, ∀ j : Fin Nq,
      ‖ρStage dt j - ρ (t₀ + dt * Q.nodes j)‖ ≤ C_ρ * dt ^ (k + 1)) :
    ∃ C ≥ 0, ∀ dt ∈ Icc 0 h₀,
      ‖npiStageUpdate dt Q L (Uhom dt) (Uquad dt) (ρStage dt) (ρ t₀) - ρ (t₀ + dt)‖ ≤
        C * dt ^ (k + 2) := by
  set J : ℝ → Matrix n n ℂ := fun u ↦ effectiveGenerator (H u) L
  have hJ : Continuous J := by
    simp_rw [J, effectiveGenerator_eq]; exact (hH.const_smul (-Complex.I)).sub continuous_const
  obtain ⟨C_U, hC_U⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((TauCeti.continuous_linearPropagator hJ).continuousOn
      (s := Icc t₀ (t₀ + h₀) ×ˢ Icc t₀ (t₀ + h₀)))
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun t ↦ (hρ t).continuousAt
  obtain ⟨C_ρ₀, hC_ρ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ_cont.continuousOn (s := Icc t₀ (t₀ + h₀)))
  set M_U : ℝ := max C_U 0
  set M_ρ : ℝ := max C_ρ₀ 0
  have hM_U : 0 ≤ M_U := le_max_right C_U 0
  have hM_ρ : 0 ≤ M_ρ := le_max_right C_ρ₀ 0
  have hwn := Q.weightNorm_nonneg
  have hKL : 0 ≤ ∑ α : ι, ‖L α‖ * ‖(L α)ᴴ‖ :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨(Fintype.card n : ℝ) * M_ρ * ((M_U + C_hom * h₀ ^ (k + 2)) + M_U) * C_hom +
      (1 + Q.weightNorm) * B / ((k + 1).factorial : ℝ) +
      Q.weightNorm * (Fintype.card n : ℝ) * (∑ α : ι, ‖L α‖ * ‖(L α)ᴴ‖) *
        (C_q * (M_ρ + C_ρ * h₀ ^ (k + 1)) * (M_U + C_q * h₀ ^ (k + 1)) +
          M_U * C_ρ * (M_U + C_q * h₀ ^ (k + 1)) + M_U * M_ρ * C_q),
    by positivity, fun dt hdt ↦ ?_⟩
  have hsub_Icc : Icc t₀ (t₀ + dt) ⊆ Icc t₀ (t₀ + h₀) := Icc_subset_Icc_right (by linarith [hdt.2])
  rcases eq_or_lt_of_le hdt.1 with rfl | hdt_pos
  · have hUhom_eq : Uhom 0 = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa [TauCeti.linearPropagator_self hJ t₀] using hUhom 0 hdt))
    rw [show npiStageUpdate 0 Q L (Uhom 0) (Uquad 0) (ρStage 0) (ρ t₀) - ρ (t₀ + 0) = 0 by
      rw [npiStageUpdate_def, hUhom_eq]; simp, norm_zero]
    simp
  · exact norm_npiStageUpdate_sub_exact_le hH hHerm L hρ hQ_mem hQ_deg hdt.1 hdt.2
      hC_hom hC_q hC_ρ
      (fun t ht s hs ↦ (hC_U (t, s) ⟨hsub_Icc ht, hsub_Icc hs⟩).trans (le_max_left C_U 0))
      (fun s hs ↦ (hC_ρ₀ s (hsub_Icc hs)).trans (le_max_left C_ρ₀ 0))
      (hg_smooth dt ⟨hdt_pos, hdt.2⟩) (hg_bound dt ⟨hdt_pos, hdt.2⟩)
      (hUhom dt hdt) (hUquad dt hdt) (hStage dt hdt)

/-- **Arbitrary-Order NPI Local Truncation Error Theorem**:
$\|\mathrm{npiTower}\,Q\,L\,U_{\mathrm{approx}}\,m\,t_0\,\Delta t\,\rho(t_0) -
\rho(t_0 + \Delta t)\| \le C\,\Delta t^{m + 1}$ for all $m \in \mathbb{N}$ and
$\Delta t \in [0, h_0]$. -/
theorem exists_const_norm_npiTower_sub_le {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {Nq : ℕ → ℕ} (Q : (k : ℕ) → Quadrature.UnitRule (Nq k))
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t)
    (Uapprox : ℕ → ℝ → ℝ → Matrix n n ℂ) {t₀ h₀ : ℝ} (hh₀ : 0 < h₀) (m : ℕ)
    (hQ_mem : ∀ k < m, (Q k).IsInUnitInterval) (hQ_deg : ∀ k < m, (Q k).IsExactOfDegree k)
    (hg_smooth : ∀ k < m, ∀ τ ∈ Ioc 0 h₀, ContDiffOn ℝ (k + 1)
      (fun s ↦ TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + τ) s *
        krausJumpMap L (ρ s) *
        (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (t₀ + τ) s)ᴴ)
      (Icc t₀ (t₀ + τ)))
    (hg_bound : ∀ k < m, ∃ B ≥ 0, ∀ τ ∈ Ioc 0 h₀, ∀ s ∈ Icc t₀ (t₀ + τ),
      ‖iteratedDerivWithin (k + 1)
        (fun u ↦ TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (t₀ + τ) u *
          krausJumpMap L (ρ u) *
          (TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (t₀ + τ) u)ᴴ)
        (Icc t₀ (t₀ + τ)) s‖ ≤ B)
    (hUapprox : ∀ r ≤ m, ∃ C_U ≥ 0, ∀ t ∈ Icc t₀ (t₀ + h₀), ∀ s ∈ Icc t₀ (t₀ + h₀),
      ‖Uapprox r t s - TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s‖ ≤
        C_U * |t - s| ^ (r + 1)) :
    ∃ C ≥ 0, ∀ dt ∈ Icc 0 h₀,
      ‖npiTower Q L Uapprox m t₀ dt (ρ t₀) - ρ (t₀ + dt)‖ ≤ C * dt ^ (m + 1) := by
  induction m with
  | zero =>
      have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun t ↦ (hρ t).continuousAt
      have hderiv_cont : Continuous (fun t ↦ gklsGenerator (H t) L (ρ t)) := by
        simp_rw [gklsGenerator_apply]; fun_prop
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hderiv_cont.continuousOn (s := Icc t₀ (t₀ + h₀)))
      refine ⟨max C₀ 0, le_max_right C₀ 0, fun dt hdt ↦ ?_⟩
      rw [npiTower_zero, pow_one, norm_sub_rev,
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hρ s)
          (hderiv_cont.intervalIntegrable t₀ (t₀ + dt))]
      have hle : ‖∫ s in t₀..(t₀ + dt), gklsGenerator (H s) L (ρ s)‖ ≤
          max C₀ 0 * |(t₀ + dt) - t₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le (le_add_of_nonneg_right hdt.1)] at hs
        exact (hC₀ s ⟨hs.1.le, hs.2.trans (by linarith [hdt.2])⟩).trans (le_max_left C₀ 0)
      simpa [abs_of_nonneg hdt.1] using hle
  | succ m ih =>
      obtain ⟨C_m, hC_m₀, hC_m⟩ := ih
        (fun k hk ↦ hQ_mem k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hQ_deg k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hg_smooth k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hg_bound k (Nat.lt_succ_of_lt hk))
        (fun r hr ↦ hUapprox r (Nat.le_succ_of_le hr))
      obtain ⟨B_m, hB_m₀, hB_m⟩ := hg_bound m (Nat.lt_succ_self m)
      obtain ⟨C_U_succ, hC_U_succ₀, hC_U_succ⟩ := hUapprox (m + 1) le_rfl
      obtain ⟨C_U_curr, hC_U_curr₀, hC_U_curr⟩ := hUapprox m (Nat.le_succ m)
      simp_rw [npiTower_succ]
      refine exists_const_norm_npiStageUpdate_sub_le hH hHerm L hρ
        (hQ_mem m (Nat.lt_succ_self m)) (hQ_deg m (Nat.lt_succ_self m)) hh₀.le
        hB_m₀ hC_U_succ₀ hC_U_curr₀ hC_m₀ (hg_smooth m (Nat.lt_succ_self m)) hB_m
        (fun dt hdt ↦ ?_) (fun dt hdt j ↦ ?_) (fun dt hdt j ↦ ?_)
      · simpa [abs_of_nonneg hdt.1] using hC_U_succ (t₀ + dt)
          ⟨le_add_of_nonneg_right hdt.1, by linarith [hdt.2]⟩ t₀
          ⟨le_rfl, le_add_of_nonneg_right hh₀.le⟩
      · have hnode := hQ_mem m (Nat.lt_succ_self m) j
        have hdiff_nn : 0 ≤ dt * (1 - (Q m).nodes j) := mul_nonneg hdt.1 (sub_nonneg.mpr hnode.2)
        have hdiff_le : dt * (1 - (Q m).nodes j) ≤ dt := by nlinarith [hdt.1, hnode.1]
        have habs_eq : |(t₀ + dt) - (t₀ + dt * (Q m).nodes j)| = dt * (1 - (Q m).nodes j) := by
          rw [show (t₀ + dt) - (t₀ + dt * (Q m).nodes j) = dt * (1 - (Q m).nodes j) by ring,
            abs_of_nonneg hdiff_nn]
        refine (hC_U_curr (t₀ + dt) ⟨le_add_of_nonneg_right hdt.1, by linarith [hdt.2]⟩
          (t₀ + dt * (Q m).nodes j)
          ⟨by nlinarith [hdt.1, hnode.1], by nlinarith [hdt.1, hdt.2, hnode.2]⟩).trans ?_
        rw [habs_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiff_nn hdiff_le (m + 1)) hC_U_curr₀
      · have hnode := hQ_mem m (Nat.lt_succ_self m) j
        have hτ_nn : 0 ≤ dt * (Q m).nodes j := mul_nonneg hdt.1 hnode.1
        have hτ_le_dt : dt * (Q m).nodes j ≤ dt := by nlinarith [hdt.1, hnode.2]
        exact (hC_m (dt * (Q m).nodes j) ⟨hτ_nn, hτ_le_dt.trans hdt.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ_nn hτ_le_dt (m + 1)) hC_m₀)

end OperatorNormErrorAnalysis

/-! ### Non-Degenerate `Fin 2` Single-Qubit Decay Witness for Orders 1–4 -/

section SingleQubitWitness

open scoped Matrix.Norms.Operator Topology
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def witnessNq : ℕ → ℕ | 0 => 1 | 1 => 1 | _ => 2

private def witnessQuad : (k : ℕ) → Quadrature.UnitRule (witnessNq k)
  | 0 => leftEndpointQuad
  | 1 => midpointQuad
  | 2 => gaussRadau3Quad
  | _ + 3 => gaussLegendre4Quad

private lemma hasDerivAt_diagonal_two {f₀ f₁ : ℝ → ℂ} {d₀ d₁ : ℂ} {t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun u ↦ Matrix.diagonal ![f₀ u, f₁ u]) (Matrix.diagonal ![d₀, d₁]) t := by
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (1 : ℂ)]
  have hfun : (fun u ↦ Matrix.diagonal ![f₀ u, f₁ u]) = fun u ↦ f₀ u • E₀ + f₁ u • E₁ := by
    ext u i j; fin_cases i <;> fin_cases j <;> simp [E₀, E₁]
  have hderiv : Matrix.diagonal ![d₀, d₁] = d₀ • E₀ + d₁ • E₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, E₁]
  rw [hfun, hderiv]; exact (h₀.smul_const E₀).fun_add (h₁.smul_const E₁)

private lemma hasDerivAt_cexp_real_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (c * u)) (c * Complex.exp (c * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c
  exact ((Complex.hasDerivAt_exp (c * t)).scomp t h1).congr_deriv (smul_eq_mul c _)

private lemma contDiff_rexp_neg_smul {n : Type*} [Fintype n] (E : Matrix n n ℂ) (m : ℕ) :
    ContDiff ℝ m (fun u : ℝ ↦ Real.exp (-u) • E) :=
  ((Real.contDiff_exp.comp (contDiff_neg (𝕜 := ℝ))).smul
    (contDiff_const (n := ⊤) (c := E))).of_le le_top

private lemma iteratedDeriv_rexp_neg_smul {n : Type*} [Fintype n] (E : Matrix n n ℂ) (m : ℕ)
    (s : ℝ) :
    iteratedDeriv m (fun u : ℝ ↦ Real.exp (-u) • E) s = ((-1 : ℝ) ^ m * Real.exp (-s)) • E := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
      rw [iteratedDeriv_succ, show (iteratedDeriv m fun u : ℝ ↦ Real.exp (-u) • E) =
        fun u : ℝ ↦ ((-1 : ℝ) ^ m * Real.exp (-u)) • E from funext ih]
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by simp)
      rw [(((hexp.const_mul ((-1 : ℝ) ^ m)).smul_const E).deriv)]; congr 1; ring

private lemma finTwo_diag_propagator (t s : ℝ) :
    TauCeti.linearPropagator (fun _ : ℝ ↦ Matrix.diagonal ![(0 : ℂ), (-1 / 2 : ℂ)]) t s =
      Matrix.diagonal ![(1 : ℂ), Complex.exp (-(t - s) / 2)] := by
  let J₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), (-1 / 2 : ℂ)]
  let V : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun τ ↦ Matrix.diagonal ![(1 : ℂ), Complex.exp ((-1 / 2 : ℂ) * τ)]
  let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun τ ↦ Matrix.diagonal ![(1 : ℂ), Complex.exp ((1 / 2 : ℂ) * τ)]
  have hV_deriv : ∀ τ, HasDerivAt V (J₀ * V τ) τ := fun τ ↦ by
    refine (hasDerivAt_diagonal_two (hasDerivAt_const τ (1 : ℂ))
      (hasDerivAt_cexp_real_mul (-1 / 2 : ℂ) τ)).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, J₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_deriv : ∀ τ, HasDerivAt W (W τ * (-J₀)) τ := fun τ ↦ by
    refine (hasDerivAt_diagonal_two (hasDerivAt_const τ (1 : ℂ))
      (hasDerivAt_cexp_real_mul (1 / 2 : ℂ) τ)).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, J₀, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hV0 : V 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hW0 : W 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hdL := (TauCeti.eq_dysonSeriesLeft_mul continuous_const hV_deriv t).symm
  have hdR : TauCeti.dysonSeries (-fun _ : ℝ ↦ J₀) s = W s := by
    have h := (TauCeti.eq_mul_dysonSeries (p := fun _ ↦ -J₀) continuous_const hW_deriv s).symm
    rwa [hW0, one_mul] at h
  rw [hV0, mul_one] at hdL
  rw [TauCeti.linearPropagator_def, hdL, hdR]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [V, W, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]; ring_nf

private lemma finTwo_exp_taylor_bound (r : ℕ) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖Matrix.diagonal ![(1 : ℂ), Complex.exp (-(t - s) / 2)] -
        Matrix.diagonal ![(1 : ℂ),
          ∑ m ∈ Finset.range (r + 1), ((-(t - s) / 2 : ℝ) : ℂ) ^ m / (m.factorial : ℂ)]‖ ≤
      ((r + 2 : ℝ) / (((r + 1).factorial : ℝ) * (r + 1 : ℝ))) * |t - s| ^ (r + 1) := by
  let x : ℝ := -(t - s) / 2
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by dsimp [x]; linarith [ht.1, ht.2, hs.1, hs.2],
    by dsimp [x]; linarith [ht.1, ht.2, hs.1, hs.2]⟩
  have hdiag :
      Matrix.diagonal ![(1 : ℂ), Complex.exp (-(t - s) / 2)] -
        Matrix.diagonal ![(1 : ℂ),
          ∑ m ∈ Finset.range (r + 1), (x : ℂ) ^ m / (m.factorial : ℂ)] =
      Matrix.diagonal ![(0 : ℂ),
        ((Real.exp x - ∑ m ∈ Finset.range (r + 1), x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x]
  have hpi : ‖![(0 : ℂ),
      ((Real.exp x - ∑ m ∈ Finset.range (r + 1), x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)]‖ ≤
      |Real.exp x - ∑ m ∈ Finset.range (r + 1), x ^ m / (m.factorial : ℝ)| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    rintro ⟨_ | _ | n, hi⟩
    · simp
    · rw [show (![(0 : ℂ),
          ((Real.exp x - ∑ m ∈ Finset.range (r + 1), x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)]
          ⟨0 + 1, hi⟩) =
        ((Real.exp x - ∑ m ∈ Finset.range (r + 1), x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) from rfl,
        Complex.norm_real, Real.norm_eq_abs]
    · omega
  rw [hdiag, linfty_opNorm_diagonal]
  refine hpi.trans ?_
  have hx_le : |x| ≤ |t - s| := by
    rw [show x = -(1 / 2 : ℝ) * (t - s) by dsimp [x]; ring, abs_mul, abs_neg,
      abs_of_pos (by norm_num)]
    linarith [abs_nonneg (t - s)]
  have hpow : |x| ^ (r + 1) ≤ |t - s| ^ (r + 1) := pow_le_pow_left₀ (abs_nonneg x) hx_le (r + 1)
  have hcoeff_nn : 0 ≤ ((r + 2 : ℝ) / (((r + 1).factorial : ℝ) * (r + 1 : ℝ))) := by positivity
  refine (Real.exp_bound hx_abs (Nat.succ_pos r)).trans ?_
  rw [mul_comm]
  refine mul_le_mul ?_ hpow (pow_nonneg (abs_nonneg x) _) hcoeff_nn
  push_cast; rw [show (r : ℝ) + 1 + 1 = r + 2 by ring]

/-- **Unconditional non-degenerate `Fin 2` single-qubit decay witness for NPI orders 1–4**:
on amplitude damping ($H = 0$, $L = |0\rangle\langle 1| \neq 0$, $\rho_0 = |1\rangle\langle 1|$ of
rank $1$) with $\rho(t) = \mathrm{diag}(1 - e^{-t}, e^{-t})$, instantiating `npiTower` with
`leftEndpointQuad`, `midpointQuad`, `gaussRadau3Quad`, and `gaussLegendre4Quad` plus
`flowForwardEuler`, `flowExplicitMidpoint`, `flowKuttaRK3`, and `flowClassicalRK4` yields positive
semidefinite iterates at every order $m$ and local truncation errors $O(\Delta t^2), \dots,
O(\Delta t^5)$ for orders $1$–$4$ on $\Delta t \in [0, 1]$. -/
theorem exists_npi_local_truncation_error_witness :
    ∃ (H : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (Nq : ℕ → ℕ)
      (Q : (k : ℕ) → Quadrature.UnitRule (Nq k))
      (Uapprox : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (C₁ C₂ C₃ C₄ : ℝ),
      L ≠ 0 ∧ (ρ 0).IsDensityMatrix ∧ (ρ 0).rank = 1 ∧
      Continuous H ∧ (∀ t, (H t).IsHermitian) ∧
      (∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t) ∧
      (∀ t ≥ 0, (ρ t).IsDensityMatrix) ∧
      (∀ k, (Q k).IsPositive) ∧ (∀ k, (Q k).IsInUnitInterval) ∧
      (∀ k < 4, (Q k).IsExactOfDegree k) ∧
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      (∀ m : ℕ, ∀ dt ∈ Icc (0 : ℝ) 1, (npiTower Q L Uapprox m 0 dt (ρ 0)).PosSemidef) ∧
      (∀ dt ∈ Icc (0 : ℝ) 1, ‖npiTower Q L Uapprox 1 0 dt (ρ 0) - ρ dt‖ ≤ C₁ * dt ^ 2) ∧
      (∀ dt ∈ Icc (0 : ℝ) 1, ‖npiTower Q L Uapprox 2 0 dt (ρ 0) - ρ dt‖ ≤ C₂ * dt ^ 3) ∧
      (∀ dt ∈ Icc (0 : ℝ) 1, ‖npiTower Q L Uapprox 3 0 dt (ρ 0) - ρ dt‖ ≤ C₃ * dt ^ 4) ∧
      (∀ dt ∈ Icc (0 : ℝ) 1, ‖npiTower Q L Uapprox 4 0 dt (ρ 0) - ρ dt‖ ≤ C₄ * dt ^ 5) := by
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
  let L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ Matrix.diagonal ![1 - Complex.exp ((-1 : ℂ) * t), Complex.exp ((-1 : ℂ) * t)]
  let J₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), (-1 / 2 : ℂ)]
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ J₀
  let Uapprox : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
    | 0, _, _ => 1
    | 1, t, s => flowForwardEuler J s (t - s)
    | 2, t, s => flowExplicitMidpoint J s (t - s)
    | 3, t, s => flowKuttaRK3 J s (t - s)
    | _ + 4, t, s => flowClassicalRK4 J s (t - s)
  have hH_cont : Continuous H := continuous_const
  have hH_herm : ∀ t, (H t).IsHermitian := fun _ ↦ isHermitian_zero
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun (congrFun h0 0) 0) 1; simp [L] at h01
  have hρ₀_eq : ρ 0 = Matrix.diagonal ![(0 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hρ₀_psd : (ρ 0).PosSemidef := hρ₀_eq ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hρ₀_dens : (ρ 0).IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hρ₀_psd, by rw [hρ₀_eq]; simp [Matrix.trace]⟩
  have hρ₀_rank : (ρ 0).rank = 1 := by
    have hle : (ρ 0).rank ≤ 1 := by
      rw [show ρ 0 = vecMulVec (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0)
        (fun j : Fin 2 ↦ if j = 1 then (1 : ℂ) else 0) by
        rw [hρ₀_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]]
      exact rank_vecMulVec_le _ _
    have hne : (ρ 0).rank ≠ 0 := fun hr0 ↦ by
      rw [rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
      have hv := congrArg (fun f ↦ f (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) 1) hr0
      rw [hρ₀_eq] at hv; simp [mulVec, dotProduct] at hv
    omega
  have hρ_deriv : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t := fun t ↦ by
    have hexp := hasDerivAt_cexp_real_mul (-1 : ℂ) t
    refine (hasDerivAt_diagonal_two (by simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub hexp)
      hexp).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, L, ρ, gklsGenerator_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hJ_eff : (fun s ↦ effectiveGenerator (H s) L) = J := by
    ext s i j; fin_cases i <;> fin_cases j <;>
      simp [J, J₀, H, L, effectiveGenerator_eq, Matrix.mul_apply]; norm_num
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
  have hg_eq : ∀ τ u : ℝ,
      TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (0 + τ) u *
        krausJumpMap L (ρ u) *
        (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (0 + τ) u)ᴴ =
      Real.exp (-u) • E₀₀ := fun τ u ↦ by
    rw [hJ_eff]
    change TauCeti.linearPropagator (fun _ : ℝ ↦ Matrix.diagonal ![(0 : ℂ), (-1 / 2 : ℂ)])
      (0 + τ) u * krausJumpMap L (ρ u) *
      (TauCeti.linearPropagator (fun _ : ℝ ↦ Matrix.diagonal ![(0 : ℂ), (-1 / 2 : ℂ)])
        (0 + τ) u)ᴴ = _
    rw [finTwo_diag_propagator]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E₀₀, L, ρ, krausJumpMap_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.real_smul, Complex.ofReal_exp]
  have hQ_pos : ∀ k, (witnessQuad k).IsPositive := fun k ↦ by
    rcases k with _ | _ | _ | k <;>
      [exact isPositive_leftEndpointQuad; exact isPositive_midpointQuad;
       exact isPositive_gaussRadau3Quad; exact isPositive_gaussLegendre4Quad]
  have hQ_mem : ∀ k, (witnessQuad k).IsInUnitInterval := fun k ↦ by
    rcases k with _ | _ | _ | k <;>
      [exact isInUnitInterval_leftEndpointQuad; exact isInUnitInterval_midpointQuad;
       exact isInUnitInterval_gaussRadau3Quad; exact isInUnitInterval_gaussLegendre4Quad]
  have hQ_deg : ∀ k < 4, (witnessQuad k).IsExactOfDegree k := fun k hk ↦ by
    rcases k with _ | _ | _ | _ | k
    · exact isExactOfDegree_leftEndpointQuad
    · exact isExactOfDegree_midpointQuad
    · exact isExactOfDegree_gaussRadau3Quad
    · exact isExactOfDegree_gaussLegendre4Quad
    · omega
  have hg_smooth : ∀ (k : ℕ), k < 4 → ∀ τ ∈ Ioc (0 : ℝ) 1, ContDiffOn ℝ (k + 1)
      (fun s ↦ TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (0 + τ) s *
        krausJumpMap L (ρ s) *
        (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) (0 + τ) s)ᴴ)
      (Icc 0 (0 + τ)) := fun k _ τ _ ↦ by
    simp_rw [hg_eq τ]; exact (contDiff_rexp_neg_smul E₀₀ (k + 1)).contDiffOn
  have hg_bound : ∀ (k : ℕ), k < 4 → ∃ B ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ s ∈ Icc (0 : ℝ) (0 + τ),
        ‖iteratedDerivWithin (k + 1)
          (fun u ↦ TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (0 + τ) u *
            krausJumpMap L (ρ u) *
            (TauCeti.linearPropagator (fun r ↦ effectiveGenerator (H r) L) (0 + τ) u)ᴴ)
          (Icc 0 (0 + τ)) s‖ ≤ B := fun k _ ↦
    ⟨‖E₀₀‖, norm_nonneg E₀₀, fun τ hτ s hs ↦ by
      rw [iteratedDerivWithin_congr (fun u _ ↦ hg_eq τ u) hs,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith [hτ.1]))
          (contDiff_rexp_neg_smul E₀₀ (k + 1)).contDiffAt hs,
        iteratedDeriv_rexp_neg_smul E₀₀ (k + 1) s, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos (-s))]
      exact mul_le_of_le_one_left (norm_nonneg E₀₀) (Real.exp_le_one_iff.mpr (by linarith [hs.1]))⟩
  have hUapprox : ∀ r ≤ 4, ∃ C_U ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖Uapprox r t s - TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s‖ ≤
        C_U * |t - s| ^ (r + 1) := fun r _ ↦
    ⟨(r + 2 : ℝ) / (((r + 1).factorial : ℝ) * (r + 1 : ℝ)), by positivity, fun t ht s hs ↦ by
      rw [hJ_eff]
      change ‖Uapprox r t s -
        TauCeti.linearPropagator (fun _ : ℝ ↦ Matrix.diagonal ![(0 : ℂ), (-1 / 2 : ℂ)]) t s‖ ≤ _
      rw [finTwo_diag_propagator t s, norm_sub_rev,
        show Uapprox r t s = Matrix.diagonal ![(1 : ℂ),
          ∑ m ∈ Finset.range (r + 1), ((-(t - s) / 2 : ℝ) : ℂ) ^ m / (m.factorial : ℂ)] by
          rcases r with _ | _ | _ | _ | _ | r
          · ext i j; fin_cases i <;> fin_cases j <;> simp [Uapprox]
          · simp only [Uapprox, J, flowForwardEuler_const]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [J₀, Finset.sum_range_succ]; ring
          · simp only [Uapprox, J, flowExplicitMidpoint_const]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [J₀, Finset.sum_range_succ]; ring
          · simp only [Uapprox, J, flowKuttaRK3_const]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [J₀, Finset.sum_range_succ]; ring
          · simp only [Uapprox, J, flowClassicalRK4_const]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [J₀, Finset.sum_range_succ]; ring
          · omega]
      exact finTwo_exp_taylor_bound r ht hs⟩
  have hmain : ∀ m : ℕ, m ≤ 4 → ∃ C ≥ 0, ∀ dt ∈ Icc (0 : ℝ) 1,
      ‖npiTower witnessQuad L Uapprox m 0 dt (ρ 0) - ρ dt‖ ≤ C * dt ^ (m + 1) := fun m hm ↦ by
    simpa only [zero_add] using exists_const_norm_npiTower_sub_le witnessQuad hH_cont hH_herm L
      hρ_deriv Uapprox (t₀ := 0) zero_lt_one m (fun k _ ↦ hQ_mem k)
      (fun k hk ↦ hQ_deg k (Nat.lt_of_lt_of_le hk hm))
      (fun k hk ↦ hg_smooth k (Nat.lt_of_lt_of_le hk hm))
      (fun k hk ↦ hg_bound k (Nat.lt_of_lt_of_le hk hm))
      (fun r hr ↦ by simpa only [zero_add] using hUapprox r (Nat.le_trans hr hm))
  obtain ⟨C₁, hC₁₀, hC₁⟩ := hmain 1 (by decide)
  obtain ⟨C₂, hC₂₀, hC₂⟩ := hmain 2 (by decide)
  obtain ⟨C₃, hC₃₀, hC₃⟩ := hmain 3 (by decide)
  obtain ⟨C₄, hC₄₀, hC₄⟩ := hmain 4 le_rfl
  exact ⟨H, L, ρ, witnessNq, witnessQuad, Uapprox, C₁, C₂, C₃, C₄, hL_ne, hρ₀_dens, hρ₀_rank,
    hH_cont, hH_herm, hρ_deriv,
    fun t ht ↦ isDensityMatrix_of_hasDerivAt_gklsGenerator hH_cont hH_herm L hρ_deriv ht hρ₀_dens,
    hQ_pos, hQ_mem, hQ_deg, hC₁₀, hC₂₀, hC₃₀, hC₄₀,
    fun m dt hdt ↦ posSemidef_npiTower witnessQuad (fun k j ↦ (hQ_pos k j).le) hQ_mem L Uapprox
      hdt.1 hρ₀_psd m,
    hC₁, hC₂, hC₃, hC₄⟩

end SingleQubitWitness

end Papers.arxiv_2511_12012
