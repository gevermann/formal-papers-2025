module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.GilesSelingerU2

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Ancilla-Free Synthesis of `SU_{2^m}(ℛ_8)` (Theorem `thm:gsone`)

This module formalizes Giles & Selinger's Lemma 7 as cited in Section 6 (`thm:gsone`) of
Linh Dinh & Neil J. Ross, *Contributions to the Theory of Clifford-Cyclotomic Circuits*
(`arXiv:2508.14674`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Every `U ∈ U_{2^m}(ℛ_8)` with `det(U) = 1` admits an ancilla-free `m`-qubit exact circuit over
  `𝒢_8` (`thm_gsone`).
* A compiling counterexample (`thm_gsone_counterexample`) showing that the literal statement at
  `main.tex:760`, which omits unitarity, is false (`[[1, 1], [0, 1]] ∈ SL_2(ℛ_8)` is not unitary
  and hence not representable over `𝒢_8`).
* A non-degenerate joint non-vacuity witness (`thm_gsone_witness`).

## Main results

* `Papers.arxiv_2508_14674.thm_gsone`: ancilla-free synthesis of `SU_{2^m}(ℛ_8)` over `𝒢_8`.
* `Papers.arxiv_2508_14674.thm_gsone_counterexample`: non-unitary `SL_2(ℛ_8)` counterexample.
* `Papers.arxiv_2508_14674.thm_gsone_witness`: non-degenerate witness in `SU_2(ℛ_8)`.
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix

/-- Two-level `SU_2(ℛ_8)` generators `{G_T, G_H, G_X}` on `Fin N`. -/
private def IsGenSU2 {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∃ (j j' : Fin N) (hne : j ≠ j'), G = twoLevelOp matGT j j' hne) ∨
  (∃ (j j' : Fin N) (hne : j ≠ j'), G = twoLevelOp matGH j j' hne) ∨
  (∃ (j j' : Fin N) (hne : j ≠ j'), G = twoLevelOp matGX j j' hne)

/-- Active two-level `SU_2(ℛ_8)` generators acting only on coordinates `≥ j₀`. -/
private def IsActiveGenSU2 {N : ℕ} (j₀ : Fin N) (G : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∃ (a b : Fin N) (hne : a ≠ b), j₀ ≤ a ∧ j₀ ≤ b ∧ G = twoLevelOp matGT a b hne) ∨
  (∃ (a b : Fin N) (hne : a ≠ b), j₀ ≤ a ∧ j₀ ≤ b ∧ G = twoLevelOp matGH a b hne) ∨
  (∃ (a b : Fin N) (hne : a ≠ b), j₀ ≤ a ∧ j₀ ≤ b ∧ G = twoLevelOp matGX a b hne)

private theorem isActiveGenSU2_isGen {N : ℕ} {j₀ : Fin N} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : IsActiveGenSU2 j₀ G) : IsGenSU2 G := by
  rcases hG with ⟨a, b, hne, _, _, rfl⟩ | ⟨a, b, hne, _, _, rfl⟩ | ⟨a, b, hne, _, _, rfl⟩
  · exact Or.inl ⟨a, b, hne, rfl⟩
  · exact Or.inr (Or.inl ⟨a, b, hne, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, b, hne, rfl⟩)

private theorem matGT_mem_su8 : matGT ∈ unitaryMatrices (ringR 8) 2 ∧ matGT.det = 1 := by
  have hzz : zeta 8 * (starRingEnd ℂ) (zeta 8) = 1 := by
    rw [← RCLike.star_def, mul_comm]; exact star_zeta_eight_mul
  have hzz' : (starRingEnd ℂ) (zeta 8) * zeta 8 = 1 := by
    rw [← RCLike.star_def]; exact star_zeta_eight_mul
  refine ⟨mem_unitaryMatrices_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j => ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matGT_apply, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, hzz, hzz']
  · fin_cases i <;> fin_cases j
    · simpa [matGT_apply] using zeta_mem_ringR 8
    · simp [matGT_apply]
    · simp [matGT_apply]
    · simpa [matGT_apply] using star_mem_ringR (by norm_num) (zeta_mem_ringR 8)
  · rw [Matrix.det_fin_two]; simp [matGT_apply, hzz]

private theorem matGH_mem_su8 : matGH ∈ unitaryMatrices (ringR 8) 2 ∧ matGH.det = 1 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨mem_unitaryMatrices_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j => ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matGH_apply, Matrix.mul_apply, Matrix.star_apply, hsq]; norm_num
  · fin_cases i <;> fin_cases j <;> simp only [matGH_apply]
    · simpa using inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)
    · simpa using inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)
    · exact mul_mem (inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num))
        (neg_mem (one_mem _))
    · simpa using inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)
  · rw [Matrix.det_fin_two]; simp [matGH_apply, hsq]; norm_num

private theorem matGX_mem_su8 : matGX ∈ unitaryMatrices (ringR 8) 2 ∧ matGX.det = 1 := by
  refine ⟨mem_unitaryMatrices_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j => ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matGX_apply, Matrix.mul_apply, Matrix.star_apply]
  · fin_cases i <;> fin_cases j <;> simp [matGX_apply]
  · rw [Matrix.det_fin_two]; simp [matGX_apply]

private theorem twoLevelOp_det {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    {a b : Fin N} (hne : a ≠ b) : (twoLevelOp M a b hne).det = M.det := by
  have hN2 : 2 ≤ N := by
    have := a.isLt; have := b.isLt
    by_contra hlt; apply hne; ext; omega
  let e0 : Fin N := ⟨0, by omega⟩
  let e1 : Fin N := ⟨1, by omega⟩
  have h01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; simp [e0, e1] at this
  let τ₁ : Equiv.Perm (Fin N) := Equiv.swap e0 a
  let τ₂ : Equiv.Perm (Fin N) := Equiv.swap e1 (τ₁.symm b)
  let σ : Equiv.Perm (Fin N) := τ₂.trans τ₁
  have hσ0 : σ e0 = a := by
    have hne' : τ₁.symm b ≠ e0 := fun h => hne (by
      have := congrArg τ₁ h; simp [τ₁] at this; exact this.symm)
    have hne1 : e0 ≠ τ₁.symm b := hne'.symm
    dsimp only [σ]
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01 hne1, Equiv.swap_apply_left]
  have hσ1 : σ e1 = b := by simp [σ, τ₂]
  have hre : (Matrix.reindex σ.symm σ.symm (twoLevelOp M a b hne)).det =
      (twoLevelOp M a b hne).det := Matrix.det_reindex_self σ.symm _
  rw [← hre]
  let eSplit : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
    { toFun := fun s => match s with
        | Sum.inl k => ⟨k.val, by omega⟩
        | Sum.inr k => ⟨k.val + 2, by omega⟩
      invFun := fun i => if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
      left_inv := fun s => by cases s with
        | inl k => simp [k.isLt]
        | inr k =>
          have hnot : ¬ (k.val + 2 < 2) := by omega
          simp [hnot]
      right_inv := fun i => by
        dsimp only; split_ifs with h
        · ext; rfl
        · ext; dsimp only; omega }
  have he0 : eSplit (Sum.inl 0) = e0 := rfl
  have he1 : eSplit (Sum.inl 1) = e1 := rfl
  have hre2 : (Matrix.reindex eSplit.symm eSplit.symm
      (Matrix.reindex σ.symm σ.symm (twoLevelOp M a b hne))).det =
      (Matrix.reindex σ.symm σ.symm (twoLevelOp M a b hne)).det :=
    Matrix.det_reindex_self eSplit.symm _
  rw [← hre2]
  have hblock : Matrix.reindex eSplit.symm eSplit.symm
      (Matrix.reindex σ.symm σ.symm (twoLevelOp M a b hne)) =
      Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ) := by
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [he0, he1, hσ0, hσ1, twoLevelOp_apply, hne, hne.symm]
      | inr j =>
        have hj1 : σ (eSplit (Sum.inr j)) ≠ a := fun h => by
          have := σ.injective (h.trans hσ0.symm)
          have := congrArg Fin.val this; simp [eSplit, e0] at this
        have hj2 : σ (eSplit (Sum.inr j)) ≠ b := fun h => by
          have := σ.injective (h.trans hσ1.symm)
          have := congrArg Fin.val this; simp [eSplit, e1] at this
        fin_cases i <;>
          simp [he0, he1, hσ0, hσ1, twoLevelOp_apply, hj1, hj2, hne, hne.symm,
            Ne.symm hj1, Ne.symm hj2]
    | inr i =>
      have hi1 : σ (eSplit (Sum.inr i)) ≠ a := fun h => by
        have := σ.injective (h.trans hσ0.symm)
        have := congrArg Fin.val this; simp [eSplit, e0] at this
      have hi2 : σ (eSplit (Sum.inr i)) ≠ b := fun h => by
        have := σ.injective (h.trans hσ1.symm)
        have := congrArg Fin.val this; simp [eSplit, e1] at this
      cases c with
      | inl j =>
        fin_cases j <;> simp [he0, he1, hσ0, hσ1, twoLevelOp_apply, hi1, hi2]
      | inr j =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, twoLevelOp_apply,
          hi1, hi2, false_and, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
        have hiff : σ (eSplit (Sum.inr i)) = σ (eSplit (Sum.inr j)) ↔ i = j := by
          rw [σ.injective.eq_iff, eSplit.injective.eq_iff, Sum.inr.injEq]
        rw [if_congr hiff rfl rfl]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem isGenSU2_mem_and_det {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ} (hG : IsGenSU2 G) :
    G ∈ unitaryMatrices (ringR 8) N ∧ G.det = 1 := by
  have htwo : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin N) (hne : a ≠ b),
      M ∈ unitaryMatrices (ringR 8) 2 → M.det = 1 →
      twoLevelOp M a b hne ∈ unitaryMatrices (ringR 8) N ∧ (twoLevelOp M a b hne).det = 1 := by
    intro M a b hne hM hdet
    refine ⟨mem_unitaryMatrices_iff.mpr ⟨twoLevelOp_mem_unitaryGroup
      (mem_unitaryMatrices_iff.mp hM).1 hne, fun i j => ?_⟩,
      (twoLevelOp_det M hne).trans hdet⟩
    simp only [twoLevelOp_apply]
    split_ifs
    · exact (mem_unitaryMatrices_iff.mp hM).2 0 0
    · exact (mem_unitaryMatrices_iff.mp hM).2 0 1
    · exact (mem_unitaryMatrices_iff.mp hM).2 1 0
    · exact (mem_unitaryMatrices_iff.mp hM).2 1 1
    · exact one_mem _
    · exact zero_mem _
  rcases hG with ⟨a, b, hne, rfl⟩ | ⟨a, b, hne, rfl⟩ | ⟨a, b, hne, rfl⟩
  · exact htwo _ a b hne matGT_mem_su8.1 matGT_mem_su8.2
  · exact htwo _ a b hne matGH_mem_su8.1 matGH_mem_su8.2
  · exact htwo _ a b hne matGX_mem_su8.1 matGX_mem_su8.2

private theorem list_prod_isGenSU2_mem_and_det {N : ℕ} {L : List (Matrix (Fin N) (Fin N) ℂ)}
    (hL : ∀ G ∈ L, IsGenSU2 G) :
    L.prod ∈ unitaryMatrices (ringR 8) N ∧ L.prod.det = 1 := by
  induction L with
  | nil => exact ⟨unitaryMatrices_one (ringR 8) N, by simp⟩
  | cons G L ih =>
    rw [List.prod_cons, Matrix.det_mul]
    have hG := isGenSU2_mem_and_det (hL G List.mem_cons_self)
    have hL' := ih fun F hF => hL F (List.mem_cons_of_mem G hF)
    exact ⟨unitaryMatrices_mul hG.1 hL'.1, by rw [hG.2, hL'.2, mul_one]⟩

private theorem list_prod_isGenSU2_hasExactRep {m : ℕ} (hm : 2 ≤ m)
    {L : List (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)}
    (hL : ∀ G ∈ L, IsGenSU2 G) : HasExactRepWithAncillas 8 m 0 L.prod := by
  induction L with
  | nil => exact ⟨[], exactRepWithAncillas_one 8 m 0⟩
  | cons G L ih =>
    rw [List.prod_cons]
    have hG : HasExactRepWithAncillas 8 m 0 G := by
      rcases hL G List.mem_cons_self with
        ⟨a, b, hne, rfl⟩ | ⟨a, b, hne, rfl⟩ | ⟨a, b, hne, rfl⟩
      · exact hasExactRepWithAncillas_zero_twoLevel_GT hm hne
      · exact hasExactRepWithAncillas_zero_twoLevel_GH hm hne
      · exact hasExactRepWithAncillas_zero_twoLevel_GX hm hne
    exact hasExactRepWithAncillas_mul (ih fun F hF => hL F (List.mem_cons_of_mem G hF)) hG

private theorem twoLevelOp_pow {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    {a b : Fin N} (hne : a ≠ b) (r : ℕ) :
    twoLevelOp M a b hne ^ r = twoLevelOp (M ^ r) a b hne := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j; simp only [twoLevelOp_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  | succ r ih =>
    rw [pow_succ, ih, pow_succ, twoLevelOp_mul]

private theorem isGenSU2_conjTranspose_prod {N : ℕ} {L : List (Matrix (Fin N) (Fin N) ℂ)}
    (hL : ∀ G ∈ L, IsGenSU2 G) :
    ∃ K : List (Matrix (Fin N) (Fin N) ℂ), (∀ G ∈ K, IsGenSU2 G) ∧ K.prod = L.prodᴴ := by
  have hGT7 : matGTᴴ = matGT ^ 7 := by
    have h7 : star (zeta 8) = zeta 8 ^ 7 := by
      rw [star_zeta_eight, show zeta 8 ^ 7 = zeta 8 ^ 4 * zeta 8 ^ 3 by ring, zeta_eight_pow_four]
      ring
    have h7s : zeta 8 = star (zeta 8) ^ 7 := by
      calc zeta 8 = star (star (zeta 8)) := (star_star _).symm
        _ = star (zeta 8 ^ 7) := by rw [h7]
        _ = star (zeta 8) ^ 7 := star_pow _ 7
    have hpow : ∀ r : ℕ, matGT ^ r = Matrix.of fun i j : Fin 2 =>
        if i = j then (if i = 0 then zeta 8 ^ r else star (zeta 8) ^ r) else 0 := by
      intro r; induction r with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ r ih =>
        rw [pow_succ, ih]; ext i j
        fin_cases i <;> fin_cases j <;> simp [matGT_apply, Matrix.mul_apply, pow_succ]
    rw [hpow 7]; ext i j
    fin_cases i <;> fin_cases j
    · simp [matGT_apply, Matrix.conjTranspose_apply, h7]
    · simp [matGT_apply, Matrix.conjTranspose_apply]
    · simp [matGT_apply, Matrix.conjTranspose_apply]
    · simpa [matGT_apply, Matrix.conjTranspose_apply] using h7s
  have hGH7 : matGHᴴ = matGH ^ 7 := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hGH2 : matGH * matGH = matGX := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matGH_apply, matGX_apply, Matrix.mul_apply, hsq]; norm_num
    have hGX2 : matGX * matGX = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matGX_apply, Matrix.mul_apply]
    have hGH8 : matGH ^ 8 = 1 := by
      calc matGH ^ 8 = (matGH * matGH) * (matGH * matGH) * ((matGH * matGH) * (matGH * matGH)) := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = (matGX * matGX) * (matGX * matGX) := by rw [hGH2]
        _ = (-1) * (-1) := by rw [hGX2]
        _ = 1 := by simp
    have hGHu : matGHᴴ * matGH = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp matGH_mem_su8.1).1
    calc matGHᴴ = matGHᴴ * 1 := (mul_one _).symm
      _ = matGHᴴ * (matGH * matGH ^ 7) := by rw [← pow_succ', hGH8]
      _ = (matGHᴴ * matGH) * matGH ^ 7 := by rw [mul_assoc]
      _ = matGH ^ 7 := by rw [hGHu, one_mul]
  have hGX3 : matGXᴴ = matGX ^ 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matGX_apply, Matrix.conjTranspose_apply, pow_succ, Matrix.mul_apply]
  induction L with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp⟩
  | cons G L ih =>
    obtain ⟨K, hK, hKeq⟩ := ih fun F hF => hL F (List.mem_cons_of_mem G hF)
    have hG_inv : ∃ J : List (Matrix (Fin N) (Fin N) ℂ),
        (∀ F ∈ J, IsGenSU2 F) ∧ J.prod = Gᴴ := by
      rcases hL G List.mem_cons_self with
        ⟨a, b, hne, rfl⟩ | ⟨a, b, hne, rfl⟩ | ⟨a, b, hne, rfl⟩
      · refine ⟨List.replicate 7 (twoLevelOp matGT a b hne), fun F hF => ?_, ?_⟩
        · rw [(List.mem_replicate.mp hF).2]; exact Or.inl ⟨a, b, hne, rfl⟩
        · rw [List.prod_replicate, twoLevelOp_pow, ← hGT7, twoLevelOp_conjTranspose]
      · refine ⟨List.replicate 7 (twoLevelOp matGH a b hne), fun F hF => ?_, ?_⟩
        · rw [(List.mem_replicate.mp hF).2]; exact Or.inr (Or.inl ⟨a, b, hne, rfl⟩)
        · rw [List.prod_replicate, twoLevelOp_pow, ← hGH7, twoLevelOp_conjTranspose]
      · refine ⟨List.replicate 3 (twoLevelOp matGX a b hne), fun F hF => ?_, ?_⟩
        · rw [(List.mem_replicate.mp hF).2]; exact Or.inr (Or.inr ⟨a, b, hne, rfl⟩)
        · rw [List.prod_replicate, twoLevelOp_pow, ← hGX3, twoLevelOp_conjTranspose]
    obtain ⟨J, hJ, hJeq⟩ := hG_inv
    refine ⟨K ++ J, fun F hF => ?_, ?_⟩
    · rcases List.mem_append.mp hF with h | h
      · exact hK F h
      · exact hJ F h
    · rw [List.prod_append, hKeq, hJeq, List.prod_cons, Matrix.conjTranspose_mul]

/-- An active generator fixes every basis coordinate `< j₀`. -/
private theorem isActiveGenSU2_fixes_lt {N : ℕ} {j₀ : Fin N} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : IsActiveGenSU2 j₀ G) {i : Fin N} (hi : i < j₀) (j : Fin N) :
    G i j = if i = j then 1 else 0 := by
  have htwo : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin N) (hne : a ≠ b),
      j₀ ≤ a → j₀ ≤ b → twoLevelOp M a b hne i j = if i = j then 1 else 0 := by
    intro M a b hne ha hb
    have hia : i ≠ a := ne_of_lt (lt_of_lt_of_le hi ha)
    have hib : i ≠ b := ne_of_lt (lt_of_lt_of_le hi hb)
    simp [twoLevelOp_apply, hia, hib]
  rcases hG with ⟨a, b, hne, ha, hb, rfl⟩ | ⟨a, b, hne, ha, hb, rfl⟩ | ⟨a, b, hne, ha, hb, rfl⟩
  · exact htwo _ a b hne ha hb
  · exact htwo _ a b hne ha hb
  · exact htwo _ a b hne ha hb

/-- A product of active generators fixes every vector coordinate `< j₀`. -/
private theorem list_prod_isActiveGenSU2_mulVec_lt {N : ℕ} {j₀ : Fin N}
    {L : List (Matrix (Fin N) (Fin N) ℂ)} (hL : ∀ G ∈ L, IsActiveGenSU2 j₀ G)
    (v : Fin N → ℂ) {i : Fin N} (hi : i < j₀) :
    (L.prod *ᵥ v) i = v i := by
  induction L with
  | nil => simp
  | cons G L ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · rw [isActiveGenSU2_fixes_lt (hL G List.mem_cons_self) hi i]
      simp only [↓reduceIte, one_mul]
      exact ih fun F hF => hL F (List.mem_cons_of_mem G hF)
    · intro k _ hk
      rw [isActiveGenSU2_fixes_lt (hL G List.mem_cons_self) hi k]
      simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- One pair step `(G_H)_{[a, b]} * (G_T)_{[b, c]}^ℓ` on active indices `a, b, c`. -/
private theorem su2_pair_step {N : ℕ} {j₀ a b c : Fin N}
    (ha : j₀ ≤ a) (hb : j₀ ≤ b) (hc : j₀ ≤ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {v : Fin N → ℂ} {k ℓ : ℕ}
    (hk : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8)
    (hres : res8 ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v a, hk a⟩ =
            res8 (zeta8Elem ^ ℓ * ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v b, hk b⟩)) :
    let S : List (Matrix (Fin N) (Fin N) ℂ) :=
      twoLevelOp matGH a b hab :: List.replicate ℓ (twoLevelOp matGT b c hbc)
    (∀ G ∈ S, IsActiveGenSU2 j₀ G) ∧
    ∃ hk' : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) i ∈ cycloInt 8,
      let w : Fin N → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i, hk i⟩
      let w' : Fin N → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) i, hk' i⟩
      sqrtTwoElem * w' a = w a + zeta8Elem ^ ℓ * w b ∧
      sqrtTwoElem * (-w' b) = w a - zeta8Elem ^ ℓ * w b ∧
      w' c = (-zeta8Elem ^ 3) ^ ℓ * w c ∧
      (∀ i, i ≠ a → i ≠ b → i ≠ c → w' i = w i) := by
  intro S
  have hS_act : ∀ G ∈ S, IsActiveGenSU2 j₀ G := fun G hG => by
    rcases List.mem_cons.mp hG with rfl | hG'
    · exact Or.inr (Or.inl ⟨a, b, hab, ha, hb, rfl⟩)
    · rw [(List.mem_replicate.mp hG').2]; exact Or.inl ⟨b, c, hbc, hb, hc, rfl⟩
  have hGT_pow : ∀ r : ℕ, matGT ^ r = Matrix.of fun i j : Fin 2 =>
      if i = j then (if i = 0 then zeta 8 ^ r else star (zeta 8) ^ r) else 0 := by
    intro r; induction r with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ r ih =>
      rw [pow_succ, ih]; ext i j
      fin_cases i <;> fin_cases j <;> simp [matGT_apply, Matrix.mul_apply, pow_succ]
  set w : Fin N → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i, hk i⟩
  obtain ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩ := sqrtTwoElem_dvd_add_sub_of_res8_eq hres
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  let v₁ := (twoLevelOp matGT b c hbc ^ ℓ) *ᵥ v
  have hv₁ : ∀ i, v₁ i = if i = b then zeta 8 ^ ℓ * v b
      else if i = c then star (zeta 8) ^ ℓ * v c else v i := fun i => by
    dsimp only [v₁]
    rw [twoLevelOp_pow, twoLevelOp_mulVec, hGT_pow ℓ]
    by_cases hib : i = b
    · subst hib; simp
    · by_cases hic : i = c
      · subst hic; simp [hbc.symm]
      · simp [hib, hic]
  have hS_vec : ∀ i, (S.prod *ᵥ v) i =
      if i = a then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v a + zeta 8 ^ ℓ * v b)
      else if i = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-v a + zeta 8 ^ ℓ * v b)
      else if i = c then star (zeta 8) ^ ℓ * v c
      else v i := fun i => by
    simp only [S, List.prod_cons, List.prod_replicate, ← Matrix.mulVec_mulVec]
    change (twoLevelOp matGH a b hab *ᵥ v₁) i = _
    rw [twoLevelOp_mulVec]
    by_cases hia : i = a
    · rw [hia]
      simp only [↓reduceIte, matGH_apply, hv₁ a, hv₁ b, hab, hac,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, false_and]
      ring
    · by_cases hib : i = b
      · rw [hib]
        simp only [hab.symm, ↓reduceIte, matGH_apply, hv₁ a, hv₁ b, hab, hac,
          show (1 : Fin 2) ≠ 0 by decide, and_false, and_self]
        ring
      · simp only [hia, hib, ↓reduceIte, hv₁ i]
  have hwa_val : ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) a = (wa : ℂ) := by
    apply mul_left_cancel₀ hne
    have hv := congrArg Subtype.val hwa.symm
    push_cast [sqrtTwoElem_coe, w, zeta8Elem_coe] at hv
    rw [hv, hS_vec a]
    simp only [↓reduceIte, Complex.ofReal_inv]
    field_simp [hne]
  have hwb_val : ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) b = (-wb : ℂ) := by
    apply mul_left_cancel₀ hne
    have hv := congrArg Subtype.val hwb.symm
    push_cast [sqrtTwoElem_coe, w, zeta8Elem_coe] at hv
    rw [show ((Real.sqrt 2 : ℝ) : ℂ) * (-wb : ℂ) = -(((Real.sqrt 2 : ℝ) : ℂ) * (wb : ℂ)) by ring,
      hv, hS_vec b]
    simp only [hab.symm, ↓reduceIte, Complex.ofReal_inv]
    field_simp [hne]; ring
  have hwc_val : ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) c =
      (((-zeta8Elem ^ 3) ^ ℓ * w c : cycloInt 8) : ℂ) := by
    rw [hS_vec c]
    simp only [hac.symm, hbc.symm, ↓reduceIte]
    push_cast [w, zeta8Elem_coe]
    rw [star_zeta_eight]; ring
  have hk' : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) i ∈ cycloInt 8 := fun i => by
    by_cases hia : i = a
    · rw [hia, hwa_val]; exact wa.2
    · by_cases hib : i = b
      · rw [hib, hwb_val]; exact (-wb).2
      · by_cases hic : i = c
        · rw [hic, hwc_val]; exact ((-zeta8Elem ^ 3) ^ ℓ * w c).2
        · rw [hS_vec i]; simp only [hia, hib, hic, ↓reduceIte]; exact hk i
  refine ⟨hS_act, hk', ?_, ?_, ?_, ?_⟩
  · dsimp only
    have h1 : (⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) a, hk' a⟩ : cycloInt 8) = wa :=
      Subtype.ext hwa_val
    rw [h1, hwa]
  · dsimp only
    have h1 : -(⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) b, hk' b⟩ : cycloInt 8) = wb :=
      Subtype.ext (by push_cast [hwb_val]; ring)
    rw [h1, hwb]
  · exact Subtype.ext hwc_val
  · intro i hia hib hic
    exact Subtype.ext (by
      change ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (S.prod *ᵥ v) i = ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i
      rw [hS_vec i]; simp [hia, hib, hic])

/-- Multiplying by `(-ζ_8^3)^ℓ` preserves `res8 = (true, true)` and preserves
`res8 ∈ {(true, false), (false, true)}`. -/
private theorem res8_star_zeta8Elem_pow_inv (ℓ : ℕ) (u : cycloInt 8) :
    (res8 ((-zeta8Elem ^ 3) ^ ℓ * u) = (true, true) ↔ res8 u = (true, true)) ∧
    ((res8 ((-zeta8Elem ^ 3) ^ ℓ * u) = (true, false) ∨
      res8 ((-zeta8Elem ^ 3) ^ ℓ * u) = (false, true)) ↔
     (res8 u = (true, false) ∨ res8 u = (false, true))) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', mul_assoc, res8_star_zeta8Elem_mul]
    rcases ih with ⟨h1, h2⟩
    cases h : res8 ((-zeta8Elem ^ 3) ^ ℓ * u) with
    | mk x y =>
      rw [h] at h1 h2
      cases x <;> cases y <;> simp_all

/-- Reducing a single active unit column vector `v ∈ ℛ_8^N` (`v i = 0` for `i < j₀`, `j₀ + 2 < N`)
to `e_{j₀}` using ONLY active two-level `SU_2(ℛ_8)` generators `{G_T, G_H, G_X}`. -/
private theorem reduce_col_su2 {N : ℕ} {j₀ : Fin N} (hj₀ : j₀.val + 2 < N)
    (v : Fin N → ℂ) (hunit : IsUnitVec v) (hv : ∀ i, v i ∈ ringR 8)
    (hlt : ∀ i < j₀, v i = 0) :
    ∃ L : List (Matrix (Fin N) (Fin N) ℂ),
      (∀ G ∈ L, IsActiveGenSU2 j₀ G) ∧ L.prod *ᵥ v = fun i => if i = j₀ then 1 else 0 := by
  have hexists_third : ∀ (a b : Fin N), ∃ c : Fin N, j₀ ≤ c ∧ c ≠ a ∧ c ≠ b := by
    intro a b
    let s : Finset (Fin N) := Finset.univ.filter fun i => j₀ ≤ i
    have hcard : 3 ≤ s.card := by
      have hsub : ({j₀, ⟨j₀.val + 1, by omega⟩, ⟨j₀.val + 2, by omega⟩} : Finset (Fin N)) ⊆ s := by
        intro x hx
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> (simp only [Fin.le_iff_val_le_val]; omega)
      have h12 : j₀ ≠ ⟨j₀.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h13 : j₀ ≠ ⟨j₀.val + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h23 : (⟨j₀.val + 1, by omega⟩ : Fin N) ≠ ⟨j₀.val + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      calc 3 = ({j₀, ⟨j₀.val + 1, by omega⟩, ⟨j₀.val + 2, by omega⟩} : Finset (Fin N)).card := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
        _ ≤ s.card := Finset.card_le_card hsub
    have hpos : 0 < ((s.erase a).erase b).card := by
      have h1 : s.card - 1 ≤ (s.erase a).card := Finset.pred_card_le_card_erase
      have h2 : (s.erase a).card - 1 ≤ ((s.erase a).erase b).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hc1 := Finset.mem_of_mem_erase hc
    have hca : c ≠ a := (Finset.mem_erase.mp hc1).1
    have hcs := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc1)).2
    exact ⟨c, hcs, hca, hcb⟩
  suffices h : ∀ k : ℕ, ∀ (v : Fin N → ℂ) (hunit : IsUnitVec v) (hv : ∀ i, v i ∈ ringR 8),
      (∀ i < j₀, v i = 0) → sdeVec8 v hv = k →
      ∃ L : List (Matrix (Fin N) (Fin N) ℂ),
        (∀ G ∈ L, IsActiveGenSU2 j₀ G) ∧ L.prod *ᵥ v = fun i => if i = j₀ then 1 else 0 from
    h (sdeVec8 v hv) v hunit hv hlt rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hunit hv hlt hsde
    rcases k with _ | k'
    · obtain ⟨j', r, hr, hv_eq⟩ := sdeVec8_eq_zero_unit_vec hunit hv hsde
      have hj'_ge : j₀ ≤ j' := by
        by_contra hlt'
        have h0 := hlt j' (lt_of_not_ge hlt')
        rw [hv_eq j'] at h0
        simp only [↓reduceIte] at h0
        exact pow_ne_zero r (zeta_ne_zero 8) h0
      let L₁ : List (Matrix (Fin N) (Fin N) ℂ) :=
        if hne : j₀ = j' then [] else [twoLevelOp matGX j₀ j' hne]
      have hL₁_act : ∀ G ∈ L₁, IsActiveGenSU2 j₀ G := fun G hG => by
        dsimp only [L₁] at hG; split_ifs at hG with hne
        · exact absurd hG List.not_mem_nil
        · rw [List.mem_singleton.mp hG]; exact Or.inr (Or.inr ⟨j₀, j', hne, le_rfl, hj'_ge, rfl⟩)
      have hv₁ : L₁.prod *ᵥ v = fun i => if i = j₀ then zeta 8 ^ r else 0 := by
        ext i; dsimp only [L₁]
        by_cases hne : j₀ = j'
        · subst hne; simp [hv_eq]
        · simp only [hne, ↓reduceDIte]
          rw [List.prod_singleton, twoLevelOp_mulVec]
          by_cases hi : i = j₀
          · subst hi; simp [matGX_apply, hv_eq, hne]
          · by_cases hi' : i = j'
            · subst hi'; simp [matGX_apply, hv_eq, hne, Ne.symm hne]
            · simp [hi, hi', hv_eq]
      let j₁ : Fin N := ⟨j₀.val + 1, by omega⟩
      have hne01 : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; simp [j₁] at this
      have hj₁_ge : j₀ ≤ j₁ := Fin.le_iff_val_le_val.mpr (by simp [j₁])
      let L₂ : List (Matrix (Fin N) (Fin N) ℂ) :=
        List.replicate (8 - r) (twoLevelOp matGT j₀ j₁ hne01)
      have hL₂_act : ∀ G ∈ L₂, IsActiveGenSU2 j₀ G := fun G hG => by
        rw [(List.mem_replicate.mp hG).2]; exact Or.inl ⟨j₀, j₁, hne01, le_rfl, hj₁_ge, rfl⟩
      have hGT_pow : ∀ n : ℕ, matGT ^ n = Matrix.of fun a b : Fin 2 =>
          if a = b then (if a = 0 then zeta 8 ^ n else star (zeta 8) ^ n) else 0 := by
        intro n; induction n with
        | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
        | succ n ihn =>
          rw [pow_succ, ihn]; ext a b
          fin_cases a <;> fin_cases b <;> simp [matGT_apply, Matrix.mul_apply, pow_succ]
      refine ⟨L₂ ++ L₁, fun G hG => ?_, ?_⟩
      · rcases List.mem_append.mp hG with h | h
        · exact hL₂_act G h
        · exact hL₁_act G h
      · rw [List.prod_append, ← Matrix.mulVec_mulVec, hv₁]
        simp only [L₂, List.prod_replicate]
        rw [twoLevelOp_pow]
        ext i
        rw [twoLevelOp_mulVec, hGT_pow (8 - r)]
        by_cases hi : i = j₀
        · subst hi
          simp only [↓reduceIte, Matrix.of_apply, show (0 : Fin 2) ≠ 1 by decide,
            add_zero, hne01.symm, mul_zero, ← pow_add,
            Nat.sub_add_cancel (le_of_lt hr), zeta_pow_self (n := 8) (by norm_num)]
        · by_cases hi1 : i = j₁
          · subst hi1; simp [hi]
          · simp [hi, hi1]
    · suffices hinner : ∀ μ : ℕ, ∀ (v : Fin N → ℂ) (hunit : IsUnitVec v) (hv : ∀ i, v i ∈ ringR 8),
          (∀ i < j₀, v i = 0) →
          (hk_cl : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v i ∈ cycloInt 8) →
          let w : Fin N → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v i, hk_cl i⟩
          3 * (Finset.univ.filter fun i => res8 (w i) = (true, false) ∨
                res8 (w i) = (false, true)).card +
              (Finset.univ.filter fun i => res8 (w i) = (true, true)).card = μ →
          ∃ L : List (Matrix (Fin N) (Fin N) ℂ),
            (∀ G ∈ L, IsActiveGenSU2 j₀ G) ∧ L.prod *ᵥ v = fun i => if i = j₀ then 1 else 0 by
        have hk_cl : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v i ∈ cycloInt 8 := fun i => by
          rw [← hsde]; exact sdeVec8_spec v hv i
        exact hinner _ v hunit hv hlt hk_cl rfl
      intro μ
      induction μ using Nat.strong_induction_on with
      | ind μ ihμ =>
        intro v hunit hv hlt hk_cl w hμ
        set A := Finset.univ.filter fun i : Fin N => res8 (w i) = (true, true)
        set B := Finset.univ.filter fun i : Fin N =>
          res8 (w i) = (true, false) ∨ res8 (w i) = (false, true)
        obtain ⟨hA_even, hB_even⟩ := res8_parity_of_unit_vec hunit (by omega) hk_cl
        have hge_of_ne_ff : ∀ i : Fin N, res8 (w i) ≠ (false, false) → j₀ ≤ i := by
          intro i hne
          by_contra hlt'
          apply hne
          have hw0 : w i = 0 := Subtype.ext (by simp [w, hlt i (lt_of_not_ge hlt')])
          rw [hw0, ← mkZ8_zero, res8_mkZ8]; decide
        by_cases hA_pos : 0 < A.card
        · have hA_ge2 : 2 ≤ A.card := by
            rcases hA_even with ⟨m, hm⟩
            change A.card = m + m at hm; omega
          obtain ⟨a, haA, b, hbA, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
          have ha_res : res8 (w a) = (true, true) := (Finset.mem_filter.mp haA).2
          have hb_res : res8 (w b) = (true, true) := (Finset.mem_filter.mp hbA).2
          have ha_ge : j₀ ≤ a := hge_of_ne_ff a (by simp [ha_res])
          have hb_ge : j₀ ≤ b := hge_of_ne_ff b (by simp [hb_res])
          obtain ⟨c, hc_ge, hca, hcb⟩ := hexists_third a b
          obtain ⟨ℓ, _, hm⟩ := exists_zeta8_pow_mod2Vec8_eq_of_tt ha_res hb_res
          have hres_eq : res8 (w a) = res8 (zeta8Elem ^ ℓ * w b) := by
            rw [res8_of_mod2Vec8 (w a), res8_of_mod2Vec8, hm]
          obtain ⟨hS_act, hk', hwa, hwb, hwc, hother⟩ :=
            su2_pair_step ha_ge hb_ge hc_ge hab hcb.symm hca.symm hk_cl hres_eq
          let S : List (Matrix (Fin N) (Fin N) ℂ) :=
            twoLevelOp matGH a b hab :: List.replicate ℓ (twoLevelOp matGT b c hcb.symm)
          let v' := S.prod *ᵥ v
          let w' : Fin N → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v' i, hk' i⟩
          have hwc' : w' c = (-zeta8Elem ^ 3) ^ ℓ * w c := hwc
          have hother' : ∀ i, i ≠ a → i ≠ b → i ≠ c → w' i = w i := hother
          have hff := res8_div_sqrtTwo_eq_ff_of_mod2Vec8_eq hm.symm hwa hwb
          have hwa_ff : res8 (w' a) = (false, false) := hff.1
          have hwb_ff : res8 (w' b) = (false, false) := by rw [← res8_neg]; exact hff.2
          have hB'_eq : (Finset.univ.filter fun i => res8 (w' i) = (true, false) ∨
              res8 (w' i) = (false, true)) = B := by
            ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hia : i = a
            · subst hia; simp [hwa_ff, ha_res]
            · by_cases hib : i = b
              · subst hib; simp [hwb_ff, hb_res]
              · by_cases hic : i = c
                · subst hic; rw [hwc']; exact (res8_star_zeta8Elem_pow_inv ℓ (w i)).2
                · rw [hother' i hia hib hic]
          have hA'_eq : (Finset.univ.filter fun i => res8 (w' i) = (true, true)) =
              (A.erase a).erase b := by
            ext i; simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hia : i = a
            · subst hia; simp [hwa_ff]
            · by_cases hib : i = b
              · subst hib; simp [hwb_ff]
              · by_cases hic : i = c
                · subst hic; rw [hwc']
                  simp only [ne_eq, hia, hib, not_false_eq_true, true_and]
                  exact (res8_star_zeta8Elem_pow_inv ℓ (w i)).1
                · rw [hother' i hia hib hic]; simp [hia, hib]
          have hμ_lt : 3 * (Finset.univ.filter fun i => res8 (w' i) = (true, false) ∨
                res8 (w' i) = (false, true)).card +
              (Finset.univ.filter fun i => res8 (w' i) = (true, true)).card < μ := by
            rw [hB'_eq, hA'_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbA⟩),
              Finset.card_erase_of_mem haA]
            omega
          have hS_mem := (list_prod_isGenSU2_mem_and_det fun G hG =>
            isActiveGenSU2_isGen (hS_act G hG)).1
          have hv'_unit := isUnitVec_mulVec_of_unitary (mem_unitaryMatrices_iff.mp hS_mem).1 hunit
          have hv'_mem := mulVec_mem_ringR (mem_unitaryMatrices_iff.mp hS_mem).2 hv
          have hv'_lt : ∀ i < j₀, v' i = 0 := fun i hi => by
            dsimp only [v']
            rw [list_prod_isActiveGenSU2_mulVec_lt hS_act v hi]; exact hlt i hi
          obtain ⟨L', hL', hL'eq⟩ := ihμ _ hμ_lt v' hv'_unit hv'_mem hv'_lt hk' rfl
          refine ⟨L' ++ S, fun G hG => ?_, ?_⟩
          · rcases List.mem_append.mp hG with h | h
            · exact hL' G h
            · exact hS_act G h
          · rw [List.prod_append, ← Matrix.mulVec_mulVec, hL'eq]
        · by_cases hB_pos : 0 < B.card
          · have hB_ge2 : 2 ≤ B.card := by
              rcases hB_even with ⟨m, hm⟩
              change B.card = m + m at hm; omega
            obtain ⟨a, haB, b, hbB, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
            have ha_res : res8 (w a) = (true, false) ∨ res8 (w a) = (false, true) :=
              (Finset.mem_filter.mp haB).2
            have hb_res : res8 (w b) = (true, false) ∨ res8 (w b) = (false, true) :=
              (Finset.mem_filter.mp hbB).2
            have ha_ge : j₀ ≤ a := hge_of_ne_ff a (by rcases ha_res with h | h <;> simp [h])
            have hb_ge : j₀ ≤ b := hge_of_ne_ff b (by rcases hb_res with h | h <;> simp [h])
            obtain ⟨c, hc_ge, hca, hcb⟩ := hexists_third a b
            obtain ⟨ℓ, _, hmod⟩ := exists_zeta8_pow_mod2Vec8_of_tf_ft ha_res hb_res
            have hres_eq : res8 (w a) = res8 (zeta8Elem ^ ℓ * w b) := by
              rw [res8_of_mod2Vec8 (w a), res8_of_mod2Vec8]
              rcases hmod with hm | hm
              · rw [hm]
              · rw [hm]
                cases (mod2Vec8 (w a)).1 <;> cases (mod2Vec8 (w a)).2.1 <;>
                  cases (mod2Vec8 (w a)).2.2.1 <;> cases (mod2Vec8 (w a)).2.2.2 <;> rfl
            obtain ⟨hS_act, hk', hwa, hwb, hwc, hother⟩ :=
              su2_pair_step ha_ge hb_ge hc_ge hab hcb.symm hca.symm hk_cl hres_eq
            let S : List (Matrix (Fin N) (Fin N) ℂ) :=
              twoLevelOp matGH a b hab :: List.replicate ℓ (twoLevelOp matGT b c hcb.symm)
            let v' := S.prod *ᵥ v
            let w' : Fin N → cycloInt 8 :=
              fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v' i, hk' i⟩
            have hwc' : w' c = (-zeta8Elem ^ 3) ^ ℓ * w c := hwc
            have hother' : ∀ i, i ≠ a → i ≠ b → i ≠ c → w' i = w i := hother
            have hS_mem := (list_prod_isGenSU2_mem_and_det fun G hG =>
              isActiveGenSU2_isGen (hS_act G hG)).1
            have hv'_unit := isUnitVec_mulVec_of_unitary (mem_unitaryMatrices_iff.mp hS_mem).1 hunit
            have hv'_mem := mulVec_mem_ringR (mem_unitaryMatrices_iff.mp hS_mem).2 hv
            have hv'_lt : ∀ i < j₀, v' i = 0 := fun i hi => by
              dsimp only [v']
              rw [list_prod_isActiveGenSU2_mulVec_lt hS_act v hi]; exact hlt i hi
            have hnot_ab_B' : ¬ (res8 (w' a) = (true, false) ∨ res8 (w' a) = (false, true)) ∧
                ¬ (res8 (w' b) = (true, false) ∨ res8 (w' b) = (false, true)) := by
              rcases hmod with hm | hm
              · have hff := res8_div_sqrtTwo_eq_ff_of_mod2Vec8_eq hm.symm hwa hwb
                have h1 : res8 (w' a) = (false, false) := hff.1
                have h2 : res8 (w' b) = (false, false) := by rw [← res8_neg]; exact hff.2
                simp [h1, h2]
              · have htt := res8_div_sqrtTwo_eq_tt_of_mod2Vec8_compl hm hwa hwb
                have h1 : res8 (w' a) = (true, true) := htt.1
                have h2 : res8 (w' b) = (true, true) := by rw [← res8_neg]; exact htt.2
                simp [h1, h2]
            have hB'_eq : (Finset.univ.filter fun i => res8 (w' i) = (true, false) ∨
                res8 (w' i) = (false, true)) = (B.erase a).erase b := by
              ext i; simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hia : i = a
              · subst hia; simp [hnot_ab_B'.1]
              · by_cases hib : i = b
                · subst hib; simp [hnot_ab_B'.2]
                · by_cases hic : i = c
                  · subst hic; rw [hwc']
                    simp only [ne_eq, hia, hib, not_false_eq_true, true_and]
                    exact (res8_star_zeta8Elem_pow_inv ℓ (w i)).2
                  · rw [hother' i hia hib hic]; simp [hia, hib]
            have hA'_sub : (Finset.univ.filter fun i => res8 (w' i) = (true, true)) ⊆
                insert a (insert b A) := by
              intro i hi
              simp only [Finset.mem_insert, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hia : i = a
              · exact Or.inl hia
              · by_cases hib : i = b
                · exact Or.inr (Or.inl hib)
                · right; right
                  by_cases hic : i = c
                  · subst hic; rw [hwc'] at hi
                    exact (res8_star_zeta8Elem_pow_inv ℓ (w i)).1.mp hi
                  · rw [hother' i hia hib hic] at hi; exact hi
            have hA'_le : (Finset.univ.filter fun i => res8 (w' i) = (true, true)).card ≤
                A.card + 2 := by
              calc (Finset.univ.filter fun i => res8 (w' i) = (true, true)).card
                  ≤ (insert a (insert b A)).card := Finset.card_le_card hA'_sub
                _ ≤ (insert b A).card + 1 := Finset.card_insert_le _ _
                _ ≤ A.card + 1 + 1 := by linarith [Finset.card_insert_le b A]
                _ = A.card + 2 := by ring
            have hμ_lt : 3 * (Finset.univ.filter fun i => res8 (w' i) = (true, false) ∨
                  res8 (w' i) = (false, true)).card +
                (Finset.univ.filter fun i => res8 (w' i) = (true, true)).card < μ := by
              rw [hB'_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbB⟩),
                Finset.card_erase_of_mem haB]
              omega
            obtain ⟨L', hL', hL'eq⟩ := ihμ _ hμ_lt v' hv'_unit hv'_mem hv'_lt hk' rfl
            refine ⟨L' ++ S, fun G hG => ?_, ?_⟩
            · rcases List.mem_append.mp hG with h | h
              · exact hL' G h
              · exact hS_act G h
            · rw [List.prod_append, ← Matrix.mulVec_mulVec, hL'eq]
          · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
            have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
            have hall_ff : ∀ i : Fin N, sqrtTwoElem ∣ w i := fun i => by
              rw [← res8_eq_ff_iff]
              cases h : res8 (w i) with
              | mk x y =>
                cases x <;> cases y
                · rfl
                · exfalso; exact Finset.notMem_empty i
                    (hB0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
                · exfalso; exact Finset.notMem_empty i
                    (hB0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
                · exfalso; exact Finset.notMem_empty i
                    (hA0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hle : sdeVec8 v hv ≤ k' := sdeVec8_le_pred_of_dvd v hv (by omega) hk_cl hall_ff
            exact ih (sdeVec8 v hv) (by omega) v hunit hv hlt rfl

/-- Reduce the first `r` columns (`r ≤ N - 2`, `4 ≤ N`) of `U ∈ U_N(ℛ_8)` to identity columns
using two-level `SU_2(ℛ_8)` generators `{G_T, G_H, G_X}`. -/
private theorem reduce_first_cols_su2 {N : ℕ} (hN : 4 ≤ N) :
    ∀ r : ℕ, r + 2 ≤ N →
      ∀ U : Matrix (Fin N) (Fin N) ℂ, U ∈ unitaryMatrices (ringR 8) N →
      ∃ L : List (Matrix (Fin N) (Fin N) ℂ),
        (∀ G ∈ L, IsGenSU2 G) ∧
        ∀ (j : Fin N), j.val < r → ∀ i : Fin N, (L.prod * U) i j = if i = j then 1 else 0
  | 0, _, _, _ => ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ hj => by omega⟩
  | r + 1, hr, U, hU => by
    obtain ⟨L₁, hL₁, hcols⟩ := reduce_first_cols_su2 hN r (by omega) U hU
    let M := L₁.prod * U
    have hM_cols : ∀ (j : Fin N), j.val < r → ∀ i : Fin N, M i j = if i = j then 1 else 0 := hcols
    have hM_mem : M ∈ unitaryMatrices (ringR 8) N :=
      unitaryMatrices_mul (list_prod_isGenSU2_mem_and_det hL₁).1 hU
    let j₀ : Fin N := ⟨r, by omega⟩
    let v : Fin N → ℂ := fun i => M i j₀
    have hv_unit : IsUnitVec v := by
      rw [isUnitVec_iff]
      have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
        (mem_unitaryMatrices_iff.mp hM_mem).1) j₀) j₀
      simpa [Matrix.mul_apply, Matrix.star_apply, v] using h
    have hv_lt : ∀ i < j₀, v i = 0 := fun i hi => by
      have hi_lt : i.val < r := hi
      have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
        (mem_unitaryMatrices_iff.mp hM_mem).1) i) j₀
      have hne : i ≠ j₀ := ne_of_lt hi
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hne, ↓reduceIte] at h
      rw [Finset.sum_eq_single i] at h
      · rw [hM_cols i hi_lt i] at h
        simpa only [↓reduceIte, star_one, one_mul] using h
      · intro k _ hk; rw [hM_cols i hi_lt k]; simp [hk]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    obtain ⟨L₂, hL₂_act, hL₂v⟩ := reduce_col_su2 (j₀ := j₀) (by simp [j₀]; omega)
      v hv_unit (fun i => (mem_unitaryMatrices_iff.mp hM_mem).2 i j₀) hv_lt
    refine ⟨L₂ ++ L₁, fun G hG => ?_, fun j hj i => ?_⟩
    · rcases List.mem_append.mp hG with h | h
      · exact isActiveGenSU2_isGen (hL₂_act G h)
      · exact hL₁ G h
    · rw [List.prod_append, mul_assoc]
      change (L₂.prod * M) i j = _
      by_cases hjeq : j = j₀
      · subst hjeq
        have h := congrFun hL₂v i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v] using h
      · have hj_lt : j.val < r := by
          have : j.val ≠ r := fun h => hjeq (Fin.ext h)
          omega
        have hcol_j : (fun k => M k j) = fun k => if k = j then 1 else 0 :=
          funext fun k => hcols j hj_lt k
        have hmul : (L₂.prod * M) i j = (L₂.prod *ᵥ fun k => M k j) i := rfl
        rw [hmul, hcol_j]
        by_cases hilt : i < j₀
        · rw [list_prod_isActiveGenSU2_mulVec_lt hL₂_act _ hilt]
        · have hL₂_u := (list_prod_isGenSU2_mem_and_det fun G hG =>
            isActiveGenSU2_isGen (hL₂_act G hG)).1
          have hcol_norm : ∑ k : Fin N, star (L₂.prod k j) * L₂.prod k j = 1 := by
            have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
              (mem_unitaryMatrices_iff.mp hL₂_u).1) j) j
            simpa [Matrix.mul_apply, Matrix.star_apply] using h
          have hjj : L₂.prod j j = 1 := by
            have h := list_prod_isActiveGenSU2_mulVec_lt hL₂_act
              (fun k => if k = j then 1 else 0) (show j < j₀ from hj_lt)
            simpa [Matrix.mulVec, dotProduct] using h
          have hrest : ∑ k ∈ Finset.univ.erase j, star (L₂.prod k j) * L₂.prod k j = 0 := by
            have hsp := Finset.add_sum_erase Finset.univ
              (fun k => star (L₂.prod k j) * L₂.prod k j) (Finset.mem_univ j)
            rw [hjj, star_one, one_mul, hcol_norm] at hsp
            linear_combination hsp
          have hre : ∑ k ∈ Finset.univ.erase j, ‖L₂.prod k j‖ ^ 2 = 0 := by
            have h := congrArg Complex.re hrest
            rw [Complex.re_sum, Complex.zero_re] at h
            rw [← h]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq]
          have hne_ij : i ≠ j := by intro h; subst h; exact hilt hj_lt
          have hi0 : ‖L₂.prod i j‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hre i
              (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ i⟩)
          have hL₂_ij : L₂.prod i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
          simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hne_ij, hL₂_ij]

/-- Factor every `U ∈ SU_N(ℛ_8)` (`N ≥ 4`) as a product of two-level `{G_T, G_H, G_X}`. -/
private theorem su_factor_isGenSU2 {N : ℕ} (hN : 4 ≤ N) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryMatrices (ringR 8) N) (hdet : U.det = 1) :
    ∃ L : List (Matrix (Fin N) (Fin N) ℂ), (∀ G ∈ L, IsGenSU2 G) ∧ U = L.prod := by
  obtain ⟨L₁, hL₁, hcols⟩ := reduce_first_cols_su2 hN (N - 2) (by omega) U hU
  let M := L₁.prod * U
  have hM_cols : ∀ (j : Fin N), j.val < N - 2 → ∀ i : Fin N, M i j = if i = j then 1 else 0 := hcols
  have hL₁_su := list_prod_isGenSU2_mem_and_det hL₁
  have hM_mem : M ∈ unitaryMatrices (ringR 8) N := unitaryMatrices_mul hL₁_su.1 hU
  have hM_det : M.det = 1 := by rw [Matrix.det_mul, hL₁_su.2, hdet, one_mul]
  let i0 : Fin N := ⟨0, by omega⟩
  let a : Fin N := ⟨N - 2, by omega⟩
  let b : Fin N := ⟨N - 1, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
  have hb0 : b ≠ i0 := fun h => by have := congrArg Fin.val h; simp [b, i0] at this; omega
  have ha0 : a ≠ i0 := fun h => by have := congrArg Fin.val h; simp [a, i0] at this; omega
  have hrows : ∀ i : Fin N, i.val < N - 2 → ∀ j : Fin N, M i j = if i = j then 1 else 0 := by
    intro i hi j
    by_cases hj : j.val < N - 2
    · exact hM_cols j hj i
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
        (mem_unitaryMatrices_iff.mp hM_mem).1) i) j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hne, ↓reduceIte] at h
      rw [Finset.sum_eq_single i] at h
      · rw [hM_cols i hi i] at h
        simp only [↓reduceIte, star_one, one_mul] at h
        simp only [hne, ↓reduceIte]; exact h
      · intro k _ hk; rw [hM_cols i hi k]; simp [hk]
      · intro h'; exact absurd (Finset.mem_univ i) h'
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c =>
    M (if r = 0 then a else b) (if c = 0 then a else b)
  have hM_two : M = twoLevelOp V a b hab := by
    ext i j
    simp only [twoLevelOp_apply, Matrix.of_apply, V]
    by_cases hia : i = a
    · rw [hia]
      by_cases hja : j = a
      · rw [hja]; simp
      · by_cases hjb : j = b
        · rw [hjb]; simp [hab.symm]
        · have hjlt : j.val < N - 2 := by
            have := j.isLt
            have h1 : j.val ≠ N - 2 := fun h => hja (Fin.ext h)
            have h2 : j.val ≠ N - 1 := fun h => hjb (Fin.ext h)
            omega
          simp [hja, hjb, hM_cols j hjlt a, Ne.symm hja]
    · by_cases hib : i = b
      · rw [hib]
        by_cases hja : j = a
        · rw [hja]; simp [hab.symm]
        · by_cases hjb : j = b
          · rw [hjb]; simp [hab.symm]
          · have hjlt : j.val < N - 2 := by
              have := j.isLt
              have h1 : j.val ≠ N - 2 := fun h => hja (Fin.ext h)
              have h2 : j.val ≠ N - 1 := fun h => hjb (Fin.ext h)
              omega
            simp [hja, hjb, hab.symm, hM_cols j hjlt b, Ne.symm hjb]
      · have hilt : i.val < N - 2 := by
          have := i.isLt
          have h1 : i.val ≠ N - 2 := fun h => hia (Fin.ext h)
          have h2 : i.val ≠ N - 1 := fun h => hib (Fin.ext h)
          omega
        have hrow := hrows i hilt j
        simp only [hia, hib, false_and, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
        exact hrow
  have hV_mem : V ∈ unitaryMatrices (ringR 8) 2 := by
    rw [mem_unitaryMatrices_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, fun r c =>
      (mem_unitaryMatrices_iff.mp hM_mem).2 _ _⟩
    have hMu := Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp hM_mem).1
    rw [hM_two] at hMu
    ext r c
    have h := congrFun (congrFun hMu (if r = 0 then a else b)) (if c = 0 then a else b)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h ⊢
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))] at h
    · rw [Finset.sum_pair hab] at h
      fin_cases r <;> fin_cases c <;>
        simpa [Fin.sum_univ_two, twoLevelOp_apply, hab, hab.symm] using h
    · intro k _ hk
      have hka : k ≠ a := fun h' => hk (by simp [h'])
      have hkb : k ≠ b := fun h' => hk (by simp [h'])
      fin_cases r <;> simp [twoLevelOp_apply, hka, hkb, hab, hab.symm]
  have hV_det : V.det = 1 := by rw [← twoLevelOp_det V hab, ← hM_two, hM_det]
  obtain ⟨K, hK, hVK⟩ := u2_factor_isGenU2 hV_mem
  let liftMat (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
    oneLevelOp G.det⁻¹ i0 * twoLevelOp G a b hab
  have hlift_mul : ∀ G₁ G₂ : Matrix (Fin 2) (Fin 2) ℂ,
      liftMat G₁ * liftMat G₂ = liftMat (G₁ * G₂) := fun G₁ G₂ => by
    have hcomm : ∀ (d : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
        oneLevelOp d i0 * twoLevelOp X a b hab =
        Matrix.of fun r c =>
          if r = i0 ∧ c = i0 then d
          else if r = a ∧ c = a then X 0 0
          else if r = a ∧ c = b then X 0 1
          else if r = b ∧ c = a then X 1 0
          else if r = b ∧ c = b then X 1 1
          else if r = c ∧ r ≠ i0 ∧ r ≠ a ∧ r ≠ b then 1
          else 0 := by
      intro d X; ext r c
      simp only [Matrix.mul_apply, oneLevelOp_apply, twoLevelOp_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single r]
      · by_cases hr0 : r = i0
        · rw [hr0]
          by_cases hc0 : c = i0
          · rw [hc0]; simp [ha0.symm, hb0.symm]
          · simp [hc0, Ne.symm hc0, ha0.symm, hb0.symm]
        · simp only [hr0, ↓reduceIte, one_mul]
          by_cases hra : r = a
          · rw [hra]; by_cases hca : c = a <;> by_cases hcb : c = b <;>
              simp [ha0, hab, hab.symm, hca, hcb]
          · by_cases hrb : r = b
            · rw [hrb]; by_cases hca : c = a <;> by_cases hcb : c = b <;>
                simp [hb0, hab, hab.symm, hca, hcb]
            · by_cases hca : c = a <;> by_cases hcb : c = b <;>
                by_cases hrc : r = c <;> simp_all
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    dsimp only [liftMat]
    rw [hcomm G₁.det⁻¹ G₁, hcomm G₂.det⁻¹ G₂, hcomm (G₁ * G₂).det⁻¹ (G₁ * G₂)]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.det_mul, mul_inv]
    by_cases hi0 : i = i0
    · subst hi0
      rw [Finset.sum_eq_single i0]
      · by_cases hj0 : j = i0
        · subst hj0; simp
        · simp [hj0, ha0.symm, hb0.symm]
      · intro k _ hk; simp [hk, hk.symm, ha0.symm, hb0.symm]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · by_cases hia : i = a
      · subst hia
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
        · rw [Finset.sum_pair hab]
          by_cases hja : j = a
          · subst hja; simp [ha0, hb0, hab, hab.symm, Fin.sum_univ_two]
          · by_cases hjb : j = b
            · subst hjb; simp [ha0, hb0, hab.symm, Fin.sum_univ_two]
            · simp [ha0, hb0, hab, hab.symm, hja, hjb]
        · intro k _ hk
          have hka : k ≠ a := fun h => hk (by simp [h])
          have hkb : k ≠ b := fun h => hk (by simp [h])
          simp [ha0, hka, hkb]
      · by_cases hib : i = b
        · subst hib
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
          · rw [Finset.sum_pair hab]
            by_cases hja : j = a
            · subst hja; simp [ha0, hb0, hab, hab.symm, Fin.sum_univ_two]
            · by_cases hjb : j = b
              · subst hjb; simp [ha0, hb0, hab, hab.symm, Fin.sum_univ_two]
              · simp [ha0, hb0, hab, hab.symm, hja, hjb]
          · intro k _ hk
            have hka : k ≠ a := fun h => hk (by simp [h])
            have hkb : k ≠ b := fun h => hk (by simp [h])
            simp [hb0, hka, hkb]
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [hi0, hia, hib]
            · simp [hi0, hia, hib, hij]
          · intro k _ hk; simp [hi0, hia, hib, hk.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
  have hlift_gen : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, IsGenU2 G →
      ∃ J : List (Matrix (Fin N) (Fin N) ℂ), (∀ F ∈ J, IsGenSU2 F) ∧ J.prod = liftMat G := by
    intro G hG
    have hGT_pow : ∀ r : ℕ, matGT ^ r = Matrix.of fun x y : Fin 2 =>
        if x = y then (if x = 0 then zeta 8 ^ r else star (zeta 8) ^ r) else 0 := by
      intro r; induction r with
      | zero => ext x y; fin_cases x <;> fin_cases y <;> simp
      | succ r ih =>
        rw [pow_succ, ih]; ext x y
        fin_cases x <;> fin_cases y <;> simp [matGT_apply, Matrix.mul_apply, pow_succ]
    have hGT_eq : ∀ r : ℕ, (twoLevelOp matGT b i0 hb0) ^ r =
        oneLevelOp (star (zeta 8) ^ r) i0 *
        twoLevelOp (Matrix.diagonal ![1, zeta 8 ^ r]) a b hab := by
      intro r; rw [twoLevelOp_pow]
      ext x y
      simp only [Matrix.mul_apply, oneLevelOp_apply, twoLevelOp_apply, hGT_pow r, Matrix.of_apply]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Finset.sum_eq_single x]
      · by_cases hx0 : x = i0
        · rw [hx0]
          by_cases hy0 : y = i0
          · rw [hy0]; simp [hb0.symm, ha0.symm, h10]
          · by_cases hyb : y = b <;> simp [hb0.symm, ha0.symm, hy0, Ne.symm hy0, hyb, h10]
        · by_cases hxb : x = b
          · rw [hxb]
            by_cases hyb : y = b
            · rw [hyb]; simp [hb0, hab.symm]
            · by_cases hya : y = a <;> by_cases hy0 : y = i0 <;>
                simp [hb0, hb0.symm, ha0.symm, hab, hab.symm, hyb, hya, hy0, h01]
          · by_cases hxa : x = a
            · rw [hxa]
              by_cases hya : y = a
              · rw [hya]; simp [ha0, hab]
              · by_cases hyb : y = b <;>
                  simp [ha0, hab, hab.symm, hya, Ne.symm hya, hyb, h01]
            · by_cases hxy : x = y
              · rw [← hxy]; simp [hx0, hxb, hxa]
              · by_cases hya : y = a <;> by_cases hyb : y = b <;>
                  simp [hx0, hxb, hxa, hxy, hya, hyb]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    rcases hG with rfl | rfl | rfl
    · refine ⟨List.replicate 4 (twoLevelOp matGT b i0 hb0) ++ [twoLevelOp matGH a b hab],
        fun F hF => ?_, ?_⟩
      · rcases List.mem_append.mp hF with h | h
        · rw [(List.mem_replicate.mp h).2]; exact Or.inl ⟨b, i0, hb0, rfl⟩
        · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inl ⟨a, b, hab, rfl⟩)
      · rw [List.prod_append, List.prod_replicate, List.prod_singleton, hGT_eq 4]
        have hdetH : matH.det = -1 := by
          have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (by norm_num)]
            norm_num
          rw [Matrix.det_fin_two]; simp [matH_apply, hsq]; norm_num
        have hsz4 : star (zeta 8) ^ 4 = -1 := by
          rw [← star_pow, zeta_eight_pow_four, star_neg, star_one]
        have hZGH : Matrix.diagonal ![1, zeta 8 ^ 4] * matGH = matH := by
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [matGH_apply, matH_apply, Matrix.mul_apply, zeta_eight_pow_four]
        rw [mul_assoc, twoLevelOp_mul, hZGH, hsz4]
        simp [liftMat, hdetH]
    · refine ⟨List.replicate 2 (twoLevelOp matGT b i0 hb0), fun F hF => ?_, ?_⟩
      · rw [(List.mem_replicate.mp hF).2]; exact Or.inl ⟨b, i0, hb0, rfl⟩
      · rw [List.prod_replicate, hGT_eq 2]
        have hdetS : matS2.det = Complex.I := by rw [Matrix.det_fin_two]; simp [matS2_apply]
        have hsz2 : star (zeta 8) ^ 2 = Complex.I⁻¹ := by
          rw [← star_pow, zeta_eight_sq, RCLike.star_def, Complex.conj_I, Complex.inv_I]
        have hS_eq : Matrix.diagonal ![1, zeta 8 ^ 2] = matS2 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [matS2_apply, zeta_eight_sq]
        rw [hsz2, hS_eq]; simp [liftMat, hdetS]
    · refine ⟨[twoLevelOp matGT b i0 hb0], fun F hF => ?_, ?_⟩
      · rw [List.mem_singleton.mp hF]; exact Or.inl ⟨b, i0, hb0, rfl⟩
      · rw [List.prod_singleton]
        have hT8_eq : Matrix.diagonal ![1, zeta 8] = matT8 :=
          Matrix.ext fun i j => (matT8_apply i j).symm
        simpa [liftMat, hT8_eq, matT8_apply, Matrix.det_fin_two,
          conj_zeta_eq_inv (by norm_num : (8 : ℕ) ≠ 0)] using hGT_eq 1
  have hlift_list : ∀ L : List (Matrix (Fin 2) (Fin 2) ℂ), (∀ G ∈ L, IsGenU2 G) →
      ∃ J : List (Matrix (Fin N) (Fin N) ℂ), (∀ F ∈ J, IsGenSU2 F) ∧ J.prod = liftMat L.prod := by
    intro L hL
    induction L with
    | nil =>
      refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_⟩
      simp only [List.prod_nil, liftMat, Matrix.det_one, inv_one]
      have h1 : oneLevelOp (1 : ℂ) i0 = 1 := by
        ext r c; simp only [oneLevelOp_apply, Matrix.one_apply]; split_ifs <;> simp_all
      have h2 : twoLevelOp (1 : Matrix (Fin 2) (Fin 2) ℂ) a b hab = 1 := by
        simpa using (twoLevelOp_pow (1 : Matrix (Fin 2) (Fin 2) ℂ) hab 0).symm
      rw [h1, h2, mul_one]
    | cons G L ih =>
      obtain ⟨J₁, hJ₁, hJ₁eq⟩ := hlift_gen G (hL G List.mem_cons_self)
      obtain ⟨J₂, hJ₂, hJ₂eq⟩ := ih fun F hF => hL F (List.mem_cons_of_mem G hF)
      refine ⟨J₁ ++ J₂, fun F hF => ?_, ?_⟩
      · rcases List.mem_append.mp hF with h | h
        · exact hJ₁ F h
        · exact hJ₂ F h
      · rw [List.prod_append, hJ₁eq, hJ₂eq, hlift_mul, List.prod_cons]
  obtain ⟨L₂, hL₂, hL₂eq⟩ := hlift_list K hK
  have hL₂_M : L₂.prod = M := by
    rw [hL₂eq, ← hVK, hM_two]
    have h1 : oneLevelOp (1 : ℂ) i0 = 1 := by
      ext r c; simp only [oneLevelOp_apply, Matrix.one_apply]; split_ifs <;> simp_all
    simp [liftMat, hV_det, h1]
  obtain ⟨L₁_inv, hL₁_inv, hL₁_inv_eq⟩ := isGenSU2_conjTranspose_prod hL₁
  refine ⟨L₁_inv ++ L₂, fun G hG => ?_, ?_⟩
  · rcases List.mem_append.mp hG with h | h
    · exact hL₁_inv G h
    · exact hL₂ G h
  · rw [List.prod_append, hL₁_inv_eq, hL₂_M]
    have hL₁_u : L₁.prodᴴ * L₁.prod = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp hL₁_su.1).1
    calc U = 1 * U := (one_mul U).symm
      _ = (L₁.prodᴴ * L₁.prod) * U := by rw [hL₁_u]
      _ = L₁.prodᴴ * M := by rw [mul_assoc]

/-! ### Section 6, Theorem `thm:gsone` (Giles & Selinger) + Counterexample + Witness -/

/-- Section 6, Theorem `thm:gsone` (Giles & Selinger, Lemma 7 — repaired with unitarity):
if `U ∈ U_{2^m}(ℛ_8)` and `det(U) = 1`, then `U` can be exactly represented by an ancilla-free
`m`-qubit circuit over `𝒢_8`. -/
theorem thm_gsone {m : ℕ} {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hU : U ∈ unitaryMatrices (ringR 8) (2 ^ m)) (hdet : U.det = 1) :
    HasExactRepWithAncillas 8 m 0 U := by
  match m with
  | 0 =>
    have hU1 : U = 1 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simpa [Matrix.det_fin_one] using hdet
    rw [hU1]
    exact ⟨[], exactRepWithAncillas_one 8 0 0⟩
  | 1 =>
    obtain ⟨L, hL, rfl⟩ := u2_factor_isGenU2 (by simpa using hU)
    exact list_prod_isGenU2_hasExactRep hL
  | m' + 2 =>
    have hN : 4 ≤ 2 ^ (m' + 2) := by
      have : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
      calc 4 = 4 * 1 := by ring
        _ ≤ 4 * 2 ^ m' := Nat.mul_le_mul_left 4 this
        _ = 2 ^ (m' + 2) := by ring
    obtain ⟨L, hL, rfl⟩ := su_factor_isGenSU2 hN hU hdet
    exact list_prod_isGenSU2_hasExactRep (by omega) hL

/-- Counterexample showing that the literal statement of Theorem `thm:gsone` (`main.tex:760`),
which omits the unitarity hypothesis, is false: the shear matrix `[[1, 1], [0, 1]]` has entries
in `ℛ_8` and determinant `1`, yet is not representable by any circuit over `𝒢_8`. -/
theorem thm_gsone_counterexample :
    ∃ U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ,
      (∀ i j, U i j ∈ ringR 8) ∧ U.det = 1 ∧ ¬ HasExactRep 8 1 U := by
  let U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := !![(1 : ℂ), 1; 0, 1]
  refine ⟨U, fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [U]
  · rw [Matrix.det_fin_two]; simp [U]
  · intro hrep
    have hU := exactRep_mem_unitaryMatrices (dvd_refl 8) (by norm_num) hrep
    have hunit := Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp hU).1
    have h11 := congrFun (congrFun hunit 1) 1
    simp [U, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at h11

/-- Non-degenerate joint non-vacuity witness for `thm_gsone`: `matGH = Z H` is a non-identity
element of `U_2(ℛ_8)` with determinant `1`. -/
theorem thm_gsone_witness :
    ∃ U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ,
      U ∈ unitaryMatrices (ringR 8) (2 ^ 1) ∧ U.det = 1 ∧ U ≠ 1 := by
  refine ⟨matGH, matGH_mem_su8.1, matGH_mem_su8.2, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp only [matGH_apply, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide,
    false_and, ↓reduceIte, mul_one, Complex.ofReal_eq_zero, inv_eq_zero] at h01
  exact Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2) h01

end Papers.arxiv_2508_14674

end
