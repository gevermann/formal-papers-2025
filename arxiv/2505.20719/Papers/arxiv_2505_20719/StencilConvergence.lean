module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import Papers.arxiv_2505_20719.AdaptiveWeights
public import Papers.arxiv_2505_20719.F3RSolver
public import Papers.arxiv_2505_20719.RichardsonError
public import Papers.arxiv_2505_20719.StencilMatrices

/-!
# Non-Symmetric Adaptive Stability and 3D Stencil F3R Convergence

Formalization of non-symmetric adaptive Richardson contraction stability and full non-degenerate
3D 27-point HPGMP ($\beta = 1/2$, nonsymmetric, adaptive weights, `fp16` arithmetic) and HPCG
(symmetric positive definite) F3R convergence instantiations from Suzuki and Iwashita, *A Nested
Krylov Method Using Half-Precision Arithmetic* (`arXiv:2505.20719v1`).

## Main declarations

- `Papers.arxiv_2505_20719.abs_localOptimalWeight_sub_one_le_of_l2_opNorm_sub_lt_one`,
  `Papers.arxiv_2505_20719.adaptiveRichardsonRun_l2_opNorm_le_of_sub_lt_third`,
  `Papers.arxiv_2505_20719.stencilGridEquiv`,
  `Papers.arxiv_2505_20719.l2_opNorm_one_sub_inv26_hpgmp_lt`,
  `Papers.arxiv_2505_20719.flPrecondRichardsonTwoStep`,
  `Papers.arxiv_2505_20719.norm_sub_toEuclideanLin_flPrecondRichardsonTwoStep_le`,
  `Papers.arxiv_2505_20719.stencilRichardsonOp`,
  `Papers.arxiv_2505_20719.hpgmp_two_half_f3r_full_convergence`,
  `Papers.arxiv_2505_20719.hpcg_two_f3r_full_convergence`.

## Source correspondence

- `fxr.tex` (`arXiv:2505.20719v1`): `\label{subsec:fxr}`
  (`237–252`) and `\label{sec:numerical}` (`397–410, 529`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2505_20719

/-! ### 4. Non-Degenerate 3D HPGMP / HPCG Stencil Instantiation -/
section AdaptiveNonSymm
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma l2_opNorm_le_of_forall_toEuclideanLin {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] {M : Matrix m' n' ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℝ n', ‖M.toEuclideanLin v‖ ≤ c * ‖v‖) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le_l2_opNorm {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (M : Matrix m' n' ℝ) (v : EuclideanSpace ℝ n') :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m' ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h
/-- **Non-symmetric local optimal weight bound**: if `‖1 - A * M‖ ≤ δ < 1` and `r ≠ 0`, then
`|localOptimalWeight A M r - 1| ≤ δ / (1 - δ)`. -/
theorem abs_localOptimalWeight_sub_one_le_of_l2_opNorm_sub_lt_one {A M : Matrix I I ℝ} {δ : ℝ} (hδ1
    : δ < 1) (hnorm : ‖(1 : Matrix I I ℝ) - A * M‖ ≤ δ) {r : EuclideanSpace ℝ I} (hr : r ≠ 0) :
    |localOptimalWeight A M r - 1| ≤ δ / (1 - δ) := by
  let C := A * M; let E := (1 : Matrix I I ℝ) - C
  have hCr_eq : A.toEuclideanLin (M.toEuclideanLin r) = C.toEuclideanLin r := by
    simp [C, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hEr_eq : E.toEuclideanLin r = r - C.toEuclideanLin r := by
    apply WithLp.ofLp_injective 2; simp [E, Matrix.toLpLin_apply]
  have hEr_le : ‖E.toEuclideanLin r‖ ≤ δ * ‖r‖ := (norm_toEuclideanLin_le_l2_opNorm E r).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hCr_ge : (1 - δ) * ‖r‖ ≤ ‖C.toEuclideanLin r‖ := by
    have htri : ‖r‖ ≤ ‖C.toEuclideanLin r‖ + ‖E.toEuclideanLin r‖ := by
      conv_lhs => rw [show r = C.toEuclideanLin r + E.toEuclideanLin r by rw [hEr_eq]; abel]
      exact norm_add_le _ _
    linarith
  have hCr_pos := lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ1) (norm_pos_iff.mpr hr)) hCr_ge
  rw [show localOptimalWeight A M r - 1 =
      ⟪C.toEuclideanLin r, E.toEuclideanLin r⟫_ℝ / ‖C.toEuclideanLin r‖ ^ 2 by
    rw [localOptimalWeight_real_eq, hCr_eq, real_inner_self_eq_norm_sq, div_sub_one (pow_ne_zero 2
      hCr_pos.ne'), ← real_inner_self_eq_norm_sq, ← inner_sub_left, ← hEr_eq, real_inner_comm],
      abs_div, abs_of_pos (pow_pos hCr_pos 2)]
  have hnum : |⟪C.toEuclideanLin r, E.toEuclideanLin r⟫_ℝ| ≤ ‖C.toEuclideanLin r‖ * (δ * ‖r‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hEr_le (norm_nonneg _))
  have hstep1 : |⟪C.toEuclideanLin r, E.toEuclideanLin r⟫_ℝ| / ‖C.toEuclideanLin r‖ ^ 2 ≤ δ * ‖r‖ /
    ‖C.toEuclideanLin r‖ := by
    rw [div_le_div_iff₀ (pow_pos hCr_pos 2) hCr_pos]
    calc |⟪C.toEuclideanLin r, E.toEuclideanLin r⟫_ℝ| * ‖C.toEuclideanLin r‖
        ≤ (‖C.toEuclideanLin r‖ * (δ * ‖r‖)) * ‖C.toEuclideanLin r‖ := mul_le_mul_of_nonneg_right
          hnum hCr_pos.le
      _ = δ * ‖r‖ * ‖C.toEuclideanLin r‖ ^ 2 := by ring
  refine hstep1.trans ((div_le_div_iff₀ hCr_pos (sub_pos.mpr hδ1)).mpr ?_)
  calc (δ * ‖r‖) * (1 - δ) = δ * ((1 - δ) * ‖r‖) := by ring
    _ ≤ δ * ‖C.toEuclideanLin r‖ :=
        mul_le_mul_of_nonneg_left hCr_ge (le_trans (norm_nonneg _) hnorm)
/-- If `‖1 - A * M‖ ≤ δ < 1` and `|ω - 1| ≤ δ / (1 - δ)`, then `‖1 - ω • (A * M)‖ ≤ 2 * δ / (1 -
δ)`. -/
theorem l2_opNorm_one_sub_smul_le_of_abs_sub_one_le {A M : Matrix I I ℝ} {δ ω : ℝ} (hδ1 : δ < 1)
    (hnorm : ‖(1 : Matrix I I ℝ) - A * M‖ ≤ δ) (hω : |ω - 1| ≤ δ / (1 - δ)) : ‖(1 : Matrix I I ℝ) -
    ω • (A * M)‖ ≤ 2 * δ / (1 - δ) := by
  have hnn : 0 ≤ δ := le_trans (norm_nonneg _) hnorm
  have h1_le : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := l2_opNorm_le_of_forall_toEuclideanLin zero_le_one fun v
    ↦ by simp
  have h1ω : |1 - ω| ≤ δ / (1 - δ) := by rwa [abs_sub_comm]
  have hω_abs : |ω| ≤ 1 / (1 - δ) := by
    have htri := abs_sub_abs_le_abs_sub ω 1; simp only [abs_one] at htri
    have hne : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
    have heq : 1 + δ / (1 - δ) = 1 / (1 - δ) := by field_simp; ring
    linarith
  calc ‖(1 : Matrix I I ℝ) - ω • (A * M)‖
      ≤ ‖(1 - ω) • (1 : Matrix I I ℝ)‖ + ‖ω • ((1 : Matrix I I ℝ) - A * M)‖ := by
        have hsp : (1 : Matrix I I ℝ) - ω • (A * M) = (1 - ω) • 1 + ω • (1 - A * M) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsp]; exact norm_add_le _ _
    _ ≤ ‖1 - ω‖ * ‖(1 : Matrix I I ℝ)‖ + ‖ω‖ * ‖(1 : Matrix I I ℝ) - A * M‖ :=
        add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ |1 - ω| * 1 + |ω| * δ := by gcongr <;> simp [Real.norm_eq_abs]
    _ ≤ δ / (1 - δ) * 1 + (1 / (1 - δ)) * δ := by gcongr
    _ = 2 * δ / (1 - δ) := by ring
/-- **Adaptive Richardson stability without symmetry (`PosDef`)**. -/
theorem adaptiveRichardsonRun_l2_opNorm_le_of_sub_lt_third (m₄ : ℕ) {A M : Matrix I I ℝ} {δ : ℝ}
    (hδ1 : δ < 1) (hnorm : ‖(1 : Matrix I I ℝ) - A * M‖ ≤ δ) {c : ℕ} (hc : 1 ≤ c) (v_seq : ℕ →
    EuclideanSpace ℝ I) (t : ℕ) (k : Fin m₄) (hres : ∀ j ∈ Finset.range (t / c),
    adaptiveRichardsonRunResidual A M c v_seq ((j + 1) * c - 1) k ≠ 0) :
    |(adaptiveRichardsonRun m₄ A M c v_seq t).weights k - 1| ≤ δ / (1 - δ) ∧
      ‖(1 : Matrix I I ℝ) - (adaptiveRichardsonRun m₄ A M c v_seq t).weights k • (A * M)‖ ≤ 2 * δ /
        (1 - δ) := by
  obtain ⟨-, hweights⟩ := adaptiveRichardsonRun_callCount_and_weights m₄ A M hc v_seq t
  rw [hweights k]; let l : ℕ := t / c; have hden_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hobs : ∀ j ∈ Finset.range l, |adaptiveObservedWeight A M c v_seq j k - 1| ≤ δ / (1 - δ) :=
    fun j hj ↦ by
      rw [adaptiveObservedWeight_def]
      exact abs_localOptimalWeight_sub_one_le_of_l2_opNorm_sub_lt_one hδ1 hnorm (hres j hj)
  have hsum : |(1 + ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v_seq j k) / ((l : ℝ) + 1) -
    1| ≤ δ / (1 - δ) := by
    have hne : (l : ℝ) + 1 ≠ 0 := hden_pos.ne'
    rw [show (1 + ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v_seq j k) / ((l : ℝ) + 1) -
        1 = (∑ j ∈ Finset.range l, (adaptiveObservedWeight A M c v_seq j k - 1)) / ((l : ℝ) + 1) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp; ring, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have htri := Finset.abs_sum_le_sum_abs (fun j ↦ adaptiveObservedWeight A M c v_seq j k - 1)
      (Finset.range l)
    have hsum_bd : ∑ j ∈ Finset.range l, |adaptiveObservedWeight A M c v_seq j k - 1| ≤ (l : ℝ) *
      (δ / (1 - δ)) := (Finset.sum_le_sum hobs).trans_eq (by simp)
    have hnn : 0 ≤ δ / (1 - δ) := div_nonneg (le_trans (norm_nonneg _) hnorm) (sub_pos.mpr hδ1).le
    nlinarith
  exact ⟨hsum, l2_opNorm_one_sub_smul_le_of_abs_sub_one_le hδ1 hnorm hsum⟩
end AdaptiveNonSymm
section StencilInstantiation
/-- Explicit grid index bijection between the `2 × 2 × 2` 3D stencil grid and `Fin 8`. -/
def stencilGridEquiv : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv
private lemma norm_reindex_le {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq α₁]
    [DecidableEq α₂] (e' : α₁ ≃ α₂) (B' : Matrix α₁ α₁ ℝ) : ‖B'.reindex e' e'‖ ≤ ‖B'‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B') fun v ↦ ?_
  let u : EuclideanSpace ℝ α₁ := WithLp.toLp 2 (fun i ↦ v.ofLp (e' i))
  have hu : ‖u‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e' (fun i ↦ ‖u.ofLp i‖ ^ 2) (fun y ↦ ‖v.ofLp y‖ ^ 2) fun _ ↦ rfl
  have hlin : ∀ i : α₁, ((B'.reindex e' e').toEuclideanLin v).ofLp (e' i) =
      (B'.toEuclideanLin u).ofLp i := fun i ↦ by
    change ((B'.reindex e' e') *ᵥ v.ofLp) (e' i) = (B' *ᵥ u.ofLp) i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact (Fintype.sum_equiv e' (fun j ↦ B' i j * u.ofLp j) (fun y ↦ (B'.reindex e' e') (e' i) y *
      v.ofLp y) fun j ↦ by simp [u]).symm
  have hact : ‖(B'.reindex e' e').toEuclideanLin v‖ = ‖B'.toEuclideanLin u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (Fintype.sum_equiv e' (fun i ↦ ‖(B'.toEuclideanLin u).ofLp i‖ ^ 2) (fun y ↦
        ‖((B'.reindex e' e').toEuclideanLin v).ofLp y‖ ^ 2) fun i ↦ by rw [hlin i]).symm
  change ‖(B'.reindex e' e').toEuclideanLin v‖ ≤ ‖B'‖ * ‖v‖
  rw [hact, ← hu]; exact norm_toEuclideanLin_le_l2_opNorm B' u
private lemma norm_reindex_eq {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (e : α ≃ γ) (B : Matrix α α ℝ) : ‖B.reindex e e‖ = ‖B‖ :=
  le_antisymm (norm_reindex_le e B) <| by
    have hsym : (B.reindex e e).reindex e.symm e.symm = B := by ext i j; simp
    simpa only [hsym] using norm_reindex_le e.symm (B.reindex e e)
private lemma reindex_mul {α γ : Type*} [Fintype α] [Fintype γ] (e : α ≃ γ) (X Y : Matrix α α ℝ) :
    (X * Y).reindex e e = X.reindex e e * Y.reindex e e := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun k ↦ X (e.symm i) k * Y k (e.symm j))).symm
private lemma reindex_entryAbs {α γ : Type*} (e : α ≃ γ) (X : Matrix α α ℝ) : Matrix.entryAbs
    (X.reindex e e) = (Matrix.entryAbs X).reindex e e := by ext i j; simp [Matrix.entryAbs_apply]
private lemma sum_ite_eq_unique {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ)
    (huniq : ∃ a, ∀ q, P q ↔ q = a) : (∑ q : α, if P q then c else 0) = c := by
  obtain ⟨a, ha⟩ := huniq; rw [Finset.sum_eq_single a]
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ((ha a).mpr rfl))
  · exact fun q _ hne ↦ ite_eq_right_iff.mpr fun hq ↦ False.elim (hne ((ha q).mp hq))
  · exact fun h ↦ False.elim (h (Finset.mem_univ a))
/-- Exact Frobenius norm squared identity for `I - (1 / 26) • hpgmpStencilMatrix 2 2 2 β`. -/
theorem sum_sq_one_sub_inv26_hpgmpStencilMatrix_two (β : ℝ) :
    let A := hpgmpStencilMatrix 2 2 2 β;
    let M := (1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ);
    ∑ p : Fin 2 × Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2 × Fin 2, ‖((1 : Matrix (Fin 2 × Fin 2 × Fin 2)
      (Fin 2 × Fin 2 × Fin 2) ℝ) - A * M) p q‖ ^ 2 = (14 + 2 * β ^ 2) / 169 := by
  dsimp only; set A := hpgmpStencilMatrix 2 2 2 β
  set B := (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) -
    A * ((1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ))
  have hB_entry : ∀ p q : Fin 2 × Fin 2 × Fin 2, ‖B p q‖ ^ 2 = (1 / 26 : ℝ) ^ 2 + (if p = q then
    -(1 / 26 : ℝ) ^ 2 else 0) + (if isForwardZNeighbor p q then ((1 - β) / 26) ^ 2 - (1 / 26) ^ 2
    else 0) + (if isBackwardZNeighbor p q then ((1 + β) / 26) ^ 2 - (1 / 26) ^ 2 else 0) := by
    intro p q; rw [show B p q = (1 : Matrix _ _ ℝ) p q - (1 / 26 : ℝ) * A p q by simp [B],
      Real.norm_eq_abs, sq_abs]; by_cases hpq : p = q
    · subst hpq
      have hnf : ¬ isForwardZNeighbor p p := fun h ↦ by rw [isForwardZNeighbor_def] at h; omega
      have hnb : ¬ isBackwardZNeighbor p p := fun h ↦ by rw [isBackwardZNeighbor_def] at h; omega
      rw [Matrix.one_apply_eq]; dsimp only [A]; rw [hpgmpStencilMatrix_apply]; simp [hnf, hnb]
    · have hp1 := p.1.isLt; have hp2 := p.2.1.isLt; have hp3 := p.2.2.isLt
      have hq1 := q.1.isLt; have hq2 := q.2.1.isLt; have hq3 := q.2.2.isLt
      have hsn : isStencilNeighbor p q := by
        rw [isStencilNeighbor_def, abs_le, abs_le, abs_le]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
      rw [Matrix.one_apply_ne hpq]; by_cases hf : isForwardZNeighbor p q
      · have hnb : ¬ isBackwardZNeighbor p q := fun hb ↦ by
          rw [isForwardZNeighbor_def] at hf; rw [isBackwardZNeighbor_def] at hb; omega
        dsimp only [A]; rw [hpgmpStencilMatrix_apply]; simp only [hpq, ↓reduceIte, hf, hnb]; ring
      · by_cases hb : isBackwardZNeighbor p q
        · dsimp only [A]; rw [hpgmpStencilMatrix_apply]; simp only [hpq, ↓reduceIte, hf, hb]; ring
        · dsimp only [A]; rw [hpgmpStencilMatrix_apply]
          simp only [hpq, ↓reduceIte, hf, hb, hsn]; ring
  have hrow : ∀ p : Fin 2 × Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2 × Fin 2, ‖B p q‖ ^ 2 = 7 * (1 / 26 :
    ℝ) ^ 2 + (if (p.2.2 : ℕ) + 1 < 2 then ((1 - β) / 26) ^ 2 - (1 / 26) ^ 2 else 0) + (if 0 <
    (p.2.2 : ℕ) then ((1 + β) / 26) ^ 2 - (1 / 26) ^ 2 else 0) := by
    intro p; simp_rw [hB_entry p]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hconst : ∑ _q : Fin 2 × Fin 2 × Fin 2, (1 / 26 : ℝ) ^ 2 = 8 * (1 / 26 : ℝ) ^ 2 := by simp
    have hdiag : ∑ q : Fin 2 × Fin 2 × Fin 2, (if p = q then -(1 / 26 : ℝ) ^ 2 else 0) =
        -(1 / 26 : ℝ) ^ 2 := by simp
    have hfwd : ∑ q : Fin 2 × Fin 2 × Fin 2,
        (if isForwardZNeighbor p q then ((1 - β) / 26) ^ 2 - (1 / 26) ^ 2 else 0) =
        if (p.2.2 : ℕ) + 1 < 2 then ((1 - β) / 26) ^ 2 - (1 / 26) ^ 2 else 0 := by
      by_cases hlt : (p.2.2 : ℕ) + 1 < 2
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
        refine sum_ite_eq_unique _ _ ⟨(p.1, p.2.1, ⟨(p.2.2 : ℕ) + 1, hlt⟩), fun q ↦ ?_⟩
        rw [isForwardZNeighbor_def]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp; omega))),
          fun hq ↦ by subst hq; exact ⟨rfl, rfl, by simp⟩⟩
      · have hnone : ∀ q, ¬ isForwardZNeighbor p q := fun q hf ↦ by
          rw [isForwardZNeighbor_def] at hf; have := q.2.2.isLt; omega
        simp [hlt, hnone]
    have hbwd : ∑ q : Fin 2 × Fin 2 × Fin 2,
        (if isBackwardZNeighbor p q then ((1 + β) / 26) ^ 2 - (1 / 26) ^ 2 else 0) =
        if 0 < (p.2.2 : ℕ) then ((1 + β) / 26) ^ 2 - (1 / 26) ^ 2 else 0 := by
      by_cases hpos : 0 < (p.2.2 : ℕ)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos)]
        refine sum_ite_eq_unique _ _ ⟨(p.1, p.2.1, ⟨(p.2.2 : ℕ) - 1, by omega⟩), fun q ↦ ?_⟩
        rw [isBackwardZNeighbor_def]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp; omega))),
          fun hq ↦ by subst hq; exact ⟨rfl, rfl, by simp; omega⟩⟩
      · have hnone : ∀ q, ¬ isBackwardZNeighbor p q := fun q hb ↦ by
          rw [isBackwardZNeighbor_def] at hb; omega
        simp [hpos, hnone]
    rw [hconst, hdiag, hfwd, hbwd]; ring
  simp_rw [hrow, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num; ring
/-- Spectral norm contraction `< 3 / 10 < 1 / 3` for `I - (1 / 26) • hpgmpStencilMatrix 2 2 2 β`
whenever `|β| ≤ 1 / 2`, together with `‖A‖ < 34` and `‖Matrix.entryAbs A‖ < 75`. -/
theorem l2_opNorm_one_sub_inv26_hpgmp_lt {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    let A := hpgmpStencilMatrix 2 2 2 β;
    let M := (1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ);
    ‖(1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) - A * M‖ < 3 / 10 ∧ ‖A‖ < 34 ∧
      ‖Matrix.entryAbs A‖ < 75 := by
  dsimp only; set A := hpgmpStencilMatrix 2 2 2 β
  set M := (1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ)
  set B := (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) - A * M
  have hB_lt : ‖B‖ < 3 / 10 := by
    refine lt_of_le_of_lt (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul B).1 ?_
    rw [sum_sq_one_sub_inv26_hpgmpStencilMatrix_two β, Real.sqrt_lt' (by norm_num)]
    have ha := sq_abs β; nlinarith [abs_nonneg β]
  have h1_le : ‖(1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ)‖ ≤ 1 :=
    l2_opNorm_le_of_forall_toEuclideanLin zero_le_one fun v ↦ by simp
  have hAM_le : ‖A * M‖ ≤ ‖(1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ)‖ + ‖B‖ :=
    by rw [show A * M = 1 - B by simp [B]]; exact norm_sub_le _ _
  have hA_lt : ‖A‖ < 34 := by
    have hA_eq : A = (26 : ℝ) • (A * M) := by simp [M, smul_smul]
    calc ‖A‖ = ‖(26 : ℝ) • (A * M)‖ := by rw [← hA_eq]
      _ ≤ ‖(26 : ℝ)‖ * ‖A * M‖ := norm_smul_le _ _
      _ = 26 * ‖A * M‖ := by norm_num
      _ < 34 := by linarith
  have hEA_sum : ∑ p : Fin 2 × Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2 × Fin 2, ‖Matrix.entryAbs A p q‖
      ^ 2 ≤ 8 * (26 ^ 2 + 7 * (3 / 2 : ℝ) ^ 2) := by
    have hrow_abs : ∀ p : Fin 2 × Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2 × Fin 2, ‖Matrix.entryAbs A p
        q‖ ^ 2 ≤ 26 ^ 2 + 7 * (3 / 2 : ℝ) ^ 2 := fun p ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      have hdiag : ‖Matrix.entryAbs A p p‖ ^ 2 = 26 ^ 2 := by
        simp [Matrix.entryAbs_apply, A, hpgmpStencilMatrix_apply]
      have hoff : ∑ q ∈ Finset.univ.erase p, ‖Matrix.entryAbs A p q‖ ^ 2 ≤
          ∑ _q ∈ Finset.univ.erase p, (3 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun q hq ↦ by
        have hpq := (Finset.mem_erase.mp hq).1.symm
        have hle_entry : |A p q| ≤ 3 / 2 := by
          dsimp only [A]; rw [hpgmpStencilMatrix_apply]; simp only [hpq, ↓reduceIte]; split_ifs
          · rw [abs_le]; constructor <;> linarith [abs_le.mp hβ]
          · rw [abs_le]; constructor <;> linarith [abs_le.mp hβ]
          · norm_num
          · norm_num
        rw [Matrix.entryAbs_apply, Real.norm_eq_abs, abs_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (A p q)]) hle_entry
      have hcard : (Finset.univ.erase p).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hoff; linarith
    exact (Finset.sum_le_sum fun p _ ↦ hrow_abs p).trans_eq (by simp; norm_num)
  refine ⟨hB_lt, hA_lt, lt_of_le_of_lt
    (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul (Matrix.entryAbs A)).1 ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]; linarith
/-- Two-step `fp16` rounded preconditioned Richardson step (`R_2`) starting from `z₀ = 0`. -/
noncomputable def flPrecondRichardsonTwoStep {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (ω : Fin 2 →
    ℝ) (v : Fin n → ℝ) (δA ηA δM ηM : Fin 2 → Fin n → Fin n → ℝ) (ρr ρs ρz : Fin 2 → Fin n → ℝ) :
    Fin n → ℝ :=
  let Ahat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (A i j)
  let Mhat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (M i j)
  let z₁ := flPrecondRichardsonStep Ahat Mhat (FloatingPoint.rnBinade binary32Precision (ω 0)) v 0
    (δA 0) (ηA 0) (δM 0) (ηM 0) (ρr 0) (ρs 0) (ρz 0)
  flPrecondRichardsonStep Ahat Mhat (FloatingPoint.rnBinade binary32Precision (ω 1)) v z₁ (δA 1)
    (ηA 1) (δM 1) (ηM 1) (ρr 1) (ρs 1) (ρz 1)
theorem flPrecondRichardsonTwoStep_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (ω : Fin 2 → ℝ) (v
    : Fin n → ℝ) (δA ηA δM ηM : Fin 2 → Fin n → Fin n → ℝ) (ρr ρs ρz : Fin 2 → Fin n → ℝ) :
    flPrecondRichardsonTwoStep A M ω v δA ηA δM ηM ρr ρs ρz =
      (let Ahat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (A i j);
      let Mhat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (M i j);
      let z₁ := flPrecondRichardsonStep Ahat Mhat (FloatingPoint.rnBinade binary32Precision (ω 0))
        v 0 (δA 0) (ηA 0) (δM 0) (ηM 0) (ρr 0) (ρs 0) (ρz 0);
      flPrecondRichardsonStep Ahat Mhat (FloatingPoint.rnBinade binary32Precision (ω 1)) v z₁
        (δA 1) (ηA 1) (δM 1) (ηM 1) (ρr 1) (ρs 1) (ρz 1)) := rfl
private lemma binade_coeff_eight_props : 0 ≤ ((2 * 8 + 5 : ℕ) : ℝ) * binary16UnitRoundoff +
    FloatingPoint.binomQuadRem (2 * 8 + 5) binary16UnitRoundoff + (1 + binary16UnitRoundoff) ^ (2 *
    8 + 5) * binary32UnitRoundoff ∧ ((2 * 8 + 5 : ℕ) : ℝ) * binary16UnitRoundoff +
    FloatingPoint.binomQuadRem (2 * 8 + 5) binary16UnitRoundoff + (1 + binary16UnitRoundoff) ^ (2 *
    8 + 5) * binary32UnitRoundoff < 1 / 90 := by
  have hrem := FloatingPoint.one_add_pow_sub_one_eq_add_binomQuadRem 21 binary16UnitRoundoff
  rw [show ((2 * 8 + 5 : ℕ) : ℝ) * binary16UnitRoundoff +
      FloatingPoint.binomQuadRem (2 * 8 + 5) binary16UnitRoundoff +
      (1 + binary16UnitRoundoff) ^ (2 * 8 + 5) * binary32UnitRoundoff =
      (1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ 21 - 1 by
    rw [show (2 * 8 + 5 : ℕ) = 21 by norm_num]; linarith,
    binary16UnitRoundoff_eq, binary32UnitRoundoff_eq]
  constructor <;> norm_num
private lemma stencil_eight_bounds {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    let A8 := (hpgmpStencilMatrix 2 2 2 β).reindex stencilGridEquiv stencilGridEquiv;
    let M8 := ((1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2)
      ℝ)).reindex stencilGridEquiv stencilGridEquiv;
    ‖(1 : Matrix (Fin 8) (Fin 8) ℝ) - A8 * M8‖ < 3 / 10 ∧ ‖A8‖ < 34 ∧ ‖Matrix.entryAbs A8‖ < 75 ∧
      M8 = (1 / 26 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) ∧ ‖Matrix.entryAbs M8‖ ≤ 1 / 26 ∧ ‖M8‖ ≤
      1 / 26 := by
  dsimp only; set A := hpgmpStencilMatrix 2 2 2 β
  set M := (1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ)
  set A8 := A.reindex stencilGridEquiv stencilGridEquiv
  set M8 := M.reindex stencilGridEquiv stencilGridEquiv
  obtain ⟨hB_lt, hA_lt, hEA_lt⟩ := l2_opNorm_one_sub_inv26_hpgmp_lt hβ
  have hB8_lt : ‖(1 : Matrix (Fin 8) (Fin 8) ℝ) - A8 * M8‖ < 3 / 10 := by
    rw [show (1 : Matrix (Fin 8) (Fin 8) ℝ) - A8 * M8 =
        ((1 : Matrix _ _ ℝ) - A * M).reindex stencilGridEquiv stencilGridEquiv by
      rw [← reindex_mul]; ext i j; simp only [Matrix.sub_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]; rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]]
    rwa [norm_reindex_eq]
  have hM8_eq : M8 = (1 / 26 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext i j; simp only [M8, M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      smul_eq_mul]; rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]
  have h1_bound : ‖(1 / 26 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)‖ ≤ 1 / 26 :=
    (norm_smul_le (1 / 26 : ℝ) (1 : Matrix (Fin 8) (Fin 8) ℝ)).trans (by norm_num)
  have hEM8_le : ‖Matrix.entryAbs M8‖ ≤ 1 / 26 := by
    rw [show Matrix.entryAbs M8 = (1 / 26 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) by
      ext i j; rw [Matrix.entryAbs_apply, hM8_eq]; by_cases hij : i = j <;> simp [hij]]
    exact h1_bound
  exact ⟨hB8_lt, by rwa [norm_reindex_eq], by rwa [reindex_entryAbs, norm_reindex_eq], hM8_eq,
    hEM8_le, by rwa [hM8_eq]⟩
private lemma stencil_oneStep_fl_err_lt (A8 M8 : Matrix (Fin 8) (Fin 8) ℝ) (hEA8 : ‖Matrix.entryAbs
    A8‖ < 75) (hEM8 : ‖Matrix.entryAbs M8‖ ≤ 1 / 26) (ω : ℝ) (hω : |ω - 1| ≤ 3 / 7) (v zIn :
    EuclideanSpace ℝ (Fin 8)) (hv : ‖v‖ = 1) (bz B : ℝ) (hbz : ‖zIn‖ ≤ bz) (hB : bz + (10 / 7) * (1
    / 26) * (1 + 75 * bz) ≤ B) (hB_pos : 0 < B) (δA ηA δM ηM : Fin 8 → Fin 8 → ℝ) (ρr ρs ρz : Fin 8
    → ℝ) (hδA : ∀ i j, |δA i j| ≤ binary16UnitRoundoff) (hηA : ∀ i j, |ηA i j| ≤
    binary16UnitRoundoff) (hρr : ∀ i, |ρr i| ≤ binary16UnitRoundoff) (hδM : ∀ i j, |δM i j| ≤
    binary16UnitRoundoff) (hηM : ∀ i j, |ηM i j| ≤ binary16UnitRoundoff) (hρs : ∀ i, |ρs i| ≤
    binary16UnitRoundoff) (hρz : ∀ i, |ρz i| ≤ binary16UnitRoundoff) :
    let Ahat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (A8 i j);
    let Mhat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (M8 i j);
    ‖WithLp.toLp 2 (precondRichardsonExact A8 M8 ω v.ofLp zIn.ofLp) - WithLp.toLp 2
      (flPrecondRichardsonStep Ahat Mhat (FloatingPoint.rnBinade binary32Precision ω) v.ofLp
      zIn.ofLp δA ηA δM ηM ρr ρs ρz)‖ < (1 / 90 : ℝ) * B := by
  dsimp only
  have h0 := norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_rnBinade_le A8 M8 ω v zIn
    δA ηA δM ηM ρr ρs ρz hδA hηA hρr hδM hηM hρs hρz; dsimp only at h0
  have hω_abs : |ω| ≤ 10 / 7 := by have h := abs_sub_abs_le_abs_sub ω 1; norm_num at h; linarith
  have hbound : ‖zIn‖ + |ω| * ‖Matrix.entryAbs M8‖ * (‖v‖ + ‖Matrix.entryAbs A8‖ * ‖zIn‖) ≤ B := by
    have hEA_z := mul_le_mul hEA8.le hbz (norm_nonneg _) (by positivity)
    have hmid : |ω| * ‖Matrix.entryAbs M8‖ * (‖v‖ + ‖Matrix.entryAbs A8‖ * ‖zIn‖) ≤ (10 / 7) * (1 /
      26) * (1 + 75 * bz) := by
      rw [hv]; exact mul_le_mul (mul_le_mul hω_abs hEM8 (norm_nonneg _) (by positivity)) (by
        linarith) (by positivity) (by positivity)
    linarith
  obtain ⟨hc_nn, hc_lt⟩ := binade_coeff_eight_props
  exact lt_of_le_of_lt (h0.trans (mul_le_mul_of_nonneg_left hbound hc_nn)) (mul_lt_mul_of_pos_right
    hc_lt hB_pos)
private lemma stencil_twoStep_exact_contract {A8 M8 : Matrix (Fin 8) (Fin 8) ℝ} (hB8 : ‖(1 : Matrix
    (Fin 8) (Fin 8) ℝ) - A8 * M8‖ ≤ 3 / 10) (hM8_eq : M8 = (1 / 26 : ℝ) • (1 : Matrix (Fin 8) (Fin
    8) ℝ)) (ω : Fin 2 → ℝ) (hω : ∀ k, |ω k - 1| ≤ 3 / 7) (v z₁Fl : EuclideanSpace ℝ (Fin 8)) (hv :
    ‖v‖ = 1) :
    let z₁Ex := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 0) v.ofLp 0);
    let z₂ExFl := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 1) v.ofLp z₁Fl.ofLp);
    let z₂ExEx := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 1) v.ofLp z₁Ex.ofLp);
    ‖z₂ExEx - z₂ExFl‖ ≤ (6 / 7 : ℝ) * ‖z₁Ex - z₁Fl‖ ∧ ‖v - A8.toEuclideanLin z₂ExEx‖ ≤ 36 / 49 := by
  dsimp only
  set z₁Ex := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 0) v.ofLp 0)
  set z₂ExFl := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 1) v.ofLp z₁Fl.ofLp)
  set z₂ExEx := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 1) v.ofLp z₁Ex.ofLp)
  have hC : ∀ k, ‖(1 : Matrix (Fin 8) (Fin 8) ℝ) - ω k • (A8 * M8)‖ ≤ 6 / 7 := fun k ↦
    (l2_opNorm_one_sub_smul_le_of_abs_sub_one_le (by norm_num) hB8 (by linarith [hω k])).trans_eq
      (by norm_num)
  have hcomm : A8 * M8 = M8 * A8 := by
    rw [hM8_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hprop : ‖z₂ExEx - z₂ExFl‖ ≤ (6 / 7 : ℝ) * ‖z₁Ex - z₁Fl‖ := by
    rw [show z₂ExEx - z₂ExFl =
        ((1 : Matrix (Fin 8) (Fin 8) ℝ) - ω 1 • (A8 * M8)).toEuclideanLin (z₁Ex - z₁Fl) by
      apply WithLp.ofLp_injective 2; ext i
      simp only [z₂ExEx, z₂ExFl, precondRichardsonExact_def, Matrix.toLpLin_apply, WithLp.ofLp_sub,
        Pi.sub_apply, hcomm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact (norm_toEuclideanLin_le_l2_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC 1)
      (norm_nonneg _))
  have heq1 : v - A8.toEuclideanLin z₁Ex =
      ((1 : Matrix (Fin 8) (Fin 8) ℝ) - ω 0 • (A8 * M8)).toEuclideanLin v := by
    apply WithLp.ofLp_injective 2; change v.ofLp - A8 *ᵥ z₁Ex.ofLp = (1 - ω 0 • (A8 * M8)) *ᵥ v.ofLp
    simp only [z₁Ex, precondRichardsonExact_def, Matrix.mulVec_zero, sub_zero, zero_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
  have heq2 : v - A8.toEuclideanLin z₂ExEx =
      ((1 : Matrix (Fin 8) (Fin 8) ℝ) - ω 1 • (A8 * M8)).toEuclideanLin
        (v - A8.toEuclideanLin z₁Ex) := by
    apply WithLp.ofLp_injective 2
    have hz₂_step : z₂ExEx.ofLp = z₁Ex.ofLp + ω 1 • (M8 *ᵥ (v.ofLp - A8 *ᵥ z₁Ex.ofLp)) := rfl
    change v.ofLp - A8 *ᵥ z₂ExEx.ofLp = (1 - ω 1 • (A8 * M8)) *ᵥ (v.ofLp - A8 *ᵥ z₁Ex.ofLp)
    rw [hz₂_step, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec]; abel
  refine ⟨hprop, ?_⟩; rw [heq2]
  calc ‖((1 : Matrix (Fin 8) (Fin 8) ℝ) - ω 1 • (A8 * M8)).toEuclideanLin
          (v - A8.toEuclideanLin z₁Ex)‖
      ≤ ‖(1 : Matrix (Fin 8) (Fin 8) ℝ) - ω 1 • (A8 * M8)‖ * ‖v - A8.toEuclideanLin z₁Ex‖ :=
        norm_toEuclideanLin_le_l2_opNorm _ _
    _ ≤ (6 / 7) * ‖((1 : Matrix (Fin 8) (Fin 8) ℝ) - ω 0 • (A8 * M8)).toEuclideanLin v‖ := by
      rw [heq1]; exact mul_le_mul (hC 1) le_rfl (norm_nonneg _) (by norm_num)
    _ ≤ (6 / 7) * ((6 / 7) * ‖v‖) := by
      gcongr; exact (norm_toEuclideanLin_le_l2_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC 0)
        (norm_nonneg _))
    _ = 36 / 49 := by rw [hv]; norm_num
/-- **Combined adaptive + `fp16` `R_2` contraction on the 8-node 3D stencil (`|β| ≤ 1 / 2`)**. -/
theorem norm_sub_toEuclideanLin_flPrecondRichardsonTwoStep_le {β : ℝ} (hβ : |β| ≤ 1 / 2) (ω : Fin 2
    → ℝ) (hω : ∀ k, |ω k - 1| ≤ 3 / 7) (v : EuclideanSpace ℝ (Fin 8)) (hv : ‖v‖ = 1) (δA ηA δM ηM :
    Fin 2 → Fin 8 → Fin 8 → ℝ) (ρr ρs ρz : Fin 2 → Fin 8 → ℝ) (hδA : ∀ k i j, |δA k i j| ≤
    binary16UnitRoundoff) (hηA : ∀ k i j, |ηA k i j| ≤ binary16UnitRoundoff) (hρr : ∀ k i, |ρr k i|
    ≤ binary16UnitRoundoff) (hδM : ∀ k i j, |δM k i j| ≤ binary16UnitRoundoff) (hηM : ∀ k i j, |ηM
    k i j| ≤ binary16UnitRoundoff) (hρs : ∀ k i, |ρs k i| ≤ binary16UnitRoundoff) (hρz : ∀ k i, |ρz
    k i| ≤ binary16UnitRoundoff) :
    let A8 := (hpgmpStencilMatrix 2 2 2 β).reindex stencilGridEquiv stencilGridEquiv;
    let M8 := ((1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2)
      ℝ)).reindex stencilGridEquiv stencilGridEquiv;
    ‖v - A8.toEuclideanLin (WithLp.toLp 2 (flPrecondRichardsonTwoStep A8 M8 ω v.ofLp δA ηA δM ηM ρr
      ρs ρz))‖ ≤ 19 / 20 := by
  dsimp only; set A8 := (hpgmpStencilMatrix 2 2 2 β).reindex stencilGridEquiv stencilGridEquiv
  set M8 := ((1 / 26 : ℝ) • (1 : Matrix _ _ ℝ)).reindex stencilGridEquiv stencilGridEquiv
  obtain ⟨hB8_lt, hA8_lt, hEA8_lt, hM8_eq, hEM8_le, hM8_le⟩ := stencil_eight_bounds hβ
  let Ahat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (A8 i j)
  let Mhat := Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (M8 i j)
  let z₁Fl := WithLp.toLp 2 (flPrecondRichardsonStep Ahat Mhat
    (FloatingPoint.rnBinade binary32Precision (ω 0)) v.ofLp 0 (δA 0) (ηA 0) (δM 0) (ηM 0) (ρr 0)
    (ρs 0) (ρz 0))
  let z₁Ex := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 0) v.ofLp 0)
  let z₂ExFl := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 1) v.ofLp z₁Fl.ofLp)
  let z₂ExEx := WithLp.toLp 2 (precondRichardsonExact A8 M8 (ω 1) v.ofLp z₁Ex.ofLp)
  let z₂Fl := WithLp.toLp 2 (flPrecondRichardsonStep Ahat Mhat
    (FloatingPoint.rnBinade binary32Precision (ω 1)) v.ofLp z₁Fl.ofLp (δA 1) (ηA 1) (δM 1) (ηM 1)
    (ρr 1) (ρs 1) (ρz 1))
  have herr0 : ‖z₁Ex - z₁Fl‖ < 1 / 1600 := (stencil_oneStep_fl_err_lt A8 M8 hEA8_lt hEM8_le (ω 0)
    (hω 0) v 0 hv 0 (5 / 91) (by simp) (by norm_num) (by norm_num) (δA 0) (ηA 0) (δM 0) (ηM 0) (ρr
    0) (ρs 0) (ρz 0) (hδA 0) (hηA 0) (hρr 0) (hδM 0) (hηM 0) (hρs 0) (hρz 0)).trans_le
    (by norm_num)
  have hz₁Ex_le : ‖z₁Ex‖ ≤ 5 / 91 := by
    have hω0_abs : |ω 0| ≤ 10 / 7 := by
      have h := abs_sub_abs_le_abs_sub (ω 0) 1; norm_num at h; linarith [hω 0]
    rw [show z₁Ex = (ω 0 • M8).toEuclideanLin v by
      apply WithLp.ofLp_injective 2; ext i
      simp [z₁Ex, precondRichardsonExact_apply, Matrix.toLpLin_apply]]
    calc ‖(ω 0 • M8).toEuclideanLin v‖ ≤ ‖ω 0 • M8‖ * ‖v‖ := norm_toEuclideanLin_le_l2_opNorm _ _
      _ ≤ (‖ω 0‖ * ‖M8‖) * 1 := by
        rw [hv]; exact mul_le_mul_of_nonneg_right (norm_smul_le _ _) zero_le_one
      _ ≤ (10 / 7 * (1 / 26)) * 1 := by gcongr; simpa [Real.norm_eq_abs] using hω0_abs
      _ = 5 / 91 := by norm_num
  have hz₁Fl_lt : ‖z₁Fl‖ < 1 / 17 := by
    have htri : ‖z₁Fl‖ ≤ ‖z₁Ex‖ + ‖z₁Ex - z₁Fl‖ := by
      conv_lhs => rw [show z₁Fl = z₁Ex - (z₁Ex - z₁Fl) by abel]
      exact norm_sub_le _ _
    linarith
  have herr1 : ‖z₂ExFl - z₂Fl‖ < 1 / 225 := (stencil_oneStep_fl_err_lt A8 M8 hEA8_lt hEM8_le (ω 1)
    (hω 1) v z₁Fl hv (1 / 17) (2 / 5) hz₁Fl_lt.le (by norm_num) (by norm_num) (δA 1) (ηA 1) (δM 1)
    (ηM 1) (ρr 1) (ρs 1) (ρz 1) (hδA 1) (hηA 1) (hρr 1) (hδM 1) (hηM 1) (hρs 1) (hρz 1)).trans_eq
    (by norm_num)
  obtain ⟨hprop, hex_res⟩ := stencil_twoStep_exact_contract hB8_lt.le hM8_eq ω hω v z₁Fl hv
  have htot_z : ‖z₂ExEx - z₂Fl‖ < 1 / 180 := by
    have htri : ‖z₂ExEx - z₂Fl‖ ≤ ‖z₂ExEx - z₂ExFl‖ + ‖z₂ExFl - z₂Fl‖ := by
      conv_lhs => rw [show z₂ExEx - z₂Fl = (z₂ExEx - z₂ExFl) + (z₂ExFl - z₂Fl) by abel]
      exact norm_add_le _ _
    linarith
  have hfinal_err : ‖A8.toEuclideanLin (z₂ExEx - z₂Fl)‖ < 34 * (1 / 180) := lt_of_le_of_lt
    (norm_toEuclideanLin_le_l2_opNorm A8 _) (mul_lt_mul_of_nonneg_of_pos hA8_lt htot_z.le
    (norm_nonneg _) (by norm_num))
  have hz₂_eq : flPrecondRichardsonTwoStep A8 M8 ω v.ofLp δA ηA δM ηM ρr ρs ρz = z₂Fl.ofLp := rfl
  rw [hz₂_eq, WithLp.toLp_ofLp, show v - A8.toEuclideanLin z₂Fl = (v - A8.toEuclideanLin z₂ExEx) +
    A8.toEuclideanLin (z₂ExEx - z₂Fl) by rw [map_sub]; abel]
  linarith [norm_add_le (v - A8.toEuclideanLin z₂ExEx) (A8.toEuclideanLin (z₂ExEx - z₂Fl))]
/-- Transported 2-step `fp16` rounded preconditioned Richardson operator on `2 × 2 × 2`. -/
noncomputable def stencilRichardsonOp (β : ℝ) (ω_seq : ℕ → Fin 2 → ℝ) (δA ηA δM ηM : ℕ → Fin 2 →
    Fin 8 → Fin 8 → ℝ) (ρr ρs ρz : ℕ → Fin 2 → Fin 8 → ℝ) (idx : ℕ) (v : EuclideanSpace ℝ (Fin 2 ×
    Fin 2 × Fin 2)) : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) :=
  let A8 := (hpgmpStencilMatrix 2 2 2 β).reindex stencilGridEquiv stencilGridEquiv
  let M8 := ((1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ)).reindex
    stencilGridEquiv stencilGridEquiv
  let v8 : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun i ↦ v.ofLp (stencilGridEquiv.symm i))
  let z8 := flPrecondRichardsonTwoStep A8 M8 (ω_seq idx) v8.ofLp (δA idx) (ηA idx) (δM idx) (ηM
    idx) (ρr idx) (ρs idx) (ρz idx)
  WithLp.toLp 2 (fun p ↦ z8 (stencilGridEquiv p))
private lemma norm_sub_toEuclideanLin_stencilRichardsonOp_le {β : ℝ} (hβ : |β| ≤ 1 / 2) (ω_seq : ℕ
    → Fin 2 → ℝ) (hω : ∀ idx k, |ω_seq idx k - 1| ≤ 3 / 7) (δA ηA δM ηM : ℕ → Fin 2 → Fin 8 → Fin 8
    → ℝ) (ρr ρs ρz : ℕ → Fin 2 → Fin 8 → ℝ) (hδA : ∀ idx k i j, |δA idx k i j| ≤
    binary16UnitRoundoff) (hηA : ∀ idx k i j, |ηA idx k i j| ≤ binary16UnitRoundoff) (hρr : ∀ idx k
    i, |ρr idx k i| ≤ binary16UnitRoundoff) (hδM : ∀ idx k i j, |δM idx k i j| ≤
    binary16UnitRoundoff) (hηM : ∀ idx k i j, |ηM idx k i j| ≤ binary16UnitRoundoff) (hρs : ∀ idx k
    i, |ρs idx k i| ≤ binary16UnitRoundoff) (hρz : ∀ idx k i, |ρz idx k i| ≤ binary16UnitRoundoff)
    (idx : ℕ) {v : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2)} (hv : ‖v‖ = 1) : ‖v -
    (hpgmpStencilMatrix 2 2 2 β).toEuclideanLin (stencilRichardsonOp β ω_seq δA ηA δM ηM ρr ρs ρz
    idx v)‖ ≤ 19 / 20 := by
  let A := hpgmpStencilMatrix 2 2 2 β; let A8 := A.reindex stencilGridEquiv stencilGridEquiv
  let M8 := ((1 / 26 : ℝ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ)).reindex
    stencilGridEquiv stencilGridEquiv
  let v8 : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun i ↦ v.ofLp (stencilGridEquiv.symm i))
  have hv8 : ‖v8‖ = 1 := by
    rw [← hv]; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact stencilGridEquiv.symm.sum_comp (fun x ↦ ‖v.ofLp x‖ ^ 2)
  let z8 := flPrecondRichardsonTwoStep A8 M8 (ω_seq idx) v8.ofLp (δA idx) (ηA idx) (δM idx) (ηM
    idx) (ρr idx) (ρs idx) (ρz idx)
  have h8 := norm_sub_toEuclideanLin_flPrecondRichardsonTwoStep_le hβ (ω_seq idx) (hω idx) v8 hv8
    (δA idx) (ηA idx) (δM idx) (ηM idx) (ρr idx) (ρs idx) (ρz idx) (hδA idx) (hηA idx) (hρr idx)
    (hδM idx) (hηM idx) (hρs idx) (hρz idx)
  have hnorm_eq : ‖v - A.toEuclideanLin (stencilRichardsonOp β ω_seq δA ηA δM ηM ρr ρs ρz idx v)‖ =
    ‖v8 - A8.toEuclideanLin (WithLp.toLp 2 z8)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv stencilGridEquiv (fun p ↦ ‖v.ofLp p - (A.toEuclideanLin
      (stencilRichardsonOp β ω_seq δA ηA δM ηM ρr ρs ρz idx v)).ofLp p‖ ^ 2) (fun i ↦ ‖v8.ofLp i -
      (A8.toEuclideanLin (WithLp.toLp 2 z8)).ofLp i‖ ^ 2) fun p ↦ ?_
    have hmul : (A *ᵥ fun q ↦ z8 (stencilGridEquiv q)) p = (A8 *ᵥ z8) (stencilGridEquiv p) := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Fintype.sum_equiv stencilGridEquiv (fun q ↦ A p q * z8 (stencilGridEquiv q)) (fun q' ↦
        A8 (stencilGridEquiv p) q' * z8 q') fun q ↦ by simp [A8]
    have hpt : v.ofLp p - (A.toEuclideanLin (stencilRichardsonOp β ω_seq δA ηA δM ηM ρr ρs ρz idx
      v)).ofLp p = v8.ofLp (stencilGridEquiv p) - (A8.toEuclideanLin (WithLp.toLp 2 z8)).ofLp
      (stencilGridEquiv p) := by
      change v.ofLp p - (A *ᵥ fun q ↦ z8 (stencilGridEquiv q)) p = v8.ofLp (stencilGridEquiv p) -
        (A8 *ᵥ z8) (stencilGridEquiv p); simp [v8, hmul]
    rw [hpt]
  rw [hnorm_eq]; exact h8
private lemma nineteen_twentieths_pow_lt_ten_neg_eight {q : ℕ} (hq : 360 ≤ q) : (19 / 20 : ℝ) ^ q <
    (10 : ℝ) ^ (-8 : ℤ) := by
  have hmono := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num) hq
  have hpow18 := pow_lt_pow_left₀ (by norm_num : (19 / 20 : ℝ) ^ 20 < 359 / 1000) (by positivity)
    (by norm_num : 18 ≠ 0)
  rw [← pow_mul, show 20 * 18 = 360 by norm_num] at hpow18
  exact lt_of_le_of_lt hmono (lt_trans hpow18 (by norm_num))
private lemma stencil_f3r_contraction_tail {m₁ m₂ m₃ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤
    m₃) (A : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) (R_seq : ℕ → Fin m₁ → Fin m₂
    → Fin m₃ → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2))
    (hinner : ∀ q (j₁ : Fin m₁) (j₂ : Fin m₂) (j₃ : Fin m₃) (v : EuclideanSpace ℝ (Fin 2 × Fin 2 ×
    Fin 2)), ‖v‖ = 1 → ‖v - A.toEuclideanLin (R_seq q j₁ j₂ j₃ v)‖ ≤ 19 / 20) :
    let b : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := EuclideanSpace.single (0, 0, 0) 1
    b ≠ 0 ∧ ‖b - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 1)‖ ≤ (19 / 20 : ℝ) * ‖b‖ ∧
      ‖b - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 1)‖ < ‖b‖ ∧ ∀ q : ℕ, 360 ≤ q → ‖b
      - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 q)‖ / ‖b‖ < (10 : ℝ) ^ (-8 : ℤ) :=
      by
  set b : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := EuclideanSpace.single (0, 0, 0) 1
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) (0, 0, 0); simp [b] at h00
  have hb_norm : ‖b‖ = 1 := by simp [b]
  have hcycle := (f3r_multiLevel_contraction A hm₁ hm₂ hm₃ R_seq (by norm_num) hinner).2.2.2 b 0 1
  rw [Matrix.linearResidual_zero_right, Matrix.linearResidual_def, pow_one] at hcycle
  have hstrict : ‖b - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 1)‖ < ‖b‖ := by
    linarith [norm_pos_iff.mpr hb_ne]
  refine ⟨hb_ne, hcycle, hstrict, fun q hq360 ↦ ?_⟩
  have hgeom := (f3r_multiLevel_contraction A hm₁ hm₂ hm₃ R_seq (by norm_num) hinner).2.2.2 b 0 q
  rw [Matrix.linearResidual_zero_right, Matrix.linearResidual_def, hb_norm, mul_one] at hgeom
  rw [hb_norm, div_one]; exact lt_of_le_of_lt hgeom (nineteen_twentieths_pow_lt_ten_neg_eight hq360)
/-- **Full non-degenerate intended-domain F3R instantiation on nonsymmetric 3D HPGMP**. -/
theorem hpgmp_two_half_f3r_full_convergence {m₁ m₂ m₃ c : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1
    ≤ m₃) (hc : 1 ≤ c) (v_seq : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2)) (hres : ∀ j : ℕ, ∀ k
    : Fin 2, adaptiveRichardsonRunResidual (hpgmpStencilMatrix 2 2 2 (1 / 2)) ((1 / 26 : ℝ) • 1) c
    v_seq ((j + 1) * c - 1) k ≠ 0) (δA ηA δM ηM : ℕ → Fin 2 → Fin 8 → Fin 8 → ℝ) (ρr ρs ρz : ℕ →
    Fin 2 → Fin 8 → ℝ) (hδA : ∀ idx k i j, |δA idx k i j| ≤ binary16UnitRoundoff) (hηA : ∀ idx k i
    j, |ηA idx k i j| ≤ binary16UnitRoundoff) (hρr : ∀ idx k i, |ρr idx k i| ≤
    binary16UnitRoundoff) (hδM : ∀ idx k i j, |δM idx k i j| ≤ binary16UnitRoundoff) (hηM : ∀ idx k
    i j, |ηM idx k i j| ≤ binary16UnitRoundoff) (hρs : ∀ idx k i, |ρs idx k i| ≤
    binary16UnitRoundoff) (hρz : ∀ idx k i, |ρz idx k i| ≤ binary16UnitRoundoff) :
    let A := hpgmpStencilMatrix 2 2 2 (1 / 2)
    let M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ := (1 / 26 : ℝ) • 1
    let b : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := EuclideanSpace.single (0, 0, 0) 1
    let ω_seq : ℕ → Fin 2 → ℝ := fun idx k ↦ (adaptiveRichardsonRun 2 A M c v_seq idx).weights k
    let R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) →
      EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := fun q j₁ j₂ j₃ ↦ stencilRichardsonOp (1 / 2)
      ω_seq δA ηA δM ηM ρr ρs ρz (((q * m₁ + j₁.1) * m₂ + j₂.1) * m₃ + j₃.1)
    ¬ A.IsSymm ∧ IsUnit A ∧ b ≠ 0 ∧
      ‖(1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) - A * M‖ < 3 / 10 ∧
      (∀ idx k, |ω_seq idx k - 1| ≤ 3 / 7) ∧
      ‖b - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 1)‖ ≤ (19 / 20 : ℝ) * ‖b‖ ∧
      ‖b - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 1)‖ < ‖b‖ ∧
      ∀ q : ℕ, 360 ≤ q →
        let xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 q
        ‖b - A.toEuclideanLin xq‖ / ‖b‖ < (10 : ℝ) ^ (-8 : ℤ) ∧ ‖xq - A⁻¹.toEuclideanLin b‖ ≤
          A.l2CondNumber * (10 : ℝ) ^ (-8 : ℤ) * ‖A⁻¹.toEuclideanLin b‖ := by
  let A := hpgmpStencilMatrix 2 2 2 (1 / 2)
  let M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ := (1 / 26 : ℝ) • 1
  let ω_seq : ℕ → Fin 2 → ℝ := fun idx k ↦ (adaptiveRichardsonRun 2 A M c v_seq idx).weights k
  let R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ → _ → _ := fun q j₁ j₂ j₃ ↦
    stencilRichardsonOp (1 / 2) ω_seq δA ηA δM ηM ρr ρs ρz
      (((q * m₁ + j₁.1) * m₂ + j₂.1) * m₃ + j₃.1)
  obtain ⟨hnsym, -, hA_unit⟩ := hpgmpStencilMatrix_two_half_props
  have hnorm_lt := (l2_opNorm_one_sub_inv26_hpgmp_lt (β := 1 / 2) (by norm_num)).1
  have hω : ∀ idx k, |ω_seq idx k - 1| ≤ 3 / 7 := fun idx k ↦
    ((adaptiveRichardsonRun_l2_opNorm_le_of_sub_lt_third 2 (by norm_num) hnorm_lt.le hc v_seq idx k
      (fun j _ ↦ hres j k)).1).trans_eq (by norm_num)
  have hinner : ∀ q j₁ j₂ j₃ v, ‖v‖ = 1 → ‖v - A.toEuclideanLin (R_seq q j₁ j₂ j₃ v)‖ ≤ 19 / 20 :=
    fun _ _ _ _ _ hv ↦ norm_sub_toEuclideanLin_stencilRichardsonOp_le (β := 1 / 2) (by norm_num)
      ω_seq hω δA ηA δM ηM ρr ρs ρz hδA hηA hρr hδM hηM hρs hρz _ hv
  obtain ⟨hb_ne, hcycle, hstrict, hstop⟩ := stencil_f3r_contraction_tail hm₁ hm₂ hm₃ A R_seq hinner
  exact ⟨hnsym, hA_unit, hb_ne, hnorm_lt, hω, hcycle, hstrict, fun q hq ↦ ⟨hstop q hq,
    norm_sub_inv_mulVec_le_of_rel_residual_lt_ten_neg_eight hA_unit hb_ne (hstop q hq)⟩⟩
/-- **Symmetric positive-definite 3D HPCG stencil instantiation** (`hpcgStencilMatrix 2 2 2`). -/
theorem hpcg_two_f3r_full_convergence {m₁ m₂ m₃ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃)
    (δA ηA δM ηM : ℕ → Fin 2 → Fin 8 → Fin 8 → ℝ) (ρr ρs ρz : ℕ → Fin 2 → Fin 8 → ℝ) (hδA : ∀ idx k
    i j, |δA idx k i j| ≤ binary16UnitRoundoff) (hηA : ∀ idx k i j, |ηA idx k i j| ≤
    binary16UnitRoundoff) (hρr : ∀ idx k i, |ρr idx k i| ≤ binary16UnitRoundoff) (hδM : ∀ idx k i
    j, |δM idx k i j| ≤ binary16UnitRoundoff) (hηM : ∀ idx k i j, |ηM idx k i j| ≤
    binary16UnitRoundoff) (hρs : ∀ idx k i, |ρs idx k i| ≤ binary16UnitRoundoff) (hρz : ∀ idx k i,
    |ρz idx k i| ≤ binary16UnitRoundoff) :
    let A := hpcgStencilMatrix 2 2 2
    let M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ := (1 / 26 : ℝ) • 1
    let b : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := EuclideanSpace.single (0, 0, 0) 1
    let R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) →
      EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := fun q j₁ j₂ j₃ ↦ stencilRichardsonOp 0 (fun _ _ ↦
      1) δA ηA δM ηM ρr ρs ρz (((q * m₁ + j₁.1) * m₂ + j₂.1) * m₃ + j₃.1)
    A.IsSymm ∧ A.PosDef ∧ IsUnit A ∧
      ‖(1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) - A * M‖ < 3 / 10 ∧
      ‖b - A.toEuclideanLin (f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 1)‖ < ‖b‖ ∧
      ∀ q : ℕ, 360 ≤ q →
        let xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 q
        ‖b - A.toEuclideanLin xq‖ / ‖b‖ < (10 : ℝ) ^ (-8 : ℤ) := by
  let A := hpcgStencilMatrix 2 2 2
  let M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ := (1 / 26 : ℝ) • 1
  let R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ → _ → _ := fun q j₁ j₂ j₃ ↦
    stencilRichardsonOp 0 (fun _ _ ↦ 1) δA ηA δM ηM ρr ρs ρz
      (((q * m₁ + j₁.1) * m₂ + j₂.1) * m₃ + j₃.1)
  obtain ⟨hA_unit, hA_pd⟩ := isUnit_and_posDef_hpcgStencilMatrix_two
  have hA0 : A = hpgmpStencilMatrix 2 2 2 0 := (hpgmpStencilMatrix_zero 2 2 2).symm
  have hnorm_lt : ‖(1 : Matrix _ _ ℝ) - A * M‖ < 3 / 10 := by
    rw [hA0]; exact (l2_opNorm_one_sub_inv26_hpgmp_lt (β := 0) (by norm_num)).1
  have hinner : ∀ q j₁ j₂ j₃ v, ‖v‖ = 1 → ‖v - A.toEuclideanLin (R_seq q j₁ j₂ j₃ v)‖ ≤ 19 / 20 :=
    by intro _ _ _ _ _ hv; rw [hA0]; exact norm_sub_toEuclideanLin_stencilRichardsonOp_le (β := 0)
         (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num) δA ηA δM ηM ρr ρs ρz
         hδA hηA hρr hδM hηM hρs hρz _ hv
  obtain ⟨-, -, hstrict, hstop⟩ := stencil_f3r_contraction_tail hm₁ hm₂ hm₃ A R_seq hinner
  exact ⟨hpcgStencilMatrix_isSymm 2 2 2, hA_pd, hA_unit, hnorm_lt, hstrict, hstop⟩
end StencilInstantiation

end Papers.arxiv_2505_20719
