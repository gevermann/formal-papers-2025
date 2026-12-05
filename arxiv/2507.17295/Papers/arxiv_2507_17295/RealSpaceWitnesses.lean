module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.CopySymmetricSector

import Mathlib.Tactic.Positivity

/-!
# Real-Space Bulk-to-Edge Non-Vacuity Witness on Rectangular OBC Lattices

This module provides the general diagonal-block asymptotic bulk-to-edge witness theorem
`exists_bulk_to_edge_of_diag_blocks` and the rectangular open-boundary non-vacuity witness
`exists_nonvacuous_rectLattice_bulk_to_edge`, under standard Lean axioms. The Vicsek fractal
generation-1 witness (`exists_nonvacuous_vicsekFractal_bulk_to_edge`) lives in
`VicsekWitness.lean`.

1. `exists_bulk_to_edge_of_diag_blocks`: constructs a large-mass rescaled anti-parallel stacked-QSH
   Hamiltonian, a pure-bulk initial state $\psi_0$, and an eigenmode decomposition with strict
   imaginary spectral gap and positive asymptotic edge occupation ratio from exact orthogonal
   diagonalizations of the effective $x$-anisotropic adjacency blocks `siteAdjMat S 5 b0Eff` and
   `siteAdjMat S 6 b1Eff`.
2. `exists_nonvacuous_rectLattice_bulk_to_edge`: directly instantiates
   `rectLattice_bulk_to_edge_localization` on `rectLattice 3 3` with anti-parallel NHSE
   $\gamma_1 = -\gamma_2 \ne 0$, nonzero masses, and nonzero $\mu, \nu$, giving $\rho(0) = -8$
   and $\rho(t) \to \rho[\psi_*] > 0$.

## Source correspondence

* `arxiv_v3.tex` (`arXiv:2507.17295v3`):
  * Main text Figs. 2, 4 & Eq. (2): `exists_bulk_to_edge_of_diag_blocks` and
    `exists_nonvacuous_rectLattice_bulk_to_edge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix Topology

section RealSpaceWitnesses

/-! ### Section 1: Asymptotic Bulk-to-Edge Existence from Diagonal-Block Spectral Data -/

private lemma exists_gt_six (a b c d e f : ℝ) :
    ∃ M : ℝ, a < M ∧ b < M ∧ c < M ∧ d < M ∧ e < M ∧ f < M := by
  let M := max (max (max a b) (max c d)) (max e f) + 1
  have h1 : max a b ≤ max (max a b) (max c d) := le_max_left _ _
  have h2 : max c d ≤ max (max a b) (max c d) := le_max_right _ _
  have h3 : max (max a b) (max c d) ≤ max (max (max a b) (max c d)) (max e f) := le_max_left _ _
  have h4 : max e f ≤ max (max (max a b) (max c d)) (max e f) := le_max_right _ _
  exact ⟨M, by linarith [le_max_left a b], by linarith [le_max_right a b],
    by linarith [le_max_left c d], by linarith [le_max_right c d],
    by linarith [le_max_left e f], by linarith [le_max_right e f]⟩

private noncomputable def blockQk {S : Finset (ℤ × ℤ)} (Q₀ Q₁ : Matrix S S ℝ) :
    Fin 4 → Matrix S S ℝ | 0 => Q₀ | 1 => Q₁ | 2 => Q₁ | 3 => Q₀

private noncomputable def blockEk {S : Finset (ℤ × ℤ)} (e₀ e₁ : S → ℝ) :
    Fin 4 → S → ℝ | 0 => e₀ | 1 => e₁ | 2 => e₁ | 3 => e₀

private noncomputable def blockU {S : Finset (ℤ × ℤ)} (Q₀ Q₁ : Matrix S S ℝ) :
    Matrix (S × Fin 4) (S × Fin 4) ℂ := Matrix.of fun (r, k) (q, l) ↦
  if k = l then ((blockSkinRatio k ^ r.1.1 * blockQk Q₀ Q₁ k r q : ℝ) : ℂ) else 0

private noncomputable def blockUinv {S : Finset (ℤ × ℤ)} (Q₀ Q₁ : Matrix S S ℝ) :
    Matrix (S × Fin 4) (S × Fin 4) ℂ := Matrix.of fun (q, k) (r, l) ↦
  if k = l then ((blockQk Q₀ Q₁ k r q * blockSkinRatio k ^ (-r.1.1) : ℝ) : ℂ) else 0

private noncomputable def blockVdiag (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  Matrix.of fun (r, k) (r', l) ↦ if k = l then vConjMat S (r, k) (r', k) else 0

private noncomputable def blockK (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  Matrix.of fun (r, k) (r', l) ↦
    if k = l then 0 else vConjMat S (r, k) (r', l) / (dOnsite k - dOnsite l)

private noncomputable def blockD (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  Matrix.diagonal fun p ↦ dOnsite p.2

private noncomputable def blockMu {S : Finset (ℤ × ℤ)} (e₀ e₁ : S → ℝ) : S × Fin 4 → ℂ :=
  fun (q, k) ↦ blockScaleC k * (blockEk e₀ e₁ k q : ℂ)

private lemma dOnsite_im (k : Fin 4) : (dOnsite k).im =
    if k.val = 0 then ω₁ else if k.val = 1 then ω₂ else if k.val = 2 then -ω₂ else -ω₁ := by
  fin_cases k
  · change (dOnsite 0).im = ω₁; simp
  · change (dOnsite 1).im = ω₂; simp
  · change (dOnsite 2).im = -ω₂; simp
  · change (dOnsite 3).im = -ω₁; simp

private lemma dOnsite_im_cases (x : Fin 4) :
    (x = 0 ∧ (dOnsite x).im = ω₁) ∨ (x = 1 ∧ (dOnsite x).im = ω₂) ∨
    (x = 2 ∧ (dOnsite x).im = -ω₂) ∨ (x = 3 ∧ (dOnsite x).im = -ω₁) := by
  fin_cases x
  · left; refine ⟨rfl, ?_⟩; change (dOnsite 0).im = ω₁; simp
  · right; left; refine ⟨rfl, ?_⟩; change (dOnsite 1).im = ω₂; simp
  · right; right; left; refine ⟨rfl, ?_⟩; change (dOnsite 2).im = -ω₂; simp
  · right; right; right; refine ⟨rfl, ?_⟩; change (dOnsite 3).im = -ω₁; simp

private lemma block_schur_identities (S : Finset (ℤ × ℤ))
    (Q₀ Q₁ : Matrix S S ℝ) (e₀ e₁ : S → ℝ)
    (hQ₀_orth : Q₀ᵀ * Q₀ = 1) (hQ₁_orth : Q₁ᵀ * Q₁ = 1)
    (hQ₀_diag : Q₀ᵀ * siteAdjMat S 5 b0Eff * Q₀ = Matrix.diagonal e₀)
    (hQ₁_diag : Q₁ᵀ * siteAdjMat S 6 b1Eff * Q₁ = Matrix.diagonal e₁) :
    blockUinv Q₀ Q₁ * blockU Q₀ Q₁ = 1 ∧
    blockUinv Q₀ Q₁ * blockVdiag S * blockU Q₀ Q₁ = Matrix.diagonal (blockMu e₀ e₁) ∧
    blockD S * blockK S - blockK S * blockD S = vConjMat S - blockVdiag S ∧
    blockUinv Q₀ Q₁ * blockD S * blockU Q₀ Q₁ = blockD S := by
  have hQk_orth : ∀ k, (blockQk Q₀ Q₁ k)ᵀ * blockQk Q₀ Q₁ k = 1 :=
    fun k ↦ by fin_cases k <;> assumption
  have hQk_diag : ∀ k, (blockQk Q₀ Q₁ k)ᵀ * siteAdjMat S (blockA k) (blockB k) *
      blockQk Q₀ Q₁ k = Matrix.diagonal (blockEk e₀ e₁ k) := fun k ↦ by fin_cases k <;> assumption
  have hUU : blockUinv Q₀ Q₁ * blockU Q₀ Q₁ = 1 := by
    ext ⟨q, k⟩ ⟨q', l⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockUinv, blockU, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl; rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
        (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc])]
      have hr_ne : blockSkinRatio k ≠ 0 := ne_of_gt (blockSkinRatio_pos k)
      have hsum : ∑ r : S, ((blockQk Q₀ Q₁ k r q * blockSkinRatio k ^ (-r.1.1) : ℝ) : ℂ) *
          ((blockSkinRatio k ^ r.1.1 * blockQk Q₀ Q₁ k r q' : ℝ) : ℂ) =
          (((blockQk Q₀ Q₁ k)ᵀ * blockQk Q₀ Q₁ k) q q' : ℂ) := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Complex.ofReal_mul]; congr 1
        rw [Matrix.transpose_apply, mul_assoc, ← mul_assoc (blockSkinRatio k ^ (-r.1.1)),
          ← zpow_add₀ hr_ne, neg_add_cancel, zpow_zero, one_mul]
      simp only [↓reduceIte]; rw [hsum, hQk_orth k]
      by_cases hqq : q = q' <;> simp [Matrix.one_apply, hqq]
    · simp only [Prod.mk.injEq, hkl, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        by_cases h1 : k = c; · subst h1; simp [hkl]
        · simp [h1]
  have hUVU : blockUinv Q₀ Q₁ * blockVdiag S * blockU Q₀ Q₁ = Matrix.diagonal (blockMu e₀ e₁) := by
    ext ⟨q, k⟩ ⟨q', l⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockUinv, blockU, blockVdiag,
      Matrix.of_apply]
    by_cases hkl : k = l
    · subst hkl; rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
        (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc])]
      simp only [↓reduceIte]
      have h1 : ∀ r' : S, ∑ x : S, ∑ c : Fin 4,
          (if k = c then ((blockQk Q₀ Q₁ k x q * blockSkinRatio k ^ (-x.1.1) : ℝ) : ℂ) else 0) *
            (if c = k then vConjMat S (x, c) (r', c) else 0) =
          ∑ x : S, ((blockQk Q₀ Q₁ k x q * blockSkinRatio k ^ (-x.1.1) : ℝ) : ℂ) *
            vConjMat S (x, k) (r', k) :=
        fun r' ↦ Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun c _ hc ↦ by simp [hc])]; simp
      have hstep : ∑ r' : S, (∑ x : S, ∑ c : Fin 4,
            (if k = c then ((blockQk Q₀ Q₁ k x q * blockSkinRatio k ^ (-x.1.1) : ℝ) : ℂ) else 0) *
              (if c = k then vConjMat S (x, c) (r', c) else 0)) *
            ((blockSkinRatio k ^ r'.1.1 * blockQk Q₀ Q₁ k r' q' : ℝ) : ℂ) =
          blockScaleC k * (((blockQk Q₀ Q₁ k)ᵀ * siteAdjMat S (blockA k) (blockB k) *
            blockQk Q₀ Q₁ k) q q' : ℂ) := by
        simp_rw [h1, Finset.sum_mul]; rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [Matrix.mul_apply]; push_cast; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hsc := diagBlock_skin_conj S k x r'
        simp only [Matrix.transpose_apply]; push_cast at hsc ⊢
        calc (blockQk Q₀ Q₁ k x q : ℂ) * (blockSkinRatio k : ℂ) ^ (-x.1.1) *
              vConjMat S (x, k) (r', k) *
              ((blockSkinRatio k : ℂ) ^ r'.1.1 * (blockQk Q₀ Q₁ k r' q' : ℂ))
            = (blockQk Q₀ Q₁ k x q : ℂ) * ((blockSkinRatio k : ℂ) ^ (-x.1.1) *
                vConjMat S (x, k) (r', k) * (blockSkinRatio k : ℂ) ^ r'.1.1) *
                (blockQk Q₀ Q₁ k r' q' : ℂ) := by ring
          _ = _ := by rw [hsc]; ring
      rw [hstep, hQk_diag k, Matrix.diagonal_apply]
      by_cases hqq : q = q' <;> simp [blockMu, hqq]
    · rw [Finset.sum_eq_zero]; · simp [hkl]
      · intro r' _; exact Finset.sum_eq_zero fun c _ ↦ by
          by_cases hcl : c = l
          · subst hcl; have hz : ∑ x : S, ∑ d : Fin 4,
                (if k = d then ((blockQk Q₀ Q₁ k x q * blockSkinRatio k ^ (-x.1.1) : ℝ) : ℂ)
                  else 0) * (if d = c then vConjMat S (x, d) (r', d) else 0) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun d _ ↦ by
                by_cases hkd : k = d; · subst hkd; simp [hkl]
                · simp [hkd]
            rw [hz, zero_mul]
          · simp [hcl]
  have hd_ne : ∀ k l : Fin 4, k ≠ l → dOnsite k - dOnsite l ≠ 0 := fun k l hkl h0 ↦ by
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    obtain ⟨hω₂, hlt, _⟩ := ω₁_ω₂_bounds
    rw [dOnsite_im k, dOnsite_im l] at him
    fin_cases k <;> fin_cases l <;> simp at him hkl <;> linarith
  have hDK : blockD S * blockK S - blockK S * blockD S = vConjMat S - blockVdiag S := by
    ext ⟨r, k⟩ ⟨r', l⟩
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockD, blockK,
      blockVdiag, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)
        (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]),
      Finset.sum_eq_single_of_mem r' (Finset.mem_univ _)
        (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]),
      Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun _ _ h ↦ by simp [Ne.symm h]),
      Finset.sum_eq_single_of_mem l (Finset.mem_univ _) (fun _ _ h ↦ by simp [h])]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp only [hkl, ↓reduceIte]; have := hd_ne k l hkl; field_simp; ring
  have hUDU : blockUinv Q₀ Q₁ * blockD S * blockU Q₀ Q₁ = blockD S := by
    have hDU : blockD S * blockU Q₀ Q₁ = blockU Q₀ Q₁ * blockD S := by
      ext ⟨r, k⟩ ⟨q, l⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockD, blockU, Matrix.diagonal_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)
          (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]),
        Finset.sum_eq_single_of_mem q (Finset.mem_univ _)
          (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]),
        Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun _ _ h ↦ by simp [Ne.symm h]),
        Finset.sum_eq_single_of_mem l (Finset.mem_univ _) (fun _ _ h ↦ by simp [h])]
      by_cases hkl : k = l <;> simp [hkl, mul_comm]
    rw [Matrix.mul_assoc, hDU, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  exact ⟨hUU, hUVU, hDK, hUDU⟩

private lemma block_phi0_eq (S : Finset (ℤ × ℤ)) (Q₀ Q₁ : Matrix S S ℝ) (q_star : S) :
    (fun (r, a) ↦ ((r0Skin ^ r.1.1 * Q₀ r q_star : ℝ) : ℂ) * pMat a 0) =
      (liftP S pMat * blockU Q₀ Q₁) *ᵥ Pi.single (q_star, (0 : Fin 4)) 1 := by
  ext ⟨r, a⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, liftP_apply,
    blockU, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem q_star (Finset.mem_univ _)
      (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]),
    Finset.sum_eq_single_of_mem (0 : Fin 4) (Finset.mem_univ _) (fun _ _ h ↦ by simp [h])]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)
    (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])]
  simp [blockQk, mul_comm]

private noncomputable def rowBound {α : Type*} [Fintype α] [Nonempty α] (A : Matrix α α ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ ∑ q, ‖A p q‖

private lemma rowBound_le {α : Type*} [Fintype α] [Nonempty α] (A : Matrix α α ℂ) (p : α) :
    ∑ q, ‖A p q‖ ≤ rowBound A :=
  Finset.le_sup' (fun x ↦ ∑ q, ‖A x q‖) (Finset.mem_univ p)

private lemma rowBound_nonneg {α : Type*} [Fintype α] [Nonempty α] (A : Matrix α α ℂ) :
    0 ≤ rowBound A := by
  obtain ⟨p⟩ := ‹Nonempty α›
  exact (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (rowBound_le A p)

private lemma exists_diag_sep_bounds (S : Finset (ℤ × ℤ)) (e₀ e₁ : S → ℝ)
    (he₀_inj : Function.Injective e₀) (he₁_inj : Function.Injective e₁)
    (q_star : S) (hq_min : ∀ r : S, r ≠ q_star → e₀ q_star < e₀ r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ (k : Fin 4) (r r' : S), r ≠ r' →
        δ ≤ ‖blockMu e₀ e₁ (r, k) - blockMu e₀ e₁ (r', k)‖) ∧
      (∀ r : S, r ≠ q_star →
        δ ≤ (blockMu e₀ e₁ (q_star, 0)).im - (blockMu e₀ e₁ (r, 0)).im) := by
  let μ := blockMu e₀ e₁
  have hμ_inj : ∀ k : Fin 4, Function.Injective fun r : S ↦ μ (r, k) := fun k r r' h ↦ by
    have hsc : blockScaleC k ≠ 0 := by
      fin_cases k
      · change blockScaleC 0 ≠ 0; simp [Complex.I_ne_zero, ne_of_gt s0Scale_pos]
      · change blockScaleC 1 ≠ 0; simp [Complex.I_ne_zero, ne_of_gt s1Scale_pos]
      · change blockScaleC 2 ≠ 0; simp [Complex.I_ne_zero, ne_of_gt s1Scale_pos]
      · change blockScaleC 3 ≠ 0; simp [Complex.I_ne_zero, ne_of_gt s0Scale_pos]
    have he := Complex.ofReal_injective (mul_left_cancel₀ hsc h)
    fin_cases k <;> first | exact he₀_inj he | exact he₁_inj he
  let S_in := Finset.univ.filter fun p : (S × S) × Fin 4 ↦ p.1.1 ≠ p.1.2
  let S_top := Finset.univ.filter fun r : S ↦ r ≠ q_star
  have h1 : ∃ d1 : ℝ, 0 < d1 ∧ ∀ p ∈ S_in, d1 ≤ ‖μ (p.1.1, p.2) - μ (p.1.2, p.2)‖ :=
    if hne : S_in.Nonempty then ⟨S_in.inf' hne fun p ↦ ‖μ (p.1.1, p.2) - μ (p.1.2, p.2)‖,
      (Finset.lt_inf'_iff _).mpr fun p hp ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        (Finset.mem_filter.mp hp).2 (hμ_inj p.2 h)), fun _ hp ↦ Finset.inf'_le _ hp⟩
    else ⟨1, zero_lt_one, fun p hp ↦ absurd ⟨p, hp⟩ hne⟩
  have h2 : ∃ d2 : ℝ, 0 < d2 ∧ ∀ r ∈ S_top, d2 ≤ (μ (q_star, 0)).im - (μ (r, 0)).im :=
    if hne : S_top.Nonempty then ⟨S_top.inf' hne fun r ↦ (μ (q_star, 0)).im - (μ (r, 0)).im,
      (Finset.lt_inf'_iff _).mpr fun r hr ↦ by
        have := hq_min r (Finset.mem_filter.mp hr).2; have := s0Scale_pos
        simp only [μ, blockMu, blockScaleC_zero, blockEk, Complex.mul_im, Complex.neg_re,
          Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith,
      fun _ hr ↦ Finset.inf'_le _ hr⟩
    else ⟨1, zero_lt_one, fun r hr ↦ absurd ⟨r, hr⟩ hne⟩
  obtain ⟨d1, hd1, h1⟩ := h1; obtain ⟨d2, hd2, h2⟩ := h2
  exact ⟨min 1 (min d1 d2), by positivity, min_le_left _ _,
    fun k r r' h ↦ (min_le_right _ _).trans ((min_le_left _ _).trans
      (h1 ((r, r'), k) (by simp [S_in, h]))),
    fun r h ↦ (min_le_right _ _).trans ((min_le_right _ _).trans (h2 r (by simp [S_top, h])))⟩

private lemma block_y0_star_ne_zero (S : Finset (ℤ × ℤ)) (r₀ q_star : S)
    (Q₀ Q₁ : Matrix S S ℝ) (hbulk_nz : Q₀ r₀ q_star ≠ 0) :
    (blockUinv Q₀ Q₁ *ᵥ (liftP S pInvMat *ᵥ (fun (r, a) ↦ if r = r₀ then pMat a 0 else 0)))
      (q_star, 0) ≠ 0 := by
  let ψ₀_4 : S × Fin 4 → ℂ := fun (r, a) ↦ if r = r₀ then pMat a 0 else 0
  have hPψ : liftP S pInvMat *ᵥ ψ₀_4 = Pi.single (r₀, 0) 1 := by
    ext ⟨r, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftP_apply, ψ₀_4]
    rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ _)
      (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])]
    by_cases hrr : r = r₀
    · subst hrr; simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congrFun (congrFun pInvMat_mul_pMat k) 0
    · simp [hrr]
  rw [show (blockUinv Q₀ Q₁ *ᵥ (liftP S pInvMat *ᵥ ψ₀_4)) (q_star, 0) =
      blockUinv Q₀ Q₁ (q_star, 0) (r₀, 0) by
    rw [hPψ]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  dsimp only [blockUinv, Matrix.of_apply, blockQk]; simp only [↓reduceIte, blockSkinRatio_zero]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hbulk_nz (ne_of_gt (zpow_pos r0Skin_pos _)))

private lemma block_num0_pos (S E : Finset (ℤ × ℤ)) (r₀ q_star : S) (Q₀ : Matrix S S ℝ)
    (hbulk_nz : Q₀ r₀ q_star ≠ 0)
    (hrho_pos : 0 < edgeOccupationRatioOn S E (fun r : S ↦ r0Skin ^ r.1.1 * Q₀ r q_star)) :
    0 < (∑ r : S with r.1 ∈ E, ∑ a : Fin 4,
          ‖((r0Skin ^ r.1.1 * Q₀ r q_star : ℝ) : ℂ) * pMat a 0‖ ^ 2) -
        ((E.card : ℝ) / (S \ E).card) * ∑ r : S with r.1 ∈ S \ E, ∑ a : Fin 4,
          ‖((r0Skin ^ r.1.1 * Q₀ r q_star : ℝ) : ℂ) * pMat a 0‖ ^ 2 := by
  let φ₀ : S × Fin 4 → ℂ := fun (r, a) ↦ ((r0Skin ^ r.1.1 * Q₀ r q_star : ℝ) : ℂ) * pMat a 0
  let wE_rat : ℝ := (E.card : ℝ) / (S \ E).card
  have hc0 : 0 < ∑ a : Fin 4, ‖pMat a 0‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨0, Finset.mem_univ 0, by simp only [pMat_zero_zero]; norm_num⟩
  have hsite : ∀ r : S, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2 =
      (∑ a : Fin 4, ‖pMat a 0‖ ^ 2) * ‖r0Skin ^ r.1.1 * Q₀ r q_star‖ ^ 2 := fun r ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [φ₀, norm_mul, Complex.norm_real, mul_pow]; ring
  rw [show (∑ r : S with r.1 ∈ E, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2) -
        wE_rat * ∑ r : S with r.1 ∈ S \ E, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2 =
      (∑ a : Fin 4, ‖pMat a 0‖ ^ 2) *
        ((∑ r : S with r.1 ∈ E, ‖r0Skin ^ r.1.1 * Q₀ r q_star‖ ^ 2) -
        wE_rat * ∑ r : S with r.1 ∈ S \ E, ‖r0Skin ^ r.1.1 * Q₀ r q_star‖ ^ 2) by
    simp only [hsite, ← Finset.mul_sum]; ring]
  rw [edgeOccupationRatioOn_def] at hrho_pos
  have hden : 0 < ∑ r : S, ‖r0Skin ^ r.1.1 * Q₀ r q_star‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ _,
      sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (ne_of_gt (zpow_pos r0Skin_pos _)) hbulk_nz))⟩
  exact mul_pos hc0 ((div_pos_iff_of_pos_right hden).mp hrho_pos)

private lemma block_eig_sep (S : Finset (ℤ × ℤ)) (μ : S × Fin 4 → ℂ) {M δ μMax : ℝ}
    (hM_pos : 0 < M) (hδ_le1 : δ ≤ 1)
    (hδ_in : ∀ (k : Fin 4) (r r' : S), r ≠ r' → δ ≤ ‖μ (r, k) - μ (r', k)‖)
    (hμMax : ∀ p, ‖μ p‖ ≤ μMax) (hM_blk' : 2 * μMax + 1 < M * min (ω₁ - ω₂) (2 * ω₂)) :
    ∀ p q : S × Fin 4, p ≠ q →
      δ ≤ ‖((M : ℂ) * dOnsite q.2 + μ q) - ((M : ℂ) * dOnsite p.2 + μ p)‖ := by
  rintro ⟨r, k⟩ ⟨r', l⟩ hpq
  obtain ⟨hω₂, hlt, _⟩ := ω₁_ω₂_bounds
  by_cases hkl : k = l
  · subst hkl
    rw [show ((M : ℂ) * dOnsite k + μ (r', k)) - ((M : ℂ) * dOnsite k + μ (r, k)) =
      μ (r', k) - μ (r, k) by ring]
    exact hδ_in k r' r fun h ↦ hpq (by rw [h])
  · have him : min (ω₁ - ω₂) (2 * ω₂) ≤ |(dOnsite l - dOnsite k).im| := by
      rw [Complex.sub_im]
      rcases dOnsite_im_cases k with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;>
        rcases dOnsite_im_cases l with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
      all_goals try exact absurd rfl hkl
      all_goals rw [hk, hl]
      all_goals first |
        (rw [abs_of_nonneg (by linarith)]
         linarith [min_le_left (ω₁ - ω₂) (2 * ω₂), min_le_right (ω₁ - ω₂) (2 * ω₂)]) |
        (rw [abs_of_neg (by linarith)]
         linarith [min_le_left (ω₁ - ω₂) (2 * ω₂), min_le_right (ω₁ - ω₂) (2 * ω₂)])
    have hMd : M * min (ω₁ - ω₂) (2 * ω₂) ≤ ‖(M : ℂ) * (dOnsite l - dOnsite k)‖ :=
      (mul_le_mul_of_nonneg_left (him.trans (Complex.abs_im_le_norm _)) (le_of_lt hM_pos)).trans
        (le_of_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]))
    have hμd : ‖μ (r', l) - μ (r, k)‖ ≤ 2 * μMax :=
      (norm_sub_le _ _).trans (by linarith [hμMax (r', l), hμMax (r, k)])
    rw [show ((M : ℂ) * dOnsite l + μ (r', l)) - ((M : ℂ) * dOnsite k + μ (r, k)) =
      (M : ℂ) * (dOnsite l - dOnsite k) + (μ (r', l) - μ (r, k)) by ring]
    have hrev := norm_sub_norm_le ((M : ℂ) * (dOnsite l - dOnsite k)) (-(μ (r', l) - μ (r, k)))
    rw [sub_neg_eq_add, norm_neg] at hrev; linarith

private lemma block_imag_gap (S : Finset (ℤ × ℤ)) (μ ev : S × Fin 4 → ℂ) (q_star : S)
    {M δ ε μMax : ℝ} (hM_pos : 0 < M) (hδ_le1 : δ ≤ 1)
    (hδ_top : ∀ r : S, r ≠ q_star → δ ≤ (μ (q_star, 0)).im - (μ (r, 0)).im)
    (hμMax : ∀ p, ‖μ p‖ ≤ μMax) (hM_blk' : 2 * μMax + 1 < M * min (ω₁ - ω₂) (2 * ω₂))
    (hev_err : ∀ i, ‖ev i - ((M : ℂ) * dOnsite i.2 + μ i)‖ ≤ 2 * ε) (hsmall : 4 * ε < δ) :
    ∀ j : S × Fin 4, j ≠ (q_star, 0) → (ev j + 1).im < (ev (q_star, 0) + 1).im := by
  rintro ⟨r, k⟩ hj_ne
  obtain ⟨hω₂, hlt, _⟩ := ω₁_ω₂_bounds
  let Λ : S × Fin 4 → ℂ := fun p ↦ (M : ℂ) * dOnsite p.2 + μ p
  have hΛ_im : δ ≤ (Λ (q_star, 0)).im - (Λ (r, k)).im := by
    by_cases hk0 : k = 0
    · subst hk0; simpa [Λ] using hδ_top r (fun h ↦ hj_ne (by rw [h]))
    · have hd_im : min (ω₁ - ω₂) (2 * ω₂) ≤ (dOnsite 0).im - (dOnsite k).im := by
        have hk0_val : (dOnsite 0).im = ω₁ := by simp
        rcases dOnsite_im_cases k with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
        · exact absurd rfl hk0
        · rw [hk0_val, hk]; linarith [min_le_left (ω₁ - ω₂) (2 * ω₂)]
        · rw [hk0_val, hk]; linarith [min_le_left (ω₁ - ω₂) (2 * ω₂)]
        · rw [hk0_val, hk]; linarith [min_le_right (ω₁ - ω₂) (2 * ω₂)]
      have hμ1 := abs_le.mp ((Complex.abs_im_le_norm _).trans (hμMax (q_star, 0)))
      have hμ2 := abs_le.mp ((Complex.abs_im_le_norm _).trans (hμMax (r, k)))
      simp only [Λ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      have := mul_le_mul_of_nonneg_left hd_im (le_of_lt hM_pos); linarith
  have he1 := abs_le.mp (by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (ev (q_star, 0) - Λ (q_star, 0))).trans
      (hev_err (q_star, 0)))
  have he2 := abs_le.mp (by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (ev (r, k) - Λ (r, k))).trans
      (hev_err (r, k)))
  simp only [Complex.add_im, Complex.one_im, add_zero]; linarith

/-- **General diagonal-block bulk-to-edge existence witness**: given a nonempty finite domain
$S \subset \mathbb{Z}^2$ with boundary subset $E$, an interior site $r_0 \notin E$, and
orthogonal diagonalizations $(Q_0, e_0)$ and $(Q_1, e_1)$ of the effective non-Bloch adjacency
matrices `siteAdjMat S 5 b0Eff` and `siteAdjMat S 6 b1Eff` such that $e_0, e_1$ are injective,
$e_0$ attains its strict global minimum at $q_*$, $Q_0(r_0, q_*) \ne 0$, and the weighted skin
mode on $S$ has positive edge occupation ratio on $E$, there exist $M > 0$, a pure-bulk initial
state $\psi_0$, and an eigenmode decomposition of the rescaled anti-parallel stacked-QSH
Hamiltonian satisfying the spectral-gap and asymptotic edge-dominance hypotheses. -/
theorem exists_bulk_to_edge_of_diag_blocks
    (S E : Finset (ℤ × ℤ)) [Nonempty S] (r₀ : S) (hr₀_bulk : r₀.1 ∉ E)
    (Q₀ Q₁ : Matrix S S ℝ) (e₀ e₁ : S → ℝ)
    (hQ₀_orth : Q₀ᵀ * Q₀ = 1) (hQ₁_orth : Q₁ᵀ * Q₁ = 1)
    (hQ₀_diag : Q₀ᵀ * siteAdjMat S 5 b0Eff * Q₀ = Matrix.diagonal e₀)
    (hQ₁_diag : Q₁ᵀ * siteAdjMat S 6 b1Eff * Q₁ = Matrix.diagonal e₁)
    (he₀_inj : Function.Injective e₀) (he₁_inj : Function.Injective e₁)
    (q_star : S) (hq_min : ∀ r : S, r ≠ q_star → e₀ q_star < e₀ r)
    (hbulk_nz : Q₀ r₀ q_star ≠ 0)
    (hrho_pos : 0 < edgeOccupationRatioOn S E (fun r : S ↦ r0Skin ^ r.1.1 * Q₀ r q_star)) :
    ∃ (M : ℝ) (B : Finset (S × Fin 4)) (ψ₀ ψ_star : S × Fin 8 → ℂ) (E_star c_star : ℂ)
      (ψ_sub : S × Fin 4 → S × Fin 8 → ℂ) (E_sub c_sub : S × Fin 4 → ℂ),
      0 < M ∧ ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j ∧
      ψ_star ≠ 0 ∧ c_star ≠ 0 ∧
      stackedQshRealSpaceOBC S (137 * M) (-(117 * M)) (117 * M) (-(137 * M))
          (205 * M) (-(205 * M)) (24 * M) 1 *ᵥ ψ_star = E_star • ψ_star ∧
      (∀ j ∈ B, stackedQshRealSpaceOBC S (137 * M) (-(117 * M)) (117 * M) (-(137 * M))
          (205 * M) (-(205 * M)) (24 * M) 1 *ᵥ ψ_sub j = E_sub j • ψ_sub j) ∧
      (∀ j ∈ B, (E_sub j).im < E_star.im) ∧
      (∀ r : S, r.1 ∈ E → ∀ a : Fin 8, ψ₀ (r, a) = 0) ∧
      0 < edgeOccupationRatioOn S E (toSiteState S ψ_star) := by
  obtain ⟨hUU, hUVU, hDK, hUDU⟩ :=
    block_schur_identities S Q₀ Q₁ e₀ e₁ hQ₀_orth hQ₁_orth hQ₀_diag hQ₁_diag
  let U := blockU Q₀ Q₁; let Uinv := blockUinv Q₀ Q₁; let V := vConjMat S
  let Vdiag := blockVdiag S; let K := blockK S; let D := blockD S; let μ := blockMu e₀ e₁
  let C_K := rowBound K; let C_U := rowBound U; let C_Uinv := rowBound Uinv
  let C_P := rowBound (liftP S pMat); let C_rem := rowBound (K * Vdiag - V * K)
  let C_E := 2 * C_Uinv * C_rem * C_U
  let μMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p ↦ ‖μ p‖
  have hμMax : ∀ p, ‖μ p‖ ≤ μMax := fun p ↦ Finset.le_sup' (fun x ↦ ‖μ x‖) (Finset.mem_univ p)
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_in, hδ_top⟩ :=
    exists_diag_sep_bounds S e₀ e₁ he₀_inj he₁_inj q_star hq_min
  let ψ₀_4 : S × Fin 4 → ℂ := fun (r, a) ↦ if r = r₀ then pMat a 0 else 0
  let y₀ : S × Fin 4 → ℂ := Uinv *ᵥ (liftP S pInvMat *ᵥ ψ₀_4)
  have hy₀_star : y₀ (q_star, 0) ≠ 0 := block_y0_star_ne_zero S r₀ q_star Q₀ Q₁ hbulk_nz
  let φ₀ : S × Fin 4 → ℂ := fun (r, a) ↦ ((r0Skin ^ r.1.1 * Q₀ r q_star : ℝ) : ℂ) * pMat a 0
  let wE_rat : ℝ := (E.card : ℝ) / (S \ E).card
  let num0 : ℝ := (∑ r : S with r.1 ∈ E, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2) -
    wE_rat * ∑ r : S with r.1 ∈ S \ E, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2
  have hnum0_pos : 0 < num0 := block_num0_pos S E r₀ q_star Q₀ hbulk_nz hrho_pos
  let N4 : ℝ := Fintype.card (S × Fin 4)
  have hN4_ge1 : (1 : ℝ) ≤ N4 := by
    dsimp only [N4]; exact_mod_cast Fintype.card_pos (α := S × Fin 4)
  let C_η : ℝ := C_P * C_U * (4 * C_E / δ) + 2 * C_P * C_K * C_U
  let C_y : ℝ := C_Uinv * 2 * C_K * ‖liftP S pInvMat *ᵥ ψ₀_4‖
  have hCK0 : 0 ≤ C_K := rowBound_nonneg K
  have hCE0 : 0 ≤ C_E := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rowBound_nonneg Uinv))
    (rowBound_nonneg (K * Vdiag - V * K))) (rowBound_nonneg U)
  have hCη0 : 0 ≤ C_η := add_nonneg
    (mul_nonneg (mul_nonneg (rowBound_nonneg (liftP S pMat)) (rowBound_nonneg U))
      (div_nonneg (mul_nonneg (by norm_num) hCE0) (le_of_lt hδ_pos)))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rowBound_nonneg (liftP S pMat))) hCK0)
      (rowBound_nonneg U))
  have hCy0 : 0 ≤ C_y :=
    mul_nonneg (mul_nonneg (mul_nonneg (rowBound_nonneg Uinv) (by norm_num)) hCK0) (norm_nonneg _)
  obtain ⟨M, hM1, hM_K, hM_blk, hM_E, hM_y, hM_rho⟩ := exists_gt_six 1 (2 * C_K)
    ((2 * μMax + 1) / min (ω₁ - ω₂) (2 * ω₂)) (32 * N4 * (C_E + 1) / δ)
    ((8 * N4 * (C_E + 1) / δ * (‖y₀‖ + C_y + 1) + C_y + 1) / (‖y₀ (q_star, 0)‖ / 2))
    (max C_η (4 * (S.card : ℝ) * (1 + wE_rat) * (2 * ‖φ₀‖ + 1) * (C_η + 1) / num0))
  have hM_pos : 0 < M := by linarith
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM_pos)
  let W_K : Matrix (S × Fin 4) (S × Fin 4) ℂ := (-(M : ℂ)⁻¹) • K
  have hWK_M : ∀ x, ∑ q, ‖W_K x q‖ ≤ C_K / M := fun x ↦ by
    have h1 : ∑ q, ‖W_K x q‖ = M⁻¹ * ∑ q, ‖K x q‖ := by
      simp only [W_K, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos), ← Finset.mul_sum]
    rw [h1, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (rowBound_le K x) (by positivity)
  obtain ⟨Tinv, _, hTinvT, hTinv_row⟩ := exists_inv_of_small_offDiag (θ := 1 / 2)
    (by norm_num) (by norm_num) fun p ↦ (hWK_M p).trans (by rw [div_le_iff₀ hM_pos]; linarith)
  let T : Matrix (S × Fin 4) (S × Fin 4) ℂ := 1 + W_K
  let Λ : S × Fin 4 → ℂ := fun p ↦ (M : ℂ) * dOnsite p.2 + μ p
  let E_mat : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
    (M : ℂ)⁻¹ • (Uinv * Tinv * (K * Vdiag - V * K) * U)
  have hB_eq : (Uinv * Tinv) * ((M : ℂ) • D + V) * (T * U) = Matrix.diagonal Λ + E_mat := by
    have hTeq : T = 1 - (M : ℂ)⁻¹ • K := by ext p q; simp [T, W_K, sub_eq_add_neg]
    have halg : ((M : ℂ) • D + V) * T - T * ((M : ℂ) • D + Vdiag) =
        (M : ℂ)⁻¹ • (K * Vdiag - V * K) := by
      simp only [hTeq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul]
      ext p q; have h1 := congrFun (congrFun hDK p) q
      have hMi : (M : ℂ) * (M : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hM_ne
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination -h1 + ((K * D) p q - (D * K) p q) * hMi
    have hSW : Tinv * ((M : ℂ) • D + V) * T =
        (M : ℂ) • D + Vdiag + (M : ℂ)⁻¹ • (Tinv * (K * Vdiag - V * K)) := by
      have hmul := congrArg (Tinv * ·) halg
      rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTinvT,
        Matrix.one_mul] at hmul
      exact eq_add_of_sub_eq' hmul
    rw [show (Uinv * Tinv) * ((M : ℂ) • D + V) * (T * U) =
        Uinv * (Tinv * ((M : ℂ) • D + V) * T) * U by simp only [Matrix.mul_assoc],
      hSW, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hUDU, hUVU]
    rw [show (M : ℂ) • D + Matrix.diagonal μ = Matrix.diagonal Λ by
      ext p q; by_cases h : p = q <;> simp [D, blockD, Λ, h]]
    simp only [E_mat, Matrix.mul_assoc]
  let ε : ℝ := C_E / M
  have hε0 : 0 ≤ ε := div_nonneg hCE0 (le_of_lt hM_pos)
  have hT2 : ∀ x, ∑ q, ‖Tinv x q‖ ≤ 2 := fun x ↦ by
    have := hTinv_row x; norm_num at this; exact this
  have hE_row : ∀ p, ∑ q, ‖E_mat p q‖ ≤ ε := fun p ↦ by
    have h1 : ∑ q, ‖E_mat p q‖ = M⁻¹ * ∑ q, ‖(Uinv * Tinv * (K * Vdiag - V * K) * U) p q‖ := by
      simp only [E_mat, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hM_pos), ← Finset.mul_sum]
    have hprod : ∑ q, ‖(Uinv * Tinv * (K * Vdiag - V * K) * U) p q‖ ≤ C_E := by
      have h12 : ∀ z, ∑ q, ‖(Uinv * Tinv) z q‖ ≤ C_Uinv * 2 :=
        fun z ↦ rowSum_mul_le (rowBound_le Uinv) hT2 (by norm_num) z
      have h123 : ∀ x, ∑ q, ‖(Uinv * Tinv * (K * Vdiag - V * K)) x q‖ ≤ C_Uinv * 2 * C_rem :=
        fun x ↦ rowSum_mul_le h12 (rowBound_le (K * Vdiag - V * K))
          (rowBound_nonneg (K * Vdiag - V * K)) x
      have := rowSum_mul_le h123 (rowBound_le U) (rowBound_nonneg U) p; dsimp [C_E]; linarith
    rw [h1, show ε = M⁻¹ * C_E by dsimp [ε]; ring]
    exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (le_of_lt hM_pos))
  obtain ⟨hω₂, hlt, _⟩ := ω₁_ω₂_bounds
  have hM_blk' : 2 * μMax + 1 < M * min (ω₁ - ω₂) (2 * ω₂) :=
    (div_lt_iff₀ (lt_min (sub_pos.mpr hlt) (by linarith))).mp hM_blk
  have hΛ_sep : ∀ p q : S × Fin 4, p ≠ q → δ ≤ ‖Λ q - Λ p‖ :=
    block_eig_sep S μ hM_pos hδ_le1 hδ_in hμMax hM_blk'
  have hsmall : 16 * N4 * ε < δ := by
    rw [show ε = C_E / M from rfl, mul_div_assoc', div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hδ_pos).mp hM_E; nlinarith
  obtain ⟨v, ev, hveig, hev_err, hv_err, hexp⟩ :=
    diag_add_pert_eigendecomp Λ E_mat hδ_pos hε0 hΛ_sep hE_row hsmall
  let Sfull := liftP S pMat * T * U; let SfullInv := Uinv * Tinv * liftP S pInvMat
  have hSinvS : SfullInv * Sfull = 1 := by
    rw [show SfullInv * Sfull = Uinv * (Tinv * ((liftP S pInvMat * liftP S pMat) * T)) * U by
      simp only [Sfull, SfullInv, Matrix.mul_assoc], liftP_mul, pInvMat_mul_pMat, liftP_one,
      Matrix.one_mul, hTinvT, Matrix.mul_one, hUU]
  have hSSinv : Sfull * SfullInv = 1 := mul_eq_one_comm.mp hSinvS
  let φ_vec := fun j ↦ Sfull *ᵥ v j; let ψ_vec := fun j ↦ embedSym (φ_vec j)
  let E_vec := fun j ↦ ev j + 1
  have hψ_eig : ∀ j, stackedQshRealSpaceOBC S (137 * M) (-(117 * M)) (117 * M) (-(137 * M))
      (205 * M) (-(205 * M)) (24 * M) 1 *ᵥ ψ_vec j = E_vec j • ψ_vec j := fun j ↦ by
    rw [stackedQshRealSpaceOBC_mulVec_embedSym]
    have hconj : SfullInv * hPlusMat S M * Sfull = Matrix.diagonal Λ + E_mat := by
      rw [show SfullInv * hPlusMat S M * Sfull = (Uinv * Tinv) * (liftP S pInvMat * hPlusMat S M *
        liftP S pMat) * (T * U) by simp only [Sfull, SfullInv, Matrix.mul_assoc],
        liftP_conj_hPlusMat]
      exact hB_eq
    have h5 : hPlusMat S M * Sfull = Sfull * (Matrix.diagonal Λ + E_mat) := by
      rw [← hconj]; simp only [← Matrix.mul_assoc, hSSinv, Matrix.one_mul]
    have h4p : (hPlusMat S M + 1) *ᵥ φ_vec j = E_vec j • φ_vec j := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec,
        show hPlusMat S M *ᵥ φ_vec j = (hPlusMat S M * Sfull) *ᵥ v j from
          Matrix.mulVec_mulVec (v j) (hPlusMat S M) Sfull,
        h5, ← Matrix.mulVec_mulVec, hveig j, Matrix.mulVec_smul, add_smul, one_smul]
    rw [h4p]; ext ⟨r, a⟩; simp [ψ_vec]
  let y := SfullInv *ᵥ ψ₀_4; obtain ⟨c, hc_sum, hc_err⟩ := hexp y
  let p_star : S × Fin 4 := (q_star, 0); let B : Finset (S × Fin 4) := Finset.univ.erase p_star
  have hdecomp : embedSym ψ₀_4 = c p_star • ψ_vec p_star + ∑ j ∈ B, c j • ψ_vec j := by
    have h4 : ψ₀_4 = ∑ j, c j • φ_vec j := by
      rw [show ψ₀_4 = (Sfull * SfullInv) *ᵥ ψ₀_4 by rw [hSSinv, Matrix.one_mulVec],
        ← Matrix.mulVec_mulVec, show SfullInv *ᵥ ψ₀_4 = y from rfl, hc_sum]
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul, φ_vec]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_star)] at h4
    ext ⟨r, a⟩; simpa [ψ_vec, B, Finset.sum_apply] using congrFun h4 (r, embedSymIdx a)
  have hstar_ne : ψ_vec p_star ≠ 0 := embedSym_ne_zero fun h0 ↦ by
    have hv0 : v p_star = 0 := by
      simpa [φ_vec, Matrix.mulVec_mulVec, hSinvS] using congrArg (SfullInv *ᵥ ·) h0
    have h1 := congrFun hv0 p_star; rw [(hv_err p_star).1] at h1; exact one_ne_zero h1
  have hc_star_ne : c p_star ≠ 0 := by
    have hTsub : Tinv - 1 = Tinv * (-W_K) := by
      have h1 : Tinv + Tinv * W_K = 1 := by simpa [Matrix.mul_add, Matrix.mul_one] using hTinvT
      rw [Matrix.mul_neg]; exact sub_eq_iff_eq_add.mpr (by rw [← h1]; abel)
    have hy_diff : ∀ p, ‖y p - y₀ p‖ ≤ C_y / M := fun p ↦ by
      have heq : y - y₀ = (Uinv * (Tinv * (-W_K))) *ᵥ (liftP S pInvMat *ᵥ ψ₀_4) := by
        dsimp only [y, y₀, SfullInv]
        rw [← Matrix.mulVec_mulVec ψ₀_4 (Uinv * Tinv), ← Matrix.sub_mulVec,
          show Uinv * Tinv - Uinv = Uinv * (Tinv - 1) by rw [Matrix.mul_sub, Matrix.mul_one], hTsub]
      rw [show y p - y₀ p = (y - y₀) p from rfl, heq]
      have hCKM : 0 ≤ C_K / M := div_nonneg hCK0 (le_of_lt hM_pos)
      exact (norm_mulVec_le (fun x ↦ rowSum_mul_le (rowBound_le Uinv)
        (fun z ↦ rowSum_mul_le hT2 (fun u ↦ by simpa using hWK_M u) hCKM z)
        (mul_nonneg (by norm_num) hCKM) x)
        (fun q ↦ norm_le_pi_norm _ q) (norm_nonneg _) p).trans (le_of_eq (by dsimp [C_y]; ring))
    have hy_norm : ‖y‖ ≤ ‖y₀‖ + C_y + 1 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ by
        have : C_y / M ≤ C_y :=
          (div_le_div_of_nonneg_left hCy0 zero_lt_one (le_of_lt hM1)).trans (by simp)
        rw [show y p = y₀ p + (y p - y₀ p) by ring]
        exact (norm_add_le _ _).trans (by linarith [norm_le_pi_norm y₀ p, hy_diff p])
    have hθ_half : 4 * N4 * ε / δ ≤ 1 / 2 := by rw [div_le_div_iff₀ hδ_pos (by norm_num)]; linarith
    have h2 : (4 * N4 * ε / δ) / (1 - 4 * N4 * ε / δ) ≤ 8 * N4 * ε / δ := by
      have hpos : 0 ≤ 4 * N4 * ε / δ := by positivity
      have h8 : 8 * N4 * ε / δ = 2 * (4 * N4 * ε / δ) := by ring
      rw [h8, div_le_iff₀ (by linarith [hθ_half])]; nlinarith [hθ_half, hpos]
    have h3 : ‖c p_star - y p_star‖ ≤ (8 * N4 * (C_E + 1) / δ * (‖y₀‖ + C_y + 1)) / M := by
      have hstep1 : ‖c p_star - y p_star‖ ≤ (8 * N4 * ε / δ) * ‖y‖ :=
        (hc_err p_star).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have hstep2 : 8 * N4 * ε / δ ≤ 8 * N4 * (C_E + 1) / δ / M := by
        rw [show ε = C_E / M from rfl]
        have h0 : 0 ≤ 8 * N4 / δ / M := by positivity
        linarith [show 8 * N4 * (C_E + 1) / δ / M - 8 * N4 * (C_E / M) / δ = 8 * N4 / δ / M by ring]
      have hstep3 : 0 ≤ 8 * N4 * (C_E + 1) / δ / M := by positivity
      exact hstep1.trans ((mul_le_mul hstep2 hy_norm (norm_nonneg _) hstep3).trans
        (le_of_eq (by ring)))
    have hy_pos : 0 < ‖y₀ p_star‖ := norm_pos_iff.mpr hy₀_star
    have h4 : (8 * N4 * (C_E + 1) / δ * (‖y₀‖ + C_y + 1) + C_y + 1) / M < ‖y₀ p_star‖ / 2 :=
      (div_lt_iff₀ hM_pos).mpr (by have := (div_lt_iff₀ (half_pos hy_pos)).mp hM_y; linarith)
    intro hc0
    have h6 := norm_add_le (c p_star - y p_star) (y p_star - y₀ p_star)
    rw [show (c p_star - y p_star) + (y p_star - y₀ p_star) = -y₀ p_star by rw [hc0]; ring,
      norm_neg] at h6
    have h7 : (8 * N4 * (C_E + 1) / δ * (‖y₀‖ + C_y + 1)) / M + C_y / M <
        (8 * N4 * (C_E + 1) / δ * (‖y₀‖ + C_y + 1) + C_y + 1) / M := by
      rw [← add_div]; exact div_lt_div_of_pos_right (by linarith) hM_pos
    linarith [hy_diff p_star]
  have hgap : ∀ j ∈ B, (E_vec j).im < (E_vec p_star).im := fun j hj ↦
    block_imag_gap S μ ev q_star hM_pos hδ_le1 hδ_top hμMax hM_blk' hev_err (by nlinarith) j
      (Finset.ne_of_mem_erase hj)
  have hφ_diff : ∀ p, ‖φ_vec p_star p - φ₀ p‖ ≤ C_η / M := fun p ↦ by
    have hφ₀_eq : φ₀ = (liftP S pMat * U) *ᵥ Pi.single p_star 1 := block_phi0_eq S Q₀ Q₁ q_star
    have hsplit : φ_vec p_star - φ₀ = (liftP S pMat * U) *ᵥ (v p_star - Pi.single p_star 1) +
        (liftP S pMat * W_K * U) *ᵥ v p_star := by
      dsimp only [φ_vec, Sfull, T]; rw [hφ₀_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.add_mulVec, Matrix.mulVec_sub]; abel
    have hv2 : ∀ q, ‖v p_star q‖ ≤ 2 := fun q ↦ by
      have hr1 : 4 * ε / δ ≤ 1 := by rw [div_le_one hδ_pos]; nlinarith
      have hp1 : ‖(Pi.single p_star (1 : ℂ) : S × Fin 4 → ℂ) q‖ ≤ 1 := by
        by_cases hq : q = p_star <;> simp [hq]
      rw [show v p_star q = (Pi.single p_star (1 : ℂ) : S × Fin 4 → ℂ) q +
          (v p_star q - (Pi.single p_star (1 : ℂ) : S × Fin 4 → ℂ) q) by ring]
      exact (norm_add_le _ _).trans (by linarith [(hv_err p_star).2 q])
    rw [show φ_vec p_star p - φ₀ p = (φ_vec p_star - φ₀) p from rfl, hsplit, Pi.add_apply]
    have hCKM : 0 ≤ C_K / M := div_nonneg hCK0 (le_of_lt hM_pos)
    have hPU : ∀ x, ∑ q, ‖(liftP S pMat * U) x q‖ ≤ C_P * C_U :=
      fun x ↦ rowSum_mul_le (rowBound_le (liftP S pMat)) (rowBound_le U) (rowBound_nonneg U) x
    have hPW : ∀ z, ∑ q, ‖(liftP S pMat * W_K) z q‖ ≤ C_P * (C_K / M) :=
      fun z ↦ rowSum_mul_le (rowBound_le (liftP S pMat)) hWK_M hCKM z
    have hPWU : ∀ x, ∑ q, ‖(liftP S pMat * W_K * U) x q‖ ≤ C_P * (C_K / M) * C_U :=
      fun x ↦ rowSum_mul_le hPW (rowBound_le U) (rowBound_nonneg U) x
    exact ((norm_add_le _ _).trans (add_le_add
      (norm_mulVec_le hPU (hv_err p_star).2 (by positivity) p)
      (norm_mulVec_le hPWU hv2 (by norm_num) p))).trans (le_of_eq (by dsimp [C_η, ε]; ring))
  have hρ_star : 0 < edgeOccupationRatioOn S E (toSiteState S (ψ_vec p_star)) := by
    have hsm : 4 * (S.card : ℝ) * (1 + wE_rat) * (2 * ‖φ₀‖ + 1) * (C_η / M) < num0 := by
      have h2 := (div_lt_iff₀ hnum0_pos).mp (lt_of_le_of_lt (le_max_right _ _) hM_rho)
      rw [mul_div_assoc', div_lt_iff₀ hM_pos]
      have hfac0 : 0 ≤ 4 * (S.card : ℝ) * (1 + wE_rat) * (2 * ‖φ₀‖ + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
          (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) zero_le_one)
      nlinarith
    exact edgeOccupationRatioOn_embedSym_pos_of_close S E (φ_vec p_star) φ₀ hstar_ne
      (div_nonneg hCη0 (le_of_lt hM_pos))
      ((div_le_one hM_pos).mpr (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM_rho))) hφ_diff hsm
  exact ⟨M, B, embedSym ψ₀_4, ψ_vec p_star, E_vec p_star, c p_star, ψ_vec, E_vec, c,
    hM_pos, hdecomp, hstar_ne, hc_star_ne, hψ_eig p_star, fun j _ ↦ hψ_eig j, hgap,
    fun r hr a ↦ by have hne : r ≠ r₀ := fun h ↦ hr₀_bulk (h ▸ hr); simp [ψ₀_4, hne],
    hρ_star⟩

/-! ### Section 2: Rectangular OBC Witness (`rectLattice 3 3`) -/

private noncomputable def p3Vec (k : Fin 3) (x : ℤ) : ℝ :=
  match k with
  | 0 => if x = 1 then 1 / Real.sqrt 2 else 1 / 2
  | 1 => if x = 0 then 1 / Real.sqrt 2 else if x = 2 then -1 / Real.sqrt 2 else 0
  | 2 => if x = 1 then -1 / Real.sqrt 2 else 1 / 2

private noncomputable def p3Eig : Fin 3 → ℝ | 0 => Real.sqrt 2 | 1 => 0 | 2 => -Real.sqrt 2

private def rectToFin3 (r : rectLattice 3 3) : Fin 3 × Fin 3 :=
  (⟨r.1.1.toNat, by have := mem_rectLattice_iff.mp r.2; omega⟩,
   ⟨r.1.2.toNat, by have := mem_rectLattice_iff.mp r.2; omega⟩)

private noncomputable def qRect : Matrix (rectLattice 3 3) (rectLattice 3 3) ℝ :=
  Matrix.of fun r q ↦ p3Vec (rectToFin3 q).1 r.1.1 * p3Vec (rectToFin3 q).2 r.1.2

private noncomputable def eRect (a b : ℝ) (q : rectLattice 3 3) : ℝ :=
  a * p3Eig (rectToFin3 q).1 + b * p3Eig (rectToFin3 q).2

private lemma sum_rectLattice33 {M : Type*} [AddCommMonoid M] (f : rectLattice 3 3 → M) :
    ∑ r : rectLattice 3 3, f r =
      ∑ x : Fin 3, ∑ y : Fin 3, f ⟨(x.val, y.val), by simp [mem_rectLattice_iff]⟩ := by
  let e : Fin 3 × Fin 3 ≃ rectLattice 3 3 :=
    { toFun := fun (x, y) ↦ ⟨(x.val, y.val), by simp [mem_rectLattice_iff]⟩
      invFun := rectToFin3
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp [rectToFin3]
      right_inv := fun r ↦ by
        rcases r with ⟨⟨x, y⟩, hr⟩; have := mem_rectLattice_iff.mp hr
        ext <;> simp [rectToFin3] <;> omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]; rfl

private lemma p3Vec_orth (k l : Fin 3) :
    ∑ x : Fin 3, p3Vec k x.val * p3Vec l x.val = if k = l then 1 else 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2m : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq, h2]
  fin_cases k <;> fin_cases l <;> simp only [Fin.sum_univ_three, p3Vec, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte] <;>
    norm_num <;> field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] <;>
    nlinarith

private lemma p3Vec_adj (k : Fin 3) (x : Fin 3) :
    ∑ x' : Fin 3, (if (x'.val : ℤ) = x.val + 1 ∨ (x'.val : ℤ) = x.val - 1 then (1 : ℝ) else 0) *
        p3Vec k x'.val = p3Eig k * p3Vec k x.val := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases x <;> simp only [Fin.sum_univ_three, p3Vec, p3Eig, Fin.val_zero,
    Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    norm_num <;> field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] <;> linarith

private lemma rectToFin3_inj : Function.Injective rectToFin3 := fun q q' h ↦ by
  have h1 := mem_rectLattice_iff.mp q.2; have h2 := mem_rectLattice_iff.mp q'.2
  have hx : (rectToFin3 q).1.val = (rectToFin3 q').1.val := congrArg (fun p ↦ p.1.val) h
  have hy : (rectToFin3 q).2.val = (rectToFin3 q').2.val := congrArg (fun p ↦ p.2.val) h
  simp only [rectToFin3] at hx hy; ext <;> omega

private lemma qRect_orth : qRectᵀ * qRect = 1 := by
  ext q q'
  rw [Matrix.mul_apply, sum_rectLattice33]
  simp only [Matrix.transpose_apply, qRect, Matrix.of_apply]
  have hfac : ∑ x : Fin 3, ∑ y : Fin 3,
        (p3Vec (rectToFin3 q).1 x.val * p3Vec (rectToFin3 q).2 y.val) *
          (p3Vec (rectToFin3 q').1 x.val * p3Vec (rectToFin3 q').2 y.val) =
      (∑ x : Fin 3, p3Vec (rectToFin3 q).1 x.val * p3Vec (rectToFin3 q').1 x.val) *
        (∑ y : Fin 3, p3Vec (rectToFin3 q).2 y.val * p3Vec (rectToFin3 q').2 y.val) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfac, p3Vec_orth, p3Vec_orth, Matrix.one_apply]
  by_cases hqq : q = q'
  · subst hqq; simp
  · have hne : rectToFin3 q ≠ rectToFin3 q' := fun h ↦ hqq (rectToFin3_inj h)
    by_cases h1 : (rectToFin3 q).1 = (rectToFin3 q').1
    · have h2 : (rectToFin3 q).2 ≠ (rectToFin3 q').2 := fun h2 ↦ hne (Prod.ext h1 h2)
      simp [hqq, h1, h2]
    · simp [hqq, h1]

private lemma qRect_diag (a b : ℝ) :
    qRectᵀ * siteAdjMat (rectLattice 3 3) a b * qRect = Matrix.diagonal (eRect a b) := by
  have hAQ : siteAdjMat (rectLattice 3 3) a b * qRect = qRect * Matrix.diagonal (eRect a b) := by
    ext r q
    rw [Matrix.mul_apply, Matrix.mul_diagonal, sum_rectLattice33]
    rcases r with ⟨⟨rx, ry⟩, hr⟩
    have hrb := mem_rectLattice_iff.mp hr
    let x0 : Fin 3 := ⟨rx.toNat, by omega⟩; let y0 : Fin 3 := ⟨ry.toNat, by omega⟩
    have hx0 : (x0.val : ℤ) = rx := by dsimp [x0]; omega
    have hy0 : (y0.val : ℤ) = ry := by dsimp [y0]; omega
    simp only [siteAdjMat_apply, qRect, eRect, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have hX : ∑ x : Fin 3, ∑ y : Fin 3,
        (if ((x.val : ℤ), (y.val : ℤ)) = (rx + 1, ry) ∨ ((x.val : ℤ), (y.val : ℤ)) = (rx - 1, ry)
          then a else 0) * (p3Vec (rectToFin3 q).1 x.val * p3Vec (rectToFin3 q).2 y.val) =
        a * p3Eig (rectToFin3 q).1 * (p3Vec (rectToFin3 q).1 rx * p3Vec (rectToFin3 q).2 ry) := by
      have h1 : ∀ x : Fin 3, ∑ y : Fin 3,
          (if ((x.val : ℤ), (y.val : ℤ)) = (rx + 1, ry) ∨ ((x.val : ℤ), (y.val : ℤ)) = (rx - 1, ry)
            then a else 0) * (p3Vec (rectToFin3 q).1 x.val * p3Vec (rectToFin3 q).2 y.val) =
          a * p3Vec (rectToFin3 q).2 ry * ((if (x.val : ℤ) = x0.val + 1 ∨ (x.val : ℤ) = x0.val - 1
            then (1 : ℝ) else 0) * p3Vec (rectToFin3 q).1 x.val) := fun x ↦ by
        rw [Finset.sum_eq_single y0]
        · simp only [Prod.mk.injEq, hy0, and_true, hx0]; split_ifs <;> ring
        · intro y _ hy; have hne : (y.val : ℤ) ≠ ry := fun h ↦ hy (Fin.ext (by omega))
          simp [Prod.mk.injEq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.mul_sum, p3Vec_adj, hx0]; ring
    have hY : ∑ x : Fin 3, ∑ y : Fin 3,
        (if ((x.val : ℤ), (y.val : ℤ)) = (rx, ry + 1) ∨ ((x.val : ℤ), (y.val : ℤ)) = (rx, ry - 1)
          then b else 0) * (p3Vec (rectToFin3 q).1 x.val * p3Vec (rectToFin3 q).2 y.val) =
        b * p3Eig (rectToFin3 q).2 * (p3Vec (rectToFin3 q).1 rx * p3Vec (rectToFin3 q).2 ry) := by
      rw [Finset.sum_comm]
      have h1 : ∀ y : Fin 3, ∑ x : Fin 3,
          (if ((x.val : ℤ), (y.val : ℤ)) = (rx, ry + 1) ∨ ((x.val : ℤ), (y.val : ℤ)) = (rx, ry - 1)
            then b else 0) * (p3Vec (rectToFin3 q).1 x.val * p3Vec (rectToFin3 q).2 y.val) =
          b * p3Vec (rectToFin3 q).1 rx * ((if (y.val : ℤ) = y0.val + 1 ∨ (y.val : ℤ) = y0.val - 1
            then (1 : ℝ) else 0) * p3Vec (rectToFin3 q).2 y.val) := fun y ↦ by
        rw [Finset.sum_eq_single x0]
        · simp only [Prod.mk.injEq, hx0, true_and, hy0]; split_ifs <;> ring
        · intro x _ hx; have hne : (x.val : ℤ) ≠ rx := fun h ↦ hx (Fin.ext (by omega))
          simp [Prod.mk.injEq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.mul_sum, p3Vec_adj, hy0]; ring
    rw [hX, hY]; ring
  rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, qRect_orth, Matrix.one_mul]

private lemma eRect_inj {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb2a : b < 2 * a) :
    Function.Injective (eRect a b) := fun q q' h ↦ by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine rectToFin3_inj ?_
  rcases h1 : rectToFin3 q with ⟨x, y⟩; rcases h2' : rectToFin3 q' with ⟨x', y'⟩
  simp only [eRect, h1, h2'] at h
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [p3Eig] at h ⊢ <;> nlinarith

/-- **Non-vacuous joint-hypothesis witness for `rectLattice_bulk_to_edge_localization` on
`rectLattice 3 3` (Figs. 2, 4 & Eq. (2))**: there exist concrete parameters with anti-parallel
NHSE ($\gamma_1 = -\gamma_2 \ne 0$), nonzero masses ($m_1, m_2, m_3, m_4 \ne 0$), and nonzero
inter-layer couplings ($\mu \ne 0, \nu \ne 0$), together with a pure-bulk initial state $\psi_0$
and eigenmode decomposition satisfying every hypothesis of `rectLattice_bulk_to_edge_localization`,
yielding $\rho(0) = -8$ and $\rho(t) \to \rho[\psi_*] > 0$. -/
theorem exists_nonvacuous_rectLattice_bulk_to_edge :
    ∃ (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (B : Finset (rectLattice 3 3 × Fin 4))
      (ψ₀ ψ_star : rectLattice 3 3 × Fin 8 → ℂ) (E_star c_star : ℂ)
      (ψ_sub : rectLattice 3 3 × Fin 4 → rectLattice 3 3 × Fin 8 → ℂ)
      (E_sub c_sub : rectLattice 3 3 × Fin 4 → ℂ),
      γ₁ = -γ₂ ∧ γ₁ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 ∧ m₄ ≠ 0 ∧ μ ≠ 0 ∧ ν ≠ 0 ∧
      ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j ∧
      ψ_star ≠ 0 ∧ c_star ≠ 0 ∧
      stackedQshRealSpaceOBC (rectLattice 3 3) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ_star =
        E_star • ψ_star ∧
      (∀ j ∈ B, stackedQshRealSpaceOBC (rectLattice 3 3) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ_sub j =
        E_sub j • ψ_sub j) ∧
      (∀ j ∈ B, (E_sub j).im < E_star.im) ∧
      (∀ r : rectLattice 3 3, r.1 ∈ edgeSites (rectLattice 3 3) → ∀ a : Fin 8, ψ₀ (r, a) = 0) ∧
      0 < edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3) ψ_star) ∧
      edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3)
        (timeEvolution (stackedQshRealSpaceOBC (rectLattice 3 3) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) 0 ψ₀)) =
          -8 ∧
      edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3)
        (timeEvolution (stackedQshRealSpaceOBC (rectLattice 3 3) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) 0 ψ₀)) <
          0 ∧
      Filter.Tendsto
        (fun t : ℝ ↦ edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3)
          (timeEvolution (stackedQshRealSpaceOBC (rectLattice 3 3) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) t ψ₀)))
        Filter.atTop
        (nhds (edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3) ψ_star))) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        0 < edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3)
          (timeEvolution (stackedQshRealSpaceOBC (rectLattice 3 3) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            t ψ₀)) := by
  let r₀ : rectLattice 3 3 := ⟨(1, 1), by simp [mem_rectLattice_iff]⟩
  let q_star : rectLattice 3 3 := ⟨(2, 2), by simp [mem_rectLattice_iff]⟩
  have : Nonempty (rectLattice 3 3) := ⟨r₀⟩
  have hb0 : 5 < b0Eff ∧ b0Eff < 10 := by
    have := abs_le.mp (show |b0Eff - 8| ≤ 6 / 10000 by linarith [b0Eff_close])
    constructor <;> linarith
  have hb1 : 6 < b1Eff ∧ b1Eff < 12 := by
    have := abs_le.mp (show |b1Eff - 7| ≤ 16 / 10000 by linarith [b1Eff_close])
    constructor <;> linarith
  have hqs : rectToFin3 q_star = (2, 2) := by ext <;> simp [rectToFin3, q_star]
  have hr₀_bulk : r₀.1 ∉ edgeSites (rectLattice 3 3) := by
    rw [mem_edgeSites_iff]; simp [r₀, mem_rectLattice_iff]
  have hq_min : ∀ r : rectLattice 3 3, r ≠ q_star → eRect 5 b0Eff q_star < eRect 5 b0Eff r := by
    intro r hr; have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rcases hrf : rectToFin3 r with ⟨x, y⟩
    have hne : (x, y) ≠ (2, 2) := fun h ↦ hr (rectToFin3_inj (hrf.trans (h.trans hqs.symm)))
    simp only [eRect, hrf, hqs]
    fin_cases x <;> fin_cases y <;> simp [p3Eig] at hne ⊢ <;> nlinarith
  have hbulk_nz : qRect r₀ q_star ≠ 0 := by
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp [qRect, hqs, r₀, p3Vec, h2]
  have hrho_pos : 0 < edgeOccupationRatioOn (rectLattice 3 3) (edgeSites (rectLattice 3 3))
      (fun r : rectLattice 3 3 ↦ r0Skin ^ r.1.1 * qRect r q_star) := by
    rw [edgeOccupationRatioOn_def]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : ∀ r : rectLattice 3 3, ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 =
        r0Skin ^ (2 * r.1.1) * (p3Vec 2 r.1.1 ^ 2 * p3Vec 2 r.1.2 ^ 2) := fun r ↦ by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, ← zpow_natCast (r0Skin ^ r.1.1) 2, ← zpow_mul,
        Nat.cast_ofNat, mul_comm r.1.1 2]
      simp [qRect, hqs, mul_pow]
    have hcardE : (edgeSites (rectLattice 3 3)).card = 8 :=
      card_edgeSites_rectLattice (by norm_num) (by norm_num)
    have hcardB : (rectLattice 3 3 \ edgeSites (rectLattice 3 3)).card = 1 := by
      rw [← bulkSites_def]; exact card_bulkSites_rectLattice (by norm_num) (by norm_num)
    have hfiltB : (Finset.univ.filter fun r : rectLattice 3 3 ↦
        r.1 ∈ rectLattice 3 3 \ edgeSites (rectLattice 3 3)) = {r₀} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← bulkSites_def,
        mem_bulkSites_iff, mem_rectLattice_iff, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
      exact ⟨fun h ↦ by dsimp [r₀]; omega, fun ⟨h1, h2⟩ ↦ by
        dsimp [r₀] at h1 h2; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩
    have hsumB : ∑ r : rectLattice 3 3 with r.1 ∈ rectLattice 3 3 \ edgeSites (rectLattice 3 3),
        ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 = r0Skin ^ 2 / 4 := by
      rw [hfiltB, Finset.sum_singleton, hsq r₀]; simp [r₀, p3Vec, div_pow, h2]; ring
    have hsumAll : ∑ r : rectLattice 3 3, ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 =
        (1 + 2 * r0Skin ^ 2 + r0Skin ^ 4) / 4 := by
      simp_rw [hsq]; rw [sum_rectLattice33, Fin.sum_univ_three]; simp_rw [Fin.sum_univ_three]
      have hz0 : r0Skin ^ (2 * (0 : ℤ)) = 1 := by norm_num
      have hz1 : r0Skin ^ (2 * (1 : ℤ)) = r0Skin ^ 2 := by norm_num
      have hz2 : r0Skin ^ (2 * (2 : ℤ)) = r0Skin ^ 4 := by norm_num
      have hm2 : (-1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, h2]; norm_num
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, hz0, hz1, hz2, p3Vec]; norm_num; rw [hm2]; ring
    have hsumE : ∑ r : rectLattice 3 3 with r.1 ∈ edgeSites (rectLattice 3 3),
        ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 =
          (1 + 2 * r0Skin ^ 2 + r0Skin ^ 4) / 4 - r0Skin ^ 2 / 4 := by
      have hpart : ∑ r : rectLattice 3 3 with r.1 ∈ edgeSites (rectLattice 3 3),
          ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 +
          ∑ r : rectLattice 3 3 with r.1 ∈ rectLattice 3 3 \ edgeSites (rectLattice 3 3),
            ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 =
          ∑ r : rectLattice 3 3, ‖r0Skin ^ r.1.1 * qRect r q_star‖ ^ 2 := by
        have hfilt : (Finset.univ.filter fun r : rectLattice 3 3 ↦
              r.1 ∈ rectLattice 3 3 \ edgeSites (rectLattice 3 3)) =
            (Finset.univ.filter fun r : rectLattice 3 3 ↦
              r.1 ∉ edgeSites (rectLattice 3 3)) := by ext r; simp [Finset.mem_sdiff]
        rw [hfilt]
        exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (rectLattice 3 3))
          (fun r ↦ r.1 ∈ edgeSites (rectLattice 3 3)) _
      linarith
    rw [hcardE, hcardB, hsumE, hsumB, hsumAll, show r0Skin ^ 4 = (r0Skin ^ 2) ^ 2 by ring,
      r0Skin_sq]; norm_num
  obtain ⟨M, B, ψ₀, ψ_star, E_star, c_star, ψ_sub, E_sub, c_sub, hM_pos, hdecomp, hstar_ne,
    hc_star, heig_star, heig_sub, hgap, hψ₀_bulk, hρ_on⟩ :=
    exists_bulk_to_edge_of_diag_blocks (rectLattice 3 3) (edgeSites (rectLattice 3 3)) r₀ hr₀_bulk
      qRect qRect (eRect 5 b0Eff) (eRect 6 b1Eff) qRect_orth qRect_orth
      (qRect_diag 5 b0Eff) (qRect_diag 6 b1Eff)
      (eRect_inj (by norm_num) hb0.1 (by linarith))
      (eRect_inj (by norm_num) hb1.1 (by linarith)) q_star hq_min hbulk_nz hrho_pos
  have hρ_star : 0 < edgeOccupationRatio (rectLattice 3 3) (toSiteState (rectLattice 3 3) ψ_star) :=
    by rwa [← edgeOccupationRatioOn_edgeSites]
  obtain ⟨h0, hneg, htend, hev⟩ := rectLattice_bulk_to_edge_localization (by norm_num : 3 ≤ 3)
    (by norm_num : 3 ≤ 3) (137 * M) (-(117 * M)) (117 * M) (-(137 * M)) (205 * M) (-(205 * M))
    (24 * M) 1 B hdecomp hstar_ne hc_star heig_star heig_sub hgap hψ₀_bulk hρ_star
  norm_num at h0
  rw [← timeEvolution_zero (stackedQshRealSpaceOBC (rectLattice 3 3) (137 * M) (-(117 * M))
    (117 * M) (-(137 * M)) (205 * M) (-(205 * M)) (24 * M) 1) ψ₀] at h0
  exact ⟨137 * M, -(117 * M), 117 * M, -(137 * M), 205 * M, -(205 * M), 24 * M, 1, B, ψ₀,
    ψ_star, E_star, c_star, ψ_sub, E_sub, c_sub, by ring, by positivity, by positivity,
    by linarith, by positivity, by linarith, by positivity, one_ne_zero, hdecomp, hstar_ne, hc_star,
    heig_star, heig_sub, hgap, hψ₀_bulk, hρ_star, h0, hneg, htend, hev⟩

end RealSpaceWitnesses

end Papers.arxiv_2507_17295
