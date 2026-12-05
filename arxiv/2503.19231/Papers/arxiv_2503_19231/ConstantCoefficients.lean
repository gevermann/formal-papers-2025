module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions of inhomogeneous
   linear difference equations using Green's functions", arXiv:2503.19231v1,
   https://arxiv.org/abs/2503.19231v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19231.LinearDifferenceGreen

/-!
# Section 4: Constant-Coefficient Linear Difference Equations and Wolfram's Formula

This module formalizes Section 4 (`\label{sec:constcoeff}`, lines 358–492) of S. R. Mane,
"Solutions of inhomogeneous linear difference equations using Green's functions"
(`arXiv:2503.19231v1`), specializing the Green's function theory to Wolfram's constant-coefficient
linear difference equation of order `d ≥ 2` over a field `K`, proved under standard Lean axioms:
$$f(n) - \sum_{\ell = 1}^{d} a_{d - \ell}\, f(n - \ell) = r(n) \quad (n \in \mathbb{Z},\;
a_0 \ne 0).$$

## Main declarations

* `Papers.arxiv_2503_19231.evalOp_constCoeffs_eq`,
  `Papers.arxiv_2503_19231.constCoeffs_leading_trailing_ne_zero`,
  `Papers.arxiv_2503_19231.isInhomSol_constCoeffs_iff`,
  `Papers.arxiv_2503_19231.isHomSol_constCoeffs_iff`,
  `Papers.arxiv_2503_19231.complementarySol_constCoeffs_decomp`.
* `Papers.arxiv_2503_19231.canonBasis_last_at_neg_one`,
  `Papers.arxiv_2503_19231.prop_retardedGreen_proof_steps`,
  `Papers.arxiv_2503_19231.prop_retardedGreen_constCoeffs`,
  `Papers.arxiv_2503_19231.retardedParticular_eq_unshifted_sum`,
  `Papers.arxiv_2503_19231.retardedParticular_eq_wolfram_sum`,
  `Papers.arxiv_2503_19231.prop_advancedGreen_proof_steps`,
  `Papers.arxiv_2503_19231.prop_advancedGreen_constCoeffs`,
  `Papers.arxiv_2503_19231.advancedParticular_eq_unshifted_sum`,
  `Papers.arxiv_2503_19231.advancedParticular_eq_wolfram_sum`,
  `Papers.arxiv_2503_19231.wolframSol`,
  `Papers.arxiv_2503_19231.wolfram_full_solution_solves`,
  `Papers.arxiv_2503_19231.wolfram_full_solution_unique`.
* `Papers.arxiv_2503_19231.translation_invariance_constCoeffs`,
  `Papers.arxiv_2503_19231.retardedDet_canonBasis_zero_shift`,
  `Papers.arxiv_2503_19231.advancedDet_canonBasis_rev_zero`,
  `Papers.arxiv_2503_19231.wolfram_corollary_canonBasis_zero`,
  `Papers.arxiv_2503_19231.nonvacuity_constCoeffs_repeatedRoot`,
  `Papers.arxiv_2503_19231.erratum_prop_retardedGreen_unCutoff_ne_zero`,
  `Papers.arxiv_2503_19231.erratum_prop_advancedGreen_unCutoff_ne_zero`.

## Source correspondence

Section 4 (`\label{sec:constcoeff}`, lines 358–492) of `arXiv:2503.19231v1`:
* `\label{eq:W_rec}`, `\label{eq:W_rec_homog}` (L361–385):
  `Papers.arxiv_2503_19231.evalOp_constCoeffs_eq`,
  `Papers.arxiv_2503_19231.constCoeffs_leading_trailing_ne_zero`,
  `Papers.arxiv_2503_19231.isInhomSol_constCoeffs_iff`,
  `Papers.arxiv_2503_19231.isHomSol_constCoeffs_iff`,
  `Papers.arxiv_2503_19231.complementarySol_constCoeffs_decomp`.
* `\label{eq:Gret_const_coeff}` & `\label{eq:Gadv_const_coeff}` (L396–445):
  `Papers.arxiv_2503_19231.canonBasis_last_at_neg_one`,
  `Papers.arxiv_2503_19231.prop_retardedGreen_proof_steps`,
  `Papers.arxiv_2503_19231.prop_retardedGreen_constCoeffs`,
  `Papers.arxiv_2503_19231.retardedParticular_eq_unshifted_sum`,
  `Papers.arxiv_2503_19231.retardedParticular_eq_wolfram_sum`,
  `Papers.arxiv_2503_19231.prop_advancedGreen_proof_steps`,
  `Papers.arxiv_2503_19231.prop_advancedGreen_constCoeffs`,
  `Papers.arxiv_2503_19231.advancedParticular_eq_unshifted_sum`,
  `Papers.arxiv_2503_19231.advancedParticular_eq_wolfram_sum`.
* `\label{eq:W_my_sol}` (L388–394, L411–415, L440–445):
  `Papers.arxiv_2503_19231.wolframSol`,
  `Papers.arxiv_2503_19231.wolfram_full_solution_solves`,
  `Papers.arxiv_2503_19231.wolfram_full_solution_unique`.
* Determinant derivations (`\label{eq:Gret_sol_constcoeff}`,
  L446–491): `Papers.arxiv_2503_19231.translation_invariance_constCoeffs`,
  `Papers.arxiv_2503_19231.retardedDet_canonBasis_zero_shift`,
  `Papers.arxiv_2503_19231.advancedDet_canonBasis_rev_zero`,
  `Papers.arxiv_2503_19231.wolfram_corollary_canonBasis_zero`.

## Formalization Notes

* `\label{eq:Gret_const_coeff}` (L396–406) & `\label{eq:Gret_sol_constcoeff}` (L466):
  $G_r(n, m) = B_{d - 1}(d - 1 + n - m)$ omits the causal cutoff $0$ for $n < m$, and line 405
  writes $[m - d, m - 1]$ instead of $[m - d + 1, m - 1]$ (at $n = m - d$, the right-hand side is
  $B_{d - 1}(-1) = a_0^{-1} \ne 0$; see
  `Papers.arxiv_2503_19231.erratum_prop_retardedGreen_unCutoff_ne_zero`).
* `\label{eq:Gadv_const_coeff}` (L416–435) & `\label{eq:Gadv_sol_constcoeff}` (L489):
  $G_a(n, m) = -B_{d - 1}(n - m - 1)$ omits the anticausal cutoff $0$ for $m < n$, line 434 states
  vanishing for $0 \ge n > m$ rather than $[m + 1, m + d - 1]$, and line 427 writes $a_0(n)$ for
  $a_0$ (see `Papers.arxiv_2503_19231.erratum_prop_advancedGreen_unCutoff_ne_zero`).
-/

public section

namespace Papers.arxiv_2503_19231

open LinearDifference

private lemma ite_true_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hnp ↦ absurd hp hnp

private lemma ite_false_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp hnp

section FieldTheory

variable {K : Type*} [Field K]

/-- Pointwise identity matching `evalOp d (constCoeffs d a) f n` with Wolfram's constant-coefficient
difference operator $f(n) - \sum_{\ell = 1}^{d} a_{d - \ell} f(n - \ell)$. -/
theorem evalOp_constCoeffs_eq (d : ℕ) (a : Fin d → K) (f : ℤ → K) (n : ℤ) :
    evalOp d (constCoeffs d a) f n = f n - ∑ ℓ : Fin d,
      a ⟨d - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ * f (n - (ℓ.val + 1)) := by
  rw [evalOp_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero, constCoeffs_zero,
    one_mul, sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hrev : Fin.rev ℓ = ⟨d - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ := by
    ext; dsimp only; rw [Fin.val_rev]; have := ℓ.isLt; omega
  rw [constCoeffs_succ, hrev, show ((ℓ.succ : Fin (d + 1)) : ℤ) = (ℓ.val + 1 : ℤ) by simp, neg_mul]

/-- Coefficient identifications and boundary nonvanishing for `constCoeffs d a` when `2 ≤ d` and
`a_0 ≠ 0`: $c_0(n) = 1 \ne 0$, $c_{\ell + 1}(n) = -a_{d - 1 - \ell}$, and $c_d(n) = -a_0 \ne 0$. -/
theorem constCoeffs_leading_trailing_ne_zero {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) (n : ℤ) :
    constCoeffs d a 0 n = 1 ∧ constCoeffs d a 0 n ≠ 0 ∧
      (∀ ℓ : Fin d, constCoeffs d a ℓ.succ n = -a ⟨d - 1 - ℓ.val, by have := ℓ.isLt; omega⟩) ∧
      constCoeffs d a (Fin.last d) n = -a ⟨0, by omega⟩ ∧ constCoeffs d a (Fin.last d) n ≠ 0 := by
  refine ⟨constCoeffs_zero d a n, constCoeffs_zero_ne_zero d a n, fun ℓ ↦ ?_,
    constCoeffs_last (by omega) a n, constCoeffs_last_ne_zero (by omega) ha0 n⟩
  rw [constCoeffs_succ]; congr 2; ext; dsimp only; rw [Fin.val_rev]; have := ℓ.isLt; omega

/-- Equivalence between `IsInhomSol d (constCoeffs d a) r f` and Wolfram's inhomogeneous constant-
coefficient recurrence. -/
theorem isInhomSol_constCoeffs_iff (d : ℕ) (a : Fin d → K) (r f : ℤ → K) :
    IsInhomSol d (constCoeffs d a) r f ↔ ∀ n : ℤ, f n - ∑ ℓ : Fin d,
      a ⟨d - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ * f (n - (ℓ.val + 1)) = r n := by
  rw [isInhomSol_iff]; exact forall_congr' fun n ↦ by rw [evalOp_constCoeffs_eq]

/-- Equivalence between `IsHomSol d (constCoeffs d a) f` and Wolfram's homogeneous constant-
coefficient recurrence. -/
theorem isHomSol_constCoeffs_iff (d : ℕ) (a : Fin d → K) (f : ℤ → K) :
    IsHomSol d (constCoeffs d a) f ↔ ∀ n : ℤ, f n - ∑ ℓ : Fin d,
      a ⟨d - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ * f (n - (ℓ.val + 1)) = 0 := by
  rw [← isInhomSol_zero_iff]; exact isInhomSol_constCoeffs_iff d a 0 f

/-- Complementary-plus-particular decomposition for Wolfram's constant-coefficient equation:
`complementarySol d (constCoeffs d a) α` solves `\label{eq:W_rec_homog}` with
initial values `α`, and any solution `f` matching `α` on `0, ..., d - 1` decomposes uniquely as
`C + P` with `P` vanishing on `0, ..., d - 1`. -/
theorem complementarySol_constCoeffs_decomp {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {r f : ℤ → K} (hf : IsInhomSol d (constCoeffs d a) r f)
    (α : Fin d → K) (hinit : ∀ i : Fin d, f (i : ℤ) = α i) :
    IsHomSol d (constCoeffs d a) (complementarySol d (constCoeffs d a) α) ∧
      (∀ i : Fin d, complementarySol d (constCoeffs d a) α (i : ℤ) = α i) ∧
      ∃! P : ℤ → K, IsInhomSol d (constCoeffs d a) r P ∧ (∀ i : Fin d, P (i : ℤ) = 0) ∧
        ∀ n : ℤ, f n = complementarySol d (constCoeffs d a) α n + P n := by
  have hc0 := constCoeffs_zero_ne_zero d a
  have hcd := constCoeffs_last_ne_zero (by omega) ha0
  have hvan0 : ∀ i : Fin d, solveFrom d (constCoeffs d a) r 0 0 (i : ℤ) = 0 := fun i ↦ by
    have h0 := solveFrom_eq_init d (constCoeffs d a) r 0 0 i; rw [zero_add] at h0; exact h0
  refine ⟨isHomSol_complementarySol hc0 hcd α, complementarySol_apply_fin d (constCoeffs d a) α,
    ⟨solveFrom d (constCoeffs d a) r 0 0, ⟨isInhomSol_solveFrom hc0 hcd 0 0, hvan0,
      fun n ↦ congrFun (eq_complementarySol_add_particular hc0 hcd hf hinit) n⟩, fun P' hP' ↦ ?_⟩⟩
  exact eq_of_isInhomSol_eqOn hc0 hcd hP'.1 (isInhomSol_solveFrom hc0 hcd 0 0) 0
    fun i ↦ by rw [zero_add, hP'.2.1 i, hvan0 i]

/-- Evaluation of the last canonical basis solution at $n = -1$: $B_{d - 1}(-1) = a_0^{-1}$. -/
theorem canonBasis_last_at_neg_one {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) :
    canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (-1) = (a ⟨0, by omega⟩)⁻¹ := by
  let last : Fin d := ⟨d - 1, by omega⟩
  have hc0 := constCoeffs_zero_ne_zero d a
  have hcd := constCoeffs_last_ne_zero (by omega) ha0
  have h0 := isHomSol_canonBasis hc0 hcd last ((d : ℤ) - 1)
  rw [evalOp_constCoeffs_eq] at h0
  have hhead : canonBasis d (constCoeffs d a) last ((d : ℤ) - 1) = 1 := by
    rw [show (d : ℤ) - 1 = (last : ℤ) by simp [last]; omega, canonBasis_apply_fin, ite_true_eq rfl]
  have hsum : (∑ ℓ : Fin d, a ⟨d - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ *
      canonBasis d (constCoeffs d a) last ((d : ℤ) - 1 - (ℓ.val + 1))) =
      a ⟨0, by omega⟩ * canonBasis d (constCoeffs d a) last (-1) := by
    refine (Finset.sum_eq_single last (fun ℓ _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ last) h)).trans ?_
    · have hlt : ℓ.val + 1 < d := by
        have := ℓ.isLt; have hv : ℓ.val ≠ d - 1 := fun h ↦ hne (Fin.ext h); omega
      let j : Fin d := ⟨d - 2 - ℓ.val, by omega⟩
      have hjne : j ≠ last := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [j, last] at hv; omega
      rw [show (d : ℤ) - 1 - ((ℓ.val : ℤ) + 1) = (j : ℤ) by simp [j]; omega,
        canonBasis_apply_fin, ite_false_eq hjne, mul_zero]
    · have ha : (⟨d - 1 - last.val, by have := last.isLt; omega⟩ : Fin d) = ⟨0, by omega⟩ := by
        ext; simp [last]
      rw [ha, show (d : ℤ) - 1 - ((last.val : ℤ) + 1) = -1 by simp [last]; omega]
  rw [hhead, hsum] at h0
  exact mul_left_cancel₀ ha0 ((sub_eq_zero.mp h0).symm.trans (mul_inv_cancel₀ ha0).symm)

/-- Explicit verification of the boundary and recurrence properties of the shifted canonical basis
sequence $n \mapsto B_{d - 1}(d - 1 + n - m)$: (i) it vanishes on $[m - d + 1, m - 1]$ (while
taking value $a_0^{-1} \ne 0$ at $n = m - d$), (ii) equals $1$ at $n = m$, and (iii) solves
`IsHomSol d (constCoeffs d a)`. -/
theorem prop_retardedGreen_proof_steps {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) (m : ℤ) :
    let g : ℤ → K := fun n ↦
      canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + n - m)
    (∀ n : ℤ, m - (d : ℤ) + 1 ≤ n → n ≤ m - 1 → g n = 0) ∧
      g (m - d) = (a ⟨0, by omega⟩)⁻¹ ∧ g m = 1 ∧ IsHomSol d (constCoeffs d a) g ∧
      (∀ n : ℤ, m < n → evalOp d (constCoeffs d a) g n = 0) := by
  intro g
  have hvan : ∀ n : ℤ, m - (d : ℤ) + 1 ≤ n → n ≤ m - 1 → g n = 0 := fun n hlo hhi ↦ by
    let idx : Fin d := ⟨((d : ℤ) - 1 + n - m).toNat, by omega⟩
    have hne : idx ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [idx] at hv; omega
    dsimp only [g]; rw [show (d : ℤ) - 1 + n - m = (idx : ℤ) by simp only [idx]; omega,
      canonBasis_apply_fin, ite_false_eq hne]
  have hmd : g (m - d) = (a ⟨0, by omega⟩)⁻¹ := by
    dsimp only [g]; rw [show (d : ℤ) - 1 + (m - d) - m = -1 by omega,
      canonBasis_last_at_neg_one hd ha0]
  have hm : g m = 1 := by
    dsimp only [g]
    rw [show (d : ℤ) - 1 + m - m = ((⟨d - 1, by omega⟩ : Fin d) : ℤ) by simp; omega,
      canonBasis_apply_fin, ite_true_eq rfl]
  have hhom : IsHomSol d (constCoeffs d a) g := by
    have hs := (isHomSol_canonBasis (constCoeffs_zero_ne_zero d a)
      (constCoeffs_last_ne_zero (by omega) ha0) ⟨d - 1, by omega⟩).shift_constCoeffs
      ((d : ℤ) - 1 - m)
    rwa [show (fun n ↦ canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩
      (n + ((d : ℤ) - 1 - m))) = g by ext n; dsimp only [g]; ring_nf] at hs
  exact ⟨hvan, hmd, hm, hhom, fun n _ ↦ hhom n⟩

/-- Repaired constant-coefficient retarded Green's function: for
any `d` linearly independent homogeneous solutions `F` of `constCoeffs d a`,
`retardedGreen d F (constCoeffs d a 0) n m` equals `0` for `n < m` and $B_{d - 1}(d - 1 + n - m)$
for `m ≤ n`, agreeing with the un-cutoff expression on `m - d + 1 ≤ n`. -/
theorem prop_retardedGreen_constCoeffs {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F) :
    (∀ n m : ℤ, retardedGreen d F (constCoeffs d a 0) n m = if n < m then 0
        else canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + n - m)) ∧
      (∀ n m : ℤ, m - (d : ℤ) + 1 ≤ n → retardedGreen d F (constCoeffs d a 0) n m =
          canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + n - m)) := by
  have hc0 := constCoeffs_zero_ne_zero d a
  have hcd := constCoeffs_last_ne_zero (by omega) ha0
  have hun : ∀ n m : ℤ, m - (d : ℤ) + 1 ≤ n → retardedGreen d F (constCoeffs d a 0) n m =
      canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + n - m) := fun n m hle ↦ by
    have hs := prop_retardedGreen_proof_steps hd ha0 m
    exact (eq_retardedGreen_of_ge_sub (by omega) hc0 hcd hF hli
      (fun k hk1 hk2 ↦ hs.1 k (by omega) (by omega))
      (hs.2.2.1.trans (by rw [constCoeffs_zero, inv_one])) hs.2.2.2.2 (by omega)).symm
  refine ⟨fun n m ↦ ?_, hun⟩
  by_cases hlt : n < m
  · rw [retardedGreen_of_lt d F (constCoeffs d a 0) hlt, ite_true_eq hlt]
  · rw [ite_false_eq hlt]; exact hun n m (by omega)

/-- Unshifted constant-coefficient retarded particular sum:
$P_r(n) = \sum_{m = d}^{n} r(m) B_{d - 1}(d - 1 + n - m)$. -/
theorem retardedParticular_eq_unshifted_sum {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) (n : ℤ) :
    retardedParticular d F (constCoeffs d a 0) r n = ∑ m ∈ Finset.Icc (d : ℤ) n,
      r m * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + n - m) := by
  rw [retardedParticular_def]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [(prop_retardedGreen_constCoeffs hd ha0 hF hli).1 n m,
    ite_false_eq (not_lt.mpr (Finset.mem_Icc.mp hm).2), mul_comm]

/-- Wolfram's retarded particular solution sum after substituting $i = n - m$:
$P_r(n) = \sum_{i = 0}^{n - d} r(n - i) B_{d - 1}(d - 1 + i)$ (vanishing for $n < d$). -/
theorem retardedParticular_eq_wolfram_sum {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) (n : ℤ) :
    retardedParticular d F (constCoeffs d a 0) r n = ∑ i ∈ Finset.Icc (0 : ℤ) (n - d),
      r (n - i) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + i) := by
  rw [retardedParticular_eq_unshifted_sum hd ha0 hF hli r n]
  refine Finset.sum_bij (fun m _ ↦ n - m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega)
    (fun i hi ↦ ⟨n - i, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).2; omega,
      by have := (Finset.mem_Icc.mp hi).1; omega⟩, by omega⟩) (fun m _ ↦ ?_)
  · rw [Finset.mem_Icc] at hm ⊢; omega
  · rw [show n - (n - m) = m by omega, show (d : ℤ) - 1 + n - m = (d : ℤ) - 1 + (n - m) by omega]

/-- Explicit verification of the boundary and recurrence properties of the shifted canonical basis
sequence $n \mapsto -B_{d - 1}(n - m - 1)$: (i) it vanishes on $[m + 1, m + d - 1]$ (and hence on
$0 \ge n > m$ whenever $1 - d \le m$, while taking value $-1 \ne 0$ at $n = m + d$), (ii) equals
$-a_0^{-1} = c_d(m + d)^{-1}$ at $n = m$, and (iii) solves `IsHomSol d (constCoeffs d a)`. -/
theorem prop_advancedGreen_proof_steps {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) (m : ℤ) :
    let g : ℤ → K := fun n ↦ -canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - m - 1)
    (∀ n : ℤ, m + 1 ≤ n → n ≤ m + (d : ℤ) - 1 → g n = 0) ∧
      (1 - (d : ℤ) ≤ m → ∀ n : ℤ, m < n → n ≤ 0 → g n = 0) ∧
      g (m + d) = -1 ∧ g m = -(a ⟨0, by omega⟩)⁻¹ ∧ IsHomSol d (constCoeffs d a) g ∧
      (∀ n : ℤ, n < m →
        evalOp d (constCoeffs d a) g n = 0 ∧ evalOp d (constCoeffs d a) g (n + d) = 0) := by
  intro g
  have hvan : ∀ n : ℤ, m + 1 ≤ n → n ≤ m + (d : ℤ) - 1 → g n = 0 := fun n hlo hhi ↦ by
    let idx : Fin d := ⟨(n - m - 1).toNat, by omega⟩
    have hne : idx ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [idx] at hv; omega
    dsimp only [g]; rw [show n - m - 1 = (idx : ℤ) by simp only [idx]; omega, canonBasis_apply_fin,
      ite_false_eq hne, neg_zero]
  have hmd : g (m + d) = -1 := by
    dsimp only [g]
    rw [show m + (d : ℤ) - m - 1 = ((⟨d - 1, by omega⟩ : Fin d) : ℤ) by simp; omega,
      canonBasis_apply_fin, ite_true_eq rfl]
  have hm : g m = -(a ⟨0, by omega⟩)⁻¹ := by
    dsimp only [g]; rw [show m - m - 1 = -1 by omega, canonBasis_last_at_neg_one hd ha0]
  have hhom : IsHomSol d (constCoeffs d a) g := by
    have hs := ((isHomSol_canonBasis (constCoeffs_zero_ne_zero d a)
      (constCoeffs_last_ne_zero (by omega) ha0) ⟨d - 1, by omega⟩).shift_constCoeffs
      (-m - 1)).neg
    rwa [show (-fun n ↦ canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n + (-m - 1))) = g by
      ext n; dsimp only [g]; change -_ = _; ring_nf] at hs
  exact ⟨hvan, fun hmle n hgt hle0 ↦ hvan n (by omega) (by omega), hmd, hm, hhom,
    fun n _ ↦ ⟨hhom n, hhom (n + d)⟩⟩

/-- Repaired constant-coefficient advanced Green's function: for
any `d` linearly independent homogeneous solutions `F` of `constCoeffs d a`,
`advancedGreen d F (constCoeffs d a (Fin.last d)) n m` equals `0` for `m < n` and
$-B_{d - 1}(n - m - 1)$ for `n ≤ m`, agreeing with the un-cutoff expression on `n ≤ m + d - 1`. -/
theorem prop_advancedGreen_constCoeffs {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F) :
    (∀ n m : ℤ, advancedGreen d F (constCoeffs d a (Fin.last d)) n m =
        if m < n then 0 else -canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - m - 1)) ∧
      (∀ n m : ℤ, n ≤ m + (d : ℤ) - 1 →
        advancedGreen d F (constCoeffs d a (Fin.last d)) n m =
          -canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - m - 1)) := by
  have hc0 := constCoeffs_zero_ne_zero d a
  have hcd := constCoeffs_last_ne_zero (by omega) ha0
  have hun : ∀ n m : ℤ, n ≤ m + (d : ℤ) - 1 →
      advancedGreen d F (constCoeffs d a (Fin.last d)) n m =
        -canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - m - 1) := fun n m hle ↦ by
    have hs := prop_advancedGreen_proof_steps hd ha0 m
    exact (eq_advancedGreen_of_le_add (by omega) hc0 hcd hF hli
      (fun k hk1 hk2 ↦ hs.1 k (by omega) (by omega))
      (hs.2.2.2.1.trans (by rw [constCoeffs_last (by omega), inv_neg]))
      (fun k hkm ↦ (hs.2.2.2.2.2 k hkm).2) (by omega)).symm
  refine ⟨fun n m ↦ ?_, hun⟩
  by_cases hlt : m < n
  · rw [advancedGreen_of_lt d F (constCoeffs d a (Fin.last d)) hlt, ite_true_eq hlt]
  · rw [ite_false_eq hlt]; exact hun n m (by omega)

/-- Unshifted constant-coefficient advanced particular sum:
$P_a(n) = -\sum_{m = n}^{-1} r(m + d) B_{d - 1}(n - m - 1)$. -/
theorem advancedParticular_eq_unshifted_sum {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) (n : ℤ) :
    advancedParticular d F (constCoeffs d a (Fin.last d)) r n = -∑ m ∈ Finset.Icc n (-1 : ℤ),
      r (m + d) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - m - 1) := by
  rw [advancedParticular_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [(prop_advancedGreen_constCoeffs hd ha0 hF hli).1 n m,
    ite_false_eq (not_lt.mpr (Finset.mem_Icc.mp hm).1), neg_mul, mul_comm]

/-- Wolfram's advanced particular solution sum after substituting $i = 1 - n + m$:
$P_a(n) = -\sum_{i = 1}^{-n} r(n + d + i - 1) B_{d - 1}(-i)$ (vanishing for $n \ge 0$). -/
theorem advancedParticular_eq_wolfram_sum {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) (n : ℤ) :
    advancedParticular d F (constCoeffs d a (Fin.last d)) r n = -∑ i ∈ Finset.Icc (1 : ℤ) (-n),
      r (n + d + i - 1) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (-i) := by
  rw [advancedParticular_eq_unshifted_sum hd ha0 hF hli r n]; congr 1
  refine Finset.sum_bij (fun m _ ↦ 1 - n + m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega)
    (fun i hi ↦ ⟨i + n - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
      by have := (Finset.mem_Icc.mp hi).2; omega⟩, by omega⟩) (fun m _ ↦ ?_)
  · rw [Finset.mem_Icc] at hm ⊢; omega
  · rw [show n + (d : ℤ) + (1 - n + m) - 1 = m + (d : ℤ) by omega,
      show -(1 - n + m) = n - m - 1 by omega]

/-- Wolfram's three-branch closed-form solution of the constant-coefficient
inhomogeneous difference equation with initial values `α` on `0, ..., d - 1` and forcing `r`. -/
def wolframSol {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → K) (r : ℤ → K) (n : ℤ) : K :=
  if n < 0 then complementarySol d (constCoeffs d a) α n - ∑ i ∈ Finset.Icc (1 : ℤ) (-n),
      r (n + d + i - 1) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (-i)
  else if n < (d : ℤ) then complementarySol d (constCoeffs d a) α n
  else complementarySol d (constCoeffs d a) α n + ∑ i ∈ Finset.Icc (0 : ℤ) (n - d),
      r (n - i) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + i)

theorem wolframSol_def {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → K) (r : ℤ → K) (n : ℤ) :
    wolframSol hd a α r n = if n < 0 then
        complementarySol d (constCoeffs d a) α n - ∑ i ∈ Finset.Icc (1 : ℤ) (-n),
          r (n + d + i - 1) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (-i)
      else if n < (d : ℤ) then complementarySol d (constCoeffs d a) α n
      else complementarySol d (constCoeffs d a) α n + ∑ i ∈ Finset.Icc (0 : ℤ) (n - d),
          r (n - i) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + i) := by
  rfl

@[simp, grind =] theorem wolframSol_of_lt_zero {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → K) (r : ℤ → K)
    {n : ℤ} (hn : n < 0) :
    wolframSol hd a α r n = complementarySol d (constCoeffs d a) α n -
      ∑ i ∈ Finset.Icc (1 : ℤ) (-n),
        r (n + d + i - 1) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (-i) := by
  rw [wolframSol_def, ite_true_eq hn]

theorem wolframSol_of_mem_window {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → K) (r : ℤ → K) {n : ℤ}
    (hn0 : 0 ≤ n) (hnd : n < (d : ℤ)) :
    wolframSol hd a α r n = complementarySol d (constCoeffs d a) α n := by
  rw [wolframSol_def, ite_false_eq (not_lt.mpr hn0), ite_true_eq hnd]

theorem wolframSol_of_ge {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → K) (r : ℤ → K) {n : ℤ}
    (hnd : (d : ℤ) ≤ n) :
    wolframSol hd a α r n = complementarySol d (constCoeffs d a) α n +
      ∑ i ∈ Finset.Icc (0 : ℤ) (n - d),
        r (n - i) * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ ((d : ℤ) - 1 + i) := by
  rw [wolframSol_def, ite_false_eq (by omega), ite_false_eq (not_lt.mpr hnd)]

@[simp, grind =] theorem wolframSol_apply_fin {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → K) (r : ℤ → K)
    (i : Fin d) : wolframSol hd a α r (i : ℤ) = α i := by
  rw [wolframSol_of_mem_window hd a α r (Int.natCast_nonneg i) (Int.ofNat_lt.mpr i.isLt),
    complementarySol_apply_fin]

/-- Wolfram's three-branch formula `wolframSol` coincides with
`greenFullSol d (constCoeffs d a) F α r` across all `n : ℤ`, solves Wolfram's inhomogeneous
recurrence `\label{eq:W_rec}` everywhere on `ℤ`, and matches `α` on `0, ..., d - 1`. -/
theorem wolfram_full_solution_solves {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {F : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d (constCoeffs d a) (F j)) (hli : LinearIndependent K F)
    (α : Fin d → K) (r : ℤ → K) :
    wolframSol hd a α r = greenFullSol d (constCoeffs d a) F α r ∧
      IsInhomSol d (constCoeffs d a) r (wolframSol hd a α r) ∧
      (∀ i : Fin d, wolframSol hd a α r (i : ℤ) = α i) := by
  have heq : wolframSol hd a α r = greenFullSol d (constCoeffs d a) F α r := by
    ext n
    rw [wolframSol_def, greenFullSol_piecewise_eq,
      retardedParticular_eq_wolfram_sum hd ha0 hF hli r n,
      advancedParticular_eq_wolfram_sum hd ha0 hF hli r n, ← sub_eq_add_neg]
  refine ⟨heq, ?_, wolframSol_apply_fin hd a α r⟩; rw [heq]
  exact isInhomSol_greenFullSol (by omega) (constCoeffs_zero_ne_zero d a)
    (constCoeffs_last_ne_zero (by omega) ha0) hF hli α r

/-- Uniqueness of Wolfram's three-branch solution: every sequence `f`
solving `\label{eq:W_rec}` with initial values `α` on `0, ..., d - 1` equals `wolframSol hd a α r`
across all `ℤ`. -/
theorem wolfram_full_solution_unique {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) {r f : ℤ → K} (hf : IsInhomSol d (constCoeffs d a) r f)
    (α : Fin d → K) (hinit : ∀ i : Fin d, f (i : ℤ) = α i) : f = wolframSol hd a α r := by
  have hc0 := constCoeffs_zero_ne_zero d a
  have hcd := constCoeffs_last_ne_zero (by omega) ha0
  have hsol := wolfram_full_solution_solves hd ha0 (isHomSol_canonBasis hc0 hcd)
    (linearIndependent_canonBasis hc0 hcd) α r
  exact eq_of_isInhomSol_eqOn hc0 hcd hf hsol.2.1 0 fun i ↦ by rw [zero_add, hinit i, hsol.2.2 i]

/-- Translation invariance of Wolfram's constant-coefficient homogeneous recurrence: for any
solution $f$ and shift $j \in \mathbb{Z}$, $g(n) = f(n + j)$
also solves `\label{eq:W_rec_homog}`. -/
theorem translation_invariance_constCoeffs (d : ℕ) (a : Fin d → K) {f : ℤ → K}
    (hf : IsHomSol d (constCoeffs d a) f) (j : ℤ) :
    IsHomSol d (constCoeffs d a) (fun n ↦ f (n + j)) := hf.shift_constCoeffs j

private lemma det_of_initRows_one {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) K)
    (hM : ∀ (i j : Fin d), (i : ℕ) + 1 < d → M i j = if i = j then 1 else 0) :
    M.det = M ⟨d - 1, by omega⟩ ⟨d - 1, by omega⟩ := by
  let last : Fin d := ⟨d - 1, by omega⟩
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ hσ ↦ ?_) (by simp)).trans ?_
  · have hex : ∃ i : Fin d, ((σ i : Fin d) : ℕ) + 1 < d ∧ σ i ≠ i := by
      by_contra! hall; apply hσ; ext x; rw [Equiv.Perm.one_apply]
      by_cases hx : ((σ x : Fin d) : ℕ) + 1 < d
      · exact congrArg Fin.val (hall x hx)
      · have hσx : σ x = last := by ext; have := (σ x).isLt; dsimp only [last]; omega
        by_cases hxl : x = last
        · rw [hσx, hxl]
        · have hxlt : (x : ℕ) + 1 < d := by
            have := x.isLt; have hne : (x : ℕ) ≠ d - 1 := fun hv ↦ hxl (Fin.ext hv); omega
          have hy : σ (σ.symm x) = x := σ.apply_symm_apply x
          have hfix : σ (σ.symm x) = σ.symm x := hall (σ.symm x) (by rw [hy]; exact hxlt)
          rw [hy] at hfix; have hinv := congrArg σ hfix; rw [σ.apply_symm_apply] at hinv
          exact congrArg Fin.val hinv
    rcases hex with ⟨i, hilt, hne⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hM (σ i) i hilt, ite_false_eq hne]),
      mul_zero]
  · rw [show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) : ℤ) : K) = 1 by simp, one_mul]
    refine Finset.prod_eq_single last (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ last) h)
    have hilt : (i : ℕ) + 1 < d := by
      have := i.isLt; have hv : (i : ℕ) ≠ d - 1 := fun h ↦ hne (Fin.ext h); omega
    rw [Equiv.Perm.one_apply, hM i i hilt, ite_true_eq rfl]

/-- Shifted canonical-basis evaluation of the retarded determinant at base node $d - 1$: the
first $d - 1$ rows of
`retardedDetMatrix d B (d - 1) (n - m + d - 1)` form the truncated identity, its determinant equals
$B_{d - 1}(n - m + d - 1)$, and the normalized ratio recovers $B_{d - 1}(n - m + d - 1)$. -/
theorem retardedDet_canonBasis_zero_shift {d : ℕ} (hd : 2 ≤ d) (a : Fin d → K) (n m : ℤ) :
    let B := canonBasis d (constCoeffs d a)
    (∀ (i j : Fin d), (i : ℕ) + 1 < d →
      retardedDetMatrix d B ((d : ℤ) - 1) (n - m + (d : ℤ) - 1) i j = if i = j then 1 else 0) ∧
      retardedDet d B ((d : ℤ) - 1) (n - m + (d : ℤ) - 1) =
        B ⟨d - 1, by omega⟩ (n - m + (d : ℤ) - 1) ∧
      retardedDet d B ((d : ℤ) - 1) ((d : ℤ) - 1) = 1 ∧
      (constCoeffs d a 0 n)⁻¹ * (retardedDet d B ((d : ℤ) - 1) (n - m + (d : ℤ) - 1) /
          retardedDet d B ((d : ℤ) - 1) ((d : ℤ) - 1)) =
        B ⟨d - 1, by omega⟩ (n - m + (d : ℤ) - 1) := by
  intro B
  have hrows : ∀ (k : ℤ) (i j : Fin d), (i : ℕ) + 1 < d →
      retardedDetMatrix d B ((d : ℤ) - 1) k i j = if i = j then 1 else 0 := fun k i j hi ↦ by
    rw [retardedDetMatrix_apply_lt B ((d : ℤ) - 1) k hi j]; dsimp only [B]
    rw [show (d : ℤ) - 1 - (d : ℤ) + 1 + (i : ℤ) = (i : ℤ) by omega, canonBasis_apply_fin]
  have hdet : ∀ k : ℤ, retardedDet d B ((d : ℤ) - 1) k = B ⟨d - 1, by omega⟩ k := fun k ↦ by
    rw [retardedDet_def, det_of_initRows_one (by omega) _ (hrows k), retardedDetMatrix_apply,
      ite_false_eq (by simp; omega)]
  have hself : retardedDet d B ((d : ℤ) - 1) ((d : ℤ) - 1) = 1 := by
    rw [hdet]; dsimp only [B]; rw [show ((d : ℤ) - 1) = ((⟨d - 1, by omega⟩ : Fin d) : ℤ) by
      simp; omega, canonBasis_apply_fin, ite_true_eq rfl]
  refine ⟨hrows (n - m + (d : ℤ) - 1), hdet (n - m + (d : ℤ) - 1), hself, ?_⟩
  rw [hdet, hself, constCoeffs_zero, inv_one, one_mul, div_one]

/-- Reversed canonical-basis evaluation of the advanced determinant at base node $0$: with columns
ordered $B_{d - 1}, \dots, B_0$ (`fun j ↦ B (Fin.rev j)`), `Brev` is a fundamental basis whose
first $d - 1$ rows in `advancedDetMatrix` form the truncated identity, its determinant equals
$B_0(n - m)$, and scaling by $c_d(n)^{-1}$ yields $-B_0(n - m) / a_0$. -/
theorem advancedDet_canonBasis_rev_zero {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) (n m : ℤ) :
    let B := canonBasis d (constCoeffs d a)
    let Brev : Fin d → (ℤ → K) := fun j ↦ B (Fin.rev j)
    (∀ j : Fin d, IsHomSol d (constCoeffs d a) (Brev j)) ∧
      (∀ (i j : Fin d), (i : ℕ) + 1 < d →
        advancedDetMatrix d Brev 0 (n - m) i j = if i = j then 1 else 0) ∧
      advancedDet d Brev 0 (n - m) = B ⟨0, by omega⟩ (n - m) ∧ advancedDet d Brev 0 0 = 1 ∧
      (constCoeffs d a (Fin.last d) n)⁻¹ * (advancedDet d Brev 0 (n - m) /
          advancedDet d Brev 0 0) = -B ⟨0, by omega⟩ (n - m) / a ⟨0, by omega⟩ := by
  intro B Brev
  have hhom : ∀ j : Fin d, IsHomSol d (constCoeffs d a) (Brev j) := fun j ↦
    isHomSol_canonBasis (constCoeffs_zero_ne_zero d a) (constCoeffs_last_ne_zero (by omega) ha0)
      (Fin.rev j)
  have hrows : ∀ (k : ℤ) (i j : Fin d), (i : ℕ) + 1 < d →
      advancedDetMatrix d Brev 0 k i j = if i = j then 1 else 0 := fun k i j hi ↦ by
    rw [advancedDetMatrix_apply_lt Brev 0 k hi j]; dsimp only [Brev, B]
    rw [show 0 + (d : ℤ) - 1 - (i : ℤ) = ((Fin.rev i : Fin d) : ℤ) by
      rw [Fin.val_rev]; have := i.isLt; omega, canonBasis_apply_fin]; simp only [Fin.rev_inj]
  have hdet : ∀ k : ℤ, advancedDet d Brev 0 k = B ⟨0, by omega⟩ k := fun k ↦ by
    rw [advancedDet_def, det_of_initRows_one (by omega) _ (hrows k), advancedDetMatrix_apply,
      ite_false_eq (by simp; omega)]; dsimp only [Brev]
    rw [show Fin.rev (⟨d - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ by
      ext; dsimp only; rw [Fin.val_rev]; simp; omega]
  have hself : advancedDet d Brev 0 0 = 1 := by
    rw [hdet]; dsimp only [B]; rw [show (0 : ℤ) = ((⟨0, by omega⟩ : Fin d) : ℤ) from rfl,
      canonBasis_apply_fin, ite_true_eq rfl]
  refine ⟨hhom, hrows (n - m), hdet (n - m), hself, ?_⟩
  rw [hdet, hself, constCoeffs_last (by omega), div_one, inv_neg]; ring

/-- Wolfram's shift corollary $B_0(n) = a_0 B_{d - 1}(n - 1)$ across all $n \in \mathbb{Z}$,
simplifying $-B_0(n - m) / a_0$ to $-B_{d - 1}(n - m - 1)$. -/
theorem wolfram_corollary_canonBasis_zero {d : ℕ} (hd : 2 ≤ d) {a : Fin d → K}
    (ha0 : a ⟨0, by omega⟩ ≠ 0) :
    (∀ n : ℤ, canonBasis d (constCoeffs d a) ⟨0, by omega⟩ n =
        a ⟨0, by omega⟩ * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - 1)) ∧
      (∀ n m : ℤ, -canonBasis d (constCoeffs d a) ⟨0, by omega⟩ (n - m) / a ⟨0, by omega⟩ =
          -canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - m - 1)) := by
  have hc0 := constCoeffs_zero_ne_zero d a
  have hcd := constCoeffs_last_ne_zero (by omega) ha0
  let g : ℤ → K := a ⟨0, by omega⟩ •
    fun n ↦ canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n + (-1))
  have hg : IsHomSol d (constCoeffs d a) g :=
    ((isHomSol_canonBasis hc0 hcd ⟨d - 1, by omega⟩).shift_constCoeffs (-1)).smul (a ⟨0, by omega⟩)
  have heq := eq_of_isInhomSol_eqOn hc0 hcd (isHomSol_canonBasis hc0 hcd ⟨0, by omega⟩) hg 0
    fun i ↦ by
      rw [zero_add, canonBasis_apply_fin]
      dsimp only [g, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = ⟨0, by omega⟩
      · rw [hi0, ite_true_eq rfl, show ((⟨0, by omega⟩ : Fin d) : ℤ) + (-1) = -1 by simp,
          canonBasis_last_at_neg_one hd ha0, mul_inv_cancel₀ ha0]
      · let j : Fin d := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hjne : j ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h
          have hi_ne : i.val ≠ 0 := fun hv0 ↦ hi0 (Fin.ext hv0)
          have := i.isLt; dsimp only [j] at hv; omega
        rw [ite_false_eq hi0, show (i : ℤ) + (-1) = (j : ℤ) by
          have hi_ne : i.val ≠ 0 := fun hv0 ↦ hi0 (Fin.ext hv0)
          simp [j]; omega, canonBasis_apply_fin, ite_false_eq hjne, mul_zero]
  have hshift : ∀ n : ℤ, canonBasis d (constCoeffs d a) ⟨0, by omega⟩ n =
      a ⟨0, by omega⟩ * canonBasis d (constCoeffs d a) ⟨d - 1, by omega⟩ (n - 1) := fun n ↦ by
    simpa only [g, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg] using congrFun heq n
  exact ⟨hshift, fun n m ↦ by rw [hshift (n - m), neg_div, mul_div_cancel_left₀ _ ha0]⟩

end FieldTheory

section WitnessesAndErrata

private lemma repeatedRoot_ha0 {K : Type*} [Field K] :
    (![(-1 : K), 2] : Fin 2 → K) ⟨0, by omega⟩ ≠ 0 := by simp

private lemma canonBasis_repeatedRoot_one {K : Type*} [Field K] (n : ℤ) :
    canonBasis 2 (constCoeffs 2 ![(-1 : K), 2]) ⟨1, by omega⟩ n = (n : K) := by
  let a : Fin 2 → K := ![(-1 : K), 2]
  have hc0 := constCoeffs_zero_ne_zero 2 a
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (repeatedRoot_ha0 (K := K))
  have hhom : IsHomSol 2 (constCoeffs 2 a) (fun k : ℤ ↦ (k : K)) := fun k ↦ by
    rw [evalOp_constCoeffs_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Fin.val_one, Nat.cast_one]
    rw [show a ⟨2 - 1 - 0, by omega⟩ = 2 from rfl, show a ⟨2 - 1 - 1, by omega⟩ = -1 from rfl]
    push_cast; ring
  exact congrFun (eq_of_isInhomSol_eqOn hc0 hcd (isHomSol_canonBasis hc0 hcd ⟨1, by omega⟩) hhom 0
    fun i ↦ by rw [zero_add, canonBasis_apply_fin]; fin_cases i <;> simp) n

/-- Intended-domain non-vacuity witness on $f(n) - 2 f(n - 1) + f(n - 2) = r(n)$ (`d = 2`,
`a = ![-1, 2]` over `ℚ`): all standing hypotheses of Section 4 hold jointly and `wolframSol` solves
the equation across all `ℤ`. -/
theorem nonvacuity_constCoeffs_repeatedRoot (α : Fin 2 → ℚ) (r : ℤ → ℚ) :
    let a : Fin 2 → ℚ := ![-1, 2]; let B := canonBasis 2 (constCoeffs 2 a)
    (2 ≤ (2 : ℕ)) ∧ a ⟨0, by omega⟩ ≠ 0 ∧ (∀ j : Fin 2, IsHomSol 2 (constCoeffs 2 a) (B j)) ∧
      LinearIndependent ℚ B ∧ (∀ n : ℤ, B ⟨1, by omega⟩ n = (n : ℚ)) ∧
      IsInhomSol 2 (constCoeffs 2 a) r (wolframSol (le_rfl : 2 ≤ 2) a α r) := by
  let a : Fin 2 → ℚ := ![-1, 2]
  have hc0 := constCoeffs_zero_ne_zero 2 a
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (repeatedRoot_ha0 (K := ℚ))
  exact ⟨le_rfl, repeatedRoot_ha0, isHomSol_canonBasis hc0 hcd,
    linearIndependent_canonBasis hc0 hcd, canonBasis_repeatedRoot_one,
    (wolfram_full_solution_solves le_rfl repeatedRoot_ha0
      (isHomSol_canonBasis hc0 hcd) (linearIndependent_canonBasis hc0 hcd) α r).2.1⟩

/-- Statement-discrepancy witness for `\label{eq:Gret_const_coeff}` (`arXiv:2503.19231v1`, Section
4, lines 396–406): for $d = 2$ and $a = (-1, 2)$ ($B_1(n) = n$), the un-cutoff expression
$B_1(1 + n - m)$ equals $-2 \ne 0$ at $n = m - 3 < m$ (contradicting $G_r(n, m) = 0$ for $n < m$),
equals $-1 \ne 0$ at $n = m - 2 = m - d$ (contradicting line 405's $[m - d, m - 1]$), and satisfies
$\mathrm{evalOp}\dots m = 0 \ne 1$. -/
theorem erratum_prop_retardedGreen_unCutoff_ne_zero (m : ℤ) :
    let a : Fin 2 → ℚ := ![-1, 2]; let B₁ := canonBasis 2 (constCoeffs 2 a) ⟨1, by omega⟩;
    B₁ (1 + (m - 3) - m) = -2 ∧ B₁ (1 + (m - 3) - m) ≠ 0 ∧
      B₁ (1 + (m - 2) - m) = -1 ∧ B₁ (1 + (m - 2) - m) ≠ 0 ∧
      evalOp 2 (constCoeffs 2 a) (fun n ↦ B₁ (1 + n - m)) m = 0 ∧
      evalOp 2 (constCoeffs 2 a) (fun n ↦ B₁ (1 + n - m)) m ≠ 1 := by
  intro a B₁
  have h3 : B₁ (1 + (m - 3) - m) = -2 := by
    dsimp only [B₁]; rw [canonBasis_repeatedRoot_one]; push_cast; ring
  have h2 : B₁ (1 + (m - 2) - m) = -1 := by
    dsimp only [B₁]; rw [canonBasis_repeatedRoot_one]; push_cast; ring
  have heval : evalOp 2 (constCoeffs 2 a) (fun n ↦ B₁ (1 + n - m)) m = 0 :=
    (prop_retardedGreen_proof_steps (le_rfl : 2 ≤ 2) (repeatedRoot_ha0 (K := ℚ)) m).2.2.2.1 m
  exact ⟨h3, (by rw [h3]; norm_num), h2, (by rw [h2]; norm_num), heval,
    (by rw [heval]; exact zero_ne_one)⟩

/-- Statement-discrepancy witness for `\label{eq:Gadv_const_coeff}` (`arXiv:2503.19231v1`, Section
4, lines 416–435): for $d = 2$ and $a = (-1, 2)$ ($B_1(n) = n$), the un-cutoff expression
$-B_1(n - m - 1)$ equals $-2 \ne 0$ at $n = m + 3 > m$ — in particular at $m = -3, n = 0$, which
satisfies $0 \ge n > m$ yet refutes line 434's vanishing claim — and satisfies
$\mathrm{evalOp}\dots (m + 2) = 0 \ne 1$. -/
theorem erratum_prop_advancedGreen_unCutoff_ne_zero (m : ℤ) :
    let a : Fin 2 → ℚ := ![-1, 2]; let B₁ := canonBasis 2 (constCoeffs 2 a) ⟨1, by omega⟩;
    -B₁ ((m + 3) - m - 1) = -2 ∧ -B₁ ((m + 3) - m - 1) ≠ 0 ∧
      ((-3 : ℤ) < 0 ∧ (0 : ℤ) ≤ 0 ∧ -B₁ (0 - (-3) - 1) = -2 ∧ -B₁ (0 - (-3) - 1) ≠ 0) ∧
      evalOp 2 (constCoeffs 2 a) (fun n ↦ -B₁ (n - m - 1)) (m + 2) = 0 ∧
      evalOp 2 (constCoeffs 2 a) (fun n ↦ -B₁ (n - m - 1)) (m + 2) ≠ 1 := by
  intro a B₁
  have h3 : -B₁ ((m + 3) - m - 1) = -2 := by
    dsimp only [B₁]; rw [canonBasis_repeatedRoot_one]; push_cast; ring
  have h0 : -B₁ (0 - (-3) - 1) = -2 := by
    dsimp only [B₁]; rw [canonBasis_repeatedRoot_one]; norm_num
  have heval : evalOp 2 (constCoeffs 2 a) (fun n ↦ -B₁ (n - m - 1)) (m + 2) = 0 :=
    (prop_advancedGreen_proof_steps le_rfl (repeatedRoot_ha0 (K := ℚ)) m).2.2.2.2.1 (m + 2)
  exact ⟨h3, (by rw [h3]; norm_num), ⟨(by omega), le_rfl, h0, (by rw [h0]; norm_num)⟩,
    heval, (by rw [heval]; exact zero_ne_one)⟩

end WitnessesAndErrata

end Papers.arxiv_2503_19231
