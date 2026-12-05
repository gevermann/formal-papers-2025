module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Hamid R.
   Rabiee, "Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound
   Nonlinearity", arXiv:2506.22855 (v1), https://arxiv.org/abs/2506.22855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22855.ProblemDefs

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases

/-!
# Case-2 Refutations of Theorem 1 (`thm_zeroeig`, `arXiv:2506.22855v1`)

Counterexamples (under standard Lean axioms) refuting Theorem 1 of
Doostmohammadian
and Rabiee (2025), *Momentum-based Accelerated Algorithm for Distributed Optimization under
Sector-Bound Nonlinearity* (`arXiv:2506.22855v1`), across three modes:
(1) odd `[1 / 100, 2]`-sector-bound `gK3` on `undirectedCycle3` (`theorem1_refuted_sectorBound`),
(2) linear channel `g = id` on `WPath3` (`theorem1_refuted_linearChannel`), and
(3) zero initialization `z 0 = 0` on `WTwo` (`theorem1_refuted_convergence_zeroInit`).

## Main declarations

- `K3`: `fK3`, `HK3`, `gK3`, `xEvalK3`, `ξK3`, `ξK3_def`, `AgK3`, `assumpNet_undirectedCycle3`,
  `fK3_globalCost`, `fK3_unique_min`, `fK3_euclideanHessian`, `fK3_assumpNonconv`,
  `gK3_isSectorBound`, `gK3_eq_ξK3_mul`, `paperLaplacian_undirectedCycle3_charpoly`,
  `scaledLaplacian_K3_charpoly`, `agK3_charpoly`, `theorem1_refuted_sectorBound`.
- `Path3`: `WPath3`, `fPath3`, `HPath3`, `AgPath3`, `assumpNet_WPath3`, `fPath3_globalCost`,
  `fPath3_unique_min`, `fPath3_euclideanHessian`, `fPath3_assumpNonconv`, `id_isSectorBound`,
  `paperLaplacian_WPath3_charpoly`, `agPath3_small_charpoly`, `agPath3_big_charpoly`,
  `theorem1_refuted_linearChannel`.
- `WTwo`: `WTwo`, `fTwo`, `HTwo`, `AgTwo`, `assumpNet_WTwo`, `fTwo_globalCost`, `fTwo_unique_min`,
  `fTwo_euclideanHessian`, `fTwo_assumpNonconv`, `agTwo_charpoly`,
  `theorem1_refuted_convergence_zeroInit`.

## Source correspondence

- `elsarticle_MomentOpt_rev1.tex` (`arXiv:2506.22855v1`):
  `\label{thm_zeroeig}`, `\label{alg_1}`.

## Formalization Notes

- `\label{thm_zeroeig}` is irreparably false under Assumptions 1–3 (`AssumpNonconv`, `AssumpNet`,
  `IsOddSignPreservingSectorBound`), as shown across sector-bound nonlinearity
  (`theorem1_refuted_sectorBound`), linear channels (`theorem1_refuted_linearChannel`), and
  convergence under Algorithm 1 initialization `z(0) = 0` (`theorem1_refuted_convergence_zeroInit`).
-/

open Matrix Polynomial
open scoped Topology

namespace Papers.arxiv_2506_22855

public section

/-! ### 1. Private Calculus, Block-Determinant, and Polynomial Root Helpers -/

section Helpers

private lemma quad1d_euclideanHessian {f : (Fin 1 → ℝ) → ℝ} (a b : ℝ)
    (hf : f = fun y : Fin 1 → ℝ ↦ a * (y 0 - b) ^ 2) (x : Fin 1 → ℝ) :
    euclideanHessian f x = Matrix.of (fun _ _ ↦ 2 * a) := by
  subst hf
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hgrad : ∀ y : Fin 1 → ℝ,
      euclideanGrad (fun z : Fin 1 → ℝ ↦ a * (z 0 - b) ^ 2) y 0 = 2 * a * (y 0 - b) := fun y ↦ by
    have hm : HasFDerivAt (fun z : Fin 1 → ℝ ↦ a * (z 0 - b) ^ 2)
        (a • (2 • (L y - b) ^ (2 - 1)) • L) y :=
      ((hasFDerivAt_sub_const_iff b |>.mpr L.hasFDerivAt).pow 2).const_mul a (x := y)
    rw [euclideanGrad_apply, hm.fderiv]
    simp [L, ContinuousLinearMap.proj_apply]; ring
  have hd : HasFDerivAt (fun y : Fin 1 → ℝ ↦ 2 * a * (y 0 - b)) ((2 * a) • L) x :=
    (hasFDerivAt_sub_const_iff b |>.mpr L.hasFDerivAt).const_mul (2 * a) (x := x)
  ext p q; have hp : p = 0 := Subsingleton.elim p 0; have hq : q = 0 := Subsingleton.elim q 0
  subst hp hq
  rw [euclideanHessian_apply, show (fun y ↦ euclideanGrad _ y 0) = _ from funext hgrad, hd.fderiv]
  simp [L]

private lemma quad1d_unique_min {c b : ℝ} (hc : 0 < c) {F : (Fin 1 → ℝ) → ℝ}
    (hF : ∀ x, F x = c * (x 0 - b) ^ 2) (x : Fin 1 → ℝ) :
    F (fun _ ↦ b) ≤ F x ∧ (F x = F (fun _ ↦ b) ↔ x = fun _ ↦ b) := by
  rw [hF, hF]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero]
  refine ⟨mul_nonneg hc.le (sq_nonneg _), ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; simp⟩⟩
  ext k; have hk : k = 0 := Subsingleton.elim k 0; subst hk
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hc.ne'))

private lemma assumpNonconv_of_constDiag {V : Type*} [Fintype V] [DecidableEq V]
    {ζ : ℝ} {h : V → ℝ} {f : V → (Fin 1 → ℝ) → ℝ}
    (hhess : ∀ i x, euclideanHessian (f i) x = Matrix.of (fun _ _ ↦ h i))
    (hle : ∀ i, h i ≤ ζ) (hpos : 0 < ∑ i : V, h i) : AssumpNonconv ζ f := by
  intro x
  rw [show (fun i ↦ euclideanHessian (f i) (x i)) = fun i ↦ Matrix.of (fun _ _ ↦ h i) from
    funext fun i ↦ hhess i (x i)]
  refine ⟨?_, ?_⟩
  · have hdiag : ζ • (1 : Matrix (V × Fin 1) (V × Fin 1) ℝ) -
        hessianBlockDiag (fun i ↦ Matrix.of fun _ _ ↦ h i) =
        Matrix.diagonal (fun p ↦ ζ - h p.1) := by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases a; fin_cases b; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, posSemidef_diagonal_iff]; exact fun p ↦ sub_nonneg.mpr (hle p.1)
  · have hsum : (onesKronId V 1)ᵀ *
        hessianBlockDiag (fun i ↦ Matrix.of fun _ _ ↦ h i) * onesKronId V 1 =
        (∑ i : V, h i) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [onesKronId_transpose_mul_hessianBlockDiag_mul_onesKronId]
      ext a b; fin_cases a; fin_cases b; simp [Matrix.sum_apply]
    rw [hsum]; exact Matrix.PosDef.one.smul hpos

private lemma poly_C_eq_smul (a : ℝ) : Polynomial.C a = a • (1 : ℝ[X]) := by
  simp [Algebra.smul_def]

private lemma poly_ofNat_eq_smul (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℝ[X]) = (n : ℝ) • (1 : ℝ[X]) := by
  rw [← poly_C_eq_smul]; norm_cast

private lemma charpoly_paperSystemMatrix_beta_zero {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (h ξ : V → ℝ) (α : ℝ) :
    (paperSystemMatrix W (hessianBlockDiag (m := 1) fun i ↦ Matrix.of fun _ _ ↦ h i)
        ξ α 0).charpoly =
      let L0 : Matrix V V ℝ := paperLaplacian W * Matrix.diagonal ξ
      let H0 : Matrix V V ℝ := Matrix.diagonal h
      (Matrix.of fun i j : V ↦ (if i = j then (Polynomial.X : ℝ[X]) ^ 2 else 0) +
        Polynomial.C (α * H0 i j - 2 * L0 i j) * Polynomial.X +
        Polynomial.C ((L0 * L0) i j)).det := by
  dsimp only
  let L0 := paperLaplacian W * Matrix.diagonal ξ
  let H0 := Matrix.diagonal h
  let L := L0.map Polynomial.C; let H := H0.map Polynomial.C
  let M : Matrix V V ℝ[X] := (Polynomial.X : ℝ[X]) • 1 - L
  let Hblk := hessianBlockDiag (m := 1) fun i ↦ Matrix.of fun _ _ ↦ h i
  let Wg := scaledLaplacianKron W ξ 1
  have hsys : paperSystemMatrix W Hblk ξ α 0 =
      Matrix.fromBlocks Wg (-α • (1 : Matrix (V × Fin 1) (V × Fin 1) ℝ))
        (Hblk * Wg) (Wg - α • Hblk) := by
    have h0 : paperSystemMatrix W Hblk ξ α 0 = Matrix.fromBlocks ((1 - (0 : ℝ))⁻¹ • Wg)
        (-(α * (1 - (0 : ℝ))⁻¹) • (1 : Matrix (V × Fin 1) (V × Fin 1) ℝ))
        ((1 - (0 : ℝ))⁻¹ • (Hblk * Wg)) (Wg - (α * (1 - (0 : ℝ))⁻¹) • Hblk) := rfl
    simpa [sub_zero, inv_one, one_smul, mul_one] using h0
  let e1 : V ≃ V × Fin 1 :=
    { toFun := fun i ↦ (i, 0), invFun := fun p ↦ p.1, left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by rcases p with ⟨i, a⟩; fin_cases a; rfl }
  let e : V ⊕ V ≃ (V × Fin 1) ⊕ (V × Fin 1) := e1.sumCongr e1
  have he_inl : ∀ i : V, e (Sum.inl i) = Sum.inl (i, (0 : Fin 1)) := fun _ ↦ rfl
  have he_inr : ∀ i : V, e (Sum.inr i) = Sum.inr (i, (0 : Fin 1)) := fun _ ↦ rfl
  have hL_sub : ∀ i j : V, Wg (i, 0) (j, 0) = L0 i j := fun i j ↦ by
    simp [Wg, L0, scaledLaplacianKron_apply, mul_diagonal, paperLaplacian_apply]
  have hH_sub : ∀ i j : V, Hblk (i, 0) (j, 0) = H0 i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [Hblk, H0, hij]
  have hHL_sub : ∀ i j : V, (Hblk * Wg) (i, 0) (j, 0) = (H0 * L0) i j := fun i j ↦ by
    simp only [Hblk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      hessianBlockDiag_apply, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [H0, L0, Matrix.mul_apply, diagonal_apply, hL_sub]
  have hblk : (paperSystemMatrix W Hblk ξ α 0).charmatrix.submatrix e e =
      Matrix.fromBlocks M ((Polynomial.C α) • 1) (-(H * L)) (M + (Polynomial.C α) • H) := by
    rw [hsys]; refine Matrix.ext fun r c ↦ ?_; rcases r with i | i <;> rcases c with j | j
    · by_cases hij : i = j <;> simp [he_inl, hL_sub, M, L, hij, sub_eq_add_neg]
    · by_cases hij : i = j <;> simp [he_inl, he_inr, hij]
    · simp [he_inr, he_inl, hHL_sub, H, L, ← Matrix.map_mul]
    · by_cases hij : i = j <;>
        simp [he_inr, hL_sub, hH_sub, M, L, H, hij, Polynomial.C_sub, Polynomial.C_mul] <;> ring
  have hcomm : Commute ((Polynomial.C α) • (1 : Matrix V V ℝ[X])) (M + (Polynomial.C α) • H) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.charpoly, ← Matrix.det_submatrix_equiv_self e _, hblk,
    Matrix.det_fromBlocks_of_commute_right hcomm]
  have hquad : (M + (Polynomial.C α) • H) * M - (Polynomial.C α) • (1 : Matrix V V ℝ[X]) *
      (-(H * L)) = M * M + (Polynomial.C α * Polynomial.X) • H := by
    rw [add_mul, Matrix.smul_mul, mul_neg, Matrix.smul_mul, Matrix.one_mul, sub_neg_eq_add,
      add_assoc, ← smul_add, ← Matrix.mul_add, show M + L = (Polynomial.X : ℝ[X]) • 1 by
        simp [M], Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hMM_mat : M * M = ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix V V ℝ[X]) -
      ((2 : ℝ[X]) * Polynomial.X) • L) + L * L := by
    rw [show M = (Polynomial.X : ℝ[X]) • 1 - L from rfl, sub_mul, mul_sub, mul_sub,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, ← sq, two_mul, add_smul]; abel
  rw [hquad]; congr 1; refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, ← Matrix.map_mul, smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.of_apply,
    Polynomial.C_sub, Polynomial.C_mul, H, L, L0, H0, hMM_mat]
  rw [show (2 : ℝ[X]) = Polynomial.C (2 : ℝ) by norm_cast]; ring

private lemma charpoly_fin3_factor (A : Matrix (Fin 3) (Fin 3) ℝ) (r1 r2 : ℝ)
    (ht : A 0 0 + A 1 1 + A 2 2 = -(r1 + r2))
    (hs : A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
      A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1 = r1 * r2)
    (hd : A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 -
      A 0 2 * A 1 1 * A 2 0 - A 0 1 * A 1 0 * A 2 2 - A 0 0 * A 1 2 * A 2 1 = 0) :
    A.charpoly = Polynomial.X * (Polynomial.X + Polynomial.C r1) *
      (Polynomial.X + Polynomial.C r2) := by
  have h1 : Polynomial.C (A 0 0 + A 1 1 + A 2 2) = -(Polynomial.C r1 + Polynomial.C r2) := by
    rw [ht, map_neg, map_add]
  have h2 : Polynomial.C (A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
      A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1) = Polynomial.C r1 * Polynomial.C r2 := by
    rw [hs, map_mul]
  have h3 : Polynomial.C (A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 -
      A 0 2 * A 1 1 * A 2 0 - A 0 1 * A 1 0 * A 2 2 - A 0 0 * A 1 2 * A 2 1) = 0 := by
    rw [hd, map_zero]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [charmatrix_apply, diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    Fin.reduceEq, zero_sub]
  simp only [map_add, map_sub, map_mul] at h1 h2 h3
  linear_combination -(Polynomial.X ^ 2 * h1) + Polynomial.X * h2 - h3

private lemma quad_lhp_of_pos {b c : ℝ} {μ : ℂ}
    (hroot : μ ^ 2 + (b : ℂ) * μ + (c : ℂ) = 0) (hb : 0 < b) (hc : 0 < c) : μ.re < 0 := by
  have him := congrArg Complex.im hroot
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, zero_mul, add_zero] at him
  rcases mul_eq_zero.mp (by linarith : (2 * μ.re + b) * μ.im = 0) with hre | him0
  · linarith
  · have hre := congrArg Complex.re hroot
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hre
    rw [him0] at hre; nlinarith

private lemma exists_root_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsgn : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  have hcont : Continuous fun x : ℝ ↦ p.eval x := by
    simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  rcases hsgn with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab.le hcont.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h ↦ ha.ne (h ▸ hr0)),
      lt_of_le_of_ne hr.2 (fun h ↦ hb.ne' (h ▸ hr0))⟩, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab.le hcont.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h ↦ ha.ne' (h ▸ hr0)),
      lt_of_le_of_ne hr.2 (fun h ↦ hb.ne (h ▸ hr0))⟩, hr0⟩

private lemma monic_and_natDegree_X_pow_add {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    (Polynomial.X ^ n + q).Monic ∧ (Polynomial.X ^ n + q).natDegree = n := by
  have hdeg : q.degree < n := by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hq
  exact ⟨Polynomial.monic_X_pow_add hdeg,
    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hq)]; simp⟩

private lemma aeval_ofReal_eq_zero {p : ℝ[X]} {r : ℝ} (hr : p.eval r = 0) :
    Polynomial.aeval (r : ℂ) p = 0 := by
  change Polynomial.aeval (algebraMap ℝ ℂ r) p = 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_apply, hr, map_zero]

private lemma exists_roots_of_intervals {p : ℝ[X]} {n : ℕ} (hp : p.Monic) (hdeg : p.natDegree = n)
    (a b : Fin n → ℝ) (hord : ∀ i, a i < b i) (hchain : ∀ {i j : Fin n}, i < j → b i ≤ a j)
    (hsgn : ∀ i, (p.eval (a i) < 0 ∧ 0 < p.eval (b i)) ∨
      (0 < p.eval (a i) ∧ p.eval (b i) < 0)) :
    ∃ r : Fin n → ℝ, (∀ i, a i < r i ∧ r i < b i) ∧ (∀ i, p.eval (r i) = 0) ∧
      (∀ {i j : Fin n}, i ≤ j → r i ≤ r j) ∧
      (∀ μ : ℂ, Polynomial.aeval μ p = 0 → ∃ i, μ = (r i : ℂ)) := by
  choose r hr_mem hr_root using fun i ↦ exists_root_Ioo (hord i) (hsgn i)
  have hmono : StrictMono r := fun i j hij ↦
    (hr_mem i).2.trans ((hchain hij).trans_lt (hr_mem j).1)
  let q : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hq_ne : q ≠ 0 := (hp.map (algebraMap ℝ ℂ)).ne_zero
  let s : Finset ℂ := Finset.univ.image fun i ↦ (r i : ℂ)
  have hs_sub : s ⊆ q.roots.toFinset := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact aeval_ofReal_eq_zero (hr_root i)
  have hle_card : q.roots.toFinset.card ≤ s.card := by
    have hinj : Function.Injective fun i : Fin n ↦ (r i : ℂ) :=
      fun _ _ h ↦ hmono.injective (Complex.ofReal_injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, ← hdeg,
      ← hp.natDegree_map (algebraMap ℝ ℂ)]
    exact (Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)
  refine ⟨r, hr_mem, hr_root, fun hij ↦ hmono.monotone hij, fun μ hμ ↦ ?_⟩
  have hmem : μ ∈ s := by
    rw [Finset.eq_of_subset_of_card_le hs_sub hle_card, Multiset.mem_toFinset,
      Polynomial.mem_roots hq_ne, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hμ
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; exact ⟨i, hi.symm⟩

private lemma sqrt_div_le_one {a r : ℝ} (hr : 0 < r) (har : a ≤ r) :
    0 ≤ 1 - Real.sqrt (a / r) := by
  have hsqrt : Real.sqrt (a / r) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt ((div_le_one hr).mpr har)
  linarith

end Helpers

/-! ### 2. Primary Refutation: Sector-Bound Nonlinearity (`theorem1_refuted_sectorBound`) -/

section SectorBoundRefutation

/-- Local costs on `undirectedCycle3`: `f_0(x) = -5 x^2`, `f_1(x) = f_2(x) = 3 x^2`. -/
def fK3 (i : Fin 3) (x : Fin 1 → ℝ) : ℝ := (if i = 0 then (-5 : ℝ) else 3) * (x 0) ^ 2
theorem fK3_def (i : Fin 3) (x : Fin 1 → ℝ) :
    fK3 i x = (if i = 0 then (-5 : ℝ) else 3) * (x 0) ^ 2 := by rfl
@[simp] theorem fK3_apply (i : Fin 3) (x : Fin 1 → ℝ) :
    fK3 i x = (if i = 0 then (-5 : ℝ) else 3) * (x 0) ^ 2 := by rfl

/-- Constant local Hessian blocks `H_0 = [-10]`, `H_1 = [6]`, `H_2 = [6]` for `fK3`. -/
def HK3 (i : Fin 3) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ if i = 0 then (-10 : ℝ) else 6
theorem HK3_def (i : Fin 3) :
    HK3 i = Matrix.of fun _ _ ↦ if i = 0 then (-10 : ℝ) else 6 := by rfl
@[simp] theorem HK3_apply (i : Fin 3) (a b : Fin 1) :
    HK3 i a b = if i = 0 then (-10 : ℝ) else 6 := by rfl

/-- Piecewise-linear odd sign-preserving `[1 / 100, 2]`-sector-bound nonlinearity `gK3`. -/
noncomputable def gK3 (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 / 100 : ℝ) * x
  else if 1 < x then 2 * x - 199 / 100 else 2 * x + 199 / 100
theorem gK3_def (x : ℝ) : gK3 x = if |x| ≤ 1 then (1 / 100 : ℝ) * x
    else if 1 < x then 2 * x - 199 / 100 else 2 * x + 199 / 100 := by rfl

/-- Linearization state vector `xEvalK3 = (1, 199 / 100, 199 / 100)`. -/
noncomputable def xEvalK3 : Fin 3 → ℝ := ![1, 199 / 100, 199 / 100]
theorem xEvalK3_def : xEvalK3 = ![1, 199 / 100, 199 / 100] := by rfl

/-- Channel gain vector `ξK3 = (1 / 100, 1, 1)` realized by `gK3` at `xEvalK3`. -/
noncomputable def ξK3 : Fin 3 → ℝ := ![1 / 100, 1, 1]
theorem ξK3_def : ξK3 = ![1 / 100, 1, 1] := by rfl

/-- Linearized HBNP-GT system matrix `AgK3` on `undirectedCycle3` at `α = 1 / 100, β = 0`. -/
noncomputable def AgK3 :
    Matrix ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)) ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)) ℝ :=
  paperSystemMatrix undirectedCycle3 (hessianBlockDiag HK3) ξK3 (1 / 100) 0
theorem AgK3_def :
    AgK3 = paperSystemMatrix undirectedCycle3 (hessianBlockDiag HK3) ξK3 (1 / 100) 0 := by rfl

/-- `undirectedCycle3` satisfies `AssumpNet`. -/
theorem assumpNet_undirectedCycle3 : AssumpNet undirectedCycle3 :=
  have h := undirectedCycle3_properties; ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Global cost formula for `fK3`: `F(x) = (1 / 3) * (x 0) ^ 2`. -/
theorem fK3_globalCost (x : Fin 1 → ℝ) : globalCost fK3 x = (1 / 3 : ℝ) * (x 0) ^ 2 := by
  rw [globalCost_apply, Fin.sum_univ_three]
  simp only [fK3_apply, Fin.isValue]; norm_num [Fintype.card_fin]; ring

/-- `0` is the unique global minimizer of `globalCost fK3`. -/
theorem fK3_unique_min (x : Fin 1 → ℝ) :
    globalCost fK3 0 ≤ globalCost fK3 x ∧ (globalCost fK3 x = globalCost fK3 0 ↔ x = 0) :=
  quad1d_unique_min (by norm_num : (0 : ℝ) < 1 / 3) (b := 0) (F := globalCost fK3)
    (fun y ↦ by rw [fK3_globalCost, sub_zero]) x

/-- Constant coordinate Hessian of `fK3 i` at every point `x`. -/
theorem fK3_euclideanHessian (i : Fin 3) (x : Fin 1 → ℝ) :
    euclideanHessian (fK3 i) x = HK3 i := by
  rw [quad1d_euclideanHessian (if i = 0 then (-5 : ℝ) else 3) 0 (by ext y; simp [fK3_apply]) x]
  ext a b; fin_cases a; fin_cases b; by_cases hi : i = 0 <;> simp [HK3_apply, hi] <;> norm_num

/-- `fK3` satisfies `AssumpNonconv 6`. -/
theorem fK3_assumpNonconv : AssumpNonconv 6 fK3 := by
  refine assumpNonconv_of_constDiag (h := fun i ↦ if i = 0 then (-10 : ℝ) else 6)
    (fun i x ↦ ?_) (fun i ↦ by split_ifs <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
  rw [fK3_euclideanHessian]; ext a b; fin_cases a; fin_cases b; simp [HK3_apply]

private lemma gK3_odd (x : ℝ) : gK3 (-x) = -gK3 x := by
  simp only [gK3_def, abs_neg]; split_ifs
  · ring
  · exfalso; linarith
  · ring
  · ring
  · exfalso; rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all

private lemma gK3_nonneg_eq {x : ℝ} (hx : 0 ≤ x) :
    gK3 x = if x ≤ 1 then (1 / 100 : ℝ) * x else 2 * x - 199 / 100 := by
  simp only [gK3_def, abs_of_nonneg hx]
  by_cases h : x ≤ 1
  · simp [h]
  · simp [h, not_le.mp h]

private lemma gK3_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : gK3 a ≤ gK3 b := by
  rw [gK3_nonneg_eq ha, gK3_nonneg_eq (ha.trans hab)]; split_ifs <;> linarith

/-- `gK3` satisfies `IsOddSignPreservingSectorBound (1 / 100) 2`. -/
theorem gK3_isSectorBound : IsOddSignPreservingSectorBound (1 / 100) 2 gK3 where
  lower_pos := by norm_num
  lower_le_upper := by norm_num
  odd := gK3_odd
  signPreserving x hx := by rw [gK3_nonneg_eq hx.le]; split_ifs <;> linarith
  monotone a b hab := by
    rcases le_or_gt 0 a with ha | ha
    · exact gK3_mono_nonneg ha hab
    · rcases le_or_gt b 0 with hb | hb
      · have h := gK3_mono_nonneg (neg_nonneg.mpr hb) (neg_le_neg hab)
        rw [gK3_odd, gK3_odd] at h; linarith
      · have h1 := gK3_mono_nonneg (a := 0) (b := -a) le_rfl (by linarith)
        have h2 := gK3_mono_nonneg (a := 0) (b := b) le_rfl hb.le
        rw [gK3_odd] at h1; simp [gK3_nonneg_eq le_rfl] at h1 h2; linarith
  sectorNonneg x hx := by rw [gK3_nonneg_eq hx]; split_ifs <;> constructor <;> linarith

/-- At `xEvalK3`, `gK3` realizes channel gain vector `ξK3 = (1 / 100, 1, 1)`. -/
theorem gK3_eq_ξK3_mul (i : Fin 3) : gK3 (xEvalK3 i) = ξK3 i * xEvalK3 i ∧ xEvalK3 i ≠ 0 := by
  have hx : 0 ≤ xEvalK3 i := by fin_cases i <;> norm_num [xEvalK3_def]
  rw [gK3_nonneg_eq hx]; fin_cases i <;> norm_num [xEvalK3_def, ξK3_def]

private lemma paperLaplacian_undirectedCycle3_eq :
    paperLaplacian undirectedCycle3 =
      Matrix.of ![![(-2 : ℝ), 1, 1], ![1, -2, 1], ![1, 1, -2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [paperLaplacian_apply, outWeight_def, Fin.sum_univ_three, undirectedCycle3_apply]

private lemma L_K3_eq :
    paperLaplacian undirectedCycle3 * Matrix.diagonal ξK3 =
      Matrix.of ![![(-1 / 50 : ℝ), 1, 1], ![1 / 100, -2, 1], ![1 / 100, 1, -2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [paperLaplacian_undirectedCycle3_eq, mul_diagonal, ξK3_def]

/-- Characteristic polynomial of `paperLaplacian undirectedCycle3`: `X * (X + 3) ^ 2`. -/
theorem paperLaplacian_undirectedCycle3_charpoly :
    (paperLaplacian undirectedCycle3).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C 3) ^ 2 := by
  rw [paperLaplacian_undirectedCycle3_eq, charpoly_fin3_factor _ 3 3] <;> norm_num; ring

/-- Characteristic polynomial of `paperLaplacian undirectedCycle3 * diagonal ξK3`:
`X * (X + 51 / 50) * (X + 3)`. -/
theorem scaledLaplacian_K3_charpoly :
    (paperLaplacian undirectedCycle3 * Matrix.diagonal ξK3).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (51 / 50)) *
        (Polynomial.X + Polynomial.C 3) := by
  rw [L_K3_eq, charpoly_fin3_factor _ (51 / 50) 3] <;> norm_num

/-- Characteristic polynomial of `AgK3` at `α = 1 / 100`, `β = 0`. -/
theorem agK3_charpoly :
    AgK3.charpoly =
      Polynomial.X *
        (Polynomial.X ^ 2 + Polynomial.C (303 / 50) * Polynomial.X + Polynomial.C 9) *
        (Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 +
          Polynomial.C (1046 / 1250) * Polynomial.X - Polynomial.C (12597 / 125000)) := by
  rw [AgK3_def]
  have hHK3 : HK3 = fun i ↦ Matrix.of fun _ _ ↦ if i = 0 then (-10 : ℝ) else 6 := by
    ext i a b; simp [HK3_apply]
  have hH : (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (-10 : ℝ) else 6) =
      Matrix.of ![![(-10 : ℝ), 0, 0], ![0, 6, 0], ![0, 0, 6]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hHK3, charpoly_paperSystemMatrix_beta_zero]; dsimp only
  rw [L_K3_eq, hH, det_fin_three]
  simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
  simp_rw [poly_C_eq_smul]; ring_nf
  simp only [poly_ofNat_eq_smul, mul_smul_comm, smul_pow, one_pow, mul_one]; module

/-- Sector-bound refutation of left-half-plane stability: on `undirectedCycle3` with `fK3` and
odd `[1 / 100, 2]`-sector-bound `gK3`, `α = 1 / 100` and `β = 0` satisfy the admissible parameter
bounds relative to `lam2` (and relative to the unscaled and scaled Laplacian eigenvalues `3` and
`51 / 50`), yet `AgK3` has a real eigenvalue `0 < lam2.re`. -/
theorem theorem1_refuted_sectorBound :
    AssumpNet undirectedCycle3 ∧
      AssumpNonconv 6 fK3 ∧
      (∀ x, globalCost fK3 0 ≤ globalCost fK3 x ∧
        (globalCost fK3 x = globalCost fK3 0 ↔ x = 0)) ∧
      (∀ i x, euclideanHessian (fK3 i) x = HK3 i) ∧
      IsOddSignPreservingSectorBound (1 / 100) 2 gK3 ∧
      (∀ i, gK3 (xEvalK3 i) = ξK3 i * xEvalK3 i ∧ xEvalK3 i ≠ 0) ∧
      ∃ lam2 : ℂ,
        Polynomial.aeval lam2 AgK3.charpoly = 0 ∧
        lam2 ≠ 0 ∧
        (∀ μ : ℂ, Polynomial.aeval μ AgK3.charpoly = 0 → μ ≠ 0 → μ.re ≤ lam2.re) ∧
        (1 / 100 : ℝ) ≤ |lam2.re| * (1 - 0) ^ 2 / 6 ∧
        (0 : ℝ) ≤ 1 - Real.sqrt ((1 / 100 : ℝ) * 6 / |lam2.re|) ∧
        (1 / 100 : ℝ) ≤ 3 * (1 - 0) ^ 2 / 6 ∧
        (1 / 100 : ℝ) ≤ (51 / 50 : ℝ) * (1 - 0) ^ 2 / 6 ∧
        0 < lam2.re := by
  let qTail : ℝ[X] :=
    Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (1046 / 1250 : ℝ) * Polynomial.X -
      Polynomial.C (12597 / 125000 : ℝ)
  let pCubic : ℝ[X] := Polynomial.X ^ 3 + qTail
  have hcubic_mn := monic_and_natDegree_X_pow_add
    (by dsimp [qTail]; compute_degree! : qTail.natDegree < 3)
  let a : Fin 3 → ℝ := ![-2, -1, 3 / 50]; let b : Fin 3 → ℝ := ![-1, 0, 1 / 10]
  obtain ⟨r, hr_mem, hr_root, hr_mono, hr_all⟩ := exists_roots_of_intervals hcubic_mn.1
    hcubic_mn.2 a b (fun i ↦ by fin_cases i <;> norm_num [a, b])
    (fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a, b] <;> norm_num)
    (fun i ↦ by
      fin_cases i
      · left; simp [qTail, a, b]; norm_num
      · right; simp [qTail, a, b]; norm_num
      · left; simp [qTail, a, b]; norm_num)
  have hpC_eq : Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C (1046 / 1250) * Polynomial.X - Polynomial.C (12597 / 125000) = pCubic := by
    simp [pCubic, qTail, add_sub_assoc, add_assoc]
  have hr2_lb : 3 / 50 < r 2 := (hr_mem 2).1
  have hr2_pos : 0 < r 2 := by linarith
  refine ⟨assumpNet_undirectedCycle3, fK3_assumpNonconv, fK3_unique_min, fK3_euclideanHessian,
    gK3_isSectorBound, gK3_eq_ξK3_mul, (r 2 : ℂ), ?_, Complex.ofReal_ne_zero.mpr hr2_pos.ne',
    ?_, ?_, ?_, by norm_num, by norm_num, by simpa using hr2_pos⟩
  · rw [agK3_charpoly, hpC_eq, map_mul, map_mul, aeval_ofReal_eq_zero (hr_root 2), mul_zero]
  · intro μ hμ hμ0
    rw [agK3_charpoly, hpC_eq, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hμ
    rcases hμ with (hX | hQ) | hC
    · exact absurd (by simpa using hX) hμ0
    · have hre := quad_lhp_of_pos (by simpa using hQ : μ ^ 2 + ((303 / 50 : ℝ) : ℂ) * μ + 9 = 0)
        (by norm_num) (by norm_num)
      simp only [Complex.ofReal_re]; linarith
    · obtain ⟨i, rfl⟩ := hr_all μ hC; simpa using hr_mono (Fin.le_last i)
  · simp only [Complex.ofReal_re, abs_of_pos hr2_pos]; linarith
  · simp only [Complex.ofReal_re, abs_of_pos hr2_pos]; exact sqrt_div_le_one hr2_pos (by linarith)

end SectorBoundRefutation

/-! ### 3. Purely Linear Channel Refutation (`theorem1_refuted_linearChannel`) -/

section LinearChannelRefutation

/-- Undirected 3-node path weight matrix `0 ↔ 1 ↔ 2`. -/
def WPath3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then (1 : ℝ) else 0
theorem WPath3_def : WPath3 = Matrix.of fun i j : Fin 3 ↦
    if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then (1 : ℝ) else 0 := by rfl
@[simp] theorem WPath3_apply (i j : Fin 3) : WPath3 i j =
    if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then (1 : ℝ) else 0 := by rfl

/-- Local quadratic cost functions on `WPath3` with Hessians `diag(-100, 51, 51)`. -/
noncomputable def fPath3 (i : Fin 3) (x : Fin 1 → ℝ) : ℝ :=
  (if i = 0 then (-50 : ℝ) else 51 / 2) * (x 0) ^ 2
theorem fPath3_def (i : Fin 3) (x : Fin 1 → ℝ) :
    fPath3 i x = (if i = 0 then (-50 : ℝ) else 51 / 2) * (x 0) ^ 2 := by rfl
@[simp] theorem fPath3_apply (i : Fin 3) (x : Fin 1 → ℝ) :
    fPath3 i x = (if i = 0 then (-50 : ℝ) else 51 / 2) * (x 0) ^ 2 := by rfl

/-- Constant local Hessian blocks `H_0 = [-100]`, `H_1 = [51]`, `H_2 = [51]` for `fPath3`. -/
def HPath3 (i : Fin 3) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ if i = 0 then (-100 : ℝ) else 51
theorem HPath3_def (i : Fin 3) :
    HPath3 i = Matrix.of fun _ _ ↦ if i = 0 then (-100 : ℝ) else 51 := by rfl
@[simp] theorem HPath3_apply (i : Fin 3) (a b : Fin 1) :
    HPath3 i a b = if i = 0 then (-100 : ℝ) else 51 := by rfl

/-- Linearized system matrix `AgPath3` on `WPath3` with linear channel `g = id`, `β = 0`. -/
noncomputable def AgPath3 (α : ℝ) :
    Matrix ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)) ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)) ℝ :=
  paperSystemMatrix WPath3 (hessianBlockDiag HPath3) (fun _ ↦ 1) α 0
theorem AgPath3_def (α : ℝ) :
    AgPath3 α = paperSystemMatrix WPath3 (hessianBlockDiag HPath3) (fun _ ↦ 1) α 0 := by rfl

private lemma WPath3_eq_of :
    WPath3 = Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 1], ![0, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [WPath3_apply]

/-- `WPath3` satisfies `AssumpNet`. -/
theorem assumpNet_WPath3 : AssumpNet WPath3 := by
  have hnn : WPath3.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [WPath3_apply]; split_ifs <;> norm_num
  have hsym : WPath3.IsSymm := ext fun i j ↦ by simp only [transpose_apply, WPath3_apply, or_comm]
  have h01 : WPath3.supportDigraph.Adj 0 1 := by rw [supportDigraph_adj, WPath3_eq_of]; norm_num
  have h10 : WPath3.supportDigraph.Adj 1 0 := by rw [supportDigraph_adj, WPath3_eq_of]; norm_num
  have h12 : WPath3.supportDigraph.Adj 1 2 := by rw [supportDigraph_adj, WPath3_eq_of]; norm_num
  have h21 : WPath3.supportDigraph.Adj 2 1 := by rw [supportDigraph_adj, WPath3_eq_of]; norm_num
  refine ⟨hnn, hsym.isWeightBalanced, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  exacts [.refl, .single h01, .tail (.single h01) h12, .single h10, .refl, .single h12,
    .tail (.single h21) h10, .single h21, .refl]

/-- Global cost formula for `fPath3`: `F(x) = (1 / 3) * (x 0) ^ 2`. -/
theorem fPath3_globalCost (x : Fin 1 → ℝ) : globalCost fPath3 x = (1 / 3 : ℝ) * (x 0) ^ 2 := by
  rw [globalCost_apply, Fin.sum_univ_three]
  simp only [fPath3_apply, Fin.isValue]; norm_num [Fintype.card_fin]; ring

/-- `0` is the unique global minimizer of `globalCost fPath3`. -/
theorem fPath3_unique_min (x : Fin 1 → ℝ) :
    globalCost fPath3 0 ≤ globalCost fPath3 x ∧
      (globalCost fPath3 x = globalCost fPath3 0 ↔ x = 0) :=
  quad1d_unique_min (by norm_num : (0 : ℝ) < 1 / 3) (b := 0) (F := globalCost fPath3)
    (fun y ↦ by rw [fPath3_globalCost, sub_zero]) x

/-- Constant coordinate Hessian of `fPath3 i` at every point `x`. -/
theorem fPath3_euclideanHessian (i : Fin 3) (x : Fin 1 → ℝ) :
    euclideanHessian (fPath3 i) x = HPath3 i := by
  rw [quad1d_euclideanHessian (if i = 0 then (-50 : ℝ) else 51 / 2) 0
    (by ext y; simp [fPath3_apply]) x]
  ext a b; fin_cases a; fin_cases b; by_cases hi : i = 0 <;> simp [HPath3_apply, hi] <;> norm_num

/-- `fPath3` satisfies `AssumpNonconv 51`. -/
theorem fPath3_assumpNonconv : AssumpNonconv 51 fPath3 := by
  refine assumpNonconv_of_constDiag (h := fun i ↦ if i = 0 then (-100 : ℝ) else 51)
    (fun i x ↦ ?_) (fun i ↦ by split_ifs <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
  rw [fPath3_euclideanHessian]; ext a b; fin_cases a; fin_cases b; simp [HPath3_apply]

/-- The identity map `id : ℝ → ℝ` satisfies `IsOddSignPreservingSectorBound 1 1`. -/
theorem id_isSectorBound : IsOddSignPreservingSectorBound 1 1 id where
  lower_pos := one_pos; lower_le_upper := le_rfl; odd x := by simp
  signPreserving _ hx := hx; monotone := monotone_id; sectorNonneg _ _ := ⟨by simp, by simp⟩

private lemma paperLaplacian_WPath3_eq :
    paperLaplacian WPath3 = Matrix.of ![![(-1 : ℝ), 1, 0], ![1, -2, 1], ![0, 1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [paperLaplacian_apply, outWeight_def, Fin.sum_univ_three, WPath3_eq_of]

/-- Characteristic polynomial of `paperLaplacian WPath3`: `X * (X + 1) * (X + 3)`. -/
theorem paperLaplacian_WPath3_charpoly :
    (paperLaplacian WPath3).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 3) := by
  rw [paperLaplacian_WPath3_eq, charpoly_fin3_factor _ 1 3] <;> norm_num

private lemma agPath3_charpoly_formula (α : ℝ) :
    (AgPath3 α).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 5 + Polynomial.C (2 * α + 8) * Polynomial.X ^ 4 +
          Polynomial.C (-7599 * α ^ 2 - 90 * α + 22) * Polynomial.X ^ 3 +
          Polynomial.C (-260100 * α ^ 3 - 25398 * α ^ 2 - 180 * α + 24) * Polynomial.X ^ 2 +
          Polynomial.C (-35598 * α ^ 2 + 16 * α + 9) * Polynomial.X + Polynomial.C (6 * α)) := by
  rw [AgPath3_def]
  have hH : HPath3 = fun i ↦ Matrix.of fun _ _ ↦ if i = 0 then (-100 : ℝ) else 51 := by
    ext i a b; simp [HPath3_apply]
  have hHdiag : (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (-100 : ℝ) else 51) =
      Matrix.of ![![(-100 : ℝ), 0, 0], ![0, 51, 0], ![0, 0, 51]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdiag1 : paperLaplacian WPath3 * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) =
      Matrix.of ![![(-1 : ℝ), 1, 0], ![1, -2, 1], ![0, 1, -1]] := by
    rw [Matrix.diagonal_one, Matrix.mul_one, paperLaplacian_WPath3_eq]
  rw [hH, charpoly_paperSystemMatrix_beta_zero]; dsimp only
  rw [hdiag1, hHdiag, det_fin_three]
  simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
  norm_num; simp only [Polynomial.C_ofNat]; ring

/-- Characteristic polynomial of `AgPath3 (19 / 1000)` at `β = 0`. -/
theorem agPath3_small_charpoly :
    (AgPath3 (19 / 1000)).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 5 + Polynomial.C (4019 / 500) * Polynomial.X ^ 4 +
          Polynomial.C (17546761 / 1000000) * Polynomial.X ^ 3 +
          Polynomial.C (96272961 / 10000000) * Polynomial.X ^ 2 -
          Polynomial.C (1773439 / 500000) * Polynomial.X + Polynomial.C (57 / 500)) := by
  rw [agPath3_charpoly_formula]; congr 1
  simp only [sub_eq_add_neg, ← Polynomial.C_neg, ← neg_mul]; norm_num

/-- Characteristic polynomial of `AgPath3 (19 / 500)` at `β = 0`. -/
theorem agPath3_big_charpoly :
    (AgPath3 (19 / 500)).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 5 + Polynomial.C (2019 / 250) * Polynomial.X ^ 4 +
          Polynomial.C (1901761 / 250000) * Polynomial.X ^ 3 -
          Polynomial.C (42233649 / 1250000) * Polynomial.X ^ 2 -
          Polynomial.C (5224439 / 125000) * Polynomial.X + Polynomial.C (57 / 250)) := by
  rw [agPath3_charpoly_formula]; congr 1
  simp only [sub_eq_add_neg, ← Polynomial.C_neg, ← neg_mul]; norm_num

/-- Linear-channel refutation of left-half-plane stability: on `WPath3` with `fPath3` and linear
channel `g = id`, `AgPath3 (19 / 1000)` already has a right-half-plane eigenvalue while satisfying
the Laplacian eigenvalue bound `19 / 1000 ≤ 1 / 51`, and `AgPath3 (19 / 500)` has a real
eigenvalue `0 < lam2.re` satisfying the admissible parameter bounds relative to `lam2`. -/
theorem theorem1_refuted_linearChannel :
    AssumpNet WPath3 ∧
      AssumpNonconv 51 fPath3 ∧
      (∀ x, globalCost fPath3 0 ≤ globalCost fPath3 x ∧
        (globalCost fPath3 x = globalCost fPath3 0 ↔ x = 0)) ∧
      (∀ i x, euclideanHessian (fPath3 i) x = HPath3 i) ∧
      IsOddSignPreservingSectorBound 1 1 id ∧
      ((19 / 1000 : ℝ) ≤ 1 * (1 - 0) ^ 2 / 51 ∧
        (0 : ℝ) ≤ 1 - Real.sqrt ((19 / 1000 : ℝ) * 51 / 1) ∧
        ∃ μ : ℂ, Polynomial.aeval μ (AgPath3 (19 / 1000)).charpoly = 0 ∧ 0 < μ.re) ∧
      ∃ lam2 : ℂ,
        Polynomial.aeval lam2 (AgPath3 (19 / 500)).charpoly = 0 ∧
        lam2 ≠ 0 ∧
        (∀ μ : ℂ, Polynomial.aeval μ (AgPath3 (19 / 500)).charpoly = 0 → μ ≠ 0 →
          μ.re ≤ lam2.re) ∧
        (19 / 500 : ℝ) ≤ |lam2.re| * (1 - 0) ^ 2 / 51 ∧
        (0 : ℝ) ≤ 1 - Real.sqrt ((19 / 500 : ℝ) * 51 / |lam2.re|) ∧
        0 < lam2.re := by
  let q1 : ℝ[X] :=
    Polynomial.X ^ 5 + Polynomial.C (4019 / 500) * Polynomial.X ^ 4 +
      Polynomial.C (17546761 / 1000000) * Polynomial.X ^ 3 +
      Polynomial.C (96272961 / 10000000) * Polynomial.X ^ 2 -
      Polynomial.C (1773439 / 500000) * Polynomial.X + Polynomial.C (57 / 500)
  let q2Tail : ℝ[X] :=
    Polynomial.C (2019 / 250 : ℝ) * Polynomial.X ^ 4 +
      Polynomial.C (1901761 / 250000 : ℝ) * Polynomial.X ^ 3 -
      Polynomial.C (42233649 / 1250000 : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C (5224439 / 125000 : ℝ) * Polynomial.X + Polynomial.C (57 / 250 : ℝ)
  let q2 : ℝ[X] := Polynomial.X ^ 5 + q2Tail
  obtain ⟨r0, hr0_mem, hr0_root⟩ := exists_root_Ioo (p := q1) (by norm_num : (0 : ℝ) < 1 / 10)
    (Or.inr ⟨by simp [q1], by simp [q1]; norm_num⟩)
  have hq2_mn := monic_and_natDegree_X_pow_add
    (by dsimp [q2Tail]; compute_degree! : q2Tail.natDegree < 5)
  let a : Fin 5 → ℝ := ![-7, -3, -2, 0, 97 / 50]; let b : Fin 5 → ℝ := ![-5, -2, -1, 1 / 100, 2]
  obtain ⟨r, hr_mem, hr_root, hr_mono, hr_all⟩ := exists_roots_of_intervals hq2_mn.1 hq2_mn.2
    a b (fun i ↦ by fin_cases i <;> norm_num [a, b])
    (fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a, b] <;> norm_num)
    (fun i ↦ by
      fin_cases i
      · left; simp [q2Tail, a, b]; norm_num
      · right; simp [q2Tail, a, b]; norm_num
      · left; simp [q2Tail, a, b]; norm_num
      · right; simp [q2Tail, a, b]; norm_num
      · left; simp [q2Tail, a, b]; norm_num)
  have hq2_eq : Polynomial.X ^ 5 + Polynomial.C (2019 / 250) * Polynomial.X ^ 4 +
      Polynomial.C (1901761 / 250000) * Polynomial.X ^ 3 -
      Polynomial.C (42233649 / 1250000) * Polynomial.X ^ 2 -
      Polynomial.C (5224439 / 125000) * Polynomial.X + Polynomial.C (57 / 250) = q2 := by
    simp [q2, q2Tail, add_sub_assoc, add_assoc]
  have hr4_lb : 97 / 50 < r 4 := (hr_mem 4).1
  have hr4_pos : 0 < r 4 := by linarith
  refine ⟨assumpNet_WPath3, fPath3_assumpNonconv, fPath3_unique_min, fPath3_euclideanHessian,
    id_isSectorBound, ⟨by norm_num, sqrt_div_le_one one_pos (by norm_num),
      (r0 : ℂ), ?_, by simpa using hr0_mem.1⟩,
    (r 4 : ℂ), ?_, Complex.ofReal_ne_zero.mpr hr4_pos.ne', ?_, ?_, ?_, by simpa using hr4_pos⟩
  · rw [agPath3_small_charpoly, map_mul]
    exact mul_eq_zero_of_right _ (by simpa [q1] using aeval_ofReal_eq_zero hr0_root)
  · rw [agPath3_big_charpoly, hq2_eq, map_mul, aeval_ofReal_eq_zero (hr_root 4), mul_zero]
  · intro μ hμ hμ0
    rw [agPath3_big_charpoly, hq2_eq, map_mul, mul_eq_zero] at hμ
    rcases hμ with hX | hQ
    · exact absurd (by simpa using hX) hμ0
    · obtain ⟨i, rfl⟩ := hr_all μ hQ; simpa using hr_mono (Fin.le_last i)
  · simp only [Complex.ofReal_re, abs_of_pos hr4_pos]; linarith
  · simp only [Complex.ofReal_re, abs_of_pos hr4_pos]; exact sqrt_div_le_one hr4_pos (by linarith)

end LinearChannelRefutation

/-! ### 4. Algorithm 1 `z(0) = 0` Non-Convergence (`theorem1_refuted_convergence_zeroInit`) -/

section ZeroInitRefutation

/-- 2-node complete undirected graph weight matrix. -/
def WTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℝ) else 0
theorem WTwo_def : WTwo = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0 := by rfl
@[simp] theorem WTwo_apply (i j : Fin 2) :
    WTwo i j = if i ≠ j then (1 : ℝ) else 0 := by rfl

/-- Strongly convex 2-node quadratic cost `(1 / 2) * (x 0 - 1)^2` uniquely minimized at `1`. -/
noncomputable def fTwo (_ : Fin 2) (x : Fin 1 → ℝ) : ℝ := (1 / 2 : ℝ) * (x 0 - 1) ^ 2
theorem fTwo_def (i : Fin 2) (x : Fin 1 → ℝ) :
    fTwo i x = (1 / 2 : ℝ) * (x 0 - 1) ^ 2 := by rfl
@[simp] theorem fTwo_apply (i : Fin 2) (x : Fin 1 → ℝ) :
    fTwo i x = (1 / 2 : ℝ) * (x 0 - 1) ^ 2 := by rfl

/-- Constant local Hessian blocks `H_i = [1]` for `fTwo`. -/
def HTwo (_ : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ := 1
theorem HTwo_def (i : Fin 2) : HTwo i = 1 := by rfl
@[simp] theorem HTwo_apply (i : Fin 2) (a b : Fin 1) : HTwo i a b = 1 := by
  fin_cases a; fin_cases b; simp [HTwo_def]

/-- Linearized system matrix `AgTwo` on `WTwo` with `g = id`, `α = 1 / 2`, `β = 0`. -/
noncomputable def AgTwo :
    Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ :=
  paperSystemMatrix WTwo (hessianBlockDiag HTwo) (fun _ ↦ 1) (1 / 2) 0
theorem AgTwo_def :
    AgTwo = paperSystemMatrix WTwo (hessianBlockDiag HTwo) (fun _ ↦ 1) (1 / 2) 0 := by rfl

/-- `WTwo` satisfies `AssumpNet`. -/
theorem assumpNet_WTwo : AssumpNet WTwo := by
  have hnn : WTwo.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [WTwo_apply]; split_ifs <;> norm_num
  have hsym : WTwo.IsSymm := ext fun i j ↦ by simp only [transpose_apply, WTwo_apply, ne_comm]
  exact ⟨hnn, hsym.isWeightBalanced, fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact .refl
    · exact .single (by simp [WTwo_apply, hij])⟩

/-- Global cost formula for `fTwo`: `F(x) = (1 / 2) * (x 0 - 1) ^ 2`. -/
theorem fTwo_globalCost (x : Fin 1 → ℝ) : globalCost fTwo x = (1 / 2 : ℝ) * (x 0 - 1) ^ 2 := by
  rw [globalCost_apply, Fin.sum_univ_two]; simp only [fTwo_apply]; norm_num [Fintype.card_fin]

/-- `fun _ ↦ 1` is the unique global minimizer of `globalCost fTwo`. -/
theorem fTwo_unique_min (x : Fin 1 → ℝ) :
    globalCost fTwo (fun _ ↦ 1) ≤ globalCost fTwo x ∧
      (globalCost fTwo x = globalCost fTwo (fun _ ↦ 1) ↔ x = fun _ ↦ 1) :=
  quad1d_unique_min (by norm_num : (0 : ℝ) < 1 / 2) fTwo_globalCost x

/-- Constant coordinate Hessian of `fTwo i` at every point `x`. -/
theorem fTwo_euclideanHessian (i : Fin 2) (x : Fin 1 → ℝ) :
    euclideanHessian (fTwo i) x = HTwo i := by
  rw [quad1d_euclideanHessian (1 / 2 : ℝ) 1 (by ext y; simp [fTwo_apply]) x]
  ext a b; fin_cases a; fin_cases b; simp [HTwo_apply]

/-- `fTwo` satisfies `AssumpNonconv 1`. -/
theorem fTwo_assumpNonconv : AssumpNonconv 1 fTwo := by
  refine assumpNonconv_of_constDiag (h := fun _ ↦ (1 : ℝ)) (fun i x ↦ ?_) (fun _ ↦ le_rfl)
    (by rw [Fin.sum_univ_two]; norm_num)
  rw [fTwo_euclideanHessian]; ext a b; fin_cases a; fin_cases b; simp [HTwo_apply]

private lemma paperLaplacian_WTwo_eq :
    paperLaplacian WTwo = Matrix.of ![![(-1 : ℝ), 1], ![1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [paperLaplacian_apply, outWeight_def, Fin.sum_univ_two, WTwo_apply]

/-- Characteristic polynomial of `AgTwo` at `α = 1 / 2`, `β = 0`. -/
theorem agTwo_charpoly :
    AgTwo.charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (1 / 2)) *
        (Polynomial.X ^ 2 + Polynomial.C (9 / 2) * Polynomial.X + Polynomial.C 4) := by
  rw [AgTwo_def]
  have hH2 : HTwo = fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ) := by ext i a b; simp [HTwo_apply]
  rw [hH2, charpoly_paperSystemMatrix_beta_zero]; dsimp only
  have h1mat : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![(1 : ℝ), 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.diagonal_one, Matrix.mul_one, paperLaplacian_WTwo_eq, h1mat, det_fin_two]
  simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  simp_rw [poly_C_eq_smul]; ring_nf
  simp only [poly_ofNat_eq_smul, mul_smul_comm, smul_pow, one_pow, mul_one]; module

/-- Convergence refutation for initialization `z(0) = 0`: on `WTwo` with strongly convex costs
`fTwo` (unique minimum at `1`) and linear channel `g = id`, `AgTwo` has one simple zero
eigenvalue and all other eigenvalues in the open left half-plane satisfying the parameter bounds,
yet the constant trajectory `x ≡ 0`, `z ≡ 0` solves `IsHbnpGtTraj` with `z 0 = 0` and fails to
converge to `1`. -/
theorem theorem1_refuted_convergence_zeroInit :
    AssumpNet WTwo ∧
      AssumpNonconv 1 fTwo ∧
      IsOddSignPreservingSectorBound 1 1 id ∧
      (∀ x, globalCost fTwo (fun _ ↦ 1) ≤ globalCost fTwo x ∧
        (globalCost fTwo x = globalCost fTwo (fun _ ↦ 1) ↔ x = fun _ ↦ 1)) ∧
      (let lam2 : ℂ := -(1 / 2 : ℂ)
      Polynomial.aeval lam2 AgTwo.charpoly = 0 ∧
        lam2 ≠ 0 ∧
        (∀ μ : ℂ, Polynomial.aeval μ AgTwo.charpoly = 0 → μ ≠ 0 →
          μ.re ≤ lam2.re ∧ μ.re < 0) ∧
        (1 / 2 : ℝ) ≤ |lam2.re| * (1 - 0) ^ 2 / 1 ∧
        (0 : ℝ) ≤ 1 - Real.sqrt ((1 / 2 : ℝ) * 1 / |lam2.re|)) ∧
      ∃ x z x' z' gradDot : ℝ → Fin 2 → Fin 1 → ℝ,
        IsHbnpGtTraj WTwo id fTwo (1 / 2) 0 x z x' z' gradDot ∧
        z 0 = 0 ∧
        ¬ Filter.Tendsto x Filter.atTop (nhds (fun _ _ ↦ 1)) := by
  let lam2 : ℂ := -(1 / 2 : ℂ)
  have hspec : ∀ μ : ℂ, Polynomial.aeval μ AgTwo.charpoly = 0 → μ ≠ 0 →
      μ.re ≤ lam2.re ∧ μ.re < 0 := by
    intro μ hμ hμ0
    rw [agTwo_charpoly, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hμ
    rcases hμ with (hX | hLin) | hQuad
    · exact absurd (by simpa using hX) hμ0
    · have hμ_eq : μ = -(1 / 2 : ℂ) := eq_neg_of_add_eq_zero_left (by simpa using hLin)
      subst hμ_eq; simp [lam2]
    · have hq : μ ^ 2 + (9 / 2 : ℂ) * μ + (4 : ℂ) = 0 := by simpa using hQuad
      have hz : (μ + (1 / 2 : ℝ)) ^ 2 + ((7 / 2 : ℝ) : ℂ) * (μ + (1 / 2 : ℝ)) +
          ((2 : ℝ) : ℂ) = 0 := by
        rw [show (μ + (1 / 2 : ℝ)) ^ 2 + ((7 / 2 : ℝ) : ℂ) * (μ + (1 / 2 : ℝ)) +
            ((2 : ℝ) : ℂ) = μ ^ 2 + (9 / 2 : ℂ) * μ + 4 by push_cast; ring, hq]
      have hzre := quad_lhp_of_pos hz (by norm_num) (by norm_num)
      have hlam2_re : lam2.re = -1 / 2 := by norm_num [lam2]
      simp only [Complex.add_re, Complex.ofReal_re] at hzre
      exact ⟨by linarith, by linarith⟩
  refine ⟨assumpNet_WTwo, fTwo_assumpNonconv, id_isSectorBound, fTwo_unique_min,
    ⟨by rw [agTwo_charpoly]; simp, by norm_num [lam2], hspec,
      by norm_num [lam2], by norm_num [lam2]⟩, ?_⟩
  let zf : ℝ → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  refine ⟨zf, zf, zf, zf, zf, ⟨fun t _ _ ↦ hasDerivAt_const t 0, fun t _ _ ↦ hasDerivAt_const t 0,
    fun t i k ↦ by
      change HasDerivAt (fun _ : ℝ ↦ euclideanGrad (fTwo i) 0 k) 0 t
      exact hasDerivAt_const t _,
    fun t i k ↦ by simp [zf], fun t i k ↦ by simp [zf]⟩, rfl, fun htend ↦ by
    have h01 := congrFun (congrFun (tendsto_const_nhds_iff.mp htend) 0) 0; norm_num at h01⟩

end ZeroInitRefutation

end

end Papers.arxiv_2506_22855
