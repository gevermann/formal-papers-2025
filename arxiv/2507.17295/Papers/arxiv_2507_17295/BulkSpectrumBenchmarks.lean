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

public import Papers.arxiv_2507_17295.BulkSpectrumCriterion

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2507_17295.BlochFourier

/-!
# Full $8 \times 8$ Bulk Benchmarks, Eq. (S20) Counterexamples & Common-Offset Obstructions

Companion to `BulkSpectrumCriterion` (`arxiv_v3.tex`, standard Lean axioms): positive
benchmarks (203, 977–1156), Eq. (S20) `erratum_eq_S4_*`, and line 201 `erratum_footnote_3_*`.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

section PolynomialAndDetHelpers

private lemma exists_root_of_poly_sign_change (P : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : P.eval a < 0 ∧ 0 < P.eval b ∨ 0 < P.eval a ∧ P.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, P.IsRoot x := by
  have fin {x} (hx : x ∈ Set.Icc a b) (hx0 : P.eval x = 0) (hpa : P.eval a ≠ 0)
      (hpb : P.eval b ≠ 0) : ∃ y ∈ Set.Ioo a b, P.IsRoot y :=
    ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hpa (h ▸ hx0), lt_of_le_of_ne hx.2 fun h ↦ hpb (h ▸ hx0)⟩, hx0⟩
  rcases ha with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab P.continuous.continuousOn ⟨ha0.le, hb0.le⟩
    exact fin hx hx0 ha0.ne hb0.ne'
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hab P.continuous.continuousOn ⟨hb0.le, ha0.le⟩
    exact fin hx hx0 ha0.ne' hb0.ne

private lemma monic_deg4_eq_of_eval_finset {𝔽 : Type*} [Field 𝔽]
    {Q₁ Q₂ : Polynomial 𝔽} (hm₁ : Q₁.Monic) (hm₂ : Q₂.Monic) (hd₁ : Q₁.natDegree = 4)
    (hd₂ : Q₂.natDegree = 4) {S : Finset 𝔽} (hcard : S.card = 4)
    (hev : ∀ z ∈ S, Q₁.eval z = Q₂.eval z) : Q₁ = Q₂ := by
  classical
  by_contra hne
  have hsub_ne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hd_eq : Q₁.degree = Q₂.degree := by
    rw [Polynomial.degree_eq_natDegree hm₁.ne_zero, Polynomial.degree_eq_natDegree hm₂.ne_zero, hd₁,
      hd₂]
  have hnat_lt : (Q₁ - Q₂).natDegree < 4 := (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr <|
    (Polynomial.degree_sub_lt_left hd_eq hm₁.ne_zero (by rw [hm₁.leadingCoeff, hm₂.leadingCoeff]))
      |>.trans_eq (by rw [Polynomial.degree_eq_natDegree hm₁.ne_zero, hd₁])
  have hcard_le : S.card ≤ (Q₁ - Q₂).roots.card := by
    refine le_trans (Finset.card_le_card (t := (Q₁ - Q₂).roots.toFinset) fun z hz ↦ ?_)
      (Multiset.toFinset_card_le _)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]; exact hev z hz
  have hroots_le := Polynomial.card_roots' (Q₁ - Q₂); omega

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_insert_of_notMem (by simp [hcd]),
    Finset.card_singleton]

private def quarticDisc (a b c d : ℝ) : ℝ :=
  256 * d ^ 3 - 192 * a * c * d ^ 2 - 128 * b ^ 2 * d ^ 2 + 144 * a ^ 2 * b * d ^ 2 -
    27 * a ^ 4 * d ^ 2 + 144 * b * c ^ 2 * d - 6 * a ^ 2 * c ^ 2 * d - 80 * a * b ^ 2 * c * d +
    18 * a ^ 3 * b * c * d + 16 * b ^ 4 * d - 4 * a ^ 2 * b ^ 3 * d - 27 * c ^ 4 +
    18 * a * b * c ^ 3 - 4 * a ^ 3 * c ^ 3 - 4 * b ^ 3 * c ^ 2 + a ^ 2 * b ^ 2 * c ^ 2

private lemma exists_nonreal_root_of_even_quartic_disc_neg {P : Polynomial ℂ} {a b c d : ℝ}
    (hP : P = ((Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 3 +
      Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X +
      Polynomial.C d).map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2))
    (hdisc : quarticDisc a b c d < 0) : ∃ E : ℂ, P.IsRoot E ∧ E.im ≠ 0 := by
  by_contra hreal; push Not at hreal
  let p : Polynomial ℝ := Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 3 +
    Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d
  let pC : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hpm : p.Monic := by dsimp only [p]; monicity!
  have hpCm : pC.Monic := hpm.map (algebraMap ℝ ℂ)
  have hpCd : pC.natDegree = 4 := by
    dsimp only [pC]; rw [hpm.natDegree_map]; dsimp only [p]; compute_degree!
  have hroots_real : ∀ z ∈ pC.roots, z.im = 0 := fun z hz ↦ by
    obtain ⟨E, hE⟩ := IsAlgClosed.isSquare z
    have hPE : P.IsRoot E := by
      rw [hP, Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
        sq, ← hE]; exact (Polynomial.isRoot_of_mem_roots hz).eq_zero
    rw [hE, Complex.mul_im, hreal E hPE]; ring
  have hsp : pC.Splits := IsAlgClosed.splits pC
  obtain ⟨l, hl⟩ := Quotient.exists_rep pC.roots
  obtain ⟨z₁, z₂, z₃, z₄, rfl⟩ := List.length_eq_four.mp
    (by simpa [← hl] using (hsp.natDegree_eq_card_roots.symm.trans hpCd))
  have hz : ∀ z ∈ [z₁, z₂, z₃, z₄], ((z.re : ℝ) : ℂ) = z := fun z hz ↦
    Complex.ext rfl (hroots_real z (by rw [← hl]; exact Multiset.mem_coe.mpr hz)).symm
  let r₁ := z₁.re; let r₂ := z₂.re; let r₃ := z₃.re; let r₄ := z₄.re
  have hfacC : pC = ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄)).map
        (algebraMap ℝ ℂ) := by
    have hpr := hsp.eq_prod_roots; rw [hpCm.leadingCoeff, map_one, one_mul, ← hl] at hpr
    simpa [r₁, r₂, r₃, r₄, hz z₁ (by simp), hz z₂ (by simp), hz z₃ (by simp),
      hz z₄ (by simp), mul_assoc] using hpr
  have hfac := Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hfacC
  rw [show (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄) =
      Polynomial.X ^ 4 + Polynomial.C (-(r₁ + r₂ + r₃ + r₄)) * Polynomial.X ^ 3 +
        Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) *
          Polynomial.X ^ 2 + Polynomial.C (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ +
          r₂ * r₃ * r₄)) * Polynomial.X + Polynomial.C (r₁ * r₂ * r₃ * r₄) by
      apply Polynomial.funext; intro t; simp; ring] at hfac
  have hc (k : ℕ) := congrArg (fun q : Polynomial ℝ ↦ q.coeff k) hfac
  simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc
  have ha : a = -(r₁ + r₂ + r₃ + r₄) := by have h := hc 3; norm_num at h; linarith
  have hb : b = r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄ := by
    have h := hc 2; norm_num at h; linarith
  have hc1 : c = -(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) := by
    have h := hc 1; norm_num at h; linarith
  have hd : d = r₁ * r₂ * r₃ * r₄ := by have h := hc 0; norm_num at h; linarith
  have hdisc_sq : quarticDisc a b c d = ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) *
      (r₂ - r₄) * (r₃ - r₄)) ^ 2 := by rw [ha, hb, hc1, hd, quarticDisc]; ring
  linarith [sq_nonneg ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄))]

private lemma matrix4_charpoly_eq_of_eval (K : Matrix (Fin 4) (Fin 4) ℂ) (P : Polynomial ℝ)
    (hPm : P.Monic) (hPd : P.natDegree = 4) (hev : ∀ z : ℝ, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 →
      (Matrix.scalar (Fin 4) (z : ℂ) - K).det = ((P.eval z : ℝ) : ℂ)) :
    K.charpoly = P.map (algebraMap ℝ ℂ) := by
  classical
  refine monic_deg4_eq_of_eval_finset (Matrix.charpoly_monic K) (hPm.map _)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) (by rw [hPm.natDegree_map, hPd])
    (S := {(0 : ℂ), 1, 2, 3}) (card_four_of_ne (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)) fun z hz ↦ ?_
  have hev' (x : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) :
      K.charpoly.eval (x : ℂ) = (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) := by
    rw [Matrix.eval_charpoly, hev x hx, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
  exacts [by simpa using hev' 0 (by simp), by simpa using hev' 1 (by simp),
    by simpa using hev' 2 (by simp), by simpa using hev' 3 (by simp)]

private def cxOf (z : ℂ) : ℝ × ℝ := (z.re, z.im)
private def cadd (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 + b.1, a.2 + b.2)
private def csub (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 - b.1, a.2 - b.2)
private def cmul (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def cdet2 (a b c d : ℝ × ℝ) : ℝ × ℝ := csub (cmul a d) (cmul b c)
private def cx (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private def cxDet4Mat (M : Matrix (Fin 4) (Fin 4) ℂ) : ℝ × ℝ :=
  let c (i j : Fin 4) := cxOf (M i j)
  let t (j₁ j₂ l₁ l₂ : Fin 4) :=
    cmul (cdet2 (c 0 j₁) (c 0 j₂) (c 1 j₁) (c 1 j₂))
      (cdet2 (c 2 l₁) (c 2 l₂) (c 3 l₁) (c 3 l₂))
  cadd (csub (cadd (cadd (csub (t 0 1 2 3) (t 0 2 1 3)) (t 0 3 1 2)) (t 1 2 0 3)) (t 1 3 0 2))
    (t 2 3 0 1)

private lemma det_fin4_2x2 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - (M 0 0 * M 1 2 -
      M 0 2 * M 1 0) * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + (M 0 0 * M 1 3 - M 0 3 * M 1 0) *
      (M 2 1 * M 3 2 - M 2 2 * M 3 1) + (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (M 2 0 * M 3 3 -
      M 2 3 * M 3 0) - (M 0 1 * M 1 3 - M 0 3 * M 1 1) * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
      (M 0 2 * M 1 3 - M 0 3 * M 1 2) * (M 2 0 * M 3 1 - M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
    Nat.reduceAdd]; ring

private lemma det_fin4_eq_cx_of (M : Matrix (Fin 4) (Fin 4) ℂ) (r i : ℝ)
    (h : cxDet4Mat M = (r, i)) : M.det = (r : ℂ) + (i : ℂ) * Complex.I := by
  have hcx : M.det = cx (cxDet4Mat M) := by
    rw [det_fin4_2x2]; simp only [cx, cxDet4Mat, cxOf, cadd, csub, cmul, cdet2, Complex.ext_iff,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> ring
  rw [hcx, h]; rfl

end PolynomialAndDetHelpers

/-! ### Section 1: Positive Benchmarks & Eq. (S20) Counterexamples on $8 \times 8$ Bloch -/
section EightByEightBenchmarks

private def bipartiteEquiv : Fin 8 ≃ (Fin 4 ⊕ Fin 4) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1 | 3 => .inl 1 | 4 => .inl 2 | 5 => .inr 2
        | 6 => .inr 3 | 7 => .inl 3
  invFun | .inl 0 => 0 | .inl 1 => 3 | .inl 2 => 4 | .inl 3 => 7 | .inr 0 => 1 | .inr 1 => 2
         | .inr 2 => 5 | .inr 3 => 6
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by rcases a with a | a <;> fin_cases a <;> rfl

private noncomputable def piDivTwoKernel (γ μ ν : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![((-γ ^ 2 + μ ^ 2 + ν ^ 2 + 5 : ℝ) : ℂ) + 2 * Complex.I * γ, ((2 * μ : ℝ) : ℂ) -
       2 * Complex.I * μ, ((2 * μ * ν : ℝ) : ℂ), ((2 * γ * ν + 2 * ν : ℝ) : ℂ) -
       2 * Complex.I * ν;
     ((2 * μ : ℝ) : ℂ) + 2 * Complex.I * μ, ((-γ ^ 2 + μ ^ 2 + ν ^ 2 + 1 : ℝ) : ℂ) -
       2 * Complex.I * γ, ((2 * γ * ν + 2 * ν : ℝ) : ℂ) + 2 * Complex.I * ν,
       ((2 * μ * ν : ℝ) : ℂ);
     ((2 * μ * ν : ℝ) : ℂ), ((-2 * γ * ν + 2 * ν : ℝ) : ℂ) - 2 * Complex.I * ν,
       ((-γ ^ 2 + μ ^ 2 + ν ^ 2 + 5 : ℝ) : ℂ) - 2 * Complex.I * γ, ((2 * μ : ℝ) : ℂ) -
       2 * Complex.I * μ;
     ((-2 * γ * ν + 2 * ν : ℝ) : ℂ) + 2 * Complex.I * ν, ((2 * μ * ν : ℝ) : ℂ),
       ((2 * μ : ℝ) : ℂ) + 2 * Complex.I * μ, ((-γ ^ 2 + μ ^ 2 + ν ^ 2 + 1 : ℝ) : ℂ) +
       2 * Complex.I * γ]

private lemma stackedQshBlochHam_pi_div_two_zero_charpoly_eq_kernel (γ μ ν : ℝ) :
    (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) μ ν).charpoly =
      (piDivTwoKernel γ μ ν).charpoly.comp (Polynomial.X ^ 2) := by
  set H := stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) μ ν
  let U : Matrix (Fin 4) (Fin 4) ℂ :=
    !![(2 + γ : ℂ) - Complex.I, (μ : ℂ), 0, (ν : ℂ); (μ : ℂ), (γ : ℂ) + Complex.I, (ν : ℂ), 0;
       0, (ν : ℂ), (2 - γ : ℂ) - Complex.I, (μ : ℂ); (ν : ℂ), 0, (μ : ℂ), (-γ : ℂ) + Complex.I]
  let V : Matrix (Fin 4) (Fin 4) ℂ :=
    !![(2 - γ : ℂ) + Complex.I, (μ : ℂ), 0, (ν : ℂ); (μ : ℂ), (-γ : ℂ) - Complex.I, (ν : ℂ), 0;
       0, (ν : ℂ), (2 + γ : ℂ) + Complex.I, (μ : ℂ); (ν : ℂ), 0, (μ : ℂ), (γ : ℂ) - Complex.I]
  have hblk : Matrix.reindex bipartiteEquiv bipartiteEquiv H = Matrix.fromBlocks 0 U V 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [H, bipartiteEquiv, stackedQshBlochHam_apply, stackCopyIdx_def, stackQshIdx_def,
        stackChernIdx_def, stackSpinIdx_def, qshBlochHam_apply, qshLayerIdx_def, qshSpinIdx_def,
        U, V, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] <;> ring
  have hUV : U * V = piDivTwoKernel γ μ ν := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, piDivTwoKernel, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) (fun a b h ↦ by simpa using h) fun n ↦ ?_)
  let z : ℂ := ((n + 1 : ℕ) : ℂ); have hz_ne : z ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  change H.charpoly.eval z = ((piDivTwoKernel γ μ ν).charpoly.comp (Polynomial.X ^ 2)).eval z
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Matrix.eval_charpoly,
    Matrix.eval_charpoly, ← Matrix.det_reindex_self bipartiteEquiv]
  have hre : Matrix.reindex bipartiteEquiv bipartiteEquiv (Matrix.scalar (Fin 8) z - H) =
      Matrix.fromBlocks (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (-U) (-V) (z • 1) := by
    rw [show Matrix.reindex bipartiteEquiv bipartiteEquiv (Matrix.scalar (Fin 8) z - H) =
      Matrix.reindex bipartiteEquiv bipartiteEquiv (Matrix.scalar (Fin 8) z) -
        Matrix.reindex bipartiteEquiv bipartiteEquiv H from rfl, hblk]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have hmul : Matrix.fromBlocks (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (-U) (-V) (z • 1) *
      Matrix.fromBlocks (z • 1) 0 V 1 =
      Matrix.fromBlocks (z ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - U * V) (-U) 0 (z • 1) := by
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, zero_add, neg_zero, neg_mul, smul_smul, sq,
      sub_eq_add_neg, neg_add_cancel]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one] at hdet
  rw [hre, mul_right_cancel₀ (by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_ne_zero 4 hz_ne) hdet, hUV]
  congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

private lemma piDivTwoKernel_benchmark_det_eval (γ z : ℝ) :
    (Matrix.scalar (Fin 4) (z : ℂ) - piDivTwoKernel γ (1 / 2) (1 / 2)).det =
      ((z ^ 4 + (4 * γ ^ 2 - 14) * z ^ 3 + (6 * γ ^ 4 - 32 * γ ^ 2 + 57) * z ^ 2 +
        (4 * γ ^ 6 - 22 * γ ^ 4 + 60 * γ ^ 2 - 64) * z +
        (γ ^ 8 - 4 * γ ^ 6 + 12 * γ ^ 4 + 32 * γ ^ 2 + 20) : ℝ) : ℂ) := by
  let A := Matrix.scalar (Fin 4) (z : ℂ) - piDivTwoKernel γ (1 / 2) (1 / 2)
  have m1 : A 0 0 * A 1 1 - A 0 1 * A 1 0 =
      ((γ ^ 4 + 2 * γ ^ 2 * z - 3 * γ ^ 2 + z ^ 2 - 7 * z + 25 / 4 : ℝ) : ℂ) - 8 * Complex.I * γ ∧
      A 2 2 * A 3 3 - A 2 3 * A 3 2 =
      ((γ ^ 4 + 2 * γ ^ 2 * z - 3 * γ ^ 2 + z ^ 2 - 7 * z + 25 / 4 : ℝ) : ℂ) + 8 * Complex.I * γ ∧
      A 0 0 * A 1 2 - A 0 2 * A 1 0 = ((-γ ^ 3 - γ ^ 2 - γ * z + 7 / 2 * γ - z + 5 : ℝ) : ℂ) +
        ((γ ^ 2 + 2 * γ - z + 5 : ℝ) : ℂ) * Complex.I ∧
      A 2 1 * A 3 3 - A 2 3 * A 3 1 = ((γ ^ 3 - γ ^ 2 + γ * z + γ / 2 - z + 1 : ℝ) : ℂ) +
        ((-γ ^ 2 + 2 * γ + z - 1 : ℝ) : ℂ) * Complex.I := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Complex.ext <;> (simp [A, piDivTwoKernel,
      Matrix.scalar_apply, -Complex.ofReal_pow, Complex.re_ofNat, Complex.im_ofNat]; ring))
  have m2a : A 0 0 * A 1 3 - A 0 3 * A 1 0 = ((-γ ^ 2 / 2 - γ - z / 2 + 3 / 4 : ℝ) : ℂ) ∧
      A 2 1 * A 3 2 - A 2 2 * A 3 1 = ((γ ^ 2 / 2 - γ + z / 2 - 3 / 4 : ℝ) : ℂ) ∧
      A 0 1 * A 1 2 - A 0 2 * A 1 1 = ((γ ^ 2 / 2 + γ + z / 2 + 5 / 4 : ℝ) : ℂ) ∧
      A 2 0 * A 3 3 - A 2 3 * A 3 0 = ((-γ ^ 2 / 2 + γ - z / 2 - 5 / 4 : ℝ) : ℂ) ∧
      A 0 1 * A 1 3 - A 0 3 * A 1 1 = ((γ ^ 3 + γ ^ 2 + γ * z + γ / 2 + z - 1 : ℝ) : ℂ) +
        ((γ ^ 2 + 2 * γ - z + 1 : ℝ) : ℂ) * Complex.I ∧
      A 2 0 * A 3 2 - A 2 2 * A 3 0 = ((-γ ^ 3 + γ ^ 2 - γ * z + 7 / 2 * γ + z - 5 : ℝ) : ℂ) +
        ((-γ ^ 2 + 2 * γ + z - 5 : ℝ) : ℂ) * Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
      simp [A, piDivTwoKernel, Matrix.scalar_apply, -Complex.ofReal_pow, Complex.re_ofNat,
        Complex.im_ofNat] <;> ring
  have m2b : A 0 2 * A 1 3 - A 0 3 * A 1 2 = ((-γ ^ 2 - 2 * γ - 7 / 4 : ℝ) : ℂ) ∧
      A 2 0 * A 3 1 - A 2 1 * A 3 0 = ((-γ ^ 2 + 2 * γ - 7 / 4 : ℝ) : ℂ) := by
    refine ⟨?_, ?_⟩ <;> {
      apply Complex.ext
      · simp [A, piDivTwoKernel, Matrix.scalar_apply, -Complex.ofReal_pow, Complex.re_ofNat,
          Complex.im_ofNat]; ring
      · simp [A, piDivTwoKernel, Matrix.scalar_apply, -Complex.ofReal_pow, Complex.re_ofNat,
          Complex.im_ofNat] }
  change A.det = _
  rw [det_fin4_2x2, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2, m2a.1, m2a.2.1, m2a.2.2.1, m2a.2.2.2.1,
    m2a.2.2.2.2.1, m2a.2.2.2.2.2, m2b.1, m2b.2]
  ring_nf; simp only [Complex.I_sq]; push_cast; ring

/-- **Sharp Repaired Positive Bulk-Reality Theorem at $\mathbf{k}^\star = (\pi / 2, 0)$
(Supp. Mat. Sec. S1, `arxiv_v3.tex:977–1156`)**: for $\mu = \nu = 1/2, m_i = 1$, all eigenvalues are
real whenever $|\gamma| \le 3 / 20$. -/
theorem stackedQshBlochHam_pi_div_two_zero_real_of_gamma_le {γ : ℝ} (hγ : |γ| ≤ 3 / 20) :
    ∀ E : ℂ,
      (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) (1 / 2) (1 / 2)).charpoly.IsRoot E →
      E.im = 0 := by
  intro E hE; let u : ℝ := γ ^ 2
  let P : Polynomial ℝ := Polynomial.X ^ 4 + Polynomial.C (4 * u - 14) * Polynomial.X ^ 3 +
    Polynomial.C (6 * u ^ 2 - 32 * u + 57) * Polynomial.X ^ 2 +
    Polynomial.C (4 * u ^ 3 - 22 * u ^ 2 + 60 * u - 64) * Polynomial.X +
    Polynomial.C (u ^ 4 - 4 * u ^ 3 + 12 * u ^ 2 + 32 * u + 20)
  have hPm : P.Monic := by dsimp only [P]; monicity!
  have hPd : P.natDegree = 4 := by dsimp only [P]; compute_degree!
  have hKe : (P.map (algebraMap ℝ ℂ)).eval (E ^ 2) = 0 := by
    have hKcp : (piDivTwoKernel γ (1 / 2) (1 / 2)).charpoly = P.map (algebraMap ℝ ℂ) := by
      refine matrix4_charpoly_eq_of_eval _ P hPm hPd fun z _ ↦ ?_
      rw [piDivTwoKernel_benchmark_det_eval]; congr 1; simp [P, u]; ring
    rwa [Polynomial.IsRoot.def, stackedQshBlochHam_pi_div_two_zero_charpoly_eq_kernel, hKcp,
      Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hE
  have hu_nn : 0 ≤ u := sq_nonneg γ
  have hu_le : u ≤ 9 / 400 := by have := abs_le.mp hγ; dsimp only [u]; nlinarith
  have hup (k : ℕ) : 0 ≤ u ^ k := pow_nonneg hu_nn k
  have hev (x : ℝ) : P.eval x = x ^ 4 + (4 * u - 14) * x ^ 3 + (6 * u ^ 2 - 32 * u + 57) * x ^ 2 +
      (4 * u ^ 3 - 22 * u ^ 2 + 60 * u - 64) * x +
      (u ^ 4 - 4 * u ^ 3 + 12 * u ^ 2 + 32 * u + 20) := by simp [P]
  have hp0 : 0 < P.eval 0 := by rw [hev]; nlinarith [hup 2, hup 3, hup 4]
  have hp34 : P.eval (3 / 4) < 0 := by
    rw [hev]; linarith [hup 2, hup 4, show u ^ 4 ≤ u ^ 3 by nlinarith [hup 3]]
  have hp2 : 0 < P.eval 2 := by
    rw [hev]; linarith [hup 3, hup 4, show u ^ 2 ≤ 9 / 400 * u by nlinarith]
  have hp6 : P.eval 6 < 0 := by
    rw [hev]; linarith [pow_le_pow_left₀ hu_nn hu_le 2, pow_le_pow_left₀ hu_nn hu_le 3,
      pow_le_pow_left₀ hu_nn hu_le 4]
  have hp12 : 0 < P.eval 12 := by rw [hev]; linarith [hup 2, hup 3, hup 4]
  obtain ⟨w₁, hw₁, hr₁⟩ := exists_root_of_poly_sign_change P (by norm_num) (Or.inr ⟨hp0, hp34⟩)
  obtain ⟨w₂, hw₂, hr₂⟩ := exists_root_of_poly_sign_change P (by norm_num) (Or.inl ⟨hp34, hp2⟩)
  obtain ⟨w₃, hw₃, hr₃⟩ := exists_root_of_poly_sign_change P (by norm_num) (Or.inr ⟨hp2, hp6⟩)
  obtain ⟨w₄, hw₄, hr₄⟩ := exists_root_of_poly_sign_change P (by norm_num) (Or.inl ⟨hp6, hp12⟩)
  have hw12 := hw₁.2.trans hw₂.1; have hw23 := hw₂.2.trans hw₃.1; have hw34 := hw₃.2.trans hw₄.1
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C w₁) * (Polynomial.X - Polynomial.C w₂) *
    (Polynomial.X - Polynomial.C w₃) * (Polynomial.X - Polynomial.C w₄)
  have hPQ : P = Q := by
    classical
    refine monic_deg4_eq_of_eval_finset hPm ((((Polynomial.monic_X_sub_C w₁).mul
      (Polynomial.monic_X_sub_C w₂)).mul (Polynomial.monic_X_sub_C w₃)).mul
        (Polynomial.monic_X_sub_C w₄)) hPd (by dsimp only [Q]; compute_degree!)
      (S := {w₁, w₂, w₃, w₄}) (card_four_of_ne hw12.ne (hw12.trans hw23).ne
      ((hw12.trans hw23).trans hw34).ne hw23.ne (hw23.trans hw34).ne hw34.ne) fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl
    <;> simp [Q, hr₁.eq_zero, hr₂.eq_zero, hr₃.eq_zero, hr₄.eq_zero]
  rw [hPQ] at hKe; simp only [Q, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero] at hKe
  have hsq {w : ℝ} (hw : 0 < w) (hsub : E ^ 2 - algebraMap ℝ ℂ w = 0) : E.im = 0 := by
    rcases mul_eq_zero.mp (by rw [show (E - Real.sqrt w) * (E + Real.sqrt w) = E ^ 2 -
        ((Real.sqrt w : ℝ) : ℂ) ^ 2 by ring, ← Complex.ofReal_pow, Real.sq_sqrt hw.le]; exact hsub)
      with h1 | h2
    · rw [sub_eq_zero.mp h1, Complex.ofReal_im]
    · rw [add_eq_zero_iff_eq_neg.mp h2, Complex.neg_im, Complex.ofReal_im, neg_zero]
  rcases hKe with ((h1 | h2) | h3) | h4
  exacts [hsq hw₁.1 h1, hsq (hw₁.1.trans hw12) h2, hsq ((hw₁.1.trans hw12).trans hw23) h3,
    hsq (((hw₁.1.trans hw12).trans hw23).trans hw34) h4]

/-- **Figure 1(c2, c3) & Supp. Mat. Sec. S1 Benchmark (`arxiv_v3.tex:203, 977–1156`)**:
at $(\gamma, \mu, \nu) = (1/50, 1/2, 1/2)$ with $m_i = 1$, all eigenvalues are real. -/
theorem stackedQshBlochHam_pi_div_two_zero_benchmark_real : ∀ E : ℂ,
    (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 50) (-1 / 50) (1 / 2) (1 / 2)).charpoly
      |>.IsRoot E → E.im = 0 := fun E hE ↦
  stackedQshBlochHam_pi_div_two_zero_real_of_gamma_le (γ := 1 / 50) (by norm_num) E
    (by simpa only [show (-1 / 50 : ℝ) = -(1 / 50) by norm_num] using hE)

private lemma pi_div_two_zero_nonreal_of_eval {μ ν a b c d : ℝ}
    (hev : ∀ z : ℝ, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 →
      cxDet4Mat (Matrix.scalar (Fin 4) (z : ℂ) - piDivTwoKernel (1 / 50) μ ν) =
        (z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d, 0))
    (hdisc : quarticDisc a b c d < 0) : ∃ E : ℂ,
    (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 50) (-(1 / 50)) μ ν).charpoly.IsRoot E ∧
      E.im ≠ 0 := by
  let P : Polynomial ℝ := Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 3 +
    Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d
  have hPm : P.Monic := by dsimp only [P]; monicity!
  have hPd : P.natDegree = 4 := by dsimp only [P]; compute_degree!
  have hcp : (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 50) (-(1 / 50)) μ ν).charpoly =
      (P.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2) := by
    rw [stackedQshBlochHam_pi_div_two_zero_charpoly_eq_kernel]
    refine congrArg (·.comp (Polynomial.X ^ 2))
      (matrix4_charpoly_eq_of_eval _ P hPm hPd fun z hz ↦ ?_)
    refine (det_fin4_eq_cx_of _ _ 0 (hev z hz)).trans ?_
    simp [P]
  exact exists_nonreal_root_of_even_quartic_disc_neg hcp hdisc

/-- **Eq. (S20) Counterexample 1a (`arxiv_v3.tex:203, 941–942, 979, 1118–1121`)**: at
$\mathbf{k}^\star = (\pi / 2, 0)$, $\mu = \nu = 1$, $\gamma = 1/50$, non-real roots exist despite
$\mu\nu \ge \gamma$. -/
theorem erratum_eq_S4_pi_div_two_zero_nonreal_of_one_one : ∃ E : ℂ,
    (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 50) (-(1 / 50)) 1 1).charpoly.IsRoot E ∧
      E.im ≠ 0 := by
  refine pi_div_two_zero_nonreal_of_eval (a := -12499 / 625) (b := 318695003 / 3125000)
    (c := -577956267499 / 3906250000) (d := 2539000037490001 / 39062500000000) ?_
    (by rw [quarticDisc]; norm_num)
  intro z hz; rcases hz with rfl | rfl | rfl | rfl <;>
    (simp (disch := decide) only [cxDet4Mat, cxOf, Matrix.sub_apply, piDivTwoKernel,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
       Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Complex.sub_re,
       Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
       Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
       Complex.im_ofNat]
     dsimp only [cdet2, cadd, csub, cmul]; ext <;> norm_num)

/-- **Eq. (S20) Counterexample 1b (`arxiv_v3.tex:203, 941–942, 979, 1118–1121`)**: in Fig. 1(c3)'s
$[0, 0.8]^2$ box at $(\mu, \nu, \gamma) = (1/2, 1/20, 1/50)$, non-real eigenvalues occur. -/
theorem erratum_eq_S4_pi_div_two_zero_nonreal_of_half_twentieth : ∃ E : ℂ,
    (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 50) (-(1 / 50))
      (1 / 2) (1 / 20)).charpoly.IsRoot E ∧ E.im ≠ 0 := by
  refine pi_div_two_zero_nonreal_of_eval (a := -32521 / 2500) (b := 2570756723 / 50000000)
    (c := -14834139875161 / 250000000000) (d := 208159151818757281 / 10000000000000000) ?_
    (by rw [quarticDisc]; norm_num)
  intro z hz; rcases hz with rfl | rfl | rfl | rfl <;>
    (simp (disch := decide) only [cxDet4Mat, cxOf, Matrix.sub_apply, piDivTwoKernel,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
       Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Complex.sub_re,
       Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
       Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
       Complex.im_ofNat]
     dsimp only [cdet2, cadd, csub, cmul]; ext <;> norm_num)

/-- **Eq. (S20) $40 \times 10$ Torus Counterexample (`arxiv_v3.tex:203, 979, 1118–1121`)**: at
$(1/2, 1/20, 1/50)$, `stackedQshRealSpacePBC` has a non-real mode from $(n_x, n_y) = (10, 0)$. -/
theorem erratum_eq_S4_pbc40x10_nonreal_of_half_twentieth :
    ∃ (v : (Fin 40 × Fin 10) × Fin 8 → ℂ) (E : ℂ), v ≠ 0 ∧
      stackedQshRealSpacePBC 40 10 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 20) *ᵥ v = E • v ∧
        E.im ≠ 0 := by
  by_contra hreal; push Not at hreal
  obtain ⟨E, hroot, him⟩ := erratum_eq_S4_pi_div_two_zero_nonreal_of_half_twentieth
  exact him ((stackedQshRealSpacePBC_eigenvalues_real_iff_bloch 40 10 1 1 1 1 (1 / 50)
    (-(1 / 50)) (1 / 2) (1 / 20)).mp hreal 10 0 E (by rw [show 2 * Real.pi *
      ((10 : Fin 40).val : ℝ) / (40 : ℕ) = Real.pi / 2 by norm_num; ring,
      show 2 * Real.pi * ((0 : Fin 10).val : ℝ) / (10 : ℕ) = 0 by norm_num]; exact hroot))

private lemma coeff_even_deg8_poly (c₆ c₄ c₂ c₀ : ℂ) (n : ℕ) (hn : n < 9) :
    (Polynomial.X ^ 8 + Polynomial.C c₆ * Polynomial.X ^ 6 + Polynomial.C c₄ * Polynomial.X ^ 4 +
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₀).coeff n =
      if n = 8 then 1 else if n = 6 then c₆ else if n = 4 then c₄ else
      if n = 2 then c₂ else if n = 0 then c₀ else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]; interval_cases n <;> norm_num

private lemma even_deg8_charpoly_eq (C : Polynomial ℂ) (hm : C.Monic) (hdeg : C.natDegree = 8)
    (him : ∀ k : ℕ, (C.coeff k).im = 0) (hev : ∀ k : ℕ, C.coeff (2 * k + 1) = 0) :
    ∃ q : Polynomial ℝ, q.Monic ∧ q.natDegree = 4 ∧
      C = (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2) := by
  let q : Polynomial ℝ := Polynomial.X ^ 4 + Polynomial.C (C.coeff 6).re * Polynomial.X ^ 3 +
    Polynomial.C (C.coeff 4).re * Polynomial.X ^ 2 +
    Polynomial.C (C.coeff 2).re * Polynomial.X + Polynomial.C (C.coeff 0).re
  refine ⟨q, by dsimp only [q]; monicity!, by dsimp only [q]; compute_degree!, ?_⟩
  have hc (k : ℕ) : Polynomial.C (algebraMap ℝ ℂ (C.coeff k).re) = Polynomial.C (C.coeff k) :=
    congrArg Polynomial.C (Complex.ext rfl (him k).symm)
  let R : Polynomial ℂ := Polynomial.X ^ 8 + Polynomial.C (C.coeff 6) * Polynomial.X ^ 6 +
    Polynomial.C (C.coeff 4) * Polynomial.X ^ 4 + Polynomial.C (C.coeff 2) * Polynomial.X ^ 2 +
    Polynomial.C (C.coeff 0)
  rw [show (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2) = R by simp only [q, R,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.C_comp, hc 6, hc 4, hc 2, hc 0, ← pow_mul]]
  ext n; rcases Nat.lt_or_ge n 9 with hn | hn
  · rw [coeff_even_deg8_poly _ _ _ _ n hn]; interval_cases n <;> simp only [Nat.reduceEqDiff,
      ↓reduceIte]
    exacts [hev 0, hev 1, hev 2, hev 3, by rw [← hdeg]; exact hm.leadingCoeff]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C.natDegree < n),
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt
        (by dsimp only [R]; compute_degree!) hn)]

private lemma stackedQshBlochHam_charpoly_eq_even_quartic (kx ky m₁ m₂ γ μ ν : ℝ) :
    ∃ q : Polynomial ℝ, q.Monic ∧ q.natDegree = 4 ∧
      (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly =
        (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2) :=
  even_deg8_charpoly_eq _ (Matrix.charpoly_monic _)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    (stackedQshBlochHam_charpoly_coeff_im kx ky m₁ m₂ γ μ ν)
    (stackedQshBlochHam_charpoly_even kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν)

private def fin8SplitEquiv' : Fin 8 ≃ (Fin 4 ⊕ Fin 4) where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1
        | 6 => .inr 2 | 7 => .inr 3
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3 | .inr 0 => 4 | .inr 1 => 5
         | .inr 2 => 6 | .inr 3 => 7
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by rcases a with a | a <;> fin_cases a <;> rfl

private def invP4 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

private lemma det_fromBlocks_zero₂₂ (A B C : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromBlocks A B C 0).det = (B * C).det := by
  let σ : Equiv.Perm (Fin 4 ⊕ Fin 4) := Equiv.sumComm (Fin 4) (Fin 4)
  have hσ : σ = Equiv.swap (.inl 0) (.inr 0) * Equiv.swap (.inl 1) (.inr 1) *
      Equiv.swap (.inl 2) (.inr 2) * Equiv.swap (.inl 3) (.inr 3) := by
        ext (i | i) <;> fin_cases i <;> rfl
  rw [show Matrix.fromBlocks A B C 0 = (Matrix.fromBlocks C 0 A B).submatrix σ id by
      ext (i | i) (j | j) <;> rfl, Matrix.det_permute, hσ, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num [Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul, mul_comm]

private lemma det_fromBlocks_half_involution (A D : Matrix (Fin 4) (Fin 4) ℂ) :
    let X : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • invP4
    (Matrix.fromBlocks A (-X) (-X) D).det = ((invP4 * D * invP4) * A - (1 / 4 : ℂ) • 1).det := by
  intro X
  have hP2 : invP4 * invP4 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [invP4, Matrix.mul_apply, Fin.sum_univ_four]
  have hkill : (2 : ℂ) • (D * invP4) * (-X) + D = 0 := by simp only [X, Matrix.smul_mul,
    Matrix.mul_neg, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hP2, Matrix.mul_one]; norm_num
  have hmul : Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 ((2 : ℂ) • (D * invP4)) 1 *
      Matrix.fromBlocks A (-X) (-X) D = Matrix.fromBlocks A (-X) ((2 : ℂ) • (D * invP4) * A +
        (-X)) 0 := by
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, hkill]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, one_mul,
    det_fromBlocks_zero₂₂] at hdet
  rw [hdet, show (-X * ((2 : ℂ) • (D * invP4) * A + -X)).det = (-(-X * ((2 : ℂ) • (D * invP4) *
    A + -X))).det by rw [Matrix.det_neg, Fintype.card_fin]; norm_num]
  congr 1; simp only [X, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, neg_add_rev, smul_neg, neg_neg, smul_smul, Matrix.mul_assoc, hP2,
    sub_eq_add_neg]
  rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by
    norm_num, one_smul, add_comm]

private noncomputable def offKstarP : Polynomial ℝ :=
  Polynomial.X ^ 4 + Polynomial.C (-198709 / 25625 : ℝ) * Polynomial.X ^ 3 +
    Polynomial.C (105313250043 / 5253125000 : ℝ) * Polynomial.X ^ 2 +
    Polynomial.C (-5707233113964829 / 269222656250000 : ℝ) * Polynomial.X +
    Polynomial.C (874133093425435655761 / 110381289062500000000 : ℝ)

private noncomputable def offKstarM (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![z ^ 2 - ↑(6 / 5 : ℝ) * z - ↑(53441 / 102500 : ℝ) - ↑(441 / 1025 : ℝ) * Complex.I,
     ↑(-401 / 1025 : ℝ) * z + ↑(18 / 41 : ℝ) * Complex.I * z + ↑(6 / 5 : ℝ), ↑(3 / 5 : ℝ) - z,
     ↑(-169 / 205 : ℝ) - ↑(9 / 41 : ℝ) * Complex.I; ↑(-319 / 1025 : ℝ) * z -
     ↑(18 / 41 : ℝ) * Complex.I * z - ↑(6 / 5 : ℝ), z ^ 2 + ↑(6 / 5 : ℝ) * z -
     ↑(61641 / 102500 : ℝ) + ↑(459 / 1025 : ℝ) * Complex.I, ↑(-169 / 205 : ℝ) +
     ↑(9 / 41 : ℝ) * Complex.I, -z - ↑(3 / 5 : ℝ); ↑(3 / 5 : ℝ) - z, ↑(241 / 205 : ℝ) -
     ↑(9 / 41 : ℝ) * Complex.I, z ^ 2 - ↑(6 / 5 : ℝ) * z - ↑(53441 / 102500 : ℝ) +
     ↑(441 / 1025 : ℝ) * Complex.I, ↑(-319 / 1025 : ℝ) * z + ↑(18 / 41 : ℝ) * Complex.I * z -
     ↑(6 / 5 : ℝ); ↑(241 / 205 : ℝ) + ↑(9 / 41 : ℝ) * Complex.I, -z - ↑(3 / 5 : ℝ),
     ↑(-401 / 1025 : ℝ) * z - ↑(18 / 41 : ℝ) * Complex.I * z + ↑(6 / 5 : ℝ), z ^ 2 +
     ↑(6 / 5 : ℝ) * z - ↑(61641 / 102500 : ℝ) - ↑(459 / 1025 : ℝ) * Complex.I]

private lemma offKstar_chern (m γ : ℝ) :
    chernBlochHam (Real.arcsin (9 / 41)) (Real.pi - Real.arcsin (3 / 5)) m γ =
      !![(3 / 5 : ℂ), (m : ℂ) + 40 / 41 - 4 / 5 + γ - Complex.I * (9 / 41);
         (m : ℂ) + 40 / 41 - 4 / 5 - γ + Complex.I * (9 / 41), -(3 / 5 : ℂ)] := by
  have hsx : Real.sin (Real.arcsin (9 / 41)) = 9 / 41 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcx : Real.cos (Real.arcsin (9 / 41)) = 40 / 41 := by rw [Real.cos_arcsin, show (1 : ℝ) -
    (9 / 41) ^ 2 = (40 / 41) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsy : Real.sin (Real.pi - Real.arcsin (3 / 5)) = 3 / 5 := by
    rw [Real.sin_pi_sub, Real.sin_arcsin (by norm_num) (by norm_num)]
  have hcy : Real.cos (Real.pi - Real.arcsin (3 / 5)) = -4 / 5 := by
    rw [Real.cos_pi_sub, Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin,
    chernBlochHam_apply_zero_zero, chernBlochHam_apply_zero_one, chernBlochHam_apply_one_zero,
    chernBlochHam_apply_one_one, hsx, hcx, hsy, hcy] <;> ring

private lemma offKstar_qsh (γ : ℝ) :
    qshBlochHam (Real.arcsin (9 / 41)) (Real.pi - Real.arcsin (3 / 5)) 1 1 γ (1 / 2) =
      !![(3 / 5 : ℂ), ((241 / 205 : ℝ) : ℂ) + γ - Complex.I * (9 / 41), (1 / 2 : ℂ), 0;
         ((241 / 205 : ℝ) : ℂ) - γ + Complex.I * (9 / 41), -(3 / 5 : ℂ), 0, (1 / 2 : ℂ);
         (1 / 2 : ℂ), 0, (3 / 5 : ℂ), ((-169 / 205 : ℝ) : ℂ) - γ - Complex.I * (9 / 41);
         0, (1 / 2 : ℂ), ((-169 / 205 : ℝ) : ℂ) + γ + Complex.I * (9 / 41), -(3 / 5 : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-chernBlochHam_apply_zero_zero, -chernBlochHam_apply_zero_one,
      -chernBlochHam_apply_one_zero, -chernBlochHam_apply_one_one,
      qshBlochHam_apply, offKstar_chern, qshLayerIdx_def, qshSpinIdx_def] <;> ring

private lemma offKstar_det_eq (z : ℂ) :
    (stackedQshBlochHam (Real.arcsin (9 / 41)) (Real.pi - Real.arcsin (3 / 5)) 1 1 1 1
      (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)).charpoly.eval z = (offKstarM z).det := by
  set kx := Real.arcsin (9 / 41); set ky := Real.pi - Real.arcsin (3 / 5)
  set H := stackedQshBlochHam kx ky 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)
  let Q1 := qshBlochHam kx ky 1 1 (1 / 50) (1 / 2)
  let Q2 := qshBlochHam kx ky 1 1 (-(1 / 50)) (1 / 2)
  let X4 : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • invP4
  have hblk : Matrix.reindex fin8SplitEquiv' fin8SplitEquiv' H = Matrix.fromBlocks Q1 X4 X4 Q2 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [H, fin8SplitEquiv',
      stackedQshBlochHam_apply, stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def,
      stackSpinIdx_def, Q1, Q2, invP4, X4]
  have hPQP (Q : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : (invP4 * Q * invP4) i j =
      Q ⟨(i.1 + 2) % 4, by omega⟩ ⟨(j.1 + 2) % 4, by omega⟩ := by
    fin_cases i <;> fin_cases j <;>
      simp [invP4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct]
  have hre : Matrix.reindex fin8SplitEquiv' fin8SplitEquiv' (Matrix.scalar (Fin 8) z - H) =
      Matrix.fromBlocks (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Q1) (-X4) (-X4) (z • 1 - Q2) := by
    rw [show Matrix.reindex fin8SplitEquiv' fin8SplitEquiv' (Matrix.scalar (Fin 8) z - H) =
      Matrix.reindex fin8SplitEquiv' fin8SplitEquiv' (Matrix.scalar (Fin 8) z) -
        Matrix.reindex fin8SplitEquiv' fin8SplitEquiv' H from rfl, hblk]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [Matrix.eval_charpoly, ← Matrix.det_reindex_self fin8SplitEquiv', hre,
    det_fromBlocks_half_involution]; congr 1; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [hPQP, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]; dsimp only [Q1, Q2, kx, ky]
  simp only [offKstar_qsh]
  have hz2 : z ^ 2 = ((z.re ^ 2 - z.im ^ 2 : ℝ) : ℂ) +
      ((2 * z.re * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [sq, Complex.mul_re]
    · simp [sq, Complex.mul_im]; ring
  fin_cases i <;> fin_cases j <;> {
    simp only [offKstarM, hz2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_add, Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.mod_self,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, mul_one, add_zero, sub_zero, zero_sub]
    apply Complex.ext <;> (simp [Complex.re_ofNat, Complex.im_ofNat, -Complex.ofReal_pow]; ring) }

private lemma offKstar_det_pts (z : ℝ) (hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) :
    (offKstarM z).det = ((offKstarP.eval (z ^ 2) : ℝ) : ℂ) := by
  rcases hz with rfl | rfl | rfl | rfl <;> {
    refine (det_fin4_eq_cx_of _ _ 0 ?_).trans
      (by simp only [Complex.ofReal_zero, zero_mul, add_zero]; rfl)
    simp only [cxDet4Mat, cxOf, offKstarM, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, sq, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, offKstarP]
    dsimp only [cdet2, cadd, csub, cmul]; ext <;> norm_num }

/-- **Eq. (S20) Counterexample 2 (`arxiv_v3.tex:203, 941–942, 979, 1118–1121`)**: at
$(\mu, \nu, \gamma) = (1/2, 1/2, 1/50)$ and $\mathbf{k} = (\arcsin(9 / 41), \pi - \arcsin(3 / 5))$,
`stackedQshBlochHam` has non-real eigenvalues. -/
theorem erratum_eq_S4_benchmark_nonreal_off_kstar : ∃ kx ky : ℝ, ∃ E : ℂ,
    (stackedQshBlochHam kx ky 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)).charpoly.IsRoot E ∧
      E.im ≠ 0 := by
  let kx : ℝ := Real.arcsin (9 / 41); let ky : ℝ := Real.pi - Real.arcsin (3 / 5)
  refine ⟨kx, ky, ?_⟩
  set H := stackedQshBlochHam kx ky 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)
  obtain ⟨q, hq_m, hq_d, hH_cp⟩ :=
    stackedQshBlochHam_charpoly_eq_even_quartic kx ky 1 1 (1 / 50) (1 / 2) (1 / 2)
  have hq_eq : q = offKstarP := by
    classical
    refine monic_deg4_eq_of_eval_finset hq_m (by dsimp only [offKstarP]; monicity!) hq_d
      (by dsimp only [offKstarP]; compute_degree!) (S := {(0 : ℝ), 1, 4, 9})
      (card_four_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) fun w hw ↦ ?_
    have hev_z (z : ℝ) (hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) : q.eval (z ^ 2) =
        offKstarP.eval (z ^ 2) := Complex.ofReal_injective <| by
      have h1 : H.charpoly.eval (z : ℂ) = ((q.eval (z ^ 2) : ℝ) : ℂ) := by
        rw [hH_cp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_map, ← Complex.ofReal_pow]
        exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) (z ^ 2)
      rw [offKstar_det_eq, offKstar_det_pts z hz] at h1; exact h1.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl
    exacts [by simpa using hev_z 0 (by simp), by simpa using hev_z 1 (by simp),
      by simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using hev_z 2 (by simp),
      by simpa [show (9 : ℝ) = 3 ^ 2 by norm_num] using hev_z 3 (by simp)]
  rw [hq_eq] at hH_cp
  exact exists_nonreal_root_of_even_quartic_disc_neg hH_cp (by rw [quarticDisc]; norm_num)

end EightByEightBenchmarks

/-! ### Section 2: Common Non-Hermitian Offset $\gamma'$ Obstructions (`arxiv_v3.tex:201`) -/
section CommonOffsetObstructions

private lemma trace_sq_eq_of_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₀ : Matrix ι ι ℂ} (S : (Matrix ι ι ℂ)ˣ) (hS : (↑S⁻¹ : Matrix ι ι ℂ) * H₁ * S = H₀) :
    (H₁ ^ 2).trace = (H₀ ^ 2).trace := by
  have hsq : (↑S⁻¹ : Matrix ι ι ℂ) * H₁ ^ 2 * S = H₀ ^ 2 := by
    rw [← hS, sq, sq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S : Matrix ι ι ℂ), Units.mul_inv, Matrix.one_mul]
  rw [← hsq, Matrix.trace_mul_cycle, Units.mul_inv, Matrix.one_mul]

/-- **Trace identity (`arxiv_v3.tex:201`)**: $\gamma' \pm \gamma$ shifts trace by $-8\gamma'^2$. -/
theorem stackedQshBlochHam_sq_trace_offset (kx ky m₁ m₂ m₃ m₄ γ' γ μ ν : ℝ) :
    (stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ (γ' + γ) (γ' - γ) μ ν ^ 2).trace =
      (stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ (-γ) μ ν ^ 2).trace - 8 * (γ' : ℂ) ^ 2 := by
  have htr (a b : ℝ) : (stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ a b μ ν ^ 2).trace =
      (chernBlochHam kx ky m₁ a ^ 2).trace + (chernBlochHam kx ky (-m₂) (-a) ^ 2).trace +
        (chernBlochHam kx ky m₃ b ^ 2).trace + (chernBlochHam kx ky (-m₄) (-b) ^ 2).trace +
        8 * (μ : ℂ) ^ 2 + 8 * (ν : ℂ) ^ 2 := by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight,
      Fin.sum_univ_two, stackedQshBlochHam_apply, stackCopyIdx_def, stackQshIdx_def,
      stackChernIdx_def, stackSpinIdx_def, qshBlochHam_apply, qshLayerIdx_def, qshSpinIdx_def,
      chernBlochHam_apply_zero_zero, chernBlochHam_apply_zero_one, chernBlochHam_apply_one_zero,
      chernBlochHam_apply_one_one]; norm_num; ring
  rw [htr (γ' + γ) (γ' - γ), htr γ (-γ)]; simp [sq, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, chernBlochHam_apply_zero_zero,
    chernBlochHam_apply_zero_one, chernBlochHam_apply_one_zero, chernBlochHam_apply_one_one]; ring

/-- **Line 201 similarity obstruction**: for $\gamma' \ne 0$, no $S \in \mathrm{GL}_8(\mathbb{C})$
conjugates `stackedQshBlochHam ... (γ' + γ) (γ' - γ)` to `stackedQshBlochHam ... γ (-γ)`. -/
theorem erratum_footnote_3_no_similarity_gauge (kx ky m₁ m₂ m₃ m₄ γ' γ μ ν : ℝ) (hγ' : γ' ≠ 0) :
    ¬ ∃ S : (Matrix (Fin 8) (Fin 8) ℂ)ˣ,
      (↑S⁻¹ : Matrix (Fin 8) (Fin 8) ℂ) *
          stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ (γ' + γ) (γ' - γ) μ ν *
          (S : Matrix (Fin 8) (Fin 8) ℂ) = stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ (-γ) μ ν := by
  rintro ⟨S, hS⟩; have htr := trace_sq_eq_of_conj S hS
  rw [stackedQshBlochHam_sq_trace_offset] at htr
  exact hγ' (by nlinarith [Complex.ofReal_eq_zero.mp (by
    push_cast; linear_combination -htr : ((8 * γ' ^ 2 : ℝ) : ℂ) = 0)])

/-- Imaginary part of $\det H(\mathbf{k}^\star)$ at `(1, 1, 1, 1, 3/100, -1/100, 1/2, 1/2)`
(`arxiv_v3.tex:201`): $-450049961 / 625000000$. -/
theorem erratum_footnote_3_benchmark_det_im :
    (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 100 + 1 / 50) (1 / 100 - 1 / 50) (1 / 2)
      (1 / 2)).det.im = -450049961 / 625000000 := by
  set H₁ := stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 100 + 1 / 50) (1 / 100 - 1 / 50)
    (1 / 2) (1 / 2)
  let U₁ : Matrix (Fin 4) (Fin 4) ℂ := !![203 / 100 - Complex.I, 1 / 2, 0, 1 / 2; 1 / 2,
    3 / 100 + Complex.I, 1 / 2, 0; 0, 1 / 2, 199 / 100 - Complex.I, 1 / 2; 1 / 2, 0, 1 / 2,
    -1 / 100 + Complex.I]
  let V₁ : Matrix (Fin 4) (Fin 4) ℂ := !![197 / 100 + Complex.I, 1 / 2, 0, 1 / 2; 1 / 2,
    -3 / 100 - Complex.I, 1 / 2, 0; 0, 1 / 2, 201 / 100 + Complex.I, 1 / 2; 1 / 2, 0, 1 / 2,
    1 / 100 - Complex.I]
  have hblk : Matrix.reindex bipartiteEquiv bipartiteEquiv H₁ = Matrix.fromBlocks 0 U₁ V₁ 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [H₁, bipartiteEquiv,
      stackedQshBlochHam_apply, stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def,
      stackSpinIdx_def, qshBlochHam_apply, qshLayerIdx_def, qshSpinIdx_def, U₁, V₁,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] <;> norm_num
  have hU1 : U₁.det = (-398031191 / 100000000 : ℂ) + (1041 / 500 : ℂ) * Complex.I := by
    refine (det_fin4_eq_cx_of _ (-398031191 / 100000000) (1041 / 500) ?_).trans (by norm_num)
    simp [cxDet4Mat, cxOf, U₁, cdet2, cadd, csub, cmul]; constructor <;> norm_num
  have hV1 : V₁.det = (-402028791 / 100000000 : ℂ) - (961 / 500 : ℂ) * Complex.I := by
    refine (det_fin4_eq_cx_of _ (-402028791 / 100000000) (-961 / 500) ?_).trans (by
      push_cast; ring)
    simp [cxDet4Mat, cxOf, V₁, cdet2, cadd, csub, cmul]; constructor <;> norm_num
  rw [show H₁.det = (U₁ * V₁).det by rw [← Matrix.det_reindex_self bipartiteEquiv, hblk,
    det_fromBlocks_zero₂₂], Matrix.det_mul, hU1, hV1, Complex.mul_im]; norm_num

/-- **Line 201 opposite-sign offset benchmark**: with $\gamma_1 = 3/100 > 0, \gamma_2 = -1/100 < 0$
at $\mathbf{k}^\star, m_i = 1, \mu = \nu = 1/2$, the Hamiltonian has a non-real eigenvalue. -/
theorem erratum_footnote_3_benchmark_nonreal_of_opposite_sign_offset :
    (0 : ℝ) < (1 / 100 + 1 / 50) ∧ (1 / 100 - 1 / 50 : ℝ) < 0 ∧ ∃ E : ℂ,
      (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 100 + 1 / 50) (1 / 100 - 1 / 50)
        (1 / 2) (1 / 2)).charpoly.IsRoot E ∧ E.im ≠ 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  by_contra hreal; push Not at hreal
  have hm0 : ∀ s : Multiset ℂ, (∀ E ∈ s, E.im = 0) → s.prod.im = 0 := Multiset.induction
    (by simp) fun a s ih hm ↦ by rw [Multiset.prod_cons, Complex.mul_im, hm a
      (Multiset.mem_cons_self _ _), ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)]; ring
  have hdet0 : (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 (1 / 100 + 1 / 50) (1 / 100 - 1 / 50)
      (1 / 2) (1 / 2)).det.im = 0 := by
    rw [Matrix.det_eq_prod_roots_charpoly]
    exact hm0 _ fun E hE ↦ hreal E (Polynomial.isRoot_of_mem_roots hE)
  rw [erratum_footnote_3_benchmark_det_im] at hdet0; norm_num at hdet0

private lemma stackedQshRealSpaceOBC_offSite_eq (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ γ₁ γ₂ γ₁' γ₂' μ ν : ℝ) {r r' : S} (hrr : r ≠ r') (a b : Fin 8) :
    stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν (r, a) (r', b) =
      stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁' γ₂' μ ν (r, a) (r', b) := by
  have hval : r'.1 ≠ r.1 := fun h ↦ hrr (Subtype.ext h.symm)
  simp only [stackedQshRealSpaceOBC_def, stackedQshHam_apply, qshRealSpaceOBC_def,
    qshBilayerHam_apply]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;> rcases Fin.exists_fin_two.mp
    ⟨stackCopyIdx b, rfl⟩ with hb | hb <;> simp only [ha, hb, one_ne_zero, and_self, and_true,
    ↓reduceIte] <;> split_ifs <;> first | rfl | simp only [chernRealSpaceOBC_apply, hval,
      ↓reduceIte]

private lemma stackedQshRealSpaceOBC_onsite_sq_sum (S : Finset (ℤ × ℤ)) (m₁ m₂ m₃ m₄ a b μ ν : ℝ)
    (r : S) :
    (∑ i : Fin 8, ∑ j : Fin 8, stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ a b μ ν (r, i) (r, j) *
        stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ a b μ ν (r, j) (r, i)) =
      (chernOnsiteBlock m₁ a ^ 2).trace + (chernOnsiteBlock (-m₂) (-a) ^ 2).trace +
        (chernOnsiteBlock m₃ b ^ 2).trace + (chernOnsiteBlock (-m₄) (-b) ^ 2).trace +
        8 * (μ : ℂ) ^ 2 + 8 * (ν : ℂ) ^ 2 := by
  simp only [Fin.sum_univ_eight, stackedQshRealSpaceOBC_def, stackedQshHam_apply,
    qshRealSpaceOBC_def, qshBilayerHam_apply, chernRealSpaceOBC_apply, ↓reduceIte,
    stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, qshLayerIdx_def,
    qshSpinIdx_def, sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    chernOnsiteBlock_apply_zero_zero, chernOnsiteBlock_apply_zero_one,
    chernOnsiteBlock_apply_one_zero, chernOnsiteBlock_apply_one_one]; norm_num; ring

/-- **Real-space OBC trace identity (`arxiv_v3.tex:201`)**: shifting $\gamma_1 = \gamma' + \gamma,
\gamma_2 = \gamma' - \gamma$ shifts $\mathrm{tr}(H_{\mathrm{OBC}}^2)$ by $-8|S|\gamma'^2$. -/
theorem stackedQshRealSpaceOBC_sq_trace_offset (S : Finset (ℤ × ℤ)) (m₁ m₂ m₃ m₄ γ' γ μ ν : ℝ) :
    (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ (γ' + γ) (γ' - γ) μ ν ^ 2).trace =
      (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ (-γ) μ ν ^ 2).trace -
        8 * (S.card : ℂ) * (γ' : ℂ) ^ 2 := by
  set H₁ := stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ (γ' + γ) (γ' - γ) μ ν
  set H₀ := stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ (-γ) μ ν
  have hexp (H : Matrix (S × Fin 8) (S × Fin 8) ℂ) : (H ^ 2).trace = ∑ r : S, ∑ r' : S,
      ∑ i : Fin 8, ∑ j : Fin 8, H (r, i) (r', j) * H (r', j) (r, i) := by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
  have hpoint (r r' : S) : (∑ i : Fin 8, ∑ j : Fin 8, H₁ (r, i) (r', j) * H₁ (r', j) (r, i)) =
      (∑ i : Fin 8, ∑ j : Fin 8, H₀ (r, i) (r', j) * H₀ (r', j) (r, i)) +
        if r' = r then -8 * (γ' : ℂ) ^ 2 else 0 := by
    by_cases hrr : r' = r
    · subst hrr; simp only [↓reduceIte, H₁, H₀]
      rw [stackedQshRealSpaceOBC_onsite_sq_sum, stackedQshRealSpaceOBC_onsite_sq_sum]
      simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        chernOnsiteBlock_apply_zero_zero, chernOnsiteBlock_apply_zero_one,
        chernOnsiteBlock_apply_one_zero, chernOnsiteBlock_apply_one_one]; push_cast; ring
    · simp only [hrr, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [H₁, H₀]; rw [stackedQshRealSpaceOBC_offSite_eq _ m₁ m₂ m₃ m₄ _ _ γ (-γ) μ ν
          (Ne.symm hrr), stackedQshRealSpaceOBC_offSite_eq _ m₁ m₂ m₃ m₄ _ _ γ (-γ) μ ν hrr]
  rw [hexp H₁, hexp H₀]; simp_rw [hpoint]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]; ring

/-- **Line 201 real-space OBC obstruction**: on $S \ne \emptyset, \gamma' \ne 0$, no
$U \in \mathrm{GL}_{8|S|}(\mathbb{C})$ maps `... (γ' + γ) (γ' - γ)` to `... γ (-γ)`. -/
theorem erratum_footnote_3_obc_no_similarity_gauge {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    (m₁ m₂ m₃ m₄ γ' γ μ ν : ℝ) (hγ' : γ' ≠ 0) :
    ¬ ∃ U : (Matrix (S × Fin 8) (S × Fin 8) ℂ)ˣ,
      (↑U⁻¹ : Matrix (S × Fin 8) (S × Fin 8) ℂ) *
          stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ (γ' + γ) (γ' - γ) μ ν *
          (U : Matrix (S × Fin 8) (S × Fin 8) ℂ) =
        stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ (-γ) μ ν := by
  rintro ⟨U, hU⟩; have htr := trace_sq_eq_of_conj U hU
  rw [stackedQshRealSpaceOBC_sq_trace_offset] at htr
  exact absurd (Complex.ofReal_eq_zero.mp (by
    push_cast; linear_combination -htr : ((8 * (S.card : ℝ) * γ' ^ 2 : ℝ) : ℂ) = 0))
    (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hS.card_pos.ne'))
      (pow_ne_zero 2 hγ'))

end CommonOffsetObstructions

end Papers.arxiv_2507_17295
