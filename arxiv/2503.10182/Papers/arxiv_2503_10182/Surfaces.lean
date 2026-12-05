module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.Lines

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Valuation Images of Even- and Odd-Degree Surfaces in $\mathbb{K}P^3$

This module formalizes Section 5 ("The case of surfaces") of Shkolnikov–Petrov
(`arXiv:2503.10182`), establishing upper bounds on the image $\mathrm{VAL}(S_d)$ for the families
of even-degree surfaces $S_{2n}$ and odd-degree surfaces $S_{2n+1}$ in $\mathbb{K}P^3$:

- **Quadric curves & critical-level sections** (`quadricCurve`, `psl2Hypersurface`, `critSection`,
  `circleBundleProj_critSection`, `critSection_mk_sqrt`): the bidegree curves
  $C_m = \{[B] \in Q(\mathbb{C}) \mid f_m(B) = 0\}$ and the sections
  $\sigma_j([B]_{\mathbb{C}^*}) =
  [\sqrt{-f_{\mathrm{prev}}(B)/f_{\mathrm{curr}}(B)}\, B]_{\mathbb{R}^*}$
  of $\mathcal{S}$ over $Q(\mathbb{C}) \setminus (C_{\mathrm{prev}} \cup C_{\mathrm{curr}})$.
- **Theorem 3** (`val_image_evenSurface_subset`): for
  $F_{2n}(A) = \sum_{j=0}^n t^{-j(j+1)} (\det A)^{n-j} f_{2j}(A)$ with each $f_{2j}$ homogeneous of
  degree $2j$ and not divisible by $\det$, $\mathrm{VAL}(S_{2n}) \subseteq
  \Sigma_\infty \cup \Sigma_R \cup \Sigma_C$.
- **Theorem 4** (`val_image_oddSurface_subset`): for
  $F_{2n+1}(A) = \sum_{j=0}^n t^{-j(j+1)} (\det A)^{n-j} f_{2j+1}(A)$ with each $f_{2j+1}$
  homogeneous of degree $2j+1$ and not divisible by $\det$, $\mathrm{VAL}(S_{2n+1}) \subseteq
  \Sigma_\infty \cup \Sigma_R \cup \Sigma_C \cup \Sigma_0$.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped LinearAlgebra.Projectivization

public section

/-! ### Part 1: Curves on $Q(\mathbb{C})$, Critical Sections, and Surface Loci -/

/-- The curve $C_f = \{ q \in Q(\mathbb{C}) \mid f(q) = 0 \}$ cut out on $Q(\mathbb{C})$ by a
polynomial $f$ on $\mathrm{Mat}_2(\mathbb{C})$. -/
@[expose] def quadricCurve (f : MvPolynomial (Fin 2 × Fin 2) ℂ) : Set QuadricC :=
  { q | evalMat q.1.rep f = 0 }

/-- Membership in `quadricCurve f` for a projective representative `B` when `f` is homogeneous. -/
theorem mem_quadricCurve_mk_iff {m : ℕ} {f : MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : f.IsHomogeneous m) {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0) :
    (⟨Projectivization.mk ℂ B hB, (mem_quadric_mk_iff hB).mpr hdet⟩ : QuadricC) ∈
      quadricCurve f ↔ evalMat B f = 0 := by
  change evalMat (Projectivization.mk ℂ B hB).rep f = 0 ↔ evalMat B f = 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ B hB
  rw [← hu, Units.smul_def, evalMat_smul_of_isHomogeneous hf, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero m u.ne_zero), fun h => Or.inr h⟩

/-- The hypersurface slice $H_f = \{ x \in PSL_2(\mathbb{C}) \mid f(x) = 0 \}$ in
$PSL_2(\mathbb{C})$. -/
@[expose] def psl2Hypersurface (f : MvPolynomial (Fin 2 × Fin 2) ℂ) : Set PSL2C :=
  { x | evalMat x.1.rep f = 0 }

/-- Membership in `psl2Hypersurface f` for a projective representative `B` when `f` is
homogeneous. -/
theorem mem_psl2Hypersurface_mk_iff {m : ℕ} {f : MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : f.IsHomogeneous m) {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det ≠ 0) :
    (⟨Projectivization.mk ℂ B hB,
      by rw [psl2Set_def, Set.mem_compl_iff, mem_quadric_mk_iff hB]; exact hdet⟩ : PSL2C) ∈
      psl2Hypersurface f ↔ evalMat B f = 0 := by
  change evalMat (Projectivization.mk ℂ B hB).rep f = 0 ↔ evalMat B f = 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ B hB
  rw [← hu, Units.smul_def, evalMat_smul_of_isHomogeneous hf, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero m u.ne_zero), fun h => Or.inr h⟩

private noncomputable def critSqrt (f_prev f_curr : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (q : QuadricC) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq
    (-evalMat q.1.rep f_prev / evalMat q.1.rep f_curr) (by norm_num : 0 < 2)).choose

private theorem critSqrt_sq (f_prev f_curr : MvPolynomial (Fin 2 × Fin 2) ℂ) (q : QuadricC) :
    (critSqrt f_prev f_curr q) ^ 2 = -evalMat q.1.rep f_prev / evalMat q.1.rep f_curr :=
  (IsAlgClosed.exists_pow_nat_eq _ (by norm_num : 0 < 2)).choose_spec

/-- The critical-level section $\sigma_j : Q(\mathbb{C}) \to \mathcal{S}$ sending
$q = [B]_{\mathbb{C}^*}$ to $[\sqrt{-f_{\mathrm{prev}}(B)/f_{\mathrm{curr}}(B)}\, B]_{\mathbb{R}^*}$
on $Q(\mathbb{C}) \setminus (C_{\mathrm{prev}} \cup C_{\mathrm{curr}})$. -/
noncomputable def critSection (f_prev f_curr : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (q : QuadricC) : CircleBundle := by
  classical
  let B₀ := q.1.rep
  have hB₀_ne : B₀ ≠ 0 := q.1.rep_ne_zero
  have hB₀_det : B₀.det = 0 := (mem_quadric_iff q.1).mp q.2
  let c := critSqrt f_prev f_curr q
  exact if hc : c ≠ 0 then
    circleBundleMk (c • B₀) (smul_ne_zero hc hB₀_ne)
      (by rw [Matrix.det_smul, Fintype.card_fin, hB₀_det, mul_zero])
  else
    circleBundleMk B₀ hB₀_ne hB₀_det

/-- `critSection f_prev f_curr` is a section of `circleBundleProj : CircleBundle → QuadricC`. -/
@[simp]
theorem circleBundleProj_critSection (f_prev f_curr : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (q : QuadricC) :
    circleBundleProj (critSection f_prev f_curr q) = q := by
  unfold critSection
  dsimp only []
  split_ifs with hc
  · rw [circleBundleProj_mk]
    apply Subtype.ext; dsimp only []
    conv_rhs => rw [← Projectivization.mk_rep q.1]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 _ hc, by rw [Units.smul_def, Units.val_mk0]⟩
  · rw [circleBundleProj_mk]
    exact Subtype.ext (Projectivization.mk_rep q.1)

/-- If $B \neq 0$ has $\det B = 0$, $f_{\mathrm{prev}}(B) \neq 0$, $f_{\mathrm{curr}}(B) \neq 0$,
and $f_{\mathrm{prev}}(B) + f_{\mathrm{curr}}(B) = 0$ (where $\deg f_{\mathrm{curr}} =
\deg f_{\mathrm{prev}} + 2$), then $[B]_{\mathbb{R}^*} = \sigma([B]_{\mathbb{C}^*})$. -/
theorem critSection_eq_mk_of_sum_eq_zero {m : ℕ}
    {f_prev f_curr : MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf_prev : f_prev.IsHomogeneous m) (hf_curr : f_curr.IsHomogeneous (m + 2))
    {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0)
    (hprev_ne : evalMat B f_prev ≠ 0) (hcurr_ne : evalMat B f_curr ≠ 0)
    (hsum : evalMat B f_prev + evalMat B f_curr = 0) :
    let q : QuadricC := ⟨Projectivization.mk ℂ B hB, (mem_quadric_mk_iff hB).mpr hdet⟩
    q ∉ quadricCurve f_prev ∧ q ∉ quadricCurve f_curr ∧
      circleBundleMk B hB hdet = critSection f_prev f_curr q := by
  intro q
  have hnot_prev : q ∉ quadricCurve f_prev :=
    (mem_quadricCurve_mk_iff hf_prev hB hdet).not.mpr hprev_ne
  have hnot_curr : q ∉ quadricCurve f_curr :=
    (mem_quadricCurve_mk_iff hf_curr hB hdet).not.mpr hcurr_ne
  refine ⟨hnot_prev, hnot_curr, ?_⟩
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ B hB
  let B₀ := q.1.rep
  have hu_eq : (u : ℂ) • B = B₀ := by rwa [Units.smul_def] at hu
  let lam : ℂ := ((u⁻¹ : ℂˣ) : ℂ)
  have hlam_ne : lam ≠ 0 := (u⁻¹).ne_zero
  have hB_eq : B = lam • B₀ := by
    dsimp [lam]; rw [← hu_eq, smul_smul, Units.inv_mul, one_smul]
  have hB₀_curr : evalMat B₀ f_curr ≠ 0 := hnot_curr
  have hB₀_prev : evalMat B₀ f_prev ≠ 0 := hnot_prev
  have hlam_sq : lam ^ 2 = -evalMat B₀ f_prev / evalMat B₀ f_curr := by
    have hs := hsum
    rw [hB_eq, evalMat_smul_of_isHomogeneous hf_prev,
      evalMat_smul_of_isHomogeneous hf_curr, pow_add] at hs
    have hfac : lam ^ m * (evalMat B₀ f_prev + lam ^ 2 * evalMat B₀ f_curr) = 0 := by
      linear_combination hs
    have hinner := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero m hlam_ne)
    rw [eq_div_iff hB₀_curr]
    linear_combination hinner
  have hc_sq : (critSqrt f_prev f_curr q) ^ 2 = lam ^ 2 :=
    (critSqrt_sq f_prev f_curr q).trans hlam_sq.symm
  have hc_ne : critSqrt f_prev f_curr q ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hc_sq
    exact pow_ne_zero 2 hlam_ne hc_sq.symm
  unfold critSection
  dsimp only []
  split_ifs
  rw [circleBundleMk_eq_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hpos | hneg
  · exact ⟨1, one_ne_zero, by rw [one_smul, hpos, ← hB_eq]⟩
  · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    have h1 : critSqrt f_prev f_curr q • B₀ = -(lam • B₀) := by rw [hneg, neg_smul]
    rw [h1, neg_one_smul, neg_neg, ← hB_eq]

/-- Explicit square-root formula for `critSection`: for any representative $B$ of
$q \in Q(\mathbb{C}) \setminus (C_{\mathrm{prev}} \cup C_{\mathrm{curr}})$ and $w \in \mathbb{C}$
with $w^2 = -f_{\mathrm{prev}}(B)/f_{\mathrm{curr}}(B)$, $\sigma(q) = [w B]_{\mathbb{R}^*}$. -/
theorem critSection_mk_sqrt {m : ℕ}
    {f_prev f_curr : MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf_prev : f_prev.IsHomogeneous m) (hf_curr : f_curr.IsHomogeneous (m + 2))
    {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0)
    (hprev_ne : evalMat B f_prev ≠ 0) (hcurr_ne : evalMat B f_curr ≠ 0)
    {w : ℂ} (hw_sq : w ^ 2 = -evalMat B f_prev / evalMat B f_curr) :
    have hw : w ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num)] at hw_sq
      exact div_ne_zero (neg_ne_zero.mpr hprev_ne) hcurr_ne hw_sq.symm
    critSection f_prev f_curr ⟨Projectivization.mk ℂ B hB, (mem_quadric_mk_iff hB).mpr hdet⟩ =
      circleBundleMk (w • B) (smul_ne_zero hw hB)
        (by rw [Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]) := by
  intro hw
  have hsum : evalMat (w • B) f_prev + evalMat (w • B) f_curr = 0 := by
    rw [evalMat_smul_of_isHomogeneous hf_prev, evalMat_smul_of_isHomogeneous hf_curr, pow_add]
    have h1 : evalMat B f_prev + w ^ 2 * evalMat B f_curr = 0 := by
      rw [hw_sq, div_mul_cancel₀ _ hcurr_ne]; ring
    linear_combination w ^ m * h1
  have hprev_w : evalMat (w • B) f_prev ≠ 0 := by
    rw [evalMat_smul_of_isHomogeneous hf_prev]
    exact mul_ne_zero (pow_ne_zero m hw) hprev_ne
  have hcurr_w : evalMat (w • B) f_curr ≠ 0 := by
    rw [evalMat_smul_of_isHomogeneous hf_curr]
    exact mul_ne_zero (pow_ne_zero (m + 2) hw) hcurr_ne
  have hdet_w : (w • B).det = 0 := by rw [Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]
  have heq_q : (⟨Projectivization.mk ℂ (w • B) (smul_ne_zero hw hB),
      (mem_quadric_mk_iff _).mpr hdet_w⟩ : QuadricC) =
      ⟨Projectivization.mk ℂ B hB, (mem_quadric_mk_iff hB).mpr hdet⟩ := by
    apply Subtype.ext; dsimp only []
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 w hw, rfl⟩
  have hmk := (critSection_eq_mk_of_sum_eq_zero hf_prev hf_curr
    (smul_ne_zero hw hB) hdet_w hprev_w hcurr_w hsum).2.2
  rw [heq_q] at hmk
  exact hmk.symm

/-- Evaluation of the surface defining polynomial
$F(A) = \sum_{j=0}^n t^{-j(j+1)} (\det A)^{n-j} f_j(A)$ on $A \in \mathrm{Mat}_2(\mathbb{K})$. -/
noncomputable def surfacePolyEval (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) (A : Mat2 PuiseuxC) : PuiseuxC :=
  ∑ j : Fin (n + 1),
    puiseuxT (-((j.1 * (j.1 + 1) : ℕ) : ℚ)) * (A.det) ^ (n - j.1) * evalMat A (f j)

/-- Definitional unfolding of `surfacePolyEval`. -/
theorem surfacePolyEval_def (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) (A : Mat2 PuiseuxC) :
    surfacePolyEval n f A = ∑ j : Fin (n + 1),
      puiseuxT (-((j.1 * (j.1 + 1) : ℕ) : ℚ)) * (A.det) ^ (n - j.1) * evalMat A (f j) := by
  unfold surfacePolyEval; rfl

/-- Homogeneity of `surfacePolyEval n f` of total degree `2 * n + δ` when each `f j` is
homogeneous of degree `2 * j + δ`. -/
theorem surfacePolyEval_smul {n δ : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + δ))
    (lam : PuiseuxC) (A : Mat2 PuiseuxC) :
    surfacePolyEval n f (lam • A) = lam ^ (2 * n + δ) * surfacePolyEval n f A := by
  unfold surfacePolyEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul,
    evalMat_smul_of_isHomogeneous (hf j)]
  have hexp : 2 * (n - j.1) + (2 * j.1 + δ) = 2 * n + δ := by have := j.2; lia
  calc puiseuxT (-((j.1 * (j.1 + 1) : ℕ) : ℚ)) *
        (lam ^ (2 * (n - j.1)) * A.det ^ (n - j.1)) * (lam ^ (2 * j.1 + δ) * evalMat A (f j))
      = (lam ^ (2 * (n - j.1)) * lam ^ (2 * j.1 + δ)) *
          (puiseuxT (-((j.1 * (j.1 + 1) : ℕ) : ℚ)) * A.det ^ (n - j.1) * evalMat A (f j)) := by
        ring
    _ = lam ^ (2 * n + δ) *
          (puiseuxT (-((j.1 * (j.1 + 1) : ℕ) : ℚ)) * A.det ^ (n - j.1) * evalMat A (f j)) := by
        rw [← pow_add, hexp]

/-- The projective surface $S = \{ [A] \in \mathbb{K}P^3 \mid F(A) = 0 \}$ in $\mathbb{K}P^3$. -/
@[expose] def surfaceLocus (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) : Set KP3 :=
  { x | surfacePolyEval n f x.rep = 0 }

/-- Representative-independent characterization of membership in `surfaceLocus n f`. -/
theorem mem_surfaceLocus_mk_iff {n δ : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + δ))
    {A : Mat2 PuiseuxC} (hA : A ≠ 0) :
    Projectivization.mk PuiseuxC A hA ∈ surfaceLocus n f ↔ surfacePolyEval n f A = 0 := by
  change surfacePolyEval n f (Projectivization.mk PuiseuxC A hA).rep = 0 ↔
    surfacePolyEval n f A = 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep PuiseuxC A hA
  rw [← hu, Units.smul_def, surfacePolyEval_smul hf, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero _ u.ne_zero), fun h => Or.inr h⟩

/-- Cone piece $\Sigma_\infty = \{\infty\} \times C_{\mathrm{top}}$ at the base of the cone. -/
@[expose] def sigmaInf (f_top : MvPolynomial (Fin 2 × Fin 2) ℂ) : Set ConePoint :=
  { z | ∃ q ∈ quadricCurve f_top, z = .base q }

/-- Regular cone piece $\Sigma_R = \bigcup_{j=1}^{n-1} (j, j+1) \times \mathcal{S}|_{C_{2j}}
\cup (n, \infty) \times \mathcal{S}|_{C_{2n}}$ for even-degree surfaces $S_{2n}$. -/
@[expose] def sigmaRegEven (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) : Set ConePoint :=
  { z | (∃ (j : Fin (n + 1)) (h : { x : ℝ // 0 < x }) (s : CircleBundle),
          1 ≤ j.1 ∧ j.1 + 1 ≤ n ∧ (j.1 : ℝ) < h.1 ∧ h.1 < ((j.1 + 1 : ℕ) : ℝ) ∧
          circleBundleProj s ∈ quadricCurve (f j) ∧ z = .cyl h s) ∨
        (∃ (h : { x : ℝ // 0 < x }) (s : CircleBundle),
          (n : ℝ) < h.1 ∧ circleBundleProj s ∈ quadricCurve (f ⟨n, Nat.lt_succ_self n⟩) ∧
          z = .cyl h s) }

/-- Regular cone piece $\Sigma_R = \bigcup_{j=0}^{n-1} (j, j+1) \times \mathcal{S}|_{C_{2j+1}}
\cup (n, \infty) \times \mathcal{S}|_{C_{2n+1}}$ for odd-degree surfaces $S_{2n+1}$. -/
@[expose] def sigmaRegOdd (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) : Set ConePoint :=
  { z | (∃ (j : Fin (n + 1)) (h : { x : ℝ // 0 < x }) (s : CircleBundle),
          j.1 + 1 ≤ n ∧ (j.1 : ℝ) < h.1 ∧ h.1 < ((j.1 + 1 : ℕ) : ℝ) ∧
          circleBundleProj s ∈ quadricCurve (f j) ∧ z = .cyl h s) ∨
        (∃ (h : { x : ℝ // 0 < x }) (s : CircleBundle),
          (n : ℝ) < h.1 ∧ circleBundleProj s ∈ quadricCurve (f ⟨n, Nat.lt_succ_self n⟩) ∧
          z = .cyl h s) }

/-- Critical cone piece $\Sigma_C = \bigcup_{j=1}^n \{j\} \times
(\sigma_j(Q(\mathbb{C}) \setminus (C_{j-1} \cup C_j)) \cup \mathcal{S}|_{C_{j-1} \cap C_j})$. -/
@[expose] def sigmaCrit (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ) : Set ConePoint :=
  { z | ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n),
      let f_prev := f ⟨j - 1, by lia⟩
      let f_curr := f ⟨j, by lia⟩
      let h : { x : ℝ // 0 < x } := ⟨(j : ℝ), Nat.cast_pos.mpr hj1⟩
      (∃ q : QuadricC, q ∉ quadricCurve f_prev ∧ q ∉ quadricCurve f_curr ∧
        z = .cyl h (critSection f_prev f_curr q)) ∨
      (∃ s : CircleBundle, circleBundleProj s ∈ quadricCurve f_prev ∧
        circleBundleProj s ∈ quadricCurve f_curr ∧ z = .cyl h s) }

/-- Tip cone piece $\Sigma_0 = \{0\} \times \varkappa^\circ(H)$ for odd-degree surfaces. -/
@[expose] def sigmaZero (f1 : MvPolynomial (Fin 2 × Fin 2) ℂ) : Set ConePoint :=
  { z | ∃ x ∈ psl2Hypersurface f1, z = .tip (coamoebaMap x) }

/-! ### Part 2: Puiseux Series Valuation of Polynomial Evaluations -/

private theorem puiseuxT_add (a b : ℚ) : puiseuxT (a + b) = puiseuxT a * puiseuxT b := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_puiseuxT, coe_puiseuxT, coe_puiseuxT, HahnSeries.single_mul_single,
    mul_one, neg_add]

private theorem puiseuxT_pow (q : ℚ) (m : ℕ) : (puiseuxT q) ^ m = puiseuxT ((m : ℚ) * q) := by
  induction m with
  | zero =>
    apply Subtype.ext
    rw [pow_zero, Nat.cast_zero, zero_mul, OneMemClass.coe_one, coe_puiseuxT, neg_zero,
      HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, ih, ← puiseuxT_add, Nat.cast_succ]
    congr 1; ring

private theorem hahn_coeff_zero_mul_of_orderTop_nonneg {f g : HahnSeries ℚ ℂ}
    (hf : (0 : WithTop ℚ) ≤ f.orderTop) (hg : (0 : WithTop ℚ) ≤ g.orderTop) :
    (0 : WithTop ℚ) ≤ (f * g).orderTop ∧ (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  have hprod_ord : (0 : WithTop ℚ) ≤ (f * g).orderTop := by
    rw [HahnSeries.orderTop_mul]
    exact add_nonneg hf hg
  refine ⟨hprod_ord, ?_⟩
  let f₁ : HahnSeries ℚ ℂ := f - HahnSeries.single 0 (f.coeff 0)
  have hf_decomp : f = HahnSeries.single 0 (f.coeff 0) + f₁ := by dsimp [f₁]; abel
  have hf₁_zero : ∀ q : ℚ, q ≤ 0 → f₁.coeff q = 0 := fun q hq => by
    dsimp [f₁]
    rcases lt_or_eq_of_le hq with hlt | rfl
    · have hlt' : (q : WithTop ℚ) < f.orderTop := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hf
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt', HahnSeries.coeff_single_of_ne hlt.ne,
        sub_zero]
    · rw [HahnSeries.coeff_single_same, sub_self]
  have hf₁_pos : (0 : WithTop ℚ) < f₁.orderTop := by
    by_cases hf₁0 : f₁ = 0
    · rw [hf₁0, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top 0
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hf₁0)
      have hcu : f₁.coeff u ≠ 0 := fun h0 => HahnSeries.orderTop_ne_of_coeff_eq_zero h0 hu.symm
      have hu_pos : 0 < u := lt_of_not_ge fun hle => hcu (hf₁_zero u hle)
      rw [← hu]; exact WithTop.coe_lt_coe.mpr hu_pos
  have hf₁g_pos : (0 : WithTop ℚ) < (f₁ * g).orderTop := by
    rw [HahnSeries.orderTop_mul]
    rcases eq_or_ne f₁.orderTop ⊤ with htop | hntop
    · rw [htop, top_add]; exact WithTop.coe_lt_top 0
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hntop
      have hu_pos : 0 < u := WithTop.coe_lt_coe.mp (hu ▸ hf₁_pos)
      rcases eq_or_ne g.orderTop ⊤ with hgtop | hgntop
      · rw [hgtop, add_top]; exact WithTop.coe_lt_top 0
      · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hgntop
        have hv_nn : 0 ≤ v := WithTop.coe_le_coe.mp (hv ▸ hg)
        rw [← hu, ← hv, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by linarith)
  conv_lhs => rw [hf_decomp]
  rw [add_mul, HahnSeries.coeff_add,
    HahnSeries.coeff_eq_zero_of_lt_orderTop hf₁g_pos, add_zero, HahnSeries.coeff_single_zero_mul]

private theorem evalMat_orderTop_and_coeff_zero {A' : Mat2 PuiseuxC} {B : Mat2 ℂ}
    (hord : ∀ r s : Fin 2, (0 : WithTop ℚ) ≤ (A' r s : HahnSeries ℚ ℂ).orderTop)
    (hc0 : ∀ r s : Fin 2, (A' r s : HahnSeries ℚ ℂ).coeff 0 = B r s)
    (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    (0 : WithTop ℚ) ≤ ((evalMat A' p : PuiseuxC) : HahnSeries ℚ ℂ).orderTop ∧
      ((evalMat A' p : PuiseuxC) : HahnSeries ℚ ℂ).coeff 0 = evalMat B p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [evalMat_C, evalMat_C]
    have ha_id : algebraMap ℂ ℂ a = a := by simp
    rw [ha_id]
    have hcoe : ((algebraMap ℂ PuiseuxC a : PuiseuxC) : HahnSeries ℚ ℂ) = HahnSeries.C a := by
      have hone : TauCeti.puiseuxField.single ℂ 0 1 = (1 : PuiseuxC) := by
        apply Subtype.ext
        rw [TauCeti.puiseuxField.coe_single, OneMemClass.coe_one, HahnSeries.single_zero_one]
      have h := TauCeti.puiseuxField.algebraMap_mul_single a 0 1
      rw [hone, mul_one, mul_one] at h
      rw [h, TauCeti.puiseuxField.coe_single, HahnSeries.C_apply]
    rw [hcoe, HahnSeries.C_apply]
    refine ⟨?_, HahnSeries.coeff_single_same 0 a⟩
    by_cases ha : a = 0
    · simp [ha]
    · rw [HahnSeries.orderTop_single ha]; exact le_refl 0
  | add p q ihp ihq =>
    rw [evalMat_add, evalMat_add, AddMemClass.coe_add, HahnSeries.coeff_add, ihp.2, ihq.2]
    exact ⟨le_trans (le_min ihp.1 ihq.1) HahnSeries.min_orderTop_le_orderTop_add, rfl⟩
  | mul_X p idx ih =>
    rw [evalMat_mul, evalMat_X, evalMat_mul, evalMat_X, MulMemClass.coe_mul]
    obtain ⟨h1, h2⟩ := hahn_coeff_zero_mul_of_orderTop_nonneg ih.1 (hord idx.1 idx.2)
    rw [ih.2, hc0 idx.1 idx.2] at h2
    exact ⟨h1, h2⟩

private theorem puiseuxT_mul_orderTop_and_coeff (q M : ℚ) {z : PuiseuxC}
    (hz : (0 : WithTop ℚ) ≤ (z : HahnSeries ℚ ℂ).orderTop) (hle : q ≤ M) :
    ((-M : ℚ) : WithTop ℚ) ≤ ((puiseuxT q * z : PuiseuxC) : HahnSeries ℚ ℂ).orderTop ∧
      ((puiseuxT q * z : PuiseuxC) : HahnSeries ℚ ℂ).coeff (-M) =
        if q = M then (z : HahnSeries ℚ ℂ).coeff 0 else 0 := by
  have hord : ((-q : ℚ) : WithTop ℚ) ≤ ((puiseuxT q * z : PuiseuxC) : HahnSeries ℚ ℂ).orderTop := by
    rw [MulMemClass.coe_mul, coe_puiseuxT, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single one_ne_zero]
    exact le_add_of_nonneg_right hz
  refine ⟨le_trans (WithTop.coe_le_coe.mpr (neg_le_neg hle)) hord, ?_⟩
  split_ifs with heq
  · subst heq
    rw [MulMemClass.coe_mul, coe_puiseuxT, HahnSeries.coeff_single_mul, sub_self, one_mul]
  · have hlt : q < M := lt_of_le_of_ne hle heq
    have hlt' : ((-M : ℚ) : WithTop ℚ) <
        ((puiseuxT q * z : PuiseuxC) : HahnSeries ℚ ℂ).orderTop :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (neg_lt_neg hlt)) hord
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop hlt'

private theorem mat_shift_to_zero {A : Mat2 PuiseuxC} (hA : A ≠ 0) :
    let β := matTopExp A
    let B := matLead A
    let A' : Mat2 PuiseuxC := puiseuxT (-β) • A
    A = puiseuxT β • A' ∧
      (∀ r s : Fin 2, (0 : WithTop ℚ) ≤ (A' r s : HahnSeries ℚ ℂ).orderTop) ∧
      (∀ r s : Fin 2, (A' r s : HahnSeries ℚ ℂ).coeff 0 = B r s) := by
  intro β B A'
  have ht1 : puiseuxT β * puiseuxT (-β) = 1 := by
    rw [← puiseuxT_add, add_neg_cancel]
    apply Subtype.ext
    rw [coe_puiseuxT, neg_zero, OneMemClass.coe_one, HahnSeries.single_zero_one]
  refine ⟨by rw [smul_smul, ht1, one_smul], fun r s => ?_, fun r s => ?_⟩
  · dsimp only [A', Matrix.smul_apply, smul_eq_mul]
    rw [MulMemClass.coe_mul, coe_puiseuxT, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single one_ne_zero, neg_neg]
    have hmin := matMinOrder_le_orderTop hA r s
    have hβ : matMinOrder A = -β := by dsimp [β]; rw [matTopExp_def, neg_neg]
    rw [hβ] at hmin
    rcases eq_or_ne (A r s : HahnSeries ℚ ℂ).orderTop ⊤ with htop | hntop
    · rw [htop, add_top]; exact le_top
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hntop
      have hu_ge : -β ≤ u := WithTop.coe_le_coe.mp (hu ▸ hmin)
      rw [← hu, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)
  · dsimp only [A', B, Matrix.smul_apply, smul_eq_mul]
    rw [MulMemClass.coe_mul, coe_puiseuxT, HahnSeries.coeff_single_mul, neg_neg, zero_sub,
      one_mul, matLead_apply]
    congr 1
    dsimp [β]; rw [matTopExp_def, neg_neg]

private theorem surface_det_zero_lead_vanish {n m : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hfn : (f ⟨n, Nat.lt_succ_self n⟩).IsHomogeneous m)
    {A : Mat2 PuiseuxC} (hA : A ≠ 0) (hdet : A.det = 0)
    (hF : surfacePolyEval n f A = 0) :
    evalMat (matLead A) (f ⟨n, Nat.lt_succ_self n⟩) = 0 := by
  let idx_top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hsum : surfacePolyEval n f A =
      puiseuxT (-((n * (n + 1) : ℕ) : ℚ)) * evalMat A (f idx_top) := by
    unfold surfacePolyEval
    rw [Finset.sum_eq_single idx_top]
    · simp [idx_top]
    · intro j _ hj
      have hlt : j.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hj (Fin.ext h))
      have hne : n - j.1 ≠ 0 := by lia
      rw [hdet, zero_pow hne, mul_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ idx_top) hnot
  rw [hsum] at hF
  have heval0 : evalMat A (f idx_top) = 0 :=
    (mul_eq_zero.mp hF).resolve_left (puiseuxT_ne_zero _)
  obtain ⟨hA_eq, hA'_ord, hA'_c0⟩ := mat_shift_to_zero hA
  rw [hA_eq, evalMat_smul_of_isHomogeneous hfn] at heval0
  have hpow_ne : (puiseuxT (matTopExp A)) ^ m ≠ 0 := pow_ne_zero m (puiseuxT_ne_zero _)
  have hevalA' : evalMat (puiseuxT (-matTopExp A) • A) (f idx_top) = 0 :=
    (mul_eq_zero.mp heval0).resolve_left hpow_ne
  have hc := (evalMat_orderTop_and_coeff_zero hA'_ord hA'_c0 (f idx_top)).2
  rw [hevalA', ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at hc
  exact hc.symm

private def tropExp (δ : ℕ) (β : ℚ) (j : ℕ) : ℚ :=
  ((2 * j + δ : ℕ) : ℚ) * β - ((j * (j + 1) : ℕ) : ℚ)

private theorem tropExp_sub (δ : ℕ) (β : ℚ) (i j : ℕ) :
    tropExp δ β j - tropExp δ β i =
      ((j : ℚ) - (i : ℚ)) * (2 * β - ((i : ℚ) + (j : ℚ) + 1)) := by
  unfold tropExp
  push_cast
  ring

private theorem surface_det_one_max_sum_eq_zero {n δ : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + δ))
    {A : Mat2 PuiseuxC} (hdet : A.det = 1) (hF : surfacePolyEval n f A = 0)
    {M : ℚ} (hM : ∀ j : Fin (n + 1), tropExp δ (matTopExp A) j.1 ≤ M) :
    ∑ j : Fin (n + 1),
      (if tropExp δ (matTopExp A) j.1 = M then evalMat (matLead A) (f j) else 0) = 0 := by
  have hA : A ≠ 0 := fun h0 => by simp [h0] at hdet
  obtain ⟨hA_eq, hA'_ord, hA'_c0⟩ := mat_shift_to_zero hA
  set β := matTopExp A
  set B := matLead A
  set A' := puiseuxT (-β) • A
  have hterm : ∀ j : Fin (n + 1),
      puiseuxT (-((j.1 * (j.1 + 1) : ℕ) : ℚ)) * A.det ^ (n - j.1) * evalMat A (f j) =
        puiseuxT (tropExp δ β j.1) * evalMat A' (f j) := fun j => by
    rw [hdet, one_pow, mul_one]
    conv_lhs => rw [hA_eq]
    rw [evalMat_smul_of_isHomogeneous (hf j), puiseuxT_pow, ← mul_assoc, ← puiseuxT_add]
    congr 2
    unfold tropExp; ring
  have hsum_eq : ∑ j : Fin (n + 1), puiseuxT (tropExp δ β j.1) * evalMat A' (f j) = 0 := by
    rw [← hF, surfacePolyEval]
    exact Finset.sum_congr rfl fun j _ => (hterm j).symm
  have hcoeff0 : ((∑ j : Fin (n + 1), puiseuxT (tropExp δ β j.1) * evalMat A' (f j) :
      PuiseuxC) : HahnSeries ℚ ℂ).coeff (-M) = 0 := by
    rw [hsum_eq, ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
  have hcoe_sum : ∀ s : Finset (Fin (n + 1)),
      ((∑ j ∈ s, puiseuxT (tropExp δ β j.1) * evalMat A' (f j) : PuiseuxC) :
        HahnSeries ℚ ℂ).coeff (-M) =
      ∑ j ∈ s, ((puiseuxT (tropExp δ β j.1) * evalMat A' (f j) : PuiseuxC) :
        HahnSeries ℚ ℂ).coeff (-M) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, AddMemClass.coe_add, HahnSeries.coeff_add, ih]
  rw [hcoe_sum Finset.univ] at hcoeff0
  refine Eq.trans ?_ hcoeff0
  symm
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hz_ord, hz_c0⟩ := evalMat_orderTop_and_coeff_zero hA'_ord hA'_c0 (f j)
  obtain ⟨_, htc⟩ := puiseuxT_mul_orderTop_and_coeff (tropExp δ β j.1) M hz_ord (hM j)
  rw [htc, hz_c0]

private theorem evalMat_unique_max_eq_zero {n δ : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + δ))
    {A : Mat2 PuiseuxC} (hdet : A.det = 1) (hF : surfacePolyEval n f A = 0)
    (k : Fin (n + 1))
    (hstrict : ∀ j : Fin (n + 1), j ≠ k →
      tropExp δ (matTopExp A) j.1 < tropExp δ (matTopExp A) k.1) :
    evalMat (matLead A) (f k) = 0 := by
  have hle : ∀ j : Fin (n + 1), tropExp δ (matTopExp A) j.1 ≤ tropExp δ (matTopExp A) k.1 :=
    fun j => by
      by_cases hjk : j = k
      · rw [hjk]
      · exact le_of_lt (hstrict j hjk)
  have hsum := surface_det_one_max_sum_eq_zero hf hdet hF hle
  rw [Finset.sum_eq_single k] at hsum
  · simpa using hsum
  · intro j _ hjk
    simp [(hstrict j hjk).ne]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private theorem strict_max_of_interval (δ : ℕ) {β : ℚ} {n k : ℕ} (hk : k ≤ n)
    (hlo : k = 0 ∨ (k : ℚ) < β) (hhi : k = n ∨ β < (k : ℚ) + 1)
    (j : Fin (n + 1)) (hjk : j.1 ≠ k) :
    tropExp δ β j.1 < tropExp δ β k := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hk_pos : 1 ≤ k := by lia
    have hβ_gt : (k : ℚ) < β := hlo.resolve_left (by lia)
    have hdiff := tropExp_sub δ β j.1 k
    have hj_le : (j.1 : ℚ) ≤ (k : ℚ) - 1 := by
      have : j.1 + 1 ≤ k := hlt
      have hcast : ((j.1 + 1 : ℕ) : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    have h1 : 0 < (k : ℚ) - (j.1 : ℚ) := by linarith
    have h2 : 0 < 2 * β - ((j.1 : ℚ) + (k : ℚ) + 1) := by linarith
    have hpos : 0 < tropExp δ β k - tropExp δ β j.1 := by rw [hdiff]; exact mul_pos h1 h2
    linarith
  · have hk_lt_n : k < n := by have := j.2; lia
    have hβ_lt : β < (k : ℚ) + 1 := hhi.resolve_left (by lia)
    have hdiff := tropExp_sub δ β k j.1
    have hj_ge : (k : ℚ) + 1 ≤ (j.1 : ℚ) := by
      have : k + 1 ≤ j.1 := hgt
      exact_mod_cast this
    have h1 : 0 < (j.1 : ℚ) - (k : ℚ) := by linarith
    have h2 : 2 * β - ((k : ℚ) + (j.1 : ℚ) + 1) < 0 := by linarith
    have hneg : tropExp δ β j.1 - tropExp δ β k < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg h1 h2
    linarith

private theorem crit_pair_sum_eq_zero {n δ : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + δ))
    {A : Mat2 PuiseuxC} (hdet : A.det = 1) (hF : surfacePolyEval n f A = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hβ : matTopExp A = (k : ℚ)) :
    evalMat (matLead A) (f ⟨k - 1, by lia⟩) + evalMat (matLead A) (f ⟨k, by lia⟩) = 0 := by
  let idx_prev : Fin (n + 1) := ⟨k - 1, by lia⟩
  let idx_curr : Fin (n + 1) := ⟨k, by lia⟩
  have heq_pair : tropExp δ (matTopExp A) idx_prev.1 = tropExp δ (matTopExp A) idx_curr.1 := by
    have hdiff := tropExp_sub δ (matTopExp A) (k - 1) k
    have hk_sub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      have : (k - 1) + 1 = k := by lia
      have hcast : (((k - 1) + 1 : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast this
      push_cast at hcast; linarith
    dsimp [idx_prev, idx_curr]
    have h0 : tropExp δ (matTopExp A) k - tropExp δ (matTopExp A) (k - 1) = 0 := by
      rw [hdiff, hβ, hk_sub]; ring
    linarith
  have hstrict_other : ∀ j : Fin (n + 1), j ≠ idx_prev → j ≠ idx_curr →
      tropExp δ (matTopExp A) j.1 < tropExp δ (matTopExp A) idx_curr.1 := fun j hjp hjc => by
    have hjp' : j.1 ≠ k - 1 := fun h => hjp (Fin.ext h)
    have hjc' : j.1 ≠ k := fun h => hjc (Fin.ext h)
    rcases lt_or_gt_of_ne hjc' with hlt | hgt
    · have hlt_prev : j.1 ≤ k - 2 := by lia
      have hdiff := tropExp_sub δ (matTopExp A) j.1 k
      have hj_le : (j.1 : ℚ) ≤ (k : ℚ) - 2 := by
        have : j.1 + 2 ≤ k := by lia
        have hcast : ((j.1 + 2 : ℕ) : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr this
        push_cast at hcast; linarith
      have h1 : 0 < (k : ℚ) - (j.1 : ℚ) := by linarith
      have h2 : 0 < 2 * (matTopExp A) - ((j.1 : ℚ) + (k : ℚ) + 1) := by rw [hβ]; linarith
      have hpos : 0 < tropExp δ (matTopExp A) k - tropExp δ (matTopExp A) j.1 := by
        rw [hdiff]; exact mul_pos h1 h2
      dsimp [idx_curr]; linarith
    · have hdiff := tropExp_sub δ (matTopExp A) k j.1
      have hj_ge : (k : ℚ) + 1 ≤ (j.1 : ℚ) := by
        have : k + 1 ≤ j.1 := hgt
        exact_mod_cast this
      have h1 : 0 < (j.1 : ℚ) - (k : ℚ) := by linarith
      have h2 : 2 * (matTopExp A) - ((k : ℚ) + (j.1 : ℚ) + 1) < 0 := by rw [hβ]; linarith
      have hneg : tropExp δ (matTopExp A) j.1 - tropExp δ (matTopExp A) k < 0 := by
        rw [hdiff]; exact mul_neg_of_pos_of_neg h1 h2
      dsimp [idx_curr]; linarith
  have hle : ∀ j : Fin (n + 1),
      tropExp δ (matTopExp A) j.1 ≤ tropExp δ (matTopExp A) idx_curr.1 := fun j => by
    by_cases h1 : j = idx_prev
    · rw [h1, heq_pair]
    · by_cases h2 : j = idx_curr
      · rw [h2]
      · exact le_of_lt (hstrict_other j h1 h2)
  have hsum := surface_det_one_max_sum_eq_zero hf hdet hF hle
  have hne_pair : idx_prev ≠ idx_curr := fun h => by
    have := congrArg Fin.val h; dsimp [idx_prev, idx_curr] at this; lia
  have hpair_eq : ∑ j ∈ ({idx_prev, idx_curr} : Finset (Fin (n + 1))),
      (if tropExp δ (matTopExp A) j.1 = tropExp δ (matTopExp A) idx_curr.1 then
        evalMat (matLead A) (f j) else 0) =
      evalMat (matLead A) (f idx_prev) + evalMat (matLead A) (f idx_curr) := by
    rw [Finset.sum_pair hne_pair]; simp [heq_pair]
  have hfull : ∑ j : Fin (n + 1),
      (if tropExp δ (matTopExp A) j.1 = tropExp δ (matTopExp A) idx_curr.1 then
        evalMat (matLead A) (f j) else 0) =
      ∑ j ∈ ({idx_prev, idx_curr} : Finset (Fin (n + 1))),
        (if tropExp δ (matTopExp A) j.1 = tropExp δ (matTopExp A) idx_curr.1 then
          evalMat (matLead A) (f j) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [(hstrict_other j hj.1 hj.2).ne]
  rw [hfull, hpair_eq] at hsum
  exact hsum

private theorem rat_nonneg_regime {n : ℕ} {β : ℚ} (hβ : 0 ≤ β) :
    (n : ℚ) < β ∨ β = 0 ∨
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ β = (k : ℚ)) ∨
      (∃ k : ℕ, k + 1 ≤ n ∧ (k : ℚ) < β ∧ β < (k : ℚ) + 1) := by
  rcases lt_or_ge (n : ℚ) β with hgt_n | hle_n
  · exact Or.inl hgt_n
  · let z : ℤ := ⌊β⌋
    have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hβ
    let k : ℕ := z.toNat
    have hk_cast : (k : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz0
    have hlo : (k : ℚ) ≤ β := hk_cast ▸ Int.floor_le β
    have hhi : β < (k : ℚ) + 1 := hk_cast ▸ Int.lt_floor_add_one β
    have hk_le_n : k ≤ n := Nat.cast_le.mp (le_trans hlo hle_n)
    rcases eq_or_lt_of_le hlo with heq | hlt
    · by_cases hk0 : k = 0
      · exact Or.inr (Or.inl (by rw [← heq, hk0]; norm_num))
      · exact Or.inr (Or.inr (Or.inl ⟨k, by lia, hk_le_n, heq.symm⟩))
    · have hk_lt_n : k < n := lt_of_le_of_ne hk_le_n fun hkn =>
        (lt_irrefl (n : ℚ)) (lt_of_lt_of_le (hkn ▸ hlt) hle_n)
      exact Or.inr (Or.inr (Or.inr ⟨k, hk_lt_n, hlt, hhi⟩))

private theorem evalMat_ne_zero_of_isHomogeneous_zero
    {f0 : MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf0 : f0.IsHomogeneous 0) (hdvd0 : ¬ (detPoly ∣ f0)) (B : Mat2 ℂ) :
    evalMat B f0 ≠ 0 := by
  have hf0_ne : f0 ≠ 0 := fun h0 => hdvd0 ⟨0, by rw [h0, mul_zero]⟩
  have heqC : f0 = MvPolynomial.C (f0.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2 × Fin 2)).mpr hf0)
  have hc_ne : f0.coeff 0 ≠ 0 := fun hc0 => hf0_ne (by rw [heqC, hc0, map_zero])
  rw [heqC, evalMat_C]
  simpa using hc_ne

private theorem normalize_det_one {x : KP3} (hdet_ne : x.rep.det ≠ 0) :
    ∃ (A : Mat2 PuiseuxC) (hA : A ≠ 0),
      A.det = 1 ∧ Projectivization.mk PuiseuxC A hA = x := by
  obtain ⟨s, hs_sq⟩ := IsAlgClosed.exists_pow_nat_eq x.rep.det (by norm_num : 0 < 2)
  have hs_ne : s ≠ 0 := fun h0 => hdet_ne (by rw [← hs_sq, h0, zero_pow (by norm_num)])
  let A : Mat2 PuiseuxC := s⁻¹ • x.rep
  have hA : A ≠ 0 := smul_ne_zero (inv_ne_zero hs_ne) x.rep_ne_zero
  have hdet1 : A.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs_sq, inv_mul_cancel₀ hdet_ne]
  refine ⟨A, hA, hdet1, ?_⟩
  rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 s⁻¹ (inv_ne_zero hs_ne), rfl⟩

private theorem val_cyl_mem_sigmaCrit {n δ : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + δ))
    {A : Mat2 PuiseuxC} (hA : A ≠ 0) (hdet1 : A.det = 1) (hF : surfacePolyEval n f A = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hβ : matTopExp A = (k : ℚ)) :
    VAL (Projectivization.mk PuiseuxC A hA) ∈ sigmaCrit n f := by
  have hpos : 0 < matTopExp A := by rw [hβ]; exact_mod_cast hk1
  rw [VAL_mk_of_det_one_pos hdet1 hpos]
  have hsum := crit_pair_sum_eq_zero hf hdet1 hF hk1 hkn hβ
  set B := matLead A
  have hB_ne : B ≠ 0 := matLead_ne_zero hA
  have hB_det : B.det = 0 := det_matLead_of_det_one_of_topExp_pos hdet1 hpos
  let f_prev := f ⟨k - 1, by lia⟩
  let f_curr := f ⟨k, by lia⟩
  have hh_eq : (⟨(matTopExp A : ℝ), Rat.cast_pos.mpr hpos⟩ : { x : ℝ // 0 < x }) =
      ⟨(k : ℝ), Nat.cast_pos.mpr hk1⟩ :=
    Subtype.ext (by dsimp; rw [hβ, Rat.cast_natCast])
  refine ⟨k, hk1, hkn, ?_⟩
  by_cases hcurr0 : evalMat B f_curr = 0
  · right
    have hprev0 : evalMat B f_prev = 0 := by
      change evalMat B f_prev + evalMat B f_curr = 0 at hsum
      linear_combination hsum - hcurr0
    refine ⟨circleBundleMk B hB_ne hB_det, ?_, ?_, by rw [hh_eq]⟩
    · rw [circleBundleProj_mk]
      exact (mem_quadricCurve_mk_iff (hf ⟨k - 1, by lia⟩) hB_ne hB_det).mpr hprev0
    · rw [circleBundleProj_mk]
      exact (mem_quadricCurve_mk_iff (hf ⟨k, by lia⟩) hB_ne hB_det).mpr hcurr0
  · left
    have hprev_ne : evalMat B f_prev ≠ 0 := fun hp0 => hcurr0 (by
      change evalMat B f_prev + evalMat B f_curr = 0 at hsum
      linear_combination hsum - hp0)
    have hdeg_curr : 2 * k + δ = (2 * (k - 1) + δ) + 2 := by lia
    have hf_curr' : f_curr.IsHomogeneous ((2 * (k - 1) + δ) + 2) := hdeg_curr ▸ hf ⟨k, by lia⟩
    obtain ⟨hnp, hnc, hsec_eq⟩ := critSection_eq_mk_of_sum_eq_zero
      (hf ⟨k - 1, by lia⟩) hf_curr' hB_ne hB_det hprev_ne hcurr0 hsum
    exact ⟨⟨Projectivization.mk ℂ B hB_ne, (mem_quadric_mk_iff hB_ne).mpr hB_det⟩,
      hnp, hnc, by rw [hh_eq, hsec_eq]⟩

/-- **Theorem 3**: For $S_{2n} = \{ [A] \in \mathbb{K}P^3 \mid
\sum_{j=0}^n t^{-j(j+1)} (\det A)^{n-j} f_{2j}(A) = 0 \}$ where each $f_{2j}$ is homogeneous of
degree $2j$ and not divisible by $\det$,
$\mathrm{VAL}(S_{2n}) \subseteq \Sigma_\infty \cup \Sigma_R \cup \Sigma_C$. -/
theorem val_image_evenSurface_subset (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1))
    (hdvd : ∀ j : Fin (n + 1), ¬ (detPoly ∣ f j)) :
    VAL '' surfaceLocus n f ⊆
      sigmaInf (f ⟨n, Nat.lt_succ_self n⟩) ∪ sigmaRegEven n f ∪ sigmaCrit n f := by
  have hf' : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + 0) := hf
  rintro z ⟨x, hxS, rfl⟩
  by_cases hdet0 : x.rep.det = 0
  · left; left
    have hvan := surface_det_zero_lead_vanish (hf ⟨n, Nat.lt_succ_self n⟩)
      x.rep_ne_zero hdet0 hxS
    rw [← Projectivization.mk_rep x, VAL_mk_of_det_zero x.rep_ne_zero hdet0]
    exact ⟨_, (mem_quadricCurve_mk_iff (hf _) (matLead_ne_zero x.rep_ne_zero)
      (det_matLead_of_det_zero x.rep_ne_zero hdet0)).mpr hvan, rfl⟩
  · obtain ⟨A, hA, hdet1, hmkA⟩ := normalize_det_one hdet0
    rw [← hmkA] at hxS ⊢
    have hF : surfacePolyEval n f A = 0 := (mem_surfaceLocus_mk_iff hf' hA).mp hxS
    have hβ_nn : 0 ≤ matTopExp A := matTopExp_nonneg_of_det_one hdet1
    rcases rat_nonneg_regime (n := n) hβ_nn with
      hgt_n | hβ0 | ⟨k, hk1, hkn, hβk⟩ | ⟨k, hk_lt_n, hlt, hhi⟩
    · left; right; right
      have hpos : 0 < matTopExp A := lt_of_le_of_lt (Nat.cast_nonneg n) hgt_n
      rw [VAL_mk_of_det_one_pos hdet1 hpos]
      have hvan := evalMat_unique_max_eq_zero hf' hdet1 hF ⟨n, Nat.lt_succ_self n⟩
        fun j hj => strict_max_of_interval 0 (le_refl n) (Or.inr hgt_n) (Or.inl rfl) j
          (fun h => hj (Fin.ext h))
      refine ⟨_, _, by dsimp; exact_mod_cast hgt_n, ?_, rfl⟩
      rw [circleBundleProj_mk]
      exact (mem_quadricCurve_mk_iff (hf _) _
        (det_matLead_of_det_one_of_topExp_pos hdet1 hpos)).mpr hvan
    · exfalso
      have hvan := evalMat_unique_max_eq_zero hf' hdet1 hF ⟨0, Nat.zero_lt_succ n⟩
        fun j hj => strict_max_of_interval 0 (Nat.zero_le n) (Or.inl rfl)
          (Or.inr (by rw [hβ0]; norm_num)) j (fun h => hj (Fin.ext h))
      exact evalMat_ne_zero_of_isHomogeneous_zero (hf 0) (hdvd 0) (matLead A) hvan
    · exact Or.inr (val_cyl_mem_sigmaCrit hf' hA hdet1 hF hk1 hkn hβk)
    · by_cases hk0 : k = 0
      · exfalso; subst hk0
        have hvan := evalMat_unique_max_eq_zero hf' hdet1 hF ⟨0, Nat.zero_lt_succ n⟩
          fun j hj => strict_max_of_interval 0 (Nat.zero_le n) (Or.inl rfl)
            (Or.inr (by simpa using hhi)) j (fun h => hj (Fin.ext h))
        exact evalMat_ne_zero_of_isHomogeneous_zero (hf 0) (hdvd 0) (matLead A) hvan
      · left; right; left
        have hk1 : 1 ≤ k := by lia
        have hpos : 0 < matTopExp A := lt_trans (by exact_mod_cast hk1) hlt
        rw [VAL_mk_of_det_one_pos hdet1 hpos]
        let jk : Fin (n + 1) := ⟨k, by lia⟩
        have hvan := evalMat_unique_max_eq_zero hf' hdet1 hF jk
          fun j hj => strict_max_of_interval 0 (by lia) (Or.inr hlt) (Or.inr hhi) j
            (fun h => hj (Fin.ext h))
        refine ⟨jk, _, _, hk1, hk_lt_n, by dsimp [jk]; exact_mod_cast hlt,
          by dsimp [jk]; exact_mod_cast hhi, ?_, rfl⟩
        rw [circleBundleProj_mk]
        exact (mem_quadricCurve_mk_iff (hf jk) _
          (det_matLead_of_det_one_of_topExp_pos hdet1 hpos)).mpr hvan

/-- **Theorem 4**: For $S_{2n+1} = \{ [A] \in \mathbb{K}P^3 \mid
\sum_{j=0}^n t^{-j(j+1)} (\det A)^{n-j} f_{2j+1}(A) = 0 \}$ where each $f_{2j+1}$ is homogeneous of
degree $2j+1$ and not divisible by $\det$,
$\mathrm{VAL}(S_{2n+1}) \subseteq \Sigma_\infty \cup \Sigma_R \cup \Sigma_C \cup \Sigma_0$. -/
theorem val_image_oddSurface_subset (n : ℕ)
    (f : Fin (n + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hf : ∀ j : Fin (n + 1), (f j).IsHomogeneous (2 * j.1 + 1))
    (_hdvd : ∀ j : Fin (n + 1), ¬ (detPoly ∣ f j)) :
    VAL '' surfaceLocus n f ⊆
      sigmaInf (f ⟨n, Nat.lt_succ_self n⟩) ∪ sigmaRegOdd n f ∪
        sigmaCrit n f ∪ sigmaZero (f ⟨0, Nat.zero_lt_succ n⟩) := by
  rintro z ⟨x, hxS, rfl⟩
  by_cases hdet0 : x.rep.det = 0
  · left; left; left
    have hvan := surface_det_zero_lead_vanish (hf ⟨n, Nat.lt_succ_self n⟩)
      x.rep_ne_zero hdet0 hxS
    rw [← Projectivization.mk_rep x, VAL_mk_of_det_zero x.rep_ne_zero hdet0]
    exact ⟨_, (mem_quadricCurve_mk_iff (hf _) (matLead_ne_zero x.rep_ne_zero)
      (det_matLead_of_det_zero x.rep_ne_zero hdet0)).mpr hvan, rfl⟩
  · obtain ⟨A, hA, hdet1, hmkA⟩ := normalize_det_one hdet0
    rw [← hmkA] at hxS ⊢
    have hF : surfacePolyEval n f A = 0 := (mem_surfaceLocus_mk_iff hf hA).mp hxS
    have hβ_nn : 0 ≤ matTopExp A := matTopExp_nonneg_of_det_one hdet1
    rcases rat_nonneg_regime (n := n) hβ_nn with
      hgt_n | hβ0 | ⟨k, hk1, hkn, hβk⟩ | ⟨k, hk_lt_n, hlt, hhi⟩
    · left; left; right; right
      have hpos : 0 < matTopExp A := lt_of_le_of_lt (Nat.cast_nonneg n) hgt_n
      rw [VAL_mk_of_det_one_pos hdet1 hpos]
      have hvan := evalMat_unique_max_eq_zero hf hdet1 hF ⟨n, Nat.lt_succ_self n⟩
        fun j hj => strict_max_of_interval 1 (le_refl n) (Or.inr hgt_n) (Or.inl rfl) j
          (fun h => hj (Fin.ext h))
      refine ⟨_, _, by dsimp; exact_mod_cast hgt_n, ?_, rfl⟩
      rw [circleBundleProj_mk]
      exact (mem_quadricCurve_mk_iff (hf _) _
        (det_matLead_of_det_one_of_topExp_pos hdet1 hpos)).mpr hvan
    · right
      rw [VAL_mk_of_det_one_zero hdet1 hβ0]
      have hvan := evalMat_unique_max_eq_zero hf hdet1 hF ⟨0, Nat.zero_lt_succ n⟩
        fun j hj => strict_max_of_interval 1 (Nat.zero_le n) (Or.inl rfl)
          (Or.inr (by rw [hβ0]; norm_num)) j (fun h => hj (Fin.ext h))
      have hlead_det1 := det_matLead_of_det_one_of_topExp_zero hdet1 hβ0
      exact ⟨_, (mem_psl2Hypersurface_mk_iff (hf _) (matLead_ne_zero hA)
        (by rw [hlead_det1]; exact one_ne_zero)).mpr hvan, rfl⟩
    · exact Or.inl (Or.inr (val_cyl_mem_sigmaCrit hf hA hdet1 hF hk1 hkn hβk))
    · left; left; right; left
      have hpos : 0 < matTopExp A := lt_of_le_of_lt (Nat.cast_nonneg k) hlt
      rw [VAL_mk_of_det_one_pos hdet1 hpos]
      let jk : Fin (n + 1) := ⟨k, by lia⟩
      have hvan := evalMat_unique_max_eq_zero hf hdet1 hF jk
        fun j hj => strict_max_of_interval 1 (by lia) (Or.inr hlt) (Or.inr hhi) j
          (fun h => hj (Fin.ext h))
      refine ⟨jk, _, _, hk_lt_n, by dsimp [jk]; exact_mod_cast hlt,
        by dsimp [jk]; exact_mod_cast hhi, ?_, rfl⟩
      rw [circleBundleProj_mk]
      exact (mem_quadricCurve_mk_iff (hf jk) _
        (det_matLead_of_det_one_of_topExp_pos hdet1 hpos)).mpr hvan

end

end Papers.arxiv_2503_10182
