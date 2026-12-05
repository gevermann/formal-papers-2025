module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11252.AlgebraicTheory

import TauCeti.Data.Sym.Basic
import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury

/-!
# Classical Root-Clustering Examples and Degree-Two Strata (`arXiv:2503.11252`, Section 2)

Formalization of the Hurwitz, Schur, Farebrother, and degree-two stratification examples from
Section 2 of Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel,
*"Constrained polynomial roots and a modulated approach to Schur stability"*
(`arXiv:2503.11252v1`, `RevisedV4.tex` lines 194–209 and 276–317), proved under standard Lean
axioms:

1. **Classical Hurwitz and Schur loci and Farebrother's cubic criterion**:
   `isComplexSemialgebraic_hurwitzHalfPlane`, `isSemialgebraic_coeffLocus_hurwitzHalfPlane`,
   `isComplexSemialgebraic_openUnitDisk`, `isSemialgebraic_coeffLocus_openUnitDisk`, Jury's
   quadratic triangle `coeffLocus_two_openUnitDisk_eq`,
   and Farebrother's cubic characterization `coeffLocus_three_openUnitDisk_eq`.
2. **Degree-two root-to-coefficient map and disjoint root strata**:
   `coeffEquiv_two_ofFn_re_eq`, the disjoint complex-root and real-root strata `c01Stratum` and
   `c20Stratum`, their parametric root-pair
   descriptions `c01Stratum_eq_setOf_exists_conjPair` and `c20Stratum_eq_setOf_exists_realPair`,
   disjointness `disjoint_c01Stratum_c20Stratum`, union decomposition
   `coeffLocus_two_openUnitDisk_eq_c01Stratum_union_c20Stratum`, and the unbounded-tail
   witness `unboundedTailC20_notMem_coeffLocus`.

## Main declarations

- `Papers.arxiv_2503_11252.isComplexSemialgebraic_hurwitzHalfPlane`,
  `Papers.arxiv_2503_11252.isSemialgebraic_coeffLocus_hurwitzHalfPlane`
- `Papers.arxiv_2503_11252.isComplexSemialgebraic_openUnitDisk`,
  `Papers.arxiv_2503_11252.isSemialgebraic_coeffLocus_openUnitDisk`,
  `Papers.arxiv_2503_11252.coeffLocus_two_openUnitDisk_eq`,
  `Papers.arxiv_2503_11252.coeffLocus_three_openUnitDisk_eq`
- `Papers.arxiv_2503_11252.coeffEquiv_two_ofFn_re_eq`,
  `Papers.arxiv_2503_11252.c01Stratum`, `Papers.arxiv_2503_11252.c20Stratum`,
  `Papers.arxiv_2503_11252.c01Stratum_eq_setOf_exists_conjPair`,
  `Papers.arxiv_2503_11252.c20Stratum_eq_setOf_exists_realPair`,
  `Papers.arxiv_2503_11252.disjoint_c01Stratum_c20Stratum`,
  `Papers.arxiv_2503_11252.coeffLocus_two_openUnitDisk_eq_c01Stratum_union_c20Stratum`,
  `Papers.arxiv_2503_11252.unboundedTailC20_notMem_coeffLocus`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`), Section 2:

- Lines 194–209 (`\label{schurproblem}`, `\eqref{c2B}`):
  `isComplexSemialgebraic_hurwitzHalfPlane`, `isSemialgebraic_coeffLocus_hurwitzHalfPlane`,
  `isComplexSemialgebraic_openUnitDisk`, `isSemialgebraic_coeffLocus_openUnitDisk`,
  `coeffLocus_two_openUnitDisk_eq`, `coeffLocus_three_openUnitDisk_eq`.
- Lines 276–317 (`\label{Ex-Sadok}`, `\eqref{Eq-casen=2}`): `coeffEquiv_two_ofFn_re_eq`,
  `c01Stratum`, `c20Stratum`, `c01Stratum_eq_setOf_exists_conjPair`,
  `c20Stratum_eq_setOf_exists_realPair`, `disjoint_c01Stratum_c20Stratum`,
  `coeffLocus_two_openUnitDisk_eq_c01Stratum_union_c20Stratum`.
-/

public section

namespace Papers.arxiv_2503_11252

open PaperLib

/-! ### 1. Hurwitz Half-Plane and Schur Unit Disk Characterizations -/

/-- The Hurwitz open left half-plane $\{z \in \mathbb{C} \mid \mathrm{Re}(z) < 0\}$ is a
semialgebraic subset of $\mathbb{C}$. -/
theorem isComplexSemialgebraic_hurwitzHalfPlane :
    IsComplexSemialgebraic hurwitzHalfPlane := by
  rw [isComplexSemialgebraic_iff]
  have heq : complexCoordEquiv ⁻¹' hurwitzHalfPlane =
      {u : Fin 2 → ℝ | MvPolynomial.eval u (MvPolynomial.X (0 : Fin 2)) < 0} := by
    ext u; simp [complexCoordEquiv_apply]
  rw [heq]
  exact TauCeti.isSemialgebraic_eval_neg _

/-- The Hurwitz coefficient locus `coeffLocus n hurwitzHalfPlane` is semialgebraic in
$\mathbb{R}^n$ for every degree $n$. -/
theorem isSemialgebraic_coeffLocus_hurwitzHalfPlane (n : ℕ) :
    TauCeti.IsSemialgebraic (coeffLocus n hurwitzHalfPlane) :=
  isSemialgebraic_coeffLocus n isComplexSemialgebraic_hurwitzHalfPlane

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} \mid \lVert z \rVert < 1\}$ is a
semialgebraic subset of $\mathbb{C}$. -/
theorem isComplexSemialgebraic_openUnitDisk :
    IsComplexSemialgebraic openUnitDisk := by
  rw [isComplexSemialgebraic_iff]
  have heq : complexCoordEquiv ⁻¹' openUnitDisk =
      {u : Fin 2 → ℝ |
        MvPolynomial.eval u
          (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2) <
        MvPolynomial.eval u 1} := by
    ext u
    simp only [Set.mem_preimage, mem_openUnitDisk_iff, Set.mem_ofPred_eq, map_add, map_pow,
      MvPolynomial.eval_X, map_one]
    have hnormSq : Complex.normSq (complexCoordEquiv u) = u 0 ^ 2 + u 1 ^ 2 := by
      simp [complexCoordEquiv_apply, Complex.normSq_apply, sq]
    rw [← hnormSq, Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (complexCoordEquiv u)],
      fun h ↦ by nlinarith [norm_nonneg (complexCoordEquiv u)]⟩
  rw [heq]
  exact TauCeti.isSemialgebraic_eval_lt _ _

/-- The Schur coefficient locus `coeffLocus n openUnitDisk` is semialgebraic in $\mathbb{R}^n$
for every degree $n$. -/
theorem isSemialgebraic_coeffLocus_openUnitDisk (n : ℕ) :
    TauCeti.IsSemialgebraic (coeffLocus n openUnitDisk) :=
  isSemialgebraic_coeffLocus n isComplexSemialgebraic_openUnitDisk

private lemma aeval_monicOfCoeff_eq_eval {n : ℕ} (a : Fin n → ℝ) (w : ℂ) :
    Polynomial.aeval w (TauCeti.Polynomial.monicOfCoeff a) =
      (TauCeti.Polynomial.monicOfCoeff (fun i : Fin n ↦ (a i : ℂ))).eval w := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, TauCeti.Polynomial.map_monicOfCoeff]
  rfl

private lemma aeval_monicOfCoeff_two_eq (a : Fin 2 → ℝ) (z : ℂ) :
    Polynomial.aeval z (TauCeti.Polynomial.monicOfCoeff a) =
      z ^ 2 + (a 1 : ℂ) * z + (a 0 : ℂ) := by
  rw [aeval_monicOfCoeff_eq_eval, TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  ring

/-- Jury's linear characterization of the quadratic Schur coefficient locus:
$\mathcal{C}_2(\mathbb{D}) = \{(a_0, a_1) \in \mathbb{R}^2 \mid a_0 < 1,\; -1 < a_0 + a_1,\;
-1 < a_0 - a_1\}$. -/
theorem coeffLocus_two_openUnitDisk_eq :
    coeffLocus 2 openUnitDisk =
      {a : Fin 2 → ℝ | a 0 < 1 ∧ -1 < a 0 + a 1 ∧ -1 < a 0 - a 1} := by
  ext a
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair (a 1) (a 0)
  simp only [mem_coeffLocus_iff, mem_openUnitDisk_iff, Set.mem_ofPred_eq, aeval_monicOfCoeff_two_eq,
    hroots.quad_eq_zero_iff]
  have hall : (∀ z : ℂ, z = z₁ ∨ z = z₂ → ‖z‖ < 1) ↔ ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 :=
    ⟨fun h ↦ ⟨h z₁ (Or.inl rfl), h z₂ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ z hz ↦ hz.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)⟩
  rw [hall, Dynamics.jury_norm_lt_one_unconditional_iff hroots, Dynamics.monicQuadraticEval_one,
    Dynamics.monicQuadraticEval_neg_one]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, by linarith, by linarith⟩,
    fun ⟨h3, h1, h2⟩ ↦ ⟨by linarith, by linarith, h3⟩⟩

private lemma exists_real_root_cubic (a : Fin 3 → ℝ) :
    ∃ r : ℝ, (TauCeti.Polynomial.monicOfCoeff a).eval r = 0 := by
  let s : Sym ℂ 3 := (Sym.coeffEquiv ℂ 3).symm (fun i ↦ (a i : ℂ))
  obtain ⟨z, hz⟩ := Sym.ofFn_surjective s
  have him : z ∈ {w : Fin 3 → ℂ | ∀ k : Fin 3,
      ((∏ i : Fin 3, (Polynomial.X - Polynomial.C (w i))).coeff k.1).im = 0} := by
    intro k
    have hcoeff : (∏ i : Fin 3, (Polynomial.X - Polynomial.C (z i))).coeff k.1 = (a k : ℂ) := by
      rw [← Sym.coeffEquiv_ofFn_apply, hz, Equiv.apply_symm_apply]
    rw [hcoeff, Complex.ofReal_im]
  rw [setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum] at him
  simp only [Set.mem_iUnion, mem_conjInvolutionStratum_iff] at him
  rcases him with ⟨⟨σ, hinv⟩, hσ⟩
  have hfix : ∃ i₀ : Fin 3, σ i₀ = i₀ := by
    by_cases h0 : σ 0 = 0
    · exact ⟨0, h0⟩
    · by_cases h1 : σ 1 = 1
      · exact ⟨1, h1⟩
      · refine ⟨2, ?_⟩
        by_contra h2
        have hi0 := hinv 0
        have hv0 : (σ 0).1 = 1 ∨ (σ 0).1 = 2 := by
          have := (σ 0).2; have : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h); omega
        rcases hv0 with hs0 | hs0
        · have hσ0 : σ 0 = 1 := Fin.ext hs0
          have hσ1 : σ 1 = 0 := by rw [← hσ0, hi0]
          have hne0 : (σ 2).1 ≠ 0 := fun h ↦
            absurd (σ.injective ((Fin.ext h).trans hσ1.symm)) (by decide)
          have hne1 : (σ 2).1 ≠ 1 := fun h ↦
            absurd (σ.injective ((Fin.ext h).trans hσ0.symm)) (by decide)
          have hne2 : (σ 2).1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
          have := (σ 2).2; omega
        · have hσ0 : σ 0 = 2 := Fin.ext hs0
          have hσ2 : σ 2 = 0 := by rw [← hσ0, hi0]
          have hne0 : (σ 1).1 ≠ 0 := fun h ↦
            absurd (σ.injective ((Fin.ext h).trans hσ2.symm)) (by decide)
          have hne1 : (σ 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          have hne2 : (σ 1).1 ≠ 2 := fun h ↦
            absurd (σ.injective ((Fin.ext h).trans hσ0.symm)) (by decide)
          have := (σ 1).2; omega
  rcases hfix with ⟨i₀, hi₀⟩
  have hzi₀ : (z i₀).im = 0 := by
    have hconj : (starRingEnd ℂ) (z i₀) = z i₀ := by
      rw [← Complex.star_def]
      simpa only [hi₀] using (hσ i₀).symm
    exact Complex.conj_eq_iff_im.mp hconj
  let r : ℝ := (z i₀).re
  have hzr : z i₀ = (r : ℂ) := Complex.ext rfl (by simp [hzi₀])
  have hmem : z i₀ ∈ (s : Multiset ℂ) := by
    rw [← hz, Sym.mem_coe]; exact Sym.mem_ofFn.mpr ⟨i₀, rfl⟩
  have hroot : (Sym.toMonic s : Polynomial ℂ).IsRoot (z i₀) := Sym.mem_iff_isRoot.mp hmem
  rw [Polynomial.IsRoot.def, Sym.toMonic_coeffEquiv_symm, hzr,
    TauCeti.Polynomial.eval_monicOfCoeff] at hroot
  have hre : (((TauCeti.Polynomial.monicOfCoeff a).eval r : ℝ) : ℂ) = 0 := by
    rw [TauCeti.Polynomial.eval_monicOfCoeff]
    push_cast
    exact hroot
  exact ⟨r, Complex.ofReal_eq_zero.mp hre⟩

private lemma cubic_farebrother_real_iff (r B C : ℝ) :
    ((-1 < r ∧ r < 1) ∧ 0 < 1 + B + C ∧ 0 < 1 - B + C ∧ C < 1) ↔
      (-1 < -r * C ∧ -r * C < 1 ∧
        (-r * C) ^ 2 - 1 < (-r * C) * (B - r) - (C - r * B) ∧
        -(1 + (C - r * B)) < -r * C + (B - r) ∧
        -r * C + (B - r) < 1 + (C - r * B)) := by
  have hp1 : 1 + (C - r * B) + (-r * C + (B - r)) = (1 - r) * (1 + B + C) := by ring
  have hpm1 : 1 + (C - r * B) - (-r * C + (B - r)) = (1 + r) * (1 - B + C) := by ring
  have hfare : ((-r * C) * (B - r) - (C - r * B)) - ((-r * C) ^ 2 - 1) =
      (1 - C) * (1 + r * B + r ^ 2 * C) := by ring
  have hid_pos : 1 + r * B + r ^ 2 * C = r * (1 + B + C) + (1 - r) * (1 - r * C) := by ring
  have hid_neg : 1 + r * B + r ^ 2 * C = -r * (1 - B + C) + (1 + r) * (1 + r * C) := by ring
  constructor
  · rintro ⟨⟨hr_gt, hr_lt⟩, hBC1, hBC2, hC_lt⟩
    have hC_gt : -1 < C := by linarith
    have ha0 : -1 < -r * C ∧ -r * C < 1 := by
      rcases le_or_gt 0 r with hr0 | hr0 <;> constructor <;> nlinarith
    have hquad_pos : 0 < 1 + r * B + r ^ 2 * C := by
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [hid_pos]; nlinarith [ha0.1]
      · rw [hid_neg]; nlinarith [ha0.2]
    have hp1_pos : 0 < (1 - r) * (1 + B + C) := mul_pos (by linarith) hBC1
    have hpm1_pos : 0 < (1 + r) * (1 - B + C) := mul_pos (by linarith) hBC2
    have hfare_pos : 0 < (1 - C) * (1 + r * B + r ^ 2 * C) := mul_pos (by linarith) hquad_pos
    exact ⟨ha0.1, ha0.2, by linarith, by linarith, by linarith⟩
  · rintro ⟨ha0_gt, ha0_lt, hfare_lt, hpm1_lt, hp1_lt⟩
    have hf1 : 0 < (1 - r) * (1 + B + C) := by linarith
    have hf2 : 0 < (1 + r) * (1 - B + C) := by linarith
    have hf3 : 0 < (1 - C) * (1 + r * B + r ^ 2 * C) := by linarith
    have hr_lt : r < 1 := by
      by_contra hr_ge
      have hr_gt1 : 1 < r := lt_of_le_of_ne (not_lt.mp hr_ge)
        (fun h ↦ by rw [← h] at hf1; norm_num at hf1)
      have hBC1_neg : 1 + B + C < 0 := by
        rcases mul_pos_iff.mp hf1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have hC_lt1 : C < 1 := by by_contra hC; nlinarith [not_lt.mp hC, hr_gt1, ha0_gt]
      have hquad_neg : 1 + r * B + r ^ 2 * C < 0 := by
        rw [hid_pos]
        exact add_neg (mul_neg_of_pos_of_neg (by linarith) hBC1_neg)
          (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - C) hquad_neg]
    have hr_gt : -1 < r := by
      by_contra hr_le
      have hr_ltm1 : r < -1 := lt_of_le_of_ne (not_lt.mp hr_le)
        (fun h ↦ by rw [h] at hf2; norm_num at hf2)
      have hBC2_neg : 1 - B + C < 0 := by
        rcases mul_pos_iff.mp hf2 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have hC_lt1 : C < 1 := by by_contra hC; nlinarith [not_lt.mp hC, hr_ltm1, ha0_lt]
      have hquad_neg : 1 + r * B + r ^ 2 * C < 0 := by
        rw [hid_neg]
        exact add_neg (mul_neg_of_pos_of_neg (by linarith) hBC2_neg)
          (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - C) hquad_neg]
    have hBC1 : 0 < 1 + B + C := by rcases mul_pos_iff.mp hf1 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    have hBC2 : 0 < 1 - B + C := by rcases mul_pos_iff.mp hf2 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    have hquad_pos : 0 < 1 + r * B + r ^ 2 * C := by
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [hid_pos]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hr0 hBC1.le)
          (mul_pos (by linarith) (by linarith))
      · rw [hid_neg]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hBC2.le)
          (mul_pos (by linarith) (by linarith))
    have hC_lt : C < 1 := by rcases mul_pos_iff.mp hf3 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    exact ⟨⟨hr_gt, hr_lt⟩, hBC1, hBC2, hC_lt⟩

/-- Farebrother's characterization of the cubic Schur coefficient locus:
$\mathcal{C}_3(\mathbb{D}) = \{(a_0, a_1, a_2) \in \mathbb{R}^3 \mid -1 < a_0 < 1,\;
a_0^2 - 1 < a_0 a_2 - a_1,\; |a_0 + a_2| < 1 + a_1\}$. -/
theorem coeffLocus_three_openUnitDisk_eq :
    coeffLocus 3 openUnitDisk =
      {a : Fin 3 → ℝ | -1 < a 0 ∧ a 0 < 1 ∧ a 0 ^ 2 - 1 < a 0 * a 2 - a 1 ∧
        |a 0 + a 2| < 1 + a 1} := by
  ext a
  obtain ⟨r, hr⟩ := exists_real_root_cubic a
  rw [TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_three] at hr
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two] at hr
  let B : ℝ := a 2 + r
  let C : ℝ := a 1 + a 2 * r + r ^ 2
  have ha0 : a 0 = -r * C := by dsimp [C]; linarith
  have ha1 : a 1 = C - r * B := by dsimp [B, C]; ring
  have ha2 : a 2 = B - r := by dsimp [B]; ring
  have haeval_cubic : ∀ z : ℂ, Polynomial.aeval z (TauCeti.Polynomial.monicOfCoeff a) =
      (z - (r : ℂ)) * (z ^ 2 + (B : ℂ) * z + (C : ℂ)) := fun z ↦ by
    rw [aeval_monicOfCoeff_eq_eval, TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, ha0, ha1, ha2]
    push_cast; ring
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair B C
  rw [mem_coeffLocus_iff]
  simp only [mem_openUnitDisk_iff, haeval_cubic, mul_eq_zero, sub_eq_zero,
    hroots.quad_eq_zero_iff, Set.mem_ofPred_eq, abs_lt]
  have hall : (∀ z : ℂ, z = (r : ℂ) ∨ z = z₁ ∨ z = z₂ → ‖z‖ < 1) ↔
      ‖(r : ℂ)‖ < 1 ∧ ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 :=
    ⟨fun h ↦ ⟨h r (Or.inl rfl), h z₁ (Or.inr (Or.inl rfl)), h z₂ (Or.inr (Or.inr rfl))⟩,
      fun ⟨hr1, hz1, hz2⟩ z hz ↦ hz.elim (fun h ↦ h ▸ hr1)
        (fun h ↦ h.elim (fun h' ↦ h' ▸ hz1) (fun h' ↦ h' ▸ hz2))⟩
  rw [hall, Dynamics.jury_norm_lt_one_unconditional_iff hroots, Dynamics.monicQuadraticEval_one,
    Dynamics.monicQuadraticEval_neg_one, Complex.norm_real, Real.norm_eq_abs, abs_lt,
    ha0, ha1, ha2]
  exact cubic_farebrother_real_iff r B C

/-! ### 2. Degree-Two Coefficient Strata -/

/-- Real parts of the degree-two symmetric-power chart on a pair of complex roots
$(z_0, z_1) = (\alpha_0 + \beta_0 i, \alpha_1 + \beta_1 i)$: constant coefficient
$\alpha_0 \alpha_1 - \beta_0 \beta_1$ at index $0$ and linear coefficient
$-(\alpha_0 + \alpha_1)$ at index $1$. -/
theorem coeffEquiv_two_ofFn_re_eq (z : Fin 2 → ℂ) :
    (fun k : Fin 2 ↦ (Sym.coeffEquiv ℂ 2 (Sym.ofFn z) k).re) =
      ![(z 0).re * (z 1).re - (z 0).im * (z 1).im, -((z 0).re + (z 1).re)] := by
  ext k
  rw [Sym.coeffEquiv_ofFn_apply, Fin.prod_univ_two]
  have hquad : (Polynomial.X - Polynomial.C (z 0)) * (Polynomial.X - Polynomial.C (z 1)) =
      Polynomial.X ^ 2 - Polynomial.C (z 0 + z 1) * Polynomial.X +
        Polynomial.C (z 0 * z 1) := by
    simp only [map_add, map_mul]; ring
  rw [hquad]
  fin_cases k <;> simp [Complex.mul_re]

/-- The quadratic coefficient stratum $C_{0,1} \subseteq \mathbb{R}^2$ of degree-two Schur
polynomials $z^2 + a_1 z + a_0$ with a conjugate pair of non-real roots inside $\mathbb{D}$. -/
def c01Stratum : Set (Fin 2 → ℝ) :=
  {a | a 1 ^ 2 / 4 < a 0 ∧ a 0 < 1}

theorem c01Stratum_def :
    c01Stratum = {a : Fin 2 → ℝ | a 1 ^ 2 / 4 < a 0 ∧ a 0 < 1} := by rfl

@[simp, grind =] theorem mem_c01Stratum_iff {a : Fin 2 → ℝ} :
    a ∈ c01Stratum ↔ a 1 ^ 2 / 4 < a 0 ∧ a 0 < 1 := by rfl

/-- The quadratic coefficient stratum $C_{2,0} \subseteq \mathbb{R}^2$ of degree-two Schur
polynomials $z^2 + a_1 z + a_0$ with two real roots (counted with multiplicity) in $(-1, 1)$. -/
def c20Stratum : Set (Fin 2 → ℝ) :=
  {a | |a 1| - 1 < a 0 ∧ a 0 ≤ a 1 ^ 2 / 4 ∧ a 0 < 1}

theorem c20Stratum_def :
    c20Stratum = {a : Fin 2 → ℝ | |a 1| - 1 < a 0 ∧ a 0 ≤ a 1 ^ 2 / 4 ∧ a 0 < 1} := by rfl

@[simp, grind =] theorem mem_c20Stratum_iff {a : Fin 2 → ℝ} :
    a ∈ c20Stratum ↔ |a 1| - 1 < a 0 ∧ a 0 ≤ a 1 ^ 2 / 4 ∧ a 0 < 1 := by rfl

/-- Parametric root-pair characterization of `c01Stratum` as the image of conjugate non-real
root pairs $\alpha \pm \beta i \in \mathbb{D}$ ($\beta \ne 0$). -/
theorem c01Stratum_eq_setOf_exists_conjPair :
    c01Stratum = {a : Fin 2 → ℝ | ∃ α β : ℝ,
      a 1 = -2 * α ∧ a 0 = α ^ 2 + β ^ 2 ∧ α ^ 2 + β ^ 2 < 1 ∧ β ≠ 0} := by
  ext a
  rw [mem_c01Stratum_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hdisc, ha0⟩
    have hsq : Real.sqrt (a 0 - a 1 ^ 2 / 4) ^ 2 = a 0 - a 1 ^ 2 / 4 :=
      Real.sq_sqrt (by linarith)
    have hhalf : (-a 1 / 2) ^ 2 = a 1 ^ 2 / 4 := by ring
    exact ⟨-a 1 / 2, Real.sqrt (a 0 - a 1 ^ 2 / 4), by ring, by linarith, by linarith,
      ne_of_gt (Real.sqrt_pos.mpr (by linarith))⟩
  · rintro ⟨α, β, ha1, ha0, hlt, hβ⟩
    have hβ_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    exact ⟨by rw [ha1, ha0]; linarith [show (-2 * α) ^ 2 / 4 = α ^ 2 by ring], by linarith⟩

/-- Parametric root-pair characterization of `c20Stratum` as the image of real root pairs
$\alpha_1, \alpha_2 \in (-1, 1)$. -/
theorem c20Stratum_eq_setOf_exists_realPair :
    c20Stratum = {a : Fin 2 → ℝ | ∃ α₁ α₂ : ℝ,
      a 1 = -(α₁ + α₂) ∧ a 0 = α₁ * α₂ ∧ α₁ ^ 2 < 1 ∧ α₂ ^ 2 < 1} := by
  ext a
  rw [mem_c20Stratum_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨habs, hdisc, ha0_lt⟩
    let δ : ℝ := Real.sqrt (a 1 ^ 2 / 4 - a 0)
    have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
    have hδ_sq : δ ^ 2 = a 1 ^ 2 / 4 - a 0 := Real.sq_sqrt (by linarith)
    have ha1_abs_lt : |a 1| < 2 := by linarith
    have hgap : δ ^ 2 < (1 - |a 1| / 2) ^ 2 := by rw [hδ_sq]; linarith [sq_abs (a 1)]
    have hδ_lt : δ < 1 - |a 1| / 2 := by nlinarith [show 0 < 1 - |a 1| / 2 by linarith]
    have h1 : -|a 1| ≤ a 1 := neg_abs_le (a 1)
    have h2 : a 1 ≤ |a 1| := le_abs_self (a 1)
    refine ⟨-a 1 / 2 + δ, -a 1 / 2 - δ, by ring, by nlinarith [hδ_sq], ?_, ?_⟩
    · have hlt1 : |-a 1 / 2 + δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (-a 1 / 2 + δ), abs_nonneg (-a 1 / 2 + δ)]
    · have hlt2 : |-a 1 / 2 - δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (-a 1 / 2 - δ), abs_nonneg (-a 1 / 2 - δ)]
  · rintro ⟨α₁, α₂, ha1, ha0, hα1, hα2⟩
    have hb1 : -1 < α₁ ∧ α₁ < 1 := abs_lt.mp <| by
      nlinarith [show |α₁| ^ 2 < 1 by simpa [sq_abs] using hα1, abs_nonneg α₁]
    have hb2 : -1 < α₂ ∧ α₂ < 1 := abs_lt.mp <| by
      nlinarith [show |α₂| ^ 2 < 1 by simpa [sq_abs] using hα2, abs_nonneg α₂]
    have hp : 0 < (1 - α₁) * (1 - α₂) := mul_pos (by linarith) (by linarith)
    have hm : 0 < (1 + α₁) * (1 + α₂) := mul_pos (by linarith) (by linarith)
    refine ⟨?_, by rw [ha1, ha0]; nlinarith [sq_nonneg (α₁ - α₂)], ?_⟩
    · rw [sub_lt_iff_lt_add, add_comm, abs_lt, ha1, ha0]; constructor <;> nlinarith
    · rw [ha0]; rcases le_or_gt 0 α₁ with h0 | h0 <;> nlinarith

/-- The complex-root stratum `c01Stratum` and the real-root stratum `c20Stratum` are
disjoint. -/
theorem disjoint_c01Stratum_c20Stratum :
    Disjoint c01Stratum c20Stratum := by
  rw [Set.disjoint_iff]
  rintro a ⟨h1, h2⟩
  linarith [mem_c01Stratum_iff.mp h1, mem_c20Stratum_iff.mp h2]

/-- Decomposition of the quadratic Schur coefficient locus into its disjoint complex-root and
real-root strata: $\mathcal{C}_2(\mathbb{D}) = C_{0,1} \cup C_{2,0}$. -/
theorem coeffLocus_two_openUnitDisk_eq_c01Stratum_union_c20Stratum :
    coeffLocus 2 openUnitDisk = c01Stratum ∪ c20Stratum := by
  ext a
  rw [coeffLocus_two_openUnitDisk_eq, Set.mem_ofPred_eq, Set.mem_union, mem_c01Stratum_iff,
    mem_c20Stratum_iff]
  have habs_iff : |a 1| - 1 < a 0 ↔ -1 < a 0 + a 1 ∧ -1 < a 0 - a 1 := by
    rw [sub_lt_iff_lt_add, abs_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [habs_iff]
  refine ⟨fun ⟨ha0, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (lt_or_ge (a 1 ^ 2 / 4) (a 0)).elim (fun hlt ↦ Or.inl ⟨hlt, ha0⟩)
      (fun hle ↦ Or.inr ⟨⟨h1, h2⟩, hle, ha0⟩)
  · rcases h with ⟨hlt, ha0⟩ | ⟨⟨h1, h2⟩, _, ha0⟩
    · exact ⟨ha0, by nlinarith [sq_nonneg (a 1 / 2 + 1)],
        by nlinarith [sq_nonneg (a 1 / 2 - 1)]⟩
    · exact ⟨ha0, h1, h2⟩

/-- Omitting the upper bound $a_0 < 1$ from the real-root inequalities $|a_1| - 1 < a_0 \le
a_1^2 / 4$ admits the unbounded-tail point $(a_0, a_1) = (7/2, 4)$ outside
`coeffLocus 2 openUnitDisk`. -/
theorem unboundedTailC20_notMem_coeffLocus :
    (|(4 : ℝ)| - 1 < 7 / 2 ∧ (7 / 2 : ℝ) ≤ (4 : ℝ) ^ 2 / 4) ∧
      ![(7 / 2 : ℝ), 4] ∉ coeffLocus 2 openUnitDisk := by
  refine ⟨by norm_num, ?_⟩
  rw [coeffLocus_two_openUnitDisk_eq]; simp; norm_num

end Papers.arxiv_2503_11252
