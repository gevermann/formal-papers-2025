module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan O'Loughlin, "Describing the Numerical
   Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky
   Transform", arXiv:2504.05481, https://arxiv.org/abs/2504.05481. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05481.Defs

/-!
# The Elliptical Range Theorem via Specht's Theorem

This module proves the Elliptical Range Theorem for $2 \times 2$ complex matrices from Specht's
three-trace unitary-similarity criterion, avoiding Joukowsky normal forms:

1. **Unitary orbit top-left entry criterion** (`Matrix.matTwo`,
   `Matrix.mem_numericalRange_fin_two_iff_exists_matTwo`): a complex scalar $p$ lies in the
   numerical range $W(A)$ of $A \in M_2(\mathbb{C})$ if and only if $A$ is unitarily equivalent to
   $\begin{pmatrix} p & x_{12} \\ x_{21} & x_{22} \end{pmatrix}$ for some
   $x_{12}, x_{21}, x_{22} \in \mathbb{C}$.
2. **Specht algebraic locus characterization** (`Matrix.numericalRange_fin_two_eq_specht_locus`,
   `Matrix.numericalRange_eq_foci_locus_of_trace_eq_zero`): eliminating $x_{22}$ and $x_{12} x_{21}$
   from Specht's three trace equations shows
   $$W(A) = \bigl\{p \in \mathbb{C} :
     2\,\lvert p(\mathrm{tr}(A) - p) - \det(A)\rvert \le
     \|A\|_{\mathrm{F}}^2 - \lvert p\rvert^2 - \lvert \mathrm{tr}(A) - p\rvert^2\bigr\},$$
   which for $\mathrm{tr}(A_0) = 0$ rearranges to the foci-locus inequality
   $\lvert p^2 + \det(A_0)\rvert + \lvert p^2\rvert \le \|A_0\|_{\mathrm{F}}^2 / 2$.
3. **Antipodal symmetry and squaring-map boundary characterization**
   (`Matrix.inner_matTwo_traceless_upperTriangular_antipodal`,
   `Matrix.neg_mem_numericalRange_iff_of_trace_eq_zero`,
   `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image_of_trace_eq_zero`,
   `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image`): traceless $2 \times 2$
   numerical ranges are symmetric under $p \mapsto -p$ without invoking Toeplitz--Hausdorff
   convexity, and $\partial W(A) = \mathrm{ellipseBoundary}(0, 1, a, b)$ ($a, b > 0$) if and only
   if $\{z^2 : z \in \partial W(A)\} =
   \mathrm{ellipseBoundary}((a^2 - b^2)/2, 1, (a^2 + b^2)/2, ab)$.
4. **Foci-locus ellipse characterization and the Elliptical Range Theorem**
   (`Complex.foci_locus_eq_ellipseSet`, `Complex.sq_foci_locus_eq_ellipseSet`,
   `Matrix.spechtPhaseAngle`, `Matrix.spechtNormalizedTwo`,
   `Matrix.numericalRange_fin_two_eq_ellipseSet_via_specht`,
   `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary_via_specht`): identifying the foci
   locus $\{w : \lvert w + d\rvert + \lvert w\rvert \le 2M\}$ and its preimage under $p \mapsto p^2$
   as solid planar ellipses recovers the explicit boundary and solid parametrizations of $W(A)$.
5. **Three-by-three Sibirskii algebraic characterization**
   (`Matrix.mem_numericalRange_fin_three_iff_exists_sibirskii_traces`): for
   $A \in M_3(\mathbb{C})$, $p \in W(A)$ if and only if there exists $B \in M_3(\mathbb{C})$ with
   $B_{0,0} = p$ matching all seven trace invariants of Specht's $3 \times 3$ criterion.

## Main declarations

- `Matrix.matTwo`, `Matrix.matTwo_def`, `Matrix.eq_matTwo`, `Matrix.trace_matTwo`,
  `Matrix.det_matTwo`, `Matrix.trace_matTwo_sq`, `Matrix.frobenius_norm_sq_matTwo`,
  `Matrix.mem_numericalRange_fin_two_iff_exists_matTwo`: explicit $2 \times 2$ matrix constructor
  and unitary-orbit characterization of $W(A)$.
- `Matrix.numericalRange_fin_two_eq_specht_locus`,
  `Matrix.numericalRange_eq_foci_locus_of_trace_eq_zero`: Specht trace-elimination locus for
  arbitrary and traceless $2 \times 2$ complex matrices.
- `Matrix.inner_matTwo_traceless_upperTriangular_antipodal`,
  `Matrix.neg_mem_numericalRange_iff_of_trace_eq_zero`,
  `Matrix.neg_mem_frontier_numericalRange_iff_of_trace_eq_zero`,
  `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image_of_trace_eq_zero`,
  `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image`: convexity-free traceless
  antipodal symmetry and squaring-map ellipse-boundary equivalence.
- `Complex.foci_locus_eq_ellipseSet`, `Complex.sq_foci_locus_eq_ellipseSet`: solid-ellipse
  characterizations of planar foci loci and their square-root preimages.
- `Matrix.spechtPhaseAngle`, `Matrix.spechtNormalizedTwo`,
  `Matrix.numericalRange_eq_ellipseSet_of_trace_eq_zero_of_det_im_eq_zero`,
  `Matrix.numericalRange_fin_two_eq_ellipseSet_via_specht`,
  `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary_via_specht`: phase normalization onto
  the nonnegative real determinant ray and the Elliptical Range Theorem deduced via Specht's
  criterion.
- `Matrix.mem_numericalRange_fin_three_iff_exists_sibirskii_traces`: seven-trace algebraic
  characterization of $W(A)$ for $3 \times 3$ complex matrices.

## Source correspondence

- `main.tex`, Section 3 (`\label{2.3}`, lines 770--975):
  - Lemma 3.1 (`\label{2.1}`, `\label{Apre}`, lines 816--830): `Matrix.matTwo`,
    `Matrix.mem_numericalRange_fin_two_iff_exists_matTwo`.
  - Theorem 3.2 (`\label{main2}`, `\label{1}`, `\label{2}`, `\label{3}`, `\label{2new}`,
    `\label{allequiv}`, `\label{ineq}`, lines 850--894):
    `Matrix.numericalRange_fin_two_eq_specht_locus`,
    `Matrix.numericalRange_eq_foci_locus_of_trace_eq_zero`.
  - Lemma 3.3 and Remark 3.4 (lines 901--950, `\label{star}`, `\label{-invariant}`):
    `Matrix.inner_matTwo_traceless_upperTriangular_antipodal`,
    `Matrix.neg_mem_numericalRange_iff_of_trace_eq_zero`,
    `Matrix.neg_mem_frontier_numericalRange_iff_of_trace_eq_zero`,
    `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image_of_trace_eq_zero`,
    `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image`.
  - Corollary 3.4 (lines 955--967): `Complex.foci_locus_eq_ellipseSet`,
    `Complex.sq_foci_locus_eq_ellipseSet`, `Matrix.spechtPhaseAngle`, `Matrix.spechtNormalizedTwo`,
    `Matrix.numericalRange_eq_ellipseSet_of_trace_eq_zero_of_det_im_eq_zero`,
    `Matrix.numericalRange_fin_two_eq_ellipseSet_via_specht`,
    `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary_via_specht`.
  - Remark 3.5 (lines 971--974):
    `Matrix.mem_numericalRange_fin_three_iff_exists_sibirskii_traces`.
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

section ComplexDecls
open Complex

namespace Papers.arxiv_2504_05481

namespace Complex

/-! ### Planar Foci Loci and Square-Root Preimage Ellipses -/

section FociLocus

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma mem_ellipseSet_zero_one_iff_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℂ) :
    p ∈ Complex.ellipseSet 0 1 a b ↔
      p.re ^ 2 + p.im ^ 2 ≤ a ^ 2 + b ^ 2 ∧
        b ^ 2 * p.re ^ 2 + a ^ 2 * p.im ^ 2 ≤ a ^ 2 * b ^ 2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hsum, hmul⟩ ↦ ?_⟩
  · rw [Complex.mem_ellipseSet_iff_exists_radial] at hp
    rcases hp with ⟨r, ⟨hr0, hr1⟩, t, _, hp_eq⟩
    have hre : p.re = r * (a * Real.cos t) := by
      have h := congrArg Complex.re hp_eq.symm
      simp only [zero_add, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
        Complex.I_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
        Complex.I_im, zero_add] at h
      linarith
    have him : p.im = r * (b * Real.sin t) := by
      have h := congrArg Complex.im hp_eq.symm
      simp only [zero_add, one_mul, Complex.mul_im, Complex.ofReal_re, Complex.add_im,
        Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, Complex.add_re, Complex.mul_re,
        sub_zero] at h
      linarith
    have hr_sq : r ^ 2 ≤ 1 := by nlinarith
    have hcos_sq : Real.cos t ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)]
    have hsin_sq : Real.sin t ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t)]
    rw [hre, him]
    refine ⟨?_, ?_⟩
    · have h1 : (r * (a * Real.cos t)) ^ 2 ≤ a ^ 2 := by
        calc (r * (a * Real.cos t)) ^ 2 = a ^ 2 * (r ^ 2 * Real.cos t ^ 2) := by ring
          _ ≤ a ^ 2 * (1 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul hr_sq hcos_sq (by positivity) zero_le_one) (sq_nonneg a)
          _ = a ^ 2 := by ring
      have h2 : (r * (b * Real.sin t)) ^ 2 ≤ b ^ 2 := by
        calc (r * (b * Real.sin t)) ^ 2 = b ^ 2 * (r ^ 2 * Real.sin t ^ 2) := by ring
          _ ≤ b ^ 2 * (1 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul hr_sq hsin_sq (by positivity) zero_le_one) (sq_nonneg b)
          _ = b ^ 2 := by ring
      linarith
    · calc b ^ 2 * (r * (a * Real.cos t)) ^ 2 + a ^ 2 * (r * (b * Real.sin t)) ^ 2
          = r ^ 2 * (a ^ 2 * b ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = r ^ 2 * (a ^ 2 * b ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ ≤ 1 * (a ^ 2 * b ^ 2) := mul_le_mul_of_nonneg_right hr_sq (by positivity)
        _ = a ^ 2 * b ^ 2 := one_mul _
  · rcases ha.eq_or_lt with rfl | ha_pos
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have hp0 : p = 0 := by apply Complex.ext <;> simp [show p.re = 0 by nlinarith,
          show p.im = 0 by nlinarith]
        subst hp0
        rw [Complex.mem_ellipseSet_iff_exists_radial]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, by positivity⟩, by simp⟩
      · have hx0 : p.re = 0 := by
          have hx_sq : p.re ^ 2 ≤ 0 :=
            nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos hb_pos)
          nlinarith
        have hy_abs : |p.im| ≤ b := by
          have hy_sq : |p.im| ^ 2 ≤ b ^ 2 := by rw [sq_abs]; nlinarith
          nlinarith [abs_nonneg p.im]
        rw [Complex.mem_ellipseSet_iff_exists_radial]
        by_cases hy_nonneg : 0 ≤ p.im
        · refine ⟨p.im / b, ⟨div_nonneg hy_nonneg hb_pos.le,
            (div_le_one hb_pos).mpr ((le_abs_self _).trans hy_abs)⟩,
            Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
          rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
          apply Complex.ext <;> simp [hx0, div_mul_cancel₀ _ hb_pos.ne']
        · push Not at hy_nonneg
          have hny : -p.im ≤ b := (le_abs.mpr (Or.inr le_rfl)).trans hy_abs
          refine ⟨-p.im / b, ⟨div_nonneg (by linarith) hb_pos.le, (div_le_one hb_pos).mpr hny⟩,
            3 * Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
          have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
            rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
              Real.cos_pi_div_two, neg_zero]
          have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
            rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
              Real.sin_pi_div_two]
          rw [hcos, hsin]
          apply Complex.ext <;> simp [hx0, div_mul_cancel₀ _ hb_pos.ne']
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have hy0 : p.im = 0 := by
          have hy_sq : p.im ^ 2 ≤ 0 :=
            nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos ha_pos)
          nlinarith
        have hx_abs : |p.re| ≤ a := by
          have hx_sq : |p.re| ^ 2 ≤ a ^ 2 := by rw [sq_abs]; nlinarith
          nlinarith [abs_nonneg p.re]
        rw [Complex.mem_ellipseSet_iff_exists_radial]
        by_cases hx_nonneg : 0 ≤ p.re
        · refine ⟨p.re / a, ⟨div_nonneg hx_nonneg ha_pos.le,
            (div_le_one ha_pos).mpr ((le_abs_self _).trans hx_abs)⟩,
            0, ⟨le_rfl, by positivity⟩, ?_⟩
          rw [Real.cos_zero, Real.sin_zero]
          apply Complex.ext <;> simp [hy0, div_mul_cancel₀ _ ha_pos.ne']
        · push Not at hx_nonneg
          have hnx : -p.re ≤ a := (le_abs.mpr (Or.inr le_rfl)).trans hx_abs
          refine ⟨-p.re / a, ⟨div_nonneg (by linarith) ha_pos.le, (div_le_one ha_pos).mpr hnx⟩,
            Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
          rw [Real.cos_pi, Real.sin_pi]
          apply Complex.ext <;> simp [hy0, div_mul_cancel₀ _ ha_pos.ne']
      · rw [Complex.mem_ellipseSet_zero_one_iff ha_pos hb_pos]
        have hab_pos : 0 < a ^ 2 * b ^ 2 := by positivity
        rw [div_pow, div_pow, div_add_div _ _ (pow_ne_zero 2 ha_pos.ne')
          (pow_ne_zero 2 hb_pos.ne'), div_le_one hab_pos]
        linarith

private lemma centered_foci_locus_iff_mem_ellipseSet {e M : ℝ} (heM : |e| ≤ M) (z : ℂ) :
    ‖z + (e : ℂ)‖ + ‖z - (e : ℂ)‖ ≤ 2 * M ↔
      z ∈ Complex.ellipseSet 0 1 M √(M ^ 2 - e ^ 2) := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg e).trans heM
  rcases hM_nonneg.eq_or_lt with rfl | hM_pos
  · have he0 : e = 0 := abs_nonpos_iff.mp heM
    subst he0
    rw [show √((0 : ℝ) ^ 2 - 0 ^ 2) = 0 by norm_num,
      mem_ellipseSet_zero_one_iff_mul_le le_rfl le_rfl]
    simp only [Complex.ofReal_zero, add_zero, sub_zero, mul_zero, ← norm_sq_eq_re_sq_add_im_sq]
    exact ⟨fun h ↦ ⟨by have hz0 : ‖z‖ = 0 := by linarith [norm_nonneg z]
                       simp [hz0], by simp⟩,
      fun ⟨h, _⟩ ↦ by nlinarith [norm_nonneg z]⟩
  · rcases heM.eq_or_lt with he_eq | he_lt
    · have he_sq : e ^ 2 = M ^ 2 := by rw [← sq_abs, he_eq]
      rw [show √(M ^ 2 - e ^ 2) = 0 by rw [he_sq, sub_self, Real.sqrt_zero],
        mem_ellipseSet_zero_one_iff_mul_le hM_pos.le le_rfl]
      set x : ℝ := z.re
      set y : ℝ := z.im
      have hr₁_sq : ‖z + (e : ℂ)‖ ^ 2 = (x + e) ^ 2 + y ^ 2 := by
        rw [norm_sq_eq_re_sq_add_im_sq]; simp [x, y]
      have hre_le₁ : |x + e| ≤ ‖z + (e : ℂ)‖ := by
        simpa [x] using Complex.abs_re_le_norm (z + (e : ℂ))
      have hre_le₂ : |x - e| ≤ ‖z - (e : ℂ)‖ := by
        simpa [x] using Complex.abs_re_le_norm (z - (e : ℂ))
      refine ⟨fun hsum ↦ ?_, fun ⟨hsum, hmul⟩ ↦ ?_⟩
      · have h2e : 2 * M ≤ |x + e| + |x - e| := by
          calc 2 * M = 2 * |e| := by rw [he_eq]
            _ = |(x + e) - (x - e)| := by
                  rw [show (x + e) - (x - e) = 2 * e by ring, abs_mul,
                    show |(2 : ℝ)| = 2 by norm_num]
            _ ≤ |x + e| + |x - e| := abs_sub _ _
        have heq₁ : ‖z + (e : ℂ)‖ = |x + e| := by linarith
        have hy0 : y = 0 := by
          have hsq_eq : ‖z + (e : ℂ)‖ ^ 2 = (x + e) ^ 2 := by rw [heq₁, sq_abs]
          nlinarith [hr₁_sq]
        have hx_le : |x| ≤ M := by
          have h2x : 2 * |x| ≤ |x + e| + |x - e| := by
            calc 2 * |x| = |(x + e) + (x - e)| := by
                    rw [show (x + e) + (x - e) = 2 * x by ring, abs_mul,
                      show |(2 : ℝ)| = 2 by norm_num]
              _ ≤ |x + e| + |x - e| := abs_add_le _ _
          linarith
        have hx_sq : x ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        exact ⟨by rw [hy0]; linarith, by rw [hy0]; simp⟩
      · have hy0 : y = 0 := by
          have hy_sq : y ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos hM_pos)
          nlinarith
        have hx_abs : |x| ≤ M := by
          have hx_sq : |x| ^ 2 ≤ M ^ 2 := by rw [sq_abs]; nlinarith
          nlinarith [abs_nonneg x]
        have hz_real : z = (x : ℂ) := by apply Complex.ext <;> simp [x, y, hy0]
        rw [hz_real, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx_abs
        rcases (abs_eq hM_pos.le).mp he_eq with rfl | rfl
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [show x + -M = x - M by ring, show x - -M = x + M by ring,
            abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have he_sq_lt : e ^ 2 < M ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg e]
      set B : ℝ := √(M ^ 2 - e ^ 2)
      have hB_pos : 0 < B := Real.sqrt_pos.mpr (sub_pos.mpr he_sq_lt)
      have hB_sq : B ^ 2 = M ^ 2 - e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr he_sq_lt.le)
      rw [Complex.mem_ellipseSet_zero_one_iff hM_pos hB_pos]
      set x : ℝ := z.re
      set y : ℝ := z.im
      set r₁ : ℝ := ‖z + (e : ℂ)‖
      set r₂ : ℝ := ‖z - (e : ℂ)‖
      have hr₁_nonneg : 0 ≤ r₁ := norm_nonneg _
      have hr₂_nonneg : 0 ≤ r₂ := norm_nonneg _
      have hr₁_sq : r₁ ^ 2 = (x + e) ^ 2 + y ^ 2 := by
        rw [norm_sq_eq_re_sq_add_im_sq]; simp [x, y]
      have hr₂_sq : r₂ ^ 2 = (x - e) ^ 2 + y ^ 2 := by
        rw [norm_sq_eq_re_sq_add_im_sq]; simp [x, y]
      have hdiff_le : |r₁ - r₂| ≤ 2 * |e| := by
        have h1 : |r₁ - r₂| ≤ ‖(z + (e : ℂ)) - (z - (e : ℂ))‖ := abs_norm_sub_norm_le _ _
        have h2 : (z + (e : ℂ)) - (z - (e : ℂ)) = ((2 * e : ℝ) : ℂ) := by push_cast; ring
        rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
        exact h1
      have hfactor_pos : 0 < 4 * M ^ 2 - (r₁ - r₂) ^ 2 := by
        have hlt : |r₁ - r₂| < 2 * M := hdiff_le.trans_lt (by linarith)
        have hsq_lt : (r₁ - r₂) ^ 2 < (2 * M) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (r₁ - r₂)]
        linarith
      have hsum_r : r₁ ^ 2 + r₂ ^ 2 = 2 * (x ^ 2 + e ^ 2 + y ^ 2) := by
        linear_combination hr₁_sq + hr₂_sq
      have hdiff_r : r₁ ^ 2 - r₂ ^ 2 = 4 * e * x := by
        linear_combination hr₁_sq - hr₂_sq
      have hid : (4 * M ^ 2 - (r₁ + r₂) ^ 2) * (4 * M ^ 2 - (r₁ - r₂) ^ 2) =
          16 * (M ^ 2 * B ^ 2 - (B ^ 2 * x ^ 2 + M ^ 2 * y ^ 2)) := by
        calc (4 * M ^ 2 - (r₁ + r₂) ^ 2) * (4 * M ^ 2 - (r₁ - r₂) ^ 2)
            = 16 * M ^ 4 - 8 * M ^ 2 * (r₁ ^ 2 + r₂ ^ 2) + (r₁ ^ 2 - r₂ ^ 2) ^ 2 := by ring
          _ = 16 * (M ^ 2 * B ^ 2 - (B ^ 2 * x ^ 2 + M ^ 2 * y ^ 2)) := by
                rw [hsum_r, hdiff_r, hB_sq]; ring
      have hMB_pos : 0 < M ^ 2 * B ^ 2 := by positivity
      have hdiv_iff : (x / M) ^ 2 + (y / B) ^ 2 ≤ 1 ↔
          B ^ 2 * x ^ 2 + M ^ 2 * y ^ 2 ≤ M ^ 2 * B ^ 2 := by
        rw [div_pow, div_pow, div_add_div _ _ (pow_ne_zero 2 hM_pos.ne')
          (pow_ne_zero 2 hB_pos.ne'), div_le_one hMB_pos]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hdiv_iff]
      refine ⟨fun hsum ↦ ?_, fun hcart ↦ ?_⟩
      · have hprod_nonneg : 0 ≤ (4 * M ^ 2 - (r₁ + r₂) ^ 2) * (4 * M ^ 2 - (r₁ - r₂) ^ 2) :=
          mul_nonneg (by nlinarith) hfactor_pos.le
        linarith [hid]
      · have hprod_nonneg : 0 ≤ (4 * M ^ 2 - (r₁ + r₂) ^ 2) * (4 * M ^ 2 - (r₁ - r₂) ^ 2) := by
          rw [hid]; linarith
        have hsq_le : 0 ≤ 4 * M ^ 2 - (r₁ + r₂) ^ 2 :=
          nonneg_of_mul_nonneg_left hprod_nonneg hfactor_pos
        nlinarith

/-- **Planar foci-locus solid-ellipse identity**: for real parameters `d, M : ℝ` satisfying
`|d| ≤ 2 * M`, the planar foci locus `{w : ℂ | ‖w + d‖ + ‖w‖ ≤ 2 * M}` with foci `-d` and `0` and
major diameter `2 * M` coincides with the solid ellipse
`Complex.ellipseSet (-d / 2) 1 M √(M ^ 2 - (d / 2) ^ 2)`. -/
theorem foci_locus_eq_ellipseSet {d M : ℝ} (hdM : |d| ≤ 2 * M) :
    {w : ℂ | ‖w + (d : ℂ)‖ + ‖w‖ ≤ 2 * M} =
      Complex.ellipseSet ((-d / 2 : ℝ) : ℂ) 1 M √(M ^ 2 - (d / 2) ^ 2) := by
  have heM : |d / 2| ≤ M := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  rw [Complex.ellipseSet_eq_image_zero_one]
  ext w
  simp only [Set.mem_ofPred_eq, mem_image, one_mul]
  refine ⟨fun hw ↦ ⟨w + ((d / 2 : ℝ) : ℂ), ?_, by push_cast; ring⟩,
    fun ⟨z, hz, hw_eq⟩ ↦ ?_⟩
  · rw [← centered_foci_locus_iff_mem_ellipseSet heM]
    have h1 : w + ((d / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) = w + (d : ℂ) := by push_cast; ring
    have h2 : w + ((d / 2 : ℝ) : ℂ) - ((d / 2 : ℝ) : ℂ) = w := by ring
    rwa [h1, h2]
  · rw [← centered_foci_locus_iff_mem_ellipseSet heM] at hz
    have h1 : w + (d : ℂ) = z + ((d / 2 : ℝ) : ℂ) := by rw [← hw_eq]; push_cast; ring
    have h2 : w = z - ((d / 2 : ℝ) : ℂ) := by rw [← hw_eq]; push_cast; ring
    rwa [h1, h2]

/-- **Square-root preimage of a planar foci locus**: for real parameters `d, M : ℝ` satisfying
`|d| ≤ 2 * M`, the preimage `{p : ℂ | ‖p ^ 2 + d‖ + ‖p ^ 2‖ ≤ 2 * M}` coincides with the centered
axis-aligned solid ellipse `Complex.ellipseSet 0 1 √(M - d / 2) √(M + d / 2)`. -/
theorem sq_foci_locus_eq_ellipseSet {d M : ℝ} (hdM : |d| ≤ 2 * M) :
    {p : ℂ | ‖p ^ 2 + (d : ℂ)‖ + ‖p ^ 2‖ ≤ 2 * M} =
      Complex.ellipseSet 0 1 √(M - d / 2) √(M + d / 2) := by
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdM
  set a : ℝ := √(M - d / 2)
  set b : ℝ := √(M + d / 2)
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = M - d / 2 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = M + d / 2 := Real.sq_sqrt (by linarith)
  ext p
  rw [Set.mem_ofPred_eq, mem_ellipseSet_zero_one_iff_mul_le ha_nonneg hb_nonneg]
  set x : ℝ := p.re
  set y : ℝ := p.im
  have hp_sq_norm : ‖p ^ 2‖ = x ^ 2 + y ^ 2 := by
    rw [norm_pow, norm_sq_eq_re_sq_add_im_sq]
  have hp_foci_sq : ‖p ^ 2 + (d : ℂ)‖ ^ 2 =
      (x ^ 2 - y ^ 2 + b ^ 2 - a ^ 2) ^ 2 + (2 * x * y) ^ 2 := by
    have hd_ab : d = b ^ 2 - a ^ 2 := by linarith
    rw [norm_sq_eq_re_sq_add_im_sq, hd_ab]
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_im, add_zero]
    ring
  have h2M : 2 * M = a ^ 2 + b ^ 2 := by linarith
  have hid : (a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2)) ^ 2 - ‖p ^ 2 + (d : ℂ)‖ ^ 2 =
      4 * (a ^ 2 * b ^ 2 - (b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2)) := by
    rw [hp_foci_sq]; ring
  rw [hp_sq_norm, h2M]
  refine ⟨fun hle ↦ ?_, fun ⟨hsum, hmul⟩ ↦ ?_⟩
  · have hsub_nonneg : 0 ≤ a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2) := by
      linarith [norm_nonneg (p ^ 2 + (d : ℂ))]
    have hsq_le : ‖p ^ 2 + (d : ℂ)‖ ^ 2 ≤ (a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2)) ^ 2 := by
      nlinarith [norm_nonneg (p ^ 2 + (d : ℂ))]
    exact ⟨by linarith, by linarith [hid]⟩
  · have hsub_nonneg : 0 ≤ a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2) := by linarith
    have hsq_le : ‖p ^ 2 + (d : ℂ)‖ ^ 2 ≤ (a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2)) ^ 2 := by
      linarith [hid]
    nlinarith [norm_nonneg (p ^ 2 + (d : ℂ))]

end FociLocus

end Complex

end Papers.arxiv_2504_05481

end ComplexDecls

section MatrixDecls
open Matrix

namespace Papers.arxiv_2504_05481

namespace Matrix

/-! ### Explicit $2 \times 2$ Matrices and Unitary-Orbit Characterization of $W(A)$ -/

section MatTwo

/-- The $2 \times 2$ complex matrix with first row `(a₀₀, a₀₁)` and second row `(a₁₀, a₁₁)`. -/
def matTwo (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a₀₀ else a₀₁)
    else (if j = 0 then a₁₀ else a₁₁)

/-- Definitional expansion of `Matrix.matTwo`. -/
theorem matTwo_def (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    matTwo a₀₀ a₀₁ a₁₀ a₁₁ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a₀₀ else a₀₁)
        else (if j = 0 then a₁₀ else a₁₁) := by rfl

@[simp, grind =]
theorem matTwo_zero_zero (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) : matTwo a₀₀ a₀₁ a₁₀ a₁₁ 0 0 = a₀₀ := by rfl

@[simp, grind =]
theorem matTwo_zero_one (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) : matTwo a₀₀ a₀₁ a₁₀ a₁₁ 0 1 = a₀₁ := by rfl

@[simp, grind =]
theorem matTwo_one_zero (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) : matTwo a₀₀ a₀₁ a₁₀ a₁₁ 1 0 = a₁₀ := by rfl

@[simp, grind =]
theorem matTwo_one_one (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) : matTwo a₀₀ a₀₁ a₁₀ a₁₁ 1 1 = a₁₁ := by rfl

/-- Decomposition of any $2 \times 2$ complex matrix `X` as
`matTwo (X 0 0) (X 0 1) (X 1 0) (X 1 1)`. -/
theorem eq_matTwo (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = matTwo (X 0 0) (X 0 1) (X 1 0) (X 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem conjTranspose_matTwo (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    (matTwo a₀₀ a₀₁ a₁₀ a₁₁)ᴴ = matTwo (conj a₀₀) (conj a₁₀) (conj a₀₁) (conj a₁₁) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTwo]

@[simp, grind =]
theorem trace_matTwo (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    (matTwo a₀₀ a₀₁ a₁₀ a₁₁).trace = a₀₀ + a₁₁ := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp, grind =]
theorem det_matTwo (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    (matTwo a₀₀ a₀₁ a₁₀ a₁₁).det = a₀₀ * a₁₁ - a₀₁ * a₁₀ := by
  simp [Matrix.det_fin_two]

@[simp, grind =]
theorem trace_matTwo_sq (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    (matTwo a₀₀ a₀₁ a₁₀ a₁₁ ^ 2).trace = a₀₀ ^ 2 + 2 * a₀₁ * a₁₀ + a₁₁ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, sq, Matrix.mul_apply, Fin.isValue,
    matTwo_zero_zero, matTwo_zero_one, matTwo_one_zero, matTwo_one_one]
  ring

@[grind =]
theorem trace_matTwo_mul_conjTranspose (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    (matTwo a₀₀ a₀₁ a₁₀ a₁₁ * (matTwo a₀₀ a₀₁ a₁₀ a₁₁)ᴴ).trace =
      ((‖a₀₀‖ ^ 2 + ‖a₀₁‖ ^ 2 + ‖a₁₀‖ ^ 2 + ‖a₁₁‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    conjTranspose_matTwo, Fin.isValue, matTwo_zero_zero, matTwo_zero_one, matTwo_one_zero,
    matTwo_one_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

@[simp, grind =]
theorem frobenius_norm_sq_matTwo (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    ‖matTwo a₀₀ a₀₁ a₁₀ a₁₁‖ ^ 2 = ‖a₀₀‖ ^ 2 + ‖a₀₁‖ ^ 2 + ‖a₁₀‖ ^ 2 + ‖a₁₁‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, matTwo_zero_zero, matTwo_zero_one, matTwo_one_zero, matTwo_one_one,
    Complex.normSq_eq_norm_sq]
  ring

/-- A scalar `p : ℂ` belongs to the numerical range `A.numericalRange` of a $2 \times 2$ complex
matrix `A` if and only if `matTwo p x₁₂ x₂₁ x₂₂` lies in `A.unitaryOrbit` for some
`x₁₂, x₂₁, x₂₂ : ℂ`. -/
theorem mem_numericalRange_fin_two_iff_exists_matTwo (A : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ) :
    p ∈ A.numericalRange ↔ ∃ x₁₂ x₂₁ x₂₂ : ℂ, matTwo p x₁₂ x₂₁ x₂₂ ∈ A.unitaryOrbit := by
  rw [mem_numericalRange_iff_exists_unitaryOrbit_diag A 0 p]
  refine ⟨fun ⟨X, hX, hX00⟩ ↦ ⟨X 0 1, X 1 0, X 1 1, ?_⟩,
    fun ⟨x₁₂, x₂₁, x₂₂, hmem⟩ ↦ ⟨matTwo p x₁₂ x₂₁ x₂₂, hmem, rfl⟩⟩
  rw [← hX00, ← eq_matTwo X]
  exact hX

end MatTwo

/-! ### Specht Algebraic Locus Characterization of $2 \times 2$ Numerical Ranges -/

section SpechtLocus

private lemma two_mul_det_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * A.det = A.trace ^ 2 - (A ^ 2).trace := by
  conv_lhs => rw [eq_matTwo A]
  conv_rhs => rw [eq_matTwo A]
  rw [det_matTwo, trace_matTwo, trace_matTwo_sq]
  ring

private lemma trace_mul_conjTranspose_eq_frobenius_norm_sq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * Aᴴ).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm A Aᴴ, ← frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

/-- **Specht locus characterization of $2 \times 2$ numerical ranges**: for every $2 \times 2$
complex matrix `A`, `A.numericalRange` equals
`{p : ℂ | 2 * ‖p * (A.trace - p) - A.det‖ ≤ ‖A‖ ^ 2 - ‖p‖ ^ 2 - ‖A.trace - p‖ ^ 2}`. -/
theorem numericalRange_fin_two_eq_specht_locus (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.numericalRange =
      {p : ℂ | 2 * ‖p * (A.trace - p) - A.det‖ ≤ ‖A‖ ^ 2 - ‖p‖ ^ 2 - ‖A.trace - p‖ ^ 2} := by
  ext p
  rw [mem_numericalRange_fin_two_iff_exists_matTwo, Set.mem_ofPred_eq]
  set Δ : ℂ := p * (A.trace - p) - A.det
  set S : ℝ := ‖A‖ ^ 2 - ‖p‖ ^ 2 - ‖A.trace - p‖ ^ 2
  refine ⟨fun ⟨x₁₂, x₂₁, x₂₂, hmem⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_unitaryOrbit_fin_two_iff] at hmem
    rcases hmem with ⟨htr, hsq, hfrob⟩
    rw [trace_matTwo] at htr
    rw [trace_matTwo_sq] at hsq
    rw [trace_matTwo_mul_conjTranspose, trace_mul_conjTranspose_eq_frobenius_norm_sq] at hfrob
    have hx₂₂ : x₂₂ = A.trace - p := eq_sub_of_add_eq' htr
    have hprod : x₁₂ * x₂₁ = Δ := by
      have hch := two_mul_det_fin_two A
      rw [← htr, ← hsq] at hch
      dsimp only [Δ]
      rw [← hx₂₂]
      linear_combination hch / 2
    have hfrob_re : ‖p‖ ^ 2 + ‖x₁₂‖ ^ 2 + ‖x₂₁‖ ^ 2 + ‖x₂₂‖ ^ 2 = ‖A‖ ^ 2 :=
      Complex.ofReal_injective hfrob
    rw [hx₂₂] at hfrob_re
    have hsum_sq : ‖x₁₂‖ ^ 2 + ‖x₂₁‖ ^ 2 = S := by dsimp only [S]; linarith
    calc 2 * ‖Δ‖ = 2 * ‖x₁₂ * x₂₁‖ := by rw [← hprod]
      _ = 2 * ‖x₁₂‖ * ‖x₂₁‖ := by rw [norm_mul]; ring
      _ ≤ ‖x₁₂‖ ^ 2 + ‖x₂₁‖ ^ 2 := by nlinarith [sq_nonneg (‖x₁₂‖ - ‖x₂₁‖)]
      _ = S := hsum_sq
  · have hplus_nonneg : 0 ≤ S + 2 * ‖Δ‖ := by linarith [norm_nonneg Δ]
    have hminus_nonneg : 0 ≤ S - 2 * ‖Δ‖ := by linarith
    have hminus_le_plus : S - 2 * ‖Δ‖ ≤ S + 2 * ‖Δ‖ := by linarith [norm_nonneg Δ]
    let u : ℝ := √(S + 2 * ‖Δ‖)
    let v : ℝ := √(S - 2 * ‖Δ‖)
    have hv_le_u : v ≤ u := Real.sqrt_le_sqrt hminus_le_plus
    have hu_sq : u ^ 2 = S + 2 * ‖Δ‖ := Real.sq_sqrt hplus_nonneg
    have hv_sq : v ^ 2 = S - 2 * ‖Δ‖ := Real.sq_sqrt hminus_nonneg
    let r₁ : ℝ := (u + v) / 2
    let r₂ : ℝ := (u - v) / 2
    have hr₁_nonneg : 0 ≤ r₁ := by dsimp only [r₁]; linarith [Real.sqrt_nonneg (S - 2 * ‖Δ‖)]
    have hr₂_nonneg : 0 ≤ r₂ := by dsimp only [r₂]; linarith
    have hr_prod : r₁ * r₂ = ‖Δ‖ := by dsimp only [r₁, r₂]; linear_combination (hu_sq - hv_sq) / 4
    have hr_sum : r₁ ^ 2 + r₂ ^ 2 = S := by
      dsimp only [r₁, r₂]; linear_combination (hu_sq + hv_sq) / 2
    let ω : ℂ := if Δ = 0 then 1 else Δ / (‖Δ‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      by_cases h0 : Δ = 0 <;> simp [ω, h0]
    have hω_mul : ((‖Δ‖ : ℝ) : ℂ) * ω = Δ := by
      by_cases h0 : Δ = 0
      · simp [ω, h0]
      · simp only [ω, h0, ↓reduceIte]
        exact mul_div_cancel₀ Δ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))
    refine ⟨(r₁ : ℂ) * ω, (r₂ : ℂ), A.trace - p, ?_⟩
    rw [mem_unitaryOrbit_fin_two_iff, trace_matTwo, trace_matTwo_sq, trace_matTwo_mul_conjTranspose,
      trace_mul_conjTranspose_eq_frobenius_norm_sq]
    have hx_prod : ((r₁ : ℂ) * ω) * (r₂ : ℂ) = Δ := by
      calc ((r₁ : ℂ) * ω) * (r₂ : ℂ) = ((r₁ * r₂ : ℝ) : ℂ) * ω := by push_cast; ring
        _ = ((‖Δ‖ : ℝ) : ℂ) * ω := by rw [hr_prod]
        _ = Δ := hω_mul
    refine ⟨by ring, ?_, ?_⟩
    · have hch := two_mul_det_fin_two A
      have hmul2 : 2 * ((r₁ : ℂ) * ω) * (r₂ : ℂ) = 2 * Δ := by
        linear_combination 2 * hx_prod
      rw [hmul2]
      dsimp only [Δ]
      linear_combination -hch
    · congr 1
      rw [norm_mul, hω_norm, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      dsimp only [S] at hr_sum
      linarith

/-- For a traceless $2 \times 2$ complex matrix `A₀`, the Specht locus characterization rearranges
to the foci-locus inequality
`A₀.numericalRange = {p : ℂ | ‖p ^ 2 + A₀.det‖ + ‖p ^ 2‖ ≤ ‖A₀‖ ^ 2 / 2}`. -/
theorem numericalRange_eq_foci_locus_of_trace_eq_zero {A₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A₀.trace = 0) :
    A₀.numericalRange = {p : ℂ | ‖p ^ 2 + A₀.det‖ + ‖p ^ 2‖ ≤ ‖A₀‖ ^ 2 / 2} := by
  rw [numericalRange_fin_two_eq_specht_locus]
  ext p
  simp only [Set.mem_ofPred_eq, htr, zero_sub, norm_neg, norm_pow]
  have h1 : p * -p - A₀.det = -(p ^ 2 + A₀.det) := by ring
  rw [h1, norm_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end SpechtLocus

/-! ### Antipodal Symmetry and Squaring-Map Boundary Characterization -/

section SquaringBoundary

/-- Explicit quadratic-form antipodal involution on a traceless upper-triangular $2 \times 2$
complex matrix `matTwo lam y 0 (-lam)`: mapping `(v₀, v₁) ↦ (-conj v₁, conj v₀)` preserves the
Euclidean norm while negating `⟪v, (matTwo lam y 0 (-lam)).toEuclideanLin v⟫_ℂ`. -/
theorem inner_matTwo_traceless_upperTriangular_antipodal (lam y : ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    let v' : EuclideanSpace ℂ (Fin 2) := !₂[-conj (v 1), conj (v 0)]
    ‖v'‖ = ‖v‖ ∧
      ⟪v', (matTwo lam y 0 (-lam)).toEuclideanLin v'⟫_ℂ =
        -⟪v, (matTwo lam y 0 (-lam)).toEuclideanLin v⟫_ℂ := by
  intro v'
  refine ⟨?_, ?_⟩
  · have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖-conj (v 1)‖ ^ 2 + ‖conj (v 0)‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
      rw [norm_neg, RCLike.norm_conj, RCLike.norm_conj, add_comm]
    nlinarith [norm_nonneg v', norm_nonneg v]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, v', cons_val_zero, cons_val_one, matTwo_zero_zero,
      matTwo_zero_one, matTwo_one_zero, matTwo_one_one, map_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring

/-- **Antipodal symmetry of traceless $2 \times 2$ numerical ranges** (proved directly from the
Specht locus without Toeplitz--Hausdorff convexity): if `A.trace = 0`, then
`-p ∈ A.numericalRange ↔ p ∈ A.numericalRange`. -/
theorem neg_mem_numericalRange_iff_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) (p : ℂ) :
    -p ∈ A.numericalRange ↔ p ∈ A.numericalRange := by
  rw [numericalRange_eq_foci_locus_of_trace_eq_zero htr]
  simp only [Set.mem_ofPred_eq, neg_sq]

/-- Antipodal symmetry of the topological frontier `frontier A.numericalRange` for any traceless
$2 \times 2$ complex matrix `A` (proved without Toeplitz--Hausdorff convexity). -/
theorem neg_mem_frontier_numericalRange_iff_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) (p : ℂ) :
    -p ∈ frontier A.numericalRange ↔ p ∈ frontier A.numericalRange := by
  have himg : (Homeomorph.neg ℂ) '' A.numericalRange = A.numericalRange := by
    ext z
    simp only [Homeomorph.coe_neg, mem_image]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (neg_mem_numericalRange_iff_of_trace_eq_zero htr w).mpr hw,
      fun hz ↦ ⟨-z, (neg_mem_numericalRange_iff_of_trace_eq_zero htr z).mpr hz, neg_neg z⟩⟩
  have hfr : (Homeomorph.neg ℂ) '' frontier A.numericalRange = frontier A.numericalRange := by
    rw [(Homeomorph.neg ℂ).image_frontier, himg]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hmem : -(-p) ∈ (Homeomorph.neg ℂ) '' frontier A.numericalRange := ⟨-p, hp, rfl⟩
    rwa [neg_neg, hfr] at hmem
  · have hmem : -p ∈ (Homeomorph.neg ℂ) '' frontier A.numericalRange := ⟨p, hp, rfl⟩
    rwa [hfr] at hmem

private lemma ellipseCurve_zero_one_sq (a b t : ℝ) :
    (Complex.ellipseCurve 0 1 a b t) ^ 2 =
      Complex.ellipseCurve (((a ^ 2 - b ^ 2) / 2 : ℝ) : ℂ) 1 ((a ^ 2 + b ^ 2) / 2) (a * b)
        (2 * t) := by
  rw [Complex.ellipseCurve_def, Complex.ellipseCurve_def, show 2 * t = t + t by ring,
    Real.cos_add, Real.sin_add]
  have hcs := Real.cos_sq_add_sin_sq t
  apply Complex.ext
  · simp only [zero_add, one_mul, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
      Complex.I_im, one_mul, zero_add]
    linear_combination ((a ^ 2 - b ^ 2) / 2) * hcs
  · simp only [zero_add, one_mul, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, Complex.add_re, Complex.mul_re,
      sub_zero]
    ring

private lemma neg_ellipseCurve_zero_one (a b t : ℝ) :
    -Complex.ellipseCurve 0 1 a b t = Complex.ellipseCurve 0 1 a b (t + Real.pi) := by
  rw [Complex.ellipseCurve_def, Complex.ellipseCurve_def, Real.cos_add_pi, Real.sin_add_pi]
  push_cast; ring

private lemma image_sq_ellipseBoundary_zero_one (a b : ℝ) :
    (fun z : ℂ ↦ z ^ 2) '' Complex.ellipseBoundary 0 1 a b =
      Complex.ellipseBoundary (((a ^ 2 - b ^ 2) / 2 : ℝ) : ℂ) 1 ((a ^ 2 + b ^ 2) / 2) (a * b) := by
  rw [Complex.ellipseBoundary_eq_range, Complex.ellipseBoundary_eq_range, ← Set.range_comp]
  ext w
  simp only [Set.mem_range, Function.comp_apply, ellipseCurve_zero_one_sq]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨2 * t, ht⟩,
    fun ⟨s, hs⟩ ↦ ⟨s / 2, by rw [mul_div_cancel₀ _ two_ne_zero, hs]⟩⟩

private lemma subset_ellipseBoundary_of_image_sq_subset {S : Set ℂ} {a b : ℝ}
    (hsub : (fun z : ℂ ↦ z ^ 2) '' S ⊆
      Complex.ellipseBoundary (((a ^ 2 - b ^ 2) / 2 : ℝ) : ℂ) 1 ((a ^ 2 + b ^ 2) / 2) (a * b)) :
    S ⊆ Complex.ellipseBoundary 0 1 a b := by
  intro z hz
  have hz2 := hsub (mem_image_of_mem (fun w : ℂ ↦ w ^ 2) hz)
  rw [Complex.ellipseBoundary_eq_range] at hz2 ⊢
  obtain ⟨s, hs⟩ := hz2
  have hsq : z ^ 2 = (Complex.ellipseCurve 0 1 a b (s / 2)) ^ 2 := by
    rw [ellipseCurve_zero_one_sq, mul_div_cancel₀ _ two_ne_zero, hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨s / 2, hpos.symm⟩
  · exact ⟨s / 2 + Real.pi, (neg_ellipseCurve_zero_one a b (s / 2)).symm.trans hneg.symm⟩

/-- **Squaring-map ellipse-boundary characterization for traceless $2 \times 2$ matrices**
(proved without Toeplitz--Hausdorff convexity): for any traceless $2 \times 2$ complex matrix `A`
and any real semi-axis parameters `a, b : ℝ`, `frontier A.numericalRange = ellipseBoundary 0 1 a b`
if and only if `(fun z ↦ z ^ 2) '' frontier A.numericalRange =
  ellipseBoundary ((a ^ 2 - b ^ 2) / 2) 1 ((a ^ 2 + b ^ 2) / 2) (a * b)`. -/
theorem frontier_numericalRange_eq_ellipseBoundary_iff_sq_image_of_trace_eq_zero
    {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) (a b : ℝ) :
    frontier A.numericalRange = Complex.ellipseBoundary 0 1 a b ↔
      (fun z : ℂ ↦ z ^ 2) '' frontier A.numericalRange =
        Complex.ellipseBoundary (((a ^ 2 - b ^ 2) / 2 : ℝ) : ℂ) 1 ((a ^ 2 + b ^ 2) / 2)
          (a * b) := by
  refine ⟨fun hfr ↦ hfr ▸ image_sq_ellipseBoundary_zero_one a b, fun hsq ↦ ?_⟩
  refine Subset.antisymm (subset_ellipseBoundary_of_image_sq_subset hsq.le) ?_
  rw [Complex.ellipseBoundary_eq_range]
  rintro _ ⟨t, rfl⟩
  have hw2 : (Complex.ellipseCurve 0 1 a b t) ^ 2 ∈
      (fun z : ℂ ↦ z ^ 2) '' frontier A.numericalRange := by
    rw [hsq, Complex.ellipseBoundary_eq_range]
    exact ⟨2 * t, (ellipseCurve_zero_one_sq a b t).symm⟩
  obtain ⟨z, hz, hzw⟩ := hw2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzw.symm with hpos | hneg
  · rwa [hpos]
  · rw [hneg]
    exact (neg_mem_frontier_numericalRange_iff_of_trace_eq_zero htr z).mpr hz

private lemma subsingleton_of_convex_of_subset_ellipseBoundary {K : Set ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hconv : Convex ℝ K)
    (hsub : K ⊆ Complex.ellipseBoundary 0 1 a b) :
    K.Subsingleton := by
  intro u hu v hv
  have hm : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ K :=
    hconv hu hv (by norm_num) (by norm_num) (by norm_num)
  have hu_eq := (Complex.mem_ellipseBoundary_zero_one_iff ha hb).mp (hsub hu)
  have hv_eq := (Complex.mem_ellipseBoundary_zero_one_iff ha hb).mp (hsub hv)
  have hm_eq := (Complex.mem_ellipseBoundary_zero_one_iff ha hb).mp (hsub hm)
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hm_eq
  have hdiff_zero : ((u.re - v.re) / (2 * a)) ^ 2 + ((u.im - v.im) / (2 * b)) ^ 2 = 0 := by
    have hpar : ((u.re - v.re) / (2 * a)) ^ 2 + ((u.im - v.im) / (2 * b)) ^ 2 =
        ((u.re / a) ^ 2 + (u.im / b) ^ 2) / 2 + ((v.re / a) ^ 2 + (v.im / b) ^ 2) / 2 -
          (((1 / 2 * u.re + 1 / 2 * v.re) / a) ^ 2 +
            ((1 / 2 * u.im + 1 / 2 * v.im) / b) ^ 2) := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [hpar, hu_eq, hv_eq, hm_eq]
    norm_num
  have hre_div : (u.re - v.re) / (2 * a) = 0 := by
    nlinarith [sq_nonneg ((u.re - v.re) / (2 * a)), sq_nonneg ((u.im - v.im) / (2 * b))]
  have him_div : (u.im - v.im) / (2 * b) = 0 := by
    nlinarith [sq_nonneg ((u.re - v.re) / (2 * a)), sq_nonneg ((u.im - v.im) / (2 * b))]
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha.ne'
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb.ne'
  have hre : u.re = v.re := sub_eq_zero.mp ((div_eq_zero_iff.mp hre_div).resolve_right h2a)
  have him : u.im = v.im := sub_eq_zero.mp ((div_eq_zero_iff.mp him_div).resolve_right h2b)
  exact Complex.ext hre him

/-- **Squaring-map characterization of elliptical numerical-range boundaries**: for any $2 \times 2$
complex matrix `A` and strictly positive semi-axes `0 < a` and `0 < b`,
`frontier A.numericalRange = Complex.ellipseBoundary 0 1 a b` if and only if
`(fun z ↦ z ^ 2) '' frontier A.numericalRange =
  Complex.ellipseBoundary ((a ^ 2 - b ^ 2) / 2) 1 ((a ^ 2 + b ^ 2) / 2) (a * b)`. -/
theorem frontier_numericalRange_eq_ellipseBoundary_iff_sq_image
    (A : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    frontier A.numericalRange = Complex.ellipseBoundary 0 1 a b ↔
      (fun z : ℂ ↦ z ^ 2) '' frontier A.numericalRange =
        Complex.ellipseBoundary (((a ^ 2 - b ^ 2) / 2 : ℝ) : ℂ) 1 ((a ^ 2 + b ^ 2) / 2)
          (a * b) := by
  refine ⟨fun hfr ↦ hfr ▸ image_sq_ellipseBoundary_zero_one a b, fun hsq ↦ ?_⟩
  set K : Set ℂ := A.numericalRange
  set B : Set ℂ := Complex.ellipseBoundary 0 1 a b
  set E : Set ℂ := Complex.ellipseSet 0 1 a b
  set c₂ : ℂ := (((a ^ 2 - b ^ 2) / 2 : ℝ) : ℂ)
  set a₂ : ℝ := (a ^ 2 + b ^ 2) / 2
  set b₂ : ℝ := a * b
  have hK_comp : IsCompact K := isCompact_numericalRange A
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_conv : Convex ℝ K := convex_numericalRange A
  have hfr_sub : frontier K ⊆ B := subset_ellipseBoundary_of_image_sq_subset hsq.le
  have hfr_ne : (frontier K).Nonempty := by
    have himg_ne : ((fun z : ℂ ↦ z ^ 2) '' frontier K).Nonempty := by
      rw [hsq]; exact Complex.ellipseBoundary_nonempty c₂ 1 a₂ b₂
    exact himg_ne.of_image
  obtain ⟨p₀, hp₀_fr⟩ := hfr_ne
  have hp₀_K : p₀ ∈ K := hK_closed.closure_eq ▸ hp₀_fr.1
  have hp₀_E : p₀ ∈ E := Complex.subset_ellipseSet 0 1 a b (hfr_sub hp₀_fr)
  have hK_sub_E : K ⊆ E := by
    intro z hz
    obtain ⟨r, ⟨hr0, hr1⟩, w, hw_fr, rfl⟩ :=
      Complex.subset_radial_frontier_of_isCompact hK_comp hp₀_K hz
    exact (Complex.convex_ellipseSet 0 1 a b) hp₀_E
      (Complex.subset_ellipseSet 0 1 a b (hfr_sub hw_fr))
      (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
  have hint_ne : (interior K).Nonempty := by
    by_contra hint_empty
    rw [Set.not_nonempty_iff_eq_empty] at hint_empty
    have hK_eq_fr : frontier K = K := by
      rw [frontier, hK_closed.closure_eq, hint_empty, sdiff_empty]
    have hK_sub_B : K ⊆ B := hK_eq_fr ▸ hfr_sub
    have hsub : K.Subsingleton :=
      subsingleton_of_convex_of_subset_ellipseBoundary ha hb hK_conv hK_sub_B
    have himg_sub : (Complex.ellipseBoundary c₂ 1 a₂ b₂).Subsingleton := by
      rw [← hsq, hK_eq_fr]; exact hsub.image _
    have hw₀_mem : Complex.ellipseCurve c₂ 1 a₂ b₂ 0 ∈ Complex.ellipseBoundary c₂ 1 a₂ b₂ := by
      rw [Complex.ellipseBoundary_eq_range]; exact ⟨0, rfl⟩
    have hwπ_mem :
        Complex.ellipseCurve c₂ 1 a₂ b₂ Real.pi ∈ Complex.ellipseBoundary c₂ 1 a₂ b₂ := by
      rw [Complex.ellipseBoundary_eq_range]; exact ⟨Real.pi, rfl⟩
    have heq_pts := himg_sub hw₀_mem hwπ_mem
    have hre_eq := congrArg Complex.re heq_pts
    rw [Complex.ellipseCurve_def, Complex.ellipseCurve_def] at hre_eq
    simp only [c₂, a₂, b₂, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, mul_one,
      mul_zero, mul_neg, Complex.ofReal_zero, Complex.add_re, Complex.ofReal_re, one_mul,
      add_zero] at hre_eq
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
  obtain ⟨q₀, hq₀_int⟩ := hint_ne
  let g : ℂ → ℝ := fun z ↦ (z.re / a) ^ 2 + (z.im / b) ^ 2
  have hg_q₀_lt : g q₀ < 1 := by
    have hq₀_le : g q₀ ≤ 1 :=
      (Complex.mem_ellipseSet_zero_one_iff ha hb).mp (hK_sub_E (interior_subset hq₀_int))
    refine lt_of_le_of_ne hq₀_le fun hg1 ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq₀_int)
    have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by simp [g, h0] at hg1
    let δ : ℝ := ε / (2 * ‖q₀‖)
    have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two (norm_pos_iff.mpr hq₀_ne))
    have hw_mem : (1 + δ) • q₀ ∈ E := hK_sub_E <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show (1 + δ) • q₀ - q₀ = δ • q₀ by rw [add_smul, one_smul, add_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg hδ.le]
      have hcalc : δ * ‖q₀‖ = ε / 2 := by
        simp only [δ]; field_simp [(norm_pos_iff.mpr hq₀_ne).ne']
      linarith
    have hw_le : g ((1 + δ) • q₀) ≤ 1 := (Complex.mem_ellipseSet_zero_one_iff ha hb).mp hw_mem
    have hw_eq : g ((1 + δ) • q₀) = (1 + δ) ^ 2 * g q₀ := by
      simp only [g, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.mul_im, add_zero]; ring
    rw [hw_eq, hg1, mul_one] at hw_le
    nlinarith
  have hE_sub_K : E ⊆ K := by
    intro w hw_E
    by_contra hw_not_K
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • q₀ + t • w
    have hγ_cont : Continuous γ := by unfold γ; fun_prop
    let S : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 1 ∧ γ t ∈ K}
    have h0_S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hq₀_int⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (hK_closed.preimage hγ_cont)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.1
    obtain ⟨⟨⟨ht₀_0, ht₀_1⟩, hγt₀_K⟩, ht₀_max⟩ := hS_comp.isGreatest_sSup ⟨0, h0_S⟩
    set t₀ : ℝ := sSup S
    have ht₀_lt_1 : t₀ < 1 :=
      lt_of_le_of_ne ht₀_1 fun ht1 ↦ hw_not_K (by simpa [γ, ht1] using hγt₀_K)
    have hγt₀_not_int : γ t₀ ∉ interior K := fun hint ↦ by
      have hopen : IsOpen (γ ⁻¹' interior K) := isOpen_interior.preimage hγ_cont
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hint)
      let δ : ℝ := min (ε / 2) (1 - t₀)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr ht₀_lt_1)
      have hmem_S : t₀ + δ ∈ S := by
        refine ⟨⟨by linarith, by linarith [min_le_right (ε / 2) (1 - t₀)]⟩,
          interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        linarith [min_le_left (ε / 2) (1 - t₀)]
      linarith [ht₀_max hmem_S]
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_0 fun ht0 ↦
      hγt₀_not_int (by simpa [γ, ← ht0] using hq₀_int)
    have hγt₀_fr : γ t₀ ∈ frontier K := ⟨subset_closure hγt₀_K, hγt₀_not_int⟩
    have hg_eq_1 : g (γ t₀) = 1 :=
      (Complex.mem_ellipseBoundary_zero_one_iff ha hb).mp (hfr_sub hγt₀_fr)
    have hg_w_le : g w ≤ 1 := (Complex.mem_ellipseSet_zero_one_iff ha hb).mp hw_E
    have hg_conv : g (γ t₀) ≤ (1 - t₀) * g q₀ + t₀ * g w := by
      simp only [g, γ, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
      have hdiff : (1 - t₀) * ((q₀.re / a) ^ 2 + (q₀.im / b) ^ 2) +
            t₀ * ((w.re / a) ^ 2 + (w.im / b) ^ 2) -
            (((1 - t₀) * q₀.re + t₀ * w.re) / a) ^ 2 -
            (((1 - t₀) * q₀.im + t₀ * w.im) / b) ^ 2 =
          t₀ * (1 - t₀) * (((q₀.re - w.re) / a) ^ 2 + ((q₀.im - w.im) / b) ^ 2) := by
        field_simp [ha.ne', hb.ne']; ring
      have hnonneg : 0 ≤ t₀ * (1 - t₀) *
          (((q₀.re - w.re) / a) ^ 2 + ((q₀.im - w.im) / b) ^ 2) :=
        mul_nonneg (mul_nonneg ht₀_pos.le (sub_pos.mpr ht₀_lt_1).le) (by positivity)
      linarith
    have hlt_1 : (1 - t₀) * g q₀ + t₀ * g w < 1 := by
      have h1 : (1 - t₀) * g q₀ < (1 - t₀) * 1 :=
        mul_lt_mul_of_pos_left hg_q₀_lt (sub_pos.mpr ht₀_lt_1)
      have h2 : t₀ * g w ≤ t₀ * 1 := mul_le_mul_of_nonneg_left hg_w_le ht₀_pos.le
      linarith
    linarith
  have hK_eq_E : K = E := Subset.antisymm hK_sub_E hE_sub_K
  rw [hK_eq_E]
  exact Complex.frontier_ellipseSet norm_one ha.le hb.le

end SquaringBoundary

/-! ### Phase Normalization and the Elliptical Range Theorem via Specht's Criterion -/

section EllipticalRangeViaSpecht

/-- For any traceless $2 \times 2$ complex matrix `A₀` with real determinant (`A₀.det.im = 0`),
`A₀.numericalRange` coincides with the axis-aligned centered solid ellipse
`Complex.ellipseSet 0 1 √(‖A₀‖ ^ 2 / 4 - A₀.det.re / 2) √(‖A₀‖ ^ 2 / 4 + A₀.det.re / 2)`. -/
theorem numericalRange_eq_ellipseSet_of_trace_eq_zero_of_det_im_eq_zero
    {A₀ : Matrix (Fin 2) (Fin 2) ℂ} (htr : A₀.trace = 0) (him : A₀.det.im = 0) :
    A₀.numericalRange =
      Complex.ellipseSet 0 1
        √(‖A₀‖ ^ 2 / 4 - A₀.det.re / 2)
        √(‖A₀‖ ^ 2 / 4 + A₀.det.re / 2) := by
  have hdet_eq : A₀.det = (A₀.det.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hdet_abs : |A₀.det.re| ≤ 2 * (‖A₀‖ ^ 2 / 4) := by
    have hnorm : ‖A₀.det‖ = |A₀.det.re| := by
      have h1 : ‖A₀.det‖ = ‖(A₀.det.re : ℂ)‖ := congrArg norm hdet_eq
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have hbd := two_mul_norm_det_le_frobenius_norm_sq_of_trace_eq_zero htr
    linarith
  rw [numericalRange_eq_foci_locus_of_trace_eq_zero htr, hdet_eq,
    show ‖A₀‖ ^ 2 / 2 = 2 * (‖A₀‖ ^ 2 / 4) by ring]
  exact Complex.sq_foci_locus_eq_ellipseSet hdet_abs

/-- Phase-normalization angle `-(A - (A.trace / 2) • 1).det.arg / 2` rotating the determinant of
the traceless part of a $2 \times 2$ complex matrix `A` onto the nonnegative real ray. -/
def spechtPhaseAngle (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  -(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.arg / 2

/-- Definitional expansion of `Matrix.spechtPhaseAngle`. -/
theorem spechtPhaseAngle_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    spechtPhaseAngle A =
      -(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.arg / 2 := by rfl

/-- Phase-normalized traceless $2 \times 2$ matrix
`exp (I * spechtPhaseAngle A) • (A - (A.trace / 2) • 1)` with nonnegative real determinant. -/
def spechtNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Complex.I * spechtPhaseAngle A) •
    (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional expansion of `Matrix.spechtNormalizedTwo`. -/
theorem spechtNormalizedTwo_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    spechtNormalizedTwo A =
      Complex.exp (Complex.I * spechtPhaseAngle A) •
        (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Reconstruction of `A` from `spechtNormalizedTwo A` and `A.trace / 2`. -/
theorem eq_exp_neg_smul_spechtNormalizedTwo_add (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = Complex.exp (-Complex.I * spechtPhaseAngle A) • spechtNormalizedTwo A +
      (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [spechtNormalizedTwo_def, smul_smul, ← Complex.exp_add,
    show -Complex.I * (spechtPhaseAngle A : ℂ) + Complex.I * (spechtPhaseAngle A : ℂ) = 0 by ring,
    Complex.exp_zero, one_smul, sub_add_cancel]

/-- The matrix `spechtNormalizedTwo A` has trace `0`. -/
@[simp, grind =]
theorem trace_spechtNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (spechtNormalizedTwo A).trace = 0 := by
  rw [spechtNormalizedTwo_def, trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

/-- The determinant of `spechtNormalizedTwo A` equals `‖det(A - (A.trace / 2) • 1)‖` in `ℂ`. -/
theorem det_spechtNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (spechtNormalizedTwo A).det =
      ((‖(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ : ℝ) : ℂ) := by
  set B : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [spechtNormalizedTwo_def, det_smul, Fintype.card_fin]
  have hexp_sq : Complex.exp (Complex.I * spechtPhaseAngle A) ^ 2 =
      Complex.exp (-Complex.I * B.det.arg) := by
    rw [sq, ← Complex.exp_add, spechtPhaseAngle_def]
    congr 1; push_cast; ring
  have hpolar : B.det = (‖B.det‖ : ℂ) * Complex.exp (Complex.I * B.det.arg) := by
    have h := (Complex.norm_mul_exp_arg_mul_I B.det).symm
    rwa [mul_comm _ Complex.I] at h
  calc Complex.exp (Complex.I * spechtPhaseAngle A) ^ 2 * B.det
      = Complex.exp (-Complex.I * B.det.arg) *
          ((‖B.det‖ : ℂ) * Complex.exp (Complex.I * B.det.arg)) := by
        rw [hexp_sq]; exact congrArg _ hpolar
    _ = (‖B.det‖ : ℂ) *
          (Complex.exp (-Complex.I * B.det.arg) * Complex.exp (Complex.I * B.det.arg)) := by ring
    _ = ((‖B.det‖ : ℝ) : ℂ) := by
        rw [← Complex.exp_add,
          show -Complex.I * (B.det.arg : ℂ) + Complex.I * (B.det.arg : ℂ) = 0 by ring,
          Complex.exp_zero, mul_one]

/-- The determinant of `spechtNormalizedTwo A` has zero imaginary part. -/
@[simp, grind =]
theorem det_spechtNormalizedTwo_im (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (spechtNormalizedTwo A).det.im = 0 := by
  rw [det_spechtNormalizedTwo]; simp

/-- Real part of `(spechtNormalizedTwo A).det`: `‖det(A - (A.trace / 2) • 1)‖`. -/
theorem det_spechtNormalizedTwo_re (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (spechtNormalizedTwo A).det.re =
      ‖(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ := by
  rw [det_spechtNormalizedTwo]; simp

/-- The real part of `(spechtNormalizedTwo A).det` is nonnegative. -/
theorem det_spechtNormalizedTwo_re_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ (spechtNormalizedTwo A).det.re := by
  rw [det_spechtNormalizedTwo_re]
  exact norm_nonneg _

/-- Phase normalization preserves the Frobenius norm of `A - (A.trace / 2) • 1`. -/
theorem frobenius_norm_spechtNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖spechtNormalizedTwo A‖ = ‖A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  rw [spechtNormalizedTwo_def, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    one_mul]

/-- **Elliptical Range Theorem via Specht's criterion (solid ellipse)**: for every $2 \times 2$
complex matrix `A`, `A.numericalRange` equals the solid planar ellipse centered at `A.trace / 2`,
oriented along `exp (-I * spechtPhaseAngle A)`, with semi-axes
`√(‖A₀‖ ^ 2 / 4 - Re(det A₀) / 2)` and `√(‖A₀‖ ^ 2 / 4 + Re(det A₀) / 2)` where
`A₀ = spechtNormalizedTwo A`. -/
theorem numericalRange_fin_two_eq_ellipseSet_via_specht (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.numericalRange =
      Complex.ellipseSet (A.trace / 2) (Complex.exp (-Complex.I * spechtPhaseAngle A))
        √(‖spechtNormalizedTwo A‖ ^ 2 / 4 - (spechtNormalizedTwo A).det.re / 2)
        √(‖spechtNormalizedTwo A‖ ^ 2 / 4 + (spechtNormalizedTwo A).det.re / 2) := by
  conv_lhs => rw [eq_exp_neg_smul_spechtNormalizedTwo_add A]
  rw [numericalRange_smul_add_smul_one,
    numericalRange_eq_ellipseSet_of_trace_eq_zero_of_det_im_eq_zero (trace_spechtNormalizedTwo A)
      (det_spechtNormalizedTwo_im A)]
  conv_rhs => rw [Complex.ellipseSet_eq_image_zero_one]
  exact Set.image_congr fun z _ ↦
    add_comm (Complex.exp (-Complex.I * spechtPhaseAngle A) * z) (A.trace / 2)

/-- **Elliptical Range Theorem via Specht's criterion (boundary parametrization)**: for every
$2 \times 2$ complex matrix `A`, the topological frontier `frontier A.numericalRange` equals
`Complex.ellipseBoundary (A.trace / 2) (exp (-I * spechtPhaseAngle A))` with semi-axes
`√(‖A₀‖ ^ 2 / 4 - Re(det A₀) / 2)` and `√(‖A₀‖ ^ 2 / 4 + Re(det A₀) / 2)` where
`A₀ = spechtNormalizedTwo A`. -/
theorem frontier_numericalRange_fin_two_eq_ellipseBoundary_via_specht
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frontier A.numericalRange =
      Complex.ellipseBoundary (A.trace / 2) (Complex.exp (-Complex.I * spechtPhaseAngle A))
        √(‖spechtNormalizedTwo A‖ ^ 2 / 4 - (spechtNormalizedTwo A).det.re / 2)
        √(‖spechtNormalizedTwo A‖ ^ 2 / 4 + (spechtNormalizedTwo A).det.re / 2) := by
  rw [numericalRange_fin_two_eq_ellipseSet_via_specht A]
  have hu : ‖Complex.exp (-Complex.I * spechtPhaseAngle A)‖ = 1 := by
    rw [show -Complex.I * (spechtPhaseAngle A : ℂ) =
        Complex.I * ((-spechtPhaseAngle A : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  exact Complex.frontier_ellipseSet hu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end EllipticalRangeViaSpecht

/-! ### Three-by-Three Sibirskii Seven-Trace Characterization of $W(A)$ -/

section SibirskiiThreeNumericalRange

/-- **Seven-trace algebraic characterization of $3 \times 3$ numerical ranges**: for every
$3 \times 3$ complex matrix `A` and scalar `p : ℂ`, `p ∈ A.numericalRange` if and only if there
exists `B : Matrix (Fin 3) (Fin 3) ℂ` with top-left entry `B 0 0 = p` matching all seven trace
invariants `tr(X)`, `tr(X^2)`, `tr(X Xᴴ)`, `tr(X^3)`, `tr(X^2 Xᴴ)`, `tr(X^2 (Xᴴ)^2)`, and
`tr(X^2 (Xᴴ)^2 X Xᴴ)` of `A`. -/
theorem mem_numericalRange_fin_three_iff_exists_sibirskii_traces
    (A : Matrix (Fin 3) (Fin 3) ℂ) (p : ℂ) :
    p ∈ A.numericalRange ↔
      ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
        B 0 0 = p ∧
        B.trace = A.trace ∧
        (B ^ 2).trace = (A ^ 2).trace ∧
        (B * Bᴴ).trace = (A * Aᴴ).trace ∧
        (B ^ 3).trace = (A ^ 3).trace ∧
        (B ^ 2 * Bᴴ).trace = (A ^ 2 * Aᴴ).trace ∧
        (B ^ 2 * (Bᴴ) ^ 2).trace = (A ^ 2 * (Aᴴ) ^ 2).trace ∧
        (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace = (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace := by
  rw [mem_numericalRange_iff_exists_unitaryOrbit_diag A 0 p]
  refine exists_congr fun B ↦ ?_
  rw [mem_unitaryOrbit_fin_three_iff B A, and_comm]

end SibirskiiThreeNumericalRange

end Matrix

end Papers.arxiv_2504_05481

end MatrixDecls
