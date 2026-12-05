module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeIIZeroStates
public import Papers.arxiv_2504_09565.SpectralSplitting

/-!
# Local Behavior of Type-II Edge Modes near $k = 0$ (`lem:EigenvecFormII`, `thm:CrossingCurveII`)

Sign-definite canonical zero-energy eigenvectors (`lem:EigenvecFormII`, repaired by sign case
with an explicit counterexample for $\delta_+ < 0 < \delta_-$), nonvanishing first-order
perturbation matrix element, linear Dirac-cone splitting (`thm:CrossingCurveII`), and non-vacuity
witness in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for
Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 4, Subsection 4.3, `L1276–1485`).

## Main declarations

* `Papers.«arxiv-2504.09565».lem_EigenvecFormII_pos_neg`: repaired `lem:EigenvecFormII` for
  $\delta_+ > 0 > \delta_-$, giving an orthonormal basis $\{\mathbf{w}^A, \mathbf{w}^B\}$ of
  $\ker \widehat{H}_{\mathrm{II}}(0)$ with
  $\mathbf{w}^A_n = (0, 0, 0, \mathrm{i} x_n, 0, -\mathrm{i} x_n)$ ($x_n > 0$) and
  $\mathbf{w}^B_n = (y_n, z_n, y_n, 0, 0, 0)$ ($y_n < 0$).
* `Papers.«arxiv-2504.09565».lem_EigenvecFormII_neg_pos`: swapped-sublattice form for
  $\delta_+ < 0 < \delta_-$ obtained by spatial reflection `unitaryFlipII`, with
  $\mathbf{w}^A_n = (0, 0, 0, y_n, z_n, y_n)$ ($y_n < 0$) and
  $\mathbf{w}^B_n = (-\mathrm{i} x_n, 0, \mathrm{i} x_n, 0, 0, 0)$ ($x_n > 0$).
* `Papers.«arxiv-2504.09565».lem_EigenvecFormII_neg_pos_counterexample`: concrete counterexample
  at $(b_+, \delta_+, b_-, \delta_-, c) = (60, -30, 60, 30, 50)$ refuting the printed
  $\delta_+ \delta_- < 0$ statement of `lem:EigenvecFormII` (`Manuscript_rev2.tex:1287–1293`;
  every nonzero $\mathbf{w}^A \in \ker_A$ has $w^A_{5,-1} \ne 0$).
* `Papers.«arxiv-2504.09565».inner_wA_hamIIDeriv0_wB_re_neg`,
  `Papers.«arxiv-2504.09565».inner_wA_hamIIDeriv0_wB_ne_zero`: strictly negative real
  off-diagonal first-order perturbation matrix element.
* `Papers.«arxiv-2504.09565».thm_CrossingCurveII`: linear Dirac-cone splitting
  $E_{\mathrm{II},\pm}(k) = \pm E_{\mathrm{II}}^{(1)} |k| + O(k^2)$ for all $\delta_+ \delta_- < 0$.
* `Papers.«arxiv-2504.09565».thm_CrossingCurveII_witness`: non-vacuity witness.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 4, Subsection 4.3:
- `L1287–1438` (`\label{lem:EigenvecFormII}`): `lem_EigenvecFormII_pos_neg`,
  `lem_EigenvecFormII_neg_pos`, `lem_EigenvecFormII_neg_pos_counterexample`.
- `L1279–1285`, `L1440–1481` (`\label{thm:CrossingCurveII}`): `inner_wA_hamIIDeriv0_wA`,
  `inner_wB_hamIIDeriv0_wB`, `inner_wA_hamIIDeriv0_wB_re_neg`,
  `inner_wA_hamIIDeriv0_wB_ne_zero`, `thm_CrossingCurveII`, `thm_CrossingCurveII_witness`.

## Formalization notes

In `Manuscript_rev2.tex` (`arXiv:2504.09565v2`), `L1287–1293` states `lem:EigenvecFormII` for
all $\delta_+ \delta_- < 0$ with $\mathbf{w}^A_n = (0, 0, 0, \mathrm{i} x_n, 0, -\mathrm{i} x_n)$
and $\mathbf{w}^B_n = (y_n, z_n, y_n, 0, 0, 0)$. This form holds for $\delta_+ > 0 > \delta_-$
(`lem_EigenvecFormII_pos_neg`), while for $\delta_+ < 0 < \delta_-$ the spatial reflection
`unitaryFlipII` swaps the sublattice forms (`lem_EigenvecFormII_neg_pos`) and every nonzero
$\mathbf{w}^A \in \ker_A$ satisfies $w^A_{5,-1} \ne 0$
(`lem_EigenvecFormII_neg_pos_counterexample`). The crossing theorem `thm:CrossingCurveII` holds
for all $\delta_+ \delta_- < 0$ (`thm_CrossingCurveII`).
-/

public section

noncomputable section

open Complex Filter Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Sign-definite coordinates of canonical Type-II zero states (`lem:EigenvecFormII`) -/

private def chiCoeffPosNeg (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then (mu3II bPlus δPlus)⁻¹ ^ n.toNat
  else if n = -1 then c / bMinus
  else c * mu3II bMinus δMinus / bMinus * (mu3II bMinus δMinus) ^ (-2 - n).toNat

private lemma canonicalChiPosNeg_eq_smul (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    canonicalChiPosNeg bPlus δPlus bMinus δMinus c n =
      (chiCoeffPosNeg bPlus δPlus bMinus δMinus c n : ℂ) • eigVec3II := by
  by_cases hn : 0 ≤ n
  · rw [canonicalChiPosNeg_of_nonneg _ _ _ _ _ hn]
    unfold chiCoeffPosNeg
    rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
  · by_cases h1 : n = -1
    · subst h1
      rw [canonicalChiPosNeg_neg_one]
      unfold chiCoeffPosNeg
      simp
    · rw [canonicalChiPosNeg_of_le_neg_two _ _ _ _ _ (by omega)]
      unfold chiCoeffPosNeg
      rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]

private lemma chiCoeffPosNeg_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (n : ℤ) :
    0 < chiCoeffPosNeg bPlus δPlus bMinus δMinus c n := by
  have h3P : 0 < mu3II bPlus δPlus := mu3II_pos hbP hbeP
  have h3M : 0 < mu3II bMinus δMinus := mu3II_pos hbM hbeM
  unfold chiCoeffPosNeg
  split_ifs <;> positivity

private lemma inv_pow_lt_inv_pow_of_neg_gt {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ < 0) (hμ₂ : 0 < μ₂)
    (hlt : μ₂ < -μ₁) {m : ℕ} (hm : 0 < m) :
    μ₁⁻¹ ^ m < μ₂⁻¹ ^ m := by
  have hpos : 0 < -μ₁ := by linarith
  have hinv : (-μ₁)⁻¹ < μ₂⁻¹ := inv_strictAnti₀ hμ₂ hlt
  have hpow : (-μ₁)⁻¹ ^ m < μ₂⁻¹ ^ m := pow_lt_pow_left₀ hinv (by positivity) hm.ne'
  have habs : |μ₁⁻¹ ^ m| = (-μ₁)⁻¹ ^ m := by
    rw [abs_pow, abs_inv, abs_of_neg hμ₁]
  exact (le_abs_self _).trans_lt (habs.symm ▸ hpow)

private lemma inv_pow_le_inv_pow_of_neg_gt {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ < 0) (hμ₂ : 0 < μ₂)
    (hlt : μ₂ < -μ₁) (k : ℕ) :
    μ₁⁻¹ ^ k ≤ μ₂⁻¹ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (inv_pow_lt_inv_pow_of_neg_gt hμ₁ hμ₂ hlt hk).le

private lemma canonicalXiF1_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) :
    0 < canonicalXiF1 bPlus δPlus bMinus δMinus c := by
  have h3P := mu3II_pos hbP hbeP
  have h3M := mu3II_pos hbM hbeM
  have ht2P := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.2.2.2.2.1.2.2.1.1
  rw [canonicalXiF1_def, canonicalXiA_def]
  positivity

private lemma canonicalXi_sub_eq_ofReal_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) (n : ℤ) :
    ∃ y z : ℝ, y < 0 ∧
      canonicalXiPosNeg bPlus δPlus bMinus δMinus c n 0 -
        canonicalXiPosNeg bPlus δPlus bMinus δMinus c n 2 = (y : ℂ) ∧
      canonicalXiPosNeg bPlus δPlus bMinus δMinus c n 2 = (z : ℂ) := by
  have hLP := lem_PropMatEigII hbP hbeP hδP.ne'
  have hLM := lem_PropMatEigII hbM hbeM hδM.ne
  by_cases hn1 : 1 ≤ n
  · refine ⟨(mu2II bPlus δPlus) ^ (n - 1).toNat * (t2II bPlus δPlus - 1),
      (mu2II bPlus δPlus) ^ (n - 1).toNat, ?_, ?_, ?_⟩
    · exact mul_neg_of_pos_of_neg (pow_pos hLP.2.2.2.2.1.2.2.1 _)
        (sub_neg.mpr hLP.2.2.2.2.2.2.1.2.2.1.2)
    · rw [canonicalXiPosNeg_of_one_le _ _ _ _ _ hn1]
      simp only [Pi.smul_apply, smul_eq_mul, eigVec2II_zero, eigVec2II_two, mul_one]
      push_cast; ring
    · rw [canonicalXiPosNeg_of_one_le _ _ _ _ _ hn1]
      simp only [Pi.smul_apply, smul_eq_mul, eigVec2II_two, mul_one]
  · by_cases hn0 : n = 0
    · subst hn0
      have h3P := mu3II_pos hbP hbeP
      have ht2P := hLP.2.2.2.2.2.2.1.2.2.1.1
      refine ⟨-(t2II bPlus δPlus / mu3II bPlus δPlus),
        canonicalXiA bPlus bMinus c + t2II bPlus δPlus / mu3II bPlus δPlus,
        neg_lt_zero.mpr (div_pos ht2P h3P), ?_, ?_⟩
      · rw [canonicalXiPosNeg_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        push_cast; ring
      · rw [canonicalXiPosNeg_zero]
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · by_cases hnm1 : n = -1
      · subst hnm1
        refine ⟨-(c / (2 * bMinus)), canonicalXiF2 bPlus δPlus bMinus δMinus c,
          neg_lt_zero.mpr (by positivity), ?_, ?_⟩
        · rw [canonicalXiPosNeg_neg_one hbM hbeM hδM]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            canonicalXiF2_def]
          push_cast; ring
        · rw [canonicalXiPosNeg_neg_one hbM hbeM hδM]
          simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · set m : ℕ := (-1 - n).toNat
        have hm_pos : 0 < m := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        set h5 := canonicalXiH5 bPlus δPlus bMinus δMinus c
        set h6 := canonicalXiH6 bPlus δPlus bMinus δMinus c
        set μ₁ := mu1II bMinus δMinus
        set μ₂ := mu2II bMinus δMinus
        set μ₃ := mu3II bMinus δMinus
        set t₁ := t1II bMinus δMinus
        set t₂ := t2II bMinus δMinus
        set f₁ := canonicalXiF1 bPlus δPlus bMinus δMinus c
        set g := c / (2 * bMinus)
        refine ⟨h5 * μ₁⁻¹ ^ m * (t₁ - 1) + h6 * μ₂⁻¹ ^ m * (t₂ - 1),
          h5 * μ₁⁻¹ ^ m + h6 * μ₂⁻¹ ^ m, ?_, ?_, ?_⟩
        · have hμ₁_neg : μ₁ < 0 := by linarith [hLM.2.1]
          have hμ₂_pos : 0 < μ₂ := hLM.2.2.2.2.1.2.2.1
          have hμ₃_pos : 0 < μ₃ := mu3II_pos hbM hbeM
          have hlt_mu : μ₂ < -μ₁ := hLM.2.2.2.2.1.2.2.2
          have ht_diff : 0 < t₂ - t₁ := sub_pos.mpr hLM.2.2.2.2.2.2.1.2.2.2.1
          have ht1s : t₁ - 1 = μ₁ / μ₂ := hLM.2.2.2.2.2.2.1.2.2.2.2.1
          have ht2s : t₂ - 1 = μ₂ / μ₁ := hLM.2.2.2.2.2.2.1.2.2.2.2.2
          have ht1_eq : t₁ = -μ₃ / μ₂ := by
            simp only [t₁, μ₃, μ₂, t1II_def, mu3II_def]; field_simp [hbM.ne', hμ₂_pos.ne']
          have ht2_eq : t₂ = -μ₃ / μ₁ := by
            simp only [t₂, μ₃, μ₁, t2II_def, mu3II_def]; field_simp [hbM.ne', hμ₁_neg.ne]
          have hf₁_pos : 0 < f₁ := canonicalXiF1_pos hbP hbeP hbM hbeM hc hδP
          have hg_pos : 0 < g := by positivity
          have hdecomp : h5 * μ₁⁻¹ ^ m * (t₁ - 1) + h6 * μ₂⁻¹ ^ m * (t₂ - 1) =
              (1 / (t₂ - t₁)) *
                (f₁ * (μ₁⁻¹ ^ (k + 1) - μ₂⁻¹ ^ (k + 1)) +
                  g * (μ₃ / (μ₁ * μ₂)) * (μ₂⁻¹ ^ k - μ₁⁻¹ ^ k)) := by
            rw [hk, show h5 = (f₁ - t₂ * (f₁ + g)) / (t₁ - t₂) by
                  simp only [h5, f₁, g, t₁, t₂, canonicalXiH5_def, canonicalXiF2_def],
                show h6 = (t₁ * (f₁ + g) - f₁) / (t₁ - t₂) by
                  simp only [h6, f₁, g, t₁, t₂, canonicalXiH6_def, canonicalXiF2_def]]
            have htd1 : t₁ - t₂ ≠ 0 := by linarith
            have htd2 : t₂ - t₁ ≠ 0 := ht_diff.ne'
            have hpart1 : ((f₁ - t₂ * (f₁ + g)) / (t₁ - t₂)) * μ₁⁻¹ ^ (k + 1) * (t₁ - 1) +
                ((t₁ * (f₁ + g) - f₁) / (t₁ - t₂)) * μ₂⁻¹ ^ (k + 1) * (t₂ - 1) =
                (1 / (t₂ - t₁)) *
                  (f₁ * ((t₂ - 1) * (t₁ - 1) * (μ₁⁻¹ ^ (k + 1) - μ₂⁻¹ ^ (k + 1))) +
                    g * (t₂ * (t₁ - 1) * μ₁⁻¹ ^ (k + 1) -
                      t₁ * (t₂ - 1) * μ₂⁻¹ ^ (k + 1))) := by
              field_simp [htd1, htd2]; ring
            rw [hpart1]
            have hprod1 : (t₂ - 1) * (t₁ - 1) = 1 := by
              rw [ht1s, ht2s]; field_simp [hμ₁_neg.ne, hμ₂_pos.ne']
            have hterm_g : t₂ * (t₁ - 1) * μ₁⁻¹ ^ (k + 1) - t₁ * (t₂ - 1) * μ₂⁻¹ ^ (k + 1) =
                (μ₃ / (μ₁ * μ₂)) * (μ₂⁻¹ ^ k - μ₁⁻¹ ^ k) := by
              rw [ht1s, ht2s, ht1_eq, ht2_eq, pow_succ', pow_succ']
              field_simp [hμ₁_neg.ne, hμ₂_pos.ne']; ring
            rw [hprod1, one_mul, hterm_g]; ring
          rw [hdecomp]
          have hterm1 : f₁ * (μ₁⁻¹ ^ (k + 1) - μ₂⁻¹ ^ (k + 1)) < 0 :=
            mul_neg_of_pos_of_neg hf₁_pos
              (sub_neg.mpr (inv_pow_lt_inv_pow_of_neg_gt hμ₁_neg hμ₂_pos hlt_mu (Nat.succ_pos k)))
          have hterm2 : g * (μ₃ / (μ₁ * μ₂)) * (μ₂⁻¹ ^ k - μ₁⁻¹ ^ k) ≤ 0 := by
            have hcoef : g * (μ₃ / (μ₁ * μ₂)) < 0 :=
              mul_neg_of_pos_of_neg hg_pos
                (div_neg_of_pos_of_neg hμ₃_pos (mul_neg_of_neg_of_pos hμ₁_neg hμ₂_pos))
            have hdiff : 0 ≤ μ₂⁻¹ ^ k - μ₁⁻¹ ^ k :=
              sub_nonneg.mpr (inv_pow_le_inv_pow_of_neg_gt hμ₁_neg hμ₂_pos hlt_mu k)
            exact mul_nonpos_of_nonpos_of_nonneg hcoef.le hdiff
          exact mul_neg_of_pos_of_neg (one_div_pos.mpr ht_diff) (by linarith)
        · rw [canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ (by omega)]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigVec1II_zero, eigVec1II_two,
            eigVec2II_zero, eigVec2II_two, mul_one, h5, h6, μ₁, μ₂, t₁, t₂, m]
          push_cast; ring
        · rw [canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ (by omega)]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigVec1II_two, eigVec2II_two,
            mul_one, h5, h6, μ₁, μ₂, m]
          push_cast; ring

private lemma span_pair_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (u v : E) :
    Submodule.span ℂ {a • u, b • v} = Submodule.span ℂ {u, v} := by
  ext w
  simp only [Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x * a, y * b, by simp [mul_smul]⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨x * a⁻¹, y * b⁻¹, by
      rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one,
        mul_assoc, inv_mul_cancel₀ hb, mul_one]⟩

private lemma inner_eq_zero_of_mem_kerIISubA_kerIISubB {bPlus δPlus bMinus δMinus c : ℝ} {k : ℂ}
    {wA wB : EdgeState} (hA : wA ∈ kerIISubA bPlus δPlus bMinus δMinus c k)
    (hB : wB ∈ kerIISubB bPlus δPlus bMinus δMinus c k) :
    ⟪wA, wB⟫_ℂ = 0 := by
  have h012 := ((mem_kerIISubA_iff _ _ _ _ _ _ _).mp hA).2
  have h345 := ((mem_kerIISubB_iff _ _ _ _ _ _ _).mp hB).2
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [(h012 n).1, (h012 n).2.1, (h012 n).2.2, (h345 n).1, (h345 n).2.1, (h345 n).2.2]

/-- **Repaired Lemma `lem:EigenvecFormII` ($\delta_+ > 0 > \delta_-$):**
$\ker \widehat{H}_{\mathrm{II}}(0)$ admits an orthonormal basis $\{\mathbf{w}^A, \mathbf{w}^B\}$
with $\mathbf{w}^A_n = (0, 0, 0, \mathrm{i} x_n, 0, -\mathrm{i} x_n)$ ($x_n > 0$) and
$\mathbf{w}^B_n = (y_n, z_n, y_n, 0, 0, 0)$ ($y_n < 0$, $z_0 > 0$). -/
theorem lem_EigenvecFormII_pos_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    ∃ wA wB : EdgeState,
      wA ∈ kerIISubA bPlus δPlus bMinus δMinus c 0 ∧
      wB ∈ kerIISubB bPlus δPlus bMinus δMinus c 0 ∧
      ‖wA‖ = 1 ∧ ‖wB‖ = 1 ∧ ⟪wA, wB⟫_ℂ = 0 ∧
      LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap =
        Submodule.span ℂ {wA, wB} ∧
      ∃ x y z : ℤ → ℝ,
        (∀ n : ℤ, 0 < x n) ∧ (∀ n : ℤ, y n < 0) ∧ 0 < z 0 ∧
        (∀ n : ℤ, wA n = WithLp.toLp 2
          ![0, 0, 0, Complex.I * (x n : ℂ), 0, -(Complex.I * (x n : ℂ))]) ∧
        (∀ n : ℤ, wB n = WithLp.toLp 2 ![(y n : ℂ), (z n : ℂ), (y n : ℂ), 0, 0, 0]) := by
  let wA0 := canonicalWAPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM
  let wB0 := canonicalWBPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM
  have hwA0_ne : wA0 ≠ 0 := canonicalWAPosNeg_ne_zero hbP hbeP hbM hbeM hδP hδM
  have hwB0_ne : wB0 ≠ 0 := canonicalWBPosNeg_ne_zero hbP hbeP hbM hbeM hδP hδM
  have hnA_pos : 0 < ‖wA0‖ := norm_pos_iff.mpr hwA0_ne
  have hnB_pos : 0 < ‖wB0‖ := norm_pos_iff.mpr hwB0_ne
  let cA : ℂ := ((‖wA0‖⁻¹ : ℝ) : ℂ)
  let cB : ℂ := ((‖wB0‖⁻¹ : ℝ) : ℂ)
  let wA : EdgeState := cA • wA0
  let wB : EdgeState := cB • wB0
  have hcA_ne : cA ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hnA_pos.ne')
  have hcB_ne : cB ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hnB_pos.ne')
  have hwA_mem : wA ∈ kerIISubA bPlus δPlus bMinus δMinus c 0 :=
    Submodule.smul_mem _ cA (canonicalWAPosNeg_mem_kerIISubA hbP hbeP hbM hbeM hc hδP hδM)
  have hwB_mem : wB ∈ kerIISubB bPlus δPlus bMinus δMinus c 0 :=
    Submodule.smul_mem _ cB (canonicalWBPosNeg_mem_kerIISubB hbP hbeP hbM hbeM hc hδP hδM)
  have hwA_norm : ‖wA‖ = 1 := by
    simp only [wA, cA, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnA_pos)]
    exact inv_mul_cancel₀ hnA_pos.ne'
  have hwB_norm : ‖wB‖ = 1 := by
    simp only [wB, cB, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnB_pos)]
    exact inv_mul_cancel₀ hnB_pos.ne'
  have hspan : LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap =
      Submodule.span ℂ {wA, wB} := by
    rw [ker_hamII_zero_eq_span_pos_neg hbP hbeP hbM hbeM hc hδP hδM,
      span_pair_smul hcA_ne hcB_ne wA0 wB0]
  refine ⟨wA, wB, hwA_mem, hwB_mem, hwA_norm, hwB_norm,
    inner_eq_zero_of_mem_kerIISubA_kerIISubB hwA_mem hwB_mem, hspan, ?_⟩
  let x : ℤ → ℝ := fun n ↦ ‖wA0‖⁻¹ * chiCoeffPosNeg bPlus δPlus bMinus δMinus c n
  have hyz : ∀ n : ℤ, ∃ y z : ℝ, y < 0 ∧
      canonicalXiPosNeg bPlus δPlus bMinus δMinus c n 0 -
        canonicalXiPosNeg bPlus δPlus bMinus δMinus c n 2 = (y : ℂ) ∧
      canonicalXiPosNeg bPlus δPlus bMinus δMinus c n 2 = (z : ℂ) :=
    fun n ↦ canonicalXi_sub_eq_ofReal_neg hbP hbeP hbM hbeM hc hδP hδM n
  choose y0 z0 hy0_neg hy0_eq hz0_eq using hyz
  let y : ℤ → ℝ := fun n ↦ ‖wB0‖⁻¹ * y0 n
  let z : ℤ → ℝ := fun n ↦ ‖wB0‖⁻¹ * z0 n
  refine ⟨x, y, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact mul_pos (inv_pos.mpr hnA_pos) (chiCoeffPosNeg_pos hbP hbeP hbM hbeM hc n)
  · intro n
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnB_pos) (hy0_neg n)
  · have hz0_0 : z0 0 = canonicalXiA bPlus bMinus c + t2II bPlus δPlus / mu3II bPlus δPlus := by
      have h := hz0_eq 0
      rw [canonicalXiPosNeg_zero] at h
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      exact_mod_cast h.symm
    have h3P := mu3II_pos hbP hbeP
    have ht2P := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.2.2.2.2.1.2.2.1.1
    have hpos0 : 0 < z0 0 := by rw [hz0_0, canonicalXiA_def]; positivity
    exact mul_pos (inv_pos.mpr hnB_pos) hpos0
  · intro n
    have ha := canonicalWAPosNeg_apply (c := c) hbP hbeP hbM hbeM hδP hδM n
    have hχ := canonicalChiPosNeg_eq_smul bPlus δPlus bMinus δMinus c n
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · change cA * wA0 n 0 = 0; rw [ha.1, mul_zero]
    · change cA * wA0 n 1 = 0; rw [ha.2.1, mul_zero]
    · change cA * wA0 n 2 = 0; rw [ha.2.2.1, mul_zero]
    · change cA * wA0 n 3 = Complex.I * (x n : ℂ)
      rw [ha.2.2.2.1, hχ]
      simp only [cA, x, Pi.smul_apply, smul_eq_mul, eigVec3II_zero, eigVec3II_two, mul_zero,
        sub_zero]
      push_cast; ring
    · change cA * wA0 n 4 = 0
      rw [ha.2.2.2.2.1, hχ]
      simp
    · change cA * wA0 n 5 = -(Complex.I * (x n : ℂ))
      rw [ha.2.2.2.2.2, hχ]
      simp only [cA, x, Pi.smul_apply, smul_eq_mul, eigVec3II_zero, eigVec3II_two, mul_zero,
        sub_zero, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
  · intro n
    have hb := canonicalWBPosNeg_apply (c := c) hbP hbeP hbM hbeM hδP hδM n
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · change cB * wB0 n 0 = (y n : ℂ); rw [hb.1, hy0_eq n]; simp [cB, y]
    · change cB * wB0 n 1 = (z n : ℂ); rw [hb.2.1, hz0_eq n]; simp [cB, z]
    · change cB * wB0 n 2 = (y n : ℂ); rw [hb.2.2.1, hy0_eq n]; simp [cB, y]
    · change cB * wB0 n 3 = 0; rw [hb.2.2.2.1, mul_zero]
    · change cB * wB0 n 4 = 0; rw [hb.2.2.2.2.1, mul_zero]
    · change cB * wB0 n 5 = 0; rw [hb.2.2.2.2.2, mul_zero]

/-- **Swapped-sublattice form for $\delta_+ < 0 < \delta_-$:**
applying the spatial reflection `unitaryFlipII` to the $(\delta_-, \delta_+)$ basis produces an
orthonormal basis $\{\mathbf{w}^A, \mathbf{w}^B\}$ of $\ker \widehat{H}_{\mathrm{II}}(0)$ whose
sublattice profiles swap: $\mathbf{w}^A_n = (0, 0, 0, y_n, z_n, y_n)$ with $y_n < 0$ and
$z_{-1} > 0$, and $\mathbf{w}^B_n = (-\mathrm{i} x_n, 0, \mathrm{i} x_n, 0, 0, 0)$ with
$x_n > 0$. -/
theorem lem_EigenvecFormII_neg_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : δPlus < 0) (hδM : 0 < δMinus) :
    ∃ wA wB : EdgeState,
      wA ∈ kerIISubA bPlus δPlus bMinus δMinus c 0 ∧
      wB ∈ kerIISubB bPlus δPlus bMinus δMinus c 0 ∧
      ‖wA‖ = 1 ∧ ‖wB‖ = 1 ∧ ⟪wA, wB⟫_ℂ = 0 ∧
      LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap =
        Submodule.span ℂ {wA, wB} ∧
      ∃ x y z : ℤ → ℝ,
        (∀ n : ℤ, 0 < x n) ∧ (∀ n : ℤ, y n < 0) ∧ 0 < z (-1) ∧
        (∀ n : ℤ, wA n = WithLp.toLp 2 ![0, 0, 0, (y n : ℂ), (z n : ℂ), (y n : ℂ)]) ∧
        (∀ n : ℤ, wB n = WithLp.toLp 2
          ![-(Complex.I * (x n : ℂ)), 0, Complex.I * (x n : ℂ), 0, 0, 0]) := by
  obtain ⟨uA, uB, huA_mem, huB_mem, huA_norm, huB_norm, huAB_orth, hu_span,
    x0, y0, z0, hx0, hy0, hz0, huA_form, huB_form⟩ :=
    lem_EigenvecFormII_pos_neg hbM hbeM hbP hbeP hc hδM hδP
  let wA : EdgeState := unitaryFlipII uB
  let wB : EdgeState := unitaryFlipII uA
  have hwA_mem : wA ∈ kerIISubA bPlus δPlus bMinus δMinus c 0 :=
    (unitaryFlipII_mem_kerIISubA_iff bPlus δPlus bMinus δMinus c 0 uB).mpr (by simpa using huB_mem)
  have hwB_mem : wB ∈ kerIISubB bPlus δPlus bMinus δMinus c 0 :=
    (unitaryFlipII_mem_kerIISubB_iff bPlus δPlus bMinus δMinus c 0 uA).mpr (by simpa using huA_mem)
  have hspan : LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap =
      Submodule.span ℂ {wA, wB} := by
    ext v
    have hker_iff : v ∈ LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap ↔
        unitaryFlipII v ∈ LinearMap.ker (hamII bMinus δMinus bPlus δPlus c 0).toLinearMap := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      constructor
      · intro hv
        have := unitaryFlipII_conj_hamII bPlus δPlus bMinus δMinus c 0 v
        simpa [hv] using this.symm
      · intro hv
        have := unitaryFlipII_conj_hamII bPlus δPlus bMinus δMinus c 0 v
        rw [neg_zero, hv] at this
        exact unitaryFlipII.injective (by simpa using this)
    rw [hker_iff, hu_span, Submodule.mem_span_pair, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨b, a, ?_⟩
      apply unitaryFlipII.injective
      rw [map_add, map_smul, map_smul, unitaryFlipII_involutive, unitaryFlipII_involutive,
        add_comm]
      exact hab
    · rintro ⟨a, b, hab⟩
      refine ⟨b, a, ?_⟩
      rw [← hab, map_add, map_smul, map_smul, unitaryFlipII_involutive, unitaryFlipII_involutive,
        add_comm]
  refine ⟨wA, wB, hwA_mem, hwB_mem, by simp [wA, huB_norm], by simp [wB, huA_norm],
    by rw [unitaryFlipII.inner_map_map, ← inner_conj_symm, huAB_orth, map_zero], hspan,
    fun n ↦ x0 (-1 - n), fun n ↦ y0 (-1 - n), fun n ↦ z0 (-1 - n),
    fun n ↦ hx0 (-1 - n), fun n ↦ hy0 (-1 - n), by simpa using hz0, ?_, ?_⟩
  · intro n
    ext j
    rw [unitaryFlipII_apply, huB_form (-1 - n)]
    fin_cases j <;> rfl
  · intro n
    ext j
    rw [unitaryFlipII_apply, huA_form (-1 - n)]
    fin_cases j <;> rfl

/-- **Counterexample to the printed `lem:EigenvecFormII` (`Manuscript_rev2.tex:1287–1293`,
`arXiv:2504.09565v2`):** at admissible parameters
$(b_+, \delta_+, b_-, \delta_-, c) = (60, -30, 60, 30, 50)$ with $\delta_+ \delta_- < 0$, every
nonzero $\mathbf{w}^A \in \ker_A$ satisfies $w^A_{5,-1} \ne 0$ (site index `4 : Fin 6`), so there do
not exist zero-energy eigenvectors
$\mathbf{w}^A, \mathbf{w}^B \in \ker \widehat{H}_{\mathrm{II}}(0)$
with $\mathbf{w}^A_n = (0, 0, 0, \mathrm{i} x_n, 0, -\mathrm{i} x_n)$ ($x_n > 0$) and
$\mathbf{w}^B_n = (y_n, z_n, y_n, 0, 0, 0)$ ($y_n < 0$) for all $n \in \mathbb{Z}$. -/
theorem lem_EigenvecFormII_neg_pos_counterexample :
    (0 : ℝ) < 60 ∧ (0 : ℝ) < 60 + (-30) ∧ (0 : ℝ) < 60 ∧ (0 : ℝ) < 60 + 30 ∧
    (0 : ℝ) < 50 ∧ ((-30 : ℝ) * 30 < 0) ∧
    (∀ wA ∈ kerIISubA 60 (-30) 60 30 50 0, wA ≠ 0 → wA (-1) 4 ≠ 0) ∧
    ¬ ∃ wA wB : EdgeState,
      wA ∈ LinearMap.ker (hamII 60 (-30) 60 30 50 0).toLinearMap ∧
      wB ∈ LinearMap.ker (hamII 60 (-30) 60 30 50 0).toLinearMap ∧
      ∃ x y z : ℤ → ℝ,
        (∀ n : ℤ, 0 < x n) ∧ (∀ n : ℤ, y n < 0) ∧
        (∀ n : ℤ, wA n = WithLp.toLp 2
          ![0, 0, 0, Complex.I * (x n : ℂ), 0, -(Complex.I * (x n : ℂ))]) ∧
        (∀ n : ℤ, wB n = WithLp.toLp 2 ![(y n : ℂ), (z n : ℂ), (y n : ℂ), 0, 0, 0]) := by
  have hbP : (0 : ℝ) < 60 := by norm_num
  have hbeP : (0 : ℝ) < 60 + (-30) := by norm_num
  have hbM : (0 : ℝ) < 60 := by norm_num
  have hbeM : (0 : ℝ) < 60 + 30 := by norm_num
  have hc : (0 : ℝ) < 50 := by norm_num
  have hδP : (-30 : ℝ) < 0 := by norm_num
  have hδM : (0 : ℝ) < 30 := by norm_num
  have hall : ∀ wA ∈ kerIISubA 60 (-30) 60 30 50 0, wA ≠ 0 → wA (-1) 4 ≠ 0 := by
    intro wA hwA hwA_ne
    rw [kerIISubA_eq_span_neg_pos hbP hbeP hbM hbeM hc hδP hδM, Submodule.mem_span_singleton] at hwA
    obtain ⟨α, rfl⟩ := hwA
    have hα : α ≠ 0 := fun h0 ↦ hwA_ne (by simp [h0])
    have hval : unitaryFlipII (canonicalWBPosNeg 60 30 60 (-30) 50 hbM hbeM hbP hbeP hδM hδP)
        (-1) 4 = ((canonicalXiA 60 60 50 + t2II 60 30 / mu3II 60 30 : ℝ) : ℂ) := by
      rw [unitaryFlipII_apply]
      have h1 := (canonicalWBPosNeg_apply (c := 50) hbM hbeM hbP hbeP hδM hδP 0).2.1
      rw [show (-1 - (-1) : ℤ) = 0 by omega, show (4 : Fin 6).rev = 1 from rfl, h1,
        canonicalXiPosNeg_zero]
      simp
    have hpos : 0 < canonicalXiA 60 60 50 + t2II 60 30 / mu3II 60 30 := by
      have h3 := mu3II_pos hbM hbeM
      have ht2 := (lem_PropMatEigII hbM hbeM hδM.ne').2.2.2.2.2.2.1.2.2.1.1
      rw [canonicalXiA_def]
      positivity
    change α * unitaryFlipII (canonicalWBPosNeg 60 30 60 (-30) 50 hbM hbeM hbP hbeP hδM hδP)
      (-1) 4 ≠ 0
    rw [hval]
    exact mul_ne_zero hα (Complex.ofReal_ne_zero.mpr hpos.ne')
  refine ⟨hbP, hbeP, hbM, hbeM, hc, by norm_num, hall, ?_⟩
  rintro ⟨wA, _, hwA_ker, _, x, _, _, hx, _, hwA_form, _⟩
  have hwA_mem : wA ∈ kerIISubA 60 (-30) 60 30 50 0 :=
    (mem_kerIISubA_iff 60 (-30) 60 30 50 0 wA).mpr ⟨hwA_ker, fun n ↦ by
      rw [hwA_form n]; exact ⟨rfl, rfl, rfl⟩⟩
  have hwA_ne : wA ≠ 0 := by
    intro h0
    have h3 : wA 0 3 = 0 := by rw [h0]; rfl
    rw [hwA_form 0] at h3
    have h3' : Complex.I * (x 0 : ℂ) = 0 := h3
    exact (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hx 0).ne')) h3'
  have h4 : wA (-1) 4 = 0 := by rw [hwA_form (-1)]; rfl
  exact hall wA hwA_mem hwA_ne h4

/-! ### 2. First-order perturbation matrix elements of $\widehat{H}_{\mathrm{II}}^{(1)}$ -/

private lemma cII_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbeP : 0 < bPlus + δPlus) (hbeM : 0 < bMinus + δMinus) (hc : 0 < c) (n : ℤ) :
    0 < cII bPlus δPlus bMinus δMinus c n := by
  by_cases hn0 : 0 ≤ n
  · rw [cII_of_nonneg _ _ _ _ _ hn0]; exact hbeP
  · by_cases hnm1 : n = -1
    · subst hnm1; rw [cII_neg_one]; exact hc
    · rw [cII_of_le_neg_two _ _ _ _ _ (by omega)]; exact hbeM

/-- Vanishing diagonal perturbation matrix element
$\langle \mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)} \mathbf{w}^A \rangle = 0$. -/
theorem inner_wA_hamIIDeriv0_wA {bPlus δPlus bMinus δMinus c : ℝ} {wA : EdgeState}
    (hwA : wA ∈ kerIISubA bPlus δPlus bMinus δMinus c 0) :
    ⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wA⟫_ℂ = 0 := by
  have h012 := ((mem_kerIISubA_iff _ _ _ _ _ _ _).mp hwA).2
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  have hD := hamIIDeriv0_apply bPlus δPlus bMinus δMinus c wA n
  simp [hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2, (h012 n).1, (h012 n).2.1, (h012 n).2.2,
    (h012 (n + 2)).2.1, (h012 (n - 1)).1]

/-- Vanishing diagonal perturbation matrix element
$\langle \mathbf{w}^B, \widehat{H}_{\mathrm{II}}^{(1)} \mathbf{w}^B \rangle = 0$. -/
theorem inner_wB_hamIIDeriv0_wB {bPlus δPlus bMinus δMinus c : ℝ} {wB : EdgeState}
    (hwB : wB ∈ kerIISubB bPlus δPlus bMinus δMinus c 0) :
    ⟪wB, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ = 0 := by
  have h345 := ((mem_kerIISubB_iff _ _ _ _ _ _ _).mp hwB).2
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  have hD := hamIIDeriv0_apply bPlus δPlus bMinus δMinus c wB n
  simp [hD.1, hD.2.1, hD.2.2.1, (h345 n).1, (h345 n).2.1, (h345 n).2.2,
    (h345 (n + 1)).2.2, (h345 (n - 2)).2.1]

/-- Strictly negative real off-diagonal perturbation matrix element
$\langle \mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)} \mathbf{w}^B \rangle$ for the
$\mathrm{i}$-phased sign-definite basis of `lem_EigenvecFormII_pos_neg`
(note that `Manuscript_rev2.tex:1464–1465`, `L1479` write the unphased expression omitting
conjugation on $\mathrm{i} x_n$, antisymmetry, and eigenvalues $\pm\mathrm{i} m$, whereas the true
Hermitian inner product is strictly negative real so $(\mathbf{w}^B, \widehat{H}_{\mathrm{II}}^{(1)}
\mathbf{w}^A) = (\mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)} \mathbf{w}^B)$ and the eigenvalues
of $\mathbf{M}_{0,\mathrm{II}}$ are $\pm|(\mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)}
\mathbf{w}^B)|$). -/
theorem inner_wA_hamIIDeriv0_wB_re_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbeP : 0 < bPlus + δPlus) (hbeM : 0 < bMinus + δMinus) (hc : 0 < c)
    {wA wB : EdgeState} {x y z : ℤ → ℝ}
    (hx : ∀ n : ℤ, 0 < x n) (hy : ∀ n : ℤ, y n < 0)
    (hwA : ∀ n : ℤ, wA n = WithLp.toLp 2
      ![0, 0, 0, Complex.I * (x n : ℂ), 0, -(Complex.I * (x n : ℂ))])
    (hwB : ∀ n : ℤ, wB n = WithLp.toLp 2 ![(y n : ℂ), (z n : ℂ), (y n : ℂ), 0, 0, 0]) :
    (⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ).re < 0 ∧
    (⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ).im = 0 := by
  have hterm : ∀ n : ℤ,
      ⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ =
        ((cII bPlus δPlus bMinus δMinus c (n - 1) * x n * y (n - 1) : ℝ) : ℂ) := fun n ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    have hD := hamIIDeriv0_apply bPlus δPlus bMinus δMinus c wB n
    have hA0 : wA n 0 = 0 := by rw [hwA n]; rfl
    have hA1 : wA n 1 = 0 := by rw [hwA n]; rfl
    have hA2 : wA n 2 = 0 := by rw [hwA n]; rfl
    have hA4 : wA n 4 = 0 := by rw [hwA n]; rfl
    have hA5 : wA n 5 = -(Complex.I * (x n : ℂ)) := by rw [hwA n]; rfl
    have hB0 : wB (n - 1) 0 = (y (n - 1) : ℂ) := by rw [hwB (n - 1)]; rfl
    have h5 : hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n 5 * star (wA n 5) =
        ((cII bPlus δPlus bMinus δMinus c (n - 1) * x n * y (n - 1) : ℝ) : ℂ) := by
      rw [hD.2.2.2.2.2, hB0, hA5]
      simp only [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      calc (-Complex.I * (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * (y (n - 1) : ℂ)) *
            -((-Complex.I) * (x n : ℂ))
          = -(Complex.I ^ 2) * ((cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
              (x n : ℂ) * (y (n - 1) : ℂ)) := by ring
        _ = ((cII bPlus δPlus bMinus δMinus c (n - 1) * x n * y (n - 1) : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
    simp only [Pi.star_apply, hA0, hA1, hA2, hA4, hD.2.2.2.1, star_zero, mul_zero, zero_mul,
      zero_add, add_zero, h5]
  have hterm_pos : ∀ n : ℤ,
      0 < -(⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ).re := fun n ↦ by
    rw [hterm n, Complex.ofReal_re]
    have hneg : cII bPlus δPlus bMinus δMinus c (n - 1) * x n * y (n - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (cII_pos hbeP hbeM hc (n - 1)) (hx n)) (hy (n - 1))
    linarith
  have hhasC : HasSum (fun n : ℤ ↦ ⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ)
      ⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ :=
    lp.hasSum_inner wA (hamIIDeriv0 bPlus δPlus bMinus δMinus c wB)
  have hsumC : Summable fun n : ℤ ↦ ⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ :=
    hhasC.summable
  have hsumRe : Summable fun n : ℤ ↦
      (⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ).re :=
    (Complex.reCLM.hasSum hhasC).summable
  have hre_eq : (⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ).re =
      ∑' n : ℤ, (⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ).re := by
    rw [lp.inner_eq_tsum]
    exact Complex.reCLM.map_tsum hsumC
  have hneg_pos : 0 < -(⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ).re := by
    rw [hre_eq, ← tsum_neg]
    exact hsumRe.neg.tsum_pos (fun n ↦ (hterm_pos n).le) 0 (hterm_pos 0)
  have him_eq : (⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ).im = 0 := by
    have him : (⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ).im =
        ∑' n : ℤ, (⟪wA n, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB n⟫_ℂ).im := by
      rw [lp.inner_eq_tsum]
      exact Complex.imCLM.map_tsum hsumC
    rw [him]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rw [hterm n, Complex.ofReal_im]
  exact ⟨by linarith, him_eq⟩

/-- Nonvanishing off-diagonal perturbation matrix element
$\langle \mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)} \mathbf{w}^B \rangle \ne 0$ for the
sign-definite basis of `lem_EigenvecFormII_pos_neg` (strictly negative real; `L1469` and
`L1480`). -/
theorem inner_wA_hamIIDeriv0_wB_ne_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbeP : 0 < bPlus + δPlus) (hbeM : 0 < bMinus + δMinus) (hc : 0 < c)
    {wA wB : EdgeState} {x y z : ℤ → ℝ}
    (hx : ∀ n : ℤ, 0 < x n) (hy : ∀ n : ℤ, y n < 0)
    (hwA : ∀ n : ℤ, wA n = WithLp.toLp 2
      ![0, 0, 0, Complex.I * (x n : ℂ), 0, -(Complex.I * (x n : ℂ))])
    (hwB : ∀ n : ℤ, wB n = WithLp.toLp 2 ![(y n : ℂ), (z n : ℂ), (y n : ℂ), 0, 0, 0]) :
    ⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ ≠ 0 := by
  have hre := (inner_wA_hamIIDeriv0_wB_re_neg hbeP hbeM hc hx hy hwA hwB).1
  intro h0
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-! ### 3. Main Theorem `thm:CrossingCurveII` and Non-Vacuity Witness -/

private lemma thm_CrossingCurveII_pos_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    ∃ E₁ > 0, ∃ δ > 0, ∃ Eminus Eplus : ℝ → ℝ,
      (∀ k ∈ Metric.ball (0 : ℝ) δ,
        ∃ vminus vplus : EdgeState,
          vminus ≠ 0 ∧ vplus ≠ 0 ∧
          hamII bPlus δPlus bMinus δMinus c (k : ℂ) vminus = (Eminus k : ℂ) • vminus ∧
          hamII bPlus δPlus bMinus δMinus c (k : ℂ) vplus = (Eplus k : ℂ) • vplus) ∧
      (∀ k : ℝ, 0 < |k| → |k| < δ → Eminus k < 0 ∧ 0 < Eplus k) ∧
      (fun k : ℝ ↦ Eminus k - (-E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) ∧
      (fun k : ℝ ↦ Eplus k - (E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
  obtain ⟨wA, wB, hwA_mem, hwB_mem, hwA_norm, hwB_norm, hwAB_orth, hKer_span,
    x, y, z, hx, hy, _, hwA_form, hwB_form⟩ :=
    lem_EigenvecFormII_pos_neg hbP hbeP hbM hbeM hc hδP hδM
  have hIso := (thm_ZeroEigenvalueExistenceII_part1 hbP hbeP hbM hbeM hc
    (mul_neg_of_pos_of_neg hδP hδM)).2
  have hOff := inner_wA_hamIIDeriv0_wB_ne_zero hbeP hbeM hc hx hy hwA_form hwB_form
  obtain ⟨δ, hδ, Eminus, Eplus, heig, hsign, hOm, hOp⟩ :=
    linear_dirac_splitting_of_twofold_ker
      (hamII bPlus δPlus bMinus δMinus c) (hamIIDeriv0 bPlus δPlus bMinus δMinus c) wA wB
      (analyticOnNhd_hamII bPlus δPlus bMinus δMinus c)
      (hasDerivAt_hamII_zero bPlus δPlus bMinus δMinus c)
      (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c)
      hIso hKer_span hwA_norm hwB_norm hwAB_orth
      (inner_wA_hamIIDeriv0_wA hwA_mem) (inner_wB_hamIIDeriv0_wB hwB_mem) hOff
  exact ⟨‖⟪wA, hamIIDeriv0 bPlus δPlus bMinus δMinus c wB⟫_ℂ‖, norm_pos_iff.mpr hOff,
    δ, hδ, Eminus, Eplus, heig, hsign, hOm, hOp⟩

/-- **Theorem `thm:CrossingCurveII`:**
When $\delta_+ \delta_- < 0$, there exist a positive slope $E_{\mathrm{II}}^{(1)} > 0$,
$\delta > 0$, and two real point-spectrum branches $E_{\mathrm{II},-}(k) < 0 <
E_{\mathrm{II},+}(k)$ ($0 < |k| < \delta$) with genuine nonzero eigenvectors satisfying
$E_{\mathrm{II},\pm}(k) = \pm E_{\mathrm{II}}^{(1)} |k| + O(k^2)$ as $k \to 0$. -/
theorem thm_CrossingCurveII {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hprod : δPlus * δMinus < 0) :
    ∃ E₁ > 0, ∃ δ > 0, ∃ Eminus Eplus : ℝ → ℝ,
      (∀ k ∈ Metric.ball (0 : ℝ) δ,
        ∃ vminus vplus : EdgeState,
          vminus ≠ 0 ∧ vplus ≠ 0 ∧
          hamII bPlus δPlus bMinus δMinus c (k : ℂ) vminus = (Eminus k : ℂ) • vminus ∧
          hamII bPlus δPlus bMinus δMinus c (k : ℂ) vplus = (Eplus k : ℂ) • vplus) ∧
      (∀ k : ℝ, 0 < |k| → |k| < δ → Eminus k < 0 ∧ 0 < Eplus k) ∧
      (fun k : ℝ ↦ Eminus k - (-E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) ∧
      (fun k : ℝ ↦ Eplus k - (E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
  have hδP_ne : δPlus ≠ 0 := left_ne_zero_of_mul hprod.ne
  rcases lt_or_gt_of_ne hδP_ne with hδP | hδP
  · have hδM : 0 < δMinus := by nlinarith
    obtain ⟨E₁, hE₁, δ, hδ, Eminus', Eplus', heig', hsign', hOm', hOp'⟩ :=
      thm_CrossingCurveII_pos_neg hbM hbeM hbP hbeP hc hδM hδP
    refine ⟨E₁, hE₁, δ, hδ, fun k ↦ Eminus' (-k), fun k ↦ Eplus' (-k), ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hnk : -k ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using hk
      obtain ⟨vm', vp', hvm'_ne, hvp'_ne, hvm'_eig, hvp'_eig⟩ := heig' (-k) hnk
      refine ⟨unitaryFlipII vm', unitaryFlipII vp',
        fun h ↦ hvm'_ne (unitaryFlipII.injective (by simpa using h)),
        fun h ↦ hvp'_ne (unitaryFlipII.injective (by simpa using h)), ?_, ?_⟩
      · have hconj := unitaryFlipII_conj_hamII bMinus δMinus bPlus δPlus c ((-k : ℝ) : ℂ) vm'
        rw [Complex.ofReal_neg, neg_neg] at hconj
        rw [← hconj, ← Complex.ofReal_neg, hvm'_eig, map_smul]
      · have hconj := unitaryFlipII_conj_hamII bMinus δMinus bPlus δPlus c ((-k : ℝ) : ℂ) vp'
        rw [Complex.ofReal_neg, neg_neg] at hconj
        rw [← hconj, ← Complex.ofReal_neg, hvp'_eig, map_smul]
    · intro k hk_pos hk_lt
      exact hsign' (-k) (by rwa [abs_neg]) (by rwa [abs_neg])
    · have htend : Tendsto (fun k : ℝ ↦ -k) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : ℝ))
      simpa only [Function.comp_def, abs_neg, neg_sq] using hOm'.comp_tendsto htend
    · have htend : Tendsto (fun k : ℝ ↦ -k) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : ℝ))
      simpa only [Function.comp_def, abs_neg, neg_sq] using hOp'.comp_tendsto htend
  · have hδM : δMinus < 0 := by nlinarith
    exact thm_CrossingCurveII_pos_neg hbP hbeP hbM hbeM hc hδP hδM

/-- Concrete non-vacuity witness showing all hypotheses of `thm_CrossingCurveII` are jointly
satisfiable at $(b_+, \delta_+, b_-, \delta_-, c) = (60, 30, 60, -30, 50)$. -/
theorem thm_CrossingCurveII_witness :
    ∃ bPlus δPlus bMinus δMinus c : ℝ,
      0 < bPlus ∧ 0 < bPlus + δPlus ∧ 0 < bMinus ∧ 0 < bMinus + δMinus ∧
      0 < c ∧ δPlus * δMinus < 0 :=
  ⟨60, 30, 60, -30, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end Papers.arxiv_2504_09565

end
