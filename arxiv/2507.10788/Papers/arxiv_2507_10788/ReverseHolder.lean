module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "A note on the Muckenhoupt class $A_1(\mathbb{R})$", arXiv:2507.10788,
   https://arxiv.org/abs/2507.10788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10788.MaximalLayerCake
public import Papers.arxiv_2507_10788.Sharpness

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Sharp Reverse Hölder Inequality for $A_1$ Weights on Intervals

This module completes the proof of Theorem 1.1 (`\eqref{eq:1p5}`) of Nikolidakis and Tolias
(`arXiv:2507.10788`). Combining the truncated layer-cake and Fubini inequality
(`integral_auxWeightPoly_truncMaximal_le`) with Fatou's lemma as $N \to \infty$ yields the sharp
reverse Hölder inequality on $(0, 1)$ for every $p \in [1, \frac{c}{c - 1})$. Affine rescaling
extends the estimate to every open subinterval $I = (a, b) \subseteq (0, 1)$ and hence to every
non-degenerate order-connected subinterval $I \subseteq (0, 1)$. Pairing with
`sharpness_reverseHolder` and `best_constant_reverseHolder` establishes sharpness and optimality of
the constant as well as optimality of the integrability exponent range.

## Main declarations

* `Papers.arxiv_2507_10788.integrableOn_and_setIntegral_rpow_Ioo_zero_one`: $L^p$ integrability
  and reverse Hölder bound `\eqref{eq:2p8}` on $(0, 1)$.
* `Papers.arxiv_2507_10788.integrableOn_rpow_Ioo_zero_one`: $L^p(0, 1)$ integrability for
  $p \in [1, \frac{c}{c - 1})$.
* `Papers.arxiv_2507_10788.reverseHolder_Ioo_zero_one`: sharp reverse Hölder inequality
  `\eqref{eq:1p5}` on $(0, 1)$.
* `Papers.arxiv_2507_10788.reverseHolder_Ioo_sub`: sharp reverse Hölder inequality
  `\eqref{eq:1p5}` on every open subinterval $(a, b) \subseteq (0, 1)$.
* `Papers.arxiv_2507_10788.reverseHolder_ordConnected_sub`: sharp reverse Hölder inequality
  `\eqref{eq:1p5}` on every non-degenerate subinterval $I \subseteq (0, 1)$ (open, closed, or
  half-open).
* `Papers.arxiv_2507_10788.muckenhouptOne_reverseHolder_and_sharpness`: full Theorem 1.1
  combining the sharp reverse Hölder inequality on all non-degenerate subintervals with extremal
  attainment, optimality of the constant, and optimality of the $L^p$-integrability range.
* `Papers.arxiv_2507_10788.nonvacuity_reverseHolder`: unconditional non-degenerate
  joint-hypothesis witness for the reverse Hölder theorem on a closed proper subinterval.

## Source correspondence

* `weights.tex` (`arXiv:2507.10788`): Section 1 Theorem 1.1 and Section 2.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_10788

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

public section

/-! ### Sharp Reverse Hölder Inequality on `(0, 1)` and Subintervals (`\eqref{eq:1p5}`) -/

section ReverseHolderMain

/-- **Integrability and reverse Hölder inequality on $(0, 1)$
(`\eqref{eq:2p8}`, `\eqref{eq:1p5}`)**:
for every $c > 1$, every positive integrable weight $\varphi \in A_1((0, 1), c)$, and every
$p \in [1, \frac{c}{c - 1})$, $\varphi^p$ is integrable on $(0, 1)$ and satisfies
$$\int_0^1 \varphi(x)^p\,dx \le \frac{1}{c^{p - 1}(c + p - c p)}
  \left(\int_0^1 \varphi(x)\,dx\right)^p.$$ -/
theorem integrableOn_and_setIntegral_rpow_Ioo_zero_one {c p : ℝ} (hc : 1 < c) (hp1 : 1 ≤ p)
    (hpc : p < c / (c - 1)) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ) :
    IntegrableOn (fun x ↦ φ x ^ p) (Ioo (0 : ℝ) 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, φ x ^ p) ≤
        (1 / (c ^ (p - 1) * (c + p - c * p))) *
          (∫ x in Ioo (0 : ℝ) 1, φ x) ^ p := by
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  have hden_pos : 0 < c + p - c * p := by
    have h1 : p * (c - 1) < c := (lt_div_iff₀ hc1_pos).mp hpc
    linarith
  have hconst_pos : 0 < c ^ (p - 1) * (c + p - c * p) :=
    mul_pos (Real.rpow_pos_of_pos hc_pos _) hden_pos
  rcases hp1.eq_or_lt with rfl | hp_gt
  · have hφ1 : (fun x ↦ φ x ^ (1 : ℝ)) = φ := by ext x; exact Real.rpow_one (φ x)
    rw [hφ1]
    refine ⟨hφ_int, ?_⟩
    have hc1 : 1 / (c ^ ((1 : ℝ) - 1) * (c + 1 - c * 1)) = 1 := by
      rw [sub_self, Real.rpow_zero]
      ring
    rw [hc1, Real.rpow_one, one_mul]
  · obtain ⟨hf_pos, hae_M⟩ := ae_unitMaximalFunction_bounds hc hφ_pos hφ_int hA1
    set f : ℝ := ∫ x in Ioo (0 : ℝ) 1, φ x
    let N : ℕ → ℝ := fun n ↦ (n : ℝ) + f + 1
    have hN_gt : ∀ n : ℕ, f < N n := fun n ↦ by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hN_pos : ∀ n : ℕ, 0 < N n := fun n ↦ hf_pos.trans (hN_gt n)
    let g : ℕ → ℝ → ℝ := fun n x ↦
      if x ∈ Ioo (0 : ℝ) 1 ∧ φ x ≤ (unitMaximalFunction φ x).toReal ∧
          (unitMaximalFunction φ x).toReal ≤ c * φ x then
        auxWeightPoly (φ x) p (truncMaximal φ (N n) x)
      else 0
    have hg_nonneg : ∀ n x, 0 ≤ g n x := by
      intro n x
      dsimp only [g]
      split_ifs with h
      · exact auxWeightPoly_min_nonneg (hφ_pos x h.1) h.2.1 h.2.2 (hN_pos n) hp1 hc hpc
      · exact le_rfl
    have hg_eq_ae : ∀ n : ℕ,
        g n =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ auxWeightPoly (φ x) p (truncMaximal φ (N n) x) := by
      intro n
      filter_upwards [hae_M, ae_restrict_mem measurableSet_Ioo] with x ⟨_, _, hφM, hMc, _⟩ hxI
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd ⟨hxI, hφM, hMc⟩ h
    have hg_aemeas : ∀ n : ℕ, AEMeasurable (g n) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      intro n
      have hpoly_aem : AEMeasurable (fun x ↦ auxWeightPoly (φ x) p (truncMaximal φ (N n) x))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        have h1 : AEMeasurable (fun x ↦ p * φ x * truncMaximal φ (N n) x ^ (p - 1))
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (aemeasurable_const.mul hφ_int.aemeasurable).mul
            ((aemeasurable_truncMaximal φ (N n)).pow_const (p - 1))
        have h2 : AEMeasurable (fun x ↦ (p - 1) * truncMaximal φ (N n) x ^ p)
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          aemeasurable_const.mul ((aemeasurable_truncMaximal φ (N n)).pow_const p)
        exact (h1.sub h2).congr (Eventually.of_forall fun x ↦ (auxWeightPoly_def _ _ _).symm)
      exact hpoly_aem.congr (hg_eq_ae n).symm
    have hg_lint_le : ∀ n : ℕ,
        (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g n x)) ≤ ENNReal.ofReal (f ^ p) := by
      intro n
      have hcongr_int : (∫ x in Ioo (0 : ℝ) 1, g n x) =
          ∫ x in Ioo (0 : ℝ) 1, auxWeightPoly (φ x) p (truncMaximal φ (N n) x) :=
        integral_congr_ae (hg_eq_ae n)
      have hint_poly : IntegrableOn (fun x ↦ auxWeightPoly (φ x) p (truncMaximal φ (N n) x))
          (Ioo (0 : ℝ) 1) := by
        have hp1_pos : 0 < p - 1 := by linarith
        have hbdd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
            ‖truncMaximal φ (N n) x ^ (p - 1)‖ ≤ N n ^ (p - 1) := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          refine Eventually.of_forall fun x _ ↦ ?_
          have h0 : 0 ≤ truncMaximal φ (N n) x := le_min ENNReal.toReal_nonneg (hN_pos n).le
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
          exact Real.rpow_le_rpow h0 (min_le_right _ _) hp1_pos.le
        have h1 : IntegrableOn (fun x ↦ p * (truncMaximal φ (N n) x ^ (p - 1) * φ x))
            (Ioo (0 : ℝ) 1) :=
          (hφ_int.bdd_mul
            ((aemeasurable_truncMaximal φ (N n)).pow_const (p - 1)).aestronglyMeasurable
              hbdd).const_mul p
        have h2 : IntegrableOn (fun x ↦ (p - 1) * truncMaximal φ (N n) x ^ p) (Ioo (0 : ℝ) 1) :=
          (integrableOn_truncMaximal_rpow (φ := φ) (hN_pos n) (by linarith : 0 < p)).const_mul
            (p - 1)
        refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
        dsimp only [Pi.sub_apply]
        rw [auxWeightPoly_def]; ring
      have hint_g : IntegrableOn (g n) (Ioo (0 : ℝ) 1) :=
        Integrable.congr hint_poly (hg_eq_ae n).symm
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall (hg_nonneg n)),
        hcongr_int]
      exact ENNReal.ofReal_le_ofReal
        (integral_auxWeightPoly_truncMaximal_le hc hφ_pos hφ_int hA1 (hN_gt n) hp_gt)
    have hfatou := lintegral_liminf_le' (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (u := (atTop : Filter ℕ)) (f := fun n x ↦ ENNReal.ofReal (g n x))
      (fun n ↦ (ENNReal.measurable_ofReal.comp_aemeasurable (hg_aemeas n)))
    have hae_liminf : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ENNReal.ofReal (φ x ^ p * c ^ (p - 1) * (c + p - c * p)) ≤
          liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop := by
      filter_upwards [hae_M, ae_restrict_mem measurableSet_Ioo] with x
        ⟨_, _, hφM, hMc, _⟩ hxI
      have hev : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (φ x ^ p * c ^ (p - 1) * (c + p - c * p)) ≤
            ENNReal.ofReal (g n x) := by
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((unitMaximalFunction φ x).toReal)
        rw [eventually_atTop]
        refine ⟨n₀, fun n hn ↦ ?_⟩
        have hM_le_N : (unitMaximalFunction φ x).toReal ≤ N n := by
          have hnat : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          dsimp [N]
          linarith
        have hg_eq : g n x = auxWeightPoly (φ x) p ((unitMaximalFunction φ x).toReal) := by
          dsimp only [g]
          split_ifs with h
          · rw [truncMaximal_def, min_eq_left hM_le_N]
          · exact absurd ⟨hxI, hφM, hMc⟩ h
        rw [hg_eq]
        exact ENNReal.ofReal_le_ofReal
          (auxWeightPoly_ge_of_mem_Icc (hφ_pos x hxI) hp1 hc ⟨hφM, hMc⟩)
      exact le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ hev
    have hlint_lower :
        (∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (φ x ^ p * c ^ (p - 1) * (c + p - c * p))) ≤
        ENNReal.ofReal (f ^ p) := by
      calc (∫⁻ x in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (φ x ^ p * c ^ (p - 1) * (c + p - c * p)))
          ≤ ∫⁻ x in Ioo (0 : ℝ) 1, liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop :=
            lintegral_mono_ae hae_liminf
        _ ≤ liminf (fun n ↦ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g n x)) atTop := hfatou
        _ ≤ ENNReal.ofReal (f ^ p) :=
            liminf_le_of_frequently_le' (Frequently.of_forall hg_lint_le)
    let K : ℝ := c ^ (p - 1) * (c + p - c * p)
    have hK_pos : 0 < K := hconst_pos
    have hK_factor :
        (∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (φ x ^ p * c ^ (p - 1) * (c + p - c * p))) =
        ENNReal.ofReal K * ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ x ^ p) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [← ENNReal.ofReal_mul hK_pos.le]
      congr 1
      dsimp only [K]; ring
    rw [hK_factor] at hlint_lower
    have hint_rpow : IntegrableOn (fun x ↦ φ x ^ p) (Ioo (0 : ℝ) 1) := by
      refine ⟨(hφ_int.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
      have hae_enorm : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          ‖φ x ^ p‖ₑ = ENNReal.ofReal (φ x ^ p) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hφ_pos x hx).le _)]
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_enorm]
      have hlt_top : ENNReal.ofReal K * (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ x ^ p)) < ⊤ :=
        lt_of_le_of_lt hlint_lower ENNReal.ofReal_lt_top
      rcases ENNReal.mul_lt_top_iff.mp hlt_top with ⟨_, h2⟩ | h0 | h0
      · exact h2
      · simp [ENNReal.ofReal_eq_zero, not_le.mpr hK_pos] at h0
      · simp [h0]
    refine ⟨hint_rpow, ?_⟩
    have hnn_rpow : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ φ x ^ p := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ Real.rpow_nonneg (hφ_pos x hx).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow hnn_rpow,
      ← ENNReal.ofReal_mul hK_pos.le] at hlint_lower
    have hmul_le : K * ∫ x in Ioo (0 : ℝ) 1, φ x ^ p ≤ f ^ p :=
      (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hf_pos.le _)).mp hlint_lower
    calc ∫ x in Ioo (0 : ℝ) 1, φ x ^ p
        ≤ (f ^ p) / K := (le_div_iff₀' hK_pos).mpr hmul_le
      _ = (1 / (c ^ (p - 1) * (c + p - c * p))) * f ^ p := by
          dsimp only [K]; ring

/-- Integrability corollary (line 129 of `weights.tex`): every $A_1((0, 1), c)$ weight $\varphi$
belongs to $L^p(0, 1)$ for all $p \in [1, \frac{c}{c - 1})$. -/
theorem integrableOn_rpow_Ioo_zero_one {c p : ℝ} (hc : 1 < c) (hp1 : 1 ≤ p)
    (hpc : p < c / (c - 1)) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ) :
    IntegrableOn (fun x ↦ φ x ^ p) (Ioo (0 : ℝ) 1) :=
  (integrableOn_and_setIntegral_rpow_Ioo_zero_one hc hp1 hpc hφ_pos hφ_int hA1).1

/-- Sharp reverse Hölder inequality (`\eqref{eq:1p5}`) on the unit interval $(0, 1)$:
$$\frac{1}{|(0,1)|}\int_0^1 \varphi(x)^p\,dx \le \frac{1}{c^{p - 1}(c + p - c p)}
  \left(\frac{1}{|(0,1)|}\int_0^1 \varphi(x)\,dx\right)^p.$$ -/
theorem reverseHolder_Ioo_zero_one {c p : ℝ} (hc : 1 < c) (hp1 : 1 ≤ p)
    (hpc : p < c / (c - 1)) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ) :
    (⨍ x in Ioo (0 : ℝ) 1, φ x ^ p) ≤
      (1 / (c ^ (p - 1) * (c + p - c * p))) *
        (⨍ x in Ioo (0 : ℝ) 1, φ x) ^ p := by
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol, inv_one, one_mul, one_mul]
  exact (integrableOn_and_setIntegral_rpow_Ioo_zero_one hc hp1 hpc hφ_pos hφ_int hA1).2

private lemma image_affine_unit_Ioo {a b : ℝ} (hab : a < b) :
    (fun u : ℝ ↦ (b - a) * u + a) '' Ioo (0 : ℝ) 1 = Ioo a b := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  · intro hx
    refine ⟨(x - a) / (b - a), ⟨?_, ?_⟩, ?_⟩
    · exact div_pos (sub_pos.mpr hx.1) hba_pos
    · rw [div_lt_one hba_pos]; linarith [hx.2]
    · field_simp [hba_pos.ne']; ring

private lemma hasDerivWithinAt_affine_unit {a b : ℝ} (u : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ (b - a) * u + a) (b - a) s u := by
  have hd : HasDerivAt (fun u : ℝ ↦ (b - a) * u + a) (b - a) u := by
    simpa using ((hasDerivAt_id u).const_mul (b - a)).add_const a
  exact hd.hasDerivWithinAt

/-- **Sharp reverse Hölder inequality (`\eqref{eq:1p5}`) on every subinterval $I = (a, b)
\subseteq (0, 1)$**: for every $c > 1$, every positive integrable weight $\varphi \in
A_1((0, 1), c)$, every subinterval $(a, b) \subseteq (0, 1)$ ($a < b$), and every
$p \in [1, \frac{c}{c - 1})$, $\varphi^p$ is integrable on $(a, b)$ and satisfies
$$\frac{1}{b - a}\int_a^b \varphi(x)^p\,dx \le \frac{1}{c^{p - 1}(c + p - c p)}
  \left(\frac{1}{b - a}\int_a^b \varphi(x)\,dx\right)^p.$$ -/
theorem reverseHolder_Ioo_sub {c p : ℝ} (hc : 1 < c) (hp1 : 1 ≤ p)
    (hpc : p < c / (c - 1)) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ φ x ^ p) (Ioo a b) ∧
      (⨍ x in Ioo a b, φ x ^ p) ≤
        (1 / (c ^ (p - 1) * (c + p - c * p))) *
          (⨍ x in Ioo a b, φ x) ^ p := by
  have hc_pos : 0 < c := by linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hcl : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    rw [← closure_Ioo hab.ne, ← closure_Ioo zero_ne_one]
    exact closure_mono hsub
  have ha0 : 0 ≤ a := (hcl (left_mem_Icc.mpr hab.le)).1
  have hb1 : b ≤ 1 := (hcl (right_mem_Icc.mpr hab.le)).2
  let ψ : ℝ → ℝ := fun u ↦ φ (a + (b - a) * u)
  have hmap : ∀ u ∈ Ioo (0 : ℝ) 1, a + (b - a) * u ∈ Ioo a b := by
    intro u hu
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hψ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ψ u := fun u hu ↦ hφ_pos _ (hsub (hmap u hu))
  have hinj : Function.Injective (fun u : ℝ ↦ (b - a) * u + a) := fun u₁ u₂ h ↦
    mul_left_cancel₀ hba_pos.ne' (add_right_cancel h)
  have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn φ ((fun u : ℝ ↦ (b - a) * u + a) '' Ioo (0 : ℝ) 1) := by
      rw [image_affine_unit_Ioo hab]
      exact hφ_int.mono_set hsub
    have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ hasDerivWithinAt_affine_unit u (Ioo (0 : ℝ) 1)) hinj.injOn φ).mp h1
    have h3 : IntegrableOn (fun u : ℝ ↦ (b - a)⁻¹ * (|(b - a)| • φ ((b - a) * u + a)))
        (Ioo (0 : ℝ) 1) := h2.const_mul (b - a)⁻¹
    refine h3.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only [ψ]
    rw [smul_eq_mul, abs_of_pos hba_pos, inv_mul_cancel_left₀ hba_pos.ne']
    ring_nf
  have hM1_φ : MeasureTheory.IsMuckenhouptOneWith ⟨c, hc_pos.le⟩ (volume.restrict (Ioo (0 : ℝ) 1))
      (fun x ↦ ENNReal.ofReal (φ x)) :=
    (isEssInfA1On_iff_isMuckenhouptOneWith (fun x hx ↦ (hφ_pos x hx).le) hφ_int).mp hA1
  have hM1_ψ := isMuckenhouptOneWith_affineRescale
    (fun x hx ↦ (hφ_pos x hx).le) hφ_int hM1_φ ha0 hab hb1
  have hA1_ψ : IsEssInfA1On (Ioo (0 : ℝ) 1) c ψ :=
    (isEssInfA1On_iff_isMuckenhouptOneWith (fun u hu ↦ (hψ_pos u hu).le) hψ_int).mpr hM1_ψ
  obtain ⟨hψ_rpow_int, hψ_rh⟩ :=
    integrableOn_and_setIntegral_rpow_Ioo_zero_one hc hp1 hpc hψ_pos hψ_int hA1_ψ
  have hφ_rpow_int : IntegrableOn (fun x ↦ φ x ^ p) (Ioo a b) := by
    rw [← image_affine_unit_Ioo hab,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ hasDerivWithinAt_affine_unit u (Ioo (0 : ℝ) 1)) hinj.injOn (fun x ↦ φ x ^ p)]
    have hmul : IntegrableOn (fun u : ℝ ↦ (b - a) * (ψ u ^ p)) (Ioo (0 : ℝ) 1) :=
      hψ_rpow_int.const_mul (b - a)
    refine hmul.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only [ψ]
    rw [smul_eq_mul, abs_of_pos hba_pos]
    ring_nf
  have havg_eq : (⨍ u in Ioo (0 : ℝ) 1, ψ u) = ⨍ x in Ioo a b, φ x := by
    have hch : (∫ x in Ioo a b, φ x) = (b - a) * ∫ u in Ioo (0 : ℝ) 1, ψ u := by
      rw [← image_affine_unit_Ioo hab,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ hasDerivWithinAt_affine_unit u (Ioo (0 : ℝ) 1)) hinj.injOn φ]
      simp_rw [smul_eq_mul, abs_of_pos hba_pos]
      rw [integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      dsimp only [ψ]; ring_nf
    have hvol_01 : volume.real (Ioo (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    have hvol_ab : volume.real (Ioo a b) = b - a := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_01, hvol_ab,
      inv_one, one_mul, hch, inv_mul_cancel_left₀ hba_pos.ne']
  have havg_rpow_eq : (⨍ u in Ioo (0 : ℝ) 1, ψ u ^ p) = ⨍ x in Ioo a b, φ x ^ p := by
    have hch : (∫ x in Ioo a b, φ x ^ p) = (b - a) * ∫ u in Ioo (0 : ℝ) 1, ψ u ^ p := by
      rw [← image_affine_unit_Ioo hab,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ hasDerivWithinAt_affine_unit u (Ioo (0 : ℝ) 1)) hinj.injOn (fun x ↦ φ x ^ p)]
      simp_rw [smul_eq_mul, abs_of_pos hba_pos]
      rw [integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      dsimp only [ψ]; ring_nf
    have hvol_01 : volume.real (Ioo (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    have hvol_ab : volume.real (Ioo a b) = b - a := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_01, hvol_ab,
      inv_one, one_mul, hch, inv_mul_cancel_left₀ hba_pos.ne']
  refine ⟨hφ_rpow_int, ?_⟩
  rw [← havg_rpow_eq, ← havg_eq]
  have hvol_01 : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_01, inv_one, one_mul, one_mul]
  exact hψ_rh

/-- **Sharp reverse Hölder inequality (`\eqref{eq:1p5}`) on every non-degenerate subinterval
$I \subseteq (0, 1)$**: for every $c > 1$, every positive integrable weight
$\varphi \in A_1((0, 1), c)$, every non-degenerate order-connected subinterval
$I \subseteq (0, 1)$ (open, closed, or half-open), and every $p \in [1, \frac{c}{c - 1})$,
$\varphi^p$ is integrable on $I$ and satisfies
$$\frac{1}{|I|} \int_I \varphi(x)^p\,dx \le \frac{1}{c^{p - 1}(c + p - c p)}
  \left(\frac{1}{|I|} \int_I \varphi(x)\,dx\right)^p.$$ -/
theorem reverseHolder_ordConnected_sub {c p : ℝ} (hc : 1 < c) (hp1 : 1 ≤ p)
    (hpc : p < c / (c - 1)) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ)
    {I : Set ℝ} (hI_ord : I.OrdConnected) (hI_nt : I.Nontrivial) (hI_sub : I ⊆ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ φ x ^ p) I ∧
      (⨍ x in I, φ x ^ p) ≤
        (1 / (c ^ (p - 1) * (c + p - c * p))) *
          (⨍ x in I, φ x) ^ p := by
  have hI_bddBelow : BddBelow I := ⟨0, fun x hx ↦ (hI_sub hx).1.le⟩
  have hI_bddAbove : BddAbove I := ⟨1, fun x hx ↦ (hI_sub hx).2.le⟩
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have hab : a < b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hI_nt
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact (csInf_le hI_bddBelow hx).trans_lt (hlt.trans_le (le_csSup hI_bddAbove hy))
    · exact (csInf_le hI_bddBelow hy).trans_lt (hgt.trans_le (le_csSup hI_bddAbove hx))
  have hI_sub_Icc : I ⊆ Icc a b :=
    fun x hx ↦ ⟨csInf_le hI_bddBelow hx, le_csSup hI_bddAbove hx⟩
  have hIoo_sub_I : Ioo a b ⊆ I := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hI_nt.nonempty hx.1
    obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hI_nt.nonempty hx.2
    exact hI_ord.out hu hv ⟨hux.le, hxv.le⟩
  have hsymm_sub : symmDiff I (Ioo a b) ⊆ ({a, b} : Set ℝ) := by
    intro x hx
    rcases hx with ⟨hxI, hxnot⟩ | ⟨hxIoo, hxnot⟩
    · have hxIcc := hI_sub_Icc hxI
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hxnot ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hne.1), lt_of_le_of_ne hxIcc.2 hne.2⟩
    · exact absurd (hIoo_sub_I hxIoo) hxnot
  have hpair_null : volume ({a, b} : Set ℝ) = 0 := by
    rw [← singleton_union]
    exact measure_union_null (measure_singleton a) (measure_singleton b)
  have hae_eq : (I : Set ℝ) =ᵐ[volume] Ioo a b :=
    measure_symmDiff_eq_zero_iff.mp (measure_mono_null hsymm_sub hpair_null)
  have hrest : volume.restrict I = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set hae_eq
  rw [IntegrableOn, hrest]
  exact reverseHolder_Ioo_sub hc hp1 hpc hφ_pos hφ_int hA1 hab (hIoo_sub_I.trans hI_sub)

/-- **Main Theorem (Theorem 1.1 of Nikolidakis and Tolias, `arXiv:2507.10788`, `\eqref{eq:1p5}`)**:
for every $c > 1$, every positive integrable weight $\varphi \in A_1((0, 1), c)$ satisfies the
reverse Hölder inequality
$$\frac{1}{|I|} \int_I \varphi^p(x)\,dx \le \frac{1}{c^{p - 1}(c + p - c p)}
  \left(\frac{1}{|I|} \int_I \varphi(x)\,dx\right)^p$$
for every non-degenerate subinterval $I \subseteq (0, 1)$ and every $p \in [1, \frac{c}{c - 1})$,
and both the constant and the $L^p$-integrability range $[1, \frac{c}{c - 1})$ are best possible,
as witnessed by $\varphi_c(t) = t^{-1 + 1/c}$. -/
theorem muckenhouptOne_reverseHolder_and_sharpness {c : ℝ} (hc : 1 < c) :
    (∀ {φ : ℝ → ℝ}, (∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) → IntegrableOn φ (Ioo (0 : ℝ) 1) →
      IsEssInfA1On (Ioo (0 : ℝ) 1) c φ →
      ∀ {I : Set ℝ} {p : ℝ}, I.OrdConnected → I.Nontrivial → I ⊆ Ioo (0 : ℝ) 1 →
        1 ≤ p → p < c / (c - 1) →
        IntegrableOn (fun x ↦ φ x ^ p) I ∧
          (⨍ x in I, φ x ^ p) ≤
            (1 / (c ^ (p - 1) * (c + p - c * p))) *
              (⨍ x in I, φ x) ^ p) ∧
    (((∀ x ∈ Ioo (0 : ℝ) 1, 0 < extremalWeight c x) ∧
      IntegrableOn (extremalWeight c) (Ioo (0 : ℝ) 1) ∧
      IsEssInfA1On (Ioo (0 : ℝ) 1) c (extremalWeight c) ∧
      essInfA1Const (Ioo (0 : ℝ) 1) (extremalWeight c) = ENNReal.ofReal c ∧
      (∀ {p : ℝ}, 1 ≤ p → p < c / (c - 1) →
        (⨍ t in Ioo (0 : ℝ) 1, (extremalWeight c t) ^ p) =
          (1 / (c ^ (p - 1) * (c + p - c * p))) *
            (⨍ t in Ioo (0 : ℝ) 1, extremalWeight c t) ^ p)) ∧
      (∀ {p K : ℝ}, 1 ≤ p → p < c / (c - 1) →
        (∀ φ : ℝ → ℝ, (∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) → IntegrableOn φ (Ioo (0 : ℝ) 1) →
          IsEssInfA1On (Ioo (0 : ℝ) 1) c φ →
          essInfA1Const (Ioo (0 : ℝ) 1) φ = ENNReal.ofReal c →
          (⨍ x in Ioo (0 : ℝ) 1, φ x ^ p) ≤ K * (⨍ x in Ioo (0 : ℝ) 1, φ x) ^ p) →
        1 / (c ^ (p - 1) * (c + p - c * p)) ≤ K)) ∧
    (∀ {p : ℝ}, c / (c - 1) ≤ p →
      ¬ IntegrableOn (fun t ↦ (extremalWeight c t) ^ p) (Ioo (0 : ℝ) 1)) :=
  ⟨fun hφ_pos hφ_int hA1 ↦ fun hI_ord hI_nt hI_sub hp1 hpc ↦
      reverseHolder_ordConnected_sub hc hp1 hpc hφ_pos hφ_int hA1 hI_ord hI_nt hI_sub,
   ⟨⟨extremalWeight_pos_on_Ioo c, integrableOn_extremalWeight hc,
      isEssInfA1On_extremalWeight hc, essInfA1Const_extremalWeight hc,
      fun _ hpc ↦ (sharpness_reverseHolder hc hpc).2⟩,
    fun _ hpc hK ↦ best_constant_reverseHolder hc hpc hK⟩,
   fun hpc ↦ not_integrableOn_extremalWeight_rpow_of_ge hc hpc⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the sharp reverse Hölder theorem:
$c = 2$, $p = 3/2$, the closed proper subinterval $I = [1/4, 3/4] \subset (0, 1)$, and the
non-constant extremal weight $\varphi_2(t) = t^{-1/2}$ jointly satisfy every hypothesis. -/
theorem nonvacuity_reverseHolder :
    ∃ (c p : ℝ) (I : Set ℝ) (φ : ℝ → ℝ),
      1 < c ∧ 1 ≤ p ∧ p < c / (c - 1) ∧
      I.OrdConnected ∧ I.Nontrivial ∧ I ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) ∧ IntegrableOn φ (Ioo (0 : ℝ) 1) ∧
      IsEssInfA1On (Ioo (0 : ℝ) 1) c φ ∧
      essInfA1Const (Ioo (0 : ℝ) 1) φ = ENNReal.ofReal c ∧
      (∃ x y, x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ φ x ≠ φ y) := by
  have hc : (1 : ℝ) < 2 := by norm_num
  refine ⟨2, 3 / 2, Icc (1 / 4 : ℝ) (3 / 4), extremalWeight 2, hc, by norm_num, by norm_num,
    ordConnected_Icc, ?_, ?_, extremalWeight_pos_on_Ioo 2, integrableOn_extremalWeight hc,
    isEssInfA1On_extremalWeight hc, essInfA1Const_extremalWeight hc, ?_⟩
  · exact ⟨1 / 4, ⟨le_rfl, by norm_num⟩, 3 / 4, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine ⟨1 / 4, 1 / 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact (strictAntiOn_extremalWeight hc
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)).ne'

end ReverseHolderMain

end

end Papers.arxiv_2507_10788
