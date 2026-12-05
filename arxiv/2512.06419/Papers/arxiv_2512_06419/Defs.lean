/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, Ming-Sheng Liu, "Multidimensional analogues of the improved Bohr's
   inequality", arXiv:2512.06419, https://arxiv.org/abs/2512.06419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.Defs
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor

/-!
# Definitions and Constants for `arXiv:2512.06419`

Defines the extremal polynomials $\psi_1, \psi_2$, their unique roots $a_1, a_2 \in (0, 1)$, the
sharp secondary area constants $\lambda_1, \lambda_2$, the Liu--Shang--Xu / Ismagilov et al.
constants $r_0 = \sqrt{5} - 2$ and $p_0 = 2(\sqrt{5} - 1)$, and the multidimensional Bohr
functionals $\mathcal{A}_f$, $\mathcal{B}(z, r)$, $\mathcal{C}_f(r)$ (both repaired per the
proofs and literal per the statement typos), together with the polydisc extremal maps.

## Main declarations

* `Papers.arxiv_2512_06419.ψ₁`, `ψ₁_def`, `Papers.arxiv_2512_06419.a₁`,
  `Papers.arxiv_2512_06419.lam₁`, `lam₁_def`: auxiliary quintic polynomial, its unique root in
  $(0, 1)$, and sharp area-squared constant of Theorems C and 2.1.
* `Papers.arxiv_2512_06419.ψ₂`, `ψ₂_def`, `Papers.arxiv_2512_06419.a₂`,
  `Papers.arxiv_2512_06419.lam₂`, `lam₂_def`: auxiliary quartic polynomial, its unique root in
  $(0, 1)$, and sharp area-squared constant of Theorems D and 2.2.
* `Papers.arxiv_2512_06419.r₀`, `r₀_def`, `Papers.arxiv_2512_06419.p₀`, `p₀_def`: radius
  $\sqrt{5} - 2$ and sharp area constant $2(\sqrt{5} - 1)$ of Theorems E and 2.3.
* `Papers.arxiv_2512_06419.IsBoundedByOneOnPolydisc`,
  `Papers.arxiv_2512_06419.scaledPolydisc`,
  `Papers.arxiv_2512_06419.polydiscBohrMajorant`,
  `Papers.arxiv_2512_06419.polydiscTailMajorant`,
  `Papers.arxiv_2512_06419.polydiscAreaSum`,
  `Papers.arxiv_2512_06419.functionalA`,
  `Papers.arxiv_2512_06419.functionalB`, `Papers.arxiv_2512_06419.functionalB_literal`,
  `Papers.arxiv_2512_06419.functionalC`, `Papers.arxiv_2512_06419.functionalC_literal`,
  `Papers.arxiv_2512_06419.polydiscExtremal`,
  `Papers.arxiv_2512_06419.polydiscExtremalScaled`,
  `Papers.arxiv_2512_06419.coordZeroExtremal`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2512_06419

/-! ### Section 1: 1D Extremal Roots and Sharp Constants -/

/-- Auxiliary quintic polynomial $\psi_1(t) = -405 + 473t + 402t^2 + 38t^3 + 3t^4 + t^5$ from
Theorem C (`P4-Aha_Maj_Sar-25-11-2025.tex:152`). -/
def ψ₁ (t : ℝ) : ℝ :=
  -405 + 473 * t + 402 * t ^ 2 + 38 * t ^ 3 + 3 * t ^ 4 + t ^ 5

theorem ψ₁_def (t : ℝ) :
    ψ₁ t = -405 + 473 * t + 402 * t ^ 2 + 38 * t ^ 3 + 3 * t ^ 4 + t ^ 5 := by
  rw [ψ₁]

theorem strictMonoOn_Ici_ψ₁ : StrictMonoOn ψ₁ (Ici (0 : ℝ)) := by
  intro x hx y _ hxy
  have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy.le 2
  have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy.le 3
  have h4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx hxy.le 4
  have h5 : x ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ hx hxy.le 5
  rw [ψ₁_def, ψ₁_def]
  linarith

private lemma exists_root_ψ₁ : ∃ t ∈ Ioo (1 / 2 : ℝ) (3 / 5 : ℝ), ψ₁ t = 0 := by
  have hcont : ContinuousOn ψ₁ (Icc (1 / 2 : ℝ) (3 / 5 : ℝ)) := by
    rw [show ψ₁ = fun t ↦ -405 + 473 * t + 402 * t ^ 2 + 38 * t ^ 3 + 3 * t ^ 4 + t ^ 5 from
      funext ψ₁_def]
    fun_prop
  have hlo : ψ₁ (1 / 2 : ℝ) < 0 := by rw [ψ₁_def]; norm_num
  have hhi : 0 < ψ₁ (3 / 5 : ℝ) := by rw [ψ₁_def]; norm_num
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5) hcont
    ⟨hlo.le, hhi.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, ht0⟩
  · rintro rfl; exact hlo.ne ht0
  · rintro rfl; exact hhi.ne' ht0

/-- Unique positive root $a_1 \in (1/2, 3/5) \subset (0, 1)$ of $\psi_1(t) = 0$
(`a₁ ≈ 0.567284`, Theorem C / Theorem 2.1). -/
noncomputable def a₁ : ℝ := Classical.choose exists_root_ψ₁

theorem a₁_mem_Ioo_half_three_fifths : a₁ ∈ Ioo (1 / 2 : ℝ) (3 / 5 : ℝ) :=
  (Classical.choose_spec exists_root_ψ₁).1

theorem a₁_mem_Ioo : a₁ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [a₁_mem_Ioo_half_three_fifths.1], by linarith [a₁_mem_Ioo_half_three_fifths.2]⟩

@[simp]
theorem ψ₁_a₁ : ψ₁ a₁ = 0 := (Classical.choose_spec exists_root_ψ₁).2

theorem ψ₁_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) : ψ₁ t = 0 ↔ t = a₁ := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (strictMonoOn_Ici_ψ₁ ht a₁_mem_Ioo.1.le hlt).ne (h.trans ψ₁_a₁.symm)
    · exact (strictMonoOn_Ici_ψ₁ a₁_mem_Ioo.1.le ht hgt).ne (ψ₁_a₁.trans h.symm)
  · rintro rfl; exact ψ₁_a₁

/-- Sharp coefficient $\lambda_1 \approx 18.6095$ of Theorem C and Theorem 2.1
(`P4-Aha_Maj_Sar-25-11-2025.tex:148-150`). -/
noncomputable def lam₁ : ℝ :=
  4 * (486 - 261 * a₁ - 324 * a₁ ^ 2 + 2 * a₁ ^ 3 + 30 * a₁ ^ 4 + 3 * a₁ ^ 5) /
    (81 * (1 + a₁) ^ 3 * (3 - 5 * a₁))

theorem lam₁_def :
    lam₁ = 4 * (486 - 261 * a₁ - 324 * a₁ ^ 2 + 2 * a₁ ^ 3 + 30 * a₁ ^ 4 + 3 * a₁ ^ 5) /
      (81 * (1 + a₁) ^ 3 * (3 - 5 * a₁)) := by
  rw [lam₁]

theorem lam₁_pos : 0 < lam₁ := by
  have ha := a₁_mem_Ioo_half_three_fifths
  have ha0 : 0 ≤ a₁ := by linarith [ha.1]
  have hsq : a₁ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha.2.le 2
  have hnum : 0 < 4 * (486 - 261 * a₁ - 324 * a₁ ^ 2 + 2 * a₁ ^ 3 + 30 * a₁ ^ 4 + 3 * a₁ ^ 5) := by
    have h3 : 0 ≤ a₁ ^ 3 := pow_nonneg ha0 3
    have h4 : 0 ≤ a₁ ^ 4 := pow_nonneg ha0 4
    have h5 : 0 ≤ a₁ ^ 5 := pow_nonneg ha0 5
    linarith [ha.2]
  have hden : 0 < 81 * (1 + a₁) ^ 3 * (3 - 5 * a₁) := by
    have h1 : 0 < 1 + a₁ := by linarith [ha.1]
    have h2 : 0 < 3 - 5 * a₁ := by linarith [ha.2]
    positivity
  rw [lam₁_def]
  exact div_pos hnum hden

/-- Auxiliary quartic polynomial $\psi_2(t) = -513 + 910t + 80t^2 + 2t^3 + t^4$ from Theorem D
(`P4-Aha_Maj_Sar-25-11-2025.tex:167`). -/
def ψ₂ (t : ℝ) : ℝ :=
  -513 + 910 * t + 80 * t ^ 2 + 2 * t ^ 3 + t ^ 4

theorem ψ₂_def (t : ℝ) :
    ψ₂ t = -513 + 910 * t + 80 * t ^ 2 + 2 * t ^ 3 + t ^ 4 := by
  rw [ψ₂]

theorem strictMonoOn_Ici_ψ₂ : StrictMonoOn ψ₂ (Ici (0 : ℝ)) := by
  intro x hx y _ hxy
  have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy.le 2
  have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy.le 3
  have h4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx hxy.le 4
  rw [ψ₂_def, ψ₂_def]
  linarith

private lemma exists_root_ψ₂ : ∃ t ∈ Ioo (1 / 2 : ℝ) (11 / 20 : ℝ), ψ₂ t = 0 := by
  have hcont : ContinuousOn ψ₂ (Icc (1 / 2 : ℝ) (11 / 20 : ℝ)) := by
    rw [show ψ₂ = fun t ↦ -513 + 910 * t + 80 * t ^ 2 + 2 * t ^ 3 + t ^ 4 from funext ψ₂_def]
    fun_prop
  have hlo : ψ₂ (1 / 2 : ℝ) < 0 := by rw [ψ₂_def]; norm_num
  have hhi : 0 < ψ₂ (11 / 20 : ℝ) := by rw [ψ₂_def]; norm_num
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 11 / 20) hcont
    ⟨hlo.le, hhi.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, ht0⟩
  · rintro rfl; exact hlo.ne ht0
  · rintro rfl; exact hhi.ne' ht0

/-- Unique positive root $a_2 \in (1/2, 11/20) \subset (0, 1)$ of $\psi_2(t) = 0$
(`a₂ ≈ 0.537869`, Theorem D / Theorem 2.2). -/
noncomputable def a₂ : ℝ := Classical.choose exists_root_ψ₂

theorem a₂_mem_Ioo_half_eleven_twentieths : a₂ ∈ Ioo (1 / 2 : ℝ) (11 / 20 : ℝ) :=
  (Classical.choose_spec exists_root_ψ₂).1

theorem a₂_mem_Ioo : a₂ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [a₂_mem_Ioo_half_eleven_twentieths.1],
    by linarith [a₂_mem_Ioo_half_eleven_twentieths.2]⟩

@[simp]
theorem ψ₂_a₂ : ψ₂ a₂ = 0 := (Classical.choose_spec exists_root_ψ₂).2

theorem ψ₂_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) : ψ₂ t = 0 ↔ t = a₂ := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (strictMonoOn_Ici_ψ₂ ht a₂_mem_Ioo.1.le hlt).ne (h.trans ψ₂_a₂.symm)
    · exact (strictMonoOn_Ici_ψ₂ a₂_mem_Ioo.1.le ht hgt).ne (ψ₂_a₂.trans h.symm)
  · rintro rfl; exact ψ₂_a₂

/-- Sharp coefficient $\lambda_2 \approx 16.4618$ of Theorem D and Theorem 2.2
(`P4-Aha_Maj_Sar-25-11-2025.tex:164-166`). -/
noncomputable def lam₂ : ℝ :=
  (-81 + 1044 * a₂ + 54 * a₂ ^ 2 - 116 * a₂ ^ 3 - 5 * a₂ ^ 4) /
    (162 * (a₂ + 1) ^ 2 * (2 * a₂ - 1))

theorem lam₂_def :
    lam₂ = (-81 + 1044 * a₂ + 54 * a₂ ^ 2 - 116 * a₂ ^ 3 - 5 * a₂ ^ 4) /
      (162 * (a₂ + 1) ^ 2 * (2 * a₂ - 1)) := by
  rw [lam₂]

theorem lam₂_pos : 0 < lam₂ := by
  have ha := a₂_mem_Ioo_half_eleven_twentieths
  have ha0 : 0 ≤ a₂ := by linarith [ha.1]
  have h2 : (1 / 2 : ℝ) ^ 2 ≤ a₂ ^ 2 := pow_le_pow_left₀ (by positivity) ha.1.le 2
  have h3 : a₂ ^ 3 ≤ (11 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ ha0 ha.2.le 3
  have h4 : a₂ ^ 4 ≤ (11 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 ha.2.le 4
  have hnum : 0 < -81 + 1044 * a₂ + 54 * a₂ ^ 2 - 116 * a₂ ^ 3 - 5 * a₂ ^ 4 := by
    linarith [ha.1]
  have hden : 0 < 162 * (a₂ + 1) ^ 2 * (2 * a₂ - 1) := by
    have h1 : 0 < a₂ + 1 := by linarith [ha.1]
    have h2' : 0 < 2 * a₂ - 1 := by linarith [ha.1]
    positivity
  rw [lam₂_def]
  exact div_pos hnum hden

/-- Sharp Bohr-type radius $r_0 = \sqrt{5} - 2 \approx 0.236068$ of Theorem B(a), Theorem E, and
Theorem 2.3. -/
noncomputable def r₀ : ℝ := Real.sqrt 5 - 2

theorem r₀_def : r₀ = Real.sqrt 5 - 2 := by rw [r₀]

theorem r₀_pos : 0 < r₀ := by
  have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  linarith [r₀_def]

theorem r₀_lt_one : r₀ < 1 := by
  have h : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  linarith [r₀_def]

theorem r₀_sq : r₀ ^ 2 = 9 - 4 * Real.sqrt 5 := by
  rw [r₀_def]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Sharp area constant $p_0 = 2(\sqrt{5} - 1)$ of Theorem E and Theorem 2.3. -/
noncomputable def p₀ : ℝ := 2 * (Real.sqrt 5 - 1)

theorem p₀_def : p₀ = 2 * (Real.sqrt 5 - 1) := by rw [p₀]

theorem p₀_pos : 0 < p₀ := by
  have h : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  linarith [p₀_def]

/-! ### Section 2: Polydiscs, Bounded Holomorphic Functions, and Functionals -/

/-- Open uniform polydisc $\mathbb{P}\Delta(0; R \mathbf{1}_n) = \{z \in \mathbb{C}^n :
\forall j, |z_j| < R\}$. When $R = 1$, this equals `Complex.lpUnitBall ⊤ n`. -/
noncomputable def scaledPolydisc (n : ℕ) (R : ℝ) : Set (Fin n → ℂ) :=
  univ.pi fun _ : Fin n ↦ ball (0 : ℂ) R

theorem scaledPolydisc_def (n : ℕ) (R : ℝ) :
    scaledPolydisc n R = univ.pi fun _ : Fin n ↦ ball (0 : ℂ) R := by
  rw [scaledPolydisc]

@[simp]
theorem mem_scaledPolydisc_iff {n : ℕ} {R : ℝ} {z : Fin n → ℂ} :
    z ∈ scaledPolydisc n R ↔ ∀ j : Fin n, ‖z j‖ < R := by
  rw [scaledPolydisc_def, mem_univ_pi]
  simp only [mem_ball_zero_iff]

theorem scaledPolydisc_one (n : ℕ) : scaledPolydisc n 1 = Complex.lpUnitBall ⊤ n := by
  rw [scaledPolydisc_def, Complex.lpUnitBall_top_eq_pi_ball]

/-- A function $f : \mathbb{C}^n \to \mathbb{C}$ is holomorphic on the unit polydisc
`Complex.lpUnitBall ⊤ n` and satisfies $|f(z)| \le 1$ there. -/
def IsBoundedByOneOnPolydisc (n : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) ∧
    MapsTo f (Complex.lpUnitBall ⊤ n) (closedBall (0 : ℂ) 1)

theorem isBoundedByOneOnPolydisc_def (n : ℕ) (f : (Fin n → ℂ) → ℂ) :
    IsBoundedByOneOnPolydisc n f ↔
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) ∧
        MapsTo f (Complex.lpUnitBall ⊤ n) (closedBall (0 : ℂ) 1) := by
  rw [IsBoundedByOneOnPolydisc]

theorem IsBoundedByOneOnPolydisc.differentiableOn {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) :
    DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) :=
  (isBoundedByOneOnPolydisc_def n f).mp hf |>.1

theorem IsBoundedByOneOnPolydisc.mapsTo {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) :
    MapsTo f (Complex.lpUnitBall ⊤ n) (closedBall (0 : ℂ) 1) :=
  (isBoundedByOneOnPolydisc_def n f).mp hf |>.2

theorem IsBoundedByOneOnPolydisc.norm_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} (hz : z ∈ Complex.lpUnitBall ⊤ n) :
    ‖f z‖ ≤ 1 := by
  simpa [mem_closedBall_zero_iff] using hf.mapsTo hz

theorem IsBoundedByOneOnPolydisc.norm_apply_zero_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) : ‖f 0‖ ≤ 1 :=
  hf.norm_le_one (Complex.zero_mem_lpUnitBall bot_lt_top n)

/-- Multidimensional Bohr majorant $M_f(|z|) = \sum_{\alpha \in \mathbb{N}^n} |a_\alpha|
\prod_{j=1}^n |z_j|^{\alpha_j}$. -/
noncomputable def polydiscBohrMajorant {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℝ :=
  ∑' α : Fin n → ℕ, ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j

theorem polydiscBohrMajorant_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    polydiscBohrMajorant f z =
      ∑' α : Fin n → ℕ, ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [polydiscBohrMajorant]

/-- Non-constant part $\sum_{k=1}^\infty \sum_{|\alpha|=k} |a_\alpha| \prod_{j=1}^n
|z_j|^{\alpha_j}$ of the multidimensional Bohr majorant. -/
noncomputable def polydiscTailMajorant {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℝ :=
  ∑' k : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j

theorem polydiscTailMajorant_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    polydiscTailMajorant f z =
      ∑' k : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [polydiscTailMajorant]

/-- Multidimensional weighted quadratic area-like series
$\sum_{k=1}^\infty k \sum_{|\alpha|=k} |a_\alpha|^2 r^{2\alpha}$. -/
noncomputable def polydiscAreaSum {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, r j ^ (2 * α j)

theorem polydiscAreaSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) :
    polydiscAreaSum f r =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, r j ^ (2 * α j) := by
  rw [polydiscAreaSum]

/-- Functional $\mathcal{A}_f(z, r)$ from Theorem 2.1 (`P4-Aha_Maj_Sar-25-11-2025.tex:198`). -/
noncomputable def functionalA {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) : ℝ :=
  polydiscBohrMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
    lam₁ * (polydiscAreaSum f r) ^ 2

theorem functionalA_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ) :
    functionalA f z r =
      polydiscBohrMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
        lam₁ * (polydiscAreaSum f r) ^ 2 := by
  rw [functionalA]

/-- Repaired functional $\mathcal{B}_f(z, r) = |f(z)|^2 + \sum_{|\alpha|\ge 1}|a_\alpha||z|^\alpha
+ \frac{16}{9} S + \lambda_2 S^2$ from the proof of Theorem 2.2
(`P4-Aha_Maj_Sar-25-11-2025.tex:479`). -/
noncomputable def functionalB {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) : ℝ :=
  ‖f z‖ ^ 2 + polydiscTailMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
    lam₂ * (polydiscAreaSum f r) ^ 2

theorem functionalB_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ) :
    functionalB f z r =
      ‖f z‖ ^ 2 + polydiscTailMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
        lam₂ * (polydiscAreaSum f r) ^ 2 := by
  rw [functionalB]

/-- Literal formula $\mathcal{B}(z, r) = |f(z)|^2 + \mathcal{A}_f(r)$ printed in Theorem 2.2
(`P4-Aha_Maj_Sar-25-11-2025.tex:208`). -/
noncomputable def functionalB_literal {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) : ℝ :=
  ‖f z‖ ^ 2 + functionalA f z r

theorem functionalB_literal_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) :
    functionalB_literal f z r = ‖f z‖ ^ 2 + functionalA f z r := by
  rw [functionalB_literal]

/-- Repaired functional $\mathcal{C}_f(z, r) = |f(z)| + \sum_{|\alpha|\ge 1}|a_\alpha||z|^\alpha
+ p_0 \sum_{k=1}^\infty k \sum_{|\alpha|=k}|a_\alpha|^2 r^{2\alpha}$ matching Theorem E and the
proof of Theorem 2.3 (`P4-Aha_Maj_Sar-25-11-2025.tex:173, 562`). -/
noncomputable def functionalC {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) : ℝ :=
  ‖f z‖ + polydiscTailMajorant f z + p₀ * polydiscAreaSum f r

theorem functionalC_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ) :
    functionalC f z r =
      ‖f z‖ + polydiscTailMajorant f z + p₀ * polydiscAreaSum f r := by
  rw [functionalC]

/-- Literal formula $\mathcal{C}_f(r) = |f(z)| + \mathcal{A}_f(r) + p S$ printed in Theorem 2.3
(`P4-Aha_Maj_Sar-25-11-2025.tex:215`). -/
noncomputable def functionalC_literal {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) : ℝ :=
  ‖f z‖ + functionalA f z r + p₀ * polydiscAreaSum f r

theorem functionalC_literal_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (r : Fin n → ℝ) :
    functionalC_literal f z r = ‖f z‖ + functionalA f z r + p₀ * polydiscAreaSum f r := by
  rw [functionalC_literal]

/-- Extremal function $f_a(z) = \frac{a - (z_1 + \cdots + z_n)}{1 - a(z_1 + \cdots + z_n)}$ from
Eq. `(2.2)` (`P4-Aha_Maj_Sar-25-11-2025.tex:203`). -/
noncomputable def polydiscExtremal (n : ℕ) (a : ℝ) (z : Fin n → ℂ) : ℂ :=
  ((a : ℂ) - ∑ j : Fin n, z j) / (1 - (a : ℂ) * ∑ j : Fin n, z j)

theorem polydiscExtremal_apply (n : ℕ) (a : ℝ) (z : Fin n → ℂ) :
    polydiscExtremal n a z =
      ((a : ℂ) - ∑ j : Fin n, z j) / (1 - (a : ℂ) * ∑ j : Fin n, z j) := by
  rw [polydiscExtremal]

/-- Scaled extremal function $f(z) = \frac{a - \frac{1}{n}(z_1 + \cdots + z_n)}
{1 - \frac{a}{n}(z_1 + \cdots + z_n)}$ from Eq. `(3.9)` (`P4-Aha_Maj_Sar-25-11-2025.tex:297`). -/
noncomputable def polydiscExtremalScaled (n : ℕ) (a : ℝ) (z : Fin n → ℂ) : ℂ :=
  ((a : ℂ) - (n : ℂ)⁻¹ * ∑ j : Fin n, z j) / (1 - ((a : ℂ) / (n : ℂ)) * ∑ j : Fin n, z j)

theorem polydiscExtremalScaled_apply (n : ℕ) (a : ℝ) (z : Fin n → ℂ) :
    polydiscExtremalScaled n a z =
      ((a : ℂ) - (n : ℂ)⁻¹ * ∑ j : Fin n, z j) /
        (1 - ((a : ℂ) / (n : ℂ)) * ∑ j : Fin n, z j) := by
  rw [polydiscExtremalScaled]

/-- Genuine single-coordinate extremal $z \mapsto \phi_a(z_0)$ on `Complex.lpUnitBall ⊤ n` for
$n \ge 1$, realizing sharpness in Lemma 1(a)--(b) for all $n \ge 1$. -/
noncomputable def coordZeroExtremal (n : ℕ) (hn : 0 < n) (a : ℝ) (z : Fin n → ℂ) : ℂ :=
  Complex.bohrExtremal a (z ⟨0, hn⟩)

@[simp]
theorem coordZeroExtremal_apply (n : ℕ) (hn : 0 < n) (a : ℝ) (z : Fin n → ℂ) :
    coordZeroExtremal n hn a z = Complex.bohrExtremal a (z ⟨0, hn⟩) := by
  rw [coordZeroExtremal]

end Papers.arxiv_2512_06419
