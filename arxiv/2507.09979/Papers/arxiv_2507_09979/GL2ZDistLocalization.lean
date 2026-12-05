module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistContinuity

import Mathlib.Topology.Compactness.Compact

/-!
# Cusp and Rational-Point Localization Bounds for Principal Series Functionals

This module proves the disjoint-support $\ell^1$ estimate, the cusp limit
`exists_tendsto_cuspBump`, the uniform cusp-neighborhood bound `exists_delta_cusp_bound`, and
rational-point localization bounds `exists_rat_neighborhood_bound` for continuous
$\mathrm{GL}_2(\mathbb{Z})$-invariant functionals on $\mathrm{Ind}_B^{\mathrm{GL}_2(\mathbb{R})}
\chi_\gamma^B$ (used in Lemma 3.1 Part 2, `\label{SphVect2}`) from Section 3 of
Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`). All declarations are
verified under standard Lean axioms.

## Main declarations

- `HeckeBaxter.exists_tendsto_cuspBump`: existence of the cusp limit of `Λ (cuspBump γ₁ γ₂ r)`.
- `HeckeBaxter.exists_o2_sup_bound`: compactness bound for continuous functions on `O₂(ℝ)`.
- `HeckeBaxter.exists_delta_cusp_bound`: uniform smallness near the cusp when `Λ (cuspBump r) → 0`.
- `HeckeBaxter.inUpperSheet`, `HeckeBaxter.ratGamma`, `HeckeBaxter.ratGammaR`,
  `HeckeBaxter.exists_rat_neighborhood_bound`: Bruhat chart and rational-point localization bounds.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 3, Lemma 3.1 Part 2 (`HBGL2Qv2.tex:1119-1142`, `\label{SphVect2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix MeasureTheory
open scoped Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Disjoint-support `l¹` bound, cusp limit, and cusp localization -/

private abbrev IsPSAdd (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
    Continuous F₁ → IsInPrincipalSeries γ₁ γ₂ F₁ →
    Continuous F₂ → IsInPrincipalSeries γ₁ γ₂ F₂ →
    Λ (F₁ + F₂) = Λ F₁ + Λ F₂

private abbrev IsPSSmul (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
    Continuous F → IsInPrincipalSeries γ₁ γ₂ F → Λ (a • F) = a * Λ F

private abbrev IsPSO2Bound (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) (C : ℝ) : Prop :=
  ∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ M : ℝ,
    (∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
    ‖Λ F‖ ≤ C * M

private abbrev IsPSGL2ZInv (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
    Λ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ F

/-- The zero function belongs to `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_zero (γ₁ γ₂ : ℂ) :
    IsInPrincipalSeries γ₁ γ₂ (0 : GL (Fin 2) ℝ → ℂ) := fun _ _ _ ↦ by
  simp only [Pi.zero_apply, mul_zero]

/-- Pointwise difference preserves `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_sub {γ₁ γ₂ : ℂ} {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (hF₁ : IsInPrincipalSeries γ₁ γ₂ F₁) (hF₂ : IsInPrincipalSeries γ₁ γ₂ F₂) :
    IsInPrincipalSeries γ₁ γ₂ (F₁ - F₂) := fun b hb g ↦ by
  simp only [Pi.sub_apply, hF₁ b hb g, hF₂ b hb g, mul_sub]

/-- Multiplying by a left-`B`-invariant real function preserves `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_smul_real {γ₁ γ₂ : ℂ} (φ : GL (Fin 2) ℝ → ℝ)
    (hφ : ∀ (b : GL (Fin 2) ℝ), (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 →
      ∀ g : GL (Fin 2) ℝ, φ (b * g) = φ g)
    {F : GL (Fin 2) ℝ → ℂ} (hF : IsInPrincipalSeries γ₁ γ₂ F) :
    IsInPrincipalSeries γ₁ γ₂ (fun g ↦ (φ g : ℂ) * F g) := fun b hb g ↦ by
  simp only [hφ b hb g, hF b hb g]; ring

private lemma two_div_lt_one_div_of_three_mul {b a : ℝ} (hb : 0 < b) (h : 3 * b ≤ a) :
    2 / a < 1 / b := by
  have h1 : 2 / a ≤ 2 / (3 * b) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h
  have h2 : 2 / (3 * b) < 1 / b := by rw [div_lt_div_iff₀ (by positivity) hb]; linarith
  exact h1.trans_lt h2

private lemma ps_sub {γ₁ γ₂ : ℂ} {Λ : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hadd : IsPSAdd γ₁ γ₂ Λ) (hsmul : IsPSSmul γ₁ γ₂ Λ) {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (h1c : Continuous F₁) (h1p : IsInPrincipalSeries γ₁ γ₂ F₁)
    (h2c : Continuous F₂) (h2p : IsInPrincipalSeries γ₁ γ₂ F₂) :
    Λ (F₁ - F₂) = Λ F₁ - Λ F₂ := by
  have hsub : F₁ - F₂ = F₁ + (-1 : ℂ) • F₂ := by ext g; simp [sub_eq_add_neg]
  rw [hsub, hadd h1c h1p (h2c.const_smul (-1)) (isInPrincipalSeries_smul _ h2p),
    hsmul (-1) h2c h2p]
  ring

/-- Finite-sum linearity of `Λ` on continuous principal series vectors. -/
theorem ps_sum {γ₁ γ₂ : ℂ} {Λ : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hadd : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      Continuous F₁ → IsInPrincipalSeries γ₁ γ₂ F₁ →
      Continuous F₂ → IsInPrincipalSeries γ₁ γ₂ F₂ → Λ (F₁ + F₂) = Λ F₁ + Λ F₂)
    (hsmul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → Λ (a • F) = a * Λ F)
    {ι : Type*} (s : Finset ι) (F : ι → GL (Fin 2) ℝ → ℂ)
    (hFc : ∀ i ∈ s, Continuous (F i)) (hFp : ∀ i ∈ s, IsInPrincipalSeries γ₁ γ₂ (F i)) :
    Continuous (∑ i ∈ s, F i) ∧ IsInPrincipalSeries γ₁ γ₂ (∑ i ∈ s, F i) ∧
      Λ (∑ i ∈ s, F i) = ∑ i ∈ s, Λ (F i) := by
  classical
  have hΛ0 : Λ 0 = 0 := by
    simpa using hsmul 0 (continuous_zero : Continuous (0 : GL (Fin 2) ℝ → ℂ))
      (isInPrincipalSeries_zero γ₁ γ₂)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (continuous_zero : Continuous (0 : GL (Fin 2) ℝ → ℂ)),
      by simpa using isInPrincipalSeries_zero γ₁ γ₂, by simpa using hΛ0⟩
  | @insert a t ha ih =>
    obtain ⟨ihc, ihp, ihv⟩ := ih (fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hFp i (Finset.mem_insert_of_mem hi))
    have hac := hFc a (Finset.mem_insert_self a t)
    have hap := hFp a (Finset.mem_insert_self a t)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hac.add ihc, isInPrincipalSeries_add hap ihp, by rw [hadd hac hap ihc ihp, ihv]⟩

private lemma l1_bound_of_pairwise_disjoint {γ₁ γ₂ : ℂ} {Λ : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hadd : IsPSAdd γ₁ γ₂ Λ) (hsmul : IsPSSmul γ₁ γ₂ Λ) {C : ℝ} (hbd : IsPSO2Bound γ₁ γ₂ Λ C)
    {ι : Type*} (s : Finset ι) (F : ι → GL (Fin 2) ℝ → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hFc : ∀ i ∈ s, Continuous (F i)) (hFp : ∀ i ∈ s, IsInPrincipalSeries γ₁ γ₂ (F i))
    (hFM : ∀ i ∈ s, ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F i k‖ ≤ M)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g : GL (Fin 2) ℝ, F i g = 0 ∨ F j g = 0) :
    ∑ i ∈ s, ‖Λ (F i)‖ ≤ C * M := by
  classical
  let ε : ι → ℂ := fun i ↦ if Λ (F i) = 0 then 0 else (‖Λ (F i)‖ : ℂ) / Λ (F i)
  have hε_norm : ∀ i, ‖ε i‖ ≤ 1 := fun i ↦ by
    dsimp [ε]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
  have hε_mul : ∀ i, ε i * Λ (F i) = (‖Λ (F i)‖ : ℂ) := fun i ↦ by
    dsimp [ε]; split_ifs with h
    · simp [h]
    · exact div_mul_cancel₀ _ h
  obtain ⟨hGc, hGp, hGval⟩ := ps_sum hadd hsmul s (fun i ↦ ε i • F i)
    (fun i hi ↦ (hFc i hi).const_smul _) (fun i hi ↦ isInPrincipalSeries_smul _ (hFp i hi))
  have hGM : ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
      ‖(∑ i ∈ s, ε i • F i) k‖ ≤ M := fun k hk ↦ by
    by_cases hex : ∃ i ∈ s, F i k ≠ 0
    · obtain ⟨i₀, hi₀, hne⟩ := hex
      have hsum_k : (∑ i ∈ s, ε i • F i) k = ε i₀ * F i₀ k := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_single i₀ (fun j hj hji ↦ ?_) (fun hni₀ ↦ absurd hi₀ hni₀)
        simp [(hdisj j hj i₀ hi₀ hji k).resolve_right hne]
      rw [hsum_k, norm_mul]
      exact (mul_le_mul (hε_norm i₀) (hFM i₀ hi₀ k hk) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul M)
    · push Not at hex
      have hsum_k : (∑ i ∈ s, ε i • F i) k = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]
      rw [hsum_k, norm_zero]; exact hM0
  have hnorm_eq : ∑ i ∈ s, ‖Λ (F i)‖ = ‖Λ (∑ i ∈ s, ε i • F i)‖ := by
    rw [hGval]
    have hsum_eq : ∑ i ∈ s, Λ (ε i • F i) = ((∑ i ∈ s, ‖Λ (F i)‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hsmul _ (hFc i hi) (hFp i hi), hε_mul i]
    rw [hsum_eq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
  exact hnorm_eq.le.trans (hbd hGc hGp M hGM)

private lemma cuspBump_sub_eq_zero {γ₁ γ₂ : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : GL (Fin 2) ℝ} (hg : uCoord g ≤ 1 / b ∨ 2 / a ≤ uCoord g) :
    cuspBump γ₁ γ₂ a g - cuspBump γ₁ γ₂ b g = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases hg with hle | hge
  · have hbu : b * uCoord g ≤ 1 := (le_div_iff₀' hb).mp hle
    have hau : a * uCoord g ≤ 1 := (mul_le_mul_of_nonneg_right hab (uCoord_nonneg g)).trans hbu
    simp [cuspBump_def, flatBump_eq_one_of_le_one hau, flatBump_eq_one_of_le_one hbu]
  · have hau : 2 ≤ a * uCoord g := (div_le_iff₀' ha).mp hge
    have hbu : 2 ≤ b * uCoord g := hau.trans (mul_le_mul_of_nonneg_right hab (uCoord_nonneg g))
    simp [cuspBump_def, flatBump_eq_zero_of_two_le hau, flatBump_eq_zero_of_two_le hbu]

private lemma cuspBump_sub_o2_le_one (γ₁ γ₂ : ℂ) (a b : ℝ) {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ‖cuspBump γ₁ γ₂ a k - cuspBump γ₁ γ₂ b k‖ ≤ 1 := by
  have hsph : sphericalInduced γ₁ γ₂ k = 1 := by
    simpa only [one_mul, sphericalInduced_one] using sphericalInduced_mul_orthogonal γ₁ γ₂ 1 k hk
  simp only [cuspBump_def, hsph, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have ha0 := flatBump_nonneg (a * uCoord k); have ha1 := flatBump_le_one (a * uCoord k)
  have hb0 := flatBump_nonneg (b * uCoord k); have hb1 := flatBump_le_one (b * uCoord k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Existence of the cusp limit `lim_{r → +∞} Λ (cuspBump γ₁ γ₂ r)` for any linear `Λ`
bounded by the `O₂(ℝ)` supremum norm on `Ind_B^{GL₂(ℝ)} χ_γ^B`. -/
theorem exists_tendsto_cuspBump {γ₁ γ₂ : ℂ} {Λ : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hadd : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      Continuous F₁ → IsInPrincipalSeries γ₁ γ₂ F₁ →
      Continuous F₂ → IsInPrincipalSeries γ₁ γ₂ F₂ → Λ (F₁ + F₂) = Λ F₁ + Λ F₂)
    (hsmul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → Λ (a • F) = a * Λ F)
    {C : ℝ} (hbd : ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ M : ℝ,
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
      ‖Λ F‖ ≤ C * M) :
    ∃ c : ℂ, Filter.Tendsto (fun r : ℝ ↦ Λ (cuspBump γ₁ γ₂ r)) Filter.atTop (nhds c) := by
  have hcauchy : ∀ ε > 0, ∃ R : ℝ, 1 ≤ R ∧
      ∀ a ≥ R, ∀ b ≥ R, ‖Λ (cuspBump γ₁ γ₂ a) - Λ (cuspBump γ₁ γ₂ b)‖ < ε := by
    by_contra hnot; push Not at hnot
    obtain ⟨ε, hε, hR_all⟩ := hnot
    set δ : ℝ := ε / 2; have hδ_eq : δ = ε / 2 := rfl; have hδ : 0 < δ := half_pos hε
    have hstep : ∀ R : ℝ, 1 ≤ R →
        ∃ b : ℝ, R < b ∧ δ ≤ ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ b)‖ := by
      intro R hR
      obtain ⟨a, ha, b, hb, hge⟩ := hR_all R hR
      have htri : ε ≤ ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ a)‖ +
          ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ b)‖ := by
        calc ε ≤ ‖Λ (cuspBump γ₁ γ₂ a) - Λ (cuspBump γ₁ γ₂ b)‖ := hge
          _ = ‖(Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ b)) -
                (Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ a))‖ := by ring_nf
          _ ≤ ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ a)‖ +
                ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ b)‖ := by
              rw [add_comm]; exact norm_sub_le _ _
      by_cases h1 : δ ≤ ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ a)‖
      · refine ⟨a, lt_of_le_of_ne ha ?_, h1⟩
        rintro rfl; simp only [sub_self, norm_zero] at h1; linarith
      · have h1' := not_le.mp h1
        have h2 : δ ≤ ‖Λ (cuspBump γ₁ γ₂ R) - Λ (cuspBump γ₁ γ₂ b)‖ := by linarith
        refine ⟨b, lt_of_le_of_ne hb ?_, h2⟩
        rintro rfl; simp only [sub_self, norm_zero] at h2; linarith
    let Pair := { p : ℝ × ℝ // 1 ≤ p.1 ∧ p.1 < p.2 ∧
      δ ≤ ‖Λ (cuspBump γ₁ γ₂ p.1) - Λ (cuspBump γ₁ γ₂ p.2)‖ }
    have h0 := hstep 1 le_rfl
    let seq : ℕ → Pair := Nat.rec ⟨(1, h0.choose), le_rfl, h0.choose_spec⟩ fun _ prev ↦
      let a' : ℝ := 3 * prev.1.2
      have ha' : 1 ≤ a' := by linarith [prev.2.1, prev.2.2.1]
      ⟨(a', (hstep a' ha').choose), ha', (hstep a' ha').choose_spec⟩
    have hmono : ∀ i j : ℕ, i < j → 3 * (seq i).1.2 ≤ (seq j).1.1 := by
      intro i j hij
      induction j with
      | zero => omega
      | succ k ih =>
        rw [show (seq (k + 1)).1.1 = 3 * (seq k).1.2 from rfl]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
        · linarith [ih hlt, (seq k).2.1, (seq k).2.2.1]
        · exact le_rfl
    let F : ℕ → GL (Fin 2) ℝ → ℂ := fun j ↦
      cuspBump γ₁ γ₂ (seq j).1.1 - cuspBump γ₁ γ₂ (seq j).1.2
    obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
    have hNC : C < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have hl1 := l1_bound_of_pairwise_disjoint hadd hsmul hbd (Finset.range N) F 1 zero_le_one
      (fun j _ ↦ (continuous_cuspBump γ₁ γ₂ (seq j).1.1).sub
        (continuous_cuspBump γ₁ γ₂ (seq j).1.2))
      (fun j _ ↦ isInPrincipalSeries_sub (isInPrincipalSeries_cuspBump γ₁ γ₂ (seq j).1.1)
        (isInPrincipalSeries_cuspBump γ₁ γ₂ (seq j).1.2))
      (fun j _ k hk ↦ cuspBump_sub_o2_le_one γ₁ γ₂ (seq j).1.1 (seq j).1.2 hk)
      fun i hi j hj hij g ↦ by
        wlog hlt : i < j generalizing i j
        · exact (this j hj i hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
        have hai : 0 < (seq i).1.1 := by linarith [(seq i).2.1]
        have hbi : 0 < (seq i).1.2 := lt_trans hai (seq i).2.2.1
        have haj : 0 < (seq j).1.1 := by linarith [(seq j).2.1]
        have hcut := two_div_lt_one_div_of_three_mul hbi (hmono i j hlt)
        by_cases hgu : uCoord g ≤ 1 / (seq i).1.2
        · exact Or.inl (cuspBump_sub_eq_zero hai (seq i).2.2.1.le (Or.inl hgu))
        · exact Or.inr (cuspBump_sub_eq_zero haj (seq j).2.2.1.le
            (Or.inr (hcut.le.trans (not_le.mp hgu).le)))
    have hlow : (N : ℝ) * δ ≤ ∑ j ∈ Finset.range N, ‖Λ (F j)‖ := by
      calc (N : ℝ) * δ = ∑ _ ∈ Finset.range N, δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range N, ‖Λ (F j)‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [ps_sub hadd hsmul (continuous_cuspBump γ₁ γ₂ (seq j).1.1)
              (isInPrincipalSeries_cuspBump _ _ _) (continuous_cuspBump γ₁ γ₂ (seq j).1.2)
              (isInPrincipalSeries_cuspBump _ _ _)]
            exact (seq j).2.2.2
    linarith
  have hnat : CauchySeq (fun n : ℕ ↦ Λ (cuspBump γ₁ γ₂ (n : ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε; obtain ⟨R, _, hR⟩ := hcauchy ε hε; obtain ⟨N, hNR⟩ := exists_nat_ge R
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact hR m (hNR.trans (Nat.cast_le.mpr hm)) n (hNR.trans (Nat.cast_le.mpr hn))
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hnat
  refine ⟨c, ?_⟩
  rw [Metric.tendsto_nhds] at hc ⊢
  intro ε hε
  obtain ⟨R, _, hR⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (hc (ε / 2) (half_pos hε)).exists_forall_of_atTop
  obtain ⟨K, hKR⟩ := exists_nat_ge R
  let M : ℕ := max N K
  refine Filter.eventually_atTop.mpr ⟨max R (M : ℝ), fun r hr ↦ ?_⟩
  calc dist (Λ (cuspBump γ₁ γ₂ r)) c
      ≤ ‖Λ (cuspBump γ₁ γ₂ r) - Λ (cuspBump γ₁ γ₂ (M : ℝ))‖ +
          dist (Λ (cuspBump γ₁ γ₂ (M : ℝ))) c := by
        simpa [dist_eq_norm] using dist_triangle (Λ (cuspBump γ₁ γ₂ r))
          (Λ (cuspBump γ₁ γ₂ (M : ℝ))) c
    _ < ε / 2 + ε / 2 := add_lt_add (hR r ((le_max_left R _).trans hr) M
        (hKR.trans (Nat.cast_le.mpr (le_max_right N K)))) (hN M (le_max_left N K))
    _ = ε := add_halves ε

private def O2MatSet : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  { k | k ∈ Matrix.orthogonalGroup (Fin 2) ℝ }

private lemma continuous_mat_transpose :
    Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.transpose) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma continuous_mat_mul :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1 * p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; fun_prop

private lemma isCompact_O2MatSet : IsCompact O2MatSet := by
  have hclosed : IsClosed O2MatSet := by
    have heq : O2MatSet = { k : Matrix (Fin 2) (Fin 2) ℝ | k * k.transpose = 1 } := by
      ext k; exact Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ
    rw [heq]
    exact isClosed_eq (continuous_mat_mul.comp (continuous_id.prodMk continuous_mat_transpose))
      continuous_const
  let box : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → x ∈ Set.Icc (-1 : ℝ) 1 := fun x y h ↦
    Set.mem_Icc.mpr ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  have hsub : O2MatSet ⊆ box := fun k hk i _ j _ ↦ by
    obtain ⟨h00, h11, _⟩ := orthogonal_entries hk
    fin_cases i <;> fin_cases j
    · exact hle _ _ h00
    · exact hle _ _ (add_comm (k 0 0 ^ 2) (k 0 1 ^ 2) ▸ h00)
    · exact hle _ _ h11
    · exact hle _ _ (add_comm (k 1 0 ^ 2) (k 1 1 ^ 2) ▸ h11)
  exact hbox.of_isClosed_subset hclosed hsub

private def o2SubToGL (k : O2MatSet) : GL (Fin 2) ℝ := orthogonalGL2R k.1 k.2

private lemma continuous_o2SubToGL : Continuous o2SubToGL := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val.congr fun k ↦ (orthogonalGL2R_coe k.1 k.2).symm,
    (continuous_mat_transpose.comp continuous_subtype_val).congr fun k ↦
      (orthogonalGL2R_inv_coe k.1 k.2).symm⟩

/-- Every continuous function on `GL (Fin 2) ℝ` attains a finite supremum on `O₂(ℝ)`. -/
theorem exists_o2_sup_bound {F : GL (Fin 2) ℝ → ℂ} (hFc : Continuous F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M := by
  have : CompactSpace O2MatSet := isCompact_iff_compactSpace.mp isCompact_O2MatSet
  have : Nonempty O2MatSet :=
    ⟨⟨1, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by simp)⟩⟩
  obtain ⟨k₀, _, hk₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((hFc.comp continuous_o2SubToGL).norm).continuousOn
  refine ⟨‖F (o2SubToGL k₀)‖, norm_nonneg _, fun k hk ↦ ?_⟩
  have hkeq : o2SubToGL ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ = k :=
    Units.ext (orthogonalGL2R_coe _ hk)
  rw [← hkeq]; exact hk₀ (Set.mem_univ _)

private lemma principalSeries_vanish_uCoord_zero {γ₁ γ₂ : ℂ} {H : GL (Fin 2) ℝ → ℂ}
    (hH_ps : IsInPrincipalSeries γ₁ γ₂ H)
    (hHw0 : H (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) = 0)
    {k : O2MatSet} (hk0 : uCoord (o2SubToGL k) = 0) :
    H (o2SubToGL k) = 0 := by
  let w₀ : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z
  rw [uCoord_def, div_eq_zero_iff] at hk0
  have h0 : |(o2SubToGL k : Matrix (Fin 2) (Fin 2) ℝ) 0 0| = 0 :=
    hk0.resolve_right (rowNorm_pos _).ne'
  have hcoe : (o2SubToGL k : Matrix (Fin 2) (Fin 2) ℝ) = k.1 := orthogonalGL2R_coe k.1 k.2
  have hk00 : k.1 0 0 = 0 := by
    rw [hcoe] at h0
    exact abs_eq_zero.mp h0
  obtain ⟨h00, h11, h01⟩ := orthogonal_entries k.2
  have hk01_sq : k.1 0 1 = 1 ∨ k.1 0 1 = -1 := sq_eq_one_iff.mp (by nlinarith [h00, hk00])
  have hk01_ne : k.1 0 1 ≠ 0 := by rcases hk01_sq with h | h <;> simp [h]
  rw [hk00, zero_mul, zero_add, mul_eq_zero] at h01
  have hk11 : k.1 1 1 = 0 := h01.resolve_left hk01_ne
  have hk10_sq : k.1 1 0 = 1 ∨ k.1 1 0 = -1 := sq_eq_one_iff.mp (by nlinarith [h11, hk11])
  let b : GL (Fin 2) ℝ := o2SubToGL k * w₀⁻¹
  have hw0_coe : (w₀ : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w₀, HeckeBaxter.swapGL2Z_coe]
  have hw0_inv : w₀⁻¹ = w₀ := by
    rw [← map_inv]; exact congrArg _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hb_mul : ∀ i j : Fin 2, (b : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((k.1 * (Matrix.of ![![(0 : ℝ), 1], ![1, 0]])) i j) := fun i j ↦ by
    simp only [b, hw0_inv, Matrix.GeneralLinearGroup.coe_mul, hcoe, hw0_coe]
  have hb01 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    rw [hb_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [hk00]
  have hb00 : |(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| = 1 := by
    rw [hb_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hk00, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      zero_add, mul_one]
    rcases hk01_sq with h | h <;> simp [h]
  have hb11 : |(b : Matrix (Fin 2) (Fin 2) ℝ) 1 1| = 1 := by
    rw [hb_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hk11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero, mul_one]
    rcases hk10_sq with h | h <;> simp [h]
  have hchar : borelChar γ₁ γ₂ b = 1 := by
    rw [borelChar_def, hb00, hb11, Complex.ofReal_one, Complex.one_cpow, Complex.one_cpow, one_mul]
  rw [show o2SubToGL k = b * w₀ by simp [b], hH_ps b hb01 w₀, hchar, one_mul, hHw0]

private lemma exists_o2_right_mul_bound (γ₁ γ₂ : ℂ) (γ : GL (Fin 2) ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : GL (Fin 2) ℝ → ℂ}, IsInPrincipalSeries γ₁ γ₂ G →
      ∀ M : ℝ, (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ M) →
      ∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        ‖G (k * γ⁻¹)‖ ≤ C * M := by
  have : CompactSpace O2MatSet := isCompact_iff_compactSpace.mp isCompact_O2MatSet
  have : Nonempty O2MatSet :=
    ⟨⟨1, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by simp)⟩⟩
  let f : O2MatSet → ℝ := fun k ↦ ‖sphericalInduced γ₁ γ₂ (o2SubToGL k * γ⁻¹)‖
  have hf_cont : Continuous f :=
    ((continuous_sphericalInduced γ₁ γ₂).comp (continuous_o2SubToGL.mul continuous_const)).norm
  obtain ⟨k₀, _, hk₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  refine ⟨max 1 (f k₀), le_max_left 1 _, fun {G} hG M hM k hk ↦ ?_⟩
  have hk_eq : o2SubToGL ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ = k :=
    Units.ext (orthogonalGL2R_coe _ hk)
  have hle : ‖sphericalInduced γ₁ γ₂ (k * γ⁻¹)‖ ≤ max 1 (f k₀) := by
    rw [← hk_eq]; exact (hk₀ (Set.mem_univ _)).trans (le_max_right 1 _)
  rw [eq_sphericalInduced_mul_iwasawaO2 γ₁ γ₂ hG (k * γ⁻¹), norm_mul]
  exact mul_le_mul hle (hM _ (iwasawaO2_mem _)) (norm_nonneg _) (by positivity)

private lemma exists_delta_cusp_step {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hadd : IsPSAdd γ₁ γ₂ ν) (hsmul : IsPSSmul γ₁ γ₂ ν)
    {Cν : ℝ} (hCν0 : 0 ≤ Cν) (hbd : IsPSO2Bound γ₁ γ₂ ν Cν) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hR0 : ‖ν (cuspBump γ₁ γ₂ R)‖ < ε / 4)
    (hfail : ∀ δ > 0, ∃ F : GL (Fin 2) ℝ → ℂ, Continuous F ∧ IsInPrincipalSeries γ₁ γ₂ F ∧
      (∀ g : GL (Fin 2) ℝ, δ ≤ uCoord g → F g = 0) ∧ (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ 1) ∧
      ε < ‖ν F‖) :
    ∃ (s : ℝ) (G : GL (Fin 2) ℝ → ℂ),
      2 * R ≤ s ∧ Continuous G ∧ IsInPrincipalSeries γ₁ γ₂ G ∧
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ 2) ∧
      (∀ g : GL (Fin 2) ℝ, (uCoord g ≤ 1 / s ∨ 2 / R ≤ uCoord g) → G g = 0) ∧
      ε / 2 < ‖ν G‖ := by
  have : CompactSpace O2MatSet := isCompact_iff_compactSpace.mp isCompact_O2MatSet
  let w₀ : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z
  obtain ⟨F, hFc, hFp, hF_supp, hF_o2, hF_nu⟩ := hfail (2 / R) (by positivity)
  let H : GL (Fin 2) ℝ → ℂ := F - F w₀ • cuspBump γ₁ γ₂ R
  have hHc : Continuous H := hFc.sub ((continuous_cuspBump γ₁ γ₂ R).const_smul (F w₀))
  have hHp : IsInPrincipalSeries γ₁ γ₂ H :=
    isInPrincipalSeries_sub hFp (isInPrincipalSeries_smul _ (isInPrincipalSeries_cuspBump γ₁ γ₂ R))
  have hHw0 : H w₀ = 0 := by dsimp [H]; rw [cuspBump_w0, mul_one, sub_self]
  have hH_nu : 3 * ε / 4 < ‖ν H‖ := by
    have hF_sub : F = H + F w₀ • cuspBump γ₁ γ₂ R := by ext g; simp [H]
    have h_eq : ν F = ν H + F w₀ * ν (cuspBump γ₁ γ₂ R) := by
      nth_rw 1 [hF_sub]
      rw [hadd hHc hHp ((continuous_cuspBump γ₁ γ₂ R).const_smul (F w₀))
        (isInPrincipalSeries_smul _ (isInPrincipalSeries_cuspBump γ₁ γ₂ R)),
        hsmul _ (continuous_cuspBump γ₁ γ₂ R) (isInPrincipalSeries_cuspBump γ₁ γ₂ R)]
    have hnorm_c : ‖F w₀ * ν (cuspBump γ₁ γ₂ R)‖ < ε / 4 := by
      rw [norm_mul]
      calc ‖F w₀‖ * ‖ν (cuspBump γ₁ γ₂ R)‖
          ≤ 1 * ‖ν (cuspBump γ₁ γ₂ R)‖ :=
            mul_le_mul_of_nonneg_right (hF_o2 w₀ w0_mem_orthogonal) (norm_nonneg _)
        _ < ε / 4 := by linarith
    have htri : ‖ν F‖ ≤ ‖ν H‖ + ‖F w₀ * ν (cuspBump γ₁ γ₂ R)‖ := by rw [h_eq]; exact norm_add_le _ _
    linarith
  let η₀ : ℝ := ε / (4 * (Cν + 1))
  have hη₀ : 0 < η₀ := by positivity
  let E : Set O2MatSet := { k : O2MatSet | η₀ ≤ ‖H (o2SubToGL k)‖ }
  have hE_compact : IsCompact E :=
    (isClosed_le continuous_const (hHc.comp continuous_o2SubToGL).norm).isCompact
  obtain ⟨s, hs_ge, hs_small⟩ : ∃ s : ℝ, 2 * R ≤ s ∧
      ∀ k : GL (Fin 2) ℝ, (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        uCoord k < 2 / s → ‖H k‖ ≤ η₀ := by
    by_cases hE_ne : E.Nonempty
    · obtain ⟨k₀, hk₀E, hk₀_min⟩ := hE_compact.exists_isMinOn hE_ne
        (continuous_uCoord.comp continuous_o2SubToGL).continuousOn
      have hu_pos : 0 < uCoord (o2SubToGL k₀) := by
        refine lt_of_le_of_ne (uCoord_nonneg _) fun h0 ↦ ?_
        have hHz := principalSeries_vanish_uCoord_zero hHp hHw0 h0.symm
        have hge : η₀ ≤ ‖H (o2SubToGL k₀)‖ := hk₀E
        rw [hHz, norm_zero] at hge; linarith
      let s : ℝ := max (2 * R) (3 / uCoord (o2SubToGL k₀))
      refine ⟨s, le_max_left _ _, fun k hk hlt ↦ ?_⟩
      have h2s : 2 / s ≤ 2 / (3 / uCoord (o2SubToGL k₀)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_right _ _)
      have h23 : 2 / (3 / uCoord (o2SubToGL k₀)) < uCoord (o2SubToGL k₀) := by
        rw [div_div_eq_mul_div, div_lt_iff₀ (by norm_num)]; linarith
      have hkeq : o2SubToGL ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ = k :=
        Units.ext (orthogonalGL2R_coe _ hk)
      have hk_lt : (uCoord ∘ o2SubToGL) ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ <
          (uCoord ∘ o2SubToGL) k₀ := by
        change uCoord (o2SubToGL ⟨_, hk⟩) < uCoord (o2SubToGL k₀)
        rw [hkeq]; exact hlt.trans (h2s.trans_lt h23)
      have hnot_mem : (⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ : O2MatSet) ∉ E := fun hm ↦
        not_le_of_gt hk_lt (hk₀_min hm)
      change ¬ (η₀ ≤ ‖H (o2SubToGL ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩)‖) at hnot_mem
      rw [hkeq] at hnot_mem; exact (not_le.mp hnot_mem).le
    · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
      refine ⟨2 * R, le_rfl, fun k hk _ ↦ ?_⟩
      have hkeq : o2SubToGL ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ = k :=
        Units.ext (orthogonalGL2R_coe _ hk)
      have hnot_mem : (⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩ : O2MatSet) ∉ E := by
        rw [hE_ne]; exact Set.notMem_empty _
      change ¬ (η₀ ≤ ‖H (o2SubToGL ⟨(k : Matrix (Fin 2) (Fin 2) ℝ), hk⟩)‖) at hnot_mem
      rw [hkeq] at hnot_mem; exact (not_le.mp hnot_mem).le
  let G : GL (Fin 2) ℝ → ℂ := fun g ↦ ((1 - flatBump (s * uCoord g) : ℝ) : ℂ) * H g
  let D : GL (Fin 2) ℝ → ℂ := fun g ↦ ((flatBump (s * uCoord g) : ℝ) : ℂ) * H g
  have hGc : Continuous G := (Complex.continuous_ofReal.comp (continuous_const.sub
    (continuous_flatBump.comp (continuous_const.mul continuous_uCoord)))).mul hHc
  have hGp := isInPrincipalSeries_smul_real (fun g ↦ 1 - flatBump (s * uCoord g))
    (fun b hb g ↦ by simp [uCoord_borel_mul hb]) hHp
  have hDc : Continuous D := (Complex.continuous_ofReal.comp
    (continuous_flatBump.comp (continuous_const.mul continuous_uCoord))).mul hHc
  have hDp := isInPrincipalSeries_smul_real (fun g ↦ flatBump (s * uCoord g))
    (fun b hb g ↦ by simp [uCoord_borel_mul hb]) hHp
  have hD_o2 : ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖D k‖ ≤ η₀ :=
    fun k hk ↦ by
    by_cases hku : uCoord k < 2 / s
    · rw [show D k = ((flatBump (s * uCoord k) : ℝ) : ℂ) * H k from rfl, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (flatBump_nonneg _)]
      exact (mul_le_mul (flatBump_le_one _) (hs_small k hk hku) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · have hs_pos : 0 < s := by linarith
      simp [D, flatBump_eq_zero_of_two_le ((div_le_iff₀' hs_pos).mp (not_lt.mp hku)), hη₀.le]
  have hD_nu : ‖ν D‖ ≤ ε / 4 := by
    calc ‖ν D‖ ≤ Cν * η₀ := hbd hDc hDp η₀ hD_o2
      _ = (Cν / (Cν + 1)) * (ε / 4) := by dsimp [η₀]; field_simp
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = ε / 4 := one_mul _
  have hG_nu : ε / 2 < ‖ν G‖ := by
    have hH_eq : H = G + D := by ext g; simp only [G, D, Pi.add_apply]; push_cast; ring
    have htri : ‖ν H‖ ≤ ‖ν G‖ + ‖ν D‖ := by rw [hH_eq, hadd hGc hGp hDc hDp]; exact norm_add_le _ _
    linarith
  have hG_o2 : ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ 2 :=
    fun k hk ↦ by
    have hH_o2 : ‖H k‖ ≤ 2 := by
      calc ‖H k‖ = ‖F k - F w₀ * cuspBump γ₁ γ₂ R k‖ := rfl
        _ ≤ ‖F k‖ + ‖F w₀‖ * ‖cuspBump γ₁ γ₂ R k‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ 1 + 1 * 1 := add_le_add (hF_o2 k hk) (mul_le_mul (hF_o2 w₀ w0_mem_orthogonal)
            (cuspBump_o2_le_one γ₁ γ₂ R hk) (norm_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have h1f : |1 - flatBump (s * uCoord k)| ≤ 1 := by
      have := flatBump_nonneg (s * uCoord k); have := flatBump_le_one (s * uCoord k)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show G k = ((1 - flatBump (s * uCoord k) : ℝ) : ℂ) * H k from rfl, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul h1f hH_o2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hG_supp : ∀ g : GL (Fin 2) ℝ, (uCoord g ≤ 1 / s ∨ 2 / R ≤ uCoord g) → G g = 0 :=
    fun g hg ↦ by
    have hs_pos : 0 < s := by linarith
    rcases hg with hle | hge
    · simp [G, flatBump_eq_one_of_le_one ((le_div_iff₀' hs_pos).mp hle)]
    · have hcg : cuspBump γ₁ γ₂ R g = 0 := by
        simp [cuspBump_def, flatBump_eq_zero_of_two_le ((div_le_iff₀' hR).mp hge)]
      simp [G, H, hF_supp g hge, hcg]
  exact ⟨s, G, hs_ge, hGc, hGp, hG_o2, hG_supp, hG_nu⟩

/-- Uniform cusp-neighborhood localization bound: if `ν (cuspBump γ₁ γ₂ r) → 0`, then `ν` is
arbitrarily small in operator norm on functions supported sufficiently close to the cusp. -/
theorem exists_delta_cusp_bound {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hadd : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      Continuous F₁ → IsInPrincipalSeries γ₁ γ₂ F₁ →
      Continuous F₂ → IsInPrincipalSeries γ₁ γ₂ F₂ → ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hsmul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    {Cν : ℝ} (hCν0 : 0 ≤ Cν)
    (hbd : ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ M : ℝ,
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
      ‖ν F‖ ≤ Cν * M)
    (hν_cusp : Filter.Tendsto (fun r : ℝ ↦ ν (cuspBump γ₁ γ₂ r)) Filter.atTop (nhds 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F →
      (∀ g : GL (Fin 2) ℝ, δ ≤ uCoord g → F g = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
      ‖ν F‖ ≤ ε * M := by
  intro ε hε
  have h1 : ∃ δ > 0, ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F →
      (∀ g : GL (Fin 2) ℝ, δ ≤ uCoord g → F g = 0) →
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ 1) →
      ‖ν F‖ ≤ ε := by
    by_contra hnot; push Not at hnot
    rw [Metric.tendsto_nhds] at hν_cusp
    obtain ⟨R₀, hR₀_spec⟩ := (hν_cusp (ε / 4) (by positivity)).exists_forall_of_atTop
    let R_init : ℝ := max 1 R₀
    have hR₀ : ∀ r ≥ R_init, ‖ν (cuspBump γ₁ γ₂ r)‖ < ε / 4 := fun r hr ↦ by
      simpa only [dist_zero_right] using hR₀_spec r ((le_max_right 1 R₀).trans hr)
    let Step := Σ' (R s : ℝ) (G : GL (Fin 2) ℝ → ℂ),
      R_init ≤ R ∧ 2 * R ≤ s ∧ Continuous G ∧ IsInPrincipalSeries γ₁ γ₂ G ∧
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ 2) ∧
      (∀ g : GL (Fin 2) ℝ, (uCoord g ≤ 1 / s ∨ 2 / R ≤ uCoord g) → G g = 0) ∧ ε / 2 < ‖ν G‖
    let stepFn : ∀ (R : ℝ), R_init ≤ R → Step := fun R hR ↦
      have hR_pos : 0 < R := by linarith [le_max_left (1 : ℝ) R₀]
      let ex := exists_delta_cusp_step hadd hsmul hCν0 hbd hε hR_pos (hR₀ R hR) hnot
      ⟨R, ex.choose, ex.choose_spec.choose, hR, ex.choose_spec.choose_spec⟩
    let seq : ℕ → Step := Nat.rec (stepFn R_init le_rfl) fun _ prev ↦
      stepFn (3 * prev.2.1) (by linarith [prev.2.2.2.1, prev.2.2.2.2.1, le_max_left (1 : ℝ) R₀])
    have hmono : ∀ i j : ℕ, i < j → 3 * (seq i).2.1 ≤ (seq j).1 := by
      intro i j hij
      induction j with
      | zero => omega
      | succ k ih =>
        rw [show (seq (k + 1)).1 = 3 * (seq k).2.1 from rfl]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
        · linarith [ih hlt, (seq k).2.2.2.1, (seq k).2.2.2.2.1, le_max_left (1 : ℝ) R₀]
        · exact le_rfl
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * Cν / ε)
    have hNC : Cν * 2 < (N : ℝ) * (ε / 2) := by
      have h1' : 4 * Cν < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN; linarith
    have hl1 := l1_bound_of_pairwise_disjoint hadd hsmul hbd (Finset.range N)
      (fun j ↦ (seq j).2.2.1) 2 (by norm_num)
      (fun j _ ↦ (seq j).2.2.2.2.2.1) (fun j _ ↦ (seq j).2.2.2.2.2.2.1)
      (fun j _ ↦ (seq j).2.2.2.2.2.2.2.1) fun i hi j hj hij g ↦ by
        wlog hlt : i < j generalizing i j
        · exact (this j hj i hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
        have hi_R : 0 < (seq i).1 := by linarith [(seq i).2.2.2.1, le_max_left (1 : ℝ) R₀]
        have hi_s : 0 < (seq i).2.1 := by linarith [(seq i).2.2.2.2.1]
        have hcut := two_div_lt_one_div_of_three_mul hi_s (hmono i j hlt)
        by_cases hgu : uCoord g ≤ 1 / (seq i).2.1
        · exact Or.inl ((seq i).2.2.2.2.2.2.2.2.1 g (Or.inl hgu))
        · exact Or.inr ((seq j).2.2.2.2.2.2.2.2.1 g
            (Or.inr (hcut.le.trans (not_le.mp hgu).le)))
    have hlow : (N : ℝ) * (ε / 2) ≤ ∑ j ∈ Finset.range N, ‖ν (seq j).2.2.1‖ := by
      calc (N : ℝ) * (ε / 2) = ∑ _ ∈ Finset.range N, (ε / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range N, ‖ν (seq j).2.2.1‖ :=
            Finset.sum_le_sum fun j _ ↦ (seq j).2.2.2.2.2.2.2.2.2.le
    linarith
  obtain ⟨δ, hδ, hδ_spec⟩ := h1
  refine ⟨δ, hδ, fun {F} hFc hFp hF_supp M hM0 hM ↦ ?_⟩
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · exact (hbd hFc hFp 0 hM).trans_eq (by ring)
  · let G : GL (Fin 2) ℝ → ℂ := ((M⁻¹ : ℝ) : ℂ) • F
    have hG_o2 : ∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ 1 :=
      fun k hk ↦ by
      rw [show G k = ((M⁻¹ : ℝ) : ℂ) * F k from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hM0)]
      exact (mul_le_mul_of_nonneg_left (hM k hk) (inv_nonneg.mpr hM0)).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')
    have hG_nu := hδ_spec (hFc.const_smul _) (isInPrincipalSeries_smul _ hFp)
      (fun g hg ↦ by dsimp [G]; simp [hF_supp g hg]) hG_o2
    rw [hsmul ((M⁻¹ : ℝ) : ℂ) hFc hFp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM0)] at hG_nu
    calc ‖ν F‖ = M * (M⁻¹ * ‖ν F‖) := by field_simp [hM_pos.ne']
      _ ≤ M * ε := mul_le_mul_of_nonneg_left hG_nu hM0
      _ = ε * M := mul_comm M ε

/-! ### 2. Open Bruhat chart and rational-point localization -/

/-- Open Bruhat chart predicate `g 0 0 ≠ 0 ∧ g 0 1 / g 0 0 ∈ S` on `B \ GL₂(ℝ)`. -/
def inUpperSheet (S : Set ℝ) (g : GL (Fin 2) ℝ) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∈ S

/-- Characterization lemma for `inUpperSheet`. -/
theorem inUpperSheet_iff (S : Set ℝ) (g : GL (Fin 2) ℝ) :
    inUpperSheet S g ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∧
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∈ S := by rfl

/-- Factorization `g = b * unipotentGL2R (g 0 1 / g 0 0)` on the open Bruhat cell `g 0 0 ≠ 0`. -/
theorem eq_borel_mul_unipotent_of_zero_zero_ne_zero {g : GL (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0) :
    ∃ b : GL (Fin 2) ℝ, (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
      g = b * unipotentGL2R ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 /
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
  set x : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  refine ⟨g * (unipotentGL2R x)⁻¹, ?_, (inv_mul_cancel_right g (unipotentGL2R x)).symm⟩
  rw [unipotentGL2R_inv, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    unipotentGL2R_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, x]
  field_simp [hg]; ring

/-- Continuity of `unipotentGL2R : ℝ → GL (Fin 2) ℝ`. -/
theorem continuous_unipotentGL2R : Continuous unipotentGL2R := by
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ ?_,
      continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
  · change Continuous fun x : ℝ ↦ (unipotentGL2R x : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp only [unipotentGL2R_coe, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> (dsimp; fun_prop)
  · change Continuous fun x : ℝ ↦
      (((unipotentGL2R x)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp only [unipotentGL2R_inv, unipotentGL2R_coe, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> (dsimp; fun_prop)

/-- Primitive integer pair `(-q.num, q.den)` associated to a rational number `q : ℚ`. -/
def ratPrimPair (q : ℚ) : PrimitivePair :=
  ⟨(-q.num, (q.den : ℤ)), by simpa [Int.gcd] using q.reduced,
    Or.inl (Int.natCast_pos.mpr q.pos)⟩

/-- Integral matrix `γ_q ∈ GL₂(ℤ)` mapping the cusp `w₀` to rational point `q : ℚ`. -/
def ratGamma (q : ℚ) : GL (Fin 2) ℤ :=
  borelCosetRep (ratPrimPair q) * HeckeBaxter.swapGL2Z

/-- Defining equation for `ratGamma`. -/
theorem ratGamma_def (q : ℚ) :
    ratGamma q = borelCosetRep (ratPrimPair q) * HeckeBaxter.swapGL2Z := by rfl

/-- Real embedding of `ratGamma q` into `GL (Fin 2) ℝ`. -/
def ratGammaR (q : ℚ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (ratGamma q)

/-- Defining equation for `ratGammaR`. -/
theorem ratGammaR_def (q : ℚ) :
    ratGammaR q = Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (ratGamma q) := by rfl

/-- Exact matrix entries and Bézout identity for `ratGamma q`. -/
theorem ratGamma_entries (q : ℚ) :
    let m : ℤ := q.num
    let n : ℤ := (q.den : ℤ)
    let k₀ : ℤ := (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    let l₀ : ℤ := (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -m ∧
      (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = n ∧
      0 ≤ l₀ ∧ l₀ < n ∧ k₀ * n + l₀ * m = 1 := by
  let p := ratPrimPair q
  have hp : p.1.2 ≠ 0 := (Int.natCast_pos.mpr q.pos).ne'
  have h00 : (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -q.num := by
    simp [ratGamma_def, Matrix.mul_apply, Fin.sum_univ_two, HeckeBaxter.swapGL2Z_coe,
      borelCosetRep_zero_one, ratPrimPair]
  have h10 : (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (q.den : ℤ) := by
    simp [ratGamma_def, Matrix.mul_apply, Fin.sum_univ_two, HeckeBaxter.swapGL2Z_coe,
      borelCosetRep_one_one, ratPrimPair]
  have hk0 : (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
      (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    simp [ratGamma_def, Matrix.mul_apply, Fin.sum_univ_two, HeckeBaxter.swapGL2Z_coe, p]
  have hl0 : (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      (borelCosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    simp [ratGamma_def, Matrix.mul_apply, Fin.sum_univ_two, HeckeBaxter.swapGL2Z_coe, p]
  have hl_nn := borelCosetRep_one_zero_nonneg_of_snd_ne_zero hp
  have hl_lt := borelCosetRep_one_zero_lt_of_snd_ne_zero hp
  have hdet := borelCosetRep_det_of_snd_ne_zero hp
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
    borelCosetRep_zero_one, borelCosetRep_one_one] at hdet
  have hp1 : p.1.1 = -q.num := rfl
  have hp2 : p.1.2 = (q.den : ℤ) := rfl
  refine ⟨h00, h10, ?_, ?_, ?_⟩
  · simpa [hl0] using hl_nn
  · simpa [hl0, hp2] using hl_lt
  · rw [hk0, hl0]; rw [hp1, hp2] at hdet; linarith

/-- Rational-point localization bound: by `GL₂(ℤ)`-invariance, any functional satisfying the cusp
localization hypothesis `hdelta` is arbitrarily small in operator norm on functions supported near
a rational point `q : ℚ`. -/
theorem exists_rat_neighborhood_bound {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (hdelta : ∀ ε > 0, ∃ δ > 0, ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F →
      (∀ g : GL (Fin 2) ℝ, δ ≤ uCoord g → F g = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
      ‖ν F‖ ≤ ε * M)
    (q : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {G : GL (Fin 2) ℝ → ℂ},
      Continuous G → IsInPrincipalSeries γ₁ γ₂ G →
      (∀ g : GL (Fin 2) ℝ,
        ¬ inUpperSheet (Set.Ioo ((q : ℝ) - r) ((q : ℝ) + r)) g → G g = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ M) →
      ‖ν G‖ ≤ ε * M := by
  let γq : GL (Fin 2) ℤ := ratGamma q
  let γqR : GL (Fin 2) ℝ := ratGammaR q
  obtain ⟨Cq, hCq1, hCq⟩ := exists_o2_right_mul_bound γ₁ γ₂ γqR
  have hCq_pos : 0 < Cq := lt_of_lt_of_le zero_lt_one hCq1
  obtain ⟨δ, hδ, hδ_spec⟩ := hdelta (ε / Cq) (div_pos hε hCq_pos)
  obtain ⟨hγ00, hγ10, -, -, -⟩ := ratGamma_entries q
  have hq00 : ((unipotentGL2R (q : ℝ) * γqR : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      0 := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, unipotentGL2R_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      γqR, ratGammaR_def]
    change (((γq : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) +
      (q : ℝ) * (((γq : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) = 0
    have hqn : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    rw [hγ00, hγ10, Int.cast_neg, hqn, Int.cast_natCast, div_mul_cancel₀ _ (by positivity)]; ring
  have huq : uCoord (unipotentGL2R (q : ℝ) * γqR) = 0 := by simp [uCoord_def, hq00]
  have hcont_x : Continuous (fun x : ℝ ↦ uCoord (unipotentGL2R x * γqR)) :=
    continuous_uCoord.comp (continuous_unipotentGL2R.mul continuous_const)
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp <|
    (hcont_x.tendsto (q : ℝ)).eventually (by rw [huq]; exact Iio_mem_nhds hδ)
  refine ⟨r, hr, fun {G} hGc hGp hG_supp M hM0 hM ↦ ?_⟩
  let G' : GL (Fin 2) ℝ → ℂ := fun g ↦ G (g * γqR⁻¹)
  have hG'c : Continuous G' := hGc.comp (continuous_id.mul continuous_const)
  have hG'p : IsInPrincipalSeries γ₁ γ₂ G' := isInPrincipalSeries_right_mul γ₁ γ₂ hGp γqR⁻¹
  have hν_eq : ν G = ν G' := by
    have hinv := hν_inv hG'c hG'p γq
    change ν (fun g ↦ G' (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γq)) = ν G' at hinv
    rw [← ratGammaR_def q] at hinv
    rwa [show (fun g ↦ G' (g * γqR)) = G by ext g; simp [G']] at hinv
  have hG'_supp : ∀ g : GL (Fin 2) ℝ, δ ≤ uCoord g → G' g = 0 := fun g hg ↦ by
    by_contra hne
    have hin : inUpperSheet (Set.Ioo ((q : ℝ) - r) ((q : ℝ) + r)) (g * γqR⁻¹) := by
      by_contra hnot; exact hne (hG_supp (g * γqR⁻¹) hnot)
    rw [inUpperSheet_iff] at hin
    obtain ⟨b, hb, hbg⟩ := eq_borel_mul_unipotent_of_zero_zero_ne_zero hin.1
    set x : ℝ := ((g * γqR⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 /
      ((g * γqR⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    have hxg : g = b * (unipotentGL2R x * γqR) := by
      calc g = (g * γqR⁻¹) * γqR := by simp
        _ = (b * unipotentGL2R x) * γqR := by rw [← hbg]
        _ = b * (unipotentGL2R x * γqR) := mul_assoc _ _ _
    have hx_mem : x ∈ Metric.ball (q : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hin.2.2], by linarith [hin.2.1]⟩
    have hu_lt : uCoord g < δ := by rw [hxg, uCoord_borel_mul hb]; exact hr_ball hx_mem
    linarith
  rw [hν_eq]
  calc ‖ν G'‖ ≤ (ε / Cq) * (Cq * M) :=
        hδ_spec hG'c hG'p hG'_supp (Cq * M) (mul_nonneg hCq_pos.le hM0)
          (fun k hk ↦ hCq hGp M hM k hk)
    _ = ε * M := by field_simp [hCq_pos.ne']

end HeckeBaxter
end Papers.arxiv_2507_09979
