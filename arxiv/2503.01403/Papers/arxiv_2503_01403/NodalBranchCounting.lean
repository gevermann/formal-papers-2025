module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalAsymptotics
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Branch Counting and Polar Phase Identities for Nodal Sets

Provides reusable zero-counting and polar-coordinate phase-shift lemmas supporting Lemma 1
of Keskin (`arXiv:2503.01403v1`, Section 3):

- `psi₁_left_re_deriv`, `psi₁_right_re_deriv`: derivatives of $\mathrm{Re}\,\psi_1$ along the
  real spectral line.
- `abs_sin_ge_of_dist_int_pi`: lower bound on $|\sin u|$ from distance to $\pi\mathbb{Z}$.
- `count_zeros_sin_perturbed`: exact zero-counting, strict monotonicity, and phase localization
  for $C^1$ perturbations of $R\sin\varphi(x)$.
- `right_polar_identity`, `right_branch_shift`: amplitude-phase representation and branch index
  alignment on $[\pi/2, \pi]$.

## Source correspondence

- Lemma 1 (Sturm zero counting and branch localization on $(0, \pi/2)$ and $(\pi/2, \pi)$):
  `main.tex`, lines 495–613.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

public section

lemma psi₁_left_re_deriv (L : DiscontinuousDiracProblem) (μ : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ (psi₁Left L (μ : ℂ) t).re)
      (-(μ - L.V x) * (psi₂Left L (μ : ℂ) x).re - L.m * (psi₂Left L (μ : ℂ) x).re) x := by
  obtain ⟨_, _, _, _, hodeL, _, _, _⟩ := psi_isDiracSolution L (μ : ℂ)
  have hwithin := (hodeL x ⟨hx.1.le, hx.2.le⟩).1
  have hderiv := hwithin.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hderiv
  have hre : Complex.reCLM
      (((L.V x - L.m : ℝ) : ℂ) * psi₂Left L (μ : ℂ) x - (μ : ℂ) * psi₂Left L (μ : ℂ) x) =
      -(μ - L.V x) * (psi₂Left L (μ : ℂ) x).re - L.m * (psi₂Left L (μ : ℂ) x).re := by
    rw [Complex.reCLM_apply, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  exact hre ▸ hd

lemma psi₁_right_re_deriv (L : DiscontinuousDiracProblem) (μ : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (Real.pi / 2) Real.pi) :
    HasDerivAt (fun t ↦ (psi₁Right L (μ : ℂ) t).re)
      (-(μ - L.V x) * (psi₂Right L (μ : ℂ) x).re - L.m * (psi₂Right L (μ : ℂ) x).re) x := by
  obtain ⟨_, _, _, _, _, hodeR, _, _⟩ := psi_isDiracSolution L (μ : ℂ)
  have hwithin := (hodeR x ⟨hx.1.le, hx.2.le⟩).1
  have hderiv := hwithin.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hderiv
  have hre : Complex.reCLM
      (((L.V x - L.m : ℝ) : ℂ) * psi₂Right L (μ : ℂ) x - (μ : ℂ) * psi₂Right L (μ : ℂ) x) =
      -(μ - L.V x) * (psi₂Right L (μ : ℂ) x).re - L.m * (psi₂Right L (μ : ℂ) x).re := by
    rw [Complex.reCLM_apply, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  exact hre ▸ hd

private lemma injOn_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x ∧ f' x ≠ 0) :
    Set.InjOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hf_cont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ (hf_deriv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩).1)
    have hne := (hf_deriv c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩).2
    rw [hxy, sub_self, zero_div] at hc_eq
    exact absurd hc_eq.symm hne.symm
  · rfl
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (hf_cont.mono (Icc_subset_Icc hy.1 hx.2))
      (fun z hz ↦ (hf_deriv z ⟨lt_of_le_of_lt hy.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩).1)
    have hne := (hf_deriv c ⟨lt_of_le_of_lt hy.1 hc.1, lt_of_lt_of_le hc.2 hx.2⟩).2
    rw [hxy, sub_self, zero_div] at hc_eq
    exact absurd hc_eq.symm hne.symm

lemma abs_sin_ge_of_dist_int_pi {u η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ Real.pi / 2)
    (hdist : ∀ j : ℤ, η ≤ |u - (j : ℝ) * Real.pi|) :
    (2 / Real.pi) * η ≤ |Real.sin u| := by
  let j : ℤ := round (u / Real.pi)
  have hj : |u / Real.pi - (j : ℝ)| ≤ 1 / 2 := abs_sub_round (u / Real.pi)
  have hu_pi : |u - (j : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have heq : u - (j : ℝ) * Real.pi = (u / Real.pi - (j : ℝ)) * Real.pi := by
      field_simp [Real.pi_ne_zero]
    rw [heq, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin u| = |Real.sin (u - (j : ℝ) * Real.pi)| := by
    have : u = (u - (j : ℝ) * Real.pi) + (j : ℝ) * Real.pi := by ring
    conv_lhs => rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
  rw [hsin_eq]
  set v := u - (j : ℝ) * Real.pi
  have hv_ge : η ≤ |v| := hdist j
  rcases le_total 0 v with h0 | h0
  · rw [abs_of_nonneg h0] at hv_ge hu_pi
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
    exact le_trans (mul_le_mul_of_nonneg_left hv_ge (by positivity))
      (Real.mul_le_sin h0 hu_pi)
  · have hv' : 0 ≤ -v := neg_nonneg.mpr h0
    rw [abs_of_nonpos h0] at hv_ge hu_pi
    have hsin_nn : 0 ≤ Real.sin (-v) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hv' (by linarith)
    rw [← abs_neg (Real.sin v), ← Real.sin_neg, abs_of_nonneg hsin_nn]
    exact le_trans (mul_le_mul_of_nonneg_left hv_ge (by positivity))
      (Real.mul_le_sin hv' hu_pi)

lemma count_zeros_sin_perturbed {g g' φ φ' : ℝ → ℝ} {a b R δ c_sin : ℝ}
    (hab : a < b) (hR : 0 < R) (hc_sin : 0 < c_sin)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_mono : StrictMonoOn φ (Icc a b))
    (hφ'_pos : ∀ x ∈ Ioo a b, 0 < φ' x)
    (hg_approx : ∀ x ∈ Icc a b, |g x - R * Real.sin (φ x)| ≤ δ)
    (hg'_approx : ∀ x ∈ Ioo a b, |g' x - φ' x * R * Real.cos (φ x)| < φ' x * R / 2)
    (hφa : c_sin ≤ |Real.sin (φ a)|) (hφb : c_sin ≤ |Real.sin (φ b)|)
    (hδ : δ < R * ((2 / Real.pi) * min c_sin (Real.pi / 4))) :
    ∃ (z : ℤ → ℝ),
      (∀ j : ℤ, φ a < (j : ℝ) * Real.pi → (j : ℝ) * Real.pi < φ b →
        z j ∈ Ioo a b ∧ g (z j) = 0 ∧ |φ (z j) - (j : ℝ) * Real.pi| ≤ Real.pi / 4) ∧
      (∀ j₁ j₂ : ℤ, φ a < (j₁ : ℝ) * Real.pi → j₁ < j₂ → (j₂ : ℝ) * Real.pi < φ b →
        z j₁ < z j₂) ∧
      (∀ x ∈ Icc a b, g x = 0 →
        ∃ j : ℤ, φ a < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φ b ∧ z j = x) := by
  let η : ℝ := min c_sin (Real.pi / 4)
  have hη_pos : 0 < η := lt_min hc_sin (by positivity)
  have hη_le_pi4 : η ≤ Real.pi / 4 := min_le_right _ _
  have hdist_a : ∀ j : ℤ, η ≤ |φ a - (j : ℝ) * Real.pi| := by
    intro j
    have hs : |Real.sin (φ a)| ≤ |φ a - (j : ℝ) * Real.pi| := by
      have heq : φ a = (φ a - (j : ℝ) * Real.pi) + (j : ℝ) * Real.pi := by ring
      conv_lhs => rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul]
      exact Real.abs_sin_le_abs
    exact le_trans (min_le_left _ _) (le_trans hφa hs)
  have hdist_b : ∀ j : ℤ, η ≤ |φ b - (j : ℝ) * Real.pi| := by
    intro j
    have hs : |Real.sin (φ b)| ≤ |φ b - (j : ℝ) * Real.pi| := by
      have heq : φ b = (φ b - (j : ℝ) * Real.pi) + (j : ℝ) * Real.pi := by ring
      conv_lhs => rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul]
      exact Real.abs_sin_le_abs
    exact le_trans (min_le_left _ _) (le_trans hφb hs)
  have hsin_η : (2 / Real.pi) * η ≤ Real.sin η :=
    Real.mul_le_sin hη_pos.le (by linarith [Real.pi_pos])
  have hbracket : ∀ j : ℤ, φ a < (j : ℝ) * Real.pi → (j : ℝ) * Real.pi < φ b →
      ∃ u v : ℝ, u ∈ Icc a b ∧ v ∈ Icc a b ∧ u < v ∧
        φ u = (j : ℝ) * Real.pi - η ∧ φ v = (j : ℝ) * Real.pi + η ∧
        ∃ x₀ ∈ Ioo u v, g x₀ = 0 ∧
          ∀ x ∈ Icc u v, g x = 0 → x = x₀ := by
    intro j hja hjb
    have ha_le : φ a + η ≤ (j : ℝ) * Real.pi := by
      have hd := hdist_a j
      rw [abs_of_neg (sub_neg.mpr hja)] at hd
      linarith
    have hb_ge : (j : ℝ) * Real.pi + η ≤ φ b := by
      have hd := hdist_b j
      rw [abs_of_pos (sub_pos.mpr hjb)] at hd
      linarith
    have hu_mem : (j : ℝ) * Real.pi - η ∈ Icc (φ a) (φ b) := ⟨by linarith, by linarith⟩
    have hv_mem : (j : ℝ) * Real.pi + η ∈ Icc (φ a) (φ b) := ⟨by linarith, by linarith⟩
    obtain ⟨u, hu_ab, hφu⟩ := intermediate_value_Icc hab.le hφ_cont hu_mem
    obtain ⟨v, hv_ab, hφv⟩ := intermediate_value_Icc hab.le hφ_cont hv_mem
    have huv : u < v := by
      by_contra hle
      have hge := not_lt.mp hle
      have := hφ_mono.monotoneOn hv_ab hu_ab hge
      linarith
    have hcos_ge : ∀ x ∈ Icc u v, 1 / 2 ≤ Real.cos (φ x - (j : ℝ) * Real.pi) := by
      intro x hx
      have hφx1 : (j : ℝ) * Real.pi - η ≤ φ x := by
        rw [← hφu]; exact hφ_mono.monotoneOn hu_ab
          (Icc_subset_Icc hu_ab.1 hv_ab.2 hx) hx.1
      have hφx2 : φ x ≤ (j : ℝ) * Real.pi + η := by
        rw [← hφv]; exact hφ_mono.monotoneOn
          (Icc_subset_Icc hu_ab.1 hv_ab.2 hx) hv_ab hx.2
      have habs : |φ x - (j : ℝ) * Real.pi| ≤ Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      calc 1 / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos |φ x - (j : ℝ) * Real.pi| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
              (by linarith [Real.pi_pos]) habs
        _ = Real.cos (φ x - (j : ℝ) * Real.pi) := Real.cos_abs _
    have hg'_ne : ∀ x ∈ Ioo u v, g' x ≠ 0 := by
      intro x hx
      have hx_ab : x ∈ Ioo a b := ⟨lt_of_le_of_lt hu_ab.1 hx.1, lt_of_lt_of_le hx.2 hv_ab.2⟩
      have hφ'p := hφ'_pos x hx_ab
      have hc := hcos_ge x ⟨hx.1.le, hx.2.le⟩
      have hcos_eq : |Real.cos (φ x)| = Real.cos (φ x - (j : ℝ) * Real.pi) := by
        have heq : φ x = (φ x - (j : ℝ) * Real.pi) + (j : ℝ) * Real.pi := by ring
        conv_lhs => rw [heq, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
          one_zpow, one_mul, abs_of_pos (by linarith)]
      have hmain : φ' x * R / 2 ≤ |φ' x * R * Real.cos (φ x)| := by
        rw [abs_mul, abs_mul, abs_of_pos hφ'p, abs_of_pos hR, hcos_eq]
        nlinarith [mul_pos hφ'p hR]
      have hdiff := hg'_approx x hx_ab
      intro h0
      rw [h0, zero_sub, abs_neg] at hdiff
      linarith
    have hgu_sin : Real.sin (φ u) = -(-1 : ℝ) ^ j * Real.sin η := by
      rw [hφu, show (j : ℝ) * Real.pi - η = (-η) + (j : ℝ) * Real.pi by ring,
        Real.sin_add_int_mul_pi, Real.sin_neg]
      ring
    have hgv_sin : Real.sin (φ v) = (-1 : ℝ) ^ j * Real.sin η := by
      rw [hφv, add_comm ((j : ℝ) * Real.pi) η, Real.sin_add_int_mul_pi]
    have hgu_b : |g u - R * Real.sin (φ u)| ≤ δ := hg_approx u hu_ab
    have hgv_b : |g v - R * Real.sin (φ v)| ≤ δ := hg_approx v hv_ab
    have hRsin : δ < R * Real.sin η :=
      lt_of_lt_of_le hδ (mul_le_mul_of_nonneg_left hsin_η hR.le)
    have hex_zero : ∃ x₀ ∈ Ioo u v, g x₀ = 0 := by
      rcases Int.even_or_odd j with he | ho
      · have h1 : (-1 : ℝ) ^ j = 1 := he.neg_one_zpow
        rw [hgu_sin, h1] at hgu_b
        rw [hgv_sin, h1] at hgv_b
        have hgu_neg : g u < 0 := by linarith [(abs_le.mp hgu_b).2]
        have hgv_pos : 0 < g v := by linarith [(abs_le.mp hgv_b).1]
        have h0mem : (0 : ℝ) ∈ Icc (g u) (g v) := ⟨hgu_neg.le, hgv_pos.le⟩
        obtain ⟨x₀, hx₀, hg0⟩ := intermediate_value_Icc huv.le
          (hg_cont.mono (Icc_subset_Icc hu_ab.1 hv_ab.2)) h0mem
        refine ⟨x₀, ⟨?_, ?_⟩, hg0⟩
        · rcases eq_or_lt_of_le hx₀.1 with rfl | hlt
          · linarith
          · exact hlt
        · rcases eq_or_lt_of_le hx₀.2 with rfl | hlt
          · linarith
          · exact hlt
      · have h1 : (-1 : ℝ) ^ j = -1 := ho.neg_one_zpow
        rw [hgu_sin, h1] at hgu_b
        rw [hgv_sin, h1] at hgv_b
        have hgu_pos : 0 < g u := by linarith [(abs_le.mp hgu_b).1]
        have hgv_neg : g v < 0 := by linarith [(abs_le.mp hgv_b).2]
        have h0mem : (0 : ℝ) ∈ Icc (g v) (g u) := ⟨hgv_neg.le, hgu_pos.le⟩
        obtain ⟨x₀, hx₀, hg0⟩ := intermediate_value_Icc' huv.le
          (hg_cont.mono (Icc_subset_Icc hu_ab.1 hv_ab.2)) h0mem
        refine ⟨x₀, ⟨?_, ?_⟩, hg0⟩
        · rcases eq_or_lt_of_le hx₀.1 with rfl | hlt
          · linarith
          · exact hlt
        · rcases eq_or_lt_of_le hx₀.2 with rfl | hlt
          · linarith
          · exact hlt
    obtain ⟨x₀, hx₀, hg0⟩ := hex_zero
    have hinj := injOn_of_hasDerivAt_ne_zero (hg_cont.mono (Icc_subset_Icc hu_ab.1 hv_ab.2))
      (fun x hx ↦ ⟨hg_deriv x ⟨lt_of_le_of_lt hu_ab.1 hx.1, lt_of_lt_of_le hx.2 hv_ab.2⟩,
        hg'_ne x hx⟩)
    refine ⟨u, v, hu_ab, hv_ab, huv, hφu, hφv, x₀, hx₀, hg0, fun x hx hgx ↦ ?_⟩
    exact hinj hx ⟨hx₀.1.le, hx₀.2.le⟩ (hgx.trans hg0.symm)
  choose u_fn v_fn hu_ab hv_ab huv hφu hφv z_fn hz_ioo hgz hz_uniq using hbracket
  let z : ℤ → ℝ := fun j ↦
    if h : φ a < (j : ℝ) * Real.pi ∧ (j : ℝ) * Real.pi < φ b then z_fn j h.1 h.2 else a
  refine ⟨z, ?_, ?_, ?_⟩
  · intro j hja hjb
    have hz_eq : z j = z_fn j hja hjb := dite_eq_left_of_eq_true (eq_true ⟨hja, hjb⟩)
    rw [hz_eq]
    have hzioo := hz_ioo j hja hjb
    have huab := hu_ab j hja hjb
    have hvab := hv_ab j hja hjb
    have hzab : z_fn j hja hjb ∈ Icc a b := ⟨le_trans huab.1 hzioo.1.le, le_trans hzioo.2.le hvab.2⟩
    have hφ1 : (j : ℝ) * Real.pi - η ≤ φ (z_fn j hja hjb) := by
      rw [← hφu j hja hjb]; exact hφ_mono.monotoneOn huab hzab hzioo.1.le
    have hφ2 : φ (z_fn j hja hjb) ≤ (j : ℝ) * Real.pi + η := by
      rw [← hφv j hja hjb]; exact hφ_mono.monotoneOn hzab hvab hzioo.2.le
    refine ⟨⟨lt_of_le_of_lt huab.1 hzioo.1, lt_of_lt_of_le hzioo.2 hvab.2⟩,
      hgz j hja hjb, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · intro j₁ j₂ hja₁ hlt hjb₂
    have hj_step : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have hjb₁ : (j₁ : ℝ) * Real.pi < φ b := by nlinarith [Real.pi_pos]
    have hja₂ : φ a < (j₂ : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    have hz1 : z j₁ = z_fn j₁ hja₁ hjb₁ := dite_eq_left_of_eq_true (eq_true ⟨hja₁, hjb₁⟩)
    have hz2 : z j₂ = z_fn j₂ hja₂ hjb₂ := dite_eq_left_of_eq_true (eq_true ⟨hja₂, hjb₂⟩)
    rw [hz1, hz2]
    have hv1_lt_u2 : v_fn j₁ hja₁ hjb₁ < u_fn j₂ hja₂ hjb₂ := by
      by_contra hle
      have hge := not_lt.mp hle
      have hv1_ab := hv_ab j₁ hja₁ hjb₁
      have hu2_ab := hu_ab j₂ hja₂ hjb₂
      have hφ_le := hφ_mono.monotoneOn hu2_ab hv1_ab hge
      rw [hφu j₂ hja₂ hjb₂, hφv j₁ hja₁ hjb₁] at hφ_le
      nlinarith [Real.pi_pos]
    exact lt_trans (hz_ioo j₁ hja₁ hjb₁).2 (lt_trans hv1_lt_u2 (hz_ioo j₂ hja₂ hjb₂).1)
  · intro x hx hgx
    by_contra hnone
    push Not at hnone
    have hdist_x : ∀ j : ℤ, η ≤ |φ x - (j : ℝ) * Real.pi| := by
      intro j
      by_contra hlt_η
      have hlt' := not_le.mp hlt_η
      have hja : φ a < (j : ℝ) * Real.pi := by
        have hd := hdist_a j
        rcases le_total (φ a) ((j : ℝ) * Real.pi) with h1 | h1
        · rcases eq_or_lt_of_le h1 with heq | hlt
          · rw [heq, sub_self, abs_zero] at hd; linarith
          · exact hlt
        · have hx_ge : φ a ≤ φ x := hφ_mono.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1
          rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd
          rw [abs_of_nonneg (by linarith)] at hlt'
          linarith
      have hjb : (j : ℝ) * Real.pi < φ b := by
        have hd := hdist_b j
        rcases le_total ((j : ℝ) * Real.pi) (φ b) with h1 | h1
        · rcases eq_or_lt_of_le h1 with heq | hlt
          · rw [heq, sub_self, abs_zero] at hd; linarith
          · exact hlt
        · have hx_le : φ x ≤ φ b := hφ_mono.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2
          rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd
          rw [abs_of_nonpos (by linarith)] at hlt'
          linarith
      have huab := hu_ab j hja hjb
      have hvab := hv_ab j hja hjb
      have hux : u_fn j hja hjb ≤ x := by
        by_contra hgt
        have hlt_u := not_le.mp hgt
        have := hφ_mono hx huab hlt_u
        rw [hφu j hja hjb] at this
        have := (abs_lt.mp hlt').1
        linarith
      have hxv : x ≤ v_fn j hja hjb := by
        by_contra hgt
        have hlt_v := not_le.mp hgt
        have := hφ_mono hvab hx hlt_v
        rw [hφv j hja hjb] at this
        have := (abs_lt.mp hlt').2
        linarith
      have hzx := hz_uniq j hja hjb x ⟨hux, hxv⟩ hgx
      have hz_eq : z j = z_fn j hja hjb := dite_eq_left_of_eq_true (eq_true ⟨hja, hjb⟩)
      exact hnone j hja hjb (hz_eq.trans hzx.symm)
    have hsin_x := abs_sin_ge_of_dist_int_pi hη_pos.le (by linarith [Real.pi_pos]) hdist_x
    have hgx_b := hg_approx x hx
    rw [hgx, zero_sub, abs_neg, abs_mul, abs_of_pos hR] at hgx_b
    have hmul : R * ((2 / Real.pi) * η) ≤ R * |Real.sin (φ x)| :=
      mul_le_mul_of_nonneg_left hsin_x hR.le
    linarith

lemma right_polar_identity (L : DiscontinuousDiracProblem) (n : ℕ) :
    let T₁ := nodalT1Star L n
    let C₁ := nodalC1Star L n
    let R := Real.sqrt (T₁ ^ 2 + C₁ ^ 2)
    let δ_half := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
    sigmaPlus L.σ - |sigmaMinus L.σ| ≤ R ∧ 0 < R ∧
    (∀ φ : ℝ, R * Real.sin ((φ - L.θ + Real.pi / 2) + δ_half) =
      Real.sin φ * T₁ - Real.cos φ * C₁) ∧
    (∀ φ : ℝ, -R * Real.cos ((φ - L.θ + Real.pi / 2) + δ_half) =
      -Real.cos φ * T₁ - Real.sin φ * C₁) := by
  intro T₁ C₁ R δ_half
  set Φ₀ : ℝ := 2 * rho L.V (Real.pi / 2) + L.θ + L.β
  set A : ℝ := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
  have hA_eq : A + L.θ = Φ₀ + δ_half := by dsimp only [A, Φ₀, δ_half]; ring
  let w_re : ℝ := sigmaPlus L.σ + sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (A + L.θ)
  let w_im : ℝ := sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin (A + L.θ)
  have hw_re_pos : sigmaPlus L.σ - |sigmaMinus L.σ| ≤ w_re := by
    dsimp only [w_re]
    have h1 : |sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos (A + L.θ)| ≤ |sigmaMinus L.σ| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      calc |sigmaMinus L.σ| * |Real.cos (A + L.θ)| ≤ |sigmaMinus L.σ| * 1 := by
            gcongr; exact Real.abs_cos_le_one _
        _ = |sigmaMinus L.σ| := mul_one _
    linarith [(abs_le.mp h1).1]
  have hw_re_gt : 0 < w_re :=
    lt_of_lt_of_le (sub_pos.mpr (abs_sigmaMinus_lt_sigmaPlus L.hσ)) hw_re_pos
  have h1_sq : (-1 : ℝ) ^ (n * 2) = 1 := by
    rw [mul_comm, pow_mul]; norm_num
  have hsq_eq : T₁ ^ 2 + C₁ ^ 2 = w_re ^ 2 + w_im ^ 2 := by
    dsimp only [T₁, C₁, w_re, w_im]
    rw [nodalT1Star_def, nodalC1Star_def]
    rw [Real.cos_add A L.θ, Real.sin_add A L.θ]
    have hsc1 := Real.sin_sq_add_cos_sq L.θ
    have hsc2 := Real.sin_sq_add_cos_sq A
    change (sigmaPlus L.σ * Real.sin L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A) ^ 2 +
        (-sigmaPlus L.σ * Real.cos L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A) ^ 2 =
      (sigmaPlus L.σ + sigmaMinus L.σ * (-1 : ℝ) ^ n *
        (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ)) ^ 2 +
      (sigmaMinus L.σ * (-1 : ℝ) ^ n *
        (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ)) ^ 2
    have hpow2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; exact h1_sq
    have hsc3 : (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) ^ 2 +
        (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ) ^ 2 = 1 := by
      rw [← Real.cos_add A L.θ, ← Real.sin_add A L.θ, add_comm]
      exact Real.sin_sq_add_cos_sq (A + L.θ)
    have hrhs : (sigmaPlus L.σ + sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ)) ^ 2 +
        (sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ)) ^ 2 =
        sigmaPlus L.σ ^ 2 +
        sigmaMinus L.σ ^ 2 *
          ((Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) ^ 2 +
           (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ) ^ 2) +
        2 * sigmaPlus L.σ * sigmaMinus L.σ * (-1 : ℝ) ^ n *
          (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) := by
      calc _ = sigmaPlus L.σ ^ 2 +
            sigmaMinus L.σ ^ 2 * ((-1 : ℝ) ^ n) ^ 2 *
              ((Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) ^ 2 +
               (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ) ^ 2) +
            2 * sigmaPlus L.σ * sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) := by ring
        _ = _ := by rw [hpow2, mul_one]
    rw [hrhs, hsc3, mul_one]
    calc (sigmaPlus L.σ * Real.sin L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin A) ^ 2 +
          (-sigmaPlus L.σ * Real.cos L.θ - sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.cos A) ^ 2
        = sigmaPlus L.σ ^ 2 * (Real.sin L.θ ^ 2 + Real.cos L.θ ^ 2) +
            sigmaMinus L.σ ^ 2 * ((-1 : ℝ) ^ n) ^ 2 * (Real.sin A ^ 2 + Real.cos A ^ 2) +
            2 * sigmaPlus L.σ * sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) := by ring
      _ = sigmaPlus L.σ ^ 2 * 1 + sigmaMinus L.σ ^ 2 * 1 * 1 +
            2 * sigmaPlus L.σ * sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ) := by
          rw [hsc1, hsc2, hpow2]
      _ = _ := by ring
  have hR_eq : R = Real.sqrt (w_re ^ 2 + w_im ^ 2) := by dsimp only [R]; rw [hsq_eq]
  have hR_low : sigmaPlus L.σ - |sigmaMinus L.σ| ≤ R := by
    calc sigmaPlus L.σ - |sigmaMinus L.σ| ≤ w_re := hw_re_pos
      _ = Real.sqrt (w_re ^ 2) := (Real.sqrt_sq hw_re_gt.le).symm
      _ ≤ Real.sqrt (w_re ^ 2 + w_im ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg w_im])
      _ = R := hR_eq.symm
  have hR_pos : 0 < R :=
    lt_of_lt_of_le (sub_pos.mpr (abs_sigmaMinus_lt_sigmaPlus L.hσ)) hR_low
  let θ_w : ℝ := Real.arctan (w_im / w_re)
  have hcos_θw : R * Real.cos θ_w = w_re := by
    rw [hR_eq, Real.cos_arctan]
    have h1 : 1 + (w_im / w_re) ^ 2 = (w_re ^ 2 + w_im ^ 2) / w_re ^ 2 := by
      field_simp [hw_re_gt.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hw_re_gt.le]
    field_simp [hw_re_gt.ne', (Real.sqrt_pos.mpr (by positivity : 0 < w_re ^ 2 + w_im ^ 2)).ne']
  have hsin_θw : R * Real.sin θ_w = w_im := by
    rw [hR_eq, Real.sin_arctan]
    have h1 : 1 + (w_im / w_re) ^ 2 = (w_re ^ 2 + w_im ^ 2) / w_re ^ 2 := by
      field_simp [hw_re_gt.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hw_re_gt.le]
    field_simp [hw_re_gt.ne', (Real.sqrt_pos.mpr (by positivity : 0 < w_re ^ 2 + w_im ^ 2)).ne']
  have hθw_eq : θ_w = δ_half := by
    have hlt1 : |θ_w| < Real.pi / 2 :=
      abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hγ := abs_gammaParam_lt_one L
    have hlt2 : |δ_half| < Real.pi / 2 := by
      dsimp only [δ_half]
      rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hγ).1,
        Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hγ).2⟩
    have hsin_zero : R * Real.sin (θ_w - δ_half) = 0 := by
      have hid : R * Real.sin (θ_w - δ_half) =
          (R * Real.sin θ_w) * Real.cos δ_half - (R * Real.cos θ_w) * Real.sin δ_half := by
        rw [Real.sin_sub]; ring
      rw [hid, hsin_θw, hcos_θw]
      have hsin_δ : Real.sin δ_half = -(-1 : ℝ) ^ n * gammaParam L := by
        dsimp only [δ_half]
        have hsin_a := Real.sin_arcsin (neg_le_of_abs_le hγ.le) (le_of_abs_le hγ.le)
        rcases Nat.even_or_odd n with he | ho
        · rw [he.neg_one_pow, neg_one_mul, Real.sin_neg, hsin_a]; ring
        · rw [ho.neg_one_pow, neg_neg, one_mul, hsin_a]; ring
      have hcos_δ : Real.cos δ_half = Real.cos (Real.arcsin (gammaParam L)) := by
        dsimp only [δ_half]
        rcases Nat.even_or_odd n with he | ho
        · rw [he.neg_one_pow, neg_one_mul, Real.cos_neg]
        · rw [ho.neg_one_pow, neg_neg, one_mul]
      dsimp only [w_re, w_im]
      rw [hA_eq, Real.sin_add Φ₀ δ_half, Real.cos_add Φ₀ δ_half, hsin_δ, hcos_δ]
      have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (gammaParam L))
      have hsin_a := Real.sin_arcsin (neg_le_of_abs_le hγ.le) (le_of_abs_le hγ.le)
      rw [hsin_a] at hsc
      have hsq1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsp := sigmaPlus_ne_zero L.hσ
      have hg_eq : sigmaPlus L.σ * gammaParam L = -sigmaMinus L.σ * Real.sin Φ₀ := by
        rw [gammaParam_def]; dsimp only [Φ₀]; field_simp [hsp]
      calc sigmaMinus L.σ * (-1 : ℝ) ^ n *
            (Real.sin Φ₀ * Real.cos (Real.arcsin (gammaParam L)) +
              Real.cos Φ₀ * (-(-1 : ℝ) ^ n * gammaParam L)) *
            Real.cos (Real.arcsin (gammaParam L)) -
          (sigmaPlus L.σ + sigmaMinus L.σ * (-1 : ℝ) ^ n *
            (Real.cos Φ₀ * Real.cos (Real.arcsin (gammaParam L)) -
              Real.sin Φ₀ * (-(-1 : ℝ) ^ n * gammaParam L))) *
            (-(-1 : ℝ) ^ n * gammaParam L)
          = sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin Φ₀ *
              (gammaParam L ^ 2 * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) +
                Real.cos (Real.arcsin (gammaParam L)) ^ 2) +
            (-1 : ℝ) ^ n * (sigmaPlus L.σ * gammaParam L) -
            (sigmaMinus L.σ * gammaParam L * Real.cos Φ₀ * Real.cos (Real.arcsin (gammaParam L)) -
              sigmaMinus L.σ * gammaParam L * Real.cos Φ₀ * Real.cos (Real.arcsin (gammaParam L))) *
              ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by ring
        _ = sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin Φ₀ *
              (gammaParam L ^ 2 + Real.cos (Real.arcsin (gammaParam L)) ^ 2) +
              (-1 : ℝ) ^ n * (-sigmaMinus L.σ * Real.sin Φ₀) := by rw [hsq1, mul_one, hg_eq]; ring
        _ = sigmaMinus L.σ * (-1 : ℝ) ^ n * Real.sin Φ₀ * 1 +
              (-1 : ℝ) ^ n * (-sigmaMinus L.σ * Real.sin Φ₀) := by rw [hsc]
        _ = 0 := by ring
    have hsin0 : Real.sin (θ_w - δ_half) = 0 := (mul_eq_zero.mp hsin_zero).resolve_left hR_pos.ne'
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have habs_k : |(k : ℝ) * Real.pi| < Real.pi := by
      rw [hk]
      calc |θ_w - δ_half| ≤ |θ_w| + |δ_half| := abs_sub _ _
        _ < Real.pi / 2 + Real.pi / 2 := add_lt_add hlt1 hlt2
        _ = Real.pi := by ring
    rw [abs_mul, abs_of_pos Real.pi_pos] at habs_k
    have hk_abs1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have : -1 < k ∧ k < 1 := abs_lt.mp (by exact_mod_cast hk_abs1)
      omega
    subst hk0
    simp at hk
    linarith
  have hcos_δ : R * Real.cos δ_half = w_re := by rwa [← hθw_eq]
  have hsin_δ : R * Real.sin δ_half = w_im := by rwa [← hθw_eq]
  refine ⟨hR_low, hR_pos, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hid : R * Real.sin ((φ - L.θ + Real.pi / 2) + δ_half) =
        Real.sin (φ - L.θ + Real.pi / 2) * (R * Real.cos δ_half) +
        Real.cos (φ - L.θ + Real.pi / 2) * (R * Real.sin δ_half) := by
      rw [Real.sin_add]; ring
    rw [hid, hcos_δ, hsin_δ]
    dsimp only [w_re, w_im, T₁, C₁]
    rw [nodalT1Star_def, nodalC1Star_def]
    have h1 : φ - L.θ + Real.pi / 2 = (φ - L.θ) + Real.pi / 2 := by ring
    rw [h1, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      Real.cos_sub φ L.θ, Real.sin_sub φ L.θ, Real.cos_add A L.θ, Real.sin_add A L.θ]
    have hsc := Real.sin_sq_add_cos_sq L.θ
    calc (Real.cos φ * Real.cos L.θ + Real.sin φ * Real.sin L.θ) *
            (sigmaPlus L.σ + sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ)) +
          -(Real.sin φ * Real.cos L.θ - Real.cos φ * Real.sin L.θ) *
            (sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ))
        = sigmaPlus L.σ * (Real.sin φ * Real.sin L.θ + Real.cos φ * Real.cos L.θ) +
          sigmaMinus L.σ * (-1 : ℝ) ^ n *
            ((Real.cos φ * Real.cos A - Real.sin φ * Real.sin A) *
              (Real.sin L.θ ^ 2 + Real.cos L.θ ^ 2)) := by ring
      _ = sigmaPlus L.σ * (Real.sin φ * Real.sin L.θ + Real.cos φ * Real.cos L.θ) +
          sigmaMinus L.σ * (-1 : ℝ) ^ n *
            ((Real.cos φ * Real.cos A - Real.sin φ * Real.sin A) * 1) := by rw [hsc]
      _ = _ := by ring
  · have hid : -R * Real.cos ((φ - L.θ + Real.pi / 2) + δ_half) =
        -Real.cos (φ - L.θ + Real.pi / 2) * (R * Real.cos δ_half) +
        Real.sin (φ - L.θ + Real.pi / 2) * (R * Real.sin δ_half) := by
      rw [Real.cos_add]; ring
    rw [hid, hcos_δ, hsin_δ]
    dsimp only [w_re, w_im, T₁, C₁]
    rw [nodalT1Star_def, nodalC1Star_def]
    have h1 : φ - L.θ + Real.pi / 2 = (φ - L.θ) + Real.pi / 2 := by ring
    rw [h1, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      Real.cos_sub φ L.θ, Real.sin_sub φ L.θ, Real.cos_add A L.θ, Real.sin_add A L.θ]
    have hsc := Real.sin_sq_add_cos_sq L.θ
    calc -(-(Real.sin φ * Real.cos L.θ - Real.cos φ * Real.sin L.θ)) *
            (sigmaPlus L.σ + sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.cos A * Real.cos L.θ - Real.sin A * Real.sin L.θ)) +
          (Real.cos φ * Real.cos L.θ + Real.sin φ * Real.sin L.θ) *
            (sigmaMinus L.σ * (-1 : ℝ) ^ n *
              (Real.sin A * Real.cos L.θ + Real.cos A * Real.sin L.θ))
        = sigmaPlus L.σ * (Real.sin φ * Real.cos L.θ - Real.cos φ * Real.sin L.θ) +
          sigmaMinus L.σ * (-1 : ℝ) ^ n *
            ((Real.sin φ * Real.cos A + Real.cos φ * Real.sin A) *
              (Real.sin L.θ ^ 2 + Real.cos L.θ ^ 2)) := by ring
      _ = sigmaPlus L.σ * (Real.sin φ * Real.cos L.θ - Real.cos φ * Real.sin L.θ) +
          sigmaMinus L.σ * (-1 : ℝ) ^ n *
            ((Real.sin φ * Real.cos A + Real.cos φ * Real.sin A) * 1) := by rw [hsc]
      _ = _ := by ring

lemma right_branch_shift (L : DiscontinuousDiracProblem) (n : ℕ)
    (hT₁ : nodalT1Star L n ≠ 0) :
    ∃ m : ℤ, ∀ (φ : ℝ) (j : ℤ),
      |(φ - L.θ + Real.pi / 2 + (-(-1 : ℝ) ^ n * Real.arcsin (gammaParam L))) -
        (j : ℝ) * Real.pi| ≤ Real.pi / 4 →
      |(φ - ((j + m : ℤ) : ℝ) * Real.pi) -
        Real.arctan (nodalC1Star L n / nodalT1Star L n)| ≤ Real.pi / 2 := by
  let T₁ := nodalT1Star L n
  let C₁ := nodalC1Star L n
  let R := Real.sqrt (T₁ ^ 2 + C₁ ^ 2)
  let δ_half := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  obtain ⟨_, hR_pos, hsin_id, hcos_id⟩ := right_polar_identity L n
  let s : ℝ := if 0 < T₁ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_T₁ : s * T₁ = |T₁| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
  have hT₁_ne : T₁ ≠ 0 := hT₁
  have hsqrt : Real.sqrt (1 + (C₁ / T₁) ^ 2) = R / |T₁| := by
    have h1 : 1 + (C₁ / T₁) ^ 2 = (T₁ ^ 2 + C₁ ^ 2) / T₁ ^ 2 := by field_simp [hT₁_ne]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  have hsin_α : Real.sin (Real.arctan (C₁ / T₁)) = s * C₁ / R := by
    rw [Real.sin_arctan, hsqrt]
    have h1 : C₁ / T₁ / (R / |T₁|) = C₁ * (|T₁| / T₁) / R := by
      field_simp [hT₁_ne, hR_pos.ne']
    have h2 : |T₁| / T₁ = s := by
      rw [← hs_T₁]; field_simp [hT₁_ne]
    rw [h1, h2]; ring
  have hcos_α : Real.cos (Real.arctan (C₁ / T₁)) = s * T₁ / R := by
    rw [Real.cos_arctan, hsqrt]
    rw [← hs_T₁]; field_simp [hT₁_ne, hR_pos.ne']
  let d : ℝ := (-L.θ + Real.pi / 2 + δ_half) + Real.arctan (C₁ / T₁)
  have hsin_d0 : Real.sin d = 0 := by
    have h0 := hsin_id (Real.arctan (C₁ / T₁))
    have harg : (Real.arctan (C₁ / T₁) - L.θ + Real.pi / 2) + δ_half = d := by
      dsimp only [d]; ring
    rw [harg, hsin_α, hcos_α] at h0
    have hrhs : (s * C₁ / R) * T₁ - (s * T₁ / R) * C₁ = 0 := by ring
    rw [hrhs] at h0
    exact (mul_eq_zero.mp h0).resolve_left hR_pos.ne'
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_d0
  refine ⟨-m, fun φ j hloc ↦ ?_⟩
  have hθ_b : |L.θ - Real.pi / 2| ≤ Real.pi / 2 := by
    rw [abs_le]; constructor <;> linarith [L.hθ.1, L.hθ.2]
  have hγ := abs_gammaParam_lt_one L
  have hδ_b : |δ_half| < Real.pi / 2 := by
    dsimp only [δ_half]
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hγ).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hγ).2⟩
  have hα_b : |Real.arctan (C₁ / T₁)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hd_b : |d| < 3 * Real.pi / 2 := by
    dsimp only [d]
    have h1 : |-(L.θ - Real.pi / 2) + δ_half| ≤ |L.θ - Real.pi / 2| + |δ_half| := by
      calc |-(L.θ - Real.pi / 2) + δ_half|
          ≤ |-(L.θ - Real.pi / 2)| + |δ_half| := abs_add_le _ _
        _ = |L.θ - Real.pi / 2| + |δ_half| := by rw [abs_neg]
    calc |(-L.θ + Real.pi / 2 + δ_half) + Real.arctan (C₁ / T₁)|
        ≤ |-(L.θ - Real.pi / 2) + δ_half| + |Real.arctan (C₁ / T₁)| := by
          have : -L.θ + Real.pi / 2 + δ_half = -(L.θ - Real.pi / 2) + δ_half := by ring
          rw [this]; exact abs_add_le _ _
      _ ≤ (|L.θ - Real.pi / 2| + |δ_half|) + |Real.arctan (C₁ / T₁)| := by linarith
      _ < (Real.pi / 2 + Real.pi / 2) + Real.pi / 2 :=
          add_lt_add (add_lt_add_of_le_of_lt hθ_b hδ_b) hα_b
      _ = 3 * Real.pi / 2 := by ring
  have heq_v : (φ - ((j + -m : ℤ) : ℝ) * Real.pi) - Real.arctan (C₁ / T₁) =
      (φ - L.θ + Real.pi / 2 + δ_half) - (j : ℝ) * Real.pi := by
    push_cast
    have hm' : (m : ℝ) * Real.pi = d := hm
    dsimp only [d] at hm'
    linarith
  rw [heq_v]
  linarith [Real.pi_pos]

end

end Papers.arxiv_2503_01403
