module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Tombinski, "Characterisation of
   geodesic-preserving functions", arXiv:2509.17814, https://arxiv.org/abs/2509.17814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17814.Defs

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Geodesic-Preserving Holomorphic Mappings for Interior Basepoints in the Unit Ball

Characterisation of holomorphic maps of the open Euclidean unit ball $\mathbb{B}^n$ preserving
families of Kobayashi geodesic lines passing through an interior point $a \in \mathbb{B}^n$.

## Main declarations

* `Papers.arxiv_2509_17814.IsHomogeneousPolynomialMap`: entire complex-differentiable maps
  $P : E \to E$ satisfying $P(c z) = c^m P(z)$ for all $c \in \mathbb{C}$ and $z \in E$.
* `Papers.arxiv_2509_17814.homogeneous_of_mapsTo_realLine`: holomorphic self-maps of
  $\mathbb{B}^n$ sending every real diameter into a real line are homogeneous polynomial maps.
* `Papers.arxiv_2509_17814.mem_gp_ball_zero_iff` and
  `Papers.arxiv_2509_17814.eqOn_homogeneous_of_gp_ball_zero`: characterisation of
  $GP(\mathfrak{G}^{\mathbb{B}^n}_0)$ as homogeneous polynomial maps sending $\mathbb{B}^n$ into
  $\mathbb{B}^n$.
* `Papers.arxiv_2509_17814.ballMobius_zero_arg`, `Papers.arxiv_2509_17814.ballMobius_self`,
  `Papers.arxiv_2509_17814.mapsTo_ball_ballMobius`,
  `Papers.arxiv_2509_17814.differentiableOn_ballMobius`,
  `Papers.arxiv_2509_17814.ballMobius_involutive`, and
  `Papers.arxiv_2509_17814.ballGeodesicsThroughInterior_eq_imageFamily`: biholomorphic and
  involutive properties of Rudin's unit ball automorphisms $\varphi_a$.
* `Papers.arxiv_2509_17814.aut_gp_ball_zero_is_unitary`: biholomorphic automorphisms in
  $GP(\mathfrak{G}^{\mathbb{B}^n}_0)$ are unitary linear isometries.
* `Papers.arxiv_2509_17814.mem_gp_ball_interior_iff` and
  `Papers.arxiv_2509_17814.eqOn_mobius_homogeneous_of_gp_ball_interior`: characterisation of
  $GP(\mathfrak{G}^{\mathbb{B}^n}_a, \mathfrak{G}^{\mathbb{B}^n}_b)$ for interior points
  $a, b \in \mathbb{B}^n$.

## Source correspondence

* Section 3 (`main__3_.tex:237-250`): `IsHomogeneousPolynomialMap`,
  `homogeneous_of_mapsTo_realLine` (Lemma 12).
* Section 3 (`\label{2.1}`, `main__3_.tex:253-255`): `mem_gp_ball_zero_iff`,
  `eqOn_homogeneous_of_gp_ball_zero` (Theorem 13).
* Section 3 (`main__3_.tex:256-259`): `ballMobius_zero_arg`, `ballMobius_self`,
  `mapsTo_ball_ballMobius`, `differentiableOn_ballMobius`, `ballMobius_involutive`,
  `aut_gp_ball_zero_is_unitary` (Corollary 14).
* Introduction & Section 3 (`main__3_.tex:66-74, 260-266`):
  `ballGeodesicsThroughInterior_eq_imageFamily`, `mem_gp_ball_interior_iff`,
  `eqOn_mobius_homogeneous_of_gp_ball_interior` (Theorem 15 and Theorem 1).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2509_17814

/-! ### 1. Homogeneous polynomial maps and diameter-preserving holomorphic maps -/

/-- A map `P : E → E` is a *homogeneous polynomial map* of degree `m : ℕ` if it is entire
complex-differentiable and satisfies `P (c • z) = c ^ m • P z` for all `c : ℂ` and `z : E`. -/
def IsHomogeneousPolynomialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (P : E → E) : Prop :=
  Differentiable ℂ P ∧ ∀ (c : ℂ) (z : E), P (c • z) = c ^ m • P z

theorem isHomogeneousPolynomialMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (P : E → E) :
    IsHomogeneousPolynomialMap m P =
      (Differentiable ℂ P ∧ ∀ (c : ℂ) (z : E), P (c • z) = c ^ m • P z) :=
  rfl

@[simp, grind =]
theorem isHomogeneousPolynomialMap_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (P : E → E) :
    IsHomogeneousPolynomialMap m P ↔
      Differentiable ℂ P ∧ ∀ (c : ℂ) (z : E), P (c • z) = c ^ m • P z :=
  Iff.rfl

private lemma iteratedDeriv_real_on_Ioo {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hreal : ∀ t ∈ Ioo (-1 : ℝ) 1, (g t).im = 0) :
    ∀ n : ℕ, ∀ t ∈ Ioo (-1 : ℝ) 1, (iteratedDeriv n g t).im = 0 := by
  intro n
  induction n generalizing g with
  | zero => intro t ht; simpa using hreal t ht
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ']
    refine ih (hd.deriv isOpen_ball) (fun s hs ↦ ?_) t ht
    have hs_mem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
    have hdiff : DifferentiableAt ℂ g (s : ℂ) := hd.differentiableAt (isOpen_ball.mem_nhds hs_mem)
    have hlim : Tendsto (fun r : ℝ ↦ (g ((s + r : ℝ) : ℂ) - g (s : ℂ)) / (r : ℂ))
        (𝓝[≠] 0) (𝓝 (deriv g (s : ℂ))) := by
      have h1 : Tendsto (slope g (s : ℂ)) (𝓝[≠] (s : ℂ)) (𝓝 (deriv g (s : ℂ))) :=
        hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
      have h2 : Tendsto (fun r : ℝ ↦ ((s + r : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝[≠] (s : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Continuous (fun r : ℝ ↦ ((s + r : ℝ) : ℂ)) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          simp only [mem_compl_singleton_iff, Complex.ofReal_add]
          exact add_eq_left.not.mpr (Complex.ofReal_ne_zero.mpr hr)
      exact (h1.comp h2).congr fun r ↦ by
        simp only [Function.comp_apply, slope_def_field, Complex.ofReal_add, add_sub_cancel_left]
    have him_ev : ∀ᶠ r : ℝ in 𝓝[≠] 0,
        ((g ((s + r : ℝ) : ℂ) - g (s : ℂ)) / (r : ℂ)).im = 0 := by
      have hsub : {r : ℝ | s + r ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 (0 : ℝ) :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using Ioo_mem_nhds hs.1 hs.2)
      filter_upwards [nhdsWithin_le_nhds hsub] with r hr
      have hsub_im : (g ((s + r : ℝ) : ℂ) - g (s : ℂ)).im = 0 := by
        rw [Complex.sub_im, hreal (s + r) hr, hreal s hs, sub_self]
      rw [Complex.div_im, hsub_im, Complex.ofReal_im]
      ring
    exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
      (tendsto_const_nhds.congr' (him_ev.mono fun _ hr ↦ hr.symm))

private lemma exists_circle_nonreal_mul {w : ℂ} (hw : w ≠ 0) {d : ℕ} (hd : 0 < d) :
    ∃ u : Circle, (w * (u : ℂ) ^ d).im ≠ 0 := by
  have hex : ∃ v : Circle, (w * (v : ℂ)).im ≠ 0 := by
    by_cases him : (w * 1).im ≠ 0
    · exact ⟨1, him⟩
    · push Not at him
      rw [mul_one] at him
      have hre : w.re ≠ 0 := fun h0 ↦ hw (Complex.ext h0 him)
      exact ⟨Circle.exp (Real.pi / 2), by
        simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_pi_div_two,
          Complex.sin_pi_div_two, Complex.mul_im, hre]⟩
  obtain ⟨v, hv⟩ := hex
  let θ : ℝ := Complex.arg (v : ℂ) / (d : ℝ)
  refine ⟨Circle.exp θ, ?_⟩
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hpow : ((Circle.exp θ : Circle) : ℂ) ^ d = (v : ℂ) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have hmul : (d : ℂ) * ((θ : ℂ) * I) = (Complex.arg (v : ℂ) : ℂ) * I := by
      dsimp [θ]; push_cast; field_simp [hd_c]
    rw [hmul]
    simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (v : ℂ)
  rwa [hpow]

private lemma disc_monomial_of_mapsTo_realLine {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hline : ∀ u : Circle, ∃ v : ℂ,
      h '' discDiameter u ⊆ {w : ℂ | ∃ t : ℝ, w = (t : ℂ) * v}) :
    ∃ (α : ℂ) (k : ℕ), ∀ z ∈ ball (0 : ℂ) 1, h z = α * z ^ k := by
  by_cases hall : ∀ n : ℕ, iteratedDeriv n h 0 = 0
  · refine ⟨0, 0, fun z hz ↦ ?_⟩
    rw [← Complex.taylorSeries_eq_on_ball' hz hd]
    simp [hall]
  · push Not at hall
    classical
    let k : ℕ := Nat.find hall
    have hk : iteratedDeriv k h 0 ≠ 0 := Nat.find_spec hall
    have hk_min : ∀ n < k, iteratedDeriv n h 0 = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hall hn hne
    let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0
    have hck : c k ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hk
    have hcoeff_real : ∀ (u : Circle) (n : ℕ),
        ((c n * (u : ℂ) ^ n) / (c k * (u : ℂ) ^ k)).im = 0 := by
      intro u n
      obtain ⟨v, hv⟩ := hline u
      let q : ℂ → ℂ := fun z ↦ h ((u : ℂ) * z)
      have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) := by
        refine hd.comp ((differentiable_const (u : ℂ)).mul differentiable_id).differentiableOn ?_
        intro z hz; rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
        exact mem_ball_zero_iff.mp hz
      have hq_iter_aux : ∀ m : ℕ, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
          iteratedDeriv m (fun z : ℂ ↦ g ((u : ℂ) * z)) 0 =
            (u : ℂ) ^ m * iteratedDeriv m g 0 := by
        intro m
        induction m with
        | zero => intro g _; simp
        | succ m ih =>
          intro g hg
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hderiv_ev : deriv (fun w : ℂ ↦ g ((u : ℂ) * w)) =ᶠ[𝓝 (0 : ℂ)]
              fun z : ℂ ↦ (u : ℂ) * deriv g ((u : ℂ) * z) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
            have huz : (u : ℂ) * z ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
              exact mem_ball_zero_iff.mp hz
            have hd1 : HasDerivAt g (deriv g ((u : ℂ) * z)) ((u : ℂ) * z) :=
              (hg.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
            have hd2 : HasDerivAt (fun w : ℂ ↦ (u : ℂ) * w) (u : ℂ) z := by
              simpa using (hasDerivAt_id z).const_mul (u : ℂ)
            have hd12 : HasDerivAt (fun w : ℂ ↦ g ((u : ℂ) * w))
                ((u : ℂ) * deriv g ((u : ℂ) * z)) z := by
              simpa [Function.comp_def, mul_comm] using hd1.comp z hd2
            exact hd12.deriv
          have hdg : DifferentiableOn ℂ (fun z : ℂ ↦ deriv g ((u : ℂ) * z)) (ball (0 : ℂ) 1) := by
            refine (hg.deriv isOpen_ball).comp
              ((differentiable_const (u : ℂ)).mul differentiable_id).differentiableOn ?_
            intro z hz; rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
            exact mem_ball_zero_iff.mp hz
          have hdg_cd : ContDiffAt ℂ (m : WithTop ℕ∞) (fun z : ℂ ↦ deriv g ((u : ℂ) * z)) 0 :=
            ((hdg.analyticOnNhd isOpen_ball 0
              (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
          rw [(hderiv_ev.iteratedDeriv m).eq_of_nhds]
          change iteratedDeriv m ((u : ℂ) • fun z : ℂ ↦ deriv g ((u : ℂ) * z)) 0 = _
          rw [iteratedDeriv_const_smul hdg_cd, smul_eq_mul, ih (deriv g) (hg.deriv isOpen_ball),
            pow_succ', mul_assoc]
      have hq_iter : ∀ m : ℕ, iteratedDeriv m q 0 = (u : ℂ) ^ m * iteratedDeriv m h 0 :=
        fun m ↦ hq_iter_aux m h hd
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hq_zero_Ioo : ∀ t ∈ Ioo (-1 : ℝ) 1, q t = 0 := fun t ht ↦ by
          obtain ⟨s, hs⟩ := hv ⟨(u : ℂ) * (t : ℂ), ⟨t, ht, rfl⟩, rfl⟩
          simp [q, hs, hv0]
        have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), q z = 0 := by
          let seq : ℕ → ℂ := fun m ↦ ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)
          have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun m ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
            have hreal' : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
                fun m ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
            simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal'
          refine hseq_tend.frequently (Filter.Frequently.of_forall fun m ↦ hq_zero_Ioo _ ⟨?_, ?_⟩)
          · have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
            linarith
          · rw [div_lt_one (by positivity)]; linarith
        have hq_eq0 : EqOn q 0 (ball (0 : ℂ) 1) :=
          (hq_diff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hfreq
        have hq_k0 : iteratedDeriv k q 0 = 0 := by
          have hev : q =ᶠ[𝓝 (0 : ℂ)] 0 :=
            Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hq_eq0
          rw [(hev.iteratedDeriv k).eq_of_nhds]; simp
        rw [hq_iter k] at hq_k0
        exact hk ((mul_eq_zero.mp hq_k0).resolve_left (pow_ne_zero k (Circle.coe_ne_zero u)))
      let g : ℂ → ℂ := fun z ↦ v⁻¹ * q z
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
        (differentiable_const v⁻¹).differentiableOn.mul hq_diff
      have hg_real : ∀ t ∈ Ioo (-1 : ℝ) 1, (g t).im = 0 := fun t ht ↦ by
        obtain ⟨s, hs⟩ := hv ⟨(u : ℂ) * (t : ℂ), ⟨t, ht, rfl⟩, rfl⟩
        have hqt : q t = (s : ℂ) * v := hs
        simp only [g, hqt, mul_left_comm v⁻¹ (s : ℂ) v, inv_mul_cancel₀ hv_ne, mul_one,
          Complex.ofReal_im]
      have hreal_all : ∀ m : ℕ, (v⁻¹ * (c m * (u : ℂ) ^ m)).im = 0 := by
        intro m
        have hq_cd : ContDiffAt ℂ (m : WithTop ℕ∞) q 0 :=
          ((hq_diff.analyticOnNhd isOpen_ball 0
            (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
        have hg_eq : (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0 = v⁻¹ * (c m * (u : ℂ) ^ m) := by
          have hiter : iteratedDeriv m g 0 = v⁻¹ * iteratedDeriv m q 0 := by
            change iteratedDeriv m (v⁻¹ • q) 0 = v⁻¹ • iteratedDeriv m q 0
            rw [iteratedDeriv_const_smul hq_cd]
          rw [hiter, hq_iter m]; simp only [c]; ring
        rw [← hg_eq]
        have hfac : ((m.factorial : ℂ)⁻¹).im = 0 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
        have hgi := iteratedDeriv_real_on_Ioo hg_diff hg_real m 0 ⟨by norm_num, by norm_num⟩
        rw [Complex.ofReal_zero] at hgi
        simp [Complex.mul_im, hfac, hgi]
      rw [← mul_div_mul_left _ _ (inv_ne_zero hv_ne)]
      have h1 : ((v⁻¹ * (c n * (u : ℂ) ^ n)).re : ℂ) = v⁻¹ * (c n * (u : ℂ) ^ n) :=
        Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hreal_all n))
      have h2 : ((v⁻¹ * (c k * (u : ℂ) ^ k)).re : ℂ) = v⁻¹ * (c k * (u : ℂ) ^ k) :=
        Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hreal_all k))
      rw [← h1, ← h2, ← Complex.ofReal_div, Complex.ofReal_im]
    have hcoeff_zero : ∀ n : ℕ, n ≠ k → iteratedDeriv n h 0 = 0 := by
      intro n hnk
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · exact hk_min n hlt
      · by_contra hne
        have hcn : c n ≠ 0 :=
          mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hne
        obtain ⟨u, hu⟩ := exists_circle_nonreal_mul (div_ne_zero hcn hck) (Nat.sub_pos_of_lt hgt)
        have hpow_sub : (c n * (u : ℂ) ^ n) / (c k * (u : ℂ) ^ k) =
            (c n / c k) * (u : ℂ) ^ (n - k) := by
          have huk : (u : ℂ) ^ k ≠ 0 := pow_ne_zero k (Circle.coe_ne_zero u)
          have hn_eq : (u : ℂ) ^ n = (u : ℂ) ^ (n - k) * (u : ℂ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hgt.le]
          rw [hn_eq]
          field_simp [hck, huk]
        have hreal := hcoeff_real u n
        rw [hpow_sub] at hreal
        exact hu hreal
    refine ⟨c k, k, fun z hz ↦ ?_⟩
    rw [← Complex.taylorSeries_eq_on_ball' hz hd,
      tsum_eq_single k (fun n hnk ↦ by simp [hcoeff_zero n hnk])]
    simp [c, mul_assoc]

private lemma iteratedDeriv_monomial_at_zero (α : ℂ) (m j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ α * z ^ m) 0 = if m = j then α * (j.factorial : ℂ) else 0 := by
  induction j generalizing m α with
  | zero =>
    rw [iteratedDeriv_zero]
    cases m <;> simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun z : ℂ ↦ α * z ^ m) =
        fun z : ℂ ↦ (α * (m : ℂ)) * z ^ (m - 1) := by
      ext z
      cases m with
      | zero => simp
      | succ m =>
        have hd : HasDerivAt (fun w : ℂ ↦ α * w ^ (m + 1))
            (α * (((m + 1 : ℕ) : ℂ) * z ^ m)) z :=
          (hasDerivAt_pow (m + 1) z).const_mul α
        rw [hd.deriv]
        simp only [Nat.add_sub_cancel]
        ring
    rw [hderiv, ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff, Nat.factorial_succ, Nat.cast_mul]
      split_ifs with h
      · subst h; ring
      · rfl

private lemma monomial_add_eq_monomial_imp {α₁ α₂ β : ℂ} {k₁ k₂ l : ℕ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, β * z ^ l = α₁ * z ^ k₁ + α₂ * z ^ k₂) : k₁ = k₂ := by
  by_contra hne
  have hderiv : ∀ j : ℕ,
      iteratedDeriv j (fun z : ℂ ↦ β * z ^ l) 0 =
        iteratedDeriv j (fun z : ℂ ↦ α₁ * z ^ k₁) 0 +
          iteratedDeriv j (fun z : ℂ ↦ α₂ * z ^ k₂) 0 := by
    intro j
    have hev : (fun z : ℂ ↦ β * z ^ l) =ᶠ[𝓝 (0 : ℂ)]
        ((fun z : ℂ ↦ α₁ * z ^ k₁) + (fun z : ℂ ↦ α₂ * z ^ k₂)) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq
    rw [(hev.iteratedDeriv j).eq_of_nhds, iteratedDeriv_add]
    · exact ((differentiable_const α₁).mul (differentiable_id.pow k₁)).contDiff.contDiffAt
    · exact ((differentiable_const α₂).mul (differentiable_id.pow k₂)).contDiff.contDiffAt
  by_cases hlk₁ : l = k₁
  · have hd := hderiv k₂
    simp only [iteratedDeriv_monomial_at_zero, hlk₁, hne, ↓reduceIte, zero_add] at hd
    exact hα₂ ((mul_eq_zero.mp hd.symm).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₂)))
  · have hd := hderiv k₁
    simp only [iteratedDeriv_monomial_at_zero, hlk₁, Ne.symm hne, ↓reduceIte, add_zero] at hd
    exact hα₁ ((mul_eq_zero.mp hd.symm).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₁)))

private lemma slice_monomial_of_mapsTo_realLine {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E} (hf : DifferentiableOn ℂ f (ball (0 : E) 1))
    (hline : ∀ ξ : E, ‖ξ‖ = 1 → ∃ η : E,
      f '' ballDiameter ξ ⊆ {w : E | ∃ t : ℝ, w = (t : ℂ) • η})
    {ξ : E} (hξ : ‖ξ‖ = 1) :
    (∀ z ∈ ball (0 : ℂ) 1, f (z • ξ) = 0) ∨
      ∃ k : ℕ, f ((1 / 2 : ℂ) • ξ) ≠ 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f (z • ξ) = (2 * z) ^ k • f ((1 / 2 : ℂ) • ξ) := by
  have hslice_diff : DifferentiableOn ℂ (fun z : ℂ ↦ f (z • ξ)) (ball (0 : ℂ) 1) := by
    refine hf.comp (differentiable_id.smul_const ξ).differentiableOn ?_
    intro z hz; rw [mem_ball_zero_iff, norm_smul, hξ, mul_one]; exact mem_ball_zero_iff.mp hz
  have hcomp_prop : ∀ w : E, ∃ (α : ℂ) (k : ℕ),
      ∀ z ∈ ball (0 : ℂ) 1, ⟪w, f (z • ξ)⟫_ℂ = α * z ^ k := by
    intro w
    let hw : ℂ → ℂ := fun z ↦ ⟪w, f (z • ξ)⟫_ℂ
    have hwd : DifferentiableOn ℂ hw (ball (0 : ℂ) 1) :=
      (innerSL ℂ w).differentiable.comp_differentiableOn hslice_diff
    have hwline : ∀ u : Circle, ∃ v : ℂ,
        hw '' discDiameter u ⊆ {z : ℂ | ∃ t : ℝ, z = (t : ℂ) * v} := by
      intro u
      have huξ : ‖(u : ℂ) • ξ‖ = 1 := by rw [norm_smul, Circle.norm_coe, one_mul, hξ]
      obtain ⟨η, hη⟩ := hline ((u : ℂ) • ξ) huξ
      refine ⟨⟪w, η⟫_ℂ, ?_⟩
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hmem : f (((u : ℂ) * (t : ℂ)) • ξ) ∈ f '' ballDiameter ((u : ℂ) • ξ) :=
        ⟨(t : ℂ) • ((u : ℂ) • ξ), ⟨t, ht, rfl⟩, by rw [smul_smul, mul_comm]⟩
      obtain ⟨s, hs⟩ := hη hmem
      exact ⟨s, by simp only [hw, hs, inner_smul_right]⟩
    exact disc_monomial_of_mapsTo_realLine hwd hwline
  have hhalf_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  by_cases hhalf : f ((1 / 2 : ℂ) • ξ) = 0
  · left
    intro z hz
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [inner_zero_right]
    obtain ⟨α, k, hk⟩ := hcomp_prop w
    have h0 : α * (1 / 2 : ℂ) ^ k = 0 := by
      rw [← hk (1 / 2 : ℂ) hhalf_mem, hhalf, inner_zero_right]
    have hα : α = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero k (by norm_num))
    rw [hk z hz, hα, zero_mul]
  · right
    let w₀ : E := f ((1 / 2 : ℂ) • ξ)
    obtain ⟨α₀, k₀, hk₀⟩ := hcomp_prop w₀
    have hα₀_eq : α₀ * (1 / 2 : ℂ) ^ k₀ = ⟪w₀, w₀⟫_ℂ := (hk₀ (1 / 2 : ℂ) hhalf_mem).symm
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hα₀_eq; exact (inner_self_ne_zero.mpr hhalf) hα₀_eq.symm
    refine ⟨k₀, hhalf, fun z hz ↦ ?_⟩
    refine ext_inner_left ℂ fun w ↦ ?_
    obtain ⟨α, k, hk⟩ := hcomp_prop w
    have hα_eq : α * (1 / 2 : ℂ) ^ k = ⟪w, w₀⟫_ℂ := (hk (1 / 2 : ℂ) hhalf_mem).symm
    by_cases hw_inner : ⟪w, w₀⟫_ℂ = 0
    · have hα : α = 0 := by
        rw [hw_inner] at hα_eq
        exact (mul_eq_zero.mp hα_eq).resolve_right (pow_ne_zero k (by norm_num))
      rw [hk z hz, hα, zero_mul, inner_smul_right, hw_inner, mul_zero]
    · have hα_ne : α ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hα_eq; exact hw_inner hα_eq.symm
      obtain ⟨β, l, hl⟩ := hcomp_prop (w + w₀)
      have hk_eq : k = k₀ := monomial_add_eq_monomial_imp hα_ne hα₀_ne fun ζ hζ ↦ by
        rw [← hl ζ hζ, ← hk ζ hζ, ← hk₀ ζ hζ, inner_add_left]
      subst hk_eq
      have hα_val : α = ⟪w, w₀⟫_ℂ * (2 : ℂ) ^ k := by
        calc α = (α * (1 / 2 : ℂ) ^ k) * (2 : ℂ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
          _ = ⟪w, w₀⟫_ℂ * (2 : ℂ) ^ k := by rw [hα_eq]
      rw [hk z hz, hα_val, inner_smul_right, mul_pow]; ring

private lemma ball_point_monomial_of_mapsTo_realLine {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E} (hf : DifferentiableOn ℂ f (ball (0 : E) 1))
    (hline : ∀ ξ : E, ‖ξ‖ = 1 → ∃ η : E,
      f '' ballDiameter ξ ⊆ {w : E | ∃ t : ℝ, w = (t : ℂ) • η})
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    (f ((1 / 2 : ℂ) • x) = 0 ∧ ∀ c ∈ closedBall (0 : ℂ) 1, f (c • x) = 0) ∨
      ∃ k : ℕ, f ((1 / 2 : ℂ) • x) ≠ 0 ∧
        ∀ c ∈ closedBall (0 : ℂ) 1, f (c • x) = (2 * c) ^ k • f ((1 / 2 : ℂ) • x) := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [smul_zero]
    by_cases hf0 : f 0 = 0
    · exact Or.inl ⟨hf0, fun _ _ ↦ hf0⟩
    · exact Or.inr ⟨0, hf0, fun _ _ ↦ by simp⟩
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    let ξ : E := ‖x‖⁻¹ • x
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx_pos, inv_mul_cancel₀ hnx_pos.ne']
    have hx_eq : (‖x‖ : ℂ) • ξ = x := by
      dsimp [ξ]
      rw [← smul_assoc ‖x‖ ‖x‖⁻¹ x, smul_eq_mul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    have hsmul_x : ∀ c : ℂ, c • x = (c * (‖x‖ : ℂ)) • ξ := fun c ↦ by
      calc c • x = c • ((‖x‖ : ℂ) • ξ) := by rw [hx_eq]
        _ = (c * (‖x‖ : ℂ)) • ξ := smul_smul c (‖x‖ : ℂ) ξ
    have hc_mem : ∀ c ∈ closedBall (0 : ℂ) 1, c * (‖x‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      intro c hc
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx_pos]
      have hcb : ‖c‖ ≤ 1 := mem_closedBall_zero_iff.mp hc
      nlinarith
    have hhalf_mem : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; norm_num
    rcases slice_monomial_of_mapsTo_realLine hf hline hξ with hzero | ⟨k, hk_ne, hk_eq⟩
    · left
      have hall : ∀ c ∈ closedBall (0 : ℂ) 1, f (c • x) = 0 := fun c hc ↦ by
        rw [hsmul_x c]; exact hzero _ (hc_mem c hc)
      exact ⟨hall (1 / 2 : ℂ) hhalf_mem, hall⟩
    · right
      have hhalf_eq : f ((1 / 2 : ℂ) • x) = (‖x‖ : ℂ) ^ k • f ((1 / 2 : ℂ) • ξ) := by
        rw [hsmul_x (1 / 2 : ℂ), hk_eq _ (hc_mem (1 / 2 : ℂ) hhalf_mem)]; congr 1; ring
      have hhalf_ne : f ((1 / 2 : ℂ) • x) ≠ 0 := by
        rw [hhalf_eq]
        exact smul_ne_zero (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hnx_pos.ne')) hk_ne
      refine ⟨k, hhalf_ne, fun c hc ↦ ?_⟩
      rw [hhalf_eq, hsmul_x c, hk_eq _ (hc_mem c hc), smul_smul]
      congr 1; rw [← mul_pow]; congr 1; ring

private lemma pow_half_injective {m l : ℕ} (h : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ l) : m = l := by
  have h2 : (2 : ℝ) ^ m = (2 : ℝ) ^ l := by simpa using congrArg Inv.inv h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h2)

private lemma pow_half_no_continuous_path {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hvals : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℕ, φ t = (1 / 2 : ℝ) ^ k)
    {a b : ℕ} (hab : a < b) (hpa : φ 0 = (1 / 2 : ℝ) ^ a ∨ φ 1 = (1 / 2 : ℝ) ^ a)
    (hpb : φ 0 = (1 / 2 : ℝ) ^ b ∨ φ 1 = (1 / 2 : ℝ) ^ b) : False := by
  let mid : ℝ := (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ b
  have hpow_le : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  rw [pow_succ] at hpow_le
  have hpos_b : (0 : ℝ) < (1 / 2 : ℝ) ^ b := by positivity
  have hmem : mid ∈ Icc (φ 0) (φ 1) ∪ Icc (φ 1) (φ 0) := by
    rcases hpa with h0a | h1a <;> rcases hpb with h0b | h1b
    · exfalso; rw [h0a] at h0b; exact hab.ne (pow_half_injective h0b)
    · right; rw [h0a, h1b]; exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    · left; rw [h1a, h0b]; exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    · exfalso; rw [h1a] at h1b; exact hab.ne (pow_half_injective h1b)
  obtain ⟨t₀, ht₀, hφt₀⟩ := hmem.elim
    (fun h ↦ intermediate_value_Icc zero_le_one hcont h)
    (fun h ↦ intermediate_value_Icc' zero_le_one hcont h)
  obtain ⟨kt, hkt⟩ := hvals t₀ ht₀
  rw [hkt] at hφt₀
  rcases le_or_gt kt b with hle | hgt'
  · rcases eq_or_lt_of_le hle with rfl | hlt_b
    · dsimp [mid] at hφt₀; linarith
    · have hle_pow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (kt + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt_b
      rw [pow_succ] at hle_pow; dsimp [mid] at hφt₀; linarith
  · have hle_pow : (1 / 2 : ℝ) ^ kt ≤ (1 / 2 : ℝ) ^ (b + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt'
    rw [pow_succ] at hle_pow; dsimp [mid] at hφt₀; linarith

private lemma shared_degree_of_mapsTo_realLine {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E} (hf : DifferentiableOn ℂ f (ball (0 : E) 1))
    (hline : ∀ ξ : E, ‖ξ‖ = 1 → ∃ η : E,
      f '' ballDiameter ξ ⊆ {w : E | ∃ t : ℝ, w = (t : ℂ) • η})
    {u v : E} (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1)
    {m l : ℕ} (hum : f ((1 / 2 : ℂ) • u) ≠ 0 ∧
      ∀ c ∈ closedBall (0 : ℂ) 1, f (c • u) = (2 * c) ^ m • f ((1 / 2 : ℂ) • u))
    (hvl : f ((1 / 2 : ℂ) • v) ≠ 0 ∧
      ∀ c ∈ closedBall (0 : ℂ) 1, f (c • v) = (2 * c) ^ l • f ((1 / 2 : ℂ) • v)) :
    m = l := by
  let lineMap : ℂ → E := fun w ↦ (1 - w) • u + w • v
  let U : Set ℂ := lineMap ⁻¹' ball (0 : E) 1
  have hline_diff : Differentiable ℂ lineMap :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const u |>.add
      (differentiable_id.smul_const v)
  have hU_open : IsOpen U := isOpen_ball.preimage hline_diff.continuous
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [U, mem_preimage, mem_ball_zero_iff, lineMap] at hw₁ hw₂ ⊢
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have haff : (1 - (a • w₁ + b • w₂)) • u + (a • w₁ + b • w₂) • v =
        (a : ℂ) • ((1 - w₁) • u + w₁ • v) + (b : ℂ) • ((1 - w₂) • u + w₂ • v) := by
      calc (1 - (a • w₁ + b • w₂)) • u + (a • w₁ + b • w₂) • v
          = (((a : ℂ) + (b : ℂ)) - ((a : ℂ) * w₁ + (b : ℂ) * w₂)) • u +
              ((a : ℂ) * w₁ + (b : ℂ) * w₂) • v := by simp only [Complex.real_smul, habc]
        _ = (a : ℂ) • ((1 - w₁) • u + w₁ • v) + (b : ℂ) • ((1 - w₂) • u + w₂ • v) := by module
    rw [haff]
    calc ‖(a : ℂ) • ((1 - w₁) • u + w₁ • v) + (b : ℂ) • ((1 - w₂) • u + w₂ • v)‖
        ≤ ‖(a : ℂ) • ((1 - w₁) • u + w₁ • v)‖ + ‖(b : ℂ) • ((1 - w₂) • u + w₂ • v)‖ :=
          norm_add_le _ _
      _ = a * ‖(1 - w₁) • u + w₁ • v‖ + b * ‖(1 - w₂) • u + w₂ • v‖ := by
          simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
            abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simp [hw₂]
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · simp only [add_zero] at hab; subst hab; simp [hw₁]
            · exact add_lt_add (mul_lt_mul_of_pos_left hw₁ ha') (mul_lt_mul_of_pos_left hw₂ hb')
      _ = 1 := by linarith
  have h0U : (0 : ℂ) ∈ U := by simpa [U, lineMap] using hu
  have h1U : (1 : ℂ) ∈ U := by simpa [U, lineMap] using hv
  let A : ℂ → E := fun w ↦ f ((1 / 2 : ℂ) • lineMap w)
  let B : ℂ → E := fun w ↦ f ((1 / 4 : ℂ) • lineMap w)
  have hA_diff : DifferentiableOn ℂ A U :=
    hf.comp ((differentiable_const (1 / 2 : ℂ)).smul hline_diff).differentiableOn fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith [mem_ball_zero_iff.mp hw, norm_nonneg (lineMap w)]
  have hB_diff : DifferentiableOn ℂ B U :=
    hf.comp ((differentiable_const (1 / 4 : ℂ)).smul hline_diff).differentiableOn fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      linarith [mem_ball_zero_iff.mp hw, norm_nonneg (lineMap w)]
  have hA0 : A 0 ≠ 0 := by simpa [A, lineMap] using hum.1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hA_diff.continuousOn.continuousAt (hU_open.mem_nhds h0U))
      (‖A 0‖ / 2) (half_pos (norm_pos_iff.mpr hA0)))
  obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let δ' : ℝ := min δ η
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hη_pos
  have hquar_cb : (1 / 4 : ℂ) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff]; norm_num
  have hB0_eq : B 0 = (1 / 2 : ℂ) ^ m • A 0 := by
    have h := hum.2 (1 / 4 : ℂ) hquar_cb
    rw [show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by norm_num] at h
    simpa [B, A, lineMap] using h
  have h0_val : ‖B 0‖ / ‖A 0‖ = (1 / 2 : ℝ) ^ m := by
    rw [hB0_eq, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hA0)]; simp [norm_pow]
  have hratio_const : ∀ w ∈ ball (0 : ℂ) δ', B w = (1 / 2 : ℂ) ^ m • A w := by
    intro w hwδ'
    have hwU : w ∈ U := hη (mem_ball.mpr ((mem_ball.mp hwδ').trans_le (min_le_right _ _)))
    have hAw_ne : A w ≠ 0 := by
      have hdist := hδ ((mem_ball.mp hwδ').trans_le (min_le_left _ _))
      rw [dist_eq_norm] at hdist
      intro h0; rw [h0, zero_sub, norm_neg] at hdist; linarith [norm_pos_iff.mpr hA0]
    rcases ball_point_monomial_of_mapsTo_realLine hf hline hwU with ⟨h0, _⟩ | ⟨kw, _, hkw⟩
    · exact absurd h0 hAw_ne
    · have hBw_eq : B w = (1 / 2 : ℂ) ^ kw • A w := by
        have h := hkw (1 / 4 : ℂ) hquar_cb
        rw [show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by norm_num] at h
        simpa [B, A] using h
      have hnorm_eq : ‖B w‖ / ‖A w‖ = (1 / 2 : ℝ) ^ kw := by
        rw [hBw_eq, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hAw_ne)]
        simp [norm_pow]
      suffices hkw_m : kw = m by rw [hBw_eq, hkw_m]
      by_contra hne_km
      let φ : ℝ → ℝ := fun t ↦ ‖B ((t : ℂ) * w)‖ / ‖A ((t : ℂ) * w)‖
      have ht_in : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) δ' := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hle : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        linarith [mem_ball_zero_iff.mp hwδ']
      have ht_U : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ U := fun t ht ↦
        hη (mem_ball.mpr ((mem_ball.mp (ht_in t ht)).trans_le (min_le_right _ _)))
      have hAt_ne : ∀ t ∈ Icc (0 : ℝ) 1, A ((t : ℂ) * w) ≠ 0 := fun t ht h0 ↦ by
        have hdist := hδ ((mem_ball.mp (ht_in t ht)).trans_le (min_le_left _ _))
        rw [dist_eq_norm, h0, zero_sub, norm_neg] at hdist; linarith [norm_pos_iff.mpr hA0]
      have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
        have hseg : Continuous (fun t : ℝ ↦ (t : ℂ) * w) :=
          Complex.continuous_ofReal.mul continuous_const
        refine (continuous_norm.comp_continuousOn
          (hB_diff.continuousOn.comp hseg.continuousOn ht_U)).div
          (continuous_norm.comp_continuousOn (hA_diff.continuousOn.comp hseg.continuousOn ht_U))
          (fun t ht ↦ norm_ne_zero_iff.mpr (hAt_ne t ht))
      have hφ_vals : ∀ t ∈ Icc (0 : ℝ) 1, ∃ kt : ℕ, φ t = (1 / 2 : ℝ) ^ kt := by
        intro t ht
        rcases ball_point_monomial_of_mapsTo_realLine hf hline (ht_U t ht) with
          ⟨h0, _⟩ | ⟨kt, _, hkt⟩
        · exact absurd h0 (hAt_ne t ht)
        · refine ⟨kt, ?_⟩
          have hBt : B ((t : ℂ) * w) = (1 / 2 : ℂ) ^ kt • A ((t : ℂ) * w) := by
            have h := hkt (1 / 4 : ℂ) hquar_cb
            rw [show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by norm_num] at h
            simpa [B, A] using h
          dsimp [φ]
          rw [hBt, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hAt_ne t ht))]
          simp [norm_pow]
      have hφ0 : φ 0 = (1 / 2 : ℝ) ^ m := by simpa [φ] using h0_val
      have hφ1 : φ 1 = (1 / 2 : ℝ) ^ kw := by simpa [φ] using hnorm_eq
      rcases lt_or_gt_of_ne hne_km with hlt | hgt
      · exact pow_half_no_continuous_path hφ_cont hφ_vals hlt (Or.inr hφ1) (Or.inl hφ0)
      · exact pow_half_no_continuous_path hφ_cont hφ_vals hgt (Or.inl hφ0) (Or.inr hφ1)
  have hid_on_U : EqOn (fun w : ℂ ↦ B w - (1 / 2 : ℂ) ^ m • A w) 0 U := by
    intro w hw
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [Pi.zero_apply, inner_zero_right]
    have hscalar_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ⟪y, B z - (1 / 2 : ℂ) ^ m • A z⟫_ℂ) U :=
      (innerSL ℂ y).differentiable.comp_differentiableOn
        (hB_diff.sub ((differentiable_const ((1 / 2 : ℂ) ^ m)).differentiableOn.smul hA_diff))
    let seq : ℕ → ℂ := fun n ↦ ((min (1 / 2 : ℝ) (δ' / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hpos : 0 < min (1 / 2 : ℝ) (δ' / 2) := lt_min (by norm_num) (half_pos hδ'_pos)
      refine ⟨?_, Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have hreal_tend : Tendsto (fun n : ℕ ↦ min (1 / 2 : ℝ) (δ' / 2) / ((n : ℝ) + 1))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal_tend
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ⟪y, B z - (1 / 2 : ℂ) ^ m • A z⟫_ℂ = 0 := by
      refine hseq_tend.frequently (Filter.Frequently.of_forall fun n ↦ ?_)
      have hmem_ball : seq n ∈ ball (0 : ℂ) δ' := by
        have hpos : 0 < min (1 / 2 : ℝ) (δ' / 2) / ((n : ℝ) + 1) := by
          have : 0 < min (1 / 2 : ℝ) (δ' / 2) := lt_min (by norm_num) (half_pos hδ'_pos)
          positivity
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        have hle1 : min (1 / 2 : ℝ) (δ' / 2) / ((n : ℝ) + 1) ≤ min (1 / 2 : ℝ) (δ' / 2) :=
          div_le_self (lt_min (by norm_num) (half_pos hδ'_pos)).le
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact hle1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ'_pos))
      rw [hratio_const (seq n) hmem_ball, sub_self, inner_zero_right]
    exact (hscalar_diff.analyticOnNhd hU_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hU_conv.isPreconnected h0U hfreq hw
  have h1_zero : B 1 - (1 / 2 : ℂ) ^ m • A 1 = 0 := hid_on_U h1U
  have hB1 : B 1 = (1 / 2 : ℂ) ^ l • A 1 := by
    have h := hvl.2 (1 / 4 : ℂ) hquar_cb
    rw [show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by norm_num] at h
    simpa [B, A, lineMap] using h
  rw [hB1, sub_eq_zero] at h1_zero
  have hnorm1 : (1 / 2 : ℝ) ^ l = (1 / 2 : ℝ) ^ m := by
    have h1 := congrArg norm h1_zero
    simp only [norm_smul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (by simpa [A, lineMap] using hvl.1)) h1
  exact (pow_half_injective hnorm1).symm

/-- A holomorphic map `f : E → E` on `ball (0 : E) 1` sending every Euclidean diameter
`ballDiameter ξ` (`‖ξ‖ = 1`) into a real line through the origin agrees on `ball (0 : E) 1` with
a homogeneous polynomial map `P` of some degree `m : ℕ`. -/
theorem homogeneous_of_mapsTo_realLine {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E} (hf : DifferentiableOn ℂ f (ball (0 : E) 1))
    (hline : ∀ ξ : E, ‖ξ‖ = 1 → ∃ η : E,
      f '' ballDiameter ξ ⊆ {w : E | ∃ t : ℝ, w = (t : ℂ) • η}) :
    ∃ (m : ℕ) (P : E → E), IsHomogeneousPolynomialMap m P ∧ EqOn f P (ball (0 : E) 1) := by
  by_cases hf0 : f 0 ≠ 0
  · have hreal_line : ∀ z ∈ ball (0 : E) 1, ∃ r : ℝ, f z = (r : ℂ) • f 0 := by
      intro z hz
      by_cases hz0 : z = 0
      · exact ⟨1, by simp [hz0]⟩
      · have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let ξ : E := ‖z‖⁻¹ • z
        have hξ : ‖ξ‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnz_pos,
            inv_mul_cancel₀ hnz_pos.ne']
        obtain ⟨η, hη⟩ := hline ξ hξ
        have hz_mem : f z ∈ f '' ballDiameter ξ := by
          refine ⟨(‖z‖ : ℂ) • ξ, ⟨‖z‖, ⟨by linarith, mem_ball_zero_iff.mp hz⟩, rfl⟩, ?_⟩
          dsimp [ξ]
          rw [← smul_assoc ‖z‖ ‖z‖⁻¹ z, smul_eq_mul, mul_inv_cancel₀ hnz_pos.ne', one_smul]
        obtain ⟨t₀, ht₀⟩ := hη ⟨0, zero_mem_ballDiameter ξ, rfl⟩
        obtain ⟨t₁, ht₁⟩ := hη hz_mem
        have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by
          rw [h0, Complex.ofReal_zero, zero_smul] at ht₀; exact hf0 ht₀
        refine ⟨t₁ * t₀⁻¹, ?_⟩
        rw [ht₁, ht₀, Complex.ofReal_mul, Complex.ofReal_inv, mul_smul,
          inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ht₀_ne)]
    have hnorm_ne : ((‖f 0‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf0))
    let ψ : E → ℂ := fun z ↦ ((‖f 0‖ : ℂ) ^ 2)⁻¹ * ⟪f 0, f z⟫_ℂ
    have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : E) 1) :=
      (differentiable_const (((‖f 0‖ : ℂ) ^ 2)⁻¹)).differentiableOn.mul
        ((innerSL ℂ (f 0)).differentiable.comp_differentiableOn hf)
    have hψ_im : ∀ z ∈ ball (0 : E) 1, (ψ z).im = 0 := fun z hz ↦ by
      obtain ⟨r, hr⟩ := hreal_line z hz
      have hψz : ψ z = (r : ℂ) := by
        simp only [ψ, hr, inner_smul_right, inner_self_eq_norm_sq_to_K]
        field_simp [hnorm_ne]
        exact mul_div_cancel_right₀ (r : ℂ) hnorm_ne
      rw [hψz, Complex.ofReal_im]
    have hψ_fderiv : ∀ z ∈ ball (0 : E) 1, fderivWithin ℂ ψ (ball (0 : E) 1) z = 0 := by
      intro z hz
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      ext v
      have hdiff_at : DifferentiableAt ℂ ψ z := hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hline_im : ∀ (w : E), (fderiv ℂ ψ z w).im = 0 := by
        intro w
        have hhas : HasDerivAt (ψ ∘ fun t : ℝ ↦ z + (t : ℂ) • w) (fderiv ℂ ψ z w) 0 := by
          have h1 : HasFDerivAt ψ (fderiv ℂ ψ z) (z + ((0 : ℝ) : ℂ) • w) := by
            simpa using hdiff_at.hasFDerivAt
          have h2 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) • w) ((1 : ℂ) • w) 0 := by
            simpa using ((Complex.ofRealCLM.hasDerivAt).smul_const w).const_add z
          simpa using (h1.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) h2
        have hev : ∀ᶠ t : ℝ in 𝓝 0, (ψ (z + (t : ℂ) • w)).im = 0 := by
          have hcont : Continuous (fun t : ℝ ↦ z + (t : ℂ) • w) := by fun_prop
          filter_upwards [hcont.continuousAt.preimage_mem_nhds
            (by simpa using isOpen_ball.mem_nhds hz)] with t ht using hψ_im _ ht
        have hlim := ((Complex.continuous_im.tendsto _).comp hhas.tendsto_slope_zero)
        have hlim0 : Tendsto (Complex.im ∘ fun t : ℝ ↦
            t⁻¹ • ((ψ ∘ fun s : ℝ ↦ z + (s : ℂ) • w) (0 + t) -
              (ψ ∘ fun s : ℝ ↦ z + (s : ℂ) • w) 0)) (𝓝[≠] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hev] with t ht
          simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_smul, add_zero,
            Complex.real_smul, Complex.im_ofReal_mul, Complex.sub_im, ht, hψ_im z hz, sub_self,
            mul_zero]
        exact tendsto_nhds_unique hlim hlim0
      have hre0 : (fderiv ℂ ψ z v).re = 0 := by
        have him := hline_im (I • v)
        rw [map_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im] at him
        linarith
      exact Complex.ext hre0 (hline_im v)
    refine ⟨0, fun _ ↦ f 0, ⟨differentiable_const _, fun _ _ ↦ by simp⟩, fun z hz ↦ ?_⟩
    have hψ0 : ψ 0 = 1 := by
      simp only [ψ, inner_self_eq_norm_sq_to_K]; exact inv_mul_cancel₀ hnorm_ne
    obtain ⟨r, hr⟩ := hreal_line z hz
    have hψz := ((convex_ball (0 : E) 1).is_const_of_fderivWithin_eq_zero hψ_diff hψ_fderiv hz
      (mem_ball_self zero_lt_one)).trans hψ0
    have hψz' : ψ z = (r : ℂ) := by
      simp only [ψ, hr, inner_smul_right, inner_self_eq_norm_sq_to_K]
      field_simp [hnorm_ne]
      exact mul_div_cancel_right₀ (r : ℂ) hnorm_ne
    have hr1 : (r : ℂ) = 1 := hψz'.symm.trans hψz
    rw [hr, hr1, one_smul]
  · push Not at hf0
    have h1_cb : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, norm_one]
    by_cases hall_zero : ∀ z ∈ ball (0 : E) 1, f z = 0
    · exact ⟨0, 0, ⟨differentiable_const 0, fun _ _ ↦ by simp⟩, hall_zero⟩
    · push Not at hall_zero
      obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hall_zero
      have hhalf_z₀ : f ((1 / 2 : ℂ) • z₀) ≠ 0 := fun h0 ↦ by
        rcases ball_point_monomial_of_mapsTo_realLine hf hline hz₀_mem with
          ⟨_, hall⟩ | ⟨_, hne, _⟩
        · exact hz₀_ne (by simpa using hall 1 h1_cb)
        · exact hne h0
      obtain ⟨m, hm_ne, hm_eq⟩ : ∃ m : ℕ, f ((1 / 2 : ℂ) • z₀) ≠ 0 ∧
          ∀ c ∈ closedBall (0 : ℂ) 1, f (c • z₀) = (2 * c) ^ m • f ((1 / 2 : ℂ) • z₀) := by
        rcases ball_point_monomial_of_mapsTo_realLine hf hline hz₀_mem with ⟨h0, _⟩ | h
        · exact absurd h0 hhalf_z₀
        · exact h
      have hm_pos : m ≠ 0 := by
        intro hm0; subst hm0
        have h := hm_eq 0 (mem_closedBall_self zero_le_one)
        simp only [zero_smul, hf0, mul_zero, pow_zero, one_smul] at h
        exact hm_ne h.symm
      have hball_homog : ∀ z ∈ ball (0 : E) 1, ∀ c ∈ closedBall (0 : ℂ) 1,
          f (c • z) = c ^ m • f z := by
        intro z hz c hc
        rcases ball_point_monomial_of_mapsTo_realLine hf hline hz with
          ⟨_, hall⟩ | ⟨l, hvl_ne, hvl_eq⟩
        · have hz1 : f z = 0 := by simpa using hall 1 h1_cb
          rw [hall c hc, hz1, smul_zero]
        · have hlm : l = m :=
            (shared_degree_of_mapsTo_realLine hf hline hz₀_mem hz
              ⟨hm_ne, hm_eq⟩ ⟨hvl_ne, hvl_eq⟩).symm
          subst hlm
          have h1 : f z = (2 : ℂ) ^ l • f ((1 / 2 : ℂ) • z) := by simpa using hvl_eq 1 h1_cb
          rw [hvl_eq c hc, h1, smul_smul, mul_pow]; congr 1; ring
      let P : E → E := fun z ↦ ((‖z‖ + 2 : ℝ) : ℂ) ^ m • f (((‖z‖ + 2 : ℝ) : ℂ)⁻¹ • z)
      have hscale_in : ∀ z : E, ((‖z‖ + 2 : ℝ) : ℂ)⁻¹ • z ∈ ball (0 : E) 1 := fun z ↦ by
        have hpos : 0 < ‖z‖ + 2 := by positivity
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
        linarith
      have hscale_compat : ∀ (c : ℂ) (z : E), c ≠ 0 → c • z ∈ ball (0 : E) 1 →
          (c⁻¹) ^ m • f (c • z) = P z := by
        intro c z hc hcz
        let r : ℝ := ‖z‖ + 2
        have hr_pos : 0 < r := by positivity
        let d : ℂ := (r : ℂ)⁻¹
        have hd_ne : d ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        by_cases hnorm_le : ‖c‖ ≤ ‖d‖
        · let q : ℂ := c / d
          have hq_cb : q ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.mpr hd_ne)]
            exact hnorm_le
          rw [show c • z = q • (d • z) by rw [smul_smul, div_mul_cancel₀ _ hd_ne],
            hball_homog (d • z) (hscale_in z) q hq_cb, smul_smul]
          have hcoeff : (c⁻¹) ^ m * q ^ m = (r : ℂ) ^ m := by
            simp only [q, d, div_eq_mul_inv, inv_inv, mul_pow]
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
          rw [hcoeff]
        · push Not at hnorm_le
          let q : ℂ := d / c
          have hq_cb : q ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.mpr hc)]
            exact hnorm_le.le
          have hfdz := hball_homog (c • z) hcz q hq_cb
          rw [show q • (c • z) = d • z by rw [smul_smul, div_mul_cancel₀ _ hc]] at hfdz
          simp only [P] at hfdz ⊢
          rw [hfdz, smul_smul]
          have hcoeff : (r : ℂ) ^ m * q ^ m = (c⁻¹) ^ m := by
            simp only [q, d, div_eq_mul_inv, mul_pow]
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
              one_pow, one_mul]
          rw [hcoeff]
      have heqOn : EqOn f P (ball (0 : E) 1) := by
        intro z hz
        let r : ℝ := ‖z‖ + 2
        have hr_pos : 0 < r := by positivity
        have hd_cb : ((r : ℂ)⁻¹) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr_pos, inv_le_one_iff₀]
          right; linarith [norm_nonneg z]
        simp only [P]
        rw [hball_homog z hz _ hd_cb, smul_smul, ← mul_pow,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_pow, one_smul]
      have hhomog : ∀ (c : ℂ) (z : E), P (c • z) = c ^ m • P z := by
        intro c z
        by_cases hc : c = 0
        · subst hc; have hP0 : P 0 = 0 := by simp [P, hf0]
          simp [hP0, zero_pow hm_pos]
        · let r : ℝ := ‖c • z‖ + 2
          have hr_pos : 0 < r := by positivity
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          let d : ℂ := (r : ℂ)⁻¹
          have hmem : (d * c) • z ∈ ball (0 : E) 1 := by rw [mul_smul]; exact hscale_in (c • z)
          have h1 := hscale_compat (d * c) z (mul_ne_zero (inv_ne_zero hr_ne) hc) hmem
          have hdc : (d * c) • z = ((‖c • z‖ + 2 : ℝ) : ℂ)⁻¹ • (c • z) := (smul_smul d c z).symm
          simp only [P] at h1 ⊢
          rw [← h1, ← hdc, smul_smul, ← mul_pow]
          congr 2; dsimp [d, r]; field_simp [hc, hr_ne]
      have hdiff_P : Differentiable ℂ P := by
        intro z₀
        let R : ℝ := ‖z₀‖ + 2
        have hR_pos : 0 < R := by positivity
        let c : ℂ := (R : ℂ)⁻¹
        have hball_sub : ∀ z ∈ ball z₀ 1, c • z ∈ ball (0 : E) 1 := fun z hz ↦ by
          rw [mem_ball_iff_norm] at hz
          rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hR_pos, inv_mul_lt_iff₀ hR_pos]
          have : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := (norm_le_insert' z z₀).trans_eq (add_comm _ _)
          linarith
        have heq_nhds : P =ᶠ[𝓝 z₀] fun z ↦ (R : ℂ) ^ m • f (c • z) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
          have h1 := hhomog c z
          rw [← heqOn (hball_sub z hz)] at h1
          calc P z = (R : ℂ) ^ m • (c ^ m • P z) := by
                rw [smul_smul, ← mul_pow,
                  mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_pow, one_smul]
            _ = (R : ℂ) ^ m • f (c • z) := by rw [← h1]
        have hdiff_rhs : DifferentiableAt ℂ (fun z ↦ (R : ℂ) ^ m • f (c • z)) z₀ :=
          ((hf.differentiableAt
            (isOpen_ball.mem_nhds (hball_sub z₀ (mem_ball_self zero_lt_one)))).comp
            z₀ (differentiable_id.const_smul c).differentiableAt).const_smul ((R : ℂ) ^ m)
        exact hdiff_rhs.congr_of_eventuallyEq heq_nhds
      exact ⟨m, P, ⟨hdiff_P, hhomog⟩, heqOn⟩

/-! ### 2. Geodesic-preserving maps through the origin in the unit ball -/

private lemma norm_le_one_of_homogeneous_mapsTo_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {P : E → E} (hPh : ∀ (c : ℂ) (z : E), P (c • z) = c ^ m • P z)
    (hPm : MapsTo P (ball (0 : E) 1) (ball (0 : E) 1)) {ξ : E} (hξ : ‖ξ‖ = 1) :
    ‖P ξ‖ ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) ^ m) atTop (𝓝 ((1 : ℝ) ^ m)) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf)
    simpa using hbase.pow m
  rw [one_pow] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / (‖P ξ‖ + 1)) (by positivity)
  let r : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hr0 : 0 < r := by
    have : 1 / ((N : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    dsimp [r]; linarith
  have hr1 : r < 1 := by
    have : 0 < 1 / ((N : ℝ) + 2) := by positivity
    dsimp [r]; linarith
  have hrm : 1 - ε / (‖P ξ‖ + 1) < r ^ m := by
    have hdist := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hdist; dsimp [r]; linarith
  have hr_ball : (r : ℂ) • ξ ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      hξ, mul_one]; exact hr1
  have hr_lt : r ^ m * ‖P ξ‖ < 1 := by
    have h1 := mem_ball_zero_iff.mp (hPm hr_ball)
    rwa [hPh, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h1
  have hprod : (1 - ε / (‖P ξ‖ + 1)) * ‖P ξ‖ ≤ r ^ m * ‖P ξ‖ :=
    mul_le_mul_of_nonneg_right hrm.le (norm_nonneg _)
  have hdiv : ε / (‖P ξ‖ + 1) * ‖P ξ‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (P ξ)]
  linarith

/-- A holomorphic self-map `f` of `ball (0 : E) 1` belongs to `GP(𝔊^{𝔹^n}_0)` if and only if
it agrees on `ball (0 : E) 1` with a homogeneous polynomial map `P` mapping `ball (0 : E) 1` into
`ball (0 : E) 1`. -/
theorem mem_gp_ball_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : E → E) :
    IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughZero E) (ballGeodesicsThroughZero E) f ↔
    ∃ (m : ℕ) (P : E → E),
      IsHomogeneousPolynomialMap m P ∧ MapsTo P (ball (0 : E) 1) (ball (0 : E) 1) ∧
        EqOn f P (ball (0 : E) 1) := by
  constructor
  · rintro ⟨hfd, hfm, hfGP⟩
    have hline : ∀ ξ : E, ‖ξ‖ = 1 → ∃ η : E,
        f '' ballDiameter ξ ⊆ {w : E | ∃ t : ℝ, w = (t : ℂ) • η} := by
      intro ξ hξ
      obtain ⟨γ₂, ⟨η, _, rfl⟩, hsub⟩ := hfGP (ballDiameter ξ) ⟨ξ, hξ, rfl⟩
      exact ⟨η, fun w hw ↦ by obtain ⟨t, _, rfl⟩ := hsub hw; exact ⟨t, rfl⟩⟩
    obtain ⟨m, P, hP, heq⟩ := homogeneous_of_mapsTo_realLine hfd hline
    exact ⟨m, P, hP, fun z hz ↦ by rw [← heq hz]; exact hfm hz, heq⟩
  · rintro ⟨m, P, ⟨hPd, hPh⟩, hPm, heq⟩
    refine ⟨hPd.differentiableOn.congr heq, fun z hz ↦ by rw [heq hz]; exact hPm hz, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    by_cases hPξ : P ξ = 0
    · refine ⟨ballDiameter ξ, ⟨ξ, hξ, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [heq (ballDiameter_subset_ball hξ ⟨t, ht, rfl⟩), hPh, hPξ, smul_zero]
      exact zero_mem_ballDiameter ξ
    · let η : E := ‖P ξ‖⁻¹ • P ξ
      have hη : ‖η‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hPξ),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hPξ)]
      refine ⟨ballDiameter η, ⟨η, hη, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [heq (ballDiameter_subset_ball hξ ⟨t, ht, rfl⟩), hPh]
      have habs_t : |t ^ m * ‖P ξ‖| < 1 := by
        rw [abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
        rcases eq_or_ne m 0 with rfl | hm_pos
        · simp only [pow_zero, one_mul]
          have hP0 : P ξ = P 0 := by simpa using (hPh 0 ξ).symm
          rw [hP0]; exact mem_ball_zero_iff.mp (hPm (mem_ball_self zero_lt_one))
        · have ht_lt : |t| ^ m < 1 := pow_lt_one₀ (abs_nonneg t) (abs_lt.mpr ht) hm_pos
          have hP_le : ‖P ξ‖ ≤ 1 := norm_le_one_of_homogeneous_mapsTo_ball hPh hPm hξ
          nlinarith [pow_nonneg (abs_nonneg t) m, norm_nonneg (P ξ)]
      refine ⟨t ^ m * ‖P ξ‖, abs_lt.mp habs_t, ?_⟩
      dsimp [η]
      rw [← Complex.ofReal_pow, ← smul_assoc (t ^ m * ‖P ξ‖) ‖P ξ‖⁻¹ (P ξ), smul_eq_mul,
        mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hPξ), mul_one]; rfl

/-- Every map in `GP(𝔊^{𝔹^n}_0)` agrees on `ball (0 : E) 1` with a homogeneous polynomial map
mapping `ball (0 : E) 1` into itself. -/
theorem eqOn_homogeneous_of_gp_ball_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E}
    (hf : IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughZero E) (ballGeodesicsThroughZero E) f) :
    ∃ (m : ℕ) (P : E → E),
      IsHomogeneousPolynomialMap m P ∧ MapsTo P (ball (0 : E) 1) (ball (0 : E) 1) ∧
        EqOn f P (ball (0 : E) 1) :=
  (mem_gp_ball_zero_iff f).mp hf

/-! ### 3. Rudin automorphisms, unitary rigidity, and arbitrary interior basepoints -/

theorem ballMobius_zero_arg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : E) : ballMobius a 0 = a := by
  classical
  rw [ballMobius_def]
  by_cases ha : a = 0 <;> simp [ha]

theorem ballMobius_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : E) : ballMobius a a = 0 := by
  classical
  rw [ballMobius_def]
  by_cases ha0 : a = 0 <;> simp [ha0]

private lemma one_sub_inner_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a z : E} (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    1 - ⟪a, z⟫_ℂ ≠ 0 := by
  intro h0
  have h1 : ⟪a, z⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
  have hle : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  rw [h1, norm_one] at hle
  nlinarith [mem_ball_zero_iff.mp ha, mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]

theorem mapsTo_ball_ballMobius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    MapsTo (ballMobius a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  classical
  intro z hz
  rw [ballMobius_def]
  split_ifs with ha0
  · exact hz
  · have hden : 1 - ⟪a, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero ha hz
    have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hna_sq_ne : ((‖a‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hna_pos.ne')
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    let pa : E := (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
    let qa : E := z - pa
    have hs_sq : s ^ 2 = 1 - ‖a‖ ^ 2 := by
      dsimp [s]; rw [Real.sq_sqrt]; nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
    have hapa : ⟪a, pa⟫_ℂ = ⟪a, z⟫_ℂ := by
      simp only [pa, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      exact div_mul_cancel₀ _ hna_sq_ne
    have haqa : ⟪a, qa⟫_ℂ = 0 := by simp [qa, inner_sub_right, hapa]
    have hpaqa : ⟪pa, qa⟫_ℂ = 0 := by simp [pa, inner_smul_left, haqa]
    have hpyth_z : ‖z‖ ^ 2 = ‖pa‖ ^ 2 + ‖qa‖ ^ 2 := by
      have h1 : ‖pa + qa‖ ^ 2 = ‖pa‖ ^ 2 + 2 * (⟪pa, qa⟫_ℂ).re + ‖qa‖ ^ 2 :=
        norm_add_sq (𝕜 := ℂ) pa qa
      rw [add_sub_cancel] at h1
      simp only [hpaqa, Complex.zero_re, mul_zero, add_zero] at h1
      exact h1
    have hpa_norm_sq : ‖pa‖ ^ 2 * ‖a‖ ^ 2 = Complex.normSq ⟪a, z⟫_ℂ := by
      simp only [pa, norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖a‖), Complex.normSq_eq_norm_sq]
      field_simp [hna_pos.ne']
    have horth_num : ⟪a - pa, (s : ℂ) • qa⟫_ℂ = 0 := by
      simp only [inner_sub_left, inner_smul_right, haqa, hpaqa, mul_zero, sub_self]
    have hnum_sq : ‖a - pa - (s : ℂ) • qa‖ ^ 2 =
        (‖a‖ ^ 2 - 2 * (⟪a, z⟫_ℂ).re + ‖pa‖ ^ 2) + s ^ 2 * ‖qa‖ ^ 2 := by
      have hsub1 : ‖a - pa - (s : ℂ) • qa‖ ^ 2 = ‖a - pa‖ ^ 2 + s ^ 2 * ‖qa‖ ^ 2 := by
        have h1 := norm_sub_sq (𝕜 := ℂ) (a - pa) ((s : ℂ) • qa)
        simp only [horth_num, RCLike.re_to_complex, Complex.zero_re, mul_zero, sub_zero,
          norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
        exact h1
      have hsub2 : ‖a - pa‖ ^ 2 = ‖a‖ ^ 2 - 2 * (⟪a, z⟫_ℂ).re + ‖pa‖ ^ 2 := by
        have h1 := norm_sub_sq (𝕜 := ℂ) a pa
        simp only [hapa, RCLike.re_to_complex] at h1
        exact h1
      linarith
    have hkey : ‖a - pa - (s : ℂ) • qa‖ ^ 2 * ‖a‖ ^ 2 =
        (Complex.normSq (1 - ⟪a, z⟫_ℂ) - (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)) * ‖a‖ ^ 2 := by
      rw [hnum_sq, hs_sq, show ‖qa‖ ^ 2 = ‖z‖ ^ 2 - ‖pa‖ ^ 2 by linarith]
      have hnsq1 : Complex.normSq (1 - ⟪a, z⟫_ℂ) =
          1 - 2 * (⟪a, z⟫_ℂ).re + Complex.normSq ⟪a, z⟫_ℂ := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im]; ring
      rw [hnsq1]; nlinarith [hpa_norm_sq]
    have hnum_eq : ‖a - pa - (s : ℂ) • qa‖ ^ 2 =
        Complex.normSq (1 - ⟪a, z⟫_ℂ) - (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
      mul_right_cancel₀ (pow_ne_zero 2 hna_pos.ne') hkey
    have hpos_prod : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
      mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg a)).mpr (mem_ball_zero_iff.mp ha)))
        (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).mpr (mem_ball_zero_iff.mp hz)))
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hden),
      mul_one, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hnum_eq,
      ← Complex.normSq_eq_norm_sq]
    linarith

theorem differentiableOn_ballMobius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    DifferentiableOn ℂ (ballMobius a) (ball (0 : E) 1) := by
  classical
  have heq : ballMobius a = if a = 0 then id else
      fun z : E ↦
        let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
        let pa : E := (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
        let qa : E := z - pa
        ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa - (s : ℂ) • qa) := by
    ext z; rw [ballMobius_def]; split_ifs <;> rfl
  rw [heq]
  split_ifs with ha0
  · exact differentiableOn_id
  · let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have hinner : Differentiable ℂ (fun z : E ↦ ⟪a, z⟫_ℂ) := (innerSL ℂ a).differentiable
    have hpa : Differentiable ℂ (fun z : E ↦ (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a) :=
      (hinner.mul_const (((‖a‖ ^ 2 : ℝ) : ℂ)⁻¹)).smul_const a
    have hnum : Differentiable ℂ (fun z : E ↦
        a - (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a -
          (s : ℂ) • (z - (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a)) :=
      ((differentiable_const a).sub hpa).sub ((differentiable_id.sub hpa).const_smul (s : ℂ))
    have hinv : DifferentiableOn ℂ (fun z : E ↦ (1 - ⟪a, z⟫_ℂ)⁻¹) (ball (0 : E) 1) :=
      ((differentiable_const (1 : ℂ)).sub hinner).differentiableOn.inv
        (fun z hz ↦ one_sub_inner_ne_zero ha hz)
    exact hinv.smul hnum.differentiableOn

theorem ballMobius_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a z : E} (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    ballMobius a (ballMobius a z) = z := by
  classical
  rw [ballMobius_def a z]
  split_ifs with ha0
  · rw [ballMobius_def a z, ite_eq_left ha0]
  · have hden : 1 - ⟪a, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero ha hz
    have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hna_sq_ne : ((‖a‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hna_pos.ne')
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have hs_sq_real : s ^ 2 = 1 - ‖a‖ ^ 2 := by
      dsimp [s]; rw [Real.sq_sqrt]; nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
    have hs_sq : (s : ℂ) ^ 2 = 1 - ((‖a‖ : ℂ) ^ 2) := by
      have : ((s ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by rw [hs_sq_real]
      simpa using this
    have hs_ne : (s : ℂ) ≠ 0 := fun h0 ↦ by
      have hs0 : s = 0 := Complex.ofReal_eq_zero.mp h0; rw [hs0] at hs_sq_real
      nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
    let pa : E := (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
    let qa : E := z - pa
    let w : E := ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa - (s : ℂ) • qa)
    have hapa : ⟪a, pa⟫_ℂ = ⟪a, z⟫_ℂ := by
      simp only [pa, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      exact div_mul_cancel₀ _ hna_sq_ne
    have haqa : ⟪a, qa⟫_ℂ = 0 := by simp [qa, inner_sub_right, hapa]
    have haw : ⟪a, w⟫_ℂ = (((‖a‖ ^ 2 : ℝ) : ℂ) - ⟪a, z⟫_ℂ) / (1 - ⟪a, z⟫_ℂ) := by
      simp only [w, pa, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow, haqa, mul_zero, sub_zero]
      field_simp [hden, Complex.ofReal_ne_zero.mpr hna_pos.ne']; rfl
    have hden_w : 1 - ⟪a, w⟫_ℂ = (s : ℂ) ^ 2 / (1 - ⟪a, z⟫_ℂ) := by
      rw [haw, hs_sq, Complex.ofReal_pow]; field_simp [hden]; ring
    have hpaw : (⟪a, w⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a = ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa) := by
      have hcoeff : ⟪a, w⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ) =
          (1 - ⟪a, z⟫_ℂ)⁻¹ * (1 - ⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) := by
        rw [haw, Complex.ofReal_pow]; field_simp [hden, hna_sq_ne]
        rw [sub_div, div_self hna_sq_ne]
      rw [hcoeff, mul_smul, sub_smul, one_smul]
    have hqaw : w - (⟪a, w⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a =
        ((1 - ⟪a, z⟫_ℂ)⁻¹) • (-((s : ℂ) • qa)) := by
      rw [hpaw]; simp only [w, ← smul_sub, sub_sub_cancel_left]
    have hnum_w : a - (⟪a, w⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a -
        (s : ℂ) • (w - (⟪a, w⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a) =
        ((s : ℂ) ^ 2 / (1 - ⟪a, z⟫_ℂ)) • (pa + qa) := by
      rw [hqaw, hpaw]
      have h1 : a - ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa) = ((s : ℂ) ^ 2 / (1 - ⟪a, z⟫_ℂ)) • pa := by
        have hpa_a : ((‖a‖ : ℂ) ^ 2) • pa = ⟪a, z⟫_ℂ • a := by
          simp only [pa, smul_smul, Complex.ofReal_pow, mul_div_cancel₀ _ hna_sq_ne]
        calc a - ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa)
            = ((1 - ⟪a, z⟫_ℂ)⁻¹ * (1 - ⟪a, z⟫_ℂ)) • a - ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa) := by
              rw [inv_mul_cancel₀ hden, one_smul]
          _ = ((1 - ⟪a, z⟫_ℂ)⁻¹) • ((1 - ⟪a, z⟫_ℂ) • a - (a - pa)) := by module
          _ = ((1 - ⟪a, z⟫_ℂ)⁻¹) • (pa - ((‖a‖ : ℂ) ^ 2) • pa) := by
              congr 1; rw [sub_smul, one_smul, ← hpa_a]; abel
          _ = ((s : ℂ) ^ 2 / (1 - ⟪a, z⟫_ℂ)) • pa := by
              rw [hs_sq, div_eq_inv_mul, mul_smul, sub_smul, one_smul]
      have h2 : -((s : ℂ) • (((1 - ⟪a, z⟫_ℂ)⁻¹) • (-((s : ℂ) • qa)))) =
          ((s : ℂ) ^ 2 / (1 - ⟪a, z⟫_ℂ)) • qa := by
        simp only [smul_neg, neg_neg, smul_smul]; congr 1; ring
      calc a - ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa) -
            (s : ℂ) • (((1 - ⟪a, z⟫_ℂ)⁻¹) • (-((s : ℂ) • qa)))
          = (a - ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa)) +
              (-((s : ℂ) • (((1 - ⟪a, z⟫_ℂ)⁻¹) • (-((s : ℂ) • qa))))) := by module
        _ = ((s : ℂ) ^ 2 / (1 - ⟪a, z⟫_ℂ)) • (pa + qa) := by rw [h1, h2, ← smul_add]
    rw [ballMobius_def a w, ite_eq_right ha0]
    dsimp only
    rw [hnum_w, hden_w, smul_smul, inv_mul_cancel₀ (div_ne_zero (pow_ne_zero 2 hs_ne) hden),
      one_smul, add_sub_cancel]

/-- The family $\mathfrak{G}^{\mathbb{B}^n}_a$ equals
`imageFamily (ballMobius a) (ballGeodesicsThroughZero E)`. -/
theorem ballGeodesicsThroughInterior_eq_imageFamily {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : E) :
    ballGeodesicsThroughInterior a = imageFamily (ballMobius a) (ballGeodesicsThroughZero E) :=
  rfl

/-- Every biholomorphic automorphism of `ball (0 : E) 1` belonging to `GP(𝔊^{𝔹^n}_0)` is a
unitary linear isometry `U : E ≃ₗᵢ[ℂ] E`. -/
theorem aut_gp_ball_zero_is_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f fInv : E → E}
    (hf : IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughZero E) (ballGeodesicsThroughZero E) f)
    (hInvDiff : DifferentiableOn ℂ fInv (ball (0 : E) 1))
    (hInvMaps : MapsTo fInv (ball (0 : E) 1) (ball (0 : E) 1))
    (hLeftInv : LeftInvOn fInv f (ball (0 : E) 1))
    (hRightInv : RightInvOn fInv f (ball (0 : E) 1)) :
    ∃ U : E ≃ₗᵢ[ℂ] E, EqOn f U (ball (0 : E) 1) := by
  by_cases hsub : Subsingleton E
  · refine ⟨LinearIsometryEquiv.refl ℂ E, fun z _ ↦ Subsingleton.elim _ _⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    let ξ : E := ‖x₀‖⁻¹ • x₀
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx₀),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    obtain ⟨m, P, ⟨hPd, hPh⟩, hPm, heq⟩ := eqOn_homogeneous_of_gp_ball_zero hf
    have hhalf_mem : (1 / 2 : ℂ) • ξ ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hξ, mul_one]; norm_num
    have h0_mem : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
    have hm_ne0 : m ≠ 0 := by
      intro hm0; subst hm0
      have hP_eq : P ((1 / 2 : ℂ) • ξ) = P 0 := by
        calc P ((1 / 2 : ℂ) • ξ) = (1 / 2 : ℂ) ^ 0 • P ξ := hPh _ _
          _ = (0 : ℂ) ^ 0 • P ξ := by simp
          _ = P ((0 : ℂ) • ξ) := (hPh 0 ξ).symm
          _ = P 0 := by simp
      have hinv_eq : (1 / 2 : ℂ) • ξ = 0 := by
        rw [← hLeftInv hhalf_mem, heq hhalf_mem, hP_eq, ← heq h0_mem, hLeftInv h0_mem]
      have hnorm0 := congrArg norm hinv_eq
      rw [norm_smul, hξ, mul_one, norm_zero] at hnorm0; norm_num at hnorm0
    have hm_eq1 : m = 1 := by
      by_contra hm_ne1
      have hm_ge2 : 2 ≤ m := by omega
      let ω : ℂ := (Circle.exp (2 * Real.pi / (m : ℝ)) : ℂ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hω_pow : ω ^ m = 1 := by
        simp only [ω, Circle.coe_exp, ← Complex.exp_nat_mul]
        have hmul : (m : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * I) = 2 * Real.pi * I := by
          push_cast; field_simp [hm_pos.ne']
        rw [hmul, Complex.exp_two_pi_mul_I]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        have harg : Complex.arg ω = Complex.arg (1 : ℂ) := congrArg Complex.arg h1
        rw [Complex.arg_one] at harg
        have hlt_pi : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hm_pos]
          have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge2
          nlinarith [Real.pi_pos]
        have hgt_mpi : -Real.pi < 2 * Real.pi / (m : ℝ) := by
          have : 0 < 2 * Real.pi / (m : ℝ) := by positivity
          linarith [Real.pi_pos]
        dsimp [ω] at harg
        have hmod : toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi / (m : ℝ)) =
            2 * Real.pi / (m : ℝ) := by
          rw [toIocMod_eq_self]; exact ⟨hgt_mpi, by linarith⟩
        rw [Complex.arg_exp_mul_I, hmod] at harg
        have : 0 < 2 * Real.pi / (m : ℝ) := by positivity
        linarith
      let z₂ : E := (ω * (1 / 2 : ℂ)) • ξ
      have hz₂_mem : z₂ ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_mul, Circle.norm_coe, one_mul, hξ, mul_one]
        norm_num
      have hP_eq : P z₂ = P ((1 / 2 : ℂ) • ξ) := by
        rw [show z₂ = ω • ((1 / 2 : ℂ) • ξ) by simp [z₂, smul_smul], hPh, hω_pow, one_smul]
      have hz₂_eq : z₂ = (1 / 2 : ℂ) • ξ := by
        rw [← hLeftInv hz₂_mem, heq hz₂_mem, hP_eq, ← heq hhalf_mem, hLeftInv hhalf_mem]
      have hdiff0 : ((ω - 1) * (1 / 2 : ℂ)) • ξ = 0 := by
        rw [show ((ω - 1) * (1 / 2 : ℂ)) • ξ = z₂ - (1 / 2 : ℂ) • ξ by simp only [z₂]; module,
          hz₂_eq, sub_self]
      have hnorm0 := congrArg norm hdiff0
      rw [norm_smul, norm_mul, hξ, mul_one, norm_zero] at hnorm0
      exact mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hω_ne1)) (by norm_num) hnorm0
    subst hm_eq1
    let L : E →L[ℂ] E := fderiv ℂ P 0
    have hP_eq_L : ∀ z : E, P z = L z := by
      intro z
      have h1 : HasDerivAt (P ∘ fun c : ℂ ↦ c • z) (L z) 0 := by
        have ha : HasFDerivAt P L ((0 : ℂ) • z) := by simpa using (hPd 0).hasFDerivAt
        have hb : HasDerivAt (fun c : ℂ ↦ c • z) ((1 : ℂ) • z) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const z
        simpa using ha.comp_hasDerivAt (0 : ℂ) hb
      have h2 : HasDerivAt (fun c : ℂ ↦ c • P z) (P z) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (P z)
      have hfun : (P ∘ fun c : ℂ ↦ c • z) = (fun c : ℂ ↦ c • P z) := by
        ext c; simp only [Function.comp_apply]; simpa using hPh c z
      rw [hfun] at h1
      exact h2.unique h1
    have hf_eq_L : EqOn f L (ball (0 : E) 1) := fun z hz ↦ by rw [heq hz, hP_eq_L]
    have hf0 : f 0 = 0 := by rw [hf_eq_L h0_mem, map_zero]
    have hfInv0 : fInv 0 = 0 := by
      have h := hLeftInv h0_mem
      rwa [hf0] at h
    let LInv : E →L[ℂ] E := fderiv ℂ fInv 0
    have hLInv_comp_L : LInv.comp L = ContinuousLinearMap.id ℂ E := by
      have hcomp_eq : (id : E → E) =ᶠ[𝓝 (0 : E)] fInv ∘ L := by
        filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
        simp only [Function.comp_apply, id_eq, ← hf_eq_L hz, hLeftInv hz]
      have hInv0 : HasFDerivAt fInv LInv (L 0) := by
        rw [map_zero]
        exact (hInvDiff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasFDerivAt
      have hd_comp : HasFDerivAt (fInv ∘ L) (LInv.comp L) 0 := hInv0.comp 0 L.hasFDerivAt
      exact (hd_comp.congr_of_eventuallyEq hcomp_eq).unique (hasFDerivAt_id 0)
    have hL_comp_LInv : L.comp LInv = ContinuousLinearMap.id ℂ E := by
      have hcomp_eq : (id : E → E) =ᶠ[𝓝 (0 : E)] L ∘ fInv := by
        filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
        simp only [Function.comp_apply, id_eq, ← hf_eq_L (hInvMaps hz), hRightInv hz]
      have hd_comp : HasFDerivAt (L ∘ fInv) (L.comp LInv) 0 := by
        have h1 := (hInvDiff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasFDerivAt
        have h2 : HasFDerivAt L L (fInv 0) := by rw [hfInv0]; exact L.hasFDerivAt
        exact h2.comp 0 h1
      exact (hd_comp.congr_of_eventuallyEq hcomp_eq).unique (hasFDerivAt_id 0)
    have hL_norm : ‖L‖ ≤ 1 := by
      have hmaps_cl : MapsTo (L : E → E) (ball (0 : E) 1) (closedBall (L 0) 1) := by
        intro z hz; rw [map_zero, mem_closedBall_zero_iff, ← hP_eq_L]
        exact (mem_ball_zero_iff.mp (hPm hz)).le
      rw [← L.fderiv]
      exact Complex.norm_fderiv_le_one_of_mapsTo_ball L.differentiableOn hmaps_cl zero_lt_one
    have hLInv_norm : ‖LInv‖ ≤ 1 := by
      have hmaps_cl : MapsTo fInv (ball (0 : E) 1) (closedBall (fInv 0) 1) := by
        intro z hz; rw [hfInv0, mem_closedBall_zero_iff]
        exact (mem_ball_zero_iff.mp (hInvMaps hz)).le
      exact Complex.norm_fderiv_le_one_of_mapsTo_ball hInvDiff hmaps_cl zero_lt_one
    have hnorm_iso : ∀ z : E, ‖L z‖ = ‖z‖ := fun z ↦ le_antisymm
      ((L.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hL_norm))
      (by have hcomp_z := DFunLike.congr_fun hLInv_comp_L z
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp_z
          calc ‖z‖ = ‖LInv (L z)‖ := by rw [hcomp_z]
            _ ≤ ‖LInv‖ * ‖L z‖ := LInv.le_opNorm (L z)
            _ ≤ 1 * ‖L z‖ := mul_le_mul_of_nonneg_right hLInv_norm (norm_nonneg _)
            _ = ‖L z‖ := one_mul _)
    refine ⟨{ L with
      invFun := LInv
      left_inv := fun z ↦ by simpa using DFunLike.congr_fun hLInv_comp_L z
      right_inv := fun z ↦ by simpa using DFunLike.congr_fun hL_comp_LInv z
      norm_map' := hnorm_iso }, hf_eq_L⟩

/-- For interior points `a, b ∈ ball (0 : E) 1`, a self-map `f` of `ball (0 : E) 1` belongs to
`GP(𝔊^{𝔹^n}_a, 𝔊^{𝔹^n}_b)` if and only if `ballMobius b ∘ f ∘ ballMobius a` belongs to
`GP(𝔊^{𝔹^n}_0)`. -/
theorem mem_gp_ball_interior_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : E} (ha : a ∈ ball (0 : E) 1) (hb : b ∈ ball (0 : E) 1)
    {f : E → E} (hfm : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1)) :
    IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughInterior a) (ballGeodesicsThroughInterior b) f ↔
    IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughZero E) (ballGeodesicsThroughZero E)
      (ballMobius b ∘ f ∘ ballMobius a) :=
  isGeodesicPreserving_conj_iff
    (differentiableOn_ballMobius ha) (mapsTo_ball_ballMobius ha)
    (differentiableOn_ballMobius ha) (mapsTo_ball_ballMobius ha)
    (fun _ hz ↦ ballMobius_involutive ha hz)
    (differentiableOn_ballMobius hb)
    (differentiableOn_ballMobius hb) (mapsTo_ball_ballMobius hb)
    (fun _ hz ↦ ballMobius_involutive hb hz) (fun _ hz ↦ ballMobius_involutive hb hz)
    (fun _ hγ ↦ ballGeodesicsThroughZero_subset_ball hγ)
    (fun _ hγ ↦ ballGeodesicsThroughZero_subset_ball hγ)
    hfm

/-- Explicit representation of `f ∈ GP(𝔊^{𝔹^n}_a, 𝔊^{𝔹^n}_b)` for `a, b ∈ ball (0 : E) 1` as
`ballMobius b ∘ P ∘ ballMobius a` on `ball (0 : E) 1`, where `P` is a homogeneous polynomial map
sending `ball (0 : E) 1` into itself. -/
theorem eqOn_mobius_homogeneous_of_gp_ball_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : E} (ha : a ∈ ball (0 : E) 1) (hb : b ∈ ball (0 : E) 1) {f : E → E}
    (hf : IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughInterior a) (ballGeodesicsThroughInterior b) f) :
    ∃ (m : ℕ) (P : E → E),
      IsHomogeneousPolynomialMap m P ∧ MapsTo P (ball (0 : E) 1) (ball (0 : E) 1) ∧
        EqOn f (ballMobius b ∘ P ∘ ballMobius a) (ball (0 : E) 1) := by
  obtain ⟨m, P, hP, hPm, heq⟩ :=
    eqOn_homogeneous_of_gp_ball_zero ((mem_gp_ball_interior_iff ha hb hf.2.1).mp hf)
  refine ⟨m, P, hP, hPm, fun z hz ↦ ?_⟩
  have h1 : ballMobius b (f (ballMobius a (ballMobius a z))) = P (ballMobius a z) :=
    heq (mapsTo_ball_ballMobius ha hz)
  rw [ballMobius_involutive ha hz] at h1
  simp only [Function.comp_apply]
  rw [← h1, ballMobius_involutive hb (hf.2.1 hz)]

/-- Full characterization (**Theorem 1** and **Theorem 15**): for interior points
`a, b ∈ ball (0 : E) 1`, a map `f : E → E` belongs to `GP(𝔊^{𝔹^n}_a, 𝔊^{𝔹^n}_b)` if and only if
it agrees on `ball (0 : E) 1` with `ballMobius b ∘ P ∘ ballMobius a` for some homogeneous
polynomial map `P` sending `ball (0 : E) 1` into itself. -/
theorem mem_gp_ball_interior_homogeneous_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : E} (ha : a ∈ ball (0 : E) 1) (hb : b ∈ ball (0 : E) 1) (f : E → E) :
    IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughInterior a) (ballGeodesicsThroughInterior b) f ↔
    ∃ (m : ℕ) (P : E → E),
      IsHomogeneousPolynomialMap m P ∧ MapsTo P (ball (0 : E) 1) (ball (0 : E) 1) ∧
        EqOn f (ballMobius b ∘ P ∘ ballMobius a) (ball (0 : E) 1) := by
  refine ⟨eqOn_mobius_homogeneous_of_gp_ball_interior ha hb, ?_⟩
  rintro ⟨m, P, hP, hPm, heq⟩
  have hP_gp : IsGeodesicPreserving (ball (0 : E) 1) (ball (0 : E) 1)
      (ballGeodesicsThroughZero E) (ballGeodesicsThroughZero E) P :=
    (mem_gp_ball_zero_iff P).mpr ⟨m, P, hP, hPm, fun _ _ ↦ rfl⟩
  have hfm : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1) := fun z hz ↦ by
    rw [heq hz]
    exact mapsTo_ball_ballMobius hb (hPm (mapsTo_ball_ballMobius ha hz))
  have hconj_eq : EqOn (ballMobius b ∘ f ∘ ballMobius a) P (ball (0 : E) 1) := fun z hz ↦ by
    simp only [Function.comp_apply, heq (mapsTo_ball_ballMobius ha hz),
      ballMobius_involutive ha hz]
    exact ballMobius_involutive hb (hPm hz)
  refine (mem_gp_ball_interior_iff ha hb hfm).mpr ?_
  refine ⟨hP_gp.1.congr hconj_eq, fun z hz ↦ by rw [hconj_eq hz]; exact hPm hz, fun γ₁ hγ₁ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, hsub⟩ := hP_gp.2.2 γ₁ hγ₁
  refine ⟨γ₂, hγ₂, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hconj_eq (ballGeodesicsThroughZero_subset_ball hγ₁ hz)]
  exact hsub ⟨z, hz, rfl⟩

end Papers.arxiv_2509_17814
