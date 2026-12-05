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
public import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Geodesic-Preserving Mappings for Interior Points in the Unit Disc and Planar Domains

Formalization of Section 2 (interior, simply connected, and Jordan boundary cases) of
arXiv:2509.17814:

* `Papers.arxiv_2509_17814.eqOn_monomial_of_mapsTo_realLine`: any holomorphic map on the open
  unit disc sending each Euclidean diameter into a real line through the origin coincides on the
  disc with a monomial $z \mapsto \alpha z^n$.
* `Papers.arxiv_2509_17814.eqOn_monomial_of_gp_disc_zero` and
  `Papers.arxiv_2509_17814.mem_gp_disc_zero_iff`: characterization of
  $GP(\mathfrak{G}^{\mathbb{D}}_0)$ as monomials $z \mapsto \alpha z^n$ with
  $|\alpha| \le 1$ (and $|\alpha| < 1$ when $n = 0$).
* `Papers.arxiv_2509_17814.surjective_gp_disc_zero_iff`: characterization of maps in
  $GP(\mathfrak{G}^{\mathbb{D}}_0)$ sending every diameter onto a diameter as odd rotations
  $z \mapsto \alpha z^{2n+1}$ with $|\alpha| = 1$.
* `Papers.arxiv_2509_17814.aut_gp_disc_zero_is_rotation`: every automorphism in
  $GP(\mathfrak{G}^{\mathbb{D}}_0)$ is a rotation $z \mapsto \alpha z$ with $|\alpha| = 1$.
* `Papers.arxiv_2509_17814.mem_gp_disc_interior_iff`,
  `Papers.arxiv_2509_17814.eqOn_moebius_monomial_of_gp_disc_interior`, and
  `Papers.arxiv_2509_17814.mem_gp_disc_interior_monomial_iff`: characterization of
  $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ for $a, b \in \mathbb{D}$ via
  Möbius conjugation.
* `Papers.arxiv_2509_17814.mem_gp_simplyConnected_iff` and
  `Papers.arxiv_2509_17814.exists_riemannMap_of_simplyConnected`: transfer of
  $GP(\mathfrak{G}^{\Omega}_a)$ to the unit disc via a Riemann map for a simply connected proper
  domain $\Omega \subsetneq \mathbb{C}$.
* `Papers.arxiv_2509_17814.exists_caratheodoryMap_of_isJordanDomain` and
  `Papers.arxiv_2509_17814.mem_gp_jordanDomain_boundary_iff`: Carathéodory boundary homeomorphism
  extension and transfer of $GP(\mathfrak{G}^{\Omega}_a)$ for a boundary point
  $a \in \partial\Omega$ of a Jordan domain `TauCeti.IsJordanDomain Ω`.

## Source correspondence

* Section 2 (`\label{1.1}`, `main__3_.tex:104-123`): `eqOn_monomial_of_mapsTo_realLine`,
  `eqOn_monomial_of_gp_disc_zero`, `mem_gp_disc_zero_iff`.
* Section 2 (`main__3_.tex:127-133`): `surjective_gp_disc_zero_iff`,
  `aut_gp_disc_zero_is_rotation`.
* Section 2 (`\label{4}`, `main__3_.tex:139-146`): `mem_gp_disc_interior_iff`,
  `eqOn_moebius_monomial_of_gp_disc_interior`, `mem_gp_disc_interior_monomial_iff`.
* Section 2 (`main__3_.tex:221-231`): `mem_gp_simplyConnected_iff`,
  `exists_riemannMap_of_simplyConnected`, `exists_caratheodoryMap_of_isJordanDomain`,
  `mem_gp_jordanDomain_boundary_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2509_17814

/-! ### 1. Geodesic-preserving maps through the origin in the unit disc -/

private lemma conj_circle_mul_self (v : Circle) :
    starRingEnd ℂ (v : ℂ) * (v : ℂ) = 1 := by
  rw [mul_comm, Complex.mul_conj]
  norm_cast
  rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]

private lemma taylor_coeff_im_eq_zero_of_mapsTo_realLine {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hreal : ∀ u : Circle, ∃ v : Circle, ∀ z ∈ discDiameter u,
      ∃ t : ℝ, g z = (t : ℂ) * (v : ℂ)) (u : Circle) :
    ∃ v : Circle, ∀ k : ℕ,
      (starRingEnd ℂ (v : ℂ) * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0) *
        (u : ℂ) ^ k).im = 0 := by
  obtain ⟨v, hv⟩ := hreal u
  refine ⟨v, fun k ↦ ?_⟩
  let a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  let c₁ : ℕ → ℂ := fun n ↦ starRingEnd ℂ (v : ℂ) * a n * (u : ℂ) ^ n
  let c₂ : ℕ → ℂ := fun n ↦ ((c₁ n).re : ℂ)
  let φ : ℝ → ℂ := fun r ↦ starRingEnd ℂ (v : ℂ) * g ((u : ℂ) * (r : ℂ))
  have hsum₁ : ∀ r ∈ Ioo (-1 : ℝ) 1, HasSum (fun n : ℕ ↦ (r : ℂ) ^ n * c₁ n) (φ r) := by
    intro r hr
    have hz : (u : ℂ) * (r : ℂ) ∈ ball (0 : ℂ) 1 :=
      discDiameter_subset_ball u ⟨r, hr, rfl⟩
    have ht := Complex.hasSum_taylorSeries_on_ball hg hz
    have ht' : HasSum (fun n : ℕ ↦ a n * ((u : ℂ) * (r : ℂ)) ^ n) (g ((u : ℂ) * (r : ℂ))) := by
      refine ht.congr_fun fun n ↦ ?_
      simp only [a, sub_zero, smul_eq_mul]
      ring
    have hmul := ht'.const_smul (starRingEnd ℂ (v : ℂ))
    refine hmul.congr_fun fun n ↦ ?_
    simp only [c₁, smul_eq_mul, mul_pow]
    ring
  have hφ_real : ∀ r ∈ Ioo (-1 : ℝ) 1, φ r = ((φ r).re : ℂ) := by
    intro r hr
    obtain ⟨t, ht⟩ := hv ((u : ℂ) * (r : ℂ)) ⟨r, hr, rfl⟩
    have hφ_eq : φ r = (t : ℂ) := by
      calc φ r = starRingEnd ℂ (v : ℂ) * ((t : ℂ) * (v : ℂ)) := by simp [φ, ht]
        _ = (starRingEnd ℂ (v : ℂ) * (v : ℂ)) * (t : ℂ) := by ring
        _ = (t : ℂ) := by rw [conj_circle_mul_self, one_mul]
    rw [hφ_eq]
    simp
  have hsum₂ : ∀ r ∈ Ioo (-1 : ℝ) 1, HasSum (fun n : ℕ ↦ (r : ℂ) ^ n * c₂ n) (φ r) := by
    intro r hr
    have hre := Complex.reCLM.hasSum (hsum₁ r hr)
    have hofReal := Complex.ofRealCLM.hasSum hre
    simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply] at hofReal
    rw [← hφ_real r hr] at hofReal
    refine hofReal.congr_fun fun n ↦ ?_
    simp only [c₂, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  let p₁ : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c₁ n)
  let p₂ : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c₂ n)
  have hfps₁ : HasFPowerSeriesAt φ p₁ 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    simpa [p₁, FormalMultilinearSeries.coeff, real_smul, zero_add] using hsum₁ r hr
  have hfps₂ : HasFPowerSeriesAt φ p₂ 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    simpa [p₂, FormalMultilinearSeries.coeff, real_smul, zero_add] using hsum₂ r hr
  have hp_eq := hfps₁.eq_formalMultilinearSeries hfps₂
  have hk_eq : c₁ k = c₂ k := by
    have := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℂ ↦ p.coeff k) hp_eq
    simpa [p₁, p₂, FormalMultilinearSeries.coeff] using this
  have him : (c₁ k).im = (c₂ k).im := congrArg Complex.im hk_eq
  simpa [c₂, c₁, a] using him

/-- A holomorphic function on the open unit disc that maps every Euclidean diameter into a real
line through the origin coincides on the disc with a monomial `z ↦ α * z ^ n`. -/
theorem eqOn_monomial_of_mapsTo_realLine {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hreal : ∀ u : Circle, ∃ v : Circle, ∀ z ∈ discDiameter u,
      ∃ t : ℝ, g z = (t : ℂ) * (v : ℂ)) :
    ∃ (α : ℂ) (n : ℕ), EqOn g (fun z ↦ α * z ^ n) (ball (0 : ℂ) 1) := by
  classical
  let a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0
  by_cases hall : ∀ k : ℕ, a k = 0
  · refine ⟨0, 0, fun z hz ↦ ?_⟩
    have hsum := Complex.hasSum_taylorSeries_on_ball hg hz
    have hzero : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k g 0)
        0 := by
      convert hasSum_zero with k
      have hk : a k = 0 := hall k
      simp only [a, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at hk
      rcases hk with hfact | hder
      · exact absurd hfact (Nat.factorial_ne_zero k)
      · simp [hder]
    simpa using hsum.unique hzero
  · push Not at hall
    let m : ℕ := Nat.find hall
    have hm : a m ≠ 0 := Nat.find_spec hall
    have hlt : ∀ k < m, a k = 0 := fun k hk ↦ by
      by_contra hne
      exact Nat.find_min hall hk hne
    have hunique : ∀ l : ℕ, l ≠ m → a l = 0 := by
      intro l hlm
      by_contra hl
      have hml : m < l := lt_of_le_of_ne (not_lt.mp fun h ↦ hl (hlt l h)) hlm.symm
      let d : ℕ := l - m
      have hd : 1 ≤ d := by omega
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      obtain ⟨v₁, hv₁⟩ := taylor_coeff_im_eq_zero_of_mapsTo_realLine hg hreal 1
      have him₁_m : (starRingEnd ℂ (v₁ : ℂ) * a m).im = 0 := by
        simpa [a] using hv₁ m
      have him₁_l : (starRingEnd ℂ (v₁ : ℂ) * a l).im = 0 := by
        simpa [a] using hv₁ l
      have hv₁_ne : starRingEnd ℂ (v₁ : ℂ) ≠ 0 := star_ne_zero.mpr (Circle.coe_ne_zero v₁)
      have hratio_real : (a l / a m).im = 0 := by
        have h1 : starRingEnd ℂ (v₁ : ℂ) * a m = ((starRingEnd ℂ (v₁ : ℂ) * a m).re : ℂ) :=
          (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him₁_m)).symm
        have h2 : starRingEnd ℂ (v₁ : ℂ) * a l = ((starRingEnd ℂ (v₁ : ℂ) * a l).re : ℂ) :=
          (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him₁_l)).symm
        have hdiv : a l / a m = (starRingEnd ℂ (v₁ : ℂ) * a l) / (starRingEnd ℂ (v₁ : ℂ) * a m) :=
          (mul_div_mul_left (a l) (a m) hv₁_ne).symm
        rw [hdiv, h1, h2]
        norm_cast
      let u : Circle := Circle.exp (Real.pi / (2 * (d : ℝ)))
      have hu_pow : (u : ℂ) ^ d = I := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul]
        have harg : (d : ℂ) * (↑(Real.pi / (2 * (d : ℝ))) * I) = (Real.pi / 2 : ℂ) * I := by
          push_cast
          have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hd_c]
        rw [harg, Complex.exp_pi_div_two_mul_I]
      obtain ⟨v₂, hv₂⟩ := taylor_coeff_im_eq_zero_of_mapsTo_realLine hg hreal u
      have him₂_m : (starRingEnd ℂ (v₂ : ℂ) * a m * (u : ℂ) ^ m).im = 0 := by
        simpa [a] using hv₂ m
      have him₂_l : (starRingEnd ℂ (v₂ : ℂ) * a l * (u : ℂ) ^ l).im = 0 := by
        simpa [a] using hv₂ l
      have hv₂_ne : starRingEnd ℂ (v₂ : ℂ) ≠ 0 := star_ne_zero.mpr (Circle.coe_ne_zero v₂)
      have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
      have hratio₂_real : ((a l / a m) * I).im = 0 := by
        have h1 : starRingEnd ℂ (v₂ : ℂ) * a m * (u : ℂ) ^ m =
            ((starRingEnd ℂ (v₂ : ℂ) * a m * (u : ℂ) ^ m).re : ℂ) :=
          (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him₂_m)).symm
        have h2 : starRingEnd ℂ (v₂ : ℂ) * a l * (u : ℂ) ^ l =
            ((starRingEnd ℂ (v₂ : ℂ) * a l * (u : ℂ) ^ l).re : ℂ) :=
          (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him₂_l)).symm
        have hl_split : (u : ℂ) ^ l = (u : ℂ) ^ m * (u : ℂ) ^ d := by
          rw [← pow_add]
          congr 1
          omega
        have hdiv : (a l / a m) * I =
            (starRingEnd ℂ (v₂ : ℂ) * a l * (u : ℂ) ^ l) /
              (starRingEnd ℂ (v₂ : ℂ) * a m * (u : ℂ) ^ m) := by
          rw [hl_split, hu_pow]
          field_simp [hv₂_ne, hm, pow_ne_zero m hu_ne]
        rw [hdiv, h1, h2]
        norm_cast
      have hratio_zero : a l / a m = 0 := by
        apply Complex.ext
        · simpa using hratio₂_real
        · exact hratio_real
      exact div_ne_zero hl hm hratio_zero
    refine ⟨a m, m, fun z hz ↦ ?_⟩
    have hsum := Complex.hasSum_taylorSeries_on_ball hg hz
    have hsingle : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k g 0)
        (a m * z ^ m) := by
      convert hasSum_single m (fun k hkm ↦ ?_) using 1
      · simp only [a, sub_zero, smul_eq_mul]
        ring
      · have hk : a k = 0 := hunique k hkm
        simp only [a, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at hk
        rcases hk with hfact | hder
        · exact absurd hfact (Nat.factorial_ne_zero k)
        · simp [hder]
    exact hsum.unique hsingle

/-- **Theorem 4 (forward direction)**: every geodesic-preserving self-map of
$\mathfrak{G}^{\mathbb{D}}_0$ is a monomial $z \mapsto \alpha z^n$ with
$\alpha \in \bar{\mathbb{D}}$ and $|\alpha| < 1$ when $n = 0$. -/
theorem eqOn_monomial_of_gp_disc_zero {f : ℂ → ℂ}
    (hf : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 0) (discGeodesicsThrough 0) f) :
    ∃ (α : ℂ) (n : ℕ), (n = 0 → ‖α‖ < 1) ∧ ‖α‖ ≤ 1 ∧
      EqOn f (fun z ↦ α * z ^ n) (ball (0 : ℂ) 1) := by
  have hreal : ∀ u : Circle, ∃ v : Circle, ∀ z ∈ discDiameter u,
      ∃ t : ℝ, f z = (t : ℂ) * (v : ℂ) := by
    intro u
    obtain ⟨γ₂, hγ₂, hsub⟩ :=
      hf.2.2 (discDiameter u) ((mem_discGeodesicsThrough_zero_iff _).mpr ⟨u, rfl⟩)
    obtain ⟨v, rfl⟩ := (mem_discGeodesicsThrough_zero_iff γ₂).mp hγ₂
    refine ⟨v, fun z hz ↦ ?_⟩
    obtain ⟨t, -, ht⟩ := hsub ⟨z, hz, rfl⟩
    exact ⟨t, ht.trans (mul_comm _ _)⟩
  obtain ⟨α, n, heq⟩ := eqOn_monomial_of_mapsTo_realLine hf.1 hreal
  refine ⟨α, n, fun hn0 ↦ ?_, ?_, heq⟩
  · have h0 : f 0 = α := by
      rw [heq (mem_ball_self zero_lt_one), hn0]
      simp
    rw [← h0]
    exact mem_ball_zero_iff.mp (hf.2.1 (mem_ball_self zero_lt_one))
  · rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : f 0 = α := by
        rw [heq (mem_ball_self zero_lt_one)]
        simp
      rw [← h0]
      exact (mem_ball_zero_iff.mp (hf.2.1 (mem_ball_self zero_lt_one))).le
    · have hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ‖α‖ * r ^ n ≤ 1 := by
        intro r hr
        have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
          exact hr.2
        have hf_lt : ‖f (r : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hf.2.1 hmem)
        rw [heq hmem, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr.1] at hf_lt
        exact hf_lt.le
      have htend : Tendsto (fun r : ℝ ↦ ‖α‖ * r ^ n) (𝓝[<] 1) (𝓝 (‖α‖ * (1 : ℝ) ^ n)) :=
        ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
      rw [one_pow, mul_one] at htend
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hbound r hr

/-- **Theorem 4**: a map $f : \mathbb{C} \to \mathbb{C}$ belongs to
$GP(\mathfrak{G}^{\mathbb{D}}_0)$ if and only if $f(z) = \alpha z^n$ on $\mathbb{D}$ for some
$\alpha \in \mathbb{C}$ and $n \in \mathbb{N}$ with $|\alpha| \le 1$ (and $|\alpha| < 1$ if
$n = 0$). -/
theorem mem_gp_disc_zero_iff (f : ℂ → ℂ) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 0) (discGeodesicsThrough 0) f ↔
      ∃ (α : ℂ) (n : ℕ), (n = 0 → ‖α‖ < 1) ∧ ‖α‖ ≤ 1 ∧
        EqOn f (fun z ↦ α * z ^ n) (ball (0 : ℂ) 1) := by
  refine ⟨eqOn_monomial_of_gp_disc_zero, ?_⟩
  rintro ⟨α, n, hα0, hα1, heq⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ((differentiable_const α).mul (differentiable_id.pow n)).differentiableOn.congr
      (fun z hz ↦ heq hz)
  · intro z hz
    rw [mem_ball_zero_iff, heq hz, norm_mul, norm_pow]
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hα0 rfl
    · have hzn : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) hn0
      calc ‖α‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n := by gcongr
        _ < 1 := by simpa using hzn
  · intro γ₁ hγ₁
    obtain ⟨u, rfl⟩ := (mem_discGeodesicsThrough_zero_iff γ₁).mp hγ₁
    rcases eq_or_ne α 0 with rfl | hα_ne
    · refine ⟨discDiameter 1, (mem_discGeodesicsThrough_zero_iff _).mpr ⟨1, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [heq (discDiameter_subset_ball u hz)]
      simpa using zero_mem_discDiameter 1
    · have hprod_ne : α * (u : ℂ) ^ n ≠ 0 :=
        mul_ne_zero hα_ne (pow_ne_zero n (Circle.coe_ne_zero u))
      have hnorm_prod : ‖α * (u : ℂ) ^ n‖ = ‖α‖ := by
        simp [norm_pow, Circle.norm_coe]
      let v : Circle := ⟨(α * (u : ℂ) ^ n) / ‖α * (u : ℂ) ^ n‖,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
            div_self (norm_ne_zero_iff.mpr hprod_ne)])⟩
      refine ⟨discDiameter v, (mem_discGeodesicsThrough_zero_iff _).mpr ⟨v, rfl⟩, ?_⟩
      rintro _ ⟨z, ⟨r, hr, rfl⟩, rfl⟩
      have hz_ball : (u : ℂ) * (r : ℂ) ∈ ball (0 : ℂ) 1 :=
        discDiameter_subset_ball u ⟨r, hr, rfl⟩
      rw [heq hz_ball]
      have hrad_abs : |‖α‖ * r ^ n| < 1 := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg α), abs_pow]
        rcases eq_or_ne n 0 with rfl | hn0
        · simpa using hα0 rfl
        · have hrn : |r| ^ n < 1 := pow_lt_one₀ (abs_nonneg r) (abs_lt.mpr hr) hn0
          calc ‖α‖ * |r| ^ n ≤ 1 * |r| ^ n := by gcongr
            _ < 1 := by simpa using hrn
      refine ⟨‖α‖ * r ^ n, abs_lt.mp hrad_abs, ?_⟩
      have hα_pos : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hα_ne
      simp only [v, hnorm_prod, mul_pow]
      push_cast
      field_simp [hα_pos]

private lemma odd_pow_bijOn_Ioo (n : ℕ) :
    BijOn (fun r : ℝ ↦ r ^ (2 * n + 1)) (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) := by
  have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
  have hmono : StrictMono (fun r : ℝ ↦ r ^ (2 * n + 1)) := hodd.strictMono_pow
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, fun _ _ _ _ hxy ↦ hmono.injective hxy, fun s hs ↦ ?_⟩
  · calc (-1 : ℝ) = (-1 : ℝ) ^ (2 * n + 1) := (hodd.neg_one_pow).symm
      _ < r ^ (2 * n + 1) := hmono hr.1
  · calc r ^ (2 * n + 1) < (1 : ℝ) ^ (2 * n + 1) := hmono hr.2
      _ = 1 := one_pow _
  · by_cases hs0 : 0 ≤ s
    · let p : ℝ := ((2 * n + 1 : ℕ) : ℝ)⁻¹
      have hp : 0 < p := inv_pos.mpr (by positivity)
      refine ⟨s ^ p, ⟨?_, ?_⟩, ?_⟩
      · exact lt_of_lt_of_le (by norm_num) (Real.rpow_nonneg hs0 p)
      · exact Real.rpow_lt_one hs0 hs.2 hp
      · dsimp only
        rw [← Real.rpow_natCast (s ^ p), ← Real.rpow_mul hs0]
        have hmul : p * ((2 * n + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
        rw [hmul, Real.rpow_one]
    · push Not at hs0
      have hneg_pos : 0 < -s := neg_pos.mpr hs0
      let p : ℝ := ((2 * n + 1 : ℕ) : ℝ)⁻¹
      have hp : 0 < p := inv_pos.mpr (by positivity)
      refine ⟨-((-s) ^ p), ⟨?_, ?_⟩, ?_⟩
      · rw [neg_lt_neg_iff]
        exact Real.rpow_lt_one hneg_pos.le (by linarith [hs.1]) hp
      · exact lt_trans (neg_lt_zero.mpr (Real.rpow_pos_of_pos hneg_pos p)) zero_lt_one
      · dsimp only
        rw [hodd.neg_pow, ← Real.rpow_natCast ((-s) ^ p), ← Real.rpow_mul hneg_pos.le]
        have hmul : p * ((2 * n + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
        rw [hmul, Real.rpow_one, neg_neg]

/-- **Corollary 5**: holomorphic self-maps of $\mathbb{D}$ that send every diameter *onto* a
diameter are precisely the odd-degree rotations $z \mapsto \alpha z^{2n+1}$ with $|\alpha| = 1$. -/
theorem surjective_gp_disc_zero_iff (f : ℂ → ℂ) :
    (DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ∀ γ₁ ∈ discGeodesicsThrough 0, ∃ γ₂ ∈ discGeodesicsThrough 0, f '' γ₁ = γ₂) ↔
      ∃ (α : ℂ) (n : ℕ), ‖α‖ = 1 ∧ EqOn f (fun z ↦ α * z ^ (2 * n + 1)) (ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨hfd, hfm, hsurj⟩
    have hgp : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough 0) (discGeodesicsThrough 0) f :=
      ⟨hfd, hfm, fun γ₁ hγ₁ ↦ let ⟨γ₂, hγ₂, heq⟩ := hsurj γ₁ hγ₁; ⟨γ₂, hγ₂, heq.subset⟩⟩
    obtain ⟨α, m, -, hα1, heq⟩ := eqOn_monomial_of_gp_disc_zero hgp
    obtain ⟨γ₂, hγ₂, himg⟩ :=
      hsurj (discDiameter 1) ((mem_discGeodesicsThrough_zero_iff _).mpr ⟨1, rfl⟩)
    obtain ⟨v, rfl⟩ := (mem_discGeodesicsThrough_zero_iff γ₂).mp hγ₂
    have hm_ne : m ≠ 0 := by
      rintro rfl
      have h1 : (v : ℂ) * ((1 / 2 : ℝ) : ℂ) ∈ f '' discDiameter 1 := by
        rw [himg]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have h2 : (v : ℂ) * ((-(1 / 2) : ℝ) : ℂ) ∈ f '' discDiameter 1 := by
        rw [himg]
        exact ⟨-(1 / 2), ⟨by norm_num, by norm_num⟩, rfl⟩
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := h1
      obtain ⟨z₂, hz₂, hz₂_eq⟩ := h2
      rw [heq (discDiameter_subset_ball 1 hz₁)] at hz₁_eq
      rw [heq (discDiameter_subset_ball 1 hz₂)] at hz₂_eq
      simp only [pow_zero, mul_one] at hz₁_eq hz₂_eq
      have heq_v : (v : ℂ) * ((1 / 2 : ℝ) : ℂ) = (v : ℂ) * ((-(1 / 2) : ℝ) : ℂ) :=
        hz₁_eq.symm.trans hz₂_eq
      have hv_ne : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
      have : (1 / 2 : ℂ) = -(1 / 2 : ℂ) := mul_left_cancel₀ hv_ne (by simpa using heq_v)
      norm_num at this
    have hα_norm : ‖α‖ = 1 := by
      refine le_antisymm hα1 (not_lt.mp fun hlt ↦ ?_)
      let t : ℝ := (‖α‖ + 1) / 2
      have ht_pos : 0 < t := by dsimp only [t]; linarith [norm_nonneg α]
      have ht : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by dsimp only [t]; linarith⟩
      have hmem : (v : ℂ) * (t : ℂ) ∈ f '' discDiameter 1 := by
        rw [himg]
        exact ⟨t, ht, rfl⟩
      obtain ⟨z, hz, hz_eq⟩ := hmem
      have hz_ball := discDiameter_subset_ball 1 hz
      have hnorm_eq : ‖f z‖ = ‖(v : ℂ) * (t : ℂ)‖ := congrArg norm hz_eq
      rw [heq hz_ball, norm_mul, norm_pow, norm_mul, Circle.norm_coe, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] at hnorm_eq
      have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz_ball).le
      have hle : ‖α‖ * ‖z‖ ^ m ≤ ‖α‖ := mul_le_of_le_one_right (norm_nonneg α) hzm
      dsimp only [t] at hnorm_eq
      linarith
    have hodd : Odd m := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, rfl⟩
      have hpos_mem : (v : ℂ) * ((1 / 2 : ℝ) : ℂ) ∈ f '' discDiameter 1 := by
        rw [himg]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hneg_mem : (v : ℂ) * ((-(1 / 2) : ℝ) : ℂ) ∈ f '' discDiameter 1 := by
        rw [himg]
        exact ⟨-(1 / 2), ⟨by norm_num, by norm_num⟩, rfl⟩
      have hnonneg : ∀ w ∈ f '' discDiameter 1, 0 ≤ (starRingEnd ℂ α * w).re := by
        rintro _ ⟨z, ⟨r, hr, rfl⟩, rfl⟩
        have hz_ball : (1 : Circle) * (r : ℂ) ∈ ball (0 : ℂ) 1 :=
          discDiameter_subset_ball 1 ⟨r, hr, rfl⟩
        rw [heq hz_ball]
        simp only [Circle.coe_one, one_mul, ← Complex.ofReal_pow, ← mul_assoc, Complex.conj_mul']
        have hsq : ‖α‖ ^ 2 = 1 := by rw [hα_norm, one_pow]
        rw [hsq]
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re, ← two_mul, pow_mul]
        exact pow_nonneg (sq_nonneg r) k
      have h1 := hnonneg _ hpos_mem
      have h2 := hnonneg _ hneg_mem
      have him_zero : (starRingEnd ℂ α * (v : ℂ)).re = 0 := by
        have h1' : (starRingEnd ℂ α * ((v : ℂ) * ((1 / 2 : ℝ) : ℂ))).re =
            (1 / 2 : ℝ) * (starRingEnd ℂ α * (v : ℂ)).re := by
          have : starRingEnd ℂ α * ((v : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
              ((1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ α * (v : ℂ)) := by ring
          rw [this, Complex.re_ofReal_mul]
        have h2' : (starRingEnd ℂ α * ((v : ℂ) * ((-(1 / 2) : ℝ) : ℂ))).re =
            -(1 / 2 : ℝ) * (starRingEnd ℂ α * (v : ℂ)).re := by
          have : starRingEnd ℂ α * ((v : ℂ) * ((-(1 / 2) : ℝ) : ℂ)) =
              ((-(1 / 2) : ℝ) : ℂ) * (starRingEnd ℂ α * (v : ℂ)) := by ring
          rw [this, Complex.re_ofReal_mul]
        linarith
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := hpos_mem
      have hz₀_ball := discDiameter_subset_ball 1 hz₀
      have hmul_eq : starRingEnd ℂ α * f z₀ = starRingEnd ℂ α * ((v : ℂ) * ((1 / 2 : ℝ) : ℂ)) :=
        congrArg (starRingEnd ℂ α * ·) hz₀_eq
      rcases hz₀ with ⟨r₀, hr₀, rfl⟩
      rw [heq hz₀_ball] at hmul_eq
      simp only [Circle.coe_one, one_mul, ← Complex.ofReal_pow, ← mul_assoc, Complex.conj_mul']
        at hmul_eq
      have hsq : ‖α‖ ^ 2 = 1 := by rw [hα_norm, one_pow]
      rw [hsq] at hmul_eq
      have hre_eq := congrArg Complex.re hmul_eq
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re] at hre_eq
      have h1' : (starRingEnd ℂ α * ((v : ℂ) * ((1 / 2 : ℝ) : ℂ))).re =
          (1 / 2 : ℝ) * (starRingEnd ℂ α * (v : ℂ)).re := by
        have : starRingEnd ℂ α * ((v : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
            ((1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ α * (v : ℂ)) := by ring
        rw [this, Complex.re_ofReal_mul]
      have hassoc : (starRingEnd ℂ α * (v : ℂ) * ((1 / 2 : ℝ) : ℂ)).re =
          (starRingEnd ℂ α * ((v : ℂ) * ((1 / 2 : ℝ) : ℂ))).re := by
        rw [mul_assoc]
      rw [hassoc, h1', him_zero, mul_zero, ← two_mul, pow_mul] at hre_eq
      have hrk0 : r₀ ^ 2 = 0 := by
        by_contra hr0
        exact pow_ne_zero k hr0 hre_eq
      have hf_zero : f ((1 : Circle) * (r₀ : ℂ)) = 0 := by
        rw [heq hz₀_ball]
        simp only [Circle.coe_one, one_mul, ← Complex.ofReal_pow, ← two_mul, pow_mul, hrk0,
          zero_pow (show k ≠ 0 by omega), Complex.ofReal_zero, mul_zero]
      rw [hf_zero] at hz₀_eq
      have hv_ne : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
      exact mul_ne_zero hv_ne (by norm_num) hz₀_eq.symm
    obtain ⟨n, rfl⟩ := hodd
    exact ⟨α, n, hα_norm, heq⟩
  · rintro ⟨α, n, hα, heq⟩
    have hgp : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough 0) (discGeodesicsThrough 0) f :=
      (mem_gp_disc_zero_iff f).mpr ⟨α, 2 * n + 1, fun h ↦ by omega, hα.le, heq⟩
    refine ⟨hgp.1, hgp.2.1, fun γ₁ hγ₁ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (mem_discGeodesicsThrough_zero_iff γ₁).mp hγ₁
    let v : Circle := ⟨α * (u : ℂ) ^ (2 * n + 1),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_mul, norm_pow, hα, Circle.norm_coe, one_pow, mul_one])⟩
    refine ⟨discDiameter v, (mem_discGeodesicsThrough_zero_iff _).mpr ⟨v, rfl⟩, ?_⟩
    ext w
    simp only [mem_image, discDiameter_def, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hz_ball : (u : ℂ) * (r : ℂ) ∈ ball (0 : ℂ) 1 :=
        discDiameter_subset_ball u ⟨r, hr, rfl⟩
      rw [heq hz_ball]
      refine ⟨r ^ (2 * n + 1), (odd_pow_bijOn_Ioo n).mapsTo hr, ?_⟩
      simp only [v, mul_pow]
      push_cast
      ring
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (odd_pow_bijOn_Ioo n).surjOn hs
      have hz_ball : (u : ℂ) * (r : ℂ) ∈ ball (0 : ℂ) 1 :=
        discDiameter_subset_ball u ⟨r, hr, rfl⟩
      refine ⟨(u : ℂ) * (r : ℂ), ⟨r, hr, rfl⟩, ?_⟩
      rw [heq hz_ball]
      simp only [v, mul_pow]
      push_cast
      ring

/-- **Corollary 6**: any biholomorphic automorphism $f \in GP(\mathfrak{G}^{\mathbb{D}}_0)$ is a
rotation $z \mapsto \alpha z$ with $|\alpha| = 1$. -/
theorem aut_gp_disc_zero_is_rotation {f fInv : ℂ → ℂ}
    (hf : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 0) (discGeodesicsThrough 0) f)
    (hfInvd : DifferentiableOn ℂ fInv (ball (0 : ℂ) 1))
    (hfInvm : MapsTo fInv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hL : LeftInvOn fInv f (ball (0 : ℂ) 1)) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ EqOn f (fun z ↦ α * z) (ball (0 : ℂ) 1) := by
  obtain ⟨α, n, -, hα1, heq⟩ := eqOn_monomial_of_gp_disc_zero hf
  have hinj : InjOn f (ball (0 : ℂ) 1) := hL.injOn
  have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hn1 : n = 1 := by
    by_contra hn_ne
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0eq : f 0 = f (1 / 2) := by
        rw [heq (mem_ball_self zero_lt_one), heq h12]
        simp
      have : (0 : ℂ) = 1 / 2 := hinj (mem_ball_self zero_lt_one) h12 h0eq
      norm_num at this
    · have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let ζ : Circle := Circle.exp (2 * Real.pi / (n : ℝ))
      have hζ_pow : (ζ : ℂ) ^ n = 1 := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul]
        have harg : (n : ℂ) * (↑(2 * Real.pi / (n : ℝ)) * I) = (2 * Real.pi : ℂ) * I := by
          push_cast
          field_simp [hn_pos.ne']
        rw [harg, Complex.exp_two_pi_mul_I]
      have hζ_ne : (ζ : ℂ) ≠ 1 := by
        rw [Circle.coe_exp, ne_eq, Complex.exp_eq_one_iff]
        rintro ⟨k, hk⟩
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, add_zero, mul_zero, Complex.intCast_re, Complex.intCast_im]
          at him
        norm_num at him
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hk_eq : (k : ℝ) * (n : ℝ) = 1 := by
          field_simp [hn_pos.ne', hpi] at him
          linarith [him]
        have hk_int : k * (n : ℤ) = 1 := by exact_mod_cast hk_eq
        have hdvd : (n : ℤ) ∣ 1 := ⟨k, by linarith⟩
        have hn_le : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
        omega
      let z₂ : ℂ := (1 / 2 : ℂ) * (ζ : ℂ)
      have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
        norm_num
      have hfeq : f (1 / 2) = f z₂ := by
        rw [heq h12, heq hz₂]
        simp only [z₂, mul_pow, hζ_pow, mul_one]
      have hz_eq : (1 / 2 : ℂ) = z₂ := hinj h12 hz₂ hfeq
      have : (ζ : ℂ) = 1 := mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
        (by simpa [z₂] using hz_eq.symm)
      exact hζ_ne this
  subst hn1
  have heq₁ : EqOn f (fun z ↦ α * z) (ball (0 : ℂ) 1) := by
    intro z hz
    simpa using heq hz
  have hf0 : f 0 = 0 := by
    rw [heq₁ (mem_ball_self zero_lt_one)]
    simp
  have hfInv0 : fInv 0 = 0 := by
    have := hL (mem_ball_self zero_lt_one)
    rwa [hf0] at this
  have hf_maps_cl : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) 1) := by
    rw [hf0]
    exact hf.2.1.mono_right ball_subset_closedBall
  have hfInv_maps_cl : MapsTo fInv (ball (0 : ℂ) 1) (closedBall (fInv 0) 1) := by
    rw [hfInv0]
    exact hfInvm.mono_right ball_subset_closedBall
  have hd_f_le : ‖deriv f 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hf.1 hf_maps_cl zero_lt_one
  have hd_inv_le : ‖deriv fInv 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hfInvd hfInv_maps_cl zero_lt_one
  have hcomp_eq : fInv ∘ f =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hL hz
  have hderiv_comp : deriv (fInv ∘ f) 0 = 1 := by
    rw [hcomp_eq.deriv_eq, deriv_id]
  have hf_diff0 : DifferentiableAt ℂ f 0 :=
    hf.1.differentiableAt (ball_mem_nhds 0 zero_lt_one)
  have hball_f0 : ball (0 : ℂ) 1 ∈ 𝓝 (f 0) := by
    rw [hf0]
    exact ball_mem_nhds 0 zero_lt_one
  have hfInv_diff0 : DifferentiableAt ℂ fInv (f 0) :=
    hfInvd.differentiableAt hball_f0
  rw [deriv_comp 0 hfInv_diff0 hf_diff0, hf0] at hderiv_comp
  have hprod_norm : ‖deriv fInv 0‖ * ‖deriv f 0‖ = 1 := by
    rw [← norm_mul, hderiv_comp, norm_one]
  have hd_f_ge : 1 ≤ ‖deriv f 0‖ := by
    nlinarith [norm_nonneg (deriv fInv 0), norm_nonneg (deriv f 0)]
  have hderiv_f : deriv f 0 = α := by
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ α * z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      exact heq₁ hz
    rw [hev.deriv_eq]
    simp
  refine ⟨α, ?_, heq₁⟩
  rw [← hderiv_f]
  exact le_antisymm hd_f_le hd_f_ge

/-! ### 2. Geodesic-preserving maps between interior points of the unit disc -/

/-- **Theorem 7 (conjugation characterization)**: for interior points $a, b \in \mathbb{D}$,
$f \in GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ if and only if
$f(\mathbb{D}) \subseteq \mathbb{D}$ and $M_b^{-1} \circ f \circ M_a \in
GP(\mathfrak{G}^{\mathbb{D}}_0)$. -/
theorem mem_gp_disc_interior_iff {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (f : ℂ → ℂ) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) f ↔
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough 0) (discGeodesicsThrough 0)
        (discMoebiusInv b ∘ f ∘ discMoebius a) := by
  rw [discGeodesicsThrough_interior ha, discGeodesicsThrough_interior hb]
  refine ⟨fun hf ↦ ⟨hf.2.1, ?_⟩, fun ⟨hfm, hconj⟩ ↦ ?_⟩
  · exact (isGeodesicPreserving_conj_iff
      (differentiableOn_discMoebius ha) (mapsTo_ball_discMoebius ha)
      (differentiableOn_discMoebiusInv ha) (mapsTo_ball_discMoebiusInv ha)
      (rightInvOn_discMoebius ha)
      (differentiableOn_discMoebius hb)
      (differentiableOn_discMoebiusInv hb) (mapsTo_ball_discMoebiusInv hb)
      (leftInvOn_discMoebius hb) (rightInvOn_discMoebius hb)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      hf.2.1).mp hf
  · exact (isGeodesicPreserving_conj_iff
      (differentiableOn_discMoebius ha) (mapsTo_ball_discMoebius ha)
      (differentiableOn_discMoebiusInv ha) (mapsTo_ball_discMoebiusInv ha)
      (rightInvOn_discMoebius ha)
      (differentiableOn_discMoebius hb)
      (differentiableOn_discMoebiusInv hb) (mapsTo_ball_discMoebiusInv hb)
      (leftInvOn_discMoebius hb) (rightInvOn_discMoebius hb)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      hfm).mpr hconj

/-- **Theorem 7 (forward explicit form)**: for $a, b \in \mathbb{D}$, every
$f \in GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ has the form
$f(z) = M_b(\alpha (M_a^{-1}(z))^n)$ on $\mathbb{D}$. -/
theorem eqOn_moebius_monomial_of_gp_disc_interior {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) f) :
    ∃ (α : ℂ) (n : ℕ), (n = 0 → ‖α‖ < 1) ∧ ‖α‖ ≤ 1 ∧
      EqOn f (fun z ↦ discMoebius b (α * (discMoebiusInv a z) ^ n)) (ball (0 : ℂ) 1) := by
  have hconj := ((mem_gp_disc_interior_iff ha hb f).mp hf).2
  obtain ⟨α, n, hα0, hα1, heq⟩ := eqOn_monomial_of_gp_disc_zero hconj
  refine ⟨α, n, hα0, hα1, fun z hz ↦ ?_⟩
  have hinv_mem : discMoebiusInv a z ∈ ball (0 : ℂ) 1 := mapsTo_ball_discMoebiusInv ha hz
  have hstep : discMoebiusInv b (f (discMoebius a (discMoebiusInv a z))) =
      α * (discMoebiusInv a z) ^ n := heq hinv_mem
  rw [rightInvOn_discMoebius ha hz] at hstep
  calc f z = discMoebius b (discMoebiusInv b (f z)) :=
        (rightInvOn_discMoebius hb (hf.2.1 hz)).symm
    _ = discMoebius b (α * (discMoebiusInv a z) ^ n) := congrArg (discMoebius b) hstep

/-- **Theorem 7 (full equivalence)**: for $a, b \in \mathbb{D}$,
$f \in GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ if and only if
$f(z) = M_b(\alpha (M_a^{-1}(z))^n)$ on $\mathbb{D}$ with $|\alpha| \le 1$ (and $|\alpha| < 1$
when $n = 0$). -/
theorem mem_gp_disc_interior_monomial_iff {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (f : ℂ → ℂ) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) f ↔
      ∃ (α : ℂ) (n : ℕ), (n = 0 → ‖α‖ < 1) ∧ ‖α‖ ≤ 1 ∧
        EqOn f (fun z ↦ discMoebius b (α * (discMoebiusInv a z) ^ n)) (ball (0 : ℂ) 1) := by
  refine ⟨eqOn_moebius_monomial_of_gp_disc_interior ha hb, ?_⟩
  rintro ⟨α, n, hα0, hα1, heq⟩
  have hmono : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 0) (discGeodesicsThrough 0) (fun w ↦ α * w ^ n) :=
    (mem_gp_disc_zero_iff _).mpr ⟨α, n, hα0, hα1, fun _ _ ↦ rfl⟩
  have hfm : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [heq hz]
    exact mapsTo_ball_discMoebius hb (hmono.2.1 (mapsTo_ball_discMoebiusInv ha hz))
  have hconj_eq : EqOn (discMoebiusInv b ∘ f ∘ discMoebius a) (fun w ↦ α * w ^ n)
      (ball (0 : ℂ) 1) := by
    intro w hw
    simp only [Function.comp_apply, heq (mapsTo_ball_discMoebius ha hw),
      leftInvOn_discMoebius ha hw]
    exact leftInvOn_discMoebius hb (hmono.2.1 hw)
  refine (mem_gp_disc_interior_iff ha hb f).mpr ⟨hfm, ?_⟩
  refine ⟨hmono.1.congr fun w hw ↦ hconj_eq hw, ?_, ?_⟩
  · intro w hw
    rw [hconj_eq hw]
    exact hmono.2.1 hw
  · intro γ₁ hγ₁
    obtain ⟨γ₂, hγ₂, hsub⟩ := hmono.2.2 γ₁ hγ₁
    refine ⟨γ₂, hγ₂, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hconj_eq (discGeodesicsThrough_subset_ball 0 hγ₁ hw)]
    exact hsub ⟨w, hw, rfl⟩

/-! ### 3. Transfer to simply connected and Jordan planar domains -/

/-- **Theorem 10**: for a biholomorphism $F : \mathbb{D} \leftrightarrow \Omega$ onto a planar
domain $\Omega$ and an interior point $a \in \Omega$, $f$ preserves
$F(\mathfrak{G}^{\mathbb{D}}_{F^{-1}(a)})$ on $\Omega$ if and only if $f(\Omega) \subseteq \Omega$
and $F^{-1} \circ f \circ F \in GP(\mathfrak{G}^{\mathbb{D}}_{F^{-1}(a)})$. -/
theorem mem_gp_simplyConnected_iff {Ω : Set ℂ} {F FInv : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hFm : MapsTo F (ball (0 : ℂ) 1) Ω)
    (hFInvd : DifferentiableOn ℂ FInv Ω) (hFInvm : MapsTo FInv Ω (ball (0 : ℂ) 1))
    (hFL : LeftInvOn FInv F (ball (0 : ℂ) 1)) (hFR : RightInvOn FInv F Ω)
    (a : ℂ) (f : ℂ → ℂ) :
    IsGeodesicPreserving Ω Ω
      (imageFamily F (discGeodesicsThrough (FInv a)))
      (imageFamily F (discGeodesicsThrough (FInv a))) f ↔
      MapsTo f Ω Ω ∧
      IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough (FInv a)) (discGeodesicsThrough (FInv a))
        (FInv ∘ f ∘ F) := by
  refine ⟨fun hf ↦ ⟨hf.2.1, ?_⟩, fun ⟨hfm, hconj⟩ ↦ ?_⟩
  · exact (isGeodesicPreserving_conj_iff hFd hFm hFInvd hFInvm hFR hFd hFInvd hFInvm hFL hFR
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball (FInv a) hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball (FInv a) hγ)
      hf.2.1).mp hf
  · exact (isGeodesicPreserving_conj_iff hFd hFm hFInvd hFInvm hFR hFd hFInvd hFInvm hFL hFR
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball (FInv a) hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball (FInv a) hγ)
      hfm).mpr hconj

/-- Existence of a Riemann map biholomorphism $F : \mathbb{D} \leftrightarrow \Omega$ for any
nonempty simply connected open proper subset $\Omega \subsetneq \mathbb{C}$. -/
theorem exists_riemannMap_of_simplyConnected {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω) (hΩ : Ω ≠ univ) :
    ∃ F FInv : ℂ → ℂ,
      DifferentiableOn ℂ F (ball (0 : ℂ) 1) ∧ MapsTo F (ball (0 : ℂ) 1) Ω ∧
      DifferentiableOn ℂ FInv Ω ∧ MapsTo FInv Ω (ball (0 : ℂ) 1) ∧
      LeftInvOn FInv F (ball (0 : ℂ) 1) ∧ RightInvOn FInv F Ω := by
  obtain ⟨FInv, hbij, hFInvd, hFd, hL, hR⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩc hΩ
  have hbijSymm : BijOn (Function.invFunOn FInv Ω) (ball (0 : ℂ) 1) Ω :=
    BijOn.symm hbij.invOn_invFunOn.symm hbij
  exact ⟨Function.invFunOn FInv Ω, FInv, hFd, hbijSymm.mapsTo, hFInvd, hbij.mapsTo, hR, hL⟩

/-- Carathéodory boundary correspondence for a Jordan domain `TauCeti.IsJordanDomain Ω`: there
exists a biholomorphism $F : \mathbb{D} \leftrightarrow \Omega$ extending to a homeomorphism
$e : \overline{\mathbb{D}} \simeq_t \overline{\Omega}$ mapping $\partial\mathbb{D}$ onto
$\partial\Omega$. -/
theorem exists_caratheodoryMap_of_isJordanDomain {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω) :
    ∃ (F FInv : ℂ → ℂ) (e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ F (ball (0 : ℂ) 1) ∧ BijOn F (ball (0 : ℂ) 1) Ω ∧
      DifferentiableOn ℂ FInv Ω ∧ MapsTo FInv Ω (ball (0 : ℂ) 1) ∧
      LeftInvOn FInv F (ball (0 : ℂ) 1) ∧ RightInvOn FInv F Ω ∧
      (∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = F z) ∧
      ∀ (a : ℂ) (ha : a ∈ frontier Ω),
        ((e.symm ⟨a, frontier_subset_closure ha⟩ : closedBall (0 : ℂ) 1) : ℂ) ∈
          sphere (0 : ℂ) 1 := by
  obtain ⟨F, hFc, hFd, hbij, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      hΩ.isOpen hΩ.isConnected hΩ.isBounded hΩ.isJordanCurve_frontier
  let FInv : ℂ → ℂ := Function.invFunOn F (ball (0 : ℂ) 1)
  have hFInvd : DifferentiableOn ℂ FInv Ω := by
    have hinv := DifferentiableOn.invFunOn hFd isOpen_ball hbij.injOn
    rwa [hbij.image_eq] at hinv
  have hbijInv : BijOn FInv Ω (ball (0 : ℂ) 1) :=
    hbij.invOn_invFunOn.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo
  have hfr_eq : F '' sphere (0 : ℂ) 1 = frontier Ω := by
    have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
    have hfr_ball : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
    have h := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hFd hbij.injOn
      (by rwa [hcl]) (fun _ _ ↦ rfl)
    rwa [hfr_ball, hbij.image_eq] at h
  refine ⟨F, FInv, e, hFc, hFd, hbij, hFInvd, hbijInv.mapsTo,
    hbij.invOn_invFunOn.1, hbij.invOn_invFunOn.2, he, fun a ha ↦ ?_⟩
  rw [← hfr_eq] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  have hmem_fr : F u ∈ frontier Ω := by
    rw [← hfr_eq]
    exact ⟨u, hu, rfl⟩
  have heu : e ⟨u, sphere_subset_closedBall hu⟩ = ⟨F u, frontier_subset_closure hmem_fr⟩ :=
    Subtype.ext (he ⟨u, sphere_subset_closedBall hu⟩)
  have hsymm : e.symm ⟨F u, frontier_subset_closure hmem_fr⟩ =
      ⟨u, sphere_subset_closedBall hu⟩ :=
    (Homeomorph.symm_apply_eq e).mpr heu.symm
  rw [hsymm]
  exact hu

/-- **Theorem 11**: for a domain $\Omega \subset \mathbb{C}$, a biholomorphism
$F : \mathbb{D} \leftrightarrow \Omega$ with boundary homeomorphism
$e : \overline{\mathbb{D}} \simeq_t \overline{\Omega}$, and a boundary point
$a \in \partial\Omega$ with preimage $a_0 = e^{-1}(a)$, $f$ preserves
$F(\mathfrak{G}^{\mathbb{D}}_{a_0})$ on $\Omega$ if and only if $f(\Omega) \subseteq \Omega$ and
$F^{-1} \circ f \circ F \in GP(\mathfrak{G}^{\mathbb{D}}_{a_0})$. -/
theorem mem_gp_jordanDomain_boundary_iff {Ω : Set ℂ}
    {F FInv : ℂ → ℂ} (e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hFm : MapsTo F (ball (0 : ℂ) 1) Ω)
    (hFInvd : DifferentiableOn ℂ FInv Ω) (hFInvm : MapsTo FInv Ω (ball (0 : ℂ) 1))
    (hFL : LeftInvOn FInv F (ball (0 : ℂ) 1)) (hFR : RightInvOn FInv F Ω)
    {a : ℂ} (ha : a ∈ frontier Ω) (f : ℂ → ℂ) :
    let a₀ : ℂ := ((e.symm ⟨a, frontier_subset_closure ha⟩ : closedBall (0 : ℂ) 1) : ℂ)
    IsGeodesicPreserving Ω Ω
      (imageFamily F (discGeodesicsThrough a₀))
      (imageFamily F (discGeodesicsThrough a₀)) f ↔
      MapsTo f Ω Ω ∧
      IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough a₀) (discGeodesicsThrough a₀)
        (FInv ∘ f ∘ F) := by
  intro a₀
  refine ⟨fun hf ↦ ⟨hf.2.1, ?_⟩, fun ⟨hfm, hconj⟩ ↦ ?_⟩
  · exact (isGeodesicPreserving_conj_iff hFd hFm hFInvd hFInvm hFR hFd hFInvd hFInvm hFL hFR
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball a₀ hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball a₀ hγ)
      hf.2.1).mp hf
  · exact (isGeodesicPreserving_conj_iff hFd hFm hFInvd hFInvm hFR hFd hFInvd hFInvm hFL hFR
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball a₀ hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball a₀ hγ)
      hfm).mpr hconj

end Papers.arxiv_2509_17814
