module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19713.Contours
public import TauCeti.Analysis.Contour.Residue.Basic
import PaperLib.Geometry.EuclideanConeSurface.EllipticResidue
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Seed Integral Identity for 2d $\mathcal{N}=(0,2)$ $SU(2)$ SQCD

This module proves the four-flavor $SU(2)$ elliptic-genus seed integral identity
(`\eqref{decorationequation}`, `main.tex:101–107`) on `IsPositivePoleCycle` contours.

1. **Four-term theta residue identity**: `fourTerm_theta_residue_identity`, proved via the
   elliptic-function nonexistence of a single simple pole on a complex torus
   (`Complex.not_exists_periodic_single_simple_pole`), Liouville's theorem, and dense extension off
   the countable locus $a_i^2 = q^k$.
2. **Residue evaluation and Eq. (1)**: `residue_seedIntegrand_div`, `decoration_equation`, and
   `decoration_equation_of_constraint` evaluate
   `eulerSqHalf q * normContourInt (seedIntegrand q a) C` for any separating cycle `C`
   (`IsPositivePoleCycle q a C`) using
   `TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous`.

## Main declarations

* `Papers.arxiv_2510_19713.fourTerm_theta_residue_identity`
* `Papers.arxiv_2510_19713.residue_seedIntegrand_div`
* `Papers.arxiv_2510_19713.decoration_equation`
* `Papers.arxiv_2510_19713.decoration_equation_of_constraint`

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`), Section 1, lines 101–107:
  `fourTerm_theta_residue_identity`, `residue_seedIntegrand_div`,
  `decoration_equation`, `decoration_equation_of_constraint`.

## Formalization Notes

None in this module; the contour $\oint$ in `\eqref{decorationequation}` is realized by
`IsPositivePoleCycle` (witnessed by `annulusCycle` and `fourCircleCycle` in `Contours.lean`), and
Eq. (1) holds without needing a separate constraint beyond `hk : ∏ i : Fin 4, a i = k ^ 4`.
-/

public section

open Complex Filter Topology Metric Set

namespace Papers.arxiv_2510_19713

/-! ### Four-term theta residue identity (elliptic-function and dense-extension proof) -/

section FourTermIdentity

private lemma analyticAt_qTheta_inv_sq {q u : ℂ} (hq1 : ‖q‖ < 1) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.qTheta q (z⁻¹ ^ 2)) u := by
  have hf : AnalyticAt ℂ (TauCeti.qTheta q) (u⁻¹ ^ 2) :=
    (TauCeti.differentiableOn_qTheta hq1).analyticAt
      (isOpen_compl_singleton.mem_nhds (pow_ne_zero 2 (inv_ne_zero hu)))
  have harg : AnalyticAt ℂ (fun z : ℂ ↦ z⁻¹ ^ 2) u :=
    ((analyticAt_id (𝕜 := ℂ)).inv hu).pow 2
  exact AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ z⁻¹ ^ 2) hf harg

private lemma one_le_nat_cast_meromorphicOrderAt {f : ℂ → ℂ} {b : ℂ}
    (hf : AnalyticAt ℂ f b) (hf0 : f b = 0) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt f b := by
  rw [hf.meromorphicOrderAt_eq]
  have hne : analyticOrderAt f b ≠ 0 := hf.analyticOrderAt_ne_zero.mpr hf0
  cases hx : analyticOrderAt f b with
  | top => simp
  | coe n =>
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by simpa [hx] using hne)
    simp only [ENat.map_natCast]
    exact_mod_cast hn

private lemma im_log_div_two_pi_I_pos {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    0 < (Complex.log q / (2 * (Real.pi : ℂ) * Complex.I)).im := by
  have him : (Complex.log q / (2 * (Real.pi : ℂ) * Complex.I)).im =
      -Real.log ‖q‖ / (2 * Real.pi) := by
    rw [Complex.div_im,
      show Complex.normSq (2 * (Real.pi : ℂ) * Complex.I) = (2 * Real.pi) ^ 2 by
        rw [Complex.normSq_apply]; simp; ring]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    simp [Complex.log_re]
    field_simp [hpi]
  rw [him]
  exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hq0) hq1)) (by positivity)

private lemma exists_const_of_differentiable_doublyPeriodic (τ : UpperHalfPlane) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hper1 : ∀ z, f (z + 1) = f z)
    (hperτ : ∀ z, f (z + (τ : ℂ)) = f z) (z₁ z₂ : ℂ) : f z₁ = f z₂ := by
  let K : Set ℂ :=
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hImg : Bornology.IsBounded (f '' K) := (hK.image hf.continuous).isBounded
  have hrange : Set.range f ⊆ f '' K := by
    rintro _ ⟨z, rfl⟩
    let t : ℝ := z.im / τ.im
    let s : ℝ := z.re - t * τ.re
    have hz_eq : z = (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [s]
      · simp [t, div_mul_cancel₀ _ τ.im_pos.ne']
    let s' : ℝ := Int.fract s
    let t' : ℝ := Int.fract t
    let z' : ℂ := (s' : ℂ) + (t' : ℂ) * (τ : ℂ)
    have hz'_mem : z' ∈ K :=
      ⟨(s', t'), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩, rfl⟩
    have hper_int1 : ∀ (m : ℤ) (w : ℂ), f (w + (m : ℂ)) = f w := by
      have hp : Function.Periodic f 1 := hper1
      intro m w
      simpa using hp.int_mul m w
    have hper_intτ : ∀ (n : ℤ) (w : ℂ), f (w + (n : ℂ) * (τ : ℂ)) = f w := by
      have hp : Function.Periodic f (τ : ℂ) := hperτ
      intro n w
      simpa [zsmul_eq_mul] using hp.zsmul n w
    have hfz : f z = f z' := by
      have hs_eq : (s : ℂ) = (s' : ℂ) + (⌊s⌋ : ℂ) := by
        exact_mod_cast (by linarith [Int.floor_add_fract s] : s = s' + (⌊s⌋ : ℝ))
      have ht_eq : (t : ℂ) = (t' : ℂ) + (⌊t⌋ : ℂ) := by
        exact_mod_cast (by linarith [Int.floor_add_fract t] : t = t' + (⌊t⌋ : ℝ))
      have hdecomp : z = (z' + (⌊t⌋ : ℂ) * (τ : ℂ)) + (⌊s⌋ : ℂ) := by
        rw [hz_eq, hs_eq, ht_eq]
        dsimp only [z']
        ring
      rw [hdecomp, hper_int1, hper_intτ]
    exact ⟨z', hz'_mem, hfz.symm⟩
  exact hf.apply_eq_apply_of_bounded (hImg.subset hrange) z₁ z₂

private noncomputable def threeTermPoleTerm (q b c d z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * TauCeti.qTheta q (c * d) * TauCeti.qTheta q (c * z) *
    TauCeti.qTheta q (d * z) * TauCeti.qTheta q (b⁻¹ ^ 2) /
    (TauCeti.qTheta q (c * b⁻¹) * TauCeti.qTheta q (d * b⁻¹) *
      TauCeti.qTheta q (b⁻¹ * z))

private noncomputable def threeTermBaseTerm (q a0 a1 a2 z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * TauCeti.qTheta q (a0 * a1) * TauCeti.qTheta q (a0 * a2) *
    TauCeti.qTheta q (a1 * a2) * TauCeti.qTheta q (z⁻¹ ^ 2) /
    (TauCeti.qTheta q (a0 * z⁻¹) * TauCeti.qTheta q (a1 * z⁻¹) *
      TauCeti.qTheta q (a2 * z⁻¹))

private lemma threeTermBaseTerm_swap01 (q a0 a1 a2 z : ℂ) :
    threeTermBaseTerm q a1 a0 a2 z = threeTermBaseTerm q a0 a1 a2 z := by
  dsimp only [threeTermBaseTerm]
  rw [mul_comm a1 a0]
  ring

private lemma threeTermBaseTerm_swap02 (q a0 a1 a2 z : ℂ) :
    threeTermBaseTerm q a2 a0 a1 z = threeTermBaseTerm q a0 a1 a2 z := by
  dsimp only [threeTermBaseTerm]
  rw [mul_comm a2 a0, mul_comm a2 a1]
  ring

private lemma threeTermPoleTerm_q_mul {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {b c d z : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hz : z ≠ 0) :
    threeTermPoleTerm q b c d (q * z) =
      -(b * c * d * z)⁻¹ * threeTermPoleTerm q b c d z := by
  dsimp only [threeTermPoleTerm]
  rw [show c * (q * z) = q * (c * z) by ring,
    show d * (q * z) = q * (d * z) by ring,
    show b⁻¹ * (q * z) = q * (b⁻¹ * z) by ring,
    TauCeti.qTheta_mul_left hq1 hq0 (mul_ne_zero hc hz),
    TauCeti.qTheta_mul_left hq1 hq0 (mul_ne_zero hd hz),
    TauCeti.qTheta_mul_left hq1 hq0 (mul_ne_zero (inv_ne_zero hb) hz)]
  field_simp [hb, hc, hd, hz]

private lemma threeTermBaseTerm_q_mul {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a0 a1 a2 z : ℂ} (ha0 : a0 ≠ 0) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hz : z ≠ 0) :
    threeTermBaseTerm q a0 a1 a2 (q * z) =
      -(a0 * a1 * a2 * z)⁻¹ * threeTermBaseTerm q a0 a1 a2 z := by
  dsimp only [threeTermBaseTerm]
  rw [qTheta_inv_sq_mul_q hq0 hq1 hz,
    show a0 * (q * z)⁻¹ = q⁻¹ * (a0 * z⁻¹) by rw [mul_inv]; ring,
    show a1 * (q * z)⁻¹ = q⁻¹ * (a1 * z⁻¹) by rw [mul_inv]; ring,
    show a2 * (q * z)⁻¹ = q⁻¹ * (a2 * z⁻¹) by rw [mul_inv]; ring,
    qTheta_q_mul_inv hq0 hq1 (mul_ne_zero ha0 (inv_ne_zero hz)),
    qTheta_q_mul_inv hq0 hq1 (mul_ne_zero ha1 (inv_ne_zero hz)),
    qTheta_q_mul_inv hq0 hq1 (mul_ne_zero ha2 (inv_ne_zero hz))]
  have hz4 : z ^ (-4 : ℤ) = (z⁻¹) ^ 4 := by
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have hq3 : q ^ (-3 : ℤ) = (q⁻¹) ^ 3 := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [hz4, hq3]
  field_simp [ha0, ha1, ha2, hq0, hz]

private lemma threeTermPoleTerm_meromorphicAt {q : ℂ} (hq1 : ‖q‖ < 1)
    {b c d u : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) :
    MeromorphicAt (threeTermPoleTerm q b c d) u :=
  ((((analyticAt_const.mul (analyticAt_qTheta_mul hq1 hc hu)).mul
    (analyticAt_qTheta_mul hq1 hd hu)).mul analyticAt_const).meromorphicAt).div
    (analyticAt_const.mul (analyticAt_qTheta_mul hq1 (inv_ne_zero hb) hu)).meromorphicAt

private lemma threeTermBaseTerm_meromorphicAt {q : ℂ} (hq1 : ‖q‖ < 1)
    {a0 a1 a2 u : ℂ} (ha0 : a0 ≠ 0) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hu : u ≠ 0) :
    MeromorphicAt (threeTermBaseTerm q a0 a1 a2) u :=
  (analyticAt_const.mul (analyticAt_qTheta_inv_sq hq1 hu)).meromorphicAt.div
    (((analyticAt_qTheta_mul_inv hq1 ha0 hu).mul
      (analyticAt_qTheta_mul_inv hq1 ha1 hu)).mul
      (analyticAt_qTheta_mul_inv hq1 ha2 hu)).meromorphicAt

private lemma threeTermPoleTerm_analyticAt {q : ℂ} (hq1 : ‖q‖ < 1)
    {b c d u : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (hcb : ∀ k : ℤ, c ≠ b * q ^ k) (hdb : ∀ k : ℤ, d ≠ b * q ^ k)
    (hub : ∀ k : ℤ, u ≠ b * q ^ k) :
    AnalyticAt ℂ (threeTermPoleTerm q b c d) u := by
  have hd1 : TauCeti.qTheta q (c * b⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hcb k (by rw [← hk]; field_simp [hb])
  have hd2 : TauCeti.qTheta q (d * b⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hdb k (by rw [← hk]; field_simp [hb])
  have hd3 : TauCeti.qTheta q (b⁻¹ * u) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hub k (by rw [← hk]; field_simp [hb])
  exact (((analyticAt_const.mul (analyticAt_qTheta_mul hq1 hc hu)).mul
    (analyticAt_qTheta_mul hq1 hd hu)).mul analyticAt_const).div
    (analyticAt_const.mul (analyticAt_qTheta_mul hq1 (inv_ne_zero hb) hu))
    (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)

private lemma threeTermBaseTerm_analyticAt {q : ℂ} (hq1 : ‖q‖ < 1)
    {a0 a1 a2 u : ℂ} (ha0 : a0 ≠ 0) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hu : u ≠ 0)
    (h0 : ∀ k : ℤ, u ≠ q ^ k * a0) (h1 : ∀ k : ℤ, u ≠ q ^ k * a1)
    (h2 : ∀ k : ℤ, u ≠ q ^ k * a2) :
    AnalyticAt ℂ (threeTermBaseTerm q a0 a1 a2) u := by
  have hd0 : TauCeti.qTheta q (a0 * u⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ h0 (-k) (by rw [zpow_neg, ← hk]; field_simp [hu])
  have hd1 : TauCeti.qTheta q (a1 * u⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ h1 (-k) (by rw [zpow_neg, ← hk]; field_simp [hu])
  have hd2 : TauCeti.qTheta q (a2 * u⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ h2 (-k) (by rw [zpow_neg, ← hk]; field_simp [hu])
  exact (analyticAt_const.mul (analyticAt_qTheta_inv_sq hq1 hu)).div
    (((analyticAt_qTheta_mul_inv hq1 ha0 hu).mul
      (analyticAt_qTheta_mul_inv hq1 ha1 hu)).mul
      (analyticAt_qTheta_mul_inv hq1 ha2 hu))
    (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)

private lemma meromorphicOrderAt_pair_pole_cancel {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {b c d : ℂ} (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hbc_sep : ∀ k : ℤ, b ≠ c * q ^ k) (hbd_sep : ∀ k : ℤ, b ≠ d * q ^ k) :
    0 ≤ meromorphicOrderAt
      (fun z ↦ threeTermBaseTerm q b c d z + threeTermPoleTerm q b c d z) b := by
  have hcb_ne : TauCeti.qTheta q (c * b⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hbc_sep (-k) (by rw [zpow_neg, ← hk]; field_simp [hb0])
  have hdb_ne : TauCeti.qTheta q (d * b⁻¹) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hbd_sep (-k) (by rw [zpow_neg, ← hk]; field_simp [hb0])
  let num : ℂ → ℂ := fun z ↦
    (1 / 2 : ℂ) * TauCeti.qTheta q (c * d) * TauCeti.qTheta q (c * z) *
      TauCeti.qTheta q (d * z) * TauCeti.qTheta q (b⁻¹ ^ 2) /
      (TauCeti.qTheta q (c * b⁻¹) * TauCeti.qTheta q (d * b⁻¹)) -
    z * b⁻¹ * ((1 / 2 : ℂ) * TauCeti.qTheta q (b * c) * TauCeti.qTheta q (b * d) *
      TauCeti.qTheta q (c * d) * TauCeti.qTheta q (z⁻¹ ^ 2) /
      (TauCeti.qTheta q (c * z⁻¹) * TauCeti.qTheta q (d * z⁻¹)))
  have hnum_an : AnalyticAt ℂ num b := by
    have hden1 : AnalyticAt ℂ (fun z ↦ TauCeti.qTheta q (c * z⁻¹) * TauCeti.qTheta q (d * z⁻¹)) b :=
      (analyticAt_qTheta_mul_inv hq1 hc0 hb0).mul (analyticAt_qTheta_mul_inv hq1 hd0 hb0)
    have hden1_ne : TauCeti.qTheta q (c * b⁻¹) * TauCeti.qTheta q (d * b⁻¹) ≠ 0 :=
      mul_ne_zero hcb_ne hdb_ne
    have hf1 : AnalyticAt ℂ (fun z ↦ (1 / 2 : ℂ) * TauCeti.qTheta q (c * d) *
        TauCeti.qTheta q (c * z) * TauCeti.qTheta q (d * z) * TauCeti.qTheta q (b⁻¹ ^ 2) /
        (TauCeti.qTheta q (c * b⁻¹) * TauCeti.qTheta q (d * b⁻¹))) b :=
      (((analyticAt_const.mul (analyticAt_qTheta_mul hq1 hc0 hb0)).mul
        (analyticAt_qTheta_mul hq1 hd0 hb0)).mul analyticAt_const).div analyticAt_const hden1_ne
    have hf2 : AnalyticAt ℂ (fun z ↦ z * b⁻¹ *
        ((1 / 2 : ℂ) * TauCeti.qTheta q (b * c) * TauCeti.qTheta q (b * d) *
          TauCeti.qTheta q (c * d) * TauCeti.qTheta q (z⁻¹ ^ 2) /
          (TauCeti.qTheta q (c * z⁻¹) * TauCeti.qTheta q (d * z⁻¹)))) b :=
      (analyticAt_id.mul analyticAt_const).mul
        ((analyticAt_const.mul (analyticAt_qTheta_inv_sq hq1 hb0)).div hden1 hden1_ne)
    exact hf1.sub hf2
  have hnum_zero : num b = 0 := by
    dsimp only [num]
    rw [mul_inv_cancel₀ hb0, one_mul, mul_comm c b, mul_comm d b]
    field_simp [hcb_ne, hdb_ne]
    ring
  have heq : (fun z ↦ threeTermBaseTerm q b c d z + threeTermPoleTerm q b c d z) =ᶠ[𝓝[≠] b]
      fun z ↦ num z / TauCeti.qTheta q (b⁻¹ * z) := by
    have hnb : ∀ᶠ z in 𝓝[≠] b, z ≠ 0 := nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hb0)
    filter_upwards [hnb] with z (hz : z ≠ 0)
    have hflip : TauCeti.qTheta q (b * z⁻¹) = -(b * z⁻¹) * TauCeti.qTheta q (b⁻¹ * z) := by
      have h := TauCeti.qTheta_inv_right q (mul_ne_zero (inv_ne_zero hb0) hz)
      rw [mul_inv, inv_inv] at h
      exact h
    dsimp only [threeTermBaseTerm, threeTermPoleTerm, num]
    rw [hflip]
    have hbz : -(b * z⁻¹) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb0 (inv_ne_zero hz))
    field_simp [hb0, hz]
    ring
  have hden_an : AnalyticAt ℂ (fun z ↦ TauCeti.qTheta q (b⁻¹ * z)) b :=
    analyticAt_qTheta_mul hq1 (inv_ne_zero hb0) hb0
  have hden_0 : TauCeti.qTheta q (b⁻¹ * b) = 0 := by rw [inv_mul_cancel₀ hb0, TauCeti.qTheta_one]
  have hden_d : deriv (fun z ↦ TauCeti.qTheta q (b⁻¹ * z)) b ≠ 0 :=
    deriv_qTheta_mul_ne_zero_of_eq_zpow hq0 hq1 (inv_ne_zero hb0) hb0 0
      (by rw [inv_mul_cancel₀ hb0, zpow_zero])
  rw [meromorphicOrderAt_congr heq,
    TauCeti.Contour.meromorphicOrderAt_div_of_zero_deriv_ne_zero hnum_an.meromorphicAt
      hden_an hden_0 hden_d]
  have hnum_ord := one_le_nat_cast_meromorphicOrderAt hnum_an hnum_zero
  cases ho : meromorphicOrderAt num b with
  | top => simp
  | coe m =>
    rw [ho] at hnum_ord
    have hm : (1 : ℤ) ≤ m := WithTop.coe_le_coe.mp hnum_ord
    change (0 : WithTop ℤ) ≤ ((m - 1 : ℤ) : WithTop ℤ)
    exact WithTop.coe_nonneg.mpr (by omega)

private lemma meromorphicOrderAt_comp_exp_nonneg_pair {D : ℂ → ℂ}
    (hD_mero : ∀ u ≠ 0, MeromorphicAt D u) (hD_nonneg : ∀ u ≠ 0, 0 ≤ meromorphicOrderAt D u)
    (w : ℂ) :
    MeromorphicAt (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) w ∧
      0 ≤ meromorphicOrderAt (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) w := by
  let U : Set ℂ := {0}ᶜ
  have hgOn : MeromorphicOn D U := fun u hu ↦ hD_mero u hu
  let gNF := toMeromorphicNFOn D U
  let u : ℂ := cexp (2 * (Real.pi : ℂ) * Complex.I * w)
  have hu : u ∈ U := Complex.exp_ne_zero _
  have hgnf_at : AnalyticAt ℂ gNF u :=
    ((meromorphicNFOn_toMeromorphicNFOn D U hu).meromorphicOrderAt_nonneg_iff_analyticAt).mp
      (by rw [meromorphicOrderAt_toMeromorphicNFOn hgOn hu]; exact hD_nonneg u hu)
  have hexp_an : AnalyticAt ℂ (fun x : ℂ ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x)) w :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hcomp_an : AnalyticAt ℂ (fun x ↦ gNF (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) w :=
    AnalyticAt.comp (g := gNF) (f := fun x : ℂ ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x))
      hgnf_at hexp_an
  have hshift : Tendsto (fun x : ℂ ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x)) (𝓝[≠] w)
      (𝓝[≠] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun x : ℂ ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x) := by fun_prop
      exact (hc.tendsto w).mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1)] with x hx hne heq
      rw [Set.mem_singleton_iff] at heq
      dsimp only [u] at heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨k, hk⟩ := heq
      have hdiff : x - w = (k : ℂ) := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by
        linear_combination hk)
      rw [Metric.mem_ball, dist_eq_norm, hdiff, Complex.norm_intCast] at hx
      have hk0 : k = 0 := by
        have hltz : |k| < 1 := by exact_mod_cast hx
        have ⟨h1, h2⟩ := abs_lt.mp hltz
        omega
      rw [hk0, Int.cast_zero, sub_eq_zero] at hdiff
      exact hne hdiff
  have heq : (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) =ᶠ[𝓝[≠] w]
      fun x ↦ gNF (cexp (2 * (Real.pi : ℂ) * Complex.I * x)) := by
    filter_upwards [hshift.eventually (hgOn.toMeromorphicNFOn_eq_self_on_nhdsNE hu)] with x hx
    exact hx.symm
  exact ⟨hcomp_an.meromorphicAt.congr heq.symm,
    by rw [meromorphicOrderAt_congr heq]; exact hcomp_an.meromorphicOrderAt_nonneg⟩

private lemma erase_term_eq_poleTerm {q b c d a3 P : ℂ}
    (hbc : TauCeti.qTheta q (b * c) ≠ 0) (hbd : TauCeti.qTheta q (b * d) ≠ 0)
    (hba3 : TauCeti.qTheta q (b * a3) ≠ 0) (hcd : TauCeti.qTheta q (c * d) ≠ 0)
    (hca3 : TauCeti.qTheta q (c * a3) ≠ 0) (hda3 : TauCeti.qTheta q (d * a3) ≠ 0)
    (hP : P = TauCeti.qTheta q (b * c) * TauCeti.qTheta q (b * d) *
      TauCeti.qTheta q (b * a3) * TauCeti.qTheta q (c * d) *
      TauCeti.qTheta q (c * a3) * TauCeti.qTheta q (d * a3)) :
    TauCeti.qTheta q (b ^ (-2 : ℤ)) /
      (thetaShiftPm q c b * thetaShiftPm q d b * thetaShiftPm q a3 b) =
      2 * (threeTermPoleTerm q b c d a3 / P) := by
  have hpow : b ^ (-2 : ℤ) = b⁻¹ ^ 2 := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [hpow, thetaShiftPm_def, thetaShiftPm_def, thetaShiftPm_def, threeTermPoleTerm, hP,
    mul_comm c b, mul_comm d b, mul_comm a3 b, mul_comm b⁻¹ a3]
  field_simp [hbc, hbd, hba3, hcd, hca3, hda3]

private def FourTermEq (q : ℂ) (a : Fin 4 → ℂ) : Prop :=
  (1 / 2 : ℂ) * ∑ m : Fin 4, TauCeti.qTheta q (a m ^ (-2 : ℤ)) /
      ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) (a m) =
    TauCeti.qTheta q (q / ∏ i : Fin 4, a i) /
      (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (a 0 * a 2) *
        TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
        TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (a 2 * a 3))

private lemma fourTerm_theta_residue_generic {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : Fin 4 → ℂ} (ha0 : ∀ i, a i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k)
    (hprod : ∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k)
    (hsq : ∀ i : Fin 3, ∀ k : ℤ, a i.castSucc ^ 2 ≠ q ^ k) :
    FourTermEq q a := by
  classical
  let a0 := a 0
  let a1 := a 1
  let a2 := a 2
  let a3 := a 3
  have ha00 : a0 ≠ 0 := ha0 0
  have ha10 : a1 ≠ 0 := ha0 1
  have ha20 : a2 ≠ 0 := ha0 2
  have ha30 : a3 ≠ 0 := ha0 3
  let T0 : ℂ → ℂ := threeTermPoleTerm q a0 a1 a2
  let T1 : ℂ → ℂ := threeTermPoleTerm q a1 a0 a2
  let T2 : ℂ → ℂ := threeTermPoleTerm q a2 a0 a1
  let T3 : ℂ → ℂ := threeTermBaseTerm q a0 a1 a2
  let R : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (a0 * a1 * a2 * z)
  let D : ℂ → ℂ := fun z ↦ T0 z + T1 z + T2 z + T3 z - R z
  have hD_qz : ∀ z ≠ 0, D (q * z) = -(a0 * a1 * a2 * z)⁻¹ * D z := fun z hz ↦ by
    have h0 := threeTermPoleTerm_q_mul hq0 hq1 ha00 ha10 ha20 hz
    have h1 := threeTermPoleTerm_q_mul hq0 hq1 ha10 ha00 ha20 hz
    have h2 := threeTermPoleTerm_q_mul hq0 hq1 ha20 ha00 ha10 hz
    have h3 := threeTermBaseTerm_q_mul hq0 hq1 ha00 ha10 ha20 hz
    have hR : R (q * z) = -(a0 * a1 * a2 * z)⁻¹ * R z := by
      dsimp only [R]
      rw [show a0 * a1 * a2 * (q * z) = q * (a0 * a1 * a2 * z) by ring,
        TauCeti.qTheta_mul_left hq1 hq0
          (mul_ne_zero (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) hz)]
    dsimp only [D, T0, T1, T2, T3]
    rw [h0, h1, h2, h3, hR]
    rw [show a1 * a0 * a2 * z = a0 * a1 * a2 * z by ring,
      show a2 * a0 * a1 * z = a0 * a1 * a2 * z by ring]
    ring
  have hD_mero : ∀ u ≠ 0, MeromorphicAt D u := fun u hu ↦
    ((((threeTermPoleTerm_meromorphicAt hq1 ha00 ha10 ha20 hu).add
      (threeTermPoleTerm_meromorphicAt hq1 ha10 ha00 ha20 hu)).add
      (threeTermPoleTerm_meromorphicAt hq1 ha20 ha00 ha10 hu)).add
      (threeTermBaseTerm_meromorphicAt hq1 ha00 ha10 ha20 hu)).sub
      (analyticAt_qTheta_mul hq1 (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) hu).meromorphicAt
  have hD_shift_ord : ∀ (k : ℤ) (u : ℂ), u ≠ 0 →
      meromorphicOrderAt D (q ^ k * u) = meromorphicOrderAt D u := by
    have hstep_lemma : ∀ w ≠ 0, meromorphicOrderAt D (q * w) = meromorphicOrderAt D w := by
      intro w hw0
      have hev : (fun z ↦ D (q * z)) =ᶠ[𝓝[≠] w] fun z ↦ -(a0 * a1 * a2 * z)⁻¹ * D z := by
        have hw_nb : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 :=
          nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw0)
        filter_upwards [hw_nb] with z hz
        exact hD_qz z hz
      have hmul_an : AnalyticAt ℂ (fun z : ℂ ↦ q * z) w := analyticAt_const.mul analyticAt_id
      have hmul_d : deriv (fun z : ℂ ↦ q * z) w ≠ 0 := by
        have hd : HasDerivAt (fun z : ℂ ↦ q * z) q w := by
          simpa using (hasDerivAt_id w).const_mul q
        rw [hd.deriv]; exact hq0
      have hcomp : meromorphicOrderAt (fun z ↦ D (q * z)) w = meromorphicOrderAt D (q * w) := by
        change meromorphicOrderAt (D ∘ fun z : ℂ ↦ q * z) w = meromorphicOrderAt D (q * w)
        exact meromorphicOrderAt_comp_of_deriv_ne_zero hmul_an hmul_d
      have hnz : a0 * a1 * a2 * w ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) hw0
      have hφ : AnalyticAt ℂ (fun z ↦ -(a0 * a1 * a2 * z)⁻¹) w :=
        ((analyticAt_const.mul analyticAt_id).inv hnz).neg
      rw [← hcomp, meromorphicOrderAt_congr hev]
      change meromorphicOrderAt ((fun z ↦ -(a0 * a1 * a2 * z)⁻¹) * D) w = meromorphicOrderAt D w
      exact meromorphicOrderAt_mul_of_ne_zero hφ (neg_ne_zero.mpr (inv_ne_zero hnz))
    intro k u hu
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one₀ hq0, mul_comm (q ^ (n : ℤ)) q, mul_assoc,
        hstep_lemma _ (mul_ne_zero (zpow_ne_zero _ hq0) hu), ih]
    | pred n ih =>
      let w : ℂ := q ^ (-(n : ℤ) - 1) * u
      have hstep := hstep_lemma w (mul_ne_zero (zpow_ne_zero _ hq0) hu)
      have hqw : q * w = q ^ (-(n : ℤ)) * u := by
        dsimp only [w]; rw [← mul_assoc, ← zpow_one_add₀ hq0]; congr 2; omega
      rw [hqw] at hstep
      exact hstep.symm.trans ih
  have hD_a0 : 0 ≤ meromorphicOrderAt D a0 := by
    have hT03 : 0 ≤ meromorphicOrderAt (fun z ↦ T3 z + T0 z) a0 :=
      meromorphicOrderAt_pair_pole_cancel hq0 hq1 ha00 ha10 ha20
        (fun k ↦ hsep 0 1 (by decide) k) (fun k ↦ hsep 0 2 (by decide) k)
    have hT1_an := threeTermPoleTerm_analyticAt hq1 ha10 ha00 ha20 ha00
      (fun k ↦ hsep 0 1 (by decide) k) (fun k ↦ hsep 2 1 (by decide) k)
      (fun k ↦ hsep 0 1 (by decide) k)
    have hT2_an := threeTermPoleTerm_analyticAt hq1 ha20 ha00 ha10 ha00
      (fun k ↦ hsep 0 2 (by decide) k) (fun k ↦ hsep 1 2 (by decide) k)
      (fun k ↦ hsep 0 2 (by decide) k)
    have hR_an : AnalyticAt ℂ R a0 :=
      analyticAt_qTheta_mul hq1 (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) ha00
    rw [show D = fun z ↦ (T3 z + T0 z) + (T1 z + T2 z - R z) by funext z; dsimp only [D]; ring]
    exact le_trans (le_min hT03 ((hT1_an.add hT2_an).sub hR_an).meromorphicOrderAt_nonneg)
      (meromorphicOrderAt_add
        ((threeTermBaseTerm_meromorphicAt hq1 ha00 ha10 ha20 ha00).add
          (threeTermPoleTerm_meromorphicAt hq1 ha00 ha10 ha20 ha00))
        ((hT1_an.add hT2_an).sub hR_an).meromorphicAt)
  have hD_a1 : 0 ≤ meromorphicOrderAt D a1 := by
    have hT13 : 0 ≤ meromorphicOrderAt (fun z ↦ T3 z + T1 z) a1 := by
      have h0 := meromorphicOrderAt_pair_pole_cancel hq0 hq1 ha10 ha00 ha20
        (fun k ↦ hsep 1 0 (by decide) k) (fun k ↦ hsep 1 2 (by decide) k)
      refine le_of_le_of_eq h0 (congrArg (fun f ↦ meromorphicOrderAt f a1) ?_)
      funext z; exact congrArg (· + T1 z) (threeTermBaseTerm_swap01 q a0 a1 a2 z)
    have hT0_an := threeTermPoleTerm_analyticAt hq1 ha00 ha10 ha20 ha10
      (fun k ↦ hsep 1 0 (by decide) k) (fun k ↦ hsep 2 0 (by decide) k)
      (fun k ↦ hsep 1 0 (by decide) k)
    have hT2_an := threeTermPoleTerm_analyticAt hq1 ha20 ha00 ha10 ha10
      (fun k ↦ hsep 0 2 (by decide) k) (fun k ↦ hsep 1 2 (by decide) k)
      (fun k ↦ hsep 1 2 (by decide) k)
    have hR_an : AnalyticAt ℂ R a1 :=
      analyticAt_qTheta_mul hq1 (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) ha10
    rw [show D = fun z ↦ (T3 z + T1 z) + (T0 z + T2 z - R z) by funext z; dsimp only [D]; ring]
    exact le_trans (le_min hT13 ((hT0_an.add hT2_an).sub hR_an).meromorphicOrderAt_nonneg)
      (meromorphicOrderAt_add
        ((threeTermBaseTerm_meromorphicAt hq1 ha00 ha10 ha20 ha10).add
          (threeTermPoleTerm_meromorphicAt hq1 ha10 ha00 ha20 ha10))
        ((hT0_an.add hT2_an).sub hR_an).meromorphicAt)
  have hD_a2 : 0 ≤ meromorphicOrderAt D a2 := by
    have hT23 : 0 ≤ meromorphicOrderAt (fun z ↦ T3 z + T2 z) a2 := by
      have h0 := meromorphicOrderAt_pair_pole_cancel hq0 hq1 ha20 ha00 ha10
        (fun k ↦ hsep 2 0 (by decide) k) (fun k ↦ hsep 2 1 (by decide) k)
      refine le_of_le_of_eq h0 (congrArg (fun f ↦ meromorphicOrderAt f a2) ?_)
      funext z; exact congrArg (· + T2 z) (threeTermBaseTerm_swap02 q a0 a1 a2 z)
    have hT0_an := threeTermPoleTerm_analyticAt hq1 ha00 ha10 ha20 ha20
      (fun k ↦ hsep 1 0 (by decide) k) (fun k ↦ hsep 2 0 (by decide) k)
      (fun k ↦ hsep 2 0 (by decide) k)
    have hT1_an := threeTermPoleTerm_analyticAt hq1 ha10 ha00 ha20 ha20
      (fun k ↦ hsep 0 1 (by decide) k) (fun k ↦ hsep 2 1 (by decide) k)
      (fun k ↦ hsep 2 1 (by decide) k)
    have hR_an : AnalyticAt ℂ R a2 :=
      analyticAt_qTheta_mul hq1 (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) ha20
    rw [show D = fun z ↦ (T3 z + T2 z) + (T0 z + T1 z - R z) by funext z; dsimp only [D]; ring]
    exact le_trans (le_min hT23 ((hT0_an.add hT1_an).sub hR_an).meromorphicOrderAt_nonneg)
      (meromorphicOrderAt_add
        ((threeTermBaseTerm_meromorphicAt hq1 ha00 ha10 ha20 ha20).add
          (threeTermPoleTerm_meromorphicAt hq1 ha20 ha00 ha10 ha20))
        ((hT0_an.add hT1_an).sub hR_an).meromorphicAt)
  have hD_nonneg : ∀ u ≠ 0, 0 ≤ meromorphicOrderAt D u := by
    intro u hu
    by_cases h0 : ∃ k : ℤ, u = q ^ k * a0
    · obtain ⟨k, rfl⟩ := h0; rwa [hD_shift_ord k a0 ha00]
    · by_cases h1 : ∃ k : ℤ, u = q ^ k * a1
      · obtain ⟨k, rfl⟩ := h1; rwa [hD_shift_ord k a1 ha10]
      · by_cases h2 : ∃ k : ℤ, u = q ^ k * a2
        · obtain ⟨k, rfl⟩ := h2; rwa [hD_shift_ord k a2 ha20]
        · have h0' : ∀ k : ℤ, u ≠ a0 * q ^ k := fun k hk ↦ h0 ⟨k, by rw [hk, mul_comm]⟩
          have h1' : ∀ k : ℤ, u ≠ a1 * q ^ k := fun k hk ↦ h1 ⟨k, by rw [hk, mul_comm]⟩
          have h2' : ∀ k : ℤ, u ≠ a2 * q ^ k := fun k hk ↦ h2 ⟨k, by rw [hk, mul_comm]⟩
          have hT0a := threeTermPoleTerm_analyticAt hq1 ha00 ha10 ha20 hu
            (fun k ↦ hsep 1 0 (by decide) k) (fun k ↦ hsep 2 0 (by decide) k) h0'
          have hT1a := threeTermPoleTerm_analyticAt hq1 ha10 ha00 ha20 hu
            (fun k ↦ hsep 0 1 (by decide) k) (fun k ↦ hsep 2 1 (by decide) k) h1'
          have hT2a := threeTermPoleTerm_analyticAt hq1 ha20 ha00 ha10 hu
            (fun k ↦ hsep 0 2 (by decide) k) (fun k ↦ hsep 1 2 (by decide) k) h2'
          have hT3a := threeTermBaseTerm_analyticAt hq1 ha00 ha10 ha20 hu
            (fun k hk ↦ h0 ⟨k, hk⟩) (fun k hk ↦ h1 ⟨k, hk⟩) (fun k hk ↦ h2 ⟨k, hk⟩)
          have hRa : AnalyticAt ℂ R u :=
            analyticAt_qTheta_mul hq1 (mul_ne_zero (mul_ne_zero ha00 ha10) ha20) hu
          exact ((((hT0a.add hT1a).add hT2a).add hT3a).sub hRa).meromorphicOrderAt_nonneg
  let τ : UpperHalfPlane :=
    ⟨Complex.log q / (2 * (Real.pi : ℂ) * Complex.I), im_log_div_two_pi_I_pos hq0 hq1⟩
  have hq_exp : cexp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) = q := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = Complex.log q := by
      dsimp only [τ]; field_simp [Complex.two_pi_I_ne_zero]
    rw [heq, Complex.exp_log hq0]
  let a012 : ℂ := a0 * a1 * a2
  have ha012 : a012 ≠ 0 := mul_ne_zero (mul_ne_zero ha00 ha10) ha20
  let E : ℂ → ℂ := fun w ↦
    D (cexp (2 * (Real.pi : ℂ) * Complex.I * w)) /
      TauCeti.qTheta q (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w))
  have hE_per1 : ∀ w, E (w + 1) = E w := fun w ↦ by
    dsimp only [E]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (w + 1) =
        2 * (Real.pi : ℂ) * Complex.I * w + 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hE_perτ : ∀ w, E (w + (τ : ℂ)) = E w := fun w ↦ by
    dsimp only [E]
    have hexp : cexp (2 * (Real.pi : ℂ) * Complex.I * (w + (τ : ℂ))) =
        q * cexp (2 * (Real.pi : ℂ) * Complex.I * w) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (w + (τ : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * w by ring,
        Complex.exp_add, hq_exp]
    rw [hexp, hD_qz _ (Complex.exp_ne_zero _),
      show a012 * (q * cexp (2 * (Real.pi : ℂ) * Complex.I * w)) =
        q * (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w)) by ring,
      TauCeti.qTheta_mul_left hq1 hq0 (mul_ne_zero ha012 (Complex.exp_ne_zero _))]
    have hfac_ne : -(a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w))⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero ha012 (Complex.exp_ne_zero _)))
    rw [mul_div_mul_left _ _ hfac_ne]
  have hDexp_mn := meromorphicOrderAt_comp_exp_nonneg_pair hD_mero hD_nonneg
  let p₀ : ℂ := -Complex.log a012 / (2 * (Real.pi : ℂ) * Complex.I)
  have hp₀_exp : a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * p₀) = 1 := by
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * p₀ = -Complex.log a012 := by
      dsimp only [p₀]; field_simp [Complex.two_pi_I_ne_zero]
    rw [hexp, Complex.exp_neg, Complex.exp_log ha012, mul_inv_cancel₀ ha012]
  let den : ℂ → ℂ := fun w ↦
    TauCeti.qTheta q (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w))
  have hden_an : ∀ w : ℂ, AnalyticAt ℂ den w := fun w ↦ by
    have hf : AnalyticAt ℂ (TauCeti.qTheta q)
        (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w)) :=
      (TauCeti.differentiableOn_qTheta hq1).analyticAt
        (isOpen_compl_singleton.mem_nhds (mul_ne_zero ha012 (Complex.exp_ne_zero _)))
    have harg : AnalyticAt ℂ (fun x : ℂ ↦ a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * x)) w :=
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
    exact AnalyticAt.comp (g := TauCeti.qTheta q)
      (f := fun x : ℂ ↦ a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * x)) hf harg
  have hden_zero_iff : ∀ w : ℂ, den w = 0 ↔ w - p₀ ∈ Complex.periodLattice τ := by
    intro w
    dsimp only [den]
    rw [TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero ha012 (Complex.exp_ne_zero _)),
      Complex.mem_periodLattice_iff]
    constructor
    · rintro ⟨k, hk⟩
      have heq_exp : cexp (2 * (Real.pi : ℂ) * Complex.I * (w - p₀)) =
          cexp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (τ : ℂ))) := by
        calc cexp (2 * (Real.pi : ℂ) * Complex.I * (w - p₀))
            = (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w)) *
                (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * p₀))⁻¹ := by
                rw [mul_sub, Complex.exp_sub]; field_simp [ha012, Complex.exp_ne_zero]
          _ = q ^ k := by rw [hp₀_exp, inv_one, mul_one, hk]
          _ = cexp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (τ : ℂ))) := by
                rw [← hq_exp, ← Complex.exp_int_mul]; congr 1; ring
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq_exp
      exact ⟨m, k, mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hm]; ring)⟩
    · rintro ⟨m, k, hmk⟩
      refine ⟨k, ?_⟩
      calc a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * w)
          = (a012 * cexp (2 * (Real.pi : ℂ) * Complex.I * p₀)) *
              cexp (2 * (Real.pi : ℂ) * Complex.I * (w - p₀)) := by
              rw [mul_sub, Complex.exp_sub]; field_simp [ha012, Complex.exp_ne_zero]
        _ = cexp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + (k : ℂ) * (τ : ℂ))) := by
              rw [hp₀_exp, one_mul, hmk]
        _ = cexp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
              (cexp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ))) ^ k := by
              rw [mul_add, Complex.exp_add, ← Complex.exp_int_mul]; congr 2; ring
        _ = q ^ k := by
              rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (m : ℂ),
                Complex.exp_int_mul_two_pi_mul_I, one_mul, hq_exp]
  have hden_ord : ∀ w : ℂ,
      meromorphicOrderAt den w = if w - p₀ ∈ Complex.periodLattice τ then 1 else 0 := by
    intro w
    split_ifs with hw
    · obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq1
          (mul_ne_zero ha012 (Complex.exp_ne_zero _))).mp ((hden_zero_iff w).mpr hw)
      have hderiv_q :=
        deriv_qTheta_mul_ne_zero_of_eq_zpow hq0 hq1 ha012 (Complex.exp_ne_zero _) k hk
      let f_exp : ℂ → ℂ := fun x ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x)
      let f_q : ℂ → ℂ := fun u ↦ TauCeti.qTheta q (a012 * u)
      have hexp_d : HasDerivAt f_exp
          (2 * (Real.pi : ℂ) * Complex.I * cexp (2 * (Real.pi : ℂ) * Complex.I * w)) w := by
        simpa [f_exp, mul_comm] using
          ((hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
      have hq_d : HasDerivAt f_q (deriv f_q (f_exp w)) (f_exp w) :=
        (analyticAt_qTheta_mul hq1 ha012 (Complex.exp_ne_zero _)).differentiableAt.hasDerivAt
      have hcomp : HasDerivAt (f_q ∘ f_exp)
          (deriv f_q (f_exp w) *
            (2 * (Real.pi : ℂ) * Complex.I * cexp (2 * (Real.pi : ℂ) * Complex.I * w))) w :=
        hq_d.comp w hexp_d
      have hderiv_den : deriv den w ≠ 0 := by
        rw [show den = f_q ∘ f_exp from rfl, hcomp.deriv]
        exact mul_ne_zero hderiv_q (mul_ne_zero Complex.two_pi_I_ne_zero (Complex.exp_ne_zero _))
      rw [(hden_an w).meromorphicOrderAt_eq,
        (hden_an w).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hden_zero_iff w).mpr hw)
          hderiv_den]
      simp
    · rw [(hden_an w).meromorphicOrderAt_eq,
        (hden_an w).analyticOrderAt_eq_zero.mpr (fun h ↦ hw ((hden_zero_iff w).mp h))]
      simp
  have hE_mero : ∀ w : ℂ, MeromorphicAt E w := fun w ↦
    (hDexp_mn w).1.div (hden_an w).meromorphicAt
  have hE_nonneg : ∀ w : ℂ, 0 ≤ meromorphicOrderAt E w := by
    by_contra! hneg
    obtain ⟨w, hw_lt⟩ := hneg
    have hE_ord := meromorphicOrderAt_div (hDexp_mn w).1 (hden_an w).meromorphicAt
    have hw_lat : w - p₀ ∈ Complex.periodLattice τ := by
      by_contra hnot
      have hdw : meromorphicOrderAt den w = 0 := by
        rw [hden_ord w, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [show E = (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) / den from rfl,
        hE_ord, hdw, sub_zero] at hw_lt
      exact not_lt_of_ge (hDexp_mn w).2 hw_lt
    have hw_neg1 : meromorphicOrderAt E w = -1 := by
      have hdw : meromorphicOrderAt den w = 1 := by
        rw [hden_ord w, ite_eq_left_iff.mpr fun h ↦ absurd hw_lat h]
      rw [show E = (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) / den from rfl,
        hE_ord, hdw] at hw_lt ⊢
      have hnn := (hDexp_mn w).2
      have hne_top : meromorphicOrderAt
          (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) w ≠ ⊤ := by
        intro htop; rw [htop] at hw_lt; simp at hw_lt
      lift meromorphicOrderAt
          (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) w to ℤ using hne_top with m
      have hm0 : (0 : ℤ) ≤ m := WithTop.coe_nonneg.mp hnn
      change ((m - 1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) at hw_lt
      rw [WithTop.coe_lt_coe] at hw_lt
      change ((m - 1 : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ)
      rw [WithTop.coe_eq_coe]
      omega
    have hp₀_neg1 : meromorphicOrderAt E p₀ = -1 := by
      obtain ⟨m, n, hmn⟩ := Complex.mem_periodLattice_iff.mp hw_lat
      have hper : Function.Periodic E ((m : ℂ) + (n : ℂ) * (τ : ℂ)) := by
        intro z
        have h1 : E ((z + (n : ℂ) * (τ : ℂ)) + (m : ℂ)) = E (z + (n : ℂ) * (τ : ℂ)) := by
          simpa using Function.Periodic.int_mul hE_per1 m (z + (n : ℂ) * (τ : ℂ))
        have h2 : E (z + (n : ℂ) * (τ : ℂ)) = E z := by
          simpa [zsmul_eq_mul] using Function.Periodic.zsmul hE_perτ n z
        rw [show z + ((m : ℂ) + (n : ℂ) * (τ : ℂ)) = (z + (n : ℂ) * (τ : ℂ)) + (m : ℂ) by ring,
          h1, h2]
      have hcomp := (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
        (f := E) (c := (m : ℂ) + (n : ℂ) * (τ : ℂ)) (x := p₀)).symm
      rw [show E ∘ (· + ((m : ℂ) + (n : ℂ) * (τ : ℂ))) = E from funext hper,
        hmn, add_sub_cancel] at hcomp
      rw [← hcomp, hw_neg1]
    refine Complex.not_exists_periodic_single_simple_pole τ hE_mero hE_per1 hE_perτ hp₀_neg1
      fun z hz_lt ↦ ?_
    have hz_ord := meromorphicOrderAt_div (hDexp_mn z).1 (hden_an z).meromorphicAt
    by_contra hnot
    have hdz : meromorphicOrderAt den z = 0 := by
      rw [hden_ord z, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [show E = (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) / den from rfl,
      hz_ord, hdz, sub_zero] at hz_lt
    exact not_lt_of_ge (hDexp_mn z).2 hz_lt
  let E_nf := toMeromorphicNFOn E Set.univ
  have hE_on : MeromorphicOn E Set.univ := fun w _ ↦ hE_mero w
  have hE_nf_diff : Differentiable ℂ E_nf := fun w ↦ by
    have hnf : MeromorphicNFAt E_nf w :=
      meromorphicNFOn_toMeromorphicNFOn E Set.univ (Set.mem_univ w)
    exact (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [meromorphicOrderAt_toMeromorphicNFOn hE_on (Set.mem_univ w)]
          exact hE_nonneg w)).differentiableAt
  have hE_nf_per : ∀ c : ℂ, (∀ w, E (w + c) = E w) → ∀ w, E_nf (w + c) = E_nf w := fun c hpc w ↦ by
    have hnf1 : MeromorphicNFAt (E_nf ∘ (· + c)) w :=
      meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.mpr
        (meromorphicNFOn_toMeromorphicNFOn E Set.univ (Set.mem_univ (w + c)))
    have hnf2 : MeromorphicNFAt E_nf w :=
      meromorphicNFOn_toMeromorphicNFOn E Set.univ (Set.mem_univ w)
    have hsh : Tendsto (· + c) (𝓝[≠] w) (𝓝[≠] (w + c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_add_const _).tendsto w |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx heq; exact hx (add_right_cancel heq))
    refine (hnf1.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf2).mp ?_ |>.eq_of_nhds
    filter_upwards [hsh.eventually (hE_on.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)),
      hE_on.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ w)] with x hx1 hx2
    simp only [Function.comp_apply] at hx1 ⊢
    dsimp only [E_nf]
    rw [hx1, hpc x, ← hx2]
  let w₀ : ℂ := Complex.log a0⁻¹ / (2 * (Real.pi : ℂ) * Complex.I)
  have hw₀_exp : cexp (2 * (Real.pi : ℂ) * Complex.I * w₀) = a0⁻¹ := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * w₀ = Complex.log a0⁻¹ := by
      dsimp only [w₀]; field_simp [Complex.two_pi_I_ne_zero]
    rw [h, Complex.exp_log (inv_ne_zero ha00)]
  have hden_w₀ : den w₀ ≠ 0 := by
    dsimp only [den]
    rw [hw₀_exp, show a012 * a0⁻¹ = a1 * a2 by dsimp only [a012]; field_simp [ha00]]
    exact TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 1 2 (by decide) k hk
  have hD_w₀ : D a0⁻¹ = 0 := by
    have h01 : TauCeti.qTheta q (a0 * a1) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 1 (by decide) k hk
    have h02 : TauCeti.qTheta q (a0 * a2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 2 (by decide) k hk
    have h12 : TauCeti.qTheta q (a1 * a2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 1 2 (by decide) k hk
    have h10 : TauCeti.qTheta q (a1 * a0⁻¹) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsep 1 0 (by decide) k (by
        dsimp only [a0, a1] at hk; rw [← hk]; field_simp [ha0 0])
    have h20 : TauCeti.qTheta q (a2 * a0⁻¹) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsep 2 0 (by decide) k (by
        dsimp only [a0, a2] at hk; rw [← hk]; field_simp [ha0 0])
    have ha0_sq : TauCeti.qTheta q (a0 ^ 2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsq 0 k (by simpa [a0] using hk)
    have ha0_isq : TauCeti.qTheta q (a0⁻¹ ^ 2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsq 0 (-k) (by
        dsimp only [a0] at hk; simp only [Fin.castSucc_zero]; rw [zpow_neg, ← hk, inv_pow, inv_inv])
    have hT0_val : T0 a0⁻¹ = (1 / 2 : ℂ) * TauCeti.qTheta q (a1 * a2) := by
      have hden : TauCeti.qTheta q (a1 * a0⁻¹) * TauCeti.qTheta q (a2 * a0⁻¹) *
          TauCeti.qTheta q (a0⁻¹ ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero h10 h20) ha0_isq
      calc T0 a0⁻¹
          = ((1 / 2 : ℂ) * TauCeti.qTheta q (a1 * a2)) *
              (TauCeti.qTheta q (a1 * a0⁻¹) * TauCeti.qTheta q (a2 * a0⁻¹) *
                TauCeti.qTheta q (a0⁻¹ ^ 2)) /
              (TauCeti.qTheta q (a1 * a0⁻¹) * TauCeti.qTheta q (a2 * a0⁻¹) *
                TauCeti.qTheta q (a0⁻¹ ^ 2)) := by
            dsimp only [T0, threeTermPoleTerm]; rw [← sq a0⁻¹]; ring
        _ = (1 / 2 : ℂ) * TauCeti.qTheta q (a1 * a2) := mul_div_cancel_right₀ _ hden
    have hT1_val : T1 a0⁻¹ = 0 := by
      dsimp only [T1, threeTermPoleTerm]; rw [mul_inv_cancel₀ ha00, TauCeti.qTheta_one]; simp
    have hT2_val : T2 a0⁻¹ = 0 := by
      dsimp only [T2, threeTermPoleTerm]; rw [mul_inv_cancel₀ ha00, TauCeti.qTheta_one]; simp
    have hT3_val : T3 a0⁻¹ = (1 / 2 : ℂ) * TauCeti.qTheta q (a1 * a2) := by
      dsimp only [T3, threeTermBaseTerm]; rw [inv_inv, ← sq a0]; field_simp [h01, h02, ha0_sq]
    have hR_val : R a0⁻¹ = TauCeti.qTheta q (a1 * a2) := by
      dsimp only [R]; rw [show a0 * a1 * a2 * a0⁻¹ = a1 * a2 by field_simp [ha00]]
    dsimp only [D]; rw [hT0_val, hT1_val, hT2_val, hT3_val, hR_val]; ring
  have hE_an_w₀ : AnalyticAt ℂ E w₀ := by
    have hinv0 : a0⁻¹ ≠ 0 := inv_ne_zero ha00
    have hq_inv : ∀ (x : ℂ) (k : ℤ), ((a 0)⁻¹ = x * q ^ k ∨ (a 0)⁻¹ = q ^ k * x) →
        x * a 0 = q ^ (-k) := fun x k hx ↦ by
      rw [zpow_neg]
      refine eq_inv_of_mul_eq_one_left ?_
      rcases hx with h | h <;> [calc x * a 0 * q ^ k = (x * q ^ k) * a 0 := by ring
          _ = (a 0)⁻¹ * a 0 := by rw [← h]
          _ = 1 := inv_mul_cancel₀ (ha0 0);
        calc x * a 0 * q ^ k = (q ^ k * x) * a 0 := by ring
          _ = (a 0)⁻¹ * a 0 := by rw [← h]
          _ = 1 := inv_mul_cancel₀ (ha0 0)]
    have hT0a := threeTermPoleTerm_analyticAt hq1 ha00 ha10 ha20 hinv0
      (fun k ↦ hsep 1 0 (by decide) k) (fun k ↦ hsep 2 0 (by decide) k)
      (fun k hk ↦ hsq 0 (-k) (by simpa [Fin.castSucc_zero, sq] using hq_inv (a 0) k (Or.inl hk)))
    have hT1a := threeTermPoleTerm_analyticAt hq1 ha10 ha00 ha20 hinv0
      (fun k ↦ hsep 0 1 (by decide) k) (fun k ↦ hsep 2 1 (by decide) k)
      (fun k hk ↦ hprod 1 0 (by decide) (-k) (hq_inv (a 1) k (Or.inl hk)))
    have hT2a := threeTermPoleTerm_analyticAt hq1 ha20 ha00 ha10 hinv0
      (fun k ↦ hsep 0 2 (by decide) k) (fun k ↦ hsep 1 2 (by decide) k)
      (fun k hk ↦ hprod 2 0 (by decide) (-k) (hq_inv (a 2) k (Or.inl hk)))
    have hT3a := threeTermBaseTerm_analyticAt hq1 ha00 ha10 ha20 hinv0
      (fun k hk ↦ hsq 0 (-k) (by simpa [Fin.castSucc_zero, sq] using hq_inv (a 0) k (Or.inr hk)))
      (fun k hk ↦ hprod 1 0 (by decide) (-k) (hq_inv (a 1) k (Or.inr hk)))
      (fun k hk ↦ hprod 2 0 (by decide) (-k) (hq_inv (a 2) k (Or.inr hk)))
    have hDa : AnalyticAt ℂ D a0⁻¹ :=
      (((hT0a.add hT1a).add hT2a).add hT3a).sub (analyticAt_qTheta_mul hq1 ha012 hinv0)
    have hexp_an : AnalyticAt ℂ (fun x : ℂ ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x)) w₀ :=
      (analyticAt_const.mul analyticAt_id).cexp
    exact (hDa.comp_of_eq hexp_an hw₀_exp).div (hden_an w₀) hden_w₀
  have hE_nf_zero : ∀ w : ℂ, E_nf w = 0 := fun w ↦ by
    rw [exists_const_of_differentiable_doublyPeriodic τ hE_nf_diff
      (hE_nf_per 1 hE_per1) (hE_nf_per (τ : ℂ) hE_perτ) w w₀]
    have hnf_eq : E_nf w₀ = E w₀ := tendsto_nhds_unique
      ((hE_nf_diff w₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hE_an_w₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hE_on.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ w₀)).symm)
    rw [hnf_eq]; dsimp only [E]; rw [hw₀_exp, hD_w₀, zero_div]
  have hD_a3_zero : D a3 = 0 := by
    let w₁ : ℂ := Complex.log a3 / (2 * (Real.pi : ℂ) * Complex.I)
    have hw₁_exp : cexp (2 * (Real.pi : ℂ) * Complex.I * w₁) = a3 := by
      have h : 2 * (Real.pi : ℂ) * Complex.I * w₁ = Complex.log a3 := by
        dsimp only [w₁]; field_simp [Complex.two_pi_I_ne_zero]
      rw [h, Complex.exp_log ha30]
    have hDa3 : AnalyticAt ℂ D a3 := by
      have hT0a := threeTermPoleTerm_analyticAt hq1 ha00 ha10 ha20 ha30
        (fun k ↦ hsep 1 0 (by decide) k) (fun k ↦ hsep 2 0 (by decide) k)
        (fun k ↦ hsep 3 0 (by decide) k)
      have hT1a := threeTermPoleTerm_analyticAt hq1 ha10 ha00 ha20 ha30
        (fun k ↦ hsep 0 1 (by decide) k) (fun k ↦ hsep 2 1 (by decide) k)
        (fun k ↦ hsep 3 1 (by decide) k)
      have hT2a := threeTermPoleTerm_analyticAt hq1 ha20 ha00 ha10 ha30
        (fun k ↦ hsep 0 2 (by decide) k) (fun k ↦ hsep 1 2 (by decide) k)
        (fun k ↦ hsep 3 2 (by decide) k)
      have hT3a := threeTermBaseTerm_analyticAt hq1 ha00 ha10 ha20 ha30
        (fun k hk ↦ hsep 3 0 (by decide) k (by
          dsimp only [a0, a3] at hk; rw [hk, mul_comm]))
        (fun k hk ↦ hsep 3 1 (by decide) k (by
          dsimp only [a1, a3] at hk; rw [hk, mul_comm]))
        (fun k hk ↦ hsep 3 2 (by decide) k (by
          dsimp only [a2, a3] at hk; rw [hk, mul_comm]))
      exact (((hT0a.add hT1a).add hT2a).add hT3a).sub (analyticAt_qTheta_mul hq1 ha012 ha30)
    have hexp_an : AnalyticAt ℂ (fun x : ℂ ↦ cexp (2 * (Real.pi : ℂ) * Complex.I * x)) w₁ :=
      (analyticAt_const.mul analyticAt_id).cexp
    have hDexp_an : AnalyticAt ℂ (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) w₁ :=
      hDa3.comp_of_eq hexp_an hw₁_exp
    have hden_ev_ne : ∀ᶠ x in 𝓝[≠] w₁, den x ≠ 0 := by
      have hord := hden_ord w₁
      split_ifs at hord with hw₁_lat
      · exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hden_an w₁).meromorphicAt).mp
          (by rw [hord]; decide)
      · exact ((hden_an w₁).continuousAt.eventually_ne
          (fun h0 ↦ hw₁_lat ((hden_zero_iff w₁).mp h0))).filter_mono nhdsWithin_le_nhds
    have hzero_ev : (fun x ↦ D (cexp (2 * (Real.pi : ℂ) * Complex.I * x))) =ᶠ[𝓝[≠] w₁] 0 := by
      filter_upwards [hE_on.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ w₁),
        hden_ev_ne] with x hx hdn
      have hEx : E x = 0 := by rw [← hx]; exact hE_nf_zero x
      dsimp only [E] at hEx
      exact (div_eq_zero_iff.mp hEx).resolve_right hdn
    rw [← hw₁_exp]
    exact tendsto_nhds_unique (hDexp_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hzero_ev.symm)
  have hP01 : TauCeti.qTheta q (a 0 * a 1) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 1 (by decide) k hk
  have hP02 : TauCeti.qTheta q (a 0 * a 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 2 (by decide) k hk
  have hP03 : TauCeti.qTheta q (a 0 * a 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 3 (by decide) k hk
  have hP12 : TauCeti.qTheta q (a 1 * a 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 1 2 (by decide) k hk
  have hP13 : TauCeti.qTheta q (a 1 * a 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 1 3 (by decide) k hk
  have hP23 : TauCeti.qTheta q (a 2 * a 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 2 3 (by decide) k hk
  let P : ℂ := TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (a 0 * a 2) *
    TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
    TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (a 2 * a 3)
  have hR_refl : R a3 = TauCeti.qTheta q (q / ∏ i : Fin 4, a i) := by
    have hprod4 : (∏ i : Fin 4, a i) = a0 * a1 * a2 * a3 := by
      simp [Fin.prod_univ_four, a0, a1, a2, a3, mul_assoc]
    dsimp only [R]
    rw [hprod4, TauCeti.qTheta_div_self hq1 hq0 (mul_ne_zero ha012 ha30)]
  have hdiv0 : (T0 a3 + T1 a3 + T2 a3 + T3 a3) / P = R a3 / P := by
    rw [sub_eq_zero.mp hD_a3_zero]
  dsimp only [FourTermEq]
  rw [Fin.sum_univ_four, ← hR_refl, ← hdiv0]
  have hf0 : TauCeti.qTheta q (a 0 ^ (-2 : ℤ)) /
      ∏ j ∈ Finset.univ.erase 0, thetaShiftPm q (a j) (a 0) = 2 * (T0 a3 / P) := by
    rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      ← mul_assoc]
    dsimp only [a0, a1, a2, a3, T0, P]
    exact erase_term_eq_poleTerm hP01 hP02 hP03 hP12 hP13 hP23 rfl
  have hf1 : TauCeti.qTheta q (a 1 ^ (-2 : ℤ)) /
      ∏ j ∈ Finset.univ.erase 1, thetaShiftPm q (a j) (a 1) = 2 * (T1 a3 / P) := by
    rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      ← mul_assoc]
    dsimp only [a0, a1, a2, a3, T1, P]
    exact erase_term_eq_poleTerm (by simpa [mul_comm] using hP01) hP12 hP13
      (by simpa [mul_comm] using hP02) (by simpa [mul_comm] using hP03) hP23
      (by rw [mul_comm (a 0) (a 1)]; ring)
  have hf2 : TauCeti.qTheta q (a 2 ^ (-2 : ℤ)) /
      ∏ j ∈ Finset.univ.erase 2, thetaShiftPm q (a j) (a 2) = 2 * (T2 a3 / P) := by
    rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      ← mul_assoc]
    dsimp only [a0, a1, a2, a3, T2, P]
    exact erase_term_eq_poleTerm (by simpa [mul_comm] using hP02)
      (by simpa [mul_comm] using hP12) hP23 hP01 hP03 hP13
      (by rw [mul_comm (a 0) (a 2), mul_comm (a 1) (a 2)]; ring)
  have hf3 : TauCeti.qTheta q (a 3 ^ (-2 : ℤ)) /
      ∏ j ∈ Finset.univ.erase 3, thetaShiftPm q (a j) (a 3) = 2 * (T3 a3 / P) := by
    rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      thetaShiftPm_def, thetaShiftPm_def, thetaShiftPm_def]
    dsimp only [a0, a1, a2, a3, P, T3, threeTermBaseTerm]
    rw [show a 3 ^ (-2 : ℤ) = (a 3)⁻¹ ^ 2 by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]]
    have hi0 : TauCeti.qTheta q (a 0 * (a 3)⁻¹) ≠ 0 := TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      hsep 0 3 (by decide) k (by rw [← hk]; field_simp [ha0 3])
    have hi1 : TauCeti.qTheta q (a 1 * (a 3)⁻¹) ≠ 0 := TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      hsep 1 3 (by decide) k (by rw [← hk]; field_simp [ha0 3])
    have hi2 : TauCeti.qTheta q (a 2 * (a 3)⁻¹) ≠ 0 := TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      hsep 2 3 (by decide) k (by rw [← hk]; field_simp [ha0 3])
    field_simp [hP01, hP02, hP03, hP12, hP13, hP23, hi0, hi1, hi2]
  rw [hf0, hf1, hf2, hf3]
  ring

private lemma dense_extension_not_sq_zpow {q : ℂ} (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hF : ContinuousOn F U)
    (hgen : ∀ x ∈ U, (∀ k : ℤ, x ^ 2 ≠ q ^ k) → F x = 0) :
    ∀ x ∈ U, F x = 0 := by
  let B : Set ℂ := {x : ℂ | ∃ k : ℤ, x ^ 2 = q ^ k}
  have hB_eq : B = ⋃ k : ℤ, {x : ℂ | x ^ 2 = q ^ k} := by ext; simp [B]
  have hB : B.Countable := by
    rw [hB_eq]
    refine Set.countable_iUnion fun k ↦ ?_
    by_cases hne : ∃ s : ℂ, s ^ 2 = q ^ k
    · obtain ⟨s, hs⟩ := hne
      have hsub : {x : ℂ | x ^ 2 = q ^ k} ⊆ ({s, -s} : Set ℂ) := by
        intro x hx
        rw [Set.mem_ofPred_eq, ← hs, sq_eq_sq_iff_eq_or_eq_neg] at hx
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
      exact ((Set.finite_singleton s).union (Set.finite_singleton (-s))).subset hsub |>.countable
    · push Not at hne
      rw [Set.eq_empty_of_forall_notMem (s := {x : ℂ | x ^ 2 = q ^ k}) hne]
      exact Set.countable_empty
  have hdense : Dense (Bᶜ) := Set.Countable.dense_compl ℂ hB
  intro x hxU
  have hx_cl : x ∈ closure (U ∩ Bᶜ) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨y, hyB, hyd⟩ := hdense.exists_dist_lt x (lt_min hε hδ)
    have hyU : y ∈ U :=
      hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hyd.trans_le (min_le_right _ _)))
    exact ⟨y, ⟨hyU, hyB⟩, hyd.trans_le (min_le_left _ _)⟩
  have hne : (𝓝[U ∩ Bᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  have hev : (fun _ : ℂ ↦ (0 : ℂ)) =ᶠ[𝓝[U ∩ Bᶜ] x] F := by
    filter_upwards [self_mem_nhdsWithin] with y ⟨hyU, hyBc⟩
    exact (hgen y hyU fun k hk ↦ hyBc ⟨k, hk⟩).symm
  exact tendsto_nhds_unique ((hF.continuousAt (hU.mem_nhds hxU)).tendsto.mono_left
    nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hev)

private lemma continuousAt_qTheta_comp {q : ℂ} (hq1 : ‖q‖ < 1) {f : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (hf0 : f x ≠ 0) :
    ContinuousAt (fun y ↦ TauCeti.qTheta q (f y)) x :=
  ((TauCeti.differentiableOn_qTheta hq1).continuousOn.continuousAt
    (isOpen_compl_singleton.mem_nhds hf0)).comp hf

private lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    have hfun : (fun y ↦ ∑ j ∈ insert i s, f j y) = fun y ↦ f i y + ∑ j ∈ s, f j y := by
      funext y; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    have hfun : (fun y ↦ ∏ j ∈ insert i s, f j y) = fun y ↦ f i y * ∏ j ∈ s, f j y := by
      funext y; exact Finset.prod_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fourTerm_drop_sq_at {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (m : Fin 3) (S : Finset (Fin 3))
    (ih : ∀ a : Fin 4 → ℂ, (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k) →
      (∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) →
      (∀ i ∈ insert m S, ∀ k : ℤ, a i.castSucc ^ 2 ≠ q ^ k) →
      FourTermEq q a) :
    ∀ a : Fin 4 → ℂ, (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k) →
      (∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) →
      (∀ i ∈ S, ∀ k : ℤ, a i.castSucc ^ 2 ≠ q ^ k) →
      FourTermEq q a := by
  intro a ha0 hsep hprod hS
  let m4 : Fin 4 := m.castSucc
  let U : Set ℂ :=
    {x : ℂ | x ≠ 0 ∧ ∀ j : Fin 4, j ≠ m4 →
      TauCeti.qTheta q (x * a j) ≠ 0 ∧
      TauCeti.qTheta q (x * (a j)⁻¹) ≠ 0 ∧
      TauCeti.qTheta q (a j * x⁻¹) ≠ 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with ⟨hx0, hxj⟩
    have hev_all : ∀ᶠ y in 𝓝 x, ∀ j : Fin 4, j ≠ m4 →
        TauCeti.qTheta q (y * a j) ≠ 0 ∧
        TauCeti.qTheta q (y * (a j)⁻¹) ≠ 0 ∧
        TauCeti.qTheta q (a j * y⁻¹) ≠ 0 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hjm : j = m4
      · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hjm).elim
      · obtain ⟨h1, h2, h3⟩ := hxj j hjm
        have hc1 : ContinuousAt (fun y ↦ TauCeti.qTheta q (y * a j)) x := by
          simpa only [mul_comm _ (a j)] using
            (analyticAt_qTheta_mul hq1 (ha0 j) hx0).continuousAt
        have hc2 : ContinuousAt (fun y ↦ TauCeti.qTheta q (y * (a j)⁻¹)) x := by
          simpa only [mul_comm _ (a j)⁻¹] using
            (analyticAt_qTheta_mul hq1 (inv_ne_zero (ha0 j)) hx0).continuousAt
        have hc3 : ContinuousAt (fun y ↦ TauCeti.qTheta q (a j * y⁻¹)) x :=
          (analyticAt_qTheta_mul_inv hq1 (ha0 j) hx0).continuousAt
        filter_upwards [hc1.eventually_ne h1, hc2.eventually_ne h2, hc3.eventually_ne h3] with
          y hy1 hy2 hy3 _
        exact ⟨hy1, hy2, hy3⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0, hev_all] with y hy0 hyj
    exact ⟨hy0, hyj⟩
  let F : ℂ → ℂ := fun y ↦
    let b := Function.update a m4 y
    (1 / 2 : ℂ) * (∑ r : Fin 4, TauCeti.qTheta q (b r ^ (-2 : ℤ)) /
        ∏ j ∈ Finset.univ.erase r, thetaShiftPm q (b j) (b r)) -
      TauCeti.qTheta q (q / ∏ i : Fin 4, b i) /
        (TauCeti.qTheta q (b 0 * b 1) * TauCeti.qTheta q (b 0 * b 2) *
          TauCeti.qTheta q (b 0 * b 3) * TauCeti.qTheta q (b 1 * b 2) *
          TauCeti.qTheta q (b 1 * b 3) * TauCeti.qTheta q (b 2 * b 3))
  have hb_ha0 : ∀ x ∈ U, ∀ i : Fin 4, Function.update a m4 x i ≠ 0 := by
    intro x hx i
    by_cases him : i = m4
    · subst him; simp [hx.1]
    · simp [him, ha0 i]
  have hb_hsep : ∀ x ∈ U, ∀ i j : Fin 4, i ≠ j →
      ∀ k : ℤ, Function.update a m4 x i ≠ Function.update a m4 x j * q ^ k := by
    intro x hx i j hij k hk
    by_cases him : i = m4
    · subst him
      have hjm : j ≠ m4 := hij.symm
      rw [Function.update_self, Function.update_of_ne hjm] at hk
      exact (hx.2 j hjm).2.1 ((TauCeti.qTheta_eq_zero_iff hq1
        (mul_ne_zero hx.1 (inv_ne_zero (ha0 j)))).mpr
        ⟨k, by rw [hk]; field_simp [ha0 j]⟩)
    · by_cases hjm : j = m4
      · subst hjm
        rw [Function.update_of_ne him, Function.update_self] at hk
        exact (hx.2 i him).2.2 ((TauCeti.qTheta_eq_zero_iff hq1
          (mul_ne_zero (ha0 i) (inv_ne_zero hx.1))).mpr
          ⟨k, by rw [hk]; field_simp [hx.1]⟩)
      · rw [Function.update_of_ne him, Function.update_of_ne hjm] at hk
        exact hsep i j hij k hk
  have hb_hprod : ∀ x ∈ U, ∀ i j : Fin 4, i ≠ j →
      ∀ k : ℤ, Function.update a m4 x i * Function.update a m4 x j ≠ q ^ k := by
    intro x hx i j hij k hk
    by_cases him : i = m4
    · subst him
      have hjm : j ≠ m4 := hij.symm
      rw [Function.update_self, Function.update_of_ne hjm] at hk
      exact (hx.2 j hjm).1 ((TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero hx.1 (ha0 j))).mpr ⟨k, hk⟩)
    · by_cases hjm : j = m4
      · subst hjm
        rw [Function.update_of_ne him, Function.update_self] at hk
        exact (hx.2 i him).1 ((TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero hx.1 (ha0 i))).mpr
          ⟨k, by rw [mul_comm]; exact hk⟩)
      · rw [Function.update_of_ne him, Function.update_of_ne hjm] at hk
        exact hprod i j hij k hk
  have hF_cont : ContinuousOn F U := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hc_coord : ∀ i : Fin 4, ContinuousAt (fun y ↦ Function.update a m4 y i) x := by
      intro i
      by_cases him : i = m4
      · subst him
        have hid : (fun y ↦ Function.update a m4 y m4) = id :=
          funext fun y ↦ Function.update_self m4 y a
        rw [hid]
        exact continuousAt_id
      · have hcon : (fun y ↦ Function.update a m4 y i) = fun _ ↦ a i :=
          funext fun y ↦ Function.update_of_ne him y a
        rw [hcon]
        exact continuousAt_const
    have hb0 := hb_ha0 x hx
    have hθ_prod : ∀ i j : Fin 4, i ≠ j →
        ContinuousAt (fun y ↦
          TauCeti.qTheta q (Function.update a m4 y i * Function.update a m4 y j)) x ∧
        TauCeti.qTheta q (Function.update a m4 x i * Function.update a m4 x j) ≠ 0 := by
      intro i j hij
      exact ⟨continuousAt_qTheta_comp hq1 ((hc_coord i).mul (hc_coord j))
          (mul_ne_zero (hb0 i) (hb0 j)),
        TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hb_hprod x hx i j hij k hk⟩
    have hθ_sep : ∀ i j : Fin 4, i ≠ j →
        ContinuousAt (fun y ↦
          TauCeti.qTheta q (Function.update a m4 y i * (Function.update a m4 y j)⁻¹)) x ∧
        TauCeti.qTheta q (Function.update a m4 x i * (Function.update a m4 x j)⁻¹) ≠ 0 := by
      intro i j hij
      exact ⟨continuousAt_qTheta_comp hq1 ((hc_coord i).mul ((hc_coord j).inv₀ (hb0 j)))
          (mul_ne_zero (hb0 i) (inv_ne_zero (hb0 j))),
        TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hb_hsep x hx i j hij k
          (by rw [← hk]; field_simp [hb0 j])⟩
    have hLHS : ContinuousAt (fun y ↦
        (1 / 2 : ℂ) * ∑ r : Fin 4,
          TauCeti.qTheta q (Function.update a m4 y r ^ (-2 : ℤ)) /
            ∏ j ∈ Finset.univ.erase r,
              thetaShiftPm q (Function.update a m4 y j) (Function.update a m4 y r)) x := by
      refine continuousAt_const.mul (continuousAt_sum_finset _ fun r _ ↦ ContinuousAt.div ?_ ?_ ?_)
      · exact continuousAt_qTheta_comp hq1 ((hc_coord r).zpow₀ (-2) (Or.inl (hb0 r)))
          (zpow_ne_zero (-2) (hb0 r))
      · refine continuousAt_prod_finset _ fun j hj ↦ ?_
        have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
        have hfun : (fun y ↦ thetaShiftPm q (Function.update a m4 y j) (Function.update a m4 y r)) =
            fun y ↦ TauCeti.qTheta q (Function.update a m4 y j * Function.update a m4 y r) *
              TauCeti.qTheta q (Function.update a m4 y j * (Function.update a m4 y r)⁻¹) :=
          funext fun y ↦ thetaShiftPm_def _ _ _
        rw [hfun]
        exact (hθ_prod j r hjr).1.mul (hθ_sep j r hjr).1
      · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
        rw [thetaShiftPm_def]
        exact mul_ne_zero (hθ_prod j r hjr).2 (hθ_sep j r hjr).2
    have hRHS : ContinuousAt (fun y ↦
        TauCeti.qTheta q (q / ∏ i : Fin 4, Function.update a m4 y i) /
          (TauCeti.qTheta q (Function.update a m4 y 0 * Function.update a m4 y 1) *
            TauCeti.qTheta q (Function.update a m4 y 0 * Function.update a m4 y 2) *
            TauCeti.qTheta q (Function.update a m4 y 0 * Function.update a m4 y 3) *
            TauCeti.qTheta q (Function.update a m4 y 1 * Function.update a m4 y 2) *
            TauCeti.qTheta q (Function.update a m4 y 1 * Function.update a m4 y 3) *
            TauCeti.qTheta q (Function.update a m4 y 2 * Function.update a m4 y 3))) x := by
      refine ContinuousAt.div ?_ ?_ ?_
      · have hprod_ne : (∏ i : Fin 4, Function.update a m4 x i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0 i
        exact continuousAt_qTheta_comp hq1
          (continuousAt_const.div (continuousAt_prod_finset _ fun i _ ↦ hc_coord i) hprod_ne)
          (div_ne_zero hq0 hprod_ne)
      · exact (((((hθ_prod 0 1 (by decide)).1.mul (hθ_prod 0 2 (by decide)).1).mul
          (hθ_prod 0 3 (by decide)).1).mul (hθ_prod 1 2 (by decide)).1).mul
          (hθ_prod 1 3 (by decide)).1).mul (hθ_prod 2 3 (by decide)).1
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (hθ_prod 0 1 (by decide)).2 (hθ_prod 0 2 (by decide)).2)
          (hθ_prod 0 3 (by decide)).2) (hθ_prod 1 2 (by decide)).2)
          (hθ_prod 1 3 (by decide)).2) (hθ_prod 2 3 (by decide)).2
    exact hLHS.sub hRHS
  have hgen : ∀ x ∈ U, (∀ k : ℤ, x ^ 2 ≠ q ^ k) → F x = 0 := by
    intro x hxU hxsq
    have hsq' : ∀ i ∈ insert m S, ∀ k : ℤ, (Function.update a m4 x i.castSucc) ^ 2 ≠ q ^ k := by
      intro i hi k
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simpa [m4] using hxsq k
      · by_cases him : i = m
        · subst him; simpa [m4] using hxsq k
        · have hne4 : i.castSucc ≠ m4 := fun heq ↦ him (Fin.castSucc_inj.mp heq)
          rw [Function.update_of_ne hne4]
          exact hS i hiS k
    exact sub_eq_zero.mpr (ih (Function.update a m4 x)
      (hb_ha0 x hxU) (hb_hsep x hxU) (hb_hprod x hxU) hsq')
  have ham_mem : a m4 ∈ U := by
    refine ⟨ha0 m4, fun j hjm ↦ ⟨?_, ?_, ?_⟩⟩
    · exact TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod m4 j hjm.symm k hk
    · exact TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsep m4 j hjm.symm k
        (by rw [← hk]; field_simp [ha0 j])
    · exact TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsep j m4 hjm k
        (by rw [← hk]; field_simp [ha0 m4])
  have hzero := dense_extension_not_sq_zpow F hU_open hF_cont hgen (a m4) ham_mem
  dsimp only [F] at hzero
  rw [Function.update_eq_self] at hzero
  exact sub_eq_zero.mp hzero

/-- Four-term theta residue identity corresponding to `\eqref{decorationequation}`
(`main.tex:101–107`) for `0 < ‖q‖ < 1` and non-colliding `a : Fin 4 → ℂ`. -/
theorem fourTerm_theta_residue_identity {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : Fin 4 → ℂ} (ha0 : ∀ i, a i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k)
    (hprod : ∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) :
    (1 / 2 : ℂ) * ∑ m : Fin 4, TauCeti.qTheta q (a m ^ (-2 : ℤ)) /
        ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) (a m) =
      TauCeti.qTheta q (q / ∏ i : Fin 4, a i) /
        (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (a 0 * a 2) *
          TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
          TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (a 2 * a 3)) := by
  have hS3 : ∀ a : Fin 4 → ℂ, (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k) →
      (∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) →
      (∀ i ∈ insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)),
        ∀ k : ℤ, a (Fin.castSucc i) ^ 2 ≠ q ^ k) →
      FourTermEq q a := fun a' ha0' hsep' hprod' hsq' ↦
    fourTerm_theta_residue_generic hq0 hq1 ha0' hsep' hprod' fun i k ↦ by
      have hi : i ∈ insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) := by fin_cases i <;> simp
      exact hsq' i hi k
  have hS2 := fourTerm_drop_sq_at hq0 hq1 2 {0, 1} hS3
  have hS1 := fourTerm_drop_sq_at hq0 hq1 1 {0} fun a' ha0' hsep' hprod' hsq' ↦
    hS2 a' ha0' hsep' hprod' fun i hi ↦ hsq' i (by simpa [Finset.mem_insert, or_comm] using hi)
  have hS0 := fourTerm_drop_sq_at hq0 hq1 0 ∅ fun a' ha0' hsep' hprod' hsq' ↦
    hS1 a' ha0' hsep' hprod' fun i hi ↦ hsq' i (by simpa using hi)
  exact hS0 a ha0 hsep hprod (fun i hi ↦ (Finset.notMem_empty i hi).elim)

end FourTermIdentity

/-! ### Residue calculation and Eq. (1) `\eqref{decorationequation}` (`main.tex:101–107`) -/

section MainTheorem

private lemma qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [qPochhammerInf_eq_tprod_nat hq q]
  exact tprod_congr fun n ↦ by rw [← pow_succ']

private lemma analyticAt_qTheta_sq {q u : ℂ} (hq1 : ‖q‖ < 1) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.qTheta q (z ^ 2)) u := by
  have hf : AnalyticAt ℂ (TauCeti.qTheta q) (u ^ 2) :=
    (TauCeti.differentiableOn_qTheta hq1).analyticAt
      (isOpen_compl_singleton.mem_nhds (pow_ne_zero 2 hu))
  have harg : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) u := (analyticAt_id (𝕜 := ℂ)).pow 2
  exact AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ z ^ 2) hf harg

private lemma analyticAt_qTheta_sq_inv {q u : ℂ} (hq1 : ‖q‖ < 1) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.qTheta q ((z ^ 2)⁻¹)) u := by
  have hf : AnalyticAt ℂ (TauCeti.qTheta q) ((u ^ 2)⁻¹) :=
    (TauCeti.differentiableOn_qTheta hq1).analyticAt
      (isOpen_compl_singleton.mem_nhds (inv_ne_zero (pow_ne_zero 2 hu)))
  have harg : AnalyticAt ℂ (fun z : ℂ ↦ (z ^ 2)⁻¹) u :=
    ((analyticAt_id (𝕜 := ℂ)).pow 2).inv (pow_ne_zero 2 hu)
  exact AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ (z ^ 2)⁻¹) hf harg

private lemma analyticAt_thetaShiftPm {q c u : ℂ} (hq1 : ‖q‖ < 1) (hc : c ≠ 0) (hu : u ≠ 0) :
    AnalyticAt ℂ (thetaShiftPm q c) u := by
  have hfun : thetaShiftPm q c =
      fun z ↦ TauCeti.qTheta q (c * z) * TauCeti.qTheta q (c * z⁻¹) :=
    funext fun z ↦ thetaShiftPm_def q c z
  rw [hfun]
  exact (analyticAt_qTheta_mul hq1 hc hu).mul (analyticAt_qTheta_mul_inv hq1 hc hu)

private lemma analyticAt_thetaPm_sq {q u : ℂ} (hq1 : ‖q‖ < 1) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ thetaPm q (w ^ 2)) u := by
  have hfun : (fun w : ℂ ↦ thetaPm q (w ^ 2)) =
      fun w ↦ TauCeti.qTheta q (w ^ 2) * TauCeti.qTheta q ((w ^ 2)⁻¹) :=
    funext fun w ↦ thetaPm_def q (w ^ 2)
  rw [hfun]
  exact (analyticAt_qTheta_sq hq1 hu).mul (analyticAt_qTheta_sq_inv hq1 hu)

/-- Residue of `z ↦ seedIntegrand q a z / z` at `z = a m` under `0 < ‖q‖ < 1` and generic
non-collision (`a i ≠ 0`, `a i ≠ a j * q ^ k`, `a i * a j ≠ q ^ k` for `i ≠ j`). -/
theorem residue_seedIntegrand_div {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : Fin 4 → ℂ} (ha0 : ∀ i, a i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k)
    (hprod : ∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) (m : Fin 4) :
    TauCeti.Contour.residue (fun z ↦ seedIntegrand q a z / z) (a m) =
      (TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
        (TauCeti.qTheta q (a m ^ (-2 : ℤ)) /
          ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) (a m)) := by
  have hm0 : a m ≠ 0 := ha0 m
  have hp_ne : ∀ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) (a m) ≠ 0 := by
    intro j hj
    have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
    rw [thetaShiftPm_def, mul_ne_zero_iff]
    exact ⟨TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod j m hjm k hk,
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsep j m hjm k (by rw [← hk]; field_simp [hm0])⟩
  have hprod_ne : (∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) (a m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hp_ne
  have hsq_an := analyticAt_qTheta_sq hq1 hm0
  have hisq_an := analyticAt_qTheta_sq_inv hq1 hm0
  have hother_an : AnalyticAt ℂ
      (fun z ↦ z * ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) z) (a m) :=
    analyticAt_id.mul (Finset.analyticAt_fun_prod _ fun j _ ↦
      analyticAt_thetaShiftPm hq1 (ha0 j) hm0)
  by_cases hsq : ∃ k : ℤ, a m ^ 2 = q ^ k
  · obtain ⟨k, hk⟩ := hsq
    have hrhs0 : TauCeti.qTheta q (a m ^ (-2 : ℤ)) = 0 := by
      rw [show a m ^ (-2 : ℤ) = q ^ (-k) by
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, hk, zpow_neg]]
      exact TauCeti.qTheta_zpow_eq_zero hq1 hq0 (-k)
    rw [hrhs0, zero_div, mul_zero]
    let num : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (z ^ 2) * TauCeti.qTheta q ((z ^ 2)⁻¹)
    let den : ℂ → ℂ := fun z ↦
      (z * ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) z) *
        (TauCeti.qTheta q (a m * z) * TauCeti.qTheta q (a m * z⁻¹))
    have hsplit : (fun z ↦ seedIntegrand q a z / z) = fun z ↦ num z / den z := by
      funext z
      dsimp only [num, den]
      rw [seedIntegrand_def, thetaPm_def, div_div,
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ thetaShiftPm q (a i) z) (Finset.mem_univ m),
        thetaShiftPm_def]
      ring
    have hnum_ord : (2 : WithTop ℤ) ≤ meromorphicOrderAt num (a m) := by
      have h1 := one_le_nat_cast_meromorphicOrderAt hsq_an
        (by rw [hk, TauCeti.qTheta_zpow_eq_zero hq1 hq0 k])
      have h2 := one_le_nat_cast_meromorphicOrderAt hisq_an
        (by rw [hk, ← zpow_neg, TauCeti.qTheta_zpow_eq_zero hq1 hq0 (-k)])
      change (2 : WithTop ℤ) ≤
        meromorphicOrderAt ((fun z ↦ TauCeti.qTheta q (z ^ 2)) *
          (fun z ↦ TauCeti.qTheta q ((z ^ 2)⁻¹))) (a m)
      rw [meromorphicOrderAt_mul hsq_an.meromorphicAt hisq_an.meromorphicAt]
      exact le_trans (by norm_num) (add_le_add h1 h2)
    have hden_ord : meromorphicOrderAt den (a m) = 2 := by
      have ho0 : meromorphicOrderAt
          (fun z ↦ z * ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) z) (a m) = 0 := by
        rw [hother_an.meromorphicOrderAt_eq,
          hother_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero hm0 hprod_ne)]
        simp
      have ho1 : meromorphicOrderAt (fun z ↦ TauCeti.qTheta q (a m * z)) (a m) = 1 :=
        meromorphicOrderAt_qTheta_mul_eq_one hq0 hq1 hm0 hm0 k (by rw [← sq, hk])
      have ho2 : meromorphicOrderAt (fun z ↦ TauCeti.qTheta q (a m * z⁻¹)) (a m) = 1 :=
        meromorphicOrderAt_qTheta_mul_inv_eq_one hq0 hq1 hm0 hm0 0
          (by rw [mul_inv_cancel₀ hm0, zpow_zero])
      have ha1 := analyticAt_qTheta_mul hq1 hm0 hm0
      have ha2 := analyticAt_qTheta_mul_inv hq1 hm0 hm0
      change meromorphicOrderAt
        ((fun z ↦ z * ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) z) *
          ((fun z ↦ TauCeti.qTheta q (a m * z)) *
            (fun z ↦ TauCeti.qTheta q (a m * z⁻¹)))) (a m) = 2
      rw [meromorphicOrderAt_mul hother_an.meromorphicAt (ha1.meromorphicAt.mul ha2.meromorphicAt),
        meromorphicOrderAt_mul ha1.meromorphicAt ha2.meromorphicAt, ho0, ho1, ho2]
      norm_num
    rw [hsplit]
    refine TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg ?_
    have hnum_mero : MeromorphicAt num (a m) := (hsq_an.mul hisq_an).meromorphicAt
    have hden_mero : MeromorphicAt den (a m) :=
      (hother_an.mul ((analyticAt_qTheta_mul hq1 hm0 hm0).mul
        (analyticAt_qTheta_mul_inv hq1 hm0 hm0))).meromorphicAt
    change 0 ≤ meromorphicOrderAt (num / den) (a m)
    rw [meromorphicOrderAt_div hnum_mero hden_mero, hden_ord]
    cases ho : meromorphicOrderAt num (a m) with
    | top => simp
    | coe n =>
      rw [ho] at hnum_ord
      have hn : (2 : ℤ) ≤ n := WithTop.coe_le_coe.mp hnum_ord
      change (0 : WithTop ℤ) ≤ ((n - 2 : ℤ) : WithTop ℤ)
      exact WithTop.coe_nonneg.mpr (by omega)
  · push Not at hsq
    let g : ℂ → ℂ := fun z ↦
      (TauCeti.qTheta q (z ^ 2) * TauCeti.qTheta q ((z ^ 2)⁻¹)) /
        ((z * ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) z) * TauCeti.qTheta q (a m * z))
    let h : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (a m * z⁻¹)
    have hsplit : (fun z ↦ seedIntegrand q a z / z) = fun z ↦ g z / h z := by
      funext z
      dsimp only [g, h]
      rw [seedIntegrand_def, thetaPm_def, div_div,
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ thetaShiftPm q (a i) z) (Finset.mem_univ m),
        thetaShiftPm_def]
      ring
    have hden_ne : TauCeti.qTheta q (a m * a m) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hsq k (by rw [sq, hk])
    have hg_an : AnalyticAt ℂ g (a m) :=
      (hsq_an.mul hisq_an).div (hother_an.mul (analyticAt_qTheta_mul hq1 hm0 hm0))
        (mul_ne_zero (mul_ne_zero hm0 hprod_ne) hden_ne)
    have hh_an : AnalyticAt ℂ h (a m) := analyticAt_qTheta_mul_inv hq1 hm0 hm0
    have hh0 : h (a m) = 0 := by dsimp only [h]; rw [mul_inv_cancel₀ hm0, TauCeti.qTheta_one]
    have hh_deriv := deriv_qTheta_mul_inv_at_self hq1 hm0
    have hh'_ne : deriv h (a m) ≠ 0 := by
      rw [hh_deriv.deriv]
      exact mul_ne_zero (inv_ne_zero hm0)
        (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
    rw [hsplit, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_an hh_an hh0 hh'_ne,
      hh_deriv.deriv]
    dsimp only [g]
    have hden_ne' : TauCeti.qTheta q (a m ^ 2) ≠ 0 := by rwa [sq]
    rw [← sq (a m), show (a m ^ 2)⁻¹ = a m ^ (-2 : ℤ) by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast],
      ← qPochhammerInf_self_eq_tprod hq1]
    have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 := by
      rw [qPochhammerInf_self_eq_tprod hq1]; exact TauCeti.tprod_one_sub_pow_ne_zero hq1
    field_simp [hm0, hden_ne', hprod_ne, hq_ne]

/-- The four-flavor $SU(2)$ elliptic-genus seed integral identity (`\eqref{decorationequation}`,
`main.tex:101–107`): for `0 < ‖q‖ < 1`, non-colliding fugacities `a : Fin 4 → ℂ`, and any
positive-pole separating cycle `C` (`IsPositivePoleCycle q a C`),
$\frac{(q;q)_\infty^2}{2} \oint_C \frac{\theta_q(z^{\pm 2})}{\prod_{i=0}^3 \theta_q(a_i z^{\pm 1})}
\frac{dz}{2\pi i z} = \frac{\theta_q(q / \prod_{i=0}^3 a_i)}
{\prod_{0 \le i < j \le 3} \theta_q(a_i a_j)}$. -/
theorem decoration_equation {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : Fin 4 → ℂ} (ha0 : ∀ i, a i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k)
    (hprod : ∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k)
    {C : TauCeti.Contour.Cycle} (hC : IsPositivePoleCycle q a C) :
    eulerSqHalf q * normContourInt (seedIntegrand q a) C =
      TauCeti.qTheta q (q / ∏ i : Fin 4, a i) /
        (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (a 0 * a 2) *
          TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
          TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (a 2 * a 3)) := by
  rw [isPositivePoleCycle_def] at hC
  obtain ⟨U, hU⟩ := hC
  rw [isPositivePoleCycleOn_def] at hU
  rcases hU with ⟨hUopen, hU0, hCU, hnull, haU, hpoles⟩
  let S : Finset (Fin 4) → Finset ℂ := fun s ↦ s.image a
  have hf_diff : DifferentiableOn ℂ (fun z ↦ seedIntegrand q a z / z)
      (U \ (↑(S Finset.univ) : Set ℂ)) := by
    intro z hz
    have hzU : z ∈ U := hz.1
    have hz_ne : z ≠ 0 := fun h0 ↦ hU0 (h0 ▸ hzU)
    have hnot_range : z ∉ Set.range a := by simpa [S] using hz.2
    have hden_ne : (∏ i : Fin 4, thetaShiftPm q (a i) z) ≠ 0 := fun h0 ↦
      hnot_range (hpoles z hzU h0)
    have hnum_an := analyticAt_thetaPm_sq hq1 hz_ne
    have hden_an : AnalyticAt ℂ (fun w ↦ ∏ i : Fin 4, thetaShiftPm q (a i) w) z :=
      Finset.analyticAt_fun_prod _ fun i _ ↦ analyticAt_thetaShiftPm hq1 (ha0 i) hz_ne
    have hfun : (fun w ↦ seedIntegrand q a w / w) =
        fun w ↦ thetaPm q (w ^ 2) / (∏ i : Fin 4, thetaShiftPm q (a i) w) / w :=
      funext fun w ↦ by rw [seedIntegrand_def]
    rw [hfun]
    exact ((hnum_an.differentiableAt.div hden_an.differentiableAt hden_ne).div
      differentiableAt_id hz_ne).differentiableWithinAt
  have hmero : ∀ s ∈ S Finset.univ, s ∈ U →
      MeromorphicAt (fun z ↦ seedIntegrand q a z / z) s := by
    intro s hs _
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs
    have hm0 : a m ≠ 0 := ha0 m
    have hnum_an := analyticAt_thetaPm_sq hq1 hm0
    have hden_an : AnalyticAt ℂ (fun w ↦ ∏ i : Fin 4, thetaShiftPm q (a i) w) (a m) :=
      Finset.analyticAt_fun_prod _ fun i _ ↦ analyticAt_thetaShiftPm hq1 (ha0 i) hm0
    have hfun : (fun w ↦ seedIntegrand q a w / w) =
        fun w ↦ thetaPm q (w ^ 2) / (∏ i : Fin 4, thetaShiftPm q (a i) w) / w :=
      funext fun w ↦ by rw [seedIntegrand_def]
    rw [hfun]
    exact (hnum_an.meromorphicAt.div hden_an.meromorphicAt).div
      (analyticAt_id (𝕜 := ℂ)).meromorphicAt
  have hoff : ∀ s ∈ S Finset.univ, s ∉ C.trace := by
    intro s hs
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs
    exact (haU m).2.1
  have hres_thm := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    hUopen hf_diff hmero hCU hoff hnull
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact hsep i j hne 0 (by simpa using hij)
  have hint_eq : normContourInt (seedIntegrand q a) C =
      ∑ m : Fin 4, TauCeti.Contour.residue (fun z ↦ seedIntegrand q a z / z) (a m) := by
    rw [normContourInt_def, hres_thm, ← mul_assoc,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
    rw [Finset.sum_image (fun i _ j _ h ↦ ha_inj h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(haU m).2.2, one_mul]
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 := by
    rw [qPochhammerInf_self_eq_tprod hq1]; exact TauCeti.tprod_one_sub_pow_ne_zero hq1
  have heul : eulerSqHalf q * normContourInt (seedIntegrand q a) C =
      (1 / 2 : ℂ) * ∑ m : Fin 4, TauCeti.qTheta q (a m ^ (-2 : ℤ)) /
        ∏ j ∈ Finset.univ.erase m, thetaShiftPm q (a j) (a m) := by
    rw [hint_eq, eulerSqHalf_def]
    simp_rw [residue_seedIntegrand_div hq0 hq1 ha0 hsep hprod]
    rw [← Finset.mul_sum]
    field_simp [hq_ne]
  rw [heul]
  exact fourTerm_theta_residue_identity hq0 hq1 ha0 hsep hprod

/-- Version of `\eqref{decorationequation}` (`main.tex:101–107`) incorporating the paper's
balancing constraint `∏ i : Fin 4, a i = k ^ 4`. -/
theorem decoration_equation_of_constraint {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : Fin 4 → ℂ} {k : ℂ} (hk : ∏ i : Fin 4, a i = k ^ 4)
    (ha0 : ∀ i, a i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m)
    (hprod : ∀ i j, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m)
    {C : TauCeti.Contour.Cycle} (hC : IsPositivePoleCycle q a C) :
    eulerSqHalf q * normContourInt (seedIntegrand q a) C =
      TauCeti.qTheta q (q / k ^ 4) /
        (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (a 0 * a 2) *
          TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
          TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (a 2 * a 3)) := by
  rw [← hk]
  exact decoration_equation hq0 hq1 ha0 hsep hprod hC

end MainTheorem

end Papers.arxiv_2510_19713
