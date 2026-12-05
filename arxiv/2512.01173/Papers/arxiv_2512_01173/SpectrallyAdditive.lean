module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, Kaito Sato, "Spectrally additive
   maps on the positive cones of the Wiener algebra", arXiv:2512.01173,
   https://arxiv.org/abs/2512.01173, DOI: https://doi.org/10.1007/s00013-026-02224-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01173.PositiveCone
public import Papers.arxiv_2512_01173.RangeRigidity

/-!
# Classification of Spectrally Additive Maps on the Positive Cone of the Wiener Algebra

This module proves the main classification theorem for surjective spectrally additive maps on the
positive cone $A(\mathbb{T})_+$ of the Wiener algebra (`wienerPositiveCone`) and its isometric
real-linear extension consequences on $A(\mathbb{T})$ (`wienerCircleSubalgebra`) and
$\ell_1(\mathbb{Z})$ (`DiscreteConvolution.AddLpOneAlgebra ℤ`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2512_01173.map_zero_of_spectrum_add`,
  `Papers.arxiv_2512_01173.spectrum_apply_eq`: $T(0) = 0$ and $\sigma(T f) = \sigma(f)$.
- `Papers.arxiv_2512_01173.existsUnique_monomial_image`, `Papers.arxiv_2512_01173.exponentMap`,
  `Papers.arxiv_2512_01173.exponentMap_def`, `Papers.arxiv_2512_01173.exponentMap_spec`,
  `Papers.arxiv_2512_01173.posCircleMonomial_exponentMap_spec`,
  `Papers.arxiv_2512_01173.exponentMap_eq_iff`: exponent map $\psi : \mathbb{Z} \to \mathbb{Z}$
  with $T(z^n) = z^{\psi(n)}$.
- `Papers.arxiv_2512_01173.coe_apply_scaledPosCircleMonomial`,
  `Papers.arxiv_2512_01173.apply_scaledPosCircleMonomial`: $T(\lambda z^n) = \lambda z^{\psi(n)}$
  for $\lambda > 0$.
- `Papers.arxiv_2512_01173.surjective_exponentMap`,
  `Papers.arxiv_2512_01173.injective_exponentMap`,
  `Papers.arxiv_2512_01173.bijective_exponentMap`, `Papers.arxiv_2512_01173.exponentMap_zero`,
  `Papers.arxiv_2512_01173.exponentMap_eq_id_or_neg`: bijectivity of $\psi$, $\psi(0) = 0$, and
  $(\forall n,\; \psi(n) = n) \lor (\forall n,\; \psi(n) = -n)$.
- `Papers.arxiv_2512_01173.eq_of_spectrum_add_smul_monomial_eq`,
  `Papers.arxiv_2512_01173.eq_of_spectrum_add_scaledPosCircleMonomial_eq`: uniqueness from
  spectral equality under positive perturbations by $z$ and $z^{-1}$.
- `Papers.arxiv_2512_01173.eq_id_or_eq_star_of_surjective_spectrum_add`,
  `Papers.arxiv_2512_01173.surjective_and_spectrum_add_iff`,
  `Papers.arxiv_2512_01173.id_ne_wienerPositiveConeStarEquiv`,
  `Papers.arxiv_2512_01173.id_and_starEquiv_surjective_spectrum_add_and_ne`: classification
  $T = \mathrm{id}$ or $T = (f \mapsto \overline{f})$ on $A(\mathbb{T})_+$ and branch separation.
- `Papers.arxiv_2512_01173.exists_realLinearEquiv_wienerNorm_isometry_extension`,
  `Papers.arxiv_2512_01173.eq_id_or_eq_star_of_lpOne_surjective_spectrum_add`,
  `Papers.arxiv_2512_01173.exists_lpOne_linearIsometryEquiv_extension`: positive isometric
  `ℝ`-linear isomorphism extensions to `wienerCircleSubalgebra` and `AddLpOneAlgebra ℤ`.

## Source correspondence

- `arXiv:2512.01173` (`1201.tex`), lines 117–150 (`\label{s0}`,
  $\psi$): `map_zero_of_spectrum_add`,
  `spectrum_apply_eq`, `exponentMap`, `apply_scaledPosCircleMonomial`, `bijective_exponentMap`,
  `exponentMap_zero`.
- `arXiv:2512.01173` (`1201.tex`), lines 152–235: `exponentMap_eq_id_or_neg`,
  `eq_of_spectrum_add_smul_monomial_eq`,
  `eq_id_or_eq_star_of_surjective_spectrum_add`, `surjective_and_spectrum_add_iff`.
- `arXiv:2512.01173` (`1201.tex`), lines 39, 60–67, and 78:
  `exists_realLinearEquiv_wienerNorm_isometry_extension`,
  `exists_lpOne_linearIsometryEquiv_extension`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01173

open Circle DiscreteConvolution Filter Set
open scoped ComplexConjugate ComplexOrder Topology

/-! ### Zero preservation and single-element spectrum preservation -/

/-- Any spectrally additive self-map of `wienerPositiveCone` fixes `0`. -/
theorem map_zero_of_spectrum_add {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    T 0 = 0 := by
  have h0 := hT_spec 0 0
  rw [ZeroMemClass.coe_zero, add_zero, spectrum_wienerCircleSubalgebra_eq_range,
    spectrum_wienerCircleSubalgebra_eq_range] at h0
  ext z
  have hmem :
      (((T 0 : wienerCircleSubalgebra) + (T 0 : wienerCircleSubalgebra) :
        wienerCircleSubalgebra) : C(Circle, ℂ)) z ∈
        Set.range (fun w : Circle ↦ ((0 : wienerCircleSubalgebra) : C(Circle, ℂ)) w) :=
    h0 ▸ mem_range_self z
  obtain ⟨w, hw⟩ := hmem
  have htwo : 2 * (((T 0 : wienerCircleSubalgebra) : C(Circle, ℂ)) z) = 0 := by
    change (0 : ℂ) = (((T 0 : wienerCircleSubalgebra) : C(Circle, ℂ)) z) +
      (((T 0 : wienerCircleSubalgebra) : C(Circle, ℂ)) z) at hw
    rw [two_mul]
    exact hw.symm
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Any spectrally additive self-map of `wienerPositiveCone` preserves the spectrum of every
individual element. -/
theorem spectrum_apply_eq {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    (f : wienerPositiveCone) :
    spectrum ℂ (T f : wienerCircleSubalgebra) = spectrum ℂ (f : wienerCircleSubalgebra) := by
  have hf0 := hT_spec f 0
  rw [map_zero_of_spectrum_add hT_spec, ZeroMemClass.coe_zero, add_zero, add_zero] at hf0
  exact hf0

/-! ### The induced exponent map $\psi : \mathbb{Z} \to \mathbb{Z}$ -/

/-- Under spectral additivity on `wienerPositiveCone`, the image of every monomial
`posCircleMonomial n` is a unique monomial `circleMonomial m`. -/
theorem existsUnique_monomial_image {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    (n : ℤ) :
    ∃! m : ℤ, (T (posCircleMonomial n) : wienerCircleSubalgebra) = circleMonomial m := by
  have hsub : spectrum ℂ (T (posCircleMonomial n) : wienerCircleSubalgebra) ⊆ scaledCircle 1 := by
    rw [spectrum_apply_eq hT_spec (posCircleMonomial n), coe_posCircleMonomial]
    have h1 : circleMonomial n = ((1 : ℝ) : ℂ) • circleMonomial n := by simp
    rw [h1]
    exact spectrum_smul_circleMonomial_subset_scaledCircle 1 n
  obtain ⟨m, hm⟩ :=
    exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle zero_lt_one
      (T (posCircleMonomial n)).2 hsub
  rw [Complex.ofReal_one, one_smul] at hm
  exact ⟨m, hm, fun m' hm' ↦ circleMonomial_injective (hm'.symm.trans hm)⟩

/-- The exponent map `ψ : ℤ → ℤ` associated to `T : wienerPositiveCone → wienerPositiveCone`,
selecting the integer exponent `m` satisfying `T (z ^ n) = z ^ m` when such an exponent exists
and `0` otherwise. -/
def exponentMap (T : wienerPositiveCone → wienerPositiveCone) (n : ℤ) : ℤ :=
  @dite ℤ (∃ m : ℤ, (T (posCircleMonomial n) : wienerCircleSubalgebra) = circleMonomial m)
    (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional expansion of `exponentMap`. -/
theorem exponentMap_def (T : wienerPositiveCone → wienerPositiveCone) (n : ℤ) :
    exponentMap T n =
      @dite ℤ (∃ m : ℤ, (T (posCircleMonomial n) : wienerCircleSubalgebra) = circleMonomial m)
        (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- Defining monomial equation `(T (posCircleMonomial n) : wienerCircleSubalgebra) =
circleMonomial (exponentMap T n)` for spectrally additive `T`. -/
theorem exponentMap_spec {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    (n : ℤ) :
    (T (posCircleMonomial n) : wienerCircleSubalgebra) = circleMonomial (exponentMap T n) := by
  rw [exponentMap_def]
  split_ifs with h
  · exact h.choose_spec
  · obtain ⟨m, hm, -⟩ := existsUnique_monomial_image hT_spec n
    exact (h ⟨m, hm⟩).elim

/-- Cone-valued monomial action `T (posCircleMonomial n) = posCircleMonomial (exponentMap T n)`
for spectrally additive `T`. -/
theorem posCircleMonomial_exponentMap_spec {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    (n : ℤ) :
    T (posCircleMonomial n) = posCircleMonomial (exponentMap T n) :=
  Subtype.ext ((exponentMap_spec hT_spec n).trans (coe_posCircleMonomial _).symm)

/-- Characterization of `exponentMap T n = m` by the monomial identity
`T (posCircleMonomial n) = circleMonomial m`. -/
theorem exponentMap_eq_iff {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    {n m : ℤ} :
    exponentMap T n = m ↔
      (T (posCircleMonomial n) : wienerCircleSubalgebra) = circleMonomial m :=
  ⟨fun h ↦ h ▸ exponentMap_spec hT_spec n,
    fun h ↦ circleMonomial_injective ((exponentMap_spec hT_spec n).symm.trans h)⟩

/-! ### Positive homogeneity on Fourier monomials -/

/-- Algebra-level action of spectrally additive `T` on scaled monomials `r • z ^ n` (`r > 0`). -/
theorem coe_apply_scaledPosCircleMonomial {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    {r : ℝ} (hr : 0 < r) (n : ℤ) :
    (T (scaledPosCircleMonomial r hr.le n) : wienerCircleSubalgebra) =
      (r : ℂ) • circleMonomial (exponentMap T n) := by
  have hsub_r :
      spectrum ℂ (T (scaledPosCircleMonomial r hr.le n) : wienerCircleSubalgebra) ⊆
        scaledCircle r := by
    rw [spectrum_apply_eq hT_spec, coe_scaledPosCircleMonomial]
    exact spectrum_smul_circleMonomial_subset_scaledCircle r n
  obtain ⟨m, hm⟩ :=
    exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle hr
      (T (scaledPosCircleMonomial r hr.le n)).2 hsub_r
  have hsum_mem :
      circleMonomial (exponentMap T n) + (r : ℂ) • circleMonomial m ∈ wienerPositiveCone := by
    rw [← exponentMap_spec hT_spec n, ← hm]
    exact ((T (posCircleMonomial n)) + (T (scaledPosCircleMonomial r hr.le n))).2
  have hsum_sub :
      spectrum ℂ (circleMonomial (exponentMap T n) + (r : ℂ) • circleMonomial m) ⊆
        scaledCircle (1 + r) := by
    rw [← exponentMap_spec hT_spec n, ← hm,
      hT_spec (posCircleMonomial n) (scaledPosCircleMonomial r hr.le n),
      coe_posCircleMonomial, coe_scaledPosCircleMonomial]
    have hcomb : circleMonomial n + (r : ℂ) • circleMonomial n =
        ((1 + r : ℝ) : ℂ) • circleMonomial n := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rw [hcomb]
    exact spectrum_smul_circleMonomial_subset_scaledCircle (1 + r) n
  obtain ⟨k, hk⟩ :=
    exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle (by linarith : 0 < 1 + r)
      hsum_mem hsum_sub
  have hm_eq : m = exponentMap T n := by
    by_contra hne
    have hcoeff : ∀ j : ℤ,
        (wienerCircleFourierEquiv
          (circleMonomial (exponentMap T n) + (r : ℂ) • circleMonomial m)).ofConv j =
        (wienerCircleFourierEquiv (((1 + r : ℝ) : ℂ) • circleMonomial k)).ofConv j :=
      fun j ↦ congrArg (fun h ↦ (wienerCircleFourierEquiv h).ofConv j) hk
    have hk_eq : exponentMap T n = k := by
      by_contra hnk
      have hat := hcoeff (exponentMap T n)
      rw [map_add, map_smul, map_smul, AddLpOneAlgebra.ofConv_add_apply,
        AddLpOneAlgebra.ofConv_smul_apply, AddLpOneAlgebra.ofConv_smul_apply,
        ofConv_wienerCircleFourierEquiv_apply, ofConv_wienerCircleFourierEquiv_apply,
        ofConv_wienerCircleFourierEquiv_apply, circleFourierCoeff_circleMonomial_self,
        circleFourierCoeff_circleMonomial_of_ne (Ne.symm hne),
        circleFourierCoeff_circleMonomial_of_ne hnk, mul_zero, add_zero, mul_zero] at hat
      exact one_ne_zero hat
    have hmk : m ≠ k := fun hmk_eq ↦ hne (hmk_eq.trans hk_eq.symm)
    have hat_m := hcoeff m
    rw [map_add, map_smul, map_smul, AddLpOneAlgebra.ofConv_add_apply,
      AddLpOneAlgebra.ofConv_smul_apply, AddLpOneAlgebra.ofConv_smul_apply,
      ofConv_wienerCircleFourierEquiv_apply, ofConv_wienerCircleFourierEquiv_apply,
      ofConv_wienerCircleFourierEquiv_apply, circleFourierCoeff_circleMonomial_of_ne hne,
      circleFourierCoeff_circleMonomial_self, circleFourierCoeff_circleMonomial_of_ne hmk,
      zero_add, mul_one, mul_zero] at hat_m
    exact (Complex.ofReal_ne_zero.mpr hr.ne') hat_m
  rwa [hm_eq] at hm

/-- Cone-level action of spectrally additive `T` on scaled monomials:
`T (scaledPosCircleMonomial r hr.le n) = scaledPosCircleMonomial r hr.le (exponentMap T n)` for
`r > 0`. -/
theorem apply_scaledPosCircleMonomial {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    {r : ℝ} (hr : 0 < r) (n : ℤ) :
    T (scaledPosCircleMonomial r hr.le n) =
      scaledPosCircleMonomial r hr.le (exponentMap T n) := by
  apply Subtype.ext
  rw [coe_apply_scaledPosCircleMonomial hT_spec hr n, coe_scaledPosCircleMonomial]

/-! ### Bijectivity and rigidity of `exponentMap` -/

/-- If `T : wienerPositiveCone → wienerPositiveCone` is surjective and spectrally additive, then
`exponentMap T` is surjective. -/
theorem surjective_exponentMap {T : wienerPositiveCone → wienerPositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    Function.Surjective (exponentMap T) := by
  intro n
  obtain ⟨f, hf⟩ := hT_surj (posCircleMonomial n)
  have hsub : spectrum ℂ (f : wienerCircleSubalgebra) ⊆ scaledCircle 1 := by
    rw [← spectrum_apply_eq hT_spec f, hf, coe_posCircleMonomial]
    have h1 : circleMonomial n = ((1 : ℝ) : ℂ) • circleMonomial n := by simp
    rw [h1]
    exact spectrum_smul_circleMonomial_subset_scaledCircle 1 n
  obtain ⟨m, hm⟩ :=
    exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle zero_lt_one f.2 hsub
  rw [Complex.ofReal_one, one_smul] at hm
  have hf_eq : f = posCircleMonomial m := Subtype.ext (hm.trans (coe_posCircleMonomial m).symm)
  rw [hf_eq] at hf
  exact ⟨m, (exponentMap_eq_iff hT_spec).mpr
    ((congrArg Subtype.val hf).trans (coe_posCircleMonomial n))⟩

/-- If `T : wienerPositiveCone → wienerPositiveCone` is spectrally additive, then `exponentMap T`
is injective. -/
theorem injective_exponentMap {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    Function.Injective (exponentMap T) := by
  intro m n hmn
  let k : ℤ := exponentMap T n
  have hspec_eq :
      spectrum ℂ (circleMonomial m + circleMonomial n) =
        spectrum ℂ (circleMonomial k + circleMonomial k) := by
    have h := (hT_spec (posCircleMonomial m) (posCircleMonomial n)).symm
    rw [coe_posCircleMonomial, coe_posCircleMonomial, exponentMap_spec hT_spec m,
      exponentMap_spec hT_spec n, hmn] at h
    exact h
  have hrange :
      Set.range (fun z : Circle ↦ (z : ℂ) ^ m + (z : ℂ) ^ n) =
        Set.range (fun z : Circle ↦ (z : ℂ) ^ k + (z : ℂ) ^ k) := by
    rw [spectrum_wienerCircleSubalgebra_eq_range,
      spectrum_wienerCircleSubalgebra_eq_range] at hspec_eq
    simpa only [AddMemClass.coe_add, ContinuousMap.add_apply, coe_circleMonomial_apply] using
      hspec_eq
  by_cases hk : k = 0
  · rw [hk] at hrange
    have htwo : Set.range (fun z : Circle ↦ (z : ℂ) ^ (0 : ℤ) + (z : ℂ) ^ (0 : ℤ)) =
        {(2 : ℂ)} := by
      ext w
      simp only [zpow_zero, mem_range, mem_singleton_iff]
      exact ⟨fun ⟨_, hw⟩ ↦ by norm_num [← hw], fun hw ↦ ⟨1, by norm_num [hw]⟩⟩
    rw [htwo] at hrange
    obtain ⟨hm0, hn0⟩ := eq_zero_of_zpow_add_zpow_range_eq_singleton_two hrange
    exact hm0.trans hn0.symm
  · have hbset : boundarySumSet m n = boundarySumSet k k := by
      have hset1 : {w : ℂ | ∃ z : Circle, w = (z : ℂ) ^ m + (z : ℂ) ^ n} =
          Set.range (fun z : Circle ↦ (z : ℂ) ^ m + (z : ℂ) ^ n) := by
        ext w; simp [eq_comm]
      have hset2 : {w : ℂ | ∃ z : Circle, w = (z : ℂ) ^ k + (z : ℂ) ^ k} =
          Set.range (fun z : Circle ↦ (z : ℂ) ^ k + (z : ℂ) ^ k) := by
        ext w; simp [eq_comm]
      rw [boundarySumSet_def, boundarySumSet_def, hset1, hset2, hrange]
    rw [boundarySumSet_self_of_ne_zero hk] at hbset
    exact eq_of_boundarySumSet_eq_scaledCircle_two hbset

/-- For any surjective spectrally additive map `T` on `wienerPositiveCone`, `exponentMap T` is a
bijection on `ℤ`. -/
theorem bijective_exponentMap {T : wienerPositiveCone → wienerPositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    Function.Bijective (exponentMap T) :=
  ⟨injective_exponentMap hT_spec, surjective_exponentMap hT_surj hT_spec⟩

/-- Under spectral additivity on `wienerPositiveCone`, `exponentMap T 0 = 0`. -/
theorem exponentMap_zero {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    exponentMap T 0 = 0 := by
  have hspec := spectrum_apply_eq hT_spec (posCircleMonomial 0)
  rw [exponentMap_spec hT_spec 0, coe_posCircleMonomial, spectrum_wienerCircleSubalgebra_eq_range,
    spectrum_wienerCircleSubalgebra_eq_range] at hspec
  have heq : circleMonomial (exponentMap T 0) = circleMonomial 0 := by
    ext z
    have hmem :
        ((circleMonomial (exponentMap T 0) : wienerCircleSubalgebra) : C(Circle, ℂ)) z ∈
          Set.range
            (fun w : Circle ↦ ((circleMonomial 0 : wienerCircleSubalgebra) : C(Circle, ℂ)) w) :=
      hspec ▸ mem_range_self z
    obtain ⟨w, hw⟩ := hmem
    have hw' : ((circleMonomial 0 : wienerCircleSubalgebra) : C(Circle, ℂ)) w =
        ((circleMonomial (exponentMap T 0) : wienerCircleSubalgebra) : C(Circle, ℂ)) z := hw
    rw [coe_circleMonomial_apply, zpow_zero] at hw'
    rw [← hw', coe_circleMonomial_apply, zpow_zero]
  exact circleMonomial_injective heq

/-- Under spectral additivity on `wienerPositiveCone`, `T` fixes the constant unit monomial
`posCircleMonomial 0`. -/
theorem apply_posCircleMonomial_zero {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    T (posCircleMonomial 0) = posCircleMonomial 0 := by
  rw [posCircleMonomial_exponentMap_spec hT_spec 0, exponentMap_zero hT_spec]

/-- For any surjective spectrally additive map `T` on `wienerPositiveCone`, `exponentMap T` is
either the identity `n ↦ n` or negation `n ↦ -n`. -/
theorem exponentMap_eq_id_or_neg {T : wienerPositiveCone → wienerPositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    (∀ n : ℤ, exponentMap T n = n) ∨ (∀ n : ℤ, exponentMap T n = -n) := by
  have hbij := bijective_exponentMap hT_surj hT_spec
  have h0 := exponentMap_zero hT_spec
  have h1_ne_zero : exponentMap T 1 ≠ 0 := fun h10 ↦
    one_ne_zero (hbij.1 (h10.trans h0.symm))
  have hmul_or : ∀ {m : ℤ}, m ≠ 1 →
      exponentMap T m = exponentMap T 1 * m ∨ exponentMap T 1 = exponentMap T m * m := by
    intro m hm
    have hab : exponentMap T 1 ≠ exponentMap T m := fun heq ↦ hm (hbij.1 heq.symm)
    have hsp := (hT_spec (posCircleMonomial 1) (posCircleMonomial m)).symm
    rw [coe_posCircleMonomial, coe_posCircleMonomial, exponentMap_spec hT_spec 1,
      exponentMap_spec hT_spec m, spectrum_wienerCircleSubalgebra_eq_range,
      spectrum_wienerCircleSubalgebra_eq_range] at hsp
    have hrange :
        Set.range (fun z : Circle ↦ (z : ℂ) + (z : ℂ) ^ m) =
          Set.range (fun z : Circle ↦ (z : ℂ) ^ exponentMap T 1 + (z : ℂ) ^ exponentMap T m) := by
      simpa only [AddMemClass.coe_add, ContinuousMap.add_apply, coe_circleMonomial_apply,
        zpow_one] using hsp
    exact eq_mul_or_eq_mul_of_zpow_sum_range_eq hm hab hrange
  have hlarge : ∀ {m : ℤ}, (exponentMap T 1).natAbs < m.natAbs →
      exponentMap T m = exponentMap T 1 * m := by
    intro m hlt
    have h1_pos : 0 < (exponentMap T 1).natAbs := Int.natAbs_pos.mpr h1_ne_zero
    have hm_ne_one : m ≠ 1 := by
      rintro rfl
      lia
    rcases hmul_or hm_ne_one with hgood | hbad
    · exact hgood
    · exfalso
      have habs : (exponentMap T 1).natAbs = (exponentMap T m).natAbs * m.natAbs := by
        rw [hbad, Int.natAbs_mul]
      have hψm_pos : 1 ≤ (exponentMap T m).natAbs := by
        refine Nat.pos_of_ne_zero fun hz ↦ ?_
        rw [hz, zero_mul] at habs
        exact h1_pos.ne habs.symm
      have hle : m.natAbs ≤ (exponentMap T 1).natAbs := by
        rw [habs]
        exact Nat.le_mul_of_pos_left m.natAbs hψm_pos
      exact hlt.not_ge hle
  have h1_abs : (exponentMap T 1).natAbs = 1 := by
    let K : ℕ := (exponentMap T 1).natAbs
    have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr h1_ne_zero
    by_contra hK_ne
    have hK_ge : 2 ≤ K := by lia
    let M : ℕ := (Finset.range (2 * K + 1)).sup fun i : ℕ ↦ (exponentMap T ((i : ℤ) - K)).natAbs
    let y : ℤ := (K : ℤ) * ((M : ℤ) + 1) + 1
    obtain ⟨m, hm_y⟩ := hbij.2 y
    by_cases hm_le : m.natAbs ≤ K
    · have hi_mem : (m + K).toNat ∈ Finset.range (2 * K + 1) := by
        rw [Finset.mem_range]
        lia
      have hi_eq : (((m + K).toNat : ℕ) : ℤ) - K = m := by lia
      have h_le_M : (exponentMap T m).natAbs ≤ M := by
        have hsup :=
          Finset.le_sup (f := fun i : ℕ ↦ (exponentMap T ((i : ℤ) - K)).natAbs) hi_mem
        simpa only [hi_eq] using hsup
      rw [hm_y] at h_le_M
      have hy_gt : (M : ℤ) < y := by
        change (M : ℤ) < (K : ℤ) * ((M : ℤ) + 1) + 1
        have hK2 : (2 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK_ge
        have hM0 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
        nlinarith
      have hy_le : y ≤ (M : ℤ) :=
        (le_abs_self y).trans ((Int.natCast_natAbs y).symm ▸ Nat.cast_le.mpr h_le_M)
      linarith
    · have hm_gt : K < m.natAbs := Nat.lt_of_not_ge hm_le
      have hlin := (hlarge hm_gt).symm.trans hm_y
      have hunit : ∃ q : ℤ, (K : ℤ) * q = y := by
        rcases Int.natAbs_eq (exponentMap T 1) with hpos | hneg
        · refine ⟨m, ?_⟩
          have hpos' : exponentMap T 1 = (K : ℤ) := hpos
          rwa [← hpos']
        · refine ⟨-m, ?_⟩
          have hneg' : exponentMap T 1 = -(K : ℤ) := hneg
          rw [mul_neg, ← neg_mul, ← hneg']
          exact hlin
      obtain ⟨q, hq⟩ := hunit
      let d : ℤ := q - ((M : ℤ) + 1)
      have hd_eq : (K : ℤ) * d = 1 := by
        change (K : ℤ) * (q - ((M : ℤ) + 1)) = 1
        change (K : ℤ) * q = (K : ℤ) * ((M : ℤ) + 1) + 1 at hq
        linarith
      rcases le_or_gt d 0 with hd_nonpos | hd_pos
      · have hle0 : (K : ℤ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hd_nonpos
        linarith
      · have hd1 : 1 ≤ d := Int.add_one_le_iff.mpr hd_pos
        have hK2 : (2 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK_ge
        nlinarith
  have hall : ∀ n : ℤ, exponentMap T n = exponentMap T 1 * n := by
    intro n
    by_cases hn_gt : 1 < n.natAbs
    · exact hlarge (h1_abs.symm ▸ hn_gt)
    · have hn_cases : n = 0 ∨ n = 1 ∨ n = -1 := by lia
      rcases hn_cases with rfl | rfl | rfl
      · rw [h0, mul_zero]
      · rw [mul_one]
      · obtain ⟨k, hk⟩ := hbij.2 (-exponentMap T 1)
        have hk_le : k.natAbs ≤ 1 := by
          by_contra hk_not_le
          have hk_gt : 1 < k.natAbs := Nat.lt_of_not_ge hk_not_le
          have hk_eq := (hlarge (h1_abs.symm ▸ hk_gt)).symm.trans hk
          have habs := congrArg Int.natAbs hk_eq
          rw [Int.natAbs_mul, Int.natAbs_neg, h1_abs, one_mul] at habs
          lia
        have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by lia
        rcases hk_cases with rfl | rfl | rfl
        · exfalso
          rw [h0] at hk
          exact h1_ne_zero (neg_eq_zero.mp hk.symm)
        · exfalso
          exact h1_ne_zero (by linarith)
        · rw [hk, mul_neg_one]
  rcases Int.natAbs_eq (exponentMap T 1) with hpos | hneg
  · rw [h1_abs, Nat.cast_one] at hpos
    exact Or.inl fun n ↦ by rw [hall n, hpos, one_mul]
  · rw [h1_abs, Nat.cast_one] at hneg
    exact Or.inr fun n ↦ by rw [hall n, hneg, neg_one_mul]

/-! ### Uniqueness from spectral perturbations and main classification theorem -/

/-- If `f, g : wienerPositiveCone` satisfy
`spectrum ℂ (f + r • circleMonomial n) = spectrum ℂ (g + r • circleMonomial n)` for all `r > 0`
and `n ∈ {1, -1}`, then `f = g`. -/
theorem eq_of_spectrum_add_smul_monomial_eq {f g : wienerPositiveCone}
    (h : ∀ (r : ℝ), 0 < r → ∀ n : ℤ, (n = 1 ∨ n = -1) →
      spectrum ℂ ((f : wienerCircleSubalgebra) + (r : ℂ) • circleMonomial n) =
        spectrum ℂ ((g : wienerCircleSubalgebra) + (r : ℂ) • circleMonomial n)) :
    f = g := by
  have hcont : ((f : wienerCircleSubalgebra) : C(Circle, ℂ)) =
      ((g : wienerCircleSubalgebra) : C(Circle, ℂ)) := by
    refine eq_of_range_add_smul_zpow_eq fun r hr n hn ↦ ?_
    have hsp := h r hr n hn
    rw [spectrum_wienerCircleSubalgebra_eq_range,
      spectrum_wienerCircleSubalgebra_eq_range] at hsp
    simpa only [AddMemClass.coe_add, SetLike.val_smul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, coe_circleMonomial_apply, smul_eq_mul] using hsp
  exact Subtype.ext (Subtype.ext hcont)

/-- Cone-element form of `eq_of_spectrum_add_smul_monomial_eq` using `scaledPosCircleMonomial`. -/
theorem eq_of_spectrum_add_scaledPosCircleMonomial_eq {f g : wienerPositiveCone}
    (h : ∀ (r : ℝ) (hr : 0 < r) (n : ℤ), (n = 1 ∨ n = -1) →
      spectrum ℂ ((f : wienerCircleSubalgebra) +
          (scaledPosCircleMonomial r hr.le n : wienerCircleSubalgebra)) =
        spectrum ℂ ((g : wienerCircleSubalgebra) +
          (scaledPosCircleMonomial r hr.le n : wienerCircleSubalgebra))) :
    f = g := by
  refine eq_of_spectrum_add_smul_monomial_eq fun r hr n hn ↦ ?_
  simpa only [coe_scaledPosCircleMonomial] using h r hr n hn

private lemma eq_id_of_exponentMap_eq_id {T : wienerPositiveCone → wienerPositiveCone}
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)))
    (hψ : ∀ n : ℤ, exponentMap T n = n) (f : wienerPositiveCone) :
    T f = f := by
  refine eq_of_spectrum_add_scaledPosCircleMonomial_eq fun r hr n _ ↦ ?_
  have hmon : (scaledPosCircleMonomial r hr.le n : wienerCircleSubalgebra) =
      (T (scaledPosCircleMonomial r hr.le n) : wienerCircleSubalgebra) := by
    rw [coe_apply_scaledPosCircleMonomial hT_spec hr n, hψ n, coe_scaledPosCircleMonomial]
  conv_lhs => rw [hmon]
  exact hT_spec f (scaledPosCircleMonomial r hr.le n)

/-- Main classification theorem on `wienerPositiveCone`: every surjective spectrally additive map
`T : wienerPositiveCone → wienerPositiveCone` is either the identity `f ↦ f` or pointwise complex
conjugation `f ↦ star f`. -/
theorem eq_id_or_eq_star_of_surjective_spectrum_add
    {T : wienerPositiveCone → wienerPositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    (∀ f : wienerPositiveCone,
      (T f : wienerCircleSubalgebra) = (f : wienerCircleSubalgebra)) ∨
      (∀ f : wienerPositiveCone,
        (T f : wienerCircleSubalgebra) = star (f : wienerCircleSubalgebra)) := by
  rcases exponentMap_eq_id_or_neg hT_surj hT_spec with hid | hneg
  · exact Or.inl fun f ↦ congrArg Subtype.val (eq_id_of_exponentMap_eq_id hT_spec hid f)
  · right
    let tildeT : wienerPositiveCone → wienerPositiveCone :=
      fun f ↦ wienerPositiveConeInvEquiv (T f)
    have htilde_spec : ∀ f g : wienerPositiveCone,
        spectrum ℂ ((tildeT f : wienerCircleSubalgebra) + (tildeT g : wienerCircleSubalgebra)) =
          spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)) := by
      intro f g
      change spectrum ℂ
        ((wienerPositiveConeInvEquiv (T f) : wienerCircleSubalgebra) +
          (wienerPositiveConeInvEquiv (T g) : wienerCircleSubalgebra)) = _
      rw [coe_wienerPositiveConeInvEquiv_apply, coe_wienerPositiveConeInvEquiv_apply, ← map_add]
      exact (AlgEquiv.spectrum_eq wienerCircleInvEquiv.toAlgEquiv _).trans (hT_spec f g)
    have htilde_ψ : ∀ n : ℤ, exponentMap tildeT n = n := fun n ↦ by
      rw [exponentMap_eq_iff htilde_spec]
      change (wienerPositiveConeInvEquiv (T (posCircleMonomial n)) : wienerCircleSubalgebra) =
        circleMonomial n
      rw [coe_wienerPositiveConeInvEquiv_apply, exponentMap_spec hT_spec n, hneg n,
        wienerCircleInvEquiv_circleMonomial, neg_neg]
    intro f
    have htilde_id : (tildeT f : wienerCircleSubalgebra) = (f : wienerCircleSubalgebra) :=
      congrArg Subtype.val (eq_id_of_exponentMap_eq_id htilde_spec htilde_ψ f)
    change (wienerPositiveConeInvEquiv (T f) : wienerCircleSubalgebra) =
      (f : wienerCircleSubalgebra) at htilde_id
    rw [coe_wienerPositiveConeInvEquiv_apply] at htilde_id
    have hinv_eq :
        (T f : wienerCircleSubalgebra) = wienerCircleInvEquiv (f : wienerCircleSubalgebra) := by
      rw [← wienerCircleInvEquiv_involutive (T f : wienerCircleSubalgebra)]
      exact congrArg wienerCircleInvEquiv htilde_id
    rwa [wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone f.2] at hinv_eq

/-- Necessary and sufficient characterization of surjective spectrally additive self-maps of
`wienerPositiveCone`: a map `T` is surjective and preserves the spectrum of sums if and only if
`T = id` or `T = ⇑wienerPositiveConeStarEquiv`. -/
theorem surjective_and_spectrum_add_iff (T : wienerPositiveCone → wienerPositiveCone) :
    (Function.Surjective T ∧
      ∀ f g : wienerPositiveCone,
        spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
          spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) ↔
      (T = id ∨ T = ⇑wienerPositiveConeStarEquiv) := by
  constructor
  · rintro ⟨hsurj, hspec⟩
    rcases eq_id_or_eq_star_of_surjective_spectrum_add hsurj hspec with hid | hstar
    · exact Or.inl (funext fun f ↦ Subtype.ext (hid f))
    · exact Or.inr (funext fun f ↦
        Subtype.ext ((hstar f).trans (coe_wienerPositiveConeStarEquiv_apply f).symm))
  · rintro (rfl | rfl)
    · exact ⟨Function.surjective_id, fun _ _ ↦ rfl⟩
    · refine ⟨wienerPositiveConeStarEquiv.surjective, fun f g ↦ ?_⟩
      rw [coe_wienerPositiveConeStarEquiv_apply, coe_wienerPositiveConeStarEquiv_apply,
        ← wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone f.2,
        ← wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone g.2, ← map_add]
      exact AlgEquiv.spectrum_eq wienerCircleInvEquiv.toAlgEquiv _

/-- The two classified maps `id` and `⇑wienerPositiveConeStarEquiv` on `wienerPositiveCone` are
distinct, separated concretely at `posCircleMonomial 1`. -/
theorem id_ne_wienerPositiveConeStarEquiv :
    (id : wienerPositiveCone → wienerPositiveCone) ≠ ⇑wienerPositiveConeStarEquiv := by
  intro heq
  have h1 := congrArg (fun F : wienerPositiveCone → wienerPositiveCone ↦
    (F (posCircleMonomial 1) : wienerCircleSubalgebra)) heq
  rw [id_eq, coe_wienerPositiveConeStarEquiv_apply, coe_posCircleMonomial,
    star_circleMonomial] at h1
  have hinj := circleMonomial_injective h1
  lia

/-- Non-vacuity and branch-separation witness: both `id` and `⇑wienerPositiveConeStarEquiv`
simultaneously satisfy surjectivity and spectral additivity on `wienerPositiveCone`, and they are
distinct maps. -/
theorem id_and_starEquiv_surjective_spectrum_add_and_ne :
    (Function.Surjective (id : wienerPositiveCone → wienerPositiveCone) ∧
      ∀ f g : wienerPositiveCone,
        spectrum ℂ (((id f : wienerPositiveCone) : wienerCircleSubalgebra) +
            ((id g : wienerPositiveCone) : wienerCircleSubalgebra)) =
          spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) ∧
    (Function.Surjective (⇑wienerPositiveConeStarEquiv :
        wienerPositiveCone → wienerPositiveCone) ∧
      ∀ f g : wienerPositiveCone,
        spectrum ℂ ((wienerPositiveConeStarEquiv f : wienerCircleSubalgebra) +
            (wienerPositiveConeStarEquiv g : wienerCircleSubalgebra)) =
          spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) ∧
    (id : wienerPositiveCone → wienerPositiveCone) ≠ ⇑wienerPositiveConeStarEquiv :=
  ⟨(surjective_and_spectrum_add_iff id).mpr (Or.inl rfl),
    (surjective_and_spectrum_add_iff ⇑wienerPositiveConeStarEquiv).mpr (Or.inr rfl),
    id_ne_wienerPositiveConeStarEquiv⟩

/-! ### Positive isometric real-linear isomorphism extensions -/

private def wienerCircleStarRealLinearEquiv :
    wienerCircleSubalgebra ≃ₗ[ℝ] wienerCircleSubalgebra where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' r h := by
    rw [RingHom.id_apply]
    have hsmul₁ : r • h = (r : ℂ) • h := (algebraMap_smul ℂ r h).symm
    have hsmul₂ : r • star h = (r : ℂ) • star h := (algebraMap_smul ℂ r (star h)).symm
    rw [hsmul₁, hsmul₂, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- Every surjective spectrally additive map `T : wienerPositiveCone → wienerPositiveCone` extends
to an `ℝ`-linear isomorphism `L : wienerCircleSubalgebra ≃ₗ[ℝ] wienerCircleSubalgebra` mapping
`wienerPositiveCone` onto `wienerPositiveCone` and preserving `circleWienerNorm`. -/
theorem exists_realLinearEquiv_wienerNorm_isometry_extension
    {T : wienerPositiveCone → wienerPositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T f : wienerCircleSubalgebra) + (T g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra))) :
    ∃ L : wienerCircleSubalgebra ≃ₗ[ℝ] wienerCircleSubalgebra,
      (∀ f : wienerPositiveCone,
        L (f : wienerCircleSubalgebra) = (T f : wienerCircleSubalgebra)) ∧
      L '' (wienerPositiveCone : Set wienerCircleSubalgebra) = wienerPositiveCone ∧
      ∀ h : wienerCircleSubalgebra,
        circleWienerNorm (L h : Circle → ℂ) = circleWienerNorm (h : Circle → ℂ) := by
  rcases eq_id_or_eq_star_of_surjective_spectrum_add hT_surj hT_spec with hid | hstar
  · refine ⟨LinearEquiv.refl ℝ wienerCircleSubalgebra, fun f ↦ (hid f).symm, ?_, fun _ ↦ rfl⟩
    exact Set.image_id _
  · refine ⟨wienerCircleStarRealLinearEquiv, fun f ↦ (hstar f).symm, ?_, fun h ↦ ?_⟩
    · ext h
      simp only [mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨g, hg, hgh⟩ ↦ hgh ▸ star_mem_wienerPositiveCone hg,
        fun hh ↦ ⟨star h, star_mem_wienerPositiveCone hh, star_star h⟩⟩
    · change circleWienerNorm ((star h : wienerCircleSubalgebra) : Circle → ℂ) =
        circleWienerNorm (h : Circle → ℂ)
      rw [← norm_wienerCircleFourierEquiv, map_star, norm_star, norm_wienerCircleFourierEquiv]

private def positiveConeFourierEquiv : wienerPositiveCone ≃ lpOnePositiveCone where
  toFun f := ⟨wienerCircleFourierEquiv (f : wienerCircleSubalgebra),
    wienerCircleFourierEquiv_mem_lpOnePositiveCone_iff.mpr f.2⟩
  invFun a := ⟨wienerCircleFourierEquiv.symm (a : AddLpOneAlgebra ℤ), by
    rw [← wienerCircleFourierEquiv_mem_lpOnePositiveCone_iff, StarAlgEquiv.apply_symm_apply]
    exact a.2⟩
  left_inv f := Subtype.ext (wienerCircleFourierEquiv.symm_apply_apply f.1)
  right_inv a := Subtype.ext (wienerCircleFourierEquiv.apply_symm_apply a.1)

private lemma star_mem_lpOnePositiveCone {a : AddLpOneAlgebra ℤ} (ha : a ∈ lpOnePositiveCone) :
    star a ∈ lpOnePositiveCone := by
  rw [mem_lpOnePositiveCone_iff] at ha ⊢
  intro n
  rw [AddLpOneAlgebra.ofConv_star_apply]
  have hn := ha (-n)
  have hconj : star (a.ofConv (-n)) = a.ofConv (-n) :=
    Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hn).2.symm
  rwa [hconj]

private def lpOneStarLinearIsometryEquiv :
    AddLpOneAlgebra ℤ ≃ₗᵢ[ℝ] AddLpOneAlgebra ℤ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' r a := by
    rw [RingHom.id_apply]
    have hsmul₁ : r • a = (r : ℂ) • a := (algebraMap_smul ℂ r a).symm
    have hsmul₂ : r • star a = (r : ℂ) • star a := (algebraMap_smul ℂ r (star a)).symm
    rw [hsmul₁, hsmul₂, star_smul, Complex.star_def, Complex.conj_ofReal]
  norm_map' := norm_star

/-- Classification of surjective spectrally additive maps on `lpOnePositiveCone`: every such map
is either the identity `a ↦ a` or involution `a ↦ star a`. -/
theorem eq_id_or_eq_star_of_lpOne_surjective_spectrum_add
    {T : lpOnePositiveCone → lpOnePositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ a b : lpOnePositiveCone,
      spectrum ℂ ((T a : AddLpOneAlgebra ℤ) + (T b : AddLpOneAlgebra ℤ)) =
        spectrum ℂ ((a : AddLpOneAlgebra ℤ) + (b : AddLpOneAlgebra ℤ))) :
    (∀ a : lpOnePositiveCone, (T a : AddLpOneAlgebra ℤ) = (a : AddLpOneAlgebra ℤ)) ∨
      (∀ a : lpOnePositiveCone, (T a : AddLpOneAlgebra ℤ) = star (a : AddLpOneAlgebra ℤ)) := by
  let T' : wienerPositiveCone → wienerPositiveCone :=
    fun f ↦ positiveConeFourierEquiv.symm (T (positiveConeFourierEquiv f))
  have hT'_surj : Function.Surjective T' :=
    positiveConeFourierEquiv.symm.surjective.comp
      (hT_surj.comp positiveConeFourierEquiv.surjective)
  have hT'_spec : ∀ f g : wienerPositiveCone,
      spectrum ℂ ((T' f : wienerCircleSubalgebra) + (T' g : wienerCircleSubalgebra)) =
        spectrum ℂ ((f : wienerCircleSubalgebra) + (g : wienerCircleSubalgebra)) := by
    intro f g
    change spectrum ℂ
        (wienerCircleFourierEquiv.symm (T (positiveConeFourierEquiv f) : AddLpOneAlgebra ℤ) +
          wienerCircleFourierEquiv.symm (T (positiveConeFourierEquiv g) : AddLpOneAlgebra ℤ)) = _
    rw [← map_add]
    refine (AlgEquiv.spectrum_eq wienerCircleFourierEquiv.symm.toAlgEquiv _).trans ?_
    rw [hT_spec (positiveConeFourierEquiv f) (positiveConeFourierEquiv g)]
    change spectrum ℂ (wienerCircleFourierEquiv (f : wienerCircleSubalgebra) +
        wienerCircleFourierEquiv (g : wienerCircleSubalgebra)) = _
    rw [← map_add]
    exact AlgEquiv.spectrum_eq wienerCircleFourierEquiv.toAlgEquiv _
  rcases eq_id_or_eq_star_of_surjective_spectrum_add hT'_surj hT'_spec with hid | hstar
  · left
    intro a
    have ha := congrArg wienerCircleFourierEquiv (hid (positiveConeFourierEquiv.symm a))
    simpa [T', positiveConeFourierEquiv] using ha
  · right
    intro a
    have ha := congrArg wienerCircleFourierEquiv (hstar (positiveConeFourierEquiv.symm a))
    rw [map_star] at ha
    simpa [T', positiveConeFourierEquiv] using ha

/-- Every surjective spectrally additive map `T : lpOnePositiveCone → lpOnePositiveCone` extends
to a surjective `ℝ`-linear isometry `L : AddLpOneAlgebra ℤ ≃ₗᵢ[ℝ] AddLpOneAlgebra ℤ` mapping
`lpOnePositiveCone` onto `lpOnePositiveCone`. -/
theorem exists_lpOne_linearIsometryEquiv_extension
    {T : lpOnePositiveCone → lpOnePositiveCone}
    (hT_surj : Function.Surjective T)
    (hT_spec : ∀ a b : lpOnePositiveCone,
      spectrum ℂ ((T a : AddLpOneAlgebra ℤ) + (T b : AddLpOneAlgebra ℤ)) =
        spectrum ℂ ((a : AddLpOneAlgebra ℤ) + (b : AddLpOneAlgebra ℤ))) :
    ∃ L : AddLpOneAlgebra ℤ ≃ₗᵢ[ℝ] AddLpOneAlgebra ℤ,
      (∀ a : lpOnePositiveCone, L (a : AddLpOneAlgebra ℤ) = (T a : AddLpOneAlgebra ℤ)) ∧
      L '' (lpOnePositiveCone : Set (AddLpOneAlgebra ℤ)) = lpOnePositiveCone := by
  rcases eq_id_or_eq_star_of_lpOne_surjective_spectrum_add hT_surj hT_spec with hid | hstar
  · exact ⟨LinearIsometryEquiv.refl ℝ (AddLpOneAlgebra ℤ),
      fun a ↦ (hid a).symm, Set.image_id _⟩
  · refine ⟨lpOneStarLinearIsometryEquiv, fun a ↦ (hstar a).symm, ?_⟩
    ext a
    simp only [mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ star_mem_lpOnePositiveCone hb,
      fun ha ↦ ⟨star a, star_mem_lpOnePositiveCone ha, star_star a⟩⟩

end Papers.arxiv_2512_01173
