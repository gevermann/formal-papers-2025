module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, Chang Hyunwoong, Preskella
   Mrad, "A Bayesian Framework for Symmetry Inference in Chaotic Attractors", arXiv:2510.16509
   (v1), https://arxiv.org/abs/2510.16509. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_16509.TransformationGroups
public import «Papers».arxiv_2510_16509.WassersteinSymmetry

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.GroupTheory.GroupAction.CardCommute
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Dihedral Geometry, Fundamental Sectors, Equivariance, and Nested Subgroups

Formalizes Appendix A.1.2–A.1.4 (`app:dihedral`) and the nested dihedral subgroup lattice
($D_d \le D_n$ for $d \mid n$, Section 4.2) of Ghanem, Hyunwoong, and Mrad (`arXiv:2510.16509v1`):
$W_p$-invariance of the dihedral action on $\mathbb{C}$, the orbit-stabilizer trichotomy on
$\mathbb{C}$, closed-sector fundamental-domain coverage and sharp boundary uniqueness, the
non-surjectivity counterexample for the half-open sector $[0, \pi/n)$, the characterization of
$D_n$-equivariant maps, and the canonical nested dihedral embeddings $D_d \hookrightarrow D_n$.

## Main declarations

* `Papers.«arxiv-2510.16509».dihedralComplex_wasserstein_invariant`: $W_p$-invariance under $D_n$.
* `Papers.«arxiv-2510.16509».dihedralComplex_stabilizer_zero`,
  `dihedralComplex_orbit_zero`, `dihedralComplex_stabilizer_eq_zpowers_of_reflection`,
  `dihedralComplex_stabilizer_eq_bot_of_no_reflection`: exact orbit-stabilizer classification on
  $\mathbb{C}$.
* `Papers.«arxiv-2510.16509».dihedralComplex_sector_coverage`,
  `dihedralComplex_closed_sector_unique`, `dihedralComplex_sector_unique`,
  `dihedralComplex_halfOpen_sector_not_surjective`: closed-sector fundamental-domain theory and
  non-surjectivity of the half-open sector $[0, \pi/n)$.
* `Papers.«arxiv-2510.16509».dihedralComplex_isEquivariantMap_iff`: $D_n$-equivariance criterion.
* `Papers.«arxiv-2510.16509».dihedralEmbedOfDvd`, `dihedralSubgroupOfDvd`,
  `card_dihedralSubgroupOfDvd`, `dihedralSubgroupOfDvd_lt_of_dvd_of_lt`: canonical nested dihedral
  subgroups $D_d \le D_n$ for $d \mid n$.

## Source correspondence

* Appendix A.1.2 (`main.tex:385-399`): orbit/stabilizer trichotomy, closed-sector coverage and
  uniqueness, open-sector trivial stabilizers, and half-open sector non-surjectivity.
* Appendix A.1.3 (`main.tex:400-410`): `dihedralComplex_wasserstein_invariant`.
* Appendix A.1.4 (`main.tex:411-419`): `dihedralComplex_isEquivariantMap_iff`.
* Section 4.2 (`main.tex:231`): `dihedralEmbedOfDvd`, `dihedralSubgroupOfDvd`,
  `dihedralEmbedOfDvd_injective`, `card_dihedralSubgroupOfDvd`,
  `dihedralSubgroupOfDvd_lt_of_dvd_of_lt`.
-/

public section

namespace Papers.arxiv_2510_16509

open scoped Real ComplexConjugate Papers.arxiv_2510_16509

/-! ### Appendix A.1.2 & A.1.3: Wasserstein Invariance, Orbits, Isotropies, and Sectors -/

section DihedralOrbitsAndSectors

/-- Wasserstein invariance under the dihedral action: $W_p(g X, g Y) = W_p(X, Y)$ for all
$g \in D_n$. -/
theorem dihedralComplex_wasserstein_invariant (n : ℕ) (p : ℝ) (g : DihedralGroup n) {N : ℕ}
    (X Y : Fin N → ℂ) :
    empiricalWassersteinDist p (g • X) (g • Y) = empiricalWassersteinDist p X Y :=
  empiricalWassersteinDist_comp p (dihedralComplex_dist_smul n g) X Y

/-- At the origin `z = 0`, the isotropy subgroup is all of `DihedralGroup n`. -/
@[simp]
theorem dihedralComplex_stabilizer_zero (n : ℕ) :
    MulAction.stabilizer (DihedralGroup n) (0 : ℂ) = ⊤ := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_top, iff_true]
  cases g <;> simp

/-- At the origin `z = 0`, the orbit is the singleton `{0}`. -/
@[simp]
theorem dihedralComplex_orbit_zero (n : ℕ) :
    MulAction.orbit (DihedralGroup n) (0 : ℂ) = {0} := by
  ext w
  simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    cases g <;> simp
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

/-- For `z ≠ 0` and `n ≠ 0`, a rotation `r k` fixes `z` if and only if `k = 0`. -/
theorem dihedralComplex_r_smul_eq_self_iff {n : ℕ} [NeZero n] {z : ℂ} (hz : z ≠ 0) (k : ZMod n) :
    (DihedralGroup.r k : DihedralGroup n) • z = z ↔ k = 0 := by
  rw [dihedralComplex_r_smul]
  constructor
  · intro h
    have h1 : dihedralRoot n ^ k.val * z = 1 * z := by simpa using h
    exact dihedralRoot_pow_eq_one_iff.mp (mul_right_cancel₀ hz h1)
  · rintro rfl
    simp

/-- For `z ≠ 0` and `n ≠ 0`, at most one reflection `sr k` can fix `z`. -/
theorem dihedralComplex_sr_unique_fix {n : ℕ} [NeZero n] {z : ℂ} (hz : z ≠ 0) {k₁ k₂ : ZMod n}
    (h₁ : (DihedralGroup.sr k₁ : DihedralGroup n) • z = z)
    (h₂ : (DihedralGroup.sr k₂ : DihedralGroup n) • z = z) :
    k₁ = k₂ := by
  have hr : (DihedralGroup.r (k₂ - k₁) : DihedralGroup n) • z = z := by
    rw [← DihedralGroup.sr_mul_sr, mul_smul, h₂, h₁]
  exact sub_eq_zero.mp ((dihedralComplex_r_smul_eq_self_iff hz (k₂ - k₁)).mp hr) |>.symm

private lemma natCard_zpowers_dihedralSr {n : ℕ} (k : ZMod n) :
    Nat.card (Subgroup.zpowers (DihedralGroup.sr k)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨1, one_mem _⟩, ⟨DihedralGroup.sr k, Subgroup.mem_zpowers _⟩, ?_, ?_⟩
  · exact Subtype.coe_ne_coe.mp (TauCeti.dihedralSr_ne_one k).symm
  · ext ⟨g, hg⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
    exact iff_true_intro (TauCeti.mem_zpowers_dihedralSr_iff.mp hg)

/-- Reflection-axis isotropy and orbit: if `z ≠ 0` lies on the reflection axis of `sr k`, then
its stabilizer is `{1, sr k}` of order `2` and its orbit has cardinality `n`. -/
theorem dihedralComplex_stabilizer_eq_zpowers_of_reflection {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ≠ 0) {k : ZMod n} (hk : (DihedralGroup.sr k : DihedralGroup n) • z = z) :
    MulAction.stabilizer (DihedralGroup n) z = Subgroup.zpowers (DihedralGroup.sr k) ∧
      Nat.card (MulAction.stabilizer (DihedralGroup n) z) = 2 ∧
      Nat.card (MulAction.orbit (DihedralGroup n) z) = n := by
  classical
  have hstab :
      MulAction.stabilizer (DihedralGroup n) z = Subgroup.zpowers (DihedralGroup.sr k) := by
    ext g
    rw [MulAction.mem_stabilizer_iff, TauCeti.mem_zpowers_dihedralSr_iff]
    cases g with
    | r i =>
      rw [dihedralComplex_r_smul_eq_self_iff hz, DihedralGroup.one_def, DihedralGroup.r.injEq]
      simp only [reduceCtorEq, or_false]
    | sr i =>
      have hne : (DihedralGroup.sr i : DihedralGroup n) ≠ 1 := TauCeti.dihedralSr_ne_one i
      simp only [hne, DihedralGroup.sr.injEq, false_or]
      exact ⟨fun hi ↦ dihedralComplex_sr_unique_fix hz hi hk, fun hi ↦ hi ▸ hk⟩
  have hstab_card : Nat.card (MulAction.stabilizer (DihedralGroup n) z) = 2 := by
    rw [hstab]
    exact natCard_zpowers_dihedralSr k
  let _ : Fintype (MulAction.orbit (DihedralGroup n) z) := Set.fintypeRange _
  have horb_mul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (DihedralGroup n) z
  simp only [Nat.card_eq_fintype_card] at hstab_card horb_mul ⊢
  rw [hstab_card, DihedralGroup.card] at horb_mul
  refine ⟨hstab, hstab_card, by omega⟩

/-- Generic-point isotropy and orbit: if `z ≠ 0` does not lie on any reflection axis, then its
stabilizer `G_z` is trivial (`|G_z| = 1`) and its orbit `G(z)` is free of cardinality `2n`. -/
theorem dihedralComplex_stabilizer_eq_bot_of_no_reflection {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ≠ 0) (hno : ∀ k : ZMod n, (DihedralGroup.sr k : DihedralGroup n) • z ≠ z) :
    MulAction.stabilizer (DihedralGroup n) z = ⊥ ∧
      Nat.card (MulAction.stabilizer (DihedralGroup n) z) = 1 ∧
      Nat.card (MulAction.orbit (DihedralGroup n) z) = 2 * n := by
  classical
  have hstab : MulAction.stabilizer (DihedralGroup n) z = ⊥ := by
    ext g
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    cases g with
    | r i =>
      rw [dihedralComplex_r_smul_eq_self_iff hz, DihedralGroup.one_def, DihedralGroup.r.injEq]
    | sr i =>
      exact ⟨fun hi ↦ absurd hi (hno i), fun h ↦ absurd h (TauCeti.dihedralSr_ne_one i)⟩
  have hstab_card : Nat.card (MulAction.stabilizer (DihedralGroup n) z) = 1 := by
    rw [hstab, Subgroup.card_bot]
  let _ : Fintype (MulAction.orbit (DihedralGroup n) z) := Set.fintypeRange _
  have horb_mul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (DihedralGroup n) z
  simp only [Nat.card_eq_fintype_card] at hstab_card horb_mul ⊢
  rw [hstab_card, DihedralGroup.card] at horb_mul
  exact ⟨hstab, hstab_card, by omega⟩

private lemma dihedralRoot_pow_intCast {n : ℕ} [NeZero n] (m : ℤ) :
    dihedralRoot n ^ (m : ZMod n).val =
      Complex.exp (2 * Real.pi * (m : ℂ) * Complex.I / (n : ℂ)) := by
  rw [dihedralRoot_def, ← Complex.exp_nat_mul]
  have hdvd : (n : ℤ) ∣ (((m : ZMod n).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdvd
  have hkc : ((m : ZMod n).val : ℂ) = (m : ℂ) + (q : ℂ) * (n : ℂ) := by
    have : ((m : ZMod n).val : ℤ) = m + q * (n : ℤ) := by linarith
    exact_mod_cast this
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmod : ((m : ZMod n).val : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      2 * Real.pi * (m : ℂ) * Complex.I / (n : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hkc]
    field_simp [hnc]
  rw [hmod, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Sector fundamental-domain coverage: for `n ≠ 0`, every `z : ℂ` is in the
`DihedralGroup n`-orbit of a point `r * exp(i θ)` with `0 ≤ r` and `0 ≤ θ ≤ π / n`. -/
theorem dihedralComplex_sector_coverage {n : ℕ} [NeZero n] (z : ℂ) :
    ∃ (g : DihedralGroup n) (r θ : ℝ),
      0 ≤ r ∧ 0 ≤ θ ∧ θ ≤ Real.pi / (n : ℝ) ∧
        z = g • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hstep_pos : 0 < 2 * Real.pi / (n : ℝ) := div_pos Real.two_pi_pos hn_pos
  let α : ℝ := Complex.arg z
  let m : ℤ := Int.floor (α / (2 * Real.pi / (n : ℝ)))
  have hm_le : (m : ℝ) * (2 * Real.pi / (n : ℝ)) ≤ α :=
    (le_div_iff₀ hstep_pos).mp (Int.floor_le _)
  have hm_lt : α < ((m : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) :=
    (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one _)
  let φ : ℝ := α - (m : ℝ) * (2 * Real.pi / (n : ℝ))
  have hφ_nonneg : 0 ≤ φ := sub_nonneg.mpr hm_le
  have hφ_lt : φ < 2 * Real.pi / (n : ℝ) := by dsimp [φ]; linarith
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  let k₀ : ZMod n := (m : ZMod n)
  have hk₀ : (DihedralGroup.r k₀ : DihedralGroup n) •
      ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = z := by
    rw [dihedralComplex_r_smul, dihedralRoot_pow_intCast m, ← mul_assoc, mul_comm (Complex.exp _),
      mul_assoc, ← Complex.exp_add]
    conv_rhs => rw [hpolar]
    congr 2
    change 2 * Real.pi * (m : ℂ) * Complex.I / (n : ℂ) +
      ((α - (m : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I
    push_cast
    field_simp [hnc]
    ring
  by_cases hφ_half : φ ≤ Real.pi / (n : ℝ)
  · exact ⟨DihedralGroup.r k₀, ‖z‖, φ, norm_nonneg z, hφ_nonneg, hφ_half, hk₀.symm⟩
  · push Not at hφ_half
    let θ : ℝ := 2 * Real.pi / (n : ℝ) - φ
    have hθ_nonneg : 0 ≤ θ := by simp only [θ]; linarith
    have hθ_le : θ ≤ Real.pi / (n : ℝ) := by
      have h2pi : 2 * Real.pi / (n : ℝ) = Real.pi / (n : ℝ) + Real.pi / (n : ℝ) := by ring
      simp only [θ]; linarith
    refine ⟨DihedralGroup.r k₀ * (DihedralGroup.r 1 * DihedralGroup.sr 0), ‖z‖, θ,
      norm_nonneg z, hθ_nonneg, hθ_le, ?_⟩
    have hpow1 : dihedralRoot n ^ (1 : ZMod n).val =
        Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
      simpa using dihedralRoot_pow_intCast (n := n) 1
    rw [mul_smul, dihedralComplex_r_mul_sr0_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, hpow1, ← mul_assoc,
      mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I / (n : ℂ) + (θ : ℂ) * -Complex.I) =
          Complex.exp ((φ : ℂ) * Complex.I) := by
      congr 1
      simp only [θ]
      push_cast
      field_simp [hnc]
      ring
    rw [hexp_eq, hk₀]

private lemma dihedralRoot_pow_eq_exp_ofReal (n : ℕ) (k : ZMod n) :
    dihedralRoot n ^ k.val =
      Complex.exp (((k.val : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) * Complex.I) := by
  rw [dihedralRoot_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Sharp closed-sector uniqueness: for `n ≠ 0`, two points `z₁ = r₁ * exp(i θ₁)` and
`z₂ = r₂ * exp(i θ₂)` in the closed fundamental sector `0 < r`, `0 ≤ θ ≤ π / n` lie in the same
`DihedralGroup n`-orbit (`g • z₁ = z₂`) only if `r₁ = r₂`, `θ₁ = θ₂`, and either `g = 1`, or
(`θ₁ = 0` and `g = sr 0`), or (`θ₁ = π / n` and `g = sr (-1)`). -/
theorem dihedralComplex_closed_sector_unique {n : ℕ} [NeZero n] {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ₁_nonneg : 0 ≤ θ₁) (hθ₁_le : θ₁ ≤ Real.pi / (n : ℝ))
    (hθ₂_nonneg : 0 ≤ θ₂) (hθ₂_le : θ₂ ≤ Real.pi / (n : ℝ))
    {g : DihedralGroup n}
    (hg : g • ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) =
      (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    r₁ = r₂ ∧ θ₁ = θ₂ ∧
      (g = 1 ∨ (θ₁ = 0 ∧ g = DihedralGroup.sr 0) ∨
        (θ₁ = Real.pi / (n : ℝ) ∧ g = DihedralGroup.sr (-1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnorm := congrArg norm hg
  simp only [dihedralComplex_norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr₁, abs_of_pos hr₂, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  subst hnorm
  have hr₁c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hexp_smul :
      g • Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    cases g with
    | r k =>
      rw [dihedralComplex_r_smul] at hg ⊢
      exact mul_left_cancel₀ hr₁c (by linear_combination hg)
    | sr k =>
      rw [dihedralComplex_sr_smul, Complex.star_def] at hg ⊢
      rw [map_mul, Complex.conj_ofReal] at hg
      exact mul_left_cancel₀ hr₁c (by linear_combination hg)
  have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
  cases g with
  | r k =>
    rw [dihedralComplex_r_smul, dihedralRoot_pow_eq_exp_ofReal, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int] at hexp_smul
    obtain ⟨m, hm⟩ := hexp_smul
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, h2pi_re] at him
    have hmul_n : ((k.val : ℝ) - (m : ℝ) * (n : ℝ)) * (2 * Real.pi) = (θ₂ - θ₁) * (n : ℝ) := by
      have h1 : ((k.val : ℝ) * (2 * Real.pi / (n : ℝ)) + θ₁) * (n : ℝ) =
          (θ₂ + (m : ℝ) * (2 * Real.pi)) * (n : ℝ) := congrArg (· * (n : ℝ)) him
      have h2 : (k.val : ℝ) * (2 * Real.pi / (n : ℝ)) * (n : ℝ) =
          (k.val : ℝ) * (2 * Real.pi) := by field_simp [hn_ne]
      linarith
    have hθ_diff_le : (θ₂ - θ₁) * (n : ℝ) ≤ Real.pi := by
      calc (θ₂ - θ₁) * (n : ℝ) ≤ (Real.pi / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
        _ = Real.pi := div_mul_cancel₀ _ hn_ne
    have hθ_diff_ge : -Real.pi ≤ (θ₂ - θ₁) * (n : ℝ) := by
      calc -Real.pi = -(Real.pi / (n : ℝ)) * (n : ℝ) := by field_simp [hn_ne]
        _ ≤ (θ₂ - θ₁) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    have hkm_int_lt : (k.val : ℤ) - m * (n : ℤ) < 1 := by
      have h := lt_of_mul_lt_mul_right
        (show ((k.val : ℝ) - (m : ℝ) * (n : ℝ)) * (2 * Real.pi) < 1 * (2 * Real.pi) by
          linarith [Real.pi_pos]) Real.two_pi_pos.le
      exact_mod_cast h
    have hkm_int_gt : (-1 : ℤ) < (k.val : ℤ) - m * (n : ℤ) := by
      have h := lt_of_mul_lt_mul_right
        (show (-1 : ℝ) * (2 * Real.pi) < ((k.val : ℝ) - (m : ℝ) * (n : ℝ)) * (2 * Real.pi) by
          linarith [Real.pi_pos]) Real.two_pi_pos.le
      exact_mod_cast h
    have hkm_zero : (k.val : ℤ) - m * (n : ℤ) = 0 := by omega
    have hkm_real_zero : (k.val : ℝ) - (m : ℝ) * (n : ℝ) = 0 := by exact_mod_cast hkm_zero
    have hθ_eq : θ₁ = θ₂ := by
      have h0 : (θ₂ - θ₁) * (n : ℝ) = 0 := by rw [← hmul_n, hkm_real_zero, zero_mul]
      linarith [(mul_eq_zero.mp h0).resolve_right hn_ne]
    have hk0 : k = 0 := by
      rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
      exact Int.ofNat_dvd.mp ⟨m, by linarith⟩
    exact ⟨rfl, hθ_eq, Or.inl (hk0 ▸ DihedralGroup.r_zero)⟩
  | sr k =>
    rw [dihedralComplex_sr_smul, inv_pow, dihedralRoot_pow_eq_exp_ofReal, ← Complex.exp_neg,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hexp_smul
    obtain ⟨m, hm⟩ := hexp_smul
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, h2pi_re] at him
    have hmul_n : (-(k.val : ℝ) - (m : ℝ) * (n : ℝ)) * (2 * Real.pi) = (θ₁ + θ₂) * (n : ℝ) := by
      have h1 : (-((k.val : ℝ) * (2 * Real.pi / (n : ℝ))) + θ₁ * -1) * (n : ℝ) =
          (θ₂ + (m : ℝ) * (2 * Real.pi)) * (n : ℝ) := congrArg (· * (n : ℝ)) him
      have h2 : (k.val : ℝ) * (2 * Real.pi / (n : ℝ)) * (n : ℝ) =
          (k.val : ℝ) * (2 * Real.pi) := by field_simp [hn_ne]
      linarith
    have h2pi : 2 * Real.pi / (n : ℝ) = Real.pi / (n : ℝ) + Real.pi / (n : ℝ) := by ring
    have hθ_sum_le : (θ₁ + θ₂) * (n : ℝ) ≤ 2 * Real.pi := by
      calc (θ₁ + θ₂) * (n : ℝ) ≤ (2 * Real.pi / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
        _ = 2 * Real.pi := div_mul_cancel₀ _ hn_ne
    have hθ_sum_nonneg : 0 ≤ (θ₁ + θ₂) * (n : ℝ) := mul_nonneg (by linarith) hn_pos.le
    have hkm_int_le : -(k.val : ℤ) - m * (n : ℤ) ≤ 1 := by
      have h := le_of_mul_le_mul_right
        (show (-(k.val : ℝ) - (m : ℝ) * (n : ℝ)) * (2 * Real.pi) ≤ 1 * (2 * Real.pi) by linarith)
        Real.two_pi_pos
      exact_mod_cast h
    have hkm_int_nonneg : (0 : ℤ) ≤ -(k.val : ℤ) - m * (n : ℤ) := by
      have h := le_of_mul_le_mul_right
        (show (0 : ℝ) * (2 * Real.pi) ≤ (-(k.val : ℝ) - (m : ℝ) * (n : ℝ)) * (2 * Real.pi) by
          linarith) Real.two_pi_pos
      exact_mod_cast h
    have hcases : -(k.val : ℤ) - m * (n : ℤ) = 0 ∨ -(k.val : ℤ) - m * (n : ℤ) = 1 := by omega
    rcases hcases with hkm_zero | hkm_one
    · have hkm_real_zero : -(k.val : ℝ) - (m : ℝ) * (n : ℝ) = 0 := by exact_mod_cast hkm_zero
      have hθ_sum0 : θ₁ + θ₂ = 0 := by
        have h0 : (θ₁ + θ₂) * (n : ℝ) = 0 := by rw [← hmul_n, hkm_real_zero, zero_mul]
        exact (mul_eq_zero.mp h0).resolve_right hn_ne
      have hk0 : k = 0 := by
        rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
        exact Int.ofNat_dvd.mp ⟨-m, by linarith⟩
      exact ⟨rfl, by linarith, Or.inr (Or.inl ⟨by linarith, by rw [hk0]⟩)⟩
    · have hkm_real_one : -(k.val : ℝ) - (m : ℝ) * (n : ℝ) = 1 := by exact_mod_cast hkm_one
      have hθ_sum_eq : θ₁ + θ₂ = 2 * Real.pi / (n : ℝ) := by
        have h0 : (θ₁ + θ₂) * (n : ℝ) = 2 * Real.pi := by rw [← hmul_n, hkm_real_one, one_mul]
        field_simp [hn_ne]; linarith
      have hk_neg_one : k = -1 := by
        have hadd0 : (k : ZMod n) + 1 = 0 := by
          have hcast : (((k.val : ℤ) + 1 : ℤ) : ZMod n) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr ⟨-m, by linarith⟩
          simpa using hcast
        exact eq_neg_of_add_eq_zero_left hadd0
      exact ⟨rfl, by linarith, Or.inr (Or.inr ⟨by linarith, by rw [hk_neg_one]⟩)⟩

/-- Half-open sector uniqueness: for `n ≠ 0`, two points `z₁ = r₁ * exp(i θ₁)` and
`z₂ = r₂ * exp(i θ₂)` in the half-open fundamental sector `0 < r`, `0 ≤ θ < π / n` lie in the
same `DihedralGroup n`-orbit (`g • z₁ = z₂`) only if `r₁ = r₂`, `θ₁ = θ₂`, and either `g = 1` or
(`θ₁ = 0` and `g = sr 0`). -/
theorem dihedralComplex_sector_unique {n : ℕ} [NeZero n] {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ₁_nonneg : 0 ≤ θ₁) (hθ₁_lt : θ₁ < Real.pi / (n : ℝ))
    (hθ₂_nonneg : 0 ≤ θ₂) (hθ₂_lt : θ₂ < Real.pi / (n : ℝ))
    {g : DihedralGroup n}
    (hg : g • ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) =
      (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    r₁ = r₂ ∧ θ₁ = θ₂ ∧ (g = 1 ∨ (θ₁ = 0 ∧ g = DihedralGroup.sr 0)) := by
  obtain ⟨hr, hθ, hcases⟩ :=
    dihedralComplex_closed_sector_unique hr₁ hr₂ hθ₁_nonneg hθ₁_lt.le hθ₂_nonneg hθ₂_lt.le hg
  refine ⟨hr, hθ, ?_⟩
  rcases hcases with h1 | h2 | ⟨hpi, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd hpi hθ₁_lt.ne

/-- Non-surjectivity of the half-open sector `[0, π / n)`: the boundary point `exp(i π / n)` is
not in the `DihedralGroup n`-orbit of any point `r * exp(i θ)` with `0 ≤ r` and `0 ≤ θ < π / n`. -/
theorem dihedralComplex_halfOpen_sector_not_surjective {n : ℕ} [NeZero n] :
    ¬ ∃ (g : DihedralGroup n) (r θ : ℝ),
      0 ≤ r ∧ 0 ≤ θ ∧ θ < Real.pi / (n : ℝ) ∧
        Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          g • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rintro ⟨g, r, θ, hr_nonneg, hθ_nonneg, hθ_lt, heq⟩
  have hr_eq : r = 1 := by
    have hnorm := congrArg norm heq
    simp only [dihedralComplex_norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    exact hnorm.symm
  have hpi_nonneg : 0 ≤ Real.pi / (n : ℝ) := div_nonneg Real.pi_pos.le (Nat.cast_nonneg n)
  have hsmul :
      g • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((1 : ℝ) : ℂ) * Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    simpa using heq.symm
  have hθ_eq :=
    (dihedralComplex_closed_sector_unique (hr_eq ▸ zero_lt_one) zero_lt_one hθ_nonneg hθ_lt.le
      hpi_nonneg le_rfl hsmul).2.1
  exact hθ_lt.ne hθ_eq

/-- Trivial stabilizers on the open interior sector: for `n ≠ 0`, any point `z = r * exp(i θ)`
with `0 < r` and `0 < θ < π / n` has trivial stabilizer `⊥`. -/
theorem dihedralComplex_open_sector_stabilizer_eq_bot {n : ℕ} [NeZero n] {r θ : ℝ}
    (hr : 0 < r) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / (n : ℝ)) :
    MulAction.stabilizer (DihedralGroup n)
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = ⊥ := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ one_smul _ _⟩
  rcases (dihedralComplex_sector_unique hr hr hθ_pos.le hθ_lt hθ_pos.le hθ_lt hg).2.2 with
    rfl | ⟨hθ0, _⟩
  · rfl
  · exact absurd hθ0 hθ_pos.ne'

end DihedralOrbitsAndSectors

/-! ### Appendix A.1.4: $D_n$-Equivariant Maps on $\mathbb{C}$ -/

section DihedralEquivariance

/-- $D_n$-equivariance characterization: a map `f : ℂ → ℂ` is `DihedralGroup n`-equivariant if
and only if it commutes with every rotation `z ↦ ζ_n^k z` and every reflection
`z ↦ ζ_n^k \overline{z}`. -/
theorem dihedralComplex_isEquivariantMap_iff (n : ℕ) (f : ℂ → ℂ) :
    isEquivariantMap (G := DihedralGroup n) f ↔
      (∀ (k : ZMod n) (z : ℂ), f (dihedralRoot n ^ k.val * z) = dihedralRoot n ^ k.val * f z) ∧
        (∀ (k : ZMod n) (z : ℂ),
          f (dihedralRoot n ^ k.val * star z) = dihedralRoot n ^ k.val * star (f z)) := by
  rw [isEquivariantMap_def]
  constructor
  · intro hf
    refine ⟨fun k z ↦ ?_, fun k z ↦ ?_⟩
    · have h := hf (DihedralGroup.r k) z
      rwa [dihedralComplex_r_smul, dihedralComplex_r_smul] at h
    · have h := hf (DihedralGroup.r k * DihedralGroup.sr 0) z
      rwa [dihedralComplex_r_mul_sr0_smul, dihedralComplex_r_mul_sr0_smul] at h
  · rintro ⟨hrot, hrefl⟩ g z
    cases g with
    | r k =>
      have h := hrot k z
      rwa [← dihedralComplex_r_smul, ← dihedralComplex_r_smul] at h
    | sr k =>
      have hsr :
          (DihedralGroup.sr k : DihedralGroup n) = DihedralGroup.r (-k) * DihedralGroup.sr 0 := by
        simp
      rw [hsr]
      have h := hrefl (-k) z
      rwa [← dihedralComplex_r_mul_sr0_smul, ← dihedralComplex_r_mul_sr0_smul] at h

end DihedralEquivariance

/-! ### Nested Dihedral Subgroups $D_d \le D_n$ for $d \mid n$ -/

section NestedDihedralSubgroups

private lemma zmod_scale_add {d n : ℕ} [NeZero d] (hd : d ∣ n) (i j : ZMod d) :
    (((n / d) * (i + j).val : ℕ) : ZMod n) =
      (((n / d) * i.val : ℕ) : ZMod n) + (((n / d) * j.val : ℕ) : ZMod n) := by
  have hmul_d : (n / d) * d = n := Nat.div_mul_cancel hd
  have hdiv := Nat.div_add_mod (i.val + j.val) d
  have hnat :
      (n / d) * (i.val + j.val) =
        n * ((i.val + j.val) / d) + (n / d) * ((i.val + j.val) % d) := by
    calc (n / d) * (i.val + j.val)
        = (n / d) * (d * ((i.val + j.val) / d) + (i.val + j.val) % d) := by rw [hdiv]
      _ = ((n / d) * d) * ((i.val + j.val) / d) + (n / d) * ((i.val + j.val) % d) := by ring
      _ = n * ((i.val + j.val) / d) + (n / d) * ((i.val + j.val) % d) := by rw [hmul_d]
  have hcast := congrArg (Nat.cast : ℕ → ZMod n) hnat
  rw [ZMod.val_add]
  simpa [Nat.mul_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast.symm

private lemma zmod_scale_sub {d n : ℕ} [NeZero d] (hd : d ∣ n) (i j : ZMod d) :
    (((n / d) * (j - i).val : ℕ) : ZMod n) =
      (((n / d) * j.val : ℕ) : ZMod n) - (((n / d) * i.val : ℕ) : ZMod n) := by
  have h := zmod_scale_add hd (j - i) i
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Canonical group embedding `DihedralGroup d →* DihedralGroup n` for `d ∣ n` (with `d ≠ 0`),
scaling rotation indices by `n / d`. -/
def dihedralEmbedOfDvd {d n : ℕ} [NeZero d] (hd : d ∣ n) :
    DihedralGroup d →* DihedralGroup n where
  toFun
    | .r k => .r (((n / d) * k.val : ℕ) : ZMod n)
    | .sr k => .sr (((n / d) * k.val : ℕ) : ZMod n)
  map_one' := by
    change DihedralGroup.r (((n / d) * (0 : ZMod d).val : ℕ) : ZMod n) = 1
    simp [DihedralGroup.r_zero]
  map_mul' g₁ g₂ := by
    cases g₁ <;> cases g₂ <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, zmod_scale_add hd, zmod_scale_sub hd]

@[simp]
theorem dihedralEmbedOfDvd_r {d n : ℕ} [NeZero d] (hd : d ∣ n) (k : ZMod d) :
    dihedralEmbedOfDvd hd (.r k) = .r (((n / d) * k.val : ℕ) : ZMod n) := by
  rfl

@[simp]
theorem dihedralEmbedOfDvd_sr {d n : ℕ} [NeZero d] (hd : d ∣ n) (k : ZMod d) :
    dihedralEmbedOfDvd hd (.sr k) = .sr (((n / d) * k.val : ℕ) : ZMod n) := by
  rfl

private lemma zmod_scale_val {d n : ℕ} [NeZero d] [NeZero n] (hd : d ∣ n) (k : ZMod d) :
    ((((n / d) * k.val : ℕ) : ZMod n)).val = (n / d) * k.val := by
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (NeZero.pos d)
  have hlt : (n / d) * k.val < n := by
    calc (n / d) * k.val < (n / d) * d := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) hq_pos
      _ = n := Nat.div_mul_cancel hd
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- For `d ∣ n` with `d, n ≠ 0`, `dihedralEmbedOfDvd hd` is injective. -/
theorem dihedralEmbedOfDvd_injective {d n : ℕ} [NeZero d] [NeZero n] (hd : d ∣ n) :
    Function.Injective (dihedralEmbedOfDvd hd) := by
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (NeZero.pos d)
  have hinj : ∀ {i j : ZMod d},
      ((((n / d) * i.val : ℕ) : ZMod n) = (((n / d) * j.val : ℕ) : ZMod n)) → i = j := by
    intro i j h
    have hval := congrArg ZMod.val h
    rw [zmod_scale_val hd, zmod_scale_val hd] at hval
    exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left hq_pos hval)
  intro g₁ g₂ h
  cases g₁ <;> cases g₂ <;>
    simp only [dihedralEmbedOfDvd_r, dihedralEmbedOfDvd_sr, DihedralGroup.r.injEq,
      DihedralGroup.sr.injEq, reduceCtorEq] at h ⊢
  · exact hinj h
  · exact hinj h

/-- The canonical embedding `D_d →* D_n` is compatible with the complex action on `ℂ`. -/
theorem dihedralEmbedOfDvd_smul {d n : ℕ} [NeZero d] [NeZero n] (hd : d ∣ n)
    (g : DihedralGroup d) (z : ℂ) :
    dihedralEmbedOfDvd hd g • z = g • z := by
  have hroot : dihedralRoot n ^ (n / d) = dihedralRoot d := by
    rw [dihedralRoot_def, dihedralRoot_def, ← Complex.exp_nat_mul]
    congr 1
    have hmul : ((n / d : ℕ) : ℂ) * (d : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [← hmul]; field_simp [hd0, hn0]
  cases g with
  | r k =>
    rw [dihedralEmbedOfDvd_r, dihedralComplex_r_smul, dihedralComplex_r_smul, zmod_scale_val hd,
      pow_mul, hroot]
  | sr k =>
    rw [dihedralEmbedOfDvd_sr, dihedralComplex_sr_smul, dihedralComplex_sr_smul, zmod_scale_val hd,
      pow_mul, inv_pow, hroot]

/-- The canonical dihedral subgroup $D_d \le D_n$ associated to a divisor $d \mid n$. -/
def dihedralSubgroupOfDvd {d n : ℕ} [NeZero d] (hd : d ∣ n) :
    Subgroup (DihedralGroup n) :=
  (dihedralEmbedOfDvd hd).range

/-- The subgroup `dihedralSubgroupOfDvd hd` has cardinality `2 * d`. -/
theorem card_dihedralSubgroupOfDvd {d n : ℕ} [NeZero d] [NeZero n] (hd : d ∣ n) :
    Nat.card (dihedralSubgroupOfDvd hd) = 2 * d := by
  classical
  let f : DihedralGroup d → dihedralSubgroupOfDvd hd :=
    fun g ↦ ⟨dihedralEmbedOfDvd hd g, ⟨g, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun g₁ g₂ h ↦ dihedralEmbedOfDvd_injective hd (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, DihedralGroup.card]

/-- Nested dihedral subgroup containment: if `d₁ ∣ d₂` and `d₂ ∣ n`, then
`dihedralSubgroupOfDvd (d₁ ∣ n) ≤ dihedralSubgroupOfDvd (d₂ ∣ n)`. -/
theorem dihedralSubgroupOfDvd_le_of_dvd {d₁ d₂ n : ℕ} [NeZero d₁] [NeZero d₂]
    (h12 : d₁ ∣ d₂) (h2n : d₂ ∣ n) :
    dihedralSubgroupOfDvd (h12.trans h2n) ≤ dihedralSubgroupOfDvd h2n := by
  have hcomp :
      dihedralEmbedOfDvd (h12.trans h2n) =
        (dihedralEmbedOfDvd h2n).comp (dihedralEmbedOfDvd h12) := by
    have hdiv_mul : (n / d₂) * (d₂ / d₁) = n / d₁ := by
      apply Nat.eq_of_mul_eq_mul_right (NeZero.pos d₁)
      calc (n / d₂) * (d₂ / d₁) * d₁
          = (n / d₂) * ((d₂ / d₁) * d₁) := by ring
        _ = (n / d₂) * d₂ := by rw [Nat.div_mul_cancel h12]
        _ = n := Nat.div_mul_cancel h2n
        _ = (n / d₁) * d₁ := (Nat.div_mul_cancel (h12.trans h2n)).symm
    ext g
    cases g <;>
      simp only [MonoidHom.comp_apply, dihedralEmbedOfDvd_r, dihedralEmbedOfDvd_sr,
        zmod_scale_val h12, ← Nat.mul_assoc, hdiv_mul]
  rintro g ⟨x, rfl⟩
  rw [hcomp]
  exact ⟨dihedralEmbedOfDvd h12 x, rfl⟩

/-- Strict nested dihedral subgroup containment: if `d₁ ∣ d₂`, `d₂ ∣ n`, and `d₁ < d₂`, then
`dihedralSubgroupOfDvd (d₁ ∣ n) < dihedralSubgroupOfDvd (d₂ ∣ n)`. -/
theorem dihedralSubgroupOfDvd_lt_of_dvd_of_lt {d₁ d₂ n : ℕ} [NeZero d₁] [NeZero d₂] [NeZero n]
    (h12 : d₁ ∣ d₂) (h2n : d₂ ∣ n) (hlt : d₁ < d₂) :
    dihedralSubgroupOfDvd (h12.trans h2n) < dihedralSubgroupOfDvd h2n := by
  refine lt_of_le_of_ne (dihedralSubgroupOfDvd_le_of_dvd h12 h2n) ?_
  intro heq
  have hcard := congrArg (fun H : Subgroup (DihedralGroup n) ↦ Nat.card H) heq
  rw [card_dihedralSubgroupOfDvd, card_dihedralSubgroupOfDvd] at hcard
  omega

end NestedDihedralSubgroups

end Papers.arxiv_2510_16509
