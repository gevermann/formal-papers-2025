module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04707.HilbertBimodule
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Octonionic Polarization Identity and the Slice Cone

This module formalizes Section 6 and Lemma 7.7 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
establishing the sesquilinear real-part decomposition, the sphere of unit imaginary octonions and
the slice cone of an octonionic bimodule, the octonionic polarization identity on `Re H`, the
verification for the identity operator, general sesquilinear reconstruction and quadratic
uniqueness on the slice cone, and the commutator identity for `polarSym` along unit imaginary
directions.

## Main declarations

- `Papers.«arxiv-2512.04707».octIm`: imaginary-part map `p ↦ p - octRe p • 1` on
  `DivisionOctonionReal`, together with the associator sum formula `octIm_eq_neg_sum_associator`.
- `Papers.«arxiv-2512.04707».unitImaginarySphere`, `sliceSubspace`, `sliceCone`: the unit
  imaginary octonion sphere `𝕊`, individual slice subspaces `Re H + J ▹ Re H`, and the slice cone
  `ℂ(H) = ⋃ J ∈ 𝕊, (Re H + J ▹ Re H)`.
- `Papers.«arxiv-2512.04707».sesquilinearForm`, `quadForm`: the sesquilinear form
  `ϕ_T(x, y) := ⟨T x, y⟩` and quadratic form `Q_T(x) := ⟨T x, x⟩` of a right para-linear operator.
- `Papers.«arxiv-2512.04707».polarSym`, `polarA`, `polarB`, `polarC`: the auxiliary polarized
  combinations `m_T`, `A_{ij}`, `B_{ij}`, and `C_{ij}` reconstructed from `quadForm T`.
- `Papers.«arxiv-2512.04707».octonionic_polarization`: the octonionic polarization identity
  recovering `⟨T x, y⟩` on `Re H` from `polarA`, `polarB`, `polarC`, and `polarSym`.
- `Papers.«arxiv-2512.04707».general_polarization_decomp`,
  `Papers.«arxiv-2512.04707».eq_zero_of_quadForm_eq_zero_on_sliceCone`: general sesquilinear
  reconstruction on `H` and vanishing of `T` from vanishing of `⟨T z, z⟩` on `sliceCone H`.
- `Papers.«arxiv-2512.04707».polarSym_octSMulRight_add_swap`: commutator identity
  `m_T(x, y ◃ J) + m_T(y, x ◃ J) = [m_T(x, y), J]` for `x, y ∈ Re H` and `J ∈ 𝕊`.

## Source correspondence

- Subsection 6.1 (`251103Oselfadjoint.tex:1146-1177`, `\label{eq:sesquilinear-decomposition}`,
  `\label{def:slicecone}`): `sesquilinearForm`, `quadForm`,
  `sesquilinearForm_octSMulRight_of_mem_reSubmodule`, `sesquilinearForm_sum_reSubmodule`,
  `sesquilinearForm_eq_sum_reProj`, `unitImaginarySphere`, `sliceSubspace`, `sliceCone`.
- Subsection 6.2 (`251103Oselfadjoint.tex:1179-1327`, `\label{thm:polarization}`,
  `\label{eq:polarization-main}`, `\label{eq:im}`, `\label{ex:identity-verif}`): `polarSym`,
  `polarA`, `polarB`, `polarC`, `polarA_eq`, `polarB_eq`, `polarC_eq`,
  `octIm_eq_neg_sum_associator`, `octonionic_polarization`, and identity-operator evaluations.
- Subsection 6.3 (`251103Oselfadjoint.tex:1349-1368`, `\label{cor:general-polarization}`):
  `general_polarization_decomp` and `eq_zero_of_quadForm_eq_zero_on_sliceCone`.
- Section 7, Lemma 7.7 (`251103Oselfadjoint.tex:1444-1458`, `\label{eq:mJ}`):
  `polarSym_octSMulRight_add_swap` and `polarSym_octSMulLeft_add_swap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace

/-! ### Imaginary Part on `DivisionOctonionReal`, Unit Imaginary Sphere, and Associator Sum -/

/-- The imaginary part `Im p := p - octRe p • 1` of a real octonion `p ∈ 𝕆`. -/
noncomputable def octIm (p : DivisionOctonionReal) : DivisionOctonionReal :=
  p - octRe p • (1 : DivisionOctonionReal)

theorem octIm_def (p : DivisionOctonionReal) :
    octIm p = p - octRe p • (1 : DivisionOctonionReal) := by rfl

@[simp]
theorem octIm_zero : octIm 0 = 0 := by
  simp [octIm_def]

@[simp]
theorem octIm_one : octIm 1 = 0 := by
  simp [octIm_def]

theorem octIm_smul_one (r : ℝ) : octIm (r • (1 : DivisionOctonionReal)) = 0 := by
  rw [octIm_def, octRe_smul_one, sub_self]

theorem octIm_add (p q : DivisionOctonionReal) : octIm (p + q) = octIm p + octIm q := by
  rw [octIm_def, octIm_def, octIm_def, map_add, add_smul]
  abel

theorem octIm_sub (p q : DivisionOctonionReal) : octIm (p - q) = octIm p - octIm q := by
  rw [octIm_def, octIm_def, octIm_def, map_sub, sub_smul]
  abel

@[simp]
theorem octIm_neg (p : DivisionOctonionReal) : octIm (-p) = -octIm p := by
  rw [octIm_def, octIm_def, map_neg, neg_smul]
  abel

theorem octIm_smul (r : ℝ) (p : DivisionOctonionReal) : octIm (r • p) = r • octIm p := by
  rw [octIm_def, octIm_def, map_smul, smul_eq_mul, mul_smul, smul_sub]

@[simp]
theorem octRe_octIm (p : DivisionOctonionReal) : octRe (octIm p) = 0 := by
  rw [octIm_def, map_sub, octRe_smul_one, sub_self]

/-- Canonical decomposition `p = octRe p • 1 + octIm p` of an octonion into real and imaginary
parts. -/
theorem eq_octRe_add_octIm (p : DivisionOctonionReal) :
    p = octRe p • (1 : DivisionOctonionReal) + octIm p := by
  rw [octIm_def, add_sub_cancel]

@[simp]
theorem star_octIm (p : DivisionOctonionReal) : star (octIm p) = -octIm p := by
  rw [star_eq_two_octRe_sub, octRe_octIm, mul_zero, zero_smul, zero_sub]

@[simp]
theorem octIm_star (p : DivisionOctonionReal) : octIm (star p) = -octIm p := by
  rw [octIm_def, octRe_star, star_eq_two_octRe_sub, octIm_def]
  have h2 : (2 * octRe p) • (1 : DivisionOctonionReal) =
      octRe p • (1 : DivisionOctonionReal) + octRe p • (1 : DivisionOctonionReal) := by
    rw [← add_smul]; ring_nf
  rw [h2]
  abel

@[simp]
theorem octIm_octBasis_succ (i : Fin 7) : octIm (octBasis i.succ) = octBasis i.succ := by
  rw [octIm_def, octRe_octBasis_succ, zero_smul, sub_zero]

theorem octIm_eq_zero_iff {p : DivisionOctonionReal} :
    octIm p = 0 ↔ p = octRe p • (1 : DivisionOctonionReal) := by
  rw [octIm_def, sub_eq_zero]

/-- The sphere `𝕊 := {J ∈ Im 𝕆 | ‖J‖ = 1}` of unit imaginary octonions. -/
def unitImaginarySphere : Set DivisionOctonionReal :=
  {J : DivisionOctonionReal | octRe J = 0 ∧ ‖J‖ = 1}

theorem unitImaginarySphere_def :
    unitImaginarySphere = {J : DivisionOctonionReal | octRe J = 0 ∧ ‖J‖ = 1} := by rfl

@[simp]
theorem mem_unitImaginarySphere_iff {J : DivisionOctonionReal} :
    J ∈ unitImaginarySphere ↔ octRe J = 0 ∧ ‖J‖ = 1 := Iff.rfl

theorem mem_imaginary_of_mem_unitImaginarySphere {J : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere) :
    J ∈ CayleyDickson.imaginary ℝ := by
  rw [CayleyDickson.mem_imaginary_iff_re, ← octRe_eq_fst_re]
  exact hJ.1

/-- Every unit imaginary octonion `J ∈ 𝕊` satisfies `star J = -J`. -/
theorem star_eq_neg_of_mem_unitImaginarySphere {J : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere) :
    star J = -J := by
  rw [star_eq_two_octRe_sub, hJ.1, mul_zero, zero_smul, zero_sub]

/-- Every unit imaginary octonion `J ∈ 𝕊` satisfies `J * J = -1`. -/
theorem sq_eq_neg_one_of_mem_unitImaginarySphere {J : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere) :
    J * J = -1 := by
  have h := CayleyDickson.self_mul_star (x := J)
  rw [star_eq_neg_of_mem_unitImaginarySphere hJ, mul_neg, ← CayleyDickson.norm_sq_eq_normSq,
    hJ.2, one_pow, one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

theorem neg_mem_unitImaginarySphere {J : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere) :
    -J ∈ unitImaginarySphere := by
  rw [mem_unitImaginarySphere_iff, map_neg, hJ.1, neg_zero, norm_neg, hJ.2]
  exact ⟨rfl, rfl⟩

theorem star_mem_unitImaginarySphere {J : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere) :
    star J ∈ unitImaginarySphere := by
  rw [star_eq_neg_of_mem_unitImaginarySphere hJ]
  exact neg_mem_unitImaginarySphere hJ

/-- Each imaginary basis element `e_1, ..., e_7` lies in `unitImaginarySphere`. -/
theorem octBasis_succ_mem_unitImaginarySphere (i : Fin 7) :
    octBasis i.succ ∈ unitImaginarySphere :=
  ⟨octRe_octBasis_succ i, norm_octBasis i.succ⟩

/-- For distinct indices `i ≠ j` in `Fin 7`, the product `e_i * e_j` lies in
`unitImaginarySphere`. -/
theorem octBasis_succ_mul_mem_unitImaginarySphere {i j : Fin 7} (hij : i ≠ j) :
    octBasis i.succ * octBasis j.succ ∈ unitImaginarySphere := by
  have hne : i.succ ≠ j.succ := (Fin.succ_injective _).ne hij
  refine ⟨?_, ?_⟩
  · have hstar : octBasis j.succ = -star (octBasis j.succ) := by
      rw [star_octBasis_succ, neg_neg]
    rw [hstar, mul_neg, map_neg, octRe_mul_star_octBasis,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, neg_zero]
  · rw [← octSMulRight_oct_apply, norm_octSMulRight, norm_octBasis, norm_octBasis, mul_one]

/-- For distinct indices `i ≠ j` in `Fin 7`, `star (e_i * e_j)` lies in `unitImaginarySphere`. -/
theorem star_octBasis_succ_mul_mem_unitImaginarySphere {i j : Fin 7} (hij : i ≠ j) :
    star (octBasis i.succ * octBasis j.succ) ∈ unitImaginarySphere :=
  star_mem_unitImaginarySphere (octBasis_succ_mul_mem_unitImaginarySphere hij)

theorem star_octBasis_succ_mul_eq_neg {i j : Fin 7} (hij : i ≠ j) :
    star (octBasis i.succ * octBasis j.succ) = -(octBasis i.succ * octBasis j.succ) :=
  star_eq_neg_of_mem_unitImaginarySphere (octBasis_succ_mul_mem_unitImaginarySphere hij)

/-- Conjugation sum identity `∑_{i=1}^7 (e_i * p) * e_i = 5 • p - 12 • (octRe p • 1)` on `𝕆`. -/
theorem sum_octBasis_mul_self_eq (p : DivisionOctonionReal) :
    ∑ i : Fin 7, octBasis i.succ * p * octBasis i.succ =
      (5 : ℝ) • p - (12 : ℝ) • (octRe p • (1 : DivisionOctonionReal)) := by
  have h := (reProj_oct_eq p).symm.trans (reProj_eq_formula p)
  simp only [octSMulLeft_oct_apply, octSMulRight_oct_apply] at h
  have h12 := congr_arg ((12 : ℝ) • ·) h
  rw [smul_sub, smul_smul (12 : ℝ) (5 / 12 : ℝ), smul_smul (12 : ℝ) (1 / 12 : ℝ)] at h12
  norm_num at h12
  exact eq_sub_of_add_eq (eq_add_of_sub_eq' h12.symm).symm

/-- Conjugation sum identity `∑_{i=1}^7 (e_i * p) * star e_i = 12 • (octRe p • 1) - 5 • p`
on `𝕆`. -/
theorem sum_octBasis_mul_star_eq (p : DivisionOctonionReal) :
    ∑ i : Fin 7, octBasis i.succ * p * star (octBasis i.succ) =
      (12 : ℝ) • (octRe p • (1 : DivisionOctonionReal)) - (5 : ℝ) • p := by
  have hneg : ∑ i : Fin 7, octBasis i.succ * p * star (octBasis i.succ) =
      -∑ i : Fin 7, octBasis i.succ * p * octBasis i.succ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_octBasis_succ, mul_neg]
  rw [hneg, sum_octBasis_mul_self_eq, neg_sub]

private theorem associator_neg_third (x y z : DivisionOctonionReal) :
    associator x y (-z) = -associator x y z := by
  simp only [associator_apply, mul_neg]
  abel

private theorem associator_add_third (x y z₁ z₂ : DivisionOctonionReal) :
    associator x y (z₁ + z₂) = associator x y z₁ + associator x y z₂ := by
  simp only [associator_apply, mul_add]
  abel

private theorem associator_smul_third (r : ℝ) (x y z : DivisionOctonionReal) :
    associator x y (r • z) = r • associator x y z := by
  simp only [associator_apply, mul_smul_comm, smul_sub]

private theorem oct_mul_left_anticomm {a b : DivisionOctonionReal} (hab : a * b = -(b * a))
    (x : DivisionOctonionReal) :
    a * (b * x) = -(b * (a * x)) := by
  have hs : associator a b x + associator b a x = 0 := by
    rw [CayleyDickson.associator_swap_left a b x, add_neg_cancel]
  rw [associator_apply, associator_apply, hab, neg_mul] at hs
  calc a * (b * x)
      = -(b * (a * x)) -
          (-(b * a * x) - a * (b * x) + (b * a * x - b * (a * x))) := by abel
    _ = -(b * (a * x)) := by rw [hs, sub_zero]

private theorem octBasis_succ_mul_cancel_left {i j : Fin 7} (hij : i ≠ j) :
    octBasis j.succ * (octBasis i.succ * octBasis j.succ) = octBasis i.succ := by
  rw [octBasis_succ_anticomm hij, mul_neg, ← CayleyDickson.left_alternative,
    octBasis_succ_sq, neg_mul, one_mul, neg_neg]

private theorem associator_octBasis_mul_self (i j : Fin 7) :
    associator (octBasis i.succ) (octBasis j.succ)
      (octBasis i.succ * octBasis j.succ) = 0 := by
  by_cases hij : i = j
  · subst hij
    exact CayleyDickson.associator_self_left _ _
  · rw [associator_apply,
      sq_eq_neg_one_of_mem_unitImaginarySphere (octBasis_succ_mul_mem_unitImaginarySphere hij),
      octBasis_succ_mul_cancel_left hij, octBasis_succ_sq, sub_self]

private theorem associator_octBasis_triple {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    associator (octBasis i.succ) (octBasis j.succ)
      ((octBasis i.succ * octBasis j.succ) * octBasis k.succ) =
      (-2 : ℝ) • octBasis k.succ +
        (2 : ℝ) • (⟪octBasis i.succ * octBasis j.succ, octBasis k.succ⟫_ℝ •
          (octBasis i.succ * octBasis j.succ)) := by
  set u := octBasis i.succ
  set v := octBasis j.succ
  set w := octBasis k.succ
  set q := u * v
  have hq : q ∈ unitImaginarySphere := octBasis_succ_mul_mem_unitImaginarySphere hij
  have hstar_qw : star (q * w) = w * q := by
    rw [star_mul, star_octBasis_succ, star_eq_neg_of_mem_unitImaginarySphere hq, neg_mul_neg]
  have hre_qw : octRe (q * w) = -⟪q, w⟫_ℝ := by
    rw [real_inner_oct_eq, star_octBasis_succ, mul_neg, map_neg, neg_neg]
  have hqw : q * w = -(w * q) - (2 * ⟪q, w⟫_ℝ) • (1 : DivisionOctonionReal) := by
    have h := add_star_eq_two_octRe (q * w)
    rw [hstar_qw, hre_qw] at h
    calc q * w = (q * w + w * q) - w * q := by abel
      _ = (2 * -⟪q, w⟫_ℝ) • (1 : DivisionOctonionReal) - w * q := by rw [h]
      _ = -(w * q) - (2 * ⟪q, w⟫_ℝ) • (1 : DivisionOctonionReal) := by
          have hn : (2 * -⟪q, w⟫_ℝ : ℝ) = -(2 * ⟪q, w⟫_ℝ) := by ring
          rw [hn, neg_smul]; abel
  have hqqw : q * (q * w) = -w := by
    rw [← CayleyDickson.left_alternative, sq_eq_neg_one_of_mem_unitImaginarySphere hq,
      neg_mul, one_mul]
  have hvq : v * q = u := octBasis_succ_mul_cancel_left hij
  have hvwq : v * (w * q) = -(w * u) := by
    rw [oct_mul_left_anticomm (octBasis_succ_anticomm hjk) q, hvq]
  have hv_qw : v * (q * w) = w * u - (2 * ⟪q, w⟫_ℝ) • v := by
    rw [hqw, mul_sub, mul_neg, hvwq, neg_neg, mul_smul_comm, mul_one]
  have huwu : u * (w * u) = w := octBasis_succ_mul_cancel_left hik.symm
  have huv_qw : u * (v * (q * w)) = w - (2 * ⟪q, w⟫_ℝ) • q := by
    rw [hv_qw, mul_sub, huwu, mul_smul_comm]
  rw [associator_apply, hqqw, huv_qw]
  have h2 : (-2 : ℝ) • w = -w - w := by
    have : (-2 : ℝ) = -1 - 1 := by norm_num
    rw [this, sub_smul, neg_smul, one_smul]
  rw [h2, mul_smul]
  abel

private theorem sum_inner_octBasis_succ_mul {i k : Fin 7} (hik : i ≠ k) :
    ∑ j : Fin 7,
      ⟪octBasis i.succ * octBasis j.succ, octBasis k.succ⟫_ℝ •
        (octBasis i.succ * octBasis j.succ) = octBasis k.succ := by
  set u := octBasis i.succ
  set w := octBasis k.succ
  have h8 : ∑ j : Fin 8, ⟪u * octBasis j, w⟫_ℝ • (u * octBasis j) = w := by
    have hpull : ∑ j : Fin 8, ⟪u * octBasis j, w⟫_ℝ • (u * octBasis j) =
        u * ∑ j : Fin 8, octRe ((star u * w) * star (octBasis j)) • octBasis j := by
      have hm := map_sum (LeftOctModule.octSMulLeft (M := DivisionOctonionReal) u)
        (fun j : Fin 8 ↦ octRe ((star u * w) * star (octBasis j)) • octBasis j) Finset.univ
      simp only [octSMulLeft_oct_apply] at hm
      rw [hm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hadj : ⟪octBasis j, star u * w⟫_ℝ = ⟪u * octBasis j, w⟫_ℝ := by
        simpa only [octSMulLeft_oct_apply] using
          real_inner_octSMulLeft u (octBasis j) w
      rw [mul_smul_comm, ← real_inner_oct_eq (star u * w) (octBasis j),
        real_inner_comm (octBasis j) (star u * w), hadj]
    rw [hpull, ← oct_eq_sum_octBasis (star u * w)]
    have hmul := octSMulLeft_mul_star u w
    rw [octSMulLeft_oct_apply, octSMulLeft_oct_apply, norm_octBasis, one_pow, one_smul] at hmul
    exact hmul
  rw [Fin.sum_univ_succ, octBasis_zero, mul_one,
    inner_octBasis i.succ k.succ,
    ite_eq_right_iff.mpr fun h ↦ (hik (Fin.succ_injective _ h)).elim,
    zero_smul, zero_add] at h8
  exact h8

private theorem sum_associator_octBasis_succ (k : Fin 7) :
    ∑ i : Fin 7, ∑ j : Fin 7,
      associator (octBasis i.succ) (octBasis j.succ)
        ((octBasis i.succ * octBasis j.succ) * octBasis k.succ) =
      (-48 : ℝ) • octBasis k.succ := by
  set w := octBasis k.succ
  have hik_zero : ∑ j : Fin 7,
      associator w (octBasis j.succ) ((w * octBasis j.succ) * w) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      exact CayleyDickson.associator_self_left _ _
    · have hmul : (w * octBasis j.succ) * w = octBasis j.succ := by
        rw [octBasis_succ_anticomm (Ne.symm hjk), neg_mul, CayleyDickson.right_alternative,
          octBasis_succ_sq, mul_neg, mul_one, neg_neg]
      rw [hmul]
      exact CayleyDickson.associator_self_right _ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hik_zero, zero_add]
  have hinner : ∀ i ∈ (Finset.univ : Finset (Fin 7)).erase k,
      ∑ j : Fin 7,
        associator (octBasis i.succ) (octBasis j.succ)
          ((octBasis i.succ * octBasis j.succ) * w) = (-8 : ℝ) • w := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    set u := octBasis i.succ
    have hji_zero : associator u u ((u * u) * w) = 0 :=
      CayleyDickson.associator_self_left _ _
    have hjk_zero : associator u w ((u * w) * w) = 0 := by
      rw [CayleyDickson.right_alternative, octBasis_succ_sq, mul_neg, mul_one,
        associator_neg_third, CayleyDickson.associator_self_outer, neg_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hji_zero, zero_add]
    have hk_mem : k ∈ (Finset.univ : Finset (Fin 7)).erase i :=
      Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, hjk_zero, zero_add]
    have hrewrite : ∑ j ∈ ((Finset.univ : Finset (Fin 7)).erase i).erase k,
        associator u (octBasis j.succ) ((u * octBasis j.succ) * w) =
        ∑ j ∈ ((Finset.univ : Finset (Fin 7)).erase i).erase k,
          ((-2 : ℝ) • w + (2 : ℝ) • (⟪u * octBasis j.succ, w⟫_ℝ • (u * octBasis j.succ))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      exact associator_octBasis_triple hji.symm hik hjk
    have hcard5 : (((Finset.univ : Finset (Fin 7)).erase i).erase k).card = 5 := by
      rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
    have hconst : ∑ _ ∈ ((Finset.univ : Finset (Fin 7)).erase i).erase k, (-2 : ℝ) • w =
        (-10 : ℝ) • w := by
      rw [Finset.sum_const, hcard5, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have horth_i : ⟪u * u, w⟫_ℝ • (u * u) = 0 := by
      have huu : u * u = -octBasis 0 := by rw [octBasis_succ_sq, octBasis_zero]
      rw [huu, inner_neg_left, inner_octBasis 0 k.succ,
        ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero k h.symm).elim), neg_zero, zero_smul]
    have horth_k : ⟪u * w, w⟫_ℝ • (u * w) = 0 := by
      have hw1 : ⟪u * w, w⟫_ℝ = 0 := by
        have hadj : ⟪u * w, w⟫_ℝ = ⟪u, w * star w⟫_ℝ := by
          simpa only [octSMulRight_oct_apply] using real_inner_octSMulRight u w w
        rw [hadj, CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq, norm_octBasis,
          one_pow, one_smul, ← octBasis_zero, inner_octBasis i.succ 0,
          ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero i h).elim)]
      rw [hw1, zero_smul]
    have hsum_orth : ∑ j ∈ ((Finset.univ : Finset (Fin 7)).erase i).erase k,
        ⟪u * octBasis j.succ, w⟫_ℝ • (u * octBasis j.succ) = w := by
      have hfull := sum_inner_octBasis_succ_mul hik
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), horth_i, zero_add,
        ← Finset.add_sum_erase _ _ hk_mem, horth_k, zero_add] at hfull
      exact hfull
    rw [hrewrite, Finset.sum_add_distrib, hconst, ← Finset.smul_sum, hsum_orth, ← add_smul]
    norm_num
  rw [Finset.sum_congr rfl hinner, Finset.sum_const]
  have hcard6 : ((Finset.univ : Finset (Fin 7)).erase k).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  rw [hcard6, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem sum_associator_eq_neg_fortyeight_octIm (p : DivisionOctonionReal) :
    ∑ i : Fin 7, ∑ j : Fin 7,
      associator (octBasis i.succ) (octBasis j.succ)
        ((octBasis i.succ * octBasis j.succ) * p) = (-48 : ℝ) • octIm p := by
  let F : DivisionOctonionReal → DivisionOctonionReal := fun q ↦
    ∑ i : Fin 7, ∑ j : Fin 7,
      associator (octBasis i.succ) (octBasis j.succ)
        ((octBasis i.succ * octBasis j.succ) * q)
  have hF_add : ∀ q₁ q₂ : DivisionOctonionReal, F (q₁ + q₂) = F q₁ + F q₂ := by
    intro q₁ q₂
    simp only [F, mul_add, associator_add_third, Finset.sum_add_distrib]
  have hF_smul : ∀ (r : ℝ) (q : DivisionOctonionReal), F (r • q) = r • F q := by
    intro r q
    simp only [F, mul_smul_comm, associator_smul_third, ← Finset.smul_sum]
  have hF_one : F 1 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mul_one]
    exact associator_octBasis_mul_self i j
  have hF_sum : ∀ f : Fin 7 → DivisionOctonionReal,
      F (∑ k : Fin 7, f k) = ∑ k : Fin 7, F (f k) := by
    intro f
    let hlin : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
      { toFun := F, map_add' := hF_add, map_smul' := hF_smul }
    exact map_sum hlin f Finset.univ
  have hoct : octIm p = ∑ k : Fin 7,
      octRe (octIm p * star (octBasis k.succ)) • octBasis k.succ := by
    have h := oct_eq_sum_octBasis (octIm p)
    rw [Fin.sum_univ_succ, octBasis_zero, star_one, mul_one, octRe_octIm, zero_smul, zero_add] at h
    exact h
  change F p = (-48 : ℝ) • octIm p
  conv_lhs => rw [eq_octRe_add_octIm p]
  rw [hF_add, hF_smul, hF_one, smul_zero, zero_add]
  conv_lhs => rw [hoct]
  rw [hF_sum]
  have hterms : ∑ k : Fin 7, F (octRe (octIm p * star (octBasis k.succ)) • octBasis k.succ) =
      ∑ k : Fin 7, (-48 : ℝ) •
        (octRe (octIm p * star (octBasis k.succ)) • octBasis k.succ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hF_smul, smul_comm]
    exact congr_arg _ (sum_associator_octBasis_succ k)
  rw [hterms, ← Finset.smul_sum, ← hoct]

/-- Associator reconstruction of the octonionic imaginary part:
`Im p = -(1 / 48) • ∑_{i,j=1}^7 [e_i, e_j, (e_i * e_j) * p]` for every `p ∈ 𝕆`. -/
theorem octIm_eq_neg_sum_associator (p : DivisionOctonionReal) :
    octIm p = -(1 / 48 : ℝ) • ∑ i : Fin 7, ∑ j : Fin 7,
      associator (octBasis i.succ) (octBasis j.succ)
        ((octBasis i.succ * octBasis j.succ) * p) := by
  rw [sum_associator_eq_neg_fortyeight_octIm, neg_smul, smul_smul, ← neg_smul]
  norm_num

/-! ### Subsection 6.1: Slice Subspaces and the Slice Cone -/

section SliceCone

variable (H : Type*) [AddCommGroup H] [Module ℝ H] [OctBimodule H]

/-- For a unit imaginary octonion `J ∈ 𝕊`, the `ℝ`-linear slice subspace `Re H + J ▹ Re H` of an
`𝕆`-bimodule `H`. -/
def sliceSubspace (J : DivisionOctonionReal) : Submodule ℝ H where
  carrier := {z : H | ∃ u ∈ reSubmodule H, ∃ v ∈ reSubmodule H, z = u + J ▹ v}
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    refine ⟨u₁ + u₂, add_mem hu₁ hu₂, v₁ + v₂, add_mem hv₁ hv₂, ?_⟩
    rw [octSMulLeft_add_right]
    abel
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro r _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨r • u, Submodule.smul_mem _ r hu, r • v, Submodule.smul_mem _ r hv, ?_⟩
    rw [smul_add, octSMulLeft_smul_right]

/-- The slice cone `ℂ(H) := ⋃ J ∈ 𝕊, (Re H + J ▹ Re H)` of an `𝕆`-bimodule `H`. -/
def sliceCone : Set H :=
  ⋃ J ∈ unitImaginarySphere, (sliceSubspace H J : Set H)

theorem sliceCone_def :
    sliceCone H = ⋃ J ∈ unitImaginarySphere, (sliceSubspace H J : Set H) := by rfl

variable {H}

@[simp]
theorem mem_sliceSubspace_iff {J : DivisionOctonionReal} {z : H} :
    z ∈ sliceSubspace H J ↔ ∃ u ∈ reSubmodule H, ∃ v ∈ reSubmodule H, z = u + J ▹ v :=
  Iff.rfl

/-- For `v ∈ Re H`, the left slice paravector `u + J ▹ v` coincides with `u + v ◃ J`. -/
theorem add_octSMulLeft_eq_add_octSMulRight_of_mem_reSubmodule {v : H}
    (hv : v ∈ reSubmodule H) (u : H) (J : DivisionOctonionReal) :
    u + J ▹ v = u + v ◃ J := by
  rw [mem_reSubmodule_iff_comm.mp hv J]

theorem mem_sliceSubspace_iff_octSMulRight {J : DivisionOctonionReal} {z : H} :
    z ∈ sliceSubspace H J ↔ ∃ u ∈ reSubmodule H, ∃ v ∈ reSubmodule H, z = u + v ◃ J := by
  simp only [mem_sliceSubspace_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [add_octSMulLeft_eq_add_octSMulRight_of_mem_reSubmodule hv]

@[simp]
theorem mem_sliceCone_iff {z : H} :
    z ∈ sliceCone H ↔ ∃ J ∈ unitImaginarySphere, z ∈ sliceSubspace H J := by
  simp [sliceCone_def]

theorem sliceSubspace_subset_sliceCone {J : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere) :
    (sliceSubspace H J : Set H) ⊆ sliceCone H := fun _ hz ↦
  mem_sliceCone_iff.mpr ⟨J, hJ, hz⟩

/-- Every element of `Re H` belongs to the slice cone `sliceCone H`. -/
theorem reSubmodule_subset_sliceCone : (reSubmodule H : Set H) ⊆ sliceCone H := by
  intro x hx
  refine mem_sliceCone_iff.mpr ⟨octBasis 1, octBasis_succ_mem_unitImaginarySphere 0, ?_⟩
  exact ⟨x, hx, 0, zero_mem _, by simp⟩

theorem zero_mem_sliceCone : (0 : H) ∈ sliceCone H :=
  reSubmodule_subset_sliceCone (zero_mem _)

theorem add_octSMulLeft_mem_sliceCone {u v : H} {J : DivisionOctonionReal}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) (hJ : J ∈ unitImaginarySphere) :
    u + J ▹ v ∈ sliceCone H :=
  mem_sliceCone_iff.mpr ⟨J, hJ, ⟨u, hu, v, hv, rfl⟩⟩

/-- For `u, v ∈ Re H` and `J ∈ 𝕊`, the slice paravector `u + v ◃ J` belongs to `sliceCone H`. -/
theorem add_octSMulRight_mem_sliceCone {u v : H} {J : DivisionOctonionReal}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) (hJ : J ∈ unitImaginarySphere) :
    u + v ◃ J ∈ sliceCone H := by
  rw [← add_octSMulLeft_eq_add_octSMulRight_of_mem_reSubmodule hv]
  exact add_octSMulLeft_mem_sliceCone hu hv hJ

theorem sub_octSMulRight_mem_sliceCone {u v : H} {J : DivisionOctonionReal}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) (hJ : J ∈ unitImaginarySphere) :
    u - v ◃ J ∈ sliceCone H := by
  have h : u - v ◃ J = u + (-v) ◃ J := by rw [octSMulRight_neg_left, sub_eq_add_neg]
  rw [h]
  exact add_octSMulRight_mem_sliceCone hu (neg_mem hv) hJ

theorem neg_mem_sliceCone {z : H} (hz : z ∈ sliceCone H) : -z ∈ sliceCone H := by
  rcases mem_sliceCone_iff.mp hz with ⟨J, hJ, hzJ⟩
  exact mem_sliceCone_iff.mpr ⟨J, hJ, neg_mem hzJ⟩

theorem smul_mem_sliceCone (r : ℝ) {z : H} (hz : z ∈ sliceCone H) : r • z ∈ sliceCone H := by
  rcases mem_sliceCone_iff.mp hz with ⟨J, hJ, hzJ⟩
  exact mem_sliceCone_iff.mpr ⟨J, hJ, Submodule.smul_mem _ r hzJ⟩

end SliceCone

/-! ### Sesquilinear Decomposition and Octonionic Polarization Identity -/

section Polarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- The octonionic sesquilinear form `ϕ_T(x, y) := ⟨T x, y⟩` associated with a right para-linear
operator `T` on `H`. -/
noncomputable def sesquilinearForm (T : RightParaLinearMap H H) (x y : H) :
    DivisionOctonionReal :=
  octInner (T x) y

theorem sesquilinearForm_def (T : RightParaLinearMap H H) :
    sesquilinearForm T = fun x y ↦ octInner (T x) y := by rfl

@[simp]
theorem sesquilinearForm_apply (T : RightParaLinearMap H H) (x y : H) :
    sesquilinearForm T x y = octInner (T x) y := by rfl

/-- The octonionic quadratic form `Q_T(x) := ⟨T x, x⟩` associated with a right para-linear
operator `T` on `H`. -/
noncomputable def quadForm (T : RightParaLinearMap H H) (x : H) : DivisionOctonionReal :=
  octInner (T x) x

theorem quadForm_def (T : RightParaLinearMap H H) :
    quadForm T = fun x ↦ octInner (T x) x := by rfl

@[simp]
theorem quadForm_apply (T : RightParaLinearMap H H) (x : H) :
    quadForm T x = octInner (T x) x := by rfl

theorem quadForm_eq_sesquilinearForm (T : RightParaLinearMap H H) (x : H) :
    quadForm T x = sesquilinearForm T x x := by rfl

/-- Elementary sesquilinear factorization `ϕ_T(x_0 ◃ p, y_0 ◃ q) = (star p * ϕ_T(x_0, y_0)) * q`
for `x_0, y_0 ∈ Re H` and `p, q ∈ 𝕆`. -/
theorem sesquilinearForm_octSMulRight_of_mem_reSubmodule (T : RightParaLinearMap H H)
    {x₀ y₀ : H} (hx₀ : x₀ ∈ reSubmodule H) (hy₀ : y₀ ∈ reSubmodule H)
    (p q : DivisionOctonionReal) :
    sesquilinearForm T (x₀ ◃ p) (y₀ ◃ q) = (star p * sesquilinearForm T x₀ y₀) * q := by
  rw [sesquilinearForm_apply, sesquilinearForm_apply,
    T.map_octSMulRight_of_mem_reSubmodule hx₀ p,
    octInner_octSMulRight_right_of_mem_reSubmodule hy₀,
    octInner_octSMulRight_left_of_mem_reSubmodule_right hy₀]

theorem sesquilinearForm_octSMulLeft_of_mem_reSubmodule (T : RightParaLinearMap H H)
    {x₀ y₀ : H} (hx₀ : x₀ ∈ reSubmodule H) (hy₀ : y₀ ∈ reSubmodule H)
    (p q : DivisionOctonionReal) :
    sesquilinearForm T (p ▹ x₀) (q ▹ y₀) = (star p * sesquilinearForm T x₀ y₀) * q := by
  rw [mem_reSubmodule_iff_comm.mp hx₀ p, mem_reSubmodule_iff_comm.mp hy₀ q,
    sesquilinearForm_octSMulRight_of_mem_reSubmodule T hx₀ hy₀]

/-- Sesquilinear basis decomposition `ϕ_T(∑_i x_i ◃ e_i, ∑_j y_j ◃ e_j) =
∑_{i,j} (star e_i * ϕ_T(x_i, y_j)) * e_j` for components `x_i, y_j ∈ Re H`. -/
theorem sesquilinearForm_sum_reSubmodule (T : RightParaLinearMap H H) {x y : Fin 8 → H}
    (hx : ∀ i, x i ∈ reSubmodule H) (hy : ∀ j, y j ∈ reSubmodule H) :
    sesquilinearForm T (∑ i : Fin 8, x i ◃ octBasis i) (∑ j : Fin 8, y j ◃ octBasis j) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (star (octBasis i) * sesquilinearForm T (x i) (y j)) * octBasis j := by
  rw [sesquilinearForm_apply, map_sum T, map_sum octInner, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [sesquilinearForm_apply] using
    sesquilinearForm_octSMulRight_of_mem_reSubmodule T (hx i) (hy j) (octBasis i) (octBasis j)

theorem sesquilinearForm_sum_reSubmodule_left (T : RightParaLinearMap H H) {x y : Fin 8 → H}
    (hx : ∀ i, x i ∈ reSubmodule H) (hy : ∀ j, y j ∈ reSubmodule H) :
    sesquilinearForm T (∑ i : Fin 8, octBasis i ▹ x i) (∑ j : Fin 8, octBasis j ▹ y j) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (star (octBasis i) * sesquilinearForm T (x i) (y j)) * octBasis j := by
  have hx' : (∑ i : Fin 8, octBasis i ▹ x i) = ∑ i : Fin 8, x i ◃ octBasis i :=
    Finset.sum_congr rfl fun i _ ↦ mem_reSubmodule_iff_comm.mp (hx i) (octBasis i)
  have hy' : (∑ j : Fin 8, octBasis j ▹ y j) = ∑ j : Fin 8, y j ◃ octBasis j :=
    Finset.sum_congr rfl fun j _ ↦ mem_reSubmodule_iff_comm.mp (hy j) (octBasis j)
  rw [hx', hy', sesquilinearForm_sum_reSubmodule T hx hy]

/-- Canonical expansion of `sesquilinearForm T x y` for arbitrary `x, y ∈ H` in terms of its
restriction to `Re H × Re H`. -/
theorem sesquilinearForm_eq_sum_reProj (T : RightParaLinearMap H H) (x y : H) :
    sesquilinearForm T x y =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (star (octBasis i) *
          sesquilinearForm T (reProj (x ◃ star (octBasis i)))
            (reProj (y ◃ star (octBasis j)))) * octBasis j := by
  conv_lhs => rw [eq_sum_reProj_octBasis x, eq_sum_reProj_octBasis y]
  exact sesquilinearForm_sum_reSubmodule T (fun _ ↦ reProj_mem _) (fun _ ↦ reProj_mem _)

/-- Symmetrized polarization combination `m_T(x, y) := (1 / 2) • (Q_T(x + y) - Q_T(x - y))`. -/
noncomputable def polarSym (T : RightParaLinearMap H H) (x y : H) : DivisionOctonionReal :=
  (1 / 2 : ℝ) • (quadForm T (x + y) - quadForm T (x - y))

theorem polarSym_def (T : RightParaLinearMap H H) (x y : H) :
    polarSym T x y = (1 / 2 : ℝ) • (quadForm T (x + y) - quadForm T (x - y)) := by rfl

/-- Evaluation `m_T(x, y) = ⟨T x, y⟩ + ⟨T y, x⟩` for every `x, y ∈ H`. -/
theorem polarSym_eq_add (T : RightParaLinearMap H H) (x y : H) :
    polarSym T x y = octInner (T x) y + octInner (T y) x := by
  rw [polarSym_def, quadForm_apply, quadForm_apply, map_add T, map_sub T,
    map_add octInner, map_sub octInner, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_add, map_sub, map_sub]
  have hdiff : (octInner (T x) x + octInner (T x) y + (octInner (T y) x + octInner (T y) y)) -
      (octInner (T x) x - octInner (T x) y - (octInner (T y) x - octInner (T y) y)) =
      (2 : ℝ) • (octInner (T x) y + octInner (T y) x) := by
    rw [two_smul]
    abel
  rw [hdiff, smul_smul]
  norm_num

theorem two_smul_polarSym (T : RightParaLinearMap H H) (x y : H) :
    (2 : ℝ) • polarSym T x y = quadForm T (x + y) - quadForm T (x - y) := by
  rw [polarSym_def, smul_smul]
  norm_num

theorem polarSym_comm (T : RightParaLinearMap H H) (x y : H) :
    polarSym T x y = polarSym T y x := by
  rw [polarSym_eq_add, polarSym_eq_add, add_comm]

@[simp]
theorem polarSym_zero_left (T : RightParaLinearMap H H) (y : H) : polarSym T 0 y = 0 := by
  rw [polarSym_eq_add, map_zero T, octInner_zero_left, octInner_zero_right, add_zero]

@[simp]
theorem polarSym_zero_right (T : RightParaLinearMap H H) (x : H) : polarSym T x 0 = 0 := by
  rw [polarSym_eq_add, map_zero T, octInner_zero_right, octInner_zero_left, add_zero]

@[simp]
theorem polarSym_zero_map (x y : H) : polarSym (0 : RightParaLinearMap H H) x y = 0 := by
  rw [polarSym_eq_add, RightParaLinearMap.zero_apply, RightParaLinearMap.zero_apply,
    octInner_zero_left, octInner_zero_left, add_zero]

/-- For `x, y ∈ Re H` and `p ∈ 𝕆`, `m_T(x, y ◃ p) = ⟨T x, y⟩ * p + star p * ⟨T y, x⟩`. -/
theorem polarSym_octSMulRight_of_mem_reSubmodule (T : RightParaLinearMap H H) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) (p : DivisionOctonionReal) :
    polarSym T x (y ◃ p) = octInner (T x) y * p + star p * octInner (T y) x := by
  rw [polarSym_eq_add, octInner_octSMulRight_right_of_mem_reSubmodule hy,
    T.map_octSMulRight_of_mem_reSubmodule hy p,
    octInner_octSMulRight_left_of_mem_reSubmodule_right hx]

/-- First auxiliary polarization term
`A_{ij}(x, y) := m_T(x, y) + e_i * m_T(x, y ◃ star e_i) + m_T(x, y ◃ star e_j) * e_j`. -/
noncomputable def polarA (T : RightParaLinearMap H H) (i j : Fin 7) (x y : H) :
    DivisionOctonionReal :=
  polarSym T x y + octBasis i.succ * polarSym T x (y ◃ star (octBasis i.succ)) +
    polarSym T x (y ◃ star (octBasis j.succ)) * octBasis j.succ

theorem polarA_def (T : RightParaLinearMap H H) (i j : Fin 7) (x y : H) :
    polarA T i j x y =
      polarSym T x y + octBasis i.succ * polarSym T x (y ◃ star (octBasis i.succ)) +
        polarSym T x (y ◃ star (octBasis j.succ)) * octBasis j.succ := by rfl

/-- Second auxiliary polarization term
`B_{ij}(x, y) := (e_i * m_T(x, y ◃ star (e_i * e_j))) * e_j`. -/
noncomputable def polarB (T : RightParaLinearMap H H) (i j : Fin 7) (x y : H) :
    DivisionOctonionReal :=
  (octBasis i.succ * polarSym T x (y ◃ star (octBasis i.succ * octBasis j.succ))) *
    octBasis j.succ

theorem polarB_def (T : RightParaLinearMap H H) (i j : Fin 7) (x y : H) :
    polarB T i j x y =
      (octBasis i.succ * polarSym T x (y ◃ star (octBasis i.succ * octBasis j.succ))) *
        octBasis j.succ := by rfl

/-- Third auxiliary polarization term
`C_{ij}(x, y) := e_i * (m_T(x, y ◃ star (e_i * e_j)) * e_j)`. -/
noncomputable def polarC (T : RightParaLinearMap H H) (i j : Fin 7) (x y : H) :
    DivisionOctonionReal :=
  octBasis i.succ *
    (polarSym T x (y ◃ star (octBasis i.succ * octBasis j.succ)) * octBasis j.succ)

theorem polarC_def (T : RightParaLinearMap H H) (i j : Fin 7) (x y : H) :
    polarC T i j x y =
      octBasis i.succ *
        (polarSym T x (y ◃ star (octBasis i.succ * octBasis j.succ)) * octBasis j.succ) := by rfl

/-- Evaluation of `polarA` on `Re H`:
`A_{ij}(x, y) = 2 • ⟨T x, y⟩ + (e_i * ⟨T x, y⟩) * star e_i + (e_j * ⟨T y, x⟩) * e_j`. -/
theorem polarA_eq (T : RightParaLinearMap H H) (i j : Fin 7) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarA T i j x y =
      (2 : ℝ) • octInner (T x) y +
        octBasis i.succ * octInner (T x) y * star (octBasis i.succ) +
        octBasis j.succ * octInner (T y) x * octBasis j.succ := by
  set α := octInner (T x) y
  set β := octInner (T y) x
  rw [polarA_def, polarSym_eq_add,
    polarSym_octSMulRight_of_mem_reSubmodule T hx hy (star (octBasis i.succ)),
    polarSym_octSMulRight_of_mem_reSubmodule T hx hy (star (octBasis j.succ)),
    star_star, star_star, mul_add, add_mul]
  have hi1 : octBasis i.succ * (α * star (octBasis i.succ)) =
      octBasis i.succ * α * star (octBasis i.succ) := by
    have ha : associator (octBasis i.succ) α (star (octBasis i.succ)) = 0 := by
      rw [star_octBasis_succ, associator_neg_third, CayleyDickson.associator_self_outer, neg_zero]
    exact (sub_eq_zero.mp ha).symm
  have hi2 : octBasis i.succ * (octBasis i.succ * β) = -β := by
    rw [← CayleyDickson.left_alternative, octBasis_succ_sq, neg_mul, one_mul]
  have hj1 : α * star (octBasis j.succ) * octBasis j.succ = α := by
    rw [star_octBasis_succ, mul_neg, neg_mul, CayleyDickson.right_alternative, octBasis_succ_sq,
      mul_neg, mul_one, neg_neg]
  rw [hi1, hi2, hj1, two_smul]
  abel

/-- Evaluation of `polarB` on `Re H` for `i ≠ j` via the left and right Moufang identities:
`B_{ij}(x, y) = e_i * ⟨T x, y⟩ * e_i - e_j * ⟨T y, x⟩ * e_j - [e_i, e_j, (e_i * e_j) * ⟨T y, x⟩]`.
-/
theorem polarB_eq (T : RightParaLinearMap H H) {i j : Fin 7} (hij : i ≠ j) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarB T i j x y =
      octBasis i.succ * octInner (T x) y * octBasis i.succ -
        octBasis j.succ * octInner (T y) x * octBasis j.succ -
        associator (octBasis i.succ) (octBasis j.succ)
          ((octBasis i.succ * octBasis j.succ) * octInner (T y) x) := by
  set α := octInner (T x) y
  set β := octInner (T y) x
  set u := octBasis i.succ
  set v := octBasis j.succ
  rw [polarB_def, polarSym_octSMulRight_of_mem_reSubmodule T hx hy (star (u * v)),
    star_star, star_octBasis_succ_mul_eq_neg hij, mul_neg, mul_add, add_mul, mul_neg, neg_mul]
  have hterm1 : -(u * (α * (u * v)) * v) = u * α * u := by
    rw [← CayleyDickson.moufang_left, CayleyDickson.right_alternative, octBasis_succ_sq,
      mul_neg, mul_one, neg_neg]
  have hterm2 : u * (u * v * β) * v = -(v * β * v) - associator u v (u * v * β) := by
    have hassoc : u * (u * v * β) * v =
        u * ((u * v * β) * v) + associator u (u * v * β) v := by
      rw [associator_apply]; abel
    have hmouf : (u * v * β) * v = u * (v * β * v) :=
      (CayleyDickson.moufang_right u β v).symm
    rw [hassoc, hmouf, ← CayleyDickson.left_alternative, octBasis_succ_sq, neg_mul, one_mul,
      CayleyDickson.associator_swap_right u (u * v * β) v]
    abel
  rw [hterm1, hterm2]
  abel

/-- Evaluation of `polarC` on `Re H` for `i ≠ j` via the right Moufang and Five-Terms identities:
`C_{ij}(x, y) = e_i * ⟨T x, y⟩ * e_i - e_j * ⟨T y, x⟩ * e_j + [e_i, e_j, (e_i * e_j) * ⟨T x, y⟩]`.
-/
theorem polarC_eq (T : RightParaLinearMap H H) {i j : Fin 7} (hij : i ≠ j) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarC T i j x y =
      octBasis i.succ * octInner (T x) y * octBasis i.succ -
        octBasis j.succ * octInner (T y) x * octBasis j.succ +
        associator (octBasis i.succ) (octBasis j.succ)
          ((octBasis i.succ * octBasis j.succ) * octInner (T x) y) := by
  set α := octInner (T x) y
  set β := octInner (T y) x
  set u := octBasis i.succ
  set v := octBasis j.succ
  rw [polarC_def, polarSym_octSMulRight_of_mem_reSubmodule T hx hy (star (u * v)),
    star_star, star_octBasis_succ_mul_eq_neg hij, mul_neg, add_mul, neg_mul, mul_add, mul_neg]
  have hterm2 : u * ((u * v * β) * v) = -(v * β * v) := by
    rw [← CayleyDickson.moufang_right u β v, ← CayleyDickson.left_alternative,
      octBasis_succ_sq, neg_mul, one_mul]
  have hterm1 : -(u * (α * (u * v) * v)) = u * α * u - u * associator α (u * v) v := by
    have hassoc : α * (u * v) * v = α * ((u * v) * v) + associator α (u * v) v := by
      rw [associator_apply]; abel
    have huvv : (u * v) * v = -u := by
      rw [CayleyDickson.right_alternative, octBasis_succ_sq, mul_neg, mul_one]
    have huau : u * (α * u) = u * α * u :=
      (sub_eq_zero.mp (CayleyDickson.associator_self_outer u α)).symm
    rw [hassoc, huvv, mul_neg, mul_add, mul_neg, huau]
    abel
  have hfive : -(u * associator α (u * v) v) = associator u v ((u * v) * α) := by
    have hf := oct_five_term u v (u * v) α
    rw [associator_octBasis_mul_self i j, zero_mul, add_zero,
      CayleyDickson.associator_self_left, zero_sub,
      octBasis_succ_mul_cancel_left hij, CayleyDickson.associator_self_left, neg_zero,
      zero_add] at hf
    have houter : associator v (u * v) α = -associator α (u * v) v :=
      (oct_associator_antisymm α (u * v) v).2.2
    rw [houter, mul_neg] at hf
    exact hf
  rw [hterm1, hterm2, sub_eq_add_neg (u * α * u), hfive]
  abel

private theorem linear_comb_sum_polarA {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β rα rβ : V) :
    (7 : ℝ) • (7 : ℝ) • (2 : ℝ) • α + (7 : ℝ) • ((12 : ℝ) • rα - (5 : ℝ) • α) +
      (7 : ℝ) • ((5 : ℝ) • β - (12 : ℝ) • rβ) =
      (63 : ℝ) • α + (35 : ℝ) • β + (84 : ℝ) • (rα - rβ) := by
  module

private theorem linear_comb_sum_abc {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β rα rβ : V) :
    (7 : ℝ) • (24 : ℝ) • α + (-48 : ℝ) • (α - rα) - (-48 : ℝ) • (β - rβ) =
      (120 : ℝ) • α + (48 : ℝ) • β + (48 : ℝ) • (rα - rβ) := by
  module

private theorem linear_comb_polarization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β rα rβ : V) :
    α = (1 / 56 : ℝ) • ((120 : ℝ) • α + (48 : ℝ) • β + (48 : ℝ) • (rα - rβ)) -
      (1 / 98 : ℝ) • ((63 : ℝ) • α + (35 : ℝ) • β + (84 : ℝ) • (rα - rβ)) -
      (1 / 2 : ℝ) • (α + β) := by
  module

private theorem sum_polarA_eq (T : RightParaLinearMap H H) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    ∑ i : Fin 7, ∑ j : Fin 7, polarA T i j x y =
      (63 : ℝ) • octInner (T x) y + (35 : ℝ) • octInner (T y) x +
        (84 : ℝ) • (octRe (octInner (T x) y) • (1 : DivisionOctonionReal) -
          octRe (octInner (T y) x) • (1 : DivisionOctonionReal)) := by
  set α := octInner (T x) y
  set β := octInner (T y) x
  have hrew : ∑ i : Fin 7, ∑ j : Fin 7, polarA T i j x y =
      ∑ i : Fin 7, ∑ j : Fin 7,
        ((2 : ℝ) • α + octBasis i.succ * α * star (octBasis i.succ) +
          octBasis j.succ * β * octBasis j.succ) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ polarA_eq T i j hx hy
  rw [hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
  rw [sum_octBasis_mul_self_eq β, sum_octBasis_mul_star_eq α]
  exact linear_comb_sum_polarA α β _ _

private theorem sum_filter_ne_eq_sum_erase {M : Type*} [AddCommMonoid M]
    (f : Fin 7 → Fin 7 → M) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 ↦ p.1 ≠ p.2), f p.1 p.2 =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, f i j := by
  rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun j : Fin 7 ↦ i ≠ j) = Finset.univ.erase i := by
    ext j
    simp [eq_comm]
  rw [hset]

private theorem sum_two_polarA_add_polarB_add_polarC_eq (T : RightParaLinearMap H H) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      ((2 : ℝ) • polarA T i j x y + polarB T i j x y + polarC T i j x y) =
      (120 : ℝ) • octInner (T x) y + (48 : ℝ) • octInner (T y) x +
        (48 : ℝ) • (octRe (octInner (T x) y) • (1 : DivisionOctonionReal) -
          octRe (octInner (T y) x) • (1 : DivisionOctonionReal)) := by
  set α := octInner (T x) y
  set β := octInner (T y) x
  have h4 : (4 : ℝ) • α = (2 : ℝ) • α + (2 : ℝ) • α := by
    rw [← add_smul]
    norm_num
  have hterm : ∀ i : Fin 7, ∀ j ∈ (Finset.univ : Finset (Fin 7)).erase i,
      (2 : ℝ) • polarA T i j x y + polarB T i j x y + polarC T i j x y =
        (4 : ℝ) • α +
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * α) -
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * β) := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [polarA_eq T i j hx hy, polarB_eq T hij hx hy, polarC_eq T hij hx hy,
      star_octBasis_succ, mul_neg]
    change (2 : ℝ) • ((2 : ℝ) • α + -(octBasis i.succ * α * octBasis i.succ) +
        octBasis j.succ * β * octBasis j.succ) + _ + _ = _
    rw [two_smul ℝ, h4]
    abel
  have hrew : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      ((2 : ℝ) • polarA T i j x y + polarB T i j x y + polarC T i j x y) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        ((4 : ℝ) • α +
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * α) -
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * β)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hterm i)
  have herase_assoc : ∀ p : DivisionOctonionReal, ∀ i : Fin 7,
      ∑ j ∈ (Finset.univ : Finset (Fin 7)).erase i,
        associator (octBasis i.succ) (octBasis j.succ)
          ((octBasis i.succ * octBasis j.succ) * p) =
      ∑ j : Fin 7,
        associator (octBasis i.succ) (octBasis j.succ)
          ((octBasis i.succ * octBasis j.succ) * p) := by
    intro p i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      CayleyDickson.associator_self_left, zero_add]
  have hconst_i : ∀ i : Fin 7,
      ∑ _ ∈ (Finset.univ : Finset (Fin 7)).erase i, (4 : ℝ) • α = (24 : ℝ) • α := by
    intro i
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hinner_i : ∀ i : Fin 7,
      ∑ j ∈ (Finset.univ : Finset (Fin 7)).erase i,
        ((4 : ℝ) • α +
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * α) -
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * β)) =
      (24 : ℝ) • α +
        ∑ j : Fin 7,
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * α) -
        ∑ j : Fin 7,
          associator (octBasis i.succ) (octBasis j.succ)
            ((octBasis i.succ * octBasis j.succ) * β) := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst_i, herase_assoc α i,
      herase_assoc β i]
  rw [hrew, Finset.sum_congr rfl fun i _ ↦ hinner_i i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    sum_associator_eq_neg_fortyeight_octIm α, sum_associator_eq_neg_fortyeight_octIm β,
    octIm_def, octIm_def]
  exact linear_comb_sum_abc α β _ _

/-- Octonionic polarization identity on `Re H`: for any right para-linear operator `T` on a
pre-Hilbert `𝕆`-bimodule `H` and any `x, y ∈ Re H`, the octonionic inner product `⟨T x, y⟩` is
uniquely reconstructed from `polarA`, `polarB`, `polarC`, and `polarSym`. -/
theorem octonionic_polarization (T : RightParaLinearMap H H) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    octInner (T x) y =
      (1 / 56 : ℝ) • ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        ((2 : ℝ) • polarA T i j x y + polarB T i j x y + polarC T i j x y) -
      (1 / 98 : ℝ) • ∑ i : Fin 7, ∑ j : Fin 7, polarA T i j x y -
      (1 / 2 : ℝ) • polarSym T x y := by
  rw [sum_two_polarA_add_polarB_add_polarC_eq T hx hy, sum_polarA_eq T hx hy, polarSym_eq_add]
  exact linear_comb_polarization (octInner (T x) y) (octInner (T y) x) _ _

/-- Product-filter formulation of `octonionic_polarization` summing over
`p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 ↦ p.1 ≠ p.2)`. -/
theorem octonionic_polarization_filter (T : RightParaLinearMap H H) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    octInner (T x) y =
      (1 / 56 : ℝ) • ∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 ↦ p.1 ≠ p.2),
        ((2 : ℝ) • polarA T p.1 p.2 x y + polarB T p.1 p.2 x y + polarC T p.1 p.2 x y) -
      (1 / 98 : ℝ) • ∑ i : Fin 7, ∑ j : Fin 7, polarA T i j x y -
      (1 / 2 : ℝ) • polarSym T x y := by
  rw [sum_filter_ne_eq_sum_erase
    (fun i j ↦ (2 : ℝ) • polarA T i j x y + polarB T i j x y + polarC T i j x y),
    octonionic_polarization T hx hy]

/-! ### Verification on the Identity Operator -/

/-- For `T = id` and `x, y ∈ Re H`, `polarSym (id H) x y = (2 * ⟪x, y⟫_ℝ) • 1`. -/
theorem polarSym_id_of_mem_reSubmodule {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarSym (RightParaLinearMap.id H) x y = (2 * ⟪x, y⟫_ℝ) • (1 : DivisionOctonionReal) := by
  rw [polarSym_eq_add, RightParaLinearMap.id_apply, RightParaLinearMap.id_apply,
    octInner_eq_real_inner_smul_one hx hy, octInner_eq_real_inner_smul_one hy hx,
    real_inner_comm y x, ← add_smul, two_mul]

/-- For `T = id`, `x, y ∈ Re H`, and any imaginary octonion `J` (`star J = -J`),
`polarSym (id H) x (y ◃ J) = 0`. -/
theorem polarSym_id_octSMulRight_of_star_eq_neg {x y : H} {J : DivisionOctonionReal}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) (hJ : star J = -J) :
    polarSym (RightParaLinearMap.id H) x (y ◃ J) = 0 := by
  rw [polarSym_octSMulRight_of_mem_reSubmodule (RightParaLinearMap.id H) hx hy J,
    RightParaLinearMap.id_apply, RightParaLinearMap.id_apply,
    octInner_eq_real_inner_smul_one hx hy, octInner_eq_real_inner_smul_one hy hx,
    real_inner_comm y x, hJ, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    smul_neg, add_neg_cancel]

/-- For `T = id` and `x, y ∈ Re H`, `polarA (id H) i j x y = (2 * ⟪x, y⟫_ℝ) • 1`. -/
theorem polarA_id_of_mem_reSubmodule (i j : Fin 7) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarA (RightParaLinearMap.id H) i j x y = (2 * ⟪x, y⟫_ℝ) • (1 : DivisionOctonionReal) := by
  have hstar : ∀ k : Fin 7, star (star (octBasis k.succ)) = -star (octBasis k.succ) := fun k ↦
    star_eq_neg_of_mem_unitImaginarySphere
      (star_mem_unitImaginarySphere (octBasis_succ_mem_unitImaginarySphere k))
  rw [polarA_def, polarSym_id_of_mem_reSubmodule hx hy,
    polarSym_id_octSMulRight_of_star_eq_neg hx hy (hstar i),
    polarSym_id_octSMulRight_of_star_eq_neg hx hy (hstar j),
    mul_zero, zero_mul, add_zero, add_zero]

/-- For `T = id`, `i ≠ j`, and `x, y ∈ Re H`, `polarB (id H) i j x y = 0`. -/
theorem polarB_id_of_mem_reSubmodule {i j : Fin 7} (hij : i ≠ j) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarB (RightParaLinearMap.id H) i j x y = 0 := by
  rw [polarB_def,
    polarSym_id_octSMulRight_of_star_eq_neg hx hy
      (star_eq_neg_of_mem_unitImaginarySphere (star_octBasis_succ_mul_mem_unitImaginarySphere hij)),
    mul_zero, zero_mul]

/-- For `T = id`, `i ≠ j`, and `x, y ∈ Re H`, `polarC (id H) i j x y = 0`. -/
theorem polarC_id_of_mem_reSubmodule {i j : Fin 7} (hij : i ≠ j) {x y : H}
    (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H) :
    polarC (RightParaLinearMap.id H) i j x y = 0 := by
  rw [polarC_def,
    polarSym_id_octSMulRight_of_star_eq_neg hx hy
      (star_eq_neg_of_mem_unitImaginarySphere (star_octBasis_succ_mul_mem_unitImaginarySphere hij)),
    zero_mul, mul_zero]

/-! ### Subsection 6.3: General Sesquilinear Reconstruction and Slice-Cone Uniqueness -/

/-- General sesquilinear polarization identity: for `x = ∑_{l=0}^7 e_l ▹ x_l` and
`y = ∑_{k=0}^7 e_k ▹ y_k` with `x_l, y_k ∈ Re H`, `⟨T x, y⟩` is reconstructed componentwise from
the quadratic form on the slice cone. -/
theorem general_polarization_decomp (T : RightParaLinearMap H H) {x y : Fin 8 → H}
    (hx : ∀ l, x l ∈ reSubmodule H) (hy : ∀ k, y k ∈ reSubmodule H) :
    octInner (T (∑ l : Fin 8, octBasis l ▹ x l)) (∑ k : Fin 8, octBasis k ▹ y k) =
      ∑ l : Fin 8, ∑ k : Fin 8,
        (star (octBasis l) *
          ((1 / 56 : ℝ) • ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
              ((2 : ℝ) • polarA T i j (x l) (y k) +
                polarB T i j (x l) (y k) + polarC T i j (x l) (y k)) -
            (1 / 98 : ℝ) • ∑ i : Fin 7, ∑ j : Fin 7, polarA T i j (x l) (y k) -
            (1 / 2 : ℝ) • polarSym T (x l) (y k))) * octBasis k := by
  rw [← sesquilinearForm_apply, sesquilinearForm_sum_reSubmodule_left T hx hy]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sesquilinearForm_apply, ← octonionic_polarization T (hx l) (hy k)]

/-- If the quadratic form `z ↦ ⟨T z, z⟩` of a right para-linear operator `T` vanishes identically
on `sliceCone H`, then `T = 0`. -/
theorem eq_zero_of_quadForm_eq_zero_on_sliceCone {T : RightParaLinearMap H H}
    (hQ : ∀ z ∈ sliceCone H, octInner (T z) z = 0) :
    T = 0 := by
  have hm_re : ∀ {u v : H}, u ∈ reSubmodule H → v ∈ reSubmodule H → polarSym T u v = 0 := by
    intro u v hu hv
    rw [polarSym_def, quadForm_apply, quadForm_apply,
      hQ (u + v) (reSubmodule_subset_sliceCone (add_mem hu hv)),
      hQ (u - v) (reSubmodule_subset_sliceCone (sub_mem hu hv)),
      sub_zero, smul_zero]
  have hm_slice : ∀ {u v : H} {J : DivisionOctonionReal},
      u ∈ reSubmodule H → v ∈ reSubmodule H → J ∈ unitImaginarySphere →
      polarSym T u (v ◃ J) = 0 := by
    intro u v J hu hv hJ
    rw [polarSym_def, quadForm_apply, quadForm_apply,
      hQ (u + v ◃ J) (add_octSMulRight_mem_sliceCone hu hv hJ),
      hQ (u - v ◃ J) (sub_octSMulRight_mem_sliceCone hu hv hJ),
      sub_zero, smul_zero]
  apply RightParaLinearMap.ext_reSubmodule
  intro x hx
  rw [RightParaLinearMap.zero_apply, eq_zero_iff_octInner_eq_zero_on_reSubmodule]
  intro y hy
  have hA : ∀ i j : Fin 7, polarA T i j x y = 0 := fun i j ↦ by
    rw [polarA_def, hm_re hx hy,
      hm_slice hx hy (star_mem_unitImaginarySphere (octBasis_succ_mem_unitImaginarySphere i)),
      hm_slice hx hy (star_mem_unitImaginarySphere (octBasis_succ_mem_unitImaginarySphere j)),
      mul_zero, zero_mul, add_zero, add_zero]
  have hBC : ∀ i : Fin 7, ∀ j ∈ (Finset.univ : Finset (Fin 7)).erase i,
      (2 : ℝ) • polarA T i j x y + polarB T i j x y + polarC T i j x y = 0 := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hJ : star (octBasis i.succ * octBasis j.succ) ∈ unitImaginarySphere :=
      star_octBasis_succ_mul_mem_unitImaginarySphere hij
    rw [hA i j, polarB_def, polarC_def, hm_slice hx hy hJ,
      smul_zero, mul_zero, zero_mul, mul_zero, add_zero, add_zero]
  rw [octonionic_polarization T hx hy,
    Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (hBC i)),
    Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hA i j),
    hm_re hx hy, smul_zero, smul_zero, smul_zero, sub_zero, sub_zero]

theorem quadForm_eq_zero_on_sliceCone_iff {T : RightParaLinearMap H H} :
    (∀ z ∈ sliceCone H, octInner (T z) z = 0) ↔ T = 0 := by
  refine ⟨eq_zero_of_quadForm_eq_zero_on_sliceCone, ?_⟩
  rintro rfl z _
  simp

/-! ### Commutator Identity Along Unit Imaginary Directions -/

/-- For any right para-linear operator `T`, elements `x, y ∈ Re H`, and unit imaginary octonion
`J ∈ 𝕊`, `m_T(x, y ◃ J) + m_T(y, x ◃ J) = m_T(x, y) * J - J * m_T(x, y)`. -/
theorem polarSym_octSMulRight_add_swap (T : RightParaLinearMap H H) {x y : H}
    {J : DivisionOctonionReal} (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H)
    (hJ : J ∈ unitImaginarySphere) :
    polarSym T x (y ◃ J) + polarSym T y (x ◃ J) =
      polarSym T x y * J - J * polarSym T x y := by
  rw [polarSym_octSMulRight_of_mem_reSubmodule T hx hy J,
    polarSym_octSMulRight_of_mem_reSubmodule T hy hx J,
    star_eq_neg_of_mem_unitImaginarySphere hJ, polarSym_eq_add,
    neg_mul, neg_mul, add_mul, mul_add]
  abel

/-- Left-action variant `m_T(x, J ▹ y) + m_T(y, J ▹ x) = m_T(x, y) * J - J * m_T(x, y)` for
`x, y ∈ Re H` and `J ∈ 𝕊`. -/
theorem polarSym_octSMulLeft_add_swap (T : RightParaLinearMap H H) {x y : H}
    {J : DivisionOctonionReal} (hx : x ∈ reSubmodule H) (hy : y ∈ reSubmodule H)
    (hJ : J ∈ unitImaginarySphere) :
    polarSym T x (J ▹ y) + polarSym T y (J ▹ x) =
      polarSym T x y * J - J * polarSym T x y := by
  rw [mem_reSubmodule_iff_comm.mp hy J, mem_reSubmodule_iff_comm.mp hx J]
  exact polarSym_octSMulRight_add_swap T hx hy hJ

end Polarization

end Papers.arxiv_2512_04707
