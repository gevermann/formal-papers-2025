module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Papers.arxiv_2506_19371.BraidArtinPresentation

/-!
# Integer Torus, Pillow Sphere Orbifold, and `SL(2, ℤ)` Circle Permutations

This module formalizes the flat-orbifold geometry of the integer torus `𝕋 = ℂ / 𝔊` and pillow
sphere `𝕊 = 𝕋 / {±1}` together with the linear action of `SL(2, ℤ)` and descended action of
`PSL(2, ℤ)` from Section 1 (`d1.tex`, lines 362–448) and the coordinate and diagonal circles
from Appendix A (`dA.tex`, lines 685–691 and 730–789) of Alexis Marin,
*"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$"*
(`arXiv:2506.19371v1`), under standard Lean axioms.

## Main declarations

* `gaussianPeriodPair`, `GaussianLattice`, `mem_gaussianLattice_iff`: the Gaussian period lattice
  `𝔊 = ℤ + iℤ` inside `ℂ`, its stability under conjugation and multiplication by `i`, and the
  characterization `add_self_mem_gaussianLattice_iff` of half-periods.
* `IntegerTorus`, `toTorus`, `PillowSphere`, `toPillow`: the quotient torus `𝕋 = ℂ ⧸ 𝔊` and the
  pillow sphere `𝕊 = 𝕋 / {±1}`.
* `ptInftyTorus`, `ptPTorus`, `ptNTorus`, `ptMTorus`, `ptInfty`, `ptP`, `ptN`, `ptM`,
  `ptTorus_pairwise_ne`, `pt_pairwise_ne`: the four 2-torsion orbifold points `{∞, p, n, m}` and
  their pairwise distinctness on `𝕋` and `𝕊`.
* `sl2ActComplex`, `sl2ActTorus`, `sl2ActPillow`, `psl2PillowHom`,
  `instMulActionSL2IntegerTorus`, `instMulActionSL2PillowSphere`,
  `instMulActionPSL2PillowSphere`: the linear `SL(2, ℤ)`-action on `(ℂ, 𝔊)` and descended
  `SL(2, ℤ)` and `PSL(2, ℤ)` actions on `𝕊`, preservation `sl2_smul_mem_twoTorsion` of
  `{p, n, m}`, and explicit action formulas for `matA` and `matB` from `BraidArtinPresentation`.
* `circleT`, `circleU`, `diagPlus`, `diagMinus`, `pillowCircleT`, `pillowCircleU`,
  `pillowDiagPlus`, `pillowDiagMinus`: the coordinate circles `𝐭 = ℝ/ℤ`, `𝐮 = ℝi/ℤi` and diagonal
  circles `Δ₊ = ℝ(1+i)/ℤ(1+i)`, `Δ₋ = ℝ(1-i)/ℤ(1-i)`, their characterizations as fixed loci of
  the reflections `z ↦ ±z̄` and `z ↦ ±iz̄`, and their permutations under `matA` and `matB`.

## Source correspondence

* `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`):
  * Section 1 (`d1.tex`, lines 362–448): `IntegerTorus`, `PillowSphere`, `ptInfty`, `ptP`, `ptN`,
    `ptM`, `pt_pairwise_ne`, `sl2ActComplex`, `sl2ActTorus`, `sl2ActPillow`, `psl2PillowHom`,
    `instMulActionSL2PillowSphere`, `instMulActionPSL2PillowSphere`, `sl2_smul_ptInfty`,
    `sl2_smul_mem_twoTorsion`, `matA_smul_ptP`, `matA_smul_ptN`, `matA_smul_ptM`,
    `matB_smul_ptP`, `matB_smul_ptN`, `matB_smul_ptM`.
  * Appendix A (`dA.tex`, lines 685–691 & 730–789): `gaussianPeriodPair`, `GaussianLattice`,
    `mem_gaussianLattice_iff`, `circleT`, `circleU`, `diagPlus`, `diagMinus`, `pillowCircleT`,
    `pillowCircleU`, `pillowDiagPlus`, `pillowDiagMinus`, `circleT_eq_fixed_conj`,
    `circleU_eq_fixed_neg_conj`, `diagPlus_eq_fixed_I_mul_conj`,
    `diagMinus_eq_fixed_neg_I_mul_conj`, `matA_image_pillowCircleT`,
    `matA_image_pillowCircleU`, `matA_image_pillowDiagPlus`, `matB_image_pillowCircleU`,
    `matB_image_pillowCircleT`, `matB_image_pillowDiagMinus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19371

open scoped MatrixGroups

noncomputable section

/-! ### 1. Gaussian Lattice, Integer Torus, Pillow Sphere, and 2-Torsion Points -/

/-- The Gaussian period pair `(1, i)` generating `𝔊 = ℤ + iℤ`. -/
def gaussianPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 : a = 0 := by simpa using congr_arg Complex.re h
    have h2 : b = 0 := by simpa using congr_arg Complex.im h
    exact ⟨h1, h2⟩

/-- The first fundamental period of `gaussianPeriodPair` is `1`. -/
@[simp] theorem gaussianPeriodPair_ω₁ : gaussianPeriodPair.ω₁ = 1 := by rfl

/-- The second fundamental period of `gaussianPeriodPair` is `i`. -/
@[simp] theorem gaussianPeriodPair_ω₂ : gaussianPeriodPair.ω₂ = Complex.I := by rfl

/-- The Gaussian integer lattice `𝔊 = ℤ + iℤ` inside `ℂ`. -/
abbrev GaussianLattice : Submodule ℤ ℂ := gaussianPeriodPair.lattice

/-- Membership in `GaussianLattice` is integrality of real and imaginary parts. -/
theorem mem_gaussianLattice_iff (z : ℂ) :
    z ∈ GaussianLattice ↔ (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) := by
  rw [GaussianLattice, PeriodPair.mem_lattice]
  simp only [gaussianPeriodPair_ω₁, gaussianPeriodPair_ω₂]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨b, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩

/-- `1` belongs to `GaussianLattice`. -/
theorem one_mem_gaussianLattice : (1 : ℂ) ∈ GaussianLattice :=
  (mem_gaussianLattice_iff 1).mpr ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩

/-- `i` belongs to `GaussianLattice`. -/
theorem I_mem_gaussianLattice : Complex.I ∈ GaussianLattice :=
  (mem_gaussianLattice_iff Complex.I).mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

/-- Multiplication by `i` preserves `GaussianLattice`. -/
theorem mul_I_mem_gaussianLattice {z : ℂ} (hz : z ∈ GaussianLattice) :
    Complex.I * z ∈ GaussianLattice := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff z).mp hz
  rw [mem_gaussianLattice_iff]
  exact ⟨⟨-b, by simp [hb]⟩, ⟨a, by simp [ha]⟩⟩

/-- Complex conjugation preserves `GaussianLattice`. -/
theorem conj_mem_gaussianLattice {z : ℂ} (hz : z ∈ GaussianLattice) :
    starRingEnd ℂ z ∈ GaussianLattice := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff z).mp hz
  rw [mem_gaussianLattice_iff]
  exact ⟨⟨a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩

private lemma not_int_of_half {x : ℝ} (hx : x = 1 / 2 ∨ x = -(1 / 2)) (a : ℤ) (ha : x = a) :
    False := by
  rcases hx with h | h
  · have : (2 : ℝ) * a = 1 := by linarith
    norm_cast at this
    omega
  · have : (2 : ℝ) * a = -1 := by linarith
    norm_cast at this
    omega

/-- A complex number with real part `±1/2` does not belong to `GaussianLattice`. -/
theorem notMem_gaussianLattice_of_re_half {z : ℂ} (hz : z.re = 1 / 2 ∨ z.re = -(1 / 2)) :
    z ∉ GaussianLattice := by
  intro h
  obtain ⟨⟨a, ha⟩, _⟩ := (mem_gaussianLattice_iff z).mp h
  exact not_int_of_half hz a ha

/-- A complex number with imaginary part `±1/2` does not belong to `GaussianLattice`. -/
theorem notMem_gaussianLattice_of_im_half {z : ℂ} (hz : z.im = 1 / 2 ∨ z.im = -(1 / 2)) :
    z ∉ GaussianLattice := by
  intro h
  obtain ⟨_, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff z).mp h
  exact not_int_of_half hz b hb

/-- Multiplication by `i` preserves membership in `GaussianLattice` as an equivalence. -/
theorem mul_I_mem_gaussianLattice_iff (z : ℂ) :
    Complex.I * z ∈ GaussianLattice ↔ z ∈ GaussianLattice :=
  ⟨fun hm ↦ by
    have h1 := neg_mem (mul_I_mem_gaussianLattice hm)
    rwa [show -(Complex.I * (Complex.I * z)) = z by rw [← mul_assoc, Complex.I_mul_I]; ring] at h1,
   mul_I_mem_gaussianLattice⟩

/-- Translation by `l ∈ GaussianLattice` preserves `GaussianLattice`-membership. -/
@[simp] theorem add_coe_mem_gaussianLattice_iff (z : ℂ) (l : GaussianLattice) :
    z + (l : ℂ) ∈ GaussianLattice ↔ z ∈ GaussianLattice :=
  GaussianLattice.toAddSubgroup.add_mem_cancel_right l.2

/-- Shifted translation by `l ∈ GaussianLattice` preserves coset membership. -/
@[simp] theorem add_coe_sub_mem_gaussianLattice_iff (w a : ℂ) (l : GaussianLattice) :
    w + (l : ℂ) - a ∈ GaussianLattice ↔ w - a ∈ GaussianLattice := by
  rw [show w + (l : ℂ) - a = (w - a) + l by ring]
  exact add_coe_mem_gaussianLattice_iff (w - a) l

/-- A complex number with real part strictly between `0` and `1` is not in `GaussianLattice`. -/
theorem notMem_gaussianLattice_of_re_unit {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    z ∉ GaussianLattice := by
  intro hmem; obtain ⟨⟨a, ha⟩, _⟩ := (mem_gaussianLattice_iff z).mp hmem
  have : (0 : ℤ) < a := by exact_mod_cast show (0 : ℝ) < a by linarith
  have : a < 1 := by exact_mod_cast show (a : ℝ) < 1 by linarith
  omega

/-- If `0 < z.re < 1/2`, then `z - 1/2` is not in `GaussianLattice`. -/
theorem notMem_gaussianLattice_of_re_sub_half_unit {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1 / 2) :
    z - (1 / 2 : ℂ) ∉ GaussianLattice := by
  intro hmem; obtain ⟨⟨a, ha⟩, _⟩ := (mem_gaussianLattice_iff _).mp hmem; simp at ha
  have : (-1 : ℤ) < a := by exact_mod_cast show -(1 : ℝ) < a by linarith
  have : a < 0 := by exact_mod_cast show (a : ℝ) < 0 by linarith
  omega

/-- A complex number `z` satisfies `z + z ∈ 𝔊` if and only if `z` lies in one of the four
half-period cosets `𝔊`, `1/2 + 𝔊`, `i/2 + 𝔊`, or `(1 + i)/2 + 𝔊`. -/
theorem add_self_mem_gaussianLattice_iff (z : ℂ) :
    z + z ∈ GaussianLattice ↔
      z ∈ GaussianLattice ∨ z - 1 / 2 ∈ GaussianLattice ∨
        z - Complex.I / 2 ∈ GaussianLattice ∨
        z - (1 + Complex.I) / 2 ∈ GaussianLattice := by
  constructor
  · intro hy
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff (z + z)).mp hy
    have hre : z.re = (a : ℝ) / 2 := by simp at ha; linarith
    have him : z.im = (b : ℝ) / 2 := by simp at hb; linarith
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases Int.even_or_odd b with ⟨l, hl⟩ | ⟨l, hl⟩
    · left
      rw [mem_gaussianLattice_iff]
      exact ⟨⟨k, by rw [hre, hk]; push_cast; ring⟩, ⟨l, by rw [him, hl]; push_cast; ring⟩⟩
    · right; right; left
      rw [mem_gaussianLattice_iff]
      exact ⟨⟨k, by simp [hre, hk]⟩, ⟨l, by simp [him, hl]; ring⟩⟩
    · right; left
      rw [mem_gaussianLattice_iff]
      exact ⟨⟨k, by simp [hre, hk]; ring⟩, ⟨l, by simp [him, hl]⟩⟩
    · right; right; right
      rw [mem_gaussianLattice_iff]
      exact ⟨⟨k, by simp [hre, hk]; ring⟩, ⟨l, by simp [him, hl]; ring⟩⟩
  · rintro (h | h | h | h)
    · exact add_mem h h
    · convert add_mem (add_mem h h) one_mem_gaussianLattice using 1; ring
    · convert add_mem (add_mem h h) I_mem_gaussianLattice using 1; ring
    · convert add_mem (add_mem h h)
        (add_mem one_mem_gaussianLattice I_mem_gaussianLattice) using 1; ring

/-- The integer torus `𝕋 = ℂ ⧸ 𝔊`. -/
abbrev IntegerTorus : Type := ℂ ⧸ GaussianLattice.toAddSubgroup

/-- Quotient projection `ℂ →+ IntegerTorus`. -/
@[expose] def toTorus : ℂ →+ IntegerTorus :=
  QuotientAddGroup.mk' GaussianLattice.toAddSubgroup

/-- Definitional unfolding of `toTorus`. -/
theorem toTorus_def : toTorus = QuotientAddGroup.mk' GaussianLattice.toAddSubgroup := rfl

/-- Equality in `IntegerTorus` modulo `GaussianLattice`. -/
theorem toTorus_eq_iff (z w : ℂ) : toTorus z = toTorus w ↔ z - w ∈ GaussianLattice := by
  rw [toTorus_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  exact ⟨fun h ↦ by
      have h' : -(-z + w) ∈ GaussianLattice := neg_mem h
      rwa [show -(-z + w) = z - w by ring] at h',
    fun h ↦ by
      have h' : -(z - w) ∈ GaussianLattice := neg_mem h
      rwa [show -(z - w) = -z + w by ring] at h'⟩

/-- The pillow sphere `𝕊 = 𝕋 / {±1}`. -/
@[expose] def PillowSphere : Type := Quot (fun x y : IntegerTorus ↦ x = y ∨ x = -y)

/-- Quotient projection `IntegerTorus → PillowSphere`. -/
@[expose] def toPillow : IntegerTorus → PillowSphere :=
  Quot.mk (fun x y : IntegerTorus ↦ x = y ∨ x = -y)

/-- Antipodal identification `[-x] = [x]` on `PillowSphere`. -/
@[simp] theorem toPillow_neg (x : IntegerTorus) : toPillow (-x) = toPillow x :=
  Quot.sound (Or.inr rfl)

/-- Quotient induction principle lifting predicates on `PillowSphere` to `ℂ`. -/
theorem pillowSphere_ind {P : PillowSphere → Prop} (h : ∀ z : ℂ, P (toPillow (toTorus z)))
    (x : PillowSphere) : P x := by
  induction x using Quot.ind with
  | _ tx => induction tx using QuotientAddGroup.induction_on with | H z => exact h z

/-- Equality criterion in `PillowSphere`. -/
theorem toPillow_eq_iff (x y : IntegerTorus) : toPillow x = toPillow y ↔ x = y ∨ x = -y := by
  let s : Setoid IntegerTorus :=
    { r := fun a b ↦ a = b ∨ a = -b
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := by rintro a b (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (neg_neg _).symm]
          trans := by
            rintro a b c (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (neg_neg _) } }
  exact @Quotient.eq _ s x y

/-- The marked point `∞ = [(0, 0)]` on `IntegerTorus`. -/
def ptInftyTorus : IntegerTorus := 0
/-- The 2-torsion point `p = [(1/2, 0)]` on `IntegerTorus`. -/
def ptPTorus : IntegerTorus := toTorus (1 / 2)
/-- The 2-torsion point `n = [(0, 1/2)]` on `IntegerTorus`. -/
def ptNTorus : IntegerTorus := toTorus (Complex.I / 2)
/-- The 2-torsion point `m = [(1/2, 1/2)]` on `IntegerTorus`. -/
def ptMTorus : IntegerTorus := toTorus ((1 + Complex.I) / 2)

/-- Definitional unfolding of `ptInftyTorus`. -/
theorem ptInftyTorus_def : ptInftyTorus = 0 := by rfl
/-- Definitional unfolding of `ptPTorus`. -/
theorem ptPTorus_def : ptPTorus = toTorus (1 / 2) := by rfl
/-- Definitional unfolding of `ptNTorus`. -/
theorem ptNTorus_def : ptNTorus = toTorus (Complex.I / 2) := by rfl
/-- Definitional unfolding of `ptMTorus`. -/
theorem ptMTorus_def : ptMTorus = toTorus ((1 + Complex.I) / 2) := by rfl

/-- `ptPTorus` is 2-torsion (`-p = p`). -/
@[simp] theorem neg_ptPTorus : -ptPTorus = ptPTorus := by
  rw [ptPTorus_def, ← map_neg, toTorus_eq_iff]; convert neg_mem one_mem_gaussianLattice using 1
  ring

/-- `ptNTorus` is 2-torsion (`-n = n`). -/
@[simp] theorem neg_ptNTorus : -ptNTorus = ptNTorus := by
  rw [ptNTorus_def, ← map_neg, toTorus_eq_iff]; convert neg_mem I_mem_gaussianLattice using 1; ring

/-- `ptMTorus` is 2-torsion (`-m = m`). -/
@[simp] theorem neg_ptMTorus : -ptMTorus = ptMTorus := by
  rw [ptMTorus_def, ← map_neg, toTorus_eq_iff]
  convert neg_mem (add_mem one_mem_gaussianLattice I_mem_gaussianLattice) using 1; ring

/-- The four 2-torsion points are pairwise distinct in `IntegerTorus`. -/
theorem ptTorus_pairwise_ne :
    ptInftyTorus ≠ ptPTorus ∧ ptInftyTorus ≠ ptNTorus ∧ ptInftyTorus ≠ ptMTorus ∧
    ptPTorus ≠ ptNTorus ∧ ptPTorus ≠ ptMTorus ∧ ptNTorus ≠ ptMTorus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [ptInftyTorus_def, ← map_zero toTorus, ptPTorus_def, toTorus_eq_iff] at h
    exact notMem_gaussianLattice_of_re_half (Or.inr (by simp)) h
  · intro h; rw [ptInftyTorus_def, ← map_zero toTorus, ptNTorus_def, toTorus_eq_iff] at h
    exact notMem_gaussianLattice_of_im_half (Or.inr (by simp)) h
  · intro h; rw [ptInftyTorus_def, ← map_zero toTorus, ptMTorus_def, toTorus_eq_iff] at h
    exact notMem_gaussianLattice_of_re_half (Or.inr (by simp)) h
  · intro h; rw [ptPTorus_def, ptNTorus_def, toTorus_eq_iff] at h
    exact notMem_gaussianLattice_of_re_half (Or.inl (by simp)) h
  · intro h; rw [ptPTorus_def, ptMTorus_def, toTorus_eq_iff] at h
    exact notMem_gaussianLattice_of_im_half (Or.inr (by simp)) h
  · intro h; rw [ptNTorus_def, ptMTorus_def, toTorus_eq_iff] at h
    exact notMem_gaussianLattice_of_re_half (Or.inr (by simp)) h

/-- The orbifold point `∞` on `PillowSphere`. -/
def ptInfty : PillowSphere := toPillow ptInftyTorus
/-- The orbifold point `p` on `PillowSphere`. -/
def ptP : PillowSphere := toPillow ptPTorus
/-- The orbifold point `n` on `PillowSphere`. -/
def ptN : PillowSphere := toPillow ptNTorus
/-- The orbifold point `m` on `PillowSphere`. -/
def ptM : PillowSphere := toPillow ptMTorus

/-- Definitional unfolding of `ptInfty`. -/
theorem ptInfty_def : ptInfty = toPillow ptInftyTorus := by rfl
/-- Definitional unfolding of `ptP`. -/
theorem ptP_def : ptP = toPillow ptPTorus := by rfl
/-- Definitional unfolding of `ptN`. -/
theorem ptN_def : ptN = toPillow ptNTorus := by rfl
/-- Definitional unfolding of `ptM`. -/
theorem ptM_def : ptM = toPillow ptMTorus := by rfl

/-- The four orbifold points `∞, p, n, m` are pairwise distinct in `PillowSphere`. -/
theorem pt_pairwise_ne :
    ptInfty ≠ ptP ∧ ptInfty ≠ ptN ∧ ptInfty ≠ ptM ∧
    ptP ≠ ptN ∧ ptP ≠ ptM ∧ ptN ≠ ptM := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ptTorus_pairwise_ne
  simp only [ne_eq, ptInfty_def, ptP_def, ptN_def, ptM_def, toPillow_eq_iff,
    neg_ptPTorus, neg_ptNTorus, neg_ptMTorus, or_self]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### 2. `SL(2, ℤ)` and `PSL(2, ℤ)` Actions on `ℂ`, `IntegerTorus`, and `PillowSphere` -/

/-- Linear action of `M ∈ SL(2, ℤ)` on `ℂ` via `(x + y i) ↦ (a x + b y) + (c x + d y) i`. -/
def sl2ActComplex (M : SL(2, ℤ)) (z : ℂ) : ℂ :=
  ((M 0 0 : ℝ) * z.re + (M 0 1 : ℝ) * z.im : ℝ) +
    ((M 1 0 : ℝ) * z.re + (M 1 1 : ℝ) * z.im : ℝ) * Complex.I

/-- Real part of `sl2ActComplex M z`. -/
@[simp] theorem sl2ActComplex_re (M : SL(2, ℤ)) (z : ℂ) :
    (sl2ActComplex M z).re = (M 0 0 : ℝ) * z.re + (M 0 1 : ℝ) * z.im := by simp [sl2ActComplex]

/-- Imaginary part of `sl2ActComplex M z`. -/
@[simp] theorem sl2ActComplex_im (M : SL(2, ℤ)) (z : ℂ) :
    (sl2ActComplex M z).im = (M 1 0 : ℝ) * z.re + (M 1 1 : ℝ) * z.im := by simp [sl2ActComplex]

/-- Formula for `sl2ActComplex M` in coordinates `x + y i`. -/
theorem sl2ActComplex_add_mul_I (M : SL(2, ℤ)) (x y : ℝ) :
    sl2ActComplex M ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((M 0 0 : ℂ) * x + (M 0 1 : ℂ) * y) + ((M 1 0 : ℂ) * x + (M 1 1 : ℂ) * y) * Complex.I := by
  apply Complex.ext <;> simp

/-- `1 ∈ SL(2, ℤ)` acts as the identity on `ℂ`. -/
@[simp] theorem sl2ActComplex_one (z : ℂ) : sl2ActComplex 1 z = z := by
  apply Complex.ext <;> simp

/-- `sl2ActComplex` respects matrix multiplication in `SL(2, ℤ)`. -/
theorem sl2ActComplex_mul (M N : SL(2, ℤ)) (z : ℂ) :
    sl2ActComplex (M * N) z = sl2ActComplex M (sl2ActComplex N z) := by
  apply Complex.ext <;> {
    simp only [sl2ActComplex_re, sl2ActComplex_im, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    ring }

/-- `-1 ∈ SL(2, ℤ)` acts as negation on `ℂ`. -/
@[simp] theorem sl2ActComplex_neg_one (z : ℂ) : sl2ActComplex (-1) z = -z := by
  apply Complex.ext <;> simp

/-- `sl2ActComplex M` fixes `0`. -/
@[simp] theorem sl2ActComplex_zero (M : SL(2, ℤ)) : sl2ActComplex M 0 = 0 := by
  apply Complex.ext <;> simp

/-- `sl2ActComplex M` is additive. -/
@[simp] theorem sl2ActComplex_add (M : SL(2, ℤ)) (z w : ℂ) :
    sl2ActComplex M (z + w) = sl2ActComplex M z + sl2ActComplex M w := by
  apply Complex.ext <;> simp <;> ring

/-- `sl2ActComplex M` commutes with negation. -/
@[simp] theorem sl2ActComplex_neg (M : SL(2, ℤ)) (z : ℂ) :
    sl2ActComplex M (-z) = -sl2ActComplex M z := by
  apply Complex.ext <;> simp <;> ring

/-- `sl2ActComplex M` preserves subtraction. -/
@[simp] theorem sl2ActComplex_sub (M : SL(2, ℤ)) (z w : ℂ) :
    sl2ActComplex M (z - w) = sl2ActComplex M z - sl2ActComplex M w := by
  rw [sub_eq_add_neg, sl2ActComplex_add, sl2ActComplex_neg, ← sub_eq_add_neg]

/-- `matS = [[0, -1], [1, 0]]` acts on `ℂ` as quarter-turn rotation `z ↦ i z`. -/
@[simp] theorem sl2ActComplex_matS (z : ℂ) : sl2ActComplex matS z = Complex.I * z := by
  apply Complex.ext <;> simp

/-- `sl2ActComplex M` preserves the Gaussian lattice `𝔊`. -/
theorem sl2ActComplex_mem_gaussianLattice {M : SL(2, ℤ)} {z : ℂ} (hz : z ∈ GaussianLattice) :
    sl2ActComplex M z ∈ GaussianLattice := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff z).mp hz
  rw [mem_gaussianLattice_iff]
  exact ⟨⟨M 0 0 * a + M 0 1 * b, by simp [ha, hb]⟩, ⟨M 1 0 * a + M 1 1 * b, by simp [ha, hb]⟩⟩

/-- Descended group automorphism of `IntegerTorus` induced by `M ∈ SL(2, ℤ)`. -/
def sl2ActTorus (M : SL(2, ℤ)) : IntegerTorus →+ IntegerTorus :=
  QuotientAddGroup.map GaussianLattice.toAddSubgroup GaussianLattice.toAddSubgroup
    { toFun := sl2ActComplex M
      map_zero' := sl2ActComplex_zero M
      map_add' := sl2ActComplex_add M }
    (fun _ hz ↦ sl2ActComplex_mem_gaussianLattice hz)

/-- Evaluation of `sl2ActTorus` on `toTorus z`. -/
@[simp] theorem sl2ActTorus_toTorus (M : SL(2, ℤ)) (z : ℂ) :
    sl2ActTorus M (toTorus z) = toTorus (sl2ActComplex M z) := by rfl

/-- Linear left action of `SL(2, ℤ)` on `IntegerTorus`. -/
instance instMulActionSL2IntegerTorus : MulAction SL(2, ℤ) IntegerTorus where
  smul M x := sl2ActTorus M x
  one_smul x := by
    induction x using QuotientAddGroup.induction_on with
    | H z => change sl2ActTorus 1 (toTorus z) = toTorus z; simp
  mul_smul M N x := by
    induction x using QuotientAddGroup.induction_on with
    | H z => change sl2ActTorus (M * N) (toTorus z) = sl2ActTorus M (sl2ActTorus N (toTorus z))
             simp [sl2ActComplex_mul]

/-- Scalar action of `SL(2, ℤ)` on `toTorus z`. -/
@[simp] theorem sl2_smul_toTorus (M : SL(2, ℤ)) (z : ℂ) :
    M • toTorus z = toTorus (sl2ActComplex M z) := by rfl

/-- Descended affine orbifold map on `PillowSphere` induced by `M ∈ SL(2, ℤ)`. -/
def sl2ActPillow (M : SL(2, ℤ)) : PillowSphere → PillowSphere :=
  Quot.map (fun x : IntegerTorus ↦ M • x) (by
    rintro x y (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (map_neg (sl2ActTorus M) y))

/-- Left action of `SL(2, ℤ)` on `PillowSphere`. -/
instance instMulActionSL2PillowSphere : MulAction SL(2, ℤ) PillowSphere where
  smul := sl2ActPillow
  one_smul x := by
    induction x using Quot.ind with
    | _ y => change toPillow ((1 : SL(2, ℤ)) • y) = toPillow y; rw [one_smul]
  mul_smul M N x := by
    induction x using Quot.ind with
    | _ y => change toPillow ((M * N) • y) = toPillow (M • (N • y)); rw [mul_smul]

/-- Scalar action of `SL(2, ℤ)` on `toPillow x`. -/
@[simp] theorem sl2_smul_toPillow (M : SL(2, ℤ)) (x : IntegerTorus) :
    M • toPillow x = toPillow (M • x) := by rfl

/-- `-I ∈ SL(2, ℤ)` acts trivially on `PillowSphere`. -/
@[simp] theorem neg_one_smul_pillow (x : PillowSphere) : (-1 : SL(2, ℤ)) • x = x := by
  induction x using Quot.ind with
  | _ y =>
    induction y using QuotientAddGroup.induction_on with
    | H z =>
      change (-1 : SL(2, ℤ)) • toPillow (toTorus z) = toPillow (toTorus z)
      rw [sl2_smul_toPillow, sl2_smul_toTorus, sl2ActComplex_neg_one, map_neg, toPillow_neg]

private lemma mem_center_sl2_int {M : SL(2, ℤ)} (hM : M ∈ Subgroup.center (SL(2, ℤ))) :
    M = 1 ∨ M = -1 := by
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hM
  have hr2 : r ^ 2 = 1 := by simpa using hr
  have hfac : (r - 1) * (r + 1) = 0 := by linear_combination hr2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; ext i j; rw [← hscalar, sub_eq_zero.mp h1]; simp
  · right; ext i j; rw [← hscalar, eq_neg_of_add_eq_zero_left h2]; simp [Matrix.neg_apply]

/-- Group homomorphism `PSL(2, ℤ) →* Equiv.Perm PillowSphere` induced by the `SL(2, ℤ)`-action. -/
def psl2PillowHom : PSL(2, ℤ) →* Equiv.Perm PillowSphere :=
  QuotientGroup.lift (Subgroup.center (SL(2, ℤ))) (MulAction.toPermHom SL(2, ℤ) PillowSphere)
    (fun M hM ↦ by ext x; rcases mem_center_sl2_int hM with rfl | rfl <;> simp)

/-- Descended modular action of `PSL(2, ℤ)` on `PillowSphere`. -/
instance instMulActionPSL2PillowSphere : MulAction PSL(2, ℤ) PillowSphere where
  smul g x := psl2PillowHom g x
  one_smul x := by
    change psl2PillowHom 1 x = x
    rw [psl2PillowHom.map_one, Equiv.Perm.coe_one, id_eq]
  mul_smul g₁ g₂ x := by
    change psl2PillowHom (g₁ * g₂) x = psl2PillowHom g₁ (psl2PillowHom g₂ x)
    rw [psl2PillowHom.map_mul, Equiv.Perm.coe_mul, Function.comp_apply]

/-- Compatibility of the `PSL(2, ℤ)` and `SL(2, ℤ)` actions on `PillowSphere`. -/
@[simp] theorem psl2_mk_smul_pillow (M : SL(2, ℤ)) (x : PillowSphere) :
    (QuotientGroup.mk M : PSL(2, ℤ)) • x = M • x := by rfl

/-- Every element of `SL(2, ℤ)` fixes `ptInfty`. -/
@[simp] theorem sl2_smul_ptInfty (M : SL(2, ℤ)) : M • ptInfty = ptInfty := by
  rw [ptInfty_def, ptInftyTorus_def, sl2_smul_toPillow]
  change toPillow (sl2ActTorus M 0) = toPillow 0
  rw [map_zero]

/-- Every element of `SL(2, ℤ)` permutes the three finite 2-torsion points `{ptP, ptN, ptM}`. -/
theorem sl2_smul_mem_twoTorsion (M : SL(2, ℤ)) {x : PillowSphere}
    (hx : x ∈ ({ptP, ptN, ptM} : Set PillowSphere)) :
    M • x ∈ ({ptP, ptN, ptM} : Set PillowSphere) := by
  have htwo_tor : ∀ y : IntegerTorus, y + y = 0 →
      y = ptInftyTorus ∨ y = ptPTorus ∨ y = ptNTorus ∨ y = ptMTorus := by
    intro y hy
    induction y using QuotientAddGroup.induction_on with
    | H z =>
      change toTorus z + toTorus z = 0 at hy
      rw [← map_add, ← map_zero toTorus, toTorus_eq_iff, sub_zero,
        add_self_mem_gaussianLattice_iff] at hy
      rcases hy with h0 | hp | hn | hm
      · left; change toTorus z = ptInftyTorus
        rwa [ptInftyTorus_def, ← map_zero toTorus, toTorus_eq_iff, sub_zero]
      · right; left; change toTorus z = ptPTorus
        rwa [ptPTorus_def, toTorus_eq_iff]
      · right; right; left; change toTorus z = ptNTorus
        rwa [ptNTorus_def, toTorus_eq_iff]
      · right; right; right; change toTorus z = ptMTorus
        rwa [ptMTorus_def, toTorus_eq_iff]
  have hstep : ∀ y : IntegerTorus, y ∈ ({ptPTorus, ptNTorus, ptMTorus} : Set IntegerTorus) →
      M • y ∈ ({ptPTorus, ptNTorus, ptMTorus} : Set IntegerTorus) := by
    intro y hy
    have hy2 : y + y = 0 := by
      rcases hy with rfl | rfl | rfl
      · exact add_eq_zero_iff_eq_neg.mpr neg_ptPTorus.symm
      · exact add_eq_zero_iff_eq_neg.mpr neg_ptNTorus.symm
      · exact add_eq_zero_iff_eq_neg.mpr neg_ptMTorus.symm
    have hMy2 : M • y + M • y = 0 := by
      change sl2ActTorus M y + sl2ActTorus M y = 0; rw [← map_add, hy2, map_zero]
    rcases htwo_tor (M • y) hMy2 with h0 | hp | hn | hm
    · exfalso
      have hy0 : y = ptInftyTorus := by
        calc y = (M⁻¹ * M) • y := by simp
          _ = M⁻¹ • (M • y) := mul_smul _ _ _
          _ = ptInftyTorus := by rw [h0, ptInftyTorus_def]; exact map_zero (sl2ActTorus M⁻¹)
      obtain ⟨h1, h2, h3, _⟩ := ptTorus_pairwise_ne
      rcases hy with rfl | rfl | rfl
      · exact h1 hy0.symm
      · exact h2 hy0.symm
      · exact h3 hy0.symm
    · exact Or.inl hp
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr hm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · rw [ptP_def, sl2_smul_toPillow]
    rcases hstep ptPTorus (by simp) with h | h | h
    · left; exact congr_arg toPillow h
    · right; left; rw [ptN_def]; exact congr_arg toPillow h
    · right; right; rw [ptM_def]; exact congr_arg toPillow h
  · rw [ptN_def, sl2_smul_toPillow]
    rcases hstep ptNTorus (by simp) with h | h | h
    · left; rw [ptP_def]; exact congr_arg toPillow h
    · right; left; exact congr_arg toPillow h
    · right; right; rw [ptM_def]; exact congr_arg toPillow h
  · rw [ptM_def, sl2_smul_toPillow]
    rcases hstep ptMTorus (by simp) with h | h | h
    · left; rw [ptP_def]; exact congr_arg toPillow h
    · right; left; rw [ptN_def]; exact congr_arg toPillow h
    · right; right; exact congr_arg toPillow h

/-- `matA` fixes `ptInfty`. -/
theorem matA_smul_ptInfty : matA • ptInfty = ptInfty := sl2_smul_ptInfty matA

/-- `matA` fixes `ptP`. -/
@[simp] theorem matA_smul_ptP : matA • ptP = ptP := by
  rw [ptP_def, sl2_smul_toPillow, ptPTorus_def, sl2_smul_toTorus]
  congr 2; apply Complex.ext <;> simp

/-- `matA` sends `ptN` to `ptM`. -/
@[simp] theorem matA_smul_ptN : matA • ptN = ptM := by
  rw [ptN_def, ptM_def, sl2_smul_toPillow, ptNTorus_def, ptMTorus_def, sl2_smul_toTorus]
  congr 1; rw [toTorus_eq_iff, mem_gaussianLattice_iff]
  exact ⟨⟨-1, by simp; norm_num⟩, ⟨0, by simp⟩⟩

/-- `matA` sends `ptM` to `ptN`. -/
@[simp] theorem matA_smul_ptM : matA • ptM = ptN := by
  rw [ptN_def, ptM_def, sl2_smul_toPillow, ptNTorus_def, ptMTorus_def, sl2_smul_toTorus]
  congr 1; rw [toTorus_eq_iff, mem_gaussianLattice_iff]
  exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- `matB` fixes `ptInfty`. -/
theorem matB_smul_ptInfty : matB • ptInfty = ptInfty := sl2_smul_ptInfty matB

/-- `matB` sends `ptP` to `ptM`. -/
@[simp] theorem matB_smul_ptP : matB • ptP = ptM := by
  rw [ptP_def, ptM_def, sl2_smul_toPillow, ptPTorus_def, ptMTorus_def, sl2_smul_toTorus]
  congr 1; rw [toTorus_eq_iff, mem_gaussianLattice_iff]
  exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- `matB` fixes `ptN`. -/
@[simp] theorem matB_smul_ptN : matB • ptN = ptN := by
  rw [ptN_def, sl2_smul_toPillow, ptNTorus_def, sl2_smul_toTorus]
  congr 2; apply Complex.ext <;> simp

/-- `matB` sends `ptM` to `ptP`. -/
@[simp] theorem matB_smul_ptM : matB • ptM = ptP := by
  rw [ptP_def, ptM_def, sl2_smul_toPillow, ptPTorus_def, ptMTorus_def, sl2_smul_toTorus]
  congr 1; rw [toTorus_eq_iff, mem_gaussianLattice_iff]
  exact ⟨⟨0, by simp⟩, ⟨1, by simp; norm_num⟩⟩

/-! ### 3. Coordinate and Diagonal Circles and `matA` / `matB` Permutations -/

/-- The coordinate circle `𝐭 = ℝ / ℤ` in `IntegerTorus`. -/
def circleT : Set IntegerTorus := toTorus '' {z : ℂ | z.im = 0}
/-- The coordinate circle `𝐮 = ℝ i / ℤ i` in `IntegerTorus`. -/
def circleU : Set IntegerTorus := toTorus '' {z : ℂ | z.re = 0}
/-- The positive diagonal circle `Δ₊ = ℝ (1 + i) / ℤ (1 + i)` in `IntegerTorus`. -/
def diagPlus : Set IntegerTorus := toTorus '' {z : ℂ | z.re = z.im}
/-- The negative diagonal circle `Δ₋ = ℝ (1 - i) / ℤ (1 - i)` in `IntegerTorus`. -/
def diagMinus : Set IntegerTorus := toTorus '' {z : ℂ | z.re = -z.im}

/-- Definitional unfolding of `circleT`. -/
theorem circleT_def : circleT = toTorus '' {z : ℂ | z.im = 0} := by rfl
/-- Definitional unfolding of `circleU`. -/
theorem circleU_def : circleU = toTorus '' {z : ℂ | z.re = 0} := by rfl
/-- Definitional unfolding of `diagPlus`. -/
theorem diagPlus_def : diagPlus = toTorus '' {z : ℂ | z.re = z.im} := by rfl
/-- Definitional unfolding of `diagMinus`. -/
theorem diagMinus_def : diagMinus = toTorus '' {z : ℂ | z.re = -z.im} := by rfl

/-- `circleT` is the image of the fixed locus of complex conjugation `z ↦ z̄`. -/
theorem circleT_eq_fixed_conj :
    circleT = toTorus '' {z : ℂ | starRingEnd ℂ z = z} := by
  rw [circleT_def]; congr 1; ext z; simp [Complex.conj_eq_iff_im]

/-- `circleU` is the image of the fixed locus of `z ↦ -z̄`. -/
theorem circleU_eq_fixed_neg_conj :
    circleU = toTorus '' {z : ℂ | -starRingEnd ℂ z = z} := by
  rw [circleU_def]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Complex.ext_iff, Complex.neg_re, Complex.conj_re, Complex.neg_im,
    Complex.conj_im, neg_neg, and_true]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `diagPlus` is the image of the fixed locus of `z ↦ i z̄`. -/
theorem diagPlus_eq_fixed_I_mul_conj :
    diagPlus = toTorus '' {z : ℂ | Complex.I * starRingEnd ℂ z = z} := by
  rw [diagPlus_def]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Complex.ext_iff, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.conj_im, one_mul, neg_neg, zero_sub, Complex.mul_im, Complex.conj_re,
    zero_add]
  exact ⟨fun h ↦ ⟨h.symm, h⟩, fun h ↦ h.2⟩

/-- `diagMinus` is the image of the fixed locus of `z ↦ -i z̄`. -/
theorem diagMinus_eq_fixed_neg_I_mul_conj :
    diagMinus = toTorus '' {z : ℂ | -(Complex.I * starRingEnd ℂ z) = z} := by
  rw [diagMinus_def]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Complex.ext_iff, Complex.neg_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.conj_im, one_mul, neg_neg, zero_sub, Complex.neg_im,
    Complex.mul_im, Complex.conj_re, zero_add]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩

/-- Image of `circleT` in `PillowSphere`. -/
def pillowCircleT : Set PillowSphere := toPillow '' circleT
/-- Image of `circleU` in `PillowSphere`. -/
def pillowCircleU : Set PillowSphere := toPillow '' circleU
/-- Image of `diagPlus` in `PillowSphere`. -/
def pillowDiagPlus : Set PillowSphere := toPillow '' diagPlus
/-- Image of `diagMinus` in `PillowSphere`. -/
def pillowDiagMinus : Set PillowSphere := toPillow '' diagMinus

/-- Definitional unfolding of `pillowCircleT`. -/
theorem pillowCircleT_def : pillowCircleT = toPillow '' circleT := by rfl
/-- Definitional unfolding of `pillowCircleU`. -/
theorem pillowCircleU_def : pillowCircleU = toPillow '' circleU := by rfl
/-- Definitional unfolding of `pillowDiagPlus`. -/
theorem pillowDiagPlus_def : pillowDiagPlus = toPillow '' diagPlus := by rfl
/-- Definitional unfolding of `pillowDiagMinus`. -/
theorem pillowDiagMinus_def : pillowDiagMinus = toPillow '' diagMinus := by rfl

private lemma sl2_image_pillow_of_set {M : SL(2, ℤ)} {P Q : ℂ → Prop}
    (h1 : ∀ w, P w → Q (sl2ActComplex M w))
    (h2 : ∀ z, Q z → ∃ w, P w ∧ sl2ActComplex M w = z) :
    (M • ·) '' (toPillow '' (toTorus '' {z | P z})) =
      toPillow '' (toTorus '' {z | Q z}) := by
  rw [Set.image_image]; simp_rw [sl2_smul_toPillow]; rw [← Set.image_image]
  have htor : (M • ·) '' (toTorus '' {z | P z}) = toTorus '' (sl2ActComplex M '' {z | P z}) := by
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨sl2ActComplex M z, ⟨z, hz, rfl⟩, by simpa using h⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨toTorus z, ⟨z, hz, rfl⟩, by simpa using h⟩⟩
  rw [htor]; congr 2; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ h1 w hw, fun hz ↦ have ⟨w, hw, h⟩ := h2 z hz; ⟨w, hw, h⟩⟩

/-- `matA = [[1, -1], [0, 1]]` fixes `pillowCircleT`. -/
theorem matA_image_pillowCircleT : (matA • ·) '' pillowCircleT = pillowCircleT := by
  rw [pillowCircleT_def, circleT_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨z, hz, Complex.ext (by simp [hz]) (by simp)⟩)

/-- `matA = [[1, -1], [0, 1]]` maps `pillowCircleU` onto `pillowDiagMinus`. -/
theorem matA_image_pillowCircleU : (matA • ·) '' pillowCircleU = pillowDiagMinus := by
  rw [pillowCircleU_def, circleU_def, pillowDiagMinus_def, diagMinus_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨Complex.I * (z.im : ℂ), by simp, Complex.ext (by simp [hz]) (by simp)⟩)

/-- `matA = [[1, -1], [0, 1]]` maps `pillowDiagPlus` onto `pillowCircleU`. -/
theorem matA_image_pillowDiagPlus : (matA • ·) '' pillowDiagPlus = pillowCircleU := by
  rw [pillowDiagPlus_def, diagPlus_def, pillowCircleU_def, circleU_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨(z.im : ℂ) * (1 + Complex.I), by simp, Complex.ext (by simp [hz]) (by simp)⟩)

/-- `matB = [[1, 0], [1, 1]]` fixes `pillowCircleU`. -/
theorem matB_image_pillowCircleU : (matB • ·) '' pillowCircleU = pillowCircleU := by
  rw [pillowCircleU_def, circleU_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨z, hz, Complex.ext (by simp) (by simp [hz])⟩)

/-- `matB = [[1, 0], [1, 1]]` maps `pillowCircleT` onto `pillowDiagPlus`. -/
theorem matB_image_pillowCircleT : (matB • ·) '' pillowCircleT = pillowDiagPlus := by
  rw [pillowCircleT_def, circleT_def, pillowDiagPlus_def, diagPlus_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨(z.re : ℂ), by simp, Complex.ext (by simp) (by simp [hz])⟩)

/-- `matB = [[1, 0], [1, 1]]` maps `pillowDiagMinus` onto `pillowCircleT`. -/
theorem matB_image_pillowDiagMinus : (matB • ·) '' pillowDiagMinus = pillowCircleT := by
  rw [pillowDiagMinus_def, diagMinus_def, pillowCircleT_def, circleT_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨(z.re : ℂ) * (1 - Complex.I), by simp, Complex.ext (by simp) (by simp [hz])⟩)

/-- `matS = [[0, -1], [1, 0]]` maps `pillowCircleT` onto `pillowCircleU`. -/
theorem matS_image_pillowCircleT : (matS • ·) '' pillowCircleT = pillowCircleU := by
  rw [pillowCircleT_def, circleT_def, pillowCircleU_def, circleU_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨-Complex.I * z, by simp [hz], Complex.ext (by simp) (by simp)⟩)

/-- `matS = [[0, -1], [1, 0]]` maps `pillowDiagPlus` onto `pillowDiagMinus`. -/
theorem matS_image_pillowDiagPlus : (matS • ·) '' pillowDiagPlus = pillowDiagMinus := by
  rw [pillowDiagPlus_def, diagPlus_def, pillowDiagMinus_def, diagMinus_def]
  exact sl2_image_pillow_of_set (fun _ hw ↦ by simp [hw])
    (fun z hz ↦ ⟨-Complex.I * z, by simp; linarith, Complex.ext (by simp) (by simp)⟩)

/-- Cardinality bound `≤ 10 * k` on the `k`-th `l^∞` shell in `ℤ × ℤ` (`k ≥ 3`). -/
theorem shell_card_le (k : ℕ) (_hk : 3 ≤ k) :
    ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p ↦ max p.1.natAbs p.2.natAbs = k)).card ≤ 10 * k := by
  let I := Finset.Icc (-(k : ℤ)) k; let E : Finset ℤ := {(k : ℤ), -(k : ℤ)}
  change ((I ×ˢ I).filter (fun p ↦ max p.1.natAbs p.2.natAbs = k)).card ≤ 10 * k
  have hsubU : (I ×ˢ I).filter (fun p ↦ max p.1.natAbs p.2.natAbs = k) ⊆ (E ×ˢ I) ∪ (I ×ˢ E) := by
    rintro ⟨m, n⟩ hp
    simp only [I, E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hmax⟩
    by_cases hm : m.natAbs = k
    · exact Or.inl ⟨by rcases Int.natAbs_eq m with h | h <;> [left; right] <;> omega, h2⟩
    · have hn : n.natAbs = k := by omega
      exact Or.inr ⟨h1, by rcases Int.natAbs_eq n with h | h <;> [left; right] <;> omega⟩
  have hI : I.card = 2 * k + 1 := by simp only [I, Int.card_Icc]; omega
  have hE : E.card ≤ 2 := Finset.card_insert_le _ _
  have hc1 : (E ×ˢ I).card ≤ 2 * (2 * k + 1) := by rw [Finset.card_product, hI]; gcongr
  have hc2 : (I ×ˢ E).card ≤ (2 * k + 1) * 2 := by rw [Finset.card_product, hI]; gcongr
  have hun := Finset.card_union_le (E ×ˢ I) (I ×ˢ E)
  have hle := Finset.card_le_card hsubU; omega

/-- Any non-integer real number `x` decomposes as `t + k` with `k : ℤ` and `0 < t < 1`. -/
theorem exists_fract_shift {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    ∃ (k : ℤ) (t : ℝ), 0 < t ∧ t < 1 ∧ x = t + k :=
  ⟨⌊x⌋, x - ⌊x⌋, by linarith [lt_of_le_of_ne (Int.floor_le x) (hx ⌊x⌋).symm],
    by linarith [Int.lt_floor_add_one x], by ring⟩

end

end Papers.arxiv_2506_19371
