module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "A Calogero Model with root
   string representatives of infinite order Coxeter orbits", arXiv:2509.01738,
   https://arxiv.org/abs/2509.01738, DOI: https://doi.org/10.1088/1742-6596/3152/1/012001.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_01738.RootSystem

import PaperLib.Analysis.SpecialFunctions.Polygamma

/-!
# $\mathbf{A}_3^{(1)}$ Weyl-Invariant Trigonometric Calogero Potential and Infinite Limits

Lorentzian kinetic energy and dual coordinate action of the hyperbolic and affine Weyl reflections
on `Fin 6 → ℝ`, affine root-hyperplane avoidance and regular configuration witnesses, bilateral
Mittag-Leffler cosecant-squared and secant-squared series, closed trigonometric
Calogero–Moser–Sutherland potential and Hamiltonian with generator transformation laws and full
affine Weyl invariance, $q_6 \to \pm\infty$ reduction to the rational $A_3$ Calogero potential, and
disproofs with sharp repairs for the three Section 3 errata.

## Main declarations

- `kineticEnergy`, `kineticEnergy_apply`,
  `exists_kineticEnergy_pos`, `exists_kineticEnergy_neg`,
  `exists_kineticEnergy_lt`, `kineticEnergy_weylRefl`,
  `kineticEnergy_apply_of_mem_hyperbolicWeylSubgroup`,
  `kineticEnergy_apply_of_mem_affineWeylSubgroup`: Lorentzian kinetic energy,
  indefiniteness, unboundedness below, and Weyl invariance.
- `weylRefl_zero_coord`, `weylRefl_one_coord`,
  `weylRefl_two_coord`, `weylRefl_three_coord`,
  `weylRefl_four_coord`, `coord_five_apply_of_mem_affineWeylSubgroup`,
  `forall_mem_affineRealRoots_lorentzForm_ne_zero_iff`,
  `lorentzForm_ne_zero_of_mem_affineWeylSubgroup`,
  `regularConfigExample`, `lorentzForm_ne_zero_regularConfigExample`:
  coordinate reflections, regular locus invariance, and intended-domain witness.
- `paperCoordSigma0`, `paperCoordCoxeter`,
  `paperCoordSigma0_eq_sub`, `paperCoordCoxeter_eq`,
  `lorentzForm_rootCombReal_paperCoordSigma0`,
  `kineticEnergy_paperCoordSigma0_ne`,
  `kineticEnergy_paperCoordSigma0_eq_iff`: printed coordinate maps and Erratum 3.
- `summable_one_div_add_intCast_sq`,
  `hasSum_one_div_add_intCast_sq`, `tsum_one_div_add_intCast_sq`,
  `summable_one_div_linear_intCast_sq`,
  `hasSum_one_div_linear_intCast_sq`,
  `tsum_one_div_linear_intCast_sq`,
  `hasSum_one_div_add_half_add_intCast_sq`,
  `tsum_one_div_add_half_add_intCast_sq`: bilateral Mittag-Leffler series.
- `potSin`, `potCos`, `potPair`,
  `calogeroPotentialTrig`, `calogeroHamiltonianTrig`,
  `sin_arg_ne_zero`, `cos_arg_ne_zero`,
  `potPair_pos`, `calogeroPotentialTrig_pos`,
  `potSin_zero_one_weylRefl_four_ne_potCos`,
  `calogeroPotentialTrig_apply_of_mem_affineWeylSubgroup`,
  `calogeroHamiltonianTrig_apply_of_mem_affineWeylSubgroup`: trigonometric potential,
  positivity and denominator guards, Erratum 4 disproof, and affine Weyl invariance.
- `a3CalogeroPotential`, `a3CalogeroPotential_pos`,
  `eventually_forall_mem_affineRealRoots_lorentzForm_update_ne_zero_atTop`,
  `eventually_forall_mem_affineRealRoots_lorentzForm_update_ne_zero_atBot`,
  `tendsto_calogeroPotentialTrig_atTop`,
  `tendsto_calogeroPotentialTrig_atBot`,
  `not_tendsto_calogeroPotentialTrig_two_mul_atTop`,
  `not_tendsto_calogeroPotentialTrig_two_mul_atBot`,
  `tendsto_two_mul_calogeroPotentialTrig_atTop`: $q_6 \to \pm\infty$ limits and
  Erratum 5 disproofs.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 3 (lines 312–382): kinetic energy
  `\label{ekin}` (line 314), coordinate rules `\label{sigcoord}` (lines 318–332), Mittag-Leffler
  identity (line 345), closed trigonometric potential `\label{affinvpot}` (lines 352–359),
  generator action table (lines 362–370), affine Weyl invariance (line 376), and $q_6 \to \pm\infty$
  $A_3$ Calogero limit (lines 377–382).

## Formalization Notes

- **Erratum 3 (`AffineWeyl.tex`, lines 318–332)**: Printed $\sigma_0(q)$
  subtracts $(q_2 + q_3)(1, 1, 1, 1, 0, 0)$ from `weylRefl 1 q`
  (`paperCoordSigma0_eq_sub`), preserving root pairings
  (`lorentzForm_rootCombReal_paperCoordSigma0`) but breaking line 332's kinetic
  invariance (`kineticEnergy_paperCoordSigma0_ne`,
  `kineticEnergy_paperCoordSigma0_eq_iff`), whereas `weylRefl 1` preserves
  `kineticEnergy` (`kineticEnergy_weylRefl`).
- **Erratum 4 (`AffineWeyl.tex`, lines 368–369)**: Printed $\sigma_3$ rows swap $s \leftrightarrow
  c$, whereas $\sigma_3$ (`weylRefl 4`) swaps $q_3 \leftrightarrow q_4$ with no $q_6$ shift
  (`potSin_zero_one_weylRefl_four_ne_potCos`).
- **Erratum 5 (`AffineWeyl.tex`, lines 377–382)**: Line 378 prints prefactor $2 g$ ($x_i$ for
  $q_i$), whereas $\frac{\pi^2}{4 q_6^2} V_{ij}^s \to (q_i - q_j)^{-2}$ and $\frac{\pi^2}{4 q_6^2}
  V_{ij}^c \to 0$, giving $g$ (`tendsto_calogeroPotentialTrig_atTop`,
  `not_tendsto_calogeroPotentialTrig_two_mul_atTop`).
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2509_01738

/-! ### Section 1: Lorentzian Kinetic Energy, Coordinate Weyl Reflections, and Regular Locus -/

/-- The $(4+2)$-dimensional Lorentzian kinetic energy $\frac{1}{2}(p \cdot p)$ on `Fin 6 → ℝ`. -/
noncomputable def kineticEnergy (p : Fin 6 → ℝ) : ℝ := (1 / 2) * lorentzForm p p
/-- Definitional unfolding of `kineticEnergy` via `lorentzForm`. -/
theorem kineticEnergy_def (p : Fin 6 → ℝ) : kineticEnergy p = (1 / 2) * lorentzForm p p := rfl

/-- Explicit coordinate formula for `kineticEnergy`. -/
@[simp, grind =] theorem kineticEnergy_apply (p : Fin 6 → ℝ) :
    kineticEnergy p = (1 / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - 2 * p 4 * p 5) := by
  rw [kineticEnergy_def, lorentzForm_apply]; ring

/-- Positive-energy momentum witness for `kineticEnergy`. -/
theorem exists_kineticEnergy_pos : ∃ p : Fin 6 → ℝ, 0 < kineticEnergy p :=
  ⟨![1, 0, 0, 0, 0, 0], by simp⟩
/-- Negative-energy (ghostly) momentum witness for `kineticEnergy`. -/
theorem exists_kineticEnergy_neg : ∃ p : Fin 6 → ℝ, kineticEnergy p < 0 :=
  ⟨![0, 0, 0, 0, 1, 1], by simp⟩

/-- `kineticEnergy` is unbounded below on `Fin 6 → ℝ`. -/
theorem exists_kineticEnergy_lt (B : ℝ) : ∃ p : Fin 6 → ℝ, kineticEnergy p < B :=
  ⟨![0, 0, 0, 0, |B| + 1, 1], by
    simp only [kineticEnergy_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [neg_abs_le B]⟩

/-- Every Lorentzian Weyl reflection `weylRefl i` preserves `kineticEnergy`. -/
@[simp high] theorem kineticEnergy_weylRefl (i : Fin 5) (p : Fin 6 → ℝ) :
    kineticEnergy (weylRefl i p) = kineticEnergy p := by
  rw [kineticEnergy_def, kineticEnergy_def, lorentzForm_weylRefl]

/-- Every element of `hyperbolicWeylSubgroup` preserves `kineticEnergy`. -/
theorem kineticEnergy_apply_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup) (p : Fin 6 → ℝ) :
    kineticEnergy (w p) = kineticEnergy p := by
  rw [kineticEnergy_def, kineticEnergy_def, lorentzForm_apply_of_mem_hyperbolicWeylSubgroup hw]

/-- Every element of `affineWeylSubgroup` preserves `kineticEnergy`. -/
theorem kineticEnergy_apply_of_mem_affineWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) (p : Fin 6 → ℝ) :
    kineticEnergy (w p) = kineticEnergy p :=
  kineticEnergy_apply_of_mem_hyperbolicWeylSubgroup
    (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw) p

/-- Explicit coordinate tuple of $\sigma_{-1}$ (`weylRefl 0`) on `q : Fin 6 → ℝ`. -/
theorem weylRefl_zero_coord (q : Fin 6 → ℝ) : weylRefl 0 q = ![q 0, q 1, q 2, q 3, q 5, q 4] := by
  ext j; fin_cases j <;> simp [weylRefl_apply]
/-- Explicit coordinate tuple of $\sigma_0$ (`weylRefl 1`) on `q : Fin 6 → ℝ`. -/
theorem weylRefl_one_coord (q : Fin 6 → ℝ) :
    weylRefl 1 q = ![q 3 - q 5, q 1, q 2, q 0 + q 5, q 0 - q 3 + q 4 + q 5, q 5] := by
  ext j; fin_cases j <;> simp [weylRefl_apply] <;> ring
/-- Explicit coordinate tuple of $\sigma_1$ (`weylRefl 2`) on `q : Fin 6 → ℝ`. -/
theorem weylRefl_two_coord (q : Fin 6 → ℝ) : weylRefl 2 q = ![q 1, q 0, q 2, q 3, q 4, q 5] := by
  ext j; fin_cases j <;> simp [weylRefl_apply]
/-- Explicit coordinate tuple of $\sigma_2$ (`weylRefl 3`) on `q : Fin 6 → ℝ`. -/
theorem weylRefl_three_coord (q : Fin 6 → ℝ) : weylRefl 3 q = ![q 0, q 2, q 1, q 3, q 4, q 5] := by
  ext j; fin_cases j <;> simp [weylRefl_apply]
/-- Explicit coordinate tuple of $\sigma_3$ (`weylRefl 4`) on `q : Fin 6 → ℝ`. -/
theorem weylRefl_four_coord (q : Fin 6 → ℝ) : weylRefl 4 q = ![q 0, q 1, q 3, q 2, q 4, q 5] := by
  ext j; fin_cases j <;> simp [weylRefl_apply]

/-- Every element of `affineWeylSubgroup` preserves the sixth coordinate `q 5`. -/
theorem coord_five_apply_of_mem_affineWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) (q : Fin 6 → ℝ) :
    (w q) 5 = q 5 := by
  have h : lorentzForm nullRoot (w q) = lorentzForm nullRoot q := by
    calc lorentzForm nullRoot (w q)
        = lorentzForm (w nullRoot) (w q) := by rw [apply_nullRoot_of_mem_affineWeylSubgroup hw]
      _ = lorentzForm nullRoot q := lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
          (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw) nullRoot q
  rw [lorentzForm_nullRoot_right, lorentzForm_nullRoot_right] at h; linarith

private lemma eq_neg_one_or_zero_or_one_of_sq_le_two {d : ℤ} (h : d ^ 2 ≤ 2) :
    d = -1 ∨ d = 0 ∨ d = 1 := by
  have : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  omega

private lemma int_triples_of_affRootVec_norm_two {r l m n : ℤ}
    (h : diophantineQuad 0 r l m n = 1) (q : Fin 6 → ℝ) :
    ∃ a b : Fin 4, a < b ∧
      (lorentzForm (affRootVec r l m n) q =
          q a.castSucc.castSucc - q b.castSucc.castSucc - (r : ℝ) * q 5 ∨
        lorentzForm (affRootVec r l m n) q =
          -(q a.castSucc.castSucc - q b.castSucc.castSucc - ((-r : ℤ) : ℝ) * q 5)) := by
  set d₀ : ℤ := l - r; set d₁ : ℤ := m - l; set d₂ : ℤ := n - m
  have hsq : d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + (-d₀ - d₁ - d₂) ^ 2 = 2 := by
    rw [diophantineQuad_def] at h; linear_combination 2 * h
  have hb₀ := eq_neg_one_or_zero_or_one_of_sq_le_two (d := d₀)
    (by nlinarith [sq_nonneg d₁, sq_nonneg d₂, sq_nonneg (-d₀ - d₁ - d₂)])
  have hb₁ := eq_neg_one_or_zero_or_one_of_sq_le_two (d := d₁)
    (by nlinarith [sq_nonneg d₀, sq_nonneg d₂, sq_nonneg (-d₀ - d₁ - d₂)])
  have hb₂ := eq_neg_one_or_zero_or_one_of_sq_le_two (d := d₂)
    (by nlinarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg (-d₀ - d₁ - d₂)])
  have hform : lorentzForm (affRootVec r l m n) q =
      (d₀ : ℝ) * q 0 + (d₁ : ℝ) * q 1 + (d₂ : ℝ) * q 2 +
        ((-d₀ - d₁ - d₂ : ℤ) : ℝ) * q 3 - (r : ℝ) * q 5 := by
    have hd₃ : (r : ℝ) - n = ((-d₀ - d₁ - d₂ : ℤ) : ℝ) := by exact_mod_cast (by omega : r - n = _)
    simp only [lorentzForm_apply, affRootVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show (l : ℝ) - r = d₀ by push_cast [d₀]; ring,
      show (m : ℝ) - l = d₁ by push_cast [d₁]; ring,
      show (n : ℝ) - m = d₂ by push_cast [d₂]; ring, hd₃]; ring
  rcases hb₀ with h0 | h0 | h0 <;> rcases hb₁ with h1 | h1 | h1 <;> rcases hb₂ with h2 | h2 | h2
  all_goals rw [h0, h1, h2] at hsq; norm_num at hsq
  · exact ⟨0, 3, by decide, Or.inr (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨0, 2, by decide, Or.inr (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨0, 1, by decide, Or.inr (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨1, 3, by decide, Or.inr (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨1, 2, by decide, Or.inr (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨2, 3, by decide, Or.inr (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨2, 3, by decide, Or.inl (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨1, 2, by decide, Or.inl (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨1, 3, by decide, Or.inl (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨0, 1, by decide, Or.inl (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨0, 2, by decide, Or.inl (by rw [hform, h0, h1, h2]; push_cast; ring)⟩
  · exact ⟨0, 3, by decide, Or.inl (by rw [hform, h0, h1, h2]; push_cast; ring)⟩

/-- Explicit coordinate characterization of affine root-hyperplane avoidance: `q` has nonzero
Lorentzian pairing with every affine real root in `affineRealRoots` if and only if
`q a - q b ≠ k * q 5` for all `a < b` in `Fin 4` and `k : ℤ`. -/
theorem forall_mem_affineRealRoots_lorentzForm_ne_zero_iff (q : Fin 6 → ℝ) :
    (∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) ↔
      ∀ a b : Fin 4, a < b → ∀ k : ℤ,
        q a.castSucc.castSucc - q b.castSucc.castSucc ≠ (k : ℝ) * q 5 := by
  constructor
  · intro hreg a b hab k heq
    have hex : ∃ l m n : ℤ, diophantineQuad 0 k l m n = 1 ∧
        lorentzForm (affRootVec k l m n) q =
          q a.castSucc.castSucc - q b.castSucc.castSucc - (k : ℝ) * q 5 := by
      fin_cases a <;> fin_cases b
      all_goals try exact absurd hab (by decide)
      · exact ⟨k + 1, k, k, by rw [diophantineQuad_def]; ring,
          by simp [lorentzForm_apply, affRootVec_apply]; ring⟩
      · exact ⟨k + 1, k + 1, k, by rw [diophantineQuad_def]; ring,
          by simp [lorentzForm_apply, affRootVec_apply]; ring⟩
      · exact ⟨k + 1, k + 1, k + 1, by rw [diophantineQuad_def]; ring,
          by simp [lorentzForm_apply, affRootVec_apply]; ring⟩
      · exact ⟨k, k + 1, k, by rw [diophantineQuad_def]; ring,
          by simp [lorentzForm_apply, affRootVec_apply]; ring⟩
      · exact ⟨k, k + 1, k + 1, by rw [diophantineQuad_def]; ring,
          by simp [lorentzForm_apply, affRootVec_apply]; ring⟩
      · exact ⟨k, k, k + 1, by rw [diophantineQuad_def]; ring,
          by simp [lorentzForm_apply, affRootVec_apply]; ring⟩
    rcases hex with ⟨l, m, n, hdio, hform⟩
    exact hreg (affRootVec k l m n) ((affRootVec_mem_affineRealRoots_iff k l m n).mpr hdio)
      (by rw [hform, heq, sub_self])
  · intro hne α hα hzero
    rcases (mem_affineRealRoots α).mp hα with ⟨⟨r, l, m, n, rfl⟩, hnorm⟩
    have hdio := (affRootVec_mem_affineRealRoots_iff r l m n).mp ⟨⟨r, l, m, n, rfl⟩, hnorm⟩
    rcases int_triples_of_affRootVec_norm_two hdio q with ⟨a, b, hab, hpos | hneg⟩
    · exact hne a b hab r (sub_eq_zero.mp (hpos.symm.trans hzero))
    · exact hne a b hab (-r) (sub_eq_zero.mp (neg_eq_zero.mp (hneg.symm.trans hzero)))

/-- Affine root-hyperplane avoidance is invariant under `affineWeylSubgroup`. -/
theorem lorentzForm_ne_zero_of_mem_affineWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    {q : Fin 6 → ℝ} (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    ∀ α ∈ affineRealRoots, lorentzForm α (w q) ≠ 0 := by
  intro α hα; have hw_inv : w⁻¹ ∈ affineWeylSubgroup := inv_mem hw
  have heq : lorentzForm α (w q) = lorentzForm (w⁻¹ α) q := by
    simpa [LinearEquiv.coe_inv] using (lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
      (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw_inv) α (w q)).symm
  exact heq ▸ hreg (w⁻¹ α) (mem_affineRealRoots_of_mem_affineWeylSubgroup hw_inv hα)

/-- Concrete non-degenerate regular configuration `![0, 1, 3, 7, 2, 11]` in `Fin 6 → ℝ`. -/
def regularConfigExample : Fin 6 → ℝ := ![0, 1, 3, 7, 2, 11]
/-- Definitional unfolding of `regularConfigExample`. -/
theorem regularConfigExample_def : regularConfigExample = ![0, 1, 3, 7, 2, 11] := rfl
/-- The sixth coordinate `regularConfigExample 5 = 11` is nonzero. -/
theorem regularConfigExample_five_ne_zero : regularConfigExample 5 ≠ 0 := by
  simp [regularConfigExample_def]

/-- The first four coordinates `(0, 1, 3, 7)` of `regularConfigExample` are pairwise distinct. -/
theorem regularConfigExample_pairwise_ne :
    Pairwise fun a b : Fin 4 ↦
      regularConfigExample a.castSucc.castSucc ≠ regularConfigExample b.castSucc.castSucc := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [regularConfigExample_def]

/-- `regularConfigExample` avoids every affine real root hyperplane. -/
theorem lorentzForm_ne_zero_regularConfigExample :
    ∀ α ∈ affineRealRoots, lorentzForm α regularConfigExample ≠ 0 := by
  rw [forall_mem_affineRealRoots_lorentzForm_ne_zero_iff]
  intro a b hab k heq; fin_cases a <;> fin_cases b
  all_goals try exact absurd hab (by decide)
  all_goals simp [regularConfigExample_def] at heq; norm_num at heq; norm_cast at heq; omega

/-! ### Section 2: Erratum 3 — Printed Coordinate Map $\sigma_0(q)$ and Kinetic Non-Invariance -/

/-- The coordinate map printed for $\sigma_0(q)$ on `Fin 6 → ℝ`. -/
def paperCoordSigma0 (q : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-q 1 - q 2 + q 3 - q 5, -q 2, -q 1, q 0 - q 1 - q 2 + q 5, q 0 - q 3 + q 4 + q 5, q 5]
/-- Definitional unfolding of `paperCoordSigma0`. -/
theorem paperCoordSigma0_def (q : Fin 6 → ℝ) : paperCoordSigma0 q =
    ![-q 1 - q 2 + q 3 - q 5, -q 2, -q 1, q 0 - q 1 - q 2 + q 5, q 0 - q 3 + q 4 + q 5, q 5] :=
  rfl

/-- The coordinate map printed for the affine Coxeter element $\sigma(q)$ on `Fin 6 → ℝ`. -/
def paperCoordCoxeter (q : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-q 1, -q 1 - q 2 + q 3 - q 5, q 0 - q 1 - q 2 + q 5, -q 2, q 0 - q 3 + q 4 + q 5, q 5]
/-- Definitional unfolding of `paperCoordCoxeter`. -/
theorem paperCoordCoxeter_def (q : Fin 6 → ℝ) : paperCoordCoxeter q =
    ![-q 1, -q 1 - q 2 + q 3 - q 5, q 0 - q 1 - q 2 + q 5, -q 2, q 0 - q 3 + q 4 + q 5, q 5] :=
  rfl

/-- `paperCoordSigma0 q` equals `weylRefl 1 q` minus `(q 1 + q 2) • ![1, 1, 1, 1, 0, 0]`. -/
theorem paperCoordSigma0_eq_sub (q : Fin 6 → ℝ) :
    paperCoordSigma0 q = weylRefl 1 q - (q 1 + q 2) • ![1, 1, 1, 1, 0, 0] := by
  ext j; fin_cases j <;> simp [paperCoordSigma0_def, weylRefl_one_coord] <;> ring

/-- `paperCoordCoxeter` arises by composing `weylRefl 3`, `paperCoordSigma0`, `weylRefl 2`, and
`weylRefl 4`. -/
theorem paperCoordCoxeter_eq (q : Fin 6 → ℝ) :
    paperCoordCoxeter q = weylRefl 4 (weylRefl 2 (paperCoordSigma0 (weylRefl 3 q))) := by
  ext j; fin_cases j <;>
    simp [paperCoordCoxeter_def, paperCoordSigma0_def, weylRefl_two_coord, weylRefl_three_coord,
      weylRefl_four_coord] <;> ring

/-- `paperCoordCoxeter q` differs from `weylRefl 4 (weylRefl 2 (weylRefl 1 (weylRefl 3 q)))` by
`(q 1 + q 2) • ![1, 1, 1, 1, 0, 0]`. -/
theorem paperCoordCoxeter_eq_sub (q : Fin 6 → ℝ) :
    paperCoordCoxeter q =
      weylRefl 4 (weylRefl 2 (weylRefl 1 (weylRefl 3 q))) - (q 1 + q 2) • ![1, 1, 1, 1, 0, 0] := by
  ext j; fin_cases j <;>
    simp [paperCoordCoxeter_def, weylRefl_one_coord, weylRefl_two_coord, weylRefl_three_coord,
      weylRefl_four_coord] <;> ring

/-- Despite breaking Lorentzian orthogonality on `Fin 6 → ℝ`, `paperCoordSigma0` reproduces the
dual action of `weylRefl 1` on every vector in `rootCombReal c`. -/
theorem lorentzForm_rootCombReal_paperCoordSigma0 (c : Fin 5 → ℝ) (q : Fin 6 → ℝ) :
    lorentzForm (rootCombReal c) (paperCoordSigma0 q) =
      lorentzForm (weylRefl 1 (rootCombReal c)) q := by
  have horth (i : Fin 5) : lorentzForm (simpleRoot i) ![1, 1, 1, 1, 0, 0] = 0 := by
    fin_cases i <;> simp
  rw [paperCoordSigma0_eq_sub, map_sub, map_smul, ← lorentzForm_weylRefl_left]
  simp [rootCombReal_apply, horth]

/-- Disproof of kinetic-energy invariance for `paperCoordSigma0` at `![0, 1, 1, -2, 0, 0]`. -/
theorem kineticEnergy_paperCoordSigma0_ne :
    kineticEnergy (paperCoordSigma0 ![0, 1, 1, -2, 0, 0]) ≠
      kineticEnergy ![0, 1, 1, -2, 0, 0] := by simp [paperCoordSigma0_def]; norm_num

/-- `paperCoordSigma0` preserves `kineticEnergy` iff `p 1 + p 2 = 0` or `p 1 + p 2 = p 0 + p 3`. -/
theorem kineticEnergy_paperCoordSigma0_eq_iff (p : Fin 6 → ℝ) :
    kineticEnergy (paperCoordSigma0 p) = kineticEnergy p ↔
      p 1 + p 2 = 0 ∨ p 1 + p 2 = p 0 + p 3 := by
  have hdiff : kineticEnergy (paperCoordSigma0 p) - kineticEnergy p =
      (p 1 + p 2) * (p 1 + p 2 - (p 0 + p 3)) := by
    simp only [kineticEnergy_apply, paperCoordSigma0_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, sub_eq_zero]

/-! ### Section 3: Bilateral Mittag-Leffler Cosecant-Squared and Secant-Squared Series -/

private lemma summable_nat_one_div_add_sq (x : ℝ) :
    Summable fun k : ℕ ↦ 1 / (x + (k : ℝ)) ^ 2 := by
  refine (Real.summable_abs_polygamma_series (le_refl 1) x).congr fun k ↦ ?_
  calc |(-1 : ℝ) ^ (1 + 1) * (Nat.factorial 1 : ℝ) / (x + (k : ℝ)) ^ (1 + 1)|
      = |1 / (x + (k : ℝ)) ^ 2| := by norm_num
    _ = 1 / (x + (k : ℝ)) ^ 2 := abs_of_nonneg (by positivity)

private lemma hasSum_nat_one_div_add_sq {x : ℝ} (hx : ∀ k : ℕ, x + (k : ℝ) ≠ 0) :
    HasSum (fun k : ℕ ↦ 1 / (x + (k : ℝ)) ^ 2) (Real.polygamma 1 x) :=
  (Real.hasSum_polygamma (le_refl 1) hx).congr_fun fun k ↦ by norm_num

/-- For every `x : ℝ`, the bilateral series `∑_{n ∈ ℤ} 1 / (x + n)^2` is summable. -/
theorem summable_one_div_add_intCast_sq (x : ℝ) : Summable fun n : ℤ ↦ 1 / (x + (n : ℝ)) ^ 2 :=
  Summable.of_nat_of_neg_add_one (summable_nat_one_div_add_sq x)
    ((summable_nat_one_div_add_sq (1 - x)).congr fun k ↦ by push_cast; congr 1; ring)
/-- **Bilateral Mittag-Leffler cosecant-squared series**: for `∀ n : ℤ, x + n ≠ 0`,
`∑_{n ∈ ℤ} 1 / (x + n)^2 = π^2 / sin(π x)^2`. -/
theorem hasSum_one_div_add_intCast_sq {x : ℝ} (hx : ∀ n : ℤ, x + (n : ℝ) ≠ 0) :
    HasSum (fun n : ℤ ↦ 1 / (x + (n : ℝ)) ^ 2) (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2) := by
  have hx_nat (k : ℕ) : x + (k : ℝ) ≠ 0 := by simpa using hx k
  have hx_neg (k : ℕ) : 1 - x + (k : ℝ) ≠ 0 := fun h ↦ hx (-(k + 1 : ℤ)) (by push_cast; linarith)
  have hx_int (k : ℤ) : x ≠ (k : ℝ) := fun h ↦ hx (-k) (by push_cast; linarith)
  have h1 := hasSum_nat_one_div_add_sq hx_nat
  have h2 : HasSum (fun k : ℕ ↦ 1 / (x + ((-(k + 1 : ℤ) : ℤ) : ℝ)) ^ 2)
      (Real.polygamma 1 (1 - x)) :=
    (hasSum_nat_one_div_add_sq hx_neg).congr_fun fun k ↦ by push_cast; congr 1; ring
  have hsum := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ 1 / (x + (n : ℝ)) ^ 2)
    (by simpa using h1) (by simpa using h2)
  rwa [add_comm, Real.polygamma_one_one_sub_add hx_int, div_pow] at hsum
/-- `tsum` form of `hasSum_one_div_add_intCast_sq`. -/
theorem tsum_one_div_add_intCast_sq {x : ℝ} (hx : ∀ n : ℤ, x + (n : ℝ) ≠ 0) :
    ∑' n : ℤ, 1 / (x + (n : ℝ)) ^ 2 = Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 :=
  (hasSum_one_div_add_intCast_sq hx).tsum_eq

/-- For every `a : ℝ` and nonzero `b : ℝ`, `fun n : ℤ ↦ 1 / (a + b * n)^2` is summable. -/
theorem summable_one_div_linear_intCast_sq (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Summable fun n : ℤ ↦ 1 / (a + b * (n : ℝ)) ^ 2 :=
  ((summable_one_div_add_intCast_sq (a / b)).mul_left (1 / b ^ 2)).congr fun n ↦ by
    rw [show a + b * (n : ℝ) = b * (a / b + (n : ℝ)) by field_simp, mul_pow, one_div_mul_one_div]
/-- Linearly scaled bilateral cosecant-squared summation formula (`b ≠ 0`, `∀ n, a + b * n ≠ 0`). -/
theorem hasSum_one_div_linear_intCast_sq {a b : ℝ} (hb : b ≠ 0)
    (hab : ∀ n : ℤ, a + b * (n : ℝ) ≠ 0) :
    HasSum (fun n : ℤ ↦ 1 / (a + b * (n : ℝ)) ^ 2)
      (Real.pi ^ 2 / (Real.sin (Real.pi * a / b) ^ 2 * b ^ 2)) := by
  have hx (n : ℤ) : a / b + (n : ℝ) ≠ 0 := fun h ↦
    hab n (by have := congrArg (b * ·) h; field_simp at this; linarith)
  have hs := (hasSum_one_div_add_intCast_sq hx).mul_right (1 / b ^ 2)
  rw [show Real.pi ^ 2 / Real.sin (Real.pi * (a / b)) ^ 2 * (1 / b ^ 2) =
    Real.pi ^ 2 / (Real.sin (Real.pi * a / b) ^ 2 * b ^ 2) by
    rw [← mul_div_assoc Real.pi a b, div_mul_div_comm, mul_one]] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [show a + b * (n : ℝ) = b * (a / b + (n : ℝ)) by field_simp, mul_pow, mul_comm (b ^ 2),
    ← one_div_mul_one_div]
/-- `tsum` form of `hasSum_one_div_linear_intCast_sq`. -/
theorem tsum_one_div_linear_intCast_sq {a b : ℝ} (hb : b ≠ 0)
    (hab : ∀ n : ℤ, a + b * (n : ℝ) ≠ 0) : ∑' n : ℤ, 1 / (a + b * (n : ℝ)) ^ 2 =
      Real.pi ^ 2 / (Real.sin (Real.pi * a / b) ^ 2 * b ^ 2) :=
  (hasSum_one_div_linear_intCast_sq hb hab).tsum_eq

/-- Half-integer shifted bilateral secant-squared series (`∀ n : ℤ, x + 1 / 2 + n ≠ 0`). -/
theorem hasSum_one_div_add_half_add_intCast_sq {x : ℝ}
    (hx : ∀ n : ℤ, x + 1 / 2 + (n : ℝ) ≠ 0) : HasSum (fun n : ℤ ↦ 1 / (x + 1 / 2 + (n : ℝ)) ^ 2)
      (Real.pi ^ 2 / Real.cos (Real.pi * x) ^ 2) := by
  have hs := hasSum_one_div_add_intCast_sq hx
  rwa [show Real.pi * (x + 1 / 2) = Real.pi * x + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two] at hs
/-- `tsum` form of `hasSum_one_div_add_half_add_intCast_sq`. -/
theorem tsum_one_div_add_half_add_intCast_sq {x : ℝ}
    (hx : ∀ n : ℤ, x + 1 / 2 + (n : ℝ) ≠ 0) :
    ∑' n : ℤ, 1 / (x + 1 / 2 + (n : ℝ)) ^ 2 = Real.pi ^ 2 / Real.cos (Real.pi * x) ^ 2 :=
  (hasSum_one_div_add_half_add_intCast_sq hx).tsum_eq

/-! ### Section 4: Closed Trigonometric Calogero Potential, Erratum 4, and Weyl Invariance -/

/-- Pairwise cosecant-squared interaction `1 / sin(π / (2 * q 5) * (q a - q b))^2`. -/
noncomputable def potSin (a b : Fin 4) (q : Fin 6 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ^ 2
/-- Definitional unfolding of `potSin`. -/
theorem potSin_def (a b : Fin 4) (q : Fin 6 → ℝ) : potSin a b q =
    1 / Real.sin (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ^ 2 := rfl

/-- Pairwise secant-squared interaction `1 / cos(π / (2 * q 5) * (q a - q b))^2`. -/
noncomputable def potCos (a b : Fin 4) (q : Fin 6 → ℝ) : ℝ :=
  1 / Real.cos (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ^ 2
/-- Definitional unfolding of `potCos`. -/
theorem potCos_def (a b : Fin 4) (q : Fin 6 → ℝ) : potCos a b q =
    1 / Real.cos (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ^ 2 := rfl

/-- Combined pairwise trigonometric interaction `potSin a b q + potCos a b q`. -/
noncomputable def potPair (a b : Fin 4) (q : Fin 6 → ℝ) : ℝ := potSin a b q + potCos a b q
/-- Definitional unfolding of `potPair`. -/
theorem potPair_def (a b : Fin 4) (q : Fin 6 → ℝ) :
    potPair a b q = potSin a b q + potCos a b q := rfl

/-- Closed $\mathbf{A}_3^{(1)}$-invariant trigonometric Calogero–Moser–Sutherland potential. -/
noncomputable def calogeroPotentialTrig (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  Real.pi ^ 2 * g / (4 * q 5 ^ 2) *
    (potPair 0 1 q + potPair 0 2 q + potPair 0 3 q +
      potPair 1 2 q + potPair 1 3 q + potPair 2 3 q)
/-- Definitional unfolding of `calogeroPotentialTrig`. -/
theorem calogeroPotentialTrig_def (g : ℝ) (q : Fin 6 → ℝ) : calogeroPotentialTrig g q =
    Real.pi ^ 2 * g / (4 * q 5 ^ 2) *
      (potPair 0 1 q + potPair 0 2 q + potPair 0 3 q +
        potPair 1 2 q + potPair 1 3 q + potPair 2 3 q) := rfl

/-- Full $\mathbf{A}_3^{(1)}$-invariant trigonometric Calogero Hamiltonian on `Fin 6 → ℝ`. -/
noncomputable def calogeroHamiltonianTrig (g : ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  kineticEnergy p + calogeroPotentialTrig g q
/-- Definitional unfolding of `calogeroHamiltonianTrig`. -/
theorem calogeroHamiltonianTrig_def (g : ℝ) (p q : Fin 6 → ℝ) :
    calogeroHamiltonianTrig g p q = kineticEnergy p + calogeroPotentialTrig g q := rfl

/-- Symmetry of `potSin` under swapping `a` and `b`. -/
theorem potSin_swap (a b : Fin 4) (q : Fin 6 → ℝ) : potSin a b q = potSin b a q := by
  rw [potSin_def, potSin_def,
    show Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc) =
      -(Real.pi / (2 * q 5) * (q b.castSucc.castSucc - q a.castSucc.castSucc)) by ring,
    Real.sin_neg, neg_sq]
/-- Symmetry of `potCos` under swapping `a` and `b`. -/
theorem potCos_swap (a b : Fin 4) (q : Fin 6 → ℝ) : potCos a b q = potCos b a q := by
  rw [potCos_def, potCos_def,
    show Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc) =
      -(Real.pi / (2 * q 5) * (q b.castSucc.castSucc - q a.castSucc.castSucc)) by ring,
    Real.cos_neg]
/-- Symmetry of `potPair` under swapping `a` and `b`. -/
theorem potPair_swap (a b : Fin 4) (q : Fin 6 → ℝ) : potPair a b q = potPair b a q := by
  rw [potPair_def, potPair_def, potSin_swap, potCos_swap]

private lemma diff_ne_int_mul_five {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ}
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) (m : ℤ) :
    q a.castSucc.castSucc - q b.castSucc.castSucc ≠ (m : ℝ) * q 5 := by
  have hiff := (forall_mem_affineRealRoots_lorentzForm_ne_zero_iff q).mp hreg
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hiff a b hlt m
  · exact fun heq ↦ hiff b a hgt (-m) (by push_cast; linarith)

/-- Off the affine root hyperplanes with `q 5 ≠ 0`, the sine denominator in `potSin a b q` (`a ≠ b`)
never vanishes. -/
theorem sin_arg_ne_zero {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    Real.sin (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ≠ 0 := by
  intro hsin; rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩; have hpi := Real.pi_ne_zero
  refine diff_ne_int_mul_five hab hreg (2 * k) ?_
  have := congrArg (fun t ↦ t * (2 * q 5) / Real.pi) hk; push_cast; field_simp at this; linarith

/-- Off the affine root hyperplanes with `q 5 ≠ 0`, the cosine denominator in `potCos a b q`
(`a ≠ b`) never vanishes. -/
theorem cos_arg_ne_zero {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    Real.cos (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ≠ 0 := by
  intro hcos; rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩; have hpi := Real.pi_ne_zero
  refine diff_ne_int_mul_five hab hreg (2 * k + 1) ?_
  have := congrArg (fun t ↦ t * (2 * q 5) / Real.pi) hk; push_cast; field_simp at this; linarith

/-- Strict positivity of `potSin a b q` for `a ≠ b`, `q 5 ≠ 0`, and regular `q`. -/
theorem potSin_pos {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) : 0 < potSin a b q :=
  potSin_def a b q ▸ div_pos one_pos (sq_pos_of_ne_zero (sin_arg_ne_zero hab hq6 hreg))
/-- Strict positivity of `potCos a b q` for `a ≠ b`, `q 5 ≠ 0`, and regular `q`. -/
theorem potCos_pos {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) : 0 < potCos a b q :=
  potCos_def a b q ▸ div_pos one_pos (sq_pos_of_ne_zero (cos_arg_ne_zero hab hq6 hreg))
/-- Strict positivity of `potPair a b q` for `a ≠ b`, `q 5 ≠ 0`, and regular `q`. -/
theorem potPair_pos {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) : 0 < potPair a b q :=
  potPair_def a b q ▸ add_pos (potSin_pos hab hq6 hreg) (potCos_pos hab hq6 hreg)
/-- Strict positivity of `calogeroPotentialTrig g q` for `0 < g`, `q 5 ≠ 0`, and regular `q`. -/
theorem calogeroPotentialTrig_pos {g : ℝ} (hg : 0 < g) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) : 0 < calogeroPotentialTrig g q := by
  rw [calogeroPotentialTrig_def]; have hpi := Real.pi_pos
  have hs : 0 < potPair 0 1 q + potPair 0 2 q + potPair 0 3 q +
      potPair 1 2 q + potPair 1 3 q + potPair 2 3 q := by
    linarith [potPair_pos (by decide : (0 : Fin 4) ≠ 1) hq6 hreg,
      potPair_pos (by decide : (0 : Fin 4) ≠ 2) hq6 hreg,
      potPair_pos (by decide : (0 : Fin 4) ≠ 3) hq6 hreg,
      potPair_pos (by decide : (1 : Fin 4) ≠ 2) hq6 hreg,
      potPair_pos (by decide : (1 : Fin 4) ≠ 3) hq6 hreg,
      potPair_pos (by decide : (2 : Fin 4) ≠ 3) hq6 hreg]
  positivity

private lemma potSin_congr_diff {a b c d : Fin 4} {q' q : Fin 6 → ℝ} (h5 : q' 5 = q 5)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        q c.castSucc.castSucc - q d.castSucc.castSucc ∨
      q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        -(q c.castSucc.castSucc - q d.castSucc.castSucc)) : potSin a b q' = potSin c d q := by
  rw [potSin_def, potSin_def, h5]; rcases hd with h | h <;> rw [h]
  rw [mul_neg, Real.sin_neg, neg_sq]

private lemma potCos_congr_diff {a b c d : Fin 4} {q' q : Fin 6 → ℝ} (h5 : q' 5 = q 5)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        q c.castSucc.castSucc - q d.castSucc.castSucc ∨
      q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        -(q c.castSucc.castSucc - q d.castSucc.castSucc)) : potCos a b q' = potCos c d q := by
  rw [potCos_def, potCos_def, h5]; rcases hd with h | h <;> rw [h]; rw [mul_neg, Real.cos_neg]

private lemma potSin_refl1_sub {a b c d : Fin 4} {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hd : (weylRefl 1 q) a.castSucc.castSucc - (weylRefl 1 q) b.castSucc.castSucc =
      -(q c.castSucc.castSucc - q d.castSucc.castSucc) - q 5) :
    potSin a b (weylRefl 1 q) = potCos c d q := by
  have h5 : (weylRefl 1 q) 5 = q 5 := by simp [weylRefl_one_coord]
  rw [potSin_def, potCos_def, h5, hd]
  have harg : Real.pi / (2 * q 5) * (-(q c.castSucc.castSucc - q d.castSucc.castSucc) - q 5) =
      -(Real.pi / (2 * q 5) * (q c.castSucc.castSucc - q d.castSucc.castSucc) +
        Real.pi / 2) := by field_simp; ring
  rw [harg, Real.sin_neg, Real.sin_add_pi_div_two, neg_sq]

private lemma potCos_refl1_sub {a b c d : Fin 4} {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hd : (weylRefl 1 q) a.castSucc.castSucc - (weylRefl 1 q) b.castSucc.castSucc =
      -(q c.castSucc.castSucc - q d.castSucc.castSucc) - q 5) :
    potCos a b (weylRefl 1 q) = potSin c d q := by
  have h5 : (weylRefl 1 q) 5 = q 5 := by simp [weylRefl_one_coord]
  rw [potCos_def, potSin_def, h5, hd]
  have harg : Real.pi / (2 * q 5) * (-(q c.castSucc.castSucc - q d.castSucc.castSucc) - q 5) =
      -(Real.pi / (2 * q 5) * (q c.castSucc.castSucc - q d.castSucc.castSucc) +
        Real.pi / 2) := by field_simp; ring
  rw [harg, Real.cos_neg, Real.cos_add_pi_div_two, neg_sq]

/-- Action of $\sigma_0$ (`weylRefl 1`) on `potSin 0 1` (`q 5 ≠ 0`): yields `potCos 1 3`. -/
theorem potSin_zero_one_weylRefl_one {q} (h : q 5 ≠ 0) : potSin 0 1 (weylRefl 1 q) = potCos 1 3 q :=
  potSin_refl1_sub h (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potCos 0 1` (`q 5 ≠ 0`): yields `potSin 1 3`. -/
theorem potCos_zero_one_weylRefl_one {q} (h : q 5 ≠ 0) : potCos 0 1 (weylRefl 1 q) = potSin 1 3 q :=
  potCos_refl1_sub h (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potSin 0 2` (`q 5 ≠ 0`): yields `potCos 2 3`. -/
theorem potSin_zero_two_weylRefl_one {q} (h : q 5 ≠ 0) : potSin 0 2 (weylRefl 1 q) = potCos 2 3 q :=
  potSin_refl1_sub h (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potCos 0 2` (`q 5 ≠ 0`): yields `potSin 2 3`. -/
theorem potCos_zero_two_weylRefl_one {q} (h : q 5 ≠ 0) : potCos 0 2 (weylRefl 1 q) = potSin 2 3 q :=
  potCos_refl1_sub h (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potSin 0 3` (`q 5 ≠ 0`): fixes `potSin 0 3`. -/
theorem potSin_zero_three_weylRefl_one {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin 0 3 (weylRefl 1 q) = potSin 0 3 q := by
  rw [potSin_def, potSin_def]
  change 1 / Real.sin (Real.pi / (2 * (weylRefl 1 q) 5) *
      ((weylRefl 1 q) 0 - (weylRefl 1 q) 3)) ^ 2 =
    1 / Real.sin (Real.pi / (2 * q 5) * (q 0 - q 3)) ^ 2
  have harg : Real.pi / (2 * (weylRefl 1 q) 5) * ((weylRefl 1 q) 0 - (weylRefl 1 q) 3) =
      -(Real.pi / (2 * q 5) * (q 0 - q 3) + Real.pi) := by
    simp only [weylRefl_one_coord, Matrix.cons_val_zero, Matrix.cons_val]; field_simp; ring
  rw [harg, Real.sin_neg, Real.sin_add_pi, neg_neg]
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potCos 0 3` (`q 5 ≠ 0`): fixes `potCos 0 3`. -/
theorem potCos_zero_three_weylRefl_one {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos 0 3 (weylRefl 1 q) = potCos 0 3 q := by
  rw [potCos_def, potCos_def]
  change 1 / Real.cos (Real.pi / (2 * (weylRefl 1 q) 5) *
      ((weylRefl 1 q) 0 - (weylRefl 1 q) 3)) ^ 2 =
    1 / Real.cos (Real.pi / (2 * q 5) * (q 0 - q 3)) ^ 2
  have harg : Real.pi / (2 * (weylRefl 1 q) 5) * ((weylRefl 1 q) 0 - (weylRefl 1 q) 3) =
      -(Real.pi / (2 * q 5) * (q 0 - q 3) + Real.pi) := by
    simp only [weylRefl_one_coord, Matrix.cons_val_zero, Matrix.cons_val]; field_simp; ring
  rw [harg, Real.cos_neg, Real.cos_add_pi, neg_sq]
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potSin 1 2`: fixes `potSin 1 2`. -/
theorem potSin_one_two_weylRefl_one (q) : potSin 1 2 (weylRefl 1 q) = potSin 1 2 q :=
  potSin_congr_diff (by simp [weylRefl_one_coord]) (Or.inl (by simp [weylRefl_one_coord]))
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potCos 1 2`: fixes `potCos 1 2`. -/
theorem potCos_one_two_weylRefl_one (q) : potCos 1 2 (weylRefl 1 q) = potCos 1 2 q :=
  potCos_congr_diff (by simp [weylRefl_one_coord]) (Or.inl (by simp [weylRefl_one_coord]))
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potSin 1 3` (`q 5 ≠ 0`): yields `potCos 0 1`. -/
theorem potSin_one_three_weylRefl_one {q} (hq6 : q 5 ≠ 0) :
    potSin 1 3 (weylRefl 1 q) = potCos 0 1 q :=
  potSin_refl1_sub hq6 (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potCos 1 3` (`q 5 ≠ 0`): yields `potSin 0 1`. -/
theorem potCos_one_three_weylRefl_one {q} (hq6 : q 5 ≠ 0) :
    potCos 1 3 (weylRefl 1 q) = potSin 0 1 q :=
  potCos_refl1_sub hq6 (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potSin 2 3` (`q 5 ≠ 0`): yields `potCos 0 2`. -/
theorem potSin_two_three_weylRefl_one {q} (hq6 : q 5 ≠ 0) :
    potSin 2 3 (weylRefl 1 q) = potCos 0 2 q :=
  potSin_refl1_sub hq6 (by simp [weylRefl_one_coord]; ring)
/-- Action of $\sigma_0$ (`weylRefl 1`) on `potCos 2 3` (`q 5 ≠ 0`): yields `potSin 0 2`. -/
theorem potCos_two_three_weylRefl_one {q} (hq6 : q 5 ≠ 0) :
    potCos 2 3 (weylRefl 1 q) = potSin 0 2 q :=
  potCos_refl1_sub hq6 (by simp [weylRefl_one_coord]; ring)

/-- Action of $\sigma_1$ (`weylRefl 2`) on `potSin 0 1`: fixes `potSin 0 1`. -/
theorem potSin_zero_one_weylRefl_two (q) : potSin 0 1 (weylRefl 2 q) = potSin 0 1 q :=
  potSin_congr_diff (by simp [weylRefl_two_coord]) (Or.inr (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potCos 0 1`: fixes `potCos 0 1`. -/
theorem potCos_zero_one_weylRefl_two (q) : potCos 0 1 (weylRefl 2 q) = potCos 0 1 q :=
  potCos_congr_diff (by simp [weylRefl_two_coord]) (Or.inr (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potSin 0 2`: yields `potSin 1 2`. -/
theorem potSin_zero_two_weylRefl_two (q) : potSin 0 2 (weylRefl 2 q) = potSin 1 2 q :=
  potSin_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potCos 0 2`: yields `potCos 1 2`. -/
theorem potCos_zero_two_weylRefl_two (q) : potCos 0 2 (weylRefl 2 q) = potCos 1 2 q :=
  potCos_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potSin 0 3`: yields `potSin 1 3`. -/
theorem potSin_zero_three_weylRefl_two (q) : potSin 0 3 (weylRefl 2 q) = potSin 1 3 q :=
  potSin_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potCos 0 3`: yields `potCos 1 3`. -/
theorem potCos_zero_three_weylRefl_two (q) : potCos 0 3 (weylRefl 2 q) = potCos 1 3 q :=
  potCos_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potSin 1 2`: yields `potSin 0 2`. -/
theorem potSin_one_two_weylRefl_two (q) : potSin 1 2 (weylRefl 2 q) = potSin 0 2 q :=
  potSin_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potCos 1 2`: yields `potCos 0 2`. -/
theorem potCos_one_two_weylRefl_two (q) : potCos 1 2 (weylRefl 2 q) = potCos 0 2 q :=
  potCos_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potSin 1 3`: yields `potSin 0 3`. -/
theorem potSin_one_three_weylRefl_two (q) : potSin 1 3 (weylRefl 2 q) = potSin 0 3 q :=
  potSin_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potCos 1 3`: yields `potCos 0 3`. -/
theorem potCos_one_three_weylRefl_two (q) : potCos 1 3 (weylRefl 2 q) = potCos 0 3 q :=
  potCos_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potSin 2 3`: fixes `potSin 2 3`. -/
theorem potSin_two_three_weylRefl_two (q) : potSin 2 3 (weylRefl 2 q) = potSin 2 3 q :=
  potSin_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))
/-- Action of $\sigma_1$ (`weylRefl 2`) on `potCos 2 3`: fixes `potCos 2 3`. -/
theorem potCos_two_three_weylRefl_two (q) : potCos 2 3 (weylRefl 2 q) = potCos 2 3 q :=
  potCos_congr_diff (by simp [weylRefl_two_coord]) (Or.inl (by simp [weylRefl_two_coord]))

/-- Action of $\sigma_2$ (`weylRefl 3`) on `potSin 0 1`: yields `potSin 0 2`. -/
theorem potSin_zero_one_weylRefl_three (q) : potSin 0 1 (weylRefl 3 q) = potSin 0 2 q :=
  potSin_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potCos 0 1`: yields `potCos 0 2`. -/
theorem potCos_zero_one_weylRefl_three (q) : potCos 0 1 (weylRefl 3 q) = potCos 0 2 q :=
  potCos_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potSin 0 2`: yields `potSin 0 1`. -/
theorem potSin_zero_two_weylRefl_three (q) : potSin 0 2 (weylRefl 3 q) = potSin 0 1 q :=
  potSin_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potCos 0 2`: yields `potCos 0 1`. -/
theorem potCos_zero_two_weylRefl_three (q) : potCos 0 2 (weylRefl 3 q) = potCos 0 1 q :=
  potCos_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potSin 0 3`: fixes `potSin 0 3`. -/
theorem potSin_zero_three_weylRefl_three (q) : potSin 0 3 (weylRefl 3 q) = potSin 0 3 q :=
  potSin_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potCos 0 3`: fixes `potCos 0 3`. -/
theorem potCos_zero_three_weylRefl_three (q) : potCos 0 3 (weylRefl 3 q) = potCos 0 3 q :=
  potCos_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potSin 1 2`: fixes `potSin 1 2`. -/
theorem potSin_one_two_weylRefl_three (q) : potSin 1 2 (weylRefl 3 q) = potSin 1 2 q :=
  potSin_congr_diff (by simp [weylRefl_three_coord]) (Or.inr (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potCos 1 2`: fixes `potCos 1 2`. -/
theorem potCos_one_two_weylRefl_three (q) : potCos 1 2 (weylRefl 3 q) = potCos 1 2 q :=
  potCos_congr_diff (by simp [weylRefl_three_coord]) (Or.inr (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potSin 1 3`: yields `potSin 2 3`. -/
theorem potSin_one_three_weylRefl_three (q) : potSin 1 3 (weylRefl 3 q) = potSin 2 3 q :=
  potSin_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potCos 1 3`: yields `potCos 2 3`. -/
theorem potCos_one_three_weylRefl_three (q) : potCos 1 3 (weylRefl 3 q) = potCos 2 3 q :=
  potCos_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potSin 2 3`: yields `potSin 1 3`. -/
theorem potSin_two_three_weylRefl_three (q) : potSin 2 3 (weylRefl 3 q) = potSin 1 3 q :=
  potSin_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))
/-- Action of $\sigma_2$ (`weylRefl 3`) on `potCos 2 3`: yields `potCos 1 3`. -/
theorem potCos_two_three_weylRefl_three (q) : potCos 2 3 (weylRefl 3 q) = potCos 1 3 q :=
  potCos_congr_diff (by simp [weylRefl_three_coord]) (Or.inl (by simp [weylRefl_three_coord]))

/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potSin 0 1`: fixes `potSin 0 1`. -/
theorem potSin_zero_one_weylRefl_four (q) : potSin 0 1 (weylRefl 4 q) = potSin 0 1 q :=
  potSin_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potCos 0 1`: fixes `potCos 0 1`. -/
theorem potCos_zero_one_weylRefl_four (q) : potCos 0 1 (weylRefl 4 q) = potCos 0 1 q :=
  potCos_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potSin 0 2`: yields `potSin 0 3`. -/
theorem potSin_zero_two_weylRefl_four (q) : potSin 0 2 (weylRefl 4 q) = potSin 0 3 q :=
  potSin_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potCos 0 2`: yields `potCos 0 3`. -/
theorem potCos_zero_two_weylRefl_four (q) : potCos 0 2 (weylRefl 4 q) = potCos 0 3 q :=
  potCos_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potSin 0 3`: yields `potSin 0 2`. -/
theorem potSin_zero_three_weylRefl_four (q) : potSin 0 3 (weylRefl 4 q) = potSin 0 2 q :=
  potSin_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potCos 0 3`: yields `potCos 0 2`. -/
theorem potCos_zero_three_weylRefl_four (q) : potCos 0 3 (weylRefl 4 q) = potCos 0 2 q :=
  potCos_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potSin 1 2`: yields `potSin 1 3`. -/
theorem potSin_one_two_weylRefl_four (q) : potSin 1 2 (weylRefl 4 q) = potSin 1 3 q :=
  potSin_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potCos 1 2`: yields `potCos 1 3`. -/
theorem potCos_one_two_weylRefl_four (q) : potCos 1 2 (weylRefl 4 q) = potCos 1 3 q :=
  potCos_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potSin 1 3`: yields `potSin 1 2`. -/
theorem potSin_one_three_weylRefl_four (q) : potSin 1 3 (weylRefl 4 q) = potSin 1 2 q :=
  potSin_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potCos 1 3`: yields `potCos 1 2`. -/
theorem potCos_one_three_weylRefl_four (q) : potCos 1 3 (weylRefl 4 q) = potCos 1 2 q :=
  potCos_congr_diff (by simp [weylRefl_four_coord]) (Or.inl (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potSin 2 3`: fixes `potSin 2 3`. -/
theorem potSin_two_three_weylRefl_four (q) : potSin 2 3 (weylRefl 4 q) = potSin 2 3 q :=
  potSin_congr_diff (by simp [weylRefl_four_coord]) (Or.inr (by simp [weylRefl_four_coord]))
/-- Repaired action of $\sigma_3$ (`weylRefl 4`) on `potCos 2 3`: fixes `potCos 2 3`. -/
theorem potCos_two_three_weylRefl_four (q) : potCos 2 3 (weylRefl 4 q) = potCos 2 3 q :=
  potCos_congr_diff (by simp [weylRefl_four_coord]) (Or.inr (by simp [weylRefl_four_coord]))

/-- Disproof of the printed $\sigma_3$ rule `potSin 0 1 ↦ potCos 0 1` on `regularConfigExample`. -/
theorem potSin_zero_one_weylRefl_four_ne_potCos :
    potSin 0 1 (weylRefl 4 regularConfigExample) ≠ potCos 0 1 regularConfigExample := by
  rw [potSin_zero_one_weylRefl_four, potSin_def, potCos_def]
  have hθ : Real.pi / (2 * regularConfigExample 5) *
      ((regularConfigExample : Fin 6 → ℝ) (0 : Fin 4).castSucc.castSucc -
        regularConfigExample (1 : Fin 4).castSucc.castSucc) = -Real.pi / 22 := by
    simp [regularConfigExample_def]; ring
  rw [hθ]; intro heq
  have hsq_eq : Real.sin (-Real.pi / 22) ^ 2 = Real.cos (-Real.pi / 22) ^ 2 := by
    simpa [one_div] using congrArg (·⁻¹) heq
  have hcos2 : 0 < Real.cos (2 * (-Real.pi / 22)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.cos_two_mul', hsq_eq, sub_self] at hcos2; exact lt_irrefl 0 hcos2

private lemma calogeroPotentialTrig_weylRefl_succ (g : ℝ) (i : Fin 4) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) : calogeroPotentialTrig g (weylRefl i.succ q) = calogeroPotentialTrig g q := by
  fin_cases i
  · change calogeroPotentialTrig g (weylRefl 1 q) = calogeroPotentialTrig g q
    have h5 : (weylRefl 1 q) 5 = q 5 := by simp [weylRefl_one_coord]
    simp only [calogeroPotentialTrig_def, potPair_def, h5,
      potSin_zero_one_weylRefl_one hq6, potCos_zero_one_weylRefl_one hq6,
      potSin_zero_two_weylRefl_one hq6, potCos_zero_two_weylRefl_one hq6,
      potSin_zero_three_weylRefl_one hq6, potCos_zero_three_weylRefl_one hq6,
      potSin_one_two_weylRefl_one, potCos_one_two_weylRefl_one,
      potSin_one_three_weylRefl_one hq6, potCos_one_three_weylRefl_one hq6,
      potSin_two_three_weylRefl_one hq6, potCos_two_three_weylRefl_one hq6]; ring
  · change calogeroPotentialTrig g (weylRefl 2 q) = calogeroPotentialTrig g q
    have h5 : (weylRefl 2 q) 5 = q 5 := by simp [weylRefl_two_coord]
    simp only [calogeroPotentialTrig_def, potPair_def, h5, potSin_zero_one_weylRefl_two,
      potCos_zero_one_weylRefl_two, potSin_zero_two_weylRefl_two, potCos_zero_two_weylRefl_two,
      potSin_zero_three_weylRefl_two, potCos_zero_three_weylRefl_two, potSin_one_two_weylRefl_two,
      potCos_one_two_weylRefl_two, potSin_one_three_weylRefl_two, potCos_one_three_weylRefl_two,
      potSin_two_three_weylRefl_two, potCos_two_three_weylRefl_two]; ring
  · change calogeroPotentialTrig g (weylRefl 3 q) = calogeroPotentialTrig g q
    have h5 : (weylRefl 3 q) 5 = q 5 := by simp [weylRefl_three_coord]
    simp only [calogeroPotentialTrig_def, potPair_def, h5, potSin_zero_one_weylRefl_three,
      potCos_zero_one_weylRefl_three, potSin_zero_two_weylRefl_three,
      potCos_zero_two_weylRefl_three, potSin_zero_three_weylRefl_three,
      potCos_zero_three_weylRefl_three, potSin_one_two_weylRefl_three,
      potCos_one_two_weylRefl_three, potSin_one_three_weylRefl_three,
      potCos_one_three_weylRefl_three, potSin_two_three_weylRefl_three,
      potCos_two_three_weylRefl_three]; ring
  · change calogeroPotentialTrig g (weylRefl 4 q) = calogeroPotentialTrig g q
    have h5 : (weylRefl 4 q) 5 = q 5 := by simp [weylRefl_four_coord]
    simp only [calogeroPotentialTrig_def, potPair_def, h5, potSin_zero_one_weylRefl_four,
      potCos_zero_one_weylRefl_four, potSin_zero_two_weylRefl_four, potCos_zero_two_weylRefl_four,
      potSin_zero_three_weylRefl_four, potCos_zero_three_weylRefl_four,
      potSin_one_two_weylRefl_four, potCos_one_two_weylRefl_four, potSin_one_three_weylRefl_four,
      potCos_one_three_weylRefl_four, potSin_two_three_weylRefl_four,
      potCos_two_three_weylRefl_four]; ring

/-- The closed trigonometric potential `calogeroPotentialTrig g` is invariant under every element
of `affineWeylSubgroup` whenever `q 5 ≠ 0`. -/
theorem calogeroPotentialTrig_apply_of_mem_affineWeylSubgroup
    (g : ℝ) {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    calogeroPotentialTrig g (w q) = calogeroPotentialTrig g q := by
  induction hw using Subgroup.closure_induction generalizing q with
  | mem u hu => rcases hu with ⟨i, rfl⟩; exact calogeroPotentialTrig_weylRefl_succ g i hq6
  | one => rfl
  | mul g₁ g₂ _ hg₂ ih₁ ih₂ =>
    have hg₂_mem : g₂ ∈ affineWeylSubgroup := hg₂
    exact (ih₁ ((coord_five_apply_of_mem_affineWeylSubgroup hg₂_mem q).trans_ne hq6)).trans
      (ih₂ hq6)
  | inv u hu ih =>
    have hu_inv : u⁻¹ ∈ affineWeylSubgroup := inv_mem hu
    have hq6' : (u.symm q) 5 ≠ 0 := by
      simpa [LinearEquiv.coe_inv] using
        (coord_five_apply_of_mem_affineWeylSubgroup hu_inv q).trans_ne hq6
    simpa [LinearEquiv.coe_inv] using (ih hq6').symm

/-- The full trigonometric Calogero Hamiltonian `calogeroHamiltonianTrig g` is invariant under the
simultaneous action of `affineWeylSubgroup` on `(p, q)` whenever `q 5 ≠ 0`. -/
theorem calogeroHamiltonianTrig_apply_of_mem_affineWeylSubgroup
    (g : ℝ) {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    (p : Fin 6 → ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    calogeroHamiltonianTrig g (w p) (w q) = calogeroHamiltonianTrig g p q := by
  rw [calogeroHamiltonianTrig_def, calogeroHamiltonianTrig_def,
    kineticEnergy_apply_of_mem_affineWeylSubgroup hw p,
    calogeroPotentialTrig_apply_of_mem_affineWeylSubgroup g hw hq6]

/-! ### Section 5: Infinite-Coordinate Limits $q_6 \to \pm\infty$ and Erratum 5 -/

/-- Standard rational $A_3$ Calogero inverse-square potential on `q : Fin 6 → ℝ`. -/
noncomputable def a3CalogeroPotential (q : Fin 6 → ℝ) : ℝ :=
  1 / (q 0 - q 1) ^ 2 + 1 / (q 0 - q 2) ^ 2 + 1 / (q 0 - q 3) ^ 2 +
    1 / (q 1 - q 2) ^ 2 + 1 / (q 1 - q 3) ^ 2 + 1 / (q 2 - q 3) ^ 2
/-- Definitional unfolding of `a3CalogeroPotential`. -/
theorem a3CalogeroPotential_def (q : Fin 6 → ℝ) : a3CalogeroPotential q =
    1 / (q 0 - q 1) ^ 2 + 1 / (q 0 - q 2) ^ 2 + 1 / (q 0 - q 3) ^ 2 +
      1 / (q 1 - q 2) ^ 2 + 1 / (q 1 - q 3) ^ 2 + 1 / (q 2 - q 3) ^ 2 := rfl

/-- Strict positivity of `a3CalogeroPotential q` for pairwise distinct first four coordinates. -/
theorem a3CalogeroPotential_pos {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    0 < a3CalogeroPotential q := by
  rw [a3CalogeroPotential_def]
  have h01 : 0 < 1 / (q 0 - q 1) ^ 2 :=
    div_pos one_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hq (by decide : (0 : Fin 4) ≠ 1))))
  positivity

private lemma forall_mem_affineRealRoots_lorentzForm_update_ne_zero_of_abs_ge {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc)
    {q6 : ℝ} (hq6 : 2 * (|q 0| + |q 1| + |q 2| + |q 3|) + 1 ≤ |q6|) :
    ∀ α ∈ affineRealRoots, lorentzForm α (Function.update q 5 q6) ≠ 0 := by
  rw [forall_mem_affineRealRoots_lorentzForm_ne_zero_iff]; intro a b hab k heq
  have ha : (a.castSucc.castSucc : Fin 6) ≠ 5 := by fin_cases a <;> decide
  have hb : (b.castSucc.castSucc : Fin 6) ≠ 5 := by fin_cases b <;> decide
  rw [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_self] at heq
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, zero_mul] at heq; exact hq (ne_of_lt hab) (sub_eq_zero.mp heq)
  · have hbound_a : |q a.castSucc.castSucc| ≤ |q 0| + |q 1| + |q 2| + |q 3| := by
      fin_cases a <;> dsimp <;>
        linarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (q 3)]
    have hbound_b : |q b.castSucc.castSucc| ≤ |q 0| + |q 1| + |q 2| + |q 3| := by
      fin_cases b <;> dsimp <;>
        linarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (q 3)]
    have hdiff : |q a.castSucc.castSucc - q b.castSucc.castSucc| < |q6| := by
      linarith [abs_sub (q a.castSucc.castSucc) (q b.castSucc.castSucc)]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hmul : |q6| ≤ |(k : ℝ) * q6| := by
      calc |q6| = 1 * |q6| := (one_mul _).symm
        _ ≤ |(k : ℝ)| * |q6| := mul_le_mul_of_nonneg_right hk1 (abs_nonneg q6)
        _ = |(k : ℝ) * q6| := (abs_mul _ _).symm
    rw [heq] at hdiff; linarith

/-- Whenever the first four coordinates of `q` are pairwise distinct, `Function.update q 5 q6`
eventually avoids all affine real root hyperplanes as `q6 → +∞`. -/
theorem eventually_forall_mem_affineRealRoots_lorentzForm_update_ne_zero_atTop {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ∀ᶠ q6 : ℝ in Filter.atTop,
      ∀ α ∈ affineRealRoots, lorentzForm α (Function.update q 5 q6) ≠ 0 :=
  (Filter.eventually_ge_atTop (2 * (|q 0| + |q 1| + |q 2| + |q 3|) + 1)).mono fun q6 hq6 ↦
    forall_mem_affineRealRoots_lorentzForm_update_ne_zero_of_abs_ge hq (hq6.trans (le_abs_self q6))

/-- Whenever the first four coordinates of `q` are pairwise distinct, `Function.update q 5 q6`
eventually avoids all affine real root hyperplanes as `q6 → -∞`. -/
theorem eventually_forall_mem_affineRealRoots_lorentzForm_update_ne_zero_atBot {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ∀ᶠ q6 : ℝ in Filter.atBot,
      ∀ α ∈ affineRealRoots, lorentzForm α (Function.update q 5 q6) ≠ 0 :=
  (Filter.eventually_le_atBot (-(2 * (|q 0| + |q 1| + |q 2| + |q 3|) + 1))).mono fun q6 hq6 ↦
    forall_mem_affineRealRoots_lorentzForm_update_ne_zero_of_abs_ge hq
      (by linarith [neg_le_abs q6])

private lemma tendsto_scaled_potPair {l : Filter ℝ}
    (hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x : ℝ in l, x ≠ 0)
    {a b : Fin 4} {q : Fin 6 → ℝ}
    (hab : q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto
      (fun q6 : ℝ ↦ Real.pi ^ 2 / (4 * q6 ^ 2) * potPair a b (Function.update q 5 q6)) l
      (𝓝 (1 / (q a.castSucc.castSucc - q b.castSucc.castSucc) ^ 2)) := by
  set d : ℝ := q a.castSucc.castSucc - q b.castSucc.castSucc
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  let u : ℝ → ℝ := fun q6 ↦ Real.pi / (2 * q6) * d
  have hu0 : Filter.Tendsto u l (𝓝 0) := by
    have heq : u = fun q6 ↦ Real.pi * d / 2 * q6⁻¹ := by ext q6; simp only [u]; ring
    simpa [heq, mul_zero] using hinv.const_mul (Real.pi * d / 2)
  have hu_ne : ∀ᶠ q6 in l, u q6 ≠ 0 := hne.mono fun q6 hq6 ↦
    mul_ne_zero (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hq6)) hd
  have hu_nhds : Filter.Tendsto u l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, hu_ne.mono fun _ h ↦ h⟩
  have hsin_raw : Filter.Tendsto
      (fun q6 ↦ (d ^ 2)⁻¹ * ((Real.sin (u q6) / u q6) ^ 2)⁻¹) l (𝓝 (d ^ 2)⁻¹) := by
    simpa using (((Real.tendsto_sin_div_nhdsNE_zero.comp hu_nhds).pow 2).inv₀
      (by norm_num)).const_mul (d ^ 2)⁻¹
  have hsin : Filter.Tendsto
      (fun q6 ↦ Real.pi ^ 2 / (4 * q6 ^ 2) * (1 / Real.sin (u q6) ^ 2)) l (𝓝 (1 / d ^ 2)) := by
    rw [one_div (d ^ 2)]
    refine hsin_raw.congr' (hne.mono fun q6 hq6 ↦ ?_)
    have h1 : (d ^ 2)⁻¹ * u q6 ^ 2 = Real.pi ^ 2 / (4 * q6 ^ 2) := by
      simp only [u]; field_simp; ring
    calc (d ^ 2)⁻¹ * ((Real.sin (u q6) / u q6) ^ 2)⁻¹
        = (d ^ 2)⁻¹ * u q6 ^ 2 * (1 / Real.sin (u q6) ^ 2) := by rw [div_pow, inv_div]; ring
      _ = Real.pi ^ 2 / (4 * q6 ^ 2) * (1 / Real.sin (u q6) ^ 2) := by rw [h1]
  have hpre : Filter.Tendsto (fun q6 : ℝ ↦ Real.pi ^ 2 / (4 * q6 ^ 2)) l (𝓝 0) := by
    have heq : (fun q6 : ℝ ↦ Real.pi ^ 2 / (4 * q6 ^ 2)) =
        fun q6 : ℝ ↦ Real.pi ^ 2 / 4 * (q6⁻¹) ^ 2 := by ext q6; ring
    simpa [heq] using (hinv.pow 2).const_mul (Real.pi ^ 2 / 4)
  have hcos_inv : Filter.Tendsto (fun q6 ↦ 1 / Real.cos (u q6) ^ 2) l (𝓝 1) := by
    have hcos0 : Filter.Tendsto (fun q6 ↦ Real.cos (u q6)) l (𝓝 1) := by
      simpa [Function.comp_def, Real.cos_zero] using
        Real.continuous_cos.continuousAt.tendsto.comp hu0
    simpa [one_div] using (hcos0.pow 2).inv₀ (by norm_num)
  have hcos : Filter.Tendsto
      (fun q6 ↦ Real.pi ^ 2 / (4 * q6 ^ 2) * (1 / Real.cos (u q6) ^ 2)) l (𝓝 0) := by
    simpa using hpre.mul hcos_inv
  have ha : (a.castSucc.castSucc : Fin 6) ≠ 5 := by fin_cases a <;> decide
  have hb : (b.castSucc.castSucc : Fin 6) ≠ 5 := by fin_cases b <;> decide
  refine (by simpa using hsin.add hcos : Filter.Tendsto _ l (𝓝 (1 / d ^ 2))).congr fun q6 ↦ ?_
  simp only [potPair_def, potSin_def, potCos_def, Function.update_of_ne ha,
    Function.update_of_ne hb, Function.update_self, u, d]; ring

private lemma tendsto_calogeroPotentialTrig_of_filter {l : Filter ℝ}
    (hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x : ℝ in l, x ≠ 0)
    (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialTrig g (Function.update q 5 q6)) l
      (𝓝 (g * a3CalogeroPotential q)) := by
  have h01 := tendsto_scaled_potPair hinv hne (hq (by decide : (0 : Fin 4) ≠ 1))
  have h02 := tendsto_scaled_potPair hinv hne (hq (by decide : (0 : Fin 4) ≠ 2))
  have h03 := tendsto_scaled_potPair hinv hne (hq (by decide : (0 : Fin 4) ≠ 3))
  have h12 := tendsto_scaled_potPair hinv hne (hq (by decide : (1 : Fin 4) ≠ 2))
  have h13 := tendsto_scaled_potPair hinv hne (hq (by decide : (1 : Fin 4) ≠ 3))
  have h23 := tendsto_scaled_potPair hinv hne (hq (by decide : (2 : Fin 4) ≠ 3))
  have hsum := (((((h01.add h02).add h03).add h12).add h13).add h23).const_mul g
  change Filter.Tendsto _ l (𝓝 (g * a3CalogeroPotential q)) at hsum
  refine hsum.congr fun q6 ↦ ?_
  simp only [calogeroPotentialTrig_def, Function.update_self]; ring

/-- As $q_6 \to +\infty$, `calogeroPotentialTrig g` converges to `g * a3CalogeroPotential q`. -/
theorem tendsto_calogeroPotentialTrig_atTop (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialTrig g (Function.update q 5 q6))
      Filter.atTop (𝓝 (g * a3CalogeroPotential q)) :=
  tendsto_calogeroPotentialTrig_of_filter tendsto_inv_atTop_zero (Filter.eventually_ne_atTop 0) g hq
/-- As $q_6 \to -\infty$, `calogeroPotentialTrig g` converges to `g * a3CalogeroPotential q`. -/
theorem tendsto_calogeroPotentialTrig_atBot (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialTrig g (Function.update q 5 q6))
      Filter.atBot (𝓝 (g * a3CalogeroPotential q)) :=
  tendsto_calogeroPotentialTrig_of_filter tendsto_inv_atBot_zero (Filter.eventually_ne_atBot 0) g hq

/-- Disproof of the printed `2 * g` prefactor as `q6 → +∞` (`g ≠ 0`, pairwise distinct `q`). -/
theorem not_tendsto_calogeroPotentialTrig_two_mul_atTop {g : ℝ} (hg : g ≠ 0) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ¬ Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialTrig g (Function.update q 5 q6))
      Filter.atTop (𝓝 (2 * g * a3CalogeroPotential q)) := fun h2 ↦
  mul_ne_zero hg (a3CalogeroPotential_pos hq).ne'
    (by linarith [tendsto_nhds_unique (tendsto_calogeroPotentialTrig_atTop g hq) h2])
/-- Disproof of the printed `2 * g` prefactor as `q6 → -∞` (`g ≠ 0`, pairwise distinct `q`). -/
theorem not_tendsto_calogeroPotentialTrig_two_mul_atBot {g : ℝ} (hg : g ≠ 0) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ¬ Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialTrig g (Function.update q 5 q6))
      Filter.atBot (𝓝 (2 * g * a3CalogeroPotential q)) := fun h2 ↦
  mul_ne_zero hg (a3CalogeroPotential_pos hq).ne'
    (by linarith [tendsto_nhds_unique (tendsto_calogeroPotentialTrig_atBot g hq) h2])

/-- Concrete disproof of the printed `2` prefactor as `q6 → +∞` on `regularConfigExample`. -/
theorem not_tendsto_calogeroPotentialTrig_regularConfigExample_atTop :
    ¬ Filter.Tendsto (fun q6 ↦ calogeroPotentialTrig 1 (Function.update regularConfigExample 5 q6))
      Filter.atTop (𝓝 (2 * a3CalogeroPotential regularConfigExample)) := by
  simpa using not_tendsto_calogeroPotentialTrig_two_mul_atTop one_ne_zero
    regularConfigExample_pairwise_ne
/-- Concrete disproof of the printed `2` prefactor as `q6 → -∞` on `regularConfigExample`. -/
theorem not_tendsto_calogeroPotentialTrig_regularConfigExample_atBot :
    ¬ Filter.Tendsto (fun q6 ↦ calogeroPotentialTrig 1 (Function.update regularConfigExample 5 q6))
      Filter.atBot (𝓝 (2 * a3CalogeroPotential regularConfigExample)) := by
  simpa using not_tendsto_calogeroPotentialTrig_two_mul_atBot one_ne_zero
    regularConfigExample_pairwise_ne

/-- Scaling `calogeroPotentialTrig g` by `2` yields `2 * g * a3CalogeroPotential q` as `q6 → +∞`. -/
theorem tendsto_two_mul_calogeroPotentialTrig_atTop (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ 2 * calogeroPotentialTrig g (Function.update q 5 q6))
      Filter.atTop (𝓝 (2 * g * a3CalogeroPotential q)) := by
  simpa [mul_assoc] using (tendsto_calogeroPotentialTrig_atTop g hq).const_mul 2
/-- Scaling `calogeroPotentialTrig g` by `2` yields `2 * g * a3CalogeroPotential q` as `q6 → -∞`. -/
theorem tendsto_two_mul_calogeroPotentialTrig_atBot (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ 2 * calogeroPotentialTrig g (Function.update q 5 q6))
      Filter.atBot (𝓝 (2 * g * a3CalogeroPotential q)) := by
  simpa [mul_assoc] using (tendsto_calogeroPotentialTrig_atBot g hq).const_mul 2

end Papers.arxiv_2509_01738
