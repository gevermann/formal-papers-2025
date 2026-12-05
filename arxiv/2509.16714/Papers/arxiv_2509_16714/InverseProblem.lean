module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import Papers.arxiv_2509_16714.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two-Cluster Inverse Spectral Problem for the Extended Burgers Model

This module formalizes the constructive reconstruction and spectral uniqueness theory for the
inverse problem of the one-dimensional viscoacoustic extended Burgers model (EBM) from two spatial
mode eigenvalue clusters. Given the complex eigenvalue multisets of the reduced `(N + 2) × (N + 2)`
spectral matrices at any two distinct spatial mode indices `k₁ ≠ k₂` (`k₁, k₂ ≥ 1`), we reconstruct
the characteristic polynomials, isolate the monic rate-factor product `∏ j, (X + r_j)` from their
difference, recover the memory order `N`, relaxation rates `r_i`, coupling weights `b_i`,
instantaneous modulus `D`, and Prony relaxation kernel `∑ i, (b_i / r_i) exp(-r_i t)` without any
a priori knowledge of `(N, D, r, b)`, prove global parameter uniqueness (including across
potentially distinct memory orders `N₁, N₂` and from bare multiplicity-free eigenvalue sets), and
establish sharpness by constructing two distinct physically valid two-mode parameter tuples sharing
identical mode-`1` characteristic polynomials and spectra (`arXiv:2509.16714v1`,
`Loreti_problem_submitted_version.tex`).

## Main declarations

* `ebmComplexPolyFromCluster`, `ebmPolyFromCluster`: complex and real
  polynomial reconstruction operators scaling `∏_{z ∈ S} (X - z)` by `(2k - 1)⁻²`.
* `ebmEigenvalueCluster`, `ebmEigenvalueSet`: complex eigenvalue multiset (counted
  with algebraic multiplicity) and bare complex eigenvalue set of `ebmReducedMatrix D r b k`.
* `ebmComplexPolyFromCluster_ebmEigenvalueCluster`,
  `ebmPolyFromCluster_ebmEigenvalueCluster`: exact recovery of `P_N^k` from its complex
  eigenvalue cluster for `k ≥ 1`.
* `ebmCharPoly_sub_ebmCharPoly`, `X_sq_mul_pronyLinearProd_eq`: two-mode
  characteristic polynomial difference identity eliminating `ebmLimitPoly D r b`.
* `ebmRecoverOrder`, `ebmRecoverLinearProd`, `ebmRecoverRates`,
  `ebmRecoverCouplings`, `ebmRecoverModulus`, `ebmRecoverRelaxation`: explicit
  oracle-free parameter and Prony-kernel recovery operators from `(k₁, k₂, S₁, S₂)`.
* `ebm_inverse_recovery`, `ebm_inverse_recovery_volterra`: exact left-inverse recovery of
  `N`, `pronyLinearProd r`, `List.ofFn r`, `List.ofFn b`, `D`, `pronySeries`, and the Volterra
  stress-strain operator from two eigenvalue clusters.
* `ebmEigenvalueCluster_two_modes_unique`, `ebmEigenvalueCluster_two_modes_eq_iff`,
  `ebmEigenvalueSet_two_modes_unique`, `ebmEigenvalueSet_two_modes_eq_iff`:
  two-cluster spectral uniqueness for `(N, D, r, b)` and `pronySeries` from eigenvalue
  multisets and from simple-root eigenvalue sets.
* `ebm_single_cluster_not_injective`: hypothesis-sharpness witness showing that a single
  eigenvalue cluster (`k = 1`, `N = 2`) does not uniquely determine `D`, `r`, `b`, or the zero-time
  Prony relaxation modulus.

## Source correspondence

* Eigenvalue cluster enumeration and characteristic polynomial factorization (`\eqref{i7.1}`,
  `\eqref{i7.2}`, `\eqref{i7.3}`, `\eqref{i7.4}`, `\eqref{i7.5}`):
  `ebmComplexPolyFromCluster`, `ebmPolyFromCluster`,
  `ebmEigenvalueCluster`, `ebmEigenvalueCluster_eq_roots_map_ebmCharPoly`,
  `ebmComplexPolyFromCluster_ebmEigenvalueCluster`,
  `ebmPolyFromCluster_ebmEigenvalueCluster`.
* Two-cluster difference identity and rate-product isolation (`\eqref{i7.6}`, `\eqref{i7.7}`):
  `inv_ebmModeFreq_sq_sub_ne_zero`, `ebmCharPoly_sub_ebmCharPoly`,
  `X_sq_mul_pronyLinearProd_eq`, `ebmRecoverLinearProd`,
  `ebmRecoverLinearProd_ebmEigenvalueCluster`.
* Constructive parameter and Prony-series recovery (`\eqref{n4.8}`, `\eqref{i7.3}`, `\eqref{Prony}`,
  two-cluster inverse theorem at lines 912--975): `ebmRecoverOrder`, `ebmRecoverRates`,
  `ebmRecoverCouplings`, `ebmRecoverModulus`, `ebmRecoverRelaxation`,
  `ebm_inverse_recovery`, `ebm_inverse_recovery_volterra`,
  `ebmEigenvalueCluster_two_modes_unique`, `ebmEigenvalueSet_two_modes_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_16714

section
open Polynomial
/-! ### Polynomial reconstruction from complex eigenvalue clusters -/

/-- Reconstructs a complex polynomial from spatial mode index `k` and a complex root multiset `S`
via `(2k - 1)⁻² ∏_{z ∈ S} (X - z)`. -/
noncomputable def ebmComplexPolyFromCluster (k : ℕ) (S : Multiset ℂ) : ℂ[X] :=
  C (((ebmModeFreq k : ℂ) ^ 2)⁻¹) * (S.map fun z : ℂ ↦ X - C z).prod

theorem ebmComplexPolyFromCluster_def (k : ℕ) (S : Multiset ℂ) :
    ebmComplexPolyFromCluster k S =
      C (((ebmModeFreq k : ℂ) ^ 2)⁻¹) * (S.map fun z : ℂ ↦ X - C z).prod := by rfl

@[simp, grind =] theorem ebmComplexPolyFromCluster_zero (k : ℕ) :
    ebmComplexPolyFromCluster k 0 = C (((ebmModeFreq k : ℂ) ^ 2)⁻¹) := by
  simp [ebmComplexPolyFromCluster_def]

@[simp, grind =] theorem eval_ebmComplexPolyFromCluster (k : ℕ) (S : Multiset ℂ) (w : ℂ) :
    (ebmComplexPolyFromCluster k S).eval w =
      ((ebmModeFreq k : ℂ) ^ 2)⁻¹ * (S.map fun z : ℂ ↦ w - z).prod := by
  simp [ebmComplexPolyFromCluster_def, eval_multiset_prod]

/-- The leading coefficient of `ebmComplexPolyFromCluster k S` equals `(2k - 1)⁻²`. -/
theorem leadingCoeff_ebmComplexPolyFromCluster (k : ℕ) (S : Multiset ℂ) :
    (ebmComplexPolyFromCluster k S).leadingCoeff = ((ebmModeFreq k : ℂ) ^ 2)⁻¹ := by
  have hmon : (S.map fun z : ℂ ↦ X - C z).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z
  rw [ebmComplexPolyFromCluster_def, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]

/-- Every `ebmComplexPolyFromCluster k S` splits into linear factors over `ℂ`. -/
theorem splits_ebmComplexPolyFromCluster (k : ℕ) (S : Multiset ℂ) :
    (ebmComplexPolyFromCluster k S).Splits :=
  IsAlgClosed.splits _

/-- For `k ≥ 1`, `ebmComplexPolyFromCluster k S` has exact degree `S.card`. -/
theorem natDegree_ebmComplexPolyFromCluster {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) :
    (ebmComplexPolyFromCluster k S).natDegree = S.card := by
  have hc : ((ebmModeFreq k : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk)))
  rw [ebmComplexPolyFromCluster_def, natDegree_C_mul hc, natDegree_multiset_prod_X_sub_C_eq_card]

/-- For `k ≥ 1`, the root multiset of `ebmComplexPolyFromCluster k S` equals `S`. -/
@[simp, grind =]
theorem roots_ebmComplexPolyFromCluster {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) :
    (ebmComplexPolyFromCluster k S).roots = S := by
  have hc : ((ebmModeFreq k : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk)))
  rw [ebmComplexPolyFromCluster_def, roots_C_mul _ hc, roots_multiset_prod_X_sub_C]

/-- Reconstructs a real polynomial from spatial mode index `k` and a complex root multiset `S` by
taking the real part of each coefficient of `ebmComplexPolyFromCluster k S`. -/
noncomputable def ebmPolyFromCluster (k : ℕ) (S : Multiset ℂ) : ℝ[X] :=
  (ebmComplexPolyFromCluster k S).sum fun n z ↦ C z.re * X ^ n

theorem ebmPolyFromCluster_def (k : ℕ) (S : Multiset ℂ) :
    ebmPolyFromCluster k S =
      (ebmComplexPolyFromCluster k S).sum fun n z ↦ C z.re * X ^ n := by rfl

@[simp, grind =] theorem coeff_ebmPolyFromCluster (k : ℕ) (S : Multiset ℂ) (n : ℕ) :
    (ebmPolyFromCluster k S).coeff n = ((ebmComplexPolyFromCluster k S).coeff n).re := by
  rw [ebmPolyFromCluster_def, sum_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, Complex.zero_re]

@[simp, grind =] theorem ebmPolyFromCluster_zero (k : ℕ) :
    ebmPolyFromCluster k 0 = C (((ebmModeFreq k) ^ 2)⁻¹) := by
  ext n
  have hcast : (((ebmModeFreq k : ℂ) ^ 2)⁻¹ : ℂ) =
      algebraMap ℝ ℂ (((ebmModeFreq k) ^ 2)⁻¹) := by
    rw [Complex.coe_algebraMap]; push_cast; rfl
  rw [coeff_ebmPolyFromCluster, ebmComplexPolyFromCluster_zero, hcast, ← map_C, coeff_map,
    Complex.coe_algebraMap, Complex.ofReal_re]

/-- Over `ℂ`, the complexified characteristic polynomial `ebmCharPoly D r b k` splits completely
into linear factors. -/
theorem splits_map_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ((ebmCharPoly D r b k).map (algebraMap ℝ ℂ)).Splits :=
  IsAlgClosed.splits _

/-- For `k ≥ 1`, the complexified characteristic polynomial `ebmCharPoly D r b k` has `N + 2`
complex roots counted with multiplicity. -/
theorem card_roots_map_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((ebmCharPoly D r b k).map (algebraMap ℝ ℂ)).roots.card = N + 2 := by
  rw [← (splits_map_ebmCharPoly D r b k).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    natDegree_ebmCharPoly D r b hk]

end
section
open Matrix
/-! ### Eigenvalue cluster multisets of the reduced EBM matrix -/

/-- Complex eigenvalue multiset (counted with algebraic multiplicity) of the reduced
`(N + 2) × (N + 2)` matrix `ebmReducedMatrix D r b k`. -/
noncomputable def ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    Multiset ℂ :=
  (((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).charpoly).roots

theorem ebmEigenvalueCluster_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmEigenvalueCluster D r b k =
      (((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).charpoly).roots := by rfl

/-- For `k ≥ 1`, the complex eigenvalue cluster of `ebmReducedMatrix D r b k` coincides as a
multiset with the complex roots of `ebmCharPoly D r b k`. -/
theorem ebmEigenvalueCluster_eq_roots_map_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ebmEigenvalueCluster D r b k =
      ((ebmCharPoly D r b k).map (algebraMap ℝ ℂ)).roots := by
  have hω : algebraMap ℝ ℂ ((ebmModeFreq k) ^ 2) ≠ 0 := by
    rw [Complex.coe_algebraMap]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (ebmModeFreq_ne_zero hk))
  rw [ebmEigenvalueCluster_def, Matrix.charpoly_map,
    charpoly_ebmReducedMatrix_eq_C_mul_ebmCharPoly D r b hk,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.roots_C_mul _ hω]

/-- For `k ≥ 1`, `ebmEigenvalueCluster D r b k` has cardinality `N + 2`. -/
theorem card_ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (ebmEigenvalueCluster D r b k).card = N + 2 := by
  rw [ebmEigenvalueCluster_eq_roots_map_ebmCharPoly D r b hk,
    card_roots_map_ebmCharPoly D r b hk]

/-- For `k ≥ 1`, a complex number `z` belongs to `ebmEigenvalueCluster D r b k` if and only if
`aeval z (ebmCharPoly D r b k) = 0`. -/
theorem mem_ebmEigenvalueCluster_iff_aeval_eq_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    z ∈ ebmEigenvalueCluster D r b k ↔ Polynomial.aeval z (ebmCharPoly D r b k) = 0 := by
  have hne : (ebmCharPoly D r b k).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (ebmCharPoly_ne_zero D r b hk)
  rw [ebmEigenvalueCluster_eq_roots_map_ebmCharPoly D r b hk, Polynomial.mem_roots hne,
    Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

end
section
open Polynomial
/-- Exact complex characteristic-polynomial reconstruction from the mode-`k` eigenvalue cluster for
`k ≥ 1`. -/
theorem ebmComplexPolyFromCluster_ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ebmComplexPolyFromCluster k (ebmEigenvalueCluster D r b k) =
      (ebmCharPoly D r b k).map (algebraMap ℝ ℂ) := by
  have hlead : ((ebmCharPoly D r b k).map (algebraMap ℝ ℂ)).leadingCoeff =
      ((ebmModeFreq k : ℂ) ^ 2)⁻¹ := by
    rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective, leadingCoeff_ebmCharPoly D r b hk,
      Complex.coe_algebraMap]
    push_cast; rfl
  rw [ebmComplexPolyFromCluster_def, ebmEigenvalueCluster_eq_roots_map_ebmCharPoly D r b hk,
    ← hlead]
  exact (splits_map_ebmCharPoly D r b k).eq_prod_roots.symm

/-- Exact real characteristic-polynomial reconstruction from the mode-`k` eigenvalue cluster for
`k ≥ 1`. -/
theorem ebmPolyFromCluster_ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ebmPolyFromCluster k (ebmEigenvalueCluster D r b k) = ebmCharPoly D r b k := by
  ext n
  rw [coeff_ebmPolyFromCluster, ebmComplexPolyFromCluster_ebmEigenvalueCluster D r b hk,
    coeff_map, Complex.coe_algebraMap, Complex.ofReal_re]

/-! ### Two-mode difference identity and rate-product isolation -/

/-- Subtracting the characteristic polynomials at two spatial modes `k₁` and `k₂` cancels the limit
polynomial `ebmLimitPoly D r b` and isolates `X ^ 2 * pronyLinearProd r`. -/
theorem ebmCharPoly_sub_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k₁ k₂ : ℕ) :
    ebmCharPoly D r b k₁ - ebmCharPoly D r b k₂ =
      C (((ebmModeFreq k₁) ^ 2)⁻¹ - ((ebmModeFreq k₂) ^ 2)⁻¹) *
        (X ^ 2 * pronyLinearProd r) := by
  rw [ebmCharPoly_eq_ebmLimitPoly_add D r b k₁, ebmCharPoly_eq_ebmLimitPoly_add D r b k₂, C_sub]
  ring

end
section
open Real
/-- For distinct spatial mode indices `k₁ ≠ k₂` with `k₁, k₂ ≥ 1`, the inverse squared mode
frequencies `(2k₁ - 1)⁻²` and `(2k₂ - 1)⁻²` have nonzero difference. -/
theorem inv_ebmModeFreq_sq_sub_ne_zero {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hne : k₁ ≠ k₂) :
    ((ebmModeFreq k₁) ^ 2)⁻¹ - ((ebmModeFreq k₂) ^ 2)⁻¹ ≠ 0 := fun hsub ↦
  hne (ebmModeFreq_sq_injOn hk₁ hk₂ (inv_inj.mp (sub_eq_zero.mp hsub)))

end
section
open Polynomial
/-- For `k₁, k₂ ≥ 1` with `k₁ ≠ k₂`, `X ^ 2 * pronyLinearProd r` equals the normalized difference of
`ebmCharPoly D r b k₁` and `ebmCharPoly D r b k₂`. -/
theorem X_sq_mul_pronyLinearProd_eq (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    X ^ 2 * pronyLinearProd r =
      C ((((ebmModeFreq k₁) ^ 2)⁻¹ - ((ebmModeFreq k₂) ^ 2)⁻¹)⁻¹) *
        (ebmCharPoly D r b k₁ - ebmCharPoly D r b k₂) := by
  rw [ebmCharPoly_sub_ebmCharPoly, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (inv_ebmModeFreq_sq_sub_ne_zero hk₁ hk₂ hne), C_1, one_mul]

/-- For every `D : ℝ` and `r, b : Fin N → ℝ`, the degree-`N` coefficient of `ebmLimitPoly D r b`
equals `D`. -/
theorem coeff_ebmLimitPoly_order (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) :
    (ebmLimitPoly D r b).coeff N = D := by
  rw [ebmLimitPoly_def, coeff_sub, coeff_C_mul,
    show (pronyLinearProd r).coeff N = (pronyLinearProd r).leadingCoeff by
      rw [leadingCoeff, natDegree_pronyLinearProd],
    (monic_pronyLinearProd r).leadingCoeff, mul_one, finsetSum_coeff]
  have hsum : (∑ i : Fin N, (C (b i) * pronyEraseProd r i).coeff N) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_pronyEraseProd]; exact Nat.sub_lt i.pos zero_lt_one), mul_zero]
  rw [hsum, sub_zero]

/-- When `r : Fin N → ℝ` is monotone (`r_0 ≤ r_1 ≤ ⋯ ≤ r_{N-1}`), the descending sorted root list
of `pronyLinearProd r` is `[-r_0, -r_1, …, -r_{N-1}]`. -/
theorem sortedRootsDesc_pronyLinearProd {N : ℕ} {r : Fin N → ℝ} (hr : Monotone r) :
    (pronyLinearProd r).sortedRootsDesc = List.ofFn fun i ↦ -r i := by
  have huniv : ((List.finRange N : List (Fin N)) : Multiset (Fin N)) = Finset.univ.val := by
    have hperm : (List.finRange N).Perm (Finset.univ : Finset (Fin N)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange N) (Finset.nodup_toList _)).mpr
        fun j ↦ by simp
    simpa using Multiset.coe_eq_coe.mpr hperm
  have hcoe : ((List.ofFn fun i ↦ -r i : List ℝ) : Multiset ℝ) = (pronyLinearProd r).roots := by
    rw [roots_pronyLinearProd, List.ofFn_eq_map, ← Multiset.map_coe, huniv]
  have hperm : (pronyLinearProd r).sortedRootsDesc.Perm (List.ofFn fun i ↦ -r i) :=
    Multiset.coe_eq_coe.mp (by rw [coe_sortedRootsDesc, hcoe])
  have hpw : (List.ofFn fun i ↦ -r i).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ neg_le_neg (hr hij.le)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_ge_sortedRootsDesc _) hpw

end
/-! ### Explicit oracle-free parameter and relaxation recovery operators -/

section
open Real
/-- Recovers the Prony memory order `N` from a single complex eigenvalue cluster `S₁` of size
`N + 2` via `S₁.card - 2`. -/
def ebmRecoverOrder (S₁ : Multiset ℂ) : ℕ := S₁.card - 2

theorem ebmRecoverOrder_def (S₁ : Multiset ℂ) : ebmRecoverOrder S₁ = S₁.card - 2 := by rfl

@[simp, grind =] theorem ebmRecoverOrder_zero : ebmRecoverOrder 0 = 0 := by rfl

end
section
open Polynomial
/-- Recovers the monic rate-factor product `∏ j, (X + r_j)` from two mode indices `k₁, k₂` and
their complex eigenvalue clusters `S₁, S₂` by dividing the reconstructed polynomial difference by
`X ^ 2` and normalizing by `((2k₁ - 1)⁻² - (2k₂ - 1)⁻²)⁻¹`. -/
noncomputable def ebmRecoverLinearProd (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) : ℝ[X] :=
  C ((((ebmModeFreq k₁) ^ 2)⁻¹ - ((ebmModeFreq k₂) ^ 2)⁻¹)⁻¹) *
    ((ebmPolyFromCluster k₁ S₁ - ebmPolyFromCluster k₂ S₂) /ₘ X ^ 2)

theorem ebmRecoverLinearProd_def (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) :
    ebmRecoverLinearProd k₁ k₂ S₁ S₂ =
      C ((((ebmModeFreq k₁) ^ 2)⁻¹ - ((ebmModeFreq k₂) ^ 2)⁻¹)⁻¹) *
        ((ebmPolyFromCluster k₁ S₁ - ebmPolyFromCluster k₂ S₂) /ₘ X ^ 2) := by rfl

@[simp, grind =] theorem ebmRecoverLinearProd_self (k : ℕ) (S : Multiset ℂ) :
    ebmRecoverLinearProd k k S S = 0 := by simp [ebmRecoverLinearProd_def]

end
section
open Real
/-- Recovers the ascending list of relaxation rates `[r_0, …, r_{N-1}]` by negating the descending
sorted real roots of `ebmRecoverLinearProd k₁ k₂ S₁ S₂`. -/
noncomputable def ebmRecoverRates (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) : List ℝ :=
  (ebmRecoverLinearProd k₁ k₂ S₁ S₂).sortedRootsDesc.map Neg.neg

theorem ebmRecoverRates_def (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) :
    ebmRecoverRates k₁ k₂ S₁ S₂ =
      (ebmRecoverLinearProd k₁ k₂ S₁ S₂).sortedRootsDesc.map Neg.neg := by rfl

@[simp, grind =] theorem ebmRecoverRates_self (k : ℕ) (S : Multiset ℂ) :
    ebmRecoverRates k k S S = [] := by simp [ebmRecoverRates_def]

/-- Recovers the list of coupling weights `[b_0, …, b_{N-1}]` from `(k₁, k₂, S₁, S₂)` by
evaluating the reconstructed polynomial `P₂ = ebmPolyFromCluster k₂ S₂` at each `-r_i` and dividing
`-P₂(-r_i)` by `∏_{j ≠ i} (-r_i + r_j)`. -/
noncomputable def ebmRecoverCouplings (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) : List ℝ :=
  let rs := ebmRecoverRates k₁ k₂ S₁ S₂
  let P₂ := ebmPolyFromCluster k₂ S₂
  List.ofFn fun idx : Fin rs.length ↦
    -P₂.eval (-rs[idx.val]) / ((rs.eraseIdx idx.val).map fun rj ↦ -rs[idx.val] + rj).prod

theorem ebmRecoverCouplings_def (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) :
    ebmRecoverCouplings k₁ k₂ S₁ S₂ =
      let rs := ebmRecoverRates k₁ k₂ S₁ S₂
      let P₂ := ebmPolyFromCluster k₂ S₂
      List.ofFn fun idx : Fin rs.length ↦
        -P₂.eval (-rs[idx.val]) / ((rs.eraseIdx idx.val).map fun rj ↦ -rs[idx.val] + rj).prod := by
  rfl

@[simp, grind =] theorem length_ebmRecoverCouplings (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) :
    (ebmRecoverCouplings k₁ k₂ S₁ S₂).length = (ebmRecoverRates k₁ k₂ S₁ S₂).length := by
  simp [ebmRecoverCouplings_def]

@[simp, grind =] theorem ebmRecoverCouplings_self (k : ℕ) (S : Multiset ℂ) :
    ebmRecoverCouplings k k S S = [] := by simp [ebmRecoverCouplings_def]

/-- Recovers the instantaneous modulus `D` as the degree-`ebmRecoverOrder S₁` coefficient of the
reconstructed limit polynomial `ebmPolyFromCluster k₂ S₂ - (2k₂ - 1)⁻² X² ebmRecoverLinearProd`. -/
noncomputable def ebmRecoverModulus (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) : ℝ :=
  (ebmPolyFromCluster k₂ S₂ -
      Polynomial.C (((ebmModeFreq k₂) ^ 2)⁻¹) *
        (Polynomial.X ^ 2 * ebmRecoverLinearProd k₁ k₂ S₁ S₂)).coeff
    (ebmRecoverOrder S₁)

theorem ebmRecoverModulus_def (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) :
    ebmRecoverModulus k₁ k₂ S₁ S₂ =
      (ebmPolyFromCluster k₂ S₂ -
          Polynomial.C (((ebmModeFreq k₂) ^ 2)⁻¹) *
            (Polynomial.X ^ 2 * ebmRecoverLinearProd k₁ k₂ S₁ S₂)).coeff
        (ebmRecoverOrder S₁) := by rfl

/-- Recovers the Prony-series relaxation kernel `G(t) = ∑ i, (b_i / r_i) exp(-r_i t)` at time `t`
by zipping the recovered couplings and rates lists. -/
noncomputable def ebmRecoverRelaxation (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) (t : ℝ) : ℝ :=
  ((ebmRecoverCouplings k₁ k₂ S₁ S₂).zipWith
    (fun bi ri ↦ (bi / ri) * Real.exp (-(ri * t)))
    (ebmRecoverRates k₁ k₂ S₁ S₂)).sum

theorem ebmRecoverRelaxation_def (k₁ k₂ : ℕ) (S₁ S₂ : Multiset ℂ) (t : ℝ) :
    ebmRecoverRelaxation k₁ k₂ S₁ S₂ t =
      ((ebmRecoverCouplings k₁ k₂ S₁ S₂).zipWith
        (fun bi ri ↦ (bi / ri) * Real.exp (-(ri * t)))
        (ebmRecoverRates k₁ k₂ S₁ S₂)).sum := by rfl

@[simp, grind =] theorem ebmRecoverRelaxation_self (k : ℕ) (S : Multiset ℂ) (t : ℝ) :
    ebmRecoverRelaxation k k S S t = 0 := by simp [ebmRecoverRelaxation_def]

/-! ### Exact left-inverse parameter recovery from two eigenvalue clusters -/

/-- For `k₁ ≥ 1`, `ebmRecoverOrder` recovers the exact Prony memory order `N` from the mode-`k₁`
eigenvalue cluster. -/
theorem ebmRecoverOrder_ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) :
    ebmRecoverOrder (ebmEigenvalueCluster D r b k₁) = N := by
  rw [ebmRecoverOrder_def, card_ebmEigenvalueCluster D r b hk₁, Nat.add_sub_cancel]

end
section
open Polynomial
/-- For `k₁, k₂ ≥ 1` with `k₁ ≠ k₂`, `ebmRecoverLinearProd` recovers `pronyLinearProd r` exactly
from the two eigenvalue clusters. -/
theorem ebmRecoverLinearProd_ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    ebmRecoverLinearProd k₁ k₂
        (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂) =
      pronyLinearProd r := by
  let δ : ℝ := ((ebmModeFreq k₁) ^ 2)⁻¹ - ((ebmModeFreq k₂) ^ 2)⁻¹
  have hδ : δ ≠ 0 := inv_ebmModeFreq_sq_sub_ne_zero hk₁ hk₂ hne
  rw [ebmRecoverLinearProd_def, ebmPolyFromCluster_ebmEigenvalueCluster D r b hk₁,
    ebmPolyFromCluster_ebmEigenvalueCluster D r b hk₂, ebmCharPoly_sub_ebmCharPoly,
    show C δ * (X ^ 2 * pronyLinearProd r) = X ^ 2 * (C δ * pronyLinearProd r) by ring,
    mul_divByMonic_cancel_left (C δ * pronyLinearProd r) (monic_X_pow 2),
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ hδ, C_1, one_mul]

end
section
open Real
/-- For strictly increasing rates `StrictMono r` and distinct modes `k₁, k₂ ≥ 1` (`k₁ ≠ k₂`),
`ebmRecoverRates` recovers `List.ofFn r` in exact ascending index order. -/
theorem ebmRecoverRates_ebmEigenvalueCluster (D : ℝ) {N : ℕ} {r : Fin N → ℝ}
    (hr : StrictMono r) (b : Fin N → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    ebmRecoverRates k₁ k₂
        (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂) =
      List.ofFn r := by
  rw [ebmRecoverRates_def,
    ebmRecoverLinearProd_ebmEigenvalueCluster D r b hk₁ hk₂ hne,
    sortedRootsDesc_pronyLinearProd hr.monotone]
  ext i a
  simp

private lemma prod_eraseIdx_ofFn_eq {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    (((List.ofFn r).eraseIdx i.val).map fun rj ↦ -r i + rj).prod =
      ∏ j ∈ Finset.univ.erase i, (-r i + r j) := by
  have herase_map : (List.ofFn r).eraseIdx i.val = ((List.finRange N).eraseIdx i.val).map r := by
    rw [List.ofFn_eq_map, List.eraseIdx_map]
  have hnd : ((List.finRange N).eraseIdx i.val).Nodup :=
    (List.nodup_finRange N).eraseIdx i.val
  have hperm : ((List.finRange N).eraseIdx i.val).Perm (Finset.univ.erase i).toList := by
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun j ↦ ?_
    rw [Finset.mem_toList, Finset.mem_erase, List.mem_eraseIdx_iff_getElem]
    simp only [List.length_finRange, List.getElem_finRange, Finset.mem_univ, and_true]
    exact ⟨fun ⟨k, hk, hne, hkj⟩ ↦ fun hji ↦ hne (by subst hji; simpa [Fin.ext_iff] using hkj),
      fun hji ↦ ⟨j.val, j.isLt, fun hval ↦ hji (Fin.ext hval), by simp⟩⟩
  rw [herase_map, List.map_map]
  have hprod := (hperm.map (fun j : Fin N ↦ -r i + r j)).prod_eq
  simpa [Function.comp_def] using hprod

/-- For strictly increasing rates `StrictMono r` and distinct modes `k₁, k₂ ≥ 1` (`k₁ ≠ k₂`),
`ebmRecoverCouplings` recovers `List.ofFn b` in exact index order. -/
theorem ebmRecoverCouplings_ebmEigenvalueCluster (D : ℝ) {N : ℕ} {r : Fin N → ℝ}
    (hr : StrictMono r) (b : Fin N → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    ebmRecoverCouplings k₁ k₂
        (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂) =
      List.ofFn b := by
  have hrs := ebmRecoverRates_ebmEigenvalueCluster D hr b hk₁ hk₂ hne
  have hP₂ := ebmPolyFromCluster_ebmEigenvalueCluster D r b hk₂
  refine List.ext_getElem (by simp [hrs]) fun m hm₁ hm₂ ↦ ?_
  let idx : Fin N := ⟨m, by simpa using hm₂⟩
  have hget_rs : (ebmRecoverRates k₁ k₂ (ebmEigenvalueCluster D r b k₁)
      (ebmEigenvalueCluster D r b k₂))[m]'
        (by simpa [length_ebmRecoverCouplings] using hm₁) = r idx := by
    simp [hrs, idx]
  have hprod_ne : (∏ j ∈ Finset.univ.erase idx, (-r idx + r j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj hsum ↦
      (Finset.mem_erase.mp hj).1 (hr.injective (by linarith))
  simp only [ebmRecoverCouplings_def, List.getElem_ofFn]
  rw [hget_rs, hP₂, eval_ebmCharPoly_neg_rate, neg_mul, neg_neg,
    show (ebmRecoverRates k₁ k₂ (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂)).eraseIdx m =
      (List.ofFn r).eraseIdx idx.val by rw [hrs],
    prod_eraseIdx_ofFn_eq r idx, mul_div_cancel_right₀ (b idx) hprod_ne]

/-- For distinct modes `k₁, k₂ ≥ 1` (`k₁ ≠ k₂`), `ebmRecoverModulus` recovers the exact
instantaneous modulus `D` (without sign or coupling restrictions). -/
theorem ebmRecoverModulus_ebmEigenvalueCluster (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    ebmRecoverModulus k₁ k₂
        (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂) = D := by
  rw [ebmRecoverModulus_def, ebmRecoverOrder_ebmEigenvalueCluster D r b hk₁,
    ebmPolyFromCluster_ebmEigenvalueCluster D r b hk₂,
    ebmRecoverLinearProd_ebmEigenvalueCluster D r b hk₁ hk₂ hne,
    ebmCharPoly_eq_ebmLimitPoly_add D r b k₂, add_sub_cancel_right,
    coeff_ebmLimitPoly_order]

private lemma sum_zipWith_ofFn {N : ℕ} (f : ℝ → ℝ → ℝ) (u v : Fin N → ℝ) :
    ((List.ofFn u).zipWith f (List.ofFn v)).sum = ∑ i : Fin N, f (u i) (v i) := by
  have hzw : (List.ofFn u).zipWith f (List.ofFn v) = List.ofFn fun i ↦ f (u i) (v i) :=
    List.ext_getElem (by simp) fun m hm₁ hm₂ ↦ by simp
  rw [hzw, Fin.sum_ofFn]

/-- For strictly increasing rates `StrictMono r` and distinct modes `k₁, k₂ ≥ 1` (`k₁ ≠ k₂`),
`ebmRecoverRelaxation` recovers the Prony relaxation series `pronySeries (fun i ↦ b i / r i) r`
pointwise at every `t : ℝ`. -/
theorem ebmRecoverRelaxation_ebmEigenvalueCluster (D : ℝ) {N : ℕ} {r : Fin N → ℝ}
    (hr : StrictMono r) (b : Fin N → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) (t : ℝ) :
    ebmRecoverRelaxation k₁ k₂
        (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂) t =
      pronySeries (fun i ↦ b i / r i) r t := by
  rw [ebmRecoverRelaxation_def, ebmRecoverCouplings_ebmEigenvalueCluster D hr b hk₁ hk₂ hne,
    ebmRecoverRates_ebmEigenvalueCluster D hr b hk₁ hk₂ hne, sum_zipWith_ofFn, pronySeries_def]

/-- When `StrictMono r` and `∀ i, r i ≠ 0`, differentiating the reconstructed relaxation function
`ebmRecoverRelaxation` at time `t` recovers `-pronySeries b r t`. -/
theorem hasDerivAt_ebmRecoverRelaxation_ebmEigenvalueCluster (D : ℝ) {N : ℕ} {r : Fin N → ℝ}
    (hr : StrictMono r) (hr0 : ∀ i, r i ≠ 0) (b : Fin N → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) (t : ℝ) :
    HasDerivAt
      (ebmRecoverRelaxation k₁ k₂
        (ebmEigenvalueCluster D r b k₁)
        (ebmEigenvalueCluster D r b k₂))
      (-pronySeries b r t) t := by
  rw [funext (ebmRecoverRelaxation_ebmEigenvalueCluster D hr b hk₁ hk₂ hne)]
  have hmul : (fun i ↦ b i / r i * r i) = b := funext fun i ↦ div_mul_cancel₀ (b i) (hr0 i)
  simpa only [hmul] using hasDerivAt_pronySeries (fun i ↦ b i / r i) r t

/-- Constructive two-cluster inverse recovery theorem: for any `D : ℝ`, strictly increasing rates
`r : Fin N → ℝ`, arbitrary couplings `b : Fin N → ℝ`, and distinct spatial mode indices
`k₁, k₂ ≥ 1` (`k₁ ≠ k₂`), the complex eigenvalue clusters at `k₁` and `k₂` constructively determine
`N`, `pronyLinearProd r`, `List.ofFn r`, `List.ofFn b`, `D`, and the Prony relaxation kernel. -/
theorem ebm_inverse_recovery (D : ℝ) {N : ℕ} {r : Fin N → ℝ} (hr : StrictMono r)
    (b : Fin N → ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    let S₁ := ebmEigenvalueCluster D r b k₁
    let S₂ := ebmEigenvalueCluster D r b k₂
    ebmRecoverOrder S₁ = N ∧
      ebmRecoverLinearProd k₁ k₂ S₁ S₂ = pronyLinearProd r ∧
      ebmRecoverRates k₁ k₂ S₁ S₂ = List.ofFn r ∧
      ebmRecoverCouplings k₁ k₂ S₁ S₂ = List.ofFn b ∧
      ebmRecoverModulus k₁ k₂ S₁ S₂ = D ∧
      ∀ t : ℝ, ebmRecoverRelaxation k₁ k₂ S₁ S₂ t = pronySeries (fun i ↦ b i / r i) r t :=
  ⟨ebmRecoverOrder_ebmEigenvalueCluster D r b hk₁,
    ebmRecoverLinearProd_ebmEigenvalueCluster D r b hk₁ hk₂ hne,
    ebmRecoverRates_ebmEigenvalueCluster D hr b hk₁ hk₂ hne,
    ebmRecoverCouplings_ebmEigenvalueCluster D hr b hk₁ hk₂ hne,
    ebmRecoverModulus_ebmEigenvalueCluster D r b hk₁ hk₂ hne,
    ebmRecoverRelaxation_ebmEigenvalueCluster D hr b hk₁ hk₂ hne⟩

/-- When `StrictMono r` and `∀ i, r i ≠ 0`, the modulus `ebmRecoverModulus` and relaxation kernel
`ebmRecoverRelaxation` reconstructed from two distinct mode clusters `k₁, k₂ ≥ 1` reproduce the
exact Volterra memory stress-strain operator `D * g t - ∑ i, b i * pronyMemoryIntegral (r i) g t`
for any forcing `g` with `g 0 = 0`. -/
theorem ebm_inverse_recovery_volterra (D : ℝ) {N : ℕ} {r : Fin N → ℝ}
    (hr : StrictMono r) (hr0 : ∀ i, r i ≠ 0) (b : Fin N → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) {g g' : ℝ → ℝ} {t : ℝ}
    (hg0 : g 0 = 0) (hg : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt g (g' τ) τ)
    (hg' : ContinuousOn g' (Set.uIcc 0 t)) :
    let S₁ := ebmEigenvalueCluster D r b k₁
    let S₂ := ebmEigenvalueCluster D r b k₂
    (ebmRecoverModulus k₁ k₂ S₁ S₂ - ebmRecoverRelaxation k₁ k₂ S₁ S₂ 0) * g t +
        ∫ τ in (0 : ℝ)..t, ebmRecoverRelaxation k₁ k₂ S₁ S₂ (t - τ) * g' τ =
      D * g t - ∑ i, b i * pronyMemoryIntegral (r i) g t := by
  dsimp only
  rw [ebmRecoverModulus_ebmEigenvalueCluster D r b hk₁ hk₂ hne,
    funext (ebmRecoverRelaxation_ebmEigenvalueCluster D hr b hk₁ hk₂ hne),
    pronySeries_div_zero_eq_pronyZeroModulus]
  exact ebm_motion1_eq_motion2 D b hr0 hg0 hg hg'

end
/-! ### Two-cluster spectral uniqueness and multiplicity-free eigenvalue-set uniqueness -/

section
open Matrix
/-- Two-cluster spectral uniqueness across arbitrary memory orders `N₁, N₂`: if two EBM parameter
systems with strictly increasing rate vectors share the same complex eigenvalue clusters at two
distinct spatial modes `k₁, k₂ ≥ 1`, then `N₁ = N₂`, `D₁ = D₂`, their rate and coupling vectors
coincide, and their Prony relaxation kernels are identical. -/
theorem ebmEigenvalueCluster_two_modes_unique {D₁ D₂ : ℝ} {N₁ N₂ : ℕ}
    {r₁ b₁ : Fin N₁ → ℝ} {r₂ b₂ : Fin N₂ → ℝ}
    (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂)
    (hS₁ : ebmEigenvalueCluster D₁ r₁ b₁ k₁ = ebmEigenvalueCluster D₂ r₂ b₂ k₁)
    (hS₂ : ebmEigenvalueCluster D₁ r₁ b₁ k₂ = ebmEigenvalueCluster D₂ r₂ b₂ k₂) :
    ∃ hN : N₁ = N₂,
      D₁ = D₂ ∧
        (∀ i : Fin N₁, r₁ i = r₂ (Fin.cast hN i)) ∧
        (∀ i : Fin N₁, b₁ i = b₂ (Fin.cast hN i)) ∧
        pronyZeroModulus r₁ b₁ = pronyZeroModulus r₂ b₂ ∧
        pronySeries (fun i ↦ b₁ i / r₁ i) r₁ =
          pronySeries (fun i ↦ b₂ i / r₂ i) r₂ := by
  have hN : N₁ = N₂ := by
    rw [← ebmRecoverOrder_ebmEigenvalueCluster D₁ r₁ b₁ hk₁, hS₁,
      ebmRecoverOrder_ebmEigenvalueCluster D₂ r₂ b₂ hk₁]
  subst hN
  have hD : D₁ = D₂ := by
    rw [← ebmRecoverModulus_ebmEigenvalueCluster D₁ r₁ b₁ hk₁ hk₂ hne, hS₁, hS₂,
      ebmRecoverModulus_ebmEigenvalueCluster D₂ r₂ b₂ hk₁ hk₂ hne]
  have hr_list : List.ofFn r₁ = List.ofFn r₂ := by
    rw [← ebmRecoverRates_ebmEigenvalueCluster D₁ hr₁ b₁ hk₁ hk₂ hne, hS₁, hS₂,
      ebmRecoverRates_ebmEigenvalueCluster D₂ hr₂ b₂ hk₁ hk₂ hne]
  have hb_list : List.ofFn b₁ = List.ofFn b₂ := by
    rw [← ebmRecoverCouplings_ebmEigenvalueCluster D₁ hr₁ b₁ hk₁ hk₂ hne, hS₁, hS₂,
      ebmRecoverCouplings_ebmEigenvalueCluster D₂ hr₂ b₂ hk₁ hk₂ hne]
  have hr_eq : r₁ = r₂ := List.ofFn_injective hr_list
  have hb_eq : b₁ = b₂ := List.ofFn_injective hb_list
  exact ⟨rfl, hD, fun i ↦ congr_fun hr_eq i, fun i ↦ congr_fun hb_eq i,
    by rw [hr_eq, hb_eq], by rw [hr_eq, hb_eq]⟩

/-- Fixed-order two-cluster spectral characterization: for `StrictMono r₁`, `StrictMono r₂`, and
distinct spatial modes `k₁, k₂ ≥ 1`, equality of the two complex eigenvalue clusters is equivalent
to exact parameter equality `D₁ = D₂ ∧ r₁ = r₂ ∧ b₁ = b₂`. -/
theorem ebmEigenvalueCluster_two_modes_eq_iff {D₁ D₂ : ℝ} {N : ℕ}
    {r₁ b₁ r₂ b₂ : Fin N → ℝ} (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    (ebmEigenvalueCluster D₁ r₁ b₁ k₁ = ebmEigenvalueCluster D₂ r₂ b₂ k₁ ∧
        ebmEigenvalueCluster D₁ r₁ b₁ k₂ = ebmEigenvalueCluster D₂ r₂ b₂ k₂) ↔
      (D₁ = D₂ ∧ r₁ = r₂ ∧ b₁ = b₂) := by
  refine ⟨fun ⟨hS₁, hS₂⟩ ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨_, hD, hr_i, hb_i, _, _⟩ :=
    ebmEigenvalueCluster_two_modes_unique hr₁ hr₂ hk₁ hk₂ hne hS₁ hS₂
  exact ⟨hD, funext hr_i, funext hb_i⟩

/-- Complex eigenvalue set (spectrum without multiplicity) of the reduced `(N + 2) × (N + 2)`
matrix `ebmReducedMatrix D r b k`. -/
def ebmEigenvalueSet (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : Set ℂ :=
  {z : ℂ | ∃ v : (Fin 2 ⊕ Fin N) → ℂ, v ≠ 0 ∧
    ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec v = z • v}

theorem ebmEigenvalueSet_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmEigenvalueSet D r b k =
      {z : ℂ | ∃ v : (Fin 2 ⊕ Fin N) → ℂ, v ≠ 0 ∧
        ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec v = z • v} := by rfl

@[simp, grind =]
theorem mem_ebmEigenvalueSet_iff (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (z : ℂ) :
    z ∈ ebmEigenvalueSet D r b k ↔
      ∃ v : (Fin 2 ⊕ Fin N) → ℂ, v ≠ 0 ∧
        ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec v = z • v :=
  Iff.rfl

/-- Under `k ≥ 1`, injective `r`, and nonzero couplings `b_i ≠ 0`, `z ∈ ebmEigenvalueSet D r b k`
if and only if `aeval z (ebmCharPoly D r b k) = 0`. -/
theorem mem_ebmEigenvalueSet_iff_aeval_eq_zero (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0) (z : ℂ) :
    z ∈ ebmEigenvalueSet D r b k ↔ Polynomial.aeval z (ebmCharPoly D r b k) = 0 := by
  rw [mem_ebmEigenvalueSet_iff, exists_eigenvector_ebmReducedMatrix_iff D hk hr hb z]

/-- Under `k ≥ 1`, injective `r`, and nonzero couplings `b_i ≠ 0`, membership in
`ebmEigenvalueSet D r b k` coincides with membership in `ebmEigenvalueCluster D r b k`. -/
theorem mem_ebmEigenvalueSet_iff_mem_ebmEigenvalueCluster (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0) (z : ℂ) :
    z ∈ ebmEigenvalueSet D r b k ↔ z ∈ ebmEigenvalueCluster D r b k := by
  rw [mem_ebmEigenvalueSet_iff_aeval_eq_zero D hk hr hb z,
    mem_ebmEigenvalueCluster_iff_aeval_eq_zero D r b hk z]

/-- Under `k ≥ 1`, injective `r`, and `b_i ≠ 0`, the negative relaxation rate `-(r i : ℂ)` is never
an eigenvalue in `ebmEigenvalueSet D r b k`. -/
theorem neg_rate_notMem_ebmEigenvalueSet (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : Function.Injective r) {i : Fin N} (hbi : b i ≠ 0) :
    -(r i : ℂ) ∉ ebmEigenvalueSet D r b k := by
  rintro ⟨v, hv_ne, hv⟩
  let M := (ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)
  have hker : (Matrix.scalar (Fin 2 ⊕ Fin N) (-(r i : ℂ)) - M).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hv]
    ext idx
    simp [Matrix.scalar_apply]
  have heig : M.charpoly.eval (-(r i : ℂ)) = 0 := by
    rw [Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
  have hω : (ebmModeFreq k : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk))
  rw [Matrix.charpoly_map, charpoly_ebmReducedMatrix_eq_C_mul_ebmCharPoly D r b hk,
    Polynomial.eval_map_algebraMap, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap] at heig
  exact aeval_ebmCharPoly_neg_rate_ne_zero D hr k hbi
    ((mul_eq_zero.mp heig).resolve_left (by simpa using hω))

private lemma strictMono_vec2 {a b : ℝ} (hab : a < b) : StrictMono ![a, b] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Positive membership witness on a nontrivial `N = 2` EBM system: `0` belongs to
`ebmEigenvalueSet 2 ![1, 2] ![1, 2] 1` because `D = b_0 / r_0 + b_1 / r_1 = 2` produces a
quasi-static zero mode. -/
theorem zero_mem_ebmEigenvalueSet_two :
    (0 : ℂ) ∈ ebmEigenvalueSet 2 ![1, 2] ![1, 2] 1 := by
  have hr : Function.Injective (![1, 2] : Fin 2 → ℝ) := (strictMono_vec2 (by norm_num)).injective
  have hb : ∀ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  rw [mem_ebmEigenvalueSet_iff_aeval_eq_zero 2 le_rfl hr hb 0, aeval_ebmCharPoly]
  simp [Fin.prod_univ_two, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
  norm_num

/-- Negative membership witness on the same `N = 2` EBM system: `-1 = -r_0` does not belong to
`ebmEigenvalueSet 2 ![1, 2] ![1, 2] 1`. -/
theorem neg_one_notMem_ebmEigenvalueSet_two :
    (-1 : ℂ) ∉ ebmEigenvalueSet 2 ![1, 2] ![1, 2] 1 := by
  have hr : Function.Injective (![1, 2] : Fin 2 → ℝ) := (strictMono_vec2 (by norm_num)).injective
  have hb0 : (![1, 2] : Fin 2 → ℝ) 0 ≠ 0 := by norm_num
  simpa using neg_rate_notMem_ebmEigenvalueSet 2 le_rfl hr hb0

private lemma multiset_eq_of_nodup_mem_iff {α : Type*} {s t : Multiset α}
    (hs : s.Nodup) (ht : t.Nodup) (hmem : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  classical
  refine Multiset.ext.mpr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [Multiset.count_eq_one_of_mem hs hx, Multiset.count_eq_one_of_mem ht ((hmem x).mp hx)]
  · have hxt : x ∉ t := fun h ↦ hx ((hmem x).mpr h)
    rw [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero_of_notMem hxt]

/-- Multiplicity-free eigenvalue-set uniqueness across arbitrary orders `N₁, N₂`: when both EBM
systems have strictly increasing rates, nonzero couplings, and simple eigenvalue clusters (`Nodup`)
at two distinct spatial modes `k₁, k₂ ≥ 1`, equality of the bare eigenvalue sets `ebmEigenvalueSet`
at `k₁` and `k₂` uniquely determines `N₁ = N₂`, `D₁ = D₂`, `r`, `b`, and `pronySeries`. -/
theorem ebmEigenvalueSet_two_modes_unique {D₁ D₂ : ℝ} {N₁ N₂ : ℕ}
    {r₁ b₁ : Fin N₁ → ℝ} {r₂ b₂ : Fin N₂ → ℝ}
    (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂)
    (hb₁ : ∀ i, b₁ i ≠ 0) (hb₂ : ∀ i, b₂ i ≠ 0)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂)
    (hnd₁₁ : (ebmEigenvalueCluster D₁ r₁ b₁ k₁).Nodup)
    (hnd₂₁ : (ebmEigenvalueCluster D₂ r₂ b₂ k₁).Nodup)
    (hnd₁₂ : (ebmEigenvalueCluster D₁ r₁ b₁ k₂).Nodup)
    (hnd₂₂ : (ebmEigenvalueCluster D₂ r₂ b₂ k₂).Nodup)
    (hE₁ : ebmEigenvalueSet D₁ r₁ b₁ k₁ = ebmEigenvalueSet D₂ r₂ b₂ k₁)
    (hE₂ : ebmEigenvalueSet D₁ r₁ b₁ k₂ = ebmEigenvalueSet D₂ r₂ b₂ k₂) :
    ∃ hN : N₁ = N₂,
      D₁ = D₂ ∧
        (∀ i : Fin N₁, r₁ i = r₂ (Fin.cast hN i)) ∧
        (∀ i : Fin N₁, b₁ i = b₂ (Fin.cast hN i)) ∧
        pronyZeroModulus r₁ b₁ = pronyZeroModulus r₂ b₂ ∧
        pronySeries (fun i ↦ b₁ i / r₁ i) r₁ =
          pronySeries (fun i ↦ b₂ i / r₂ i) r₂ := by
  have hS₁ : ebmEigenvalueCluster D₁ r₁ b₁ k₁ = ebmEigenvalueCluster D₂ r₂ b₂ k₁ :=
    multiset_eq_of_nodup_mem_iff hnd₁₁ hnd₂₁ fun z ↦ by
      rw [← mem_ebmEigenvalueSet_iff_mem_ebmEigenvalueCluster D₁ hk₁ hr₁.injective hb₁ z, hE₁,
        mem_ebmEigenvalueSet_iff_mem_ebmEigenvalueCluster D₂ hk₁ hr₂.injective hb₂ z]
  have hS₂ : ebmEigenvalueCluster D₁ r₁ b₁ k₂ = ebmEigenvalueCluster D₂ r₂ b₂ k₂ :=
    multiset_eq_of_nodup_mem_iff hnd₁₂ hnd₂₂ fun z ↦ by
      rw [← mem_ebmEigenvalueSet_iff_mem_ebmEigenvalueCluster D₁ hk₂ hr₁.injective hb₁ z, hE₂,
        mem_ebmEigenvalueSet_iff_mem_ebmEigenvalueCluster D₂ hk₂ hr₂.injective hb₂ z]
  exact ebmEigenvalueCluster_two_modes_unique hr₁ hr₂ hk₁ hk₂ hne hS₁ hS₂

/-- Fixed-order multiplicity-free eigenvalue-set characterization: under `StrictMono` rates,
nonzero couplings, and simple clusters (`Nodup`) at two distinct spatial modes `k₁, k₂ ≥ 1`,
equality of the bare eigenvalue sets at `k₁` and `k₂` is equivalent to
`D₁ = D₂ ∧ r₁ = r₂ ∧ b₁ = b₂`. -/
theorem ebmEigenvalueSet_two_modes_eq_iff {D₁ D₂ : ℝ} {N : ℕ}
    {r₁ b₁ r₂ b₂ : Fin N → ℝ} (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂)
    (hb₁ : ∀ i, b₁ i ≠ 0) (hb₂ : ∀ i, b₂ i ≠ 0)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂)
    (hnd₁₁ : (ebmEigenvalueCluster D₁ r₁ b₁ k₁).Nodup)
    (hnd₂₁ : (ebmEigenvalueCluster D₂ r₂ b₂ k₁).Nodup)
    (hnd₁₂ : (ebmEigenvalueCluster D₁ r₁ b₁ k₂).Nodup)
    (hnd₂₂ : (ebmEigenvalueCluster D₂ r₂ b₂ k₂).Nodup) :
    (ebmEigenvalueSet D₁ r₁ b₁ k₁ = ebmEigenvalueSet D₂ r₂ b₂ k₁ ∧
        ebmEigenvalueSet D₁ r₁ b₁ k₂ = ebmEigenvalueSet D₂ r₂ b₂ k₂) ↔
      (D₁ = D₂ ∧ r₁ = r₂ ∧ b₁ = b₂) := by
  refine ⟨fun ⟨hE₁, hE₂⟩ ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨_, hD, hr_i, hb_i, _, _⟩ :=
    ebmEigenvalueSet_two_modes_unique hr₁ hr₂ hb₁ hb₂ hk₁ hk₂ hne
      hnd₁₁ hnd₂₁ hnd₁₂ hnd₂₂ hE₁ hE₂
  exact ⟨hD, funext hr_i, funext hb_i⟩

/-! ### Sharpness witness: a single eigenvalue cluster is insufficient -/

/-- Explicit mode-`1` characteristic polynomial collision at `N = 2`: the distinct physically valid
parameter tuples `(33, ![2, 8], ![14 / 3, 616 / 3])` and `(28, ![3, 7], ![7, 153])` both yield
`X ^ 4 + 10 X ^ 3 + 49 X ^ 2 + 120 X + 80` as their mode-`1` characteristic polynomial. -/
theorem ebmCharPoly_single_mode_collision :
    ebmCharPoly 33 ![2, 8] ![14 / 3, 616 / 3] 1 =
      ebmCharPoly 28 ![3, 7] ![7, 153] 1 := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hω : ebmModeFreq 1 = 1 := by rw [ebmModeFreq_def]; norm_num
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_ebmCharPoly, hω, Fin.prod_univ_two, Fin.sum_univ_two, herase0,
    herase1, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Sharpness of the two-cluster hypothesis: there exist two distinct physically admissible `N = 2`
EBM parameter systems with `D > 0`, strictly increasing positive rates `r`, and positive couplings
`b` that have the exact same mode-`1` characteristic polynomial, complex eigenvalue cluster, and
complex eigenvalue set, yet differ in `D`, `r`, `b`, and their zero-time Prony relaxation modulus.
-/
theorem ebm_single_cluster_not_injective :
    ∃ (D₁ D₂ : ℝ) (r₁ b₁ r₂ b₂ : Fin 2 → ℝ),
      0 < D₁ ∧ 0 < D₂ ∧
        StrictMono r₁ ∧ StrictMono r₂ ∧
        (∀ i, 0 < r₁ i) ∧ (∀ i, 0 < r₂ i) ∧
        (∀ i, 0 < b₁ i) ∧ (∀ i, 0 < b₂ i) ∧
        ebmCharPoly D₁ r₁ b₁ 1 = ebmCharPoly D₂ r₂ b₂ 1 ∧
        ebmEigenvalueCluster D₁ r₁ b₁ 1 = ebmEigenvalueCluster D₂ r₂ b₂ 1 ∧
        ebmEigenvalueSet D₁ r₁ b₁ 1 = ebmEigenvalueSet D₂ r₂ b₂ 1 ∧
        D₁ ≠ D₂ ∧ r₁ ≠ r₂ ∧ b₁ ≠ b₂ ∧
        pronySeries (fun i ↦ b₁ i / r₁ i) r₁ 0 ≠
          pronySeries (fun i ↦ b₂ i / r₂ i) r₂ 0 := by
  let D₁ : ℝ := 33
  let D₂ : ℝ := 28
  let r₁ : Fin 2 → ℝ := ![2, 8]
  let b₁ : Fin 2 → ℝ := ![14 / 3, 616 / 3]
  let r₂ : Fin 2 → ℝ := ![3, 7]
  let b₂ : Fin 2 → ℝ := ![7, 153]
  have hr₁ : StrictMono r₁ := strictMono_vec2 (by norm_num)
  have hr₂ : StrictMono r₂ := strictMono_vec2 (by norm_num)
  have hb₁_pos : ∀ i, 0 < b₁ i := fun i ↦ by fin_cases i <;> norm_num [b₁]
  have hb₂_pos : ∀ i, 0 < b₂ i := fun i ↦ by fin_cases i <;> norm_num [b₂]
  have hpoly : ebmCharPoly D₁ r₁ b₁ 1 = ebmCharPoly D₂ r₂ b₂ 1 :=
    ebmCharPoly_single_mode_collision
  have hclus : ebmEigenvalueCluster D₁ r₁ b₁ 1 = ebmEigenvalueCluster D₂ r₂ b₂ 1 := by
    rw [ebmEigenvalueCluster_eq_roots_map_ebmCharPoly D₁ r₁ b₁ le_rfl,
      ebmEigenvalueCluster_eq_roots_map_ebmCharPoly D₂ r₂ b₂ le_rfl, hpoly]
  have hset : ebmEigenvalueSet D₁ r₁ b₁ 1 = ebmEigenvalueSet D₂ r₂ b₂ 1 := by
    ext z
    rw [mem_ebmEigenvalueSet_iff_aeval_eq_zero D₁ le_rfl hr₁.injective (fun i ↦ (hb₁_pos i).ne') z,
      mem_ebmEigenvalueSet_iff_aeval_eq_zero D₂ le_rfl hr₂.injective (fun i ↦ (hb₂_pos i).ne') z,
      hpoly]
  refine ⟨D₁, D₂, r₁, b₁, r₂, b₂, by norm_num [D₁], by norm_num [D₂], hr₁, hr₂,
    fun i ↦ by fin_cases i <;> norm_num [r₁],
    fun i ↦ by fin_cases i <;> norm_num [r₂],
    hb₁_pos, hb₂_pos, hpoly, hclus, hset, by norm_num [D₁, D₂],
    fun hr_eq ↦ by have h0 := congr_fun hr_eq 0; norm_num [r₁, r₂] at h0,
    fun hb_eq ↦ by have h0 := congr_fun hb_eq 0; norm_num [b₁, b₂] at h0, ?_⟩
  rw [pronySeries_zero, pronySeries_zero, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [r₁, b₁, r₂, b₂]

end
end Papers.arxiv_2509_16714

end
