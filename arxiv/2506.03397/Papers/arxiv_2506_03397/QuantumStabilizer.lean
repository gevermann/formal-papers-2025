module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03397.SeparatedCurves
public import Papers.arxiv_2506_03397.AlgebraicGeometryCodes
public import Papers.arxiv_2506_03397.GoppaCodes
public import Papers.arxiv_2506_03397.OnePointGoppaCodes
public import Papers.arxiv_2506_03397.SymplecticStabilizer
public import Papers.arxiv_2506_03397.GreedyRLDecoder
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Section 4 Parameter Formulas, Frobenius Obstruction, and Symplectic Parity-Check Matrix Bridge

This module complements `Papers.«arxiv-2506.03397».SymplecticStabilizer` (which formalizes
Lemma 4.1 via the genuine symplectic phase-space carrier `SymplecticStabilizerCode` and the
unitary multi-qudit Weyl–Heisenberg Pauli bridge) by providing:

1. Galois/Euclidean dual distance bridges (`galoisDual_refl`,
   `hammingMinDist_galoisDual_eq_hammingMinDist_euclideanDual`);
2. Classical one-point Goppa dimension and dual designed-distance formulas for
   $\mathcal{X} : y^q + y = x^{q - 1}$, the finite-field obstruction to an involutive $q$-power
   Frobenius automorphism (`pow_sq_eq_self_of_involutive_frobenius`), and arithmetic parameter
   checks for Examples 4.3 ($q = 3$, $7 \le r \le 9$) and 4.4 ($q = 5$, $18 \le r \le 22$,
   including the lower-bound discrepancy $18 \le r \le 22 < 5^2 - 2 = 23$);
3. The $X$-sector stabilizer parity-check matrix bridge (`IsXStabilizerParityCheckMatrix`)
   connecting `SymplecticStabilizerCode` directly to `GreedyRLDecoder`.

## Main declarations

* `Papers.«arxiv-2506.03397».galoisDual_refl`,
  `Papers.«arxiv-2506.03397».hammingMinDist_galoisDual_eq_hammingMinDist_euclideanDual`:
  identification of the identity-automorphism Galois dual with the Euclidean dual and Hamming
  isometry invariance of the dual minimum distance across all ring automorphisms $\sigma$.
* `IsSubHermitianCoordinates.two_mul_finrank_subHermitianOnePointCode_of_nonspecial`,
  `IsSubHermitianCoordinates.card_sub_two_mul_finrank_subHermitianOnePointCode_eq`,
  `IsSubHermitianCoordinates.add_two_mul_sub_sq_le_hammingMinDist_euclideanDual`,
  `Papers.«arxiv-2506.03397».pow_sq_eq_self_of_involutive_frobenius`:
  one-point Goppa code parameter bounds and the finite-field involutive Frobenius obstruction
  $a^{q^2} = a$.
* `Papers.«arxiv-2506.03397».subHermitianQuantumParameters`,
  `Papers.«arxiv-2506.03397».example43_range_bounds`,
  `Papers.«arxiv-2506.03397».example43_qutrit_codes`,
  `Papers.«arxiv-2506.03397».example44_range_bounds`,
  `Papers.«arxiv-2506.03397».example44_lower_bound_discrepancy`,
  `Papers.«arxiv-2506.03397».example44_ququint_codes`:
  parameter triple evaluations for $q = 3$ ($7 \le r \le 9$) and $q = 5$ ($18 \le r \le 22$).
* `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.xStabilizer`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.xNormalizer`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.IsXStabilizerParityCheckMatrix`,
  `SymplecticStabilizerCode.isXStabilizerParityCheckMatrix_iff_isParityCheckMatrix`,
  `SymplecticStabilizerCode.rlOnGreedyDecode_eq_neg_of_lt_pureDistance`:
  $X$-sector stabilizer parity-check matrix bridge on `SymplecticStabilizerCode` for
  `GreedyRLDecoder` (instantiated on the genuine `ZMod 3` $[[27, 13, 4]]_3$ stabilizer code in
  `Papers.«arxiv-2506.03397».QutritCode27`).

## Source correspondence

* `new.tex`, Section 4 (`\label{sec:quantum}`, lines 276–324):
  * Lemma 4.1 (`\label{4.1}`, lines 279–281): formalized on `SymplecticStabilizerCode` in
    `Papers.«arxiv-2506.03397».SymplecticStabilizer`
    (`exists_symplecticStabilizerCode_of_isHermitianSelfOrthogonal`,
    `exists_symplecticStabilizerCode_of_paperLib_isHermitianSelfOrthogonal`,
    `exists_symplecticStabilizerCode_of_euclideanSelfOrthogonal`).
  * Theorem 4.2 (`\label{qcode}`, lines 285–293) and Examples 4.3–4.4 (lines 295–323):
    the sub-Hermitian $q$-ary quantum code derivation over $\mathbb{F}_{q^2}$ depends on two
    refuted Section 3 premises (proved false in `Papers.«arxiv-2506.03397».SubHermitianRefutations`)
    and is omitted; the sound classical AG parameter identities, Frobenius obstruction
    `pow_sq_eq_self_of_involutive_frobenius`, arithmetic parameter evaluations
    (`example43_qutrit_codes`, `example44_ququint_codes`), and Example 4.4 lower-bound discrepancy
    (`example44_lower_bound_discrepancy`) are proved here, while a genuine finite-field `ZMod 3`
    $[[27, 13, 4]]_3$ stabilizer code is constructed in `Papers.«arxiv-2506.03397».QutritCode27`.
* Section 5, Subsections 5.1 & 5.4 (lines 329, 365–374):
  `SymplecticStabilizerCode.IsXStabilizerParityCheckMatrix`,
  `SymplecticStabilizerCode.isXStabilizerParityCheckMatrix_iff_isParityCheckMatrix`,
  `SymplecticStabilizerCode.rlOnGreedyDecode_eq_neg_of_lt_pureDistance` (and
  `Papers.«arxiv-2506.03397».QutritCode27`).

-/

public section

open TauCeti TauCeti.AlgebraicGeometry Matrix

namespace Papers.arxiv_2506_03397

/-! ### Part 1: Galois/Euclidean Dual Bridge -/

section GaloisDualBridge

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- For the identity ring automorphism `RingEquiv.refl R`, the Galois dual coincides with the
standard Euclidean dual `Submodule.euclideanDual`. -/
theorem galoisDual_refl (C : Submodule R (ι → R)) :
    RingEquiv.galoisDual (RingEquiv.refl R) C = Submodule.euclideanDual C := by
  ext y
  simp [RingEquiv.mem_galoisDual, Submodule.mem_euclideanDual, dotProduct]

/-- A word `y` lies in `RingEquiv.galoisDual σ C` if and only if its coordinatewise image
`fun i ↦ σ (y i)` lies in `Submodule.euclideanDual C`. -/
theorem mem_galoisDual_iff_comp_mem_euclideanDual (σ : R ≃+* R) (C : Submodule R (ι → R))
    (y : ι → R) :
    y ∈ RingEquiv.galoisDual σ C ↔ (fun i ↦ σ (y i)) ∈ Submodule.euclideanDual C := by
  simp [RingEquiv.mem_galoisDual, Submodule.mem_euclideanDual, dotProduct]

/-- Applying a ring automorphism `σ` coordinatewise maps `RingEquiv.galoisDual σ C` bijectively onto
`Submodule.euclideanDual C`. -/
theorem image_comp_galoisDual_eq_euclideanDual (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    (fun (y : ι → R) (i : ι) ↦ σ (y i)) '' (RingEquiv.galoisDual σ C : Set (ι → R)) =
      (Submodule.euclideanDual C : Set (ι → R)) := by
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, mem_galoisDual_iff_comp_mem_euclideanDual]
  refine ⟨?_, fun hz ↦ ⟨fun i ↦ σ.symm (z i), ?_, funext fun i ↦ σ.apply_symm_apply (z i)⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · simpa [σ.apply_symm_apply] using hz

/-- Coordinatewise application of a ring automorphism `σ` preserves Hamming distance. -/
private theorem hammingDist_comp_ringEquiv [DecidableEq R] (σ : R ≃+* R) (x y : ι → R) :
    hammingDist (fun i ↦ σ (x i)) (fun i ↦ σ (y i)) = hammingDist x y := by
  simp only [hammingDist, σ.injective.ne_iff]

/-- The minimum Hamming distance of `RingEquiv.galoisDual σ C` equals the minimum Hamming distance
of the Euclidean dual `Submodule.euclideanDual C` for every ring automorphism `σ`. -/
theorem hammingMinDist_galoisDual_eq_hammingMinDist_euclideanDual [DecidableEq R]
    (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    Set.hammingMinDist (RingEquiv.galoisDual σ C : Set (ι → R)) =
      Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → R)) := by
  rw [← image_comp_galoisDual_eq_euclideanDual σ C]
  exact (Set.hammingMinDist_image (fun (y : ι → R) (i : ι) ↦ σ (y i))
    (fun x _ y _ _ ↦ hammingDist_comp_ringEquiv σ x y)).symm

end GaloisDualBridge

/-! ### Part 2: Sub-Hermitian Goppa Parameter Formulas & Frobenius Obstruction -/

section SubHermitianQuantumParameters

/-- For $q \ge 2$, any integer $r \ge q^2 - 2$ lies in the nonspecial degree range
$r > q^2 - 3q = 2g - 2$. -/
theorem sq_sub_three_mul_lt_of_sq_sub_two_le {q : ℕ} (hq : 2 ≤ q) {r : ℤ}
    (hr : (q : ℤ) ^ 2 - 2 ≤ r) :
    (q : ℤ) ^ 2 - 3 * q < r := by
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  linarith

/-- For $q \ge 2$, any integer $r \le q^2 + q - 3$ is strictly smaller than $q^3$. -/
theorem lt_cube_of_le_sq_add_sub_three {q : ℕ} (hq : 2 ≤ q) {r : ℤ}
    (hr : r ≤ (q : ℤ) ^ 2 + q - 3) :
    r < (q : ℤ) ^ 3 := by
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have h1 : (0 : ℤ) ≤ (q : ℤ) - 2 := by linarith
  have h2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 + (q : ℤ) + 1 := by nlinarith
  have hprod : (0 : ℤ) ≤ ((q : ℤ) - 2) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := mul_nonneg h1 h2
  have hid : ((q : ℤ) - 2) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
      (q : ℤ) ^ 3 - (q : ℤ) ^ 2 - (q : ℤ) - 2 := by ring
  linarith

/-- For $q \ge 2$ and $r \le q^2 + q - 3$, the expression $q^3 + q^2 - 3q - 2r$ is nonnegative. -/
theorem nonneg_cube_add_sq_sub_three_mul_sub_two_mul {q : ℕ} (hq : 2 ≤ q) {r : ℤ}
    (hr : r ≤ (q : ℤ) ^ 2 + q - 3) :
    0 ≤ (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - 3 * q - 2 * r := by
  have h := two_mul_le_cube_add_sq_sub_three_mul hq hr
  linarith

namespace IsSubHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
include h

/-- In the nonspecial range $q^2 - 3q < r < |\iota|$, twice the dimension $k_r = \dim_K C_r$ of the
one-point Goppa code satisfies $2 k_r = 2r - (q^2 - 3q)$. -/
theorem two_mul_finrank_subHermitianOnePointCode_of_nonspecial (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) {r : ℤ}
    (hlow : (q : ℤ) ^ 2 - 3 * q < r) (hhigh : r < Fintype.card ι) :
    2 * (Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) : ℤ) =
      2 * r - ((q : ℤ) ^ 2 - 3 * q) := by
  have hfin := h.finrank_subHermitianOnePointCode_of_nonspecial hq hchar hPinj hP hPne hlow hhigh
  rw [← h.genus_eq hq hchar] at hfin
  have h2g := h.two_mul_genus_sub_two_eq hq hchar
  linarith

/-- For $|\iota| = q^3$ and $q^2 - 3q < r \le q^2 + q - 3$, the classical parameter combination
$|\iota| - 2 k_r$ satisfies $(|\iota| - 2 k_r : \mathbb{Z}) = q^3 + q^2 - 3q - 2r$. -/
theorem card_sub_two_mul_finrank_subHermitianOnePointCode_eq (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) {r : ℤ}
    (hlow : (q : ℤ) ^ 2 - 3 * q < r) (hhigh : r ≤ (q : ℤ) ^ 2 + q - 3) :
    ((Fintype.card ι -
        2 * Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) : ℕ) : ℤ) =
      (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - 3 * q - 2 * r := by
  have hlt : r < Fintype.card ι := by
    rw [hcard, Nat.cast_pow]
    exact lt_cube_of_le_sq_add_sub_three hq hhigh
  have h2k := h.two_mul_finrank_subHermitianOnePointCode_of_nonspecial
    hq hchar hPinj hP hPne hlow hlt
  have hnonneg := nonneg_cube_add_sq_sub_three_mul_sub_two_mul hq hhigh
  have hcardZ : (Fintype.card ι : ℤ) = (q : ℤ) ^ 3 := by rw [hcard, Nat.cast_pow]
  have hleZ : 2 * (Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) : ℤ) ≤
      (Fintype.card ι : ℤ) := by linarith
  have hle : 2 * Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) ≤ Fintype.card ι := by
    exact_mod_cast hleZ
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, h2k, hcardZ]
  ring

/-- For $q \ge 2$, $|\iota| = q^3$, and $q^2 - 3q < r \le q^2 + q - 3$, the Euclidean dual
$C_r^\perp$ of the one-point code $C_r$ is nonzero ($C_r^\perp \neq \perp$). -/
theorem euclideanDual_subHermitianOnePointCode_ne_bot (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) {r : ℤ}
    (hlow : (q : ℤ) ^ 2 - 3 * q < r) (hhigh : r ≤ (q : ℤ) ^ 2 + q - 3) :
    Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) ≠ ⊥ := by
  intro hbot
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (h.subHermitianOnePointCode hq hP hPne r)
  rw [hbot, finrank_bot, add_zero] at hsum
  have hlt : r < Fintype.card ι := by
    rw [hcard, Nat.cast_pow]
    exact lt_cube_of_le_sq_add_sub_three hq hhigh
  have h2k := h.two_mul_finrank_subHermitianOnePointCode_of_nonspecial
    hq hchar hPinj hP hPne hlow hlt
  have hnonneg := nonneg_cube_add_sq_sub_three_mul_sub_two_mul hq hhigh
  rw [hsum, hcard, Nat.cast_pow] at h2k
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hcube : (8 : ℤ) ≤ (q : ℤ) ^ 3 := by nlinarith
  linarith

/-- Dual designed distance bound for the one-point Goppa code $C_r$ on
$\mathcal{X} : y^q + y = x^{q - 1}$: whenever $C_r^\perp \neq \perp$,
$r + 2q - q^2 \le r + 3q - q^2 \le d(C_r^\perp)$. -/
theorem add_two_mul_sub_sq_le_hammingMinDist_euclideanDual [DecidableEq K]
    (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) (r : ℤ)
    (hne : Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) ≠ ⊥) :
    r + 2 * (q : ℤ) - (q : ℤ) ^ 2 ≤ r + 3 * (q : ℤ) - (q : ℤ) ^ 2 ∧
      r + 3 * (q : ℤ) - (q : ℤ) ^ 2 ≤
        (Set.hammingMinDist
          (Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) :
            Set (ι → K)) : ℤ) := by
  refine ⟨by omega, ?_⟩
  rw [h.subHermitianOnePointCode_def hq hP hPne r] at hne ⊢
  have hbound := goppaDualDesignedDistance_le_hammingMinDist_euclideanDual
    (h.isFunctionField hq) (h.isIntegrallyClosedIn hq) hPinj hP
    (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r) hne
  rw [goppaDualDesignedDistance_def, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    h.degree_inftyPlace hq, Nat.cast_one, mul_one] at hbound
  have h2g := h.two_mul_genus_sub_two_eq hq hchar
  linarith

end IsSubHermitianCoordinates

/-- **Finite-field obstruction to involutive $q$-power Frobenius**: if a map $\sigma : K \to K$
satisfies $\sigma(a) = a^q$ for all $a \in K$ and is involutive ($\sigma(\sigma(a)) = a$), then
every element $a \in K$ satisfies $a^{q^2} = a$ (so $|K| \le q^2$, where
$\mathcal{X} : y^q + y = x^{q - 1}$ has strictly fewer than $q^3$ affine rational points by
`card_subHermitianAffinePoints_lt_cube`). -/
theorem pow_sq_eq_self_of_involutive_frobenius {K : Type*} [Monoid K] {q : ℕ}
    {σ : K → K} (hinv : Function.Involutive σ) (hσ : ∀ a : K, σ a = a ^ q) (a : K) :
    a ^ (q ^ 2) = a := by
  rw [sq, pow_mul, ← hσ a, ← hσ (σ a), hinv a]

end SubHermitianQuantumParameters

/-! ### Part 3: Arithmetic Parameter Checks for Examples 4.3 ($q = 3$) and 4.4 ($q = 5$) -/

section ConcreteParameterChecks

/-- The parameter triple $(n, k_{\mathrm{logical}}, d_{\mathrm{designed}}) =
(q^3,\; q^3 + q^2 - 3q - 2r,\; r + 2q - q^2)$ appearing in Section 4. -/
def subHermitianQuantumParameters (q : ℕ) (r : ℤ) : ℤ × ℤ × ℤ :=
  ((q : ℤ) ^ 3, (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - 3 * q - 2 * r, r + 2 * q - (q : ℤ) ^ 2)

/-- Definitional formula for `subHermitianQuantumParameters`. -/
theorem subHermitianQuantumParameters_def (q : ℕ) (r : ℤ) :
    subHermitianQuantumParameters q r =
      ((q : ℤ) ^ 3, (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - 3 * q - 2 * r, r + 2 * q - (q : ℤ) ^ 2) := by
  rfl

/-- For $q = 3$, the parameter formula simplifies to $(27, 27 - 2r, r - 3)$. -/
theorem subHermitianQuantumParameters_three (r : ℤ) :
    subHermitianQuantumParameters 3 r = (27, 27 - 2 * r, r - 3) := by
  simp only [subHermitianQuantumParameters_def, Nat.cast_ofNat, Prod.mk.injEq]
  refine ⟨by norm_num, by ring, by ring⟩

/-- For $q = 3$, the degree range $q^2 - 2 \le r \le q^2 + q - 3$ is exactly $7 \le r \le 9$. -/
theorem example43_range_bounds (r : ℤ) :
    ((3 : ℤ) ^ 2 - 2 ≤ r ∧ r ≤ (3 : ℤ) ^ 2 + 3 - 3) ↔ (7 ≤ r ∧ r ≤ 9) := by
  omega

/-- At $q = 3, r = 7$, `subHermitianQuantumParameters 3 7 = (27, 13, 4)`. -/
@[simp, grind =]
theorem example43_params_r7 :
    subHermitianQuantumParameters 3 7 = (27, 13, 4) := by
  decide

/-- At $q = 3, r = 8$, `subHermitianQuantumParameters 3 8 = (27, 11, 5)`. -/
@[simp, grind =]
theorem example43_params_r8 :
    subHermitianQuantumParameters 3 8 = (27, 11, 5) := by
  decide

/-- At $q = 3, r = 9$, `subHermitianQuantumParameters 3 9 = (27, 9, 6)`. -/
@[simp, grind =]
theorem example43_params_r9 :
    subHermitianQuantumParameters 3 9 = (27, 9, 6) := by
  decide

/-- Arithmetic parameter verification for Example 4.3 ($q = 3$, $r \in \{7, 8, 9\}$), giving the
parameter triples `(27, 13, 4)`, `(27, 11, 5)`, and `(27, 9, 6)`. -/
theorem example43_qutrit_codes :
    (∀ r ∈ ({7, 8, 9} : Finset ℤ),
      (3 : ℤ) ^ 2 - 2 ≤ r ∧ r ≤ (3 : ℤ) ^ 2 + 3 - 3 ∧
      2 * r ≤ (3 : ℤ) ^ 3 + (3 : ℤ) ^ 2 - 3 * 3) ∧
    subHermitianQuantumParameters 3 7 = (27, 13, 4) ∧
    subHermitianQuantumParameters 3 8 = (27, 11, 5) ∧
    subHermitianQuantumParameters 3 9 = (27, 9, 6) := by
  decide

/-- For $q = 5$, the parameter formula simplifies to $(125, 135 - 2r, r - 15)$. -/
theorem subHermitianQuantumParameters_five (r : ℤ) :
    subHermitianQuantumParameters 5 r = (125, 135 - 2 * r, r - 15) := by
  simp only [subHermitianQuantumParameters_def, Nat.cast_ofNat, Prod.mk.injEq]
  refine ⟨by norm_num, by ring, by ring⟩

/-- For $q = 5$, every integer $r \in [18, 22]$ satisfies the nonspeciality bound
$5^2 - 3 \cdot 5 = 10 < r \le 22 < 27 = 5^2 + 5 - 3$, the Euclidean bound $2r \le 135$, and the
$5$-power Hermitian threshold $(5 + 1)r \le 135$. -/
theorem example44_range_bounds {r : ℤ} (hr18 : 18 ≤ r) (hr22 : r ≤ 22) :
    (5 : ℤ) ^ 2 - 3 * 5 < r ∧
      r ≤ (5 : ℤ) ^ 2 + 5 - 3 ∧
      2 * r ≤ (5 : ℤ) ^ 3 + (5 : ℤ) ^ 2 - 3 * 5 ∧
      ((5 : ℤ) + 1) * r ≤ (5 : ℤ) ^ 3 + (5 : ℤ) ^ 2 - 3 * 5 := by
  omega

/-- Discrepancy witness at $q = 5$: the degree range $18 \le r \le 22$ lies strictly below
$5^2 - 2 = 23$, while satisfying $5^2 - 3 \cdot 5 < r$, $(5 + 1)r \le 5^3 + 5^2 - 3 \cdot 5$, and
$r + 2 \cdot 5 - 5^2 \ge 3$. -/
theorem example44_lower_bound_discrepancy :
    (18 : ℤ) < (5 : ℤ) ^ 2 - 2 ∧
      (22 : ℤ) < (5 : ℤ) ^ 2 - 2 ∧
      ∀ r : ℤ, 18 ≤ r → r ≤ 22 →
        (5 : ℤ) ^ 2 - 3 * 5 < r ∧
        ((5 : ℤ) + 1) * r ≤ (5 : ℤ) ^ 3 + (5 : ℤ) ^ 2 - 3 * 5 ∧
        3 ≤ r + 2 * 5 - (5 : ℤ) ^ 2 := by
  refine ⟨by omega, by omega, fun r hr18 hr22 ↦ ⟨by omega, by omega, by omega⟩⟩

/-- At $q = 5, r = 18$, `subHermitianQuantumParameters 5 18 = (125, 99, 3)`. -/
@[simp, grind =]
theorem example44_params_r18 :
    subHermitianQuantumParameters 5 18 = (125, 99, 3) := by
  decide

/-- At $q = 5, r = 19$, `subHermitianQuantumParameters 5 19 = (125, 97, 4)`. -/
@[simp, grind =]
theorem example44_params_r19 :
    subHermitianQuantumParameters 5 19 = (125, 97, 4) := by
  decide

/-- At $q = 5, r = 20$, `subHermitianQuantumParameters 5 20 = (125, 95, 5)`. -/
@[simp, grind =]
theorem example44_params_r20 :
    subHermitianQuantumParameters 5 20 = (125, 95, 5) := by
  decide

/-- At $q = 5, r = 21$, `subHermitianQuantumParameters 5 21 = (125, 93, 6)`. -/
@[simp, grind =]
theorem example44_params_r21 :
    subHermitianQuantumParameters 5 21 = (125, 93, 6) := by
  decide

/-- At $q = 5, r = 22$, `subHermitianQuantumParameters 5 22 = (125, 91, 7)`. -/
@[simp, grind =]
theorem example44_params_r22 :
    subHermitianQuantumParameters 5 22 = (125, 91, 7) := by
  decide

/-- Arithmetic parameter verification for Example 4.4 ($q = 5$, $r \in \{18, 19, 20, 21, 22\}$),
giving the parameter triples `(125, 99, 3)` through `(125, 91, 7)`. -/
theorem example44_ququint_codes :
    (∀ r ∈ ({18, 19, 20, 21, 22} : Finset ℤ),
      (5 : ℤ) ^ 2 - 3 * 5 < r ∧ r ≤ (5 : ℤ) ^ 2 + 5 - 3 ∧
      ((5 : ℤ) + 1) * r ≤ (5 : ℤ) ^ 3 + (5 : ℤ) ^ 2 - 3 * 5) ∧
    subHermitianQuantumParameters 5 18 = (125, 99, 3) ∧
    subHermitianQuantumParameters 5 19 = (125, 97, 4) ∧
    subHermitianQuantumParameters 5 20 = (125, 95, 5) ∧
    subHermitianQuantumParameters 5 21 = (125, 93, 6) ∧
    subHermitianQuantumParameters 5 22 = (125, 91, 7) := by
  decide

end ConcreteParameterChecks

/-! ### Part 4: `SymplecticStabilizerCode` $X$-Sector Parity-Check Bridge to `GreedyRLDecoder` -/

section SymplecticDecoderBridge

variable {F₀ ι σ : Type*} [Field F₀] [Fintype ι]

namespace SymplecticStabilizerCode

/-- Pure-$X$ stabilizer subspace $\{v \in F_0^\iota : (v, 0) \in Q.\mathrm{stabilizer}\}$ of a
symplectic stabilizer code `Q`. -/
def xStabilizer (Q : SymplecticStabilizerCode F₀ ι) : Submodule F₀ (ι → F₀) :=
  Q.stabilizer.comap (LinearMap.inl F₀ (ι → F₀) (ι → F₀))

/-- Membership characterization for `SymplecticStabilizerCode.xStabilizer`. -/
@[simp, grind =]
theorem mem_xStabilizer_iff (Q : SymplecticStabilizerCode F₀ ι) (v : ι → F₀) :
    v ∈ Q.xStabilizer ↔ (v, (0 : ι → F₀)) ∈ Q.stabilizer :=
  Iff.rfl

/-- Pure-$X$ normalizer subspace $\{v \in F_0^\iota : (v, 0) \in Q.\mathrm{normalizer}\}$ of a
symplectic stabilizer code `Q`. -/
def xNormalizer (Q : SymplecticStabilizerCode F₀ ι) : Submodule F₀ (ι → F₀) :=
  Q.normalizer.comap (LinearMap.inl F₀ (ι → F₀) (ι → F₀))

/-- Membership characterization for `SymplecticStabilizerCode.xNormalizer`. -/
@[simp, grind =]
theorem mem_xNormalizer_iff (Q : SymplecticStabilizerCode F₀ ι) (v : ι → F₀) :
    v ∈ Q.xNormalizer ↔ (v, (0 : ι → F₀)) ∈ Q.normalizer :=
  Iff.rfl

/-- By symplectic isotropy $S \le S^{\perp_s}$, the pure-$X$ stabilizer subspace is contained in the
pure-$X$ normalizer subspace. -/
theorem xStabilizer_le_xNormalizer (Q : SymplecticStabilizerCode F₀ ι) :
    Q.xStabilizer ≤ Q.xNormalizer := by
  intro v hv
  rw [mem_xNormalizer_iff, Q.normalizer_def]
  exact Q.isotropic hv

/-- For a symmetric CSS code `symplecticStabilizerCodeOfEuclidean C hC`, the pure-$X$ stabilizer
subspace coincides with `C`. -/
@[simp, grind =]
theorem xStabilizer_symplecticStabilizerCodeOfEuclidean (C : Submodule F₀ (ι → F₀))
    (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).xStabilizer = C := by
  ext v
  simp [mem_xStabilizer_iff]

/-- For a symmetric CSS code `symplecticStabilizerCodeOfEuclidean C hC`, the pure-$X$ normalizer
subspace coincides with `Submodule.euclideanDual C`. -/
@[simp, grind =]
theorem xNormalizer_symplecticStabilizerCodeOfEuclidean (C : Submodule F₀ (ι → F₀))
    (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).xNormalizer = Submodule.euclideanDual C := by
  ext v
  simp [mem_xNormalizer_iff]

/-- A matrix $H \in F_0^{\sigma \times \iota}$ is an **$X$-sector stabilizer parity-check matrix**
for a symplectic stabilizer code `Q` when its right kernel $\ker(H \cdot)$ coincides with the
pure-$X$ normalizer subspace `Q.xNormalizer`. -/
def IsXStabilizerParityCheckMatrix
    (Q : SymplecticStabilizerCode F₀ ι) (H : Matrix σ ι F₀) : Prop :=
  LinearMap.ker H.mulVecLin = Q.xNormalizer

/-- Unfolding characterization of `SymplecticStabilizerCode.IsXStabilizerParityCheckMatrix`. -/
theorem isXStabilizerParityCheckMatrix_iff
    (Q : SymplecticStabilizerCode F₀ ι) (H : Matrix σ ι F₀) :
    Q.IsXStabilizerParityCheckMatrix H ↔ LinearMap.ker H.mulVecLin = Q.xNormalizer :=
  Iff.rfl

/-- Compatibility with `TauCeti.LinearCode.IsParityCheckMatrix`: $H$ is an $X$-sector stabilizer
parity-check matrix for `Q` if and only if $H$ is a canonical parity-check matrix of
`Q.xNormalizer`. -/
theorem isXStabilizerParityCheckMatrix_iff_isParityCheckMatrix
    (Q : SymplecticStabilizerCode F₀ ι) (H : Matrix σ ι F₀) :
    Q.IsXStabilizerParityCheckMatrix H ↔
      TauCeti.LinearCode.IsParityCheckMatrix Q.xNormalizer H := by
  rw [isXStabilizerParityCheckMatrix_iff, TauCeti.LinearCode.isParityCheckMatrix_def,
    Matrix.checkedBy_def]

/-- Under an $X$-sector stabilizer parity-check matrix $H$ for `Q`, every pure-$X$ stabilizer
codeword $c \in Q.\mathrm{xStabilizer}$ has zero syndrome ($H c^T = 0$). -/
theorem syndrome_eq_zero_of_mem_xStabilizer
    (Q : SymplecticStabilizerCode F₀ ι) {H : Matrix σ ι F₀}
    (hH : Q.IsXStabilizerParityCheckMatrix H) {c : ι → F₀} (hc : c ∈ Q.xStabilizer) :
    syndrome H c = 0 := by
  rw [syndrome_eq_zero_iff_mem_ker, hH]
  exact Q.xStabilizer_le_xNormalizer hc

/-- Every nonzero pure-$X$ normalizer word $v \in Q.\mathrm{xNormalizer}$ has Hamming weight at
least `Q.pureDistance`. -/
theorem pureDistance_le_hammingNorm_of_mem_xNormalizer [DecidableEq F₀]
    (Q : SymplecticStabilizerCode F₀ ι) {v : ι → F₀}
    (hv : v ∈ Q.xNormalizer) (hv0 : v ≠ 0) :
    Q.pureDistance ≤ hammingNorm v := by
  have hmem : (v, (0 : ι → F₀)) ∈
      (Q.normalizer : Set ((ι → F₀) × (ι → F₀))) \ {0} :=
    ⟨hv, fun h0 ↦ hv0 (congrArg Prod.fst h0)⟩
  rw [Q.pureDistance_def, ← symplecticWeight_inl_eq_hammingNorm v]
  exact Nat.sInf_le (Set.mem_image_of_mem symplecticWeight hmem)

/-- **Exact $X$-error recovery for a `SymplecticStabilizerCode` via `rlOnGreedyDecode`**: if $H$
is an $X$-sector stabilizer parity-check matrix for `Q`, `rlOnGreedyDecode` resolves `syndrome H e`
to `0`, and the residual error `e + actionsToCorrection out.actions` has Hamming weight strictly
below `Q.pureDistance`, then the accumulated correction equals `-e`. -/
theorem rlOnGreedyDecode_eq_neg_of_lt_pureDistance
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq F₀]
    (Q : SymplecticStabilizerCode F₀ ι) {H : Matrix σ ι F₀}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → F₀) → Option (SingleQuditAction ι F₀))
    (policy : (σ → F₀) → SingleQuditAction ι F₀) (maxSteps : ℕ) (e : ι → F₀)
    (hfinal : (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome = 0)
    (hwt : hammingNorm (e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions) <
      Q.pureDistance) :
    e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = 0 ∧
      actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = -e := by
  set r := e + actionsToCorrection
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions
  have hr0 : r = 0 := by
    by_contra hne
    have hsynd0 : syndrome H r = 0 :=
      (rlOnGreedyDecode_syndrome H greedyChoice policy maxSteps e).symm.trans hfinal
    have hr_norm : r ∈ Q.xNormalizer := by
      rw [← hH, ← syndrome_eq_zero_iff_mem_ker]
      exact hsynd0
    have hle := Q.pureDistance_le_hammingNorm_of_mem_xNormalizer hr_norm hne
    omega
  exact ⟨hr0, eq_neg_of_add_eq_zero_right hr0⟩

end SymplecticStabilizerCode

end SymplecticDecoderBridge

end Papers.arxiv_2506_03397
