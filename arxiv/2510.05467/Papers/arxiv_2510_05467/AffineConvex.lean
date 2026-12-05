module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons I: the structure of dyadic triangles", arXiv:2510.05467v1,
   https://arxiv.org/abs/2510.05467v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05467.DyadicRing
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Affine Spaces, Dyadic Convex Sets, and Polytopes

This module formalizes Section 2 of *Geometry of dyadic polygons I: the structure of dyadic
triangles* (`arXiv:2510.05467v1`) under standard Lean axioms.

## Main declarations

- `dyadicAffOp`, `affineSubspace_dyadic_iff_closed`: binary affine $\mathbb{D}$-operations
  $ab\underline{d} = a(1 - d) + bd$ and characterization of affine $\mathbb{D}$-subspaces as
  subsets closed under all `dyadicAffOp d`.
- `mulSubmodule`, `mulOddSubspace`, `exists_odd_eq_of_zero_mem_affineSubspace`,
  `exists_vadd_mulOddSubspace_of_nontrivial`: classification of nontrivial $0$-containing affine
  $\mathbb{D}$-subspaces of $\mathbb{D}$ as $m\mathbb{D}$ for odd $m \ge 1$ and general nontrivial
  affine $\mathbb{D}$-subspaces of $\mathbb{D}$ as translates $a + m\mathbb{D}$.
- `affRealHull`, `affDyadicHull`, `IsGeometricAffineSubspace`,
  `not_isGeometricAffineSubspace1_mulOddSubspace`: affine $\mathbb{R}$- and $\mathbb{D}$-hulls,
  geometric affine subspaces, and proof that $\mathbb{D}$ and $\mathbb{D}^n$ are geometric while
  $(2m + 1)\mathbb{D}$ ($m \ge 1$, in particular $3\mathbb{D}$) is not.
- `dyadicMid`, `IsDyadicConvex`, `dyadicAffOp_mem_of_isDyadicConvex`,
  `convex_dyadicRat_iff_isDyadicConvex`: $\mathcal{CB}$-mode midpoint operation, dyadic convex
  sets, and Ježek–Kepka closure under all dyadic unit-interval weights.
- `DyadicMidHom`, `DyadicMidEquiv` (`≃∘`), `DyadicMidEquiv.equivOfAffineEquiv`: homomorphisms and
  isomorphisms of dyadic convex sets preserving `dyadicMid`, induced from affine equivalences.
- `convRealHull`, `convDyadicHull`, `IsGeometricDyadicConvex`,
  `isGeometricDyadicConvex_iff_eq_convDyadicHull`: convex $\mathbb{R}$- and $\mathbb{D}$-hulls,
  geometric dyadic convex sets, and proof that $(2m + 1)\mathbb{D}$ ($m \ge 1$) is dyadic convex
  but not geometric.
- `realExtensionOfAffineEquiv`, `dyadicPolytope`, `dyadicPolytopeEquivOfAffineEquiv`,
  `mem_convexHull_triangle_iff_bary`, `dyadicMidClosure`, `dyadicInterval`, `dyadicIntervalK`,
  `dyadicIntervalVec`, `stdDyadicSimplex2`, `dyadicSimplex`: dyadic polytopes, 2D Cramer
  barycentric coordinates, intervals $\mathbb{D}_k$, simplices, generation of the standard
  $2$-simplex, and non-generation counterexamples for $[0, 3]$ and $T_{0, 3, 1, 0}$.

## Source correspondence

- `AMAR1_GDPI_ArXiv.tex` (`S:2`, `S:2.1`, `E:afoper`, `S:2.2`,
  `E:convhull`, `E:geom`, `Ss:polytopes`, `E:pol`): dyadic affine spaces, $m\mathbb{D}$ subspaces,
  dyadic convex sets ($\mathcal{CB}$-modes), geometricity, polytopes, intervals, and simplices.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05467

open scoped Papers.arxiv_2510_05467

/-! ## Binary Affine $\mathbb{D}$-Operations and Affine $\mathbb{D}$-Subspaces -/

section AffineOps

variable {V A V' A' : Type*} [AddCommGroup V] [Module DyadicRat V] [AddTorsor V A]
  [AddCommGroup V'] [Module DyadicRat V'] [AddTorsor V' A']

/-- Binary affine $\mathbb{D}$-operation $ab\,\underline{d} = a(1 - d) + bd$ on an affine
$\mathbb{D}$-space, realized by `AffineMap.lineMap a b d`. -/
def dyadicAffOp (d : DyadicRat) (a b : A) : A := AffineMap.lineMap a b d

theorem dyadicAffOp_def (d : DyadicRat) (a b : A) :
    dyadicAffOp d a b = AffineMap.lineMap a b d := rfl
theorem dyadicAffOp_module (d : DyadicRat) (a b : V) :
    dyadicAffOp d a b = (1 - d) • a + d • b := AffineMap.lineMap_apply_module a b d
@[simp] theorem dyadicAffOp_zero (a b : A) : dyadicAffOp 0 a b = a :=
  AffineMap.lineMap_apply_zero a b
@[simp] theorem dyadicAffOp_one (a b : A) : dyadicAffOp 1 a b = b :=
  AffineMap.lineMap_apply_one a b
@[simp] theorem dyadicAffOp_self (d : DyadicRat) (a : A) : dyadicAffOp d a a = a :=
  AffineMap.lineMap_same_apply a d
theorem dyadicAffOp_one_sub (d : DyadicRat) (a b : A) :
    dyadicAffOp (1 - d) a b = dyadicAffOp d b a := AffineMap.lineMap_apply_one_sub a b d
private theorem invOf_two_dyadicRat_eq_half : (⅟(2 : DyadicRat)) = half :=
  Subtype.ext (by change ((⅟(2 : DyadicRat) : DyadicRat) : ℚ) = 1 / 2; rfl)
@[simp] theorem dyadicAffOp_half_eq_midpoint (a b : A) :
    dyadicAffOp half a b = midpoint DyadicRat a b := by
  rw [dyadicAffOp_def, midpoint, invOf_two_dyadicRat_eq_half]
@[simp] theorem map_dyadicAffOp_affineMap (f : A →ᵃ[DyadicRat] A') (d : DyadicRat) (a b : A) :
    f (dyadicAffOp d a b) = dyadicAffOp d (f a) (f b) := f.apply_lineMap a b d
@[simp] theorem map_dyadicAffOp_affineEquiv (f : A ≃ᵃ[DyadicRat] A') (d : DyadicRat) (a b : A) :
    f (dyadicAffOp d a b) = dyadicAffOp d (f a) (f b) := f.apply_lineMap a b d

private theorem smul_vsub_vadd_eq_dyadicAffOp (c : DyadicRat) (p₁ p₂ p₃ : A) :
    c • (p₁ -ᵥ p₂) +ᵥ p₃ =
      dyadicAffOp 2 p₂ (dyadicAffOp half (dyadicAffOp c p₂ p₁) p₃) := by
  let u := dyadicAffOp c p₂ p₁; let y := dyadicAffOp half u p₃
  have hu : u -ᵥ p₂ = c • (p₁ -ᵥ p₂) := AffineMap.lineMap_vsub_left p₂ p₁ c
  have hpu : p₃ -ᵥ u = (p₃ -ᵥ p₂) - c • (p₁ -ᵥ p₂) := by
    dsimp only [u]; rw [dyadicAffOp_def, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub]
  have hy : y -ᵥ p₂ = half • ((p₃ -ᵥ p₂) - c • (p₁ -ᵥ p₂)) + c • (p₁ -ᵥ p₂) := by
    dsimp only [y]; rw [dyadicAffOp_def, AffineMap.lineMap_apply, vadd_vsub_assoc, hu, hpu]
  have hv : (2 : DyadicRat) • (y -ᵥ p₂) = c • (p₁ -ᵥ p₂) + (p₃ -ᵥ p₂) := by
    rw [hy, smul_add, smul_smul, two_mul_half, one_smul, smul_smul, sub_eq_add_neg, add_assoc,
      add_comm (-(c • (p₁ -ᵥ p₂))) (((2 : DyadicRat) * c) • _), ← neg_smul, ← add_smul,
      show (2 : DyadicRat) * c + -c = c by ring, add_comm]
  rw [dyadicAffOp_def, AffineMap.lineMap_apply, hv, ← vadd_vadd, vsub_vadd]

/-- An affine $\mathbb{D}$-subspace constructed from any subset closed under `dyadicAffOp d`. -/
def affineSubspaceOfClosed (S : Set A)
    (hS : ∀ d : DyadicRat, ∀ a ∈ S, ∀ b ∈ S, dyadicAffOp d a b ∈ S) :
    AffineSubspace DyadicRat A where
  carrier := S
  smul_vsub_vadd_mem' c _ _ _ h₁ h₂ h₃ := by
    rw [smul_vsub_vadd_eq_dyadicAffOp]; exact hS 2 _ h₂ _ (hS half _ (hS c _ h₂ _ h₁) _ h₃)

@[simp] theorem coe_affineSubspaceOfClosed (S : Set A)
    (hS : ∀ d : DyadicRat, ∀ a ∈ S, ∀ b ∈ S, dyadicAffOp d a b ∈ S) :
    (affineSubspaceOfClosed S hS : Set A) = S := rfl

/-- A subset of an affine $\mathbb{D}$-space is the carrier of an `AffineSubspace DyadicRat A`
if and only if it is closed under all binary affine $\mathbb{D}$-operations `dyadicAffOp d`. -/
theorem affineSubspace_dyadic_iff_closed (S : Set A) :
    (∃ Q : AffineSubspace DyadicRat A, (Q : Set A) = S) ↔
      ∀ d : DyadicRat, ∀ a ∈ S, ∀ b ∈ S, dyadicAffOp d a b ∈ S :=
  ⟨by rintro ⟨Q, rfl⟩ d a ha b hb; exact AffineMap.lineMap_mem d ha hb,
   fun hS ↦ ⟨affineSubspaceOfClosed S hS, rfl⟩⟩

end AffineOps

@[simp] theorem embedRat_dyadicAffOp (n : ℕ) (d : DyadicRat) (a b : DyadicVec n) :
    embedRat n (dyadicAffOp d a b) =
      AffineMap.lineMap (embedRat n a) (embedRat n b) (d : ℚ) := embedRat_lineMap n a b d
@[simp] theorem embedReal_dyadicAffOp (n : ℕ) (d : DyadicRat) (a b : DyadicVec n) :
    embedReal n (dyadicAffOp d a b) =
      AffineMap.lineMap (embedReal n a) (embedReal n b) (toRealHom d) := embedReal_lineMap n a b d
@[simp] theorem embedEuclid_dyadicAffOp (d : DyadicRat) (a b : DyadicPlane) :
    embedEuclid (dyadicAffOp d a b) =
      AffineMap.lineMap (embedEuclid a) (embedEuclid b) (toRealHom d) := embedEuclid_lineMap a b d

/-- Canonical affine equivalence between `DyadicRat` and `DyadicVec 1`. -/
def dyadicRatEquivVec1 : DyadicRat ≃ᵃ[DyadicRat] DyadicVec 1 where
  toFun d _ := d; invFun x := x 0; left_inv _ := rfl
  right_inv x := funext fun i ↦ by fin_cases i; rfl
  linear :=
    { toFun := fun d _ ↦ d, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ x 0, left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl }
  map_vadd' _ _ := rfl

@[simp] theorem dyadicRatEquivVec1_apply (d : DyadicRat) (i : Fin 1) :
    dyadicRatEquivVec1 d i = d := rfl
@[simp] theorem dyadicRatEquivVec1_symm_apply (x : DyadicVec 1) :
    dyadicRatEquivVec1.symm x = x 0 := rfl

/-! ### Subspaces of the Affine $\mathbb{D}$-Space $\mathbb{D}$ -/

private theorem two_pow_mul_half_pow (k : ℕ) : (2 : DyadicRat) ^ k * half ^ k = 1 := by
  rw [← mul_pow, two_mul_half, one_pow]

/-- The $\mathbb{D}$-submodule $m\mathbb{D} = \{md \mid d \in \mathbb{D}\} \le \mathbb{D}$
generated by $m \in \mathbb{N}$. -/
def mulSubmodule (m : ℕ) : Submodule DyadicRat DyadicRat :=
  Submodule.span DyadicRat {(m : DyadicRat)}

theorem mulSubmodule_def (m : ℕ) :
    mulSubmodule m = Submodule.span DyadicRat {(m : DyadicRat)} := rfl

@[simp, grind =] theorem mem_mulSubmodule_iff {m : ℕ} {x : DyadicRat} :
    x ∈ mulSubmodule m ↔ ∃ d : DyadicRat, x = (m : DyadicRat) * d := by
  rw [mulSubmodule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, by simpa [smul_eq_mul, mul_comm] using hd.symm⟩,
    fun ⟨d, hd⟩ ↦ ⟨d, by simp [hd, smul_eq_mul, mul_comm]⟩⟩

/-- Scaling by $2$ does not change `mulSubmodule`: $(2m)\mathbb{D} = m\mathbb{D}$. -/
theorem mulSubmodule_two_mul (m : ℕ) : mulSubmodule (2 * m) = mulSubmodule m := by
  ext x; simp only [mem_mulSubmodule_iff, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨2 * d, by rw [hd]; ring⟩, fun ⟨d, hd⟩ ↦ ⟨half * d, ?_⟩⟩
  calc x = (m : DyadicRat) * d := hd
    _ = (m : DyadicRat) * ((2 * half) * d) := by rw [two_mul_half, one_mul]
    _ = 2 * (m : DyadicRat) * (half * d) := by ring

@[simp] theorem mulSubmodule_two_pow_mul (k m : ℕ) :
    mulSubmodule (2 ^ k * m) = mulSubmodule m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, mulSubmodule_two_mul, ih]

/-- Distinct odd positive integers yield distinct submodules `mulSubmodule m`. -/
theorem mulSubmodule_eq_iff {m₁ m₂ : ℕ} (hm₁ : Odd m₁) (hm₂ : Odd m₂) :
    mulSubmodule m₁ = mulSubmodule m₂ ↔ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h12 : (m₁ : DyadicRat) ∈ mulSubmodule m₂ := h ▸ mem_mulSubmodule_iff.mpr ⟨1, by simp⟩
  have h21 : (m₂ : DyadicRat) ∈ mulSubmodule m₁ := h.symm ▸ mem_mulSubmodule_iff.mpr ⟨1, by simp⟩
  have dvd_of_mem : ∀ {a b : ℕ}, Odd b → (a : DyadicRat) ∈ mulSubmodule b → b ∣ a := by
    intro a b hb hab; obtain ⟨d, hd⟩ := mem_mulSubmodule_iff.mp hab
    obtain ⟨k, z, hz⟩ := exists_int_mul_two_pow d
    have hq : ((2 ^ k * a : ℕ) : ℤ) = (b : ℤ) * z := by
      have hdy : ((2 ^ k * a : ℕ) : DyadicRat) = (b : DyadicRat) * (z : DyadicRat) := by
        calc ((2 ^ k * a : ℕ) : DyadicRat) = (a : DyadicRat) * (2 : DyadicRat) ^ k := by
              push_cast; ring
          _ = (b : DyadicRat) * (d * (2 : DyadicRat) ^ k) := by rw [hd]; ring
          _ = (b : DyadicRat) * (z : DyadicRat) := by rw [hz]
      exact_mod_cast congrArg (fun x : DyadicRat ↦ (x : ℚ)) hdy
    have hnat : b ∣ 2 ^ k * a :=
      ⟨z.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hq⟩
    exact ((Nat.coprime_two_right.mpr hb).pow_right k).dvd_of_dvd_mul_left hnat
  exact Nat.dvd_antisymm (dvd_of_mem hm₁ h21) (dvd_of_mem hm₂ h12)

/-- Every nonzero `DyadicRat`-submodule of `DyadicRat` has the form `mulSubmodule m` for a unique
odd natural number $m$. -/
theorem exists_odd_eq_of_submodule_ne_bot {I : Submodule DyadicRat DyadicRat} (hI : I ≠ ⊥) :
    ∃! m : ℕ, Odd m ∧ I = mulSubmodule m := by
  classical
  obtain ⟨d, hd⟩ := not_forall.mp (mt (Submodule.eq_bot_iff I).mpr hI)
  obtain ⟨hdI, hd0⟩ := not_imp.mp hd
  obtain ⟨k₀, z₀, hz₀⟩ := exists_int_mul_two_pow d
  have hz0_ne : z₀ ≠ 0 := fun h0 ↦ hd0 (mul_eq_zero.mp (by rwa [h0, Int.cast_zero] at hz₀)
    |>.resolve_right (pow_ne_zero k₀ (fun h2 ↦
      absurd (congrArg (fun x : DyadicRat ↦ (x : ℚ)) h2) (by norm_num))))
  have hnat_mem : ∀ z : ℤ, (z : DyadicRat) ∈ I → (z.natAbs : DyadicRat) ∈ I := fun z hz ↦ by
    by_cases hz0 : 0 ≤ z
    · have heq : ((z.natAbs : ℕ) : DyadicRat) = (z : DyadicRat) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz0]
      exact heq ▸ hz
    · have heq : ((z.natAbs : ℕ) : DyadicRat) = -(z : DyadicRat) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hz0), Int.cast_neg]
      exact heq ▸ I.neg_mem hz
  have hS : ∃ n : ℕ, 0 < n ∧ (n : DyadicRat) ∈ I := ⟨z₀.natAbs, Int.natAbs_pos.mpr hz0_ne,
    hnat_mem z₀ (by
      rw [← hz₀, mul_comm, ← smul_eq_mul]; exact I.smul_mem ((2 : DyadicRat) ^ k₀) hdI)⟩
  let n := Nat.find hS; let m := oddPartNat n
  have hn_pos : 0 < n := (Nat.find_spec hS).1
  have hn_mem : (n : DyadicRat) ∈ I := (Nat.find_spec hS).2
  have hm_odd : Odd m := oddPartNat_odd hn_pos
  obtain ⟨k, hk⟩ := exists_two_pow_mul_oddPartNat n
  have hm_mem : (m : DyadicRat) ∈ I := by
    rw [show (m : DyadicRat) = (half ^ k) • (n : DyadicRat) by
      rw [smul_eq_mul, hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        mul_comm (half ^ k), two_pow_mul_half_pow, one_mul]]
    exact I.smul_mem (half ^ k) hn_mem
  have hIm : I = mulSubmodule m :=
    le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (by simpa using hm_mem))
  · exact ⟨m, ⟨hm_odd, hIm⟩, fun m' ⟨hm'_odd, hm'_eq⟩ ↦
      (mulSubmodule_eq_iff hm'_odd hm_odd).mp (hm'_eq.symm.trans hIm)⟩
  · obtain ⟨r, a, ha⟩ := exists_int_mul_two_pow x
    have hanat_mem := hnat_mem a (by
      rw [← ha, mul_comm, ← smul_eq_mul]; exact I.smul_mem ((2 : DyadicRat) ^ r) hx)
    have hdvd_nat : n ∣ a.natAbs := by
      rw [Nat.dvd_iff_mod_eq_zero]; by_contra hmod
      have hrem_mem : ((a.natAbs % n : ℕ) : DyadicRat) ∈ I := by
        have hcast : ((a.natAbs % n : ℕ) : DyadicRat) =
            (a.natAbs : DyadicRat) - ((a.natAbs / n : ℕ) : DyadicRat) • (n : DyadicRat) := by
          rw [smul_eq_mul]
          have hdiv : ((a.natAbs % n : ℕ) : DyadicRat) + (n : DyadicRat) *
              ((a.natAbs / n : ℕ) : DyadicRat) = (a.natAbs : DyadicRat) := by
            exact_mod_cast Nat.mod_add_div a.natAbs n
          linear_combination hdiv
        rw [hcast]; exact I.sub_mem hanat_mem (I.smul_mem _ hn_mem)
      exact Nat.find_min hS (Nat.mod_lt _ hn_pos) ⟨Nat.pos_of_ne_zero hmod, hrem_mem⟩
    obtain ⟨b, hb⟩ := Int.natCast_dvd.mpr (dvd_trans (oddPartNat_dvd n) hdvd_nat)
    refine mem_mulSubmodule_iff.mpr ⟨(b : DyadicRat) * half ^ r, ?_⟩
    have hxr : x * (2 : DyadicRat) ^ r = (m : DyadicRat) * (b : DyadicRat) := by
      rw [ha, hb]; push_cast; rfl
    calc x = (x * (2 : DyadicRat) ^ r) * half ^ r := by
          rw [mul_assoc, two_pow_mul_half_pow, mul_one]
      _ = (m : DyadicRat) * ((b : DyadicRat) * half ^ r) := by rw [hxr]; ring

/-- The affine $\mathbb{D}$-subspace $m\mathbb{D} = \{md \mid d \in \mathbb{D}\}$ of
$\mathbb{D}$. -/
def mulOddSubspace (m : ℕ) : AffineSubspace DyadicRat DyadicRat := (mulSubmodule m).toAffineSubspace

theorem mulOddSubspace_def (m : ℕ) :
    mulOddSubspace m = (mulSubmodule m).toAffineSubspace := rfl

@[simp, grind =] theorem mem_mulOddSubspace_iff {m : ℕ} {x : DyadicRat} :
    x ∈ mulOddSubspace m ↔ ∃ d : DyadicRat, x = (m : DyadicRat) * d := mem_mulSubmodule_iff

theorem zero_mem_mulOddSubspace (m : ℕ) : (0 : DyadicRat) ∈ mulOddSubspace m :=
  mem_mulOddSubspace_iff.mpr ⟨0, by simp⟩

instance (m : ℕ) : Nonempty (mulOddSubspace m) := ⟨⟨0, zero_mem_mulOddSubspace m⟩⟩

theorem mulOddSubspace_two_pow_mul (k l : ℕ) :
    mulOddSubspace (2 ^ k * (2 * l + 1)) = mulOddSubspace (2 * l + 1) := by
  rw [mulOddSubspace_def, mulSubmodule_two_pow_mul, ← mulOddSubspace_def]

theorem mulOddSubspace_eq_iff {m₁ m₂ : ℕ} (hm₁ : Odd m₁) (hm₂ : Odd m₂) :
    mulOddSubspace m₁ = mulOddSubspace m₂ ↔ m₁ = m₂ := by
  rw [mulOddSubspace_def, mulOddSubspace_def, Submodule.toAffineSubspace_inj,
    mulSubmodule_eq_iff hm₁ hm₂]

/-- For $m \neq 0$, `mulOddSubspace m` is affinely isomorphic to $\mathbb{D}$ via $d \mapsto md$. -/
noncomputable def mulOddSubspaceAffineEquiv {m : ℕ} (hm : m ≠ 0) :
    DyadicRat ≃ᵃ[DyadicRat] mulOddSubspace m :=
  have hm0 : (m : DyadicRat) ≠ 0 := fun h0 ↦
    hm (Nat.cast_eq_zero.mp (congrArg (fun x : DyadicRat ↦ (x : ℚ)) h0))
  have hleft : ∀ d : DyadicRat,
      (mem_mulSubmodule_iff.mp (mem_mulSubmodule_iff.mpr ⟨d, rfl⟩)).choose = d :=
    fun d ↦ mul_left_cancel₀ hm0
      (mem_mulSubmodule_iff.mp (mem_mulSubmodule_iff.mpr ⟨d, rfl⟩)).choose_spec.symm
  let L : DyadicRat ≃ₗ[DyadicRat] mulSubmodule m :=
    { toFun := fun d ↦ ⟨(m : DyadicRat) * d, mem_mulSubmodule_iff.mpr ⟨d, rfl⟩⟩
      invFun := fun v ↦ (mem_mulSubmodule_iff.mp v.2).choose
      left_inv := hleft
      right_inv := fun v ↦ Subtype.ext (mem_mulSubmodule_iff.mp v.2).choose_spec.symm
      map_add' := fun a b ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun r a ↦ Subtype.ext (by simp [smul_eq_mul]; ring) }
  { toFun := fun d ↦ ⟨(m : DyadicRat) * d, mem_mulOddSubspace_iff.mpr ⟨d, rfl⟩⟩
    invFun := fun x ↦ (mem_mulOddSubspace_iff.mp x.2).choose
    left_inv := hleft
    right_inv := fun x ↦ Subtype.ext (mem_mulOddSubspace_iff.mp x.2).choose_spec.symm
    linear := L.trans (LinearEquiv.ofEq _ _ (Submodule.toAffineSubspace_direction _).symm)
    map_vadd' := fun p v ↦ Subtype.ext (by
      change (m : DyadicRat) * (v + p) = (m : DyadicRat) * v + (m : DyadicRat) * p; ring) }

/-- Every nontrivial affine $\mathbb{D}$-subspace of $\mathbb{D}$ containing $0$ equals
`mulOddSubspace m` for a unique odd natural number $m$. -/
theorem exists_odd_eq_of_zero_mem_affineSubspace {A : AffineSubspace DyadicRat DyadicRat}
    (h0 : (0 : DyadicRat) ∈ A) (hnt : (A : Set DyadicRat).Nontrivial) :
    ∃! m : ℕ, Odd m ∧ A = mulOddSubspace m := by
  have hdir_ne : A.direction ≠ ⊥ := mt AffineSubspace.direction_eq_bot_iff.mp hnt.not_subsingleton
  obtain ⟨m, ⟨hm_odd, hdir_eq⟩, huniq⟩ := exists_odd_eq_of_submodule_ne_bot hdir_ne
  refine ⟨m, ⟨hm_odd, ?_⟩, fun m' ⟨hm'_odd, hm'_eq⟩ ↦ huniq m' ⟨hm'_odd, ?_⟩⟩
  · rw [← AffineSubspace.direction_eq_self_iff_zero_mem.mpr h0, hdir_eq, mulOddSubspace_def]
  · rw [hm'_eq, mulOddSubspace_def, Submodule.toAffineSubspace_direction]

/-- Every nontrivial affine $\mathbb{D}$-subspace of $\mathbb{D}$ is a translate $a + m\mathbb{D}$
for some $a \in \mathbb{D}$ and odd $m \in \mathbb{N}$. -/
theorem exists_vadd_mulOddSubspace_of_nontrivial {A : AffineSubspace DyadicRat DyadicRat}
    (hnt : (A : Set DyadicRat).Nontrivial) :
    ∃ (a : DyadicRat) (m : ℕ), Odd m ∧ A = AffineSubspace.mk' a (mulSubmodule m) ∧
      (A : Set DyadicRat) = {x | ∃ d : DyadicRat, x = a + (m : DyadicRat) * d} := by
  obtain ⟨a, ha⟩ := hnt.nonempty
  have hdir_ne : A.direction ≠ ⊥ := mt AffineSubspace.direction_eq_bot_iff.mp hnt.not_subsingleton
  obtain ⟨m, ⟨hm_odd, hdir_eq⟩, -⟩ := exists_odd_eq_of_submodule_ne_bot hdir_ne
  refine ⟨a, m, hm_odd, by rw [← AffineSubspace.mk'_eq ha, hdir_eq], ?_⟩
  ext x; rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq ha, AffineSubspace.mem_mk', hdir_eq,
    vsub_eq_sub, mem_mulSubmodule_iff]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, by linear_combination hd⟩, fun ⟨d, hd⟩ ↦ ⟨d, by linear_combination hd⟩⟩

/-! ### Affine $\mathbb{R}$-Hull, Affine $\mathbb{D}$-Hull, and Geometric Subspaces -/

/-- The affine $\mathbb{R}$-hull $\mathrm{aff}_{\mathbb{R}}(S)$ of $S \subseteq \mathbb{D}^n$. -/
noncomputable def affRealHull {n : ℕ} (S : Set (DyadicVec n)) : AffineSubspace ℝ (Fin n → ℝ) :=
  affineSpan ℝ (embedReal n '' S)

theorem affRealHull_def {n : ℕ} (S : Set (DyadicVec n)) :
    affRealHull S = affineSpan ℝ (embedReal n '' S) := rfl

/-- The affine $\mathbb{D}$-hull $\mathrm{aff}_{\mathbb{D}}(S) = \mathrm{aff}_{\mathbb{R}}(S)
\cap \mathbb{D}^n$ of $S \subseteq \mathbb{D}^n$. -/
noncomputable def affDyadicHull {n : ℕ} (S : Set (DyadicVec n)) : Set (DyadicVec n) :=
  embedReal n ⁻¹' (affRealHull S : Set (Fin n → ℝ))

theorem affDyadicHull_def {n : ℕ} (S : Set (DyadicVec n)) :
    affDyadicHull S = embedReal n ⁻¹' (affRealHull S : Set (Fin n → ℝ)) := rfl

theorem subset_affDyadicHull {n : ℕ} (S : Set (DyadicVec n)) : S ⊆ affDyadicHull S :=
  fun _ hx ↦ subset_affineSpan ℝ _ ⟨_, hx, rfl⟩

/-- `affDyadicHull S` packaged as an `AffineSubspace DyadicRat (DyadicVec n)`. -/
noncomputable def affDyadicHullSubspace {n : ℕ} (S : Set (DyadicVec n)) :
    AffineSubspace DyadicRat (DyadicVec n) :=
  affineSubspaceOfClosed (affDyadicHull S) fun d _ ha _ hb ↦ by
    change embedReal n (dyadicAffOp d _ _) ∈ affRealHull S
    rw [embedReal_dyadicAffOp]; exact AffineMap.lineMap_mem (toRealHom d) ha hb

@[simp] theorem coe_affDyadicHullSubspace {n : ℕ} (S : Set (DyadicVec n)) :
    (affDyadicHullSubspace S : Set (DyadicVec n)) = affDyadicHull S := rfl

/-- An affine $\mathbb{D}$-subspace $A \le \mathbb{D}^n$ is *geometric* when
$A = \mathrm{aff}_{\mathbb{R}}(A) \cap \mathbb{D}^n$. -/
def IsGeometricAffineSubspace {n : ℕ} (A : AffineSubspace DyadicRat (DyadicVec n)) : Prop :=
  (A : Set (DyadicVec n)) = affDyadicHull (A : Set (DyadicVec n))

theorem isGeometricAffineSubspace_def {n : ℕ} (A : AffineSubspace DyadicRat (DyadicVec n)) :
    IsGeometricAffineSubspace A ↔ (A : Set (DyadicVec n)) = affDyadicHull (A : Set (DyadicVec n)) :=
  Iff.rfl

theorem isGeometricAffineSubspace_top (n : ℕ) :
    IsGeometricAffineSubspace (⊤ : AffineSubspace DyadicRat (DyadicVec n)) :=
  Set.Subset.antisymm (subset_affDyadicHull _) fun _ _ ↦ Set.mem_univ _

theorem isGeometricAffineSubspace_affDyadicHullSubspace {n : ℕ} (S : Set (DyadicVec n)) :
    IsGeometricAffineSubspace (affDyadicHullSubspace S) :=
  Set.Subset.antisymm (subset_affDyadicHull _) fun _ hx ↦
    (affineSpan_le_of_subset_coe (by rintro _ ⟨y, hy, rfl⟩; exact hy) :
      affRealHull (affDyadicHull S) ≤ affRealHull S) hx

/-- The affine $\mathbb{R}$-hull of a subset $S \subseteq \mathbb{D}$ inside $\mathbb{R}$. -/
noncomputable def affRealHull1 (S : Set DyadicRat) : AffineSubspace ℝ ℝ :=
  affineSpan ℝ (toRealHom '' S)

/-- The affine $\mathbb{D}$-hull of a subset $S \subseteq \mathbb{D}$. -/
noncomputable def affDyadicHull1 (S : Set DyadicRat) : Set DyadicRat :=
  toRealHom ⁻¹' (affRealHull1 S : Set ℝ)

/-- An affine $\mathbb{D}$-subspace $A \le \mathbb{D}$ is *geometric* when
$A = \mathrm{aff}_{\mathbb{R}}(A) \cap \mathbb{D}$. -/
def IsGeometricAffineSubspace1 (A : AffineSubspace DyadicRat DyadicRat) : Prop :=
  (A : Set DyadicRat) = affDyadicHull1 (A : Set DyadicRat)

theorem isGeometricAffineSubspace1_top :
    IsGeometricAffineSubspace1 (⊤ : AffineSubspace DyadicRat DyadicRat) :=
  Set.Subset.antisymm (fun _ hx ↦ subset_affineSpan ℝ _ ⟨_, hx, rfl⟩) fun _ _ ↦ Set.mem_univ _

theorem one_mem_affDyadicHull1_mulOddSubspace {k : ℕ} (hk : k ≠ 0) :
    (1 : DyadicRat) ∈ affDyadicHull1 (mulOddSubspace k : Set DyadicRat) := by
  have h0 : (0 : ℝ) ∈ affRealHull1 (mulOddSubspace k : Set DyadicRat) :=
    subset_affineSpan ℝ _ ⟨0, zero_mem_mulOddSubspace k, by simp⟩
  have hk_mem : (k : ℝ) ∈ affRealHull1 (mulOddSubspace k : Set DyadicRat) :=
    subset_affineSpan ℝ _ ⟨(k : DyadicRat), mem_mulOddSubspace_iff.mpr ⟨1, by simp⟩, by simp⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h1 : (1 : ℝ) = (k : ℝ)⁻¹ • ((k : ℝ) -ᵥ (0 : ℝ)) +ᵥ (0 : ℝ) := by
    simp [smul_eq_mul, inv_mul_cancel₀ hk_ne]
  change toRealHom 1 ∈ affRealHull1 (mulOddSubspace k : Set DyadicRat)
  rw [map_one, h1]; exact (affRealHull1 _).smul_vsub_vadd_mem (k : ℝ)⁻¹ hk_mem h0 h0

theorem one_notMem_mulOddSubspace {k : ℕ} (hk_odd : Odd k) (hk1 : 1 < k) :
    (1 : DyadicRat) ∉ mulOddSubspace k := by
  rintro h; obtain ⟨d, hd⟩ := mem_mulOddSubspace_iff.mp h
  obtain ⟨r, a, ha⟩ := exists_int_mul_two_pow d
  have h2r : ((2 ^ r : ℕ) : ℤ) = (k : ℤ) * a := by
    have hdy : ((2 ^ r : ℕ) : DyadicRat) = (k : DyadicRat) * (a : DyadicRat) := by
      calc ((2 ^ r : ℕ) : DyadicRat) = (1 : DyadicRat) * (2 : DyadicRat) ^ r := by
            push_cast; ring
        _ = (k : DyadicRat) * (d * (2 : DyadicRat) ^ r) := by rw [hd, mul_assoc]
        _ = (k : DyadicRat) * (a : DyadicRat) := by rw [ha]
    exact_mod_cast congrArg (fun x : DyadicRat ↦ (x : ℚ)) hdy
  have hdvd : k ∣ 2 ^ r :=
    ⟨a.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h2r⟩
  have hcop : Nat.Coprime k (2 ^ r) := (Nat.coprime_two_right.mpr hk_odd).pow_right r
  exact hk1.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd))

theorem not_isGeometricAffineSubspace1_mulOddSubspace {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGeometricAffineSubspace1 (mulOddSubspace (2 * m + 1)) := by
  intro h; change (mulOddSubspace (2 * m + 1) : Set DyadicRat) = _ at h
  have h1 : (1 : DyadicRat) ∈ mulOddSubspace (2 * m + 1) := by
    rw [← SetLike.mem_coe, h]; exact one_mem_affDyadicHull1_mulOddSubspace (by omega)
  exact one_notMem_mulOddSubspace ⟨m, rfl⟩ (by omega) h1

theorem not_isGeometricAffineSubspace1_mulOddSubspace_three :
    ¬ IsGeometricAffineSubspace1 (mulOddSubspace 3) :=
  not_isGeometricAffineSubspace1_mulOddSubspace (m := 1) le_rfl

theorem not_isGeometricAffineSubspace_mulOddSubspace_vec1 {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGeometricAffineSubspace
      ((mulOddSubspace (2 * m + 1)).map dyadicRatEquivVec1.toAffineMap) := by
  intro h
  let A := (mulOddSubspace (2 * m + 1)).map dyadicRatEquivVec1.toAffineMap
  have h1_hull : dyadicRatEquivVec1 (1 : DyadicRat) ∈ affDyadicHull (A : Set (DyadicVec 1)) := by
    have h0 : (0 : Fin 1 → ℝ) ∈ affRealHull (A : Set (DyadicVec 1)) :=
      subset_affineSpan ℝ _ ⟨dyadicRatEquivVec1 0, ⟨0, zero_mem_mulOddSubspace _, rfl⟩,
        by ext i; simp⟩
    have hk : (fun _ : Fin 1 ↦ ((2 * m + 1 : ℕ) : ℝ)) ∈ affRealHull (A : Set (DyadicVec 1)) :=
      subset_affineSpan ℝ _ ⟨dyadicRatEquivVec1 ((2 * m + 1 : ℕ) : DyadicRat),
        ⟨_, mem_mulOddSubspace_iff.mpr ⟨1, by simp⟩, rfl⟩,
        funext fun _ ↦ by change toRealHom ((2 * m + 1 : ℕ) : DyadicRat) = _; rw [map_natCast]⟩
    have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1eq : embedReal 1 (dyadicRatEquivVec1 (1 : DyadicRat)) =
        ((2 * m + 1 : ℕ) : ℝ)⁻¹ •
          ((fun _ : Fin 1 ↦ ((2 * m + 1 : ℕ) : ℝ)) -ᵥ (0 : Fin 1 → ℝ)) +ᵥ (0 : Fin 1 → ℝ) := by
      ext i
      change toRealHom 1 = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * (((2 * m + 1 : ℕ) : ℝ) - 0) + 0
      rw [map_one, sub_zero, add_zero, inv_mul_cancel₀ hne]
    change embedReal 1 (dyadicRatEquivVec1 1) ∈ affRealHull (A : Set (DyadicVec 1))
    rw [h1eq]; exact (affRealHull _).smul_vsub_vadd_mem _ hk h0 h0
  change (A : Set (DyadicVec 1)) = _ at h
  have h1A : dyadicRatEquivVec1 1 ∈ A := by rw [← SetLike.mem_coe, h]; exact h1_hull
  obtain ⟨x, hx, hxeq⟩ := h1A
  exact one_notMem_mulOddSubspace ⟨m, rfl⟩ (by omega) (dyadicRatEquivVec1.injective hxeq ▸ hx)

/-! ## Dyadic Convex Sets ($\mathcal{CB}$-Modes) and Isomorphisms -/

section MidpointOps

variable {V A V' A' : Type*} [AddCommGroup V] [Module DyadicRat V] [AddTorsor V A]
  [AddCommGroup V'] [Module DyadicRat V'] [AddTorsor V' A']

/-- The arithmetic mean (dyadic midpoint) operation $x \circ y = \frac{1}{2}(x + y)$. -/
def dyadicMid (x y : A) : A := midpoint DyadicRat x y

theorem dyadicMid_def (x y : A) : dyadicMid x y = midpoint DyadicRat x y := rfl
theorem dyadicMid_eq_dyadicAffOp (x y : A) : dyadicMid x y = dyadicAffOp half x y :=
  (dyadicAffOp_half_eq_midpoint x y).symm
theorem dyadicMid_module (x y : V) : dyadicMid x y = half • (x + y) := by
  rw [dyadicMid_def, midpoint_eq_smul_add, invOf_two_dyadicRat_eq_half]
@[simp] theorem dyadicMid_self (x : A) : dyadicMid x x = x := midpoint_self DyadicRat x
theorem dyadicMid_comm (x y : A) : dyadicMid x y = dyadicMid y x := midpoint_comm x y

theorem dyadicMid_entropic (a b c d : A) :
    dyadicMid (dyadicMid a b) (dyadicMid c d) = dyadicMid (dyadicMid a c) (dyadicMid b d) := by
  rw [← @vsub_eq_zero_iff_eq V]; simp only [dyadicMid_def]
  rw [midpoint_vsub_midpoint, midpoint_vsub_midpoint_same_left, midpoint_vsub_midpoint_same_right,
    ← neg_vsub_eq_vsub_rev b c, smul_neg, midpoint_self_neg]

theorem dyadicMid_left_cancel {x y z : A} (h : dyadicMid x y = dyadicMid x z) : y = z := by
  simp only [dyadicMid_def, midpoint_eq_midpoint_iff_vsub_eq_vsub, vsub_self] at h
  exact (vsub_eq_zero_iff_eq.mp h.symm).symm

theorem dyadicMid_right_cancel {x y z : A} (h : dyadicMid x z = dyadicMid y z) : x = y :=
  dyadicMid_left_cancel (by rwa [dyadicMid_comm x z, dyadicMid_comm y z] at h)

@[simp] theorem map_dyadicMid_affineMap (f : A →ᵃ[DyadicRat] A') (x y : A) :
    f (dyadicMid x y) = dyadicMid (f x) (f y) := f.map_midpoint x y
@[simp] theorem map_dyadicMid_affineEquiv (f : A ≃ᵃ[DyadicRat] A') (x y : A) :
    f (dyadicMid x y) = dyadicMid (f x) (f y) := f.map_midpoint x y

/-- A subset $B$ of an affine $\mathbb{D}$-space is *dyadic convex* ($\circ$-subreduct) if it is
closed under `dyadicMid`. -/
def IsDyadicConvex (B : Set A) : Prop := ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → dyadicMid x y ∈ B

theorem isDyadicConvex_def (B : Set A) :
    IsDyadicConvex B ↔ ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → dyadicMid x y ∈ B := Iff.rfl
theorem isDyadicConvex_empty : IsDyadicConvex (∅ : Set A) := fun _ hx ↦ False.elim hx
theorem isDyadicConvex_univ : IsDyadicConvex (Set.univ : Set A) := fun _ _ _ _ ↦ Set.mem_univ _
theorem isDyadicConvex_singleton (a : A) : IsDyadicConvex ({a} : Set A) := by
  rintro x rfl y rfl; simp
theorem IsDyadicConvex.inter {B C : Set A} (hB : IsDyadicConvex B) (hC : IsDyadicConvex C) :
    IsDyadicConvex (B ∩ C) := fun _ hx _ hy ↦ ⟨hB hx.1 hy.1, hC hx.2 hy.2⟩
theorem isDyadicConvex_sInter {S : Set (Set A)} (hS : ∀ B ∈ S, IsDyadicConvex B) :
    IsDyadicConvex (⋂₀ S) := fun _ hx _ hy B hB ↦ hS B hB (hx B hB) (hy B hB)
theorem isDyadicConvex_of_affineSubspace (Q : AffineSubspace DyadicRat A) :
    IsDyadicConvex (Q : Set A) := fun _ hx _ hy ↦ by
  rw [dyadicMid_eq_dyadicAffOp]; exact AffineMap.lineMap_mem half hx hy
theorem IsDyadicConvex.image {B : Set A} (hB : IsDyadicConvex B) (f : A →ᵃ[DyadicRat] A') :
    IsDyadicConvex (f '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨dyadicMid x y, hB hx hy, map_dyadicMid_affineMap f x y⟩
theorem IsDyadicConvex.preimage {C : Set A'} (hC : IsDyadicConvex C) (f : A →ᵃ[DyadicRat] A') :
    IsDyadicConvex (f ⁻¹' C) := fun _ hx _ hy ↦ by
  change f (dyadicMid _ _) ∈ C; rw [map_dyadicMid_affineMap]; exact hC hx hy
theorem isDyadicConvex_of_convex_dyadicRat {B : Set V} (hB : Convex DyadicRat B) :
    IsDyadicConvex B := fun x hx y hy ↦ by
  have h0 : (0 : DyadicRat) ≤ half := by change (0 : ℚ) ≤ 1 / 2; norm_num
  rw [dyadicMid_module, smul_add]; exact hB hx hy h0 h0 half_add_half

private theorem dyadicMid_left_dyadicAffOp (x y : A) (t : DyadicRat) :
    dyadicMid x (dyadicAffOp t x y) = dyadicAffOp (half * t) x y := by
  rw [dyadicMid_eq_dyadicAffOp, dyadicAffOp_def, dyadicAffOp_def, dyadicAffOp_def,
    AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub,
    smul_smul]

private theorem dyadicMid_dyadicAffOp_right (x y : A) (t : DyadicRat) :
    dyadicMid (dyadicAffOp t x y) y = dyadicAffOp (half + half * t) x y := by
  rw [dyadicMid_comm, ← dyadicAffOp_one_sub t y x, dyadicMid_left_dyadicAffOp,
    ← dyadicAffOp_one_sub]
  congr 1; linear_combination -half_add_half

private theorem exists_nat_mul_half_pow {d : DyadicRat} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∃ (k m : ℕ), m ≤ 2 ^ k ∧ d = (m : DyadicRat) * half ^ k := by
  obtain ⟨k, a, ha⟩ := exists_int_mul_two_pow d
  have h2 : ((2 : DyadicRat) : ℚ) = 2 := rfl
  have haq : (d : ℚ) * (2 : ℚ) ^ k = (a : ℚ) := by
    have hq := congrArg (fun q : DyadicRat ↦ (q : ℚ)) ha
    simpa [Subring.coe_mul, SubmonoidClass.coe_pow, h2] using hq
  have ha0 : 0 ≤ a := by
    have : (0 : ℚ) ≤ (a : ℚ) := haq ▸ mul_nonneg hd0 (pow_nonneg (by norm_num) k)
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  have hm_le : m ≤ 2 ^ k := by
    have hle : (d : ℚ) * (2 : ℚ) ^ k ≤ 1 * (2 : ℚ) ^ k :=
      mul_le_mul_of_nonneg_right hd1 (pow_nonneg (by norm_num) k)
    rw [haq, one_mul] at hle; exact_mod_cast hle
  refine ⟨k, m, hm_le, ?_⟩
  calc d = (d * (2 : DyadicRat) ^ k) * half ^ k := by rw [mul_assoc, two_pow_mul_half_pow, mul_one]
    _ = (m : DyadicRat) * half ^ k := by rw [ha]; norm_cast

private theorem step_half_succ (k n : ℕ) :
    (n : DyadicRat) * half ^ (k + 1) = half * ((n : DyadicRat) * half ^ k) := by
  rw [pow_succ']; ring

private theorem step_half_succ_sub {k n : ℕ} (hk : 2 ^ k < n) :
    (n : DyadicRat) * half ^ (k + 1) =
      half + half * (((n - 2 ^ k : ℕ) : DyadicRat) * half ^ k) := by
  have hcast : (n : DyadicRat) = (2 : DyadicRat) ^ k + ((n - 2 ^ k : ℕ) : DyadicRat) := by
    exact_mod_cast (show n = 2 ^ k + (n - 2 ^ k) by omega)
  calc (n : DyadicRat) * half ^ (k + 1)
      = ((2 : DyadicRat) ^ k + ((n - 2 ^ k : ℕ) : DyadicRat)) * (half * half ^ k) := by
        rw [hcast, pow_succ']
    _ = half * ((2 : DyadicRat) ^ k * half ^ k) +
        half * (((n - 2 ^ k : ℕ) : DyadicRat) * half ^ k) := by ring
    _ = half + half * (((n - 2 ^ k : ℕ) : DyadicRat) * half ^ k) := by
        rw [two_pow_mul_half_pow, mul_one]

private theorem dyadicAffOp_dyadic_unit_mem {B : Set A} (hB : IsDyadicConvex B) {x y : A}
    (hx : x ∈ B) (hy : y ∈ B) :
    ∀ (k m : ℕ), m ≤ 2 ^ k → dyadicAffOp ((m : DyadicRat) * half ^ k) x y ∈ B := by
  intro k; induction k with
  | zero => intro m hm; rw [pow_zero] at hm; interval_cases m <;> simpa using ‹_›
  | succ k ih =>
    intro m hm; by_cases hmk : m ≤ 2 ^ k
    · rw [step_half_succ, ← dyadicMid_left_dyadicAffOp]; exact hB hx (ih m hmk)
    · have hmgt : 2 ^ k < m := Nat.lt_of_not_ge hmk
      have hm'le : m - 2 ^ k ≤ 2 ^ k := by rw [pow_succ'] at hm; omega
      rw [step_half_succ_sub hmgt, ← dyadicMid_dyadicAffOp_right]
      exact hB (ih (m - 2 ^ k) hm'le) hy

/-- **Ježek–Kepka theorem**: any dyadic convex set is closed under all binary affine
operations `dyadicAffOp d` with weight $d \in \mathbb{D} \cap [0, 1]$. -/
theorem dyadicAffOp_mem_of_isDyadicConvex {B : Set A} (hB : IsDyadicConvex B) {x y : A}
    (hx : x ∈ B) (hy : y ∈ B) {d : DyadicRat} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    dyadicAffOp d x y ∈ B := by
  obtain ⟨k, m, hm, rfl⟩ := exists_nat_mul_half_pow hd0 hd1
  exact dyadicAffOp_dyadic_unit_mem hB hx hy k m hm

/-- Over a $\mathbb{D}$-module, a set is `Convex DyadicRat` iff it is `IsDyadicConvex`. -/
theorem convex_dyadicRat_iff_isDyadicConvex {B : Set V} :
    Convex DyadicRat B ↔ IsDyadicConvex B := by
  refine ⟨isDyadicConvex_of_convex_dyadicRat, fun hB ↦ convex_iff_add_mem.mpr ?_⟩
  intro x hx y hy a b ha hb hab
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
  rw [ha_eq, ← dyadicAffOp_module b x y]
  exact dyadicAffOp_mem_of_isDyadicConvex hB hx hy hb (sub_nonneg.mp (ha_eq ▸ ha))

end MidpointOps

@[simp] theorem embedRat_dyadicMid (n : ℕ) (x y : DyadicVec n) :
    embedRat n (dyadicMid x y) = midpoint ℚ (embedRat n x) (embedRat n y) := by
  rw [dyadicMid_eq_dyadicAffOp, embedRat_dyadicAffOp, midpoint]; congr 1; norm_num

@[simp] theorem embedReal_dyadicMid (n : ℕ) (x y : DyadicVec n) :
    embedReal n (dyadicMid x y) = midpoint ℝ (embedReal n x) (embedReal n y) := by
  rw [dyadicMid_eq_dyadicAffOp, embedReal_dyadicAffOp, midpoint]; congr 1; norm_num

@[simp] theorem embedEuclid_dyadicMid (x y : DyadicPlane) :
    embedEuclid (dyadicMid x y) = midpoint ℝ (embedEuclid x) (embedEuclid y) := by
  rw [dyadicMid_eq_dyadicAffOp, embedEuclid_dyadicAffOp, midpoint]; congr 1; norm_num

theorem isDyadicConvex_real_preimage {n : ℕ} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) :
    IsDyadicConvex (embedReal n ⁻¹' S) := fun _ hx _ hy ↦ by
  change embedReal n (dyadicMid _ _) ∈ S
  rw [embedReal_dyadicMid, midpoint_eq_smul_add, invOf_eq_inv, smul_add]
  exact hS hx hy (by norm_num) (by norm_num) (by norm_num)

/-! ### $\mathcal{CB}$-Mode Homomorphisms and Isomorphisms -/

section MidMorphisms

variable {V A V' A' V'' A'' : Type*} [AddCommGroup V] [Module DyadicRat V] [AddTorsor V A]
  [AddCommGroup V'] [Module DyadicRat V'] [AddTorsor V' A']
  [AddCommGroup V''] [Module DyadicRat V''] [AddTorsor V'' A'']

/-- A homomorphism of dyadic subsets preserving `dyadicMid`. -/
structure DyadicMidHom (B : Set A) (C : Set A') where
  /-- Underlying map `B → C`. -/
  toFun : B → C
  /-- Compatibility with `dyadicMid`. -/
  map_mid' : ∀ (x y : B) (hxy : dyadicMid x.1 y.1 ∈ B),
    (toFun ⟨dyadicMid x.1 y.1, hxy⟩ : A') = dyadicMid (toFun x).1 (toFun y).1

instance (B : Set A) (C : Set A') : FunLike (DyadicMidHom B C) B C where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem DyadicMidHom.ext {B : Set A} {C : Set A'} {f g : DyadicMidHom B C}
    (h : ∀ x : B, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity `DyadicMidHom`. -/
def DyadicMidHom.id (B : Set A) : DyadicMidHom B B := ⟨fun x ↦ x, fun _ _ _ ↦ rfl⟩

/-- Composition of `DyadicMidHom`s. -/
def DyadicMidHom.comp {B : Set A} {C : Set A'} {D : Set A''}
    (g : DyadicMidHom C D) (f : DyadicMidHom B C) : DyadicMidHom B D where
  toFun x := g (f x)
  map_mid' x y hxy := by
    have hfx_eq := f.map_mid' x y hxy
    have hmem : dyadicMid (f x).1 (f y).1 ∈ C := hfx_eq ▸ (f ⟨dyadicMid x.1 y.1, hxy⟩).2
    rw [show f ⟨dyadicMid x.1 y.1, hxy⟩ = ⟨dyadicMid (f x).1 (f y).1, hmem⟩ from Subtype.ext hfx_eq]
    exact g.map_mid' (f x) (f y) hmem

theorem DyadicMidHom.map_mid_val {B : Set A} {C : Set A'} (f : DyadicMidHom B C)
    (x y : B) (hxy : dyadicMid x.1 y.1 ∈ B) :
    (f ⟨dyadicMid x.1 y.1, hxy⟩ : A') = dyadicMid (f x).1 (f y).1 := f.map_mid' x y hxy

/-- On dyadic convex sets, a `DyadicMidHom` preserves all `dyadicAffOp d` with $0 \le d \le 1$. -/
theorem DyadicMidHom.map_dyadicAffOp {B : Set A} {C : Set A'} (hB : IsDyadicConvex B)
    (f : DyadicMidHom B C) (x y : B) {d : DyadicRat} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (f ⟨dyadicAffOp d x.1 y.1, dyadicAffOp_mem_of_isDyadicConvex hB x.2 y.2 hd0 hd1⟩ : A') =
      dyadicAffOp d (f x).1 (f y).1 := by
  obtain ⟨k, m, hm, rfl⟩ := exists_nat_mul_half_pow hd0 hd1
  have key : ∀ (j n : ℕ), n ≤ 2 ^ j →
      ∀ hmem : dyadicAffOp ((n : DyadicRat) * half ^ j) x.1 y.1 ∈ B,
      (f ⟨dyadicAffOp ((n : DyadicRat) * half ^ j) x.1 y.1, hmem⟩ : A') =
        dyadicAffOp ((n : DyadicRat) * half ^ j) (f x).1 (f y).1 := by
    intro j; induction j with
    | zero => intro n hn _; rw [pow_zero] at hn; interval_cases n <;> simp
    | succ j ih =>
      intro n hn hmem; by_cases hnj : n ≤ 2 ^ j
      · have heq : dyadicAffOp ((n : DyadicRat) * half ^ (j + 1)) x.1 y.1 =
            dyadicMid x.1 (dyadicAffOp ((n : DyadicRat) * half ^ j) x.1 y.1) := by
          rw [step_half_succ, dyadicMid_left_dyadicAffOp]
        have hmem_j := dyadicAffOp_dyadic_unit_mem hB x.2 y.2 j n hnj
        rw [show (⟨dyadicAffOp ((n : DyadicRat) * half ^ (j + 1)) x.1 y.1, hmem⟩ : B) =
            ⟨dyadicMid x.1 (dyadicAffOp ((n : DyadicRat) * half ^ j) x.1 y.1), heq ▸ hmem⟩ from
            Subtype.ext heq, f.map_mid_val x ⟨_, hmem_j⟩ _, ih n hnj hmem_j,
          dyadicMid_left_dyadicAffOp, ← step_half_succ]
      · have hmgt : 2 ^ j < n := Nat.lt_of_not_ge hnj
        have hn'le : n - 2 ^ j ≤ 2 ^ j := by rw [pow_succ'] at hn; omega
        have heq : dyadicAffOp ((n : DyadicRat) * half ^ (j + 1)) x.1 y.1 =
            dyadicMid (dyadicAffOp (((n - 2 ^ j : ℕ) : DyadicRat) * half ^ j) x.1 y.1) y.1 := by
          rw [step_half_succ_sub hmgt, dyadicMid_dyadicAffOp_right]
        have hmem_j := dyadicAffOp_dyadic_unit_mem hB x.2 y.2 j (n - 2 ^ j) hn'le
        rw [show (⟨dyadicAffOp ((n : DyadicRat) * half ^ (j + 1)) x.1 y.1, hmem⟩ : B) =
            ⟨dyadicMid (dyadicAffOp (((n - 2 ^ j : ℕ) : DyadicRat) * half ^ j) x.1 y.1) y.1,
              heq ▸ hmem⟩ from Subtype.ext heq, f.map_mid_val ⟨_, hmem_j⟩ y _,
          ih (n - 2 ^ j) hn'le hmem_j, dyadicMid_dyadicAffOp_right, ← step_half_succ_sub hmgt]
  exact key k m hm _

/-- An isomorphism (`≃∘`) of dyadic subsets preserving `dyadicMid` in both directions. -/
structure DyadicMidEquiv (B : Set A) (C : Set A') extends B ≃ C where
  /-- Forward preservation of `dyadicMid`. -/
  map_mid' : ∀ (x y : B) (hxy : dyadicMid x.1 y.1 ∈ B),
    (toFun ⟨dyadicMid x.1 y.1, hxy⟩ : A') = dyadicMid (toFun x).1 (toFun y).1
  /-- Inverse preservation of `dyadicMid`. -/
  inv_map_mid' : ∀ (u v : C) (huv : dyadicMid u.1 v.1 ∈ C),
    (invFun ⟨dyadicMid u.1 v.1, huv⟩ : A) = dyadicMid (invFun u).1 (invFun v).1

/-- Infix notation for `DyadicMidEquiv`, an isomorphism of dyadic convex sets. -/
scoped infixr:25 " ≃∘ " => DyadicMidEquiv

instance (B : Set A) (C : Set A') : EquivLike (B ≃∘ C) B C where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext] theorem DyadicMidEquiv.ext {B : Set A} {C : Set A'} {e₁ e₂ : B ≃∘ C}
    (h : ∀ x : B, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp] theorem DyadicMidEquiv.coe_toEquiv {B : Set A} {C : Set A'} (e : B ≃∘ C) (x : B) :
    e.toEquiv x = e x := rfl
theorem DyadicMidEquiv.toEquiv_symm_apply {B : Set A} {C : Set A'} (e : B ≃∘ C)
    (u : C) : e.toEquiv.symm u = e.invFun u := rfl

/-- View a `DyadicMidEquiv` as a `DyadicMidHom`. -/
def DyadicMidEquiv.toDyadicMidHom {B : Set A} {C : Set A'} (e : B ≃∘ C) : DyadicMidHom B C :=
  ⟨e, e.map_mid'⟩

/-- Construct a `DyadicMidEquiv` between dyadic convex sets from a midpoint-preserving bijection. -/
def DyadicMidEquiv.ofConvex {B : Set A} {C : Set A'} (hB : IsDyadicConvex B)
    (hC : IsDyadicConvex C) (e : B ≃ C)
    (hmap : ∀ x y : B, e ⟨dyadicMid x.1 y.1, hB x.2 y.2⟩ =
      ⟨dyadicMid (e x).1 (e y).1, hC (e x).2 (e y).2⟩) : B ≃∘ C where
  toEquiv := e; map_mid' x y _ := congrArg Subtype.val (hmap x y)
  inv_map_mid' u v huv := by
    have h := hmap (e.symm u) (e.symm v); simp only [Equiv.apply_symm_apply] at h
    rw [show (⟨dyadicMid u.1 v.1, hC u.2 v.2⟩ : C) = ⟨dyadicMid u.1 v.1, huv⟩ from rfl] at h
    have hinv := congrArg e.symm h; rw [Equiv.symm_apply_apply] at hinv
    exact congrArg Subtype.val hinv.symm

/-- Reflexivity for `DyadicMidEquiv`. -/
def DyadicMidEquiv.refl (B : Set A) : B ≃∘ B := ⟨Equiv.refl B, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
@[simp] theorem DyadicMidEquiv.refl_apply (B : Set A) (x : B) :
    DyadicMidEquiv.refl B x = x := rfl

/-- Symmetry for `DyadicMidEquiv`. -/
def DyadicMidEquiv.symm {B : Set A} {C : Set A'} (e : B ≃∘ C) : C ≃∘ B :=
  ⟨e.toEquiv.symm, e.inv_map_mid', e.map_mid'⟩
@[simp] theorem DyadicMidEquiv.symm_apply_apply {B : Set A} {C : Set A'} (e : B ≃∘ C) (x : B) :
    e.symm (e x) = x := e.left_inv x
@[simp] theorem DyadicMidEquiv.apply_symm_apply {B : Set A} {C : Set A'} (e : B ≃∘ C) (u : C) :
    e (e.symm u) = u := e.right_inv u

/-- Transitivity for `DyadicMidEquiv`. -/
def DyadicMidEquiv.trans {B : Set A} {C : Set A'} {D : Set A''}
    (e₁ : B ≃∘ C) (e₂ : C ≃∘ D) : B ≃∘ D :=
  ⟨e₁.toEquiv.trans e₂.toEquiv,
   fun x y hxy ↦ (e₂.toDyadicMidHom.comp e₁.toDyadicMidHom).map_mid' x y hxy,
   fun u v huv ↦ (e₁.symm.toDyadicMidHom.comp e₂.symm.toDyadicMidHom).map_mid' u v huv⟩
@[simp] theorem DyadicMidEquiv.trans_apply {B : Set A} {C : Set A'} {D : Set A''}
    (e₁ : B ≃∘ C) (e₂ : C ≃∘ D) (x : B) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
@[simp] theorem DyadicMidEquiv.trans_symm {B : Set A} {C : Set A'} {D : Set A''}
    (e₁ : B ≃∘ C) (e₂ : C ≃∘ D) (u : D) : (e₁.trans e₂).symm u = e₁.symm (e₂.symm u) := rfl

theorem DyadicMidEquiv.map_mid {B : Set A} {C : Set A'} (hB : IsDyadicConvex B)
    (hC : IsDyadicConvex C) (e : B ≃∘ C) (x y : B) :
    e ⟨dyadicMid x.1 y.1, hB x.2 y.2⟩ = ⟨dyadicMid (e x).1 (e y).1, hC (e x).2 (e y).2⟩ :=
  Subtype.ext (e.map_mid' x y (hB x.2 y.2))

theorem DyadicMidEquiv.map_dyadicAffOp {B : Set A} {C : Set A'} (hB : IsDyadicConvex B)
    (e : B ≃∘ C) (x y : B) {d : DyadicRat} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (e ⟨dyadicAffOp d x.1 y.1, dyadicAffOp_mem_of_isDyadicConvex hB x.2 y.2 hd0 hd1⟩ : A') =
      dyadicAffOp d (e x).1 (e y).1 := e.toDyadicMidHom.map_dyadicAffOp hB x y hd0 hd1

/-- Restricting an affine $\mathbb{D}$-equivalence `φ` to `B` and `C` when `φ '' B = C`. -/
def DyadicMidEquiv.equivOfAffineEquiv (φ : A ≃ᵃ[DyadicRat] A') {B : Set A} {C : Set A'}
    (hBC : φ '' B = C) : B ≃∘ C where
  toFun x := ⟨φ x.1, hBC ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun u := ⟨φ.symm u.1, by
    have hu : u.1 ∈ φ '' B := hBC.symm ▸ u.2; obtain ⟨x, hx, hxu⟩ := hu
    simpa [← hxu] using hx⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv u := Subtype.ext (φ.apply_symm_apply u.1)
  map_mid' x y _ := by simp [map_dyadicMid_affineEquiv]
  inv_map_mid' u v _ := by simp [map_dyadicMid_affineEquiv]

@[simp] theorem DyadicMidEquiv.equivOfAffineEquiv_apply (φ : A ≃ᵃ[DyadicRat] A')
    {B : Set A} {C : Set A'} (hBC : φ '' B = C) (x : B) :
    (DyadicMidEquiv.equivOfAffineEquiv φ hBC x : A') = φ x.1 := rfl
@[simp] theorem DyadicMidEquiv.equivOfAffineEquiv_symm_apply (φ : A ≃ᵃ[DyadicRat] A')
    {B : Set A} {C : Set A'} (hBC : φ '' B = C) (u : C) :
    ((DyadicMidEquiv.equivOfAffineEquiv φ hBC).symm u : A) = φ.symm u.1 := rfl

/-- Restricting an injective affine $\mathbb{D}$-map `f` to `B` and `f '' B`. -/
noncomputable def DyadicMidEquiv.ofInjectiveAffineMap (f : A →ᵃ[DyadicRat] A')
    (hf : Function.Injective f) (B : Set A) : B ≃∘ (f '' B) where
  toFun x := ⟨f x.1, x.1, x.2, rfl⟩
  invFun u := ⟨u.2.choose, u.2.choose_spec.1⟩
  left_inv x := Subtype.ext (hf (⟨f x.1, x.1, x.2, rfl⟩ : (f '' B)).2.choose_spec.2)
  right_inv u := Subtype.ext u.2.choose_spec.2
  map_mid' x y _ := by simp [map_dyadicMid_affineMap]
  inv_map_mid' u v huv := by
    apply hf; change f huv.choose = f (dyadicMid u.2.choose v.2.choose)
    rw [huv.choose_spec.2, map_dyadicMid_affineMap, u.2.choose_spec.2, v.2.choose_spec.2]

end MidMorphisms

/-! ### Convex Hulls and Geometric Dyadic Convex Sets -/

/-- The convex $\mathbb{R}$-hull $\mathrm{conv}_{\mathbb{R}}(C)$ of $C \subseteq \mathbb{D}^n$. -/
noncomputable def convRealHull {n : ℕ} (C : Set (DyadicVec n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (embedReal n '' C)
/-- The convex $\mathbb{D}$-hull $\mathrm{conv}_{\mathbb{D}}(C) = \mathrm{conv}_{\mathbb{R}}(C)
\cap \mathbb{D}^n$ of $C \subseteq \mathbb{D}^n$. -/
noncomputable def convDyadicHull {n : ℕ} (C : Set (DyadicVec n)) : Set (DyadicVec n) :=
  embedReal n ⁻¹' convRealHull C
theorem convDyadicHull_def {n : ℕ} (C : Set (DyadicVec n)) :
    convDyadicHull C = embedReal n ⁻¹' convRealHull C := rfl

/-- A subset $C \subseteq \mathbb{D}^n$ is *geometric dyadic convex* if it is the preimage
under `embedReal n` of a convex subset of $\mathbb{R}^n$. -/
def IsGeometricDyadicConvex {n : ℕ} (C : Set (DyadicVec n)) : Prop :=
  ∃ S : Set (Fin n → ℝ), Convex ℝ S ∧ C = embedReal n ⁻¹' S

theorem IsGeometricDyadicConvex.isDyadicConvex {n : ℕ} {C : Set (DyadicVec n)}
    (hC : IsGeometricDyadicConvex C) : IsDyadicConvex C := by
  obtain ⟨S, hS, rfl⟩ := hC; exact isDyadicConvex_real_preimage hS
theorem subset_convDyadicHull {n : ℕ} (C : Set (DyadicVec n)) : C ⊆ convDyadicHull C :=
  fun _ hx ↦ subset_convexHull ℝ _ ⟨_, hx, rfl⟩
theorem convex_convRealHull {n : ℕ} (C : Set (DyadicVec n)) : Convex ℝ (convRealHull C) :=
  convex_convexHull ℝ _
theorem isDyadicConvex_convDyadicHull {n : ℕ} (C : Set (DyadicVec n)) :
    IsDyadicConvex (convDyadicHull C) := isDyadicConvex_real_preimage (convex_convRealHull C)
theorem isGeometricDyadicConvex_convDyadicHull {n : ℕ} (C : Set (DyadicVec n)) :
    IsGeometricDyadicConvex (convDyadicHull C) := ⟨convRealHull C, convex_convRealHull C, rfl⟩
@[mono, gcongr] theorem convDyadicHull_mono {n : ℕ} {C₁ C₂ : Set (DyadicVec n)} (h : C₁ ⊆ C₂) :
    convDyadicHull C₁ ⊆ convDyadicHull C₂ := Set.preimage_mono (convexHull_mono (Set.image_mono h))

theorem isGeometricDyadicConvex_iff_eq_convDyadicHull {n : ℕ} (C : Set (DyadicVec n)) :
    IsGeometricDyadicConvex C ↔ C = convDyadicHull C := by
  refine ⟨?_, fun h ↦ h ▸ isGeometricDyadicConvex_convDyadicHull C⟩
  rintro ⟨S, hS, rfl⟩
  exact Set.Subset.antisymm (subset_convDyadicHull _)
    fun _ hx ↦ convexHull_min (Set.image_preimage_subset _ _) hS hx

@[simp] theorem convDyadicHull_idem {n : ℕ} (C : Set (DyadicVec n)) :
    convDyadicHull (convDyadicHull C) = convDyadicHull C :=
  ((isGeometricDyadicConvex_iff_eq_convDyadicHull _).mp
    (isGeometricDyadicConvex_convDyadicHull C)).symm

/-- A subset $C \subseteq \mathbb{D}$ is *geometric dyadic convex* if it is the preimage under
`toRealHom` of a convex subset of $\mathbb{R}$. -/
def IsGeometricDyadicConvex1 (C : Set DyadicRat) : Prop :=
  ∃ S : Set ℝ, Convex ℝ S ∧ C = toRealHom ⁻¹' S
theorem isDyadicConvex_mulOddSubspace (k : ℕ) :
    IsDyadicConvex (mulOddSubspace k : Set DyadicRat) :=
  isDyadicConvex_of_affineSubspace (mulOddSubspace k)

theorem not_isGeometricDyadicConvex1_mulOddSubspace {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGeometricDyadicConvex1 (mulOddSubspace (2 * m + 1) : Set DyadicRat) := by
  rintro ⟨S, hS, hEq⟩
  have h0 : (0 : ℝ) ∈ S := by
    have hmem : (0 : DyadicRat) ∈ (mulOddSubspace (2 * m + 1) : Set DyadicRat) :=
      zero_mem_mulOddSubspace _
    rw [hEq] at hmem; simpa using hmem
  have hk : ((2 * m + 1 : ℕ) : ℝ) ∈ S := by
    have hmem : ((2 * m + 1 : ℕ) : DyadicRat) ∈ (mulOddSubspace (2 * m + 1) : Set DyadicRat) :=
      mem_mulOddSubspace_iff.mpr ⟨1, by simp⟩
    rw [hEq] at hmem; change toRealHom ((2 * m + 1 : ℕ) : DyadicRat) ∈ S at hmem
    rwa [map_natCast] at hmem
  have hpos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have ha : (0 : ℝ) ≤ 1 - ((2 * m + 1 : ℕ) : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ 2 * m + 1 by omega)))
  have h1S : (1 : ℝ) ∈ S := by
    have hcombo := hS h0 hk ha (inv_nonneg.mpr hpos.le) (by ring)
    rwa [smul_zero, zero_add, smul_eq_mul, inv_mul_cancel₀ hpos.ne'] at hcombo
  have h1_mem : (1 : DyadicRat) ∈ (mulOddSubspace (2 * m + 1) : Set DyadicRat) := by
    rw [hEq]; simpa using h1S
  exact one_notMem_mulOddSubspace ⟨m, rfl⟩ (by omega) h1_mem

theorem not_isGeometricDyadicConvex_mulOddSubspace_vec1 {m : ℕ} (hm : 1 ≤ m) :
    IsDyadicConvex (dyadicRatEquivVec1 '' (mulOddSubspace (2 * m + 1) : Set DyadicRat)) ∧
      ¬ IsGeometricDyadicConvex
        (dyadicRatEquivVec1 '' (mulOddSubspace (2 * m + 1) : Set DyadicRat)) := by
  refine ⟨(isDyadicConvex_mulOddSubspace _).image dyadicRatEquivVec1.toAffineMap, ?_⟩
  rintro ⟨S, hS, hEq⟩
  let ι : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun r _ ↦ r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine not_isGeometricDyadicConvex1_mulOddSubspace hm ⟨ι ⁻¹' S, hS.linear_preimage ι, ?_⟩
  ext d
  have hd : d ∈ (mulOddSubspace (2 * m + 1) : Set DyadicRat) ↔
      dyadicRatEquivVec1 d ∈
        dyadicRatEquivVec1 '' (mulOddSubspace (2 * m + 1) : Set DyadicRat) :=
    ⟨fun h ↦ ⟨d, h, rfl⟩, fun ⟨_, hx, hxd⟩ ↦ dyadicRatEquivVec1.injective hxd ▸ hx⟩
  rw [hd, hEq]; rfl

/-! ## Dyadic Polytopes, 2D Barycentric Coordinates, Intervals, and Simplices -/

/-- Canonical real extension of $\varphi \in \mathrm{GA}(n, \mathbb{D})$ to $\mathbb{R}^n$. -/
noncomputable def realExtensionOfAffineEquiv {n : ℕ}
    (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
  let M : GL (Fin n) DyadicRat := (exists_gl_add_of_affineEquiv φ).choose
  let b : DyadicVec n := (exists_gl_add_of_affineEquiv φ).choose_spec.choose
  let MR : Matrix (Fin n) (Fin n) ℝ := toRealHom.mapMatrix (M : Matrix (Fin n) (Fin n) DyadicRat)
  let MRinv : Matrix (Fin n) (Fin n) ℝ :=
    toRealHom.mapMatrix ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat)
  have hmul1 : MR * MRinv = 1 := by
    change toRealHom.mapMatrix _ * toRealHom.mapMatrix _ = 1
    rw [← map_mul toRealHom.mapMatrix, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, map_one]
  have hmul2 : MRinv * MR = 1 := by
    change toRealHom.mapMatrix _ * toRealHom.mapMatrix _ = 1
    rw [← map_mul toRealHom.mapMatrix, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, map_one]
  { toFun := fun x ↦ Matrix.vecMul x MR + embedReal n b
    invFun := fun y ↦ Matrix.vecMul (y - embedReal n b) MRinv
    left_inv := fun x ↦ by simp [Matrix.vecMul_vecMul, hmul1]
    right_inv := fun y ↦ by simp [Matrix.vecMul_vecMul, hmul2]
    linear :=
      { toFun := fun v ↦ Matrix.vecMul v MR, invFun := fun w ↦ Matrix.vecMul w MRinv
        left_inv := fun v ↦ by simp [Matrix.vecMul_vecMul, hmul1]
        right_inv := fun w ↦ by simp [Matrix.vecMul_vecMul, hmul2]
        map_add' := fun u v ↦ by simp [Matrix.add_vecMul]
        map_smul' := fun r v ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
    map_vadd' := fun p v ↦ by
      change Matrix.vecMul (v + p) MR + embedReal n b =
        Matrix.vecMul v MR + (Matrix.vecMul p MR + embedReal n b)
      simp [Matrix.add_vecMul, add_assoc] }

private theorem realExtensionOfAffineEquiv_apply {n : ℕ}
    (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) (y : Fin n → ℝ) :
    realExtensionOfAffineEquiv φ y =
      Matrix.vecMul y (toRealHom.mapMatrix
        ((exists_gl_add_of_affineEquiv φ).choose : Matrix (Fin n) (Fin n) DyadicRat)) +
      embedReal n (exists_gl_add_of_affineEquiv φ).choose_spec.choose := rfl

@[simp] theorem realExtensionOfAffineEquiv_embedReal {n : ℕ}
    (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) (x : DyadicVec n) :
    realExtensionOfAffineEquiv φ (embedReal n x) = embedReal n (φ x) := by
  have hspec := (exists_gl_add_of_affineEquiv φ).choose_spec.choose_spec
  rw [realExtensionOfAffineEquiv_apply, ← embedReal_vecMul, ← embedReal_add]; congr 1
  conv_rhs => rw [hspec, dyadicAffineOfMatrix_apply]

@[simp] theorem realExtensionOfAffineEquiv_symm_embedReal {n : ℕ}
    (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) (y : DyadicVec n) :
    (realExtensionOfAffineEquiv φ).symm (embedReal n y) = embedReal n (φ.symm y) := by
  apply (realExtensionOfAffineEquiv φ).injective
  rw [AffineEquiv.apply_symm_apply, realExtensionOfAffineEquiv_embedReal,
    AffineEquiv.apply_symm_apply]

/-- A *dyadic polytope* generated by a finite vertex set $V \subseteq \mathbb{D}^n$. -/
noncomputable def dyadicPolytope {n : ℕ} (V : Finset (DyadicVec n)) : Set (DyadicVec n) :=
  embedReal n ⁻¹' convexHull ℝ (embedReal n '' (V : Set (DyadicVec n)))

theorem dyadicPolytope_def {n : ℕ} (V : Finset (DyadicVec n)) :
    dyadicPolytope V = embedReal n ⁻¹' convexHull ℝ (embedReal n '' (V : Set (DyadicVec n))) := rfl

@[simp] theorem mem_dyadicPolytope_iff {n : ℕ} (V : Finset (DyadicVec n)) (x : DyadicVec n) :
    x ∈ dyadicPolytope V ↔ embedReal n x ∈ convexHull ℝ (embedReal n '' (V : Set (DyadicVec n))) :=
  Iff.rfl

theorem subset_dyadicPolytope {n : ℕ} (V : Finset (DyadicVec n)) :
    (V : Set (DyadicVec n)) ⊆ dyadicPolytope V := subset_convDyadicHull _
theorem isGeometricDyadicConvex_dyadicPolytope {n : ℕ} (V : Finset (DyadicVec n)) :
    IsGeometricDyadicConvex (dyadicPolytope V) := isGeometricDyadicConvex_convDyadicHull _
theorem isDyadicConvex_dyadicPolytope {n : ℕ} (V : Finset (DyadicVec n)) :
    IsDyadicConvex (dyadicPolytope V) := isDyadicConvex_convDyadicHull _
theorem dyadicPolytope_eq_convDyadicHull {n : ℕ} (V : Finset (DyadicVec n)) :
    dyadicPolytope V = convDyadicHull (dyadicPolytope V) :=
  (isGeometricDyadicConvex_iff_eq_convDyadicHull _).mp (isGeometricDyadicConvex_dyadicPolytope V)
theorem convRealHull_dyadicPolytope {n : ℕ} (V : Finset (DyadicVec n)) :
    convRealHull (dyadicPolytope V) = convexHull ℝ (embedReal n '' (V : Set (DyadicVec n))) :=
  Set.Subset.antisymm (convexHull_min (fun _ ⟨_, hx, h⟩ ↦ h ▸ hx) (convex_convexHull ℝ _))
    (convexHull_mono (Set.image_mono (subset_dyadicPolytope V)))

/-- Every affine automorphism $\varphi \in \mathrm{GA}(n, \mathbb{D})$ sends `dyadicPolytope V`
onto `dyadicPolytope (V.image φ)`. -/
theorem image_dyadicPolytope_of_affineEquiv {n : ℕ} [DecidableEq (DyadicVec n)]
    (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) (V : Finset (DyadicVec n)) :
    φ '' dyadicPolytope V = dyadicPolytope (V.image φ) := by
  let Φ := realExtensionOfAffineEquiv φ
  have himg : Φ.toAffineMap '' (embedReal n '' (V : Set (DyadicVec n))) =
      embedReal n '' ((V.image φ : Finset (DyadicVec n)) : Set (DyadicVec n)) := by
    ext y; simp only [Finset.coe_image, Set.mem_image, AffineEquiv.coe_toAffineMap,
      exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (realExtensionOfAffineEquiv_embedReal φ x).symm.trans hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (realExtensionOfAffineEquiv_embedReal φ x).trans hxy⟩⟩
  ext y; rw [Set.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  · subst hxy
    rw [mem_dyadicPolytope_iff, ← realExtensionOfAffineEquiv_embedReal φ x, ← himg,
      ← AffineMap.image_convexHull]
    exact ⟨embedReal n x, hx, rfl⟩
  · rw [mem_dyadicPolytope_iff]
    have hy' : Φ (embedReal n (φ.symm y)) ∈
        Φ.toAffineMap '' convexHull ℝ (embedReal n '' (V : Set (DyadicVec n))) := by
      rw [realExtensionOfAffineEquiv_embedReal, φ.apply_symm_apply, AffineMap.image_convexHull,
        himg]
      exact hy
    obtain ⟨z, hz, hzy⟩ := hy'; exact Φ.injective hzy ▸ hz

/-- Every affine equivalence $\varphi \in \mathrm{GA}(n, \mathbb{D})$ induces a `DyadicMidEquiv`
between `dyadicPolytope V` and `dyadicPolytope (V.image φ)`. -/
noncomputable def dyadicPolytopeEquivOfAffineEquiv {n : ℕ} [DecidableEq (DyadicVec n)]
    (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) (V : Finset (DyadicVec n)) :
    dyadicPolytope V ≃∘ dyadicPolytope (V.image φ) :=
  DyadicMidEquiv.equivOfAffineEquiv φ (image_dyadicPolytope_of_affineEquiv φ V)

/-- The $2 \times 2$ determinant $u_0 v_1 - u_1 v_0$ on $\mathbb{R}^2$. -/
noncomputable def det2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0
theorem det2_def (u v : Fin 2 → ℝ) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- First barycentric coordinate $t_1$ of $x \in \mathbb{R}^2$ relative to $(v_0, v_1, v_2)$. -/
noncomputable def bary1 (v₀ v₁ v₂ x : Fin 2 → ℝ) : ℝ :=
  det2 (x - v₀) (v₂ - v₀) / det2 (v₁ - v₀) (v₂ - v₀)
/-- Second barycentric coordinate $t_2$ of $x \in \mathbb{R}^2$ relative to $(v_0, v_1, v_2)$. -/
noncomputable def bary2 (v₀ v₁ v₂ x : Fin 2 → ℝ) : ℝ :=
  det2 (v₁ - v₀) (x - v₀) / det2 (v₁ - v₀) (v₂ - v₀)
/-- Zeroth barycentric coordinate $t_0 = 1 - t_1 - t_2$ relative to $(v_0, v_1, v_2)$. -/
noncomputable def bary0 (v₀ v₁ v₂ x : Fin 2 → ℝ) : ℝ :=
  1 - bary1 v₀ v₁ v₂ x - bary2 v₀ v₁ v₂ x

theorem bary_sum_eq_one (v₀ v₁ v₂ x : Fin 2 → ℝ) :
    bary0 v₀ v₁ v₂ x + bary1 v₀ v₁ v₂ x + bary2 v₀ v₁ v₂ x = 1 := by rw [bary0]; ring

private theorem bary1_affine (v₀ v₁ v₂ x y : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary1 v₀ v₁ v₂ (a • x + b • y) = a * bary1 v₀ v₁ v₂ x + b * bary1 v₀ v₁ v₂ y := by
  have hb : b = 1 - a := eq_sub_of_add_eq' hab; subst hb
  simp only [bary1, det2_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem bary2_affine (v₀ v₁ v₂ x y : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary2 v₀ v₁ v₂ (a • x + b • y) = a * bary2 v₀ v₁ v₂ x + b * bary2 v₀ v₁ v₂ y := by
  have hb : b = 1 - a := eq_sub_of_add_eq' hab; subst hb
  simp only [bary2, det2_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem bary0_affine (v₀ v₁ v₂ x y : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary0 v₀ v₁ v₂ (a • x + b • y) = a * bary0 v₀ v₁ v₂ x + b * bary0 v₀ v₁ v₂ y := by
  have hb : b = 1 - a := eq_sub_of_add_eq' hab; subst hb
  simp only [bary0, bary1_affine v₀ v₁ v₂ x y hab, bary2_affine v₀ v₁ v₂ x y hab]; ring

theorem bary_combo_eq {v₀ v₁ v₂ : Fin 2 → ℝ} (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0)
    (x : Fin 2 → ℝ) :
    bary0 v₀ v₁ v₂ x • v₀ + bary1 v₀ v₁ v₂ x • v₁ + bary2 v₀ v₁ v₂ x • v₂ = x := by
  ext i; simp only [bary0, bary1, bary2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hdet]
  have hi : i = 0 ∨ i = 1 := match i with | 0 => Or.inl rfl | 1 => Or.inr rfl
  rcases hi with rfl | rfl <;> simp only [det2_def, Pi.sub_apply] <;> ring

private theorem bary_v0 {v₀ v₁ v₂ : Fin 2 → ℝ} :
    bary0 v₀ v₁ v₂ v₀ = 1 ∧ bary1 v₀ v₁ v₂ v₀ = 0 ∧ bary2 v₀ v₁ v₂ v₀ = 0 := by
  simp [bary0, bary1, bary2, det2_def]

private theorem bary_v1 {v₀ v₁ v₂ : Fin 2 → ℝ} (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    bary0 v₀ v₁ v₂ v₁ = 0 ∧ bary1 v₀ v₁ v₂ v₁ = 1 ∧ bary2 v₀ v₁ v₂ v₁ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [bary0, bary1, bary2]; rw [bary1]; rw [bary2]] <;>
    field_simp [hdet] <;> simp only [det2_def, Pi.sub_apply] <;> ring

private theorem bary_v2 {v₀ v₁ v₂ : Fin 2 → ℝ} (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    bary0 v₀ v₁ v₂ v₂ = 0 ∧ bary1 v₀ v₁ v₂ v₂ = 0 ∧ bary2 v₀ v₁ v₂ v₂ = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [bary0, bary1, bary2]; rw [bary1]; rw [bary2]] <;>
    field_simp [hdet] <;> simp only [det2_def, Pi.sub_apply] <;> ring

/-- Three points $v_0, v_1, v_2 \in \mathbb{R}^2$ are affinely independent over $\mathbb{R}$ if
and only if $\det(v_1 - v_0, v_2 - v_0) \neq 0$. -/
theorem affineIndependent_real_triangle_iff_det2_ne_zero (v₀ v₁ v₂ : Fin 2 → ℝ) :
    AffineIndependent ℝ ![v₀, v₁, v₂] ↔ det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![v₀, v₁, v₂] 0, Fintype.linearIndependent_iff]
  have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h2m : ![v₀, v₁, v₂] 2 = v₂ := rfl
  constructor
  · intro h hdet
    have coord_eq : ∀ j : Fin 2, v₂ j = v₀ j ∧ v₁ j = v₀ j := fun j ↦ by
      let c : {i : Fin 3 // i ≠ 0} → ℝ := fun i ↦ if i.1 = 1 then (v₂ j - v₀ j) else -(v₁ j - v₀ j)
      have hsum : ∑ i : {i : Fin 3 // i ≠ 0}, c i • (![v₀, v₁, v₂] i.1 -ᵥ ![v₀, v₁, v₂] 0) = 0 := by
        rw [huniv, Finset.sum_pair (by decide)]
        ext k
        rcases (match k with | 0 => Or.inl rfl | 1 => Or.inr rfl : k = 0 ∨ k = 1) with rfl | rfl <;>
          rcases (match j with | 0 => Or.inl rfl | 1 => Or.inr rfl : j = 0 ∨ j = 1) with rfl | rfl
        · simp [c]; ring
        · calc (c ⟨1, by decide⟩ • (![v₀, v₁, v₂] 1 -ᵥ ![v₀, v₁, v₂] 0) +
                c ⟨2, by decide⟩ • (![v₀, v₁, v₂] 2 -ᵥ ![v₀, v₁, v₂] 0)) 0
              = det2 (v₁ - v₀) (v₂ - v₀) := by simp [c, det2_def, h2m]; ring
            _ = 0 := hdet
        · calc (c ⟨1, by decide⟩ • (![v₀, v₁, v₂] 1 -ᵥ ![v₀, v₁, v₂] 0) +
                c ⟨2, by decide⟩ • (![v₀, v₁, v₂] 2 -ᵥ ![v₀, v₁, v₂] 0)) 1
              = -det2 (v₁ - v₀) (v₂ - v₀) := by simp [c, det2_def, h2m]; ring
            _ = 0 := by rw [hdet, neg_zero]
        · simp [c, h2m]; ring
      have hc := h c hsum
      have h2c : -(v₁ j - v₀ j) = 0 := by simpa [c] using hc ⟨2, by decide⟩
      exact ⟨sub_eq_zero.mp (by simpa [c] using hc ⟨1, by decide⟩), by linarith⟩
    have hsum_triv : ∑ i : {i : Fin 3 // i ≠ 0},
        (1 : ℝ) • (![v₀, v₁, v₂] i.1 -ᵥ ![v₀, v₁, v₂] 0) = 0 := by
      rw [huniv, Finset.sum_pair (by decide)]
      ext k
      rcases (match k with | 0 => Or.inl rfl | 1 => Or.inr rfl : k = 0 ∨ k = 1) with rfl | rfl <;>
        simp [(coord_eq 0).1, (coord_eq 0).2, (coord_eq 1).1, (coord_eq 1).2]
    have h1 := h (fun _ ↦ 1) hsum_triv ⟨1, by decide⟩; norm_num at h1
  · intro hdet c hsum i; rw [huniv, Finset.sum_pair (by decide)] at hsum
    have h0 : c ⟨1, by decide⟩ * (v₁ 0 - v₀ 0) + c ⟨2, by decide⟩ * (v₂ 0 - v₀ 0) = 0 := by
      simpa using congrFun hsum 0
    have h1 : c ⟨1, by decide⟩ * (v₁ 1 - v₀ 1) + c ⟨2, by decide⟩ * (v₂ 1 - v₀ 1) = 0 := by
      simpa using congrFun hsum 1
    have hc1 : c ⟨1, by decide⟩ = 0 :=
      (mul_eq_zero.mp (by
        simp only [det2_def, Pi.sub_apply]
        linear_combination (v₂ 1 - v₀ 1) * h0 - (v₂ 0 - v₀ 0) * h1)).resolve_right hdet
    have hc2 : c ⟨2, by decide⟩ = 0 :=
      (mul_eq_zero.mp (by
        simp only [det2_def, Pi.sub_apply]
        linear_combination -(v₁ 1 - v₀ 1) * h0 + (v₁ 0 - v₀ 0) * h1)).resolve_right hdet
    rcases i with ⟨idx, hidx⟩; fin_cases idx <;> [exact absurd rfl hidx; exact hc1; exact hc2]

/-- **2D Cramer barycentric characterization**: for non-collinear vertices
$v_0, v_1, v_2 \in \mathbb{R}^2$, $x \in \mathrm{conv}\{v_0, v_1, v_2\}$ iff all three
barycentric coordinates are nonnegative. -/
theorem mem_convexHull_triangle_iff_bary {v₀ v₁ v₂ : Fin 2 → ℝ}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set (Fin 2 → ℝ)) ↔
      0 ≤ bary0 v₀ v₁ v₂ x ∧ 0 ≤ bary1 v₀ v₁ v₂ x ∧ 0 ≤ bary2 v₀ v₁ v₂ x := by
  constructor
  · intro hx
    let S : Set (Fin 2 → ℝ) :=
      {y | 0 ≤ bary0 v₀ v₁ v₂ y ∧ 0 ≤ bary1 v₀ v₁ v₂ y ∧ 0 ≤ bary2 v₀ v₁ v₂ y}
    have hconv : Convex ℝ S := fun p hp q hq a b ha hb hab ↦
      ⟨by rw [bary0_affine v₀ v₁ v₂ p q hab]; positivity [hp.1, hq.1],
       by rw [bary1_affine v₀ v₁ v₂ p q hab]; positivity [hp.2.1, hq.2.1],
       by rw [bary2_affine v₀ v₁ v₂ p q hab]; positivity [hp.2.2, hq.2.2]⟩
    have hsub : ({v₀, v₁, v₂} : Set (Fin 2 → ℝ)) ⊆ S := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨by linarith [bary_v0 (v₀ := y) (v₁ := v₁) (v₂ := v₂)],
          by linarith [bary_v0 (v₀ := y) (v₁ := v₁) (v₂ := v₂)],
          by linarith [bary_v0 (v₀ := y) (v₁ := v₁) (v₂ := v₂)]⟩
      · exact ⟨by linarith [bary_v1 hdet], by linarith [bary_v1 hdet], by linarith [bary_v1 hdet]⟩
      · exact ⟨by linarith [bary_v2 hdet], by linarith [bary_v2 hdet], by linarith [bary_v2 hdet]⟩
    exact convexHull_min hsub hconv hx
  · rintro ⟨h0, h1, h2⟩
    refine mem_convexHull_of_exists_fintype (ι := Fin 3)
      ![bary0 v₀ v₁ v₂ x, bary1 v₀ v₁ v₂ x, bary2 v₀ v₁ v₂ x] ![v₀, v₁, v₂]
      (fun i ↦ by fin_cases i <;> assumption) ?_ (fun i ↦ by fin_cases i <;> simp) ?_
    · rw [Fin.sum_univ_three]; exact bary_sum_eq_one v₀ v₁ v₂ x
    · rw [Fin.sum_univ_three]; exact bary_combo_eq hdet x

theorem mem_dyadicPolytope_triangle_iff_bary {v₀ v₁ v₂ : DyadicPlane}
    (hdet : det2 (embedReal 2 v₁ - embedReal 2 v₀) (embedReal 2 v₂ - embedReal 2 v₀) ≠ 0)
    (x : DyadicPlane) :
    x ∈ dyadicPolytope {v₀, v₁, v₂} ↔
      0 ≤ bary0 (embedReal 2 v₀) (embedReal 2 v₁) (embedReal 2 v₂) (embedReal 2 x) ∧
      0 ≤ bary1 (embedReal 2 v₀) (embedReal 2 v₁) (embedReal 2 v₂) (embedReal 2 x) ∧
      0 ≤ bary2 (embedReal 2 v₀) (embedReal 2 v₁) (embedReal 2 v₂) (embedReal 2 x) := by
  rw [mem_dyadicPolytope_iff, show embedReal 2 '' (({v₀, v₁, v₂} : Finset _) : Set _) =
    {embedReal 2 v₀, embedReal 2 v₁, embedReal 2 v₂} by
      simp [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]]
  exact mem_convexHull_triangle_iff_bary hdet (embedReal 2 x)

/-! ### Midpoint Closure, Dyadic Intervals, and Dyadic Simplices -/

section MidClosure

variable {V A V' A' : Type*} [AddCommGroup V] [Module DyadicRat V] [AddTorsor V A]
  [AddCommGroup V'] [Module DyadicRat V'] [AddTorsor V' A']

/-- The $\circ$-subalgebra (dyadic convex set) generated by $S$ under `dyadicMid`. -/
def dyadicMidClosure (S : Set A) : Set A := ⋂₀ {B : Set A | S ⊆ B ∧ IsDyadicConvex B}

theorem dyadicMidClosure_def (S : Set A) :
    dyadicMidClosure S = ⋂₀ {B : Set A | S ⊆ B ∧ IsDyadicConvex B} := rfl
theorem subset_dyadicMidClosure (S : Set A) : S ⊆ dyadicMidClosure S :=
  Set.subset_sInter fun _ h ↦ h.1
theorem isDyadicConvex_dyadicMidClosure (S : Set A) : IsDyadicConvex (dyadicMidClosure S) :=
  isDyadicConvex_sInter fun _ h ↦ h.2
theorem dyadicMidClosure_min {S B : Set A} (hSB : S ⊆ B) (hB : IsDyadicConvex B) :
    dyadicMidClosure S ⊆ B := Set.sInter_subset_of_mem ⟨hSB, hB⟩
theorem dyadicMidClosure_eq_self_iff (S : Set A) : dyadicMidClosure S = S ↔ IsDyadicConvex S :=
  ⟨fun h ↦ h ▸ isDyadicConvex_dyadicMidClosure S,
   fun h ↦ Set.Subset.antisymm (dyadicMidClosure_min Set.Subset.rfl h) (subset_dyadicMidClosure S)⟩

theorem image_dyadicMidClosure (f : A →ᵃ[DyadicRat] A') (S : Set A) :
    f '' dyadicMidClosure S = dyadicMidClosure (f '' S) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [Set.image_subset_iff]
    exact dyadicMidClosure_min (Set.image_subset_iff.mp (subset_dyadicMidClosure (f '' S)))
      ((isDyadicConvex_dyadicMidClosure (f '' S)).preimage f)
  · exact dyadicMidClosure_min (Set.image_mono (subset_dyadicMidClosure S))
      ((isDyadicConvex_dyadicMidClosure S).image f)

end MidClosure

/-- A closed dyadic interval $[a, b] \subseteq \mathbb{D}$. -/
def dyadicInterval (a b : DyadicRat) : Set DyadicRat := Set.Icc a b
/-- The canonical dyadic interval $\mathbb{D}_k = [0, k] \subseteq \mathbb{D}$. -/
def dyadicIntervalK (k : ℕ) : Set DyadicRat := Set.Icc 0 (k : DyadicRat)
/-- A closed dyadic interval $[a, b]$ viewed inside $\mathbb{D}^1$. -/
def dyadicIntervalVec (a b : DyadicRat) : Set (DyadicVec 1) :=
  dyadicRatEquivVec1 '' dyadicInterval a b
/-- The canonical dyadic interval $\mathbb{D}_k$ viewed inside $\mathbb{D}^1$. -/
def dyadicIntervalVecK (k : ℕ) : Set (DyadicVec 1) := dyadicIntervalVec 0 (k : DyadicRat)

theorem isDyadicConvex_dyadicInterval (a b : DyadicRat) : IsDyadicConvex (dyadicInterval a b) := by
  intro x hx y hy; rw [dyadicMid_module]
  have hmid : ((half * (x + y) : DyadicRat) : ℚ) = ((x : ℚ) + (y : ℚ)) / 2 := by
    change (half : ℚ) * ((x : ℚ) + (y : ℚ)) = _; rw [half_coe]; ring
  change (a : ℚ) ≤ ((half * (x + y) : DyadicRat) : ℚ) ∧
    ((half * (x + y) : DyadicRat) : ℚ) ≤ (b : ℚ)
  rw [hmid]
  have hx' : (a : ℚ) ≤ (x : ℚ) ∧ (x : ℚ) ≤ (b : ℚ) := hx
  have hy' : (a : ℚ) ≤ (y : ℚ) ∧ (y : ℚ) ≤ (b : ℚ) := hy
  exact ⟨by linarith, by linarith⟩

theorem isGeometricDyadicConvex_dyadicIntervalVec (a b : DyadicRat) :
    IsGeometricDyadicConvex (dyadicIntervalVec a b) := by
  let ι : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  refine ⟨ι ⁻¹' Set.Icc (toRealHom a) (toRealHom b), (convex_Icc _ _).linear_preimage ι, ?_⟩
  ext v
  have hmem : v ∈ dyadicIntervalVec a b ↔ a ≤ v 0 ∧ v 0 ≤ b :=
    ⟨fun ⟨_, hd, h⟩ ↦ h ▸ hd, fun hv ↦ ⟨v 0, hv, funext fun i ↦ by fin_cases i; rfl⟩⟩
  rw [hmem]; change _ ↔ toRealHom a ≤ toRealHom (v 0) ∧ toRealHom (v 0) ≤ toRealHom b
  simp only [toRealHom_strictMono.le_iff_le]

/-- Equivalence between `dyadicInterval a b` and `dyadicIntervalVec a b`. -/
def dyadicIntervalEquivVec (a b : DyadicRat) : dyadicInterval a b ≃∘ dyadicIntervalVec a b :=
  DyadicMidEquiv.equivOfAffineEquiv dyadicRatEquivVec1 rfl

theorem dyadicIntervalVec_eq_dyadicPolytope {a b : DyadicRat} (hab : a ≤ b) :
    dyadicIntervalVec a b = dyadicPolytope {dyadicRatEquivVec1 a, dyadicRatEquivVec1 b} := by
  let ι : ℝ →ᵃ[ℝ] (Fin 1 → ℝ) := (LinearMap.toAffineMap {
    toFun := fun r _ ↦ r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
  have himg : embedReal 1 '' (({dyadicRatEquivVec1 a, dyadicRatEquivVec1 b} : Finset _) : Set _) =
      ι '' {toRealHom a, toRealHom b} := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.image_insert_eq, Set.image_singleton,
      show embedReal 1 (dyadicRatEquivVec1 a) = ι (toRealHom a) from funext fun _ ↦ by simp [ι],
      show embedReal 1 (dyadicRatEquivVec1 b) = ι (toRealHom b) from funext fun _ ↦ by simp [ι]]
  have hconv : convexHull ℝ (ι '' {toRealHom a, toRealHom b}) =
      ι '' Set.Icc (toRealHom a) (toRealHom b) := by
    rw [← AffineMap.image_convexHull, convexHull_pair,
      segment_eq_Icc (toRealHom_strictMono.monotone hab)]
  ext v; rw [mem_dyadicPolytope_iff, himg, hconv]
  refine ⟨fun ⟨d, hd, hdv⟩ ↦ ⟨toRealHom d,
      ⟨toRealHom_strictMono.monotone hd.1, toRealHom_strictMono.monotone hd.2⟩,
      funext fun _ ↦ by rw [← hdv]; simp [ι]⟩, fun ⟨r, hr, hrfl⟩ ↦ ?_⟩
  have hr0 : toRealHom (v 0) = r := by simpa [ι] using (congrFun hrfl 0).symm
  subst hr0
  exact ⟨v 0, ⟨toRealHom_strictMono.le_iff_le.mp hr.1, toRealHom_strictMono.le_iff_le.mp hr.2⟩,
    funext fun i ↦ by fin_cases i; rfl⟩

theorem dyadicMidClosure_zero_one :
    dyadicMidClosure ({(0 : DyadicRat), 1} : Set DyadicRat) = dyadicIntervalK 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine dyadicMidClosure_min ?_ (isDyadicConvex_dyadicInterval 0 1)
    rintro x (rfl | rfl) <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨zero_le_one, le_rfl⟩]
  · intro x hx
    have h0 : (0 : DyadicRat) ∈ dyadicMidClosure ({(0 : DyadicRat), 1} : Set DyadicRat) :=
      subset_dyadicMidClosure _ (Set.mem_insert _ _)
    have h1 : (1 : DyadicRat) ∈ dyadicMidClosure ({(0 : DyadicRat), 1} : Set DyadicRat) :=
      subset_dyadicMidClosure _ (Set.mem_insert_of_mem _ rfl)
    rw [show x = dyadicAffOp x 0 1 by simp [dyadicAffOp_module]]
    exact dyadicAffOp_mem_of_isDyadicConvex (isDyadicConvex_dyadicMidClosure _) h0 h1 hx.1
      (by simpa using hx.2)

theorem one_notMem_dyadicMidClosure_zero_three :
    (1 : DyadicRat) ∉ dyadicMidClosure ({(0 : DyadicRat), 3} : Set DyadicRat) := fun h ↦
  one_notMem_mulOddSubspace (by decide) (by decide) <|
    dyadicMidClosure_min (by
      rintro x (rfl | rfl)
      · exact zero_mem_mulOddSubspace 3
      · exact mem_mulOddSubspace_iff.mpr ⟨1, by norm_cast⟩) (isDyadicConvex_mulOddSubspace 3) h

theorem dyadicMidClosure_zero_three_ne :
    dyadicMidClosure ({(0 : DyadicRat), 3} : Set DyadicRat) ≠ dyadicIntervalK 3 := fun h ↦
  one_notMem_dyadicMidClosure_zero_three (h ▸ ⟨by change (0 : ℚ) ≤ 1; norm_num,
    by change (1 : ℚ) ≤ ((3 : ℕ) : ℚ); norm_num⟩)

/-- Standard vertices $\{(0, 0), (1, 0), (0, 1)\} \subseteq \mathbb{D}^2$. -/
def stdSimplexVertices2 : Finset DyadicPlane := {mkVec2 0 0, mkVec2 1 0, mkVec2 0 1}
/-- The standard dyadic $2$-simplex $\Delta_2^{\mathbb{D}} \subseteq \mathbb{D}^2$. -/
noncomputable def stdDyadicSimplex2 : Set DyadicPlane := dyadicPolytope stdSimplexVertices2

private theorem det2_stdSimplexVertices2 :
    det2 (embedReal 2 (mkVec2 1 0) - embedReal 2 (mkVec2 0 0))
      (embedReal 2 (mkVec2 0 1) - embedReal 2 (mkVec2 0 0)) = 1 := by
  simp [det2_def, toRealHom_apply]

theorem mem_stdDyadicSimplex2_iff (p : DyadicPlane) :
    p ∈ stdDyadicSimplex2 ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 := by
  have hdet : det2 (embedReal 2 (mkVec2 1 0) - embedReal 2 (mkVec2 0 0))
      (embedReal 2 (mkVec2 0 1) - embedReal 2 (mkVec2 0 0)) ≠ 0 :=
    det2_stdSimplexVertices2 ▸ one_ne_zero
  rw [stdDyadicSimplex2, stdSimplexVertices2, mem_dyadicPolytope_triangle_iff_bary hdet p]
  have hb1 : bary1 (embedReal 2 (mkVec2 0 0)) (embedReal 2 (mkVec2 1 0))
      (embedReal 2 (mkVec2 0 1)) (embedReal 2 p) = (p 0 : ℚ) := by
    simp [bary1, det2_def, toRealHom_apply]
  have hb2 : bary2 (embedReal 2 (mkVec2 0 0)) (embedReal 2 (mkVec2 1 0))
      (embedReal 2 (mkVec2 0 1)) (embedReal 2 p) = (p 1 : ℚ) := by
    simp [bary2, det2_def, toRealHom_apply]
  have hb0 : bary0 (embedReal 2 (mkVec2 0 0)) (embedReal 2 (mkVec2 1 0))
      (embedReal 2 (mkVec2 0 1)) (embedReal 2 p) = 1 - ((p 0 : ℚ) : ℝ) - ((p 1 : ℚ) : ℝ) := by
    rw [bary0, hb1, hb2]
  rw [hb0, hb1, hb2]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩,
      fun ⟨hp0, hp1, hsum⟩ ↦ ?_⟩
  · change ((p 0 : ℚ) + (p 1 : ℚ) : ℚ) ≤ (1 : ℚ)
    exact_mod_cast show ((p 0 : ℚ) : ℝ) + ((p 1 : ℚ) : ℝ) ≤ 1 by linarith
  · have hp0r : (0 : ℝ) ≤ ((p 0 : ℚ) : ℝ) := by exact_mod_cast (hp0 : (0 : ℚ) ≤ (p 0 : ℚ))
    have hp1r : (0 : ℝ) ≤ ((p 1 : ℚ) : ℝ) := by exact_mod_cast (hp1 : (0 : ℚ) ≤ (p 1 : ℚ))
    have hsumr : ((p 0 : ℚ) : ℝ) + ((p 1 : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast (hsum : (p 0 : ℚ) + (p 1 : ℚ) ≤ 1)
    exact ⟨by linarith, hp0r, hp1r⟩

private theorem mkVec2_dyadicMid (x₁ y₁ x₂ y₂ : DyadicRat) :
    dyadicMid (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) = mkVec2 (dyadicMid x₁ x₂) (dyadicMid y₁ y₂) := by
  ext i; fin_cases i <;> simp [dyadicMid_module]

private theorem mem_dyadicMidClosure_stdSimplexVertices2_of_pow :
    ∀ (k a b : ℕ), a + b ≤ 2 ^ k →
      mkVec2 ((a : DyadicRat) * half ^ k) ((b : DyadicRat) * half ^ k) ∈
        dyadicMidClosure (stdSimplexVertices2 : Set DyadicPlane) := by
  intro k; induction k with
  | zero =>
    intro a b hab; rw [pow_zero] at hab
    rcases (by omega : a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact subset_dyadicMidClosure _ (by simp [stdSimplexVertices2])
  | succ k ih =>
    intro a b hab
    have step : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ + a₂ = a → b₁ + b₂ = b →
        a₁ + b₁ ≤ 2 ^ k → a₂ + b₂ ≤ 2 ^ k →
        mkVec2 ((a : DyadicRat) * half ^ (k + 1)) ((b : DyadicRat) * half ^ (k + 1)) ∈
          dyadicMidClosure (stdSimplexVertices2 : Set DyadicPlane) :=
      fun a₁ b₁ a₂ b₂ ha hb h1 h2 ↦ by
        have hmx : dyadicMid ((a₁ : DyadicRat) * half ^ k) ((a₂ : DyadicRat) * half ^ k) =
            (a : DyadicRat) * half ^ (k + 1) := by
          rw [dyadicMid_module, ← ha, Nat.cast_add, pow_succ']; ring
        have hmy : dyadicMid ((b₁ : DyadicRat) * half ^ k) ((b₂ : DyadicRat) * half ^ k) =
            (b : DyadicRat) * half ^ (k + 1) := by
          rw [dyadicMid_module, ← hb, Nat.cast_add, pow_succ']; ring
        rw [← hmx, ← hmy, ← mkVec2_dyadicMid]
        exact isDyadicConvex_dyadicMidClosure _ (ih a₁ b₁ h1) (ih a₂ b₂ h2)
    by_cases hsum : a + b ≤ 2 ^ k
    · exact step a b 0 0 (add_zero a) (add_zero b) hsum (by simp)
    · by_cases ha : a ≤ 2 ^ k
      · exact step a (2 ^ k - a) 0 (b - (2 ^ k - a)) (add_zero a) (by omega) (by omega)
          (by rw [pow_succ'] at hab; omega)
      · exact step (2 ^ k - b) b (a - (2 ^ k - b)) 0 (by rw [pow_succ'] at hab; omega)
          (add_zero b) (by rw [pow_succ'] at hab; omega) (by rw [pow_succ'] at hab; omega)

/-- The standard dyadic $2$-simplex $\Delta_2^{\mathbb{D}}$ is generated by its vertices
$(0, 0), (1, 0), (0, 1)$ under `dyadicMid`. -/
theorem dyadicMidClosure_stdSimplexVertices2 :
    dyadicMidClosure (stdSimplexVertices2 : Set DyadicPlane) = stdDyadicSimplex2 := by
  refine Set.Subset.antisymm (dyadicMidClosure_min (subset_dyadicPolytope _)
    (isDyadicConvex_dyadicPolytope _)) fun p hp ↦ ?_
  rw [mem_stdDyadicSimplex2_iff] at hp; rcases hp with ⟨hp0, hp1, hsum⟩
  obtain ⟨k₁, m₁, -, hm₁⟩ :=
    exists_nat_mul_half_pow hp0 (le_trans (le_add_of_nonneg_right hp1) hsum)
  obtain ⟨k₂, m₂, -, hm₂⟩ :=
    exists_nat_mul_half_pow hp1 (le_trans (le_add_of_nonneg_left hp0) hsum)
  let k := max k₁ k₂; let a := m₁ * 2 ^ (k - k₁); let b := m₂ * 2 ^ (k - k₂)
  have rescale : ∀ (m₀ j : ℕ), j ≤ k →
      (m₀ : DyadicRat) * half ^ j =
        ((m₀ * 2 ^ (k - j) : ℕ) : DyadicRat) * half ^ k := fun m₀ j hj ↦ by
    calc (m₀ : DyadicRat) * half ^ j
        = (m₀ : DyadicRat) * half ^ j * ((2 : DyadicRat) ^ (k - j) * half ^ (k - j)) := by
            rw [two_pow_mul_half_pow, mul_one]
      _ = ((m₀ * 2 ^ (k - j) : ℕ) : DyadicRat) * half ^ k := by
            rw [show half ^ k = half ^ j * half ^ (k - j) by
              rw [← pow_add, Nat.add_sub_of_le hj]]; push_cast; ring
  have ha : p 0 = (a : DyadicRat) * half ^ k := hm₁.trans (rescale m₁ k₁ (le_max_left k₁ k₂))
  have hb : p 1 = (b : DyadicRat) * half ^ k := hm₂.trans (rescale m₂ k₂ (le_max_right k₁ k₂))
  have hab : a + b ≤ 2 ^ k := by
    have hdy : ((a + b : ℕ) : DyadicRat) ≤ ((2 ^ k : ℕ) : DyadicRat) := by
      calc ((a + b : ℕ) : DyadicRat) = ((a : DyadicRat) * half ^ k +
            (b : DyadicRat) * half ^ k) * (2 : DyadicRat) ^ k := by
            rw [Nat.cast_add, add_mul, mul_assoc, mul_assoc,
              show half ^ k * (2 : DyadicRat) ^ k = 1 by rw [mul_comm, two_pow_mul_half_pow],
              mul_one, mul_one]
        _ = (p 0 + p 1) * (2 : DyadicRat) ^ k := by rw [← ha, ← hb]
        _ ≤ 1 * (2 : DyadicRat) ^ k :=
            mul_le_mul_of_nonneg_right hsum (pow_nonneg (by change (0 : ℚ) ≤ 2; norm_num) k)
        _ = ((2 ^ k : ℕ) : DyadicRat) := by rw [one_mul]; norm_cast
    exact_mod_cast (hdy : ((a + b : ℕ) : ℚ) ≤ ((2 ^ k : ℕ) : ℚ))
  rw [show p = mkVec2 ((a : DyadicRat) * half ^ k) ((b : DyadicRat) * half ^ k) by
    ext i; fin_cases i <;> simp [ha, hb]]
  exact mem_dyadicMidClosure_stdSimplexVertices2_of_pow k a b hab

/-- An $m$-dimensional dyadic simplex in $\mathbb{D}^n$. -/
def dyadicSimplex {n m : ℕ} (s : Affine.Simplex DyadicRat (DyadicVec n) m) : Set (DyadicVec n) :=
  dyadicMidClosure (Set.range s.points)

theorem isDyadicConvex_dyadicSimplex {n m : ℕ} (s : Affine.Simplex DyadicRat (DyadicVec n) m) :
    IsDyadicConvex (dyadicSimplex s) := isDyadicConvex_dyadicMidClosure _

/-- Every $2$-dimensional dyadic simplex is isomorphic (`≃∘`) to $\Delta_2^{\mathbb{D}}$. -/
noncomputable def dyadicSimplexEquivStdSimplex2 {n : ℕ}
    (s : Affine.Triangle DyadicRat (DyadicVec n)) : dyadicSimplex s ≃∘ stdDyadicSimplex2 := by
  let L : DyadicPlane →ₗ[DyadicRat] DyadicVec n :=
    { toFun := fun v ↦ v 0 • (s.points 1 - s.points 0) + v 1 • (s.points 2 - s.points 0)
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun r v ↦ by simp [smul_add, smul_smul] }
  let f : DyadicPlane →ᵃ[DyadicRat] DyadicVec n :=
    { toFun := fun v ↦ L v + s.points 0, linear := L
      map_vadd' := fun p v ↦ by
        change L (v + p) + s.points 0 = L v + (L p + s.points 0); rw [L.map_add, add_assoc] }
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    have hLuv : L (u - v) = 0 := by
      rw [L.map_sub, add_right_cancel (huv : L u + s.points 0 = L v + s.points 0), sub_self]
    have hind := (affineIndependent_iff_linearIndependent_vsub DyadicRat s.points 0).mp
      s.independent
    rw [Fintype.linearIndependent_iff] at hind
    let c : {i : Fin 3 // i ≠ 0} → DyadicRat := fun i ↦ if i.1 = 1 then (u - v) 0 else (u - v) 1
    have hsum : ∑ i : {i : Fin 3 // i ≠ 0}, c i • (s.points i.1 -ᵥ s.points 0) = 0 := by
      have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]; simpa [c, L, vsub_eq_sub] using hLuv
    have hc := hind c hsum
    exact funext fun j ↦ by
      fin_cases j <;>
        [exact sub_eq_zero.mp (by simpa [c] using hc ⟨1, by decide⟩);
         exact sub_eq_zero.mp (by simpa [c] using hc ⟨2, by decide⟩)]
  have himg_verts : f '' (stdSimplexVertices2 : Set DyadicPlane) = Set.range s.points := by
    ext y; simp only [stdSimplexVertices2, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun ⟨_, h, hy⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases h with rfl | rfl | rfl <;> [exact ⟨0, by simp [← hy, f, L]⟩;
        exact ⟨1, by simp [← hy, f, L]⟩; exact ⟨2, by simp [← hy, f, L]⟩]
    · fin_cases i <;> [exact ⟨mkVec2 0 0, Or.inl rfl, by simp [← hi, f, L]⟩;
        exact ⟨mkVec2 1 0, Or.inr (Or.inl rfl), by simp [← hi, f, L]⟩;
        exact ⟨mkVec2 0 1, Or.inr (Or.inr rfl), by simp [← hi, f, L]⟩]
  have himg : f '' stdDyadicSimplex2 = dyadicSimplex s := by
    rw [← dyadicMidClosure_stdSimplexVertices2, image_dyadicMidClosure, himg_verts, dyadicSimplex]
  exact ((DyadicMidEquiv.ofInjectiveAffineMap f hf_inj stdDyadicSimplex2).trans
    (DyadicMidEquiv.equivOfAffineEquiv (AffineEquiv.refl DyadicRat (DyadicVec n))
      (by simpa using himg))).symm

theorem dyadicMidClosure_tri0310_ne_dyadicPolytope :
    dyadicMidClosure ({mkVec2 0 0, mkVec2 3 0, mkVec2 0 1} : Set DyadicPlane) ≠
      dyadicPolytope {mkVec2 0 0, mkVec2 3 0, mkVec2 0 1} := by
  intro heq
  let B : Set DyadicPlane := {p : DyadicPlane | p 0 ∈ mulOddSubspace 3}
  have hB : IsDyadicConvex B := fun x hx y hy ↦ by
    change dyadicMid x y 0 ∈ mulOddSubspace 3
    rw [show dyadicMid x y 0 = dyadicMid (x 0) (y 0) by simp [dyadicMid_module]]
    exact isDyadicConvex_mulOddSubspace 3 hx hy
  have hsub : dyadicMidClosure ({mkVec2 0 0, mkVec2 3 0, mkVec2 0 1} : Set DyadicPlane) ⊆ B :=
    dyadicMidClosure_min (by
      rintro p (rfl | rfl | rfl)
      · exact zero_mem_mulOddSubspace 3
      · exact mem_mulOddSubspace_iff.mpr ⟨1, by norm_cast⟩
      · exact zero_mem_mulOddSubspace 3) hB
  have hmem_poly : mkVec2 1 0 ∈ dyadicPolytope {mkVec2 0 0, mkVec2 3 0, mkVec2 0 1} := by
    have hdet : det2 (embedReal 2 (mkVec2 3 0) - embedReal 2 (mkVec2 0 0))
        (embedReal 2 (mkVec2 0 1) - embedReal 2 (mkVec2 0 0)) ≠ 0 := by
      simp [det2_def, toRealHom_apply]
    rw [mem_dyadicPolytope_triangle_iff_bary hdet]
    have h3 : ((3 : DyadicRat) : ℚ) = 3 := rfl
    simp only [bary0, bary1, bary2, det2_def, embedReal_apply, mkVec2_zero, mkVec2_one,
      Pi.sub_apply, toRealHom_apply, h3]; norm_num
  exact one_notMem_mulOddSubspace (by decide) (by decide) (hsub (heq ▸ hmem_poly))

end Papers.arxiv_2510_05467
