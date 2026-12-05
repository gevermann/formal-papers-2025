module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2506_12341.PrimePowerArith
public import TauCeti.Data.ZMod.MulCastHom

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.Torsion

/-!
# Prime-Power Endomorphisms, Subquotients, and Cocycle Algebra on `ZMod (p ^ r)`

Endomorphism ring classification on $\mathbb{Z}/m\mathbb{Z}$, prime-power kernel and image
identifications in $\mathbb{Z}/p^r\mathbb{Z}$, general cyclic cohomology shear equivalences,
explicit parameter bijections, and polynomial action/cocycle evaluations needed for the Section 3
examples and Section 4 classification theorems.

## Main declarations

- **Endomorphism ring of `ZMod m`**: `addMonoidEndZModRingEquiv`,
  `addMonoidEndZModRingEquiv_def`, `addMonoidEndZModRingEquiv_apply`,
  `addMonoidEndZModRingEquiv_symm_apply`, `addMonoidEndZMod_apply`,
  `addMonoidEndZMod_eq_mulLeft`, `addMonoidEndZMod_pow_apply`,
  `addMonoidEndZMod_pow_eq_iff`, `addMonoidEndZMod_pow_eq_one_iff`,
  `torsionBy_zmod_self_eq_top`, `addMonoidEndZModRingEquiv_eq_torsionBy`,
  `addMonoidEndZMod_sub_one_eq_mulLeft`, `addMonoidEndZMod_sum_pow_eq_mulLeft`.
- **Prime-power kernels, ranges, and subquotients**: `ker_mulLeft_primePow`,
  `ker_mulLeft_primePow_mul`, `ker_mulLeft_primePow_mul_eq_ker`,
  `mem_ker_mulLeft_primePow_mul_iff`, `range_mulLeft_primePow_mul`,
  `mem_range_mulLeft_primePow_mul_iff`, `range_mulLeft_primePow_le`,
  `primePowRangeAddEquiv`, `primePowSubquotientAddEquiv`.
- **Cyclic cohomology shear equivalences**: `normEnd`, `cyclicCohomT1`, `cyclicCohomT2`,
  `cyclicCohomS`, `cyclicCohomS_range_le`, `range_sub_one_le_ker_normEnd`,
  `shearLeftAddEquiv`, `cyclicCohomCaseAAddEquiv`, `shearRightAddEquiv`,
  `cyclicCohomCaseBAddEquiv`, and Example 3.6 shear data
  (`prime_sq_dvd_choose_prime_pow_mul_pow`, `ex36T1`, `ex36T2`, `ex36T3`, `ex36S`,
  `ex36Shear`, `ex36_shear_formulas`).

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, lines 1485–1939:
- Section 3.3, Example `\label{caso trivial I= Zp^2}` (lines 1496–1521):
  `prime_sq_dvd_choose_prime_pow_mul_pow`, `ex36T1`, `ex36T2`, `ex36T3`, `ex36S`, `ex36Shear`,
  `ex36_shear_formulas`.
- Section 3.3, Example `\label{ejemplo}` (lines 1523–1577):
  `cyclicCohomT1`, `cyclicCohomT2`, `cyclicCohomS`, `shearLeftAddEquiv`,
  `cyclicCohomCaseAAddEquiv`, `shearRightAddEquiv`, `cyclicCohomCaseBAddEquiv`.

## Formalization Notes

- `\mathds{N}` in Section 4.4 denotes positive integers (`1 ≤ η`), which is genuinely needed
  for the `a = -1` and `a = -1 - 2^{r-η} k` branches when `r > η + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12341

/-! ### 1. Endomorphism ring of `ZMod m` -/

section EndomorphismRingZMod

/-- Ring equivalence identifying additive endomorphisms of `ZMod m` with `ZMod m` via evaluation
at `1` (inverse: left multiplication), valid for all `m : ℕ`. -/
def addMonoidEndZModRingEquiv (m : ℕ) : AddMonoid.End (ZMod m) ≃+* ZMod m where
  toFun A := A 1
  invFun a := AddMonoid.End.mulLeft a
  left_inv A := AddMonoidHom.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    change (A 1) * (z : ZMod m) = A (z : ZMod m)
    rw [mul_comm, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]
  right_inv a := mul_one a
  map_mul' A B := by
    change A (B 1) = A 1 * B 1
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (B 1)
    rw [← hz, mul_comm (A 1), ← zsmul_eq_mul, ← map_zsmul, zsmul_one]
  map_add' _ _ := rfl

/-- Unfolding equation for `addMonoidEndZModRingEquiv`. -/
theorem addMonoidEndZModRingEquiv_def (m : ℕ) :
    ⇑(addMonoidEndZModRingEquiv m) = fun A ↦ A 1 := rfl

@[simp, grind =]
theorem addMonoidEndZModRingEquiv_apply (m : ℕ) (A : AddMonoid.End (ZMod m)) :
    addMonoidEndZModRingEquiv m A = A 1 := rfl

@[simp, grind =]
theorem addMonoidEndZModRingEquiv_symm_apply (m : ℕ) (a : ZMod m) :
    (addMonoidEndZModRingEquiv m).symm a = AddMonoid.End.mulLeft a := rfl

/-- Every additive endomorphism of `ZMod m` acts as left multiplication by `A 1`. -/
theorem addMonoidEndZMod_apply {m : ℕ} (A : AddMonoid.End (ZMod m)) (x : ZMod m) :
    A x = A 1 * x := by
  have h := congr_arg (fun f : AddMonoid.End (ZMod m) ↦ f x)
    ((addMonoidEndZModRingEquiv m).symm_apply_apply A)
  rw [addMonoidEndZModRingEquiv_apply, addMonoidEndZModRingEquiv_symm_apply] at h
  exact h.symm

/-- Every additive endomorphism of `ZMod m` equals `AddMonoidHom.mulLeft (A 1)`. -/
theorem addMonoidEndZMod_eq_mulLeft {m : ℕ} (A : AddMonoid.End (ZMod m)) :
    (A : ZMod m →+ ZMod m) = AddMonoidHom.mulLeft (A 1) :=
  AddMonoidHom.ext (addMonoidEndZMod_apply A)

/-- Iterated endomorphism evaluation `(A ^ k) x = (A 1) ^ k * x` on `ZMod m`. -/
theorem addMonoidEndZMod_pow_apply {m : ℕ} (A : AddMonoid.End (ZMod m)) (k : ℕ) (x : ZMod m) :
    (A ^ k) x = (A 1) ^ k * x := by
  rw [addMonoidEndZMod_apply, ← addMonoidEndZModRingEquiv_apply m (A ^ k), map_pow,
    addMonoidEndZModRingEquiv_apply]

/-- Power equality `A ^ k = B` in `AddMonoid.End (ZMod m)` reduces to `(A 1) ^ k = B 1`. -/
theorem addMonoidEndZMod_pow_eq_iff {m : ℕ} (A B : AddMonoid.End (ZMod m)) (k : ℕ) :
    A ^ k = B ↔ (A 1) ^ k = B 1 := by
  rw [← (addMonoidEndZModRingEquiv m).injective.eq_iff, map_pow,
    addMonoidEndZModRingEquiv_apply, addMonoidEndZModRingEquiv_apply]

/-- Power-identity characterization `(A : AddMonoid.End (ZMod m)) ^ k = 1 ↔ (A 1) ^ k = 1`. -/
theorem addMonoidEndZMod_pow_eq_one_iff {m : ℕ} (A : AddMonoid.End (ZMod m)) (k : ℕ) :
    A ^ k = 1 ↔ (A 1) ^ k = 1 := by
  simpa using addMonoidEndZMod_pow_eq_iff A 1 k

/-- Every element of `ZMod m` is `m`-torsion, so `AddSubgroup.torsionBy (ZMod m) (m : ℤ) = ⊤`. -/
theorem torsionBy_zmod_self_eq_top (m : ℕ) :
    AddSubgroup.torsionBy (ZMod m) (m : ℤ) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr <| by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Compatibility of `addMonoidEndZModRingEquiv` with `ZMod.addMonoidHomEquivTorsionBy`. -/
theorem addMonoidEndZModRingEquiv_eq_torsionBy (m : ℕ) (A : AddMonoid.End (ZMod m)) :
    addMonoidEndZModRingEquiv m A = (ZMod.addMonoidHomEquivTorsionBy m (ZMod m) A : ZMod m) := rfl

/-- `A - 1` as an additive homomorphism of `ZMod m` is left multiplication by `A 1 - 1`. -/
theorem addMonoidEndZMod_sub_one_eq_mulLeft {m : ℕ} (A : AddMonoid.End (ZMod m)) :
    ((A - 1 : AddMonoid.End (ZMod m)) : ZMod m →+ ZMod m) = AddMonoidHom.mulLeft (A 1 - 1) :=
  addMonoidEndZMod_eq_mulLeft (A - 1)

/-- The norm endomorphism `∑ ℓ ∈ range d, A ^ ℓ` of `ZMod m` is left multiplication by
`∑ ℓ ∈ range d, (A 1) ^ ℓ`. -/
theorem addMonoidEndZMod_sum_pow_eq_mulLeft {m : ℕ} (A : AddMonoid.End (ZMod m)) (d : ℕ) :
    ((∑ ℓ ∈ Finset.range d, A ^ ℓ : AddMonoid.End (ZMod m)) : ZMod m →+ ZMod m) =
      AddMonoidHom.mulLeft (∑ ℓ ∈ Finset.range d, (A 1) ^ ℓ) := by
  rw [addMonoidEndZMod_eq_mulLeft (∑ ℓ ∈ Finset.range d, A ^ ℓ),
    ← addMonoidEndZModRingEquiv_apply m, map_sum]
  simp only [map_pow, addMonoidEndZModRingEquiv_apply]; rfl

end EndomorphismRingZMod

/-! ### 2. Prime-power kernels, images, and subquotient parametrizations -/

section PrimePowerKernelsImages

private lemma isCoprime_int_pow_of_not_dvd {p : ℕ} (hp : p.Prime) {s : ℤ}
    (hs : ¬ (p : ℤ) ∣ s) (k : ℕ) : IsCoprime ((p : ℤ) ^ k) s := by
  have hpnat : Nat.Coprime p s.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hs (Int.natCast_dvd.mpr h)
  have hcop : IsCoprime (p : ℤ) s.natAbs := Nat.isCoprime_iff_coprime.mpr hpnat
  rcases Int.natAbs_eq s with hpos | hneg
  · rw [hpos]; exact hcop.pow_left
  · have hs' : s = -(s.natAbs : ℤ) := by omega
    rw [hs']; exact hcop.neg_right.pow_left

private lemma isUnit_intCast_primePow {p r : ℕ} (hp : p.Prime) {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) :
    IsUnit (s : ZMod (p ^ r)) := by
  obtain ⟨b, a, hab⟩ := isCoprime_int_pow_of_not_dvd hp hs r
  have hcast : (a : ZMod (p ^ r)) * s = 1 := by
    have h := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ r))) hab
    push_cast at h
    rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_add] at h
    linear_combination h
  exact ⟨⟨s, a, by rw [mul_comm]; exact hcast, hcast⟩, rfl⟩

private lemma ker_mulLeft_mul_of_isUnit {R : Type*} [CommRing R] (a : R) {u : R}
    (hu : IsUnit u) : (AddMonoidHom.mulLeft (a * u)).ker = (AddMonoidHom.mulLeft a).ker := by
  ext x; change a * u * x = 0 ↔ a * x = 0; rw [mul_right_comm]; exact hu.mul_left_eq_zero

private lemma range_mulLeft_mul_of_isUnit {R : Type*} [CommRing R] (a : R) {u : R}
    (hu : IsUnit u) : (AddMonoidHom.mulLeft (a * u)).range = (AddMonoidHom.mulLeft a).range := by
  ext x; change (∃ y, a * u * y = x) ↔ ∃ y, a * y = x
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨u * y, by linear_combination hy⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hu
  exact ⟨(v⁻¹ : Rˣ) * y, by
    calc a * u * ((v⁻¹ : Rˣ) * y) = a * ((v : R) * (v⁻¹ : Rˣ)) * y := by rw [hv]; ring
      _ = x := by simp [hy]⟩

/-- For `p ≠ 0` and `k ≤ r`, the kernel of left multiplication by `p ^ k` on `ZMod (p ^ r)`
equals the range of left multiplication by `p ^ (r - k)`. -/
theorem ker_mulLeft_primePow {p r k : ℕ} [NeZero p] (hkr : k ≤ r) :
    (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k)).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k))).range := by
  have hmul : p ^ k * p ^ (r - k) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hkr]
  have hpk : p ^ k ≠ 0 := pow_ne_zero k (NeZero.ne p)
  ext x
  change (p : ZMod (p ^ r)) ^ k * x = 0 ↔ ∃ y, (p : ZMod (p ^ r)) ^ (r - k) * y = x
  constructor
  · intro hx
    have hx' : ((p ^ k : ℕ) : ZMod (p ^ r)) * x = 0 := by simpa [Nat.cast_pow] using hx
    obtain ⟨t, rfl⟩ := (ZMod.natCast_mul_eq_zero_iff_exists_eq_mul hmul hpk).mp hx'
    exact ⟨(t : ZMod (p ^ r)), by push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkr, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- For prime `p`, `k ≤ r`, and integer `s` not divisible by `p`, the kernel of left
multiplication by `p ^ k * s` on `ZMod (p ^ r)` equals the range of left multiplication by
`p ^ (r - k)`. -/
theorem ker_mulLeft_primePow_mul {p r k : ℕ} (hp : p.Prime) (hkr : k ≤ r) {s : ℤ}
    (hs : ¬ (p : ℤ) ∣ s) :
    (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k * s)).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k))).range := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ker_mulLeft_mul_of_isUnit _ (isUnit_intCast_primePow hp hs), ker_mulLeft_primePow hkr]

/-- For prime `p`, `k ≤ r`, and `¬ (p : ℤ) ∣ s`,
`(mulLeft (p ^ k * s)).ker = (mulLeft (p ^ k)).ker`. -/
theorem ker_mulLeft_primePow_mul_eq_ker {p r k : ℕ} (hp : p.Prime) (hkr : k ≤ r) {s : ℤ}
    (hs : ¬ (p : ℤ) ∣ s) :
    (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k * s)).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k)).ker := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ker_mulLeft_primePow_mul hp hkr hs, ker_mulLeft_primePow hkr]

/-- Membership in `(mulLeft (p ^ k * s)).ker` on `ZMod (p ^ r)` is parametrized by `z < p ^ k`
via `z ↦ p ^ (r - k) * z`. -/
theorem mem_ker_mulLeft_primePow_mul_iff {p r k : ℕ} (hp : p.Prime) (hkr : k ≤ r) {s : ℤ}
    (hs : ¬ (p : ℤ) ∣ s) (x : ZMod (p ^ r)) :
    x ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k * s)).ker ↔
      ∃ z < p ^ k, x = ((p ^ (r - k) * z : ℕ) : ZMod (p ^ r)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul : p ^ k * p ^ (r - k) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hkr]
  rw [ker_mulLeft_primePow_mul hp hkr hs]
  constructor
  · rintro ⟨y, rfl⟩
    have hy : ((p ^ k : ℕ) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ (r - k) * y) = 0 := by
      rw [← mul_assoc, Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hkr, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    have hy' := (ZMod.natCast_mul_eq_zero_iff (p ^ (r - k)) hmul (pow_ne_zero _ hp.ne_zero)
      ((p : ZMod (p ^ r)) ^ (r - k) * y)).mp hy
    obtain ⟨w, hw⟩ := (ZMod.exact_mulCastHom_castHom (p ^ (r - k)) hmul _).mp hy'
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine ⟨w.val, w.val_lt, ?_⟩
    change (p : ZMod (p ^ r)) ^ (r - k) * y = _
    rw [← hw, ZMod.mulCastHom_apply, ZMod.cast_eq_val]
    push_cast; ring
  · rintro ⟨z, -, rfl⟩
    exact ⟨z, by change (p : ZMod (p ^ r)) ^ (r - k) * z = _; push_cast; ring⟩

/-- For prime `p` and `¬ (p : ℤ) ∣ s`, `(mulLeft (p ^ k * s)).range = (mulLeft (p ^ k)).range`. -/
theorem range_mulLeft_primePow_mul {p r k : ℕ} (hp : p.Prime) {s : ℤ}
    (hs : ¬ (p : ℤ) ∣ s) :
    (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k * s)).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k)).range :=
  range_mulLeft_mul_of_isUnit _ (isUnit_intCast_primePow hp hs)

/-- Membership in `(mulLeft (p ^ k * s)).range` on `ZMod (p ^ r)` is parametrized by
`z < p ^ (r - k)` via `z ↦ p ^ k * z`. -/
theorem mem_range_mulLeft_primePow_mul_iff {p r k : ℕ} (hp : p.Prime) (hkr : k ≤ r) {s : ℤ}
    (hs : ¬ (p : ℤ) ∣ s) (x : ZMod (p ^ r)) :
    x ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ k * s)).range ↔
      ∃ z < p ^ (r - k), x = ((p ^ k * z : ℕ) : ZMod (p ^ r)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [range_mulLeft_primePow_mul hp hs]
  nth_rw 1 [← Nat.sub_sub_self hkr]
  rw [← ker_mulLeft_primePow (Nat.sub_le r k),
    ← ker_mulLeft_primePow_mul_eq_ker hp (Nat.sub_le r k) hs]
  simpa [Nat.sub_sub_self hkr] using mem_ker_mulLeft_primePow_mul_iff hp (Nat.sub_le r k) hs x

/-- Monotonicity of prime-power principal ideals in `ZMod (p ^ r)`: `a ≤ b` implies
`range (mulLeft (p ^ b)) ≤ range (mulLeft (p ^ a))`. -/
theorem range_mulLeft_primePow_le {p r a b : ℕ} (hab : a ≤ b) :
    (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ b)).range ≤
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ a)).range := by
  rintro x ⟨y, rfl⟩
  refine ⟨(p : ZMod (p ^ r)) ^ (b - a) * y, ?_⟩
  change (p : ZMod (p ^ r)) ^ a * ((p : ZMod (p ^ r)) ^ (b - a) * y) =
    (p : ZMod (p ^ r)) ^ b * y
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]

/-- Canonical additive equivalence `ZMod (p ^ k) ≃+ range (mulLeft (p ^ (r - k)))` in
`ZMod (p ^ r)` for `p ≠ 0` and `k ≤ r`, induced by `ZMod.mulCastHom (p ^ (r - k))`. -/
noncomputable def primePowRangeAddEquiv (p : ℕ) [NeZero p] {k r : ℕ} (hkr : k ≤ r) :
    ZMod (p ^ k) ≃+ (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k))).range :=
  let hmul : p ^ k * p ^ (r - k) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hkr]
  let hinj : Function.Injective (ZMod.mulCastHom (p ^ (r - k)) hmul) :=
    ZMod.mulCastHom_injective _ hmul (pow_ne_zero _ (NeZero.ne p))
  let hrange : (ZMod.mulCastHom (p ^ (r - k)) hmul).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k))).range := by
    ext x; simp only [AddMonoidHom.mem_range]; constructor
    · rintro ⟨a, rfl⟩; rw [ZMod.mulCastHom_apply]
      exact ⟨(a.cast : ZMod (p ^ r)), by
        change (p : ZMod (p ^ r)) ^ (r - k) * _ = _; push_cast; ring⟩
    · rintro ⟨y, rfl⟩; obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨z, by
        rw [ZMod.mulCastHom_intCast]; change _ = (p : ZMod (p ^ r)) ^ (r - k) * _
        push_cast; ring⟩
  (AddMonoidHom.ofInjective hinj).trans (AddEquiv.addSubgroupCongr hrange)

@[simp, grind =]
theorem primePowRangeAddEquiv_apply_intCast (p : ℕ) [NeZero p] {k r : ℕ} (hkr : k ≤ r) (z : ℤ) :
    (primePowRangeAddEquiv p hkr (z : ZMod (p ^ k)) : ZMod (p ^ r)) =
      (((p : ℤ) ^ (r - k) * z : ℤ) : ZMod (p ^ r)) := by
  have hmul : p ^ k * p ^ (r - k) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hkr]
  have hinj : Function.Injective (ZMod.mulCastHom (p ^ (r - k)) hmul) :=
    ZMod.mulCastHom_injective _ hmul (pow_ne_zero _ (NeZero.ne p))
  have h : (primePowRangeAddEquiv p hkr (z : ZMod (p ^ k)) : ZMod (p ^ r)) =
      ZMod.mulCastHom (p ^ (r - k)) hmul (z : ZMod (p ^ k)) := by
    change ((AddMonoidHom.ofInjective hinj (z : ZMod (p ^ k)) : _).1) = _
    rw [AddMonoidHom.ofInjective_apply]
  rw [h, ZMod.mulCastHom_intCast]; push_cast; ring

/-- Canonical additive equivalence `ZMod (p ^ (n - m)) ≃+ (range (mulLeft (p ^ (r - n)))) ⧸
(range (mulLeft (p ^ (r - m))))` for `m ≤ n ≤ r` and `¬ (p : ℤ) ∣ s`, sending `(z : ℤ)` to the
coset of `p ^ (r - n) * s * z`. -/
noncomputable def primePowSubquotientAddEquiv (p : ℕ) (hp : p.Prime) {m n r : ℕ}
    (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s) :
    ZMod (p ^ (n - m)) ≃+
      ((AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range ⧸
        ((AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range.addSubgroupOf _)) :=
  let H₁ := (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range
  let H₀ := (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range
  let base : ℤ →+ H₁ :=
    { toFun := fun z ↦ ⟨(((p : ℤ) ^ (r - n) * s * z : ℤ) : ZMod (p ^ r)),
        ⟨(s * z : ZMod (p ^ r)), by
          change (p : ZMod (p ^ r)) ^ (r - n) * _ = _; push_cast; ring⟩⟩
      map_zero' := Subtype.ext <| by simp
      map_add' := fun a b ↦ Subtype.ext <| by simp only [AddSubgroup.coe_add]; push_cast; ring }
  let φ : ZMod (p ^ (n - m)) →+ H₁ ⧸ H₀.addSubgroupOf H₁ :=
    ZMod.lift (p ^ (n - m))
      ⟨{ toFun := fun z ↦ QuotientAddGroup.mk (base z)
         map_zero' := by simp only [base, map_zero, QuotientAddGroup.mk_zero]
         map_add' := fun a b ↦ by rw [map_add, QuotientAddGroup.mk_add] },
       by
         change QuotientAddGroup.mk (base ((p ^ (n - m) : ℕ) : ℤ)) = 0
         rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
         refine ⟨(s : ZMod (p ^ r)), ?_⟩
         change (p : ZMod (p ^ r)) ^ (r - m) * s =
           (((p : ℤ) ^ (r - n) * s * ((p ^ (n - m) : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))
         push_cast; rw [mul_right_comm _ (s : ZMod (p ^ r)), ← pow_add,
           show (r - n) + (n - m) = r - m by omega]⟩
  AddEquiv.ofBijective φ <| by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
      have hz : φ (z : ZMod (p ^ (n - m))) = QuotientAddGroup.mk (base z) := by
        change ZMod.lift (p ^ (n - m)) _ (z : ZMod (p ^ (n - m))) = _; rw [ZMod.lift_coe]; rfl
      rw [hz, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hx
      obtain ⟨y, hy⟩ := hx; obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
      have hmod : (((p : ℤ) ^ (r - n) * s * z : ℤ) : ZMod (p ^ r)) =
          (((p : ℤ) ^ (r - m) * t : ℤ) : ZMod (p ^ r)) := by
        have hy' : (p : ZMod (p ^ r)) ^ (r - m) * (t : ZMod (p ^ r)) =
            (((p : ℤ) ^ (r - n) * s * z : ℤ) : ZMod (p ^ r)) := hy
        simpa using hy'.symm
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
      have hdvd : (p : ℤ) ^ (r - m) ∣ (p : ℤ) ^ (r - n) * (s * z) := by
        have hd1 : (p : ℤ) ^ (r - m) ∣ (p : ℤ) ^ (r - m) * t - (p : ℤ) ^ (r - n) * s * z :=
          (pow_dvd_pow (p : ℤ) (Nat.sub_le r m)).trans hmod
        simpa [mul_assoc] using dvd_sub (dvd_mul_right ((p : ℤ) ^ (r - m)) t) hd1
      rw [show (p : ℤ) ^ (r - m) = (p : ℤ) ^ (r - n) * (p : ℤ) ^ (n - m) by
          rw [← pow_add, show (r - n) + (n - m) = r - m by omega],
        mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))] at hdvd
      have hcop := isCoprime_int_pow_of_not_dvd hp hs (n - m)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ (n - m))).mpr
        (hcop.dvd_of_dvd_mul_left hdvd)
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨y, hy⟩ := show x ∈ H₁ from hx
      obtain ⟨b, a, hab⟩ := isCoprime_int_pow_of_not_dvd hp hs r
      have hcast : (a : ZMod (p ^ r)) * s = 1 := by
        have h := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ r))) hab
        push_cast at h; rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_add] at h
        linear_combination h
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((a : ZMod (p ^ r)) * y)
      refine ⟨(z : ZMod (p ^ (n - m))), ?_⟩
      have hφz : φ (z : ZMod (p ^ (n - m))) = QuotientAddGroup.mk (base z) := by
        change ZMod.lift (p ^ (n - m)) _ (z : ZMod (p ^ (n - m))) = _; rw [ZMod.lift_coe]; rfl
      rw [hφz, QuotientAddGroup.eq]
      have hzero : -base z + ⟨x, hx⟩ = 0 := Subtype.ext <| by
        change -(((p : ℤ) ^ (r - n) * s * z : ℤ) : ZMod (p ^ r)) + x = 0
        have hy' : (p : ZMod (p ^ r)) ^ (r - n) * y = x := hy
        rw [← hy', neg_add_eq_zero]; push_cast
        have hsz : (s : ZMod (p ^ r)) * (z : ZMod (p ^ r)) = y := by
          rw [hz, ← mul_assoc, mul_comm (s : ZMod (p ^ r)) a, hcast, one_mul]
        rw [mul_assoc, hsz]
      rw [hzero]; exact (H₀.addSubgroupOf H₁).zero_mem

@[simp, grind =]
theorem primePowSubquotientAddEquiv_apply_intCast (p : ℕ) (hp : p.Prime) {m n r : ℕ}
    (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s) (z : ℤ) :
    primePowSubquotientAddEquiv p hp hmn hnr s hs (z : ZMod (p ^ (n - m))) =
      QuotientAddGroup.mk (⟨(((p : ℤ) ^ (r - n) * s * z : ℤ) : ZMod (p ^ r)),
          ⟨(s * z : ZMod (p ^ r)), by
            change (p : ZMod (p ^ r)) ^ (r - n) * _ = _; push_cast; ring⟩⟩ :
        ↥(AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range) := by
  dsimp only [primePowSubquotientAddEquiv]
  rw [AddEquiv.ofBijective_apply, ZMod.lift_coe]
  rfl

end PrimePowerKernelsImages

/-! ### 3. General cyclic cohomology shear equivalences and Example 3.6 -/

section ShearEquivalences

variable {I : Type*} [AddCommGroup I]

/-- Norm endomorphism `∑ ℓ ∈ range d, A ^ ℓ` of an additive commutative group `I`. -/
def normEnd (A : AddMonoid.End I) (d : ℕ) : AddMonoid.End I := ∑ ℓ ∈ Finset.range d, A ^ ℓ

/-- Unfolding equation for `normEnd`. -/
theorem normEnd_def (A : AddMonoid.End I) (d : ℕ) :
    normEnd A d = ∑ ℓ ∈ Finset.range d, A ^ ℓ := rfl

@[simp, grind =]
theorem normEnd_apply (A : AddMonoid.End I) (d : ℕ) (x : I) :
    normEnd A d x = ∑ ℓ ∈ Finset.range d, (A ^ ℓ) x := by
  rw [normEnd]
  induction d with
  | zero => simp
  | succ k ih =>
      have hadd : (∑ x ∈ Finset.range k, A ^ x + A ^ k) x =
          (∑ x ∈ Finset.range k, A ^ x) x + (A ^ k) x := rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd, ih]

/-- Telescoping identity `normEnd A d * (A - 1) = A ^ d - 1` in `AddMonoid.End I`. -/
theorem normEnd_mul_sub_one (A : AddMonoid.End I) (d : ℕ) :
    normEnd A d * (A - 1) = A ^ d - 1 := by
  rw [normEnd, mul_sub, mul_one, Finset.sum_mul]
  simp only [← pow_succ]
  simpa using Finset.sum_range_sub (fun ℓ ↦ A ^ ℓ) d

/-- Telescoping identity `(A - 1) * normEnd A d = A ^ d - 1` in `AddMonoid.End I`. -/
theorem sub_one_mul_normEnd (A : AddMonoid.End I) (d : ℕ) :
    (A - 1) * normEnd A d = A ^ d - 1 := by
  rw [normEnd, sub_mul, one_mul, Finset.mul_sum]
  simp only [← pow_succ']
  simpa using Finset.sum_range_sub (fun ℓ ↦ A ^ ℓ) d

/-- Differential `T₁(γ, f₀) = d • f₀ + (1 - A) γ` for cyclic extensions
(`Example \ref{ejemplo}`). -/
def cyclicCohomT1 (A : AddMonoid.End I) (d : ℕ) : I × I →+ I where
  toFun p := d • p.2 + (1 - A) p.1
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, nsmul_add, map_add]; abel

/-- Unfolding equation for `cyclicCohomT1`. -/
theorem cyclicCohomT1_def (A : AddMonoid.End I) (d : ℕ) :
    ⇑(cyclicCohomT1 A d) = fun p ↦ d • p.2 + (1 - A) p.1 := rfl

@[simp, grind =]
theorem cyclicCohomT1_apply (A : AddMonoid.End I) (d : ℕ) (γ f₀ : I) :
    cyclicCohomT1 A d (γ, f₀) = d • f₀ + (1 - A) γ := rfl

/-- Norm differential `T₂(γ, f₀) = N(A) f₀` for cyclic extensions (`Example \ref{ejemplo}`). -/
def cyclicCohomT2 (A : AddMonoid.End I) (d : ℕ) : I × I →+ I where
  toFun p := normEnd A d p.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.snd_add, map_add]

/-- Unfolding equation for `cyclicCohomT2`. -/
theorem cyclicCohomT2_def (A : AddMonoid.End I) (d : ℕ) :
    ⇑(cyclicCohomT2 A d) = fun p ↦ normEnd A d p.2 := rfl

@[simp, grind =]
theorem cyclicCohomT2_apply (A : AddMonoid.End I) (d : ℕ) (γ f₀ : I) :
    cyclicCohomT2 A d (γ, f₀) = normEnd A d f₀ := rfl

/-- Coboundary differential `S(t) = (d • t, (A - 1) t)` for cyclic extensions. -/
def cyclicCohomS (A : AddMonoid.End I) (d : ℕ) : I →+ I × I where
  toFun t := (d • t, (A - 1) t)
  map_zero' := by simp
  map_add' x y := by ext <;> simp

/-- Unfolding equation for `cyclicCohomS`. -/
theorem cyclicCohomS_def (A : AddMonoid.End I) (d : ℕ) :
    ⇑(cyclicCohomS A d) = fun t ↦ (d • t, (A - 1) t) := rfl

@[simp, grind =]
theorem cyclicCohomS_apply (A : AddMonoid.End I) (d : ℕ) (t : I) :
    cyclicCohomS A d t = (d • t, (A - 1) t) := rfl

/-- Whenever `A ^ d = 1`, `im S ≤ ker T₁ ∩ ker T₂`. -/
theorem cyclicCohomS_range_le {A : AddMonoid.End I} {d : ℕ} (hAd : A ^ d = 1) :
    (cyclicCohomS A d).range ≤ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker := by
  rintro _ ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · change d • (A t - t) + (d • t - A (d • t)) = 0
    rw [map_nsmul, smul_sub]
    abel
  · change normEnd A d ((A - 1) t) = 0
    change (normEnd A d * (A - 1)) t = 0
    rw [normEnd_mul_sub_one, hAd, sub_self]
    rfl

/-- Whenever `A ^ d = 1`, `im (A - 1) ≤ ker (normEnd A d)`. -/
theorem range_sub_one_le_ker_normEnd {A : AddMonoid.End I} {d : ℕ} (hAd : A ^ d = 1) :
    ((A - 1 : AddMonoid.End I) : I →+ I).range ≤ (normEnd A d : I →+ I).ker := by
  rintro _ ⟨t, rfl⟩
  change (normEnd A d * (A - 1)) t = 0
  rw [normEnd_mul_sub_one, hAd, sub_self]
  rfl

/-- Left shear automorphism `Φ(x, y) = (x + c • y, y)` of `I × I`. -/
def shearLeftAddEquiv (c : ℤ) : I × I ≃+ I × I where
  toFun p := (p.1 + c • p.2, p.2)
  invFun p := (p.1 - c • p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; abel

/-- Unfolding equation for `shearLeftAddEquiv`. -/
theorem shearLeftAddEquiv_def (c : ℤ) :
    ⇑(shearLeftAddEquiv (I := I) c) = fun p ↦ (p.1 + c • p.2, p.2) := rfl

@[simp, grind =]
theorem shearLeftAddEquiv_apply (c : ℤ) (x y : I) :
    shearLeftAddEquiv c (x, y) = (x + c • y, y) := rfl

@[simp, grind =]
theorem shearLeftAddEquiv_symm_apply (c : ℤ) (x y : I) :
    (shearLeftAddEquiv c).symm (x, y) = (x - c • y, y) := rfl

/-- Under `c • (A - 1) = d • 1`, `T₁(Φ(x, y)) = (1 - A) x`. -/
theorem cyclicCohomT1_shearLeftAddEquiv {A : AddMonoid.End I} {d : ℕ} {c : ℤ}
    (hc : c • (A - 1) = d • (1 : AddMonoid.End I)) (x y : I) :
    cyclicCohomT1 A d (shearLeftAddEquiv c (x, y)) = (1 - A) x := by
  have hcy : c • (A - 1) y = d • y := congr_arg (fun f : AddMonoid.End I ↦ f y) hc
  simp only [shearLeftAddEquiv_apply, cyclicCohomT1_apply, map_add]
  have h1 : (1 - A) (c • y) = -(c • (A - 1) y) := by
    rw [map_zsmul]
    change c • (y - A y) = -(c • (A y - y))
    rw [show y - A y = -(A y - y) by abel, smul_neg]
  rw [h1, hcy]
  abel

/-- `T₂(Φ(x, y)) = N(A) y` for `Φ(x, y) = (x + c • y, y)`. -/
theorem cyclicCohomT2_shearLeftAddEquiv (A : AddMonoid.End I) (d : ℕ) (c : ℤ) (x y : I) :
    cyclicCohomT2 A d (shearLeftAddEquiv c (x, y)) = normEnd A d y := by
  simp

/-- Under `c • (A - 1) = d • 1`, `Φ⁻¹(S t) = (0, (A - 1) t)`. -/
theorem shearLeftAddEquiv_symm_cyclicCohomS {A : AddMonoid.End I} {d : ℕ} {c : ℤ}
    (hc : c • (A - 1) = d • (1 : AddMonoid.End I)) (t : I) :
    (shearLeftAddEquiv c).symm (cyclicCohomS A d t) = (0, (A - 1) t) := by
  have hct : c • (A - 1) t = d • t := congr_arg (fun f : AddMonoid.End I ↦ f t) hc
  simp [hct]

/-- Case (a) shear isomorphism of `Example \ref{ejemplo}`: when `c • (A - 1) = d • 1`,
`(x, [y]) ↦ [(x + c • y, y)]` is an additive equivalence from
`ker(A - 1) × (ker(N(A)) / im(A - 1))` onto `(ker T₁ ∩ ker T₂) / im S`. -/
noncomputable def cyclicCohomCaseAAddEquiv (A : AddMonoid.End I) (d : ℕ)
    {c : ℤ} (hc : c • (A - 1) = d • (1 : AddMonoid.End I)) :
    ((A - 1 : AddMonoid.End I) : I →+ I).ker ×
      ((normEnd A d : I →+ I).ker ⧸
        ((A - 1 : AddMonoid.End I) : I →+ I).range.addSubgroupOf
          (normEnd A d : I →+ I).ker) ≃+
      ↥((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) ⧸
        (cyclicCohomS A d).range.addSubgroupOf
          ((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) :=
  let A_sub : I →+ I := (A - 1 : AddMonoid.End I)
  let N_hom : I →+ I := normEnd A d
  let K := (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker
  let Q := ↥K ⧸ (cyclicCohomS A d).range.addSubgroupOf K
  let f₁ : A_sub.ker →+ Q :=
    { toFun := fun x ↦ QuotientAddGroup.mk ⟨(x.1, 0), by
        have hx : (1 - A) x.1 = 0 := by
          have hx' : A_sub x.1 = 0 := AddMonoidHom.mem_ker.mp x.2
          have hsub : (1 - A) x.1 = -(A_sub x.1) :=
            congr_arg (fun f : AddMonoid.End I ↦ f x.1)
              (show (1 - A : AddMonoid.End I) = -(A - 1) by abel)
          rw [hsub, hx', neg_zero]
        exact ⟨by simp [hx], by simp⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ by
        rw [← QuotientAddGroup.mk_add]; congr 1; exact Subtype.ext <| by ext <;> simp }
  let f₂ : N_hom.ker ⧸ A_sub.range.addSubgroupOf N_hom.ker →+ Q :=
    QuotientAddGroup.lift _
      { toFun := fun y ↦ QuotientAddGroup.mk ⟨(c • y.1, y.1), by
          refine ⟨?_, ?_⟩
          · change cyclicCohomT1 A d (c • y.1, y.1) = 0
            rw [← zero_add (c • y.1), ← shearLeftAddEquiv_apply c 0 y.1,
              cyclicCohomT1_shearLeftAddEquiv hc, map_zero]
          · exact y.2⟩
        map_zero' := by simp; rfl
        map_add' := fun _ _ ↦ by
          rw [← QuotientAddGroup.mk_add]
          congr 1; exact Subtype.ext <| by ext <;> simp }
      fun y hy ↦ by
        obtain ⟨t, ht⟩ := hy
        have hct : c • (A - 1) t = d • t := congr_arg (fun f : AddMonoid.End I ↦ f t) hc
        rw [AddMonoidHom.mem_ker]
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        have ht' : (A - 1) t = y.1 := ht
        exact ⟨t, by ext <;> [exact hct.symm.trans (congr_arg (c • ·) ht'); exact ht']⟩
  let Φbar : A_sub.ker × (N_hom.ker ⧸ A_sub.range.addSubgroupOf N_hom.ker) →+ Q := f₁.coprod f₂
  AddEquiv.ofBijective Φbar <| by
    have hΦbar : ∀ (x : A_sub.ker) (y : N_hom.ker),
        Φbar (x, QuotientAddGroup.mk y) = QuotientAddGroup.mk
          ⟨(x.1 + c • y.1, y.1), by
            have hx : (1 - A) x.1 = 0 := by
              have hx' : A_sub x.1 = 0 := AddMonoidHom.mem_ker.mp x.2
              have hsub : (1 - A) x.1 = -(A_sub x.1) :=
                congr_arg (fun f : AddMonoid.End I ↦ f x.1)
                  (show (1 - A : AddMonoid.End I) = -(A - 1) by abel)
              rw [hsub, hx', neg_zero]
            refine ⟨?_, ?_⟩
            · change cyclicCohomT1 A d (x.1 + c • y.1, y.1) = 0
              rw [← shearLeftAddEquiv_apply c x.1 y.1, cyclicCohomT1_shearLeftAddEquiv hc, hx]
            · exact y.2⟩ := fun x y ↦ by
      rw [AddMonoidHom.coprod_apply]
      change f₁ x + f₂ (QuotientAddGroup.mk y) = _
      change QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = _
      rw [← QuotientAddGroup.mk_add]
      congr 1
      exact Subtype.ext <| by ext <;> simp
    refine ⟨(injective_iff_map_eq_zero Φbar).mpr fun ⟨x, q⟩ hq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [hΦbar x y, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hq
      obtain ⟨t, ht⟩ := hq
      have ht1 : d • t = x.1 + c • y.1 := congr_arg Prod.fst ht
      have ht2 : A_sub t = y.1 := congr_arg Prod.snd ht
      have hct : c • A_sub t = d • t := congr_arg (fun f : AddMonoid.End I ↦ f t) hc
      have hy0 :
          (QuotientAddGroup.mk y : ↥N_hom.ker ⧸ A_sub.range.addSubgroupOf N_hom.ker) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]; exact ⟨t, ht2⟩
      have hx0 : x = 0 := Subtype.ext <| by
        calc x.1 = d • t - c • y.1 := eq_sub_of_add_eq ht1.symm
          _ = 0 := by rw [← ht2, hct, sub_self]
      rw [hx0, hy0]; rfl
    · obtain ⟨⟨⟨γ, f₀⟩, hmem⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hx : γ - c • f₀ ∈ A_sub.ker := by
        rw [AddMonoidHom.mem_ker]
        have hT1 : cyclicCohomT1 A d (shearLeftAddEquiv c (γ - c • f₀, f₀)) = 0 := by
          simpa using hmem.1
        rw [cyclicCohomT1_shearLeftAddEquiv hc] at hT1
        change A (γ - c • f₀) - (γ - c • f₀) = 0
        change (γ - c • f₀) - A (γ - c • f₀) = 0 at hT1
        exact neg_eq_zero.mp (by rw [← hT1]; abel)
      have hy : f₀ ∈ N_hom.ker := hmem.2
      refine ⟨(⟨γ - c • f₀, hx⟩, QuotientAddGroup.mk ⟨f₀, hy⟩), ?_⟩
      rw [hΦbar]; congr 1; exact Subtype.ext <| by ext <;> simp

@[simp, grind =]
theorem cyclicCohomCaseAAddEquiv_apply (A : AddMonoid.End I) (d : ℕ)
    {c : ℤ} (hc : c • (A - 1) = d • (1 : AddMonoid.End I))
    (x : ((A - 1 : AddMonoid.End I) : I →+ I).ker)
    (y : (normEnd A d : I →+ I).ker)
    (hmem : (x.1 + c • y.1, y.1) ∈ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) :
    cyclicCohomCaseAAddEquiv A d hc (x, QuotientAddGroup.mk y) =
      QuotientAddGroup.mk ⟨(x.1 + c • y.1, y.1), hmem⟩ := by
  dsimp only [cyclicCohomCaseAAddEquiv]
  rw [AddEquiv.ofBijective_apply, AddMonoidHom.coprod_apply]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.lift_mk]
  rw [← QuotientAddGroup.mk_add]
  congr 1; exact Subtype.ext <| by ext <;> simp

/-- Right shear automorphism `Φ(x, y) = (x, y + c • x)` of `I × I`. -/
def shearRightAddEquiv (c : ℤ) : I × I ≃+ I × I where
  toFun p := (p.1, p.2 + c • p.1)
  invFun p := (p.1, p.2 - c • p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; abel

/-- Unfolding equation for `shearRightAddEquiv`. -/
theorem shearRightAddEquiv_def (c : ℤ) :
    ⇑(shearRightAddEquiv (I := I) c) = fun p ↦ (p.1, p.2 + c • p.1) := rfl

@[simp, grind =]
theorem shearRightAddEquiv_apply (c : ℤ) (x y : I) :
    shearRightAddEquiv c (x, y) = (x, y + c • x) := rfl

@[simp, grind =]
theorem shearRightAddEquiv_symm_apply (c : ℤ) (x y : I) :
    (shearRightAddEquiv c).symm (x, y) = (x, y - c • x) := rfl

/-- Under `A - 1 = c • (d • 1)`, `T₁(Φ(x, y)) = d • y`. -/
theorem cyclicCohomT1_shearRightAddEquiv {A : AddMonoid.End I} {d : ℕ} {c : ℤ}
    (hc : A - 1 = c • (d • (1 : AddMonoid.End I))) (x y : I) :
    cyclicCohomT1 A d (shearRightAddEquiv c (x, y)) = d • y := by
  have hcx : (A - 1) x = c • (d • x) := congr_arg (fun f : AddMonoid.End I ↦ f x) hc
  simp only [shearRightAddEquiv_apply, cyclicCohomT1_apply, nsmul_add]
  have h1 : (1 - A) x = -(c • (d • x)) := by
    change x - A x = -(c • (d • x))
    change A x - x = c • (d • x) at hcx
    rw [show x - A x = -(A x - x) by abel, hcx]
  have hdc : d • (c • x) = c • (d • x) := by
    rw [← natCast_zsmul (c • x) d, smul_comm, natCast_zsmul]
  rw [h1, hdc]
  abel

/-- `T₂(Φ(x, y)) = N(A) (y + c • x)` for `Φ(x, y) = (x, y + c • x)`. -/
theorem cyclicCohomT2_shearRightAddEquiv (A : AddMonoid.End I) (d : ℕ) (c : ℤ) (x y : I) :
    cyclicCohomT2 A d (shearRightAddEquiv c (x, y)) = normEnd A d (y + c • x) := rfl

/-- Under `A - 1 = c • (d • 1)`, `Φ⁻¹(S t) = (d • t, 0)`. -/
theorem shearRightAddEquiv_symm_cyclicCohomS {A : AddMonoid.End I} {d : ℕ} {c : ℤ}
    (hc : A - 1 = c • (d • (1 : AddMonoid.End I))) (t : I) :
    (shearRightAddEquiv c).symm (cyclicCohomS A d t) = (d • t, 0) := by
  have hct : (A - 1) t = c • (d • t) := congr_arg (fun f : AddMonoid.End I ↦ f t) hc
  simp [hct]

/-- Under `A - 1 = c • (d • 1)`, if `d • y = 0` then `A y = y` and `N(A) y = 0`. -/
theorem normEnd_eq_zero_of_nsmul_eq_zero {A : AddMonoid.End I} {d : ℕ} {c : ℤ}
    (hc : A - 1 = c • (d • (1 : AddMonoid.End I))) {y : I} (hy : d • y = 0) :
    normEnd A d y = 0 := by
  have hAy : A y = y := by
    have h := congr_arg (fun f : AddMonoid.End I ↦ f y) hc
    change A y - y = c • (d • y) at h
    rw [hy, smul_zero] at h
    exact sub_eq_zero.mp h
  have hpow : ∀ ℓ : ℕ, (A ^ ℓ) y = y := fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have : (A ^ (ℓ + 1)) y = A ((A ^ ℓ) y) := by rw [pow_succ']; rfl
      rw [this, ih, hAy]
  rw [normEnd_apply]
  simp [hpow, hy]

/-- Under `A ^ d = 1` and `A - 1 = c • (d • 1)`, `im (d • 1) ≤ ker (c • normEnd A d)`. -/
theorem nsmul_range_le_ker_smul_normEnd {A : AddMonoid.End I} {d : ℕ} (hAd : A ^ d = 1)
    {c : ℤ} (hc : A - 1 = c • (d • (1 : AddMonoid.End I))) :
    ((d • (1 : AddMonoid.End I)) : I →+ I).range ≤
      ((c • normEnd A d : AddMonoid.End I) : I →+ I).ker := by
  rintro _ ⟨t, rfl⟩
  change (c • normEnd A d) ((d • (1 : AddMonoid.End I)) t) = 0
  have h1 : (c • normEnd A d) ((d • (1 : AddMonoid.End I)) t) =
      c • normEnd A d ((d • (1 : AddMonoid.End I)) t) := rfl
  rw [h1, ← map_zsmul]
  have hct : c • (d • (1 : AddMonoid.End I)) t = (A - 1) t :=
    (congr_arg (fun f : AddMonoid.End I ↦ f t) hc).symm
  rw [hct]
  change (normEnd A d * (A - 1)) t = 0
  rw [normEnd_mul_sub_one, hAd, sub_self]
  rfl

/-- Case (b) shear isomorphism of `Example \ref{ejemplo}`: when `A - 1 = c • (d • 1)`,
`([x], y) ↦ [(x, y + c • x)]` is an additive equivalence from
`(ker(c • N(A)) / im(d • 1)) × ker(d • 1)` onto `(ker T₁ ∩ ker T₂) / im S`. -/
noncomputable def cyclicCohomCaseBAddEquiv (A : AddMonoid.End I) (d : ℕ)
    {c : ℤ} (hc : A - 1 = c • (d • (1 : AddMonoid.End I))) :
    (((c • normEnd A d : AddMonoid.End I) : I →+ I).ker ⧸
        ((d • (1 : AddMonoid.End I)) : I →+ I).range.addSubgroupOf
          ((c • normEnd A d : AddMonoid.End I) : I →+ I).ker) ×
      ((d • (1 : AddMonoid.End I)) : I →+ I).ker ≃+
      ↥((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) ⧸
        (cyclicCohomS A d).range.addSubgroupOf
          ((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) :=
  let d_hom : I →+ I := (d • (1 : AddMonoid.End I) : AddMonoid.End I)
  let cN_hom : I →+ I := (c • normEnd A d : AddMonoid.End I)
  let K := (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker
  let Q := ↥K ⧸ (cyclicCohomS A d).range.addSubgroupOf K
  let f₁ : cN_hom.ker ⧸ d_hom.range.addSubgroupOf cN_hom.ker →+ Q :=
    QuotientAddGroup.lift _
      { toFun := fun x ↦ QuotientAddGroup.mk ⟨(x.1, c • x.1), by
          refine ⟨?_, ?_⟩
          · change cyclicCohomT1 A d (x.1, c • x.1) = 0
            rw [← zero_add (c • x.1), ← shearRightAddEquiv_apply c x.1 0,
              cyclicCohomT1_shearRightAddEquiv hc, smul_zero]
          · change normEnd A d (c • x.1) = 0
            rw [map_zsmul]; exact x.2⟩
        map_zero' := by simp; rfl
        map_add' := fun _ _ ↦ by
          rw [← QuotientAddGroup.mk_add]; congr 1; exact Subtype.ext <| by ext <;> simp }
      fun x hx ↦ by
        obtain ⟨t, ht⟩ := hx
        have hct : (A - 1) t = c • (d • t) := congr_arg (fun f : AddMonoid.End I ↦ f t) hc
        rw [AddMonoidHom.mem_ker]
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        have ht' : d • t = x.1 := by
          have hd : ∀ (k : ℕ) (z : I), (k • (1 : AddMonoid.End I)) z = k • z := fun k z ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [succ_nsmul, succ_nsmul]
              change (k • (1 : AddMonoid.End I)) z + (1 : AddMonoid.End I) z = k • z + z
              rw [ih, AddMonoid.End.one_apply]
          exact (hd d t).symm.trans ht
        exact ⟨t, by ext <;> [exact ht'; (change (A - 1) t = c • x.1; rw [hct, ht'])]⟩
  let f₂ : d_hom.ker →+ Q :=
    { toFun := fun y ↦ QuotientAddGroup.mk ⟨(0, y.1), by
        have hy : d • y.1 = 0 := by
          have hy' : d_hom y.1 = 0 := AddMonoidHom.mem_ker.mp y.2
          have hd : ∀ (k : ℕ) (z : I), (k • (1 : AddMonoid.End I)) z = k • z := fun k z ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [succ_nsmul, succ_nsmul]
              change (k • (1 : AddMonoid.End I)) z + (1 : AddMonoid.End I) z = k • z + z
              rw [ih, AddMonoid.End.one_apply]
          exact (hd d y.1).symm.trans hy'
        have hNy : normEnd A d y.1 = 0 := normEnd_eq_zero_of_nsmul_eq_zero hc hy
        exact ⟨by simp [hy], by simp [hNy]⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ by
        rw [← QuotientAddGroup.mk_add]; congr 1; exact Subtype.ext <| by ext <;> simp }
  let Φbar : (cN_hom.ker ⧸ d_hom.range.addSubgroupOf cN_hom.ker) × d_hom.ker →+ Q := f₁.coprod f₂
  AddEquiv.ofBijective Φbar <| by
    have hΦbar : ∀ (x : cN_hom.ker) (y : d_hom.ker),
        Φbar (QuotientAddGroup.mk x, y) = QuotientAddGroup.mk
          ⟨(x.1, y.1 + c • x.1), by
            have hy : d • y.1 = 0 := by
              have hy' : d_hom y.1 = 0 := AddMonoidHom.mem_ker.mp y.2
              have hd : ∀ (k : ℕ) (z : I), (k • (1 : AddMonoid.End I)) z = k • z := fun k z ↦ by
                induction k with
                | zero => simp
                | succ k ih =>
                  rw [succ_nsmul, succ_nsmul]
                  change (k • (1 : AddMonoid.End I)) z + (1 : AddMonoid.End I) z = k • z + z
                  rw [ih, AddMonoid.End.one_apply]
              exact (hd d y.1).symm.trans hy'
            have hNy : normEnd A d y.1 = 0 := normEnd_eq_zero_of_nsmul_eq_zero hc hy
            have hNx : normEnd A d (c • x.1) = 0 := by rw [map_zsmul]; exact x.2
            refine ⟨?_, ?_⟩
            · change cyclicCohomT1 A d (x.1, y.1 + c • x.1) = 0
              rw [← shearRightAddEquiv_apply c x.1 y.1, cyclicCohomT1_shearRightAddEquiv hc, hy]
            · change normEnd A d (y.1 + c • x.1) = 0
              rw [map_add, hNy, hNx, zero_add]⟩ := fun x y ↦ by
      rw [AddMonoidHom.coprod_apply]
      change f₁ (QuotientAddGroup.mk x) + f₂ y = _
      change QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = _
      rw [← QuotientAddGroup.mk_add]
      congr 1; exact Subtype.ext <| by ext <;> simp [add_comm]
    refine ⟨(injective_iff_map_eq_zero Φbar).mpr fun ⟨q, y⟩ hq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [hΦbar x y, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hq
      obtain ⟨t, ht⟩ := hq
      have ht1 : d_hom t = x.1 := congr_arg Prod.fst ht
      have ht2 : (A - 1) t = y.1 + c • x.1 := congr_arg Prod.snd ht
      have hct : (A - 1) t = c • (d • t) := congr_arg (fun f : AddMonoid.End I ↦ f t) hc
      have hx0 :
          (QuotientAddGroup.mk x : ↥cN_hom.ker ⧸ d_hom.range.addSubgroupOf cN_hom.ker) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]; exact ⟨t, ht1⟩
      have hy0 : y = 0 := Subtype.ext <| by
        calc y.1 = (A - 1) t - c • x.1 := eq_sub_of_add_eq ht2.symm
          _ = 0 := by rw [hct]; change c • (d_hom t) - c • x.1 = 0; rw [ht1, sub_self]
      rw [hx0, hy0]; rfl
    · obtain ⟨⟨⟨γ, f₀⟩, hmem⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hy : f₀ - c • γ ∈ d_hom.ker := by
        rw [AddMonoidHom.mem_ker]
        have hT1 : cyclicCohomT1 A d (shearRightAddEquiv c (γ, f₀ - c • γ)) = 0 := by
          simpa using hmem.1
        rw [cyclicCohomT1_shearRightAddEquiv hc] at hT1
        exact hT1
      have hNy : normEnd A d (f₀ - c • γ) = 0 := normEnd_eq_zero_of_nsmul_eq_zero hc hy
      have hx : γ ∈ cN_hom.ker := by
        rw [AddMonoidHom.mem_ker]
        change c • normEnd A d γ = 0
        rw [← map_zsmul]
        have hT2 : normEnd A d f₀ = 0 := hmem.2
        rw [show c • γ = f₀ - (f₀ - c • γ) by abel, map_sub, hT2, hNy, sub_zero]
      refine ⟨(QuotientAddGroup.mk ⟨γ, hx⟩, ⟨f₀ - c • γ, hy⟩), ?_⟩
      rw [hΦbar]; congr 1; exact Subtype.ext <| by ext <;> simp

@[simp, grind =]
theorem cyclicCohomCaseBAddEquiv_apply (A : AddMonoid.End I) (d : ℕ)
    {c : ℤ} (hc : A - 1 = c • (d • (1 : AddMonoid.End I)))
    (x : ((c • normEnd A d : AddMonoid.End I) : I →+ I).ker)
    (y : ((d • (1 : AddMonoid.End I)) : I →+ I).ker)
    (hmem : (x.1, y.1 + c • x.1) ∈ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) :
    cyclicCohomCaseBAddEquiv A d hc (QuotientAddGroup.mk x, y) =
      QuotientAddGroup.mk ⟨(x.1, y.1 + c • x.1), hmem⟩ := by
  dsimp only [cyclicCohomCaseBAddEquiv]
  rw [AddEquiv.ofBijective_apply, AddMonoidHom.coprod_apply]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.lift_mk]
  rw [← QuotientAddGroup.mk_add]
  congr 1; exact Subtype.ext <| by ext <;> simp [add_comm]

/-! #### Example 3.6 (`I = ZMod (p ^ 2)`, `n = 2`) -/

/-- For prime `p`, `2 ≤ η`, and `ℓ < p ^ η`, `p ^ 2 ∣ (p ^ η).choose (ℓ + 1) * p ^ ℓ`. -/
theorem prime_sq_dvd_choose_prime_pow_mul_pow {p η ℓ : ℕ} (hp : p.Prime) (hη : 2 ≤ η)
    (hℓ : ℓ < p ^ η) : p ^ 2 ∣ (p ^ η).choose (ℓ + 1) * p ^ ℓ := by
  set t := (ℓ + 1).factorization p
  have hdvd : p ^ (η - t) ∣ (p ^ η).choose (ℓ + 1) := by
    rw [← Nat.factorization_choose_prime_pow hp (Nat.succ_le_of_lt hℓ) (Nat.succ_ne_zero ℓ)]
    exact Nat.ordProj_dvd _ p
  have hpt : p ^ t ≤ ℓ + 1 := Nat.le_of_dvd (Nat.succ_pos ℓ) (Nat.ordProj_dvd (ℓ + 1) p)
  have htη : t ≤ η := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hpt.trans hℓ)
  have htℓ : t ≤ ℓ := by
    have := Nat.pow_le_pow_left hp.two_le t
    have := Nat.lt_two_pow_self (n := t)
    omega
  exact (pow_dvd_pow p (by omega : 2 ≤ η - t + ℓ)).trans
    (by rw [pow_add]; exact mul_dvd_mul hdvd dvd_rfl)

/-- Differential `T₁` for Example 3.6 (`I = ZMod (p ^ 2)`, `n = 2`, `Aᵢ = 1 + p bᵢ`). -/
def ex36T1 (p η₁ η₂ b₁ b₂ : ℕ) :
    ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) →+
      ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) where
  toFun y :=
    ((p ^ η₁ : ZMod (p ^ 2)) * y.2.2.1 - (p * b₁ : ZMod (p ^ 2)) * y.1,
     (p ^ η₁ : ZMod (p ^ 2)) * y.2.2.2.2.1 - (p * b₂ : ZMod (p ^ 2)) * y.1,
     (p ^ η₂ : ZMod (p ^ 2)) * y.2.2.2.1 - (p * b₁ : ZMod (p ^ 2)) * y.2.1,
     (p ^ η₂ : ZMod (p ^ 2)) * y.2.2.2.2.2 - (p * b₂ : ZMod (p ^ 2)) * y.2.1)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem ex36T1_apply (p η₁ η₂ b₁ b₂ : ℕ)
    (y : ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :
    ex36T1 p η₁ η₂ b₁ b₂ y =
      ((p ^ η₁ : ZMod (p ^ 2)) * y.2.2.1 - (p * b₁ : ZMod (p ^ 2)) * y.1,
       (p ^ η₁ : ZMod (p ^ 2)) * y.2.2.2.2.1 - (p * b₂ : ZMod (p ^ 2)) * y.1,
       (p ^ η₂ : ZMod (p ^ 2)) * y.2.2.2.1 - (p * b₁ : ZMod (p ^ 2)) * y.2.1,
       (p ^ η₂ : ZMod (p ^ 2)) * y.2.2.2.2.2 - (p * b₂ : ZMod (p ^ 2)) * y.2.1) := rfl

/-- Norm differential `T₂` for Example 3.6 (`I = ZMod (p ^ 2)`, `n = 2`, `Aᵢ = 1 + p bᵢ`). -/
def ex36T2 (p η₁ η₂ b₁ b₂ : ℕ) :
    ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) →+
      ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) where
  toFun y :=
    let N₁ := ∑ j ∈ Finset.range (p ^ η₁), (1 + (p * b₁ : ZMod (p ^ 2))) ^ j
    let N₂ := ∑ j ∈ Finset.range (p ^ η₂), (1 + (p * b₂ : ZMod (p ^ 2))) ^ j
    (N₁ * y.2.2.1, N₁ * y.2.2.2.1, N₂ * y.2.2.2.2.1, N₂ * y.2.2.2.2.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem ex36T2_apply (p η₁ η₂ b₁ b₂ : ℕ)
    (y : ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :
    ex36T2 p η₁ η₂ b₁ b₂ y =
      ((∑ j ∈ Finset.range (p ^ η₁), (1 + (p * b₁ : ZMod (p ^ 2))) ^ j) * y.2.2.1,
       (∑ j ∈ Finset.range (p ^ η₁), (1 + (p * b₁ : ZMod (p ^ 2))) ^ j) * y.2.2.2.1,
       (∑ j ∈ Finset.range (p ^ η₂), (1 + (p * b₂ : ZMod (p ^ 2))) ^ j) * y.2.2.2.2.1,
       (∑ j ∈ Finset.range (p ^ η₂), (1 + (p * b₂ : ZMod (p ^ 2))) ^ j) * y.2.2.2.2.2) := rfl

/-- Bracket differential `T₃` for Example 3.6 (`I = ZMod (p ^ 2)`, `n = 2`, `Aᵢ = 1 + p bᵢ`). -/
def ex36T3 (p b₁ b₂ : ℕ) :
    ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) →+
      ZMod (p ^ 2) × ZMod (p ^ 2) where
  toFun y :=
    ((p * b₁ : ZMod (p ^ 2)) * y.2.2.2.2.1 - (p * b₂ : ZMod (p ^ 2)) * y.2.2.1,
     (p * b₁ : ZMod (p ^ 2)) * y.2.2.2.2.2 - (p * b₂ : ZMod (p ^ 2)) * y.2.2.2.1)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem ex36T3_apply (p b₁ b₂ : ℕ)
    (y : ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :
    ex36T3 p b₁ b₂ y =
      ((p * b₁ : ZMod (p ^ 2)) * y.2.2.2.2.1 - (p * b₂ : ZMod (p ^ 2)) * y.2.2.1,
       (p * b₁ : ZMod (p ^ 2)) * y.2.2.2.2.2 - (p * b₂ : ZMod (p ^ 2)) * y.2.2.2.1) := rfl

/-- Coboundary map `S` for Example 3.6 (`I = ZMod (p ^ 2)`, `n = 2`, `Aᵢ = 1 + p bᵢ`). -/
def ex36S (p η₁ η₂ b₁ b₂ : ℕ) :
    ZMod (p ^ 2) × ZMod (p ^ 2) →+
      ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) where
  toFun x :=
    ((p ^ η₁ : ZMod (p ^ 2)) * x.1, (p ^ η₂ : ZMod (p ^ 2)) * x.2,
     (p * b₁ : ZMod (p ^ 2)) * x.1, (p * b₁ : ZMod (p ^ 2)) * x.2,
     (p * b₂ : ZMod (p ^ 2)) * x.1, (p * b₂ : ZMod (p ^ 2)) * x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem ex36S_apply (p η₁ η₂ b₁ b₂ : ℕ) (x : ZMod (p ^ 2) × ZMod (p ^ 2)) :
    ex36S p η₁ η₂ b₁ b₂ x =
      ((p ^ η₁ : ZMod (p ^ 2)) * x.1, (p ^ η₂ : ZMod (p ^ 2)) * x.2,
       (p * b₁ : ZMod (p ^ 2)) * x.1, (p * b₁ : ZMod (p ^ 2)) * x.2,
       (p * b₂ : ZMod (p ^ 2)) * x.1, (p * b₂ : ZMod (p ^ 2)) * x.2) := rfl

/-- Shear automorphism `Φ` on `(ZMod (p ^ 2))^6` for Example 3.6. -/
def ex36Shear (p d b₂ : ℕ) :
    ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) ≃+
      ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) where
  toFun y := (y.1, y.2.1, y.2.2.1, y.2.2.2.1,
    y.2.2.2.2.1 + (d * b₂ : ZMod (p ^ 2)) * y.2.2.1,
    y.2.2.2.2.2 + (d * b₂ : ZMod (p ^ 2)) * y.2.2.2.1)
  invFun y := (y.1, y.2.1, y.2.2.1, y.2.2.2.1,
    y.2.2.2.2.1 - (d * b₂ : ZMod (p ^ 2)) * y.2.2.1,
    y.2.2.2.2.2 - (d * b₂ : ZMod (p ^ 2)) * y.2.2.2.1)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem ex36Shear_apply (p d b₂ : ℕ) (y₁ y₂ y₁₁ y₁₂ y₂₁ y₂₂ : ZMod (p ^ 2)) :
    ex36Shear p d b₂ (y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂) =
      (y₁, y₂, y₁₁, y₁₂, y₂₁ + (d * b₂ : ZMod (p ^ 2)) * y₁₁,
        y₂₂ + (d * b₂ : ZMod (p ^ 2)) * y₁₂) := rfl

@[simp, grind =]
theorem ex36Shear_symm_apply (p d b₂ : ℕ) (y₁ y₂ y₁₁ y₁₂ y₂₁ y₂₂ : ZMod (p ^ 2)) :
    (ex36Shear p d b₂).symm (y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂) =
      (y₁, y₂, y₁₁, y₁₂, y₂₁ - (d * b₂ : ZMod (p ^ 2)) * y₁₁,
        y₂₂ - (d * b₂ : ZMod (p ^ 2)) * y₁₂) := rfl

private lemma zmod_prime_sq_mul_eq_prime {p d b₁ : ℕ} (hd : d * b₁ ≡ 1 [MOD p]) :
    (p : ZMod (p ^ 2)) * d * b₁ = p := by
  have h1 : (p * (d * b₁)) % (p * p) = (p * 1) % (p * p) := by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hd]
  rw [← sq, mul_one, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff] at h1
  simpa [Nat.cast_mul, mul_assoc] using h1

/-- Evaluation of `T₁ ∘ Φ`, `T₂ ∘ Φ`, `T₃ ∘ Φ`, and `Φ⁻¹ ∘ S` for Example 3.6. -/
theorem ex36_shear_formulas {p η₁ η₂ b₁ b₂ d : ℕ} (hp : p.Prime) (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    (hd : d * b₁ ≡ 1 [MOD p]) (y₁ y₂ y₁₁ y₁₂ y₂₁ y₂₂ x₁ x₂ : ZMod (p ^ 2)) :
    ex36T1 p η₁ η₂ b₁ b₂ (ex36Shear p d b₂ (y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂)) =
        (-(p * b₁ : ZMod (p ^ 2)) * y₁, -(p * b₂ : ZMod (p ^ 2)) * y₁,
         -(p * b₁ : ZMod (p ^ 2)) * y₂, -(p * b₂ : ZMod (p ^ 2)) * y₂) ∧
      ex36T2 p η₁ η₂ b₁ b₂ (ex36Shear p d b₂ (y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂)) = (0, 0, 0, 0) ∧
      ex36T3 p b₁ b₂ (ex36Shear p d b₂ (y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂)) =
        ((p * b₁ : ZMod (p ^ 2)) * y₂₁, (p * b₁ : ZMod (p ^ 2)) * y₂₂) ∧
      (ex36Shear p d b₂).symm (ex36S p η₁ η₂ b₁ b₂ (x₁, x₂)) =
        (0, 0, (p * b₁ : ZMod (p ^ 2)) * x₁, (p * b₁ : ZMod (p ^ 2)) * x₂, 0, 0) := by
  have hp1 : (p ^ η₁ : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hη₁
  have hp2 : (p ^ η₂ : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hη₂
  have hN₁ : ∑ j ∈ Finset.range (p ^ η₁), (1 + (p * b₁ : ZMod (p ^ 2))) ^ j = 0 := by
    simpa [Nat.cast_mul] using sum_geom_one_add_mul_prime_eq_zero (r := 2) hp hη₁ b₁
  have hN₂ : ∑ j ∈ Finset.range (p ^ η₂), (1 + (p * b₂ : ZMod (p ^ 2))) ^ j = 0 := by
    simpa [Nat.cast_mul] using sum_geom_one_add_mul_prime_eq_zero (r := 2) hp hη₂ b₂
  have hdb : (p : ZMod (p ^ 2)) * d * b₁ = p := zmod_prime_sq_mul_eq_prime hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [ex36T1, hp1, hp2]
  · ext <;> simp [ex36T2, hN₁, hN₂]
  · ext <;> simp [ex36T3]
    · linear_combination (b₂ * y₁₁) * hdb
    · linear_combination (b₂ * y₁₂) * hdb
  · ext <;> simp [ex36S, hp1, hp2]
    · linear_combination -(b₂ * x₁) * hdb
    · linear_combination -(b₂ * x₂) * hdb

end ShearEquivalences

/-! ### 4. Section 4 norm-sum evaluations, parameter bijections, and witnesses -/

section Section4EvalAndParams

/-- Explicit expansion of `(1 + (p ^ e * k : ZMod (p ^ r))) ^ h` as a linear term
`1 + p ^ e * k * h` when `p ^ r ∣ p ^ (2 * e)`. -/
theorem one_add_pow_mul_eq_of_le {p r e : ℕ} (her : r ≤ 2 * e) (k h : ℕ) :
    (1 + (p ^ e * k : ZMod (p ^ r))) ^ h = 1 + (p ^ e * k * h : ZMod (p ^ r)) := by
  rw [add_comm 1 _, add_pow]
  have hzero : ∀ j ∈ Finset.Ico 2 (h + 1),
      (p ^ e * k : ZMod (p ^ r)) ^ j * 1 ^ (h - j) * (h.choose j : ZMod (p ^ r)) = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hdvd : p ^ r ∣ (p ^ e) ^ j := by
      rw [← pow_mul]
      exact pow_dvd_pow p (her.trans (mul_comm 2 e ▸ Nat.mul_le_mul_left e hj.1))
    have hpow : (p ^ e * k : ZMod (p ^ r)) ^ j = 0 := by
      rw [mul_pow, show (p ^ e : ZMod (p ^ r)) ^ j = (((p ^ e) ^ j : ℕ) : ZMod (p ^ r)) by
        push_cast; rfl, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
    rw [hpow, zero_mul, zero_mul]
  rcases lt_or_ge h 1 with hh | hh
  · obtain rfl : h = 0 := by omega
    simp
  · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ h + 1),
      Finset.sum_eq_zero hzero, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp

/-- Geometric sum `∑ j ∈ range h, (1 + p ^ e * k) ^ j = h + p ^ e * k * (h.choose 2)` when
`p ^ r ∣ p ^ (2 * e)`. -/
theorem sum_geom_one_add_mul_eq_of_le {p r e : ℕ} (her : r ≤ 2 * e) (k h : ℕ) :
    ∑ j ∈ Finset.range h, (1 + (p ^ e * k : ZMod (p ^ r))) ^ j =
      (h : ZMod (p ^ r)) + (p ^ e * k : ZMod (p ^ r)) * ((h.choose 2 : ℕ) : ZMod (p ^ r)) := by
  have hstep : ∀ j : ℕ, (1 + (p ^ e * k : ZMod (p ^ r))) ^ j =
      1 + (p ^ e * k : ZMod (p ^ r)) * (j : ZMod (p ^ r)) := fun j ↦ by
    simpa [mul_assoc] using one_add_pow_mul_eq_of_le (p := p) (r := r) (e := e) her k j
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum]
  congr 1; congr 1
  induction h with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.cast_add]
    ring

/-- Expansion `(-1 - (2 ^ e * k : ZMod (2 ^ r))) ^ h = (-1) ^ h * (1 + 2 ^ e * k * h)` when
`r ≤ 2 * e` (`Remark` line 1936 repaired with the `* h` factor). -/
theorem neg_one_sub_pow_mul_eq_of_le {r e : ℕ} (her : r ≤ 2 * e) (k h : ℕ) :
    (-1 - (2 ^ e * k : ZMod (2 ^ r))) ^ h =
      (-1 : ZMod (2 ^ r)) ^ h * (1 + (2 ^ e * k * h : ZMod (2 ^ r))) := by
  rw [show (-1 - (2 ^ e * k : ZMod (2 ^ r))) =
      (-1 : ZMod (2 ^ r)) * (1 + (2 ^ e * k : ZMod (2 ^ r))) by ring, mul_pow]
  simpa [Nat.cast_ofNat] using congr_arg ((-1 : ZMod (2 ^ r)) ^ h * ·)
    (one_add_pow_mul_eq_of_le (p := 2) her k h)

/-- Norm sum `∑ j ∈ range h, (-1 - (2 ^ e * k : ZMod (2 ^ r))) ^ j` when `r ≤ 2 * e`. -/
theorem sum_geom_neg_one_sub_mul_eq_of_le {r e : ℕ} (her : r ≤ 2 * e) (k h : ℕ) :
    ∑ j ∈ Finset.range h, (-1 - (2 ^ e * k : ZMod (2 ^ r))) ^ j =
      (∑ j ∈ Finset.range h, (-1 : ZMod (2 ^ r)) ^ j) +
        (2 ^ e * k : ZMod (2 ^ r)) * ∑ j ∈ Finset.range h, (-1 : ZMod (2 ^ r)) ^ j * j := by
  have hstep : ∀ j : ℕ, (-1 - (2 ^ e * k : ZMod (2 ^ r))) ^ j =
      (-1 : ZMod (2 ^ r)) ^ j + (2 ^ e * k : ZMod (2 ^ r)) * ((-1 : ZMod (2 ^ r)) ^ j * j) :=
    fun j ↦ by
      rw [neg_one_sub_pow_mul_eq_of_le her k j]
      ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Closed form of the alternating sum `∑ j ∈ range h, (-1)^j` modulo parity of `h`. -/
theorem sum_geom_neg_one_eq_ite {R : Type*} [Ring R] (h : ℕ) :
    ∑ j ∈ Finset.range h, (-1 : R) ^ j = if Even h then 0 else 1 := by
  induction h with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with hm | hm
    · have hnot : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hnot, hm.neg_one_pow]
    · have hev : Even (m + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hm)
      have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
      simp [hnot, hev, hm.neg_one_pow]

/-- Closed form `(-1)^h * (1 + 2^{r-η} * k * h)` in the `η + 1 < r` `a = -1 - 2^{r-η} * k` case
of Section 4.4 when `2 * η ≤ r` (so `r ≤ 2 * (r - η)`). -/
theorem neg_one_sub_pow_mul_two_pow_ge {r η : ℕ} (hrη : 2 * η ≤ r) (k h : ℕ) :
    (-1 - ((2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) ^ h =
      (-1 : ZMod (2 ^ r)) ^ h * (1 + ((2 ^ (r - η) * k * h : ℕ) : ZMod (2 ^ r))) := by
  have her : r ≤ 2 * (r - η) := by omega
  simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using neg_one_sub_pow_mul_eq_of_le her k h

/-- Refutation of the literal line 1936 formula `(-1)^h * (1 + 2^{r-η} k) * y` (omitting `* h`):
at `η = 2`, `r = 4`, `k = 2`, `h = 0`, `y = 1` in `ZMod 16`, the actual action is `1` while the
literal formula gives `9`. -/
theorem exists_counterexample_remark1936_raw_action :
    ∃ (η r k h : ℕ) (y : ZMod (2 ^ r)),
      1 ≤ η ∧ η + 1 < r ∧
        ((-1 - ((2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) ^ h) * y ≠
          (-1 : ZMod (2 ^ r)) ^ h * (1 + ((2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) * y :=
  ⟨2, 4, 2, 0, 1, by omega, by omega, by decide⟩

/-- Sharpness witness for Prop 4.10 (`p = 2`, `(η, r) = (1, 2)`, `k = 1`, `f₀ = 1`): the linear
cocycle formula `f₀ * h * h'` holds on canonical representatives `h < 2`, whereas for `h = 2` we
have `1 + 3 = 0 ≠ 2` in `ZMod 4`. -/
theorem exists_counterexample_prop410_two_h_ge_two :
    ∃ (f₀ : ZMod 4) (h h' : ℕ),
      (∑ j ∈ Finset.range h, (1 + 2 : ZMod 4) ^ j) * f₀ * (h' : ZMod 4) ≠
        f₀ * (h : ZMod 4) * (h' : ZMod 4) :=
  ⟨1, 2, 1, by decide⟩

/-- Canonical representative existence and uniqueness for any additive equivalence
`ZMod A × ZMod B ≃+ Q` with `A, B ≠ 0`. -/
theorem paramReprExistsUnique {A B : ℕ} [NeZero A] [NeZero B] {Q : Type*} [AddCommGroup Q]
    (e : ZMod A × ZMod B ≃+ Q) (q : Q) :
    ∃! p : ℕ × ℕ, p.1 < A ∧ p.2 < B ∧ e ((p.1 : ZMod A), (p.2 : ZMod B)) = q := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective q
  refine ⟨⟨u.val, v.val⟩, ⟨u.val_lt, v.val_lt, by simp⟩, ?_⟩
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂, heq⟩
  have huv := e.injective heq
  rw [Prod.ext_iff] at huv
  dsimp only at hz₁ hz₂ huv
  have h1 : z₁ = u.val := by rw [← ZMod.val_natCast_of_lt hz₁, huv.1]
  have h2 : z₂ = v.val := by rw [← ZMod.val_natCast_of_lt hz₂, huv.2]
  exact Prod.ext h1 h2

/-- Master Case (a) parameter equivalence for cyclic `p`-power cohomology `H²`:
under `c • (A - 1) = d • 1`, `ker(A - 1) = im(p^(r - k₁))`, `ker(N(A)) = im(p^(r - n))`, and
`im(A - 1) = im(p^(r - m))`, `ZMod (p ^ k₁) × ZMod (p ^ k₂)` is canonically isomorphic to
`(ker T₁ ∩ ker T₂) / im S`. -/
noncomputable def primePowCaseAMasterEquiv {p r k₁ k₂ m n : ℕ} (hp : p.Prime)
    {A : AddMonoid.End (ZMod (p ^ r))} {d : ℕ} {c : ℤ}
    (hc : c • (A - 1) = d • (1 : AddMonoid.End (ZMod (p ^ r))))
    (hk₁ : ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k₁))).range)
    (hk₂ : (normEnd A d : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range)
    (hrng : ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range)
    (hk1r : k₁ ≤ r) (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    (hk2eq : k₂ = n - m) :
    ZMod (p ^ k₁) × ZMod (p ^ k₂) ≃+
      ↥((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) ⧸
        (cyclicCohomS A d).range.addSubgroupOf
          ((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  let e₁ : ZMod (p ^ k₁) ≃+
      ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker :=
    (primePowRangeAddEquiv p hk1r).trans (AddEquiv.addSubgroupCongr hk₁.symm)
  let e₂ : ZMod (p ^ k₂) ≃+ ((normEnd A d : ZMod (p ^ r) →+ _).ker ⧸
      ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range.addSubgroupOf
        (normEnd A d : ZMod (p ^ r) →+ _).ker) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hk2eq)).toAddEquiv.trans <|
      (primePowSubquotientAddEquiv p hp hmn hnr s hs).trans
        (QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₂.symm)
  (e₁.prodCongr e₂).trans (cyclicCohomCaseAAddEquiv A d hc)

/-- Master Case (b) parameter equivalence for cyclic `p`-power cohomology `H²`:
under `A - 1 = c • (d • 1)`, `ker(c • N(A)) = im(p^(r - n))`, `im(d • 1) = im(p^(r - m))`, and
`ker(d • 1) = im(p^(r - k₂))`, `ZMod (p ^ k₁) × ZMod (p ^ k₂)` is canonically isomorphic to
`(ker T₁ ∩ ker T₂) / im S`. -/
noncomputable def primePowCaseBMasterEquiv {p r k₁ k₂ m n : ℕ} (hp : p.Prime)
    {A : AddMonoid.End (ZMod (p ^ r))} {d : ℕ} {c : ℤ}
    (hc : A - 1 = c • (d • (1 : AddMonoid.End (ZMod (p ^ r)))))
    (hk₁ : ((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range)
    (hrng : ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range)
    (hk₂ : ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k₂))).range)
    (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    (hk1eq : k₁ = n - m) (hk2r : k₂ ≤ r) :
    ZMod (p ^ k₁) × ZMod (p ^ k₂) ≃+
      ↥((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) ⧸
        (cyclicCohomS A d).range.addSubgroupOf
          ((cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  let e₁ : ZMod (p ^ k₁) ≃+
      (((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker ⧸
        ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range.addSubgroupOf
          ((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hk1eq)).toAddEquiv.trans <|
      (primePowSubquotientAddEquiv p hp hmn hnr s hs).trans
        (QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₁.symm)
  let e₂ : ZMod (p ^ k₂) ≃+
      ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker :=
    (primePowRangeAddEquiv p hk2r).trans (AddEquiv.addSubgroupCongr hk₂.symm)
  (e₁.prodCongr e₂).trans (cyclicCohomCaseBAddEquiv A d hc)

end Section4EvalAndParams

end Papers.arxiv_2506_12341

