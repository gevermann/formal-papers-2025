module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dong, Hui Feng, Qian Wang, "OptHQC:
   Optimize HQC for High-Performance Post-Quantum Cryptography", arXiv:2512.12904,
   https://arxiv.org/abs/2512.12904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.InformationTheory.Coding.CyclicAdjoint
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming

/-!
# OptHQC Core Algebraic Definitions and Parameter Sets

Core algebraic carriers and standardized parameter sets for the formalization of
*OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography* (`arXiv:2512.12904`).

## Main definitions

* `Papers.arxiv_2512_12904.CyclicPolyRing`: the ambient binary cyclic polynomial ring
  `R_N = (ZMod 2)[X] ⧸ Ideal.span {X ^ N - 1}` (`main.tex:103, 209`).
* `Papers.arxiv_2512_12904.polyToVec`, `Papers.arxiv_2512_12904.vecToPoly`: canonical
  `(ZMod 2)`-linear isomorphism between `CyclicPolyRing N` and `Fin N → ZMod 2` via
  `TauCeti.cyclicQuotLinearEquiv`.
* `Papers.arxiv_2512_12904.polyWeight`, `Papers.arxiv_2512_12904.polySupport`: Hamming weight
  `ω(a)` (via Mathlib `hammingNorm`) and nonzero-coefficient support `Supp(a)`.
* `Papers.arxiv_2512_12904.cyclicShiftPow`: iterated cyclic shift by `k` positions on
  `Fin N → ZMod 2` via `TauCeti.cyclicShiftEquiv`.
* `Papers.arxiv_2512_12904.HqcParamSet`, `hqc1Params`, `hqc3Params`, `hqc5Params`: the three
  standardized HQC parameter sets from Table 1 (`\label{HQC_para}`, `main.tex:148-163`).

## Main results

* `Papers.arxiv_2512_12904.polyToVec_X_pow_mul`: multiplication by `X ^ k` in
  `CyclicPolyRing N` corresponds to `cyclicShiftPow k` on `Fin N → ZMod 2`.
* `Papers.arxiv_2512_12904.cyclicShiftPow_apply`: explicit modular coordinate formula for
  iterated cyclic shifts.
* `Papers.arxiv_2512_12904.hqc1Params_valid`, `hqc3Params_valid`, `hqc5Params_valid`:
  structural parameter consistency for Table 1 (code length fit `n₁ * n₂ ≤ N`, RS MDS Singleton
  equality `d₁ = n₁ - k₁ + 1`, shortened RS length `n₁ ≤ 255`, duplicated `RM(1, 7)` parameters).
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2512_12904

/-! ### Binary cyclic polynomial ring `R_N = F_2[X] / (X^N - 1)` -/

section CyclicRing

/-- The ambient HQC polynomial ring `R_N = (ZMod 2)[X] ⧸ (X ^ N - 1)` (`main.tex:103, 209`). -/
abbrev CyclicPolyRing (N : ℕ) : Type :=
  (ZMod 2)[X] ⧸ Ideal.span ({(Polynomial.X : (ZMod 2)[X]) ^ N - 1} : Set (ZMod 2)[X])

/-- The canonical generator `X mod (X ^ N - 1)` in `CyclicPolyRing N`. -/
noncomputable def cyclicX (N : ℕ) : CyclicPolyRing N :=
  Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : (ZMod 2)[X]) ^ N - 1} : Set (ZMod 2)[X]))
    Polynomial.X

/-- Canonical `(ZMod 2)`-linear isomorphism from `Fin N → ZMod 2` to `CyclicPolyRing N`,
delegating directly to `TauCeti.cyclicQuotLinearEquiv`. -/
noncomputable def vecToPoly (N : ℕ) [NeZero N] : (Fin N → ZMod 2) ≃ₗ[ZMod 2] CyclicPolyRing N :=
  TauCeti.cyclicQuotLinearEquiv (ZMod 2) N

/-- Canonical `(ZMod 2)`-linear isomorphism from `CyclicPolyRing N` to `Fin N → ZMod 2`. -/
noncomputable def polyToVec (N : ℕ) [NeZero N] : CyclicPolyRing N ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
  (TauCeti.cyclicQuotLinearEquiv (ZMod 2) N).symm

/-- `vecToPoly` and `polyToVec` are left/right inverses. -/
@[simp]
theorem polyToVec_vecToPoly {N : ℕ} [NeZero N] (v : Fin N → ZMod 2) :
    polyToVec N (vecToPoly N v) = v :=
  (TauCeti.cyclicQuotLinearEquiv (ZMod 2) N).symm_apply_apply v

/-- `vecToPoly` and `polyToVec` are right/left inverses. -/
@[simp]
theorem vecToPoly_polyToVec {N : ℕ} [NeZero N] (a : CyclicPolyRing N) :
    vecToPoly N (polyToVec N a) = a :=
  (TauCeti.cyclicQuotLinearEquiv (ZMod 2) N).apply_symm_apply a

/-- Explicit quotient formula for `vecToPoly`. -/
theorem vecToPoly_apply {N : ℕ} [NeZero N] (v : Fin N → ZMod 2) :
    vecToPoly N v =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : (ZMod 2)[X]) ^ N - 1} : Set (ZMod 2)[X]))
        (TauCeti.codewordToPoly v) :=
  TauCeti.cyclicQuotLinearEquiv_apply v

/-- Explicit remainder formula for `polyToVec` applied to a quotient class. -/
theorem polyToVec_mk {N : ℕ} [NeZero N] (f : (ZMod 2)[X]) :
    polyToVec N
        (Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : (ZMod 2)[X]) ^ N - 1} : Set (ZMod 2)[X]))
          f) =
      TauCeti.polyToCodeword N (f %ₘ ((Polynomial.X : (ZMod 2)[X]) ^ N - 1)) :=
  TauCeti.cyclicQuotLinearEquiv_symm_apply_mk f

private theorem zmod2_neg_eq_self : ∀ x : ZMod 2, -x = x := by decide

private theorem zmod2_ne_zero_iff : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide

/-- Characteristic-2 negation identity in `CyclicPolyRing N`: `-a = a`. -/
theorem neg_eq_self_cyclicPolyRing {N : ℕ} [NeZero N] (a : CyclicPolyRing N) : -a = a := by
  apply (polyToVec N).injective
  ext i
  rw [map_neg, Pi.neg_apply]
  exact zmod2_neg_eq_self _

/-- Characteristic-2 subtraction identity in `CyclicPolyRing N`: `a - b = a + b`. -/
theorem sub_eq_add_cyclicPolyRing {N : ℕ} [NeZero N] (a b : CyclicPolyRing N) :
    a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_cyclicPolyRing]

/-- Hamming weight `ω(a)` of an element `a ∈ CyclicPolyRing N`, via Mathlib `hammingNorm`. -/
noncomputable def polyWeight {N : ℕ} [NeZero N] (a : CyclicPolyRing N) : ℕ :=
  hammingNorm (polyToVec N a)

/-- Nonzero-coefficient support `Supp(a)` of `a ∈ CyclicPolyRing N` (`main.tex:209`). -/
noncomputable def polySupport {N : ℕ} [NeZero N] (a : CyclicPolyRing N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ polyToVec N a i ≠ 0

/-- Membership in `polySupport a` characterizes nonzero coefficients of `a`. -/
theorem mem_polySupport_iff {N : ℕ} [NeZero N] {a : CyclicPolyRing N} {i : Fin N} :
    i ∈ polySupport a ↔ polyToVec N a i ≠ 0 := by
  simp [polySupport]

/-- Over `ZMod 2`, a coefficient is nonzero iff it equals `1`. -/
theorem mem_polySupport_iff_eq_one {N : ℕ} [NeZero N] {a : CyclicPolyRing N} {i : Fin N} :
    i ∈ polySupport a ↔ polyToVec N a i = 1 := by
  rw [mem_polySupport_iff]
  exact zmod2_ne_zero_iff _

/-- The cardinality of `polySupport a` equals the Hamming weight `polyWeight a`. -/
theorem card_polySupport {N : ℕ} [NeZero N] (a : CyclicPolyRing N) :
    #(polySupport a) = polyWeight a := by
  rfl

/-- `polyWeight` of `vecToPoly v` equals `hammingNorm v`. -/
@[simp]
theorem polyWeight_vecToPoly {N : ℕ} [NeZero N] (v : Fin N → ZMod 2) :
    polyWeight (vecToPoly N v) = hammingNorm v := by
  simp [polyWeight]

/-- `polyWeight 0 = 0`. -/
@[simp]
theorem polyWeight_zero {N : ℕ} [NeZero N] : polyWeight (0 : CyclicPolyRing N) = 0 := by
  simp [polyWeight]

/-- `polyWeight (-a) = polyWeight a`. -/
@[simp]
theorem polyWeight_neg {N : ℕ} [NeZero N] (a : CyclicPolyRing N) :
    polyWeight (-a) = polyWeight a := by
  rw [neg_eq_self_cyclicPolyRing]

/-- Triangle inequality for Hamming weight on `CyclicPolyRing N`. -/
theorem polyWeight_add_le {N : ℕ} [NeZero N] (a b : CyclicPolyRing N) :
    polyWeight (a + b) ≤ polyWeight a + polyWeight b := by
  simpa only [polyWeight, map_add] using hammingNorm_add_le (polyToVec N a) (polyToVec N b)

/-- Triangle inequality for subtraction on `CyclicPolyRing N`. -/
theorem polyWeight_sub_le {N : ℕ} [NeZero N] (a b : CyclicPolyRing N) :
    polyWeight (a - b) ≤ polyWeight a + polyWeight b := by
  rw [sub_eq_add_cyclicPolyRing]
  exact polyWeight_add_le a b

/-- `polyWeight` of a finite sum is bounded by the sum of weights. -/
theorem polyWeight_sum_le {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (f : ι → CyclicPolyRing N) :
    polyWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyWeight_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Iterated cyclic shift by `k` positions on `Fin N → R`, via `TauCeti.cyclicShiftEquiv`. -/
def cyclicShiftPow {R : Type*} [Semiring R] (N k : ℕ) : (Fin N → R) ≃ₗ[R] (Fin N → R) :=
  (TauCeti.cyclicShiftEquiv R N) ^ k

/-- Shifting by `0` is the identity. -/
@[simp]
theorem cyclicShiftPow_zero {R : Type*} [Semiring R] (N : ℕ) (v : Fin N → R) :
    cyclicShiftPow N 0 v = v := by
  simp [cyclicShiftPow]

/-- Shifting by `k + 1` applies `TauCeti.cyclicShift` after shifting by `k`. -/
theorem cyclicShiftPow_succ {R : Type*} [Semiring R] (N k : ℕ) (v : Fin N → R) :
    cyclicShiftPow N (k + 1) v = TauCeti.cyclicShift R N (cyclicShiftPow N k v) := by
  change ((TauCeti.cyclicShiftEquiv R N) ^ (k + 1)) v = _
  rw [pow_succ']
  rfl

/-- Composition law for iterated cyclic shifts. -/
theorem cyclicShiftPow_add {R : Type*} [Semiring R] (N k₁ k₂ : ℕ) (v : Fin N → R) :
    cyclicShiftPow N (k₁ + k₂) v = cyclicShiftPow N k₁ (cyclicShiftPow N k₂ v) := by
  change ((TauCeti.cyclicShiftEquiv R N) ^ (k₁ + k₂)) v = _
  rw [pow_add]
  rfl

/-- Iterating `TauCeti.cyclicShiftPerm N` backwards `k` times shifts coordinate `j` by
`-k mod N`. -/
theorem cyclicShiftPerm_symm_pow_val {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N) :
    (((TauCeti.cyclicShiftPerm N).symm ^ k) j : ℕ) = (j.val + (N - k % N)) % N := by
  have hN : 0 < N := NeZero.pos N
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_symm_apply_val, ih]
    have h1 :
        ((j.val + (N - k % N)) % N + (N - 1)) % N = (j.val + (N - k % N) + (N - 1)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have hk : k % N < N := Nat.mod_lt k hN
    have hdm : N * (k / N) + k % N = k := Nat.div_add_mod k N
    by_cases hwrap : k % N + 1 = N
    · have hmod : (k + 1) % N = 0 := by
        have hk1 : k + 1 = N * (k / N + 1) := by
          rw [Nat.mul_add, mul_one]
          omega
        rw [hk1, Nat.mul_mod_right]
      rw [hmod, Nat.sub_zero]
      have heq : j.val + (N - k % N) + (N - 1) = j.val + N := by omega
      rw [heq]
    · have hmod : (k + 1) % N = k % N + 1 := by
        have hk1 : k + 1 = N * (k / N) + (k % N + 1) := by omega
        rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have heq : j.val + (N - k % N) + (N - 1) = j.val + (N - (k % N + 1)) + N := by omega
      rw [heq, Nat.add_mod_right]

/-- Coordinate formula for `cyclicShiftPow N k v j`: it reads `v` at `(j + (N - k % N)) % N`. -/
theorem cyclicShiftPow_apply {R : Type*} [Semiring R] {N : ℕ} [NeZero N] (k : ℕ)
    (v : Fin N → R) (j : Fin N) :
    cyclicShiftPow N k v j =
      v ⟨(j.val + (N - k % N)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  have hperm : ∀ m (w : Fin N → R) (i : Fin N),
      cyclicShiftPow N m w i = w (((TauCeti.cyclicShiftPerm N).symm ^ m) i) := by
    intro m
    induction m with
    | zero =>
      intro w i
      simp
    | succ m ih =>
      intro w i
      rw [cyclicShiftPow_succ, TauCeti.cyclicShift_apply, ih, pow_succ, Equiv.Perm.mul_apply]
  rw [hperm k v j]
  congr 1
  exact Fin.ext (cyclicShiftPerm_symm_pow_val k j)

/-- `cyclicShiftPow N k` preserves `hammingNorm` for any shift `k`. -/
theorem hammingNorm_cyclicShiftPow {R : Type*} [Semiring R] [DecidableEq R] {N : ℕ}
    (k : ℕ) (v : Fin N → R) :
    hammingNorm (cyclicShiftPow N k v) = hammingNorm v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cyclicShiftPow_succ, ← ih]
    let e := (TauCeti.cyclicShiftPerm N).symm
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [TauCeti.cyclicShift_apply] at hi
    · intro a _ b _ hab
      exact e.injective hab
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [TauCeti.cyclicShift_apply]
      simpa [e] using hj

/-- `vecToPoly` intertwines `cyclicShiftPow N k` with multiplication by `(cyclicX N) ^ k`. -/
theorem vecToPoly_cyclicShiftPow {N : ℕ} [NeZero N] (k : ℕ) (v : Fin N → ZMod 2) :
    vecToPoly N (cyclicShiftPow N k v) = (cyclicX N) ^ k * vecToPoly N v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cyclicShiftPow_succ]
    change TauCeti.cyclicQuotLinearEquiv (ZMod 2) N _ = _
    rw [TauCeti.cyclicQuotLinearEquiv_cyclicShift]
    change cyclicX N * vecToPoly N (cyclicShiftPow N k v) = _
    rw [ih, pow_succ', mul_assoc]

/-- Multiplication by `(cyclicX N) ^ k` in `CyclicPolyRing N` is `cyclicShiftPow N k` on vectors. -/
theorem polyToVec_X_pow_mul {N : ℕ} [NeZero N] (k : ℕ) (a : CyclicPolyRing N) :
    polyToVec N ((cyclicX N) ^ k * a) = cyclicShiftPow N k (polyToVec N a) := by
  apply (vecToPoly N).injective
  rw [vecToPoly_polyToVec, vecToPoly_cyclicShiftPow, vecToPoly_polyToVec]

/-- Multiplication by `(cyclicX N) ^ k` preserves Hamming weight `polyWeight`. -/
theorem polyWeight_X_pow_mul {N : ℕ} [NeZero N] (k : ℕ) (a : CyclicPolyRing N) :
    polyWeight ((cyclicX N) ^ k * a) = polyWeight a := by
  rw [polyWeight, polyToVec_X_pow_mul, hammingNorm_cyclicShiftPow, polyWeight]

/-- The polynomial corresponding to a basis vector `Pi.single i 1` is `(cyclicX N) ^ i.val`. -/
theorem vecToPoly_single_one {N : ℕ} [NeZero N] (i : Fin N) :
    vecToPoly N (Pi.single i (1 : ZMod 2)) = (cyclicX N) ^ i.val := by
  rw [vecToPoly_apply, cyclicX, ← map_pow]
  congr 1
  ext d
  by_cases hd : d < N
  · have hfin : (⟨d, hd⟩ : Fin N).val = d := rfl
    rw [← hfin, TauCeti.coeff_codewordToPoly, Polynomial.coeff_X_pow]
    by_cases hdi : d = i.val
    · have heq : (⟨d, hd⟩ : Fin N) = i := Fin.ext hdi
      rw [heq, Pi.single_eq_same]
      simp
    · have hne : (⟨d, hd⟩ : Fin N) ≠ i := fun h ↦ hdi (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hne]
      simp [hdi]
  · rw [TauCeti.coeff_codewordToPoly_of_ge _ (Nat.le_of_not_lt hd), Polynomial.coeff_X_pow]
    have hne : d ≠ i.val := fun h ↦ hd (h ▸ i.isLt)
    simp [hne]

/-- Expanding any `a ∈ CyclicPolyRing N` as a sum of powers of `cyclicX N` over `polySupport a`. -/
theorem eq_sum_polySupport_X_pow {N : ℕ} [NeZero N] (a : CyclicPolyRing N) :
    a = ∑ i ∈ polySupport a, (cyclicX N) ^ i.val := by
  have hv : polyToVec N a = ∑ i ∈ polySupport a, Pi.single i (1 : ZMod 2) := by
    ext j
    rw [Finset.sum_apply]
    by_cases hj : j ∈ polySupport a
    · rw [Finset.sum_eq_single j]
      · simp [(mem_polySupport_iff_eq_one.mp hj)]
      · intro b _ hbj
        exact Pi.single_eq_of_ne (Ne.symm hbj) _
      · intro hnot
        exact absurd hj hnot
    · rw [Finset.sum_eq_zero]
      · exact by_contra fun hne ↦ hj (mem_polySupport_iff.mpr hne)
      · intro b hb
        exact Pi.single_eq_of_ne (fun h ↦ hj (by rwa [h])) _
  calc a = vecToPoly N (polyToVec N a) := (vecToPoly_polyToVec a).symm
    _ = vecToPoly N (∑ i ∈ polySupport a, Pi.single i (1 : ZMod 2)) := by rw [hv]
    _ = ∑ i ∈ polySupport a, vecToPoly N (Pi.single i (1 : ZMod 2)) := map_sum _ _ _
    _ = ∑ i ∈ polySupport a, (cyclicX N) ^ i.val := by
      refine Finset.sum_congr rfl fun i _ ↦ vecToPoly_single_one i

end CyclicRing

/-! ### Standardized HQC Parameter Sets (Table 1, `main.tex:148-163`) -/

section Parameters

/-- HQC parameter set matching Table 1 (`\label{HQC_para}`, `main.tex:148-163`):
ring degree `N`, secret weight `ω`, randomness/error weights `ω_r` and `ω_e`,
outer shortened Reed–Solomon parameters `[rsN, rsK, rsD]`, and inner duplicated
first-order Reed–Muller parameters `[rmN, rmK, rmD]` with duplication multiplicity `rmMult`. -/
@[ext]
structure HqcParamSet where
  /-- Degree `N` of the cyclic polynomial ring `F_2[X] / (X^N - 1)`. -/
  N : ℕ
  /-- Hamming weight `ω` of secret vectors `x, y`. -/
  ω : ℕ
  /-- Hamming weight `ω_r` of encryption randomness `r₁, r₂`. -/
  ω_r : ℕ
  /-- Hamming weight `ω_e` of encryption error vector `e`. -/
  ω_e : ℕ
  /-- Outer shortened Reed–Solomon block length `n₁`. -/
  rsN : ℕ
  /-- Outer shortened Reed–Solomon dimension `k₁`. -/
  rsK : ℕ
  /-- Outer shortened Reed–Solomon minimum distance `d₁`. -/
  rsD : ℕ
  /-- Inner duplicated Reed–Muller block length `n₂`. -/
  rmN : ℕ
  /-- Inner duplicated Reed–Muller dimension `k₂`. -/
  rmK : ℕ
  /-- Inner duplicated Reed–Muller minimum distance `d₂`. -/
  rmD : ℕ
  /-- Inner Reed–Muller duplication multiplicity (`3` for HQC-1, `5` for HQC-3/HQC-5). -/
  rmMult : ℕ

/-- Structural validity of an `HqcParamSet`: positive ring degree, concatenated code length fits
within `N`, outer shortened RS over `GF(2^8)` satisfies MDS equality and `n₁ ≤ 255`, inner
duplicated `RM(1, 7)` satisfies `[128 * m, 8, 64 * m]`, and `ω_e = ω_r`. -/
def HqcParamSet.IsValid (p : HqcParamSet) : Prop :=
  0 < p.N ∧
  p.ω_e = p.ω_r ∧
  1 ≤ p.rsK ∧ p.rsK ≤ p.rsN ∧ p.rsN ≤ 255 ∧
  p.rsD = p.rsN - p.rsK + 1 ∧
  0 < p.rmMult ∧
  p.rmN = p.rmMult * 128 ∧ p.rmK = 8 ∧ p.rmD = p.rmMult * 64 ∧
  p.rsN * p.rmN ≤ p.N

/-- HQC-1 parameter set from Table 1 (`main.tex:156`):
`N = 17669`, `ω = 66`, `ω_e = ω_r = 75`, RS `[46, 16, 31]`, RM `[384, 8, 192]`. -/
def hqc1Params : HqcParamSet where
  N := 17669
  ω := 66
  ω_r := 75
  ω_e := 75
  rsN := 46
  rsK := 16
  rsD := 31
  rmN := 384
  rmK := 8
  rmD := 192
  rmMult := 3

/-- HQC-3 parameter set from Table 1 (`main.tex:157`):
`N = 35851`, `ω = 100`, `ω_e = ω_r = 114`, RS `[56, 24, 33]`, RM `[640, 8, 320]`. -/
def hqc3Params : HqcParamSet where
  N := 35851
  ω := 100
  ω_r := 114
  ω_e := 114
  rsN := 56
  rsK := 24
  rsD := 33
  rmN := 640
  rmK := 8
  rmD := 320
  rmMult := 5

/-- HQC-5 parameter set from Table 1 (`main.tex:158`):
`N = 57637`, `ω = 131`, `ω_e = ω_r = 149`, RS `[90, 32, 59]`, RM `[640, 8, 320]`. -/
def hqc5Params : HqcParamSet where
  N := 57637
  ω := 131
  ω_r := 149
  ω_e := 149
  rsN := 90
  rsK := 32
  rsD := 59
  rmN := 640
  rmK := 8
  rmD := 320
  rmMult := 5

/-- Table 1 structural verification for HQC-1 (`main.tex:156`). -/
theorem hqc1Params_valid : hqc1Params.IsValid := by
  unfold HqcParamSet.IsValid hqc1Params
  decide

/-- Table 1 structural verification for HQC-3 (`main.tex:157`). -/
theorem hqc3Params_valid : hqc3Params.IsValid := by
  unfold HqcParamSet.IsValid hqc3Params
  decide

/-- Table 1 structural verification for HQC-5 (`main.tex:158`). -/
theorem hqc5Params_valid : hqc5Params.IsValid := by
  unfold HqcParamSet.IsValid hqc5Params
  decide

/-- Outer Reed–Solomon block length of HQC-1 (`46`). -/
@[simp] theorem hqc1Params_rsN : hqc1Params.rsN = 46 := by rfl

/-- Outer Reed–Solomon dimension of HQC-1 (`16`). -/
@[simp] theorem hqc1Params_rsK : hqc1Params.rsK = 16 := by rfl

/-- Outer Reed–Solomon block length of HQC-3 (`56`). -/
@[simp] theorem hqc3Params_rsN : hqc3Params.rsN = 56 := by rfl

/-- Outer Reed–Solomon dimension of HQC-3 (`24`). -/
@[simp] theorem hqc3Params_rsK : hqc3Params.rsK = 24 := by rfl

/-- Outer Reed–Solomon block length of HQC-5 (`90`). -/
@[simp] theorem hqc5Params_rsN : hqc5Params.rsN = 90 := by rfl

/-- Outer Reed–Solomon dimension of HQC-5 (`32`). -/
@[simp] theorem hqc5Params_rsK : hqc5Params.rsK = 32 := by rfl

/-- HQC public key `pk = (h, s)` (`alg:hqc_keygen`, `main.tex:142`). -/
@[ext]
structure HqcPublicKey (N : ℕ) where
  /-- Public random dense polynomial `h ∈ R_N`. -/
  h : CyclicPolyRing N
  /-- Public key syndrome `s = x + h · y ∈ R_N`. -/
  s : CyclicPolyRing N

/-- HQC secret key `sk = (x, y, σ)` (`alg:hqc_keygen`, `main.tex:141`). -/
@[ext]
structure HqcSecretKey (N : ℕ) (σType : Type*) where
  /-- Fixed-weight secret polynomial `x ∈ R_N` with `ω(x) = ω`. -/
  x : CyclicPolyRing N
  /-- Fixed-weight secret polynomial `y ∈ R_N` with `ω(y) = ω`. -/
  y : CyclicPolyRing N
  /-- Implicit-rejection KEM secret `σ` (`main.tex:130, 141`). -/
  σ : σType

/-- HQC ciphertext `c = (u, v)` (`alg:hqc_encrypt`, `main.tex:115`). -/
@[ext]
structure HqcCiphertext (N : ℕ) where
  /-- First ciphertext polynomial `u = r₁ + h · r₂ ∈ R_N`. -/
  u : CyclicPolyRing N
  /-- Second ciphertext polynomial `v = mG + s · r₂ + e ∈ R_N`. -/
  v : CyclicPolyRing N

end Parameters

end Papers.arxiv_2512_12904
