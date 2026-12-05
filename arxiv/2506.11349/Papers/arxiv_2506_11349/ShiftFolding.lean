module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode

/-!
# Right Circular Shifts, Block Folding, and Periodic Repetition on Tuples

Algebraic theory of right circular shift powers `(TauCeti.cyclicShiftEquiv R k ^ j) V`, vector
concatenation (`Papers.arxiv_2506_11349.vecConcat` and
`Papers.arxiv_2506_11349.vecSelfConcat`), block folding (`Papers.arxiv_2506_11349.vecFold`),
and periodic block repetition (`Papers.arxiv_2506_11349.vecRepeat`) on finite tuples `Fin k → R`:

1. Explicit modular coordinate formulas, periodicity, modular-exponent reduction, ring-homomorphism
   and `Nat.cast` compatibility, coordinate-sum invariance, and concrete witnesses for iterated
   right circular shifts `(TauCeti.cyclicShiftEquiv R k ^ j) V`.
2. Vector concatenation `Papers.arxiv_2506_11349.vecConcat` and modular self-concatenation
`Papers.arxiv_2506_11349.vecSelfConcat`,
   block folding `Papers.arxiv_2506_11349.vecFold`, and periodic repetition
   `Papers.arxiv_2506_11349.vecRepeat`, together with
   coordinate evaluations, linearity, sum identities, `Nat.cast` compatibility, shift equivariance,
   and self-concatenation bridges.
3. Orbit-sum folding
(`Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold`) and transitive
   block repetition (`Papers.arxiv_2506_11349.vecRepeat_trans`), with explicit `ℤ` and `ℕ`
   specializations and
   concrete verification on `(q, k, l) = (13, 6, 2)`.
4. General shift-folding identities for divisor coset sums in the general, even-divisor doubled,
   and odd-divisor shifted-sum regimes, plus concrete verifications for `(q, N, j) = (16, 5, 2)`,
   `(q, N, j) = (9, 4, 1)`, and `(q, N, e, j) = (11, 5, 2, 3)`.

## Main declarations

* `Papers.arxiv_2506_11349.cyclicShiftEquiv_pow_apply_eq`,
  `Papers.arxiv_2506_11349.cyclicShiftEquiv_pow_apply_add_mod`,
  `Papers.arxiv_2506_11349.cyclicShiftEquiv_pow_apply_fin_add_mod`,
  `Papers.arxiv_2506_11349.cyclicShiftEquiv_pow_mod`,
  `Papers.arxiv_2506_11349.cyclicShiftEquiv_pow_comp_natCast`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_apply`.
* `Papers.arxiv_2506_11349.vecConcat`, `Papers.arxiv_2506_11349.vecSelfConcat`,
  `Papers.arxiv_2506_11349.vecSelfConcat_eq_vecConcat_cast`,
  `Papers.arxiv_2506_11349.vecConcat_self_eq_vecSelfConcat_cast`.
* `Papers.arxiv_2506_11349.vecFold`, `Papers.arxiv_2506_11349.vecFold_apply`,
  `Papers.arxiv_2506_11349.vecFold_apply_of_dvd`,
  `Papers.arxiv_2506_11349.vecFold_self`, `Papers.arxiv_2506_11349.sum_vecFold`,
  `Papers.arxiv_2506_11349.vecFold_cyclicShiftEquiv_pow`.
* `Papers.arxiv_2506_11349.vecRepeat`, `Papers.arxiv_2506_11349.vecRepeat_apply`,
  `Papers.arxiv_2506_11349.vecRepeat_self`, `Papers.arxiv_2506_11349.sum_vecRepeat`,
  `Papers.arxiv_2506_11349.cyclicShiftEquiv_pow_vecRepeat`,
  `Papers.arxiv_2506_11349.vecRepeat_eq_vecSelfConcat`,
  `Papers.arxiv_2506_11349.vecRepeat_add_self_eq_vecConcat`.
* `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_int_pow_mul_eq_vecRepeat_vecFold`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_nat_pow_mul_eq_vecRepeat_vecFold`,
  `Papers.arxiv_2506_11349.vecRepeat_trans`.
* `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_div_two_vecRepeat_eq`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_div_two_vecSelfConcat_eq`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_odd_vecRepeat_add_eq`,
  `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_odd_vecSelfConcat_add_eq`.
* `Papers.arxiv_2506_11349.cyclicShift_inline_examples`,
  `Papers.arxiv_2506_11349.vecFold_vecRepeat_example_q13`,
  `Papers.arxiv_2506_11349.shift_fold_example_q16`,
  `Papers.arxiv_2506_11349.shift_fold_example_q9`,
  `Papers.arxiv_2506_11349.shift_fold_example_q11`.

## Source correspondence

* `GVegaIEEE25.tex`:
  - Section II (`\label{secdos}`, lines 90–95): right circular shift powers `σ^j(V)` modeled via
    `(TauCeti.cyclicShiftEquiv R k ^ j) V` and
    `Papers.arxiv_2506_11349.cyclicShift_inline_examples`.
  - Section V-B (lines 494–505): vector concatenation, `Papers.arxiv_2506_11349.vecFold`, and
    `Papers.arxiv_2506_11349.vecRepeat`.
  - `\label{remrel}` (lines 508–521):
    `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold`,
    `Papers.arxiv_2506_11349.vecRepeat_trans`, and
    `Papers.arxiv_2506_11349.vecFold_vecRepeat_example_q13`.
  - `\label{prorel}`, `\label{rm3eq3}` (lines 525–570):
    `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold`,
    `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_div_two_vecRepeat_eq`,
    `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_div_two_vecSelfConcat_eq`,
    `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_odd_vecRepeat_add_eq`, and
    `Papers.arxiv_2506_11349.sum_cyclicShiftEquiv_pow_odd_vecSelfConcat_add_eq`.
  - `\label{ejtres}` (lines 572–628): `Papers.arxiv_2506_11349.shift_fold_example_q16`,
    `Papers.arxiv_2506_11349.shift_fold_example_q9`, and
    `Papers.arxiv_2506_11349.shift_fold_example_q11`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2506_11349

open TauCeti

/-! ### Iterated right circular shifts on `Fin k → R` -/

section CyclicShiftPowerHelpers

private lemma cyclicShiftPerm_pow_val {k : ℕ} (hk : 0 < k) (j : ℕ) (i : Fin k) :
    (((cyclicShiftPerm k ^ j) i) : ℕ) = ((i : ℕ) + j) % k := by
  have : NeZero k := ⟨hk.ne'⟩
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_pow_symm_eq {k : ℕ} (hk : 0 < k) (j : ℕ) (i : Fin k) :
    (cyclicShiftPerm k ^ j).symm i = ⟨((i : ℕ) + k - j % k) % k, Nat.mod_lt _ hk⟩ := by
  apply (cyclicShiftPerm k ^ j).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [cyclicShiftPerm_pow_val hk]
  dsimp only
  have hle : j % k ≤ (i : ℕ) + k := Nat.le_of_lt (lt_of_lt_of_le (Nat.mod_lt j hk) (by omega))
  rw [Fin.val_mk, Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel hle, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.2]

private lemma cyclicShiftEquiv_pow_apply_perm {R : Type*} [Semiring R] (k j : ℕ) (V : Fin k → R)
    (i : Fin k) :
    ((cyclicShiftEquiv R k ^ j) V) i = V ((cyclicShiftPerm k ^ j).symm i) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]
    rfl

end CyclicShiftPowerHelpers

section CyclicShiftPowerSemiring

variable {R : Type*} [Semiring R]

/-- Coordinate formula for the `j`-th right circular shift `(cyclicShiftEquiv R k ^ j) V` when
`0 < k`: coordinate `i` reads `V` at `((i + k - j % k) % k)`. -/
theorem cyclicShiftEquiv_pow_apply_eq {k : ℕ} (hk : 0 < k) (j : ℕ) (V : Fin k → R) (i : Fin k) :
    ((cyclicShiftEquiv R k ^ j) V) i = V ⟨((i : ℕ) + k - j % k) % k, Nat.mod_lt _ hk⟩ := by
  rw [cyclicShiftEquiv_pow_apply_perm, cyclicShiftPerm_pow_symm_eq hk]

/-- Evaluating `(cyclicShiftEquiv R k ^ j) V` at modular index `(i + j) % k` recovers `V (i % k)`
for any `i j : ℕ` when `0 < k`. -/
theorem cyclicShiftEquiv_pow_apply_add_mod {k : ℕ} (hk : 0 < k) (j : ℕ) (V : Fin k → R) (i : ℕ) :
    ((cyclicShiftEquiv R k ^ j) V) ⟨(i + j) % k, Nat.mod_lt _ hk⟩ =
      V ⟨i % k, Nat.mod_lt _ hk⟩ := by
  rw [cyclicShiftEquiv_pow_apply_perm]
  congr 1
  apply (cyclicShiftPerm k ^ j).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [cyclicShiftPerm_pow_val hk]
  dsimp only
  rw [Nat.mod_add_mod]

/-- Evaluating `(cyclicShiftEquiv R k ^ j) V` at modular index `(i + j) % k` recovers `V i` for
every `i : Fin k` when `0 < k`. -/
@[simp]
theorem cyclicShiftEquiv_pow_apply_fin_add_mod {k : ℕ} (hk : 0 < k) (j : ℕ) (V : Fin k → R)
    (i : Fin k) :
    ((cyclicShiftEquiv R k ^ j) V) ⟨((i : ℕ) + j) % k, Nat.mod_lt _ hk⟩ = V i := by
  simpa [Nat.mod_eq_of_lt i.2] using cyclicShiftEquiv_pow_apply_add_mod hk j V i

/-- Right circular shift powers commute entrywise with any semiring homomorphism `f : R →+* S`. -/
theorem cyclicShiftEquiv_pow_comp_ringHom {S : Type*} [Semiring S] (f : R →+* S) (k j : ℕ)
    (V : Fin k → R) :
    f ∘ ((cyclicShiftEquiv R k ^ j) V) = (cyclicShiftEquiv S k ^ j) (f ∘ V) := by
  ext i
  simp only [Function.comp_apply, cyclicShiftEquiv_pow_apply_perm]

/-- Right circular shift preserves the sum of coordinates of a tuple. -/
theorem sum_cyclicShiftEquiv_apply {k : ℕ} (V : Fin k → R) :
    ∑ i : Fin k, cyclicShiftEquiv R k V i = ∑ i : Fin k, V i := by
  simp only [cyclicShiftEquiv_apply]
  exact Equiv.sum_comp (cyclicShiftPerm k).symm V

/-- Any power of the right circular shift preserves the sum of coordinates of a tuple. -/
@[simp]
theorem sum_cyclicShiftEquiv_pow_apply {k : ℕ} (j : ℕ) (V : Fin k → R) :
    ∑ i : Fin k, ((cyclicShiftEquiv R k ^ j) V) i = ∑ i : Fin k, V i := by
  simp only [cyclicShiftEquiv_pow_apply_perm]
  exact Equiv.sum_comp (cyclicShiftPerm k ^ j).symm V

end CyclicShiftPowerSemiring

section CyclicShiftPowerExplicit

/-- Multiples of the tuple length `k` act trivially under `cyclicShiftEquiv R k`. -/
@[simp]
theorem cyclicShiftEquiv_pow_mul_self (R : Type*) [Semiring R] (k m : ℕ) :
    cyclicShiftEquiv R k ^ (k * m) = 1 := by
  rw [pow_mul, cyclicShiftEquiv_pow_self, one_pow]

/-- Reducing the shift exponent modulo `k` leaves `cyclicShiftEquiv R k ^ j` unchanged. -/
theorem cyclicShiftEquiv_pow_mod (R : Type*) [Semiring R] (k j : ℕ) :
    cyclicShiftEquiv R k ^ (j % k) = cyclicShiftEquiv R k ^ j := by
  conv_rhs => rw [← Nat.div_add_mod j k]
  rw [pow_add, cyclicShiftEquiv_pow_mul_self, one_mul]

/-- Right circular shift powers commute with `Nat.cast` from `Fin k → ℕ` into `Fin k → R`. -/
theorem cyclicShiftEquiv_pow_comp_natCast (R : Type*) [Semiring R] (k j : ℕ) (V : Fin k → ℕ) :
    (fun i ↦ (((cyclicShiftEquiv ℕ k ^ j) V i : ℕ) : R)) =
      (cyclicShiftEquiv R k ^ j) (fun i ↦ (V i : R)) :=
  cyclicShiftEquiv_pow_comp_ringHom (Nat.castRingHom R) k j V

/-- Explicit `ℕ → ℤ` cast compatibility for iterated right circular shifts. -/
theorem cyclicShiftEquiv_int_pow_comp_natCast (k j : ℕ) (V : Fin k → ℕ) :
    (fun i ↦ (((cyclicShiftEquiv ℕ k ^ j) V i : ℕ) : ℤ)) =
      (cyclicShiftEquiv ℤ k ^ j) (fun i ↦ (V i : ℤ)) :=
  cyclicShiftEquiv_pow_comp_natCast ℤ k j V

private lemma shift_pow_eq_of_decide {k : ℕ} (hk : 0 < k) (j : ℕ) (V target : Fin k → ℤ)
    (h : (fun i : Fin k ↦ V ⟨((i : ℕ) + k - j % k) % k, Nat.mod_lt _ hk⟩) = target) :
    (cyclicShiftEquiv ℤ k ^ j) V = target := by
  rw [← h]
  ext i
  exact cyclicShiftEquiv_pow_apply_eq hk j V i

/-- Concrete verification of right circular shift powers on `![3, 2, 2]` and `![2, 3, 0, 2, 4]`. -/
theorem cyclicShift_inline_examples :
    cyclicShiftEquiv ℤ 3 ![3, 2, 2] = ![2, 3, 2] ∧
      (cyclicShiftEquiv ℤ 3 ^ 0) ![3, 2, 2] = ![3, 2, 2] ∧
      (cyclicShiftEquiv ℤ 5 ^ 3) ![2, 3, 0, 2, 4] = ![0, 2, 4, 2, 3] := by
  refine ⟨?_, rfl, shift_pow_eq_of_decide (by decide) 3 ![2, 3, 0, 2, 4] ![0, 2, 4, 2, 3]
    (by decide)⟩
  rw [← pow_one (cyclicShiftEquiv ℤ 3)]
  exact shift_pow_eq_of_decide (by decide) 1 ![3, 2, 2] ![2, 3, 2] (by decide)

end CyclicShiftPowerExplicit

/-! ### Vector concatenation and modular self-concatenation -/

section VecConcat

/-- Concatenation `u | v` of two finite tuples `u : Fin m → α` and `v : Fin n → α` into
`Fin (m + n) → α`. -/
def vecConcat {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) : Fin (m + n) → α :=
  Fin.append u v

/-- Defining equation for `vecConcat`. -/
theorem vecConcat_def {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    vecConcat u v = Fin.append u v := (rfl)

/-- Evaluating `vecConcat u v` on the left block `Fin.castAdd n i` returns `u i`. -/
@[simp, grind =]
theorem vecConcat_left {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin m) :
    vecConcat u v (Fin.castAdd n i) = u i :=
  Fin.append_left u v i

/-- Evaluating `vecConcat u v` on the right block `Fin.natAdd m i` returns `v i`. -/
@[simp, grind =]
theorem vecConcat_right {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin n) :
    vecConcat u v (Fin.natAdd m i) = v i :=
  Fin.append_right u v i

/-- Coordinate evaluation of `vecConcat u v` on indices `i < m`. -/
theorem vecConcat_apply_of_lt {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    {i : Fin (m + n)} (hi : (i : ℕ) < m) :
    vecConcat u v i = u ⟨i, hi⟩ := by
  conv_lhs => rw [show i = Fin.castAdd n ⟨i, hi⟩ from Fin.ext rfl]
  exact vecConcat_left u v ⟨i, hi⟩

/-- Coordinate evaluation of `vecConcat u v` on indices `m ≤ i`. -/
theorem vecConcat_apply_of_le {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    {i : Fin (m + n)} (hi : m ≤ (i : ℕ)) :
    vecConcat u v i = v ⟨(i : ℕ) - m, by omega⟩ := by
  conv_lhs => rw [show i = Fin.natAdd m ⟨(i : ℕ) - m, by omega⟩ from Fin.ext (by simp; omega)]
  exact vecConcat_right u v ⟨(i : ℕ) - m, by omega⟩

/-- Self-concatenation `u | u` into `Fin k → α` when `k = 2 * m`, avoiding dependent `Fin.cast`
coercions when `k = q - 1` and `m = (q - 1) / 2`. -/
def vecSelfConcat {α : Type*} {k m : ℕ} (hk : k = 2 * m) (u : Fin m → α) : Fin k → α :=
  fun i ↦ u ⟨(i : ℕ) % m, Nat.mod_lt _ (by have hlt := i.2; omega)⟩

/-- Defining equation for `vecSelfConcat`. -/
theorem vecSelfConcat_def {α : Type*} {k m : ℕ} (hk : k = 2 * m) (u : Fin m → α) :
    vecSelfConcat hk u =
      fun i : Fin k ↦ u ⟨(i : ℕ) % m, Nat.mod_lt _ (by have hlt := i.2; omega)⟩ := (rfl)

/-- Coordinate evaluation of `vecSelfConcat`. -/
@[simp, grind =]
theorem vecSelfConcat_apply {α : Type*} {k m : ℕ} (hk : k = 2 * m) (u : Fin m → α) (i : Fin k) :
    vecSelfConcat hk u i =
      u ⟨(i : ℕ) % m, Nat.mod_lt _ (by have hlt := i.2; omega)⟩ := (rfl)

/-- On the first half `(i : ℕ) < m`, `vecSelfConcat hk u i` evaluates to `u ⟨i, hi⟩`. -/
theorem vecSelfConcat_apply_of_lt {α : Type*} {k m : ℕ} (hk : k = 2 * m) (u : Fin m → α)
    {i : Fin k} (hi : (i : ℕ) < m) :
    vecSelfConcat hk u i = u ⟨i, hi⟩ := by
  simp [Nat.mod_eq_of_lt hi]

/-- On the second half `m ≤ (i : ℕ)`, `vecSelfConcat hk u i` evaluates to `u ⟨i - m, _⟩`. -/
theorem vecSelfConcat_apply_of_le {α : Type*} {k m : ℕ} (hk : k = 2 * m) (u : Fin m → α)
    {i : Fin k} (hi : m ≤ (i : ℕ)) :
    vecSelfConcat hk u i = u ⟨(i : ℕ) - m, by omega⟩ := by
  rw [vecSelfConcat_apply]
  congr 1
  apply Fin.ext
  dsimp only
  have hsub : (i : ℕ) = ((i : ℕ) - m) + m := by omega
  conv_lhs => rw [hsub]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `vecSelfConcat hk u` agrees entrywise with `Fin.append u u` (`vecConcat u u`) across
`Fin.cast`. -/
theorem vecSelfConcat_eq_vecConcat_cast {α : Type*} {k m : ℕ} (hk : k = 2 * m) (u : Fin m → α)
    (i : Fin k) :
    vecSelfConcat hk u i = vecConcat u u (Fin.cast (by omega) i) := by
  by_cases hi : (i : ℕ) < m
  · rw [vecSelfConcat_apply_of_lt hk u hi, vecConcat_apply_of_lt u u (by simpa using hi)]
    rfl
  · have hle : m ≤ (i : ℕ) := Nat.le_of_not_lt hi
    rw [vecSelfConcat_apply_of_le hk u hle, vecConcat_apply_of_le u u (by simpa using hle)]
    rfl

/-- `vecConcat u u` agrees entrywise with `vecSelfConcat` when `k = m + m`. -/
theorem vecConcat_self_eq_vecSelfConcat_cast {α : Type*} {k m : ℕ} (hk : k = m + m)
    (u : Fin m → α) (i : Fin (m + m)) :
    vecConcat u u i = vecSelfConcat (by omega : k = 2 * m) u (Fin.cast hk.symm i) := by
  rw [vecSelfConcat_eq_vecConcat_cast]
  simp

end VecConcat

/-! ### Block folding `vecFold` and periodic block repetition `vecRepeat` -/

private lemma mul_add_lt_of_lt_div {k l m : ℕ} (hm : m < k / l) (r : Fin l) :
    m * l + (r : ℕ) < k :=
  calc
    m * l + (r : ℕ) < m * l + l := Nat.add_lt_add_left r.2 _
    _ = (m + 1) * l := (Nat.succ_mul m l).symm
    _ ≤ (k / l) * l := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hm)
    _ ≤ k := Nat.div_mul_le_self k l

private def blockProdEquiv {k l : ℕ} (hdvd : l ∣ k) : Fin (k / l) × Fin l ≃ Fin k where
  toFun p := ⟨(p.1 : ℕ) * l + (p.2 : ℕ), mul_add_lt_of_lt_div p.1.2 p.2⟩
  invFun i :=
    have hl : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by
      rw [hl0, zero_dvd_iff] at hdvd
      exact Nat.not_lt_zero i (hdvd ▸ i.2)
    (⟨(i : ℕ) / l, by
        obtain ⟨q, hkq⟩ := hdvd
        have hdiv : k / l = q := by rw [hkq, Nat.mul_div_cancel_left _ hl]
        rw [hdiv]
        exact Nat.div_lt_of_lt_mul (hkq ▸ i.2)⟩,
      ⟨(i : ℕ) % l, Nat.mod_lt _ hl⟩)
  left_inv p := by
    have hl : 0 < l := Nat.zero_lt_of_lt p.2.2
    ext <;> dsimp only
    · rw [Nat.mul_comm (p.1 : ℕ) l, Nat.mul_add_div hl, Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_comm (p.1 : ℕ) l, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv i := Fin.ext (by dsimp only; exact Nat.div_add_mod' (i : ℕ) l)

private lemma blockProdEquiv_apply_val {k l : ℕ} (hdvd : l ∣ k) (p : Fin (k / l) × Fin l) :
    (blockProdEquiv hdvd p : ℕ) = (p.1 : ℕ) * l + (p.2 : ℕ) :=
  rfl

section VecFoldAddCommMonoid

variable {R : Type*} [AddCommMonoid R]

/-- Block folding of `V : Fin k → R` into `Fin l → R` by summing the `k / l` contiguous blocks of
length `l`: coordinate `r` equals `∑ m ∈ range (k / l), V (m * l + r)`. -/
def vecFold {k : ℕ} (V : Fin k → R) (l : ℕ) : Fin l → R :=
  fun r ↦ ∑ m ∈ Finset.range (k / l),
    if h : m * l + (r : ℕ) < k then V ⟨m * l + (r : ℕ), h⟩ else 0

/-- Defining equation for `vecFold`. -/
theorem vecFold_def {k : ℕ} (V : Fin k → R) (l : ℕ) :
    vecFold V l = fun r : Fin l ↦ ∑ m ∈ Finset.range (k / l),
      if h : m * l + (r : ℕ) < k then V ⟨m * l + (r : ℕ), h⟩ else 0 := (rfl)

/-- Unconditional coordinate evaluation of `vecFold V l` as a sum over `Fin (k / l)`. -/
@[simp, grind =]
theorem vecFold_apply {k : ℕ} (V : Fin k → R) (l : ℕ) (r : Fin l) :
    vecFold V l r =
      ∑ m : Fin (k / l), V ⟨(m : ℕ) * l + (r : ℕ),
        lt_of_lt_of_le (Nat.add_lt_add_left r.2 _)
          (le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right l m.2)
            (Nat.div_mul_le_self k l))⟩ := by
  rw [vecFold_def, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m < k / l := Finset.mem_range.mp hm
  have hlt : m * l + (r : ℕ) < k := mul_add_lt_of_lt_div hm' r
  simp only [hm', hlt, ↓reduceDIte]

/-- Range-sum evaluation of `vecFold V l` over `Finset.range (k / l)` when `0 < k`. -/
theorem vecFold_apply_of_dvd {k l : ℕ} (hk : 0 < k) (V : Fin k → R) (r : Fin l) :
    vecFold V l r =
      ∑ m ∈ Finset.range (k / l), V ⟨(m * l + (r : ℕ)) % k, Nat.mod_lt _ hk⟩ := by
  rw [vecFold_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : m * l + (r : ℕ) < k := mul_add_lt_of_lt_div (Finset.mem_range.mp hm) r
  simp only [hlt, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hlt).symm

/-- Folding a tuple of length `k` into length `k` returns the original tuple. -/
@[simp]
theorem vecFold_self {k : ℕ} (V : Fin k → R) : vecFold V k = V := by
  ext r
  have hk : 0 < k := Nat.zero_lt_of_lt r.2
  simp only [vecFold_def, Nat.div_self hk, Finset.sum_range_one, zero_mul, zero_add, r.2,
    ↓reduceDIte]

/-- Folding the zero tuple gives the zero tuple. -/
@[simp]
theorem vecFold_zero (k l : ℕ) : vecFold (0 : Fin k → R) l = 0 := by
  ext r
  simp

/-- Block folding is additive in the input tuple. -/
@[simp]
theorem vecFold_add {k : ℕ} (V₁ V₂ : Fin k → R) (l : ℕ) :
    vecFold (V₁ + V₂) l = vecFold V₁ l + vecFold V₂ l := by
  ext r
  simp [Finset.sum_add_distrib]

/-- When `l ∣ k`, summing the coordinates of `vecFold V l` recovers the sum of `V`. -/
theorem sum_vecFold {k l : ℕ} (hdvd : l ∣ k) (V : Fin k → R) :
    ∑ r : Fin l, vecFold V l r = ∑ i : Fin k, V i := by
  simp only [vecFold_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (blockProdEquiv hdvd) V

/-- Block folding commutes with any `AddMonoidHom`. -/
theorem vecFold_comp_addMonoidHom {S : Type*} [AddCommMonoid S] (f : R →+ S) {k : ℕ}
    (V : Fin k → R) (l : ℕ) :
    f ∘ vecFold V l = vecFold (f ∘ V) l := by
  ext r
  simp

end VecFoldAddCommMonoid

section VecFoldNatCast

/-- Block folding commutes with `Nat.cast` from `ℕ` to any `AddCommMonoidWithOne`. -/
theorem vecFold_comp_natCast (S : Type*) [AddCommMonoidWithOne S] {k : ℕ} (V : Fin k → ℕ)
    (l : ℕ) :
    (fun r ↦ ((vecFold V l r : ℕ) : S)) = vecFold (fun i ↦ (V i : S)) l :=
  vecFold_comp_addMonoidHom (Nat.castAddMonoidHom S) V l

/-- Explicit `ℕ → ℤ` cast compatibility for `vecFold`. -/
theorem vecFold_int_comp_natCast {k : ℕ} (V : Fin k → ℕ) (l : ℕ) :
    (fun r ↦ ((vecFold V l r : ℕ) : ℤ)) = vecFold (fun i ↦ (V i : ℤ)) l :=
  vecFold_comp_natCast ℤ V l

end VecFoldNatCast

section VecFoldSemiring

variable {R : Type*} [Semiring R]

/-- Block folding commutes with scalar multiplication. -/
@[simp]
theorem vecFold_smul {k : ℕ} (c : R) (V : Fin k → R) (l : ℕ) :
    vecFold (c • V) l = c • vecFold V l := by
  ext r
  simp [Finset.mul_sum]

/-- Single-step shift equivariance of `vecFold`: when `l ∣ k`, folding `cyclicShiftEquiv R k V`
into length `l` equals `cyclicShiftEquiv R l (vecFold V l)`. -/
theorem vecFold_cyclicShiftEquiv {k l : ℕ} (hdvd : l ∣ k) (V : Fin k → R) :
    vecFold (cyclicShiftEquiv R k V) l = cyclicShiftEquiv R l (vecFold V l) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : ∀ W : Fin 0 → R, vecFold W l = 0 := fun W ↦ by ext r; simp
    rw [hzero, hzero, map_zero]
  ext r
  have hl : 0 < l := Nat.zero_lt_of_lt r.2
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero l := ⟨hl.ne'⟩
  rw [vecFold_apply, cyclicShiftEquiv_apply, vecFold_apply]
  rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hrpos
  · obtain ⟨q, hkq⟩ := hdvd
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hkq; omega
    have hq_eq : k / l = q := by rw [hkq, Nat.mul_div_cancel_left _ hl]
    have hq : 0 < k / l := hq_eq ▸ hq_pos
    have : NeZero (k / l) := ⟨hq.ne'⟩
    conv_rhs => rw [← Equiv.sum_comp (cyclicShiftPerm (k / l)).symm]
    refine Fintype.sum_congr _ _ fun m ↦ ?_
    rw [cyclicShiftEquiv_apply]
    congr 1
    apply Fin.ext
    simp only [cyclicShiftPerm_symm_apply_val]
    rw [hr0, add_zero, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hl Nat.one_pos)]
    rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hmpos
    · rw [hm0, zero_mul, zero_add, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos),
        Nat.mod_eq_of_lt (Nat.sub_lt hq Nat.one_pos), hq_eq]
      have hkq' : k = l + (q - 1) * l := by
        conv_lhs => rw [hkq, Nat.mul_comm, ← Nat.sub_add_cancel hq_pos, Nat.add_one_mul]
        rw [Nat.add_comm]
      omega
    · have hml_pos : 0 < (m : ℕ) * l := Nat.mul_pos hmpos hl
      have hm_lt : (m : ℕ) * l - 1 < k := by
        have hlt := mul_add_lt_of_lt_div m.2 r; omega
      rw [show (m : ℕ) * l + (k - 1) = ((m : ℕ) * l - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm_lt,
        show (m : ℕ) + (k / l - 1) = ((m : ℕ) - 1) + k / l by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      have hmul : (m : ℕ) * l = ((m : ℕ) - 1) * l + l := by
        conv_lhs => rw [← Nat.sub_add_cancel hmpos]
        rw [Nat.add_one_mul]
      omega
  · refine Fintype.sum_congr _ _ fun m ↦ ?_
    rw [cyclicShiftEquiv_apply]
    congr 1
    apply Fin.ext
    have hlt_k : (m : ℕ) * l + (r : ℕ) - 1 < k := by
      have hlt := mul_add_lt_of_lt_div m.2 r
      omega
    simp only [cyclicShiftPerm_symm_apply_val]
    rw [show (m : ℕ) * l + (r : ℕ) + (k - 1) = ((m : ℕ) * l + (r : ℕ) - 1) + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt_k,
      show (r : ℕ) + (l - 1) = ((r : ℕ) - 1) + l by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Iterated shift equivariance of `vecFold`: when `l ∣ k`, folding `(cyclicShiftEquiv R k ^ j) V`
into length `l` equals `(cyclicShiftEquiv R l ^ j) (vecFold V l)`. -/
theorem vecFold_cyclicShiftEquiv_pow {k l : ℕ} (hdvd : l ∣ k) (j : ℕ) (V : Fin k → R) :
    vecFold ((cyclicShiftEquiv R k ^ j) V) l = (cyclicShiftEquiv R l ^ j) (vecFold V l) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, vecFold_cyclicShiftEquiv hdvd, ih, pow_succ',
      mul_apply_eq_comp]

end VecFoldSemiring

section VecRepeatBasic

/-- Periodic repetition of a tuple `Y : Fin l → α` (`0 < l`) to a tuple of length `k`: coordinate
`i` reads `Y (i % l)`. When `k = q - 1`, this models the full-length repetition operator `R(Y)`. -/
def vecRepeat {α : Type*} (k : ℕ) {l : ℕ} (hl : 0 < l) (Y : Fin l → α) : Fin k → α :=
  fun i ↦ Y ⟨(i : ℕ) % l, Nat.mod_lt _ hl⟩

/-- Defining equation for `vecRepeat`. -/
theorem vecRepeat_def {α : Type*} (k : ℕ) {l : ℕ} (hl : 0 < l) (Y : Fin l → α) :
    vecRepeat k hl Y = fun i : Fin k ↦ Y ⟨(i : ℕ) % l, Nat.mod_lt _ hl⟩ := (rfl)

/-- Coordinate evaluation of `vecRepeat`. -/
@[simp, grind =]
theorem vecRepeat_apply {α : Type*} (k : ℕ) {l : ℕ} (hl : 0 < l) (Y : Fin l → α) (i : Fin k) :
    vecRepeat k hl Y i = Y ⟨(i : ℕ) % l, Nat.mod_lt _ hl⟩ := (rfl)

/-- Repeating `Y : Fin l → α` to length `l` returns `Y`. -/
@[simp]
theorem vecRepeat_self {α : Type*} {l : ℕ} (hl : 0 < l) (Y : Fin l → α) :
    vecRepeat l hl Y = Y := by
  ext i
  simp [Nat.mod_eq_of_lt i.2]

/-- Periodic repetition commutes with post-composition by any function. -/
theorem vecRepeat_comp {α β : Type*} (f : α → β) (k : ℕ) {l : ℕ} (hl : 0 < l) (Y : Fin l → α) :
    f ∘ vecRepeat k hl Y = vecRepeat k hl (f ∘ Y) := (rfl)

/-- Periodic repetition commutes with `Nat.cast` into any `AddMonoidWithOne`. -/
theorem vecRepeat_comp_natCast (R : Type*) [AddMonoidWithOne R] (k : ℕ) {l : ℕ} (hl : 0 < l)
    (Y : Fin l → ℕ) :
    (fun i ↦ ((vecRepeat k hl Y i : ℕ) : R)) = vecRepeat k hl (fun r ↦ (Y r : R)) := (rfl)

/-- Explicit `ℕ → ℤ` cast compatibility for `vecRepeat`. -/
theorem vecRepeat_int_comp_natCast (k : ℕ) {l : ℕ} (hl : 0 < l) (Y : Fin l → ℕ) :
    (fun i ↦ ((vecRepeat k hl Y i : ℕ) : ℤ)) = vecRepeat k hl (fun r ↦ (Y r : ℤ)) := (rfl)

/-- When `k = 2 * m` and `0 < m`, `vecRepeat k hm Y` coincides with `vecSelfConcat hk Y`. -/
theorem vecRepeat_eq_vecSelfConcat {α : Type*} {k m : ℕ} (hk : k = 2 * m) (hm : 0 < m)
    (Y : Fin m → α) :
    vecRepeat k hm Y = vecSelfConcat hk Y := by
  ext i
  rfl

/-- Repeating `Y : Fin m → α` to length `m + m` equals `vecConcat Y Y` (`Y | Y`). -/
theorem vecRepeat_add_self_eq_vecConcat {α : Type*} {m : ℕ} (hm : 0 < m) (Y : Fin m → α) :
    vecRepeat (m + m) hm Y = vecConcat Y Y := by
  ext i
  rw [vecRepeat_eq_vecSelfConcat (Nat.two_mul m).symm hm Y, vecSelfConcat_eq_vecConcat_cast,
    Fin.cast_refl, id_eq]

/-- Repeating `Y : Fin m → α` to length `2 * m` agrees entrywise with `vecConcat Y Y` across
`Fin.cast`. -/
theorem vecRepeat_two_mul_apply_eq_vecConcat {α : Type*} {m : ℕ} (hm : 0 < m) (Y : Fin m → α)
    (i : Fin (2 * m)) :
    vecRepeat (2 * m) hm Y i = vecConcat Y Y (Fin.cast (Nat.two_mul m) i) := by
  rw [vecRepeat_eq_vecSelfConcat rfl hm Y, vecSelfConcat_eq_vecConcat_cast]

end VecRepeatBasic

section VecRepeatAddCommMonoid

variable {R : Type*} [AddCommMonoid R]

/-- Repeating the zero tuple gives the zero tuple. -/
@[simp]
theorem vecRepeat_zero (k : ℕ) {l : ℕ} (hl : 0 < l) :
    vecRepeat k hl (0 : Fin l → R) = 0 := (rfl)

/-- `vecRepeat` distributes over vector addition. -/
@[simp]
theorem vecRepeat_add (k : ℕ) {l : ℕ} (hl : 0 < l) (Y₁ Y₂ : Fin l → R) :
    vecRepeat k hl (Y₁ + Y₂) = vecRepeat k hl Y₁ + vecRepeat k hl Y₂ := (rfl)

/-- `vecRepeat` commutes with finite sums of tuples. -/
theorem vecRepeat_sum {ι : Type*} (s : Finset ι) (k : ℕ) {l : ℕ} (hl : 0 < l)
    (f : ι → Fin l → R) :
    vecRepeat k hl (∑ a ∈ s, f a) = ∑ a ∈ s, vecRepeat k hl (f a) := by
  ext i
  simp

/-- When `l ∣ k`, summing the coordinates of `vecRepeat k hl Y` multiplies the coordinate sum of
`Y` by `k / l`. -/
theorem sum_vecRepeat {k l : ℕ} (hl : 0 < l) (hdvd : l ∣ k) (Y : Fin l → R) :
    ∑ i : Fin k, vecRepeat k hl Y i = (k / l) • ∑ r : Fin l, Y r := by
  rw [← Equiv.sum_comp (blockProdEquiv hdvd), Fintype.sum_prod_type]
  have hterm : ∀ m : Fin (k / l),
      (∑ r : Fin l, vecRepeat k hl Y (blockProdEquiv hdvd (m, r))) = ∑ r : Fin l, Y r := by
    intro m
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    rw [vecRepeat_apply]
    congr 1
    apply Fin.ext
    rw [Fin.val_mk, blockProdEquiv_apply_val, Nat.mul_comm (m : ℕ) l, Nat.mul_add_mod,
      Nat.mod_eq_of_lt r.2]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_const, Finset.card_fin]

/-- Folding `vecRepeat k hl Y` back to length `l` yields `(k / l) • Y`. -/
@[simp]
theorem vecFold_vecRepeat {k l : ℕ} (hl : 0 < l) (Y : Fin l → R) :
    vecFold (vecRepeat k hl Y) l = (k / l) • Y := by
  ext r
  rw [vecFold_apply, Pi.smul_apply]
  have hterm : ∀ m : Fin (k / l),
      vecRepeat k hl Y ⟨(m : ℕ) * l + (r : ℕ), mul_add_lt_of_lt_div m.2 r⟩ = Y r := by
    intro m
    rw [vecRepeat_apply]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (m : ℕ) l, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_const, Finset.card_fin]

end VecRepeatAddCommMonoid

section VecRepeatSemiring

variable {R : Type*} [Semiring R]

/-- `vecRepeat` commutes with scalar multiplication. -/
@[simp]
theorem vecRepeat_smul (k : ℕ) {l : ℕ} (hl : 0 < l) (c : R) (Y : Fin l → R) :
    vecRepeat k hl (c • Y) = c • vecRepeat k hl Y := (rfl)

/-- Single-step shift equivariance of `vecRepeat`: when `0 < l` and `l ∣ k`, shifting
`vecRepeat k hl Y` equals repeating `cyclicShiftEquiv R l Y`. -/
theorem cyclicShiftEquiv_vecRepeat {k l : ℕ} (hl : 0 < l) (hdvd : l ∣ k) (Y : Fin l → R) :
    cyclicShiftEquiv R k (vecRepeat k hl Y) = vecRepeat k hl (cyclicShiftEquiv R l Y) := by
  ext i
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero l := ⟨hl.ne'⟩
  rw [cyclicShiftEquiv_apply, vecRepeat_apply, vecRepeat_apply, cyclicShiftEquiv_apply]
  congr 1
  apply Fin.ext
  simp only [cyclicShiftPerm_symm_apply_val, Nat.mod_mod_of_dvd _ hdvd]
  obtain ⟨q, hkq⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hkq; omega
  have hk1 : k - 1 = (l - 1) + (q - 1) * l := by
    have hkq' : k = l + (q - 1) * l := by
      conv_lhs => rw [hkq, Nat.mul_comm, ← Nat.sub_add_cancel hq, Nat.add_one_mul]
      rw [Nat.add_comm]
    omega
  rw [hk1, ← Nat.add_assoc, Nat.add_mul_mod_self_right, Nat.mod_add_mod]

/-- Iterated shift equivariance of `vecRepeat`: when `0 < l` and `l ∣ k`, shifting
`vecRepeat k hl Y` by `j` equals repeating `(cyclicShiftEquiv R l ^ j) Y`. -/
theorem cyclicShiftEquiv_pow_vecRepeat {k l : ℕ} (hl : 0 < l) (hdvd : l ∣ k) (j : ℕ)
    (Y : Fin l → R) :
    (cyclicShiftEquiv R k ^ j) (vecRepeat k hl Y) =
      vecRepeat k hl ((cyclicShiftEquiv R l ^ j) Y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, cyclicShiftEquiv_vecRepeat hl hdvd, pow_succ',
      mul_apply_eq_comp]

end VecRepeatSemiring

/-! ### Orbit-sum folding and transitive repetition -/

section OrbitSumAndTransitivity

private lemma modReflect_involutive {q : ℕ} (hq : 0 < q) {a m : ℕ} (ha : a < q) (hm : m < q) :
    (a + q - (a + q - m) % q) % q = m := by
  let y := (a + q - m) % q
  change (a + q - y) % q = m
  by_cases hle : m ≤ a
  · have hy : y = a - m := by
      dsimp only [y]
      rw [show a + q - m = (a - m) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hy, show a + q - (a - m) = m + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  · have hy : y = a + q - m := by
      dsimp only [y]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hy, show a + q - (a + q - m) = m by omega, Nat.mod_eq_of_lt hm]

private def modReflectPerm {q : ℕ} (hq : 0 < q) (a : ℕ) (ha : a < q) : Equiv.Perm (Fin q) where
  toFun m := ⟨(a + q - (m : ℕ)) % q, Nat.mod_lt _ hq⟩
  invFun m := ⟨(a + q - (m : ℕ)) % q, Nat.mod_lt _ hq⟩
  left_inv m := Fin.ext (modReflect_involutive hq ha m.2)
  right_inv m := Fin.ext (modReflect_involutive hq ha m.2)

private lemma modReflectPerm_apply_val {q : ℕ} (hq : 0 < q) (a : ℕ) (ha : a < q) (m : Fin q) :
    (modReflectPerm hq a ha m : ℕ) = (a + q - (m : ℕ)) % q :=
  rfl

/-- Summing all `l`-step circular shifts `(cyclicShiftEquiv R k ^ (l * m)) V` over
`0 ≤ m < k / l` equals repeating the folded tuple `vecFold V l` to length `k`. -/
theorem sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold {R : Type*} [Semiring R] {k l : ℕ}
    (hl : 0 < l) (hdvd : l ∣ k) (V : Fin k → R) :
    ∑ m ∈ Finset.range (k / l), (cyclicShiftEquiv R k ^ (l * m)) V =
      vecRepeat k hl (vecFold V l) := by
  ext i
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  obtain ⟨q, hkq⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hkq; omega
  have hdiv : k / l = q := by rw [hkq, Nat.mul_div_cancel_left _ hl]
  rw [Finset.sum_apply, hdiv, ← Fin.sum_univ_eq_sum_range, vecRepeat_apply, vecFold_apply]
  let a := (i : ℕ) / l
  have ha : a < q := Nat.div_lt_of_lt_mul (hkq ▸ i.2)
  conv_rhs => rw [← Equiv.sum_comp (finCongr hdiv.symm), ← Equiv.sum_comp (modReflectPerm hq a ha)]
  refine Fintype.sum_congr _ _ fun m ↦ ?_
  have hlm_lt : l * (m : ℕ) < k := by
    rw [hkq]
    exact Nat.mul_lt_mul_of_pos_left m.2 hl
  rw [cyclicShiftEquiv_pow_apply_eq hk, Nat.mod_eq_of_lt hlm_lt]
  congr 1
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, modReflectPerm_apply_val]
  have hi_decomp : (i : ℕ) = a * l + (i : ℕ) % l := (Nat.div_add_mod' (i : ℕ) l).symm
  let c := a + q - (m : ℕ)
  have hnum : (i : ℕ) + k - l * (m : ℕ) = c * l + (i : ℕ) % l := by
    have h1 : k = q * l := by rw [hkq, Nat.mul_comm]
    have h2 : l * (m : ℕ) = (m : ℕ) * l := Nat.mul_comm l m
    have h3 : (m : ℕ) * l ≤ q * l := Nat.mul_le_mul_right l (Nat.le_of_lt m.2)
    have h4 : c * l = a * l + q * l - (m : ℕ) * l := by
      dsimp only [c]
      rw [Nat.sub_mul, Nat.add_mul]
    omega
  rw [hnum]
  have hc_decomp : c * l + (i : ℕ) % l = ((c % q) * l + (i : ℕ) % l) + (c / q) * k := by
    have hcq : c = c % q + q * (c / q) := (Nat.mod_add_div c q).symm
    conv_lhs => rw [hcq]
    rw [show (c % q + q * (c / q)) * l + (i : ℕ) % l =
      ((c % q) * l + (i : ℕ) % l) + (c / q) * (l * q) by ring, ← hkq]
  have hrem_lt : (c % q) * l + (i : ℕ) % l < k :=
    mul_add_lt_of_lt_div (hdiv.symm ▸ Nat.mod_lt c hq) ⟨(i : ℕ) % l, Nat.mod_lt _ hl⟩
  rw [hc_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]

/-- Explicit `ℤ` specialization of `sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold`. -/
theorem sum_cyclicShiftEquiv_int_pow_mul_eq_vecRepeat_vecFold {k l : ℕ} (hl : 0 < l)
    (hdvd : l ∣ k) (V : Fin k → ℤ) :
    ∑ m ∈ Finset.range (k / l), (cyclicShiftEquiv ℤ k ^ (l * m)) V =
      vecRepeat k hl (vecFold V l) :=
  sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold hl hdvd V

/-- Explicit `ℕ` specialization of `sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold`. -/
theorem sum_cyclicShiftEquiv_nat_pow_mul_eq_vecRepeat_vecFold {k l : ℕ} (hl : 0 < l)
    (hdvd : l ∣ k) (V : Fin k → ℕ) :
    ∑ m ∈ Finset.range (k / l), (cyclicShiftEquiv ℕ k ^ (l * m)) V =
      vecRepeat k hl (vecFold V l) :=
  sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold hl hdvd V

/-- Transitivity of periodic repetition: when `l ∣ k`, repeating `vecRepeat k hl Y` to any length
`n` (in particular `n = q - 1` when `k ∣ q - 1`) equals `vecRepeat n hl Y`. -/
theorem vecRepeat_trans {α : Type*} (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hdvd : l ∣ k)
    (Y : Fin l → α) :
    vecRepeat n hk (vecRepeat k hl Y) = vecRepeat n hl Y := by
  ext i
  simp [Nat.mod_mod_of_dvd _ hdvd]

/-- Each of the `n / k` blocks of length `k` inside `vecRepeat n hl Y` coincides with
`vecRepeat k hl Y` whenever `l ∣ k`. -/
theorem vecRepeat_mul_add_eq_vecRepeat {α : Type*} {n k l : ℕ} (hl : 0 < l) (hdvd : l ∣ k)
    (Y : Fin l → α) (b : ℕ) (j : Fin k) (h : b * k + (j : ℕ) < n) :
    vecRepeat n hl Y ⟨b * k + (j : ℕ), h⟩ = vecRepeat k hl Y j := by
  obtain ⟨c, hkc⟩ := hdvd
  rw [vecRepeat_apply, vecRepeat_apply]
  congr 1
  apply Fin.ext
  dsimp only
  have hbk : b * k = (b * c) * l := by rw [hkc]; ring
  rw [hbk, Nat.mul_comm (b * c) l, Nat.mul_add_mod]

/-- Concrete verification of `vecFold`, `vecRepeat`, and `l`-step shift summation for `q = 13`,
`k = 6`, `l = 2`, and `V = ![2, 2, 0, 1, 0, 2]`. -/
theorem vecFold_vecRepeat_example_q13 :
    let V : Fin 6 → ℤ := ![2, 2, 0, 1, 0, 2]
    vecFold V 6 = V ∧
      vecFold V 2 = ![2, 5] ∧
      vecRepeat 12 (by decide) (vecFold V 6) = ![2, 2, 0, 1, 0, 2, 2, 2, 0, 1, 0, 2] ∧
      (∑ m ∈ Finset.range 3, (cyclicShiftEquiv ℤ 6 ^ (2 * m)) V) = ![2, 5, 2, 5, 2, 5] ∧
      vecRepeat 6 (by decide) (vecFold V 2) = ![2, 5, 2, 5, 2, 5] ∧
      vecRepeat 12 (by decide) (vecFold V 2) = ![2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5] := by
  dsimp only
  refine ⟨vecFold_self _, by decide, by decide, ?_, by decide, by decide⟩
  have hsum := sum_cyclicShiftEquiv_int_pow_mul_eq_vecRepeat_vecFold (k := 6) (l := 2)
    (by decide) ⟨3, rfl⟩ ![2, 2, 0, 1, 0, 2]
  rw [hsum]
  decide

end OrbitSumAndTransitivity

/-! ### General shift-folding identities on coset shifts and doubled blocks -/

section ShiftFoldingIdentities

variable {R : Type*} [Semiring R]

/-- Divisor coset shift-folding identity: for `0 < N` and `N ∣ k`, summing
`(cyclicShiftEquiv R k ^ (j + N * r)) V` over `0 ≤ r < k / N` yields
`vecRepeat k hN ((cyclicShiftEquiv R N ^ j) (vecFold V N))`. -/
theorem sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold {k N : ℕ} (hN : 0 < N)
    (hdvd : N ∣ k) (j : ℕ) (V : Fin k → R) :
    ∑ r ∈ Finset.range (k / N), (cyclicShiftEquiv R k ^ (j + N * r)) V =
      vecRepeat k hN ((cyclicShiftEquiv R N ^ j) (vecFold V N)) := by
  have hrew : ∀ r : ℕ,
      (cyclicShiftEquiv R k ^ (j + N * r)) V =
        (cyclicShiftEquiv R k ^ (N * r)) ((cyclicShiftEquiv R k ^ j) V) := fun r ↦ by
    rw [Nat.add_comm j (N * r), pow_add, mul_apply_eq_comp]
  simp_rw [hrew]
  rw [sum_cyclicShiftEquiv_pow_mul_eq_vecRepeat_vecFold hN hdvd,
    vecFold_cyclicShiftEquiv_pow hdvd]

/-- Even-divisor shift-folding identity on `vecRepeat k hm V` when `k = 2 * m`: for `0 < m`,
`Even N`, `0 < N`, and `N ∣ k`, summing `(N / 2)`-step coset shifts of `vecRepeat k hm V` over
`0 ≤ r < k / N` yields `vecRepeat k _ ((cyclicShiftEquiv R (N / 2) ^ j) (vecFold V (N / 2)))`. -/
theorem sum_cyclicShiftEquiv_pow_div_two_vecRepeat_eq {k m N : ℕ} (hk : k = 2 * m) (hm : 0 < m)
    (hNeven : Even N) (hN : 0 < N) (hdvd : N ∣ k) (j : ℕ) (V : Fin m → R) :
    ∑ r ∈ Finset.range (k / N),
        (cyclicShiftEquiv R k ^ (j + (N / 2) * r)) (vecRepeat k hm V) =
      vecRepeat k (by obtain ⟨c, rfl⟩ := hNeven; omega)
        ((cyclicShiftEquiv R (N / 2) ^ j) (vecFold V (N / 2))) := by
  have hN2 : 0 < N / 2 := by obtain ⟨c, rfl⟩ := hNeven; omega
  have hN_eq : N = 2 * (N / 2) := by obtain ⟨c, rfl⟩ := hNeven; omega
  have hdvd_mk : m ∣ k := ⟨2, by omega⟩
  have hdvd2 : N / 2 ∣ m := by
    have hdvd' : 2 * (N / 2) ∣ 2 * m := by rwa [← hN_eq, ← hk]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd'
  have hdiv_eq : k / N = m / (N / 2) := by
    conv_lhs => rw [hk, hN_eq]
    exact Nat.mul_div_mul_left m (N / 2) (by decide : 0 < 2)
  simp_rw [cyclicShiftEquiv_pow_vecRepeat hm hdvd_mk]
  rw [← vecRepeat_sum, hdiv_eq,
    sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold hN2 hdvd2,
    vecRepeat_trans k hm hN2 hdvd2]

/-- Even-divisor shift-folding identity formulated directly on `vecSelfConcat hk V`. -/
theorem sum_cyclicShiftEquiv_pow_div_two_vecSelfConcat_eq {k m N : ℕ} (hk : k = 2 * m)
    (hm : 0 < m) (hNeven : Even N) (hN : 0 < N) (hdvd : N ∣ k) (j : ℕ) (V : Fin m → R) :
    ∑ r ∈ Finset.range (k / N),
        (cyclicShiftEquiv R k ^ (j + (N / 2) * r)) (vecSelfConcat hk V) =
      vecRepeat k (by obtain ⟨c, rfl⟩ := hNeven; omega)
        ((cyclicShiftEquiv R (N / 2) ^ j) (vecFold V (N / 2))) := by
  rw [← vecRepeat_eq_vecSelfConcat hk hm V]
  exact sum_cyclicShiftEquiv_pow_div_two_vecRepeat_eq hk hm hNeven hN hdvd j V

/-- Odd-divisor shift-folding identity on `vecRepeat k hm V₀` and `vecRepeat k hm V₁` when
`k = 2 * m`: for `0 < m`, `Odd N`, and `N ∣ k`, summing the paired `N`-step shifts over
`0 ≤ r < (k / N) / 2` yields `vecRepeat k hNodd.pos` applied to
`(cyclicShiftEquiv R N ^ j) (vecFold (V₀ + (cyclicShiftEquiv R m ^ e) V₁) N)`. -/
theorem sum_cyclicShiftEquiv_pow_odd_vecRepeat_add_eq {k m N : ℕ} (hk : k = 2 * m) (hm : 0 < m)
    (hNodd : Odd N) (hdvd : N ∣ k) (j e : ℕ) (V₀ V₁ : Fin m → R) :
    ∑ r ∈ Finset.range ((k / N) / 2),
        ((cyclicShiftEquiv R k ^ (j + N * r)) (vecRepeat k hm V₀) +
          (cyclicShiftEquiv R k ^ (j + e + N * r)) (vecRepeat k hm V₁)) =
      vecRepeat k hNodd.pos
        ((cyclicShiftEquiv R N ^ j) (vecFold (V₀ + (cyclicShiftEquiv R m ^ e) V₁) N)) := by
  have hdvd_mk : m ∣ k := ⟨2, by omega⟩
  have hdvd_Nm : N ∣ m :=
    hNodd.coprime_two_right.dvd_of_dvd_mul_left (hk ▸ hdvd)
  have hdiv_eq : (k / N) / 2 = m / N := by
    obtain ⟨c, hmc⟩ := hdvd_Nm
    rw [hk, hmc, show 2 * (N * c) = N * (2 * c) by ring,
      Nat.mul_div_cancel_left _ hNodd.pos, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_div_cancel_left _ hNodd.pos]
  have hterm : ∀ r : ℕ,
      (cyclicShiftEquiv R k ^ (j + N * r)) (vecRepeat k hm V₀) +
          (cyclicShiftEquiv R k ^ (j + e + N * r)) (vecRepeat k hm V₁) =
        vecRepeat k hm
          ((cyclicShiftEquiv R m ^ (j + N * r)) (V₀ + (cyclicShiftEquiv R m ^ e) V₁)) := by
    intro r
    rw [cyclicShiftEquiv_pow_vecRepeat hm hdvd_mk, cyclicShiftEquiv_pow_vecRepeat hm hdvd_mk,
      ← vecRepeat_add, show j + e + N * r = (j + N * r) + e by omega,
      pow_add _ (j + N * r) e, mul_apply_eq_comp, map_add]
  simp_rw [hterm]
  rw [← vecRepeat_sum, hdiv_eq,
    sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold hNodd.pos hdvd_Nm,
    vecRepeat_trans k hm hNodd.pos hdvd_Nm]

/-- Odd-divisor shift-folding identity formulated directly on `vecSelfConcat hk V₀` and
`vecSelfConcat hk V₁`. -/
theorem sum_cyclicShiftEquiv_pow_odd_vecSelfConcat_add_eq {k m N : ℕ} (hk : k = 2 * m)
    (hm : 0 < m) (hNodd : Odd N) (hdvd : N ∣ k) (j e : ℕ) (V₀ V₁ : Fin m → R) :
    ∑ r ∈ Finset.range ((k / N) / 2),
        ((cyclicShiftEquiv R k ^ (j + N * r)) (vecSelfConcat hk V₀) +
          (cyclicShiftEquiv R k ^ (j + e + N * r)) (vecSelfConcat hk V₁)) =
      vecRepeat k hNodd.pos
        ((cyclicShiftEquiv R N ^ j) (vecFold (V₀ + (cyclicShiftEquiv R m ^ e) V₁) N)) := by
  rw [← vecRepeat_eq_vecSelfConcat hk hm V₀, ← vecRepeat_eq_vecSelfConcat hk hm V₁]
  exact sum_cyclicShiftEquiv_pow_odd_vecRepeat_add_eq hk hm hNodd hdvd j e V₀ V₁

/-- Concrete verification of the general divisor shift-folding identity for `(q, N, j) = (16, 5, 2)`
on `W = ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2]`. -/
theorem shift_fold_example_q16 :
    let W : Fin 15 → ℤ := ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2]
    (cyclicShiftEquiv ℤ 15 ^ 2) W = ![0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2] ∧
      (cyclicShiftEquiv ℤ 15 ^ 7) W = ![0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0] ∧
      (cyclicShiftEquiv ℤ 15 ^ 12) W = ![0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2] ∧
      vecFold W 5 = ![4, 4, 4, 0, 4] ∧
      (cyclicShiftEquiv ℤ 5 ^ 2) (vecFold W 5) = ![0, 4, 4, 4, 4] ∧
      (∑ r ∈ Finset.range 3, (cyclicShiftEquiv ℤ 15 ^ (2 + 5 * r)) W) =
        ![0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4] ∧
      vecRepeat 15 (by decide) ((cyclicShiftEquiv ℤ 5 ^ 2) (vecFold W 5)) =
        ![0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4] := by
  dsimp only
  have h1 := shift_pow_eq_of_decide (by decide) 2
    ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2]
    ![0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2] (by decide)
  have h2 := shift_pow_eq_of_decide (by decide) 7
    ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2]
    ![0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0] (by decide)
  have h3 := shift_pow_eq_of_decide (by decide) 12
    ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2]
    ![0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2] (by decide)
  have h4 : vecFold (![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] : Fin 15 → ℤ) 5 =
      ![4, 4, 4, 0, 4] := by decide
  have h5 : (cyclicShiftEquiv ℤ 5 ^ 2)
      (vecFold (![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] : Fin 15 → ℤ) 5) =
      ![0, 4, 4, 4, 4] := by
    rw [h4]
    exact shift_pow_eq_of_decide (by decide) 2 ![4, 4, 4, 0, 4] ![0, 4, 4, 4, 4] (by decide)
  have hsum := sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold (R := ℤ) (k := 15) (N := 5)
    (by decide) ⟨3, rfl⟩ 2 ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2]
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [hsum, h5]; decide
  · rw [h5]; decide

/-- Concrete verification of the even-divisor shift-folding identity for `(q, N, j) = (9, 4, 1)` on
`W₀ = ![1, 2, 0, 2]`. -/
theorem shift_fold_example_q9 :
    let W₀ : Fin 4 → ℤ := ![1, 2, 0, 2]
    let WW₀ : Fin 8 → ℤ := vecSelfConcat rfl W₀
    (cyclicShiftEquiv ℤ 8 ^ 1) WW₀ = ![2, 1, 2, 0, 2, 1, 2, 0] ∧
      (cyclicShiftEquiv ℤ 8 ^ 3) WW₀ = ![2, 0, 2, 1, 2, 0, 2, 1] ∧
      vecFold W₀ 2 = ![1, 4] ∧
      (cyclicShiftEquiv ℤ 2 ^ 1) (vecFold W₀ 2) = ![4, 1] ∧
      (∑ r ∈ Finset.range 2, (cyclicShiftEquiv ℤ 8 ^ (1 + 2 * r)) WW₀) =
        ![4, 1, 4, 1, 4, 1, 4, 1] ∧
      vecRepeat 8 (by decide) ((cyclicShiftEquiv ℤ 2 ^ 1) (vecFold W₀ 2)) =
        ![4, 1, 4, 1, 4, 1, 4, 1] := by
  dsimp only
  have h1 := shift_pow_eq_of_decide (by decide) 1
    (vecSelfConcat rfl (![1, 2, 0, 2] : Fin 4 → ℤ)) ![2, 1, 2, 0, 2, 1, 2, 0] (by decide)
  have h2 := shift_pow_eq_of_decide (by decide) 3
    (vecSelfConcat rfl (![1, 2, 0, 2] : Fin 4 → ℤ)) ![2, 0, 2, 1, 2, 0, 2, 1] (by decide)
  have h3 : vecFold (![1, 2, 0, 2] : Fin 4 → ℤ) 2 = ![1, 4] := by decide
  have h4 : (cyclicShiftEquiv ℤ 2 ^ 1) (vecFold (![1, 2, 0, 2] : Fin 4 → ℤ) 2) = ![4, 1] := by
    rw [h3]
    exact shift_pow_eq_of_decide (by decide) 1 ![1, 4] ![4, 1] (by decide)
  have hsum := sum_cyclicShiftEquiv_pow_div_two_vecSelfConcat_eq (R := ℤ) (k := 8) (m := 4)
    (N := 4) rfl (by decide) ⟨2, rfl⟩ (by decide) ⟨2, rfl⟩ 1 ![1, 2, 0, 2]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (hsum.trans (congrArg (vecRepeat 8 _) h4)).trans (by decide)
  · rw [h4]; decide

/-- Concrete verification of the odd-divisor shift-folding identity for
`(q, N, e, j) = (11, 5, 2, 3)` on `W₀ = ![2, 1, 0, 0, 2]` and `W₁ = ![0, 2, 2, 0, 2]`. -/
theorem shift_fold_example_q11 :
    let W₀ : Fin 5 → ℤ := ![2, 1, 0, 0, 2]
    let W₁ : Fin 5 → ℤ := ![0, 2, 2, 0, 2]
    let WW₀ : Fin 10 → ℤ := vecSelfConcat rfl W₀
    let WW₁ : Fin 10 → ℤ := vecSelfConcat rfl W₁
    (cyclicShiftEquiv ℤ 10 ^ 3) WW₀ = ![0, 0, 2, 2, 1, 0, 0, 2, 2, 1] ∧
      (cyclicShiftEquiv ℤ 10 ^ 5) WW₁ = ![0, 2, 2, 0, 2, 0, 2, 2, 0, 2] ∧
      vecFold (W₀ + (cyclicShiftEquiv ℤ 5 ^ 2) W₁) 5 = ![2, 3, 0, 2, 4] ∧
      (cyclicShiftEquiv ℤ 5 ^ 3) (vecFold (W₀ + (cyclicShiftEquiv ℤ 5 ^ 2) W₁) 5) =
        ![0, 2, 4, 2, 3] ∧
      (∑ r ∈ Finset.range 1,
          ((cyclicShiftEquiv ℤ 10 ^ (3 + 5 * r)) WW₀ +
            (cyclicShiftEquiv ℤ 10 ^ (3 + 2 + 5 * r)) WW₁)) =
        ![0, 2, 4, 2, 3, 0, 2, 4, 2, 3] ∧
      vecRepeat 10 (by decide)
          ((cyclicShiftEquiv ℤ 5 ^ 3) (vecFold (W₀ + (cyclicShiftEquiv ℤ 5 ^ 2) W₁) 5)) =
        ![0, 2, 4, 2, 3, 0, 2, 4, 2, 3] := by
  dsimp only
  have h1 := shift_pow_eq_of_decide (by decide) 3 (vecSelfConcat rfl (![2, 1, 0, 0, 2] : Fin 5 → ℤ))
    ![0, 0, 2, 2, 1, 0, 0, 2, 2, 1] (by decide)
  have h2 := shift_pow_eq_of_decide (by decide) 5 (vecSelfConcat rfl (![0, 2, 2, 0, 2] : Fin 5 → ℤ))
    ![0, 2, 2, 0, 2, 0, 2, 2, 0, 2] (by decide)
  have hW1 := shift_pow_eq_of_decide (by decide) 2
    (![0, 2, 2, 0, 2] : Fin 5 → ℤ) ![0, 2, 0, 2, 2] (by decide)
  have h3 : vecFold ((![2, 1, 0, 0, 2] : Fin 5 → ℤ) +
      (cyclicShiftEquiv ℤ 5 ^ 2) ![0, 2, 2, 0, 2]) 5 = ![2, 3, 0, 2, 4] := by
    rw [vecFold_self, hW1]; decide
  have h4 : (cyclicShiftEquiv ℤ 5 ^ 3) (vecFold ((![2, 1, 0, 0, 2] : Fin 5 → ℤ) +
      (cyclicShiftEquiv ℤ 5 ^ 2) ![0, 2, 2, 0, 2]) 5) = ![0, 2, 4, 2, 3] := by
    rw [h3]
    exact shift_pow_eq_of_decide (by decide) 3 ![2, 3, 0, 2, 4] ![0, 2, 4, 2, 3] (by decide)
  have hsum := sum_cyclicShiftEquiv_pow_odd_vecSelfConcat_add_eq (R := ℤ) (k := 10) (m := 5)
    (N := 5) rfl (by decide) ⟨2, rfl⟩ ⟨2, rfl⟩ 3 2 ![2, 1, 0, 0, 2] ![0, 2, 2, 0, 2]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (hsum.trans (congrArg (vecRepeat 10 _) h4)).trans (by decide)
  · rw [h4]; decide

end ShiftFoldingIdentities

end Papers.arxiv_2506_11349
