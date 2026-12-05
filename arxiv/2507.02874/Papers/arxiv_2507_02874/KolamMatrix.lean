module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvra Kanti Chakraborty, Atanu Manna,
   "Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications",
   arXiv:2507.02874 (v1), https://arxiv.org/abs/2507.02874v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2507_02874.ModularSequence

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The $m \times n$ Radial-Arm Kolam Matrix

This module formalizes Section 3 (lines 214–288) of Suvra Kanti Chakraborty and Atanu Manna,
*Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications*
(`arXiv:2507.02874v1`).

## Main declarations

- `Papers.arxiv_2507_02874.kolamMatrix`: the $m \times n$ matrix populated row-wise by repeating
  the $m$-term modular generator sequence $n$ times, with entry $(r, c)$ equal to
  $a_{(r n + c) \bmod m}$.
- `Papers.arxiv_2507_02874.kolamMatrix_succ_row`: row-advance identity relating row $r + 1$ to
  a shift by $n$ steps along the $m$-periodic generator sequence.
- `Papers.arxiv_2507_02874.kolamMatrixColEquiv`: each column (radial arm) $c$ is a bijection
  from `Fin m` onto `Finset.Icc 1 m`.
- `Papers.arxiv_2507_02874.kolamMatrixEntryEquiv`: `(r, c) ↦ (kolamMatrix m n r c, c)` is a
  bijection from `Fin m × Fin n` onto `Finset.Icc 1 m × Fin n`.
- `Papers.arxiv_2507_02874.kolamMatrix_even_odd_arms`: when $m$ is even and $\gcd(m, n) = 1$,
  the radial arm count $n$ is odd and positive.
- `Papers.arxiv_2507_02874.kolamMatrix_overflow_of_lt` and
  `Papers.arxiv_2507_02874.kolamMatrix_repeat_in_row0_of_lt`: exact row-wrapping behavior for
  $n < m$ and $m < n$.
- `Papers.arxiv_2507_02874.example1_m4_n3`, `Papers.arxiv_2507_02874.example2_m4_n5`,
  `Papers.arxiv_2507_02874.errata_row_not_perm_succ`,
  `Papers.arxiv_2507_02874.errata_row_not_cyclic_shift_m4_n3`, and
  `Papers.arxiv_2507_02874.errata_row_not_cyclic_shift_m4_n5`.

## Source correspondence

- Section 3 (`1MainTEX.tex`, lines 218–231, 284–287): construction and properties of the
  $m \times n$ Kolam matrix.
- Example 1 (`1MainTEX.tex`, lines 234–250): $(m, n) = (4, 3)$ matrix.
- Example 2 (`1MainTEX.tex`, lines 259–275): $(m, n) = (4, 5)$ matrix.

## Formalization Notes

- Row-wrapping cases in Section 3 (`1MainTEX.tex`, lines 221–222): the paper swaps the $m > n$ and
  $m < n$ descriptions. Since each row has length $n$ and the generator sequence has length $m$,
  when $m > n > 0$ a single copy overflows row $0$ into row $1$ (`kolamMatrix_overflow_of_lt`),
  whereas when $0 < m < n$ a single copy does not fill row $0$ and the second copy begins inside
  row $0$ at column $m$ (`kolamMatrix_repeat_in_row0_of_lt`).
- Property 1 of Section 3 (`1MainTEX.tex`, line 228) states that "Each row is a cyclic right-shift
  of the previous row." In fact, for every $m > 1$ with $\gcd(m, n) = 1$ and every $r + 1 < m$,
  row $r$ and row $r + 1$ are never permutations (and hence never cyclic shifts) of each other
  (`errata_row_not_perm_succ`; concrete instances for Examples 1 and 2 are proved in
  `errata_row_not_cyclic_shift_m4_n3` and `errata_row_not_cyclic_shift_m4_n5`). Rather, each row
  advances by $n$ positions in the underlying $m$-periodic generator sequence
  (`kolamMatrix_succ_row`).
-/

public section

namespace Papers.arxiv_2507_02874

/-- The $m \times n$ Kolam matrix constructed row-wise by repeating the $m$-term modular generator
sequence $n$ times: entry $(r, c)$ is $a_{(r \cdot n + c) \bmod m}$. -/
def kolamMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun r c ↦ modularSeq m n ((r.val * n + c.val) % m)

/-- Unfolding lemma for `kolamMatrix`. -/
lemma kolamMatrix_def (m n : ℕ) :
    kolamMatrix m n = Matrix.of fun r c ↦ modularSeq m n ((r.val * n + c.val) % m) := by
  unfold kolamMatrix
  rfl

/-- Entry evaluation of `kolamMatrix`. -/
@[simp]
theorem kolamMatrix_apply (m n : ℕ) (r : Fin m) (c : Fin n) :
    kolamMatrix m n r c = modularSeq m n ((r.val * n + c.val) % m) := by
  simp [kolamMatrix_def]

/-- Advancing from row $r$ to row $r + 1$ shifts the modular index in the generator sequence by
$n \pmod m$. -/
theorem kolamMatrix_succ_row {m n : ℕ} (r : Fin m) (hr : r.val + 1 < m) (c : Fin n) :
    kolamMatrix m n ⟨r.val + 1, hr⟩ c = modularSeq m n ((r.val * n + c.val + n) % m) := by
  simp only [kolamMatrix_apply]
  congr 2
  ring

/-- Every entry of `kolamMatrix m n` lies in $\{1, \dots, m\}$ when $m > 0$ and $\gcd(m, n) = 1$. -/
theorem kolamMatrix_mem_Icc {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    (r : Fin m) (c : Fin n) :
    kolamMatrix m n r c ∈ Finset.Icc 1 m := by
  rw [kolamMatrix_apply]
  exact modularSeq_mem_Icc hm hcop (Nat.mod_lt _ hm)

/-- Property 2: for every radial arm (column) $c$, the column map $r \mapsto M_{r, c}$ is a
bijection from `Fin m` onto `Finset.Icc 1 m`. -/
noncomputable def kolamMatrixColEquiv {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    (c : Fin n) : Fin m ≃ Finset.Icc 1 m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine Equiv.ofBijective
    (fun r : Fin m ↦ ⟨kolamMatrix m n r c, kolamMatrix_mem_Icc hm hcop r c⟩) ?_
  have hinj : Function.Injective
      (fun r : Fin m ↦ (⟨kolamMatrix m n r c, kolamMatrix_mem_Icc hm hcop r c⟩ :
        Finset.Icc 1 m)) := by
    intro r₁ r₂ h
    have heq : modularSeq m n ((r₁.val * n + c.val) % m) =
        modularSeq m n ((r₂.val * n + c.val) % m) := by
      simpa [kolamMatrix_apply] using congrArg Subtype.val h
    have hidx : (r₁.val * n + c.val) % m = (r₂.val * n + c.val) % m :=
      modularSeq_injOn hm hcop (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) heq
    have hz : ((r₁.val * n + c.val : ℕ) : ZMod m) = ((r₂.val * n + c.val : ℕ) : ZMod m) := by
      simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod m) hidx
    push_cast at hz
    have hmul : (r₁.val : ZMod m) * (n : ZMod m) = (r₂.val : ZMod m) * (n : ZMod m) :=
      add_right_cancel hz
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime n hcop.symm
    have hu : (u : ZMod m) = (n : ZMod m) := ZMod.coe_unitOfCoprime n hcop.symm
    rw [← hu] at hmul
    have hr_z : (r₁.val : ZMod m) = (r₂.val : ZMod m) := by
      simpa [mul_assoc] using congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hmul
    have hr_val := congrArg ZMod.val hr_z
    rw [ZMod.val_natCast_of_lt r₁.isLt, ZMod.val_natCast_of_lt r₂.isLt] at hr_val
    exact Fin.ext hr_val
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin m) = Fintype.card (Finset.Icc 1 m) := by
    simp [Fintype.card_fin, Nat.card_Icc]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2

/-- Evaluation of `kolamMatrixColEquiv`. -/
@[simp]
theorem kolamMatrixColEquiv_apply_val {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    (c : Fin n) (r : Fin m) :
    (kolamMatrixColEquiv hm hcop c r).val = kolamMatrix m n r c := by
  unfold kolamMatrixColEquiv
  rfl

/-- Property 3: all $m \cdot n$ matrix positions are filled uniquely without overlap across radial
arms, yielding a bijection $(r, c) \mapsto (M_{r, c}, c)$ from `Fin m × Fin n` onto
`Finset.Icc 1 m × Fin n`. -/
noncomputable def kolamMatrixEntryEquiv {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Fin m × Fin n ≃ Finset.Icc 1 m × Fin n where
  toFun p := (kolamMatrixColEquiv hm hcop p.2 p.1, p.2)
  invFun q := ((kolamMatrixColEquiv hm hcop q.2).symm q.1, q.2)
  left_inv p := by
    ext <;> simp
  right_inv q := by
    ext <;> simp

/-- Evaluation of `kolamMatrixEntryEquiv`. -/
@[simp]
theorem kolamMatrixEntryEquiv_apply {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    (p : Fin m × Fin n) :
    kolamMatrixEntryEquiv hm hcop p =
      (⟨kolamMatrix m n p.1 p.2, kolamMatrix_mem_Icc hm hcop p.1 p.2⟩, p.2) := by
  unfold kolamMatrixEntryEquiv
  rfl

/-- When the number of dots per arm $m$ is even and $\gcd(m, n) = 1$, the number of radial arms
$n$ is odd and strictly positive. -/
theorem kolamMatrix_even_odd_arms {m n : ℕ} (hm : Even m) (hcop : Nat.Coprime m n) :
    Odd n ∧ 0 < n := by
  obtain ⟨k, hk⟩ := odd_of_even_coprime hm hcop
  exact ⟨⟨k, hk⟩, by omega⟩

/-! ### Row-Wrapping Behavior and Errata Counterexamples -/

/-- When $m > n > 0$, a single $m$-term generator sequence overflows row $0$ into row $1$:
entry $(1, 0)$ is the $(n + 1)$-th term $a_n$ of the first copy, not the start of a new copy. -/
theorem kolamMatrix_overflow_of_lt {m n : ℕ} (hn : 0 < n) (hlt : n < m) :
    kolamMatrix m n ⟨1, by omega⟩ ⟨0, hn⟩ = modularSeq m n n := by
  simp only [kolamMatrix_apply, one_mul, add_zero, Nat.mod_eq_of_lt hlt]

/-- When $0 < m < n$, a single $m$-term generator sequence does not fill row $0$, and the second
copy begins inside row $0$ at column $m$ with entry $a_0 = m$. -/
theorem kolamMatrix_repeat_in_row0_of_lt {m n : ℕ} (hm : 0 < m) (hlt : m < n) :
    kolamMatrix m n ⟨0, hm⟩ ⟨m, hlt⟩ = modularSeq m n 0 := by
  simp only [kolamMatrix_apply, zero_mul, zero_add, Nat.mod_self]

private lemma count_ofFn_eq_card_filter {n : ℕ} (g : Fin n → ℕ) (x : ℕ) :
    (List.ofFn g).count x = (Finset.univ.filter fun c : Fin n ↦ g c = x).card := by
  rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  change ((List.finRange n).filter (fun c ↦ decide (g c = x))).length = _
  rw [Finset.card_def, Fin.univ_def]
  simp [Finset.filter]

/-- General disproof of Property 1: whenever $m > 1$ and $\gcd(m, n) = 1$, consecutive rows $r$
and $r + 1$ of `kolamMatrix m n` are never permutations (and hence never cyclic shifts) of each
other. -/
theorem errata_row_not_perm_succ {m n : ℕ} (hm : 1 < m)
    (hcop : Nat.Coprime m n) (r : Fin m) (hr : r.val + 1 < m) :
    ¬ (List.ofFn fun c : Fin n ↦ kolamMatrix m n r c).Perm
      (List.ofFn fun c : Fin n ↦ kolamMatrix m n ⟨r.val + 1, hr⟩ c) := by
  intro hperm
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let f : ZMod m → ℕ := fun z ↦
    (Finset.univ.filter fun c : Fin n ↦ ((r.val * n + c.val : ℕ) : ZMod m) = z).card
  have hcount_r : ∀ z : ZMod m,
      (List.ofFn fun c : Fin n ↦ kolamMatrix m n r c).count (modularSeq m n z.val) = f z := by
    intro z
    rw [count_ofFn_eq_card_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kolamMatrix_apply]
    constructor
    · intro h
      have hidx : (r.val * n + c.val) % m = z.val :=
        modularSeq_injOn hm0 hcop (Nat.mod_lt _ hm0) (ZMod.val_lt z) h
      have hz := congrArg (Nat.cast : ℕ → ZMod m) hidx
      simpa [ZMod.natCast_mod, ZMod.natCast_zmod_val] using hz
    · intro hz
      have hidx := congrArg ZMod.val hz
      rw [ZMod.val_natCast] at hidx
      rw [hidx]
  have hcount_succ : ∀ z : ZMod m,
      (List.ofFn fun c : Fin n ↦ kolamMatrix m n ⟨r.val + 1, hr⟩ c).count
        (modularSeq m n z.val) = f (z - (n : ZMod m)) := by
    intro z
    rw [count_ofFn_eq_card_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kolamMatrix_apply]
    constructor
    · intro h
      have hidx : ((r.val + 1) * n + c.val) % m = z.val :=
        modularSeq_injOn hm0 hcop (Nat.mod_lt _ hm0) (ZMod.val_lt z) h
      have hz : (((r.val + 1) * n + c.val : ℕ) : ZMod m) = z := by
        simpa [ZMod.natCast_mod, ZMod.natCast_zmod_val] using
          congrArg (Nat.cast : ℕ → ZMod m) hidx
      have hadd : ((r.val * n + c.val : ℕ) : ZMod m) + (n : ZMod m) = z := by
        simpa [add_mul, add_assoc, add_comm, add_left_comm] using hz
      exact eq_sub_of_add_eq hadd
    · intro hz
      have hadd : ((r.val * n + c.val : ℕ) : ZMod m) + (n : ZMod m) = z :=
        add_eq_of_eq_sub hz
      have hz' : (((r.val + 1) * n + c.val : ℕ) : ZMod m) = z := by
        simpa [add_mul, add_assoc, add_comm, add_left_comm] using hadd
      have hidx := congrArg ZMod.val hz'
      rw [ZMod.val_natCast] at hidx
      rw [hidx]
  have hshift : ∀ z : ZMod m, f (z + (n : ZMod m)) = f z := by
    intro z
    have hEq := hperm.count_eq (modularSeq m n (z + (n : ZMod m)).val)
    rw [hcount_r, hcount_succ, add_sub_cancel_right] at hEq
    exact hEq
  have hmul : ∀ k : ℕ, f ((k : ZMod m) * (n : ZMod m)) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hshift, ih]
  have hconst : ∀ z : ZMod m, f z = f 0 := by
    intro z
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime n hcop.symm
    have hu : (u : ZMod m) = (n : ZMod m) := ZMod.coe_unitOfCoprime n hcop.symm
    let y : ZMod m := z * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
    have hy : (y.val : ZMod m) * (n : ZMod m) = z := by
      rw [ZMod.natCast_zmod_val, ← hu]
      simp [y, mul_assoc]
    rw [← hy]
    exact hmul y.val
  have hsum_const : ∑ z : ZMod m, f z = m * f 0 := by
    simp [hconst, ZMod.card]
  have hsum_card : ∑ z : ZMod m, f z = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun c : Fin n ↦ ((r.val * n + c.val : ℕ) : ZMod m))
      (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (ZMod m)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [f] using hfib.symm
  have hdvd : m ∣ n := ⟨f 0, by omega⟩
  have hgcd : m ∣ Nat.gcd m n := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.gcd_eq_one] at hgcd
  have : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hgcd
  omega

/-! ### Section 3 Examples and Concrete Counterexamples -/

/-- Example 1: for $(m, n) = (4, 3)$, the generator sequence is `[4, 3, 2, 1]` and the $4 \times 3$
matrix has rows `[4, 3, 2]`, `[1, 4, 3]`, `[2, 1, 4]`, `[3, 2, 1]`. -/
theorem example1_m4_n3 :
    generatorList 4 3 = [4, 3, 2, 1] ∧
    (List.ofFn fun c : Fin 3 ↦ kolamMatrix 4 3 0 c) = [4, 3, 2] ∧
    (List.ofFn fun c : Fin 3 ↦ kolamMatrix 4 3 1 c) = [1, 4, 3] ∧
    (List.ofFn fun c : Fin 3 ↦ kolamMatrix 4 3 2 c) = [2, 1, 4] ∧
    (List.ofFn fun c : Fin 3 ↦ kolamMatrix 4 3 3 c) = [3, 2, 1] := by
  simp [generatorList_def, List.range_succ, modularSeq_def, kolamMatrix_apply]

/-- Example 2: for $(m, n) = (4, 5)$, the generator sequence is `[4, 1, 2, 3]` and the $4 \times 5$
matrix has rows `[4, 1, 2, 3, 4]`, `[1, 2, 3, 4, 1]`, `[2, 3, 4, 1, 2]`, `[3, 4, 1, 2, 3]`. -/
theorem example2_m4_n5 :
    generatorList 4 5 = [4, 1, 2, 3] ∧
    (List.ofFn fun c : Fin 5 ↦ kolamMatrix 4 5 0 c) = [4, 1, 2, 3, 4] ∧
    (List.ofFn fun c : Fin 5 ↦ kolamMatrix 4 5 1 c) = [1, 2, 3, 4, 1] ∧
    (List.ofFn fun c : Fin 5 ↦ kolamMatrix 4 5 2 c) = [2, 3, 4, 1, 2] ∧
    (List.ofFn fun c : Fin 5 ↦ kolamMatrix 4 5 3 c) = [3, 4, 1, 2, 3] := by
  simp [generatorList_def, List.range_succ, modularSeq_def, kolamMatrix_apply]

/-- Counterexample to Property 1 for Example 1: with even $m = 4$ and coprime $n = 3$, row $0$
(`[4, 3, 2]`) and row $1$ (`[1, 4, 3]`) are not permutations (and hence not cyclic shifts) of
each other. -/
theorem errata_row_not_cyclic_shift_m4_n3 :
    Even 4 ∧ Nat.Coprime 4 3 ∧
    ¬ (List.ofFn fun c : Fin 3 ↦ kolamMatrix 4 3 0 c).Perm
      (List.ofFn fun c : Fin 3 ↦ kolamMatrix 4 3 1 c) := by
  simp only [kolamMatrix_apply, modularSeq_def]
  decide

/-- Counterexample to Property 1 for Example 2: with even $m = 4$ and coprime $n = 5$, row $0$
(`[4, 1, 2, 3, 4]`) and row $1$ (`[1, 2, 3, 4, 1]`) are not permutations (and hence not cyclic
shifts) of each other. -/
theorem errata_row_not_cyclic_shift_m4_n5 :
    Even 4 ∧ Nat.Coprime 4 5 ∧
    ¬ (List.ofFn fun c : Fin 5 ↦ kolamMatrix 4 5 0 c).Perm
      (List.ofFn fun c : Fin 5 ↦ kolamMatrix 4 5 1 c) := by
  simp only [kolamMatrix_apply, modularSeq_def]
  decide

end Papers.arxiv_2507_02874
