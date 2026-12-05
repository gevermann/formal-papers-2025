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

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.ZMod.Units

import Mathlib.Tactic.NormNum

/-!
# Modular Arithmetic Generator Sequences for Hridaya Kolam

This module formalizes Section 2 and Subsection 3.1 of Suvra Kanti Chakraborty and Atanu Manna,
*Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications*
(`arXiv:2507.02874v1`).

## Main declarations

- `Papers.arxiv_2507_02874.modularSeq`: the modular sequence $a_k$ defined by $a_0 = m$ and
  $a_k = (k \cdot n) \bmod m$ for $k \ge 1$.
- `Papers.arxiv_2507_02874.modularSeqEquiv`: when $m > 0$ and $\gcd(m, n) = 1$, $k \mapsto a_k$
  is a bijection from `Fin m` onto `Finset.Icc 1 m`.
- `Papers.arxiv_2507_02874.generatorList` and `Papers.arxiv_2507_02874.closedGeneratorList`:
  the $m$-element generator sequence and the $(m + 1)$-element closed cycle returning to $m$.
- `Papers.arxiv_2507_02874.generatorList_perm_range'`: `generatorList m n` is a permutation of
  `List.range' 1 m` whenever $m > 0$ and $\gcd(m, n) = 1$.
- `Papers.arxiv_2507_02874.remark_traditional_m5_n8`, Table 1 verification lemmas, and
  `Papers.arxiv_2507_02874.errata_table1_m4_n11_n13`.

## Source correspondence

- Section 2 (`1MainTEX.tex`, lines 160–205): definition of $a_k$, residue-system permutation
  property when $\gcd(m, n) = 1$, and Remark 1 on $(m, n) = (5, 8)$.
- Subsection 3.1 (`1MainTEX.tex`, lines 291–347, Table 1): closed cyclic sequences for
  $m \in \{2, 4, 6, 8, 10, 12\}$ and coprime $n \in \{3, 5, 7, 9, 11, 13\}$.

## Formalization Notes

- In Table 1 (`1MainTEX.tex`, lines 318–319), for $m = 4$, the entries $n = 11$ and $n = 13$
  are swapped: since $11 \equiv 3 \pmod 4$ and $13 \equiv 1 \pmod 4$, $(4, 11)$ generates
  `[4, 3, 2, 1, 4]` and $(4, 13)$ generates `[4, 1, 2, 3, 4]` (`errata_table1_m4_n11_n13`).
-/

public section

namespace Papers.arxiv_2507_02874

/-- The modular Kolam sequence $a_k$ for $m$ radial dots per arm and $n$ arms: $a_0 = m$, and
$a_k = (k \cdot n) \bmod m$ for $k \ge 1$. -/
def modularSeq (m n k : ℕ) : ℕ :=
  if k = 0 then m else (k * n) % m

/-- Unfolding lemma for `modularSeq`. -/
lemma modularSeq_def (m n k : ℕ) :
    modularSeq m n k = if k = 0 then m else (k * n) % m := by
  unfold modularSeq
  rfl

/-- Evaluation of `modularSeq` at $k = 0$. -/
@[simp]
theorem modularSeq_zero (m n : ℕ) : modularSeq m n 0 = m := by
  simp [modularSeq_def]

/-- Evaluation of `modularSeq` at $k + 1$. -/
@[simp]
theorem modularSeq_succ (m n k : ℕ) : modularSeq m n (k + 1) = ((k + 1) * n) % m := by
  simp [modularSeq_def]

/-- Evaluation of `modularSeq` at $k \ne 0$. -/
theorem modularSeq_of_ne_zero {m n k : ℕ} (hk : k ≠ 0) :
    modularSeq m n k = (k * n) % m := by
  simp [modularSeq_def, hk]

/-- When $m > 0$ and $\gcd(m, n) = 1$, every term $a_k$ for $0 \le k < m$ lies in $\{1, \dots, m\}$.
In particular, $a_k \ne 0$ for all $k < m$. -/
theorem modularSeq_mem_Icc {m n k : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) (hk : k < m) :
    modularSeq m n k ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc]
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨hm, le_rfl⟩
  · rw [modularSeq_of_ne_zero hk0]
    refine ⟨?_, Nat.le_of_lt (Nat.mod_lt _ hm)⟩
    rw [Nat.one_le_iff_ne_zero]
    intro hmod
    have hdvd : m ∣ k * n := Nat.dvd_of_mod_eq_zero hmod
    have hdvd_k : m ∣ k := hcop.dvd_of_dvd_mul_right hdvd
    exact hk0 (Nat.eq_zero_of_dvd_of_lt hdvd_k hk)

/-- Casting `modularSeq m n k` to `ZMod m` agrees with `(k : ZMod m) * (n : ZMod m)`. -/
theorem natCast_modularSeq_zmod (m n k : ℕ) :
    ((modularSeq m n k : ℕ) : ZMod m) = (k : ZMod m) * (n : ZMod m) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [modularSeq_of_ne_zero hk0, ZMod.natCast_mod, Nat.cast_mul]

/-- For $k < m$, `modularSeq m n (k % m) = modularSeq m n k`. -/
theorem modularSeq_mod_of_lt {m n k : ℕ} (hk : k < m) :
    modularSeq m n (k % m) = modularSeq m n k := by
  rw [Nat.mod_eq_of_lt hk]

/-- When $m > 0$ and $\gcd(m, n) = 1$, `modularSeq m n` is injective on $\{0, 1, \dots, m - 1\}$. -/
theorem modularSeq_injOn {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Set.InjOn (modularSeq m n) {k | k < m} := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro k₁ hk₁ k₂ hk₂ heq
  have hz : ((modularSeq m n k₁ : ℕ) : ZMod m) = ((modularSeq m n k₂ : ℕ) : ZMod m) := by
    rw [heq]
  rw [natCast_modularSeq_zmod, natCast_modularSeq_zmod] at hz
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime n hcop.symm
  have hu : (u : ZMod m) = (n : ZMod m) := ZMod.coe_unitOfCoprime n hcop.symm
  rw [← hu] at hz
  have hzk : (k₁ : ZMod m) = (k₂ : ZMod m) := by
    simpa [mul_assoc] using congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hz
  have hval := congrArg ZMod.val hzk
  rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hval

/-- Section 2 (`1MainTEX.tex`, line 198): when $m > 0$ and $\gcd(m, n) = 1$, $n$ generates
$\mathbb{Z}_m$ additively, so the modular sequence `modularSeq m n` surjects onto `ZMod m` over
`k ∈ Fin m`. -/
theorem modularSeq_surj_zmod {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∀ x : ZMod m, ∃ k : Fin m, ((modularSeq m n k.val : ℕ) : ZMod m) = x := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro x
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime n hcop.symm
  have hu : (u : ZMod m) = (n : ZMod m) := ZMod.coe_unitOfCoprime n hcop.symm
  let y : ZMod m := x * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
  refine ⟨⟨y.val, ZMod.val_lt y⟩, ?_⟩
  rw [natCast_modularSeq_zmod, ZMod.natCast_zmod_val, ← hu]
  simp [y, mul_assoc]

/-- The modular sequence $a_k$ depends on $n$ only through its residue modulo $m$. -/
theorem modularSeq_congr_mod {m n₁ n₂ : ℕ} (h : n₁ % m = n₂ % m) (k : ℕ) :
    modularSeq m n₁ k = modularSeq m n₂ k := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · rw [modularSeq_of_ne_zero hk0, modularSeq_of_ne_zero hk0, Nat.mul_mod, h, ← Nat.mul_mod]

/-- When $m$ is even and $\gcd(m, n) = 1$, the arm count $n$ is necessarily odd (`1MainTEX.tex`,
line 372 prose erratum). -/
theorem odd_of_even_coprime {m n : ℕ} (hm : Even m) (hcop : Nat.Coprime m n) : Odd n := by
  rw [← Nat.not_even_iff_odd]
  intro hn
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  have hdvd : 2 ∣ Nat.gcd (k + k) (l + l) :=
    Nat.dvd_gcd ⟨k, by omega⟩ ⟨l, by omega⟩
  rw [hcop.gcd_eq_one] at hdvd
  omega

/-- When $m > 0$ and $\gcd(m, n) = 1$, $k \mapsto a_k$ defines a bijection between `Fin m` and
the radial dot positions `Finset.Icc 1 m`. -/
noncomputable def modularSeqEquiv {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Fin m ≃ Finset.Icc 1 m :=
  Equiv.ofBijective
    (fun k : Fin m ↦ ⟨modularSeq m n k.val, modularSeq_mem_Icc hm hcop k.isLt⟩)
    (by
      have hinj : Function.Injective
          (fun k : Fin m ↦ (⟨modularSeq m n k.val, modularSeq_mem_Icc hm hcop k.isLt⟩ :
            Finset.Icc 1 m)) := by
        intro k₁ k₂ h
        ext
        exact modularSeq_injOn hm hcop k₁.isLt k₂.isLt (congrArg Subtype.val h)
      refine ⟨hinj, ?_⟩
      have hcard : Fintype.card (Fin m) = Fintype.card (Finset.Icc 1 m) := by
        simp [Fintype.card_fin, Nat.card_Icc]
      exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2)

/-- Evaluation of `modularSeqEquiv`. -/
@[simp]
theorem modularSeqEquiv_apply_val {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) (k : Fin m) :
    (modularSeqEquiv hm hcop k).val = modularSeq m n k.val := by
  unfold modularSeqEquiv
  rfl

/-- The $m$-term modular generator list $[a_0, a_1, \dots, a_{m-1}]$. -/
def generatorList (m n : ℕ) : List ℕ :=
  (List.range m).map (modularSeq m n)

/-- Unfolding lemma for `generatorList`. -/
lemma generatorList_def (m n : ℕ) :
    generatorList m n = (List.range m).map (modularSeq m n) := by
  unfold generatorList
  rfl

/-- The $(m + 1)$-term closed cyclic generator list $[a_0, a_1, \dots, a_{m-1}, m]$ returning to
the initial value $a_0 = m$. -/
def closedGeneratorList (m n : ℕ) : List ℕ :=
  generatorList m n ++ [m]

/-- Unfolding lemma for `closedGeneratorList`. -/
lemma closedGeneratorList_def (m n : ℕ) :
    closedGeneratorList m n = generatorList m n ++ [m] := by
  unfold closedGeneratorList
  rfl

/-- Length of `generatorList m n`. -/
@[simp]
theorem length_generatorList (m n : ℕ) : (generatorList m n).length = m := by
  simp [generatorList_def]

/-- Indexing into `generatorList m n` for $k < m$. -/
@[simp]
theorem getElem_generatorList {m n k : ℕ} (hk : k < (generatorList m n).length) :
    (generatorList m n)[k] = modularSeq m n k := by
  simp [generatorList_def]

/-- Length of `closedGeneratorList m n`. -/
@[simp]
theorem length_closedGeneratorList (m n : ℕ) : (closedGeneratorList m n).length = m + 1 := by
  simp [closedGeneratorList_def]

/-- First element of `closedGeneratorList m n` is $m$. -/
theorem head_closedGeneratorList (m n : ℕ) :
    (closedGeneratorList m n)[0]'(by simp) = m := by
  cases m <;> simp [closedGeneratorList_def, generatorList_def]

/-- Last element of `closedGeneratorList m n` is $m$, closing the loop. -/
theorem last_closedGeneratorList (m n : ℕ) :
    (closedGeneratorList m n)[m]'(by simp) = m := by
  simp [closedGeneratorList_def]

/-- Two arm counts congruent modulo $m$ produce identical closed generator cycles (explaining the
residue-class grouping of $n$ in Table 1, `1MainTEX.tex`, lines 296–347). -/
theorem closedGeneratorList_congr_mod {m n₁ n₂ : ℕ} (h : n₁ % m = n₂ % m) :
    closedGeneratorList m n₁ = closedGeneratorList m n₂ := by
  simp only [closedGeneratorList_def, generatorList_def]
  congr 1
  exact List.map_congr_left fun k _ ↦ modularSeq_congr_mod h k

/-- When $m > 0$ and $\gcd(m, n) = 1$, `generatorList m n` has no duplicate entries. -/
theorem nodup_generatorList {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (generatorList m n).Nodup := by
  rw [generatorList_def, List.nodup_map_iff_inj_on (List.nodup_range)]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [List.mem_range] at hk₁ hk₂
  exact modularSeq_injOn hm hcop hk₁ hk₂ heq

/-- When $m > 0$ and $\gcd(m, n) = 1$, `generatorList m n` is a permutation of
$[1, 2, \dots, m]$. -/
theorem generatorList_perm_range' {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (generatorList m n).Perm (List.range' 1 m) := by
  refine (List.perm_ext_iff_of_nodup (nodup_generatorList hm hcop) List.nodup_range').mpr ?_
  intro x
  rw [List.mem_range']
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hmem := Finset.mem_Icc.mp (modularSeq_mem_Icc hm hcop hk)
    exact ⟨modularSeq m n k - 1, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    let y : Finset.Icc 1 m := ⟨1 + 1 * j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let k : Fin m := (modularSeqEquiv hm hcop).symm y
    have hk_eq : modularSeq m n k.val = 1 + 1 * j :=
      congrArg Subtype.val ((modularSeqEquiv hm hcop).apply_symm_apply y)
    rw [generatorList_def]
    exact List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, hk_eq⟩

/-! ### Section 2 Example & Remark 1 -/

/-- Section 2 (`1MainTEX.tex`, line 170): for $(m, n) = (5, 8)$, the generator sequence is
`[5, 3, 1, 4, 2]`. -/
theorem example_m5_n8 : generatorList 5 8 = [5, 3, 1, 4, 2] := by
  decide

/-- Remark 1 (`1MainTEX.tex`, lines 200–205): reversing the orientation of the closed cycle
`[5, 3, 1, 4, 2]` and rotating to start at $1$ yields the traditional clockwise Hridaya Kolam
sequence `[1, 3, 5, 2, 4]`. -/
theorem remark_traditional_m5_n8 :
    ((generatorList 5 8).reverse).rotate 2 = [1, 3, 5, 2, 4] := by
  decide

/-! ### Subsection 3.1 (Table 1): Closed Cyclic Sequences for Even $m$ -/

/-- Table 1 (`1MainTEX.tex`, line 316): $m = 2$, $n \in \{3, 5, 7, 9, 11, 13\}$. -/
theorem table1_m2 :
    ∀ n ∈ ([3, 5, 7, 9, 11, 13] : List ℕ),
      closedGeneratorList 2 n = [2, 1, 2] := by
  decide

/-- Table 1 (`1MainTEX.tex`, lines 318–319, corrected for $n = 11, 13$): $m = 4$,
$n \in \{3, 7, 11\}$ and $n \in \{5, 9, 13\}$. -/
theorem table1_m4 :
    (∀ n ∈ ([3, 7, 11] : List ℕ), closedGeneratorList 4 n = [4, 3, 2, 1, 4]) ∧
    (∀ n ∈ ([5, 9, 13] : List ℕ), closedGeneratorList 4 n = [4, 1, 2, 3, 4]) := by
  decide

/-- Counterexample to Table 1 (`1MainTEX.tex`, lines 318–319): for $m = 4$, $n = 11$ yields
`[4, 3, 2, 1, 4]` rather than `[4, 1, 2, 3, 4]`, and $n = 13$ yields `[4, 1, 2, 3, 4]` rather
than `[4, 3, 2, 1, 4]`. -/
theorem errata_table1_m4_n11_n13 :
    closedGeneratorList 4 11 ≠ [4, 1, 2, 3, 4] ∧
    closedGeneratorList 4 13 ≠ [4, 3, 2, 1, 4] := by
  decide

/-- Table 1 (`1MainTEX.tex`, lines 325–326): $m = 6$, $n \in \{5, 11\}$ and
$n \in \{7, 13\}$. -/
theorem table1_m6 :
    (∀ n ∈ ([5, 11] : List ℕ), closedGeneratorList 6 n = [6, 5, 4, 3, 2, 1, 6]) ∧
    (∀ n ∈ ([7, 13] : List ℕ), closedGeneratorList 6 n = [6, 1, 2, 3, 4, 5, 6]) := by
  decide

/-- Table 1 (`1MainTEX.tex`, lines 330–333): $m = 8$, $n \in \{3, 5, 7, 9, 11, 13\}$. -/
theorem table1_m8 :
    (∀ n ∈ ([3, 11] : List ℕ),
      closedGeneratorList 8 n = [8, 3, 6, 1, 4, 7, 2, 5, 8]) ∧
    (∀ n ∈ ([5, 13] : List ℕ),
      closedGeneratorList 8 n = [8, 5, 2, 7, 4, 1, 6, 3, 8]) ∧
    closedGeneratorList 8 7 = [8, 7, 6, 5, 4, 3, 2, 1, 8] ∧
    closedGeneratorList 8 9 = [8, 1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

/-- Table 1 (`1MainTEX.tex`, lines 337–340): $m = 10$, $n \in \{3, 7, 9, 11, 13\}$. -/
theorem table1_m10 :
    (∀ n ∈ ([3, 13] : List ℕ),
      closedGeneratorList 10 n = [10, 3, 6, 9, 2, 5, 8, 1, 4, 7, 10]) ∧
    closedGeneratorList 10 7 = [10, 7, 4, 1, 8, 5, 2, 9, 6, 3, 10] ∧
    closedGeneratorList 10 9 = [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 10] ∧
    closedGeneratorList 10 11 = [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
  decide

/-- Table 1 (`1MainTEX.tex`, lines 343–346): $m = 12$, $n \in \{5, 7, 11, 13\}$. -/
theorem table1_m12 :
    closedGeneratorList 12 5 = [12, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7, 12] ∧
    closedGeneratorList 12 7 = [12, 7, 2, 9, 4, 11, 6, 1, 8, 3, 10, 5, 12] ∧
    closedGeneratorList 12 11 = [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12] ∧
    closedGeneratorList 12 13 = [12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
  decide

end Papers.arxiv_2507_02874
