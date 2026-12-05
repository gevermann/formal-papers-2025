module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "On a family of sums of
   powers of the floor function and their links with generalized Dedekind sums",
   arXiv:2507.11666v1, https://arxiv.org/abs/2507.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2507_11666.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floor-Power Sums in Terms of Zagier Generalized Dedekind Sums

This module formalizes Section 5 of Steven Brown, *"On a family of sums of powers of the floor
function and their links with generalized Dedekind sums"* (`arXiv:2507.11666v1`), proved under
standard Lean axioms.

For positive coprime integers $a$ and $b$ and any exponent $r \in \mathbb{N}$ (extending the source
statement from $r > 0$ to all $r \ge 0$), we express the floor-power sum $\mathbf{S}_r(b, a)$ as a
trinomial linear combination of Zagier higher Dedekind sums
$\delta(b; 1, \dots, 1, a, \dots, a)$. Combining this representation with the odd-length vanishing
property $\delta(b; a_1, \dots, a_n) = 0$ for odd $n$ and the empty-tuple evaluation
$\delta(b; \emptyset) = (b - 1) / b$ yields an independent proof of the closed form
$\mathbf{S}_1(b, a) = (a - 1)(b - 1) / 2$.

## Main declarations

- `Papers.arxiv_2507_11666.genDedekindSum_perm`,
  `Papers.arxiv_2507_11666.genDedekindSum_eq_zero_of_odd`,
  `Papers.arxiv_2507_11666.genDedekindSum_nil`,
  `Papers.arxiv_2507_11666.genDedekindSum_pair_one_eq_dedekindSum`:
  permutation invariance, odd-length vanishing, empty-tuple evaluation, and degree-two link with
  classical Dedekind sums for Zagier generalized Dedekind sums.
- `Papers.arxiv_2507_11666.genDedekindSum_replicate_append`,
  `Papers.arxiv_2507_11666.genDedekindSum_replicate_append_eq_zero_of_odd`:
  product specialization of $\delta(b; 1, \dots, 1, a, \dots, a)$ and its odd-weight vanishing.
- `Papers.arxiv_2507_11666.floorPowerSum_eq_sum_genDedekindSum`,
  `Papers.arxiv_2507_11666.floorPowerSum_eq_triple_sum_genDedekindSum`:
  trinomial expansion of $\mathbf{S}_r(b, a)$ in terms of generalized Dedekind sums, stated both
  over `Finset.piAntidiag` and over explicit triples $(u, v, w)$ with $u + v + w = r$.
- `Papers.arxiv_2507_11666.floorPowerSum_zero_eq_genDedekindSum_nil`,
  `Papers.arxiv_2507_11666.floorPowerSum_one_eq_genDedekindSum_nil`,
  `Papers.arxiv_2507_11666.floorPowerSum_one_coprime_via_genDedekindSum`:
  specializations at $r = 0$ and $r = 1$, recovering $\mathbf{S}_1(b, a) = (a - 1)(b - 1) / 2$
  directly from the generalized Dedekind sum expansion.

## Source correspondence

- `submissionArxiv20250715.tex`:
  - Section 5, Proposition 5 (`prop:Srba_rel_Dedekind_sums`, `eq:Srba_rel_Dedekind_sums`,
    lines 541–556): `genDedekindSum_replicate_append`, `floorPowerSum_eq_sum_genDedekindSum`,
    `floorPowerSum_eq_triple_sum_genDedekindSum` (proved for all $r \in \mathbb{N}$).
  - Section 5, odd-length vanishing and $\mathbf{S}_1(b, a)$ derivation (lines 558–576):
    `genDedekindSum_eq_zero_of_odd`, `genDedekindSum_nil`,
    `floorPowerSum_one_eq_genDedekindSum_nil`, `floorPowerSum_one_coprime_via_genDedekindSum`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_11666

/-! ### Structural properties of Zagier generalized Dedekind sums -/

/-- At modulus $b = 0$, the summation range $[1, 0)$ is empty, so `genDedekindSum 0 as = 0`. -/
@[simp] theorem genDedekindSum_zero_left (as : List ℕ) : genDedekindSum 0 as = 0 := by
  rw [genDedekindSum_def]
  simp

/-- At modulus $b = 1$, the summation range $[1, 1)$ is empty, so `genDedekindSum 1 as = 0`. -/
@[simp] theorem genDedekindSum_one_left (as : List ℕ) : genDedekindSum 1 as = 0 := by
  rw [genDedekindSum_def]
  simp

/-- Zagier's generalized Dedekind sum $\delta(b; a_1, \dots, a_n)$ is invariant under any
permutation of the parameter list $(a_1, \dots, a_n)$. -/
theorem genDedekindSum_perm {b : ℕ} {as₁ as₂ : List ℕ} (h : as₁.Perm as₂) :
    genDedekindSum b as₁ = genDedekindSum b as₂ := by
  rw [genDedekindSum_def, genDedekindSum_def, h.length_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (h.map fun c : ℕ ↦ Real.periodicBernoulli 1 (((k : ℝ) * (c : ℝ)) / (b : ℝ))).prod_eq

private lemma list_map_neg_prod {α : Type*} (f : α → ℝ) (l : List α) :
    (l.map fun x ↦ -f x).prod = (-1 : ℝ) ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    ring

/-- Whenever the parameter list `as` has odd length, Zagier's generalized Dedekind sum
$\delta(b; a_1, \dots, a_n)$ vanishes because reversing $k \mapsto b - k$ negates every periodic
Bernoulli factor in the product. -/
theorem genDedekindSum_eq_zero_of_odd {b : ℕ} {as : List ℕ} (hodd : Odd as.length) :
    genDedekindSum b as = 0 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact genDedekindSum_zero_left as
  · have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hpow_odd : (-1 : ℝ) ^ as.length = -1 := by
      rcases hodd with ⟨m, hm⟩
      rw [hm, pow_add, pow_mul]
      norm_num
    let P : ℕ → ℝ := fun k ↦
      (as.map fun c : ℕ ↦ Real.periodicBernoulli 1 (((k : ℝ) * (c : ℝ)) / (b : ℝ))).prod
    have hrefl_term : ∀ k ∈ Finset.Ico 1 b, P (b - k) = -P k := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨_, hk2⟩
      have hmap :
          (as.map fun c : ℕ ↦
              Real.periodicBernoulli 1 ((((b - k : ℕ) : ℝ) * (c : ℝ)) / (b : ℝ))) =
            as.map fun c : ℕ ↦ -Real.periodicBernoulli 1 (((k : ℝ) * (c : ℝ)) / (b : ℝ)) := by
        refine List.map_congr_left fun c _ ↦ ?_
        have harg :
            (((b - k : ℕ) : ℝ) * (c : ℝ)) / (b : ℝ) =
              -(((k : ℝ) * (c : ℝ)) / (b : ℝ)) + ((c : ℤ) : ℝ) := by
          rw [Nat.cast_sub hk2.le]
          push_cast
          field_simp [hbR]
          ring
        rw [harg, Real.periodicBernoulli_add_intCast 1, Real.periodicBernoulli_neg 1]
        ring
      change (as.map fun c : ℕ ↦
        Real.periodicBernoulli 1 ((((b - k : ℕ) : ℝ) * (c : ℝ)) / (b : ℝ))).prod = -P k
      rw [hmap, list_map_neg_prod, hpow_odd]
      ring
    have hrefl_sum : ∑ k ∈ Finset.Ico 1 b, P (b - k) = ∑ k ∈ Finset.Ico 1 b, P k := by
      refine Finset.sum_bij (fun k _ ↦ b - k)
        (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Ico] at hk ⊢; omega
      · rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · rw [Finset.mem_Ico] at hk
        exact ⟨b - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have hneg_sum : ∑ k ∈ Finset.Ico 1 b, P (b - k) = -∑ k ∈ Finset.Ico 1 b, P k := by
      rw [Finset.sum_congr rfl hrefl_term, Finset.sum_neg_distrib]
    have hsum_zero : ∑ k ∈ Finset.Ico 1 b, P k = 0 := by linarith
    rw [genDedekindSum_def]
    change (2 : ℝ) ^ as.length * (b : ℝ) ^ ((as.length : ℤ) - 1) *
      (∑ k ∈ Finset.Ico 1 b, P k) = 0
    rw [hsum_zero, mul_zero]

/-- On a singleton parameter list `[a]`, Zagier's generalized Dedekind sum vanishes. -/
@[simp] theorem genDedekindSum_singleton (b a : ℕ) : genDedekindSum b [a] = 0 :=
  genDedekindSum_eq_zero_of_odd ⟨0, rfl⟩

/-- For any positive integer $b$, Zagier's generalized Dedekind sum on the empty tuple evaluates to
$\delta(b; \emptyset) = (b - 1) / b$. -/
theorem genDedekindSum_nil {b : ℕ} (hb : 0 < b) :
    genDedekindSum b [] = ((b : ℝ) - 1) / (b : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [genDedekindSum_def]
  simp only [List.length_nil, pow_zero, Nat.cast_zero, zero_sub, zpow_neg, zpow_one,
    one_mul, List.map_nil, List.prod_nil, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hb]
  push_cast
  field_simp [hbR]

/-- For $0 < b$ and any $a \in \mathbb{N}$, the two-parameter generalized Dedekind sum
$\delta(b; 1, a)$ equals $4 b \, s(a, b)$ in terms of the classical Dedekind sum
`GaussSum.dedekindSum`. -/
theorem genDedekindSum_pair_one_eq_dedekindSum {b : ℕ} (hb : 0 < b) (a : ℕ) :
    genDedekindSum b [1, a] = 4 * (b : ℝ) * (GaussSum.dedekindSum (a : ℤ) (b : ℤ) : ℝ) := by
  rw [genDedekindSum_def, dedekindSum_cast_eq_sum_Ico (b := a) hb]
  have hpre :
      (2 : ℝ) ^ ([1, a] : List ℕ).length * (b : ℝ) ^ ((([1, a] : List ℕ).length : ℤ) - 1) =
        4 * (b : ℝ) := by
    norm_num
  rw [hpre]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.cast_one, mul_one]
  ring

/-- Product formula for Zagier's generalized Dedekind sum on the replicated tuple consisting of
$u$ copies of $1$ followed by $v$ copies of $a$. -/
theorem genDedekindSum_replicate_append (b u v a : ℕ) :
    genDedekindSum b (List.replicate u 1 ++ List.replicate v a) =
      (2 : ℝ) ^ (u + v) * (b : ℝ) ^ (((u + v : ℕ) : ℤ) - 1) *
        ∑ k ∈ Finset.Ico 1 b,
          Real.periodicBernoulli 1 ((k : ℝ) / (b : ℝ)) ^ u *
            Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ v := by
  rw [genDedekindSum_def]
  simp only [List.length_append, List.length_replicate, List.map_append, List.map_replicate,
    List.prod_append, List.prod_replicate, Nat.cast_one, mul_one]

/-- When $u + v$ is odd, the generalized Dedekind sum on $u$ copies of $1$ and $v$ copies of $a$
vanishes. -/
theorem genDedekindSum_replicate_append_eq_zero_of_odd (b : ℕ) {u v : ℕ} (a : ℕ)
    (hodd : Odd (u + v)) :
    genDedekindSum b (List.replicate u 1 ++ List.replicate v a) = 0 := by
  refine genDedekindSum_eq_zero_of_odd ?_
  simpa [List.length_append, List.length_replicate] using hodd

/-! ### Trinomial expansion of $\mathbf{S}_r(b, a)$ via generalized Dedekind sums -/

private lemma floor_div_eq_periodicBernoulli_linear {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hk : k ∈ Finset.Ico 1 b) :
    (⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ : ℝ) =
      (a : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) / (b : ℝ)) +
        (-1 : ℝ) * Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ)) +
        ((a : ℝ) - 1) / 2 := by
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbR : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hkb_pos : (0 : ℝ) < (k : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr hk1) hb_pos
  have hkb_lt : (k : ℝ) / (b : ℝ) < 1 := (div_lt_one hb_pos).mpr (Nat.cast_lt.mpr hk2)
  have hkb_fr : Int.fract ((k : ℝ) / (b : ℝ)) = (k : ℝ) / (b : ℝ) :=
    Int.fract_eq_self.mpr ⟨hkb_pos.le, hkb_lt⟩
  have hkb_ne : Int.fract ((k : ℝ) / (b : ℝ)) ≠ 0 := by rw [hkb_fr]; exact hkb_pos.ne'
  have hkab_notInt : ((k : ℝ) * (a : ℝ)) / (b : ℝ) ∉ Set.range Int.cast := by
    rintro ⟨z, hz⟩
    have hposR : (0 : ℝ) < ((k : ℝ) * (a : ℝ)) / (b : ℝ) :=
      div_pos (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr ha)) hb_pos
    have hz_pos : 0 < z := Int.cast_pos.mp (hz.symm ▸ hposR)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz_pos.le
    have h := congrArg (· * (b : ℝ)) hz
    rw [div_mul_cancel₀ _ hbR] at h
    have hmulN : m * b = k * a := by exact_mod_cast h
    have hbk : b ∣ k := hab.symm.dvd_of_dvd_mul_right ⟨m, by linarith⟩
    exact absurd (Nat.le_of_dvd hk1 hbk) (by omega)
  have hkab_ne : Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ≠ 0 := fun h0 ↦
    hkab_notInt ⟨⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋,
      by linarith [Int.floor_add_fract (((k : ℝ) * (a : ℝ)) / (b : ℝ))]⟩
  rw [Real.periodicBernoulli_one ((k : ℝ) / (b : ℝ)),
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hkb_ne, hkb_fr,
    Real.periodicBernoulli_one (((k : ℝ) * (a : ℝ)) / (b : ℝ)),
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hkab_ne,
    ← Int.self_sub_fract (((k : ℝ) * (a : ℝ)) / (b : ℝ))]
  ring

/-- For positive coprime integers $a$ and $b$ and any $r \in \mathbb{N}$, the floor-power sum
$\mathbf{S}_r(b, a)$ expands over `Finset.piAntidiag Finset.univ r` as a trinomial linear
combination of the generalized Dedekind sums $\delta(b; 1, \dots, 1, a, \dots, a)$. -/
theorem floorPowerSum_eq_sum_genDedekindSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (r : ℕ) :
    (floorPowerSum r b a : ℝ) =
      ((b : ℝ) / (2 : ℝ) ^ r) *
        ∑ t ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) r,
          (Nat.multinomial Finset.univ t : ℝ) *
            ((a : ℝ) / (b : ℝ)) ^ t 0 *
            ((-1 : ℝ) / (b : ℝ)) ^ t 1 *
            ((a : ℝ) - 1) ^ t 2 *
            genDedekindSum b (List.replicate (t 0) 1 ++ List.replicate (t 1) a) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [floorPowerSum_def, Int.cast_sum]
  have hterm : ∀ k ∈ Finset.Ico 1 b,
      ((⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ ^ r : ℤ) : ℝ) =
        ∑ t ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) r,
          (Nat.multinomial Finset.univ t : ℝ) *
            (a : ℝ) ^ t 0 * (-1 : ℝ) ^ t 1 * (((a : ℝ) - 1) / 2) ^ t 2 *
            (Real.periodicBernoulli 1 ((k : ℝ) / (b : ℝ)) ^ t 0 *
              Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ t 1) := by
    intro k hk
    rw [Int.cast_pow, floor_div_eq_periodicBernoulli_linear ha hb hab hk]
    let f : Fin 3 → ℝ :=
      ![(a : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) / (b : ℝ)),
        (-1 : ℝ) * Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ)),
        ((a : ℝ) - 1) / 2]
    have hf_sum :
        (a : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) / (b : ℝ)) +
          (-1 : ℝ) * Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ)) +
          ((a : ℝ) - 1) / 2 = ∑ i ∈ (Finset.univ : Finset (Fin 3)), f i := by
      rw [Fin.sum_univ_three]
      rfl
    rw [hf_sum, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.prod_univ_three]
    dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.mul_sum, genDedekindSum_replicate_append]
  have ht_sum : t 0 + t 1 + t 2 = r := by
    have h1 := (Finset.mem_piAntidiag.mp ht).1
    rwa [Fin.sum_univ_three] at h1
  have hb_zpow :
      (b : ℝ) * (b : ℝ) ^ (((t 0 + t 1 : ℕ) : ℤ) - 1) =
        (b : ℝ) ^ t 0 * (b : ℝ) ^ t 1 := by
    calc
      (b : ℝ) * (b : ℝ) ^ (((t 0 + t 1 : ℕ) : ℤ) - 1)
        = (b : ℝ) ^ (1 : ℤ) * (b : ℝ) ^ (((t 0 + t 1 : ℕ) : ℤ) - 1) := by rw [zpow_one]
      _ = (b : ℝ) ^ ((1 : ℤ) + (((t 0 + t 1 : ℕ) : ℤ) - 1)) := (zpow_add₀ hbR _ _).symm
      _ = (b : ℝ) ^ ((t 0 + t 1 : ℕ) : ℤ) := by ring_nf
      _ = (b : ℝ) ^ (t 0 + t 1) := zpow_natCast (b : ℝ) (t 0 + t 1)
      _ = (b : ℝ) ^ t 0 * (b : ℝ) ^ t 1 := pow_add (b : ℝ) (t 0) (t 1)
  let S : ℝ := ∑ k ∈ Finset.Ico 1 b,
    Real.periodicBernoulli 1 ((k : ℝ) / (b : ℝ)) ^ t 0 *
      Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ t 1
  change (Nat.multinomial Finset.univ t : ℝ) * (a : ℝ) ^ t 0 * (-1 : ℝ) ^ t 1 *
      (((a : ℝ) - 1) / 2) ^ t 2 * S =
    ((b : ℝ) / (2 : ℝ) ^ r) *
      ((Nat.multinomial Finset.univ t : ℝ) *
        ((a : ℝ) / (b : ℝ)) ^ t 0 *
        ((-1 : ℝ) / (b : ℝ)) ^ t 1 *
        ((a : ℝ) - 1) ^ t 2 *
        ((2 : ℝ) ^ (t 0 + t 1) * (b : ℝ) ^ (((t 0 + t 1 : ℕ) : ℤ) - 1) * S))
  rw [← ht_sum, pow_add (2 : ℝ) (t 0 + t 1) (t 2),
    div_pow (a : ℝ) (b : ℝ) (t 0),
    div_pow (-1 : ℝ) (b : ℝ) (t 1),
    div_pow ((a : ℝ) - 1) 2 (t 2)]
  have h2 : (2 : ℝ) ^ (t 0 + t 1) ≠ 0 := by positivity
  have h2w : (2 : ℝ) ^ t 2 ≠ 0 := by positivity
  have hbu : (b : ℝ) ^ t 0 ≠ 0 := pow_ne_zero _ hbR
  have hbv : (b : ℝ) ^ t 1 ≠ 0 := pow_ne_zero _ hbR
  field_simp [h2, h2w, hbu, hbv]
  calc
    (Nat.multinomial Finset.univ t : ℝ) * ((a : ℝ) - 1) ^ t 2 * S *
        (b : ℝ) ^ t 0 * (b : ℝ) ^ t 1
      = (Nat.multinomial Finset.univ t : ℝ) * ((a : ℝ) - 1) ^ t 2 * S *
          ((b : ℝ) ^ t 0 * (b : ℝ) ^ t 1) := by ring
    _ = (Nat.multinomial Finset.univ t : ℝ) * ((a : ℝ) - 1) ^ t 2 * S *
          ((b : ℝ) * (b : ℝ) ^ (((t 0 + t 1 : ℕ) : ℤ) - 1)) := by rw [hb_zpow]
    _ = (Nat.multinomial Finset.univ t : ℝ) * ((a : ℝ) - 1) ^ t 2 * S *
          (b : ℝ) * (b : ℝ) ^ (((t 0 + t 1 : ℕ) : ℤ) - 1) := by ring

/-- Explicit triple-sum formulation of the generalized Dedekind sum expansion for
$\mathbf{S}_r(b, a)$, indexed over triples $(u, v, w) \in [0, r]^3$ satisfying $u + v + w = r$ with
explicit factorial trinomial coefficients $r! / (u!\,v!\,w!)$. -/
theorem floorPowerSum_eq_triple_sum_genDedekindSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (r : ℕ) :
    (floorPowerSum r b a : ℝ) =
      ((b : ℝ) / (2 : ℝ) ^ r) *
        ∑ p ∈ (Finset.Icc 0 r ×ˢ (Finset.Icc 0 r ×ˢ Finset.Icc 0 r)).filter
            (fun p ↦ p.1 + p.2.1 + p.2.2 = r),
          ((r.factorial / (p.1.factorial * p.2.1.factorial * p.2.2.factorial) : ℕ) : ℝ) *
            ((a : ℝ) / (b : ℝ)) ^ p.1 *
            ((-1 : ℝ) / (b : ℝ)) ^ p.2.1 *
            ((a : ℝ) - 1) ^ p.2.2 *
            genDedekindSum b (List.replicate p.1 1 ++ List.replicate p.2.1 a) := by
  rw [floorPowerSum_eq_sum_genDedekindSum ha hb hab r]
  congr 1
  refine Finset.sum_bij (fun t _ ↦ (t 0, t 1, t 2))
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun t ht ↦ ?_)
  · have hsum : t 0 + t 1 + t 2 = r := by
      have h1 := (Finset.mem_piAntidiag.mp ht).1
      rwa [Fin.sum_univ_three] at h1
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩,
      hsum⟩
  · simp only [Prod.mk.injEq] at heq
    ext j
    fin_cases j <;> simp [heq]
  · rcases p with ⟨u, v, w⟩
    rw [Finset.mem_filter] at hp
    refine ⟨![u, v, w], ?_, rfl⟩
    rw [Finset.mem_piAntidiag, Fin.sum_univ_three]
    exact ⟨hp.2, fun _ _ ↦ Finset.mem_univ _⟩
  · have hsum : t 0 + t 1 + t 2 = r := by
      have h1 := (Finset.mem_piAntidiag.mp ht).1
      rwa [Fin.sum_univ_three] at h1
    have ht_eq : t = ![t 0, t 1, t 2] := by
      ext j
      fin_cases j <;> rfl
    have hmult :
        Nat.multinomial Finset.univ t =
          r.factorial / ((t 0).factorial * (t 1).factorial * (t 2).factorial) := by
      conv_lhs => rw [ht_eq]
      rw [Nat.multinomial_univ_three, hsum]
    rw [hmult]

/-! ### Specializations at $r = 0$ and $r = 1$ -/

/-- At $r = 0$, the generalized Dedekind sum expansion reduces to the single triple $(0, 0, 0)$,
yielding $\mathbf{S}_0(b, a) = b \, \delta(b; \emptyset)$ for positive coprime integers $a$ and
$b$. -/
theorem floorPowerSum_zero_eq_genDedekindSum_nil {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 0 b a : ℝ) = (b : ℝ) * genDedekindSum b [] := by
  rw [floorPowerSum_eq_sum_genDedekindSum ha hb hab 0]
  simp only [Finset.piAntidiag_zero, Finset.sum_singleton, Pi.zero_apply, pow_zero, div_one,
    mul_one, List.replicate_zero, List.nil_append]
  have h0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by
    ext j
    fin_cases j <;> rfl
  rw [← h0, Nat.multinomial_univ_three]
  norm_num

/-- For positive coprime integers $a$ and $b$, evaluating the generalized Dedekind sum expansion at
$r = 1$ and eliminating the $(1, 0, 0)$ and $(0, 1, 0)$ summands via odd-length vanishing gives
$\mathbf{S}_1(b, a) = \frac{b}{2} (a - 1) \, \delta(b; \emptyset)$. -/
theorem floorPowerSum_one_eq_genDedekindSum_nil {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 1 b a : ℝ) = ((b : ℝ) / 2) * ((a : ℝ) - 1) * genDedekindSum b [] := by
  rw [floorPowerSum_eq_sum_genDedekindSum ha hb hab 1]
  let t₀ : Fin 3 → ℕ := ![0, 0, 1]
  have ht₀_mem : t₀ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1 := by
    rw [Finset.mem_piAntidiag, Fin.sum_univ_three]
    exact ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩
  rw [Finset.sum_eq_single t₀]
  · have hmult : Nat.multinomial Finset.univ t₀ = 1 := by
      dsimp only [t₀]
      rw [Nat.multinomial_univ_three]
      norm_num
    rw [hmult]
    dsimp only [t₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Nat.cast_one, pow_zero, pow_one, List.replicate_zero, List.nil_append]
    ring
  · intro t ht ht_ne
    have hsum : t 0 + t 1 + t 2 = 1 := by
      have h1 := (Finset.mem_piAntidiag.mp ht).1
      rwa [Fin.sum_univ_three] at h1
    have huv_ne : t 0 + t 1 ≠ 0 := by
      intro huv0
      apply ht_ne
      ext j
      fin_cases j <;> simp [t₀] <;> omega
    have hodd : Odd ((List.replicate (t 0) 1 ++ List.replicate (t 1) a).length) := by
      rw [List.length_append, List.length_replicate, List.length_replicate]
      exact ⟨0, by omega⟩
    rw [genDedekindSum_eq_zero_of_odd hodd, mul_zero]
  · intro hnot
    exact absurd ht₀_mem hnot

/-- Closed-form evaluation $\mathbf{S}_1(b, a) = (a - 1)(b - 1) / 2$ for positive coprime integers
$a$ and $b$, proved via the generalized Dedekind sum expansion and
$\delta(b; \emptyset) = (b - 1) / b$. -/
theorem floorPowerSum_one_coprime_via_genDedekindSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 1 b a : ℝ) = ((a : ℝ) - 1) * ((b : ℝ) - 1) / 2 := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [floorPowerSum_one_eq_genDedekindSum_nil ha hb hab, genDedekindSum_nil hb]
  field_simp [hbR]

end Papers.arxiv_2507_11666

end
