module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Colin Percival, Yan X Zhang,
   "Chunking Attacks on File Backup Services using Content-Defined Chunking", arXiv:2504.02095,
   https://arxiv.org/abs/2504.02095. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tarsnap Parameter Extraction Attacks

Formalizes Section 3.1 of `arXiv:2504.02095` (*Chunking Attacks on File Backup Services using
Content-Defined Chunking* by Boris Alexeev, Colin Percival, and Yan X Zhang): the Tarsnap running
hash, scaling invariance (`x[0] = 1` normalization), clash-substring polynomial reduction, the
binary-alphabet ratio formula (Equation (3.1)), Attack 1 (naive chosen-plaintext
attack), and Attack 2 (clash-based chosen-plaintext attack).

## Main definitions

- `Papers.arxiv_2504_02095.tarsnapRunningHash`: Running hash
  `y_J(S) = ∑_{i=1}^J α^i x[b_i] (mod p)` (`main.tex:176`).
- `Papers.arxiv_2504_02095.tarsnapPolySum`: Zero-indexed clash-substring polynomial sum
  `∑_{i=0}^{d-1} x[w_i] α^i (mod p)` (`main.tex:213`).
- `Papers.arxiv_2504_02095.IsTarsnapClash` and `Papers.arxiv_2504_02095.IsWindowedTarsnapClash`:
  Tarsnap hash-collision predicates (`main.tex:177,183`).
- `Papers.arxiv_2504_02095.tarsnapAttack2Candidates`: Candidate ratios `x[b₁]/x[b₀]` generated
  by Equation (3.1) over all valid clash lengths `d = J - K` (`main.tex:218-237`).

## Main results

- `Papers.arxiv_2504_02095.hasTarsnapClashAt_normalize_iff`: Scaling `x` by `x[b₀]⁻¹` leaves all
  clashes invariant while normalizing `x[b₀] = 1` (`main.tex:189`).
- `Papers.arxiv_2504_02095.isTarsnapClash_iff_polySum_eq_zero`: Clash reduction to
  `∑_{i=0}^{d-1} x[s_{K+i}] α^i = 0 (mod p)` (`main.tex:213`).
- `Papers.arxiv_2504_02095.tarsnap_ratio_eq` and `Papers.arxiv_2504_02095.tarsnap_ratio_unique`:
  Equation (3.1) (`eqn:x1`, `main.tex:216-221`).
- `Papers.arxiv_2504_02095.tarsnap_attack1_sound`: Soundness of Attack 1 (`main.tex:192-205`).
- `Papers.arxiv_2504_02095.tarsnap_attack2_overlap_mem` and
  `Papers.arxiv_2504_02095.tarsnap_attack2_full_recovery`: Completeness and full observational
  recovery for Attack 2 (`main.tex:224-239`).
-/

public section

namespace Papers.arxiv_2504_02095

/-- Tarsnap mean chunk size parameter `μ = 2¹⁶ = 65536` bytes (`main.tex:183,478`). -/
def tarsnapMeanChunkSize : ℕ := 2 ^ 16

/-- Tarsnap maximum chunk size `261120 = (2⁸ - 1) · 2¹⁰` bytes (`main.tex:178`). -/
def tarsnapMaxChunkSize : ℕ := 261120

/-- Exact factorization of Tarsnap's maximum chunk size (`main.tex:178`). -/
theorem tarsnapMaxChunkSize_eq : tarsnapMaxChunkSize = (2 ^ 8 - 1) * 2 ^ 10 := by
  decide

/-- The Tarsnap window-size bound `⌊√(4J - μ)⌋` at stream offset `J` (`main.tex:183`). -/
def tarsnapWindowBound (J : ℕ) : ℕ :=
  Nat.sqrt (4 * J - tarsnapMeanChunkSize)

/-- At the maximum chunk size `J = 261120`, the Tarsnap window bound is `989` (approximated as
`≈ 2¹⁰` in `main.tex:605`). -/
theorem tarsnapWindowBound_maxChunkSize : tarsnapWindowBound tarsnapMaxChunkSize = 989 := by
  unfold tarsnapWindowBound tarsnapMaxChunkSize tarsnapMeanChunkSize
  exact le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide)))
    (Nat.le_sqrt.mpr (by decide))

/-- Tarsnap running hash `y_J(S) = ∑_{i=1}^J α^i x[b_i] (mod p)` on a prefix `s` of length `J`
(`main.tex:176`). -/
def tarsnapRunningHash {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p) (s : List B) : ZMod p :=
  ∑ i : Fin s.length, α ^ (i.val + 1) * x s[i]

/-- Zero-indexed clash-substring polynomial sum `∑_{i=0}^{d-1} x[w_i] α^i (mod p)`
(`main.tex:213`). -/
def tarsnapPolySum {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p) (w : List B) : ZMod p :=
  ∑ i : Fin w.length, x w[i] * α ^ i.val

/-- The 1-indexed running hash (`main.tex:176`) and the 0-indexed polynomial sum (`main.tex:213`)
differ by an overall factor of `α`. -/
theorem tarsnapRunningHash_eq_mul_polySum {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p)
    (s : List B) :
    tarsnapRunningHash α x s = α * tarsnapPolySum α x s := by
  unfold tarsnapRunningHash tarsnapPolySum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']
  ring

/-- The running hash scales linearly under uniform scaling of the byte-coefficient table `x`. -/
theorem tarsnapRunningHash_smul {p : ℕ} {B : Type*} (α c : ZMod p) (x : B → ZMod p) (s : List B) :
    tarsnapRunningHash α (fun b ↦ c * x b) s = c * tarsnapRunningHash α x s := by
  unfold tarsnapRunningHash
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Difference of running hashes at offsets `K ≤ J ≤ s.length` factors out `α^(K + 1)` times the
clash-substring polynomial sum (`main.tex:213`). -/
theorem tarsnapRunningHash_take_sub {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p)
    (s : List B) {K J : ℕ} (hKJ : K ≤ J) (hJ : J ≤ s.length) :
    tarsnapRunningHash α x (s.take J) - tarsnapRunningHash α x (s.take K) =
      α ^ (K + 1) * tarsnapPolySum α x ((s.take J).drop K) := by
  have hK : K ≤ s.length := le_trans hKJ hJ
  have hlenJ : (s.take J).length = J := List.length_take_of_le hJ
  have hlenK : (s.take K).length = K := List.length_take_of_le hK
  have hlenD : ((s.take J).drop K).length = J - K := by
    rw [List.length_drop, hlenJ]
  have hsumJ : tarsnapRunningHash α x (s.take J) =
      ∑ i ∈ Finset.range J, if h : i < s.length then α ^ (i + 1) * x s[i] else 0 := by
    unfold tarsnapRunningHash
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr (by rw [hlenJ]) fun i hi ↦ ?_
    have hiJ : i < J := Finset.mem_range.mp hi
    have hiT : i < (s.take J).length := by omega
    have hiS : i < s.length := lt_of_lt_of_le hiJ hJ
    simp only [hiT, hiS, ↓reduceDIte]
    change α ^ (i + 1) * x (s.take J)[i] = α ^ (i + 1) * x s[i]
    rw [List.getElem_take]
  have hsumK : tarsnapRunningHash α x (s.take K) =
      ∑ i ∈ Finset.range K, if h : i < s.length then α ^ (i + 1) * x s[i] else 0 := by
    unfold tarsnapRunningHash
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr (by rw [hlenK]) fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.mp hi
    have hiT : i < (s.take K).length := by omega
    have hiS : i < s.length := lt_of_lt_of_le hiK hK
    simp only [hiT, hiS, ↓reduceDIte]
    change α ^ (i + 1) * x (s.take K)[i] = α ^ (i + 1) * x s[i]
    rw [List.getElem_take]
  have hsplit : (∑ i ∈ Finset.range J, if h : i < s.length then α ^ (i + 1) * x s[i] else 0) =
      (∑ i ∈ Finset.range K, if h : i < s.length then α ^ (i + 1) * x s[i] else 0) +
      ∑ j ∈ Finset.range (J - K),
        if h : K + j < s.length then α ^ (K + j + 1) * x s[K + j] else 0 := by
    conv_lhs => rw [← Nat.add_sub_of_le hKJ]
    rw [Finset.sum_range_add]
  rw [hsumJ, hsumK, hsplit, add_sub_cancel_left]
  unfold tarsnapPolySum
  rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr (by rw [hlenD]) fun j hj ↦ ?_
  have hjD : j < ((s.take J).drop K).length := Finset.mem_range.mp hj
  have hjlt : j < J - K := by omega
  have hKjJ : K + j < J := by omega
  have hKjS : K + j < s.length := lt_of_lt_of_le hKjJ hJ
  simp only [hKjS, hjD, ↓reduceDIte]
  change α ^ (K + j + 1) * x s[K + j] = α ^ (K + 1) * (x ((s.take J).drop K)[j] * α ^ j)
  rw [List.getElem_drop, List.getElem_take]
  have hpow : α ^ (K + j + 1) = α ^ (K + 1) * α ^ j := by
    rw [show K + j + 1 = (K + 1) + j by omega, pow_add]
  rw [hpow]
  ring

/-- A Tarsnap clash occurs between positions `1 ≤ K < J ≤ s.length` when the running hashes
`y_K(s)` and `y_J(s)` agree modulo `p` (`main.tex:177`). -/
def IsTarsnapClash {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p) (s : List B)
    (K J : ℕ) : Prop :=
  1 ≤ K ∧ K < J ∧ J ≤ s.length ∧
    tarsnapRunningHash α x (s.take K) = tarsnapRunningHash α x (s.take J)

/-- `HasTarsnapClashAt α x s J` holds if stream `s` experiences a Tarsnap clash at offset `J`
(`main.tex:177`). -/
def HasTarsnapClashAt {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p) (s : List B)
    (J : ℕ) : Prop :=
  ∃ K : ℕ, IsTarsnapClash α x s K J

/-- Full window-constrained Tarsnap clash including the implementation constraint
`J - K - 1 < ⌊√(4J - μ)⌋` (`main.tex:183`). -/
def IsWindowedTarsnapClash {p : ℕ} {B : Type*} (α : ZMod p) (x : B → ZMod p) (s : List B)
    (K J : ℕ) : Prop :=
  IsTarsnapClash α x s K J ∧ J - K - 1 < tarsnapWindowBound J

/-- Scaling invariance of Tarsnap clashes (`main.tex:189`): multiplying every entry of the
coefficient map `x` by a nonzero scalar `c ∈ ZMod p` preserves all clashes. -/
theorem isTarsnapClash_smul_iff {p : ℕ} [Fact p.Prime] {B : Type*} {α c : ZMod p}
    (hc : c ≠ 0) (x : B → ZMod p) (s : List B) (K J : ℕ) :
    IsTarsnapClash α (fun b ↦ c * x b) s K J ↔ IsTarsnapClash α x s K J := by
  unfold IsTarsnapClash
  simp only [tarsnapRunningHash_smul, mul_eq_mul_left_iff, hc, or_false]

/-- Normalized Tarsnap coefficient table dividing every entry by `x b₀` (`main.tex:189`). -/
def tarsnapNormalize {p : ℕ} {B : Type*} (x : B → ZMod p) (b₀ : B) : B → ZMod p :=
  fun b ↦ (x b₀)⁻¹ * x b

/-- When `x b₀ ≠ 0`, the normalized table satisfies `x'[b₀] = 1` (`main.tex:189`). -/
theorem tarsnapNormalize_self {p : ℕ} [Fact p.Prime] {B : Type*} {x : B → ZMod p} {b₀ : B}
    (hx0 : x b₀ ≠ 0) :
    tarsnapNormalize x b₀ b₀ = 1 := by
  unfold tarsnapNormalize
  exact inv_mul_cancel₀ hx0

/-- When `p` is prime, the normalized table has entry `x[b] / x[b₀]` at every byte `b`. -/
theorem tarsnapNormalize_apply {p : ℕ} [Fact p.Prime] {B : Type*} (x : B → ZMod p) (b₀ b : B) :
    tarsnapNormalize x b₀ b = x b / x b₀ := by
  unfold tarsnapNormalize
  rw [div_eq_inv_mul]

/-- Dividing out by `x[b₀] ≠ 0` preserves the entire Tarsnap clash behavior on every stream
(`main.tex:189`). -/
theorem hasTarsnapClashAt_normalize_iff {p : ℕ} [Fact p.Prime] {B : Type*} {α : ZMod p}
    {x : B → ZMod p} {b₀ : B} (hx0 : x b₀ ≠ 0) (s : List B) (J : ℕ) :
    HasTarsnapClashAt α (tarsnapNormalize x b₀) s J ↔ HasTarsnapClashAt α x s J := by
  have hinv : (x b₀)⁻¹ ≠ 0 := inv_ne_zero hx0
  unfold HasTarsnapClashAt tarsnapNormalize
  exact exists_congr fun K ↦ isTarsnapClash_smul_iff hinv x s K J

/-- Clash Substring Polynomial Reduction (`main.tex:213`): for prime `p`, `α ≠ 0`, and
`1 ≤ K < J ≤ s.length`, a clash occurs at `(K, J)` iff the clash string `w = (s.take J).drop K`
of length `d = J - K` satisfies `∑_{i=0}^{d-1} x[w_i] α^i = 0 (mod p)`. -/
theorem isTarsnapClash_iff_polySum_eq_zero {p : ℕ} [Fact p.Prime] {B : Type*} {α : ZMod p}
    (hα : α ≠ 0) (x : B → ZMod p) (s : List B) {K J : ℕ}
    (h1 : 1 ≤ K) (hKJ : K < J) (hJ : J ≤ s.length) :
    IsTarsnapClash α x s K J ↔ tarsnapPolySum α x ((s.take J).drop K) = 0 := by
  unfold IsTarsnapClash
  have hsub := tarsnapRunningHash_take_sub α x s (le_of_lt hKJ) hJ
  have hpow : α ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) hα
  constructor
  · intro ⟨_, _, _, heq⟩
    have hzero : α ^ (K + 1) * tarsnapPolySum α x ((s.take J).drop K) = 0 := by
      rw [← hsub, heq, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hpow
  · intro hpoly
    refine ⟨h1, hKJ, hJ, ?_⟩
    have hdiff : tarsnapRunningHash α x (s.take J) - tarsnapRunningHash α x (s.take K) = 0 := by
      rw [hsub, hpoly, mul_zero]
    exact (sub_eq_zero.mp hdiff).symm

/-- Position-weighted indicator sum `∑_{w[i] = b} α^i (mod p)` for byte value `b` in substring `w`
(`main.tex:215-218`). -/
def tarsnapIndicatorSum {p : ℕ} {B : Type*} [DecidableEq B] (α : ZMod p) (b : B)
    (w : List B) : ZMod p :=
  ∑ i : Fin w.length, if w[i] = b then α ^ i.val else 0

/-- Binary-alphabet decomposition of `tarsnapPolySum`: when every byte of `w` lies in `{b₀, b₁}`
with `b₀ ≠ b₁`, the polynomial sum splits into `x[b₀] · S₀ + x[b₁] · S₁` (`main.tex:215`). -/
theorem tarsnapPolySum_binary {p : ℕ} {B : Type*} [DecidableEq B] (α : ZMod p) (x : B → ZMod p)
    {b₀ b₁ : B} (hb : b₀ ≠ b₁) {w : List B} (hbin : ∀ c ∈ w, c = b₀ ∨ c = b₁) :
    tarsnapPolySum α x w =
      x b₀ * tarsnapIndicatorSum α b₀ w + x b₁ * tarsnapIndicatorSum α b₁ w := by
  unfold tarsnapPolySum tarsnapIndicatorSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : w[i] ∈ w := List.getElem_mem i.isLt
  rcases hbin w[i] hmem with h0 | h1
  · rw [h0]
    simp [hb]
  · rw [h1]
    simp [hb.symm]

/-- Equation (3.1) (`\label{eqn:x1}`, `main.tex:216-219`): on a binary clash string over `{b₀, b₁}`
with `x[b₀] ≠ 0` and non-vanishing denominator `∑_{w_i = b₁} α^i ≠ 0 (mod p)`, the ratio
`x[b₁] / x[b₀]` is uniquely determined by `α` and the clash substring. -/
theorem tarsnap_ratio_eq {p : ℕ} [Fact p.Prime] {B : Type*} [DecidableEq B] {α : ZMod p}
    (hα : α ≠ 0) {x : B → ZMod p} {b₀ b₁ : B} (hb : b₀ ≠ b₁) {s : List B} {K J : ℕ}
    (hclash : IsTarsnapClash α x s K J)
    (hbin : ∀ c ∈ (s.take J).drop K, c = b₀ ∨ c = b₁)
    (hx0 : x b₀ ≠ 0)
    (hS1 : tarsnapIndicatorSum α b₁ ((s.take J).drop K) ≠ 0) :
    x b₁ / x b₀ =
      -(tarsnapIndicatorSum α b₀ ((s.take J).drop K) /
        tarsnapIndicatorSum α b₁ ((s.take J).drop K)) := by
  have hpoly : tarsnapPolySum α x ((s.take J).drop K) = 0 :=
    (isTarsnapClash_iff_polySum_eq_zero hα x s hclash.1 hclash.2.1 hclash.2.2.1).mp hclash
  rw [tarsnapPolySum_binary α x hb hbin] at hpoly
  field_simp [hx0, hS1]
  linear_combination hpoly

/-- Uniqueness characterization of Equation (3.1) (`main.tex:221`): for a normalized table
(`x'[b₀] = 1`) and known `α ≠ 0`, `K`, `J` with `S₁ ≠ 0`, a binary substring clashes iff `x'[b₁]`
equals the ratio formula `- S₀ / S₁`. -/
theorem tarsnap_ratio_unique {p : ℕ} [Fact p.Prime] {B : Type*} [DecidableEq B] {α : ZMod p}
    (hα : α ≠ 0) {x : B → ZMod p} {b₀ b₁ : B} (hb : b₀ ≠ b₁) (hx0 : x b₀ = 1)
    {s : List B} {K J : ℕ} (h1 : 1 ≤ K) (hKJ : K < J) (hJ : J ≤ s.length)
    (hbin : ∀ c ∈ (s.take J).drop K, c = b₀ ∨ c = b₁)
    (hS1 : tarsnapIndicatorSum α b₁ ((s.take J).drop K) ≠ 0) :
    IsTarsnapClash α x s K J ↔
      x b₁ = -(tarsnapIndicatorSum α b₀ ((s.take J).drop K) /
        tarsnapIndicatorSum α b₁ ((s.take J).drop K)) := by
  rw [isTarsnapClash_iff_polySum_eq_zero hα x s h1 hKJ hJ, tarsnapPolySum_binary α x hb hbin,
    hx0, one_mul]
  constructor
  · intro h
    field_simp [hS1]
    linear_combination h
  · intro h
    rw [h]
    field_simp [hS1]
    ring

/-- Attack 1 (`\label{attack:tarsnap-naive}`, `main.tex:192-205`): on any binary stream using only
`0` and `b`, the 2-entry normalized table `(0 ↦ 1, b ↦ x[b]/x[0])` produces the exact same clashes
as the full secret table `x`, and stitching the recovered ratios for all `b ≠ 0` reproduces all
clashes of `x` on arbitrary streams. -/
theorem tarsnap_attack1_sound {p : ℕ} [Fact p.Prime] {B : Type*} [DecidableEq B] {α : ZMod p}
    {x : B → ZMod p} {b₀ : B} (hx0 : x b₀ ≠ 0) :
    (∀ (b : B) (s : List B) (J : ℕ), (∀ c ∈ s, c = b₀ ∨ c = b) →
      (HasTarsnapClashAt α (fun c ↦ if c = b₀ then 1 else x b / x b₀) s J ↔
        HasTarsnapClashAt α x s J)) ∧
    (∀ (t : List B) (J : ℕ),
      HasTarsnapClashAt α (tarsnapNormalize x b₀) t J ↔ HasTarsnapClashAt α x t J) := by
  refine ⟨?_, fun t J ↦ hasTarsnapClashAt_normalize_iff hx0 t J⟩
  intro b s J hbin
  rw [← hasTarsnapClashAt_normalize_iff hx0 s J]
  have hhash : ∀ n ≤ s.length,
      tarsnapRunningHash α (fun c ↦ if c = b₀ then 1 else x b / x b₀) (s.take n) =
        tarsnapRunningHash α (tarsnapNormalize x b₀) (s.take n) := by
    intro n _
    unfold tarsnapRunningHash
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : (s.take n)[i] ∈ s := List.mem_of_mem_take (List.getElem_mem i.isLt)
    rcases hbin _ hmem with h0 | h1
    · rw [h0]
      simp [tarsnapNormalize_self hx0]
    · by_cases hbb : b = b₀
      · rw [h1, hbb]
        simp [tarsnapNormalize_self hx0]
      · rw [h1]
        simp [hbb, tarsnapNormalize_apply]
  unfold HasTarsnapClashAt IsTarsnapClash
  refine exists_congr fun K ↦ ?_
  constructor <;> intro ⟨h1, hKJ, hJ, heq⟩
  · refine ⟨h1, hKJ, hJ, ?_⟩
    rw [← hhash K (le_trans (le_of_lt hKJ) hJ), ← hhash J hJ]
    exact heq
  · refine ⟨h1, hKJ, hJ, ?_⟩
    rw [hhash K (le_trans (le_of_lt hKJ) hJ), hhash J hJ]
    exact heq

/-- Candidate values for `x[b₁] / x[b₀]` produced in Attack 2 by enumerating all clash starting
offsets `K ∈ {1, ..., J - 1}` (equivalently clash lengths `d = J - K`) and applying Equation (3.1)
(`main.tex:230-237`). -/
def tarsnapAttack2Candidates {p : ℕ} [Fact p.Prime] {B : Type*} [DecidableEq B]
    (α : ZMod p) (b₀ b₁ : B) (s : List B) (J : ℕ) : Finset (ZMod p) :=
  ((Finset.Ico 1 J).filter fun K ↦
    tarsnapIndicatorSum α b₁ ((s.take J).drop K) ≠ 0).image fun K ↦
      -(tarsnapIndicatorSum α b₀ ((s.take J).drop K) /
        tarsnapIndicatorSum α b₁ ((s.take J).drop K))

/-- Every valid binary clash at `(K, J)` with non-vanishing denominator puts the true ratio
`x[b₁] / x[b₀]` inside `tarsnapAttack2Candidates` (`main.tex:231`). -/
theorem tarsnap_ratio_mem_attack2Candidates {p : ℕ} [Fact p.Prime] {B : Type*} [DecidableEq B]
    {α : ZMod p} (hα : α ≠ 0) {x : B → ZMod p} {b₀ b₁ : B} (hb : b₀ ≠ b₁)
    {s : List B} {K J : ℕ} (hclash : IsTarsnapClash α x s K J)
    (hbin : ∀ c ∈ (s.take J).drop K, c = b₀ ∨ c = b₁)
    (hx0 : x b₀ ≠ 0)
    (hS1 : tarsnapIndicatorSum α b₁ ((s.take J).drop K) ≠ 0) :
    x b₁ / x b₀ ∈ tarsnapAttack2Candidates α b₀ b₁ s J := by
  unfold tarsnapAttack2Candidates
  refine Finset.mem_image.mpr ⟨K, ?_, (tarsnap_ratio_eq hα hb hclash hbin hx0 hS1).symm⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hclash.1, hclash.2.1⟩, hS1⟩

/-- Attack 2 Two-Clash Overlap Completeness (`\label{attack:tarsnap-clashes}`, `main.tex:224-232`):
given two clashes `(s₁, J₁)` and `(s₂, J₂)` over `{b₀, b₁}`, the true normalized parameter
`x[b₁] / x[b₀]` lies in the intersection of the two Equation (3.1) candidate lists. -/
theorem tarsnap_attack2_overlap_mem {p : ℕ} [Fact p.Prime] {B : Type*} [DecidableEq B]
    {α : ZMod p} (hα : α ≠ 0) {x : B → ZMod p} {b₀ b₁ : B} (hb : b₀ ≠ b₁) (hx0 : x b₀ ≠ 0)
    {s₁ s₂ : List B} {K₁ J₁ K₂ J₂ : ℕ}
    (hc₁ : IsTarsnapClash α x s₁ K₁ J₁)
    (hc₂ : IsTarsnapClash α x s₂ K₂ J₂)
    (hbin₁ : ∀ c ∈ (s₁.take J₁).drop K₁, c = b₀ ∨ c = b₁)
    (hbin₂ : ∀ c ∈ (s₂.take J₂).drop K₂, c = b₀ ∨ c = b₁)
    (hS1₁ : tarsnapIndicatorSum α b₁ ((s₁.take J₁).drop K₁) ≠ 0)
    (hS1₂ : tarsnapIndicatorSum α b₁ ((s₂.take J₂).drop K₂) ≠ 0) :
    x b₁ / x b₀ ∈
      tarsnapAttack2Candidates α b₀ b₁ s₁ J₁ ∩ tarsnapAttack2Candidates α b₀ b₁ s₂ J₂ :=
  Finset.mem_inter.mpr
    ⟨tarsnap_ratio_mem_attack2Candidates hα hb hc₁ hbin₁ hx0 hS1₁,
     tarsnap_ratio_mem_attack2Candidates hα hb hc₂ hbin₂ hx0 hS1₂⟩

/-- Attack 2 Full Recovery Theorem (`\label{attack:tarsnap-clashes}`, `main.tex:224-239`): given
known `(p, α)` (`p` prime, `α ≠ 0`, `x[0] ≠ 0`) and two binary clashes per nonzero byte `b` over
`{0, b}` (whose Equation (3.1) overlap isolates a unique candidate), the recovered normalized table
`x̃` matches `tarsnapNormalize x 0` identically and reproduces all Tarsnap clashes of `x` on every
byte stream. -/
theorem tarsnap_attack2_full_recovery {p : ℕ} [Fact p.Prime] {α : ZMod p} (hα : α ≠ 0)
    {x : Fin 256 → ZMod p} (hx0 : x 0 ≠ 0)
    (s₁ s₂ : Fin 256 → List (Fin 256)) (K₁ J₁ K₂ J₂ : Fin 256 → ℕ)
    (hc₁ : ∀ b : Fin 256, b ≠ 0 → IsTarsnapClash α x (s₁ b) (K₁ b) (J₁ b))
    (hc₂ : ∀ b : Fin 256, b ≠ 0 → IsTarsnapClash α x (s₂ b) (K₂ b) (J₂ b))
    (hbin₁ : ∀ b : Fin 256, b ≠ 0 →
      ∀ c ∈ ((s₁ b).take (J₁ b)).drop (K₁ b), c = 0 ∨ c = b)
    (hbin₂ : ∀ b : Fin 256, b ≠ 0 →
      ∀ c ∈ ((s₂ b).take (J₂ b)).drop (K₂ b), c = 0 ∨ c = b)
    (hS1₁ : ∀ b : Fin 256, b ≠ 0 →
      tarsnapIndicatorSum α b (((s₁ b).take (J₁ b)).drop (K₁ b)) ≠ 0)
    (hS1₂ : ∀ b : Fin 256, b ≠ 0 →
      tarsnapIndicatorSum α b (((s₂ b).take (J₂ b)).drop (K₂ b)) ≠ 0)
    (xRec : Fin 256 → ZMod p) (hxRec0 : xRec 0 = 1)
    (huniq : ∀ b : Fin 256, b ≠ 0 →
      tarsnapAttack2Candidates α 0 b (s₁ b) (J₁ b) ∩
        tarsnapAttack2Candidates α 0 b (s₂ b) (J₂ b) = {xRec b}) :
    (∀ b : Fin 256, xRec b = tarsnapNormalize x 0 b) ∧
    (∀ (t : List (Fin 256)) (J : ℕ),
      HasTarsnapClashAt α xRec t J ↔ HasTarsnapClashAt α x t J) := by
  have heq : ∀ b : Fin 256, xRec b = tarsnapNormalize x 0 b := by
    intro b
    by_cases hb : b = 0
    · rw [hb, hxRec0, tarsnapNormalize_self hx0]
    · have hmem := tarsnap_attack2_overlap_mem hα (Ne.symm hb) hx0
        (hc₁ b hb) (hc₂ b hb) (hbin₁ b hb) (hbin₂ b hb) (hS1₁ b hb) (hS1₂ b hb)
      rw [huniq b hb, Finset.mem_singleton] at hmem
      rw [tarsnapNormalize_apply, ← hmem]
  refine ⟨heq, fun t J ↦ ?_⟩
  have hfun : xRec = tarsnapNormalize x 0 := funext heq
  rw [hfun]
  exact hasTarsnapClashAt_normalize_iff hx0 t J

/-- Concrete non-vacuity witness for Tarsnap Equation (3.1) and Attack 2 two-clash overlap on the
prime field `ZMod 17`, multiplier `α = 3`, nontrivial byte table (`x 0 = 5`, `x 1 = 7`), and two
distinct binary clash streams `[0, 1, 0, 1]` and `[0, 0, 1, 1, 0, 0]`. -/
theorem tarsnap_attack2_nonvacuity :
    ∃ (x : Fin 256 → ZMod 17) (s₁ s₂ : List (Fin 256)) (K₁ J₁ K₂ J₂ : ℕ),
      have : Fact (Nat.Prime 17) := ⟨by decide⟩
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 1 ≠ x 0 ∧
      IsTarsnapClash (3 : ZMod 17) x s₁ K₁ J₁ ∧
      IsTarsnapClash (3 : ZMod 17) x s₂ K₂ J₂ ∧
      x 1 / x 0 ∈
        tarsnapAttack2Candidates (3 : ZMod 17) 0 1 s₁ J₁ ∩
          tarsnapAttack2Candidates (3 : ZMod 17) 0 1 s₂ J₂ := by
  let x : Fin 256 → ZMod 17 := fun b ↦ if b = 0 then 5 else 7
  let s₁ : List (Fin 256) := [0, 1, 0, 1]
  let s₂ : List (Fin 256) := [0, 0, 1, 1, 0, 0]
  have hα : (3 : ZMod 17) ≠ 0 := by decide
  have hx0 : x 0 ≠ 0 := by change (if (0 : Fin 256) = 0 then (5 : ZMod 17) else 7) ≠ 0; decide
  have hx1 : x 1 ≠ 0 := by change (if (1 : Fin 256) = 0 then (5 : ZMod 17) else 7) ≠ 0; decide
  have hne : x 1 ≠ x 0 := by
    change (if (1 : Fin 256) = 0 then (5 : ZMod 17) else 7) ≠
      (if (0 : Fin 256) = 0 then (5 : ZMod 17) else 7)
    decide
  have hpoly₁ : tarsnapPolySum (3 : ZMod 17) x ((s₁.take 4).drop 1) = 0 := by
    unfold tarsnapPolySum
    change (∑ i : Fin ([1, 0, 1] : List (Fin 256)).length,
      (if ([1, 0, 1] : List (Fin 256))[i] = 0 then (5 : ZMod 17) else 7) * 3 ^ i.val) = 0
    decide
  have hpoly₂ : tarsnapPolySum (3 : ZMod 17) x ((s₂.take 6).drop 1) = 0 := by
    unfold tarsnapPolySum
    change (∑ i : Fin ([0, 1, 1, 0, 0] : List (Fin 256)).length,
      (if ([0, 1, 1, 0, 0] : List (Fin 256))[i] = 0 then (5 : ZMod 17) else 7) * 3 ^ i.val) = 0
    decide
  have hbin₁ : ∀ c ∈ (s₁.take 4).drop 1, c = (0 : Fin 256) ∨ c = 1 := by
    intro c hc
    simp only [s₁, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp
  have hbin₂ : ∀ c ∈ (s₂.take 6).drop 1, c = (0 : Fin 256) ∨ c = 1 := by
    intro c hc
    simp only [s₂, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  have hS1₁ : tarsnapIndicatorSum (3 : ZMod 17) 1 ((s₁.take 4).drop 1) ≠ 0 := by
    unfold tarsnapIndicatorSum
    change (∑ i : Fin ([1, 0, 1] : List (Fin 256)).length,
      if ([1, 0, 1] : List (Fin 256))[i] = 1 then (3 : ZMod 17) ^ i.val else 0) ≠ 0
    decide
  have hS1₂ : tarsnapIndicatorSum (3 : ZMod 17) 1 ((s₂.take 6).drop 1) ≠ 0 := by
    unfold tarsnapIndicatorSum
    change (∑ i : Fin ([0, 1, 1, 0, 0] : List (Fin 256)).length,
      if ([0, 1, 1, 0, 0] : List (Fin 256))[i] = 1 then (3 : ZMod 17) ^ i.val else 0) ≠ 0
    decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hc₁ : IsTarsnapClash (3 : ZMod 17) x s₁ 1 4 :=
    (isTarsnapClash_iff_polySum_eq_zero hα x s₁ (by decide) (by decide) (by decide)).mpr hpoly₁
  have hc₂ : IsTarsnapClash (3 : ZMod 17) x s₂ 1 6 :=
    (isTarsnapClash_iff_polySum_eq_zero hα x s₂ (by decide) (by decide) (by decide)).mpr hpoly₂
  exact ⟨x, s₁, s₂, 1, 4, 1, 6, hx0, hx1, hne, hc₁, hc₂,
    tarsnap_attack2_overlap_mem hα (by decide) hx0 hc₁ hc₂ hbin₁ hbin₂ hS1₁ hS1₂⟩

end Papers.arxiv_2504_02095
