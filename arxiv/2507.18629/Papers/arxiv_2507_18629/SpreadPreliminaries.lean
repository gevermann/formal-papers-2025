module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

/-!
# Combinatorial and Spread-Family Preliminaries

This module formalizes the set-family preliminaries of Pitchayut Saengrungkongka,
*"On $t$-intersecting Families of Spanning Trees"* (`arXiv:2507.18629v1`, Section 2; Tao's spread
lemma from the same section is formalized in `Papers.arxiv_2507_18629.TaoSpreadLemma`):

1. **Classical binomial upper bound**:
   `Papers.arxiv_2507_18629.choose_le_exp_mul_div_pow` proves
   $\binom{n}{k} \le (e n / k)^k$ for all $k \le n$ (including $k = 0$), alongside the
   unconditional division-free estimate `Papers.arxiv_2507_18629.pow_mul_choose_le_exp_mul_pow`.
2. **Relative maximum degree $d_i(\mathcal{U})$**: `Papers.arxiv_2507_18629.relMaxDegreeAt`
   defines $d_i(\mathcal{U}) = c_i(\mathcal{U}) / |\mathcal{U}|$ in terms of
   `Finset.maxDegreeAt`, with normalization $d_0(\mathcal{U}) = 1$, nonnegativity, upper bound
   $d_i(\mathcal{U}) \le 1$, and multiplicative clearing
   $|\mathcal{U}| \cdot d_i(\mathcal{U}) = c_i(\mathcal{U})$.
3. **$(r, t)$-spread set families**: `Papers.arxiv_2507_18629.IsRTSpread` formalizes
   link-spreadness across all subsets $T$ with $|T| \le t$, proves parameter monotonicity, link
   closure, downward implication to `Finset.IsRSpread` and `Finset.IsWeaklySpread`, and the
   degree decay bounds `Papers.arxiv_2507_18629.IsRTSpread.maxDegreeAt_le` and
   `Papers.arxiv_2507_18629.IsRTSpread.relMaxDegreeAt_le`, together with a concrete `Fin 4`
   counterexample
   (`Papers.arxiv_2507_18629.exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four`)
   showing that restricting link-spreadness to exact $t$-element subsets
   (`Papers.arxiv_2507_18629.IsExactSizeTSpread`) fails the relative degree inequality
   $d_i(\mathcal{U}) \le r^{-(i - j)} d_j(\mathcal{U})$.
4. **Finding a spread link**: `Papers.arxiv_2507_18629.exists_linkAt_isRSpread_and_card_le`
   extracts for any nonempty subfamily $\mathcal{A} \subseteq \mathcal{U}$ of an $r$-spread family
   $\mathcal{U}$ and any $0 < r' < r$ a subset $S$ such that $\mathcal{A}(S)$ is $r'$-spread and
   $|S| \le (\log |\mathcal{U}| - \log |\mathcal{A}|) / (\log r - \log r')$.

## Main declarations

- `Papers.arxiv_2507_18629.pow_mul_choose_le_exp_mul_pow`,
  `Papers.arxiv_2507_18629.choose_le_exp_mul_div_pow`
- `Papers.arxiv_2507_18629.relMaxDegreeAt`,
  `Papers.arxiv_2507_18629.relMaxDegreeAt_def`,
  `Papers.arxiv_2507_18629.relMaxDegreeAt_zero`,
  `Papers.arxiv_2507_18629.relMaxDegreeAt_nonneg`,
  `Papers.arxiv_2507_18629.relMaxDegreeAt_le_one`,
  `Papers.arxiv_2507_18629.mul_relMaxDegreeAt`,
  `Papers.arxiv_2507_18629.card_starAt_le_mul_relMaxDegreeAt`
- `Papers.arxiv_2507_18629.IsRTSpread`,
  `Papers.arxiv_2507_18629.isRTSpread_def`,
  `Papers.arxiv_2507_18629.isRTSpread_iff`,
  `Papers.arxiv_2507_18629.IsRTSpread.mono_right`,
  `Papers.arxiv_2507_18629.IsRTSpread.of_le`,
  `Papers.arxiv_2507_18629.IsRTSpread.isRSpread`,
  `Papers.arxiv_2507_18629.IsRTSpread.isRSpread_linkAt`,
  `Papers.arxiv_2507_18629.IsRTSpread.starAt_union_le`,
  `Papers.arxiv_2507_18629.linkAt_linkAt_of_disjoint`,
  `Papers.arxiv_2507_18629.IsRTSpread.linkAt`,
  `Papers.arxiv_2507_18629.IsRTSpread.isWeaklySpread`,
  `Papers.arxiv_2507_18629.IsRTSpread.maxDegreeAt_le`,
  `Papers.arxiv_2507_18629.IsRTSpread.relMaxDegreeAt_le`
- `Papers.arxiv_2507_18629.IsExactSizeTSpread`,
  `Papers.arxiv_2507_18629.isExactSizeTSpread_def`,
  `Papers.arxiv_2507_18629.isExactSizeTSpread_iff`,
  `Papers.arxiv_2507_18629.IsRTSpread.isExactSizeTSpread`,
  `Papers.arxiv_2507_18629.exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four`
- `Papers.arxiv_2507_18629.exists_linkAt_isRSpread_and_card_le`

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`, Section 2):

- `\label{subsec:notation}`, `\label{eq:d_i}`: `Papers.arxiv_2507_18629.relMaxDegreeAt` and
  its basic API (reusing `Finset.starAt`, `Finset.linkAt`, `Finset.starUnion`, and
  `Finset.maxDegreeAt`).
- `\label{lem:binom_bound}`: `Papers.arxiv_2507_18629.choose_le_exp_mul_div_pow`,
  `Papers.arxiv_2507_18629.pow_mul_choose_le_exp_mul_pow`.
- `\label{subsec:spread}`: `Papers.arxiv_2507_18629.IsRTSpread`,
  `Papers.arxiv_2507_18629.IsRTSpread.maxDegreeAt_le`,
  `Papers.arxiv_2507_18629.IsRTSpread.relMaxDegreeAt_le`,
  `Papers.arxiv_2507_18629.IsExactSizeTSpread`,
  `Papers.arxiv_2507_18629.exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four`.
- `\label{lem:spread_family}`: `Papers.arxiv_2507_18629.exists_linkAt_isRSpread_and_card_le`.

## Formalization Notes

- **Section 2.2 (`\label{subsec:spread}`, lines 274–280 of `arXiv:2507.18629v1`)**: The literal
  text defines $(r, t)$-spreadness by requiring $\mathcal{A}(T)$ to be $r$-spread only for
  $t$-element subsets $T$ (`Papers.arxiv_2507_18629.IsExactSizeTSpread`), and immediately
  concludes that $d_i(\mathcal{U}) \le r^{-(i - j)} d_j(\mathcal{U})$ whenever $i > j$ and
  $j \le t$. On `Fin 4`, the nonempty $3$-uniform family
  $\mathcal{U} = \{\{0, 1, 2\}, \{0, 1, 3\}\}$ satisfies the exact-size $(10, 3)$-spread condition
  because every $3$-element link has size at most $1$, yet
  $d_2(\mathcal{U}) = 1 > 10^{-2} d_0(\mathcal{U}) = 1 / 100$
  (`Papers.arxiv_2507_18629.exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four`).
  Requiring link-spreadness for all subsets $T$ with $|T| \le t$
  (`Papers.arxiv_2507_18629.IsRTSpread`) matches the intended notion used throughout the paper
  and yields `Papers.arxiv_2507_18629.IsRTSpread.relMaxDegreeAt_le`.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset

/-! ### 1. Classical Binomial Coefficient Upper Bound -/

section BinomBound

/-- Division-free upper bound on binomial coefficients:
`k ^ k * n.choose k ≤ (Real.exp 1 * n) ^ k` for all natural numbers `n` and `k`. -/
theorem pow_mul_choose_le_exp_mul_pow (n k : ℕ) :
    (k : ℝ) ^ k * (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ)) ^ k := by
  calc (k : ℝ) ^ k * (n.choose k : ℝ)
      ≤ (k : ℝ) ^ k * ((n : ℝ) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k n) (by positivity)
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ k := by ring
    _ ≤ Real.exp (k : ℝ) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k) (by positivity)
    _ = Real.exp 1 ^ k * (n : ℝ) ^ k := by
        rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
    _ = (Real.exp 1 * (n : ℝ)) ^ k := (mul_pow _ _ _).symm

/-- Classical upper bound on binomial coefficients: for `k ≤ n`,
`(n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k`. -/
theorem choose_le_exp_mul_div_pow {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk_pos
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk_pos.trans_le hk)
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have h1 : (n.choose k : ℝ) / (n : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hn_pos k) (Nat.cast_pos.mpr k.factorial_pos), one_mul]
      exact (le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp (Nat.choose_le_pow_div k n)
    have h2 : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one,
        div_le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos) (pow_pos hk_real_pos k), one_mul]
      exact (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp
        (Real.pow_div_factorial_le_exp (k : ℝ) hk_real_pos.le k)
    calc (n.choose k : ℝ)
        = ((n.choose k : ℝ) / (n : ℝ) ^ k) * (n : ℝ) ^ k :=
          (div_mul_cancel₀ _ (pow_pos hn_pos k).ne').symm
      _ ≤ (Real.exp 1 / (k : ℝ)) ^ k * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (pow_pos hn_pos k).le
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
          rw [← mul_pow, div_mul_eq_mul_div]

end BinomBound

/-! ### 2. Relative Maximum Degree $d_i(\mathcal{U})$ -/

section RelMaxDegree
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The relative maximum `i`-degree `d_i(𝒰) = c_i(𝒰) / |𝒰|` of a finite set family `𝒰`. -/
noncomputable def relMaxDegreeAt (𝒰 : Finset (Finset α)) (i : ℕ) : ℝ :=
  (𝒰.maxDegreeAt i : ℝ) / (#𝒰 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2507_18629.relMaxDegreeAt`. -/
theorem relMaxDegreeAt_def (𝒰 : Finset (Finset α)) (i : ℕ) :
    relMaxDegreeAt 𝒰 i = (𝒰.maxDegreeAt i : ℝ) / (#𝒰 : ℝ) := by rfl

/-- For any nonempty set family `𝒰`, `d_0(𝒰) = 1`. -/
@[simp] theorem relMaxDegreeAt_zero {𝒰 : Finset (Finset α)} (h𝒰 : 𝒰.Nonempty) :
    relMaxDegreeAt 𝒰 0 = 1 := by
  rw [relMaxDegreeAt_def, maxDegreeAt_zero, div_self (Nat.cast_ne_zero.mpr h𝒰.card_pos.ne')]

/-- The relative maximum `i`-degree `d_i(𝒰)` is nonnegative. -/
theorem relMaxDegreeAt_nonneg (𝒰 : Finset (Finset α)) (i : ℕ) :
    0 ≤ relMaxDegreeAt 𝒰 i := by
  rw [relMaxDegreeAt_def]; positivity

/-- The relative maximum `i`-degree `d_i(𝒰)` is at most `1`. -/
theorem relMaxDegreeAt_le_one (𝒰 : Finset (Finset α)) (i : ℕ) :
    relMaxDegreeAt 𝒰 i ≤ 1 := by
  rw [relMaxDegreeAt_def]
  by_cases h𝒰 : 𝒰.Nonempty
  · rw [div_le_one (Nat.cast_pos.mpr h𝒰.card_pos)]
    exact_mod_cast maxDegreeAt_le_iff.mpr fun X _ ↦ card_starAt_le_card 𝒰 X
  · have hemp : 𝒰 = ∅ := not_nonempty_iff_eq_empty.mp h𝒰
    simp [hemp]

/-- For any nonempty set family `𝒰`, `|𝒰| * d_i(𝒰) = c_i(𝒰)`. -/
theorem mul_relMaxDegreeAt {𝒰 : Finset (Finset α)} (h𝒰 : 𝒰.Nonempty) (i : ℕ) :
    (#𝒰 : ℝ) * relMaxDegreeAt 𝒰 i = (𝒰.maxDegreeAt i : ℝ) := by
  have hne : (#𝒰 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒰.card_pos.ne'
  rw [relMaxDegreeAt_def, mul_div_cancel₀ _ hne]

/-- Every `i`-element subset `X` satisfies `|𝒰[X]| ≤ |𝒰| * d_i(𝒰)`. -/
theorem card_starAt_le_mul_relMaxDegreeAt (𝒰 : Finset (Finset α)) {X : Finset α} {i : ℕ}
    (hX : #X = i) :
    (#(𝒰.starAt X) : ℝ) ≤ (#𝒰 : ℝ) * relMaxDegreeAt 𝒰 i := by
  by_cases h𝒰 : 𝒰.Nonempty
  · rw [mul_relMaxDegreeAt h𝒰]
    exact_mod_cast card_starAt_le_maxDegreeAt 𝒰 hX
  · have hemp : 𝒰 = ∅ := not_nonempty_iff_eq_empty.mp h𝒰
    have hstar : 𝒰.starAt X = ∅ := subset_empty.mp (hemp ▸ starAt_subset 𝒰 X)
    rw [hstar, hemp]; simp

end RelMaxDegree

/-! ### 3. `(r, t)`-Spread Set Families and Exact-Size Counterexample -/

section RTSpread
variable {α : Type*} [DecidableEq α]

/-- A set family `𝒜` is `(r, t)`-spread (`r > 0`) if for every subset `T` of cardinality at most
`t` and every subset `S`, `|(𝒜.linkAt T)[S]| ≤ r⁻¹ ^ |S| * |𝒜.linkAt T|`. -/
def IsRTSpread (r : ℝ) (t : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  0 < r ∧ ∀ T : Finset α, #T ≤ t → ∀ S : Finset α,
    (#((𝒜.linkAt T).starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.linkAt T) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2507_18629.IsRTSpread`. -/
theorem isRTSpread_def (r : ℝ) (t : ℕ) (𝒜 : Finset (Finset α)) :
    IsRTSpread r t 𝒜 =
      (0 < r ∧ ∀ T : Finset α, #T ≤ t → ∀ S : Finset α,
        (#((𝒜.linkAt T).starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.linkAt T) : ℝ)) := by rfl

/-- Simp characterization of `Papers.arxiv_2507_18629.IsRTSpread`. -/
@[simp, grind =] theorem isRTSpread_iff {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)} :
    IsRTSpread r t 𝒜 ↔
      0 < r ∧ ∀ T : Finset α, #T ≤ t → ∀ S : Finset α,
        (#((𝒜.linkAt T).starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.linkAt T) : ℝ) := by rfl

/-- Downward monotonicity of `(r, t)`-spreadness in the size parameter `t`. -/
theorem IsRTSpread.mono_right {r : ℝ} {t t' : ℕ} {𝒜 : Finset (Finset α)}
    (ht : t' ≤ t) (h : IsRTSpread r t 𝒜) : IsRTSpread r t' 𝒜 :=
  ⟨h.1, fun T hT ↦ h.2 T (hT.trans ht)⟩

/-- Downward monotonicity of `(r, t)`-spreadness in the spread parameter `r > 0`. -/
theorem IsRTSpread.of_le {r r' : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)}
    (hr' : 0 < r') (hle : r' ≤ r) (h : IsRTSpread r t 𝒜) : IsRTSpread r' t 𝒜 :=
  ⟨hr', fun T hT S ↦ (h.2 T hT S).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr h.1.le) (inv_anti₀ hr' hle) #S) (Nat.cast_nonneg _))⟩

/-- Every nonempty `(r, t)`-spread set family is `r`-spread. -/
theorem IsRTSpread.isRSpread {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)}
    (hne : 𝒜.Nonempty) (h : IsRTSpread r t 𝒜) : 𝒜.IsRSpread r := by
  rw [isRSpread_iff]
  refine ⟨h.1, hne, fun S ↦ ?_⟩
  have h0 := h.2 ∅ (Nat.zero_le t) S
  rwa [card_starAt_linkAt_of_disjoint 𝒜 (disjoint_empty_left S), empty_union,
    card_linkAt, starAt_empty] at h0

/-- Every nonempty link `𝒜.linkAt T` at a set `T` with `#T ≤ t` of an `(r, t)`-spread family
is `r`-spread. -/
theorem IsRTSpread.isRSpread_linkAt {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRTSpread r t 𝒜) {T : Finset α} (hT : #T ≤ t) (hne : (𝒜.linkAt T).Nonempty) :
    (𝒜.linkAt T).IsRSpread r :=
  isRSpread_iff.mpr ⟨h.1, hne, h.2 T hT⟩

/-- Star decay across disjoint unions for `(r, t)`-spread families: whenever `#T ≤ t` and
`Disjoint T S`, `|𝒜[T ∪ S]| ≤ r⁻¹ ^ |S| * |𝒜[T]|`. -/
theorem IsRTSpread.starAt_union_le {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRTSpread r t 𝒜) {T S : Finset α} (hT : #T ≤ t) (hTS : Disjoint T S) :
    (#(𝒜.starAt (T ∪ S)) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.starAt T) : ℝ) := by
  rw [← card_starAt_linkAt_of_disjoint 𝒜 hTS, ← card_linkAt 𝒜 T]
  exact h.2 T hT S

/-- Iterated link identity for disjoint conditioning sets `T` and `T'`. -/
theorem linkAt_linkAt_of_disjoint (𝒜 : Finset (Finset α)) {T T' : Finset α}
    (hTT' : Disjoint T T') :
    (𝒜.linkAt T).linkAt T' = 𝒜.linkAt (T ∪ T') := by
  ext P
  simp only [mem_linkAt, disjoint_union_right, disjoint_union_left]
  refine ⟨fun ⟨hPT', ⟨hPT, _⟩, hmem⟩ ↦
      ⟨⟨hPT, hPT'⟩, by simpa [union_assoc, union_comm T] using hmem⟩,
    fun ⟨⟨hPT, hPT'⟩, hmem⟩ ↦
      ⟨hPT', ⟨hPT, hTT'.symm⟩, by simpa [union_assoc, union_comm T] using hmem⟩⟩

/-- Taking a link at `T` shifts `(r, t)`-spreadness to `(r, t')`-spreadness whenever
`#T + t' ≤ t`. -/
theorem IsRTSpread.linkAt {r : ℝ} {t t' : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRTSpread r t 𝒜) {T : Finset α} (hT : #T + t' ≤ t) :
    IsRTSpread r t' (𝒜.linkAt T) := by
  refine ⟨h.1, fun T' hT' S ↦ ?_⟩
  by_cases hTT' : Disjoint T T'
  · rw [linkAt_linkAt_of_disjoint 𝒜 hTT']
    refine h.2 (T ∪ T') ?_ S
    exact (card_union_le T T').trans (Nat.add_le_add_left hT' #T |>.trans hT)
  · have hemp : (𝒜.linkAt T).linkAt T' = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
      obtain ⟨_, hmem⟩ := mem_linkAt.mp hP
      exact hTT' (disjoint_union_left.mp (mem_linkAt.mp hmem).1).2.symm
    have hstar : ((𝒜.linkAt T).linkAt T').starAt S = ∅ :=
      subset_empty.mp (hemp ▸ starAt_subset _ S)
    rw [hstar, hemp]
    simp

/-- Literal exact-size `(r, t)`-spread predicate requiring `𝒜.linkAt T` to satisfy the `r`-spread
inequality only for subsets `T` of exact cardinality `t`. -/
def IsExactSizeTSpread (r : ℝ) (t : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  0 < r ∧ ∀ T : Finset α, #T = t → ∀ S : Finset α,
    (#((𝒜.linkAt T).starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.linkAt T) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2507_18629.IsExactSizeTSpread`. -/
theorem isExactSizeTSpread_def (r : ℝ) (t : ℕ) (𝒜 : Finset (Finset α)) :
    IsExactSizeTSpread r t 𝒜 =
      (0 < r ∧ ∀ T : Finset α, #T = t → ∀ S : Finset α,
        (#((𝒜.linkAt T).starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.linkAt T) : ℝ)) := by rfl

/-- Simp characterization of `Papers.arxiv_2507_18629.IsExactSizeTSpread`. -/
@[simp, grind =] theorem isExactSizeTSpread_iff {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)} :
    IsExactSizeTSpread r t 𝒜 ↔
      0 < r ∧ ∀ T : Finset α, #T = t → ∀ S : Finset α,
        (#((𝒜.linkAt T).starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#(𝒜.linkAt T) : ℝ) := by rfl

/-- Every `(r, t)`-spread family satisfies `IsExactSizeTSpread r t`. -/
theorem IsRTSpread.isExactSizeTSpread {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRTSpread r t 𝒜) : IsExactSizeTSpread r t 𝒜 :=
  ⟨h.1, fun T hT ↦ h.2 T hT.le⟩

end RTSpread

section RTSpreadFintype
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every `(r, t)`-spread set family on a finite ground type is weakly `(r, t')`-spread for every
`t' ≤ t`. -/
theorem IsRTSpread.isWeaklySpread {r : ℝ} {t t' : ℕ} {𝒜 : Finset (Finset α)}
    (ht' : t' ≤ t) (h : IsRTSpread r t 𝒜) : 𝒜.IsWeaklySpread r t' := by
  rw [isWeaklySpread_iff]
  refine ⟨h.1, fun U hU ↦ ?_⟩
  obtain ⟨T, hTU, hTcard⟩ := exists_subset_card_eq hU
  have hUS : T ∪ (U \ T) = U := union_sdiff_of_subset hTU
  have hS_card : #(U \ T) = #U - t' := by rw [card_sdiff_of_subset hTU, hTcard]
  calc (#(𝒜.starAt U) : ℝ)
      = (#(𝒜.starAt (T ∪ (U \ T))) : ℝ) := by rw [hUS]
    _ ≤ r⁻¹ ^ #(U \ T) * (#(𝒜.starAt T) : ℝ) :=
        h.starAt_union_le (hTcard.le.trans ht') disjoint_sdiff_self_right
    _ ≤ r⁻¹ ^ (#U - t') * (𝒜.maxDegreeAt t' : ℝ) := by
        rw [hS_card]
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_starAt_le_maxDegreeAt 𝒜 hTcard)
          (pow_nonneg (inv_nonneg.mpr h.1.le) _)

/-- Maximum degree decay for `(r, t)`-spread families: whenever `j ≤ t` and `j ≤ i`,
`c_i(𝒰) ≤ r⁻¹ ^ (i - j) * c_j(𝒰)`. -/
theorem IsRTSpread.maxDegreeAt_le {r : ℝ} {t i j : ℕ} {𝒰 : Finset (Finset α)}
    (h : IsRTSpread r t 𝒰) (hj : j ≤ t) (hji : j ≤ i) :
    (𝒰.maxDegreeAt i : ℝ) ≤ r⁻¹ ^ (i - j) * (𝒰.maxDegreeAt j : ℝ) := by
  by_cases hi : i ≤ Fintype.card α
  · obtain ⟨U, hUcard, hUmax⟩ := exists_card_starAt_eq_maxDegreeAt 𝒰 hi
    obtain ⟨T, hTU, hTcard⟩ := exists_subset_card_eq (hUcard ▸ hji)
    have hUS : T ∪ (U \ T) = U := union_sdiff_of_subset hTU
    have hScard : #(U \ T) = i - j := by rw [card_sdiff_of_subset hTU, hUcard, hTcard]
    calc (𝒰.maxDegreeAt i : ℝ)
        = (#(𝒰.starAt (T ∪ (U \ T))) : ℝ) := by rw [hUS, hUmax]
      _ ≤ r⁻¹ ^ #(U \ T) * (#(𝒰.starAt T) : ℝ) :=
          h.starAt_union_le (hTcard.le.trans hj) disjoint_sdiff_self_right
      _ ≤ r⁻¹ ^ (i - j) * (𝒰.maxDegreeAt j : ℝ) := by
          rw [hScard]
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast card_starAt_le_maxDegreeAt 𝒰 hTcard)
            (pow_nonneg (inv_nonneg.mpr h.1.le) _)
  · have hzero : 𝒰.maxDegreeAt i = 0 := Nat.le_zero.mp <|
      maxDegreeAt_le_iff.mpr fun X hX ↦ absurd (hX ▸ card_le_univ X) hi
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr h.1.le) _) (Nat.cast_nonneg _)

/-- Relative maximum degree decay for `(r, t)`-spread families: whenever `j ≤ t` and `j < i`,
`d_i(𝒰) ≤ r⁻¹ ^ (i - j) * d_j(𝒰)`. -/
theorem IsRTSpread.relMaxDegreeAt_le {r : ℝ} {t i j : ℕ} {𝒰 : Finset (Finset α)}
    (h : IsRTSpread r t 𝒰) (hj : j ≤ t) (hji : j < i) :
    relMaxDegreeAt 𝒰 i ≤ r⁻¹ ^ (i - j) * relMaxDegreeAt 𝒰 j := by
  rw [relMaxDegreeAt_def, relMaxDegreeAt_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.maxDegreeAt_le hj hji.le) (Nat.cast_nonneg _)

/-- On `Fin 4`, the `3`-uniform nonempty family `𝒰 = {{0, 1, 2}, {0, 1, 3}}` satisfies the
exact-size `(10, 3)`-spread condition `IsExactSizeTSpread 10 3 𝒰`, yet violates the relative
maximum degree inequality `d_2(𝒰) ≤ 10⁻¹ ^ (2 - 0) * d_0(𝒰)`. -/
theorem exists_isExactSizeTSpread_not_relMaxDegreeAt_le_fin_four :
    ∃ 𝒰 : Finset (Finset (Fin 4)),
      𝒰.Nonempty ∧ (𝒰 : Set (Finset (Fin 4))).Sized 3 ∧
      IsExactSizeTSpread 10 3 𝒰 ∧
      ¬ (relMaxDegreeAt 𝒰 2 ≤ (10 : ℝ)⁻¹ ^ (2 - 0) * relMaxDegreeAt 𝒰 0) := by
  let A₁ : Finset (Fin 4) := {0, 1, 2}
  let A₂ : Finset (Fin 4) := {0, 1, 3}
  let 𝒰 : Finset (Finset (Fin 4)) := {A₁, A₂}
  have h𝒰_ne : 𝒰.Nonempty := ⟨A₁, by simp [𝒰]⟩
  have hsz : (𝒰 : Set (Finset (Fin 4))).Sized 3 := fun A hA ↦ by
    rcases mem_insert.mp hA with rfl | hA2
    · decide
    · rw [mem_singleton.mp hA2]; decide
  refine ⟨𝒰, h𝒰_ne, hsz, ⟨by norm_num, fun T hT S ↦ ?_⟩, ?_⟩
  · by_cases hS : S = ∅
    · subst hS; simp
    · have hemp : (𝒰.linkAt T).starAt S = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
        obtain ⟨hPlink, hSP⟩ := mem_starAt.mp hP
        obtain ⟨hdisj, hmem⟩ := mem_linkAt.mp hPlink
        have hcard : #(P ∪ T) = 3 := hsz hmem
        rw [card_union_of_disjoint hdisj, hT] at hcard
        exact hS (subset_empty.mp ((card_eq_zero.mp (by omega : #P = 0)) ▸ hSP))
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  · have hcard𝒰 : #𝒰 = 2 := card_pair (by decide : A₁ ≠ A₂)
    let X : Finset (Fin 4) := {0, 1}
    have hstarX : 𝒰.starAt X = 𝒰 := by
      ext A; simp only [mem_starAt, and_iff_left_iff_imp]; intro hA
      rcases mem_insert.mp hA with rfl | hA2
      · decide
      · rw [mem_singleton.mp hA2]; decide
    have hmax2 : 2 ≤ 𝒰.maxDegreeAt 2 := by
      have hle := card_starAt_le_maxDegreeAt 𝒰 (by decide : #X = 2)
      rwa [hstarX, hcard𝒰] at hle
    have hd2 : (1 : ℝ) ≤ relMaxDegreeAt 𝒰 2 := by
      rw [relMaxDegreeAt_def, hcard𝒰, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ≤ (𝒰.maxDegreeAt 2 : ℝ) := by exact_mod_cast hmax2
      linarith
    rw [relMaxDegreeAt_zero h𝒰_ne]; intro hbad
    linarith [show (10 : ℝ)⁻¹ ^ (2 - 0) * 1 = 1 / 100 by norm_num]

end RTSpreadFintype

/-! ### 4. Finding a Spread Subfamily Link -/

section FindSpreadLink

/-- **Finding a Spread Link**: for any `r`-spread family `𝒰`, any nonempty subfamily `𝒜 ⊆ 𝒰`,
and any `0 < r' < r`, there exists a finite set `S` such that `𝒜.linkAt S` is `r'`-spread and
`(#S : ℝ) ≤ (Real.log (#𝒰 : ℝ) - Real.log (#𝒜 : ℝ)) / (Real.log r - Real.log r')`. -/
theorem exists_linkAt_isRSpread_and_card_le {α : Type*} [DecidableEq α]
    {r r' : ℝ} {𝒰 𝒜 : Finset (Finset α)}
    (h𝒰 : 𝒰.IsRSpread r) (h𝒜_sub : 𝒜 ⊆ 𝒰) (h𝒜_ne : 𝒜.Nonempty)
    (hr' : 0 < r') (hlt : r' < r) :
    ∃ S : Finset α,
      (𝒜.linkAt S).IsRSpread r' ∧
      (#S : ℝ) ≤ (Real.log (#𝒰 : ℝ) - Real.log (#𝒜 : ℝ)) / (Real.log r - Real.log r') := by
  obtain ⟨hr, h𝒰_ne, h𝒰_sp⟩ := isRSpread_iff.mp h𝒰
  let U : Finset α := 𝒜.biUnion id
  let score : Finset α → ℝ := fun X ↦ (r') ^ #X * (#(𝒜.starAt X) : ℝ)
  obtain ⟨S, -, hS_max⟩ :=
    exists_max_image U.powerset score ⟨∅, mem_powerset.mpr (empty_subset U)⟩
  have hS_empty : (#𝒜 : ℝ) ≤ (r') ^ #S * (#(𝒜.starAt S) : ℝ) := by
    simpa [score] using hS_max ∅ (mem_powerset.mpr (empty_subset U))
  have h𝒜_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr h𝒜_ne.card_pos
  have hS_star_pos : (0 : ℝ) < (#(𝒜.starAt S) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : #(𝒜.starAt S) = 0 := Nat.le_zero.mp (by exact_mod_cast hle)
    simp only [h0, Nat.cast_zero, mul_zero] at hS_empty; linarith
  have hlink_ne : (𝒜.linkAt S).Nonempty := by
    rw [← card_pos, card_linkAt]; exact_mod_cast hS_star_pos
  refine ⟨S, isRSpread_iff.mpr ⟨hr', hlink_ne, fun X ↦ ?_⟩, ?_⟩
  · by_cases hSX : Disjoint S X
    · rw [card_starAt_linkAt_of_disjoint 𝒜 hSX, card_linkAt]
      by_cases hsubU : S ∪ X ⊆ U
      · have hmax_SX := hS_max (S ∪ X) (mem_powerset.mpr hsubU)
        dsimp only [score] at hmax_SX
        rw [card_union_of_disjoint hSX, pow_add] at hmax_SX
        have hmul := mul_le_mul_of_nonneg_left hmax_SX
          (inv_nonneg.mpr (pow_nonneg hr'.le (#S + #X)))
        have hlhs : ((r' ^ (#S + #X))⁻¹) * (r' ^ #S * r' ^ #X * (#(𝒜.starAt (S ∪ X)) : ℝ)) =
            (#(𝒜.starAt (S ∪ X)) : ℝ) := by
          rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hr'.ne')
            (pow_ne_zero _ hr'.ne')), one_mul]
        have hrhs : ((r' ^ (#S + #X))⁻¹) * (r' ^ #S * (#(𝒜.starAt S) : ℝ)) =
            (r')⁻¹ ^ #X * (#(𝒜.starAt S) : ℝ) := by
          rw [pow_add, mul_inv, mul_comm ((r' ^ #S)⁻¹), mul_assoc, ← mul_assoc ((r' ^ #S)⁻¹),
            inv_mul_cancel₀ (pow_ne_zero _ hr'.ne'), one_mul, inv_pow]
        linarith
      · have hemp : 𝒜.starAt (S ∪ X) = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦
          hsubU ((mem_starAt.mp hA).2.trans fun _ hx ↦
            mem_biUnion.mpr ⟨A, (mem_starAt.mp hA).1, hx⟩)
        rw [hemp, card_empty, Nat.cast_zero]; positivity
    · have hemp : (𝒜.linkAt S).starAt X = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hSX ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  · have hstar_le : (#(𝒜.starAt S) : ℝ) ≤ r⁻¹ ^ #S * (#𝒰 : ℝ) :=
      (by exact_mod_cast card_le_card (starAt_mono h𝒜_sub S) :
        (#(𝒜.starAt S) : ℝ) ≤ (#(𝒰.starAt S) : ℝ)).trans (h𝒰_sp S)
    have hcomb : (#𝒜 : ℝ) ≤ (r') ^ #S * (r⁻¹ ^ #S * (#𝒰 : ℝ)) :=
      hS_empty.trans (mul_le_mul_of_nonneg_left hstar_le (pow_nonneg hr'.le #S))
    have hratio_pos : 0 < (r / r') ^ #S := pow_pos (div_pos hr hr') #S
    have hprod_le : (r / r') ^ #S * (#𝒜 : ℝ) ≤ (#𝒰 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcomb hratio_pos.le
      have hsimp : (r / r') ^ #S * ((r') ^ #S * (r⁻¹ ^ #S * (#𝒰 : ℝ))) = (#𝒰 : ℝ) := by
        calc (r / r') ^ #S * ((r') ^ #S * (r⁻¹ ^ #S * (#𝒰 : ℝ)))
            = ((r / r') * r' * r⁻¹) ^ #S * (#𝒰 : ℝ) := by rw [mul_pow, mul_pow]; ring
          _ = (#𝒰 : ℝ) := by rw [show (r / r') * r' * r⁻¹ = 1 by field_simp, one_pow, one_mul]
      linarith
    have hlog := Real.log_le_log (mul_pos hratio_pos h𝒜_pos) hprod_le
    rw [Real.log_mul hratio_pos.ne' h𝒜_pos.ne', Real.log_pow,
      Real.log_div hr.ne' hr'.ne'] at hlog
    rw [le_div_iff₀ (sub_pos.mpr (Real.log_lt_log hr' hlt))]
    linarith

end FindSpreadLink

end Papers.arxiv_2507_18629
