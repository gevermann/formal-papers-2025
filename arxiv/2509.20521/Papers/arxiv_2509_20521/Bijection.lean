module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Augustine Munagi, "Scaled
   Arndt Compositions", arXiv:2509.20521 (v1, 2025-09-24), https://arxiv.org/abs/2509.20521v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Floor

/-!
# Scaled Arndt Compositions and Congruence-Restricted Bijection

This module formalizes the combinatorial definitions, scaling properties, explicit block bijection,
concrete enumerations, and affine shift generalization from Brian Hopkins and Augustine Munagi,
*Scaled Arndt Compositions* (`arXiv:2509.20521v1`), under standard Lean axioms.

For positive integers $s$ and $t$, a composition $c = (c_1, \dots, c_\ell)$ of $n$ is a *scaled
Arndt composition* if $s c_{2i-1} > t c_{2i}$ for every pair index $i$ with $2i \le \ell$ (in
0-based indexing on `c.blocks`, $t \cdot c_{2i+1} < s \cdot c_{2i}$ whenever $2i + 1 < \ell$).
Writing $b = q s + r$ with $0 \le r < s$ for the second entry of each pair $(a, b)$, the condition
$t b < s a$ is equivalent to $q t + \lceil (r t + 1) / s \rceil \le a$, and the pair assignment
$$(a, b) \longmapsto \bigl(1^{a - q t - \lceil (r t + 1)/s \rceil},\;
  q(s + t) + r + \lceil (r t + 1)/s \rceil\bigr)$$
together with $c \mapsto 1^c$ on a trailing singleton establishes a bijection onto compositions of
$n$ whose parts are congruent modulo $s + t$ to $r + \lceil (r t + 1)/s \rceil$ for some
$0 \le r < s$. Notably, this bijection holds for all positive integers $s$ and $t$, without
requiring $\gcd(s, t) = 1$.

## Main declarations

* `Papers.arxiv_2509_20521.IsScaledArndt`, `Papers.arxiv_2509_20521.IsScaledArndtBlocks`:
  scaled Arndt condition on `Composition n` and on raw block lists.
* `Papers.arxiv_2509_20521.scaledArndtCompositions`,
  `Papers.arxiv_2509_20521.scaledArndtCount`: finite set $A_{s,t}(n)$ and count $a_{s,t}(n)$,
  with scaling invariance (`isScaledArndt_mul_left`, `scaledArndtCompositions_div_gcd`,
  `scaledArndtCount_div_gcd`) and elementary bounds (`scaledArndtCount_bounds`).
* `Papers.arxiv_2509_20521.ceil_mul_add_one_div`, `Papers.arxiv_2509_20521.residueTerm`:
  residue representatives $r + \lceil (r t + 1)/s \rceil = r + (\lfloor r t / s \rfloor + 1)$,
  strict monotonicity (`residueTerm_strictMono`), and range bounds (`residueTerm_lt_add`).
* `Papers.arxiv_2509_20521.IsAllowedResiduePart`,
  `Papers.arxiv_2509_20521.IsCongruenceRestricted`,
  `Papers.arxiv_2509_20521.congruenceCompositions`,
  `Papers.arxiv_2509_20521.congruenceCompositionCount`: compositions with parts in the allowed
  residue classes modulo $s + t$.
* `Papers.arxiv_2509_20521.toCongruenceBlocks`, `Papers.arxiv_2509_20521.ofCongruenceBlocks`,
  `Papers.arxiv_2509_20521.scaledArndtEquivCongruence`,
  `Papers.arxiv_2509_20521.scaledArndtCount_eq_congruenceCompositionCount`: the explicit pair
  bijection and equality of counts for all $0 < s$ and $0 < t$.
* `Papers.arxiv_2509_20521.IsAffineScaledArndt`,
  `Papers.arxiv_2509_20521.affineScaledArndtCompositions`,
  `Papers.arxiv_2509_20521.affineScaledArndtCount`: affine-shifted scaled Arndt compositions
  satisfying $t c_{2i} + k < s c_{2i-1}$ for $k \in \mathbb{Z}$.

## Source correspondence

* Section 2 definitions, scaling invariance, and separating examples (`HMx.tex`, lines 39--44,
  110, 112): `IsScaledArndt`, `scaledArndtCompositions_mul_left`, `scaledArndtCount_div_gcd`,
  `scaledArndtCount_zero`, `scaledArndtCount_bounds`,
  `comp321_mem_scaledArndt_one_one_and_not_two_three`,
  `comp34_mem_scaledArndt_three_two_and_not_one_one`.
* Theorem 1 (`\label{big}`, `HMx.tex`, lines 45--59): `scaledArndtEquivCongruence`,
  `scaledArndtCount_eq_congruenceCompositionCount`.
* Table 1 (`\label{big23}`, `HMx.tex`, lines 61--74): `image_blocks_scaledArndtCompositions_2_3_6`,
  `scaledArndtCount_2_3_6`, `table1_bijection_images`,
  `image_blocks_congruenceCompositions_2_3_6`.
* Table 2 (`\label{bigex}`, `HMx.tex`, lines 76--91, 125): `residueTerm_zero`,
  `residueTerm_one_right`, `residueTerm_two_three`.
* Section 3 (`HMx.tex`, lines 145--150): `IsAffineScaledArndt`,
  `affineScaledArndtCompositions_zero`, `affineScaledArndtCount_anti_shift`,
  `affineScaledArndtCount_two_three_strict_lt`.

## Formalization Notes

In the proof prose of Theorem 1 (`HMx.tex`, lines 52 and 54), parts $d > 1$ emitted by or
decomposed in the bijection are described with $1 \le r \le s - 1$; when $s \mid b$ (so $r = 0$
and $q = b / s \ge 1$), the emitted part $d = q(s + t) + 1 > 1$ has $r = 0$, matching the Theorem 1
statement ($0 \le r \le s - 1$) and the entry $(4, 2) \mapsto (6)$ in Table 1.
The formal inverse map `ofCongruenceBlocks` handles all $0 \le r < s$ uniformly.
-/

public section

namespace Papers.arxiv_2509_20521

open scoped Finset

/-! ### Scaled Arndt compositions -/

/-- A composition `c` of `n` is a scaled Arndt composition with parameters `(s, t)` if every
consecutive odd-even pair of parts satisfies `t * c.blocks[2 * i + 1] < s * c.blocks[2 * i]`. For
a composition with an odd number of parts, the final block is unpaired. -/
def IsScaledArndt (s t : ℕ) {n : ℕ} (c : Composition n) : Prop :=
  ∀ (i : ℕ) (hi : 2 * i + 1 < c.length),
    t * c.blocks[2 * i + 1] < s * c.blocks[2 * i]'(Nat.lt_of_succ_lt hi)

/-- Unfolding characterization of `IsScaledArndt`. -/
theorem isScaledArndt_def (s t : ℕ) {n : ℕ} (c : Composition n) :
    IsScaledArndt s t c ↔
      ∀ (i : ℕ) (hi : 2 * i + 1 < c.length),
        t * c.blocks[2 * i + 1] < s * c.blocks[2 * i]'(Nat.lt_of_succ_lt hi) := by
  rfl

/-- Pairwise scaled Arndt condition on a raw list of blocks: each consecutive pair `a :: b :: rest`
satisfies `t * b < s * a`, while `[]` and `[a]` hold vacuously. -/
def IsScaledArndtBlocks (s t : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => t * b < s * a ∧ IsScaledArndtBlocks s t rest

@[simp]
theorem isScaledArndtBlocks_nil (s t : ℕ) : IsScaledArndtBlocks s t [] := by
  trivial

@[simp]
theorem isScaledArndtBlocks_singleton (s t a : ℕ) : IsScaledArndtBlocks s t [a] := by
  trivial

@[simp]
theorem isScaledArndtBlocks_cons_cons (s t a b : ℕ) (rest : List ℕ) :
    IsScaledArndtBlocks s t (a :: b :: rest) ↔ t * b < s * a ∧ IsScaledArndtBlocks s t rest := by
  rfl

/-- Decidability of `IsScaledArndtBlocks` by structural pair recursion. -/
instance instDecidableIsScaledArndtBlocks (s t : ℕ) :
    ∀ l : List ℕ, Decidable (IsScaledArndtBlocks s t l)
  | [] => isTrue (isScaledArndtBlocks_nil s t)
  | [a] => isTrue (isScaledArndtBlocks_singleton s t a)
  | a :: b :: rest =>
      let _ := instDecidableIsScaledArndtBlocks s t rest
      decidable_of_iff (t * b < s * a ∧ IsScaledArndtBlocks s t rest)
        (isScaledArndtBlocks_cons_cons s t a b rest).symm

/-- Equivalence between the recursive list predicate `IsScaledArndtBlocks` and indexed pair
inequalities on any list of natural numbers. -/
theorem isScaledArndtBlocks_iff_forall (s t : ℕ) :
    ∀ l : List ℕ,
      IsScaledArndtBlocks s t l ↔
        ∀ (i : ℕ) (hi : 2 * i + 1 < l.length),
          t * l[2 * i + 1] < s * l[2 * i]'(Nat.lt_of_succ_lt hi)
  | [] => by simp
  | [_] => by simp
  | a :: b :: rest => by
      rw [isScaledArndtBlocks_cons_cons, isScaledArndtBlocks_iff_forall s t rest]
      constructor
      · rintro ⟨hab, hrest⟩ (_ | j) hi
        · simpa using hab
        · have hj : 2 * j + 1 < rest.length := by simp only [List.length_cons] at hi; lia
          have h1 : (a :: b :: rest)[2 * (j + 1) + 1] = rest[2 * j + 1] := by
            change (a :: b :: rest)[(2 * j + 1) + 2] = rest[2 * j + 1]; simp
          have h0 : (a :: b :: rest)[2 * (j + 1)]'(Nat.lt_of_succ_lt hi) =
              rest[2 * j]'(Nat.lt_of_succ_lt hj) := by
            change (a :: b :: rest)[2 * j + 2] = rest[2 * j]; simp
          rw [h1, h0]
          exact hrest j hj
      · intro hall
        refine ⟨by simpa using hall 0 (by simp), fun j hj ↦ ?_⟩
        have hi : 2 * (j + 1) + 1 < (a :: b :: rest).length := by simp only [List.length_cons]; lia
        have hstep := hall (j + 1) hi
        have h1 : (a :: b :: rest)[2 * (j + 1) + 1] = rest[2 * j + 1] := by
          change (a :: b :: rest)[(2 * j + 1) + 2] = rest[2 * j + 1]; simp
        have h0 : (a :: b :: rest)[2 * (j + 1)]'(Nat.lt_of_succ_lt hi) =
            rest[2 * j]'(Nat.lt_of_succ_lt hj) := by
          change (a :: b :: rest)[2 * j + 2] = rest[2 * j]; simp
        rwa [h1, h0] at hstep

/-- Bridge between `IsScaledArndt` on a composition and `IsScaledArndtBlocks` on its block list. -/
theorem isScaledArndt_iff_blocks (s t : ℕ) {n : ℕ} (c : Composition n) :
    IsScaledArndt s t c ↔ IsScaledArndtBlocks s t c.blocks :=
  (isScaledArndtBlocks_iff_forall s t c.blocks).symm

/-- Decidability of `IsScaledArndt s t` on `Composition n`. -/
instance instDecidablePredIsScaledArndt (s t n : ℕ) :
    DecidablePred (IsScaledArndt s t (n := n)) :=
  fun c ↦ decidable_of_iff (IsScaledArndtBlocks s t c.blocks) (isScaledArndt_iff_blocks s t c).symm

/-- The finite set $A_{s,t}(n)$ of scaled Arndt compositions of `n`. -/
def scaledArndtCompositions (s t n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (IsScaledArndt s t)

@[simp, grind =]
theorem mem_scaledArndtCompositions {s t n : ℕ} {c : Composition n} :
    c ∈ scaledArndtCompositions s t n ↔ IsScaledArndt s t c := by
  simp [scaledArndtCompositions]

/-- The number $a_{s,t}(n) = |A_{s,t}(n)|$ of scaled Arndt compositions of `n`. -/
def scaledArndtCount (s t n : ℕ) : ℕ :=
  #(scaledArndtCompositions s t n)

/-- Unfolding characterization of `scaledArndtCount`. -/
theorem scaledArndtCount_def (s t n : ℕ) :
    scaledArndtCount s t n = #(scaledArndtCompositions s t n) := by
  rfl

/-! ### Scaling invariance, coprime reduction, and elementary bounds -/

/-- Multiplying both scale parameters by a positive factor `k` leaves `IsScaledArndt` unchanged. -/
@[simp]
theorem isScaledArndt_mul_left {k : ℕ} (hk : 0 < k) (s t : ℕ) {n : ℕ} (c : Composition n) :
    IsScaledArndt (k * s) (k * t) c ↔ IsScaledArndt s t c := by
  simp only [isScaledArndt_def]
  refine forall₂_congr fun i hi ↦ ?_
  rw [mul_assoc, mul_assoc, Nat.mul_lt_mul_left hk]

/-- Scaling invariance $A_{ks, kt}(n) = A_{s,t}(n)$ for every positive integer `k`. -/
theorem scaledArndtCompositions_mul_left {k : ℕ} (hk : 0 < k) (s t n : ℕ) :
    scaledArndtCompositions (k * s) (k * t) n = scaledArndtCompositions s t n := by
  ext c
  simp [hk]

/-- Scaling invariance $a_{ks, kt}(n) = a_{s,t}(n)$ for every positive integer `k`. -/
theorem scaledArndtCount_mul_left {k : ℕ} (hk : 0 < k) (s t n : ℕ) :
    scaledArndtCount (k * s) (k * t) n = scaledArndtCount s t n := by
  rw [scaledArndtCount_def, scaledArndtCompositions_mul_left hk, ← scaledArndtCount_def]

/-- Dividing both parameters by `s.gcd t` preserves the set of scaled Arndt compositions. -/
theorem scaledArndtCompositions_div_gcd (s t n : ℕ) :
    scaledArndtCompositions (s / s.gcd t) (t / s.gcd t) n = scaledArndtCompositions s t n := by
  rcases Nat.eq_zero_or_pos (s.gcd t) with hg | hg
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg
    simp
  · have hs_eq : s.gcd t * (s / s.gcd t) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s t)
    have ht_eq : s.gcd t * (t / s.gcd t) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right s t)
    calc
      scaledArndtCompositions (s / s.gcd t) (t / s.gcd t) n =
          scaledArndtCompositions (s.gcd t * (s / s.gcd t)) (s.gcd t * (t / s.gcd t)) n :=
        (scaledArndtCompositions_mul_left hg _ _ n).symm
      _ = scaledArndtCompositions s t n := by rw [hs_eq, ht_eq]

/-- Dividing both parameters by `s.gcd t` preserves the count of scaled Arndt compositions. -/
theorem scaledArndtCount_div_gcd (s t n : ℕ) :
    scaledArndtCount (s / s.gcd t) (t / s.gcd t) n = scaledArndtCount s t n := by
  rw [scaledArndtCount_def, scaledArndtCompositions_div_gcd, ← scaledArndtCount_def]

/-- When `0 < s`, dividing `(s, t)` by `s.gcd t` yields coprime parameters with the same scaled
Arndt compositions and count. -/
theorem coprime_div_gcd_and_scaledArndtCompositions_eq {s : ℕ} (hs : 0 < s) (t n : ℕ) :
    (s / s.gcd t).Coprime (t / s.gcd t) ∧
      scaledArndtCompositions (s / s.gcd t) (t / s.gcd t) n = scaledArndtCompositions s t n :=
  ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left t hs),
    scaledArndtCompositions_div_gcd s t n⟩

/-- There is a unique (empty) scaled Arndt composition of `0`, so $a_{s,t}(0) = 1$. -/
@[simp]
theorem scaledArndtCount_zero (s t : ℕ) : scaledArndtCount s t 0 = 1 := by
  have heq : scaledArndtCompositions s t 0 = Finset.univ := by
    ext c
    simp only [mem_scaledArndtCompositions, Finset.mem_univ, iff_true, isScaledArndt_def]
    intro i hi
    rw [c.length_eq_zero.mpr rfl] at hi
    exact False.elim (Nat.not_lt_zero _ hi)
  rw [scaledArndtCount_def, heq, Finset.card_univ, composition_card]
  rfl

/-- For every positive `n`, the single-block composition `(n)` belongs to $A_{s,t}(n)$. -/
theorem single_mem_scaledArndtCompositions {n : ℕ} (hn : 0 < n) (s t : ℕ) :
    Composition.single n hn ∈ scaledArndtCompositions s t n := by
  rw [mem_scaledArndtCompositions, isScaledArndt_def]
  intro i hi
  rw [Composition.single_length] at hi
  lia

/-- For every positive `n` and all `s, t`, the count satisfies $1 \le a_{s,t}(n) \le 2^{n - 1}$. -/
theorem scaledArndtCount_bounds {n : ℕ} (hn : 0 < n) (s t : ℕ) :
    1 ≤ scaledArndtCount s t n ∧ scaledArndtCount s t n ≤ 2 ^ (n - 1) := by
  constructor
  · exact Finset.card_pos.mpr ⟨Composition.single n hn, single_mem_scaledArndtCompositions hn s t⟩
  · calc
      scaledArndtCount s t n ≤ #(Finset.univ : Finset (Composition n)) :=
        Finset.card_filter_le _ _
      _ = 2 ^ (n - 1) := by rw [Finset.card_univ, composition_card]

/-! ### Congruence-class residues and restricted compositions -/

/-- The representative $m_r = r + \lceil (r t + 1) / s \rceil$ defining the allowed residue classes
modulo $s + t$. -/
def residueTerm (s t r : ℕ) : ℕ :=
  r + ⌈((r * t + 1 : ℚ) / s)⌉₊

/-- Unfolding characterization of `residueTerm`. -/
theorem residueTerm_def (s t r : ℕ) :
    residueTerm s t r = r + ⌈((r * t + 1 : ℚ) / s)⌉₊ := by
  rfl

/-- For every positive integer `s`, the rational ceiling $\lceil (r t + 1) / s \rceil$ equals the
integer quotient $r t / s + 1$. -/
theorem ceil_mul_add_one_div {s : ℕ} (hs : 0 < s) (r t : ℕ) :
    ⌈((r * t + 1 : ℚ) / s)⌉₊ = r * t / s + 1 := by
  have hs_rat : (0 : ℚ) < s := Nat.cast_pos.mpr hs
  rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero _), Nat.add_sub_cancel]
  constructor
  · rw [lt_div_iff₀ hs_rat]
    have hle : (r * t / s) * s ≤ r * t := Nat.div_mul_le_self (r * t) s
    exact_mod_cast Nat.lt_succ_of_le hle
  · rw [div_le_iff₀ hs_rat]
    have hlt : r * t < (r * t / s + 1) * s := by
      have hdiv := Nat.div_add_mod (r * t) s
      have hmod := Nat.mod_lt (r * t) hs
      lia
    exact_mod_cast Nat.succ_le_of_lt hlt

/-- Purely arithmetic expression $r + (r t / s + 1)$ for `residueTerm s t r` when `0 < s`. -/
theorem residueTerm_eq_add_div_succ {s : ℕ} (hs : 0 < s) (r t : ℕ) :
    residueTerm s t r = r + (r * t / s + 1) := by
  rw [residueTerm_def, ceil_mul_add_one_div hs]

/-- At `r = 0`, the residue representative equals `1` for every positive `s` and all `t`. -/
@[simp]
theorem residueTerm_zero {s : ℕ} (hs : 0 < s) (t : ℕ) :
    residueTerm s t 0 = 1 := by
  rw [residueTerm_eq_add_div_succ hs]
  simp

/-- For positive `s`, `residueTerm s t` is strictly increasing in the index `r`. -/
theorem residueTerm_strictMono {s : ℕ} (hs : 0 < s) (t : ℕ) :
    StrictMono (residueTerm s t) := by
  intro r₁ r₂ hr
  rw [residueTerm_eq_add_div_succ hs, residueTerm_eq_add_div_succ hs]
  have hdiv : r₁ * t / s ≤ r₂ * t / s :=
    Nat.div_le_div_right (Nat.mul_le_mul_right t hr.le)
  lia

/-- Every residue representative is at least `1` when `0 < s`. -/
theorem one_le_residueTerm {s : ℕ} (hs : 0 < s) (t r : ℕ) :
    1 ≤ residueTerm s t r := by
  rw [residueTerm_eq_add_div_succ hs]
  lia

/-- For `0 < s` and `0 < r`, the residue representative is at least `2`. -/
theorem two_le_residueTerm_of_pos {s : ℕ} (hs : 0 < s) (t : ℕ) {r : ℕ} (hr : 0 < r) :
    2 ≤ residueTerm s t r := by
  have h0 : 1 = residueTerm s t 0 := (residueTerm_zero hs t).symm
  have hlt : residueTerm s t 0 < residueTerm s t r := residueTerm_strictMono hs t hr
  lia

/-- For positive `s` and `t` and `r < s`, the residue representative lies strictly below the
modulus `s + t`. -/
theorem residueTerm_lt_add {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {r : ℕ} (hr : r < s) :
    residueTerm s t r < s + t := by
  rw [residueTerm_eq_add_div_succ hs]
  have hdiv : r * t / s < t :=
    (Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm t s]; exact Nat.mul_lt_mul_of_pos_right hr ht)
  lia

/-- When `t = 1` and `r < s`, the residue representative simplifies to `r + 1` (producing the
$s$-bonacci residue classes $1, 2, \dots, s \pmod{s + 1}$). -/
theorem residueTerm_one_right {s r : ℕ} (hr : r < s) :
    residueTerm s 1 r = r + 1 := by
  have hs : 0 < s := Nat.zero_lt_of_lt hr
  rw [residueTerm_eq_add_div_succ hs, mul_one, Nat.div_eq_of_lt hr]

/-- For `(s, t) = (2, 3)`, the two residue representatives for `r = 0, 1` are `1` and `3`. -/
theorem residueTerm_two_three :
    residueTerm 2 3 0 = 1 ∧ residueTerm 2 3 1 = 3 := by
  rw [residueTerm_eq_add_div_succ (by decide), residueTerm_eq_add_div_succ (by decide)]
  decide

/-- A part `p` belongs to an allowed congruence class for `(s, t)` if `p` is congruent modulo
`s + t` to `residueTerm s t r` for some `0 ≤ r < s`. -/
def IsAllowedResiduePart (s t p : ℕ) : Prop :=
  ∃ r < s, p ≡ residueTerm s t r [MOD (s + t)]

/-- Unfolding characterization of `IsAllowedResiduePart`. -/
theorem isAllowedResiduePart_def (s t p : ℕ) :
    IsAllowedResiduePart s t p ↔ ∃ r < s, p ≡ residueTerm s t r [MOD (s + t)] := by
  rfl

/-- Decidability of `IsAllowedResiduePart s t`. -/
instance instDecidablePredIsAllowedResiduePart (s t : ℕ) :
    DecidablePred (IsAllowedResiduePart s t) :=
  fun p ↦ decidable_of_iff (∃ r < s, p ≡ residueTerm s t r [MOD (s + t)])
    (isAllowedResiduePart_def s t p).symm

/-- A composition `c` of `n` is congruence-restricted for `(s, t)` if all of its blocks belong to
allowed residue classes modulo `s + t`. -/
def IsCongruenceRestricted (s t : ℕ) {n : ℕ} (c : Composition n) : Prop :=
  ∀ p ∈ c.blocks, IsAllowedResiduePart s t p

/-- Unfolding characterization of `IsCongruenceRestricted`. -/
theorem isCongruenceRestricted_def (s t : ℕ) {n : ℕ} (c : Composition n) :
    IsCongruenceRestricted s t c ↔ ∀ p ∈ c.blocks, IsAllowedResiduePart s t p := by
  rfl

/-- Decidability of `IsCongruenceRestricted s t` on `Composition n`. -/
instance instDecidablePredIsCongruenceRestricted (s t n : ℕ) :
    DecidablePred (IsCongruenceRestricted s t (n := n)) :=
  fun c ↦ decidable_of_iff (∀ p ∈ c.blocks, IsAllowedResiduePart s t p)
    (isCongruenceRestricted_def s t c).symm

/-- The finite set of compositions of `n` restricted to parts congruent to `residueTerm s t r`
modulo `s + t` for `0 ≤ r < s`. -/
def congruenceCompositions (s t n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (IsCongruenceRestricted s t)

@[simp, grind =]
theorem mem_congruenceCompositions {s t n : ℕ} {c : Composition n} :
    c ∈ congruenceCompositions s t n ↔ IsCongruenceRestricted s t c := by
  simp [congruenceCompositions]

/-- The number of compositions of `n` whose parts lie in the allowed congruence classes modulo
`s + t`. -/
def congruenceCompositionCount (s t n : ℕ) : ℕ :=
  #(congruenceCompositions s t n)

/-- Unfolding characterization of `congruenceCompositionCount`. -/
theorem congruenceCompositionCount_def (s t n : ℕ) :
    congruenceCompositionCount s t n = #(congruenceCompositions s t n) := by
  rfl

/-! ### Explicit pair/singleton bijection -/

/-- Closed-form inverse recovering `r` from `m = residueTerm s t r`: since
$m \cdot s + t - 1 = r(s + t) + (s + t - 1 - (r t \bmod s))$, integer division by `s + t` yields
`r` directly. -/
private def residueIndex (s t m : ℕ) : ℕ :=
  (m * s + t - 1) / (s + t)

private theorem residueIndex_residueTerm {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (r : ℕ) :
    residueIndex s t (residueTerm s t r) = r := by
  unfold residueIndex
  rw [residueTerm_eq_add_div_succ hs]
  have hdiv := Nat.div_add_mod (r * t) s
  have hmod := Nat.mod_lt (r * t) hs
  set q₀ := r * t / s
  set rem₀ := r * t % s
  have hnum : (r + (q₀ + 1)) * s + t - 1 = (s + t - 1 - rem₀) + (s + t) * r := by
    have hmul1 : (r + (q₀ + 1)) * s = r * s + s * q₀ + s := by ring
    have hmul2 : (s + t) * r = r * s + r * t := by ring
    lia
  have hrem_lt : s + t - 1 - rem₀ < s + t := by lia
  rw [hnum, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, zero_add]

private theorem isAllowedResiduePart_one {s : ℕ} (hs : 0 < s) (t : ℕ) :
    IsAllowedResiduePart s t 1 :=
  ⟨0, hs, by rw [residueTerm_zero hs]⟩

private theorem isAllowedResiduePart_iff_mod_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (p : ℕ) :
    IsAllowedResiduePart s t p ↔ ∃ r < s, p % (s + t) = residueTerm s t r := by
  simp only [isAllowedResiduePart_def, Nat.ModEq]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [Nat.mod_eq_of_lt (residueTerm_lt_add hs ht hr)]

/-- Forward block map of the scaled Arndt bijection: each pair `(a, b)` with `b = q * s + r`
(`q = b / s`, `r = b % s`) maps to `1^(a - q * t - ⌈(r * t + 1) / s⌉)` followed by
`q * (s + t) + residueTerm s t r`, while a trailing singleton `[c]` maps to `1^c`. -/
def toCongruenceBlocks (s t : ℕ) : List ℕ → List ℕ
  | [] => []
  | [c] => List.replicate c 1
  | a :: b :: rest =>
      let q := b / s
      let r := b % s
      List.replicate (a - q * t - ⌈((r * t + 1 : ℚ) / s)⌉₊) 1 ++
        (q * (s + t) + residueTerm s t r) :: toCongruenceBlocks s t rest

@[simp]
theorem toCongruenceBlocks_nil (s t : ℕ) : toCongruenceBlocks s t [] = [] := by
  rfl

@[simp]
theorem toCongruenceBlocks_singleton (s t c : ℕ) :
    toCongruenceBlocks s t [c] = List.replicate c 1 := by
  rfl

@[simp]
theorem toCongruenceBlocks_cons_cons (s t a b : ℕ) (rest : List ℕ) :
    toCongruenceBlocks s t (a :: b :: rest) =
      List.replicate (a - (b / s) * t - ⌈(((b % s : ℚ) * t + 1) / s)⌉₊) 1 ++
        ((b / s) * (s + t) + residueTerm s t (b % s)) :: toCongruenceBlocks s t rest := by
  rfl

/-- Accumulator-based inverse block map scanning consecutive `1`s until a part `d > 1` (emitting a
scaled Arndt pair) or the end of the list (emitting a trailing singleton `[onesAcc]` if
`onesAcc > 0`). -/
def ofCongruenceBlocksAux (s t : ℕ) (onesAcc : ℕ) : List ℕ → List ℕ
  | [] => if onesAcc = 0 then [] else [onesAcc]
  | x :: xs =>
      if x ≤ 1 then
        ofCongruenceBlocksAux s t (onesAcc + 1) xs
      else
        let q := x / (s + t)
        let r := residueIndex s t (x % (s + t))
        (onesAcc + q * t + ⌈((r * t + 1 : ℚ) / s)⌉₊) :: (q * s + r) ::
          ofCongruenceBlocksAux s t 0 xs

/-- Inverse block map of the scaled Arndt bijection, decomposing congruence-restricted blocks into
runs `(1^c, d)` with `d > 1` and a possible final run `1^c`. -/
def ofCongruenceBlocks (s t : ℕ) (l : List ℕ) : List ℕ :=
  ofCongruenceBlocksAux s t 0 l

@[simp]
theorem ofCongruenceBlocks_nil (s t : ℕ) : ofCongruenceBlocks s t [] = [] := by
  rfl

private theorem pair_bound_iff {s : ℕ} (hs : 0 < s) (t a q r : ℕ) :
    t * (q * s + r) < s * a ↔ q * t + ⌈((r * t + 1 : ℚ) / s)⌉₊ ≤ a := by
  rw [ceil_mul_add_one_div hs]
  have hdiv := Nat.div_add_mod (r * t) s
  have hmod := Nat.mod_lt (r * t) hs
  set q₀ := r * t / s
  set rem₀ := r * t % s
  constructor
  · intro hlt
    by_contra hnot
    have hle : a ≤ q * t + q₀ := by lia
    have hmul : s * a ≤ s * (q * t + q₀) := Nat.mul_le_mul_left s hle
    have hexpand : t * (q * s + r) = s * (q * t + q₀) + rem₀ := by
      calc
        t * (q * s + r) = s * (q * t) + (s * q₀ + rem₀) := by rw [hdiv]; ring
        _ = s * (q * t + q₀) + rem₀ := by ring
    lia
  · intro hle
    have hmul : s * (q * t + (q₀ + 1)) ≤ s * a := Nat.mul_le_mul_left s hle
    have hexpand : t * (q * s + r) + (s - rem₀) = s * (q * t + (q₀ + 1)) := by
      have h1 : t * (q * s + r) = s * (q * t) + (s * q₀ + rem₀) := by rw [hdiv]; ring
      have h2 : s * (q * t + (q₀ + 1)) = s * (q * t) + s * q₀ + s := by ring
      lia
    lia

private theorem one_lt_pair_large_part {s : ℕ} (hs : 0 < s) (t b : ℕ) (hb : 0 < b) :
    1 < (b / s) * (s + t) + residueTerm s t (b % s) := by
  rcases Nat.eq_zero_or_pos (b % s) with hr0 | hrpos
  · rw [hr0, residueTerm_zero hs]
    have hq : 0 < b / s := by
      have hdiv := Nat.div_add_mod b s
      rcases Nat.eq_zero_or_pos (b / s) with hq0 | hqpos
      · rw [hq0, hr0, mul_zero, add_zero] at hdiv; lia
      · exact hqpos
    have hprod : 1 ≤ (b / s) * (s + t) := Nat.mul_pos hq (by lia)
    lia
  · have h2 := two_le_residueTerm_of_pos hs t hrpos
    lia

private theorem toCongruenceBlocks_invariants {s : ℕ} (hs : 0 < s) (t : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → IsScaledArndtBlocks s t l →
      (∀ y ∈ toCongruenceBlocks s t l, 0 < y) ∧
        (toCongruenceBlocks s t l).sum = l.sum ∧
        (∀ y ∈ toCongruenceBlocks s t l, IsAllowedResiduePart s t y)
  | [], _, _ => by simp
  | [c], _, _ => by
      refine ⟨?_, by simp, ?_⟩
      · intro y hy
        rw [toCongruenceBlocks_singleton] at hy
        rw [List.eq_of_mem_replicate hy]
        exact Nat.one_pos
      · intro y hy
        rw [toCongruenceBlocks_singleton] at hy
        rw [List.eq_of_mem_replicate hy]
        exact isAllowedResiduePart_one hs t
  | a :: b :: rest, hpos, harndt => by
      rw [isScaledArndtBlocks_cons_cons] at harndt
      obtain ⟨hab, hrest⟩ := harndt
      have hb_pos : 0 < b := hpos b (by simp)
      have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (by simp [hx])
      obtain ⟨ih_pos, ih_sum, ih_cong⟩ := toCongruenceBlocks_invariants hs t rest hrest_pos hrest
      set q := b / s
      set r := b % s
      have hr : r < s := Nat.mod_lt b hs
      have hqb : q * s + r = b := by simpa [q, r, mul_comm] using Nat.div_add_mod b s
      have hbound : q * t + ⌈((r * t + 1 : ℚ) / s)⌉₊ ≤ a :=
        (pair_bound_iff hs t a q r).mp (by rwa [hqb])
      have hd_gt : 1 < q * (s + t) + residueTerm s t r := one_lt_pair_large_part hs t b hb_pos
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [toCongruenceBlocks_cons_cons, List.mem_append, List.mem_cons] at hy
        rcases hy with hy1 | rfl | hyrest
        · rw [List.eq_of_mem_replicate hy1]; exact Nat.one_pos
        · exact Nat.zero_lt_of_lt hd_gt
        · exact ih_pos y hyrest
      · rw [toCongruenceBlocks_cons_cons, List.sum_append, List.sum_replicate, smul_eq_mul,
          mul_one, List.sum_cons, ih_sum, List.sum_cons, List.sum_cons, residueTerm_def]
        have hqs : q * (s + t) = q * s + q * t := by ring
        lia
      · intro y hy
        rw [toCongruenceBlocks_cons_cons, List.mem_append, List.mem_cons] at hy
        rcases hy with hy1 | rfl | hyrest
        · rw [List.eq_of_mem_replicate hy1]; exact isAllowedResiduePart_one hs t
        · refine ⟨r, hr, ?_⟩
          change (q * (s + t) + residueTerm s t r) % (s + t) = residueTerm s t r % (s + t)
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        · exact ih_cong y hyrest

private theorem ofCongruenceBlocksAux_replicate_append (s t onesAcc : ℕ) :
    ∀ (k : ℕ) (xs : List ℕ),
      ofCongruenceBlocksAux s t onesAcc (List.replicate k 1 ++ xs) =
        ofCongruenceBlocksAux s t (onesAcc + k) xs
  | 0, xs => by simp
  | k + 1, xs => by
      rw [List.replicate_succ, List.cons_append, ofCongruenceBlocksAux]
      simp only [le_refl, ↓reduceIte]
      rw [ofCongruenceBlocksAux_replicate_append s t (onesAcc + 1) k xs]
      have hadd : onesAcc + 1 + k = onesAcc + (k + 1) := by lia
      rw [hadd]

private theorem ofCongruenceBlocks_toCongruenceBlocks {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → IsScaledArndtBlocks s t l →
      ofCongruenceBlocks s t (toCongruenceBlocks s t l) = l
  | [], _, _ => rfl
  | [c], hpos, _ => by
      have hc : 0 < c := hpos c (by simp)
      unfold ofCongruenceBlocks
      rw [toCongruenceBlocks_singleton, ← List.append_nil (List.replicate c 1),
        ofCongruenceBlocksAux_replicate_append, zero_add, ofCongruenceBlocksAux]
      split_ifs with h0
      · lia
      · rfl
  | a :: b :: rest, hpos, harndt => by
      rw [isScaledArndtBlocks_cons_cons] at harndt
      obtain ⟨hab, hrest⟩ := harndt
      have hb_pos : 0 < b := hpos b (by simp)
      have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (by simp [hx])
      set q := b / s
      set r := b % s
      have hr : r < s := Nat.mod_lt b hs
      have hqb : q * s + r = b := by simpa [q, r, mul_comm] using Nat.div_add_mod b s
      have hbound : q * t + ⌈((r * t + 1 : ℚ) / s)⌉₊ ≤ a :=
        (pair_bound_iff hs t a q r).mp (by rwa [hqb])
      set k := a - q * t - ⌈((r * t + 1 : ℚ) / s)⌉₊
      set d := q * (s + t) + residueTerm s t r
      have hd_gt : 1 < d := one_lt_pair_large_part hs t b hb_pos
      have hres_lt : residueTerm s t r < s + t := residueTerm_lt_add hs ht hr
      have hd_div : d / (s + t) = q := by
        change (q * (s + t) + residueTerm s t r) / (s + t) = q
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hres_lt, zero_add]
      have hd_mod : d % (s + t) = residueTerm s t r := by
        change (q * (s + t) + residueTerm s t r) % (s + t) = residueTerm s t r
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hres_lt]
      unfold ofCongruenceBlocks
      rw [toCongruenceBlocks_cons_cons, ofCongruenceBlocksAux_replicate_append, zero_add,
        ofCongruenceBlocksAux]
      split_ifs with hd_le
      · lia
      · dsimp only
        rw [hd_div, hd_mod, residueIndex_residueTerm hs ht r]
        have ha_eq : k + q * t + ⌈((r * t + 1 : ℚ) / s)⌉₊ = a := by lia
        rw [ha_eq, hqb]
        congr 2
        exact ofCongruenceBlocks_toCongruenceBlocks hs ht rest hrest_pos hrest

private theorem ofCongruenceBlocksAux_invariants {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∀ (l : List ℕ) (onesAcc : ℕ), (∀ x ∈ l, 0 < x) → (∀ x ∈ l, IsAllowedResiduePart s t x) →
      (∀ y ∈ ofCongruenceBlocksAux s t onesAcc l, 0 < y) ∧
        (ofCongruenceBlocksAux s t onesAcc l).sum = onesAcc + l.sum ∧
        IsScaledArndtBlocks s t (ofCongruenceBlocksAux s t onesAcc l) ∧
        toCongruenceBlocks s t (ofCongruenceBlocksAux s t onesAcc l) =
          List.replicate onesAcc 1 ++ l
  | [], onesAcc, _, _ => by
      unfold ofCongruenceBlocksAux
      split_ifs with h0
      · subst h0; simp
      · refine ⟨?_, by simp, trivial, by simp⟩
        intro y hy
        rw [List.mem_singleton.mp hy]
        exact Nat.pos_of_ne_zero h0
  | x :: xs, onesAcc, hpos, hcong => by
      have hx_pos : 0 < x := hpos x (by simp)
      have hxs_pos : ∀ z ∈ xs, 0 < z := fun z hz ↦ hpos z (by simp [hz])
      have hxs_cong : ∀ z ∈ xs, IsAllowedResiduePart s t z := fun z hz ↦ hcong z (by simp [hz])
      unfold ofCongruenceBlocksAux
      split_ifs with hx1
      · have hx_eq : x = 1 := by lia
        subst hx_eq
        obtain ⟨ih_pos, ih_sum, ih_arndt, ih_inv⟩ :=
          ofCongruenceBlocksAux_invariants hs ht xs (onesAcc + 1) hxs_pos hxs_cong
        refine ⟨ih_pos, ?_, ih_arndt, ?_⟩
        · rw [ih_sum, List.sum_cons]; lia
        · rw [ih_inv, List.replicate_succ', List.append_assoc, List.singleton_append]
      · have hx_gt : 1 < x := Nat.lt_of_not_ge hx1
        obtain ⟨r₀, hr₀, hmod₀⟩ :=
          (isAllowedResiduePart_iff_mod_eq hs ht x).mp (hcong x (by simp))
        set q := x / (s + t)
        have hr_eq : residueIndex s t (x % (s + t)) = r₀ := by
          rw [hmod₀, residueIndex_residueTerm hs ht r₀]
        have hx_decomp : q * (s + t) + residueTerm s t r₀ = x := by
          have h := Nat.div_add_mod x (s + t)
          rw [hmod₀] at h
          simpa [q, mul_comm] using h
        set a := onesAcc + q * t + ⌈((r₀ * t + 1 : ℚ) / s)⌉₊
        set b := q * s + r₀
        have ha_pos : 0 < a := by
          have hceil := ceil_mul_add_one_div hs r₀ t
          lia
        have hb_pos : 0 < b := by
          rcases Nat.eq_zero_or_pos r₀ with hr0 | hrpos
          · have hq_pos : 0 < q := by
              rcases Nat.eq_zero_or_pos q with hq0 | hqp
              · rw [hq0, hr0, zero_mul, zero_add, residueTerm_zero hs] at hx_decomp; lia
              · exact hqp
            have hmul : 0 < q * s := Nat.mul_pos hq_pos hs
            lia
          · lia
        have hab : t * b < s * a := (pair_bound_iff hs t a q r₀).mpr (by lia)
        obtain ⟨ih_pos, ih_sum, ih_arndt, ih_inv⟩ :=
          ofCongruenceBlocksAux_invariants hs ht xs 0 hxs_pos hxs_cong
        dsimp only
        rw [hr_eq]
        refine ⟨?_, ?_, ⟨hab, ih_arndt⟩, ?_⟩
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | rfl | hyrest
          · exact ha_pos
          · exact hb_pos
          · exact ih_pos y hyrest
        · rw [List.sum_cons, List.sum_cons, ih_sum, zero_add, List.sum_cons]
          have hqs : q * (s + t) = q * s + q * t := by ring
          have hres : residueTerm s t r₀ = r₀ + ⌈((r₀ * t + 1 : ℚ) / s)⌉₊ := rfl
          lia
        · rw [toCongruenceBlocks_cons_cons, ih_inv, List.replicate_zero, List.nil_append]
          have hb_div : b / s = q := by
            change (q * s + r₀) / s = q
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hs,
              Nat.div_eq_of_lt hr₀, zero_add]
          have hb_mod : b % s = r₀ := by
            change (q * s + r₀) % s = r₀
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
          rw [hb_div, hb_mod, hx_decomp]
          have hsub : a - q * t - ⌈((r₀ * t + 1 : ℚ) / s)⌉₊ = onesAcc := by lia
          rw [hsub]

/-- Equivalence between scaled Arndt compositions of `n` and compositions of `n` restricted to
parts congruent to $r + \lceil (r t + 1) / s \rceil \pmod{s + t}$ for $0 \le r < s$, valid for all
positive integers `s` and `t`. -/
def scaledArndtEquivCongruence {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    {c : Composition n // IsScaledArndt s t c} ≃
      {c : Composition n // IsCongruenceRestricted s t c} where
  toFun := fun ⟨c, hc⟩ ↦
    ⟨⟨toCongruenceBlocks s t c.blocks,
        by
          intro _ hx
          exact (toCongruenceBlocks_invariants hs t c.blocks (fun _ h ↦ c.blocks_pos h)
            ((isScaledArndt_iff_blocks s t c).mp hc)).1 _ hx,
        by
          exact (toCongruenceBlocks_invariants hs t c.blocks (fun _ h ↦ c.blocks_pos h)
            ((isScaledArndt_iff_blocks s t c).mp hc)).2.1.trans c.blocks_sum⟩,
      by
        exact (toCongruenceBlocks_invariants hs t c.blocks (fun _ h ↦ c.blocks_pos h)
          ((isScaledArndt_iff_blocks s t c).mp hc)).2.2⟩
  invFun := fun ⟨c, hc⟩ ↦
    ⟨⟨ofCongruenceBlocks s t c.blocks,
        by
          intro _ hx
          exact (ofCongruenceBlocksAux_invariants hs ht c.blocks 0 (fun _ h ↦ c.blocks_pos h)
            hc).1 _ hx,
        by
          have hinv := ofCongruenceBlocksAux_invariants hs ht c.blocks 0
            (fun _ h ↦ c.blocks_pos h) hc
          rw [ofCongruenceBlocks, hinv.2.1, zero_add, c.blocks_sum]⟩,
      by
        have hinv := ofCongruenceBlocksAux_invariants hs ht c.blocks 0
          (fun _ h ↦ c.blocks_pos h) hc
        exact (isScaledArndt_iff_blocks s t _).mpr hinv.2.2.1⟩
  left_inv := fun ⟨c, hc⟩ ↦ by
    ext1
    ext1
    exact ofCongruenceBlocks_toCongruenceBlocks hs ht c.blocks (fun _ hx ↦ c.blocks_pos hx)
      ((isScaledArndt_iff_blocks s t c).mp hc)
  right_inv := fun ⟨c, hc⟩ ↦ by
    ext1
    ext1
    have hinv := ofCongruenceBlocksAux_invariants hs ht c.blocks 0 (fun _ hx ↦ c.blocks_pos hx) hc
    simpa [ofCongruenceBlocks] using hinv.2.2.2

@[simp]
theorem scaledArndtEquivCongruence_apply_blocks {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {n : ℕ}
    (c : {c : Composition n // IsScaledArndt s t c}) :
    ((scaledArndtEquivCongruence hs ht n c) : Composition n).blocks =
      toCongruenceBlocks s t c.1.blocks := by
  rfl

@[simp]
theorem scaledArndtEquivCongruence_symm_apply_blocks {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {n : ℕ}
    (c : {c : Composition n // IsCongruenceRestricted s t c}) :
    ((scaledArndtEquivCongruence hs ht n).symm c : Composition n).blocks =
      ofCongruenceBlocks s t c.1.blocks := by
  rfl

/-- For all positive integers `s` and `t` and every `n : ℕ`, the count $a_{s,t}(n)$ of scaled Arndt
compositions of `n` equals the count of compositions of `n` into parts congruent modulo `s + t` to
$r + \lceil (r t + 1) / s \rceil$ for some $0 \le r < s$. -/
theorem scaledArndtCount_eq_congruenceCompositionCount {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) : scaledArndtCount s t n = congruenceCompositionCount s t n := by
  rw [scaledArndtCount_def, congruenceCompositionCount_def, scaledArndtCompositions,
    congruenceCompositions, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (scaledArndtEquivCongruence hs ht n)

/-! ### Concrete enumerations and separating examples -/

/-- Characterization of block lists appearing in `scaledArndtCompositions s t n`. -/
theorem mem_image_blocks_scaledArndtCompositions_iff (s t n : ℕ) (l : List ℕ) :
    l ∈ (scaledArndtCompositions s t n).image Composition.blocks ↔
      (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ IsScaledArndtBlocks s t l := by
  simp only [Finset.mem_image, mem_scaledArndtCompositions]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun x hx ↦ c.blocks_pos hx, c.blocks_sum, (isScaledArndt_iff_blocks s t c).mp hc⟩
  · rintro ⟨hpos, hsum, harndt⟩
    let c : Composition n := ⟨l, fun hx ↦ hpos _ hx, hsum⟩
    exact ⟨c, (isScaledArndt_iff_blocks s t c).mpr harndt, rfl⟩

/-- The composition `(3, 2, 1)` of `6`, which lies in $A_{1,1}(6)$ but not in $A_{2,3}(6)$. -/
def comp321 : Composition 6 :=
  ⟨[3, 2, 1], by decide, by decide⟩

/-- The composition `(3, 4)` of `7`, which lies in $A_{3,2}(7)$ but not in $A_{1,1}(7)$. -/
def comp34 : Composition 7 :=
  ⟨[3, 4], by decide, by decide⟩

/-- `(3, 2, 1)` belongs to $A_{1,1}(6)$ and does not belong to $A_{2,3}(6)$ since
$2 \cdot 3 \not> 3 \cdot 2$. -/
theorem comp321_mem_scaledArndt_one_one_and_not_two_three :
    comp321 ∈ scaledArndtCompositions 1 1 6 ∧
      comp321 ∉ scaledArndtCompositions 2 3 6 := by
  simp only [mem_scaledArndtCompositions, isScaledArndt_iff_blocks]
  decide

/-- `(3, 4)` belongs to $A_{3,2}(7)$ since $3 \cdot 3 > 2 \cdot 4$, and does not belong to
$A_{1,1}(7)$. -/
theorem comp34_mem_scaledArndt_three_two_and_not_one_one :
    comp34 ∈ scaledArndtCompositions 3 2 7 ∧
      comp34 ∉ scaledArndtCompositions 1 1 7 := by
  simp only [mem_scaledArndtCompositions, isScaledArndt_iff_blocks]
  decide

private theorem list_eq_nil_of_sum_zero {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 0) :
    l = [] := by
  rcases l with _ | ⟨x, xs⟩
  · rfl
  · have hx : 0 < x := hpos x (by simp)
    rw [List.sum_cons] at hsum
    lia

/-- Explicit enumeration of the block lists of $A_{2,3}(6)$:
$\{(6), (5, 1), (4, 2), (4, 1, 1), (3, 1, 2), (2, 1, 3), (2, 1, 2, 1)\}$. -/
theorem image_blocks_scaledArndtCompositions_2_3_6 :
    (scaledArndtCompositions 2 3 6).image Composition.blocks =
      {[6], [5, 1], [4, 2], [4, 1, 1], [3, 1, 2], [2, 1, 3], [2, 1, 2, 1]} := by
  ext l
  rw [mem_image_blocks_scaledArndtCompositions_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hpos, hsum, harndt⟩
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hsum
    · simp only [List.sum_singleton] at hsum
      exact Or.inl (by rw [hsum])
    · rw [isScaledArndtBlocks_cons_cons] at harndt
      obtain ⟨hab, hrest⟩ := harndt
      have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (by simp [hx])
      simp only [List.sum_cons] at hsum
      have hb_cases : b = 1 ∨ b = 2 := by lia
      rcases hb_cases with rfl | rfl
      · have ha_cases : a = 5 ∨ a = 4 ∨ a = 3 ∨ a = 2 := by lia
        rcases ha_cases with rfl | rfl | rfl | rfl
        · have hr0 : rest = [] := list_eq_nil_of_sum_zero hrest_pos (by lia)
          subst hr0; simp
        · rcases rest with _ | ⟨c, rest'⟩
          · simp at hsum
          · have hc : 0 < c := hrest_pos c (by simp)
            have hr' : rest' = [] := by
              apply list_eq_nil_of_sum_zero (fun x hx ↦ hrest_pos x (by simp [hx]))
              simp only [List.sum_cons] at hsum; lia
            subst hr'
            simp only [List.sum_singleton] at hsum
            have hc1 : c = 1 := by lia
            subst hc1; simp
        · rcases rest with _ | ⟨c, _ | ⟨d, rest'⟩⟩
          · simp at hsum
          · simp only [List.sum_singleton] at hsum
            have hc2 : c = 2 := by lia
            subst hc2; simp
          · rw [isScaledArndtBlocks_cons_cons] at hrest
            have hc : 0 < c := hrest_pos c (by simp)
            have hd : 0 < d := hrest_pos d (by simp)
            simp only [List.sum_cons] at hsum; lia
        · rcases rest with _ | ⟨c, _ | ⟨d, rest'⟩⟩
          · simp at hsum
          · simp only [List.sum_singleton] at hsum
            have hc3 : c = 3 := by lia
            subst hc3; simp
          · rw [isScaledArndtBlocks_cons_cons] at hrest
            have hc : 0 < c := hrest_pos c (by simp)
            have hd : 0 < d := hrest_pos d (by simp)
            simp only [List.sum_cons] at hsum
            have hcd : c = 2 ∧ d = 1 ∧ rest'.sum = 0 := by lia
            rcases hcd with ⟨rfl, rfl, hsum'⟩
            have hr' : rest' = [] :=
              list_eq_nil_of_sum_zero (fun x hx ↦ hrest_pos x (by simp [hx])) hsum'
            subst hr'; simp
      · have ha4 : a = 4 ∧ rest.sum = 0 := by lia
        rcases ha4 with ⟨rfl, hsum'⟩
        have hr0 : rest = [] := list_eq_nil_of_sum_zero hrest_pos hsum'
        subst hr0; simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The count of scaled Arndt compositions of `6` with parameters `(2, 3)` is `7`. -/
theorem scaledArndtCount_2_3_6 : scaledArndtCount 2 3 6 = 7 := by
  have hinj : Function.Injective (Composition.blocks (n := 6)) := fun _ _ h ↦ Composition.ext h
  rw [scaledArndtCount_def, ← Finset.card_image_of_injective _ hinj,
    image_blocks_scaledArndtCompositions_2_3_6]
  decide

private theorem toCongruenceBlocks_pos_step {s : ℕ} (hs : 0 < s) (t a b : ℕ) (rest : List ℕ) :
    toCongruenceBlocks s t (a :: b :: rest) =
      List.replicate (a - (b / s) * t - ((b % s) * t / s + 1)) 1 ++
        ((b / s) * (s + t) + ((b % s) + ((b % s) * t / s + 1))) ::
          toCongruenceBlocks s t rest := by
  rw [toCongruenceBlocks_cons_cons, ceil_mul_add_one_div hs, residueTerm_eq_add_div_succ hs]

/-- Forward bijection correspondences on all seven compositions of $A_{2,3}(6)$ onto compositions
of `6` with parts congruent to `1` or `3` modulo `5`. -/
theorem table1_bijection_images :
    toCongruenceBlocks 2 3 [6] = [1, 1, 1, 1, 1, 1] ∧
      toCongruenceBlocks 2 3 [5, 1] = [1, 1, 1, 3] ∧
      toCongruenceBlocks 2 3 [4, 2] = [6] ∧
      toCongruenceBlocks 2 3 [4, 1, 1] = [1, 1, 3, 1] ∧
      toCongruenceBlocks 2 3 [3, 1, 2] = [1, 3, 1, 1] ∧
      toCongruenceBlocks 2 3 [2, 1, 3] = [3, 1, 1, 1] ∧
      toCongruenceBlocks 2 3 [2, 1, 2, 1] = [3, 3] := by
  have hs : 0 < 2 := by decide
  simp only [toCongruenceBlocks_pos_step hs, toCongruenceBlocks_singleton, toCongruenceBlocks_nil]
  decide

/-- Explicit enumeration of the congruence-restricted compositions $C_{1,3(5)}(6)$ as the image of
$A_{2,3}(6)$ under `scaledArndtEquivCongruence`. -/
theorem image_blocks_congruenceCompositions_2_3_6 :
    (congruenceCompositions 2 3 6).image Composition.blocks =
      {[1, 1, 1, 1, 1, 1], [1, 1, 1, 3], [6], [1, 1, 3, 1], [1, 3, 1, 1], [3, 1, 1, 1],
        [3, 3]} := by
  have hs : 0 < 2 := by decide
  have ht : 0 < 3 := by decide
  have himg : (congruenceCompositions 2 3 6).image Composition.blocks =
      ((scaledArndtCompositions 2 3 6).image Composition.blocks).image
        (toCongruenceBlocks 2 3) := by
    ext l
    simp only [Finset.mem_image, mem_congruenceCompositions, mem_scaledArndtCompositions]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨⟨c, hc⟩, hcd⟩ := (scaledArndtEquivCongruence hs ht 6).surjective ⟨d, hd⟩
      refine ⟨c.blocks, ⟨c, hc, rfl⟩, ?_⟩
      exact congr_arg (fun x : {c : Composition 6 // IsCongruenceRestricted 2 3 c} ↦
        x.1.blocks) hcd
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨(scaledArndtEquivCongruence hs ht 6 ⟨c, hc⟩).1,
        (scaledArndtEquivCongruence hs ht 6 ⟨c, hc⟩).2, rfl⟩
  rw [himg, image_blocks_scaledArndtCompositions_2_3_6]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := table1_bijection_images
  simp only [Finset.image_insert, Finset.image_singleton, h1, h2, h3, h4, h5, h6, h7]

/-! ### Affine scaled Arndt compositions -/

/-- A composition `c` of `n` is an affine scaled Arndt composition with scale parameters `(s, t)`
and shift `k : ℤ` if every odd-even block pair satisfies
`(t : ℤ) * c.blocks[2 * i + 1] + k < (s : ℤ) * c.blocks[2 * i]`. -/
def IsAffineScaledArndt (s t : ℕ) (k : ℤ) {n : ℕ} (c : Composition n) : Prop :=
  ∀ (i : ℕ) (hi : 2 * i + 1 < c.length),
    (t : ℤ) * c.blocks[2 * i + 1] + k < (s : ℤ) * c.blocks[2 * i]'(Nat.lt_of_succ_lt hi)

/-- Unfolding characterization of `IsAffineScaledArndt`. -/
theorem isAffineScaledArndt_def (s t : ℕ) (k : ℤ) {n : ℕ} (c : Composition n) :
    IsAffineScaledArndt s t k c ↔
      ∀ (i : ℕ) (hi : 2 * i + 1 < c.length),
        (t : ℤ) * c.blocks[2 * i + 1] + k < (s : ℤ) * c.blocks[2 * i]'(Nat.lt_of_succ_lt hi) := by
  rfl

/-- Pairwise affine scaled Arndt condition on a raw list of blocks. -/
def IsAffineScaledArndtBlocks (s t : ℕ) (k : ℤ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (t : ℤ) * b + k < (s : ℤ) * a ∧ IsAffineScaledArndtBlocks s t k rest

@[simp]
theorem isAffineScaledArndtBlocks_nil (s t : ℕ) (k : ℤ) :
    IsAffineScaledArndtBlocks s t k [] := by
  trivial

@[simp]
theorem isAffineScaledArndtBlocks_singleton (s t : ℕ) (k : ℤ) (a : ℕ) :
    IsAffineScaledArndtBlocks s t k [a] := by
  trivial

@[simp]
theorem isAffineScaledArndtBlocks_cons_cons (s t : ℕ) (k : ℤ) (a b : ℕ) (rest : List ℕ) :
    IsAffineScaledArndtBlocks s t k (a :: b :: rest) ↔
      (t : ℤ) * b + k < (s : ℤ) * a ∧ IsAffineScaledArndtBlocks s t k rest := by
  rfl

/-- Decidability of `IsAffineScaledArndtBlocks` by structural pair recursion. -/
instance instDecidableIsAffineScaledArndtBlocks (s t : ℕ) (k : ℤ) :
    ∀ l : List ℕ, Decidable (IsAffineScaledArndtBlocks s t k l)
  | [] => isTrue (isAffineScaledArndtBlocks_nil s t k)
  | [a] => isTrue (isAffineScaledArndtBlocks_singleton s t k a)
  | a :: b :: rest =>
      let _ := instDecidableIsAffineScaledArndtBlocks s t k rest
      decidable_of_iff ((t : ℤ) * b + k < (s : ℤ) * a ∧ IsAffineScaledArndtBlocks s t k rest)
        (isAffineScaledArndtBlocks_cons_cons s t k a b rest).symm

private theorem isAffineScaledArndtBlocks_iff_forall (s t : ℕ) (k : ℤ) :
    ∀ l : List ℕ,
      IsAffineScaledArndtBlocks s t k l ↔
        ∀ (i : ℕ) (hi : 2 * i + 1 < l.length),
          (t : ℤ) * l[2 * i + 1] + k < (s : ℤ) * l[2 * i]'(Nat.lt_of_succ_lt hi)
  | [] => by simp
  | [_] => by simp
  | a :: b :: rest => by
      rw [isAffineScaledArndtBlocks_cons_cons, isAffineScaledArndtBlocks_iff_forall s t k rest]
      constructor
      · rintro ⟨hab, hrest⟩ (_ | j) hi
        · simpa using hab
        · have hj : 2 * j + 1 < rest.length := by simp only [List.length_cons] at hi; lia
          have h1 : (a :: b :: rest)[2 * (j + 1) + 1] = rest[2 * j + 1] := by
            change (a :: b :: rest)[(2 * j + 1) + 2] = rest[2 * j + 1]; simp
          have h0 : (a :: b :: rest)[2 * (j + 1)]'(Nat.lt_of_succ_lt hi) =
              rest[2 * j]'(Nat.lt_of_succ_lt hj) := by
            change (a :: b :: rest)[2 * j + 2] = rest[2 * j]; simp
          rw [h1, h0]
          exact hrest j hj
      · intro hall
        refine ⟨by simpa using hall 0 (by simp), fun j hj ↦ ?_⟩
        have hi : 2 * (j + 1) + 1 < (a :: b :: rest).length := by simp only [List.length_cons]; lia
        have hstep := hall (j + 1) hi
        have h1 : (a :: b :: rest)[2 * (j + 1) + 1] = rest[2 * j + 1] := by
          change (a :: b :: rest)[(2 * j + 1) + 2] = rest[2 * j + 1]; simp
        have h0 : (a :: b :: rest)[2 * (j + 1)]'(Nat.lt_of_succ_lt hi) =
            rest[2 * j]'(Nat.lt_of_succ_lt hj) := by
          change (a :: b :: rest)[2 * j + 2] = rest[2 * j]; simp
        rwa [h1, h0] at hstep

/-- Bridge between `IsAffineScaledArndt` on a composition and `IsAffineScaledArndtBlocks` on its
block list. -/
theorem isAffineScaledArndt_iff_blocks (s t : ℕ) (k : ℤ) {n : ℕ} (c : Composition n) :
    IsAffineScaledArndt s t k c ↔ IsAffineScaledArndtBlocks s t k c.blocks :=
  (isAffineScaledArndtBlocks_iff_forall s t k c.blocks).symm

/-- Decidability of `IsAffineScaledArndt s t k` on `Composition n`. -/
instance instDecidablePredIsAffineScaledArndt (s t : ℕ) (k : ℤ) (n : ℕ) :
    DecidablePred (IsAffineScaledArndt s t k (n := n)) :=
  fun c ↦ decidable_of_iff (IsAffineScaledArndtBlocks s t k c.blocks)
    (isAffineScaledArndt_iff_blocks s t k c).symm

/-- The finite set of affine scaled Arndt compositions of `n` with parameters `(s, t)` and shift
`k`. -/
def affineScaledArndtCompositions (s t : ℕ) (k : ℤ) (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (IsAffineScaledArndt s t k)

@[simp, grind =]
theorem mem_affineScaledArndtCompositions {s t : ℕ} {k : ℤ} {n : ℕ} {c : Composition n} :
    c ∈ affineScaledArndtCompositions s t k n ↔ IsAffineScaledArndt s t k c := by
  simp [affineScaledArndtCompositions]

/-- The count of affine scaled Arndt compositions of `n` with parameters `(s, t)` and shift `k`. -/
def affineScaledArndtCount (s t : ℕ) (k : ℤ) (n : ℕ) : ℕ :=
  #(affineScaledArndtCompositions s t k n)

/-- Unfolding characterization of `affineScaledArndtCount`. -/
theorem affineScaledArndtCount_def (s t : ℕ) (k : ℤ) (n : ℕ) :
    affineScaledArndtCount s t k n = #(affineScaledArndtCompositions s t k n) := by
  rfl

/-- At shift `k = 0`, `IsAffineScaledArndt` coincides with `IsScaledArndt`. -/
@[simp]
theorem isAffineScaledArndt_zero_iff (s t : ℕ) {n : ℕ} (c : Composition n) :
    IsAffineScaledArndt s t 0 c ↔ IsScaledArndt s t c := by
  simp only [isAffineScaledArndt_def, isScaledArndt_def, add_zero]
  refine forall₂_congr fun i hi ↦ ?_
  exact_mod_cast Iff.rfl

/-- At shift `k = 0`, `affineScaledArndtCompositions` recovers `scaledArndtCompositions`. -/
@[simp]
theorem affineScaledArndtCompositions_zero (s t n : ℕ) :
    affineScaledArndtCompositions s t 0 n = scaledArndtCompositions s t n := by
  ext c
  simp

/-- At shift `k = 0`, `affineScaledArndtCount` recovers `scaledArndtCount`. -/
@[simp]
theorem affineScaledArndtCount_zero (s t n : ℕ) :
    affineScaledArndtCount s t 0 n = scaledArndtCount s t n := by
  rw [affineScaledArndtCount_def, affineScaledArndtCompositions_zero, ← scaledArndtCount_def]

/-- Decreasing the affine shift `k` weakens each pair inequality. -/
theorem IsAffineScaledArndt.mono_shift {s t : ℕ} {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) {n : ℕ}
    {c : Composition n} (hc : IsAffineScaledArndt s t k₂ c) : IsAffineScaledArndt s t k₁ c := by
  intro i hi
  exact lt_of_le_of_lt (Int.add_le_add_left hk _) (hc i hi)

/-- Antitonicity of `affineScaledArndtCompositions` in the shift parameter `k`. -/
theorem affineScaledArndtCompositions_anti_shift (s t : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (n : ℕ) :
    affineScaledArndtCompositions s t k₂ n ⊆ affineScaledArndtCompositions s t k₁ n := by
  intro c hc
  rw [mem_affineScaledArndtCompositions] at hc ⊢
  exact hc.mono_shift hk

/-- Antitonicity of `affineScaledArndtCount` in the shift parameter `k`. -/
theorem affineScaledArndtCount_anti_shift (s t : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (n : ℕ) :
    affineScaledArndtCount s t k₂ n ≤ affineScaledArndtCount s t k₁ n :=
  Finset.card_le_card (affineScaledArndtCompositions_anti_shift s t hk n)

/-- Concrete non-zero shift witnesses for coprime parameters `(s, t) = (2, 3)` at `n = 6`:
`(5, 1)` satisfies the `k = 1` condition while `(2, 1, 3)` separates `k = 0` from `k = 1`, and
`(3, 2, 1)` separates `k = -1` from `k = 0`, yielding strict count inequalities across
`k ∈ {-1, 0, 1}`. -/
theorem affineScaledArndtCount_two_three_strict_lt :
    Nat.Coprime 2 3 ∧
      (⟨[5, 1], by decide, by decide⟩ : Composition 6) ∈ affineScaledArndtCompositions 2 3 1 6 ∧
      affineScaledArndtCount 2 3 1 6 < affineScaledArndtCount 2 3 0 6 ∧
      affineScaledArndtCount 2 3 0 6 < affineScaledArndtCount 2 3 (-1) 6 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp only [mem_affineScaledArndtCompositions, isAffineScaledArndt_iff_blocks]
    decide
  · refine Finset.card_lt_card ⟨affineScaledArndtCompositions_anti_shift 2 3 (by decide) 6, ?_⟩
    intro hsub
    have hmem : (⟨[2, 1, 3], by decide, by decide⟩ : Composition 6) ∈
        affineScaledArndtCompositions 2 3 0 6 := by
      simp only [mem_affineScaledArndtCompositions, isAffineScaledArndt_iff_blocks]
      decide
    have hnot : (⟨[2, 1, 3], by decide, by decide⟩ : Composition 6) ∉
        affineScaledArndtCompositions 2 3 1 6 := by
      simp only [mem_affineScaledArndtCompositions, isAffineScaledArndt_iff_blocks]
      decide
    exact hnot (hsub hmem)
  · refine Finset.card_lt_card ⟨affineScaledArndtCompositions_anti_shift 2 3 (by decide) 6, ?_⟩
    intro hsub
    have hmem : comp321 ∈ affineScaledArndtCompositions 2 3 (-1) 6 := by
      simp only [mem_affineScaledArndtCompositions, isAffineScaledArndt_iff_blocks]
      decide
    have hnot : comp321 ∉ affineScaledArndtCompositions 2 3 0 6 := by
      rw [affineScaledArndtCompositions_zero]
      exact comp321_mem_scaledArndt_one_one_and_not_two_three.2
    exact hnot (hsub hmem)

end Papers.arxiv_2509_20521
