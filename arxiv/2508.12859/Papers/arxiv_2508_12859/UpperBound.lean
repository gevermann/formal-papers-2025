module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxing Xu, Minjia Shi, Patrick Sole, "The
   covering radius of Butson Hadamard codes for the homogeneous metric", arXiv:2508.12859,
   https://arxiv.org/abs/2508.12859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_12859/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2508_12859.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Moment Identities, Kronecker Construction, and Norse-Type Upper Bounds

Formalizes Section 4 of *The covering radius of Butson Hadamard codes for the homogeneous metric*
(`arXiv:2508.12859`, `main.tex:185–299`):
- **Lemma 3** (`\label{lemma:3}`, `main.tex:192–202`): First moment of the homogeneous weight over
  a translate `v + C` of a strength-1 code / Butson Hadamard code `C_H`, for general `q > 1`
  (`λ = φ(q)`) and prime powers `q = p^k` (`k ≥ 2`, `λ = p^(k-1) - p^(k-2)`).
- **Theorem 4** (`main.tex:203–208`): Strength-1 covering-radius upper bound `r(C_H) ≤ n * φ(q)`
  and prime-power specialization `r(C_H) ≤ n * (p^(k-1) - p^(k-2))`.
- **Proposition 1** (`\label{prop:1}`, `main.tex:212–223`): The Kronecker square `F_p ⊗ F_p` of
  the prime Fourier matrix belongs to `BH(p^2, p)` and its Butson code has strength `2`.
- **Lemma 4** (`main.tex:255–269`): Second moment of the `φ(p)`-scaled homogeneous weight over
  every translate `v + C_H` of a prime-phase BH-code:
  `∑_{u ∈ v + C_H} wt(u)^2 = n^2 * (p - 1) * ((p - 1) * |C_H| + p)`.
- **Theorem 5** (`\label{thm:1}`, `main.tex:275–299`): Norse-type covering-radius upper bound for
  self-complementary strength-2 BH-codes over `ZMod p`, proving the sharp repaired bound
  `r(C_H) ≤ n * (p - 1) - ⌈n * √(p / |C_H|)⌉` (from the paper's proof `ρ^2 ≥ p * n^2 / |C_H|`)
  and a counterexample to the literal inequality `r(C_H) ≤ n * (p - 1 - ⌈√(p / |C_H|)⌉)` on
  `F_2 ⊗ F_2 ∈ BH(4, 2)`.

## Main results

- `Papers.arxiv_2508_12859.sum_homogeneousWeight_eq`
- `Papers.arxiv_2508_12859.sum_vecHomogeneousWeight_translate_of_hasStrength_one`
- `Papers.arxiv_2508_12859.sum_vecHomogeneousWeight_translate_butsonCode`
- `Papers.arxiv_2508_12859.sum_vecHomogeneousWeight_translate_butsonCode_primePow`
- `Papers.arxiv_2508_12859.coveringRadius_le_of_hasStrength_one`
- `Papers.arxiv_2508_12859.coveringRadius_butsonCode_le_strength_one`
- `Papers.arxiv_2508_12859.coveringRadius_butsonCode_primePow_le_strength_one`
- `Papers.arxiv_2508_12859.fourierKronecker_isButsonHadamard`
- `Papers.arxiv_2508_12859.isStrengthTwoCode_butsonCode_fourierKronecker`
- `Papers.arxiv_2508_12859.sum_sq_vecHomogeneousWeight_translate_butsonCode_prime`
- `Papers.arxiv_2508_12859.coveringRadius_butsonCode_prime_le_real`
- `Papers.arxiv_2508_12859.coveringRadius_butsonCode_prime_le`
- `Papers.arxiv_2508_12859.theorem_five_literal_counterexample`
-/

public section

namespace Papers.arxiv_2508_12859

open scoped BigOperators Kronecker

/-! ### 1. First Moment (Lemma 3) and Strength-1 Upper Bound (Theorem 4) -/

/-- For `q > 1` and any `lam : ℝ`, the sum of `homogeneousWeight q lam` over `ZMod q` equals
`q * lam` (`main.tex:199–200`). -/
theorem sum_homogeneousWeight_eq {q : ℕ} [NeZero q] (hq : 1 < q) (lam : ℝ) :
    ∑ x : ZMod q, homogeneousWeight q lam x = (q : ℝ) * lam := by
  have : Fact (1 < q) := ⟨hq⟩
  have h1 : (1 : ZMod q) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact one_ne_zero hval
  have himg : Finset.image (· * (1 : ZMod q)) Finset.univ = (Finset.univ : Finset (ZMod q)) := by
    ext x; simp
  have hsum := (isHomogeneousWeight_homogeneousWeight (q := q) lam).sum_ideal_eq 1 h1
  rw [himg, Finset.card_univ, ZMod.card, mul_comm] at hsum
  exact hsum

/-- First-moment identity for any finite code `C ⊆ ι → ZMod q` (`q > 1`) of strength `1`:
for every `v : ι → ZMod q`, `∑ u ∈ v + C, wt(u) = |ι| * lam * |C|`. -/
theorem sum_vecHomogeneousWeight_translate_of_hasStrength_one {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (hq : 1 < q) (lam : ℝ) {C : Set (ι → ZMod q)} (hS1 : HasStrength 1 C)
    (v : ι → ZMod q) :
    ∑ u ∈ (Set.toFinite (codeTranslate v C)).toFinset, vecHomogeneousWeight q lam u =
      (Fintype.card ι : ℝ) * lam * (C.ncard : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS1' : HasStrength 1 (codeTranslate v C) := (hasStrength_codeTranslate_iff 1 v C).mpr hS1
  let T : Finset (ι → ZMod q) := (Set.toFinite (codeTranslate v C)).toFinset
  have hT_coe : (T : Set (ι → ZMod q)) = codeTranslate v C := Set.Finite.coe_toFinset _
  simp_rw [vecHomogeneousWeight_eq_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : ι,
      ∑ u ∈ T, homogeneousWeight q lam (u i) = lam * (C.ncard : ℝ) := fun i ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod q)))
      (g := fun u : ι → ZMod q ↦ u i) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ x : ZMod q,
        ∑ u ∈ T.filter (fun u ↦ u i = x), homogeneousWeight q lam (u i) =
          ((C.ncard : ℝ) / q) * homogeneousWeight q lam x := fun x ↦ by
      have hcongr : ∑ u ∈ T.filter (fun u ↦ u i = x), homogeneousWeight q lam (u i) =
          ((T.filter (fun u ↦ u i = x)).card : ℝ) * homogeneousWeight q lam x := by
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hcard_eq : (T.filter (fun u ↦ u i = x)).card =
          {u ∈ codeTranslate v C | u i = x}.ncard := by
        rw [show {u ∈ codeTranslate v C | u i = x} =
          ((T.filter fun u ↦ u i = x) : Set (ι → ZMod q)) by
            ext u; simp [← hT_coe], Set.ncard_coe_finset]
      have hmul := ncard_filter_coord_eq_of_hasStrength_one hS1' i x
      rw [ncard_codeTranslate, ← hcard_eq, ZMod.card] at hmul
      have hmul_r : ((T.filter (fun u ↦ u i = x)).card : ℝ) * (q : ℝ) = (C.ncard : ℝ) := by
        exact_mod_cast hmul
      rw [eq_div_of_mul_eq hq_pos.ne' hmul_r]
    rw [Finset.sum_congr rfl fun x _ ↦ hfib x, ← Finset.mul_sum, sum_homogeneousWeight_eq hq lam]
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_assoc]

/-- **Lemma 3** (`\label{lemma:3}`, `main.tex:192–194`): for any matrix `H : Matrix ι ι ℂ`
(in particular any `H ∈ BH(n, q)`, `q > 1`) and `v : ι → ZMod q`,
`∑_{u ∈ v + C_H} wt(u) = n * φ(q) * |C_H|`. -/
theorem sum_vecHomogeneousWeight_translate_butsonCode {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (hq : 1 < q) (H : Matrix ι ι ℂ) (v : ι → ZMod q) :
    ∑ u ∈ (Set.toFinite (codeTranslate v (butsonCode q H))).toFinset,
        vecHomogeneousWeight q (Nat.totient q : ℝ) u =
      (Fintype.card ι : ℝ) * (Nat.totient q : ℝ) * ((butsonCode q H).ncard : ℝ) :=
  sum_vecHomogeneousWeight_translate_of_hasStrength_one hq (Nat.totient q : ℝ)
    (hasStrength_one_of_isSelfComplementaryCode (isSelfComplementaryCode_butsonCode q H)) v

/-- **Lemma 3, prime-power specialization** (`\label{lemma:3}`, `main.tex:193`): when `q = p ^ k`
for prime `p` and `k ≥ 2`, under the Heng–Yue scaling `λ = p ^ (k - 1) - p ^ (k - 2)`,
`∑_{u ∈ v + C_H} wt(u) = n * (p ^ (k - 1) - p ^ (k - 2)) * |C_H|`. -/
theorem sum_vecHomogeneousWeight_translate_butsonCode_primePow {ι : Type*} [Fintype ι]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 2 ≤ k) (H : Matrix ι ι ℂ)
    (v : ι → ZMod (p ^ k)) :
    ∑ u ∈ (Set.toFinite (codeTranslate v (butsonCode (p ^ k) H))).toFinset,
        vecHomogeneousWeight (p ^ k) ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) u =
      (Fintype.card ι : ℝ) * ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) *
        ((butsonCode (p ^ k) H).ncard : ℝ) :=
  sum_vecHomogeneousWeight_translate_of_hasStrength_one
    (one_lt_pow₀ hp.one_lt (by omega))
    ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2))
    (hasStrength_one_of_isSelfComplementaryCode (isSelfComplementaryCode_butsonCode (p ^ k) H)) v

/-- Strength-1 covering-radius upper bound for any nonempty code `C ⊆ ι → ZMod q` (`q > 1`) of
strength `1`: `r(C) ≤ |ι| * lam`. -/
theorem coveringRadius_le_of_hasStrength_one {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 < q)
    (lam : ℝ) {C : Set (ι → ZMod q)} (hC : C.Nonempty) (hS1 : HasStrength 1 C) :
    homogeneousCoveringRadius q lam C ≤ (Fintype.card ι : ℝ) * lam := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [homogeneousCoveringRadius_le_iff lam hC]
  intro v
  by_contra hnot
  push Not at hnot
  let T : Finset (ι → ZMod q) := (Set.toFinite (codeTranslate (-v) C)).toFinset
  have hT_coe : (T : Set (ι → ZMod q)) = codeTranslate (-v) C := Set.Finite.coe_toFinset _
  have hT_ne : T.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨-v + c, (Set.Finite.mem_toFinset _).mpr (mem_codeTranslate.mpr ⟨c, hc, rfl⟩)⟩
  have hgt : ∀ u ∈ T, (Fintype.card ι : ℝ) * lam < vecHomogeneousWeight q lam u := fun u hu ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_codeTranslate.mp ((Set.Finite.mem_toFinset _).mp hu)
    have hdist : vecHomogeneousWeight q lam (-v + c) = homogeneousDist q lam v c := by
      rw [homogeneousDist_eq_vecHomogeneousWeight, ← vecHomogeneousWeight_neg lam (v - c)]
      congr 1; abel
    rw [hdist]
    exact hnot c hc
  have hlt := Finset.sum_lt_sum_of_nonempty hT_ne hgt
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hT_card : (T.card : ℝ) = (C.ncard : ℝ) := by
    rw [← ncard_codeTranslate (-v) C, ← hT_coe, Set.ncard_coe_finset]
  have hsum := sum_vecHomogeneousWeight_translate_of_hasStrength_one hq lam hS1 (-v)
  rw [hT_card] at hlt
  linarith

/-- **Theorem 4** (`main.tex:203–208`): for any matrix `H : Matrix ι ι ℂ` (in particular any
`H ∈ BH(n, q)`, `q > 1`, nonempty `ι`), the `φ(q)`-scaled homogeneous covering radius satisfies
`r(C_H) ≤ n * φ(q)`. -/
theorem coveringRadius_butsonCode_le_strength_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℕ} (hq : 1 < q) (H : Matrix ι ι ℂ) :
    homogeneousCoveringRadius q (Nat.totient q : ℝ) (butsonCode q H) ≤
      (Fintype.card ι : ℝ) * (Nat.totient q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  exact coveringRadius_le_of_hasStrength_one hq (Nat.totient q : ℝ) (butsonCode_nonempty q H)
    (hasStrength_one_of_isSelfComplementaryCode (isSelfComplementaryCode_butsonCode q H))

/-- **Theorem 4, prime-power specialization** (`main.tex:204`): when `q = p ^ k` for prime `p`
and `k ≥ 2`, under the Heng–Yue scaling `λ = p ^ (k - 1) - p ^ (k - 2)`,
`r(C_H) ≤ n * (p ^ (k - 1) - p ^ (k - 2))`. -/
theorem coveringRadius_butsonCode_primePow_le_strength_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (H : Matrix ι ι ℂ) :
    homogeneousCoveringRadius (p ^ k) ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2))
        (butsonCode (p ^ k) H) ≤
      (Fintype.card ι : ℝ) * ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact coveringRadius_le_of_hasStrength_one (one_lt_pow₀ hp.one_lt (by omega))
    ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) (butsonCode_nonempty (p ^ k) H)
    (hasStrength_one_of_isSelfComplementaryCode (isSelfComplementaryCode_butsonCode (p ^ k) H))

/-! ### 2. Kronecker Construction (Proposition 1, `main.tex:212–223`) -/

/-- **Proposition 1 (matrix membership)** (`\label{prop:1}`, `main.tex:212–223`): for any prime `p`,
the Kronecker square `F_p ⊗ₖ F_p` belongs to `BH(p^2, p)`. -/
theorem fourierKronecker_isButsonHadamard {p : ℕ} [NeZero p] :
    IsButsonHadamard p (Matrix.fourierButsonMatrix p ⊗ₖ Matrix.fourierButsonMatrix p) :=
  (Matrix.isButsonHadamard_fourierButsonMatrix p).kronecker
    (Matrix.isButsonHadamard_fourierButsonMatrix p)

/-- Block structure of `F_p ⊗ₖ F_p` (`main.tex:213–217`): block `(i₁, j₁)` equals
`ζ_p^{(i₁ * j₁).val} * F_p`. -/
theorem fourierKronecker_block_apply {p : ℕ} [NeZero p] (i₁ i₂ j₁ j₂ : ZMod p) :
    (Matrix.fourierButsonMatrix p ⊗ₖ Matrix.fourierButsonMatrix p) (i₁, i₂) (j₁, j₂) =
      Complex.zetaRoot p ^ (i₁ * j₁).val * Matrix.fourierButsonMatrix p i₂ j₂ := by
  rw [Matrix.kroneckerMap_apply, Matrix.fourierButsonMatrix_apply,
    Complex.zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val]

/-- The bottom-right block `(p - 1, p - 1)` (i.e. `(-1, -1)` in `ZMod p`) of `F_p ⊗ₖ F_p` is
`ζ_p * F_p` (`main.tex:216`). -/
theorem fourierKronecker_last_block {p : ℕ} (hp : 1 < p) (i₂ j₂ : ZMod p) :
    (Matrix.fourierButsonMatrix p ⊗ₖ Matrix.fourierButsonMatrix p)
        ((-1 : ZMod p), i₂) ((-1 : ZMod p), j₂) =
      Complex.zetaRoot p * Matrix.fourierButsonMatrix p i₂ j₂ := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  rw [fourierKronecker_block_apply, neg_mul_neg, one_mul, ZMod.val_one, pow_one]

/-- **Proposition 1 (strength 2)** (`\label{prop:1}`, `main.tex:212–223`): the Butson Hadamard code
of `F_p ⊗ₖ F_p` over `ZMod p` (for prime `p`) has strength `2`. -/
theorem isStrengthTwoCode_butsonCode_fourierKronecker {p : ℕ} [NeZero p] (hp : p.Prime) :
    IsStrengthTwoCode
      (butsonCode p (Matrix.fourierButsonMatrix p ⊗ₖ Matrix.fourierButsonMatrix p)) :=
  isStrengthTwoCode_butsonCode_of_prime hp fourierKronecker_isButsonHadamard

/-- Orthogonal-array form of Proposition 1: `C_{F_p ⊗ F_p}` satisfies `HasStrength 2`. -/
theorem hasStrength_two_butsonCode_fourierKronecker {p : ℕ} (hp : p.Prime) :
    HasStrength 2
      (butsonCode p (Matrix.fourierButsonMatrix p ⊗ₖ Matrix.fourierButsonMatrix p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact hasStrength_two_iff_isStrengthTwoCode.mpr (isStrengthTwoCode_butsonCode_fourierKronecker hp)

/-! ### 3. Second Moment (Lemma 4) and Norse-Type Upper Bound (Theorem 5) -/

private lemma sum_sq_homogeneousWeight_prime_phi {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∑ x : ZMod p, (homogeneousWeight p (Nat.totient p : ℝ) x) ^ 2 =
      ((p : ℝ) - 1) * (p : ℝ) ^ 2 := by
  simp_rw [homogeneousWeight_prime_phi hp]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [↓reduceIte, zero_pow two_ne_zero, zero_add]
  have hcongr : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (if x = 0 then (0 : ℝ) else (p : ℝ)) ^ 2 =
      ∑ _x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (p : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [hne]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one]

/-- Second-moment identity for any self-complementary strength-2 code `C ⊆ ι → ZMod p` (`p` prime)
under the `φ(p)`-scaled homogeneous weight:
`∑_{u ∈ v + C} wt(u)^2 = |C| * n * (p - 1) * (n * (p - 1) + 1)`. -/
theorem sum_sq_vecHomogeneousWeight_translate_of_isStrengthTwoCode {ι : Type*} [Fintype ι]
    {p : ℕ} [NeZero p] (hp : p.Prime) {C : Set (ι → ZMod p)}
    (hSC : IsSelfComplementaryCode C) (hS2 : IsStrengthTwoCode C) (v : ι → ZMod p) :
    ∑ u ∈ (Set.toFinite (codeTranslate v C)).toFinset,
        (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 =
      (C.ncard : ℝ) * (Fintype.card ι : ℝ) * ((p : ℝ) - 1) *
        ((Fintype.card ι : ℝ) * ((p : ℝ) - 1) + 1) := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_sq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hp_pos 2
  let T : Finset (ι → ZMod p) := (Set.toFinite (codeTranslate v C)).toFinset
  have hT_coe : (T : Set (ι → ZMod p)) = codeTranslate v C := Set.Finite.coe_toFinset _
  have hS1' : HasStrength 1 (codeTranslate v C) :=
    (hasStrength_codeTranslate_iff 1 v C).mpr (hasStrength_one_of_isSelfComplementaryCode hSC)
  have hS2' : IsStrengthTwoCode (codeTranslate v C) :=
    hasStrength_two_iff_isStrengthTwoCode.mp
      ((hasStrength_codeTranslate_iff 2 v C).mpr (hasStrength_two_iff_isStrengthTwoCode.mpr hS2))
  let w : ZMod p → ℝ := homogeneousWeight p (Nat.totient p : ℝ)
  have hexpand : ∀ u : ι → ZMod p,
      (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 =
        ∑ i : ι, ∑ j : ι, w (u i) * w (u j) := fun u ↦ by
    rw [vecHomogeneousWeight_eq_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∑ i : ι, ∑ u ∈ T, ∑ j : ι, w (u i) * w (u j) =
      ∑ i : ι, ∑ j : ι, ∑ u ∈ T, w (u i) * w (u j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hpair : ∀ i j : ι, ∑ u ∈ T, w (u i) * w (u j) =
      if i = j then (C.ncard : ℝ) * (p : ℝ) * ((p : ℝ) - 1)
      else (C.ncard : ℝ) * ((p : ℝ) - 1) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p)))
        (g := fun u : ι → ZMod p ↦ u i) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ x : ZMod p,
          ∑ u ∈ T.filter (fun u ↦ u i = x), w (u i) * w (u i) =
            ((C.ncard : ℝ) / p) * (w x) ^ 2 := fun x ↦ by
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2, ← sq],
          Finset.sum_const, nsmul_eq_mul]
        have hcard_eq : (T.filter (fun u ↦ u i = x)).card =
            {u ∈ codeTranslate v C | u i = x}.ncard := by
          rw [show {u ∈ codeTranslate v C | u i = x} =
            ((T.filter fun u ↦ u i = x) : Set (ι → ZMod p)) by ext u; simp [← hT_coe],
            Set.ncard_coe_finset]
        have hmul := ncard_filter_coord_eq_of_hasStrength_one hS1' i x
        rw [ncard_codeTranslate, ← hcard_eq, ZMod.card] at hmul
        have hmul_r : ((T.filter (fun u ↦ u i = x)).card : ℝ) * (p : ℝ) = (C.ncard : ℝ) := by
          exact_mod_cast hmul
        rw [eq_div_of_mul_eq hp_pos.ne' hmul_r]
      rw [Finset.sum_congr rfl fun x _ ↦ hfib x, ← Finset.mul_sum,
        sum_sq_homogeneousWeight_prime_phi hp]
      field_simp
    · simp only [hij, ↓reduceIte]
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p × ZMod p)))
        (g := fun u : ι → ZMod p ↦ (u i, u j)) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ xy : ZMod p × ZMod p,
          ∑ u ∈ T.filter (fun u ↦ (u i, u j) = xy), w (u i) * w (u j) =
            ((C.ncard : ℝ) / (p : ℝ) ^ 2) * (w xy.1 * w xy.2) := fun xy ↦ by
        rw [Finset.sum_congr rfl (g := fun _ ↦ w xy.1 * w xy.2) fun u hu ↦ by
          have h := (Finset.mem_filter.mp hu).2
          rw [← h],
          Finset.sum_const, nsmul_eq_mul]
        have hcard_eq : (T.filter (fun u ↦ (u i, u j) = xy)).card =
            {u ∈ codeTranslate v C | u i = xy.1 ∧ u j = xy.2}.ncard := by
          rw [show {u ∈ codeTranslate v C | u i = xy.1 ∧ u j = xy.2} =
            ((T.filter fun u ↦ (u i, u j) = xy) : Set (ι → ZMod p)) by
              ext u; simp [← hT_coe, Prod.ext_iff], Set.ncard_coe_finset]
        have hmul := hS2'.ncard_pair_mul hij xy.1 xy.2
        rw [ncard_codeTranslate, ← hcard_eq, ZMod.card] at hmul
        have hmul_r : ((T.filter (fun u ↦ (u i, u j) = xy)).card : ℝ) * (p : ℝ) ^ 2 =
            (C.ncard : ℝ) := by
          exact_mod_cast hmul
        rw [eq_div_of_mul_eq hp_sq_pos.ne' hmul_r]
      rw [Finset.sum_congr rfl fun xy _ ↦ hfib xy, ← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, w, sum_homogeneousWeight_eq hp.one_lt,
        Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
      field_simp
  simp_rw [hpair]
  have hinner : ∀ i : ι,
      ∑ j : ι, (if i = j then (C.ncard : ℝ) * (p : ℝ) * ((p : ℝ) - 1)
        else (C.ncard : ℝ) * ((p : ℝ) - 1) ^ 2) =
        (C.ncard : ℝ) * (p : ℝ) * ((p : ℝ) - 1) +
          ((Fintype.card ι : ℝ) - 1) * ((C.ncard : ℝ) * ((p : ℝ) - 1) ^ 2) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        (if i = j then (C.ncard : ℝ) * (p : ℝ) * ((p : ℝ) - 1)
          else (C.ncard : ℝ) * ((p : ℝ) - 1) ^ 2) =
        ∑ _j ∈ Finset.univ.erase i, (C.ncard : ℝ) * ((p : ℝ) - 1) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul]
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Nat.cast_sub hcard_pos, Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Lemma 4** (`main.tex:255–269`): for any prime `p`, `H ∈ BH(n, p)` (nonempty finite `ι`),
and `v : ι → ZMod p`,
`∑_{u ∈ v + C_H} wt(u)^2 = n^2 * (p - 1) * ((p - 1) * |C_H| + p)`. -/
theorem sum_sq_vecHomogeneousWeight_translate_butsonCode_prime {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {p : ℕ} [NeZero p] (hp : p.Prime) {H : Matrix ι ι ℂ}
    (hH : IsButsonHadamard p H) (v : ι → ZMod p) :
    ∑ u ∈ (Set.toFinite (codeTranslate v (butsonCode p H))).toFinset,
        (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 =
      (Fintype.card ι : ℝ) ^ 2 * ((p : ℝ) - 1) *
        (((p : ℝ) - 1) * ((butsonCode p H).ncard : ℝ) + (p : ℝ)) := by
  rw [sum_sq_vecHomogeneousWeight_translate_of_isStrengthTwoCode hp
    (isSelfComplementaryCode_butsonCode p H) (isStrengthTwoCode_butsonCode_of_prime hp hH) v]
  have hcard : ((butsonCode p H).ncard : ℝ) = (p : ℝ) * (Fintype.card ι : ℝ) := by
    exact_mod_cast ncard_butsonCode_eq hH
  rw [hcard]
  ring

private lemma sum_vecHomogeneousWeight_const_shift_prime {ι : Type*} [Fintype ι]
    {p : ℕ} [NeZero p] (hp : p.Prime) (u : ι → ZMod p) :
    ∑ ω : ZMod p, vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u) =
      (Fintype.card ι : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
  simp_rw [vecHomogeneousWeight_eq_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : ι,
      ∑ ω : ZMod p, homogeneousWeight p (Nat.totient p : ℝ) (ω + u i) =
        (p : ℝ) * ((p : ℝ) - 1) := fun i ↦ by
    have hshift : ∑ ω : ZMod p, homogeneousWeight p (Nat.totient p : ℝ) (ω + u i) =
        ∑ x : ZMod p, homogeneousWeight p (Nat.totient p : ℝ) x :=
      Finset.sum_equiv (Equiv.addRight (u i)) (fun _ ↦ by simp) fun _ _ ↦ rfl
    rw [hshift, sum_homogeneousWeight_eq hp.one_lt, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  simp_rw [Pi.add_apply, Function.const_apply, hcoord, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_assoc]

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a : α, f a ^ 2 ≤ (∑ a : α, f a) ^ 2 := by
  classical
  have hterm : ∀ a : α, f a * (∑ b : α, f b) = f a ^ 2 + ∑ b ∈ Finset.univ.erase a, f a * f b :=
    fun a ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sq]
  rw [sq, Finset.sum_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hnonneg : 0 ≤ ∑ a : α, ∑ b ∈ Finset.univ.erase a, f a * f b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hf a) (hf b)
  linarith

/-- **Theorem 5 (real form)** (`\label{thm:1}`, `main.tex:275–299`): for any prime `p` and
`H ∈ BH(n, p)` (nonempty `ι`), `C_H` is self-complementary of strength `2` and satisfies
`r(C_H) ≤ n * (p - 1) - n * √(p / |C_H|)`. -/
theorem coveringRadius_butsonCode_prime_le_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {p : ℕ} [NeZero p] (hp : p.Prime) {H : Matrix ι ι ℂ} (hH : IsButsonHadamard p H) :
    IsSelfComplementaryCode (butsonCode p H) ∧
      IsStrengthTwoCode (butsonCode p H) ∧
      homogeneousCoveringRadius p (Nat.totient p : ℝ) (butsonCode p H) ≤
        (Fintype.card ι : ℝ) * ((p : ℝ) - 1) -
          (Fintype.card ι : ℝ) * Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ)) := by
  classical
  have hSC : IsSelfComplementaryCode (butsonCode p H) := isSelfComplementaryCode_butsonCode p H
  have hS2 : IsStrengthTwoCode (butsonCode p H) := isStrengthTwoCode_butsonCode_of_prime hp hH
  refine ⟨hSC, hS2, ?_⟩
  set n : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := homogeneousCoveringRadius p (Nat.totient p : ℝ) (butsonCode p H)
  have hC_ne : (butsonCode p H).Nonempty := butsonCode_nonempty p H
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : ((butsonCode p H).ncard : ℝ) = (p : ℝ) * n := by
    change ((butsonCode p H).ncard : ℝ) = (p : ℝ) * (Fintype.card ι : ℝ)
    exact_mod_cast ncard_butsonCode_eq hH
  have hcard_pos : (0 : ℝ) < ((butsonCode p H).ncard : ℝ) := by rw [hcard_eq]; positivity
  -- Step 1: pick a deep hole `v` attaining `r = r(C_H)`, so every `u ∈ (-v) + C_H` has `wt(u) ≥ r`.
  obtain ⟨v, hv⟩ := exists_word_homogeneousDistToCode_eq_homogeneousCoveringRadius
    (Nat.totient p : ℝ) hC_ne
  let T : Finset (ι → ZMod p) := (Set.toFinite (codeTranslate (-v) (butsonCode p H))).toFinset
  have hT_coe : (T : Set (ι → ZMod p)) = codeTranslate (-v) (butsonCode p H) :=
    Set.Finite.coe_toFinset _
  have hT_card : (T.card : ℝ) = ((butsonCode p H).ncard : ℝ) := by
    rw [← ncard_codeTranslate (-v) (butsonCode p H), ← hT_coe, Set.ncard_coe_finset]
  have hT_sc : ∀ u ∈ T, ∀ ω : ZMod p, Function.const ι ω + u ∈ T := fun u hu ω ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_codeTranslate.mp ((Set.Finite.mem_toFinset _).mp hu)
    refine (Set.Finite.mem_toFinset _).mpr
      (mem_codeTranslate.mpr ⟨Function.const ι ω + c, hSC.add_const_mem hc ω, ?_⟩)
    ext i; simp only [Pi.add_apply, Function.const_apply]; ring
  have hr_le : ∀ u ∈ T, r ≤ vecHomogeneousWeight p (Nat.totient p : ℝ) u := fun u hu ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_codeTranslate.mp ((Set.Finite.mem_toFinset _).mp hu)
    have hdist : vecHomogeneousWeight p (Nat.totient p : ℝ) (-v + c) =
        homogeneousDist p (Nat.totient p : ℝ) v c := by
      rw [homogeneousDist_eq_vecHomogeneousWeight,
        ← vecHomogeneousWeight_neg (Nat.totient p : ℝ) (v - c)]
      congr 1; abel
    rw [hdist]
    exact hv.symm.trans_le (homogeneousDistToCode_le _ v hc)
  -- Step 2: deduce `r ≤ n * (p - 1)` from the shift sum (`main.tex:282–287`).
  have hr_le_np1 : r ≤ n * ((p : ℝ) - 1) := by
    obtain ⟨c₀, hc₀⟩ := hC_ne
    have hu₀ : -v + c₀ ∈ T :=
      (Set.Finite.mem_toFinset _).mpr (mem_codeTranslate.mpr ⟨c₀, hc₀, rfl⟩)
    have hsum_ge : (p : ℝ) * r ≤
        ∑ ω : ZMod p,
          vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + (-v + c₀)) := by
      calc (p : ℝ) * r = ∑ _ω : ZMod p, r := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ hr_le _ (hT_sc _ hu₀ ω)
    rw [sum_vecHomogeneousWeight_const_shift_prime hp] at hsum_ge
    nlinarith
  set ρ : ℝ := n * ((p : ℝ) - 1) - r
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr hr_le_np1
  -- Step 3: coset second-moment upper bound (`main.tex:288–295`).
  have hcoset_le : ∀ u ∈ T,
      ∑ ω : ZMod p, (vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) ^ 2 ≤
        (p : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2) := fun u hu ↦ by
    let d : ZMod p → ℝ := fun ω ↦
      vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u) - r
    have hd_nonneg : ∀ ω : ZMod p, 0 ≤ d ω := fun ω ↦ sub_nonneg.mpr (hr_le _ (hT_sc u hu ω))
    have hd_sum : ∑ ω : ZMod p, d ω = (p : ℝ) * ρ := by
      rw [show (∑ ω : ZMod p, d ω) =
          (∑ ω : ZMod p, vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) -
            (∑ _ω : ZMod p, r) from Finset.sum_sub_distrib _ _,
        sum_vecHomogeneousWeight_const_shift_prime hp, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      dsimp only [ρ, n]
      ring
    have hd_sq_le : ∑ ω : ZMod p, d ω ^ 2 ≤ ((p : ℝ) * ρ) ^ 2 := by
      rw [← hd_sum]
      exact sum_sq_le_sq_sum_of_nonneg hd_nonneg
    have hrew : ∑ ω : ZMod p,
        (vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) ^ 2 =
        (p : ℝ) * r ^ 2 + 2 * r * ((p : ℝ) * ρ) + ∑ ω : ZMod p, d ω ^ 2 := by
      have hpt (ω : ZMod p) :
          (vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) ^ 2 =
            r ^ 2 + 2 * r * d ω + d ω ^ 2 := by dsimp [d]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, ← Finset.mul_sum, hd_sum]
    have halg : (p : ℝ) * r ^ 2 + 2 * r * ((p : ℝ) * ρ) + ((p : ℝ) * ρ) ^ 2 =
        (p : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2) := by
      dsimp [ρ]; ring
    linarith
  -- Step 4: average over `u ∈ T` and combine with Lemma 4 (`main.tex:296–298`).
  have hdouble_eq : ∑ u ∈ T, ∑ ω : ZMod p,
      (vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) ^ 2 =
      (p : ℝ) * ∑ u ∈ T, (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 := by
    rw [Finset.sum_comm]
    have hshift : ∀ ω : ZMod p,
        ∑ u ∈ T, (vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) ^ 2 =
          ∑ u ∈ T, (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 := fun ω ↦
      Finset.sum_bij (fun u _ ↦ Function.const ι ω + u)
        (fun u hu ↦ hT_sc u hu ω)
        (fun _ _ _ _ h ↦ add_left_cancel h)
        (fun u hu ↦ ⟨Function.const ι (-ω) + u, hT_sc u hu (-ω),
          by ext i; simp [← add_assoc]⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hdouble_le : (p : ℝ) * ∑ u ∈ T, (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 ≤
      ((butsonCode p H).ncard : ℝ) *
        ((p : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2)) := by
    rw [← hdouble_eq, ← hT_card]
    calc ∑ u ∈ T, ∑ ω : ZMod p,
          (vecHomogeneousWeight p (Nat.totient p : ℝ) (Function.const ι ω + u)) ^ 2
        ≤ ∑ _u ∈ T, (p : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2) :=
          Finset.sum_le_sum hcoset_le
      _ = (T.card : ℝ) * ((p : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_le : ∑ u ∈ T, (vecHomogeneousWeight p (Nat.totient p : ℝ) u) ^ 2 ≤
      ((butsonCode p H).ncard : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2) := by
    nlinarith
  have hlem4 := sum_sq_vecHomogeneousWeight_translate_butsonCode_prime hp hH (-v)
  have hcomb : n ^ 2 * ((p : ℝ) - 1) * (((p : ℝ) - 1) * ((butsonCode p H).ncard : ℝ) + (p : ℝ)) ≤
      ((butsonCode p H).ncard : ℝ) * (n ^ 2 * ((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ρ ^ 2) := by
    simpa only [T, n] using hlem4.symm.trans_le hsum_le
  have hρ_sq : (p : ℝ) * n ^ 2 / ((butsonCode p H).ncard : ℝ) ≤ ρ ^ 2 := by
    rw [div_le_iff₀ hcard_pos]
    have hmul : (p : ℝ) * n ^ 2 * ((p : ℝ) - 1) ≤
        ρ ^ 2 * ((butsonCode p H).ncard : ℝ) * ((p : ℝ) - 1) := by
      linarith
    exact le_of_mul_le_mul_right hmul hp1_pos
  have hsqrt_le : n * Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ)) ≤ ρ := by
    have hsq_eq : (n * Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ))) ^ 2 =
        (p : ℝ) * n ^ 2 / ((butsonCode p H).ncard : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hp_pos.le hcard_pos.le)]
      ring
    have hsq_le : (n * Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ))) ^ 2 ≤ ρ ^ 2 := by
      rw [hsq_eq]; exact hρ_sq
    nlinarith [mul_nonneg hn_pos.le (Real.sqrt_nonneg ((p : ℝ) / ((butsonCode p H).ncard : ℝ)))]
  dsimp [ρ] at hsqrt_le
  linarith

/-- **Repaired Theorem 5** (`\label{thm:1}`, `main.tex:275–299`): for any prime `p` and
`H ∈ BH(n, p)` (nonempty `ι`), `C_H` is self-complementary of strength `2` and satisfies
`r(C_H) ≤ n * (p - 1) - ⌈n * √(p / |C_H|)⌉` (correcting the placement of `n` inside the ceiling
from `main.tex:276`). -/
theorem coveringRadius_butsonCode_prime_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℕ} [NeZero p] (hp : p.Prime) {H : Matrix ι ι ℂ} (hH : IsButsonHadamard p H) :
    IsSelfComplementaryCode (butsonCode p H) ∧
      IsStrengthTwoCode (butsonCode p H) ∧
      homogeneousCoveringRadius p (Nat.totient p : ℝ) (butsonCode p H) ≤
        (Fintype.card ι : ℝ) * ((p : ℝ) - 1) -
          (Nat.ceil ((Fintype.card ι : ℝ) *
            Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ))) : ℝ) := by
  obtain ⟨hSC, hS2, hreal⟩ := coveringRadius_butsonCode_prime_le_real hp hH
  refine ⟨hSC, hS2, ?_⟩
  have hr_nat : homogeneousCoveringRadius p (Nat.totient p : ℝ) (butsonCode p H) =
      ((p * TauCeti.coveringRadius (butsonCode p H) : ℕ) : ℝ) := by
    rw [homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius hp, Nat.cast_mul]
  have hnp_nat : (Fintype.card ι : ℝ) * ((p : ℝ) - 1) =
      ((Fintype.card ι * (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  set rNat : ℕ := p * TauCeti.coveringRadius (butsonCode p H)
  set mNat : ℕ := Fintype.card ι * (p - 1)
  have hr_le_m : rNat ≤ mNat := by
    have h1 : (rNat : ℝ) ≤ (mNat : ℝ) := by
      have hsq_nn : 0 ≤ (Fintype.card ι : ℝ) *
          Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ)) := by positivity
      linarith [hr_nat, hnp_nat]
    exact_mod_cast h1
  have hceil_le : Nat.ceil ((Fintype.card ι : ℝ) *
      Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ))) ≤ mNat - rNat := by
    rw [Nat.ceil_le, Nat.cast_sub hr_le_m]
    linarith [hr_nat, hnp_nat]
  have hceil_r : (Nat.ceil ((Fintype.card ι : ℝ) *
      Real.sqrt ((p : ℝ) / ((butsonCode p H).ncard : ℝ))) : ℝ) ≤ (mNat : ℝ) - (rNat : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hceil_le
    rwa [Nat.cast_sub hr_le_m] at h
  linarith [hr_nat, hnp_nat]

/-- **Counterexample to the literal inequality of Theorem 5** (`\label{thm:1}`, `main.tex:276`):
for `p = 2` and `H = F_2 ⊗ₖ F_2 ∈ BH(4, 2)` (dephased at `(0, 0)`), `C_H` is a self-complementary
strength-2 Butson code of cardinality `8` with `r(C_H) = 2`, whereas the literal bound
`n * (p - 1 - ⌈√(p / |C_H|)⌉)` evaluates to `4 * (2 - 1 - 1) = 0 < 2`. -/
theorem theorem_five_literal_counterexample :
    let H := Matrix.fourierButsonMatrix 2 ⊗ₖ Matrix.fourierButsonMatrix 2
    IsButsonHadamard 2 H ∧
      Matrix.IsDephasedAt ((0 : ZMod 2), (0 : ZMod 2)) H ∧
      IsSelfComplementaryCode (butsonCode 2 H) ∧
      IsStrengthTwoCode (butsonCode 2 H) ∧
      (butsonCode 2 H).ncard = 8 ∧
      homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) = 2 ∧
      ¬ (homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) ≤
          (Fintype.card (ZMod 2 × ZMod 2) : ℝ) *
            ((2 : ℝ) - 1 -
              (Nat.ceil (Real.sqrt ((2 : ℝ) / ((butsonCode 2 H).ncard : ℝ))) : ℝ))) := by
  intro H
  have hH : IsButsonHadamard 2 H := fourierKronecker_isButsonHadamard
  have hdeph : Matrix.IsDephasedAt ((0 : ZMod 2), (0 : ZMod 2)) H := by
    rw [Matrix.isDephasedAt_iff]
    constructor <;> intro p <;>
      simp [H, Matrix.kroneckerMap_apply, Matrix.fourierButsonMatrix_apply]
  have hSC : IsSelfComplementaryCode (butsonCode 2 H) := isSelfComplementaryCode_butsonCode 2 H
  have hS2 : IsStrengthTwoCode (butsonCode 2 H) :=
    isStrengthTwoCode_butsonCode_fourierKronecker Nat.prime_two
  have hcard : (butsonCode 2 H).ncard = 8 := by
    rw [ncard_butsonCode_eq hH, Fintype.card_prod, ZMod.card]
  have hsqrt : Real.sqrt ((2 : ℝ) / (8 : ℝ)) = (1 / 2 : ℝ) := by
    rw [show (2 : ℝ) / (8 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) = 2 := by
    have hupper := (coveringRadius_butsonCode_prime_le Nat.prime_two hH).2.2
    rw [hcard, Fintype.card_prod, ZMod.card] at hupper
    push_cast at hupper
    rw [hsqrt] at hupper
    have hceil : Nat.ceil ((4 : ℝ) * (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hceil] at hupper
    have hupper' :
        homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) ≤ 2 := by
      push_cast at hupper
      linarith
    have hlower : (2 : ℝ) ≤ homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) := by
      let x₀ : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ if p = (1, 1) then 1 else 0
      refine le_homogeneousCoveringRadius_of_forall_le _ (butsonCode_nonempty 2 H) x₀ fun c hc ↦ ?_
      rw [homogeneousDist_prime_phi_eq_mul_hammingDist Nat.prime_two]
      have hne : x₀ ≠ c := by
        rintro rfl
        obtain ⟨⟨i₁, i₂⟩, α, hce⟩ := mem_butsonCode.mp hc
        have heval (a b : ZMod 2) : x₀ (a, b) = i₁ * a + i₂ * b + α := by
          have h := congrFun hce (a, b)
          simp only [Pi.add_apply, Matrix.butsonLog_apply, Function.const_apply, H,
            Matrix.kroneckerMap_apply, Matrix.fourierButsonMatrix_apply,
            ← AddChar.map_add_eq_mul, Complex.rootLog_stdAddChar] at h
          exact h.symm
        have hsum : x₀ (0, 0) + x₀ (0, 1) + x₀ (1, 0) + x₀ (1, 1) = (1 : ZMod 2) := by
          decide
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [heval 0 0, heval 0 1, heval 1 0, heval 1 1] at hsum
        have hzero : (i₁ * 0 + i₂ * 0 + α) + (i₁ * 0 + i₂ * 1 + α) +
            (i₁ * 1 + i₂ * 0 + α) + (i₁ * 1 + i₂ * 1 + α) = 0 := by
          calc (i₁ * 0 + i₂ * 0 + α) + (i₁ * 0 + i₂ * 1 + α) +
                (i₁ * 1 + i₂ * 0 + α) + (i₁ * 1 + i₂ * 1 + α)
              = (2 : ZMod 2) * (i₁ + i₂ + 2 * α) := by ring
            _ = 0 := by rw [h2, zero_mul]
        rw [hzero] at hsum
        exact (by decide : (0 : ZMod 2) ≠ 1) hsum
      have hd_pos : 1 ≤ hammingDist x₀ c := Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hne)
      have hd_r : (1 : ℝ) ≤ (hammingDist x₀ c : ℝ) := by exact_mod_cast hd_pos
      push_cast
      linarith
    exact le_antisymm hupper' hlower
  refine ⟨hH, hdeph, hSC, hS2, hcard, hrad, ?_⟩
  rw [hrad, hcard, Fintype.card_prod, ZMod.card]
  push_cast
  rw [hsqrt]
  have hceil : Nat.ceil (1 / 2 : ℝ) = 1 := by
    rw [Nat.ceil_eq_iff (by decide)]; norm_num
  rw [hceil]
  norm_num

end Papers.arxiv_2508_12859
