module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17694.RecurrenceMatrices

/-!
# Growing-Block Recurrence Relations for $A_{[n]}(\boldsymbol{x})$ and $B_{[n]}(\boldsymbol{x})$

Formalization under standard Lean axioms of the growing-block decompositions $a_{[i, j]; k}$ and
$b_{[i, j]; k}$ of the recurrence matrices $T_k = S \Lambda_{[q]; k} S^{-1}$ under $q \le p$,
their banded vanishing structure, the corner triangularity and boundary entries of the extremal
blocks $a_{[n+1, n]; k}$ and $b_{[n, n+1]; k}$, the three- and four-term growing-block
recurrence relations for $A_{[n]}^{\mathrm{I}}(\boldsymbol{x})$ (together with sharpness of the
$p / q = 3/2$ threshold and the conjugated Section 3 version for $A_{[n]}(\boldsymbol{x})$), and
the $(\alpha + 2)$-term growing-block recurrence relations for
$B_{[n]}^{\mathrm{II}}(\boldsymbol{x})$ with $\alpha = \lceil p / q \rceil$ (together with the
conjugated Section 3 version for $B_{[n]}(\boldsymbol{x})$).

## Main declarations

- **Block index arithmetic**: `nPlus_triNum_mul_add`, `nPlus_lt_triNum_add_two_mul`,
  `ratio_three_halves_iff`.
- **Growing blocks of $T_k$ and band vanishing**: `aBlock`, `aBlock_def`, `aBlock_apply`,
  `bBlock`, `bBlock_def`, `bBlock_apply`, `aBlock_eq_zero_of_succ_lt`,
  `aBlock_zero_eq_zero_of_succ_lt`, `aBlock_one_eq_zero_of_succ_lt`,
  `aBlock_one_eq_zero_of_add_two_lt`, `aBlock_four_five_one_zero_two_ne_zero`,
  `bBlock_eq_zero_of_succ_lt`, `bBlock_eq_zero_of_add_ceil_lt`.
- **Extremal corner structure**: `aBlock_succ_eq_zero_of_lt`, `aBlock_succ_diag_eq_div`,
  `aBlock_succ_zero_structure`, `aBlock_succ_one_structure`, `bBlock_succ_eq_zero_of_lt`,
  `bBlock_succ_diag_eq_one`, `bBlock_succ_zero_structure`, `bBlock_succ_one_structure`.
- **Growing-block recurrences for $A_{[n]}^{\mathrm{I}}$ and $A_{[n]}$**:
  `X_smul_polyANormGrowing_eq_sum_range`, `X_zero_smul_polyANormGrowing`,
  `X_zero_smul_polyANormGrowing_Icc`, `X_one_smul_polyANormGrowing_three_term`,
  `X_one_smul_polyANormGrowing_three_term_of_ratio`, `X_one_smul_polyANormGrowing_four_term`,
  `X_one_smul_polyANormGrowing_four_term_Icc`, `prop_4_9_left_mul_shape_discrepancy`,
  `X_zero_smul_polyAGrowing`, `X_one_smul_polyAGrowing_three_term`,
  `X_one_smul_polyAGrowing_four_term`.
- **Growing-block recurrences for $B_{[n]}^{\mathrm{II}}$ and $B_{[n]}$**:
  `X_smul_polyBMonicGrowing_eq_sum_range`, `X_smul_polyBMonicGrowing`,
  `X_smul_polyBMonicGrowing_of_le`, `X_smul_polyBMonicGrowing_Icc`,
  `prop_4_10_corner_label_shape_discrepancy`, `X_smul_polyBGrowing`,
  `exists_momentMatrix_growingBlock_recurrences`.

## Source correspondence

- Section 4 (`arXiv:2507.17694v2`, lines 1066–1295): Proposition 4.9
  (`\label{Prop: RR for A - Matrix}`, lines 1068–1195) and Proposition 4.10 (lines 1196–1295).

## Formalization Notes

- **Proposition 4.9 (`\label{Prop: RR for A - Matrix}`, lines 1077, 1100, 1104 of
  `arXiv:2507.17694v2`)**: writes left-multiplied terms $a_{[i, n]; k} A_{[i]}(\boldsymbol{x})$
  instead of right-multiplied terms $A_{[i]}(\boldsymbol{x}) a_{[i, n]; k}$. Because
  $a_{[i, n]; k} \in \mathbb{R}^{(i+1)p \times (n+1)p}$ and
  $A_{[i]}(\boldsymbol{x}) \in \mathbb{R}^{p \times (i+1)p}[x_1, x_2]$, left multiplication
  $a_{[n+1, n]; k} A_{[n+1]}(\boldsymbol{x})$ is non-conformable whenever $n \ge 1$
  ($(n + 1)p \neq p$) and produces a $2p \times 2p$ matrix at $n = 0$ rather than a $p \times p$
  matrix (`prop_4_9_left_mul_shape_discrepancy`). Right multiplication
  $A_{[i]}(\boldsymbol{x}) a_{[i, n]; k}$ matches $A(\boldsymbol{x}) T_k = x_k A(\boldsymbol{x})$
  and yields a $p \times (n + 1)p$ matrix for all $n, i \in \mathbb{N}_0$.
- **Proposition 4.10 (lines 1207 and 1220 of `arXiv:2507.17694v2`)**: the displayed corner blocks
  of shape $(n + 1)q \times (n + 2)q$ are labeled $b_{[n+1, n]; 1}$ and $b_{[n+1, n]; 2}$ instead
  of $b_{[n, n+1]; 1}$ and $b_{[n, n+1]; 2}$ (`prop_4_10_corner_label_shape_discrepancy`).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Growing-Block Index Arithmetic and Band Bounds -/

private lemma sum_range_triNum_mul {R : Type*} [AddCommMonoid R] (r : ℕ) (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (triNum (n + 1) * r), f k =
      ∑ j ∈ Finset.range (n + 1),
        ∑ c : Fin ((j + 1) * r), f (triNum j * r + c) := by
  induction n with
  | zero =>
      simp only [triNum_zero, triNum_one, zero_mul, zero_add, Finset.range_one,
        Finset.sum_singleton]
      rw [Fin.sum_univ_eq_sum_range (fun c ↦ f c)]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsplit : triNum (n + 2) * r = triNum (n + 1) * r + (n + 2) * r := by
        rw [triNum_succ, Nat.add_mul]
      rw [hsplit, Finset.sum_range_add,
        Fin.sum_univ_eq_sum_range (fun c ↦ f (triNum (n + 1) * r + c))]

private lemma specialF_toNat_triNum_mul_add {r : ℕ} [NeZero r] {i u : ℕ}
    (hu : u < (i + 1) * r) :
    (specialF (((triNum i * r + u : ℕ) : ℝ) / r)).toNat = i := by
  have hr : 0 < r := NeZero.pos r
  have hdiv : (triNum i * r + u) / r = triNum i + u / r := by
    rw [Nat.mul_comm, Nat.mul_add_div hr]
  have hult : u / r < i + 1 := (Nat.div_lt_iff_lt_mul hr).mpr hu
  rw [specialF_div_natCast r (triNum i * r + u), hdiv,
    specialF_eq_natCast_iff.mpr ⟨by exact_mod_cast Nat.le_add_right _ _,
      by exact_mod_cast (by rw [triNum_succ]; omega :
        triNum i + u / r < triNum (i + 1))⟩,
    Int.toNat_natCast]

private lemma triNum_mul_add_lt {r i : ℕ} (a : Fin ((i + 1) * r)) :
    triNum i * r + (a : ℕ) < triNum (i + 1) * r := by
  have h : triNum (i + 1) * r = triNum i * r + (i + 1) * r := by rw [triNum_succ, Nat.add_mul]
  have ha := a.isLt
  omega

/-- Exact block-shift formula for `nPlus` on a growing-block index `triNum i * r + u`:
`nPlus r k (triNum i * r + u) = triNum (i + 1) * r + (u + k * r)`. -/
theorem nPlus_triNum_mul_add (r : ℕ) [NeZero r] (k : Fin 2) {i u : ℕ} (hu : u < (i + 1) * r) :
    nPlus r k (triNum i * r + u) = triNum (i + 1) * r + (u + (k : ℕ) * r) := by
  rw [nPlus_def, specialF_toNat_triNum_mul_add hu, triNum_succ, Nat.add_mul]
  ring

/-- Uniform upper bound `nPlus r k m < triNum (i + 2) * r` for every `m < triNum (i + 1) * r`. -/
theorem nPlus_lt_triNum_add_two_mul (r : ℕ) [NeZero r] (k : Fin 2) {i m : ℕ}
    (hm : m < triNum (i + 1) * r) :
    nPlus r k m < triNum (i + 2) * r := by
  have hr : 0 < r := NeZero.pos r
  set s := (specialF (m / r : ℕ)).toNat
  have ⟨hlo, _⟩ := triNum_mul_le_and_lt_of_pos hr m
  have hlo' : triNum s * r ≤ m := hlo
  have hs_lt : s < i + 1 := by
    by_contra hge
    have hle : triNum (i + 1) * r ≤ triNum s * r :=
      Nat.mul_le_mul_right r (monotone_triNum (by omega))
    omega
  have hF : (specialF ((m : ℝ) / r)).toNat = s := by rw [specialF_div_natCast r m]
  have htri : triNum (i + 2) * r = triNum (i + 1) * r + (i + 2) * r := by
    rw [triNum_succ (i + 1), Nat.add_mul]
  rw [nPlus_def, hF, htri]
  have hk : (k : ℕ) ≤ 1 := Nat.le_of_lt_succ k.isLt
  have hmul : r * s + ((k : ℕ) + 1) * r ≤ (i + 2) * r := by
    calc r * s + ((k : ℕ) + 1) * r = (s + (k : ℕ) + 1) * r := by ring
      _ ≤ (i + 2) * r := Nat.mul_le_mul_right r (by omega)
  change m + r * s + ((k : ℕ) + 1) * r < triNum (i + 1) * r + (i + 2) * r
  linarith

private lemma specialF_mul_succ_lt {q p i r : ℕ} (hq : 0 < q) (hr : r < triNum (i + 1) * p) :
    let s := (specialF ((r : ℝ) / q)).toNat
    s * (s + 1) * q < (i + 1) * (i + 2) * p := by
  have : NeZero q := ⟨hq.ne'⟩
  dsimp only
  rw [specialF_div_natCast q r]
  have ⟨hlo, _⟩ := triNum_mul_le_and_lt_of_pos hq r
  have h1 := two_mul_triNum (specialF (r / q : ℕ)).toNat
  have h2 := two_mul_triNum (i + 1)
  nlinarith

private lemma nPlus_zero_lt_triNum_add_two_mul {q p i r : ℕ} (hq : 0 < q) (hpq : q ≤ p)
    (hr : r < triNum (i + 1) * p) :
    nPlus q 0 r < triNum (i + 2) * p := by
  set s := (specialF ((r : ℝ) / q)).toNat
  have hquad : s * (s + 1) * q < (i + 1) * (i + 2) * p := specialF_mul_succ_lt hq hr
  have hbound : q * (s + 1) ≤ (i + 2) * p := by
    by_contra hgt
    push Not at hgt
    have hs_ge : i + 2 ≤ s := by
      have : (i + 2) * q < (s + 1) * q := by nlinarith
      have : i + 2 < s + 1 := Nat.lt_of_mul_lt_mul_right this
      omega
    have hmul : (i + 2) * ((i + 2) * p) < s * (q * (s + 1)) := by
      calc (i + 2) * ((i + 2) * p) < (i + 2) * (q * (s + 1)) :=
            Nat.mul_lt_mul_of_pos_left hgt (by omega)
        _ ≤ s * (q * (s + 1)) := Nat.mul_le_mul_right _ hs_ge
    nlinarith
  have htri : triNum (i + 2) * p = triNum (i + 1) * p + (i + 2) * p := by
    rw [triNum_succ (i + 1), Nat.add_mul]
  rw [nPlus_def, htri]
  simp only [Fin.val_zero]
  change r + q * s + (0 + 1) * q < triNum (i + 1) * p + (i + 2) * p
  linarith

private lemma nPlus_one_le_of_ge_succ_succ {q p i r : ℕ} (hq : 0 < q)
    (hr : r < triNum (i + 1) * p) (hs : i + 2 ≤ (specialF ((r : ℝ) / q)).toNat) :
    q * ((specialF ((r : ℝ) / q)).toNat + 2) ≤ (i + 2) * p := by
  set s := (specialF ((r : ℝ) / q)).toNat
  have hquad : s * (s + 1) * q < (i + 1) * (i + 2) * p := specialF_mul_succ_lt hq hr
  by_contra hgt
  push Not at hgt
  have hprod : (i + 1) * (s + 2) ≤ s * (s + 1) := by nlinarith
  have hlt1 : (i + 1) * ((i + 2) * p) < (i + 1) * (q * (s + 2)) :=
    Nat.mul_lt_mul_of_pos_left hgt (Nat.succ_pos i)
  have hle2 : (i + 1) * (s + 2) * q ≤ s * (s + 1) * q := Nat.mul_le_mul_right q hprod
  nlinarith

private lemma nPlus_one_lt_triNum_add_two_mul {q p i r : ℕ} (hq : 0 < q) (hpq : q ≤ p)
    (h32 : p = q ∨ 3 * q ≤ 2 * p) (hr : r < triNum (i + 1) * p) :
    nPlus q 1 r < triNum (i + 2) * p := by
  have : NeZero q := ⟨hq.ne'⟩
  set s := (specialF ((r : ℝ) / q)).toNat
  have hbound : q * (s + 2) ≤ (i + 2) * p := by
    by_cases hs_ge : i + 2 ≤ s
    · exact nPlus_one_le_of_ge_succ_succ hq hr hs_ge
    · by_cases hs_le : s ≤ i
      · calc q * (s + 2) ≤ p * (i + 2) := Nat.mul_le_mul hpq (by omega)
          _ = (i + 2) * p := Nat.mul_comm p (i + 2)
      · have hs_eq : s = i + 1 := by omega
        rcases h32 with h_eq | h32'
        · exfalso
          have ⟨hlo, _⟩ := triNum_mul_le_and_lt_of_pos hq r
          have hs' : (specialF (r / q : ℕ)).toNat = i + 1 := by
            rw [← specialF_div_natCast q r]; exact hs_eq
          rw [hs', ← h_eq] at hlo
          omega
        · rw [hs_eq]
          have h2 : 2 * (q * (i + 1 + 2)) ≤ 2 * ((i + 2) * p) := by nlinarith
          omega
  have htri : triNum (i + 2) * p = triNum (i + 1) * p + (i + 2) * p := by
    rw [triNum_succ (i + 1), Nat.add_mul]
  rw [nPlus_def, htri]
  simp only [Fin.val_one]
  change r + q * s + (1 + 1) * q < triNum (i + 1) * p + (i + 2) * p
  linarith

private lemma nPlus_one_lt_triNum_add_three_mul {q p i r : ℕ} (hq : 0 < q) (hpq : q ≤ p)
    (hr : r < triNum (i + 1) * p) :
    nPlus q 1 r < triNum (i + 3) * p := by
  set s := (specialF ((r : ℝ) / q)).toNat
  have hbound : q * (s + 2) ≤ (2 * i + 5) * p := by
    by_cases hs_ge : i + 2 ≤ s
    · exact le_trans (nPlus_one_le_of_ge_succ_succ hq hr hs_ge)
        (Nat.mul_le_mul_right p (by omega))
    · calc q * (s + 2) ≤ p * (2 * i + 5) := Nat.mul_le_mul hpq (by omega)
        _ = (2 * i + 5) * p := Nat.mul_comm p (2 * i + 5)
  have htri : triNum (i + 3) * p = triNum (i + 1) * p + (2 * i + 5) * p := by
    rw [triNum_succ (i + 2), triNum_succ (i + 1)]; ring
  rw [nPlus_def, htri]
  simp only [Fin.val_one]
  change r + q * s + (1 + 1) * q < triNum (i + 1) * p + (2 * i + 5) * p
  linarith

/-- Equivalence between the real ratio condition $p / q \in \{1\} \cup [3/2, \infty)$ and the
natural-number condition $p = q \lor 3q \le 2p$ for positive $q$. -/
theorem ratio_three_halves_iff {q p : ℕ} (hq : 0 < q) :
    ((p : ℝ) / q = 1 ∨ (3 : ℝ) / 2 ≤ (p : ℝ) / q) ↔ (p = q ∨ 3 * q ≤ 2 * p) := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqne : (q : ℝ) ≠ 0 := hqr.ne'
  constructor
  · rintro (heq | hle)
    · left
      have h1 : (p : ℝ) = (q : ℝ) := by
        have := (div_eq_iff hqne).mp heq
        linarith
      exact_mod_cast h1
    · right
      have h1 : (3 : ℝ) * q ≤ 2 * p := by
        have := (le_div_iff₀ hqr).mp hle
        linarith
      exact_mod_cast h1
  · rintro (rfl | hle)
    · left; exact div_self hqne
    · right
      refine (le_div_iff₀ hqr).mpr ?_
      have h1 : (3 : ℝ) * q ≤ 2 * p := by exact_mod_cast hle
      linarith

private lemma nPlus_lt_triNum_add_ceil_mul {q p j c : ℕ} (hq : 0 < q) (hpq : q ≤ p) (k : Fin 2)
    (hc : c < triNum (j + 1) * q) :
    nPlus p k c < triNum (j + ⌈(p : ℝ) / q⌉₊ + 1) * q := by
  have hp : 0 < p := lt_of_lt_of_le hq hpq
  have : NeZero p := ⟨hp.ne'⟩
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set α := ⌈(p : ℝ) / q⌉₊
  have hα_real : (p : ℝ) / q ≤ (α : ℝ) := Nat.le_ceil ((p : ℝ) / q)
  have hp_le_αq : p ≤ α * q := by
    have h1 : (p : ℝ) ≤ (α : ℝ) * q := (div_le_iff₀ hqr).mp hα_real
    exact_mod_cast h1
  have hα_pos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    rw [hα0, zero_mul] at hp_le_αq
    omega
  set s := (specialF ((c : ℝ) / p)).toNat
  have hs_le : s ≤ j := by
    have ⟨hlo, _⟩ := triNum_mul_le_and_lt_of_pos hp c
    have hs_eq : (specialF (c / p : ℕ)).toNat = s := by rw [← specialF_div_natCast p c]
    rw [hs_eq] at hlo
    have hc_p : c < triNum (j + 1) * p :=
      lt_of_lt_of_le hc (Nat.mul_le_mul_left (triNum (j + 1)) hpq)
    by_contra hgt
    have hle : triNum (j + 1) * p ≤ triNum s * p :=
      Nat.mul_le_mul_right p (monotone_triNum (by omega))
    omega
  have hk : (k : ℕ) ≤ 1 := Nat.le_of_lt_succ k.isLt
  have hstep : triNum (j + 1) * q + (j + 2) * p ≤ triNum (j + α + 1) * q := by
    have h1 := two_mul_triNum (j + 1)
    have h2 := two_mul_triNum (j + α + 1)
    have h2_ineq : 2 * (triNum (j + 1) * q + (j + 2) * p) ≤ 2 * (triNum (j + α + 1) * q) := by
      have hdiff : (j + α + 1) * (j + α + 2) - (j + 1) * (j + 2) = α * (2 * j + α + 3) := by
        zify [show (j + 1) * (j + 2) ≤ (j + α + 1) * (j + α + 2) by nlinarith]
        ring
      have hmul : 2 * (j + 2) * p ≤ α * (2 * j + α + 3) * q := by
        calc 2 * (j + 2) * p = (2 * j + 4) * p := by ring
          _ ≤ (2 * j + α + 3) * (α * q) := Nat.mul_le_mul (by omega) hp_le_αq
          _ = α * (2 * j + α + 3) * q := by ring
      nlinarith
    omega
  have hp_sum : p * s + ((k : ℕ) + 1) * p ≤ (j + 2) * p := by
    calc p * s + ((k : ℕ) + 1) * p = (s + (k : ℕ) + 1) * p := by ring
      _ ≤ (j + 2) * p := Nat.mul_le_mul_right p (by omega)
  rw [nPlus_def]
  change c + p * s + ((k : ℕ) + 1) * p < triNum (j + α + 1) * q
  linarith

/-! ### 2. Growing Blocks $a_{[i, j]; k}$ and $b_{[i, j]; k}$ and Band Vanishing -/

/-- Growing block $a_{[i, j]; k} \in \mathbb{R}^{(i+1)p \times (j+1)p}$ extracted from the
recurrence matrix $T_k = S \Lambda_{[q]; k} S^{-1}$. -/
noncomputable def aBlock (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (i j : ℕ) :
    Matrix (Fin ((i + 1) * p)) (Fin ((j + 1) * p)) ℝ :=
  growingBlock p p (recurrenceMatrix q S k) i j

/-- Definitional unfolding of `aBlock`. -/
theorem aBlock_def (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (i j : ℕ) :
    aBlock q p S k i j = growingBlock p p (recurrenceMatrix q S k) i j := by rfl

/-- Entrywise formula for `aBlock`. -/
@[simp, grind =] theorem aBlock_apply (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (i j : ℕ)
    (u : Fin ((i + 1) * p)) (v : Fin ((j + 1) * p)) :
    aBlock q p S k i j u v = recurrenceMatrix q S k (triNum i * p + u) (triNum j * p + v) := by
  rw [aBlock_def, growingBlock_apply]

/-- Growing block $b_{[i, j]; k} \in \mathbb{R}^{(i+1)q \times (j+1)q}$ extracted from the
recurrence matrix $T_k = S \Lambda_{[q]; k} S^{-1}$. -/
noncomputable def bBlock (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (i j : ℕ) :
    Matrix (Fin ((i + 1) * q)) (Fin ((j + 1) * q)) ℝ :=
  growingBlock q q (recurrenceMatrix q S k) i j

/-- Definitional unfolding of `bBlock`. -/
theorem bBlock_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (i j : ℕ) :
    bBlock q S k i j = growingBlock q q (recurrenceMatrix q S k) i j := by rfl

/-- Entrywise formula for `bBlock`. -/
@[simp, grind =] theorem bBlock_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (i j : ℕ)
    (u : Fin ((i + 1) * q)) (v : Fin ((j + 1) * q)) :
    bBlock q S k i j u v = recurrenceMatrix q S k (triNum i * q + u) (triNum j * q + v) := by
  rw [bBlock_def, growingBlock_apply]

/-- Lower-band vanishing of `aBlock`: $a_{[i, j]; k} = 0$ whenever $i > j + 1$. -/
theorem aBlock_eq_zero_of_succ_lt {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {i j : ℕ}
    (hij : j + 1 < i) : aBlock q p S k i j = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  ext u v
  rw [aBlock_apply, Matrix.zero_apply]
  refine recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k ?_
  have hc_lt : triNum j * p + (v : ℕ) < triNum (j + 1) * p := triNum_mul_add_lt v
  have hn_lt : nPlus p k (triNum j * p + v) < triNum (j + 2) * p :=
    nPlus_lt_triNum_add_two_mul p k hc_lt
  have htri_le : triNum (j + 2) * p ≤ triNum i * p :=
    Nat.mul_le_mul_right p (monotone_triNum (by omega))
  omega

/-- Upper-band vanishing of `aBlock` for $k = 0$ ($x_1$): under $q \le p$, $a_{[i, j]; 0} = 0$
whenever $j > i + 1$. -/
theorem aBlock_zero_eq_zero_of_succ_lt {q p : ℕ} [NeZero q] (hpq : q ≤ p) {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) {i j : ℕ} (hij : i + 1 < j) :
    aBlock q p S 0 i j = 0 := by
  ext u v
  rw [aBlock_apply, Matrix.zero_apply]
  refine recurrenceMatrix_eq_zero_of_nPlus_lt q hS 0 ?_
  have hr_lt : triNum i * p + (u : ℕ) < triNum (i + 1) * p := triNum_mul_add_lt u
  have hn_lt : nPlus q 0 (triNum i * p + u) < triNum (i + 2) * p :=
    nPlus_zero_lt_triNum_add_two_mul (NeZero.pos q) hpq hr_lt
  have htri_le : triNum (i + 2) * p ≤ triNum j * p :=
    Nat.mul_le_mul_right p (monotone_triNum (by omega))
  omega

/-- Upper-band vanishing of `aBlock` for $k = 1$ ($x_2$) in the three-term regime: under $q \le p$
and $p = q \lor 3q \le 2p$, $a_{[i, j]; 1} = 0$ whenever $j > i + 1$. -/
theorem aBlock_one_eq_zero_of_succ_lt {q p : ℕ} [NeZero q] (hpq : q ≤ p)
    (h32 : p = q ∨ 3 * q ≤ 2 * p) {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular) {i j : ℕ}
    (hij : i + 1 < j) : aBlock q p S 1 i j = 0 := by
  ext u v
  rw [aBlock_apply, Matrix.zero_apply]
  refine recurrenceMatrix_eq_zero_of_nPlus_lt q hS 1 ?_
  have hr_lt : triNum i * p + (u : ℕ) < triNum (i + 1) * p := triNum_mul_add_lt u
  have hn_lt : nPlus q 1 (triNum i * p + u) < triNum (i + 2) * p :=
    nPlus_one_lt_triNum_add_two_mul (NeZero.pos q) hpq h32 hr_lt
  have htri_le : triNum (i + 2) * p ≤ triNum j * p :=
    Nat.mul_le_mul_right p (monotone_triNum (by omega))
  omega

/-- Upper-band vanishing of `aBlock` for $k = 1$ ($x_2$) for all $q \le p$: $a_{[i, j]; 1} = 0$
whenever $j > i + 2$. -/
theorem aBlock_one_eq_zero_of_add_two_lt {q p : ℕ} [NeZero q] (hpq : q ≤ p) {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) {i j : ℕ} (hij : i + 2 < j) :
    aBlock q p S 1 i j = 0 := by
  ext u v
  rw [aBlock_apply, Matrix.zero_apply]
  refine recurrenceMatrix_eq_zero_of_nPlus_lt q hS 1 ?_
  have hr_lt : triNum i * p + (u : ℕ) < triNum (i + 1) * p := triNum_mul_add_lt u
  have hn_lt : nPlus q 1 (triNum i * p + u) < triNum (i + 3) * p :=
    nPlus_one_lt_triNum_add_three_mul (NeZero.pos q) hpq hr_lt
  have htri_le : triNum (i + 3) * p ≤ triNum j * p :=
    Nat.mul_le_mul_right p (monotone_triNum (by omega))
  omega

/-- Sharpness of the $p / q \ge 3 / 2$ threshold for $k = 1$: at $q = 4, p = 5$
($1 < 5 / 4 < 3 / 2$), the block $a_{[0, 2]; 1}$ has entry $1$ at $(4, 1)$ and hence is nonzero
for every unit lower triangular $S$. -/
theorem aBlock_four_five_one_zero_two_ne_zero {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) :
    aBlock 4 5 S 1 0 2 ⟨4, by omega⟩ ⟨1, by omega⟩ = 1 ∧ aBlock 4 5 S 1 0 2 ≠ 0 := by
  have hF1 : specialF (1 : ℝ) = 1 :=
    (specialF_eq_natCast_iff (x := 1) (i := 1)).mpr (by norm_num [triNum_def])
  have hnPlus : nPlus 4 1 4 = 16 := by
    rw [nPlus_def, specialF_div_natCast 4 4]
    norm_num [hF1]
  have hval : aBlock 4 5 S 1 0 2 ⟨4, by omega⟩ ⟨1, by omega⟩ = 1 := by
    rw [aBlock_apply]
    have htri2 : triNum 2 = 3 := by rfl
    change recurrenceMatrix 4 S 1 (triNum 0 * 5 + 4) (triNum 2 * 5 + 1) = 1
    rw [triNum_zero, htri2]
    simpa only [hnPlus] using recurrenceMatrix_nPlus_eq_one 4 hS 1 4
  refine ⟨hval, fun h0 ↦ ?_⟩
  have := congr_fun₂ h0 ⟨4, by omega⟩ ⟨1, by omega⟩
  rw [hval, Matrix.zero_apply] at this
  exact one_ne_zero this

/-- Upper-band vanishing of `bBlock`: $b_{[i, j]; k} = 0$ whenever $j > i + 1$. -/
theorem bBlock_eq_zero_of_succ_lt {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) {i j : ℕ} (hij : i + 1 < j) :
    bBlock q S k i j = 0 := by
  ext u v
  rw [bBlock_apply, Matrix.zero_apply]
  refine recurrenceMatrix_eq_zero_of_nPlus_lt q hS k ?_
  have hr_lt : triNum i * q + (u : ℕ) < triNum (i + 1) * q := triNum_mul_add_lt u
  have hn_lt : nPlus q k (triNum i * q + u) < triNum (i + 2) * q :=
    nPlus_lt_triNum_add_two_mul q k hr_lt
  have htri_le : triNum (i + 2) * q ≤ triNum j * q :=
    Nat.mul_le_mul_right q (monotone_triNum (by omega))
  omega

/-- Lower-band vanishing of `bBlock`: under $q \le p$ and $\alpha = \lceil p / q \rceil$,
$b_{[i, j]; k} = 0$ whenever $i > j + \alpha$. -/
theorem bBlock_eq_zero_of_add_ceil_lt {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {i j : ℕ}
    (hij : j + ⌈(p : ℝ) / q⌉₊ < i) : bBlock q S k i j = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  ext u v
  rw [bBlock_apply, Matrix.zero_apply]
  refine recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k ?_
  have hc_lt : triNum j * q + (v : ℕ) < triNum (j + 1) * q := triNum_mul_add_lt v
  have hn_lt : nPlus p k (triNum j * q + v) < triNum (j + ⌈(p : ℝ) / q⌉₊ + 1) * q :=
    nPlus_lt_triNum_add_ceil_mul (NeZero.pos q) hpq k hc_lt
  have htri_le : triNum (j + ⌈(p : ℝ) / q⌉₊ + 1) * q ≤ triNum i * q :=
    Nat.mul_le_mul_right q (monotone_triNum (by omega))
  omega

/-! ### 3. Extremal Corner Structure of $a_{[n+1, n]; k}$ and $b_{[n, n+1]; k}$ -/

/-- Strict subdiagonal vanishing of $a_{[n+1, n]; k}$: entry $(u, v)$ vanishes whenever
$v + k p < u$. -/
theorem aBlock_succ_eq_zero_of_lt {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ)
    {u : Fin ((n + 2) * p)} {v : Fin ((n + 1) * p)} (huv : (v : ℕ) + (k : ℕ) * p < (u : ℕ)) :
    aBlock q p S k (n + 1) n u v = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [aBlock_apply]
  refine recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k ?_
  rw [nPlus_triNum_mul_add p k v.isLt]
  omega

/-- Extremal diagonal entries of $a_{[n+1, n]; k}$: when $u = v + k p$, entry $(u, v)$ equals
$H_{\mathrm{triNum}(n+1) p + u} / H_{\mathrm{triNum}(n) p + v} \neq 0$. -/
theorem aBlock_succ_diag_eq_div {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ)
    {u : Fin ((n + 2) * p)} {v : Fin ((n + 1) * p)} (huv : (u : ℕ) = (v : ℕ) + (k : ℕ) * p) :
    aBlock q p S k (n + 1) n u v =
        h (triNum (n + 1) * p + u) / h (triNum n * p + v) ∧
      aBlock q p S k (n + 1) n u v ≠ 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hrow : triNum (n + 1) * p + (u : ℕ) = nPlus p k (triNum n * p + (v : ℕ)) := by
    rw [nPlus_triNum_mul_add p k v.isLt, huv]
  rw [aBlock_apply, hrow]
  exact recurrenceMatrix_col_nPlus_eq_div hΔ hGB k (triNum n * p + (v : ℕ))

/-- Corner triangular structure of $a_{[n+1, n]; 0}$ ($x_1$): upper $(n + 1)p \times (n + 1)p$
upper-triangular subblock with strictly nonzero diagonal entries, over a $p \times (n + 1)p$ zero
bottom block. -/
theorem aBlock_succ_zero_structure {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (∀ (u : Fin ((n + 2) * p)) (v : Fin ((n + 1) * p)),
        (v : ℕ) < (u : ℕ) → aBlock q p S 0 (n + 1) n u v = 0) ∧
      (∀ (u : Fin ((n + 2) * p)) (v : Fin ((n + 1) * p)),
        (n + 1) * p ≤ (u : ℕ) → aBlock q p S 0 (n + 1) n u v = 0) ∧
      (∀ (v : Fin ((n + 1) * p)),
        let u : Fin ((n + 2) * p) :=
          ⟨v.1, lt_of_lt_of_le v.isLt (Nat.mul_le_mul_right p (by omega))⟩
        aBlock q p S 0 (n + 1) n u v =
            h (triNum (n + 1) * p + v) / h (triNum n * p + v) ∧
          aBlock q p S 0 (n + 1) n u v ≠ 0) := by
  refine ⟨fun u v huv ↦ aBlock_succ_eq_zero_of_lt hΔ hGB 0 n (by simpa using huv),
    fun u v hu ↦ aBlock_succ_eq_zero_of_lt hΔ hGB 0 n (by have := v.isLt; simp; omega),
    fun v ↦ ?_⟩
  exact aBlock_succ_diag_eq_div hΔ hGB 0 n (u := ⟨v.1, lt_of_lt_of_le v.isLt
    (Nat.mul_le_mul_right p (by omega))⟩) (by simp)

/-- Corner triangular structure of $a_{[n+1, n]; 1}$ ($x_2$): below the top $p$ rows, the bottom
$(n + 1)p \times (n + 1)p$ subblock is upper triangular with strictly nonzero diagonal entries. -/
theorem aBlock_succ_one_structure {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (∀ (u : Fin ((n + 2) * p)) (v : Fin ((n + 1) * p)),
        (v : ℕ) + p < (u : ℕ) → aBlock q p S 1 (n + 1) n u v = 0) ∧
      (∀ (v : Fin ((n + 1) * p)),
        let u : Fin ((n + 2) * p) := ⟨v.1 + p, by have := v.isLt; nlinarith⟩
        aBlock q p S 1 (n + 1) n u v =
            h (triNum (n + 1) * p + (v.1 + p)) / h (triNum n * p + v) ∧
          aBlock q p S 1 (n + 1) n u v ≠ 0) := by
  refine ⟨fun u v huv ↦ aBlock_succ_eq_zero_of_lt hΔ hGB 1 n (by simpa using huv), fun v ↦ ?_⟩
  exact aBlock_succ_diag_eq_div hΔ hGB 1 n (u := ⟨v.1 + p, by have := v.isLt; nlinarith⟩)
    (by simp)

/-- Strict superdiagonal vanishing of $b_{[n, n+1]; k}$: entry $(u, v)$ vanishes whenever
$u + k q < v$. -/
theorem bBlock_succ_eq_zero_of_lt {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) (n : ℕ)
    {u : Fin ((n + 1) * q)} {v : Fin ((n + 2) * q)} (huv : (u : ℕ) + (k : ℕ) * q < (v : ℕ)) :
    bBlock q S k n (n + 1) u v = 0 := by
  rw [bBlock_apply]
  refine recurrenceMatrix_eq_zero_of_nPlus_lt q hS k ?_
  rw [nPlus_triNum_mul_add q k u.isLt]
  omega

/-- Extremal diagonal unit entries of $b_{[n, n+1]; k}$: when $v = u + k q$, entry $(u, v)$
equals $1$. -/
theorem bBlock_succ_diag_eq_one {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) (n : ℕ)
    {u : Fin ((n + 1) * q)} {v : Fin ((n + 2) * q)} (huv : (v : ℕ) = (u : ℕ) + (k : ℕ) * q) :
    bBlock q S k n (n + 1) u v = 1 := by
  have hcol : triNum (n + 1) * q + (v : ℕ) = nPlus q k (triNum n * q + (u : ℕ)) := by
    rw [nPlus_triNum_mul_add q k u.isLt, huv]
  rw [bBlock_apply, hcol]
  exact recurrenceMatrix_nPlus_eq_one q hS k (triNum n * q + (u : ℕ))

/-- Corner triangular structure of $b_{[n, n+1]; 0}$ ($x_1$): left $(n + 1)q \times (n + 1)q$ unit
lower-triangular subblock followed by a $(n + 1)q \times q$ zero right block. -/
theorem bBlock_succ_zero_structure {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (n : ℕ) :
    (∀ (u : Fin ((n + 1) * q)) (v : Fin ((n + 2) * q)),
        (u : ℕ) < (v : ℕ) → bBlock q S 0 n (n + 1) u v = 0) ∧
      (∀ (u : Fin ((n + 1) * q)) (v : Fin ((n + 2) * q)),
        (n + 1) * q ≤ (v : ℕ) → bBlock q S 0 n (n + 1) u v = 0) ∧
      (∀ (u : Fin ((n + 1) * q)),
        bBlock q S 0 n (n + 1) u
          ⟨u.1, lt_of_lt_of_le u.isLt (Nat.mul_le_mul_right q (by omega))⟩ = 1) := by
  refine ⟨fun u v huv ↦ bBlock_succ_eq_zero_of_lt hS 0 n (by simpa using huv),
    fun u v hv ↦ bBlock_succ_eq_zero_of_lt hS 0 n (by have := u.isLt; simp; omega),
    fun u ↦ bBlock_succ_diag_eq_one hS 0 n (by simp)⟩

/-- Corner triangular structure of $b_{[n, n+1]; 1}$ ($x_2$): to the right of the first $q$
columns, the $(n + 1)q \times (n + 1)q$ subblock is unit lower triangular. -/
theorem bBlock_succ_one_structure {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (n : ℕ) :
    (∀ (u : Fin ((n + 1) * q)) (v : Fin ((n + 2) * q)),
        (u : ℕ) + q < (v : ℕ) → bBlock q S 1 n (n + 1) u v = 0) ∧
      (∀ (u : Fin ((n + 1) * q)),
        bBlock q S 1 n (n + 1) u ⟨u.1 + q, by have := u.isLt; nlinarith⟩ = 1) :=
  ⟨fun u v huv ↦ bBlock_succ_eq_zero_of_lt hS 1 n (by simpa using huv),
    fun u ↦ bBlock_succ_diag_eq_one hS 1 n (by simp)⟩

/-! ### 4. Growing-Block Recurrence Relations for $A_{[n]}^{\mathrm{I}}$ and $A_{[n]}$ -/

/-- Master growing-block expansion of $x_k A_{[n]}^{\mathrm{I}}(\boldsymbol{x})$ over blocks
$i \in \{0, \dots, n + 1\}$. -/
theorem X_smul_polyANormGrowing_eq_sum_range {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      ∑ i ∈ Finset.range (n + 2),
        polyANormGrowing p Sbar h i * (aBlock q p S k i n).map MvPolynomial.C := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  refine Matrix.ext fun a b ↦ ?_
  have hmat := congr_fun₂ (polyANorm_supportMul_recurrenceMatrix hΔ hGB k) a (triNum n * p + b)
  have hb_lt : triNum n * p + (b : ℕ) < triNum (n + 1) * p := triNum_mul_add_lt b
  have hsub : {l : ℕ | ((recurrenceMatrix q S k).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) l (triNum n * p + b) ≠ 0} ⊆
      (Finset.range (triNum (n + 2) * p) : Set ℕ) := fun l hl ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hn_lt : nPlus p k (triNum n * p + b) < l :=
      lt_of_lt_of_le (nPlus_lt_triNum_add_two_mul p k hb_lt) (by omega)
    exact hl (by rw [Matrix.map_apply, recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k hn_lt,
      map_zero])
  rw [Matrix.smul_apply, Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub] at hmat
  rw [Matrix.smul_apply, polyANormGrowing_apply, ← hmat, sum_range_triNum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.mul_apply, polyANormGrowing_apply, Matrix.map_apply, aBlock_apply]

private lemma sum_range_three_term {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ)
    (hvan : ∀ i, i + 1 < n → f i = 0) :
    ∑ i ∈ Finset.range (n + 2), f i =
      f (n + 1) + f n + (if 1 ≤ n then f (n - 1) else 0) := by
  cases n with
  | zero =>
      simp [Finset.sum_range_succ, add_comm]
  | succ m =>
      have h0 : ∑ i ∈ Finset.range m, f i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hvan i (by rw [Finset.mem_range] at hi; omega)
      rw [show m + 1 + 2 = m + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, h0, zero_add]
      simp [add_assoc, add_comm, add_left_comm]

private lemma sum_range_four_term {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ)
    (hvan : ∀ i, i + 2 < n → f i = 0) :
    ∑ i ∈ Finset.range (n + 2), f i =
      f (n + 1) + f n + (if 1 ≤ n then f (n - 1) else 0) + (if 2 ≤ n then f (n - 2) else 0) := by
  cases n with
  | zero =>
      simp [Finset.sum_range_succ, add_comm]
  | succ m =>
      cases m with
      | zero =>
          simp [Finset.sum_range_succ, add_assoc, add_comm]
      | succ r =>
          have h0 : ∑ i ∈ Finset.range r, f i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ hvan i (by rw [Finset.mem_range] at hi; omega)
          rw [show r + 1 + 1 + 2 = r + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, h0, zero_add]
          simp [add_assoc, add_comm, add_left_comm]

private lemma sum_range_eq_sum_Icc_of_vanish {R : Type*} [AddCommMonoid R] (f : ℕ → R) (lo hi : ℕ)
    (hvan : ∀ i, i < lo → f i = 0) :
    ∑ i ∈ Finset.range (hi + 1), f i = ∑ i ∈ Finset.Icc lo hi, f i := by
  symm
  refine Finset.sum_subset (fun i hi' ↦ ?_) (fun i hi' hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hi'
    rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hi'
    rw [Finset.mem_Icc] at hnot
    exact hvan i (by omega)

/-- Growing-block three-term recurrence for $A_{[n]}^{\mathrm{I}}$ under multiplication by $x_1$
($k = 0$) when $q \le p$ (right-multiplied form $A_{[i]}^{\mathrm{I}} a_{[i, n]; 0}$, with the
$i = n - 1$ term vanishing for $n = 0$). -/
theorem X_zero_smul_polyANormGrowing {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      polyANormGrowing p Sbar h (n + 1) * (aBlock q p S 0 (n + 1) n).map MvPolynomial.C +
        polyANormGrowing p Sbar h n * (aBlock q p S 0 n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyANormGrowing p Sbar h (n - 1) * (aBlock q p S 0 (n - 1) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [X_smul_polyANormGrowing_eq_sum_range hΔ hGB 0 n]
  exact sum_range_three_term _ n fun i hi ↦ by
    rw [aBlock_zero_eq_zero_of_succ_lt hpq hGB.isUnitLowerTriangular_left hi,
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Compact `Finset.Icc` form of the growing-block three-term recurrence for
$A_{[n]}^{\mathrm{I}}$ under $x_1$ ($k = 0$). -/
theorem X_zero_smul_polyANormGrowing_Icc {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      ∑ i ∈ Finset.Icc (n - 1) (n + 1),
        polyANormGrowing p Sbar h i * (aBlock q p S 0 i n).map MvPolynomial.C := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [X_smul_polyANormGrowing_eq_sum_range hΔ hGB 0 n]
  exact sum_range_eq_sum_Icc_of_vanish _ (n - 1) (n + 1) fun i hi ↦ by
    rw [aBlock_zero_eq_zero_of_succ_lt hpq hGB.isUnitLowerTriangular_left (by omega),
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Growing-block three-term recurrence for $A_{[n]}^{\mathrm{I}}$ under multiplication by $x_2$
($k = 1$) when $q \le p$ and $p = q \lor 3q \le 2p$. -/
theorem X_one_smul_polyANormGrowing_three_term {q p : ℕ} (hpq : q ≤ p)
    (h32 : p = q ∨ 3 * q ≤ 2 * p) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      polyANormGrowing p Sbar h (n + 1) * (aBlock q p S 1 (n + 1) n).map MvPolynomial.C +
        polyANormGrowing p Sbar h n * (aBlock q p S 1 n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyANormGrowing p Sbar h (n - 1) * (aBlock q p S 1 (n - 1) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [X_smul_polyANormGrowing_eq_sum_range hΔ hGB 1 n]
  exact sum_range_three_term _ n fun i hi ↦ by
    rw [aBlock_one_eq_zero_of_succ_lt hpq h32 hGB.isUnitLowerTriangular_left hi,
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Growing-block three-term recurrence for $A_{[n]}^{\mathrm{I}}$ under multiplication by $x_2$
($k = 1$) phrased with the real ratio hypothesis $p / q \in \{1\} \cup [3/2, \infty)$. -/
theorem X_one_smul_polyANormGrowing_three_term_of_ratio {q p : ℕ} (hpq : q ≤ p)
    (hratio : (p : ℝ) / q = 1 ∨ (3 : ℝ) / 2 ≤ (p : ℝ) / q) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      polyANormGrowing p Sbar h (n + 1) * (aBlock q p S 1 (n + 1) n).map MvPolynomial.C +
        polyANormGrowing p Sbar h n * (aBlock q p S 1 n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyANormGrowing p Sbar h (n - 1) * (aBlock q p S 1 (n - 1) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  exact X_one_smul_polyANormGrowing_three_term hpq
    ((ratio_three_halves_iff (NeZero.pos q)).mp hratio) hΔ hGB n

/-- Growing-block four-term recurrence for $A_{[n]}^{\mathrm{I}}$ under multiplication by $x_2$
($k = 1$) for all $q \le p$ (in particular when $1 < p / q < 3 / 2$). -/
theorem X_one_smul_polyANormGrowing_four_term {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      polyANormGrowing p Sbar h (n + 1) * (aBlock q p S 1 (n + 1) n).map MvPolynomial.C +
        polyANormGrowing p Sbar h n * (aBlock q p S 1 n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyANormGrowing p Sbar h (n - 1) * (aBlock q p S 1 (n - 1) n).map MvPolynomial.C
        else 0) +
        (if 2 ≤ n then
          polyANormGrowing p Sbar h (n - 2) * (aBlock q p S 1 (n - 2) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [X_smul_polyANormGrowing_eq_sum_range hΔ hGB 1 n]
  exact sum_range_four_term _ n fun i hi ↦ by
    rw [aBlock_one_eq_zero_of_add_two_lt hpq hGB.isUnitLowerTriangular_left hi,
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Compact `Finset.Icc` form of the growing-block four-term recurrence for
$A_{[n]}^{\mathrm{I}}$ under $x_2$ ($k = 1$). -/
theorem X_one_smul_polyANormGrowing_four_term_Icc {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) • polyANormGrowing p Sbar h n =
      ∑ i ∈ Finset.Icc (n - 2) (n + 1),
        polyANormGrowing p Sbar h i * (aBlock q p S 1 i n).map MvPolynomial.C := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [X_smul_polyANormGrowing_eq_sum_range hΔ hGB 1 n]
  exact sum_range_eq_sum_Icc_of_vanish _ (n - 2) (n + 1) fun i hi ↦ by
    rw [aBlock_one_eq_zero_of_add_two_lt hpq hGB.isUnitLowerTriangular_left (by omega),
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Shape discrepancy witness for left multiplication $a_{[n+1, n]; k} A_{[n+1]}$:
with $a_{[n+1, n]; k} \in \mathbb{R}^{(n+2)p \times (n+1)p}$ and
$A_{[n+1]} \in \mathbb{R}^{p \times (n+2)p}[x_1, x_2]$ for $p \ge 1$, the inner dimensions
$(n + 1)p$ and $p$ disagree for every $n \ge 1$, while at $n = 0$ the product has shape
$2p \times 2p$ rather than the $p \times p$ shape of $x_k A_{[0]}$. -/
theorem prop_4_9_left_mul_shape_discrepancy {p : ℕ} (hp : 0 < p) :
    (∀ n : ℕ, 1 ≤ n → (n + 1) * p ≠ p) ∧
      ((0 + 2) * p ≠ p ∧ (0 + 2) * p ≠ (0 + 1) * p) :=
  ⟨fun n hn ↦ by nlinarith, ⟨by omega, by omega⟩⟩

private noncomputable def conjRecurrenceMatrix (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (k : Fin 2) : Matrix ℕ ℕ ℝ :=
  ((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul (recurrenceMatrix q S k)).supportMul
    (Matrix.diagonal h)

private lemma conjRecurrenceMatrix_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (k : Fin 2)
    (r c : ℕ) :
    conjRecurrenceMatrix q S h k r c = (h r)⁻¹ * recurrenceMatrix q S k r c * h c := by
  dsimp only [conjRecurrenceMatrix]
  rw [Matrix.supportMul_diagonal_apply, Matrix.diagonal_supportMul_apply]

private lemma X_smul_polyAGrowing_eq_sum_range {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyAGrowing p Sbar n =
      ∑ i ∈ Finset.range (n + 2),
        polyAGrowing p Sbar i *
          (growingBlock p p (conjRecurrenceMatrix q S h k) i n).map MvPolynomial.C := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  refine Matrix.ext fun a b ↦ ?_
  have hmat := congr_fun₂
    (polyA_supportMul_diag_inv_supportMul_recurrenceMatrix_supportMul_diag hΔ hGB k) a
      (triNum n * p + b)
  have hb_lt : triNum n * p + (b : ℕ) < triNum (n + 1) * p := triNum_mul_add_lt b
  have hsub : {l : ℕ | ((conjRecurrenceMatrix q S h k).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) l (triNum n * p + b) ≠ 0} ⊆
      (Finset.range (triNum (n + 2) * p) : Set ℕ) := fun l hl ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hn_lt : nPlus p k (triNum n * p + b) < l :=
      lt_of_lt_of_le (nPlus_lt_triNum_add_two_mul p k hb_lt) (by omega)
    exact hl (by
      rw [Matrix.map_apply, conjRecurrenceMatrix_apply,
        recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k hn_lt, mul_zero, zero_mul, map_zero])
  change (polyA p Sbar).supportMul ((conjRecurrenceMatrix q S h k).map MvPolynomial.C) a
      (triNum n * p + b) =
    ((MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyA p Sbar) a (triNum n * p + b) at hmat
  rw [Matrix.smul_apply, Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub] at hmat
  rw [Matrix.smul_apply, polyAGrowing_apply, ← hmat, sum_range_triNum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.mul_apply, polyAGrowing_apply, Matrix.map_apply, growingBlock_apply]

private lemma growingBlock_conj_eq_zero_of_aBlock_eq_zero {q p i j : ℕ} {S : Matrix ℕ ℕ ℝ}
    {h : ℕ → ℝ} {k : Fin 2} (h0 : aBlock q p S k i j = 0) :
    growingBlock p p (conjRecurrenceMatrix q S h k) i j = 0 := by
  ext u v
  rw [growingBlock_apply, conjRecurrenceMatrix_apply, Matrix.zero_apply]
  have he := congr_fun₂ h0 u v
  rw [aBlock_apply, Matrix.zero_apply] at he
  rw [he, mul_zero, zero_mul]

/-- Conjugated growing-block three-term recurrence for `polyAGrowing` under $x_1$ ($k = 0$) with
conjugated blocks from $H^{-1} T_0 H$. -/
theorem X_zero_smul_polyAGrowing {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    let T := ((Matrix.diagonal fun m ↦ (h m)⁻¹).supportMul (recurrenceMatrix q S 0)).supportMul
      (Matrix.diagonal h)
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyAGrowing p Sbar n =
      polyAGrowing p Sbar (n + 1) * (growingBlock p p T (n + 1) n).map MvPolynomial.C +
        polyAGrowing p Sbar n * (growingBlock p p T n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyAGrowing p Sbar (n - 1) * (growingBlock p p T (n - 1) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  dsimp only
  change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyAGrowing p Sbar n = _
  rw [X_smul_polyAGrowing_eq_sum_range hΔ hGB 0 n]
  exact sum_range_three_term _ n fun i hi ↦ by
    rw [growingBlock_conj_eq_zero_of_aBlock_eq_zero
      (aBlock_zero_eq_zero_of_succ_lt hpq hGB.isUnitLowerTriangular_left hi),
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Conjugated growing-block three-term recurrence for `polyAGrowing` under $x_2$ ($k = 1$) when
$q \le p$ and $p = q \lor 3q \le 2p$. -/
theorem X_one_smul_polyAGrowing_three_term {q p : ℕ} (hpq : q ≤ p)
    (h32 : p = q ∨ 3 * q ≤ 2 * p) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    let T := ((Matrix.diagonal fun m ↦ (h m)⁻¹).supportMul (recurrenceMatrix q S 1)).supportMul
      (Matrix.diagonal h)
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) • polyAGrowing p Sbar n =
      polyAGrowing p Sbar (n + 1) * (growingBlock p p T (n + 1) n).map MvPolynomial.C +
        polyAGrowing p Sbar n * (growingBlock p p T n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyAGrowing p Sbar (n - 1) * (growingBlock p p T (n - 1) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  dsimp only
  rw [X_smul_polyAGrowing_eq_sum_range hΔ hGB 1 n]
  exact sum_range_three_term _ n fun i hi ↦ by
    rw [growingBlock_conj_eq_zero_of_aBlock_eq_zero
      (aBlock_one_eq_zero_of_succ_lt hpq h32 hGB.isUnitLowerTriangular_left hi),
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-- Conjugated growing-block four-term recurrence for `polyAGrowing` under $x_2$ ($k = 1$) for all
$q \le p$. -/
theorem X_one_smul_polyAGrowing_four_term {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    let T := ((Matrix.diagonal fun m ↦ (h m)⁻¹).supportMul (recurrenceMatrix q S 1)).supportMul
      (Matrix.diagonal h)
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) • polyAGrowing p Sbar n =
      polyAGrowing p Sbar (n + 1) * (growingBlock p p T (n + 1) n).map MvPolynomial.C +
        polyAGrowing p Sbar n * (growingBlock p p T n n).map MvPolynomial.C +
        (if 1 ≤ n then
          polyAGrowing p Sbar (n - 1) * (growingBlock p p T (n - 1) n).map MvPolynomial.C
        else 0) +
        (if 2 ≤ n then
          polyAGrowing p Sbar (n - 2) * (growingBlock p p T (n - 2) n).map MvPolynomial.C
        else 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  dsimp only
  rw [X_smul_polyAGrowing_eq_sum_range hΔ hGB 1 n]
  exact sum_range_four_term _ n fun i hi ↦ by
    rw [growingBlock_conj_eq_zero_of_aBlock_eq_zero
      (aBlock_one_eq_zero_of_add_two_lt hpq hGB.isUnitLowerTriangular_left hi),
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.mul_zero]

/-! ### 5. Growing-Block Recurrence Relations for $B_{[n]}^{\mathrm{II}}$ and $B_{[n]}$ -/

/-- Master growing-block expansion of $x_k B_{[n]}^{\mathrm{II}}(\boldsymbol{x})$ over blocks
$j \in \{0, \dots, n + 1\}$. -/
theorem X_smul_polyBMonicGrowing_eq_sum_range {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBMonicGrowing q S n =
      ∑ j ∈ Finset.range (n + 2),
        (bBlock q S k n j).map MvPolynomial.C * polyBMonicGrowing q S j := by
  refine Matrix.ext fun a b ↦ ?_
  have hmat := congr_fun₂ (recurrenceMatrix_supportMul_polyBMonic q hS k) (triNum n * q + a) b
  have ha_lt : triNum n * q + (a : ℕ) < triNum (n + 1) * q := triNum_mul_add_lt a
  have hsub : {l : ℕ | ((recurrenceMatrix q S k).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) (triNum n * q + a) l ≠ 0} ⊆
      (Finset.range (triNum (n + 2) * q) : Set ℕ) := fun l hl ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hn_lt : nPlus q k (triNum n * q + a) < l :=
      lt_of_lt_of_le (nPlus_lt_triNum_add_two_mul q k ha_lt) (by omega)
    exact hl (by rw [Matrix.map_apply, recurrenceMatrix_eq_zero_of_nPlus_lt q hS k hn_lt,
      map_zero])
  rw [Matrix.smul_apply, Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsub] at hmat
  rw [Matrix.smul_apply, polyBMonicGrowing_apply, ← hmat, sum_range_triNum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.mul_apply, polyBMonicGrowing_apply, Matrix.map_apply, bBlock_apply]

private lemma sum_Icc_split_alpha {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n α : ℕ) :
    ∑ j ∈ Finset.Icc (n - α) (n + 1), f j =
      f (n + 1) + f n + ∑ i ∈ Finset.Icc 1 α, if i ≤ n then f (n - i) else 0 := by
  have hsplit : Finset.Icc (n - α) (n + 1) =
      insert (n + 1) (insert n (Finset.Ico (n - α) n)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  congr 1; congr 1
  have hfilt : (∑ i ∈ Finset.Icc 1 α, if i ≤ n then f (n - i) else 0) =
      ∑ i ∈ (Finset.Icc 1 α).filter (· ≤ n), f (n - i) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]; omega
  · rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · rw [Finset.mem_filter, Finset.mem_Icc] at hi
    exact ⟨n - i, Finset.mem_Ico.mpr (by omega), by omega⟩
  · rw [Finset.mem_Ico] at hj
    congr 1; omega

/-- Compact `Finset.Icc` form of the growing-block recurrence for $B_{[n]}^{\mathrm{II}}$ under
$q \le p$ with $\alpha = \lceil p / q \rceil$. -/
theorem X_smul_polyBMonicGrowing_Icc {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBMonicGrowing q S n =
      ∑ j ∈ Finset.Icc (n - ⌈(p : ℝ) / q⌉₊) (n + 1),
        (bBlock q S k n j).map MvPolynomial.C * polyBMonicGrowing q S j := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [X_smul_polyBMonicGrowing_eq_sum_range hGB.isUnitLowerTriangular_left k n]
  exact sum_range_eq_sum_Icc_of_vanish _ (n - ⌈(p : ℝ) / q⌉₊) (n + 1) fun j hj ↦ by
    rw [bBlock_eq_zero_of_add_ceil_lt hpq hΔ hGB k (by omega),
      Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.zero_mul]

/-- Growing-block $(\alpha + 2)$-term recurrence for $B_{[n]}^{\mathrm{II}}$ under $q \le p$ with
$\alpha = \lceil p / q \rceil$ (terms with $n - i < 0$ vanish). -/
theorem X_smul_polyBMonicGrowing {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBMonicGrowing q S n =
      (bBlock q S k n (n + 1)).map MvPolynomial.C * polyBMonicGrowing q S (n + 1) +
        (bBlock q S k n n).map MvPolynomial.C * polyBMonicGrowing q S n +
        ∑ i ∈ Finset.Icc 1 ⌈(p : ℝ) / q⌉₊,
          if i ≤ n then
            (bBlock q S k n (n - i)).map MvPolynomial.C * polyBMonicGrowing q S (n - i)
          else 0 := by
  rw [X_smul_polyBMonicGrowing_Icc hpq hΔ hGB k n, sum_Icc_split_alpha]

/-- Growing-block $(\alpha + 2)$-term recurrence for $B_{[n]}^{\mathrm{II}}$ when
$\alpha = \lceil p / q \rceil \le n$, with all lower blocks in range. -/
theorem X_smul_polyBMonicGrowing_of_le {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {n : ℕ}
    (hn : ⌈(p : ℝ) / q⌉₊ ≤ n) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBMonicGrowing q S n =
      (bBlock q S k n (n + 1)).map MvPolynomial.C * polyBMonicGrowing q S (n + 1) +
        (bBlock q S k n n).map MvPolynomial.C * polyBMonicGrowing q S n +
        ∑ i ∈ Finset.Icc 1 ⌈(p : ℝ) / q⌉₊,
          (bBlock q S k n (n - i)).map MvPolynomial.C * polyBMonicGrowing q S (n - i) := by
  rw [X_smul_polyBMonicGrowing hpq hΔ hGB k n]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd (le_trans hi.2 hn) hnot

/-- Shape discrepancy witness for the superdiagonal corner block label in the $B_{[n]}$
recurrence: the displayed $(n + 1)q \times (n + 2)q$ corner block is $b_{[n, n + 1]; k}$, whereas
$b_{[n + 1, n]; k}$ has transposed shape $(n + 2)q \times (n + 1)q$ with
$(n + 2)q \neq (n + 1)q$ for every $q \ge 1$. -/
theorem prop_4_10_corner_label_shape_discrepancy {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (n + 2) * q ≠ (n + 1) * q := by nlinarith

private lemma X_smul_polyBGrowing_eq_sum_range {q : ℕ} [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) {h : ℕ → ℝ} (hh : ∀ m, h m ≠ 0) (k : Fin 2) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBGrowing q S h n =
      ∑ j ∈ Finset.range (n + 2),
        (growingBlock q q (conjRecurrenceMatrix q S h k) n j).map MvPolynomial.C *
          polyBGrowing q S h j := by
  refine Matrix.ext fun a b ↦ ?_
  have hmat := congr_fun₂
    (diag_inv_supportMul_recurrenceMatrix_supportMul_diag_supportMul_polyB q hS hh k)
      (triNum n * q + a) b
  have ha_lt : triNum n * q + (a : ℕ) < triNum (n + 1) * q := triNum_mul_add_lt a
  have hsub : {l : ℕ | ((conjRecurrenceMatrix q S h k).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) (triNum n * q + a) l ≠ 0} ⊆
      (Finset.range (triNum (n + 2) * q) : Set ℕ) := fun l hl ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hn_lt : nPlus q k (triNum n * q + a) < l :=
      lt_of_lt_of_le (nPlus_lt_triNum_add_two_mul q k ha_lt) (by omega)
    exact hl (by
      rw [Matrix.map_apply, conjRecurrenceMatrix_apply,
        recurrenceMatrix_eq_zero_of_nPlus_lt q hS k hn_lt, mul_zero, zero_mul, map_zero])
  change ((conjRecurrenceMatrix q S h k).map MvPolynomial.C).supportMul (polyB q S h)
      (triNum n * q + a) b =
    ((MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyB q S h) (triNum n * q + a) b at hmat
  rw [Matrix.smul_apply, Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsub] at hmat
  rw [Matrix.smul_apply, polyBGrowing_apply, ← hmat, sum_range_triNum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.mul_apply, polyBGrowing_apply, Matrix.map_apply, growingBlock_apply]

private lemma growingBlock_conj_eq_zero_of_bBlock_eq_zero {q i j : ℕ} {S : Matrix ℕ ℕ ℝ}
    {h : ℕ → ℝ} {k : Fin 2} (h0 : bBlock q S k i j = 0) :
    growingBlock q q (conjRecurrenceMatrix q S h k) i j = 0 := by
  ext u v
  rw [growingBlock_apply, conjRecurrenceMatrix_apply, Matrix.zero_apply]
  have he := congr_fun₂ h0 u v
  rw [bBlock_apply, Matrix.zero_apply] at he
  rw [he, mul_zero, zero_mul]

/-- Conjugated growing-block $(\alpha + 2)$-term recurrence for `polyBGrowing` under $q \le p$
with conjugated blocks from $H^{-1} T_k H$. -/
theorem X_smul_polyBGrowing {q p : ℕ} (hpq : q ≤ p) {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    let T := ((Matrix.diagonal fun m ↦ (h m)⁻¹).supportMul (recurrenceMatrix q S k)).supportMul
      (Matrix.diagonal h)
    (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBGrowing q S h n =
      (growingBlock q q T n (n + 1)).map MvPolynomial.C * polyBGrowing q S h (n + 1) +
        (growingBlock q q T n n).map MvPolynomial.C * polyBGrowing q S h n +
        ∑ i ∈ Finset.Icc 1 ⌈(p : ℝ) / q⌉₊,
          if i ≤ n then
            (growingBlock q q T n (n - i)).map MvPolynomial.C * polyBGrowing q S h (n - i)
          else 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  dsimp only
  rw [X_smul_polyBGrowing_eq_sum_range hGB.isUnitLowerTriangular_left hGB.diag_ne_zero k n,
    sum_range_eq_sum_Icc_of_vanish _ (n - ⌈(p : ℝ) / q⌉₊) (n + 1) fun j hj ↦ by
      rw [growingBlock_conj_eq_zero_of_bBlock_eq_zero
        (bBlock_eq_zero_of_add_ceil_lt hpq hΔ hGB k (by omega)),
        Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.zero_mul],
    sum_Icc_split_alpha]
  rfl

/-- **Non-vacuous growing-block recurrence witness**: on a compact $q = 1, p = 1$ moment matrix,
the Gauss–Borel factorization satisfies the three-term growing-block recurrences for
$A_{[n]}^{\mathrm{I}}$ and $B_{[n]}^{\mathrm{II}}$ alongside the corner triangular entries of
$a_{[n+1, n]; 0}$ and $b_{[n, n+1]; 0}$. -/
theorem exists_momentMatrix_growingBlock_recurrences :
    ∃ (Δ : Set (ℝ × ℝ)) (μ : Matrix (Fin 1) (Fin 1) (SignedMeasure (ℝ × ℝ)))
      (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ),
      IsCompact Δ ∧ (momentMatrix 1 1 Δ μ).IsSemiInfGaussBorel S h Sbar ∧
      (∀ (k : Fin 2) (n : ℕ),
        (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyANormGrowing 1 Sbar h n =
          polyANormGrowing 1 Sbar h (n + 1) * (aBlock 1 1 S k (n + 1) n).map MvPolynomial.C +
            polyANormGrowing 1 Sbar h n * (aBlock 1 1 S k n n).map MvPolynomial.C +
            (if 1 ≤ n then
              polyANormGrowing 1 Sbar h (n - 1) *
                (aBlock 1 1 S k (n - 1) n).map MvPolynomial.C
            else 0)) ∧
      (∀ (k : Fin 2) (n : ℕ), 1 ≤ n →
        (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBMonicGrowing 1 S n =
          (bBlock 1 S k n (n + 1)).map MvPolynomial.C * polyBMonicGrowing 1 S (n + 1) +
            (bBlock 1 S k n n).map MvPolynomial.C * polyBMonicGrowing 1 S n +
            (bBlock 1 S k n (n - 1)).map MvPolynomial.C * polyBMonicGrowing 1 S (n - 1)) ∧
      (∀ n : ℕ, aBlock 1 1 S 0 (n + 1) n ⟨n, by omega⟩ ⟨n, by omega⟩ ≠ 0) ∧
      (∀ n : ℕ, bBlock 1 S 0 n (n + 1) ⟨n, by omega⟩ ⟨n, by omega⟩ = 1) := by
  obtain ⟨Δ, μ, S, Sbar, h, hΔ, hGB, _⟩ :=
    exists_momentMatrix_isSemiInfGaussBorel_recurrence_discrepancy
  have hceil : ⌈((1 : ℕ) : ℝ) / (1 : ℕ)⌉₊ = 1 := by norm_num
  refine ⟨Δ, μ, S, Sbar, h, hΔ, hGB, fun k n ↦ ?_, fun k n hn ↦ ?_,
    fun n ↦ ((aBlock_succ_zero_structure hΔ hGB n).2.2 ⟨n, by omega⟩).2,
    fun n ↦ (bBlock_succ_zero_structure hGB.isUnitLowerTriangular_left n).2.2 ⟨n, by omega⟩⟩
  · fin_cases k
    · exact X_zero_smul_polyANormGrowing (le_refl 1) hΔ hGB n
    · exact X_one_smul_polyANormGrowing_three_term (le_refl 1) (Or.inl rfl) hΔ hGB n
  · have hB := X_smul_polyBMonicGrowing_of_le (le_refl 1) hΔ hGB k (hceil.symm ▸ hn)
    simpa [hceil] using hB

end Papers.arxiv_2507_17694
