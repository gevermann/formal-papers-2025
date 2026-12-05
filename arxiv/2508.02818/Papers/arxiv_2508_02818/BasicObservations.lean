module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02818.Defs

import Mathlib.Tactic

/-!
# Initial Observations and Skew Bounds

Initial algebraic identities, shift comparisons, skew inequalities, and closeness ratio bounds for
integers with close factorizations, focusing on the four-factorization case ($k = 4$, indexed
$0$-based on $\mathrm{Fin}\,3$ so $D_{21}, D_{31}, D_{32}$ correspond to `skew (k := 4) a b 1 0`,
`skew (k := 4) a b 2 0`, and `skew (k := 4) a b 2 1`).

## Main declarations

- `Papers.arxiv_2508_02818.ratioFour_def`: unfolding identity for `ratioFour`.
- `Papers.arxiv_2508_02818.B_eq_div_skew`, `Papers.arxiv_2508_02818.A_eq_div_skew`: real
  division formulas expressing $B$ and $A$ in terms of the skew $D_{ij}$.
- `Papers.arxiv_2508_02818.lem1_lt`, `Papers.arxiv_2508_02818.lem1_sub`,
  `Papers.arxiv_2508_02818.lem1`: strict shift inequalities $b_i < a_i$ and
  $b_i - b_j < a_i - a_j$ for $j < i$.
- `Papers.arxiv_2508_02818.lem3`: linear skew relations $D_{31} a_2 - D_{21} a_3 = D_{32} a_1$
  and $D_{31} b_2 - D_{21} b_3 = D_{32} b_1$.
- `Papers.arxiv_2508_02818.lem4`: strict skew inequality $D_{21} < D_{31}$.
- `Papers.arxiv_2508_02818.skew_add_sub_skew_eq`, `Papers.arxiv_2508_02818.lem5`: skew
  identity for $b_2 a_1 (D_{32} + D_{21} - D_{31})$ and triangle inequality
  $D_{31} < D_{32} + D_{21}$.
- `Papers.arxiv_2508_02818.lem6`, `Papers.arxiv_2508_02818.lem6_gt_five`,
  `Papers.arxiv_2508_02818.ratioFour_le_of_skew_gt_five`: general upper bound on $A$ when
  $a_i = (1 + \lambda) a_j$, and the $C^3 / 24$ and $R_4 \le 1 / 24$ bounds when any skew
  exceeds $5$.
- `Papers.arxiv_2508_02818.lem7`: upper bound $R_4 \le 4 / 100$ when $D_{31} = 5$ and
  $D_{32} = 4$.
- `Papers.arxiv_2508_02818.lem8`, `Papers.arxiv_2508_02818.ratioFour_le_of_skew_eq`: quadratic
  factorization identities, $B \le A \le C^2 / 4$, and $R_4 \le 1 / 24$ when $D_{31} = D_{32}$.

## Source correspondence

- `4CloseFactors.tex` (`arXiv:2508.02818v1`, Section 2):
  - `\label{basic3}`, `\label{basic3'}`: `B_eq_div_skew`, `A_eq_div_skew`.
  - `\label{lem1}`: `lem1_lt`, `lem1_sub`, `lem1`.
  - `\label{lem3}`: `lem3`.
  - `\label{lem4}`: `lem4`.
  - `\label{lem5}`: `skew_add_sub_skew_eq`, `lem5`.
  - `\label{lem6}`: `lem6`, `lem6_gt_five`, `ratioFour_le_of_skew_gt_five`.
  - `\label{lem7}`: `lem7`.
  - `\label{lem8}`: `lem8`, `ratioFour_le_of_skew_eq`.

## Formalization notes

None in the formalized statements. In `4CloseFactors.tex`, the prose
proof of `\label{lem7}` writes $D_{21} a_1 + 4 a_3 = 5 a_2$ instead of
$D_{21} a_3 + 4 a_1 = 5 a_2$ (which gives $a_3 < \frac{5}{4} a_2$ when $D_{21} = 4$, whereas
$D_{21} \in \{2, 3\}$ also occur under `\label{lem4}` and `\label{lem5}`); the bound
$R_4 \le 4 / 100$ holds across all admissible cases.
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

/-! ### Ratio unfolding and skew division identities -/

/-- Unfolding identity for `ratioFour`. -/
theorem ratioFour_def (A : ℤ) (a : Fin 3 → ℤ) :
    ratioFour A a = (A : ℝ) / (a 2 : ℝ) ^ 3 :=
  rfl

/-- Real division formula $B = b_i b_j (a_i - a_j) / D_{ij}$ for close factorizations with
$j < i$. -/
theorem B_eq_div_skew {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) {i j : Fin (k - 1)} (hij : j < i) :
    (B : ℝ) = (b i : ℝ) * (b j : ℝ) * ((a i : ℝ) - (a j : ℝ)) / (skew a b i j : ℝ) := by
  have hD : (skew a b i j : ℝ) ≠ 0 := (Int.cast_pos.mpr (skew_pos h hij)).ne'
  have hmul : (skew a b i j : ℝ) * (B : ℝ) =
      (b i : ℝ) * (b j : ℝ) * ((a i : ℝ) - (a j : ℝ)) := by
    exact_mod_cast skew_mul_B h i j
  exact (eq_div_iff hD).mpr (by rw [mul_comm]; exact hmul)

/-- Real division formula $A = a_i a_j (b_i - b_j) / D_{ij}$ for close factorizations with
$j < i$. -/
theorem A_eq_div_skew {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) {i j : Fin (k - 1)} (hij : j < i) :
    (A : ℝ) = (a i : ℝ) * (a j : ℝ) * ((b i : ℝ) - (b j : ℝ)) / (skew a b i j : ℝ) := by
  have hD : (skew a b i j : ℝ) ≠ 0 := (Int.cast_pos.mpr (skew_pos h hij)).ne'
  have hmul : (skew a b i j : ℝ) * (A : ℝ) =
      (a i : ℝ) * (a j : ℝ) * ((b i : ℝ) - (b j : ℝ)) := by
    exact_mod_cast skew_mul_A h i j
  exact (eq_div_iff hD).mpr (by rw [mul_comm]; exact hmul)

/-! ### Shift comparisons and skew inequalities -/

/-- Strict inequality $b_i < a_i$ between corresponding lower and upper shifts of close
factorizations. -/
theorem lem1_lt {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) : b i < a i := by
  nlinarith [h.one_le_B, h.B_le_A, h.one_le_a i, h.one_le_b i, h.factor_eq i]

/-- Strict difference inequality $b_i - b_j < a_i - a_j$ for indices $j < i$ in close
factorizations. -/
theorem lem1_sub {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) {j i : Fin (k - 1)} (hij : j < i) :
    b i - b j < a i - a j := by
  have hB : 0 < B := h.one_le_B
  have hA : 0 < A := h.one_le_A
  have hbi : 0 < b i := h.one_le_b i
  have hbj : 0 < b j := h.one_le_b j
  have hai_B : b i * A < a i * B := by
    have hai : 0 < a i := h.one_le_a i
    nlinarith [h.factor_eq i]
  have haj_B : b j * A < a j * B := by
    have haj : 0 < a j := h.one_le_a j
    nlinarith [h.factor_eq j]
  have hprod1 : (b i * A) * (b j * A) < (a i * B) * (a j * B) :=
    mul_lt_mul'' hai_B haj_B (mul_pos hbi hA).le (mul_pos hbj hA).le
  have hprod2 : (b i * b j * A) * B ≤ (b i * b j * A) * A :=
    mul_le_mul_of_nonneg_left h.B_le_A (by positivity)
  have hcmp : b i * b j * A < a i * a j * B := by
    have hlt : (b i * b j * A) * B < (a i * a j * B) * B := by
      calc
        (b i * b j * A) * B ≤ (b i * b j * A) * A := hprod2
        _ = (b i * A) * (b j * A) := by ring
        _ < (a i * B) * (a j * B) := hprod1
        _ = (a i * a j * B) * B := by ring
    exact lt_of_mul_lt_mul_right hlt hB.le
  have heq : (b i * b j * A) * (a i - a j) = (a i * a j * B) * (b i - b j) := by
    calc
      (b i * b j * A) * (a i - a j)
        = A * (b i * b j * (a i - a j)) := by ring
      _ = A * (skew a b i j * B) := by rw [← skew_mul_B h i j]
      _ = B * (skew a b i j * A) := by ring
      _ = B * (a i * a j * (b i - b j)) := by rw [skew_mul_A h i j]
      _ = (a i * a j * B) * (b i - b j) := by ring
  have hdb : 0 < b i - b j := sub_pos.mpr (h.b_strictMono hij)
  by_contra hle
  have hle' : a i - a j ≤ b i - b j := not_lt.mp hle
  have h1 : (b i * b j * A) * (a i - a j) ≤ (b i * b j * A) * (b i - b j) :=
    mul_le_mul_of_nonneg_left hle' (by positivity)
  have h2 : (b i * b j * A) * (b i - b j) < (a i * a j * B) * (b i - b j) :=
    mul_lt_mul_of_pos_right hcmp hdb
  linarith

/-- Combined shift comparison for close factorizations: $b_i < a_i$ for all $i$, and
$b_i - b_j < a_i - a_j$ for all $j < i$. -/
theorem lem1 {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) :
    (∀ i : Fin (k - 1), b i < a i) ∧
      ∀ j i : Fin (k - 1), j < i → b i - b j < a i - a j :=
  ⟨lem1_lt h, fun _ _ hij ↦ lem1_sub h hij⟩

/-- Linear identities relating the three skews for $k = 4$:
$D_{31} a_2 - D_{21} a_3 = D_{32} a_1$ and $D_{31} b_2 - D_{21} b_3 = D_{32} b_1$ (in $0$-based
indexing). -/
theorem lem3 (a b : Fin 3 → ℤ) :
    skew (k := 4) a b 2 0 * a 1 - skew (k := 4) a b 1 0 * a 2 = skew (k := 4) a b 2 1 * a 0 ∧
      skew (k := 4) a b 2 0 * b 1 - skew (k := 4) a b 1 0 * b 2 = skew (k := 4) a b 2 1 * b 0 := by
  simp only [skew_def]
  constructor <;> ring

/-- Strict ordering $D_{21} < D_{31}$ between the first two skews of four close
factorizations. -/
theorem lem4 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 1 0 < skew (k := 4) a b 2 0 := by
  have hrel := (lem3 a b).1
  have h32 : 0 < skew (k := 4) a b 2 1 := skew_pos h (by decide : (1 : Fin 3) < 2)
  have h21 : 0 < skew (k := 4) a b 1 0 := skew_pos h (by decide : (0 : Fin 3) < 1)
  have ha0 : 0 < a 0 := h.one_le_a 0
  have ha1 : 0 < a 1 := h.one_le_a 1
  have ha12 : a 1 < a 2 := h.a_strictMono (by decide : (1 : Fin 3) < 2)
  have hlt1 : skew (k := 4) a b 1 0 * a 1 < skew (k := 4) a b 1 0 * a 2 :=
    mul_lt_mul_of_pos_left ha12 h21
  have hlt2 : skew (k := 4) a b 1 0 * a 2 < skew (k := 4) a b 2 0 * a 1 := by nlinarith
  exact lt_of_mul_lt_mul_right (lt_trans hlt1 hlt2) ha1.le

/-- Algebraic identity expressing $b_2 a_1 (D_{32} + D_{21} - D_{31})$ in $0$-based indexing as
$D_{21} (b_3 - b_2) (a_3 - a_1)$ for four close factorizations. -/
theorem skew_add_sub_skew_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    b 1 * a 0 * (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0) =
      skew (k := 4) a b 1 0 * (b 2 - b 1) * (a 2 - a 0) := by
  have hb0 : b 0 ≠ 0 := Int.ne_of_gt (h.one_le_b 0)
  have hmul :
      b 0 * (skew (k := 4) a b 2 0 * b 1 * (a 1 - a 0)) =
        b 0 * (skew (k := 4) a b 1 0 * b 2 * (a 2 - a 0)) := by
    calc
      b 0 * (skew (k := 4) a b 2 0 * b 1 * (a 1 - a 0))
        = skew (k := 4) a b 2 0 * (b 1 * b 0 * (a 1 - a 0)) := by ring
      _ = skew (k := 4) a b 2 0 * (skew (k := 4) a b 1 0 * B) := by rw [← skew_mul_B h 1 0]
      _ = skew (k := 4) a b 1 0 * (skew (k := 4) a b 2 0 * B) := by ring
      _ = skew (k := 4) a b 1 0 * (b 2 * b 0 * (a 2 - a 0)) := by rw [skew_mul_B h 2 0]
      _ = b 0 * (skew (k := 4) a b 1 0 * b 2 * (a 2 - a 0)) := by ring
  have hcross :
      skew (k := 4) a b 2 0 * b 1 * (a 1 - a 0) =
        skew (k := 4) a b 1 0 * b 2 * (a 2 - a 0) :=
    mul_left_cancel₀ hb0 hmul
  calc
    b 1 * a 0 * (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0)
      = b 1 * (skew (k := 4) a b 2 1 * a 0) + b 1 * a 0 * skew (k := 4) a b 1 0 -
          b 1 * a 0 * skew (k := 4) a b 2 0 := by ring
    _ = b 1 * (skew (k := 4) a b 2 0 * a 1 - skew (k := 4) a b 1 0 * a 2) +
          b 1 * a 0 * skew (k := 4) a b 1 0 - b 1 * a 0 * skew (k := 4) a b 2 0 := by
        rw [← (lem3 a b).1]
    _ = skew (k := 4) a b 2 0 * b 1 * (a 1 - a 0) -
          skew (k := 4) a b 1 0 * b 1 * (a 2 - a 0) := by ring
    _ = skew (k := 4) a b 1 0 * b 2 * (a 2 - a 0) -
          skew (k := 4) a b 1 0 * b 1 * (a 2 - a 0) := by rw [hcross]
    _ = skew (k := 4) a b 1 0 * (b 2 - b 1) * (a 2 - a 0) := by ring

/-- Triangle-type strict inequality $D_{31} < D_{32} + D_{21}$ among the skews of four close
factorizations. -/
theorem lem5 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 2 0 < skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 := by
  have heq := skew_add_sub_skew_eq h
  have h21 : 0 < skew (k := 4) a b 1 0 := skew_pos h (by decide : (0 : Fin 3) < 1)
  have hdb : 0 < b 2 - b 1 := sub_pos.mpr (h.b_strictMono (by decide : (1 : Fin 3) < 2))
  have hda : 0 < a 2 - a 0 := sub_pos.mpr (h.a_strictMono (by decide : (0 : Fin 3) < 2))
  have hb1 : 0 < b 1 := h.one_le_b 1
  have ha0 : 0 < a 0 := h.one_le_a 0
  have hpos :
      0 < b 1 * a 0 * (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0) :=
    heq ▸ mul_pos (mul_pos h21 hdb) hda
  have hdiff : 0 < skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0 :=
    pos_of_mul_pos_right hpos (mul_pos hb1 ha0).le
  omega

/-! ### General skew upper bounds on A and the closeness ratio -/

/-- Upper bound on $A$ in terms of $C$, $D_{ij}$, and the ratio parameter $\lambda > 0$ when
$a_i = (1 + \lambda) a_j$ for $j < i$. -/
theorem lem6 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) {i j : Fin 3} (hij : j < i)
    {lam : ℝ} (hlam : 0 < lam) (ha : (a i : ℝ) = (1 + lam) * (a j : ℝ)) :
    B ≤ A ∧ (A : ℝ) < lam * C ^ 3 / ((skew (k := 4) a b i j : ℝ) * (1 + lam) ^ 2) := by
  refine ⟨h.B_le_A, ?_⟩
  have haj : (0 : ℝ) < a j := Int.cast_pos.mpr (h.one_le_a j)
  have hai : (0 : ℝ) < a i := Int.cast_pos.mpr (h.one_le_a i)
  have hCi : (a i : ℝ) ≤ C := h.a_le_C i
  have hD : (0 : ℝ) < skew (k := 4) a b i j := Int.cast_pos.mpr (skew_pos h hij)
  have hskewA : (skew (k := 4) a b i j : ℝ) * (A : ℝ) =
      (a i : ℝ) * (a j : ℝ) * ((b i : ℝ) - (b j : ℝ)) := by
    exact_mod_cast skew_mul_A h i j
  have hsub : (b i : ℝ) - (b j : ℝ) < (a i : ℝ) - (a j : ℝ) := by
    exact_mod_cast lem1_sub h hij
  have hlt1 : (skew (k := 4) a b i j : ℝ) * (A : ℝ) < lam * (a i : ℝ) * (a j : ℝ) ^ 2 := by
    calc
      (skew (k := 4) a b i j : ℝ) * (A : ℝ)
        = (a i : ℝ) * (a j : ℝ) * ((b i : ℝ) - (b j : ℝ)) := hskewA
      _ < (a i : ℝ) * (a j : ℝ) * ((a i : ℝ) - (a j : ℝ)) :=
          mul_lt_mul_of_pos_left hsub (mul_pos hai haj)
      _ = lam * (a i : ℝ) * (a j : ℝ) ^ 2 := by rw [ha]; ring
  have hlam1_sq : (0 : ℝ) < (1 + lam) ^ 2 := by positivity
  have hpow3 : (a i : ℝ) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hai.le hCi 3
  have hlt2 : (A : ℝ) * ((skew (k := 4) a b i j : ℝ) * (1 + lam) ^ 2) < lam * C ^ 3 := by
    calc
      (A : ℝ) * ((skew (k := 4) a b i j : ℝ) * (1 + lam) ^ 2)
        = (1 + lam) ^ 2 * ((skew (k := 4) a b i j : ℝ) * (A : ℝ)) := by ring
      _ < (1 + lam) ^ 2 * (lam * (a i : ℝ) * (a j : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hlt1 hlam1_sq
      _ = lam * (a i : ℝ) ^ 3 := by rw [ha]; ring
      _ ≤ lam * C ^ 3 := mul_le_mul_of_nonneg_left hpow3 hlam.le
  exact (lt_div_iff₀ (mul_pos hD hlam1_sq)).mpr hlt2

private lemma lem6_of_skew_ge_six {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) {i j : Fin 3} (hij : j < i)
    (h6 : 6 ≤ skew (k := 4) a b i j) :
    (A : ℝ) ≤ C ^ 3 / 24 ∧ (A : ℝ) < 42 / 1000 * C ^ 3 := by
  have haj : (0 : ℝ) < a j := Int.cast_pos.mpr (h.one_le_a j)
  have hai : (0 : ℝ) < a i := Int.cast_pos.mpr (h.one_le_a i)
  have hai_lt : (a j : ℝ) < a i := Int.cast_lt.mpr (h.a_strictMono hij)
  let lam : ℝ := (a i : ℝ) / (a j : ℝ) - 1
  have hlam : 0 < lam := sub_pos.mpr ((one_lt_div haj).mpr hai_lt)
  have ha : (a i : ℝ) = (1 + lam) * (a j : ℝ) := by
    dsimp [lam]
    rw [add_sub_cancel, div_mul_cancel₀ _ haj.ne']
  have hlem6 := (lem6 h hij hlam ha).2
  have hC_pos : 0 < C := lt_of_lt_of_le hai (h.a_le_C i)
  have hC3_pos : 0 < C ^ 3 := pow_pos hC_pos 3
  have hD_ge : (6 : ℝ) ≤ skew (k := 4) a b i j := by exact_mod_cast h6
  have hamgm : 4 * lam ≤ (1 + lam) ^ 2 := by nlinarith [sq_nonneg (1 - lam)]
  have hden_ge : 24 * lam ≤ (skew (k := 4) a b i j : ℝ) * (1 + lam) ^ 2 := by nlinarith
  have h24lam_pos : 0 < 24 * lam := by positivity
  have hdiv_le :
      lam * C ^ 3 / ((skew (k := 4) a b i j : ℝ) * (1 + lam) ^ 2) ≤ lam * C ^ 3 / (24 * lam) :=
    div_le_div_of_nonneg_left (mul_pos hlam hC3_pos).le h24lam_pos hden_ge
  have hsimp : lam * C ^ 3 / (24 * lam) = C ^ 3 / 24 := by
    field_simp [hlam.ne']
  have hA_lt : (A : ℝ) < C ^ 3 / 24 := lt_of_lt_of_le hlem6 (hdiv_le.trans_eq hsimp)
  exact ⟨hA_lt.le, lt_trans hA_lt (by linarith)⟩

/-- Upper bounds $B \le A \le C^3 / 24 < (42 / 1000) C^3$ whenever at least one of the three
skews exceeds $5$. -/
theorem lem6_gt_five {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h5 : 5 < skew (k := 4) a b 1 0 ∨ 5 < skew (k := 4) a b 2 0 ∨
      5 < skew (k := 4) a b 2 1) :
    B ≤ A ∧ (A : ℝ) ≤ C ^ 3 / 24 ∧ (A : ℝ) < 42 / 1000 * C ^ 3 := by
  refine ⟨h.B_le_A, ?_⟩
  rcases h5 with h10 | h20 | h21
  · exact lem6_of_skew_ge_six h (by decide : (0 : Fin 3) < 1) (by omega)
  · exact lem6_of_skew_ge_six h (by decide : (0 : Fin 3) < 2) (by omega)
  · exact lem6_of_skew_ge_six h (by decide : (1 : Fin 3) < 2) (by omega)

/-- Closeness ratio bound $R_4 \le 1 / 24$ whenever at least one of the three skews exceeds
$5$. -/
theorem ratioFour_le_of_skew_gt_five {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h5 : 5 < skew (k := 4) a b 1 0 ∨ 5 < skew (k := 4) a b 2 0 ∨
      5 < skew (k := 4) a b 2 1) :
    ratioFour A a ≤ 1 / 24 := by
  have hC := h.with_last_a (by decide : 2 ≤ 4)
  have hle : (A : ℝ) ≤ (a 2 : ℝ) ^ 3 / 24 := (lem6_gt_five hC h5).2.1
  have ha2 : (0 : ℝ) < a 2 := Int.cast_pos.mpr (h.one_le_a 2)
  rw [ratioFour_def, div_le_iff₀ (pow_pos ha2 3)]
  linarith

/-! ### Special skew case D31 = 5 and D32 = 4 -/

private lemma lem7_int {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h31 : skew (k := 4) a b 2 0 = 5) (h32 : skew (k := 4) a b 2 1 = 4) :
    25 * A ≤ a 2 ^ 3 := by
  set D : ℤ := skew (k := 4) a b 1 0
  have hD_lt : D < 5 := by simpa [D, h31] using lem4 h
  have hD_gt : 1 < D := by
    have h5 := lem5 h
    rw [h31, h32] at h5
    change 5 < 4 + D at h5
    omega
  have ha0 : 0 < a 0 := h.one_le_a 0
  have ha1 : 0 < a 1 := h.one_le_a 1
  have ha2 : 0 < a 2 := h.one_le_a 2
  have hb0 : 0 < b 0 := h.one_le_b 0
  have ha12 : a 1 < a 2 := h.a_strictMono (by decide : (1 : Fin 3) < 2)
  have hrel : 5 * a 1 - D * a 2 = 4 * a 0 := by
    have h3 := (lem3 a b).1
    rw [h31, h32] at h3
    exact h3
  rcases (by omega : D = 4 ∨ D = 2 ∨ D = 3) with hD4 | hD23
  · have hA21 : 4 * A = a 2 * a 1 * (b 2 - b 1) := by
      have hA := skew_mul_A h 2 1
      rw [h32] at hA
      exact hA
    have hsub : b 2 - b 1 < a 2 - a 1 := lem1_sub h (by decide : (1 : Fin 3) < 2)
    have hA_le : 4 * A ≤ a 2 * a 1 * (a 2 - a 1) := by
      rw [hA21]
      exact mul_le_mul_of_nonneg_left hsub.le (mul_pos ha2 ha1).le
    have h5a1 : 5 * a 1 = 4 * a 2 + 4 * a 0 := by
      rw [hD4] at hrel
      omega
    have hpoly :
        a 2 * (5 * a 1) * (5 * a 2 - 5 * a 1) =
          4 * a 2 ^ 3 - 12 * a 2 ^ 2 * a 0 - 16 * a 2 * a 0 ^ 2 := by
      rw [h5a1]
      ring
    have hnonneg : 0 ≤ 12 * a 2 ^ 2 * a 0 + 16 * a 2 * a 0 ^ 2 := by positivity
    have h100 : 100 * A ≤ a 2 * (5 * a 1) * (5 * a 2 - 5 * a 1) := by
      calc
        100 * A = 25 * (4 * A) := by ring
        _ ≤ 25 * (a 2 * a 1 * (a 2 - a 1)) :=
            mul_le_mul_of_nonneg_left hA_le (by norm_num : (0 : ℤ) ≤ 25)
        _ = a 2 * (5 * a 1) * (5 * a 2 - 5 * a 1) := by ring
    linarith only [h100, hpoly, hnonneg]
  · set den : ℤ := D * a 2 ^ 2 - 5 * a 1 ^ 2 + 4 * a 0 ^ 2
    have ha0b1 : a 0 * b 1 = a 1 * b 0 - D := by
      have hD_def : skew (k := 4) a b 1 0 = a 1 * b 0 - a 0 * b 1 := skew_def (k := 4) a b 1 0
      change D = a 1 * b 0 - a 0 * b 1 at hD_def
      omega
    have ha0b2 : a 0 * b 2 = a 2 * b 0 - 5 := by
      have h31_def : skew (k := 4) a b 2 0 = a 2 * b 0 - a 0 * b 2 := skew_def (k := 4) a b 2 0
      rw [h31] at h31_def
      omega
    have hDA : D * A = a 1 * (a 1 - a 0) * b 0 - D * a 1 := by
      have hA10 : D * A = a 1 * a 0 * (b 1 - b 0) := skew_mul_A h 1 0
      calc
        D * A = a 1 * (a 0 * b 1) - a 1 * a 0 * b 0 := by rw [hA10]; ring
        _ = a 1 * (a 1 * b 0 - D) - a 1 * a 0 * b 0 := by rw [ha0b1]
        _ = a 1 * (a 1 - a 0) * b 0 - D * a 1 := by ring
    have h5A : 5 * A = a 2 * (a 2 - a 0) * b 0 - 5 * a 2 := by
      have hA20 : 5 * A = a 2 * a 0 * (b 2 - b 0) := by
        have hA := skew_mul_A h 2 0
        rw [h31] at hA
        exact hA
      calc
        5 * A = a 2 * (a 0 * b 2) - a 2 * a 0 * b 0 := by rw [hA20]; ring
        _ = a 2 * (a 2 * b 0 - 5) - a 2 * a 0 * b 0 := by rw [ha0b2]
        _ = a 2 * (a 2 - a 0) * b 0 - 5 * a 2 := by ring
    have h4a0 : 4 * a 0 = 5 * a 1 - D * a 2 := hrel.symm
    have hAden : A * den = (D - 1) * a 0 * a 1 * a 2 := by
      calc
        A * den
          = A * (D * a 2 ^ 2 - 5 * a 1 ^ 2 + a 0 * (4 * a 0)) := by dsimp [den]; ring
        _ = A * (D * a 2 ^ 2 - 5 * a 1 ^ 2 + a 0 * (5 * a 1 - D * a 2)) := by rw [h4a0]
        _ = a 2 * (a 2 - a 0) * (D * A) - a 1 * (a 1 - a 0) * (5 * A) := by ring
        _ = a 2 * (a 2 - a 0) * (a 1 * (a 1 - a 0) * b 0 - D * a 1) -
              a 1 * (a 1 - a 0) * (a 2 * (a 2 - a 0) * b 0 - 5 * a 2) := by rw [hDA, h5A]
        _ = a 1 * a 2 * ((5 * a 1 - D * a 2) + (D - 5) * a 0) := by ring
        _ = a 1 * a 2 * (4 * a 0 + (D - 5) * a 0) := by rw [← h4a0]
        _ = (D - 1) * a 0 * a 1 * a 2 := by ring
    have h5DA : 5 * D * (a 2 - a 1) * A = (D - 1) * b 0 * a 0 * a 1 * a 2 := by
      calc
        5 * D * (a 2 - a 1) * A
          = 5 * a 2 * (D * A) - D * a 1 * (5 * A) := by ring
        _ = 5 * a 2 * (a 1 * (a 1 - a 0) * b 0 - D * a 1) -
              D * a 1 * (a 2 * (a 2 - a 0) * b 0 - 5 * a 2) := by rw [hDA, h5A]
        _ = b 0 * a 1 * a 2 * ((5 * a 1 - D * a 2) + (D - 5) * a 0) := by ring
        _ = b 0 * a 1 * a 2 * (4 * a 0 + (D - 5) * a 0) := by rw [← h4a0]
        _ = (D - 1) * b 0 * a 0 * a 1 * a 2 := by ring
    have hA_pos : 0 < A := h.one_le_A
    have hb0_den : b 0 * den = 5 * D * (a 2 - a 1) := by
      apply mul_left_cancel₀ hA_pos.ne'
      calc
        A * (b 0 * den) = b 0 * (A * den) := by ring
        _ = (D - 1) * b 0 * a 0 * a 1 * a 2 := by rw [hAden]; ring
        _ = A * (5 * D * (a 2 - a 1)) := by rw [← h5DA]; ring
    have hpos_rhs : 0 < 5 * D * (a 2 - a 1) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have hden_pos : 0 < den := pos_of_mul_pos_right (hb0_den ▸ hpos_rhs) hb0.le
    have hlt_lin : 20 * D * (a 2 - a 1) < (5 * a 1 - D * a 2) * den := by
      have hb0_lt : b 0 < a 0 := lem1_lt h 0
      calc
        20 * D * (a 2 - a 1) = 4 * (b 0 * den) := by rw [hb0_den]; ring
        _ < 4 * (a 0 * den) := by nlinarith only [hb0_lt, hden_pos]
        _ = (5 * a 1 - D * a 2) * den := by rw [← h4a0]; ring
    have hsq_lt : (20 * D * (a 2 - a 1)) ^ 2 < (5 * a 1 - D * a 2) ^ 2 * den ^ 2 := by
      have hpos1 : 0 < 20 * D * (a 2 - a 1) := by positivity
      calc
        (20 * D * (a 2 - a 1)) ^ 2
          < ((5 * a 1 - D * a 2) * den) ^ 2 := sq_lt_sq' (by linarith only [hpos1, hlt_lin]) hlt_lin
        _ = (5 * a 1 - D * a 2) ^ 2 * den ^ 2 := by ring
    have h4den_gen :
        4 * den = 5 * a 1 ^ 2 - 10 * D * a 1 * a 2 + D * (D + 4) * a 2 ^ 2 := by
      calc
        4 * den = 4 * (D * a 2 ^ 2 - 5 * a 1 ^ 2) + (4 * a 0) ^ 2 := by dsimp [den]; ring
        _ = 4 * (D * a 2 ^ 2 - 5 * a 1 ^ 2) + (5 * a 1 - D * a 2) ^ 2 := by rw [h4a0]
        _ = 5 * a 1 ^ 2 - 10 * D * a 1 * a 2 + D * (D + 4) * a 2 ^ 2 := by ring
    have hsq_id :
        (20 * D * (a 2 - a 1)) ^ 2 =
          20 * D * (D - 1) * (5 * a 1 - D * a 2) ^ 2 + 20 * D * (5 - D) * (4 * den) := by
      rw [h4den_gen]
      ring
    have hden_sq : 20 * D * (D - 1) < den ^ 2 := by
      have hpos80 : 0 < 20 * D * (5 - D) * (4 * den) :=
        mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
      have hsq_pos : 0 < (5 * a 1 - D * a 2) ^ 2 := sq_pos_of_pos (by omega)
      have hlt_mul :
          20 * D * (D - 1) * (5 * a 1 - D * a 2) ^ 2 < den ^ 2 * (5 * a 1 - D * a 2) ^ 2 := by
        linarith only [hsq_lt, hsq_id, hpos80]
      exact lt_of_mul_lt_mul_right hlt_mul hsq_pos.le
    rcases hD23 with hD | hD
    · rw [hD] at hden_sq h4den_gen hb0_den hAden h4a0
      have hden_ge7 : 7 ≤ den := by
        by_contra hlt7
        have hle6 : den ≤ 6 := by omega
        have hsq36 : den ^ 2 ≤ 36 := by nlinarith only [hden_pos, hle6]
        linarith only [hden_sq, hsq36]
      have h4den : 5 * a 1 ^ 2 - 20 * a 1 * a 2 + 12 * a 2 ^ 2 = 4 * den := by
        linarith only [h4den_gen]
      have hden_ne7 : den ≠ 7 := by
        intro h7
        have h4_eq : 5 * a 1 ^ 2 - 20 * a 1 * a 2 + 12 * a 2 ^ 2 = 28 := by
          linarith only [h4den, h7]
        have h2_dvd : 2 ∣ a 1 := by
          have hsq_even : Even (a 1 ^ 2) :=
            ⟨14 + 10 * a 1 * a 2 - 6 * a 2 ^ 2 - 2 * a 1 ^ 2, by linarith only [h4_eq]⟩
          exact even_iff_two_dvd.mp (Int.even_pow.mp hsq_even).1
        rcases h2_dvd with ⟨u, hu⟩
        rw [hu] at h4_eq hb0_den
        rw [h7] at hb0_den
        have h7_eq : 5 * (u - a 2) ^ 2 - 2 * a 2 ^ 2 = 7 := by linarith only [h4_eq]
        have h7_dvd : 7 ∣ a 2 - 2 * u := by
          have h10 : 7 ∣ 10 * (a 2 - 2 * u) := ⟨b 0, by linarith only [hb0_den]⟩
          exact (by decide : IsCoprime (7 : ℤ) 10).dvd_of_dvd_mul_left h10
        rcases h7_dvd with ⟨w, hw⟩
        have ha2_eq : a 2 = 2 * u + 7 * w := by omega
        rw [ha2_eq] at h7_eq
        have hu_eq : 3 * u ^ 2 = 7 * (2 * u * w + 21 * w ^ 2 - 1) := by linarith only [h7_eq]
        have h7_u : 7 ∣ u := by
          have h7_u2 : 7 ∣ u ^ 2 :=
            (by decide : IsCoprime (7 : ℤ) 3).dvd_of_dvd_mul_left
              ⟨2 * u * w + 21 * w ^ 2 - 1, hu_eq⟩
          exact (by decide : Prime (7 : ℤ)).dvd_of_dvd_pow h7_u2
        rcases h7_u with ⟨t, rfl⟩
        have h49 : 7 * (3 * t ^ 2 - 2 * t * w - 3 * w ^ 2) = -1 := by linarith only [hu_eq]
        omega
      have hden_ge8 : 8 ≤ den := by omega
      have hlt37 : 50 * a 1 < 37 * a 2 := by
        by_contra hle
        have h1 : 0 ≤ (50 * a 1 - 37 * a 2) * (163 * a 2 - 50 * a 1) :=
          mul_nonneg (by omega) (by omega)
        have h2 :
            500 * (4 * den) =
              -31 * a 2 ^ 2 - (50 * a 1 - 37 * a 2) * (163 * a 2 - 50 * a 1) := by
          linarith only [h4den]
        have hpos_sq : 0 < 31 * a 2 ^ 2 := by positivity
        linarith only [hden_pos, h1, h2, hpos_sq]
      have hquad : 25 * (5 * a 1 - 2 * a 2) * a 1 ≤ 32 * a 2 ^ 2 := by
        rcases le_or_gt (5 * a 1) (2 * a 2) with hle2 | hgt2
        · have hnonpos : 25 * (5 * a 1 - 2 * a 2) * a 1 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by omega) ha1.le
          have hnonneg : 0 ≤ 32 * a 2 ^ 2 := by positivity
          linarith only [hnonpos, hnonneg]
        · have h17 : 10 * (5 * a 1 - 2 * a 2) < 17 * a 2 := by omega
          have hmulA :
              10 * ((5 * a 1 - 2 * a 2) * (50 * a 1)) <
                10 * ((5 * a 1 - 2 * a 2) * (37 * a 2)) := by
            nlinarith only [hlt37, hgt2]
          have hmulB :
              10 * ((5 * a 1 - 2 * a 2) * (37 * a 2)) < 10 * (64 * a 2 ^ 2) := by
            nlinarith only [h17, ha2]
          linarith only [hmulA, hmulB]
      have hmain : (25 * A) * (4 * den) ≤ a 2 ^ 3 * (4 * den) := by
        calc
          (25 * A) * (4 * den)
            = 100 * (A * den) := by ring
          _ = 100 * ((2 - 1) * a 0 * a 1 * a 2) := by rw [hAden]
          _ = (25 * (4 * a 0) * a 1) * a 2 := by ring
          _ = (25 * (5 * a 1 - 2 * a 2) * a 1) * a 2 := by rw [h4a0]
          _ ≤ (32 * a 2 ^ 2) * a 2 := mul_le_mul_of_nonneg_right hquad ha2.le
          _ = a 2 ^ 3 * 32 := by ring
          _ ≤ a 2 ^ 3 * (4 * den) :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
      exact le_of_mul_le_mul_right hmain (by omega)
    · rw [hD] at hden_sq h4den_gen hAden h4a0
      have hden_ge11 : 11 ≤ den := by
        by_contra hlt11
        have hle10 : den ≤ 10 := by omega
        have hsq100 : den ^ 2 ≤ 100 := by nlinarith only [hden_pos, hle10]
        linarith only [hden_sq, hsq100]
      have h4den : 5 * a 1 ^ 2 - 30 * a 1 * a 2 + 21 * a 2 ^ 2 = 4 * den := by
        linarith only [h4den_gen]
      have hlt81 : 100 * a 1 < 81 * a 2 := by
        by_contra hle
        have h1 : 0 ≤ (100 * a 1 - 81 * a 2) * (519 * a 2 - 100 * a 1) :=
          mul_nonneg (by omega) (by omega)
        have h2 :
            2000 * (4 * den) =
              -39 * a 2 ^ 2 - (100 * a 1 - 81 * a 2) * (519 * a 2 - 100 * a 1) := by
          linarith only [h4den]
        have hpos_sq : 0 < 39 * a 2 ^ 2 := by positivity
        linarith only [hden_pos, h1, h2, hpos_sq]
      have hquad : 50 * (5 * a 1 - 3 * a 2) * a 1 ≤ 44 * a 2 ^ 2 := by
        rcases le_or_gt (5 * a 1) (3 * a 2) with hle3 | hgt3
        · have hnonpos : 50 * (5 * a 1 - 3 * a 2) * a 1 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by omega) ha1.le
          have hnonneg : 0 ≤ 44 * a 2 ^ 2 := by positivity
          linarith only [hnonpos, hnonneg]
        · have h21 : 20 * (5 * a 1 - 3 * a 2) < 21 * a 2 := by omega
          have hmulA :
              20 * ((5 * a 1 - 3 * a 2) * (100 * a 1)) <
                20 * ((5 * a 1 - 3 * a 2) * (81 * a 2)) := by
            nlinarith only [hlt81, hgt3]
          have hmulB :
              20 * ((5 * a 1 - 3 * a 2) * (81 * a 2)) < 20 * (88 * a 2 ^ 2) := by
            nlinarith only [h21, ha2]
          linarith only [hmulA, hmulB]
      have hmain : (25 * A) * (4 * den) ≤ a 2 ^ 3 * (4 * den) := by
        calc
          (25 * A) * (4 * den)
            = 100 * (A * den) := by ring
          _ = 100 * ((3 - 1) * a 0 * a 1 * a 2) := by rw [hAden]
          _ = (50 * (4 * a 0) * a 1) * a 2 := by ring
          _ = (50 * (5 * a 1 - 3 * a 2) * a 1) * a 2 := by rw [h4a0]
          _ ≤ (44 * a 2 ^ 2) * a 2 := mul_le_mul_of_nonneg_right hquad ha2.le
          _ = a 2 ^ 3 * 44 := by ring
          _ ≤ a 2 ^ 3 * (4 * den) :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
      exact le_of_mul_le_mul_right hmain (by omega)

/-- Closeness ratio bound $R_4 \le 4 / 100$ in the special skew configuration $D_{31} = 5$ and
$D_{32} = 4$. -/
theorem lem7 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h31 : skew (k := 4) a b 2 0 = 5) (h32 : skew (k := 4) a b 2 1 = 4) :
    ratioFour A a ≤ 4 / 100 := by
  have h25 : (25 : ℝ) * (A : ℝ) ≤ (a 2 : ℝ) ^ 3 := by
    exact_mod_cast lem7_int h h31 h32
  have ha2 : (0 : ℝ) < a 2 := Int.cast_pos.mpr (h.one_le_a 2)
  rw [ratioFour_def, div_le_iff₀ (pow_pos ha2 3)]
  linarith

/-! ### Equal skews case D31 = D32 -/

private lemma lem8_int {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (heq : skew (k := 4) a b 2 0 = skew (k := 4) a b 2 1) :
    A * (A + a 2) = (A + a 0) * (A + a 1) ∧
      B * (B - b 2) = (B - b 0) * (B - b 1) ∧
      4 * A ≤ a 2 ^ 2 := by
  have hD_eq : a 2 * (b 1 - b 0) = b 2 * (a 1 - a 0) := by
    have h1 := skew_def (k := 4) a b 2 0
    have h2 := skew_def (k := 4) a b 2 1
    linarith
  have hdb : b 1 - b 0 ≠ 0 := (sub_pos.mpr (h.b_strictMono (by decide : (0 : Fin 3) < 1))).ne'
  have hABab : b 1 * b 0 * a 2 * A = a 1 * a 0 * b 2 * B := by
    apply mul_left_cancel₀ hdb
    calc
      (b 1 - b 0) * (b 1 * b 0 * a 2 * A)
        = b 1 * b 0 * (a 2 * (b 1 - b 0)) * A := by ring
      _ = b 1 * b 0 * (b 2 * (a 1 - a 0)) * A := by rw [hD_eq]
      _ = b 2 * (b 1 * b 0 * (a 1 - a 0)) * A := by ring
      _ = b 2 * (skew (k := 4) a b 1 0 * B) * A := by rw [← skew_mul_B h 1 0]
      _ = b 2 * B * (skew (k := 4) a b 1 0 * A) := by ring
      _ = b 2 * B * (a 1 * a 0 * (b 1 - b 0)) := by rw [skew_mul_A h 1 0]
      _ = (b 1 - b 0) * (a 1 * a 0 * b 2 * B) := by ring
  have hfac0 : b 0 * (A + a 0) = a 0 * B := by linear_combination -h.factor_eq 0
  have hfac1 : b 1 * (A + a 1) = a 1 * B := by linear_combination -h.factor_eq 1
  have hfac2 : b 2 * (A + a 2) = a 2 * B := by linear_combination -h.factor_eq 2
  have ha0 : 0 < a 0 := h.one_le_a 0
  have ha1 : 0 < a 1 := h.one_le_a 1
  have ha2 : 0 < a 2 := h.one_le_a 2
  have hB : 0 < B := h.one_le_B
  have hA_eq : A * (A + a 2) = (A + a 0) * (A + a 1) := by
    have hne : a 0 * a 1 * a 2 * B ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc
      (a 0 * a 1 * a 2 * B ^ 2) * (A * (A + a 2))
        = (a 0 * B) * (a 1 * B) * a 2 * A * (A + a 2) := by ring
      _ = (b 0 * (A + a 0)) * (b 1 * (A + a 1)) * a 2 * A * (A + a 2) := by
          rw [hfac0, hfac1]
      _ = (b 1 * b 0 * a 2 * A) * (A + a 0) * (A + a 1) * (A + a 2) := by ring
      _ = (a 1 * a 0 * b 2 * B) * (A + a 0) * (A + a 1) * (A + a 2) := by rw [hABab]
      _ = a 0 * a 1 * (b 2 * (A + a 2)) * B * (A + a 0) * (A + a 1) := by ring
      _ = a 0 * a 1 * (a 2 * B) * B * (A + a 0) * (A + a 1) := by rw [hfac2]
      _ = (a 0 * a 1 * a 2 * B ^ 2) * ((A + a 0) * (A + a 1)) := by ring
  have hsub0 : a 0 * (B - b 0) = b 0 * A := by linear_combination h.factor_eq 0
  have hsub1 : a 1 * (B - b 1) = b 1 * A := by linear_combination h.factor_eq 1
  have hsub2 : a 2 * (B - b 2) = b 2 * A := by linear_combination h.factor_eq 2
  have hb0 : 0 < b 0 := h.one_le_b 0
  have hb1 : 0 < b 1 := h.one_le_b 1
  have hb2 : 0 < b 2 := h.one_le_b 2
  have hA : 0 < A := h.one_le_A
  have hB_eq : B * (B - b 2) = (B - b 0) * (B - b 1) := by
    have hne : b 0 * b 1 * b 2 * A ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc
      (b 0 * b 1 * b 2 * A ^ 2) * (B * (B - b 2))
        = (b 1 * A) * (b 0 * A) * b 2 * B * (B - b 2) := by ring
      _ = (a 1 * (B - b 1)) * (a 0 * (B - b 0)) * b 2 * B * (B - b 2) := by
          rw [hsub1, hsub0]
      _ = (a 1 * a 0 * b 2 * B) * (B - b 0) * (B - b 1) * (B - b 2) := by ring
      _ = (b 1 * b 0 * a 2 * A) * (B - b 0) * (B - b 1) * (B - b 2) := by rw [← hABab]
      _ = b 1 * b 0 * (a 2 * (B - b 2)) * A * (B - b 0) * (B - b 1) := by ring
      _ = b 1 * b 0 * (b 2 * A) * A * (B - b 0) * (B - b 1) := by rw [hsub2]
      _ = (b 0 * b 1 * b 2 * A ^ 2) * ((B - b 0) * (B - b 1)) := by ring
  have hdiff : A * (a 2 - a 0 - a 1) = a 0 * a 1 := by linear_combination hA_eq
  have hdiff_ge : 1 ≤ a 2 - a 0 - a 1 := by nlinarith
  have h4A : 4 * A ≤ a 2 ^ 2 := by nlinarith [sq_nonneg (a 0 - a 1)]
  exact ⟨hA_eq, hB_eq, h4A⟩

/-- Quadratic factorization identities and superior upper bound $B \le A \le C^2 / 4$ when
$D_{31} = D_{32}$. -/
theorem lem8 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (heq : skew (k := 4) a b 2 0 = skew (k := 4) a b 2 1) :
    A * (A + a 2) = (A + a 0) * (A + a 1) ∧
      B * (B - b 2) = (B - b 0) * (B - b 1) ∧
      B ≤ A ∧ (A : ℝ) ≤ C ^ 2 / 4 := by
  rcases lem8_int h heq with ⟨hA_eq, hB_eq, h4A⟩
  refine ⟨hA_eq, hB_eq, h.B_le_A, ?_⟩
  have h4A_real : (4 : ℝ) * (A : ℝ) ≤ (a 2 : ℝ) ^ 2 := by exact_mod_cast h4A
  have ha2_nonneg : (0 : ℝ) ≤ a 2 := (Int.cast_pos.mpr (h.one_le_a 2)).le
  have hsq : (a 2 : ℝ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ ha2_nonneg (h.a_le_C 2) 2
  linarith

/-- Closeness ratio bound $R_4 \le 1 / 24$ when $D_{31} = D_{32}$. -/
theorem ratioFour_le_of_skew_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (heq : skew (k := 4) a b 2 0 = skew (k := 4) a b 2 1) :
    ratioFour A a ≤ 1 / 24 := by
  rcases lem8_int h heq with ⟨hA_eq, _, h4A⟩
  have ha0 : 0 < a 0 := h.one_le_a 0
  have ha1 : 0 < a 1 := h.one_le_a 1
  have ha2 : 0 < a 2 := h.one_le_a 2
  have hA : 0 < A := h.one_le_A
  have hdiff : A * (a 2 - a 0 - a 1) = a 0 * a 1 := by linear_combination hA_eq
  have hdiff_ge : 1 ≤ a 2 - a 0 - a 1 := by nlinarith
  have hb0 : 1 ≤ b 0 := h.one_le_b 0
  have hb01 : b 0 < b 1 := h.b_strictMono (by decide : (0 : Fin 3) < 1)
  have hba0 : b 0 < a 0 := lem1_lt h 0
  have hba1 : b 1 < a 1 := lem1_lt h 1
  have ha2_ge : 6 ≤ a 2 := by omega
  have h24A : 24 * A ≤ a 2 ^ 3 := by
    calc
      24 * A = 6 * (4 * A) := by ring
      _ ≤ a 2 * (4 * A) := mul_le_mul_of_nonneg_right ha2_ge (by omega)
      _ ≤ a 2 * a 2 ^ 2 := mul_le_mul_of_nonneg_left h4A ha2.le
      _ = a 2 ^ 3 := by ring
  have h24A_real : (24 : ℝ) * (A : ℝ) ≤ (a 2 : ℝ) ^ 3 := by exact_mod_cast h24A
  have ha2_real : (0 : ℝ) < a 2 := Int.cast_pos.mpr ha2
  rw [ratioFour_def, div_le_iff₀ (pow_pos ha2_real 3)]
  linarith

end Papers.arxiv_2508_02818

end
