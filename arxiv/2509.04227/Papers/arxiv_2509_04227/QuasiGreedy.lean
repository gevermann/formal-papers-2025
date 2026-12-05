module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.DoubleBase

/-!
# Quasi-Greedy and Quasi-Lazy Double-Base Expansions

This module develops the quasi-greedy and quasi-lazy $(q_0, q_1)$-expansion algorithms, their
orbit conjugation and bit-complement duality, evaluation identities on $[0, 1 / (q_1 - 1)]$ in the
overlap regime $q_1 \le q_0 / (q_0 - 1)$, and their extremal lexicographic characterizations.

## Main declarations

- `quasiGreedyStep`, `quasiGreedyOrbit`,
  `quasiGreedy`, `quasiGreedyBase`.
- `quasiLazyStep`, `quasiLazyOrbit`,
  `quasiLazy`, `quasiLazyBase`.
- `quasiLazy_eq_sub_quasiGreedy`,
  `quasiLazyBase_eq_sub_quasiGreedyBase`.
- `doubleBaseEval_quasiGreedy`,
  `doubleBaseEval_quasiLazy`,
  `doubleBaseSet_eq_Icc`.
- `isGreatest_quasiGreedy`, `isLeast_quasiLazy`.

## Source correspondence

- Source file: `uniquehd.tex`
  - Section 1 & Section 2 (pp. 2--8): `quasiGreedy`, `quasiLazy`, `quasiGreedyBase`,
    `quasiLazyBase`, `doubleBaseSet_eq_Icc`, `isGreatest_quasiGreedy`, `isLeast_quasiLazy`.
-/

@[expose] public section

open Set Filter Topology SymbolicDynamics.FullShift

namespace Papers.arxiv_2509_04227

/-- Single-step map of the quasi-greedy algorithm on $\mathbb{R}$. -/
noncomputable def quasiGreedyStep (q₀ q₁ x : ℝ) : ℝ :=
  by classical exact expandingBranch q₀ q₁ (if 1 / q₁ < x then 1 else 0) x

theorem quasiGreedyStep_def (q₀ q₁ x : ℝ) :
    quasiGreedyStep q₀ q₁ x =
      by classical exact expandingBranch q₀ q₁ (if 1 / q₁ < x then 1 else 0) x := rfl

/-- Orbit $n \mapsto T_{\mathrm{qg}}^n(x)$ of the quasi-greedy map. -/
noncomputable def quasiGreedyOrbit (q₀ q₁ x : ℝ) (n : ℕ) : ℝ :=
  (quasiGreedyStep q₀ q₁)^[n] x

theorem quasiGreedyOrbit_def (q₀ q₁ x : ℝ) (n : ℕ) :
    quasiGreedyOrbit q₀ q₁ x n = (quasiGreedyStep q₀ q₁)^[n] x := rfl

@[simp, grind =]
theorem quasiGreedyOrbit_zero (q₀ q₁ x : ℝ) : quasiGreedyOrbit q₀ q₁ x 0 = x := rfl

/-- Quasi-greedy $(q_0, q_1)$-expansion of $x$, choosing digit $1$ iff the current orbit point
strictly exceeds $1 / q_1$. -/
noncomputable def quasiGreedy (q₀ q₁ x : ℝ) (n : ℕ) : Fin 2 :=
  by classical exact if 1 / q₁ < quasiGreedyOrbit q₀ q₁ x n then 1 else 0

theorem quasiGreedy_def (q₀ q₁ x : ℝ) (n : ℕ) :
    quasiGreedy q₀ q₁ x n =
      by classical exact if 1 / q₁ < quasiGreedyOrbit q₀ q₁ x n then 1 else 0 := rfl

theorem quasiGreedyOrbit_succ (q₀ q₁ x : ℝ) (n : ℕ) :
    quasiGreedyOrbit q₀ q₁ x (n + 1) =
      expandingBranch q₀ q₁ (quasiGreedy q₀ q₁ x n) (quasiGreedyOrbit q₀ q₁ x n) := by
  classical
  rw [quasiGreedyOrbit_def, Function.iterate_succ_apply', quasiGreedyStep_def, quasiGreedy_def,
    quasiGreedyOrbit_def]

@[simp, grind =]
theorem shift_quasiGreedy (q₀ q₁ x : ℝ) (k : ℕ) :
    shift k (quasiGreedy q₀ q₁ x) = quasiGreedy q₀ q₁ (quasiGreedyOrbit q₀ q₁ x k) := by
  classical
  ext1 n
  simp only [shift_apply, quasiGreedy_def, quasiGreedyOrbit_def, Nat.add_comm k n,
    Function.iterate_add_apply]
  congr 1

/-- Canonical quasi-greedy expansion $\mathbf{a}_{q_0, q_1}$ of $1 / q_1$. -/
noncomputable def quasiGreedyBase (q₀ q₁ : ℝ) : ℕ → Fin 2 :=
  quasiGreedy q₀ q₁ (1 / q₁)

theorem quasiGreedyBase_def (q₀ q₁ : ℝ) :
    quasiGreedyBase q₀ q₁ = quasiGreedy q₀ q₁ (1 / q₁) := rfl

/-- Single-step map of the quasi-lazy algorithm on $\mathbb{R}$. -/
noncomputable def quasiLazyStep (q₀ q₁ x : ℝ) : ℝ :=
  by classical exact expandingBranch q₀ q₁ (if x < 1 / (q₀ * (q₁ - 1)) then 0 else 1) x

theorem quasiLazyStep_def (q₀ q₁ x : ℝ) :
    quasiLazyStep q₀ q₁ x =
      by classical exact expandingBranch q₀ q₁ (if x < 1 / (q₀ * (q₁ - 1)) then 0 else 1) x := rfl

/-- Orbit $n \mapsto T_{\mathrm{ql}}^n(x)$ of the quasi-lazy map. -/
noncomputable def quasiLazyOrbit (q₀ q₁ x : ℝ) (n : ℕ) : ℝ :=
  (quasiLazyStep q₀ q₁)^[n] x

theorem quasiLazyOrbit_def (q₀ q₁ x : ℝ) (n : ℕ) :
    quasiLazyOrbit q₀ q₁ x n = (quasiLazyStep q₀ q₁)^[n] x := rfl

@[simp, grind =]
theorem quasiLazyOrbit_zero (q₀ q₁ x : ℝ) : quasiLazyOrbit q₀ q₁ x 0 = x := rfl

/-- Quasi-lazy $(q_0, q_1)$-expansion of $x$, choosing digit $0$ iff the current orbit point is
strictly below $1 / (q_0 (q_1 - 1))$. -/
noncomputable def quasiLazy (q₀ q₁ x : ℝ) (n : ℕ) : Fin 2 :=
  by classical exact if quasiLazyOrbit q₀ q₁ x n < 1 / (q₀ * (q₁ - 1)) then 0 else 1

theorem quasiLazy_def (q₀ q₁ x : ℝ) (n : ℕ) :
    quasiLazy q₀ q₁ x n =
      by classical exact if quasiLazyOrbit q₀ q₁ x n < 1 / (q₀ * (q₁ - 1)) then 0 else 1 := rfl

theorem quasiLazyOrbit_succ (q₀ q₁ x : ℝ) (n : ℕ) :
    quasiLazyOrbit q₀ q₁ x (n + 1) =
      expandingBranch q₀ q₁ (quasiLazy q₀ q₁ x n) (quasiLazyOrbit q₀ q₁ x n) := by
  classical
  rw [quasiLazyOrbit_def, Function.iterate_succ_apply', quasiLazyStep_def, quasiLazy_def,
    quasiLazyOrbit_def]

@[simp, grind =]
theorem shift_quasiLazy (q₀ q₁ x : ℝ) (k : ℕ) :
    shift k (quasiLazy q₀ q₁ x) = quasiLazy q₀ q₁ (quasiLazyOrbit q₀ q₁ x k) := by
  classical
  ext1 n
  simp only [shift_apply, quasiLazy_def, quasiLazyOrbit_def, Nat.add_comm k n,
    Function.iterate_add_apply]
  congr 1

/-- Canonical quasi-lazy expansion $\mathbf{b}_{q_0, q_1}$ of $1 / (q_0 (q_1 - 1))$. -/
noncomputable def quasiLazyBase (q₀ q₁ : ℝ) : ℕ → Fin 2 :=
  quasiLazy q₀ q₁ (1 / (q₀ * (q₁ - 1)))

theorem quasiLazyBase_def (q₀ q₁ : ℝ) :
    quasiLazyBase q₀ q₁ = quasiLazy q₀ q₁ (1 / (q₀ * (q₁ - 1))) := rfl

private lemma lt_threshold_iff_dual {q₀ q₁ y : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    y < 1 / (q₀ * (q₁ - 1)) ↔ 1 / q₀ < (1 - (q₁ - 1) * y) / (q₀ - 1) := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  rw [lt_div_iff₀ (mul_pos hq₀_pos hq₁_sub), div_lt_div_iff₀ hq₀_pos hq₀_sub]
  constructor <;> intro h <;> nlinarith

/-- Orbit conjugation between `quasiLazyOrbit q₀ q₁` and `quasiGreedyOrbit q₁ q₀`. -/
theorem quasiLazyOrbit_eq_sub_quasiGreedyOrbit {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (n : ℕ) :
    (1 - (q₁ - 1) * quasiLazyOrbit q₀ q₁ x n) / (q₀ - 1) =
      quasiGreedyOrbit q₁ q₀ ((1 - (q₁ - 1) * x) / (q₀ - 1)) n := by
  have hq₀_sub : (q₀ - 1) ≠ 0 := (sub_pos.mpr hq₀).ne'
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    rw [quasiLazyOrbit_succ, quasiGreedyOrbit_succ, ← ih, quasiLazy_def, quasiGreedy_def, ← ih]
    by_cases hlt : quasiLazyOrbit q₀ q₁ x n < 1 / (q₀ * (q₁ - 1))
    · have hgt : 1 / q₀ < (1 - (q₁ - 1) * quasiLazyOrbit q₀ q₁ x n) / (q₀ - 1) :=
        (lt_threshold_iff_dual hq₀ hq₁).mp hlt
      simp only [hlt, ↓reduceIte, hgt, expandingBranch_zero, expandingBranch_one]
      field_simp
      ring
    · have hle : ¬ (1 / q₀ < (1 - (q₁ - 1) * quasiLazyOrbit q₀ q₁ x n) / (q₀ - 1)) :=
        mt (lt_threshold_iff_dual hq₀ hq₁).mpr hlt
      simp only [hlt, ↓reduceIte, hle, expandingBranch_one, expandingBranch_zero]
      field_simp
      ring

/-- Bit-complement duality between `quasiLazy` and `quasiGreedy`. -/
theorem quasiLazy_eq_sub_quasiGreedy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (n : ℕ) :
    quasiLazy q₀ q₁ x n = 1 - quasiGreedy q₁ q₀ ((1 - (q₁ - 1) * x) / (q₀ - 1)) n := by
  classical
  rw [quasiLazy_def, quasiGreedy_def, ← quasiLazyOrbit_eq_sub_quasiGreedyOrbit hq₀ hq₁ n]
  by_cases hlt : quasiLazyOrbit q₀ q₁ x n < 1 / (q₀ * (q₁ - 1))
  · have hgt := (lt_threshold_iff_dual hq₀ hq₁).mp hlt
    simp only [hlt, ↓reduceIte, hgt]
    rfl
  · have hle := mt (lt_threshold_iff_dual hq₀ hq₁).mpr hlt
    simp only [hlt, ↓reduceIte, hle]
    rfl

/-- Bit-complement duality $\mathbf{b}_{q_0, q_1} = 1 - \mathbf{a}_{q_1, q_0}$. -/
theorem quasiLazyBase_eq_sub_quasiGreedyBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (n : ℕ) :
    quasiLazyBase q₀ q₁ n = 1 - quasiGreedyBase q₁ q₀ n := by
  have hq₀_pos : q₀ ≠ 0 := (zero_lt_one.trans hq₀).ne'
  have hq₀_sub : q₀ - 1 ≠ 0 := (sub_pos.mpr hq₀).ne'
  have hq₁_sub : q₁ - 1 ≠ 0 := (sub_pos.mpr hq₁).ne'
  rw [quasiLazyBase_def, quasiLazy_eq_sub_quasiGreedy hq₀ hq₁ n, quasiGreedyBase_def]
  congr 2
  field_simp

/-- Initial digit $\mathbf{a}_{q_0, q_1}(0) = 0$. -/
@[simp, grind =]
theorem quasiGreedyBase_zero (q₀ q₁ : ℝ) : quasiGreedyBase q₀ q₁ 0 = 0 := by
  classical
  simp [quasiGreedyBase_def, quasiGreedy_def]

/-- Second digit $\mathbf{a}_{q_0, q_1}(1) = 1$ for $1 < q_0$ and $1 < q_1$. -/
@[simp, grind =]
theorem quasiGreedyBase_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    quasiGreedyBase q₀ q₁ 1 = 1 := by
  classical
  have h1 : quasiGreedyOrbit q₀ q₁ (1 / q₁) 1 = q₀ * (1 / q₁) := by
    simp [quasiGreedyOrbit_succ, quasiGreedy_def]
  have hlt : 1 / q₁ < q₀ * (1 / q₁) := lt_mul_of_one_lt_left (by positivity) hq₀
  rw [quasiGreedyBase_def, quasiGreedy_def, h1]
  simp only [hlt, ↓reduceIte]

/-- Initial digit $\mathbf{b}_{q_0, q_1}(0) = 1$ for $1 < q_0, 1 < q_1$. -/
@[simp, grind =]
theorem quasiLazyBase_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    quasiLazyBase q₀ q₁ 0 = 1 := by
  rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ 0, quasiGreedyBase_zero, sub_zero]

/-- Second digit $\mathbf{b}_{q_0, q_1}(1) = 0$ for $1 < q_0, 1 < q_1$. -/
@[simp, grind =]
theorem quasiLazyBase_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    quasiLazyBase q₀ q₁ 1 = 0 := by
  rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ 1, quasiGreedyBase_one hq₁ hq₀, sub_self]

/-- Invariance of $(0, 1 / (q_1 - 1)]$ under `quasiGreedyOrbit` in the overlap regime. -/
theorem quasiGreedyOrbit_mem_Ioc {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Ioc 0 (1 / (q₁ - 1))) (n : ℕ) :
    quasiGreedyOrbit q₀ q₁ x n ∈ Ioc 0 (1 / (q₁ - 1)) := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have hover : q₀ * q₁ ≤ q₀ + q₁ := (base_overlap_iff hq₀).mp hq
  induction n with
  | zero => exact hx
  | succ n ih =>
    classical
    rw [quasiGreedyOrbit_succ, quasiGreedy_def]
    by_cases hgt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ x n
    · simp only [hgt, ↓reduceIte, expandingBranch_one]
      refine ⟨?_, ?_⟩
      · rw [one_div] at hgt
        have h1 : 1 < q₁ * quasiGreedyOrbit q₀ q₁ x n := (inv_lt_iff_one_lt_mul₀' hq₁_pos).mp hgt
        linarith
      · have hle : q₁ * quasiGreedyOrbit q₀ q₁ x n ≤ q₁ * (1 / (q₁ - 1)) :=
          mul_le_mul_of_nonneg_left ih.2 hq₁_pos.le
        have hcalc : q₁ * (1 / (q₁ - 1)) - 1 = 1 / (q₁ - 1) := by field_simp; ring
        linarith
    · simp only [hgt, ↓reduceIte, expandingBranch_zero]
      have hle_inv : quasiGreedyOrbit q₀ q₁ x n ≤ 1 / q₁ := not_lt.mp hgt
      refine ⟨mul_pos hq₀_pos ih.1, ?_⟩
      calc q₀ * quasiGreedyOrbit q₀ q₁ x n
          ≤ q₀ * (1 / q₁) := mul_le_mul_of_nonneg_left hle_inv hq₀_pos.le
        _ ≤ 1 / (q₁ - 1) := by
            rw [mul_one_div, div_le_div_iff₀ hq₁_pos hq₁_sub]
            nlinarith

lemma wordEval_add_orbit_quasiGreedy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (n : ℕ) :
    doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin n ↦ quasiGreedy q₀ q₁ x i)) +
      PiNat.wordWeight (baseInv q₀ q₁) (List.ofFn (fun i : Fin n ↦ quasiGreedy q₀ q₁ x i)) *
        quasiGreedyOrbit q₀ q₁ x n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i.castSucc) =
        List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i := rfl
    rw [List.ofFn_succ', List.concat_eq_append, doubleBaseWordEval_append, PiNat.wordWeight_append,
      hcast, Fin.val_last, quasiGreedyOrbit_succ]
    simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, add_zero, PiNat.wordWeight_cons,
      PiNat.wordWeight_nil, mul_one, baseInv_def, expandingBranch_def]
    have hb : baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n) ≠ 0 :=
      (baseVal_pos (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) _).ne'
    have hstep :
        ((quasiGreedy q₀ q₁ x n).val : ℝ) / baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n) +
          (baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n))⁻¹ *
            (baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n) * quasiGreedyOrbit q₀ q₁ x n -
              ((quasiGreedy q₀ q₁ x n).val : ℝ)) =
          quasiGreedyOrbit q₀ q₁ x n := by
      field_simp
      ring
    calc doubleBaseWordEval q₀ q₁ (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) +
            PiNat.wordWeight (baseInv q₀ q₁) (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) *
              (((quasiGreedy q₀ q₁ x n).val : ℝ) / baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n)) +
          PiNat.wordWeight (baseInv q₀ q₁) (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) *
            (baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n))⁻¹ *
            (baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n) * quasiGreedyOrbit q₀ q₁ x n -
              ((quasiGreedy q₀ q₁ x n).val : ℝ))
        = doubleBaseWordEval q₀ q₁ (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) +
            PiNat.wordWeight (baseInv q₀ q₁) (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) *
              (((quasiGreedy q₀ q₁ x n).val : ℝ) / baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n) +
                (baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n))⁻¹ *
                  (baseVal q₀ q₁ (quasiGreedy q₀ q₁ x n) * quasiGreedyOrbit q₀ q₁ x n -
                    ((quasiGreedy q₀ q₁ x n).val : ℝ))) := by ring
      _ = x := by rw [hstep, ih]

/-- Evaluation identity $\pi_{q_0, q_1}(\mathrm{quasiGreedy}(x)) = x$ on $[0, 1 / (q_1 - 1)]$ in
the overlap regime $q_1 \le q_0 / (q_0 - 1)$. -/
theorem doubleBaseEval_quasiGreedy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Icc 0 (1 / (q₁ - 1))) :
    doubleBaseEval q₀ q₁ (quasiGreedy q₀ q₁ x) = x := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · have h0 : quasiGreedy q₀ q₁ 0 = fun _ ↦ 0 := by
      ext1 n
      have horb : ∀ k, quasiGreedyOrbit q₀ q₁ 0 k = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          classical
          have hnot : ¬ (1 / q₁ < 0) := not_lt.mpr (by positivity)
          rw [quasiGreedyOrbit_succ, quasiGreedy_def, ih]
          simp only [hnot, ↓reduceIte, expandingBranch_zero, mul_zero]
      classical
      have hnot : ¬ (1 / q₁ < 0) := not_lt.mpr (by positivity)
      rw [quasiGreedy_def, horb n]
      simp only [hnot, ↓reduceIte]
    rw [h0, doubleBaseEval_const_zero]
  · set r := max q₀⁻¹ q₁⁻¹
    have hr0 : 0 ≤ r := le_trans (inv_nonneg.mpr (zero_lt_one.trans hq₀).le) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ hq₀) (inv_lt_one_of_one_lt₀ hq₁)
    have hdiff : ∀ n : ℕ, |doubleBaseEval q₀ q₁ (quasiGreedy q₀ q₁ x) - x| ≤
        r ^ n * (1 / (q₁ - 1)) := by
      intro n
      have horb := quasiGreedyOrbit_mem_Ioc hq₀ hq₁ hq ⟨hx_pos, hx.2⟩ n
      have hlhs := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ (quasiGreedy q₀ q₁ x) n
      have hrhs := wordEval_add_orbit_quasiGreedy hq₀ hq₁ (x := x) n
      have hsub_eq : doubleBaseEval q₀ q₁ (quasiGreedy q₀ q₁ x) - x =
          PiNat.wordWeight (baseInv q₀ q₁) (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) *
            (doubleBaseEval q₀ q₁ (shift n (quasiGreedy q₀ q₁ x)) -
              quasiGreedyOrbit q₀ q₁ x n) := by
        linarith
      rw [hsub_eq, abs_mul,
        abs_of_nonneg (PiNat.wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _)]
      have hw_le : PiNat.wordWeight (baseInv q₀ q₁)
          (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i) ≤ r ^ n := by
        calc PiNat.wordWeight (baseInv q₀ q₁)
              (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i)
            ≤ (Finset.univ.sup' Finset.univ_nonempty (baseInv q₀ q₁)) ^ n := by
              simpa using PiNat.wordWeight_le_pow_sup (fun i ↦ (baseInv_pos hq₀ hq₁ i).le)
                (List.ofFn fun i : Fin n ↦ quasiGreedy q₀ q₁ x i)
          _ ≤ r ^ n := pow_le_pow_left₀
              ((baseInv_pos hq₀ hq₁ 0).le.trans (Finset.le_sup' _ (Finset.mem_univ 0)))
              ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ baseInv_le_max q₀ q₁ i) n
      have hsub_le : |doubleBaseEval q₀ q₁ (shift n (quasiGreedy q₀ q₁ x)) -
          quasiGreedyOrbit q₀ q₁ x n| ≤ 1 / (q₁ - 1) := by
        refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
        · linarith [doubleBaseEval_le hq₀ hq₁ (shift n (quasiGreedy q₀ q₁ x)), horb.1]
        · linarith [doubleBaseEval_nonneg hq₀ hq₁ (shift n (quasiGreedy q₀ q₁ x)), horb.2]
      exact mul_le_mul hw_le hsub_le (abs_nonneg _) (pow_nonneg hr0 n)
    have htend : Tendsto (fun n : ℕ ↦ r ^ n * (1 / (q₁ - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1 / (q₁ - 1))
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiff) (abs_nonneg _)))

/-- Exact evaluation $\pi_{q_0, q_1}(\mathbf{a}_{q_0, q_1}) = 1 / q_1$ for
$q_1 \le q_0 / (q_0 - 1)$. -/
theorem doubleBaseEval_quasiGreedyBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    doubleBaseEval q₀ q₁ (quasiGreedyBase q₀ q₁) = 1 / q₁ := by
  refine doubleBaseEval_quasiGreedy hq₀ hq₁ hq ⟨by positivity, ?_⟩
  exact one_div_le_one_div_of_le (sub_pos.mpr hq₁) (by linarith)

/-- In the overlap regime $q_1 \le q_0 / (q_0 - 1)$, $I_{q_0, q_1} = [0, 1 / (q_1 - 1)]$. -/
theorem doubleBaseSet_eq_Icc {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    doubleBaseSet q₀ q₁ = Icc 0 (1 / (q₁ - 1)) := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨quasiGreedy q₀ q₁ y, doubleBaseEval_quasiGreedy hq₀ hq₁ hq hy⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨doubleBaseEval_nonneg hq₀ hq₁ x, doubleBaseEval_le hq₀ hq₁ x⟩

/-- `quasiGreedy q₀ q₁ x` never ends in $0^\infty$ for $x \in (0, 1 / (q_1 - 1)]$. -/
theorem not_eventuallyZero_quasiGreedy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Ioc 0 (1 / (q₁ - 1))) :
    ¬ EventuallyZero (quasiGreedy q₀ q₁ x) := by
  rintro ⟨N, hN⟩
  set y := quasiGreedyOrbit q₀ q₁ x N
  have hy : y ∈ Ioc 0 (1 / (q₁ - 1)) := quasiGreedyOrbit_mem_Ioc hq₀ hq₁ hq hx N
  have hpow : ∀ k : ℕ, quasiGreedyOrbit q₀ q₁ x (N + k) = q₀ ^ k * y := by
    intro k
    induction k with
    | zero => simp [y]
    | succ k ih =>
      rw [Nat.add_succ, quasiGreedyOrbit_succ, hN (N + k) (Nat.le_add_right N k),
        expandingBranch_zero, ih, pow_succ', mul_assoc]
  have hub : ∀ k : ℕ, q₀ ^ k * y ≤ 1 / (q₁ - 1) := fun k ↦ by
    rw [← hpow k]
    exact (quasiGreedyOrbit_mem_Ioc hq₀ hq₁ hq hx (N + k)).2
  have htend : Tendsto (fun k : ℕ ↦ q₀ ^ k * y) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq₀).atTop_mul_const hy.1
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (1 / (q₁ - 1))).exists
  exact (hub k).not_gt hk

/-- `quasiGreedyBase q₀ q₁` never ends in $0^\infty$ for $q_1 \le q_0 / (q_0 - 1)$. -/
theorem not_eventuallyZero_quasiGreedyBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    ¬ EventuallyZero (quasiGreedyBase q₀ q₁) :=
  not_eventuallyZero_quasiGreedy hq₀ hq₁ hq
    ⟨by positivity, one_div_le_one_div_of_le (sub_pos.mpr hq₁) (by linarith)⟩

/-- Any sequence `u` not ending in $0^\infty$ with $\pi_{q_0, q_1}(u) = x$ is lexicographically
at most `quasiGreedy q₀ q₁ x`. -/
theorem toLex_le_quasiGreedy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u : ℕ → Fin 2} (hu_eval : doubleBaseEval q₀ q₁ u = x) (hu_nz : ¬ EventuallyZero u) :
    toLex u ≤ toLex (quasiGreedy q₀ q₁ x) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hpref, hk⟩ : ∃ k : ℕ, (∀ j < k, quasiGreedy q₀ q₁ x j = u j) ∧
      quasiGreedy q₀ q₁ x k < u k := hlt
  have hqk0 : quasiGreedy q₀ q₁ x k = 0 := by omega
  have huk1 : u k = 1 := by omega
  have hw_eq : (List.ofFn fun i : Fin k ↦ u i) =
      List.ofFn fun i : Fin k ↦ quasiGreedy q₀ q₁ x i :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.getElem_ofFn]
      exact (hpref i (by simpa using hi)).symm
  have hshift_eq : doubleBaseEval q₀ q₁ (shift k u) = quasiGreedyOrbit q₀ q₁ x k := by
    have h1 := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ u k
    rw [hu_eval, hw_eq] at h1
    have h2 := wordEval_add_orbit_quasiGreedy hq₀ hq₁ (x := x) k
    have hw_pos : 0 < PiNat.wordWeight (baseInv q₀ q₁)
        (List.ofFn fun i : Fin k ↦ quasiGreedy q₀ q₁ x i) :=
      PiNat.wordWeight_pos (baseInv_pos hq₀ hq₁) _
    nlinarith
  have horb_le : quasiGreedyOrbit q₀ q₁ x k ≤ 1 / q₁ := by
    classical
    by_contra hgt
    rw [not_le] at hgt
    have h1 : quasiGreedy q₀ q₁ x k = 1 := by
      rw [quasiGreedy_def]
      simp only [hgt, ↓reduceIte]
    rw [hqk0] at h1
    exact absurd h1 (by decide)
  have hstep_u : doubleBaseEval q₀ q₁ (shift k u) =
      (1 + doubleBaseEval q₀ q₁ (shift (k + 1) u)) / q₁ := by
    have hsh : shift 1 (shift k u) = shift (k + 1) u := by
      ext1 m; simp [shift_apply, Nat.add_assoc, Nat.add_comm 1 m]
    rw [doubleBaseEval_eq_step hq₀ hq₁ (shift k u), hsh]
    have hk0 : shift k u 0 = 1 := by simpa [shift_apply] using huk1
    rw [hk0, Fin.val_one, Nat.cast_one, baseVal_one]
  have htail_zero : doubleBaseEval q₀ q₁ (shift (k + 1) u) = 0 := by
    have hnn := doubleBaseEval_nonneg hq₀ hq₁ (shift (k + 1) u)
    have hle : (1 + doubleBaseEval q₀ q₁ (shift (k + 1) u)) / q₁ ≤ 1 / q₁ := by
      linarith [hshift_eq, hstep_u, horb_le]
    rw [div_le_div_iff_of_pos_right (zero_lt_one.trans hq₁)] at hle
    linarith
  have hconst0 := (doubleBaseEval_eq_zero_iff hq₀ hq₁).mp htail_zero
  exact hu_nz ((eventuallyZero_shift_iff (k := k + 1)).mp ⟨0, fun m _ ↦ congrFun hconst0 m⟩)

/-- `toLex (quasiGreedy q₀ q₁ x)` is the lexicographically greatest expansion of `x` not ending in
$0^\infty$ for $x \in (0, 1 / (q_1 - 1)]$. -/
theorem isGreatest_quasiGreedy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Ioc 0 (1 / (q₁ - 1))) :
    IsGreatest (toLex '' {u : ℕ → Fin 2 | doubleBaseEval q₀ q₁ u = x ∧ ¬ EventuallyZero u})
      (toLex (quasiGreedy q₀ q₁ x)) := by
  refine ⟨⟨quasiGreedy q₀ q₁ x, ⟨doubleBaseEval_quasiGreedy hq₀ hq₁ hq ⟨hx.1.le, hx.2⟩,
      not_eventuallyZero_quasiGreedy hq₀ hq₁ hq hx⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, ⟨hu_eval, hu_nz⟩, rfl⟩
  exact toLex_le_quasiGreedy hq₀ hq₁ hu_eval hu_nz

/-- Evaluation identity $\pi_{q_0, q_1}(\mathrm{quasiLazy}(x)) = x$ on $[0, 1 / (q_1 - 1)]$. -/
theorem doubleBaseEval_quasiLazy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Icc 0 (1 / (q₁ - 1))) :
    doubleBaseEval q₀ q₁ (quasiLazy q₀ q₁ x) = x := by
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  set y := (1 - (q₁ - 1) * x) / (q₀ - 1)
  have hy : y ∈ Icc 0 (1 / (q₀ - 1)) := by
    refine ⟨div_nonneg ?_ hq₀_sub.le, div_le_div_of_nonneg_right ?_ hq₀_sub.le⟩
    · have hmul : (q₁ - 1) * x ≤ 1 := by
        calc (q₁ - 1) * x ≤ (q₁ - 1) * (1 / (q₁ - 1)) := mul_le_mul_of_nonneg_left hx.2 hq₁_sub.le
          _ = 1 := mul_one_div_cancel hq₁_sub.ne'
      linarith
    · linarith [mul_nonneg hq₁_sub.le hx.1]
  have hcomp : (fun n ↦ 1 - quasiLazy q₀ q₁ x n) = quasiGreedy q₁ q₀ y := by
    ext1 n
    have h := quasiLazy_eq_sub_quasiGreedy hq₀ hq₁ (x := x) n
    dsimp [y] at h ⊢
    omega
  have hd := doubleBaseEval_sub_one hq₀ hq₁ (quasiLazy q₀ q₁ x)
  rw [hcomp, doubleBaseEval_quasiGreedy hq₁ hq₀
    ((base_overlap_iff hq₁).mpr (by linarith [(base_overlap_iff hq₀).mp hq])) hy] at hd
  dsimp [y] at hd
  field_simp at hd
  exact (mul_left_cancel₀ hq₁_sub.ne' (by linarith)).symm

/-- Exact evaluation $\pi_{q_0, q_1}(\mathbf{b}_{q_0, q_1}) = 1 / (q_0 (q_1 - 1))$ for
$q_1 \le q_0 / (q_0 - 1)$. -/
theorem doubleBaseEval_quasiLazyBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    doubleBaseEval q₀ q₁ (quasiLazyBase q₀ q₁) = 1 / (q₀ * (q₁ - 1)) := by
  refine doubleBaseEval_quasiLazy hq₀ hq₁ hq ⟨by positivity, ?_⟩
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  exact one_div_le_one_div_of_le hq₁_sub (le_mul_of_one_le_left hq₁_sub.le hq₀.le)

/-- `quasiLazy q₀ q₁ x` never ends in $1^\infty$ for $x \in [0, 1 / (q_1 - 1))$. -/
theorem not_eventuallyOne_quasiLazy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Ico 0 (1 / (q₁ - 1))) :
    ¬ EventuallyOne (quasiLazy q₀ q₁ x) := by
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  set y := (1 - (q₁ - 1) * x) / (q₀ - 1)
  have hy : y ∈ Ioc 0 (1 / (q₀ - 1)) := by
    refine ⟨div_pos ?_ hq₀_sub, div_le_div_of_nonneg_right ?_ hq₀_sub.le⟩
    · have hmul : (q₁ - 1) * x < 1 := by
        calc (q₁ - 1) * x < (q₁ - 1) * (1 / (q₁ - 1)) := mul_lt_mul_of_pos_left hx.2 hq₁_sub
          _ = 1 := mul_one_div_cancel hq₁_sub.ne'
      linarith
    · linarith [mul_nonneg hq₁_sub.le hx.1]
  rw [← eventuallyZero_one_sub_iff]
  have hcomp : (fun n ↦ 1 - quasiLazy q₀ q₁ x n) = quasiGreedy q₁ q₀ y := by
    ext1 n
    have h := quasiLazy_eq_sub_quasiGreedy hq₀ hq₁ (x := x) n
    dsimp [y] at h ⊢
    omega
  rw [hcomp]
  exact not_eventuallyZero_quasiGreedy hq₁ hq₀
    ((base_overlap_iff hq₁).mpr (by linarith [(base_overlap_iff hq₀).mp hq])) hy

/-- `toLex (quasiLazy q₀ q₁ x)` is the lexicographically least expansion of `x` not ending in
$1^\infty$ for $x \in [0, 1 / (q_1 - 1))$. -/
theorem isLeast_quasiLazy {q₀ q₁ x : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hx : x ∈ Ico 0 (1 / (q₁ - 1))) :
    IsLeast (toLex '' {u : ℕ → Fin 2 | doubleBaseEval q₀ q₁ u = x ∧ ¬ EventuallyOne u})
      (toLex (quasiLazy q₀ q₁ x)) := by
  refine ⟨⟨quasiLazy q₀ q₁ x, ⟨doubleBaseEval_quasiLazy hq₀ hq₁ hq ⟨hx.1, hx.2.le⟩,
      not_eventuallyOne_quasiLazy hq₀ hq₁ hq hx⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, ⟨hu_eval, hu_n1⟩, rfl⟩
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  set y := (1 - (q₁ - 1) * x) / (q₀ - 1)
  have hy : y ∈ Ioc 0 (1 / (q₀ - 1)) := by
    refine ⟨div_pos ?_ hq₀_sub, div_le_div_of_nonneg_right ?_ hq₀_sub.le⟩
    · have hmul : (q₁ - 1) * x < 1 := by
        calc (q₁ - 1) * x < (q₁ - 1) * (1 / (q₁ - 1)) := mul_lt_mul_of_pos_left hx.2 hq₁_sub
          _ = 1 := mul_one_div_cancel hq₁_sub.ne'
      linarith
    · linarith [mul_nonneg hq₁_sub.le hx.1]
  rw [← toLex_one_sub_le_iff]
  have hcomp : (fun n ↦ 1 - quasiLazy q₀ q₁ x n) = quasiGreedy q₁ q₀ y := by
    ext1 n
    have h := quasiLazy_eq_sub_quasiGreedy hq₀ hq₁ (x := x) n
    dsimp [y] at h ⊢
    omega
  rw [hcomp]
  refine toLex_le_quasiGreedy hq₁ hq₀ ?_ (mt eventuallyZero_one_sub_iff.mp hu_n1)
  rw [doubleBaseEval_sub_one hq₀ hq₁ u, hu_eval]

end Papers.arxiv_2509_04227
