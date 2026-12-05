module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.Defs

/-!
# Four-Dimensional Counterexample and Relaxation Cut Ladder for QSMB

This module formalizes Example (`\label{exa:counter}`, Eq. `\label{equ:counter}`),
Proposition, the padding construction to all dimensions `n ≥ 4`, and the
full-RLT plus triangle-inequality certificate of Burer, Natarajan, and
Willemsen (`arXiv:2504.03996v3`).

## Main declarations

- `Papers.arxiv_2504_03996.counterQ`, `Papers.arxiv_2504_03996.counterC`,
  `Papers.arxiv_2504_03996.counterXBar`, `Papers.arxiv_2504_03996.counterMatBar`: Exact data
  from Eq. `\label{equ:counter}` and Proposition `\label{pro:counter}`.
- `Papers.arxiv_2504_03996.isSymm_counterQ`,
  `Papers.arxiv_2504_03996.isSubmodularMatrix_counterQ`,
  `Papers.arxiv_2504_03996.not_posSemidef_counterQ`: Symmetry, submodularity, and indefiniteness
  of `counterQ`.
- `Papers.arxiv_2504_03996.quadFun_counter_nonneg`,
  `Papers.arxiv_2504_03996.quadFun_counter_eq_zero_iff`,
  `Papers.arxiv_2504_03996.qsmbOptVal_counter`,
  `Papers.arxiv_2504_03996.isQSMBOptimal_counter_iff`: Exact QSMB value `0` attained uniquely
  at `x = 0`.
- `Papers.arxiv_2504_03996.borderedMatrix_counterBar_posDef`,
  `Papers.arxiv_2504_03996.counterBar_mem_qsmbSDPFeasible`,
  `Papers.arxiv_2504_03996.sdpObj_counterBar`,
  `Papers.arxiv_2504_03996.pro_counter`: Verification of Proposition `\label{pro:counter}`.
- `Papers.arxiv_2504_03996.FullRLTFeasible`,
  `Papers.arxiv_2504_03996.SatisfiesTriangleIneqs`,
  `Papers.arxiv_2504_03996.vecMulVec_mem_fullRLTFeasible`,
  `Papers.arxiv_2504_03996.satisfiesTriangleIneqs_vecMulVec`,
  `Papers.arxiv_2504_03996.counterBar_mem_fullRLTFeasible`,
  `Papers.arxiv_2504_03996.exists_fullRLT_triangle_strict_gap`: Full RLT and triangle cuts.
- `Papers.arxiv_2504_03996.exists_qsmb_sdp_strict_gap_of_four_le`,
  `Papers.arxiv_2504_03996.exists_qsmbSDPOptVal_lt_qsmbOptVal_of_four_le`: Strict relaxation
  gap for all dimensions `n ≥ 4`.
-/

public section

namespace Papers.arxiv_2504_03996

open scoped Matrix BigOperators

section CounterexampleData

/-- Quadratic matrix `Q` of the 4-dimensional counterexample. -/
def counterQ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![8, -14, 0, 0; -14, 25, -25, 0; 0, -25, 25, -14; 0, 0, -14, 8]

theorem counterQ_def :
    counterQ = !![8, -14, 0, 0; -14, 25, -25, 0; 0, -25, 25, -14; 0, 0, -14, 8] := by
  rfl

/-- Linear cost vector `c` of the 4-dimensional counterexample. -/
def counterC : Fin 4 → ℝ :=
  ![12, 29, 0, 0]

theorem counterC_def : counterC = ![12, 29, 0, 0] := by
  rfl

/-- Rational first-moment vector `\bar{x}` in the proof of `\label{pro:counter}`. -/
noncomputable def counterXBar : Fin 4 → ℝ :=
  ![3 / 32, 3 / 16, 9 / 16, 3 / 4]

theorem counterXBar_def : counterXBar = ![3 / 32, 3 / 16, 9 / 16, 3 / 4] := by
  rfl

/-- Rational second-moment matrix `\bar{X}` in the proof of `\label{pro:counter}`. -/
noncomputable def counterMatBar : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3 / 32, 3 / 32, 3 / 32, 61 / 1024;
     3 / 32, 125 / 1024, 3 / 16, 3 / 16;
     3 / 32, 3 / 16, 231 / 512, 9 / 16;
     61 / 1024, 3 / 16, 9 / 16, 3 / 4]

theorem counterMatBar_def :
    counterMatBar =
      !![3 / 32, 3 / 32, 3 / 32, 61 / 1024;
         3 / 32, 125 / 1024, 3 / 16, 3 / 16;
         3 / 32, 3 / 16, 231 / 512, 9 / 16;
         61 / 1024, 3 / 16, 9 / 16, 3 / 4] := by
  rfl

theorem isSymm_counterQ : counterQ.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [counterQ]

theorem isSubmodularMatrix_counterQ : IsSubmodularMatrix counterQ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | norm_num [counterQ]

theorem not_posSemidef_counterQ : ¬ counterQ.PosSemidef := by
  intro hpsd
  let v : Fin 4 → ℝ := ![0, 1, 1, 1]
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (counterQ *ᵥ v) = -20 := by
    simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, counterQ]
    norm_num
  linarith

end CounterexampleData

section ExactBoxMinimum

private lemma sum_fin_four (f : Fin 4 → ℝ) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  exact (by ring : f 0 + (f 1 + (f 2 + f 3)) = f 0 + f 1 + f 2 + f 3)

private lemma quadFun_counter_expand (x : Fin 4 → ℝ) :
    quadFun counterQ counterC 0 x =
      (8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0) +
      (25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1) +
      (8 * x 3 ^ 2 - 28 * x 2 * x 3) := by
  simp only [quadFun_apply_sum, sum_fin_four, counterQ, counterC]
  norm_num
  ring

/-- Nonnegativity of the counterexample quadratic objective over `[0, 1]^4`. -/
theorem quadFun_counter_nonneg :
    ∀ x ∈ unitBox 4, 0 ≤ quadFun counterQ counterC 0 x := by
  intro x hx
  rw [mem_unitBox_iff] at hx
  obtain ⟨hx0_lo, hx0_hi⟩ := hx 0
  obtain ⟨hx1_lo, hx1_hi⟩ := hx 1
  obtain ⟨hx2_lo, hx2_hi⟩ := hx 2
  obtain ⟨hx3_lo, hx3_hi⟩ := hx 3
  rw [quadFun_counter_expand]
  rcases le_total (x 1) (3 / 7) with h1 | h1 <;>
    rcases le_total (x 2) (4 / 7) with h2 | h2
  · have hg1 : 0 ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by nlinarith
    have hg4 : -(49 / 2) * x 2 ^ 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
      nlinarith [sq_nonneg (x 3 - 7 * x 2 / 4)]
    have hmid : 0 ≤ 25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1 -
        49 / 2 * x 2 ^ 2 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    linarith
  · have hg1 : 0 ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by nlinarith
    have hg4 : 8 - 28 * x 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
      have hfactor : 8 * x 3 ^ 2 - 28 * x 2 * x 3 - (8 - 28 * x 2) =
          (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) := by ring
      have hprod : 0 ≤ (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hmid : 0 ≤ 25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1 +
        (8 - 28 * x 2) := by
      nlinarith [sq_nonneg (x 2 - x 1 - 14 / 25)]
    linarith
  · have hg1 : -((7 * x 1 - 3) ^ 2 / 2) ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by
      nlinarith [sq_nonneg (x 0 - (7 * x 1 - 3) / 4)]
    have hg4 : -(49 / 2) * x 2 ^ 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
      nlinarith [sq_nonneg (x 3 - 7 * x 2 / 4)]
    have hcross : 50 * (3 / 7) * (3 / 7) ≤ 50 * x 1 * (1 - x 2) := by
      nlinarith
    have hmid : 0 ≤ -((7 * x 1 - 3) ^ 2 / 2) +
        (25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1) - 49 / 2 * x 2 ^ 2 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    linarith
  · have hg1 : -((7 * x 1 - 3) ^ 2 / 2) ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by
      nlinarith [sq_nonneg (x 0 - (7 * x 1 - 3) / 4)]
    have hg4 : 8 - 28 * x 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
      have hfactor : 8 * x 3 ^ 2 - 28 * x 2 * x 3 - (8 - 28 * x 2) =
          (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) := by ring
      have hprod : 0 ≤ (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    let a : ℝ := 1 - x 1
    let b : ℝ := 1 - x 2
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a ≤ 4 / 7 := by dsimp [a]; linarith
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : b ≤ 3 / 7 := by dsimp [b]; linarith
    have hbterm : -(12 / 49) ≤ b * (28 - 50 * a) := by nlinarith
    have hid : -((7 * x 1 - 3) ^ 2 / 2) +
        (25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1) + (8 - 28 * x 2) =
        1 - a + b * (28 - 50 * a) + a ^ 2 / 2 + 25 * b ^ 2 := by
      dsimp [a, b]; ring
    linarith [sq_nonneg a, sq_nonneg b]

/-- The counterexample quadratic objective vanishes on `[0, 1]^4` if and only if `x = 0`. -/
theorem quadFun_counter_eq_zero_iff :
    ∀ x ∈ unitBox 4, quadFun counterQ counterC 0 x = 0 ↔ x = 0 := by
  intro x hx
  constructor
  · intro hzero
    rw [mem_unitBox_iff] at hx
    obtain ⟨hx0_lo, hx0_hi⟩ := hx 0
    obtain ⟨hx1_lo, hx1_hi⟩ := hx 1
    obtain ⟨hx2_lo, hx2_hi⟩ := hx 2
    obtain ⟨hx3_lo, hx3_hi⟩ := hx 3
    rw [quadFun_counter_expand] at hzero
    rcases le_total (x 1) (3 / 7) with h1 | h1 <;>
      rcases le_total (x 2) (4 / 7) with h2 | h2
    · have hg1 : 8 * x 0 ^ 2 ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by nlinarith
      have hg4 : 8 * (x 3 - 7 * x 2 / 4) ^ 2 - 49 / 2 * x 2 ^ 2 =
          8 * x 3 ^ 2 - 28 * x 2 * x 3 := by ring
      have hmid_lb : 25 * x 1 ^ 2 + x 2 ^ 2 / 2 + 3 / 7 * x 1 ≤
          25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1 - 49 / 2 * x 2 ^ 2 := by
        nlinarith
      have hx1_zero : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3 - 7 * x 2 / 4)]
      have hx2_sq : x 2 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3 - 7 * x 2 / 4)]
      have hx2_zero : x 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hx2_sq (sq_nonneg _))
      have hx0_sq : x 0 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 3 - 7 * x 2 / 4)]
      have hx0_zero : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hx0_sq (sq_nonneg _))
      have hx3_sq : (x 3 - 7 * x 2 / 4) ^ 2 ≤ 0 := by nlinarith
      have hx3_zero : x 3 = 0 := by
        have h := sq_eq_zero_iff.mp (le_antisymm hx3_sq (sq_nonneg _))
        linarith
      ext i
      fin_cases i <;> simp [hx0_zero, hx1_zero, hx2_zero, hx3_zero]
    · exfalso
      have hg1 : 0 ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by nlinarith
      have hg4 : 8 - 28 * x 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
        have hfactor : 8 * x 3 ^ 2 - 28 * x 2 * x 3 - (8 - 28 * x 2) =
            (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) := by ring
        have hprod : 0 ≤ (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hmid : 4 / 25 ≤ 25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1 +
          (8 - 28 * x 2) := by
        nlinarith [sq_nonneg (x 2 - x 1 - 14 / 25)]
      linarith
    · exfalso
      have hg1 : -((7 * x 1 - 3) ^ 2 / 2) ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by
        nlinarith [sq_nonneg (x 0 - (7 * x 1 - 3) / 4)]
      have hg4 : -(49 / 2) * x 2 ^ 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
        nlinarith [sq_nonneg (x 3 - 7 * x 2 / 4)]
      have hcross : 50 * (3 / 7) * (3 / 7) ≤ 50 * x 1 * (1 - x 2) := by nlinarith
      have hmid : 9 / 98 ≤ -((7 * x 1 - 3) ^ 2 / 2) +
          (25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1) - 49 / 2 * x 2 ^ 2 := by
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      linarith
    · exfalso
      have hg1 : -((7 * x 1 - 3) ^ 2 / 2) ≤ 8 * x 0 ^ 2 + (12 - 28 * x 1) * x 0 := by
        nlinarith [sq_nonneg (x 0 - (7 * x 1 - 3) / 4)]
      have hg4 : 8 - 28 * x 2 ≤ 8 * x 3 ^ 2 - 28 * x 2 * x 3 := by
        have hfactor : 8 * x 3 ^ 2 - 28 * x 2 * x 3 - (8 - 28 * x 2) =
            (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) := by ring
        have hprod : 0 ≤ (1 - x 3) * (28 * x 2 - 8 - 8 * x 3) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      let a : ℝ := 1 - x 1
      let b : ℝ := 1 - x 2
      have ha0 : 0 ≤ a := by dsimp [a]; linarith
      have ha1 : a ≤ 4 / 7 := by dsimp [a]; linarith
      have hb0 : 0 ≤ b := by dsimp [b]; linarith
      have hb1 : b ≤ 3 / 7 := by dsimp [b]; linarith
      have hbterm : -(12 / 49) ≤ b * (28 - 50 * a) := by nlinarith
      have hid : -((7 * x 1 - 3) ^ 2 / 2) +
          (25 * x 1 ^ 2 - 50 * x 1 * x 2 + 25 * x 2 ^ 2 + 29 * x 1) + (8 - 28 * x 2) =
          1 - a + b * (28 - 50 * a) + a ^ 2 / 2 + 25 * b ^ 2 := by
        dsimp [a, b]; ring
      linarith [sq_nonneg a, sq_nonneg b]
  · rintro rfl
    exact quadFun_zero counterQ counterC 0

theorem qsmbOptVal_counter : qsmbOptVal counterQ counterC 0 = 0 := by
  refine le_antisymm ?_ ?_
  · have h0 : (0 : Fin 4 → ℝ) ∈ unitBox 4 := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    simpa [quadFun_zero] using qsmbOptVal_le_of_mem counterQ counterC 0 h0
  · refine le_csInf ((nonempty_unitBox 4).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact quadFun_counter_nonneg y hy

theorem isQSMBOptimal_counter_iff :
    ∀ x, IsQSMBOptimal counterQ counterC 0 x ↔ x = 0 := by
  intro x
  constructor
  · intro hx
    have h0 : (0 : Fin 4 → ℝ) ∈ unitBox 4 := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hle := hx.2 0 h0
    rw [quadFun_zero] at hle
    have hge := quadFun_counter_nonneg x hx.1
    exact (quadFun_counter_eq_zero_iff x hx.1).mp (le_antisymm hle hge)
  · rintro rfl
    refine ⟨mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    rw [quadFun_zero]
    exact quadFun_counter_nonneg y hy

end ExactBoxMinimum

section SDPCertificate

private lemma sum5_nonneg_le_zero {a0 a1 a2 a3 a4 : ℝ}
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hle : a0 + a1 + a2 + a3 + a4 ≤ 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma posDef_bordered_of_ldlt {x : Fin 4 → ℝ} {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X.IsSymm)
    (d1 d2 d3 d4 : ℝ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 : ℝ)
    (hx0 : x 0 = l10) (hx1 : x 1 = l20) (hx2 : x 2 = l30) (hx3 : x 3 = l40)
    (h00 : X 0 0 = l10 ^ 2 + d1)
    (h01 : X 0 1 = l10 * l20 + d1 * l21)
    (h02 : X 0 2 = l10 * l30 + d1 * l31)
    (h03 : X 0 3 = l10 * l40 + d1 * l41)
    (h11 : X 1 1 = l20 ^ 2 + d1 * l21 ^ 2 + d2)
    (h12 : X 1 2 = l20 * l30 + d1 * l21 * l31 + d2 * l32)
    (h13 : X 1 3 = l20 * l40 + d1 * l21 * l41 + d2 * l42)
    (h22 : X 2 2 = l30 ^ 2 + d1 * l31 ^ 2 + d2 * l32 ^ 2 + d3)
    (h23 : X 2 3 = l30 * l40 + d1 * l31 * l41 + d2 * l32 * l42 + d3 * l43)
    (h33 : X 3 3 = l40 ^ 2 + d1 * l41 ^ 2 + d2 * l42 ^ 2 + d3 * l43 ^ 2 + d4) :
    (borderedMatrix x X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_borderedMatrix_iff.mpr hX, fun z hz ↦ ?_⟩
  let z0 : ℝ := z (Sum.inl ())
  let z1 : ℝ := z (Sum.inr 0)
  let z2 : ℝ := z (Sum.inr 1)
  let z3 : ℝ := z (Sum.inr 2)
  let z4 : ℝ := z (Sum.inr 3)
  let u0 : ℝ := z0 + l10 * z1 + l20 * z2 + l30 * z3 + l40 * z4
  let u1 : ℝ := z1 + l21 * z2 + l31 * z3 + l41 * z4
  let u2 : ℝ := z2 + l32 * z3 + l42 * z4
  let u3 : ℝ := z3 + l43 * z4
  let u4 : ℝ := z4
  have hquad : star z ⬝ᵥ (borderedMatrix x X *ᵥ z) =
      u0 ^ 2 + d1 * u1 ^ 2 + d2 * u2 ^ 2 + d3 * u3 ^ 2 + d4 * u4 ^ 2 := by
    have h10 : X 1 0 = X 0 1 := (hX.apply 1 0).symm
    have h20 : X 2 0 = X 0 2 := (hX.apply 2 0).symm
    have h21 : X 2 1 = X 1 2 := (hX.apply 2 1).symm
    have h30 : X 3 0 = X 0 3 := (hX.apply 3 0).symm
    have h31 : X 3 1 = X 1 3 := (hX.apply 3 1).symm
    have h32 : X 3 2 = X 2 3 := (hX.apply 3 2).symm
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton, borderedMatrix_apply₁₁,
      borderedMatrix_apply₁₂, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂, sum_fin_four]
    dsimp [u0, u1, u2, u3, u4, z0, z1, z2, z3, z4]
    rw [hx0, hx1, hx2, hx3, h10, h20, h21, h30, h31, h32,
      h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
    ring
  rw [hquad]
  by_contra! hle
  obtain ⟨hu0_sq, hu1_sq, hu2_sq, hu3_sq, hu4_sq⟩ := sum5_nonneg_le_zero
    (sq_nonneg u0) (mul_nonneg hd1.le (sq_nonneg u1)) (mul_nonneg hd2.le (sq_nonneg u2))
    (mul_nonneg hd3.le (sq_nonneg u3)) (mul_nonneg hd4.le (sq_nonneg u4)) hle
  have hu0 : u0 = 0 := sq_eq_zero_iff.mp hu0_sq
  have hu1 : u1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu1_sq).resolve_left hd1.ne')
  have hu2 : u2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu2_sq).resolve_left hd2.ne')
  have hu3 : u3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu3_sq).resolve_left hd3.ne')
  have hu4 : u4 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu4_sq).resolve_left hd4.ne')
  have hz4 : z4 = 0 := hu4
  have hz3 : z3 = 0 := by dsimp [u3] at hu3; simpa [hz4] using hu3
  have hz2 : z2 = 0 := by dsimp [u2] at hu2; simpa [hz3, hz4] using hu2
  have hz1 : z1 = 0 := by dsimp [u1] at hu1; simpa [hz2, hz3, hz4] using hu1
  have hz0 : z0 = 0 := by dsimp [u0] at hu0; simpa [hz1, hz2, hz3, hz4] using hu0
  apply hz
  ext a
  rcases a with ⟨⟩ | i
  · exact hz0
  · fin_cases i
    · exact hz1
    · exact hz2
    · exact hz3
    · exact hz4

/-- Strict positive definiteness of `borderedMatrix counterXBar counterMatBar` via exact `LDLᵀ`. -/
theorem borderedMatrix_counterBar_posDef :
    (borderedMatrix counterXBar counterMatBar).PosDef := by
  have hsymm : counterMatBar.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [counterMatBar]
  refine posDef_bordered_of_ldlt hsymm
    (87 / 1024) (553 / 29696) (201 / 40448) (305 / 1440768)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (3 / 32) (3 / 16) (26 / 29) (9 / 16) (14 / 29) (192 / 79)
    (3 / 4) (-11 / 87) (1678 / 553) (343 / 201)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [counterXBar, counterMatBar]

theorem counterBar_mem_qsmbSDPFeasible :
    (counterXBar, counterMatBar) ∈ qsmbSDPFeasible 4 := by
  refine ⟨fun i j ↦ ?_, borderedMatrix_counterBar_posDef.posSemidef⟩
  fin_cases i <;> fin_cases j <;> norm_num [counterXBar, counterMatBar]

theorem sdpObj_counterBar :
    sdpObj counterQ counterC 0 (counterXBar, counterMatBar) = -(109 / 1024) := by
  simp only [sdpObj_mk, frobInner_eq_sum, dotProduct, sum_fin_four, counterQ, counterC,
    counterXBar, counterMatBar]
  norm_num

private lemma qsmbSDPOptVal_le_of_mem {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (κ : ℝ) {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ qsmbSDPFeasible n) :
    qsmbSDPOptVal Q c κ ≤ sdpObj Q c κ p := by
  refine csInf_le ?_ ⟨p, hp, rfl⟩
  exact ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Q c κ)).bddBelow

/-- Proposition: QSMB has exact minimum `0` uniquely at `0`, while
the RLT-upper-bound SDP relaxation attains value at most `-109/1024 < 0`. -/
theorem pro_counter :
    qsmbOptVal counterQ counterC 0 = 0 ∧
    (∀ x, IsQSMBOptimal counterQ counterC 0 x ↔ x = 0) ∧
    qsmbSDPOptVal counterQ counterC 0 ≤ -(109 / 1024) ∧
    qsmbSDPOptVal counterQ counterC 0 < qsmbOptVal counterQ counterC 0 := by
  have hsdp : qsmbSDPOptVal counterQ counterC 0 ≤ -(109 / 1024) := by
    have hle := qsmbSDPOptVal_le_of_mem counterQ counterC 0 counterBar_mem_qsmbSDPFeasible
    rw [sdpObj_counterBar] at hle
    exact hle
  refine ⟨qsmbOptVal_counter, isQSMBOptimal_counter_iff, hsdp, ?_⟩
  rw [qsmbOptVal_counter]
  linarith

end SDPCertificate

section FullRLTAndTriangles

/-- Full RLT-strengthened SDP feasible set (Proposition `\label{pro:BurerAnstreicher}`):
`X ≤ x eᵀ`, `0 ≤ X`, `x eᵀ + e xᵀ - e eᵀ ≤ X`, and `[[1, xᵀ], [x, X]] ⪰ 0`. -/
def FullRLTFeasible (n : ℕ) : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | RLTUpperBound p.1 p.2 ∧ (∀ i j, 0 ≤ p.2 i j) ∧
    (∀ i j, p.1 i + p.1 j - 1 ≤ p.2 i j) ∧ (borderedMatrix p.1 p.2).PosSemidef}

theorem FullRLTFeasible_def (n : ℕ) :
    FullRLTFeasible n =
      {p | RLTUpperBound p.1 p.2 ∧ (∀ i j, 0 ≤ p.2 i j) ∧
        (∀ i j, p.1 i + p.1 j - 1 ≤ p.2 i j) ∧ (borderedMatrix p.1 p.2).PosSemidef} := by
  rfl

@[simp]
theorem mem_fullRLTFeasible_iff {n : ℕ} {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ FullRLTFeasible n ↔
      RLTUpperBound p.1 p.2 ∧ (∀ i j, 0 ≤ p.2 i j) ∧
        (∀ i j, p.1 i + p.1 j - 1 ≤ p.2 i j) ∧ (borderedMatrix p.1 p.2).PosSemidef := by
  rfl

/-- Boolean-quadric-polytope triangle inequalities (Eq. `\label{equ:tri}`) for all
`i < j < k`. -/
def SatisfiesTriangleIneqs {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k →
    X i j + X i k ≤ x i + X j k ∧
    X i j + X j k ≤ x j + X i k ∧
    X i k + X j k ≤ x k + X i j ∧
    x i + x j + x k ≤ X i j + X i k + X j k + 1

theorem SatisfiesTriangleIneqs_def {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesTriangleIneqs x X =
      (∀ ⦃i j k : Fin n⦄, i < j → j < k →
        X i j + X i k ≤ x i + X j k ∧
        X i j + X j k ≤ x j + X i k ∧
        X i k + X j k ≤ x k + X i j ∧
        x i + x j + x k ≤ X i j + X i k + X j k + 1) := by
  rfl

theorem satisfiesTriangleIneqs_iff {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesTriangleIneqs x X ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k →
        X i j + X i k ≤ x i + X j k ∧
        X i j + X j k ≤ x j + X i k ∧
        X i k + X j k ≤ x k + X i j ∧
        x i + x j + x k ≤ X i j + X i k + X j k + 1 := by
  rfl

theorem fullRLTFeasible_subset_qsmbSDPFeasible (n : ℕ) :
    FullRLTFeasible n ⊆ qsmbSDPFeasible n :=
  fun _ hp ↦ ⟨hp.1, hp.2.2.2⟩

theorem vecMulVec_mem_fullRLTFeasible {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ unitBox n) :
    (x, Matrix.vecMulVec x x) ∈ FullRLTFeasible n := by
  have hbase := vecMulVec_mem_qsmbSDPFeasible hx
  rw [mem_unitBox_iff] at hx
  refine ⟨hbase.1, fun i j ↦ ?_, fun i j ↦ ?_, hbase.2⟩
  · exact mul_nonneg (hx i).1 (hx j).1
  · simp only [Matrix.vecMulVec_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx j).2)]

theorem satisfiesTriangleIneqs_vecMulVec {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ unitBox n) :
    SatisfiesTriangleIneqs x (Matrix.vecMulVec x x) := by
  rw [mem_unitBox_iff] at hx
  intro i j k _ _
  have hi0 : 0 ≤ x i := (hx i).1
  have hi1 : x i ≤ 1 := (hx i).2
  have hj0 : 0 ≤ x j := (hx j).1
  have hj1 : x j ≤ 1 := (hx j).2
  have hk0 : 0 ≤ x k := (hx k).1
  have hk1 : x k ≤ 1 := (hx k).2
  simp only [Matrix.vecMulVec_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi1) (mul_nonneg hj0 hk0),
      mul_nonneg hi0 (mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hk1))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (mul_nonneg hi0 hk0),
      mul_nonneg hj0 (mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hk1))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (mul_nonneg hi0 hj0),
      mul_nonneg hk0 (mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hj1))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi1)
        (mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hk1)),
      mul_nonneg hi0 (mul_nonneg hj0 hk0)]

/-- `(counterXBar, counterMatBar)` also satisfies the RLT lower bounds, hence belongs to
`FullRLTFeasible 4`. -/
theorem counterBar_mem_fullRLTFeasible :
    (counterXBar, counterMatBar) ∈ FullRLTFeasible 4 := by
  refine ⟨counterBar_mem_qsmbSDPFeasible.1, fun i j ↦ ?_, fun i j ↦ ?_,
    counterBar_mem_qsmbSDPFeasible.2⟩
  · fin_cases i <;> fin_cases j <;> norm_num [counterMatBar]
  · fin_cases i <;> fin_cases j <;> norm_num [counterXBar, counterMatBar]

private noncomputable def triCertX : Fin 4 → ℝ :=
  ![107 / 6250, 2907 / 100000, 7833 / 100000, 5079 / 50000]

private noncomputable def triCertMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![117 / 10000, 701 / 50000, 107 / 6250, 701 / 50000;
     701 / 50000, 937 / 50000, 2907 / 100000, 2907 / 100000;
     107 / 6250, 2907 / 100000, 6313 / 100000, 3761 / 50000;
     701 / 50000, 2907 / 100000, 3761 / 50000, 4771 / 50000]

private lemma borderedMatrix_triCert_posDef :
    (borderedMatrix triCertX triCertMat).PosDef := by
  have hsymm : triCertMat.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triCertMat]
  refine posDef_bordered_of_ldlt hsymm
    (1782329 / 156250000) (425453079 / 228138112000)
    (98274971993 / 1063632697500000) (40546396753 / 9827497199300000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (107 / 6250) (2907 / 100000) (8451451 / 7129316)
    (7833 / 100000) (9861869 / 7129316) (46128016661 / 10636326975)
    (5079 / 50000) (3837797 / 3564658) (65923992166 / 10636326975)
    (156762327583 / 98274971993)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [triCertX, triCertMat]

/-- Exact rational certificate showing that adding full RLT and all 16 triangle inequalities
to the 4-dimensional SDP relaxation still leaves a strict negative objective gap. -/
theorem exists_fullRLT_triangle_strict_gap :
    ∃ p ∈ FullRLTFeasible 4,
      SatisfiesTriangleIneqs p.1 p.2 ∧
      sdpObj counterQ counterC 0 p < 0 := by
  refine ⟨(triCertX, triCertMat), ?_, ?_, ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, borderedMatrix_triCert_posDef.posSemidef⟩
    · fin_cases i <;> fin_cases j <;> norm_num [triCertX, triCertMat]
    · fin_cases i <;> fin_cases j <;> norm_num [triCertMat]
    · fin_cases i <;> fin_cases j <;> norm_num [triCertX, triCertMat]
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | (dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [triCertX, triCertMat])
  · simp only [sdpObj_mk, frobInner_eq_sum, dotProduct, sum_fin_four, counterQ, counterC,
      triCertX, triCertMat]
    norm_num

/-- The full SDP-RLT relaxation has optimal value at most
`-109/1024 < 0` on the counterexample instance. -/
theorem fullRLT_counter_optVal_le :
    sInf (sdpObj counterQ counterC 0 '' FullRLTFeasible 4) ≤ -(109 / 1024) := by
  have hbdd : BddBelow (sdpObj counterQ counterC 0 '' FullRLTFeasible 4) :=
    ((isCompact_qsmbSDPFeasible 4).image (continuous_sdpObj counterQ counterC 0)).bddBelow.mono
      (Set.image_mono (fullRLTFeasible_subset_qsmbSDPFeasible 4))
  have hle : sInf (sdpObj counterQ counterC 0 '' FullRLTFeasible 4) ≤
      sdpObj counterQ counterC 0 (counterXBar, counterMatBar) :=
    csInf_le hbdd ⟨(counterXBar, counterMatBar), counterBar_mem_fullRLTFeasible, rfl⟩
  rwa [sdpObj_counterBar] at hle

/-- Even after adding both the full RLT inequalities and all 16 triangle inequalities, the SDP
relaxation retains a strict gap below `qsmbOptVal`. -/
theorem fullRLT_triangle_counter_optVal_lt :
    sInf (sdpObj counterQ counterC 0 ''
      {p ∈ FullRLTFeasible 4 | SatisfiesTriangleIneqs p.1 p.2}) <
      qsmbOptVal counterQ counterC 0 := by
  obtain ⟨p, hp, htri, hneg⟩ := exists_fullRLT_triangle_strict_gap
  have hbdd : BddBelow (sdpObj counterQ counterC 0 ''
      {p ∈ FullRLTFeasible 4 | SatisfiesTriangleIneqs p.1 p.2}) := by
    refine ((isCompact_qsmbSDPFeasible 4).image
      (continuous_sdpObj counterQ counterC 0)).bddBelow.mono (Set.image_mono ?_)
    intro q hq
    exact fullRLTFeasible_subset_qsmbSDPFeasible 4 hq.1
  have hle : sInf (sdpObj counterQ counterC 0 ''
      {p ∈ FullRLTFeasible 4 | SatisfiesTriangleIneqs p.1 p.2}) ≤
      sdpObj counterQ counterC 0 p :=
    csInf_le hbdd ⟨p, ⟨hp, htri⟩, rfl⟩
  rw [qsmbOptVal_counter]
  linarith

end FullRLTAndTriangles

section PaddingAllDimensions

private lemma sum_castLE_eq_of_not_lt {n : ℕ} (hn : 4 ≤ n) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) (hf : ∀ i : Fin n, ¬ (i : ℕ) < 4 → f i = 0) :
    (∑ i : Fin n, f i) = ∑ k : Fin 4, f (Fin.castLE hn k) := by
  let S : Finset (Fin n) := Finset.univ.map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_map]
    rfl
  · intro i _ hi
    refine hf i fun hlt ↦ hi ?_
    exact Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩

/-- Padding `(counterQ, counterC)` with zeros yields a submodular symmetric QSMB instance
in every dimension `n ≥ 4` with exact box minimum `0` and SDP value at most `-109/1024`. -/
theorem exists_qsmb_sdp_strict_gap_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      Q.IsSymm ∧ IsSubmodularMatrix Q ∧ qsmbSDPOptVal Q c 0 ≤ -(109 / 1024) ∧
      qsmbOptVal Q c 0 = 0 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : (i : ℕ) < 4 then
      if hj : (j : ℕ) < 4 then counterQ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  let c : Fin n → ℝ := fun i ↦ if hi : (i : ℕ) < 4 then counterC ⟨i, hi⟩ else 0
  let xBar : Fin n → ℝ := fun i ↦ if hi : (i : ℕ) < 4 then counterXBar ⟨i, hi⟩ else 0
  let XBar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : (i : ℕ) < 4 then
      if hj : (j : ℕ) < 4 then counterMatBar ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  have hQ_symm : Q.IsSymm := by
    ext i j
    simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hi : (i : ℕ) < 4 <;> by_cases hj : (j : ℕ) < 4 <;>
      simp [hi, hj, isSymm_counterQ.apply]
  have hQ_sub : IsSubmodularMatrix Q := by
    intro i j hij
    dsimp [Q]
    split_ifs with hi hj
    · refine isSubmodularMatrix_counterQ ⟨i, hi⟩ ⟨j, hj⟩ ?_
      intro hEq
      exact hij (Fin.ext (congrArg (fun k : Fin 4 ↦ (k : ℕ)) hEq))
    · exact le_rfl
    · exact le_rfl
  have hquad : ∀ x : Fin n → ℝ,
      quadFun Q c 0 x = quadFun counterQ counterC 0 (fun k ↦ x (Fin.castLE hn k)) := by
    intro x
    simp only [quadFun_apply_sum]
    have hq : (∑ i : Fin n, ∑ j : Fin n, Q i j * x i * x j) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          counterQ k l * x (Fin.castLE hn k) * x (Fin.castLE hn l) := by
      rw [sum_castLE_eq_of_not_lt hn]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_castLE_eq_of_not_lt hn]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Q, Matrix.of_apply, Fin.val_castLE, k.isLt, l.isLt, ↓reduceDIte]
        · intro j hj
          simp only [Q, Matrix.of_apply, Fin.val_castLE, k.isLt, hj, ↓reduceDIte, zero_mul]
      · intro i hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [Q, Matrix.of_apply, hi, ↓reduceDIte, zero_mul]
    have hc : (∑ i : Fin n, c i * x i) = ∑ k : Fin 4, counterC k * x (Fin.castLE hn k) := by
      rw [sum_castLE_eq_of_not_lt hn]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c, Fin.val_castLE, k.isLt, ↓reduceDIte]
      · intro i hi
        simp only [c, hi, ↓reduceDIte, zero_mul]
    rw [hq, hc]
  have hopt_zero : qsmbOptVal Q c 0 = 0 := by
    refine le_antisymm ?_ ?_
    · have h0 : (0 : Fin n → ℝ) ∈ unitBox n := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
      simpa [quadFun_zero] using qsmbOptVal_le_of_mem Q c 0 h0
    · refine le_csInf ((nonempty_unitBox n).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [hquad y]
      refine quadFun_counter_nonneg _ ?_
      rw [mem_unitBox_iff] at hy ⊢
      exact fun k ↦ hy (Fin.castLE hn k)
  have hbar_feas : (xBar, XBar) ∈ qsmbSDPFeasible n := by
    have hxBar_box :=
      mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox counterBar_mem_qsmbSDPFeasible)
    refine ⟨fun i j ↦ ?_, ?_⟩
    · dsimp [xBar, XBar]
      split_ifs with hi hj
      · exact counterBar_mem_qsmbSDPFeasible.1 ⟨i, hi⟩ ⟨j, hj⟩
      · exact (hxBar_box ⟨i, hi⟩).1
      · exact le_rfl
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isSymm_borderedMatrix_iff.mpr ?_, fun z ↦ ?_⟩
      · ext i j
        simp only [XBar, Matrix.transpose_apply, Matrix.of_apply]
        by_cases hi : (i : ℕ) < 4 <;> by_cases hj : (j : ℕ) < 4
        · simp only [hi, hj, ↓reduceDIte]
          exact congrFun (congrFun (isSymm_borderedMatrix_iff.mp
            counterBar_mem_qsmbSDPFeasible.2.isHermitian) ⟨i, hi⟩) ⟨j, hj⟩
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      · let z4 : Unit ⊕ Fin 4 → ℝ :=
          Sum.elim (fun u ↦ z (Sum.inl u)) (fun k ↦ z (Sum.inr (Fin.castLE hn k)))
        have hdot : star z ⬝ᵥ (borderedMatrix xBar XBar *ᵥ z) =
            star z4 ⬝ᵥ (borderedMatrix counterXBar counterMatBar *ᵥ z4) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Fintype.univ_punit, Finset.sum_singleton, borderedMatrix_apply₁₁,
            borderedMatrix_apply₁₂, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂]
          have h12 : (∑ j : Fin n, xBar j * z (Sum.inr j)) =
              ∑ l : Fin 4, counterXBar l * z4 (Sum.inr l) := by
            rw [sum_castLE_eq_of_not_lt hn]
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [xBar, z4, Sum.elim_inr, Fin.val_castLE, l.isLt, ↓reduceDIte]
            · intro j hj
              simp only [xBar, hj, ↓reduceDIte, zero_mul]
          have h2 : (∑ i : Fin n, z (Sum.inr i) *
              (xBar i * z (Sum.inl ()) + ∑ j : Fin n, XBar i j * z (Sum.inr j))) =
              ∑ k : Fin 4, z4 (Sum.inr k) *
                (counterXBar k * z4 (Sum.inl ()) +
                  ∑ l : Fin 4, counterMatBar k l * z4 (Sum.inr l)) := by
            rw [sum_castLE_eq_of_not_lt hn]
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hinner : (∑ j : Fin n, XBar (Fin.castLE hn k) j * z (Sum.inr j)) =
                  ∑ l : Fin 4, counterMatBar k l * z4 (Sum.inr l) := by
                rw [sum_castLE_eq_of_not_lt hn]
                · refine Finset.sum_congr rfl fun l _ ↦ ?_
                  simp only [XBar, Matrix.of_apply, z4, Sum.elim_inr, Fin.val_castLE,
                    k.isLt, l.isLt, ↓reduceDIte]
                · intro j hj
                  simp only [XBar, Matrix.of_apply, Fin.val_castLE, k.isLt, hj, ↓reduceDIte,
                    zero_mul]
              rw [hinner]
              simp only [xBar, z4, Sum.elim_inl, Sum.elim_inr, Fin.val_castLE, k.isLt, ↓reduceDIte]
            · intro i hi
              have hinner : (∑ j : Fin n, XBar i j * z (Sum.inr j)) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                simp only [XBar, Matrix.of_apply, hi, ↓reduceDIte, zero_mul]
              simp only [xBar, hi, ↓reduceDIte, zero_mul, zero_add, hinner, mul_zero]
          dsimp [z4] at h12 h2 ⊢
          rw [h12, h2]
        rw [hdot]
        exact borderedMatrix_counterBar_posDef.posSemidef.dotProduct_mulVec_nonneg z4
  have hsdp_obj : sdpObj Q c 0 (xBar, XBar) = -(109 / 1024) := by
    rw [← sdpObj_counterBar]
    simp only [sdpObj_mk, frobInner_eq_sum, dotProduct]
    have hmat : (∑ i : Fin n, ∑ j : Fin n, Q i j * XBar i j) =
        ∑ k : Fin 4, ∑ l : Fin 4, counterQ k l * counterMatBar k l := by
      rw [sum_castLE_eq_of_not_lt hn]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_castLE_eq_of_not_lt hn]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Q, XBar, Matrix.of_apply, Fin.val_castLE, k.isLt, l.isLt, ↓reduceDIte]
        · intro j hj
          simp only [Q, XBar, Matrix.of_apply, Fin.val_castLE, k.isLt, hj, ↓reduceDIte,
            mul_zero]
      · intro i hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [Q, Matrix.of_apply, hi, ↓reduceDIte, zero_mul]
    have hvec : (∑ i : Fin n, c i * xBar i) = ∑ k : Fin 4, counterC k * counterXBar k := by
      rw [sum_castLE_eq_of_not_lt hn]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c, xBar, Fin.val_castLE, k.isLt, ↓reduceDIte]
      · intro i hi
        simp only [c, hi, ↓reduceDIte, zero_mul]
    rw [hmat, hvec]
  refine ⟨Q, c, hQ_symm, hQ_sub, ?_, hopt_zero⟩
  have hle := qsmbSDPOptVal_le_of_mem Q c 0 hbar_feas
  rw [hsdp_obj] at hle
  exact hle

/-- Corollary of Example: for every `n ≥ 4`, there exists a symmetric
submodular instance `(Q, c)` for which the SDP relaxation (\ref{equ:sdp}) has a strict gap. -/
theorem exists_qsmbSDPOptVal_lt_qsmbOptVal_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      Q.IsSymm ∧ IsSubmodularMatrix Q ∧ qsmbSDPOptVal Q c 0 < qsmbOptVal Q c 0 := by
  obtain ⟨Q, c, hsymm, hsub, hsdp, hopt⟩ := exists_qsmb_sdp_strict_gap_of_four_le hn
  refine ⟨Q, c, hsymm, hsub, ?_⟩
  rw [hopt]
  linarith

end PaddingAllDimensions

end Papers.arxiv_2504_03996

end
