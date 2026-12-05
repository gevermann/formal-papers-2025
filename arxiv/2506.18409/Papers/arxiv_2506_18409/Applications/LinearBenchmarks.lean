module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18409.Applications.LinearExample

/-!
# Linear Discrete-Time Dynamical Systems: Table `smallbenchs` Benchmarks

This module formalizes all eight numerical benchmark evaluations in Table `smallbenchs` of
Subsection 4.5.2 of Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`),
proving exact values of `ksNat ν` and `Nat.floor (fuFunReal ν k0 ...)` for
`λ ∈ {1/10, 1/4, 1/2, 3/4, 9/10, 99/100, 999/1000, 19999/20000}` in every matrix dimension
`2 ≤ d`.

## Main declarations

* `Papers.arxiv_2506_18409.linearExample_benchmark_one_tenth` — `λ = 1/10`: `ksNat ν = 1`,
  `Nat.floor (fuFunReal ν 1 ...) = 1` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_one_fourth` — `λ = 1/4`: `ksNat ν = 1`,
  `Nat.floor (fuFunReal ν 1 ...) = 1` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_one_half` — `λ = 1/2`: `ksNat ν = 1`,
  `Nat.floor (fuFunReal ν 1 ...) = 2` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_three_fourths` — `λ = 3/4`: `ksNat ν = 3`,
  `Nat.floor (fuFunReal ν 3 ...) = 7` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_argmax_eq_singleton_of_ratio` — general unimodality
  criterion yielding `argmaxSet ν = {k0}` and `ksNat ν = k0` for `λ = k0 / (k0 + 1)`, `4 ≤ k0`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_nine_tenths` — `λ = 9/10`: `ksNat ν = 9`,
  `Nat.floor (fuFunReal ν 9 ...) = 20` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_ninety_nine_hundredths` — `λ = 99/100`:
  `ksNat ν = 99`, `Nat.floor (fuFunReal ν 99 ...) = 221` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_nine_hundred_ninety_nine_thousandths` —
  `λ = 999/1000`: `ksNat ν = 999`, `Nat.floor (fuFunReal ν 999 ...) = 2229` for `2 ≤ d`.
* `Papers.arxiv_2506_18409.linearExample_benchmark_one_minus_one_over_twenty_thousand` —
  `λ = 19999/20000`: `ksNat ν = 19999`, `Nat.floor (fuFunReal ν 19999 ...) = 44617` for `2 ≤ d`.

## Source correspondence

* Subsection 4.5.2 Table `smallbenchs` (all 8 rows) — `linearExample_benchmark_one_tenth`,
  `linearExample_benchmark_one_fourth`, `linearExample_benchmark_one_half`,
  `linearExample_benchmark_three_fourths`, `linearExample_argmax_eq_singleton_of_ratio`,
  `linearExample_benchmark_nine_tenths`, `linearExample_benchmark_ninety_nine_hundredths`,
  `linearExample_benchmark_nine_hundred_ninety_nine_thousandths`,
  `linearExample_benchmark_one_minus_one_over_twenty_thousand`.

## Formalization notes

* Subsection 4.5.2 Table `smallbenchs` lists `K_ν^s = 0`, `max ν_k = 1`, `F_ν(K_ν^s) = 1` at
  `λ = 0.1` and `λ = 0.25`, whereas `ν_1 = ‖A_λ‖_2^2 ≥ 1 + λ^2 > 1` gives `ksNat ν = 1` and
  `Nat.floor (fuFunReal ν 1 ...) = 1` (proved here in `linearExample_benchmark_one_tenth` and
  `linearExample_benchmark_one_fourth` and separately witnessed in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open scoped Matrix RealInnerProductSpace

/-! ### 4.5.2 Table `smallbenchs` benchmark verifications (`q = 2 * (1 - λ^2)^{-2}`) -/

/-- Helper characterizing `Nat.floor (Real.log (v / q) / Real.log β) = m` via
`q * β ^ (m + 1) < v ≤ q * β ^ m`. -/
private theorem floor_log_div_eq_of_bounds {v q β : ℝ} {m : ℕ} (hq : 0 < q) (hv : 0 < v)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlb : q * β ^ (m + 1) < v) (hub : v ≤ q * β ^ m) :
    Nat.floor (Real.log (v / q) / Real.log β) = m := by
  have hden_neg : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hvq_pos : 0 < v / q := div_pos hv hq
  have hpow_m1_pos : 0 < β ^ (m + 1) := pow_pos hβ0 (m + 1)
  have hle_m : (m : ℝ) ≤ Real.log (v / q) / Real.log β := by
    rw [le_div_iff_of_neg hden_neg, ← Real.log_pow]
    exact Real.log_le_log hvq_pos ((div_le_iff₀ hq).mpr (by linarith))
  have hlt_m1 : Real.log (v / q) / Real.log β < ((m + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff_of_neg hden_neg, ← Real.log_pow]
    exact (Real.log_lt_log_iff hpow_m1_pos hvq_pos).mpr ((lt_div_iff₀ hq).mpr (by linarith))
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hle_m)).mpr ⟨hle_m, by simpa using hlt_m1⟩

/-- Helper bounding `l^2 + k^2/2 + k*√(4l^2 + k^2)/2 < (k + 1)^2` for `|l| < 1` and `k ≥ 1`. -/
private theorem jordan_factor_lt_succ_sq {l : ℝ} (hl : |l| < 1) {k : ℕ} (hk : 1 ≤ k) :
    l ^ 2 + (k : ℝ) ^ 2 / 2 + (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) / 2 <
      ((k : ℝ) + 1) ^ 2 := by
  have hl2 : l ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hunder : 4 * l ^ 2 + (k : ℝ) ^ 2 < ((k : ℝ) + 2) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) < (k : ℝ) + 2 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (k : ℝ) + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hunder
  have hmul_lt : (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) < (k : ℝ) * ((k : ℝ) + 2) :=
    mul_lt_mul_of_pos_left hsqrt_lt (by linarith)
  nlinarith

/-- Helper: inductive bound `r ^ (k - 1) * (k + 1)^2 ≤ r ^ (m - 1) * (m + 1)^2` when
`r * ((m + 2) / (m + 1)) ^ 2 ≤ 1`. -/
private theorem geometric_quad_decay {r : ℝ} (hr0 : 0 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    (hstep : r * ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 1) ^ 2) :
    ∀ k : ℕ, m ≤ k → r ^ (k - 1) * ((k : ℝ) + 1) ^ 2 ≤ r ^ (m - 1) * ((m : ℝ) + 1) ^ 2 := by
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction t with
  | zero => simp
  | succ t ih =>
    have hmt : m ≤ t + m := by omega
    have ih' := ih hmt
    have ht_step : r * (((t + m : ℕ) : ℝ) + 2) ^ 2 ≤ (((t + m : ℕ) : ℝ) + 1) ^ 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have htm_pos : (0 : ℝ) < ((t + m : ℕ) : ℝ) + 1 := by positivity
      have hratio : (((t + m : ℕ) : ℝ) + 2) / (((t + m : ℕ) : ℝ) + 1) ≤
          ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ htm_pos hm_pos]
        push_cast
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith
      have hratio_sq := pow_le_pow_left₀ (by positivity) hratio 2
      have hm_div : r * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 ≤ 1 := by
        rw [div_pow, mul_div_assoc', div_le_one (sq_pos_of_pos hm_pos)]
        exact hstep
      have htm_div : r * ((((t + m : ℕ) : ℝ) + 2) / (((t + m : ℕ) : ℝ) + 1)) ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left hratio_sq hr0).trans hm_div
      rw [div_pow, mul_div_assoc', div_le_one (sq_pos_of_pos htm_pos)] at htm_div
      exact htm_div
    have hpow_eq : (t + 1 + m) - 1 = ((t + m) - 1) + 1 := by omega
    rw [hpow_eq, pow_succ]
    have h1 : r ^ ((t + m) - 1) * r * (((t + 1 + m : ℕ) : ℝ) + 1) ^ 2 =
        r ^ ((t + m) - 1) * (r * (((t + m : ℕ) : ℝ) + 2) ^ 2) := by push_cast; ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left ht_step (pow_nonneg hr0 _)).trans ih'

/-- Shared extraction helper from a pre-established singleton `argmaxSet z = {k0}` and bracket
bounds on `z k0` and `β`. -/
private theorem linearExample_benchmark_extract_of_argmax {d : ℕ} (hd : 2 ≤ d) {l : ℝ}
    (hl : |l| < 1) (hl_ne : l ≠ 0) {q : ℝ} (hq : (1 - l ^ 2) ^ (-2 : ℤ) < q) {k0 m : ℕ}
    (hk0 : 1 ≤ k0) {z_lo z_hi β_lo β_hi : ℝ}
    (hL : IsDiscreteLyapunovSol (linearExampleMat d l) (pqMat d q))
    (hβ : posDefOpNorm (pqMat d q) hL.1 (linearExampleMat d l) ^ 2 ∈ Set.Ioo (0 : ℝ) 1)
    (harg_eq : argmaxSet (fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k)‖ ^ 2) = {k0})
    (hz_lo : z_lo < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2)
    (hz_hi : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2 < z_hi)
    (hz_lo_pos : 0 < z_lo) (hq_pos : 0 < q)
    (hβ_lo : β_lo < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q))
    (hβ_hi : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < β_hi)
    (hβ_lo_pos : 0 < β_lo) (hβ_hi_lt1 : β_hi < 1)
    (hub : z_hi ≤ q * β_lo ^ m) (hlb : q * β_hi ^ (m + 1) < z_lo) :
    let _hne : NeZero d := ⟨by omega⟩
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k)‖ ^ 2
    let hc : 0 < lamMaxPosDef hL.1 / lamMinPosDef hL.1 :=
      div_pos (lamMaxPosDef_pos hL.1) (lamMinPosDef_pos hL.1)
    let hP : OmegaUnit := OmegaUnit.affine hc 0
    let βP : UnitOpen := ⟨posDefOpNorm (pqMat d q) hL.1 (linearExampleMat d l) ^ 2, hβ⟩
    ksNat z = k0 ∧ Nat.floor (fuFunReal z k0 (fun _ ↦ hP) (fun _ ↦ βP)) = m := by
  intro _hne z hc hP βP
  obtain ⟨hz_lam, hz_r, _, _, hfu_eq⟩ := linearExample_lyapunov_fuFun hd hl hl_ne hq
  have hdelta : (deltaStrictSet z).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hz_lam).mpr hz_r
  have hks_mem : ksNat z ∈ argmaxSet z := (ksInf_eq_greatest_argmaxSet hz_lam hdelta).1
  rw [harg_eq, Set.mem_singleton_iff] at hks_mem
  refine ⟨hks_mem, ?_⟩
  have hfu_k0 := hfu_eq k0 hk0
  change fuFunReal z k0 (fun _ ↦ hP) (fun _ ↦ βP) = _ at hfu_k0
  rw [hfu_k0]
  let β : ℝ := (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q)
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  have hpow_m : β_lo ^ m ≤ β ^ m := pow_le_pow_left₀ hβ_lo_pos.le hβ_lo.le m
  have hpow_m1 : β ^ (m + 1) ≤ β_hi ^ (m + 1) := pow_le_pow_left₀ hβ0.le hβ_hi.le (m + 1)
  have hz_log : l ^ (2 * k0 - 2) *
      (l ^ 2 + (k0 : ℝ) ^ 2 / 2 + (k0 : ℝ) * Real.sqrt (4 * l ^ 2 + (k0 : ℝ) ^ 2) / 2) = z k0 :=
    (l2_opNorm_sq_linearExampleMat_pow hd l hk0).symm
  rw [hz_log]
  exact floor_log_div_eq_of_bounds hq_pos (hz_lo_pos.trans hz_lo) hβ0 hβ1
    ((mul_le_mul_of_nonneg_left hpow_m1 hq_pos.le).trans_lt (hlb.trans hz_lo))
    (hz_hi.le.trans (hub.trans (mul_le_mul_of_nonneg_left hpow_m hq_pos.le)))

/-- Shared extraction helper for Table `smallbenchs` benchmarks: given strict uniqueness of `k0`
as maximizer (`z k < z_lo < z k0 < z_hi` for `k ≠ k0`) and bracket bounds `β_lo < β < β_hi`
with `q * β_hi ^ (m + 1) < z_lo` and `z_hi ≤ q * β_lo ^ m`, deduces `ksNat z = k0` and
`Nat.floor (fuFunReal z k0 ...) = m`. -/
private theorem linearExample_benchmark_extract {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : |l| < 1)
    (hl_ne : l ≠ 0) {q : ℝ} (hq : (1 - l ^ 2) ^ (-2 : ℤ) < q) {k0 m : ℕ} (hk0 : 1 ≤ k0)
    {z_lo z_hi β_lo β_hi : ℝ}
    (hL : IsDiscreteLyapunovSol (linearExampleMat d l) (pqMat d q))
    (hβ : posDefOpNorm (pqMat d q) hL.1 (linearExampleMat d l) ^ 2 ∈ Set.Ioo (0 : ℝ) 1)
    (hz_lo : z_lo < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2)
    (hz_hi : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2 < z_hi)
    (hz_lt : ∀ k : ℕ, k ≠ k0 →
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (linearExampleMat d l ^ k)‖ ^ 2 < z_lo)
    (hz_lo_pos : 0 < z_lo) (hq_pos : 0 < q)
    (hβ_lo : β_lo < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q))
    (hβ_hi : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < β_hi)
    (hβ_lo_pos : 0 < β_lo) (hβ_hi_lt1 : β_hi < 1)
    (hub : z_hi ≤ q * β_lo ^ m) (hlb : q * β_hi ^ (m + 1) < z_lo) :
    let _hne : NeZero d := ⟨by omega⟩
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k)‖ ^ 2
    let hc : 0 < lamMaxPosDef hL.1 / lamMinPosDef hL.1 :=
      div_pos (lamMaxPosDef_pos hL.1) (lamMinPosDef_pos hL.1)
    let hP : OmegaUnit := OmegaUnit.affine hc 0
    let βP : UnitOpen := ⟨posDefOpNorm (pqMat d q) hL.1 (linearExampleMat d l) ^ 2, hβ⟩
    ksNat z = k0 ∧ Nat.floor (fuFunReal z k0 (fun _ ↦ hP) (fun _ ↦ βP)) = m := by
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
    (linearExampleMat d l ^ k)‖ ^ 2
  have hmax_all : ∀ k : ℕ, z k ≤ z k0 := fun k ↦
    if hk : k = k0 then hk ▸ le_rfl else (hz_lt k hk).le.trans hz_lo.le
  have hk0_arg : k0 ∈ argmaxSet z := mem_argmaxSet_iff_forall_le.mpr hmax_all
  have harg_eq : argmaxSet z = {k0} := by
    ext k
    rw [Set.mem_singleton_iff]
    constructor
    · intro hk_arg
      by_contra hne_k
      have hk_val : z k = z k0 := EReal.coe_eq_coe_iff.mp
        ((mem_argmaxSet_iff.mp hk_arg).trans (mem_argmaxSet_iff.mp hk0_arg).symm)
      linarith [hz_lt k hne_k]
    · rintro rfl; exact hk0_arg
  exact linearExample_benchmark_extract_of_argmax hd hl hl_ne hq hk0 hL hβ harg_eq hz_lo hz_hi
    hz_lo_pos hq_pos hβ_lo hβ_hi hβ_lo_pos hβ_hi_lt1 hub hlb

/-- Auxiliary choice `q = 2 * (1 - λ ^ 2) ^ (-2)` used in Table `smallbenchs`. -/
def benchQ (l : ℝ) : ℝ := 2 * (1 - l ^ 2) ^ (-2 : ℤ)

/-- `benchQ l` strictly exceeds `(1 - l ^ 2) ^ (-2)` for `|l| < 1`. -/
theorem benchQ_gt_zpow {l : ℝ} (hl : |l| < 1) :
    (1 - l ^ 2) ^ (-2 : ℤ) < benchQ l := by
  have hl2 : l ^ 2 < 1 := by
    have ⟨h1, h2⟩ := abs_lt.mp hl
    nlinarith
  have hpow : 0 < (1 - l ^ 2) ^ (-2 : ℤ) := zpow_pos (sub_pos.mpr hl2) (-2)
  dsimp [benchQ]; linarith

/-- Membership of `‖A_l‖_{P_q}^2` in `(0, 1)` for `q = benchQ l` and `2 ≤ d`, `|l| < 1`. -/
theorem bench_opNorm_sq_mem {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : |l| < 1) :
    let _hne : NeZero d := ⟨by omega⟩
    let A := linearExampleMat d l
    let P := pqMat d (benchQ l)
    let hL : IsDiscreteLyapunovSol A P :=
      isDiscreteLyapunovSol_pqMat hd hl (benchQ_gt_zpow hl)
    posDefOpNorm P hL.1 A ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  intro _hne A P hL
  refine ⟨sq_pos_of_pos (posDefOpNorm_pos_of_ne_zero P hL.1 ?_), ?_⟩
  · intro hA0
    have h0N : (0 : ℕ) ≠ d - 1 := by omega
    have hval : A ⟨0, by omega⟩ ⟨d - 1, by omega⟩ = 0 := by rw [hA0]; rfl
    simp [A, linearExampleMat_apply, Fin.ext_iff, h0N] at hval
  · have h0 := posDefOpNorm_nonneg P hL.1 A
    have h1 := posDefOpNorm_lt_one_of_isDiscreteLyapunovSol hL
    rw [sq]
    exact (mul_le_of_le_one_right h0 h1.le).trans_lt h1

/-- Helper target statement for Table `smallbenchs` benchmarks at `q = benchQ l`. -/
abbrev benchProp (d : ℕ) (hd : 2 ≤ d) (l : ℝ) (hl : |l| < 1) (k0 m : ℕ) : Prop :=
  have _hne : NeZero d := ⟨by omega⟩
  let A := linearExampleMat d l
  let P := pqMat d (benchQ l)
  let hL : IsDiscreteLyapunovSol A P :=
    isDiscreteLyapunovSol_pqMat hd hl (benchQ_gt_zpow hl)
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
  let hc : 0 < lamMaxPosDef hL.1 / lamMinPosDef hL.1 :=
    div_pos (lamMaxPosDef_pos hL.1) (lamMinPosDef_pos hL.1)
  let hP : OmegaUnit := OmegaUnit.affine hc 0
  let βP : UnitOpen := ⟨posDefOpNorm P hL.1 A ^ 2, bench_opNorm_sq_mem hd hl⟩
  ksNat z = k0 ∧ Nat.floor (fuFunReal z k0 (fun _ ↦ hP) (fun _ ↦ βP)) = m

private theorem benchmark_extract_of_q {d : ℕ} (hd : 2 ≤ d) (l : ℝ) (hl : |l| < 1)
    (hl_ne : l ≠ 0) {k0 m : ℕ} (hk0 : 1 ≤ k0) {z_lo z_hi β_lo β_hi : ℝ}
    (hz_lo : z_lo < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2)
    (hz_hi : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2 < z_hi)
    (hz_lt : ∀ k : ℕ, k ≠ k0 →
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (linearExampleMat d l ^ k)‖ ^ 2 < z_lo)
    (hz_lo_pos : 0 < z_lo)
    (hβ_lo : let q := benchQ l
      β_lo < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q))
    (hβ_hi : let q := benchQ l
      (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < β_hi)
    (hβ_lo_pos : 0 < β_lo) (hβ_hi_lt1 : β_hi < 1)
    (hub : z_hi ≤ benchQ l * β_lo ^ m)
    (hlb : benchQ l * β_hi ^ (m + 1) < z_lo) :
    benchProp d hd l hl k0 m := by
  have _hne : NeZero d := ⟨by omega⟩
  have ha : 0 < 1 - l ^ 2 := by
    have ⟨h1, h2⟩ := abs_lt.mp hl
    nlinarith
  have hpow : 0 < (1 - l ^ 2) ^ (-2 : ℤ) := zpow_pos ha (-2)
  have hq : (1 - l ^ 2) ^ (-2 : ℤ) < benchQ l := benchQ_gt_zpow hl
  have hq_pos : 0 < benchQ l := hpow.trans hq
  exact linearExample_benchmark_extract hd hl hl_ne hq hk0
    (isDiscreteLyapunovSol_pqMat hd hl hq) (bench_opNorm_sq_mem hd hl)
    hz_lo hz_hi hz_lt hz_lo_pos hq_pos hβ_lo hβ_hi hβ_lo_pos hβ_hi_lt1 hub hlb

/-- Numerical benchmark verification at `λ = 1 / 2` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 1` and `Nat.floor (fuFunReal z 1 ...) = 2` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_one_half {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (1 / 2) (by norm_num) 1 2 := by
  let _hne : NeZero d := ⟨by omega⟩
  let l : ℝ := 1 / 2
  let q : ℝ := benchQ l
  let A := linearExampleMat d l
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
  have hz1_eq : z 1 = 3 / 4 + Real.sqrt 2 / 2 := by
    dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l le_rfl]; dsimp [l]
    norm_num
  have hsqrt2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_hi : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hz_tail : ∀ k : ℕ, k ≠ 1 → z k < 1457 / 1000 := by
    intro k hk
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := by omega
      dsimp [z]; rw [pow_zero, map_one, norm_one, one_pow]; norm_num
    · exact False.elim (hk rfl)
    · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
      · have hz2 : z 2 = (1 / 4 : ℝ) * (9 / 4 + Real.sqrt 5) := by
          dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]; dsimp [l]
          norm_num
        have hs5 : Real.sqrt 5 < 23 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      · rcases Nat.eq_or_lt_of_le hk3 with rfl | hk4
        · have hz3 : z 3 = (1 / 16 : ℝ) * (19 / 4 + 3 * Real.sqrt 10 / 2) := by
            dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]; dsimp [l]
            norm_num
          have hs10 : Real.sqrt 10 < 32 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
        · have hub1 : z k < (1 / 4 : ℝ) ^ (k - 1) * ((k : ℝ) + 1) ^ 2 := by
            dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]
            rw [show l ^ (2 * k - 2) = (1 / 4 : ℝ) ^ (k - 1) by
              rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]; dsimp [l]; norm_num]
            exact mul_lt_mul_of_pos_left
              (jordan_factor_lt_succ_sq (by dsimp [l]; norm_num) (by omega)) (by positivity)
          have hdecay := geometric_quad_decay (r := (1 / 4 : ℝ)) (by norm_num) (m := 4)
            (by norm_num) (by norm_num) k hk4
          have h4 : (1 / 4 : ℝ) ^ (4 - 1) * ((4 : ℝ) + 1) ^ 2 < 1457 / 1000 := by norm_num
          linarith
  have hq_val : q = 32 / 9 := by dsimp [q, benchQ, l]; norm_num
  have hβ_eq : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) =
      (25 + 3 * Real.sqrt 41) / 64 := by
    rw [hq_val, show 1 + 4 * l ^ 2 * (32 / 9) = 41 / 9 by dsimp [l]; norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show 1 + 2 * (32 / 9) * l ^ 2 = 25 / 9 by dsimp [l]; norm_num]
    ring
  have hs41_lo : (64 / 10 : ℝ) < Real.sqrt 41 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs41_hi : Real.sqrt 41 < 641 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hz1_lo : (1457 / 1000 : ℝ) < z 1 := by rw [hz1_eq]; linarith
  have hz1_hi : z 1 < 1458 / 1000 := by rw [hz1_eq]; linarith
  have hβ_lo' : 442 / 640 < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
    rw [hβ_eq]; linarith
  have hβ_hi' : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < 4423 / 6400 := by
    rw [hβ_eq]; linarith
  exact benchmark_extract_of_q hd l (by dsimp [l]; norm_num) (by dsimp [l]; norm_num) le_rfl
    (z_lo := 1457 / 1000) (z_hi := 1458 / 1000) (β_lo := 442 / 640) (β_hi := 4423 / 6400)
    (m := 2) hz1_lo hz1_hi hz_tail (by norm_num) hβ_lo' hβ_hi' (by norm_num) (by norm_num)
    (by change _ ≤ q * _; rw [hq_val]; norm_num) (by change q * _ < _; rw [hq_val]; norm_num)

/-- Numerical benchmark verification at `λ = 3 / 4` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 3` and `Nat.floor (fuFunReal z 3 ...) = 7` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_three_fourths {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (3 / 4) (by norm_num) 3 7 := by
  let _hne : NeZero d := ⟨by omega⟩
  let l : ℝ := 3 / 4
  let q : ℝ := benchQ l
  let A := linearExampleMat d l
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
  have hsqrt5_lo : (223 / 100 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_hi : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hz3_eq : z 3 = (81 / 256 : ℝ) * (81 / 16 + 9 * Real.sqrt 5 / 4) := by
    dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]; dsimp [l]
    have h45 : Real.sqrt (4 * (3 / 4 : ℝ) ^ 2 + ((3 : ℕ) : ℝ) ^ 2) = 3 * Real.sqrt 5 / 2 := by
      rw [show (4 * (3 / 4 : ℝ) ^ 2 + ((3 : ℕ) : ℝ) ^ 2) = (3 / 2) ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
    push_cast at h45 ⊢
    rw [h45]; ring
  have hz_lt : ∀ k : ℕ, k ≠ 3 → z k < 318 / 100 := by
    intro k hk
    rcases Nat.lt_trichotomy k 3 with hk3 | rfl | hk4
    · interval_cases k
      · dsimp [z]; rw [pow_zero, map_one, norm_one, one_pow]; norm_num
      · have hz1 : z 1 = 17 / 16 + Real.sqrt 13 / 4 := by
          dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l le_rfl]; dsimp [l]
          have h13 : Real.sqrt (4 * (3 / 4 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = Real.sqrt 13 / 2 := by
            rw [show (4 * (3 / 4 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = (1 / 2) ^ 2 * 13 by norm_num,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
          push_cast at h13 ⊢
          rw [h13]; ring
        have hs13 : Real.sqrt 13 < 37 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      · have hz2 : z 2 = 729 / 256 := by
          dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]; dsimp [l]
          have h2 : Real.sqrt (4 * (3 / 4 : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2) = 5 / 2 := by
            rw [show (4 * (3 / 4 : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2) = (5 / 2) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          push_cast at h2 ⊢
          rw [h2]; ring
        linarith
    · exact False.elim (hk rfl)
    · rcases Nat.eq_or_lt_of_le hk4 with rfl | hk5
      · have hz4 : z 4 = (729 / 4096 : ℝ) * (137 / 16 + Real.sqrt 73) := by
          dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]; dsimp [l]
          have h73 : Real.sqrt (4 * (3 / 4 : ℝ) ^ 2 + ((4 : ℕ) : ℝ) ^ 2) = Real.sqrt 73 / 2 := by
            rw [show (4 * (3 / 4 : ℝ) ^ 2 + ((4 : ℕ) : ℝ) ^ 2) = (1 / 2) ^ 2 * 73 by norm_num,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
          push_cast at h73 ⊢
          rw [h73]; ring
        have hs73 : Real.sqrt 73 < 86 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      · rcases Nat.eq_or_lt_of_le hk5 with rfl | hk6
        · have hz5 : z 5 = (6561 / 65536 : ℝ) * (209 / 16 + 5 * Real.sqrt 109 / 4) := by
            dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]; dsimp [l]
            have h109 : Real.sqrt (4 * (3 / 4 : ℝ) ^ 2 + ((5 : ℕ) : ℝ) ^ 2) =
                Real.sqrt 109 / 2 := by
              rw [show (4 * (3 / 4 : ℝ) ^ 2 + ((5 : ℕ) : ℝ) ^ 2) = (1 / 2) ^ 2 * 109 by norm_num,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
            push_cast at h109 ⊢
            rw [h109]; ring
          have hs109 : Real.sqrt 109 < 105 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
        · have hub1 : z k < (9 / 16 : ℝ) ^ (k - 1) * ((k : ℝ) + 1) ^ 2 := by
            dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]
            rw [show l ^ (2 * k - 2) = (9 / 16 : ℝ) ^ (k - 1) by
              rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]; dsimp [l]; norm_num]
            exact mul_lt_mul_of_pos_left
              (jordan_factor_lt_succ_sq (by dsimp [l]; norm_num) (by omega)) (by positivity)
          have hdecay := geometric_quad_decay (r := (9 / 16 : ℝ)) (by norm_num) (m := 6)
            (by norm_num) (by norm_num) k hk6
          have h6 : (9 / 16 : ℝ) ^ (6 - 1) * ((6 : ℝ) + 1) ^ 2 < 318 / 100 := by norm_num
          linarith
  have hq_val : q = 512 / 49 := by dsimp [q, benchQ, l]; norm_num
  have hβ_eq : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) =
      (625 + 7 * Real.sqrt 1201) / 1024 := by
    rw [hq_val, show 1 + 4 * l ^ 2 * (512 / 49) = 1201 / 49 by dsimp [l]; norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 49 = 7 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show 1 + 2 * (512 / 49) * l ^ 2 = 625 / 49 by dsimp [l]; norm_num]
    ring
  have hs1201_lo : (346 / 10 : ℝ) < Real.sqrt 1201 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs1201_hi : Real.sqrt 1201 < 347 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hz3_lo : (318 / 100 : ℝ) < z 3 := by rw [hz3_eq]; linarith
  have hz3_hi : z 3 < 32 / 10 := by rw [hz3_eq]; linarith
  have hβ_lo' : 8672 / 10240 < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
    rw [hβ_eq]; linarith
  have hβ_hi' : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < 8679 / 10240 := by
    rw [hβ_eq]; linarith
  exact benchmark_extract_of_q hd l (by dsimp [l]; norm_num) (by dsimp [l]; norm_num) (by omega)
    (z_lo := 318 / 100) (z_hi := 32 / 10) (β_lo := 8672 / 10240) (β_hi := 8679 / 10240)
    (m := 7) hz3_lo hz3_hi hz_lt (by norm_num) hβ_lo' hβ_hi' (by norm_num) (by norm_num)
    (by change _ ≤ q * _; rw [hq_val]; norm_num) (by change q * _ < _; rw [hq_val]; norm_num)

/-- Helper for small `λ` (`|l| ≤ 1/4`) tail bound `z k < 1` for `k ≥ 2`. -/
private theorem linearExample_small_tail_lt_one {d : ℕ} (hd : 2 ≤ d) {l : ℝ}
    (hl : |l| ≤ 1 / 4) (hl_ne : l ≠ 0) :
    ∀ k : ℕ, k ≠ 1 →
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (linearExampleMat d l ^ k)‖ ^ 2 < 1 + l ^ 2 := by
  intro k hk
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    rw [pow_zero, map_one]
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [norm_one, one_pow]
    linarith [sq_pos_of_ne_zero hl_ne]
  · exact False.elim (hk rfl)
  · have hl_lt1 : |l| < 1 := hl.trans_lt (by norm_num)
    have hl2 : l ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
    have hub1 : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (linearExampleMat d l ^ k)‖ ^ 2 <
        (1 / 16 : ℝ) ^ (k - 1) * ((k : ℝ) + 1) ^ 2 := by
      rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]
      have hpow : l ^ (2 * k - 2) ≤ (1 / 16 : ℝ) ^ (k - 1) := by
        rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg l) hl2 _
      have hfac := jordan_factor_lt_succ_sq hl_lt1 (by omega : 1 ≤ k)
      have hfac_pos : 0 < l ^ 2 + (k : ℝ) ^ 2 / 2 +
          (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) / 2 := by positivity
      calc l ^ (2 * k - 2) *
            (l ^ 2 + (k : ℝ) ^ 2 / 2 + (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) / 2)
          ≤ (1 / 16 : ℝ) ^ (k - 1) *
              (l ^ 2 + (k : ℝ) ^ 2 / 2 + (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hpow hfac_pos.le
        _ < (1 / 16 : ℝ) ^ (k - 1) * ((k : ℝ) + 1) ^ 2 :=
            mul_lt_mul_of_pos_left hfac (by positivity)
    have hdecay := geometric_quad_decay (r := (1 / 16 : ℝ)) (by norm_num) (m := 2)
      (by norm_num) (by norm_num) k hk2
    have h2 : (1 / 16 : ℝ) ^ (2 - 1) * ((2 : ℝ) + 1) ^ 2 < 1 := by norm_num
    linarith [sq_nonneg l]

/-- Numerical benchmark verification at `λ = 1 / 10` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 1` and `Nat.floor (fuFunReal z 1 ...) = 1` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_one_tenth {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (1 / 10) (by norm_num) 1 1 := by
  let _hne : NeZero d := ⟨by omega⟩
  let l : ℝ := 1 / 10
  let q : ℝ := benchQ l
  let A := linearExampleMat d l
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
  have hz1_eq : z 1 = 51 / 100 + Real.sqrt 104 / 20 := by
    dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l le_rfl]; dsimp [l]
    have h104 : Real.sqrt (4 * (1 / 10 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = Real.sqrt 104 / 10 := by
      rw [show (4 * (1 / 10 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = (1 / 10) ^ 2 * 104 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
    rw [h104]; norm_num; ring
  have hs104_lo : (101 / 10 : ℝ) < Real.sqrt 104 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs104_hi : Real.sqrt 104 < 102 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq_val : q = 20000 / 9801 := by dsimp [q, benchQ, l]; norm_num
  have hβ_eq : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) =
      (10201 + 99 * Real.sqrt 10601) / 40000 := by
    rw [hq_val, show 1 + 4 * l ^ 2 * (20000 / 9801) = 10601 / 9801 by dsimp [l]; norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 9801 = 99 by
        rw [show (9801 : ℝ) = 99 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show 1 + 2 * (20000 / 9801) * l ^ 2 = 10201 / 9801 by dsimp [l]; norm_num]
    ring
  have hs10601_lo : (102 : ℝ) < Real.sqrt 10601 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs10601_hi : Real.sqrt 10601 < 103 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have htail : ∀ k : ℕ, k ≠ 1 → z k < 101 / 100 := by
    intro k hk
    have h1 := linearExample_small_tail_lt_one hd (l := 1 / 10) (by norm_num) (by norm_num) k hk
    exact lt_of_lt_of_le h1 (by norm_num)
  have hz1_lo : (101 / 100 : ℝ) < z 1 := by rw [hz1_eq]; linarith
  have hz1_hi : z 1 < 102 / 100 := by rw [hz1_eq]; linarith
  have hβ_lo' : 20299 / 40000 < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
    rw [hβ_eq]; linarith
  have hβ_hi' : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < 20398 / 40000 := by
    rw [hβ_eq]; linarith
  exact benchmark_extract_of_q hd l (by dsimp [l]; norm_num) (by dsimp [l]; norm_num) le_rfl
    (z_lo := 101 / 100) (z_hi := 102 / 100) (β_lo := 20299 / 40000) (β_hi := 20398 / 40000)
    (m := 1) hz1_lo hz1_hi htail (by norm_num) hβ_lo' hβ_hi' (by norm_num) (by norm_num)
    (by change _ ≤ q * _; rw [hq_val]; norm_num) (by change q * _ < _; rw [hq_val]; norm_num)

/-- Numerical benchmark verification at `λ = 1 / 4` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 1` and `Nat.floor (fuFunReal z 1 ...) = 1` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_one_fourth {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (1 / 4) (by norm_num) 1 1 := by
  let _hne : NeZero d := ⟨by omega⟩
  let l : ℝ := 1 / 4
  let q : ℝ := benchQ l
  let A := linearExampleMat d l
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
  have hz1_eq : z 1 = 9 / 16 + Real.sqrt 5 / 4 := by
    dsimp [z, A]; rw [l2_opNorm_sq_linearExampleMat_pow hd l le_rfl]; dsimp [l]
    have h5 : Real.sqrt (4 * (1 / 4 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
      rw [show (4 * (1 / 4 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = (1 / 2) ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
    rw [h5]; norm_num; ring
  have hs5_lo : (223 / 100 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq_val : q = 512 / 225 := by dsimp [q, benchQ, l]; norm_num
  have hβ_eq : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) =
      (289 + 15 * Real.sqrt 353) / 1024 := by
    rw [hq_val, show 1 + 4 * l ^ 2 * (512 / 225) = 353 / 225 by dsimp [l]; norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 225 = 15 by
        rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show 1 + 2 * (512 / 225) * l ^ 2 = 289 / 225 by dsimp [l]; norm_num]
    ring
  have hs353_lo : (187 / 10 : ℝ) < Real.sqrt 353 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs353_hi : Real.sqrt 353 < 188 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have htail : ∀ k : ℕ, k ≠ 1 → z k < 10625 / 10000 := by
    intro k hk
    have h1 := linearExample_small_tail_lt_one hd (l := 1 / 4) (by norm_num) (by norm_num) k hk
    exact lt_of_lt_of_le h1 (by norm_num)
  have hz1_lo : (10625 / 10000 : ℝ) < z 1 := by rw [hz1_eq]; linarith
  have hz1_hi : z 1 < 1125 / 1000 := by rw [hz1_eq]; linarith
  have hβ_lo' : 5695 / 10240 < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
    rw [hβ_eq]; linarith
  have hβ_hi' : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < 571 / 1024 := by
    rw [hβ_eq]; linarith
  exact benchmark_extract_of_q hd l (by dsimp [l]; norm_num) (by dsimp [l]; norm_num) le_rfl
    (z_lo := 10625 / 10000) (z_hi := 1125 / 1000) (β_lo := 5695 / 10240) (β_hi := 571 / 1024)
    (m := 1) hz1_lo hz1_hi htail (by norm_num) hβ_lo' hβ_hi' (by norm_num) (by norm_num)
    (by change _ ≤ q * _; rw [hq_val]; norm_num) (by change q * _ < _; rw [hq_val]; norm_num)

/-- General unimodality theorem for `λ = k0 / (k0 + 1)` with `4 ≤ k0` and `2 ≤ d`:
the norm-squared sequence `z k = ‖A_λ ^ k‖_2^2` strictly increases up to `k0`, strictly decreases
from `k0` onwards, and satisfies `argmaxSet z = {k0}` and `ksNat z = k0`. -/
theorem linearExample_argmax_eq_singleton_of_ratio {d k0 : ℕ} (hd : 2 ≤ d) (hk0 : 4 ≤ k0) :
    let l : ℝ := (k0 : ℝ) / ((k0 : ℝ) + 1)
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k)‖ ^ 2
    argmaxSet z = {k0} ∧ ksNat z = k0 := by
  intro l z
  have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by exact_mod_cast (by omega : 0 < k0)
  have hk01_pos : (0 : ℝ) < (k0 : ℝ) + 1 := by positivity
  have hl_pos : 0 < l := div_pos hk0_pos hk01_pos
  have hl_lt1 : l < 1 := (div_lt_one hk01_pos).mpr (by linarith)
  have hl_abs : |l| < 1 := abs_lt.mpr ⟨by linarith, hl_lt1⟩
  let g : ℕ → ℝ := fun k ↦
    l ^ (k - 1) * (((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2)) / 2)
  have hg_pos : ∀ k : ℕ, 0 < g k := fun k ↦ by
    dsimp [g]
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    positivity
  have hz_eq_sq : ∀ k : ℕ, 1 ≤ k → z k = g k ^ 2 := by
    intro k hk
    dsimp [z, g]
    rw [l2_opNorm_sq_linearExampleMat_pow hd l hk, mul_pow, ← pow_mul,
      show (k - 1) * 2 = 2 * k - 2 by omega]
    congr 1
    have hsq : Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) ^ 2 = (k : ℝ) ^ 2 + 4 * l ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [show 4 * l ^ 2 + (k : ℝ) ^ 2 = (k : ℝ) ^ 2 + 4 * l ^ 2 by ring]
    calc l ^ 2 + (k : ℝ) ^ 2 / 2 + (k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) / 2
        = ((k : ℝ) ^ 2 + 2 * (k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) +
            Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) ^ 2) / 4 := by rw [hsq]; ring
      _ = (((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2)) / 2) ^ 2 := by ring
  have hz0_eq : z 0 = 1 := by
    dsimp [z]
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [pow_zero, map_one, norm_one, one_pow]
  have hz0_lt_z1 : z 0 < z 1 := by
    rw [hz0_eq, hz_eq_sq 1 le_rfl]
    have hs1 : 1 < Real.sqrt (1 + 4 * l ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith [sq_pos_of_pos hl_pos]
    have hg1 : 1 < g 1 := by
      dsimp [g]
      rw [pow_zero, one_mul, Nat.cast_one, one_pow]
      linarith
    nlinarith
  have hg_inc : ∀ k : ℕ, 1 ≤ k → k < k0 → g k < g (k + 1) := by
    intro k hk hk_lt
    have hpow_eq : l ^ k = l ^ (k - 1) * l := by
      rw [← pow_succ, show (k - 1) + 1 = k by omega]
    dsimp [g]
    rw [hpow_eq]
    have hpref : 0 < l ^ (k - 1) / 2 := by positivity
    have hlin : (k : ℝ) < l * ((k : ℝ) + 1) := by
      have hdiff : ((k0 : ℝ) + 1) * (l * ((k : ℝ) + 1) - (k : ℝ)) = (k0 : ℝ) - (k : ℝ) := by
        dsimp [l]; field_simp [hk01_pos.ne']; ring
      have hpos_num : (0 : ℝ) < (k0 : ℝ) - (k : ℝ) := by
        have hlt : (k : ℝ) < (k0 : ℝ) := by exact_mod_cast hk_lt
        linarith
      linarith [pos_of_mul_pos_right (hdiff ▸ hpos_num) hk01_pos.le]
    have hrad : Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) <
        l * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) := by
      have hmul_sqrt : l * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) =
          Real.sqrt (l ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl_pos.le]
      rw [hmul_sqrt]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hnum_pos : 0 < l ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) -
          ((k : ℝ) ^ 2 + 4 * l ^ 2) := by
        let j : ℕ := k - 1
        let s : ℕ := k0 - 1 - k
        have hj_eq : k = j + 1 := by omega
        have hk0_eq : k0 = j + s + 2 := by omega
        have hjs : 2 ≤ j + s := by omega
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        have hjsR : (2 : ℝ) ≤ (j : ℝ) + (s : ℝ) := by exact_mod_cast hjs
        have hquad : (84 : ℝ) ≤ 21 * (j : ℝ) ^ 2 + 108 * (j : ℝ) * (s : ℝ) + 42 * (s : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((j : ℝ) + (s : ℝ))]
        have hpoly : ((k0 : ℝ) + 1) ^ 4 *
            (l ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) - ((k : ℝ) ^ 2 + 4 * l ^ 2)) =
            2 * (j : ℝ) ^ 4 * (s : ℝ) + 2 * (j : ℝ) ^ 4 + 6 * (j : ℝ) ^ 3 * (s : ℝ) ^ 2 +
              26 * (j : ℝ) ^ 3 * (s : ℝ) + 12 * (j : ℝ) ^ 3 + 6 * (j : ℝ) ^ 2 * (s : ℝ) ^ 3 +
              49 * (j : ℝ) ^ 2 * (s : ℝ) ^ 2 + 92 * (j : ℝ) ^ 2 * (s : ℝ) +
              2 * (j : ℝ) * (s : ℝ) ^ 4 + 28 * (j : ℝ) * (s : ℝ) ^ 3 +
              100 * (j : ℝ) * (s : ℝ) ^ 2 + 2 * (j : ℝ) + 3 * (s : ℝ) ^ 4 +
              20 * (s : ℝ) ^ 3 + 20 * (s : ℝ) +
              (21 * (j : ℝ) ^ 2 + 108 * (j : ℝ) * (s : ℝ) + 42 * (s : ℝ) ^ 2 - 17) := by
          have hkR : (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj_eq
          have hk0R : (k0 : ℝ) = (j : ℝ) + (s : ℝ) + 2 := by exact_mod_cast hk0_eq
          push_cast
          dsimp [l]
          field_simp [hk01_pos.ne']
          rw [hkR, hk0R]
          ring
        have hprod_pos : 0 < ((k0 : ℝ) + 1) ^ 4 *
            (l ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) - ((k : ℝ) ^ 2 + 4 * l ^ 2)) := by
          rw [hpoly]
          have hrest : 0 ≤ 2 * (j : ℝ) ^ 4 * (s : ℝ) + 2 * (j : ℝ) ^ 4 +
              6 * (j : ℝ) ^ 3 * (s : ℝ) ^ 2 + 26 * (j : ℝ) ^ 3 * (s : ℝ) + 12 * (j : ℝ) ^ 3 +
              6 * (j : ℝ) ^ 2 * (s : ℝ) ^ 3 + 49 * (j : ℝ) ^ 2 * (s : ℝ) ^ 2 +
              92 * (j : ℝ) ^ 2 * (s : ℝ) + 2 * (j : ℝ) * (s : ℝ) ^ 4 +
              28 * (j : ℝ) * (s : ℝ) ^ 3 + 100 * (j : ℝ) * (s : ℝ) ^ 2 + 2 * (j : ℝ) +
              3 * (s : ℝ) ^ 4 + 20 * (s : ℝ) ^ 3 + 20 * (s : ℝ) := by positivity
          linarith
        exact pos_of_mul_pos_right hprod_pos (by positivity)
      linarith
    have hsum_lt : (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) <
        l * (((k + 1 : ℕ) : ℝ) + Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2)) := by
      push_cast at hrad ⊢; linarith
    have hmul := mul_lt_mul_of_pos_left hsum_lt hpref
    calc l ^ (k - 1) * (((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2)) / 2)
        = (l ^ (k - 1) / 2) * ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2)) := by ring
      _ < (l ^ (k - 1) / 2) *
            (l * (((k + 1 : ℕ) : ℝ) + Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2))) := hmul
      _ = l ^ (k - 1) * l *
            ((((k + 1 : ℕ) : ℝ) + Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2)) / 2) := by ring
  have hg_dec : ∀ k : ℕ, k0 ≤ k → g (k + 1) < g k := by
    intro k hk_ge
    have hk1 : 1 ≤ k := (by omega : 1 ≤ 4).trans (hk0.trans hk_ge)
    have hpow_eq : l ^ k = l ^ (k - 1) * l := by
      rw [← pow_succ, show (k - 1) + 1 = k by omega]
    dsimp [g]
    rw [hpow_eq]
    have hpref : 0 < l ^ (k - 1) / 2 := by positivity
    have hlin : l * ((k : ℝ) + 1) ≤ (k : ℝ) := by
      have hdiff : ((k0 : ℝ) + 1) * ((k : ℝ) - l * ((k : ℝ) + 1)) = (k : ℝ) - (k0 : ℝ) := by
        dsimp [l]; field_simp [hk01_pos.ne']; ring
      have hnonneg : (0 : ℝ) ≤ (k : ℝ) - (k0 : ℝ) := by
        have hle : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      linarith [nonneg_of_mul_nonneg_right (hdiff ▸ hnonneg) hk01_pos]
    have hrad : l * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) <
        Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) := by
      have hmul_sqrt : l * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2) =
          Real.sqrt (l ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl_pos.le]
      rw [hmul_sqrt]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hsq_le : l ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
        have hlin' : l * ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; exact hlin
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hlin' 2
      have h4_pos : 0 < 4 * l ^ 2 * (1 - l ^ 2) := by
        have hl2_lt : l ^ 2 < 1 := by nlinarith
        nlinarith [sq_pos_of_pos hl_pos]
      nlinarith
    have hsum_lt : l * (((k + 1 : ℕ) : ℝ) + Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2)) <
        (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2) := by
      push_cast at hrad ⊢; linarith
    have hmul := mul_lt_mul_of_pos_left hsum_lt hpref
    calc l ^ (k - 1) * l *
          ((((k + 1 : ℕ) : ℝ) + Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2)) / 2)
        = (l ^ (k - 1) / 2) *
            (l * (((k + 1 : ℕ) : ℝ) + Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + 4 * l ^ 2))) := by ring
      _ < (l ^ (k - 1) / 2) * ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2)) := hmul
      _ = l ^ (k - 1) * (((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * l ^ 2)) / 2) := by ring
  have hz_inc : ∀ k : ℕ, 1 ≤ k → k ≤ k0 → z k ≤ z k0 := by
    intro k hk hkle
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hkle
    have hchain : ∀ m : ℕ, k + m ≤ k0 → g k ≤ g (k + m) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm1 : k + m < k0 := by omega
        exact (ih hm1.le).trans (hg_inc (k + m) (by omega) hm1).le
    have hgk : g k ≤ g k0 := by
      have hk0_eq : k0 = k + t := by omega
      rw [hk0_eq]
      exact hchain t (by omega)
    rw [hz_eq_sq k hk, hz_eq_sq k0 (by omega)]
    exact pow_le_pow_left₀ (hg_pos k).le hgk 2
  have hz_strict_lt_left : ∀ k : ℕ, k < k0 → z k < z k0 := by
    intro k hkl
    rcases eq_or_ne k 0 with rfl | hk_pos
    · exact hz0_lt_z1.trans_le (hz_inc 1 le_rfl (by omega))
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_pos
      have hgk : g k < g k0 :=
        (hg_inc k hk1 hkl).trans_le (by
          have hk1_le : k + 1 ≤ k0 := hkl
          have hzle := hz_inc (k + 1) (by omega) hk1_le
          rw [hz_eq_sq (k + 1) (by omega), hz_eq_sq k0 (by omega)] at hzle
          exact le_of_pow_le_pow_left₀ two_ne_zero (hg_pos k0).le hzle)
      rw [hz_eq_sq k hk1, hz_eq_sq k0 (by omega)]
      nlinarith [hg_pos k, hg_pos k0]
  have hz_strict_lt_right : ∀ k : ℕ, k0 < k → z k < z k0 := by
    intro k hkr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k0 + 1 ≤ k)
    have hdec_chain : ∀ m : ℕ, g (m + k0 + 1) < g k0 := by
      intro m
      induction m with
      | zero => simpa using hg_dec k0 le_rfl
      | succ m ih =>
        have hstep := hg_dec (m + k0 + 1) (by omega)
        rw [show m + k0 + 1 + 1 = (m + 1) + k0 + 1 by ring] at hstep
        exact hstep.trans ih
    have hgk : g (t + (k0 + 1)) < g k0 := by
      simpa [Nat.add_assoc] using hdec_chain t
    rw [hz_eq_sq (t + (k0 + 1)) (by omega), hz_eq_sq k0 (by omega)]
    nlinarith [hg_pos (t + (k0 + 1)), hg_pos k0]
  have hz_strict : ∀ k : ℕ, k ≠ k0 → z k < z k0 := fun k hk ↦
    (lt_or_gt_of_ne hk).elim (hz_strict_lt_left k) (hz_strict_lt_right k)
  have hmax_all : ∀ k : ℕ, z k ≤ z k0 := fun k ↦
    if hk : k = k0 then hk ▸ le_rfl else (hz_strict k hk).le
  have hk0_arg : k0 ∈ argmaxSet z := mem_argmaxSet_iff_forall_le.mpr hmax_all
  have harg_eq : argmaxSet z = {k0} := by
    ext k
    rw [Set.mem_singleton_iff]
    constructor
    · intro hk_arg
      by_contra hne_k
      have hk_val : z k = z k0 := EReal.coe_eq_coe_iff.mp
        ((mem_argmaxSet_iff.mp hk_arg).trans (mem_argmaxSet_iff.mp hk0_arg).symm)
      linarith [hz_strict k hne_k]
    · rintro rfl; exact hk0_arg
  obtain ⟨hz_lam, hz_r, _, _, _⟩ := linearExample_lyapunov_fuFun hd hl_abs hl_pos.ne'
    (by
      have hpow : 0 < (1 - l ^ 2) ^ (-2 : ℤ) := zpow_pos (sub_pos.mpr (by nlinarith)) (-2)
      change (1 - l ^ 2) ^ (-2 : ℤ) < 2 * (1 - l ^ 2) ^ (-2 : ℤ)
      linarith) (q := benchQ l)
  have hdelta : (deltaStrictSet z).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hz_lam).mpr hz_r
  have hks_mem : ksNat z ∈ argmaxSet z := (ksInf_eq_greatest_argmaxSet hz_lam hdelta).1
  rw [harg_eq, Set.mem_singleton_iff] at hks_mem
  exact ⟨harg_eq, hks_mem⟩

/-- Fixed-point binary exponentiation rounding down: `fpPowDownAux B a fuel n / B ≤ x^n`
whenever `0 < B` and `(a : ℝ) / B ≤ x`. -/
private def fpPowDownAux (B a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => B
  | fuel + 1, m + 1 =>
    if (m + 1) % 2 = 0 then
      let h := fpPowDownAux B a fuel ((m + 1) / 2)
      (h * h) / B
    else
      let p := fpPowDownAux B a fuel m
      (p * a) / B

private theorem fpPowDownAux_le {B a : ℕ} (hB : 0 < B) {x : ℝ}
    (hax : (a : ℝ) / (B : ℝ) ≤ x) :
    ∀ fuel n : ℕ, ((fpPowDownAux B a fuel n : ℝ) / (B : ℝ)) ≤ x ^ n := by
  intro fuel
  have hx0 : 0 ≤ x := le_trans (by positivity) hax
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  induction fuel with
  | zero =>
    intro n
    simp only [fpPowDownAux, Nat.cast_zero, zero_div]
    exact pow_nonneg hx0 n
  | succ fuel ih =>
    intro n
    cases n with
    | zero => simp only [fpPowDownAux, div_self hB_pos.ne', pow_zero, le_refl]
    | succ m =>
      dsimp [fpPowDownAux]
      split_ifs with heven
      · set h := fpPowDownAux B a fuel ((m + 1) / 2)
        have h_ih : (h : ℝ) / (B : ℝ) ≤ x ^ ((m + 1) / 2) := ih ((m + 1) / 2)
        have hsq : ((h : ℝ) / (B : ℝ)) ^ 2 ≤ x ^ (m + 1) := by
          have hpow2 : (x ^ ((m + 1) / 2)) ^ 2 = x ^ (m + 1) := by
            rw [← pow_mul]; congr 1; omega
          rw [← hpow2]
          exact pow_le_pow_left₀ (by positivity) h_ih 2
        have hdiv : (((h * h) / B : ℕ) : ℝ) / (B : ℝ) ≤ ((h : ℝ) / (B : ℝ)) ^ 2 := by
          have hnat : ((h * h) / B : ℕ) * B ≤ h * h := Nat.div_mul_le_self (h * h) B
          have hreal : (((h * h) / B : ℕ) : ℝ) * (B : ℝ) ≤ (h : ℝ) * (h : ℝ) := by
            exact_mod_cast hnat
          rw [div_pow, div_le_div_iff₀ hB_pos (sq_pos_of_pos hB_pos), sq (B : ℝ)]
          nlinarith
        exact hdiv.trans hsq
      · set p := fpPowDownAux B a fuel m
        have h_ih : (p : ℝ) / (B : ℝ) ≤ x ^ m := ih m
        have hmul : ((p : ℝ) / (B : ℝ)) * ((a : ℝ) / (B : ℝ)) ≤ x ^ (m + 1) := by
          rw [pow_succ]
          exact mul_le_mul h_ih hax (by positivity) (pow_nonneg hx0 m)
        have hdiv : (((p * a) / B : ℕ) : ℝ) / (B : ℝ) ≤
            ((p : ℝ) / (B : ℝ)) * ((a : ℝ) / (B : ℝ)) := by
          have hnat : ((p * a) / B : ℕ) * B ≤ p * a := Nat.div_mul_le_self (p * a) B
          have hreal : (((p * a) / B : ℕ) : ℝ) * (B : ℝ) ≤ (p : ℝ) * (a : ℝ) := by
            exact_mod_cast hnat
          rw [div_mul_div_comm, div_le_div_iff₀ hB_pos (mul_pos hB_pos hB_pos)]
          nlinarith
        exact hdiv.trans hmul

/-- Fixed-point binary exponentiation rounding up: `x^n ≤ fpPowUpAux B a fuel n / B`
whenever `0 < B`, `0 ≤ x ≤ 1`, and `x ≤ (a : ℝ) / B`. -/
private def fpPowUpAux (B a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => B
  | _ + 1, 0 => B
  | fuel + 1, m + 1 =>
    if (m + 1) % 2 = 0 then
      let h := fpPowUpAux B a fuel ((m + 1) / 2)
      (h * h + B - 1) / B
    else
      let p := fpPowUpAux B a fuel m
      (p * a + B - 1) / B

private theorem nat_le_ceil_div_mul {u B : ℕ} (hB : 0 < B) : u ≤ ((u + B - 1) / B) * B := by
  have hmod := Nat.div_add_mod (u + B - 1) B
  have hlt := Nat.mod_lt (u + B - 1) hB
  rw [mul_comm B ((u + B - 1) / B)] at hmod
  omega

private theorem le_fpPowUpAux {B a : ℕ} (hB : 0 < B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxa : x ≤ (a : ℝ) / (B : ℝ)) :
    ∀ fuel n : ℕ, x ^ n ≤ ((fpPowUpAux B a fuel n : ℝ) / (B : ℝ)) := by
  intro fuel
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  induction fuel with
  | zero =>
    intro n
    simp only [fpPowUpAux, div_self hB_pos.ne']
    exact pow_le_one₀ hx0 hx1
  | succ fuel ih =>
    intro n
    cases n with
    | zero => simp only [fpPowUpAux, div_self hB_pos.ne', pow_zero, le_refl]
    | succ m =>
      dsimp [fpPowUpAux]
      split_ifs with heven
      · set h := fpPowUpAux B a fuel ((m + 1) / 2)
        have h_ih : x ^ ((m + 1) / 2) ≤ (h : ℝ) / (B : ℝ) := ih ((m + 1) / 2)
        have hsq : x ^ (m + 1) ≤ ((h : ℝ) / (B : ℝ)) ^ 2 := by
          have hpow2 : (x ^ ((m + 1) / 2)) ^ 2 = x ^ (m + 1) := by
            rw [← pow_mul]; congr 1; omega
          rw [← hpow2]
          exact pow_le_pow_left₀ (pow_nonneg hx0 _) h_ih 2
        have hdiv : ((h : ℝ) / (B : ℝ)) ^ 2 ≤ (((h * h + B - 1) / B : ℕ) : ℝ) / (B : ℝ) := by
          have hreal : (h : ℝ) * (h : ℝ) ≤ (((h * h + B - 1) / B : ℕ) : ℝ) * (B : ℝ) := by
            exact_mod_cast nat_le_ceil_div_mul (u := h * h) hB
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hB_pos) hB_pos, sq (B : ℝ)]
          nlinarith
        exact hsq.trans hdiv
      · set p := fpPowUpAux B a fuel m
        have h_ih : x ^ m ≤ (p : ℝ) / (B : ℝ) := ih m
        have hmul : x ^ (m + 1) ≤ ((p : ℝ) / (B : ℝ)) * ((a : ℝ) / (B : ℝ)) := by
          rw [pow_succ]
          exact mul_le_mul h_ih hxa hx0 (by positivity)
        have hdiv : ((p : ℝ) / (B : ℝ)) * ((a : ℝ) / (B : ℝ)) ≤
            (((p * a + B - 1) / B : ℕ) : ℝ) / (B : ℝ) := by
          have hreal : (p : ℝ) * (a : ℝ) ≤ (((p * a + B - 1) / B : ℕ) : ℝ) * (B : ℝ) := by
            exact_mod_cast nat_le_ceil_div_mul (u := p * a) hB
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hB_pos hB_pos) hB_pos]
          nlinarith
        exact hmul.trans hdiv

private theorem ratio_abs_lt_one (k0 : ℕ) : |((k0 : ℝ) / ((k0 : ℝ) + 1))| < 1 := by
  have hk0 : (0 : ℝ) ≤ k0 := Nat.cast_nonneg k0
  have hden : (0 : ℝ) < (k0 : ℝ) + 1 := by linarith
  exact abs_lt.mpr ⟨by have h0 := div_nonneg hk0 hden.le; linarith,
    (div_lt_one hden).mpr (by linarith)⟩

/-- Certified verification helper for Table `smallbenchs` entries with `λ = k0 / (k0 + 1)`
(`4 ≤ k0`) using exact integer `sqrt` brackets and `10 ^ 14` fixed-point binary powers. -/
private theorem benchmark_ratio_extract {d : ℕ} (hd : 2 ≤ d) (k0 m : ℕ) (hk0 : 4 ≤ k0)
    (l_fp : ℕ) (hl_fp : (l_fp : ℝ) / (10 ^ 14 : ℝ) = (k0 : ℝ) / ((k0 : ℝ) + 1))
    (s_lo s_hi : ℕ)
    (hs_lo : (s_lo : ℕ) ^ 2 < ((2 * k0 + 1) ^ 2 + 8 * k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 24)
    (hs_hi : ((2 * k0 + 1) ^ 2 + 8 * k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 24 < (s_hi : ℕ) ^ 2)
    (zs_lo zs_hi : ℕ)
    (hzs_lo : (zs_lo : ℕ) ^ 2 < (4 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 24)
    (hzs_hi : (4 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 24 < (zs_hi : ℕ) ^ 2)
    (b_lo_fp b_hi_fp : ℕ)
    (hb_lo_num : b_lo_fp * (4 * (k0 + 1) ^ 4 * 10 ^ 12) ≤
      (((2 * k0 + 1) ^ 2 + 4 * k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 + (2 * k0 + 1) * s_lo) * 10 ^ 14)
    (hb_hi_num :
      (((2 * k0 + 1) ^ 2 + 4 * k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 + (2 * k0 + 1) * s_hi) * 10 ^ 14 ≤
      b_hi_fp * (4 * (k0 + 1) ^ 4 * 10 ^ 12))
    (hb_hi_lt : b_hi_fp < 10 ^ 14)
    (ld_val lu_val bm_val bm1_val : ℕ)
    (hld_eq : fpPowDownAux (10 ^ 14) l_fp 36 (2 * k0 - 2) = ld_val)
    (hlu_eq : fpPowUpAux (10 ^ 14) l_fp 36 (2 * k0 - 2) = lu_val)
    (hbm_eq : fpPowDownAux (10 ^ 14) b_lo_fp 36 m = bm_val)
    (hbm1_eq : fpPowUpAux (10 ^ 14) b_hi_fp 36 (m + 1) = bm1_val)
    (hbm_pos : 0 < b_lo_fp)
    (hgap_lo : (2 * (k0 + 1) ^ 4 * bm1_val) * (2 * 10 ^ 12 * (k0 + 1) ^ 2) <
      (2 * k0 + 1) ^ 2 * (ld_val * ((2 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 +
        k0 * (k0 + 1) * zs_lo)))
    (hgap_hi : (2 * k0 + 1) ^ 2 * (lu_val * ((2 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 +
        k0 * (k0 + 1) * zs_hi)) ≤
      (2 * (k0 + 1) ^ 4 * bm_val) * (2 * 10 ^ 12 * (k0 + 1) ^ 2)) :
    benchProp d hd ((k0 : ℝ) / ((k0 : ℝ) + 1)) (ratio_abs_lt_one k0) k0 m := by
  let l : ℝ := (k0 : ℝ) / ((k0 : ℝ) + 1)
  have hk0_pos : (0 : ℝ) < k0 := by exact_mod_cast (by omega : 0 < k0)
  have hk01_pos : (0 : ℝ) < (k0 : ℝ) + 1 := by positivity
  have hl_pos : 0 < l := div_pos hk0_pos hk01_pos
  have hl_lt1 : l < 1 := (div_lt_one hk01_pos).mpr (by linarith)
  have hl_abs : |l| < 1 := ratio_abs_lt_one k0
  have harg := (linearExample_argmax_eq_singleton_of_ratio (d := d) hd hk0).1
  let B : ℕ := 10 ^ 14
  have hB : 0 < B := by positivity
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  let q : ℝ := benchQ l
  have hq_gt : (1 - l ^ 2) ^ (-2 : ℤ) < q := benchQ_gt_zpow hl_abs
  have hq_pos : 0 < q := (zpow_pos (sub_pos.mpr (by nlinarith)) (-2)).trans hq_gt
  have hq_eq : q = 2 * ((k0 : ℝ) + 1) ^ 4 / (2 * (k0 : ℝ) + 1) ^ 2 := by
    have hD_ne : (2 * (k0 : ℝ) + 1) ≠ 0 := by positivity
    have h1l : 1 - l ^ 2 = (2 * (k0 : ℝ) + 1) / ((k0 : ℝ) + 1) ^ 2 := by
      dsimp [l]; field_simp [hk01_pos.ne']; ring
    dsimp [q, benchQ]
    rw [h1l, zpow_neg, zpow_ofNat, div_pow, inv_div]
    ring
  let D : ℝ := 2 * (k0 : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  let M : ℝ := D ^ 2 + 8 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_sq : 1 + 4 * l ^ 2 * q = M / D ^ 2 := by
    rw [hq_eq]
    dsimp [l, M, D]
    field_simp [hk01_pos.ne', hD_pos.ne']
    ring
  have hβ_eq : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) =
      (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * Real.sqrt M) /
        (4 * ((k0 : ℝ) + 1) ^ 4) := by
    rw [hM_sq, Real.sqrt_div hM_pos.le, Real.sqrt_sq hD_pos.le, hq_eq]
    dsimp [l, D]
    field_simp [hk01_pos.ne', hD_pos.ne']
    ring
  have hpow24 : ((10 ^ 12 : ℝ) ^ 2) = (10 ^ 24 : ℝ) := by norm_num
  have hsqrtM_lo : (s_lo : ℝ) / 10 ^ 12 < Real.sqrt M := by
    rw [Real.lt_sqrt (by positivity), div_pow, hpow24]
    refine (div_lt_iff₀ (by positivity)).mpr ?_
    have h' : (s_lo : ℝ) ^ 2 <
        (((2 * k0 + 1) ^ 2 + 8 * k0 ^ 2 * (k0 + 1) ^ 2 : ℕ) : ℝ) * (10 ^ 24 : ℝ) := by
      exact_mod_cast hs_lo
    dsimp [M, D]; push_cast at h' ⊢; exact h'
  have hs_hi_pos : (0 : ℝ) < s_hi := by
    have h0 : 0 < s_hi := by
      by_contra hs0
      have : s_hi = 0 := by omega
      rw [this] at hs_hi
      omega
    exact_mod_cast h0
  have hsqrtM_hi : Real.sqrt M < (s_hi : ℝ) / 10 ^ 12 := by
    rw [Real.sqrt_lt' (by positivity), div_pow, hpow24]
    refine (lt_div_iff₀ (by positivity)).mpr ?_
    have h' : (((2 * k0 + 1) ^ 2 + 8 * k0 ^ 2 * (k0 + 1) ^ 2 : ℕ) : ℝ) * (10 ^ 24 : ℝ) <
        (s_hi : ℝ) ^ 2 := by
      exact_mod_cast hs_hi
    dsimp [M, D]; push_cast at h' ⊢; exact h'
  let β_lo : ℝ := (b_lo_fp : ℝ) / B
  let β_hi : ℝ := (b_hi_fp : ℝ) / B
  have hB_eq : (B : ℝ) = (10 ^ 14 : ℝ) := by dsimp [B]; norm_num
  have hpow12_eq : ((10 ^ 12 : ℕ) : ℝ) = (10 ^ 12 : ℝ) := by norm_num
  have hβ_lo : β_lo < (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
    rw [hβ_eq]
    have hb_nat : (b_lo_fp : ℝ) * (4 * ((k0 : ℝ) + 1) ^ 4 * 10 ^ 12) ≤
        ((D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2) * 10 ^ 12 +
          D * (s_lo : ℝ)) * (B : ℝ) := by
      have h' : ((b_lo_fp * (4 * (k0 + 1) ^ 4 * 10 ^ 12) : ℕ) : ℝ) ≤
          ((((2 * k0 + 1) ^ 2 + 4 * k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 +
            (2 * k0 + 1) * s_lo) * 10 ^ 14 : ℕ) := by
        exact_mod_cast hb_lo_num
      dsimp [D]; rw [hB_eq]
      push_cast at h' ⊢
      norm_num at h' ⊢
      exact h'
    have hmid_rew :
        (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * ((s_lo : ℝ) / 10 ^ 12)) /
          (4 * ((k0 : ℝ) + 1) ^ 4) =
        ((D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2) * 10 ^ 12 + D * (s_lo : ℝ)) /
          (4 * ((k0 : ℝ) + 1) ^ 4 * 10 ^ 12) := by
      field_simp
    have hmid : (b_lo_fp : ℝ) / B ≤
        (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * ((s_lo : ℝ) / 10 ^ 12)) /
          (4 * ((k0 : ℝ) + 1) ^ 4) := by
      rw [hmid_rew, div_le_div_iff₀ hB_pos (by positivity)]
      exact hb_nat
    have hstrict : (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * ((s_lo : ℝ) / 10 ^ 12)) /
        (4 * ((k0 : ℝ) + 1) ^ 4) <
        (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * Real.sqrt M) /
          (4 * ((k0 : ℝ) + 1) ^ 4) := by
      gcongr
    exact hmid.trans_lt hstrict
  have hβ_hi : (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) < β_hi := by
    rw [hβ_eq]
    have hb_nat : ((D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2) * 10 ^ 12 +
        D * (s_hi : ℝ)) * (B : ℝ) ≤
        (b_hi_fp : ℝ) * (4 * ((k0 : ℝ) + 1) ^ 4 * 10 ^ 12) := by
      have h' : ((((2 * k0 + 1) ^ 2 + 4 * k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 +
          (2 * k0 + 1) * s_hi) * 10 ^ 14 : ℕ) ≤
          ((b_hi_fp * (4 * (k0 + 1) ^ 4 * 10 ^ 12) : ℕ) : ℝ) := by
        exact_mod_cast hb_hi_num
      dsimp [D]; rw [hB_eq]
      push_cast at h' ⊢
      norm_num at h' ⊢
      exact h'
    have hmid_rew :
        (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * ((s_hi : ℝ) / 10 ^ 12)) /
          (4 * ((k0 : ℝ) + 1) ^ 4) =
        ((D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2) * 10 ^ 12 + D * (s_hi : ℝ)) /
          (4 * ((k0 : ℝ) + 1) ^ 4 * 10 ^ 12) := by
      field_simp
    have hmid : (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * ((s_hi : ℝ) / 10 ^ 12)) /
        (4 * ((k0 : ℝ) + 1) ^ 4) ≤ (b_hi_fp : ℝ) / B := by
      rw [hmid_rew, div_le_div_iff₀ (by positivity) hB_pos]
      exact hb_nat
    have hstrict : (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * Real.sqrt M) /
        (4 * ((k0 : ℝ) + 1) ^ 4) <
        (D ^ 2 + 4 * (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 + D * ((s_hi : ℝ) / 10 ^ 12)) /
          (4 * ((k0 : ℝ) + 1) ^ 4) := by
      gcongr
    exact hstrict.trans_le hmid
  have hβ_lo_pos : 0 < β_lo := by dsimp [β_lo]; exact div_pos (by exact_mod_cast hbm_pos) hB_pos
  have hβ_hi_lt1 : β_hi < 1 := by
    dsimp [β_hi, B]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hb_hi_lt
  let Z : ℝ := 4 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2
  have hZ_pos : 0 < Z := by dsimp [Z]; positivity
  have hzs_hi_pos : (0 : ℝ) < zs_hi := by
    have h0 : 0 < zs_hi := by
      by_contra hzs0
      have : zs_hi = 0 := by omega
      rw [this] at hzs_hi
      omega
    exact_mod_cast h0
  have hsqrtZ_lo : (zs_lo : ℝ) / 10 ^ 12 < Real.sqrt Z := by
    rw [Real.lt_sqrt (by positivity), div_pow, hpow24]
    refine (div_lt_iff₀ (by positivity)).mpr ?_
    have h' : (zs_lo : ℝ) ^ 2 <
        ((4 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2 : ℕ) : ℝ) * (10 ^ 24 : ℝ) := by
      exact_mod_cast hzs_lo
    dsimp [Z]; push_cast at h' ⊢; exact h'
  have hsqrtZ_hi : Real.sqrt Z < (zs_hi : ℝ) / 10 ^ 12 := by
    rw [Real.sqrt_lt' (by positivity), div_pow, hpow24]
    refine (lt_div_iff₀ (by positivity)).mpr ?_
    have h' : ((4 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2 : ℕ) : ℝ) * (10 ^ 24 : ℝ) <
        (zs_hi : ℝ) ^ 2 := by
      exact_mod_cast hzs_hi
    dsimp [Z]; push_cast at h' ⊢; exact h'
  have hz_formula : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2 =
      l ^ (2 * k0 - 2) *
        ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
          (k0 : ℝ) * ((k0 : ℝ) + 1) * Real.sqrt Z) / (2 * ((k0 : ℝ) + 1) ^ 2)) := by
    rw [l2_opNorm_sq_linearExampleMat_pow hd l (by omega)]
    congr 1
    have h4Z : 4 * l ^ 2 + (k0 : ℝ) ^ 2 = Z / ((k0 : ℝ) + 1) ^ 2 := by
      dsimp [l, Z]; field_simp [hk01_pos.ne']
    rw [h4Z, Real.sqrt_div hZ_pos.le, Real.sqrt_sq hk01_pos.le]
    dsimp [l]
    field_simp [hk01_pos.ne']
  have hld_pow : (ld_val : ℝ) / B ≤ l ^ (2 * k0 - 2) := by
    rw [← hld_eq]
    exact fpPowDownAux_le hB (by rw [hB_eq]; exact hl_fp.le) 36 (2 * k0 - 2)
  have hlu_pow : l ^ (2 * k0 - 2) ≤ (lu_val : ℝ) / B := by
    rw [← hlu_eq]
    exact le_fpPowUpAux hB hl_pos.le hl_lt1.le (by rw [hB_eq]; exact hl_fp.symm.le) 36 (2 * k0 - 2)
  have hbm_pow : (bm_val : ℝ) / B ≤ β_lo ^ m := by
    rw [← hbm_eq]
    exact fpPowDownAux_le hB le_rfl 36 m
  have hbm1_pow : β_hi ^ (m + 1) ≤ (bm1_val : ℝ) / B := by
    rw [← hbm1_eq]
    exact le_fpPowUpAux hB (hβ_lo_pos.le.trans (hβ_lo.trans hβ_hi).le)
      hβ_hi_lt1.le le_rfl 36 (m + 1)
  let z_lo : ℝ := ((ld_val : ℝ) / B) *
    ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
      (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_lo : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2))
  let z_hi : ℝ := ((lu_val : ℝ) / B) *
    ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
      (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_hi : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2))
  have hz_lo_pos : 0 < z_lo := by
    by_cases hld0 : ld_val = 0
    · exfalso
      rw [hld0, Nat.zero_mul, Nat.mul_zero] at hgap_lo
      exact (Nat.not_lt_zero _ hgap_lo).elim
    · have hld_pos : (0 : ℝ) < ld_val := by exact_mod_cast Nat.pos_of_ne_zero hld0
      dsimp [z_lo]; positivity
  have hz_lo_lt : z_lo < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2 := by
    rw [hz_formula]
    have hfac_lt : (2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
        (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_lo : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2) <
        (2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
          (k0 : ℝ) * ((k0 : ℝ) + 1) * Real.sqrt Z) / (2 * ((k0 : ℝ) + 1) ^ 2) := by
      gcongr
    have hfac_pos : 0 < (2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
        (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_lo : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2) := by
      positivity
    calc z_lo
        ≤ l ^ (2 * k0 - 2) *
            ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
              (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_lo : ℝ) / 10 ^ 12)) /
                (2 * ((k0 : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hld_pow hfac_pos.le
      _ < l ^ (2 * k0 - 2) *
            ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
              (k0 : ℝ) * ((k0 : ℝ) + 1) * Real.sqrt Z) / (2 * ((k0 : ℝ) + 1) ^ 2)) :=
          mul_lt_mul_of_pos_left hfac_lt (pow_pos hl_pos _)
  have hz_hi_gt : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (linearExampleMat d l ^ k0)‖ ^ 2 < z_hi := by
    rw [hz_formula]
    have hfac_lt : (2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
        (k0 : ℝ) * ((k0 : ℝ) + 1) * Real.sqrt Z) / (2 * ((k0 : ℝ) + 1) ^ 2) <
        (2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
          (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_hi : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2) := by
      gcongr
    have hfac_pos : 0 < (2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
        (k0 : ℝ) * ((k0 : ℝ) + 1) * Real.sqrt Z) / (2 * ((k0 : ℝ) + 1) ^ 2) := by
      have hsr : 0 ≤ Real.sqrt Z := Real.sqrt_nonneg Z
      positivity
    calc l ^ (2 * k0 - 2) *
          ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
            (k0 : ℝ) * ((k0 : ℝ) + 1) * Real.sqrt Z) / (2 * ((k0 : ℝ) + 1) ^ 2))
        < l ^ (2 * k0 - 2) *
            ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
              (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_hi : ℝ) / 10 ^ 12)) /
                (2 * ((k0 : ℝ) + 1) ^ 2)) :=
          mul_lt_mul_of_pos_left hfac_lt (pow_pos hl_pos _)
      _ ≤ z_hi := mul_le_mul_of_nonneg_right hlu_pow (by positivity)
  have hlb : q * β_hi ^ (m + 1) < z_lo := by
    have hnat : ((2 * (k0 + 1) ^ 4 * bm1_val) * (2 * 10 ^ 12 * (k0 + 1) ^ 2) : ℝ) <
        ((2 * k0 + 1) ^ 2 * (ld_val * ((2 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 +
          k0 * (k0 + 1) * zs_lo)) : ℝ) := by
      exact_mod_cast hgap_lo
    have hreal : q * ((bm1_val : ℝ) / B) < z_lo := by
      rw [hq_eq]
      dsimp [z_lo]
      rw [show (2 * ((k0 : ℝ) + 1) ^ 4 / (2 * (k0 : ℝ) + 1) ^ 2) * ((bm1_val : ℝ) / B) =
          (2 * ((k0 : ℝ) + 1) ^ 4 * (bm1_val : ℝ)) / (B * (2 * (k0 : ℝ) + 1) ^ 2) by
            field_simp [hB_pos.ne', hD_pos.ne']]
      rw [show ((ld_val : ℝ) / B) * ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
          (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_lo : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2)) =
          ((ld_val : ℝ) * ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2) * 10 ^ 12 +
            (k0 : ℝ) * ((k0 : ℝ) + 1) * (zs_lo : ℝ))) /
            (B * (2 * (10 ^ 12 : ℝ) * ((k0 : ℝ) + 1) ^ 2)) by
          field_simp [hB_pos.ne', hk01_pos.ne']]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hnat hB_pos
      linarith
    exact (mul_le_mul_of_nonneg_left hbm1_pow hq_pos.le).trans_lt hreal
  have hub : z_hi ≤ q * β_lo ^ m := by
    have hnat : ((2 * k0 + 1) ^ 2 * (lu_val * ((2 * k0 ^ 2 + k0 ^ 2 * (k0 + 1) ^ 2) * 10 ^ 12 +
        k0 * (k0 + 1) * zs_hi)) : ℝ) ≤
        ((2 * (k0 + 1) ^ 4 * bm_val) * (2 * 10 ^ 12 * (k0 + 1) ^ 2) : ℝ) := by
      exact_mod_cast hgap_hi
    have hreal : z_hi ≤ q * ((bm_val : ℝ) / B) := by
      rw [hq_eq]
      dsimp [z_hi]
      rw [show (2 * ((k0 : ℝ) + 1) ^ 4 / (2 * (k0 : ℝ) + 1) ^ 2) * ((bm_val : ℝ) / B) =
          (2 * ((k0 : ℝ) + 1) ^ 4 * (bm_val : ℝ)) / (B * (2 * (k0 : ℝ) + 1) ^ 2) by
            field_simp [hB_pos.ne', hD_pos.ne']]
      rw [show ((lu_val : ℝ) / B) * ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2 +
          (k0 : ℝ) * ((k0 : ℝ) + 1) * ((zs_hi : ℝ) / 10 ^ 12)) / (2 * ((k0 : ℝ) + 1) ^ 2)) =
          ((lu_val : ℝ) * ((2 * (k0 : ℝ) ^ 2 + (k0 : ℝ) ^ 2 * ((k0 : ℝ) + 1) ^ 2) * 10 ^ 12 +
            (k0 : ℝ) * ((k0 : ℝ) + 1) * (zs_hi : ℝ))) /
            (B * (2 * (10 ^ 12 : ℝ) * ((k0 : ℝ) + 1) ^ 2)) by
          field_simp [hB_pos.ne', hk01_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hnat hB_pos.le
      linarith
    exact hreal.trans (mul_le_mul_of_nonneg_left hbm_pow hq_pos.le)
  exact linearExample_benchmark_extract_of_argmax hd hl_abs hl_pos.ne' hq_gt (by omega)
    (isDiscreteLyapunovSol_pqMat hd hl_abs hq_gt) (bench_opNorm_sq_mem hd hl_abs) harg
    hz_lo_lt hz_hi_gt hz_lo_pos hq_pos hβ_lo hβ_hi hβ_lo_pos hβ_hi_lt1 hub hlb

/-- Numerical benchmark verification at `λ = 9 / 10` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 9` and `Nat.floor (fuFunReal z 9 ...) = 20` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_nine_tenths {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (9 / 10) (by norm_num) 9 20 := by
  have h := benchmark_ratio_extract hd 9 20 (by omega) 90000000000000 (by norm_num)
    255266527378738 255266527378739 (by norm_num) (by norm_num)
    91782351244670 91782351244671 (by norm_num) (by norm_num)
    94027660050490 94027660050491 (by norm_num) (by norm_num) (by norm_num)
    18530201888518 18530201888519 29181833144066 27438994865217
    rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  simpa only [show ((9 : ℕ) : ℝ) / ((9 : ℕ) + 1) = (9 / 10 : ℝ) by norm_num] using h

/-- Numerical benchmark verification at `λ = 99 / 100` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 99` and `Nat.floor (fuFunReal z 99 ...) = 221` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_ninety_nine_hundredths {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (99 / 100) (by norm_num) 99 221 := by
  have h := benchmark_ratio_extract hd 99 221 (by omega) 99000000000000 (by norm_num)
    28002135650696358 28002135650696359 (by norm_num) (by norm_num)
    9901979802039590 9901979802039591 (by norm_num) (by norm_num)
    99413006498622 99413006498623 (by norm_num) (by norm_num) (by norm_num)
    13947556877518 13947556877525 27223816026833 27064013996056
    rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  simpa only [show ((99 : ℕ) : ℝ) / ((99 : ℕ) + 1) = (99 / 100 : ℝ) by norm_num] using h

/-- Numerical benchmark verification at `λ = 999 / 1000` (`q = 2 * (1 - λ^2)^(-2)`):
`ksNat z = 999` and `Nat.floor (fuFunReal z 999 ...) = 2229` for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_nine_hundred_ninety_nine_thousandths {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (999 / 1000) (by norm_num) 999 2229 := by
  have h := benchmark_ratio_extract hd 999 2229 (by omega) 99900000000000 (by norm_num)
    2825599404728313570 2825599404728313571 (by norm_num) (by norm_num)
    999001997998002003 999001997998002004 (by norm_num) (by norm_num)
    99941409230276 99941409230277 (by norm_num) (by norm_num) (by norm_num)
    13574207980655 13574207980794 27080101197708 27064234759182
    rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  simpa only [show ((999 : ℕ) : ℝ) / ((999 : ℕ) + 1) = (999 / 1000 : ℝ) by norm_num] using h

/-- Numerical benchmark verification at `λ = 19999 / 20000` (`0.99995`,
`q = 2 * (1 - λ^2)^(-2)`): `ksNat z = 19999` and `Nat.floor (fuFunReal z 19999 ...) = 44617`
for every dimension `2 ≤ d`. -/
theorem linearExample_benchmark_one_minus_one_over_twenty_thousand {d : ℕ} (hd : 2 ≤ d) :
    benchProp d hd (19999 / 20000) (by norm_num) 19999 44617 := by
  have h := benchmark_ratio_extract hd 19999 44617 (by omega) 99995000000000 (by norm_num)
    1131314282063087896646 1131314282063087896647 (by norm_num) (by norm_num)
    399980001999899995000 399980001999899995001 (by norm_num) (by norm_num)
    99997071037482 99997071037483 (by norm_num) (by norm_num) (by norm_num)
    13535558549844 13535558553074 27067556692292 27066763917936
    rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  simpa only [show ((19999 : ℕ) : ℝ) / ((19999 : ℕ) + 1) = (19999 / 20000 : ℝ) by norm_num] using h

end

end Papers.arxiv_2506_18409
