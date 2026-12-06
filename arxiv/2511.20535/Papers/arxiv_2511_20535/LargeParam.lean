module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jéfferson L. R. Bastos, Danilo Caprio,
   Oyran Raizzaro, "Backward Julia sets for a class of p-adic Hénon like maps",
   arXiv:2511.20535 (v1), https://arxiv.org/abs/2511.20535. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20535.Defs

/-!
# Large-Parameter Dynamics (`‖c‖ > 1`) for $p$-adic Hénon-Like Maps

Formalization of Section 5 (excluding Theorem 3.2(c) Haar measure) plus absorption into
`largeParamC0 c ∪ largeParamJ0 c` and the Remark 3 witness for `1 < ‖c‖` in Bastos, Caprio, and
Raizzaro (`arXiv:2511.20535v1`), under standard Lean axioms.

## Main declarations

- Core & slices: `largeParamJ0_mapsTo`, `isBounded_largeParamJ0`,
  `largeParamJ0_subset_backwardJuliaSet`, `largeParamJ_odd_eq_union_largeParamBSlice`,
  `largeParamJ_even_eq_union_largeParamASlice`, `backwardStep_largeParamJ_subset`,
  `largeParamJUnion_subset_backwardJuliaSet`.
- Escape & Theorem 3.2: `tendsto_norm_largeParamG`, `largeParamFGH_subset_sdiff_backwardJuliaSet`,
  `backwardStep_largeParamM_subset`, `largeParamMUnion_subset_sdiff_backwardJuliaSet`,
  `largeParam_partition`, `backwardJuliaSet_of_one_lt_norm`, `backwardJuliaSet_of_norm_eq_prime`.
- Absorption & Remark 3: `backwardStep_largeParamCSeq_subset`, `backwardStep_largeParamDSeq_subset`,
  `largeParamC0_union_largeParamJ0_inter_backwardJuliaSet_invariant`,
  `eventually_mem_largeParamC0_union_largeParamJ0_of_mem_backwardJuliaSet`,
  `remark2_escape_witness`.

## Source correspondence & formalization notes

- `artigo_24_11_2025.tex`: Sec. 1 (line 141), Sec. 3 (Theorem 3.2(a)–(b), Remark 3),
  Sec. 5 (Lemmas 5.1–5.6, partition, Theorem 3.2(a)–(b)).
- Notes: Lemma 5.4 / Theorem 3.2(a) fail for `p < ‖c‖` at `(0, p⁻¹)` (repaired via
  `∩ backwardDomain c`); Lemma 5.6 omits `H` in `f⁻¹(M_2) ⊂ M_1`; Remark 3 `(1, 1)` fails at
  `p = 3, 7`.
-/

public section

namespace Papers.arxiv_2511_20535

open Filter Set

section LargeParam

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Helper Lemmas for Power & Threshold Comparisons -/

private lemma norm_pos_of_mem_backwardDomain_snd {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) : 0 < ‖z.2‖ :=
  norm_pos_iff.mpr ((mem_backwardDomain_iff c z).mp hz 0)

private lemma lt_rpow_inv_iff_mul_pow_lt {x y z : ℝ} (hx : 0 < x) (_hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℕ} (hb : 0 < b) : z < (x⁻¹ * y ^ a) ^ ((b : ℝ)⁻¹) ↔ x * z ^ b < y ^ a := by
  rw [lt_rpow_inv_iff_pow_lt (by positivity) hz hb, lt_inv_mul_iff₀ hx]

private lemma rpow_inv_lt_iff_pow_lt_mul {x y z : ℝ} (hx : 0 < x) (_hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℕ} (hb : 0 < b) : (x⁻¹ * y ^ a) ^ ((b : ℝ)⁻¹) < z ↔ y ^ a < x * z ^ b := by
  rw [rpow_inv_lt_iff_lt_pow (by positivity) hz hb, inv_mul_lt_iff₀ hx]

private lemma lt_mul_rpow_inv_iff_pow_lt {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℕ} (hb : 0 < b) : z < (x * y ^ a) ^ ((b : ℝ)⁻¹) ↔ z ^ b < x * y ^ a :=
  lt_rpow_inv_iff_pow_lt (by positivity) hz hb

private lemma mul_rpow_inv_lt_iff_lt_pow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℕ} (hb : 0 < b) : (x * y ^ a) ^ ((b : ℝ)⁻¹) < z ↔ x * y ^ a < z ^ b :=
  rpow_inv_lt_iff_lt_pow (by positivity) hz hb

private lemma lt_mul_rpow_inv_two_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    z < (x * y) ^ ((2 : ℝ)⁻¹) ↔ z ^ 2 < x * y := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.lt_rpow_inv_iff_of_pos hz (mul_nonneg hx hy) (by norm_num), Real.rpow_natCast]

private lemma eq_inv_mul_rpow_inv_iff {x y z : ℝ} (hx : 0 < x) (_hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℕ} (hb : 0 < b) : z = (x⁻¹ * y ^ a) ^ ((b : ℝ)⁻¹) ↔ x * z ^ b = y ^ a := by
  rw [eq_rpow_inv_iff_pow_eq (by positivity) hz hb, eq_comm, inv_mul_eq_iff_eq_mul₀ hx.ne', eq_comm]

private lemma eq_mul_rpow_inv_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℕ} (hb : 0 < b) : z = (x * y ^ a) ^ ((b : ℝ)⁻¹) ↔ z ^ b = x * y ^ a :=
  eq_rpow_inv_iff_pow_eq (by positivity) hz hb

private lemma cpow_lt_of_mul_pow_lt_and_pow_lt_mul {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) {p₁ q₁ p₂ q₂ d : ℕ} (hq1 : 0 < q₁) (hq2 : 0 < q₂) (hq : q₁ + d = q₂)
    (hp : p₂ * q₁ + 1 = p₁ * q₂) (h1 : c * y ^ q₁ < x ^ p₁) (h2 : x ^ p₂ < c * y ^ q₂) :
    c ^ d < x := by
  refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hx (p₂ * q₁))
  calc c ^ d * x ^ (p₂ * q₁) < c ^ d * (c * y ^ q₂) ^ q₁ := by
        rw [pow_mul]; exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ h2 (by positivity) hq1.ne') (by positivity)
    _ = (c * y ^ q₁) ^ q₂ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm q₂ q₁, ← mul_assoc, ← pow_add,
          add_comm d q₁, hq]
    _ < x * x ^ (p₂ * q₁) := (pow_lt_pow_left₀ h1 (by positivity) hq2.ne').trans_eq
        (by rw [← pow_mul, ← hp, add_comm, pow_add, pow_one])

private lemma lt_cpow_of_pow_lt_mul_and_pow_lt_mul {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) {p₁ q₁ p₂ q₂ d : ℕ} (hq1 : 0 < q₁) (hq2 : 0 < q₂) (hq : q₁ + q₂ = d)
    (hp : p₂ * q₁ + 1 = p₁ * q₂) (h1 : x ^ p₁ < c * y ^ q₁) (h2 : y ^ q₂ < c * x ^ p₂) :
    x < c ^ d := by
  refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hx (p₂ * q₁))
  calc x * x ^ (p₂ * q₁) = (x ^ p₁) ^ q₂ := by rw [← pow_mul, ← hp, add_comm, pow_add, pow_one]
    _ < c ^ q₂ * (y ^ q₂) ^ q₁ := (pow_lt_pow_left₀ h1 (by positivity) hq2.ne').trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q₁ q₂])
    _ < c ^ d * x ^ (p₂ * q₁) := by
        rw [← hq, add_comm q₁ q₂, pow_add, mul_assoc]; exact mul_lt_mul_of_pos_left
          ((pow_lt_pow_left₀ h2 (by positivity) hq1.ne').trans_eq (by rw [mul_pow, ← pow_mul]))
          (by positivity)

private lemma cpow_lt_of_mul_pow_lt_and_pow_lt_mul' {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) {p₁ q₁ p₂ q₂ d : ℕ} (hq1 : 0 < q₁) (hq2 : 0 < q₂) (hq : q₁ + d = q₂)
    (hp : p₁ * q₂ + 1 = p₂ * q₁) (h1 : c * x ^ p₁ < y ^ q₁) (h2 : y ^ q₂ < c * x ^ p₂) :
    c ^ d < x := by
  refine lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left ?_ (pow_nonneg hc.le q₁))
    (pow_nonneg hx (p₁ * q₂))
  calc c ^ q₁ * (c ^ d * x ^ (p₁ * q₂)) = (c * x ^ p₁) ^ q₂ := by
        rw [← mul_assoc, ← pow_add, hq, mul_pow, ← pow_mul]
    _ < (c * x ^ p₂) ^ q₁ := (pow_lt_pow_left₀ h1 (by positivity) hq2.ne').trans
        ((by rw [← pow_mul, ← pow_mul, mul_comm] : (y ^ q₁) ^ q₂ = (y ^ q₂) ^ q₁) ▸
          pow_lt_pow_left₀ h2 (by positivity) hq1.ne')
    _ = c ^ q₁ * (x * x ^ (p₁ * q₂)) := by rw [mul_pow, ← pow_mul, ← hp, add_comm, pow_add, pow_one]

private lemma cross_le_y {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {a p₁ q₁ p₂ q₂ d : ℕ} (hq2 : 0 < q₂) (hd : a * q₁ + q₂ = d)
    (hp : p₂ * q₁ + 1 = p₁ * q₂) (hxle : x ≤ c ^ d) (h1 : c * y ^ q₁ < x ^ p₁) :
    y ^ q₂ < c ^ a * x ^ p₂ := by
  refine lt_of_pow_lt_pow_left₀ q₁ (by positivity) (lt_of_mul_lt_mul_left ?_ (pow_nonneg hc.le q₂))
  calc c ^ q₂ * (y ^ q₂) ^ q₁ = (c * y ^ q₁) ^ q₂ := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q₂ q₁]
    _ < c ^ d * x ^ (p₂ * q₁) := ((pow_lt_pow_left₀ h1 (by positivity) hq2.ne').trans_eq
        (by rw [← pow_mul, ← hp, add_comm, pow_add, pow_one])).trans_le
        (mul_le_mul_of_nonneg_right hxle (by positivity))
    _ = c ^ q₂ * (c ^ a * x ^ p₂) ^ q₁ := by
        rw [← hd, add_comm (a * q₁), pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_assoc]

private lemma cross_lt_y {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y)
    {a p₁ q₁ p₂ q₂ d : ℕ} (hq2 : 0 < q₂) (hd : a * q₁ + q₂ = d)
    (hp : p₁ * q₂ + 1 = p₂ * q₁) (hxgt : c ^ d < x) (h1 : y ^ q₁ < c * x ^ p₁) :
    c ^ a * y ^ q₂ < x ^ p₂ := by
  have hxpos := (pow_pos hc d).trans hxgt
  refine lt_of_pow_lt_pow_left₀ q₁ (by positivity) ?_
  calc (c ^ a * y ^ q₂) ^ q₁ = c ^ (a * q₁) * (y ^ q₁) ^ q₂ := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm q₂ q₁]
    _ < c ^ d * x ^ (p₁ * q₂) := by
        rw [← hd, pow_add, mul_assoc]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
        exact (pow_lt_pow_left₀ h1 (by positivity) hq2.ne').trans_eq (by rw [mul_pow, ← pow_mul])
    _ < (x ^ p₂) ^ q₁ := by
        rw [← pow_mul, ← hp, add_comm, pow_add, pow_one]
        exact mul_lt_mul_of_pos_right hxgt (pow_pos hxpos _)

private lemma cross_le_x {c x y : ℝ} (_hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {a p₁ q₁ p₂ q₂ d : ℕ} (hq2 : 0 < q₂) (hd : a * q₁ + q₂ = d)
    (hp : p₁ * q₂ + 1 = p₂ * q₁) (hxle : x ≤ c ^ d) (h1 : c * x ^ p₁ < y ^ q₁) :
    x ^ p₂ < c ^ a * y ^ q₂ := by
  refine lt_of_pow_lt_pow_left₀ q₁ (by positivity) ?_
  calc (x ^ p₂) ^ q₁ ≤ c ^ (a * q₁) * (c * x ^ p₁) ^ q₂ := by
        rw [← pow_mul, ← hp, add_comm, pow_add, pow_one]
        exact (mul_le_mul_of_nonneg_right hxle (by positivity)).trans_eq
          (by rw [← hd, pow_add, mul_pow, ← pow_mul]; ring)
    _ < (c ^ a * y ^ q₂) ^ q₁ := (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ h1 (by positivity) hq2.ne') (by positivity)).trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm q₁ q₂])

private lemma cross_lt_x {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y)
    {a p₁ q₁ p₂ q₂ d : ℕ} (hq2 : 0 < q₂) (hd : a * q₁ + q₂ = d)
    (hp : p₂ * q₁ + 1 = p₁ * q₂) (hxgt : c ^ d < x) (h1 : x ^ p₁ < c * y ^ q₁) :
    c ^ a * x ^ p₂ < y ^ q₂ := by
  have hxpos := (pow_pos hc d).trans hxgt
  refine lt_of_pow_lt_pow_left₀ q₁ (by positivity) (lt_of_mul_lt_mul_left ?_ (pow_pos hc q₂).le)
  calc c ^ q₂ * (c ^ a * x ^ p₂) ^ q₁ < (x ^ p₁) ^ q₂ := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, add_comm q₂, hd,
          ← pow_mul, ← hp, add_comm, pow_add, pow_one]
        exact mul_lt_mul_of_pos_right hxgt (pow_pos hxpos _)
    _ < c ^ q₂ * (y ^ q₂) ^ q₁ := (pow_lt_pow_left₀ h1 (by positivity) hq2.ne').trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q₁ q₂])

/-! ### Lemma 5.1: Invariance & Boundedness of `largeParamJ0` -/

/-- Under `backwardStep c`, `largeParamJ0 c` is forward-invariant whenever `1 < ‖c‖`. -/
theorem largeParamJ0_mapsTo {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamJ0 c) (largeParamJ0 c) := by
  rintro z hz; rw [mem_largeParamJ0_iff] at hz ⊢; rcases hz with ⟨hQ, hxc, h1y, hyc⟩
  exact ⟨backwardStep_mem_backwardDomain hQ, by simpa only [backwardStep_fst] using hyc,
    by rw [norm_backwardStep_snd_of_lt_norm hxc, lt_div_iff₀ (zero_lt_one.trans h1y), one_mul]
       exact hyc,
    by rw [norm_backwardStep_snd_of_lt_norm hxc, div_lt_iff₀ (zero_lt_one.trans h1y)]
       exact lt_mul_of_one_lt_right (zero_lt_one.trans hc) h1y⟩

/-- `largeParamJ0 c` is a bounded subset of `ℚ_[p] × ℚ_[p]`. -/
theorem isBounded_largeParamJ0 (c : ℚ_[p]) : Bornology.IsBounded (largeParamJ0 c) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℚ_[p] × ℚ_[p])) (r := ‖c‖)).subset ?_
  intro z hz; rw [mem_largeParamJ0_iff] at hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]; exact max_le hz.2.1.le hz.2.2.2.le

/-- Every point of `largeParamJ0 c` lies in `backwardJuliaSet c` when `1 < ‖c‖`. -/
theorem largeParamJ0_subset_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJ0 c ⊆ backwardJuliaSet c :=
  subset_backwardJuliaSet_of_mapsTo_isBounded (fun _ hz ↦ hz.1) (largeParamJ0_mapsTo hc)
    (isBounded_largeParamJ0 c)

/-! ### Lemmas 5.2–5.4 (Slice Decompositions & Absorption of `largeParamJ`) -/

/-- Identity `largeParamJ c 1 = largeParamBSlice c 1` when `1 < ‖c‖`. -/
theorem largeParamJ_one_eq_largeParamBSlice_one {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJ c 1 = largeParamBSlice c 1 := by
  have hc0 := zero_lt_one.trans hc
  ext z; simp only [mem_largeParamJ_one_iff, mem_largeParamBSlice_one_iff]; constructor
  · rintro ⟨hQ, hcx, hyc, _, hxcy⟩
    exact ⟨hQ, hcx, (hxcy.trans (mul_lt_mul_of_pos_left hyc hc0)).trans_eq (sq _).symm,
      (inv_mul_lt_iff₀ hc0).mpr hxcy, hyc⟩
  · rintro ⟨hQ, hcx, _, hinv, hyc⟩
    exact ⟨hQ, hcx, hyc, hyc.trans hcx, (inv_mul_lt_iff₀ hc0).mp hinv⟩

/-- Decomposition `largeParamJ c (2 * n + 1) = largeParamBSlice c (2 * n) ∪ B_{2n+1}` for `n ≥ 1`.
-/
theorem largeParamJ_odd_eq_union_largeParamBSlice {c : ℚ_[p]} (hc : 1 < ‖c‖) {n : ℕ}
    (hn : 1 ≤ n) :
    largeParamJ c (2 * n + 1) = largeParamBSlice c (2 * n) ∪ largeParamBSlice c (2 * n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; have hc0 := zero_lt_one.trans hc
  have hcass_odd := paperFib_cassini_odd (Nat.le_add_left 1 m)
  have hcross_even := paperFib_cross_even (Nat.le_add_left 1 m)
  have hcass_even := paperFib_cassini_even m
  have hf_sum1 : paperFib (2 * (m + 1) - 1) + paperFib (2 * (m + 1)) =
      paperFib (2 * (m + 1) + 1) := by
    rw [show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega, paperFib_add_two,
      show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega, add_comm]
  have hf_sum2 : paperFib (2 * (m + 1)) + paperFib (2 * (m + 1) + 1) =
      paperFib (2 * (m + 1) + 2) := by rw [paperFib_add_two (2 * (m + 1)), add_comm]
  have hcross_1 : paperFib (2 * (m + 1)) * paperFib (2 * (m + 1) - 1) + 1 =
      paperFib (2 * (m + 1) - 2) * paperFib (2 * (m + 1) + 1) := by zify; linarith
  have hcass_1 : paperFib (2 * (m + 1) - 1) * paperFib (2 * (m + 1) + 1) + 1 =
      paperFib (2 * (m + 1)) * paperFib (2 * (m + 1)) := by zify; linear_combination -hcass_odd
  have hcass_2 : paperFib (2 * (m + 1) - 1) * paperFib (2 * (m + 1) - 1) + 1 =
      paperFib (2 * (m + 1) - 2) * paperFib (2 * (m + 1)) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega]; zify; linarith
  ext z; rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, Set.mem_union,
    mem_largeParamJ_two_mul_add_three_iff, mem_largeParamBSlice_two_mul_iff,
    mem_largeParamBSlice_two_mul_add_three_iff]
  have hx0 := norm_nonneg z.1; have hy0 := norm_nonneg z.2
  rw [lt_rpow_inv_iff_mul_pow_lt hc0 hx0 hy0 (paperFib_pos _),
    rpow_inv_lt_iff_pow_lt_mul hc0 hx0 hy0 (paperFib_pos _),
    lt_mul_rpow_inv_iff_pow_lt hc0.le hx0 hy0 (paperFib_pos _)]
  constructor
  · rintro ⟨hQ, h1, h2, _, h4⟩
    have hx_gt := cpow_lt_of_mul_pow_lt_and_pow_lt_mul hc0 hx0 hy0 (paperFib_pos _)
      (paperFib_pos _) hf_sum1 hcross_1 h1 h4
    have hx_lt := lt_cpow_of_pow_lt_mul_and_pow_lt_mul hc0 hx0 hy0 (paperFib_pos _)
      (paperFib_pos _) ((add_comm _ _).trans hf_sum2) hcass_1 h4 h2
    rcases le_or_gt ‖z.1‖ (‖c‖ ^ paperFib (2 * (m + 1) + 1)) with hle | hgt
    · exact Or.inl ⟨hQ, hx_gt, hle, h4, h1⟩
    · exact Or.inr ⟨hQ, hgt, hx_lt, h4, h2⟩
  · rintro (⟨hQ, _, hxle, h4, h1⟩ | ⟨hQ, hxgt, _, h4, h2⟩)
    · have ha1 := cross_le_y (a := 1) hc0 hx0 hy0 (paperFib_pos _) (by simpa using hf_sum1)
        hcass_2 hxle h1
      have ha0 := cross_le_y (a := 0) hc0 hx0 hy0 (paperFib_pos _) (by simp) hcross_1 hxle h1
      exact ⟨hQ, h1, by simpa using ha1, by simpa using ha0, h4⟩
    · have ha1 := cross_lt_y (a := 1) hc0 hy0 (paperFib_pos _)
        (by simpa using (add_comm _ _).trans hf_sum1) hcass_2 hxgt h2
      have ha0 := cross_lt_y (a := 0) hc0 hy0 (paperFib_pos _) (by simp) hcass_1 hxgt h2
      exact ⟨hQ, by simpa using ha1, h2, by simpa using ha0, h4⟩

/-- Decomposition `largeParamJ c 2 = largeParamASlice c 1 ∪ largeParamASlice c 2` for `1 < ‖c‖`.
-/
theorem largeParamJ_two_eq_union_largeParamASlice {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJ c 2 = largeParamASlice c 1 ∪ largeParamASlice c 2 := by
  have hc0 := zero_lt_one.trans hc
  ext z; simp only [Set.mem_union, mem_largeParamJ_two_iff, mem_largeParamASlice_one_iff,
    mem_largeParamASlice_two_iff, lt_mul_rpow_inv_two_iff hc0.le (norm_nonneg _) (norm_nonneg _)]
  constructor
  · rintro ⟨hQ, hcy, hxcy, _, hy2cx⟩
    have hsq : ‖c‖ ^ 2 < ‖z.2‖ ^ 2 := by rw [sq, sq]; exact mul_lt_mul'' hcy hcy hc0.le hc0.le
    have hx_gt : ‖c‖ < ‖z.1‖ := lt_of_mul_lt_mul_left (by linarith) hc0.le
    have hx_lt : ‖z.1‖ < ‖c‖ ^ 3 := by
      have hxz := hc0.trans hx_gt
      have hlt : ‖z.1‖ ^ 2 < ‖c‖ ^ 3 * ‖z.1‖ := calc
        ‖z.1‖ ^ 2 < ‖c‖ ^ 2 * ‖z.2‖ ^ 2 :=
          (pow_lt_pow_left₀ hxcy (norm_nonneg _) (by decide)).trans_eq (mul_pow _ _ 2)
        _ < ‖c‖ ^ 3 * ‖z.1‖ := by
          rw [pow_succ]; exact (mul_lt_mul_of_pos_left hy2cx (pow_pos hc0 2)).trans_eq (by ring)
      nlinarith
    rcases le_or_gt ‖z.1‖ (‖c‖ ^ 2) with hle | hgt
    · exact Or.inl ⟨hQ, hx_gt, hle, hcy, by simpa [mul_comm] using hy2cx⟩
    · exact Or.inr ⟨hQ, hgt, hx_lt, (inv_mul_lt_iff₀ hc0).mpr hxcy, by simpa [mul_comm] using hy2cx⟩
  · rintro (⟨hQ, _, hxle, hcy, hy2cx⟩ | ⟨hQ, hxgt, _, hinv, hy2cx⟩)
    · exact ⟨hQ, hcy, hxle.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_left hcy hc0),
        hxle.trans_lt (by rw [sq, sq]; exact mul_lt_mul'' hcy hcy hc0.le hc0.le),
        by simpa [mul_comm] using hy2cx⟩
    · have hxcy := (inv_mul_lt_iff₀ hc0).mp hinv
      have hcy : ‖c‖ < ‖z.2‖ := lt_of_mul_lt_mul_left (by simpa [sq] using hxgt.trans hxcy) hc0.le
      refine ⟨hQ, hcy, hxcy, lt_of_mul_lt_mul_left ?_ (norm_nonneg z.1),
        by simpa [mul_comm] using hy2cx⟩
      calc ‖z.1‖ * ‖z.1‖ < ‖c‖ ^ 2 * ‖z.2‖ ^ 2 := by
            rw [← sq, ← mul_pow]; exact pow_lt_pow_left₀ hxcy (norm_nonneg _) (by decide)
        _ < ‖z.1‖ * ‖z.2‖ ^ 2 := mul_lt_mul_of_pos_right (by simpa [sq] using hxgt)
            (pow_pos (hc0.trans hcy) 2)

/-- Decomposition `largeParamJ c (2 * n + 2) = largeParamASlice c (2 * n + 1) ∪ A_{2n+2}` for
`n ≥ 1`. -/
theorem largeParamJ_even_eq_union_largeParamASlice {c : ℚ_[p]} (hc : 1 < ‖c‖) {n : ℕ}
    (hn : 1 ≤ n) :
    largeParamJ c (2 * n + 2) =
      largeParamASlice c (2 * n + 1) ∪ largeParamASlice c (2 * n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; have hc0 := zero_lt_one.trans hc
  have hcass_even := paperFib_cassini_even (m + 1)
  have hcross_odd := paperFib_cross_odd (Nat.le_add_left 1 m)
  have hcass_odd := paperFib_cassini_odd (Nat.le_add_left 1 m)
  have hf_sum1 : paperFib (2 * (m + 1)) + paperFib (2 * (m + 1) + 1) =
      paperFib (2 * (m + 1) + 2) := by rw [paperFib_add_two (2 * (m + 1)), add_comm]
  have hf_sum2 : paperFib (2 * (m + 1) + 1) + paperFib (2 * (m + 1) + 2) =
      paperFib (2 * (m + 1) + 3) := by rw [paperFib_add_two (2 * (m + 1) + 1), add_comm]
  have hcross_1 : paperFib (2 * (m + 1) - 1) * paperFib (2 * (m + 1) + 2) + 1 =
      paperFib (2 * (m + 1) + 1) * paperFib (2 * (m + 1)) := by zify; linarith
  have hcass_1 : paperFib (2 * (m + 1) + 1) * paperFib (2 * (m + 1) + 1) + 1 =
      paperFib (2 * (m + 1)) * paperFib (2 * (m + 1) + 2) := by zify; linear_combination -hcass_even
  have hcass_2 : paperFib (2 * (m + 1) - 1) * paperFib (2 * (m + 1) + 1) + 1 =
      paperFib (2 * (m + 1)) * paperFib (2 * (m + 1)) := by zify; linear_combination -hcass_odd
  ext z; rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
    Set.mem_union, mem_largeParamJ_two_mul_add_four_iff, mem_largeParamASlice_two_mul_add_three_iff,
    mem_largeParamASlice_two_mul_add_four_iff]
  have hx0 := norm_nonneg z.1; have hy0 := norm_nonneg z.2
  rw [mul_rpow_inv_lt_iff_lt_pow hc0.le hx0 hy0 (paperFib_pos _),
    rpow_inv_lt_iff_pow_lt_mul hc0 hx0 hy0 (paperFib_pos _),
    lt_mul_rpow_inv_iff_pow_lt hc0.le hx0 hy0 (paperFib_pos _)]
  constructor
  · rintro ⟨hQ, h1, h2, _, h4⟩
    have hx_gt := cpow_lt_of_mul_pow_lt_and_pow_lt_mul' hc0 hx0 hy0 (paperFib_pos _)
      (paperFib_pos _) hf_sum1 hcross_1 h1 h4
    have hx_lt := lt_cpow_of_pow_lt_mul_and_pow_lt_mul hc0 hx0 hy0 (paperFib_pos _)
      (paperFib_pos _) hf_sum2 hcass_1 h2 h4
    rcases le_or_gt ‖z.1‖ (‖c‖ ^ paperFib (2 * (m + 1) + 2)) with hle | hgt
    · exact Or.inl ⟨hQ, hx_gt, hle, h1, h4⟩
    · exact Or.inr ⟨hQ, hgt, hx_lt, h2, h4⟩
  · rintro (⟨hQ, _, hxle, h1, h4⟩ | ⟨hQ, hxgt, _, h2, h4⟩)
    · have ha1 := cross_le_x (a := 1) hc0 hx0 hy0 (paperFib_pos _) (by simpa using hf_sum1)
        hcass_2 hxle h1
      have ha0 := cross_le_x (a := 0) hc0 hx0 hy0 (paperFib_pos _) (by simp) hcross_1 hxle h1
      exact ⟨hQ, h1, by simpa using ha1, by simpa using ha0, h4⟩
    · have ha1 := cross_lt_x (a := 1) hc0 hy0 (paperFib_pos _)
        (by simpa using (add_comm _ _).trans hf_sum1) hcass_2 hxgt h2
      have ha0 := cross_lt_x (a := 0) hc0 hy0 (paperFib_pos _) (by simp) hcass_1 hxgt h2
      exact ⟨hQ, by simpa using ha1, h2, by simpa using ha0, h4⟩

private lemma mul_pow_lt_div_pow {a b d : ℝ} (hb : 0 < b) {k m n : ℕ}
    (hkm : k + m = n) (h : d * b ^ n < a ^ m) : d * b ^ k < (a / b) ^ m := by
  rw [div_pow, lt_div_iff₀ (pow_pos hb m)]; simpa [mul_assoc, ← pow_add, hkm] using h

private lemma div_pow_lt_mul_pow {a b d : ℝ} (hb : 0 < b) {k m n : ℕ}
    (hkm : k + m = n) (h : a ^ m < d * b ^ n) : (a / b) ^ m < d * b ^ k := by
  rw [div_pow, div_lt_iff₀ (pow_pos hb m)]; simpa [mul_assoc, ← pow_add, hkm] using h

private lemma mul_div_pow_lt_pow {a b d : ℝ} (hb : 0 < b) {k m n : ℕ}
    (hkm : m + k = n) (h : d * a ^ m < b ^ n) : d * (a / b) ^ m < b ^ k := by
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos hb m)]
  simpa [← pow_add, add_comm k m, hkm] using h

private lemma pow_lt_mul_div_pow {a b d : ℝ} (hb : 0 < b) {k m n : ℕ}
    (hkm : k + m = n) (h : b ^ n < d * a ^ m) : b ^ k < d * (a / b) ^ m := by
  rw [div_pow, mul_div_assoc', lt_div_iff₀ (pow_pos hb m)]; simpa [← pow_add, hkm] using h

private lemma backwardStep_largeParamJ_odd {c : ℚ_[p]} (hc : 1 < ‖c‖) (n : ℕ) :
    Set.MapsTo (backwardStep c) (largeParamJ c (2 * n + 3)) (largeParamJ c (2 * n + 2)) := by
  intro z hz
  have hx_gt_pow : ‖c‖ ^ paperFib (2 * (n + 1)) < ‖z.1‖ := by
    have hz' := hz
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
      largeParamJ_odd_eq_union_largeParamBSlice hc (by omega : 1 ≤ n + 1)] at hz'
    rcases hz' with hB | hB
    · exact ((mem_largeParamBSlice_two_mul_iff c n z).mp hB).2.1
    · exact (pow_le_pow_right₀ hc.le (paperFib_le_succ _)).trans_lt
        ((mem_largeParamBSlice_two_mul_add_three_iff c n z).mp
          (by rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at hB)).2.1
  have hcx := (le_self_pow₀ hc.le (paperFib_pos (2 * (n + 1))).ne').trans_lt hx_gt_pow
  rcases (mem_largeParamJ_two_mul_add_three_iff c n z).mp hz with ⟨hQ, h1, h2, h3, h4⟩
  have hy0 := norm_pos_of_mem_backwardDomain_snd hQ; have hQ' := backwardStep_mem_backwardDomain hQ
  have hfst : ‖(backwardStep c z).1‖ = ‖z.2‖ := by simp
  have hsnd := norm_backwardStep_snd_of_norm_lt hcx
  cases n with
  | zero =>
    rw [mem_largeParamJ_two_iff]
    simp only [Nat.zero_add, mul_one, show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl,
      paperFib_zero, paperFib_one, paperFib_two, show paperFib 3 = 3 by decide, pow_one]
      at h1 h2 h3 h4
    refine ⟨hQ', by rw [hsnd]; exact (lt_div_iff₀ hy0).mpr h1,
      by rw [hfst, hsnd, mul_div_assoc', lt_div_iff₀ hy0, ← sq]; exact h2,
      by rw [hfst, hsnd, div_pow, lt_div_iff₀ (pow_pos hy0 2)]
         simpa [show ‖z.2‖ ^ 3 = ‖z.2‖ * ‖z.2‖ ^ 2 by ring] using h3,
      by rw [hfst, hsnd, div_pow, div_lt_iff₀ (pow_pos hy0 2)]
         simpa [mul_assoc, pow_succ] using h4⟩
  | succ k =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega, mem_largeParamJ_two_mul_add_four_iff]
    rw [show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega] at h1
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega] at h1 h2
    rw [show 2 * (k + 1 + 1) + 1 = 2 * k + 5 by omega] at h3 h4
    rw [show 2 * (k + 1 + 1) = 2 * k + 4 by omega] at h2 h3 h4
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) + 2 = 2 * k + 4 by omega,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    have hf3 : paperFib (2 * k + 3) + paperFib (2 * k + 4) = paperFib (2 * k + 5) := by
      rw [paperFib_add_two (2 * k + 3), add_comm]
    refine ⟨hQ',
      by rw [hfst, hsnd]; exact mul_pow_lt_div_pow hy0 (by rw [paperFib_add_two (2 * k + 1),
        add_comm]) h1,
      by rw [hfst, hsnd]; exact pow_lt_mul_div_pow hy0 (by rw [paperFib_add_two (2 * k + 2),
        add_comm]) h2,
      by rw [hfst, hsnd]; simpa using mul_pow_lt_div_pow (d := 1) hy0 hf3 (by simpa using h3),
      by rw [hfst, hsnd]; exact div_pow_lt_mul_pow hy0 hf3 h4⟩

private lemma backwardStep_largeParamJ_even {c : ℚ_[p]} (hc : 1 < ‖c‖) (n : ℕ) :
    Set.MapsTo (backwardStep c) (largeParamJ c (2 * n + 4)) (largeParamJ c (2 * n + 3)) := by
  intro z hz
  have hx_gt_pow : ‖c‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.1‖ := by
    have hz' := hz
    rw [show 2 * n + 4 = 2 * (n + 1) + 2 by omega,
      largeParamJ_even_eq_union_largeParamASlice hc (by omega : 1 ≤ n + 1)] at hz'
    rcases hz' with hA | hA
    · exact ((mem_largeParamASlice_two_mul_add_three_iff c n z).mp
        (by rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at hA)).2.1
    · exact (pow_le_pow_right₀ hc.le (paperFib_le_succ _)).trans_lt
        ((mem_largeParamASlice_two_mul_add_four_iff c n z).mp
          (by rwa [show 2 * (n + 1) + 2 = 2 * n + 4 by omega] at hA)).2.1
  have hcx := (le_self_pow₀ hc.le (paperFib_pos (2 * (n + 1) + 1)).ne').trans_lt hx_gt_pow
  rcases (mem_largeParamJ_two_mul_add_four_iff c n z).mp hz with ⟨hQ, h1, h2, h3, h4⟩
  have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
  have hfst : ‖(backwardStep c z).1‖ = ‖z.2‖ := by simp
  have hsnd := norm_backwardStep_snd_of_norm_lt hcx
  rw [mem_largeParamJ_two_mul_add_three_iff]
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h1
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h2 h3 h4
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at h1 h2
  rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega] at h3 h4
  rw [show 2 * (n + 1) - 2 = 2 * n by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
  have hf3 : paperFib (2 * n + 2) + paperFib (2 * n + 3) = paperFib (2 * n + 4) := by
    rw [paperFib_add_two (2 * n + 2), add_comm]
  refine ⟨backwardStep_mem_backwardDomain hQ,
    by rw [hfst, hsnd]; exact mul_div_pow_lt_pow hy0 (paperFib_add_two (2 * n)).symm h1,
    by rw [hfst, hsnd]
       exact div_pow_lt_mul_pow hy0 (by rw [paperFib_add_two (2 * n + 1), add_comm]) h2,
    by rw [hfst, hsnd]; simpa using div_pow_lt_mul_pow (d := 1) hy0 hf3 (by simpa using h3),
    by rw [hfst, hsnd]; exact pow_lt_mul_div_pow hy0 hf3 h4⟩

/-- One step of `backwardStep c` maps `largeParamJ c i` into `largeParamJ c (i - 1)` for `i ≥ 1`.
-/
theorem backwardStep_largeParamJ_subset {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    ∀ i ≥ 1, Set.MapsTo (backwardStep c) (largeParamJ c i) (largeParamJ c (i - 1)) := by
  intro i hi; rcases i with _ | _ | _ | k
  · omega
  · rintro z hz; rcases (mem_largeParamJ_one_iff c z).mp hz with ⟨hQ, hcx, hyc, hyx, hxcy⟩
    have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
    rw [show 1 - 1 = 0 by rfl, largeParamJ_zero, mem_largeParamJ0_iff]
    exact ⟨backwardStep_mem_backwardDomain hQ, by simpa using hyc,
      by rw [norm_backwardStep_snd_of_norm_lt hcx, lt_div_iff₀ hy0, one_mul]; exact hyx,
      by rw [norm_backwardStep_snd_of_norm_lt hcx, div_lt_iff₀ hy0]; exact hxcy⟩
  · have hc0 := zero_lt_one.trans hc
    rintro z hz; rcases (mem_largeParamJ_two_iff c z).mp hz with ⟨hQ, hcy, hxcy, hxy2, hy2cx⟩
    have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
    have hcx : ‖c‖ < ‖z.1‖ := lt_of_mul_lt_mul_left (by simpa [sq] using (by
      rw [sq, sq]; exact mul_lt_mul'' hcy hcy hc0.le hc0.le : ‖c‖ ^ 2 < ‖z.2‖ ^ 2).trans hy2cx)
      hc0.le
    rw [show 2 - 1 = 1 by rfl, mem_largeParamJ_one_iff]
    exact ⟨backwardStep_mem_backwardDomain hQ, by simpa using hcy,
      by rw [norm_backwardStep_snd_of_norm_lt hcx, div_lt_iff₀ hy0]; exact hxcy,
      by rw [backwardStep_fst, norm_backwardStep_snd_of_norm_lt hcx, div_lt_iff₀ hy0, ← sq]
         exact hxy2,
      by rw [backwardStep_fst, norm_backwardStep_snd_of_norm_lt hcx, mul_div_assoc',
        lt_div_iff₀ hy0, ← sq]; exact hy2cx⟩
  · rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show n + n + 3 = 2 * n + 3 by omega, show 2 * n + 3 - 1 = 2 * n + 2 by omega]
      exact backwardStep_largeParamJ_odd hc n
    · rw [show 2 * n + 1 + 3 = 2 * n + 4 by omega, show 2 * n + 4 - 1 = 2 * n + 3 by omega]
      exact backwardStep_largeParamJ_even hc n

/-- Iterates of `backwardStep c` absorb `largeParamJ c i` into `largeParamJ0 c` in `i` steps. -/
theorem backwardStep_iterate_largeParamJ_subset {c : ℚ_[p]} (hc : 1 < ‖c‖) (i : ℕ) :
    Set.MapsTo ((backwardStep c)^[i]) (largeParamJ c i) (largeParamJ0 c) := by
  induction i with
  | zero => simp [largeParamJ_zero, Set.mapsTo_id]
  | succ i ih =>
    intro z hz; rw [Function.iterate_succ_apply]
    exact ih (backwardStep_largeParamJ_subset hc (i + 1) (Nat.succ_pos i) hz)

private lemma largeParamJ_mem_backwardDomain {c : ℚ_[p]} (i : ℕ) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ largeParamJ c i) : z ∈ backwardDomain c := by
  rcases i with _ | _ | _ | k
  · rw [largeParamJ_zero, mem_largeParamJ0_iff] at hz; exact hz.1
  · exact ((mem_largeParamJ_one_iff c z).mp hz).1
  · exact ((mem_largeParamJ_two_iff c z).mp hz).1
  · rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ((mem_largeParamJ_two_mul_add_three_iff c r z).mp
        (by rwa [show r + r + 3 = 2 * r + 3 by omega] at hz)).1
    · exact ((mem_largeParamJ_two_mul_add_four_iff c r z).mp
        (by rwa [show 2 * r + 1 + 3 = 2 * r + 4 by omega] at hz)).1

/-- Every point of `largeParamJUnion c` lies in `(henonLikeMap c)^[n] '' largeParamJ0 c`
intersected with `backwardDomain c` for some `n : ℕ`. -/
theorem largeParamJUnion_subset_iUnion_iterate_inter {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJUnion c ⊆
      ⋃ n : ℕ, ((henonLikeMap c)^[n] '' largeParamJ0 c) ∩ backwardDomain c := by
  intro z hz; rcases (mem_largeParamJUnion_iff c z).mp hz with ⟨n, hn⟩
  have hzQ := largeParamJ_mem_backwardDomain n hn
  exact Set.mem_iUnion.mpr ⟨n, ⟨(backwardStep c)^[n] z,
    backwardStep_iterate_largeParamJ_subset hc n hn,
    henonLikeMap_iterate_backwardStep_iterate hzQ n⟩, hzQ⟩

/-- Every backward-valid forward iterate of `largeParamJ0 c` lies in `backwardJuliaSet c`. -/
theorem iUnion_iterate_inter_subset_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    (⋃ n : ℕ, ((henonLikeMap c)^[n] '' largeParamJ0 c) ∩ backwardDomain c) ⊆
      backwardJuliaSet c := by
  intro z hz; rcases Set.mem_iUnion.mp hz with ⟨n, ⟨w, hw, hwz⟩, hzQ⟩
  have hback : (backwardStep c)^[n] z = w :=
    ((mem_backwardDomain_iff_existsUnique c z).mp hzQ n).unique
      (henonLikeMap_iterate_backwardStep_iterate hzQ n) hwz
  rw [← backwardStep_iterate_mem_backwardJuliaSet_iff hzQ n, hback]
  exact largeParamJ0_subset_backwardJuliaSet hc hw

/-- Every point of `largeParamJUnion c` lies in `backwardJuliaSet c` when `1 < ‖c‖`. -/
theorem largeParamJUnion_subset_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJUnion c ⊆ backwardJuliaSet c :=
  (largeParamJUnion_subset_iUnion_iterate_inter hc).trans
    (iUnion_iterate_inter_subset_backwardJuliaSet hc)

/-! ### Lemma 5.5: Escape Regions `F`, `G`, and `H` -/

/-- `backwardStep c` maps `largeParamF c` into `largeParamG c` when `1 < ‖c‖`. -/
theorem largeParamF_mapsTo_largeParamG {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamF c) (largeParamG c) := by
  rintro z hz; rcases (mem_largeParamF_iff c z).mp hz with ⟨hQ, hxc, hy1⟩
  refine (mem_largeParamG_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    by simpa only [backwardStep_fst] using hy1.le.trans hc.le, ?_⟩
  rw [norm_backwardStep_snd_of_lt_norm hxc, lt_div_iff₀ (norm_pos_of_mem_backwardDomain_snd hQ)]
  exact mul_lt_of_lt_one_right (zero_lt_one.trans hc) hy1

/-- `backwardStep c` maps `largeParamG c` into `largeParamH c` when `1 < ‖c‖`. -/
theorem largeParamG_mapsTo_largeParamH {c : ℚ_[p]} (_hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamG c) (largeParamH c) := by
  rintro z hz; rcases (mem_largeParamG_iff c z).mp hz with ⟨hQ, hxc, hcy⟩
  refine (mem_largeParamH_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    by simpa only [backwardStep_fst] using hcy, ?_⟩
  rw [backwardStep_snd, norm_div, div_le_one (norm_pos_of_mem_backwardDomain_snd hQ),
    sub_eq_add_neg]
  exact ((Padic.nonarchimedean _ _).trans (max_le hxc (by simp [norm_neg]))).trans hcy.le

/-- `backwardStep c` maps `largeParamH c` into `largeParamG c` when `1 < ‖c‖`. -/
theorem largeParamH_mapsTo_largeParamG {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamH c) (largeParamG c) := by
  rintro z hz; rcases (mem_largeParamH_iff c z).mp hz with ⟨hQ, hcx, hy1⟩
  refine (mem_largeParamG_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    by simpa only [backwardStep_fst] using hy1.trans hc.le, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt hcx, lt_div_iff₀ (norm_pos_of_mem_backwardDomain_snd hQ)]
  exact (mul_le_of_le_one_right (zero_lt_one.trans hc).le hy1).trans_lt hcx

private lemma largeParamG_two_step_growth {c : ℚ_[p]} (hc : 1 < ‖c‖) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ largeParamG c) :
    (backwardStep c)^[2] z ∈ largeParamG c ∧
      (‖z.2‖ / ‖c‖) ^ 2 ≤ ‖((backwardStep c)^[2] z).2‖ / ‖c‖ := by
  have hc0 := zero_lt_one.trans hc
  refine ⟨largeParamH_mapsTo_largeParamG hc (largeParamG_mapsTo_largeParamH hc hz), ?_⟩
  rcases (mem_largeParamG_iff c z).mp hz with ⟨hQ, hxc, hcy⟩
  have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
  have hy1_pos := norm_pos_of_mem_backwardDomain_snd (backwardStep_mem_backwardDomain hQ)
  have hy1_le : ‖(backwardStep c z).2‖ ≤ ‖c‖ / ‖z.2‖ := by
    rw [backwardStep_snd, norm_div, sub_eq_add_neg]; exact div_le_div_of_nonneg_right
      ((Padic.nonarchimedean _ _).trans (max_le hxc (by simp [norm_neg]))) hy0.le
  rw [Function.iterate_succ_apply', Function.iterate_one,
    norm_backwardStep_snd_of_norm_lt (by simpa using hcy), backwardStep_fst, div_pow, div_div,
    div_le_div_iff₀ (pow_pos hc0 2) (mul_pos hy1_pos hc0)]
  calc ‖z.2‖ ^ 2 * (‖(backwardStep c z).2‖ * ‖c‖) ≤ ‖z.2‖ ^ 2 * (‖c‖ / ‖z.2‖ * ‖c‖) := by gcongr
    _ = ‖z.2‖ * ‖c‖ ^ 2 := by field_simp [hy0.ne']

/-- Backward orbits starting in `largeParamG c` grow to infinity in norm when `1 < ‖c‖`. -/
theorem tendsto_norm_largeParamG {c : ℚ_[p]} (hc : 1 < ‖c‖) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ largeParamG c) : Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  have hc0 := zero_lt_one.trans hc
  have hpair : ∀ k : ℕ, (backwardStep c)^[2 * k] z ∈ largeParamG c ∧
      (‖z.2‖ / ‖c‖) ^ (2 ^ k) ≤ ‖((backwardStep c)^[2 * k] z).2‖ / ‖c‖ := fun k ↦ by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have hs := largeParamG_two_step_growth hc ih.1
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
      refine ⟨hs.1, le_trans ?_ hs.2⟩
      rw [pow_succ, pow_mul]; exact pow_le_pow_left₀ (by positivity) ih.2 2
  have hlower : ∀ n : ℕ, ‖c‖ * (‖z.2‖ / ‖c‖) ^ (2 ^ (n / 2)) ≤ ‖(backwardStep c)^[n] z‖ := by
    intro n; rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 := (le_div_iff₀ hc0).mp (hpair k).2; rw [mul_comm] at h1
      rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by omega, Prod.norm_def]
      exact h1.trans (le_max_right _ _)
    · have h1 := (le_div_iff₀ hc0).mp (hpair k).2; rw [mul_comm] at h1
      rw [show (2 * k + 1) / 2 = k by omega, add_comm, Function.iterate_add_apply,
        Function.iterate_one, Prod.norm_def]; exact h1.trans (by simp [backwardStep_fst])
  exact tendsto_atTop_mono hlower (((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hc0).mpr ((mem_largeParamG_iff c z).mp hz).2.2)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩))).const_mul_atTop hc0)

/-- The union `largeParamF c ∪ largeParamG c ∪ largeParamH c` lies in
`backwardDomain c \ backwardJuliaSet c` when `1 < ‖c‖`. -/
theorem largeParamFGH_subset_sdiff_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamF c ∪ largeParamG c ∪ largeParamH c ⊆ backwardDomain c \ backwardJuliaSet c := by
  rintro z ((hzF | hzG) | hzH)
  · exact ⟨hzF.1, fun hzK ↦ notMem_backwardJuliaSet_of_tendsto_norm_atTop
      (tendsto_norm_largeParamG hc (largeParamF_mapsTo_largeParamG hc hzF))
      ((backwardStep_mem_backwardJuliaSet_iff hzF.1).mpr hzK)⟩
  · exact ⟨hzG.1, notMem_backwardJuliaSet_of_tendsto_norm_atTop (tendsto_norm_largeParamG hc hzG)⟩
  · exact ⟨hzH.1, fun hzK ↦ notMem_backwardJuliaSet_of_tendsto_norm_atTop
      (tendsto_norm_largeParamG hc (largeParamH_mapsTo_largeParamG hc hzH))
      ((backwardStep_mem_backwardJuliaSet_iff hzH.1).mpr hzK)⟩

/-- The union `largeParamF c ∪ largeParamG c ∪ largeParamH c` is disjoint from
`backwardJuliaSet c` when `1 < ‖c‖`. -/
theorem largeParamFGH_disjoint_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Disjoint (largeParamF c ∪ largeParamG c ∪ largeParamH c) (backwardJuliaSet c) :=
  Set.disjoint_left.mpr fun _ hz hzK ↦ (largeParamFGH_subset_sdiff_backwardJuliaSet hc hz).2 hzK

/-! ### Lemma 5.6: Escape Regions `M_i` (Repaired `M_2` Inclusion) -/

private lemma exists_mem_range_fib_interval {c y : ℝ} (hc : 1 < c) (hy1 : 1 < y) :
    ∀ n : ℕ, y ≤ c ^ paperFib (2 * n + 1) →
      ∃ i ∈ Finset.range (n + 1), c ^ Nat.fib (2 * i) < y ∧ y ≤ c ^ paperFib (2 * i + 1)
  | 0, h => ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 0), by simpa using hy1, h⟩
  | n + 1, h => by
    rcases le_or_gt y (c ^ paperFib (2 * n + 1)) with hle | hgt
    · obtain ⟨i, hi, hi1, hi2⟩ := exists_mem_range_fib_interval hc hy1 n hle
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hi1, hi2⟩
    · exact ⟨n + 1, Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)),
        by simpa [paperFib_def, show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using hgt, h⟩

private lemma backwardStep_largeParamM_one {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamM c 1) (largeParamG c) := by
  have hc0 := zero_lt_one.trans hc
  rintro z hz; rcases (mem_largeParamM_one_iff c z).mp hz with ⟨hQ, hcx, _, hyc, hyinv⟩
  refine (mem_largeParamG_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ, by simpa using hyc, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt hcx, lt_div_iff₀ (norm_pos_of_mem_backwardDomain_snd hQ)]
  exact (lt_inv_mul_iff₀ hc0).mp hyinv

private lemma backwardStep_largeParamM_two {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamM c 2) (largeParamH c ∪ largeParamM c 1) := by
  have hc0 := zero_lt_one.trans hc; intro z hz
  rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, mem_largeParamM_two_mul_add_two_iff] at hz
  simp only [mul_zero, zero_add, paperFib_one, paperFib_two, show paperFib 3 = 3 by decide,
    pow_one] at hz
  rcases hz with ⟨hQ, hcx, hxc3, hcy2⟩; have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
  rw [Real.rpow_inv_lt_iff_of_pos (by positivity) hy0.le (by norm_num), Real.rpow_natCast] at hcy2
  have hcy := lt_of_pow_lt_pow_left₀ 2 hy0.le
    (by nlinarith [sq ‖c‖, mul_lt_mul_of_pos_left hcx hc0])
  have hQ' := backwardStep_mem_backwardDomain hQ
  have hfst : ‖(backwardStep c z).1‖ = ‖z.2‖ := by simp
  have hsnd := norm_backwardStep_snd_of_norm_lt hcx
  rcases le_or_gt (‖z.1‖ / ‖z.2‖) 1 with hy'1 | hy'1
  · exact Or.inl ⟨hQ', by rwa [hfst], by rwa [hsnd]⟩
  · right; rw [mem_largeParamM_one_iff]; refine ⟨hQ', by rwa [hfst], by rwa [hsnd], ?_, ?_⟩
    · rw [hsnd]; refine (lt_of_pow_lt_pow_left₀ 2 hc0.le ?_).le
      rw [div_pow, div_lt_iff₀ (pow_pos hy0 2)]
      calc ‖z.1‖ ^ 2 ≤ ‖c‖ ^ 3 * ‖z.1‖ := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hxc3 (norm_nonneg _)
        _ < ‖c‖ ^ 2 * ‖z.2‖ ^ 2 := by
            rw [pow_succ]; exact (mul_lt_mul_of_pos_left hcy2 (pow_pos hc0 2)).trans_eq' (by ring)
    · rw [hfst, hsnd, lt_inv_mul_iff₀ hc0, mul_div_assoc', div_lt_iff₀ hy0, ← sq]; exact hcy2

private lemma backwardStep_largeParamM_even {c : ℚ_[p]} (hc : 1 < ‖c‖) {n : ℕ} (_hn : 1 ≤ n) :
    Set.MapsTo (backwardStep c) (largeParamM c (2 * n + 2))
      (largeParamH c ∪ ⋃ i ∈ Finset.range (n + 1), largeParamM c (2 * i + 1)) := by
  have hc0 := zero_lt_one.trans hc
  intro z hz; rcases (mem_largeParamM_two_mul_add_two_iff c n z).mp hz with ⟨hQ, hcxp, hxle, hlow⟩
  have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
  rw [mul_rpow_inv_lt_iff_lt_pow hc0.le (norm_nonneg _) hy0.le (paperFib_pos _)] at hlow
  have hcx := (le_self_pow₀ hc.le (paperFib_pos (2 * n + 1)).ne').trans_lt hcxp
  have hQ' := backwardStep_mem_backwardDomain hQ
  have hfst : ‖(backwardStep c z).1‖ = ‖z.2‖ := by simp
  have hsnd := norm_backwardStep_snd_of_norm_lt hcx
  have hfib_e : paperFib (2 * n) * paperFib (2 * n + 2) =
      paperFib (2 * n + 1) * paperFib (2 * n + 1) + 1 := by
    have := paperFib_cassini_even n; zify; linear_combination this
  have hfib_c : paperFib (2 * n + 2) * paperFib (2 * n + 1) + 1 =
      paperFib (2 * n + 3) * paperFib (2 * n) := by
    have := paperFib_cross_succ_even n; zify; linear_combination -this
  have hf_sum : paperFib (2 * n) + paperFib (2 * n + 1) = paperFib (2 * n + 2) := by
    rw [paperFib_add_two (2 * n), add_comm]
  have hx'_gt : ‖c‖ ^ paperFib (2 * n) < ‖(backwardStep c z).1‖ := by
    rw [hfst]; refine lt_of_pow_lt_pow_left₀ (paperFib (2 * n + 2)) hy0.le ?_
    calc (‖c‖ ^ paperFib (2 * n)) ^ paperFib (2 * n + 2)
        = ‖c‖ * (‖c‖ ^ paperFib (2 * n + 1)) ^ paperFib (2 * n + 1) := by
          rw [← pow_mul, hfib_e, add_comm, pow_add, pow_one, ← pow_mul]
      _ < ‖z.2‖ ^ paperFib (2 * n + 2) := hlow.trans'
          (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hcxp (by positivity) (paperFib_pos _).ne') hc0)
  have hy'_lt : ‖(backwardStep c z).2‖ < ‖c‖ ^ paperFib (2 * n + 1) := by
    rw [hsnd]; refine lt_of_pow_lt_pow_left₀ (paperFib (2 * n + 2)) (by positivity) ?_
    rw [div_pow, div_lt_iff₀ (pow_pos hy0 (paperFib (2 * n + 2)))]
    calc ‖z.1‖ ^ paperFib (2 * n + 2)
        ≤ (‖c‖ ^ paperFib (2 * n + 3)) ^ paperFib (2 * n) * ‖z.1‖ ^ paperFib (2 * n + 1) := by
          rw [← hf_sum, pow_add]; gcongr
      _ = ‖c‖ ^ (paperFib (2 * n + 1) * paperFib (2 * n + 2)) *
            (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) := by
          rw [← pow_mul, ← hfib_c, pow_add, pow_one, mul_comm (paperFib (2 * n + 2))]; ring
      _ < (‖c‖ ^ paperFib (2 * n + 1)) ^ paperFib (2 * n + 2) * ‖z.2‖ ^ paperFib (2 * n + 2) := by
          rw [← pow_mul]; exact mul_lt_mul_of_pos_left hlow (pow_pos hc0 _)
  rcases le_or_gt ‖(backwardStep c z).2‖ 1 with hy1 | hy1
  · exact Or.inl ⟨hQ', (le_self_pow₀ hc.le (paperFib_pos _).ne').trans_lt hx'_gt, hy1⟩
  · right; obtain ⟨i, hi, hlo, hhi⟩ := exists_mem_range_fib_interval hc hy1 n hy'_lt.le
    have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Set.mem_iUnion₂.mpr ⟨i, hi, (mem_largeParamM_two_mul_add_one_iff c i _).mpr
      ⟨hQ', (pow_le_pow_right₀ hc.le (paperFib_mono (by omega))).trans_lt hx'_gt, hlo, hhi, ?_⟩⟩
    rw [lt_rpow_inv_iff_mul_pow_lt hc0 (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)]
    rcases eq_or_lt_of_le hin with rfl | hilt
    · rw [hfst, hsnd]; exact mul_div_pow_lt_pow hy0 ((add_comm _ _).trans hf_sum) hlow
    · have hfib_i : 1 + paperFib (2 * i + 1) * paperFib (2 * i + 1) =
          paperFib (2 * i) * paperFib (2 * i + 2) := by
        have := paperFib_cassini_even i; zify; linear_combination -this
      calc ‖c‖ * ‖(backwardStep c z).2‖ ^ paperFib (2 * i + 1)
          ≤ ‖c‖ * (‖c‖ ^ paperFib (2 * i + 1)) ^ paperFib (2 * i + 1) := by gcongr
        _ ≤ (‖c‖ ^ paperFib (2 * n)) ^ paperFib (2 * i) := by
            rw [← pow_mul, ← pow_succ', add_comm _ 1, hfib_i, ← pow_mul,
              mul_comm (paperFib (2 * n))]
            exact pow_le_pow_right₀ hc.le (Nat.mul_le_mul_left _ (paperFib_mono (by omega)))
        _ < ‖(backwardStep c z).1‖ ^ paperFib (2 * i) :=
            pow_lt_pow_left₀ hx'_gt (by positivity) (paperFib_pos _).ne'

private lemma backwardStep_largeParamM_odd {c : ℚ_[p]} (hc : 1 < ‖c‖) {n : ℕ} (hn : 1 ≤ n) :
    Set.MapsTo (backwardStep c) (largeParamM c (2 * n + 1)) (largeParamM c (2 * n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; have hc0 := zero_lt_one.trans hc
  intro z hz; rw [show 2 * (k + 1) = 2 * k + 2 by omega, mem_largeParamM_two_mul_add_two_iff]
  rcases (mem_largeParamM_two_mul_add_one_iff c (k + 1) z).mp hz with ⟨hQ, hcxp, hlo, hhi, hup⟩
  rw [lt_rpow_inv_iff_mul_pow_lt hc0 (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)] at hup
  have hcx := (le_self_pow₀ hc.le (paperFib_pos (2 * (k + 1))).ne').trans_lt hcxp
  refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst,
    (show Nat.fib (2 * (k + 1)) = paperFib (2 * k + 1) by
      rw [paperFib_def, show 2 * (k + 1) = 2 * k + 1 + 1 by omega])] using hlo,
    by simpa [backwardStep_fst, show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using hhi, ?_⟩
  rw [mul_rpow_inv_lt_iff_lt_pow hc0.le (norm_nonneg _) (norm_nonneg _) (paperFib_pos _),
    backwardStep_fst, norm_backwardStep_snd_of_norm_lt hcx]
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hup
  exact mul_pow_lt_div_pow (norm_pos_of_mem_backwardDomain_snd hQ)
    (by rw [paperFib_add_two (2 * k + 1), add_comm]) hup

/-- Repaired backward-step inclusions for `largeParamM c i` (`i ≥ 1`) when `1 < ‖c‖`. -/
theorem backwardStep_largeParamM_subset {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamM c 1) (largeParamG c) ∧
    Set.MapsTo (backwardStep c) (largeParamM c 2) (largeParamH c ∪ largeParamM c 1) ∧
    (∀ n ≥ 1, Set.MapsTo (backwardStep c) (largeParamM c (2 * n + 2))
      (largeParamH c ∪ ⋃ i ∈ Finset.range (n + 1), largeParamM c (2 * i + 1))) ∧
    (∀ n ≥ 1, Set.MapsTo (backwardStep c) (largeParamM c (2 * n + 1)) (largeParamM c (2 * n))) :=
  ⟨backwardStep_largeParamM_one hc, backwardStep_largeParamM_two hc,
    fun _ hn ↦ backwardStep_largeParamM_even hc hn, fun _ hn ↦ backwardStep_largeParamM_odd hc hn⟩

private lemma largeParamM_mem_backwardDomain {c : ℚ_[p]} (i : ℕ) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ largeParamM c i) : z ∈ backwardDomain c := by
  rcases i with _ | k
  · simp at hz
  · rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ((mem_largeParamM_two_mul_add_one_iff c n z).mp
        (by rwa [show n + n + 1 = 2 * n + 1 by omega] at hz)).1
    · exact ((mem_largeParamM_two_mul_add_two_iff c n z).mp
        (by rwa [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hz)).1

/-- Every point of `largeParamMUnion c` lies in `backwardDomain c \ backwardJuliaSet c`
when `1 < ‖c‖`. -/
theorem largeParamMUnion_subset_sdiff_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamMUnion c ⊆ backwardDomain c \ backwardJuliaSet c := by
  have hmain : ∀ i : ℕ, 1 ≤ i → largeParamM c i ⊆ backwardDomain c \ backwardJuliaSet c := by
    intro i; induction i using Nat.strong_induction_on with | ind i ih =>
    intro hi z hz; have hQ := largeParamM_mem_backwardDomain i hz
    refine ⟨hQ, fun hzK ↦ ?_⟩; have hK' := (backwardStep_mem_backwardJuliaSet_iff hQ).mpr hzK
    rcases i with _ | _ | _ | k
    · omega
    · exact (largeParamFGH_disjoint_backwardJuliaSet hc).le_bot
        ⟨Or.inl (Or.inr (backwardStep_largeParamM_one hc hz)), hK'⟩
    · exact (backwardStep_largeParamM_two hc hz).elim
        (fun hH ↦ (largeParamFGH_disjoint_backwardJuliaSet hc).le_bot ⟨Or.inr hH, hK'⟩)
        (fun hM1 ↦ (ih 1 (by omega) (by omega) hM1).2 hK')
    · rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact (ih (2 * (n + 1)) (by omega) (by omega) (backwardStep_largeParamM_odd hc (n := n + 1)
          (by omega) (by rwa [show n + n + 1 + 1 + 1 = 2 * (n + 1) + 1 by omega] at hz))).2 hK'
      · rw [show (2 * n + 1) + 1 + 1 + 1 = 2 * (n + 1) + 2 by omega] at hz
        rcases backwardStep_largeParamM_even hc (n := n + 1) (by omega) hz with hH | hU
        · exact (largeParamFGH_disjoint_backwardJuliaSet hc).le_bot ⟨Or.inr hH, hK'⟩
        · obtain ⟨j, hj, hjM⟩ := Set.mem_iUnion₂.mp hU; have hjn := Finset.mem_range.mp hj
          exact (ih (2 * j + 1) (by omega) (by omega) hjM).2 hK'
  intro z hz; rcases (mem_largeParamMUnion_iff c z).mp hz with ⟨i, hi, hzi⟩; exact hmain i hi hzi

/-! ### Partition of `backwardDomain c` & Theorem 3.2(a)–(b) -/

private lemma rpow_inv_nat_pow {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 0 < k) :
    ((a ^ ((k : ℝ)⁻¹)) ^ k) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),
    Real.rpow_one]

private lemma le_paperFib : ∀ k : ℕ, k ≤ paperFib k
  | 0 | 1 => by simp
  | k + 2 => by
    rw [paperFib_add_two]; have := le_paperFib k; have := le_paperFib (k + 1)
    have := paperFib_pos k; have := paperFib_pos (k + 1); omega

private lemma exists_paperFib_bracket {c x : ℝ} (hc : 1 < c) (hcx : c < x) :
    ∃ k : ℕ, 1 ≤ k ∧ c ^ paperFib k < x ∧ x ≤ c ^ paperFib (k + 1) := by
  have aux : ∀ N : ℕ, x ≤ c ^ paperFib (N + 1) →
      ∃ k : ℕ, 1 ≤ k ∧ c ^ paperFib k < x ∧ x ≤ c ^ paperFib (k + 1) := fun N ↦ by
    induction N with
    | zero => intro h; simp only [zero_add, paperFib_one, pow_one] at h; linarith
    | succ N ih =>
      intro hle; rcases le_or_gt x (c ^ paperFib (N + 1)) with hle' | hgt
      · exact ih hle'
      · exact ⟨N + 1, Nat.le_add_left 1 N, hgt, hle⟩
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually
    (Filter.eventually_ge_atTop x) |>.exists
  exact aux N (hN.trans (pow_le_pow_right₀ hc.le ((Nat.le_succ N).trans (le_paperFib (N + 1)))))

private lemma mem_largeParamH_or_M_of_lt_b1 {c : ℚ_[p]} (hc : 1 < ‖c‖) (m : ℕ)
    {z : ℚ_[p] × ℚ_[p]} (hzQ : z ∈ backwardDomain c) (hcx : ‖c‖ ^ paperFib (2 * m) < ‖z.1‖)
    (hy_le : ‖z.2‖ ≤ ‖c‖ ^ paperFib (2 * m + 1))
    (hy_lt : ‖z.2‖ < (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * m)) ^ ((paperFib (2 * m + 1) : ℝ)⁻¹)) :
    z ∈ largeParamH c ∪ largeParamMUnion c := by
  have hc0 := zero_lt_one.trans hc
  rcases le_or_gt ‖z.2‖ 1 with hy1 | hy1
  · exact Or.inl ⟨hzQ, (le_self_pow₀ hc.le (paperFib_pos _).ne').trans_lt hcx, hy1⟩
  · obtain ⟨i, hi, hlo, hhi⟩ := exists_mem_range_fib_interval hc hy1 m hy_le
    have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Or.inr ((mem_largeParamMUnion_iff c z).mpr ⟨2 * i + 1, by omega, ?_⟩)
    rw [mem_largeParamM_two_mul_add_one_iff]
    refine ⟨hzQ, (pow_le_pow_right₀ hc.le (paperFib_mono (by omega))).trans_lt hcx, hlo, hhi, ?_⟩
    rcases eq_or_lt_of_le him with rfl | hilt
    · exact hy_lt
    · rw [lt_rpow_inv_iff_mul_pow_lt hc0 (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)]
      have hfib : 1 + paperFib (2 * i + 1) * paperFib (2 * i + 1) =
          paperFib (2 * i) * paperFib (2 * i + 2) := by
        have := paperFib_cassini_even i; zify; linear_combination -this
      calc ‖c‖ * ‖z.2‖ ^ paperFib (2 * i + 1)
          ≤ ‖c‖ * (‖c‖ ^ paperFib (2 * i + 1)) ^ paperFib (2 * i + 1) := by gcongr
        _ ≤ (‖c‖ ^ paperFib (2 * m)) ^ paperFib (2 * i) := by
            rw [← pow_mul, ← pow_succ', add_comm _ 1, hfib, ← pow_mul, mul_comm (paperFib (2 * m))]
            exact pow_le_pow_right₀ hc.le (Nat.mul_le_mul_left _ (paperFib_mono (by omega)))
        _ < ‖z.1‖ ^ paperFib (2 * i) := pow_lt_pow_left₀ hcx (by positivity) (paperFib_pos _).ne'

private lemma largeParam_band_split {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (b1 b2 b3 : ℝ)
    (h_lt1 : ‖z.2‖ < b1 → z ∈ largeParamH c ∪ largeParamMUnion c)
    (h_eq1 : ‖z.2‖ = b1 → z ∈ largeParamC c)
    (h_12 : b1 < ‖z.2‖ → ‖z.2‖ < b2 → z ∈ largeParamJUnion c)
    (h_eq2 : ‖z.2‖ = b2 → z ∈ largeParamC c)
    (h_23 : b2 < ‖z.2‖ → ‖z.2‖ < b3 → z ∈ largeParamJUnion c)
    (h_eq3 : ‖z.2‖ = b3 → z ∈ largeParamC c) (h_gt3 : b3 < ‖z.2‖ → z ∈ largeParamMUnion c) :
    z ∈ largeParamC c ∪ largeParamJUnion c ∪ largeParamH c ∪ largeParamMUnion c := by
  rcases lt_trichotomy ‖z.2‖ b1 with h1 | h1 | h1
  · exact (h_lt1 h1).elim (fun hH ↦ Or.inl (Or.inr hH)) Or.inr
  · exact Or.inl (Or.inl (Or.inl (h_eq1 h1)))
  · rcases lt_trichotomy ‖z.2‖ b2 with h2 | h2 | h2
    · exact Or.inl (Or.inl (Or.inr (h_12 h1 h2)))
    · exact Or.inl (Or.inl (Or.inl (h_eq2 h2)))
    · rcases lt_trichotomy ‖z.2‖ b3 with h3 | h3 | h3
      · exact Or.inl (Or.inl (Or.inr (h_23 h2 h3)))
      · exact Or.inl (Or.inl (Or.inl (h_eq3 h3)))
      · exact Or.inr (h_gt3 h3)

private lemma largeParam_partition_band_zero {c : ℚ_[p]} (hc : 1 < ‖c‖)
    {z : ℚ_[p] × ℚ_[p]} (hzQ : z ∈ backwardDomain c)
    (h1 : ‖c‖ < ‖z.1‖) (h2 : ‖z.1‖ ≤ ‖c‖ ^ 2) :
    z ∈ largeParamC c ∪ largeParamJUnion c ∪ largeParamH c ∪ largeParamMUnion c := by
  have hc0 := zero_lt_one.trans hc
  have hle_c3 : ‖z.1‖ ≤ ‖c‖ ^ 3 := h2.trans (pow_le_pow_right₀ hc.le (by decide))
  have hb1 : ‖c‖⁻¹ * ‖z.1‖ ≤ ‖c‖ := by rw [inv_mul_le_iff₀ hc0, ← sq]; exact h2
  refine largeParam_band_split (‖c‖⁻¹ * ‖z.1‖) ‖c‖ ((‖c‖ * ‖z.1‖) ^ ((2 : ℝ)⁻¹))
    (fun hy ↦ mem_largeParamH_or_M_of_lt_b1 hc 0 hzQ (by simpa using h1)
      (by simpa using hy.le.trans hb1) (by simpa using hy))
    (fun hy ↦ (mem_largeParamC_iff c z).mpr ⟨1, Or.inl (by
      rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, mem_largeParamCSeq_two_mul_add_one_iff]
      simpa using ⟨hzQ, h1, h2, hy⟩)⟩)
    (fun hy1 hy2 ↦ (mem_largeParamJUnion_iff c z).mpr ⟨1, by
      rw [largeParamJ_one_eq_largeParamBSlice_one hc, mem_largeParamBSlice_one_iff]
      exact ⟨hzQ, h1, lt_of_le_of_ne h2 fun heq ↦ by
        rw [heq, sq, inv_mul_cancel_left₀ hc0.ne'] at hy1; linarith, hy1, hy2⟩⟩)
    (fun hyc ↦ (mem_largeParamC_iff c z).mpr (by
      rcases eq_or_lt_of_le h2 with heq | hlt
      · exact ⟨1, Or.inl (by
          rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, mem_largeParamCSeq_two_mul_add_one_iff]
          simpa using ⟨hzQ, h1, h2, by rw [heq, sq, inv_mul_cancel_left₀ hc0.ne']; exact hyc⟩)⟩
      · exact ⟨0, Or.inr ((mem_largeParamDSeq_two_iff c z).mpr ⟨hzQ, h1, hlt, hyc⟩)⟩))
    (fun hyc hya ↦ (mem_largeParamJUnion_iff c z).mpr ⟨2, by
      rw [largeParamJ_two_eq_union_largeParamASlice hc]; left
      exact (mem_largeParamASlice_one_iff c z).mpr ⟨hzQ, h1, h2, hyc, hya⟩⟩)
    (fun hya ↦ (mem_largeParamC_iff c z).mpr ⟨2, Or.inl (by
      rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, mem_largeParamCSeq_two_mul_add_two_iff]
      simpa using ⟨hzQ, h1, hle_c3, hya⟩)⟩)
    (fun hya ↦ (mem_largeParamMUnion_iff c z).mpr ⟨2, by omega, by
      rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, mem_largeParamM_two_mul_add_two_iff]
      simpa using ⟨hzQ, h1, hle_c3, hya⟩⟩)

private lemma inv_mul_rpow_eq_mul_rpow {c x : ℝ} (hc : 0 < c)
    {p₁ q₁ p₂ q₂ d : ℕ} (hq1 : 0 < q₁) (hq2 : 0 < q₂) (hq : q₁ + q₂ = d)
    (hp : p₂ * q₁ + 1 = p₁ * q₂) (heq : x = c ^ d) :
    (c⁻¹ * x ^ p₁) ^ ((q₁ : ℝ)⁻¹) = (c * x ^ p₂) ^ ((q₂ : ℝ)⁻¹) := by
  subst heq
  refine (pow_left_inj₀ (by positivity) (by positivity) (Nat.mul_pos hq1 hq2).ne').mp ?_
  rw [pow_mul, rpow_inv_nat_pow (by positivity) hq1, mul_comm q₁ q₂, pow_mul,
    rpow_inv_nat_pow (by positivity) hq2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow,
    ← pow_mul, ← pow_mul, inv_mul_eq_iff_eq_mul₀ (pow_pos hc _).ne', ← pow_add, ← pow_add]
  congr 1; zify; have h1 : (q₁ : ℤ) + q₂ = d := by exact_mod_cast hq
  have h2 : (p₂ : ℤ) * q₁ + 1 = p₁ * q₂ := by exact_mod_cast hp
  nlinarith

private lemma inv_mul_rpow_le_cpow_of_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x)
    {p q r s : ℕ} (hq : 0 < q) (hpow : p * s ≤ r * q + 1) (hxle : x ≤ c ^ s) :
    (c⁻¹ * x ^ p) ^ ((q : ℝ)⁻¹) ≤ c ^ r := by
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) ?_
  rw [rpow_inv_nat_pow (by positivity) hq, ← pow_mul, inv_mul_le_iff₀ (zero_lt_one.trans_le hc)]
  calc x ^ p ≤ (c ^ s) ^ p := pow_le_pow_left₀ hx hxle _
    _ ≤ c * c ^ (r * q) := by
        rw [← pow_mul, mul_comm s p, ← pow_succ']; exact pow_le_pow_right₀ hc (by omega)

private lemma largeParam_partition_odd_band {c : ℚ_[p]} (hc : 1 < ‖c‖) (m : ℕ)
    {z : ℚ_[p] × ℚ_[p]} (hzQ : z ∈ backwardDomain c)
    (h1 : ‖c‖ ^ paperFib (2 * (m + 1) + 1) < ‖z.1‖)
    (h2 : ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * (m + 1) + 2)) :
    z ∈ largeParamC c ∪ largeParamJUnion c ∪ largeParamH c ∪ largeParamMUnion c := by
  set n := m + 1; have hn1 : 1 ≤ n := Nat.le_add_left 1 m
  have hc0 := zero_lt_one.trans hc; have hx0 := norm_nonneg z.1
  set b1 := (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹)
  set b2 := (‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1)) ^ ((paperFib (2 * n) : ℝ)⁻¹)
  set b3 := (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹)
  have hf12 : paperFib (2 * n) + paperFib (2 * n + 1) = paperFib (2 * n + 2) := by
    rw [paperFib_add_two (2 * n), add_comm]
  have hcass_odd := paperFib_cassini_odd hn1; have hcass_even := paperFib_cassini_even n
  have hb1_le_c : b1 ≤ ‖c‖ ^ paperFib (2 * n + 1) :=
    inv_mul_rpow_le_cpow_of_le hc.le hx0 (paperFib_pos _) (by zify; linarith) h2
  have hpow_eq (heq : ‖z.1‖ = ‖c‖ ^ paperFib (2 * n + 2)) : b1 = b2 :=
    inv_mul_rpow_eq_mul_rpow hc0 (paperFib_pos _) (paperFib_pos _)
      ((add_comm _ _).trans hf12) (by zify; linear_combination -hcass_odd) heq
  have hx_lo := (pow_le_pow_right₀ hc.le (paperFib_le_succ _)).trans_lt h1
  have hx_hi := h2.trans (pow_le_pow_right₀ hc.le (paperFib_le_succ (2 * n + 2)))
  refine largeParam_band_split b1 b2 b3
    (fun hy ↦ mem_largeParamH_or_M_of_lt_b1 hc n hzQ hx_lo (hy.le.trans hb1_le_c) hy)
    (fun hy ↦ (mem_largeParamC_iff c z).mpr ⟨2 * n + 1,
      Or.inl ((mem_largeParamCSeq_two_mul_add_one_iff c n z).mpr ⟨hzQ, hx_lo, h2, hy⟩)⟩)
    (fun hy hy2 ↦ (mem_largeParamJUnion_iff c z).mpr ⟨2 * n + 1, by
      rw [largeParamJ_odd_eq_union_largeParamBSlice hc hn1, Set.mem_union]; right
      rw [show 2 * n + 1 = 2 * m + 3 by omega, mem_largeParamBSlice_two_mul_add_three_iff]
      exact ⟨hzQ, h1, lt_of_le_of_ne h2 fun heq ↦ by rw [hpow_eq heq] at hy; linarith, hy, hy2⟩⟩)
    (fun hy2 ↦ (mem_largeParamC_iff c z).mpr (by
      rcases eq_or_lt_of_le h2 with heq | hlt
      · exact ⟨2 * n + 1, Or.inl ((mem_largeParamCSeq_two_mul_add_one_iff c n z).mpr
          ⟨hzQ, hx_lo, h2, hy2.trans (hpow_eq heq).symm⟩)⟩
      · exact ⟨2 * n, Or.inr (by
          rw [show 2 * n + 2 = 2 * m + 4 by omega, mem_largeParamDSeq_two_mul_add_four_iff]
          exact ⟨hzQ, h1, hlt, hy2⟩)⟩))
    (fun hy2 hy3 ↦ (mem_largeParamJUnion_iff c z).mpr ⟨2 * n + 2, by
      rw [largeParamJ_even_eq_union_largeParamASlice hc hn1]; left
      rw [show 2 * n + 1 = 2 * m + 3 by omega, mem_largeParamASlice_two_mul_add_three_iff]
      exact ⟨hzQ, h1, h2, hy2, hy3⟩⟩)
    (fun hy3 ↦ (mem_largeParamC_iff c z).mpr ⟨2 * n + 2,
      Or.inl ((mem_largeParamCSeq_two_mul_add_two_iff c n z).mpr ⟨hzQ, h1, hx_hi, hy3⟩)⟩)
    (fun hy3 ↦ (mem_largeParamMUnion_iff c z).mpr ⟨2 * n + 2, by omega,
      (mem_largeParamM_two_mul_add_two_iff c n z).mpr ⟨hzQ, h1, hx_hi, hy3⟩⟩)

private lemma largeParam_partition_even_band {c : ℚ_[p]} (hc : 1 < ‖c‖) (m : ℕ)
    {z : ℚ_[p] × ℚ_[p]} (hzQ : z ∈ backwardDomain c)
    (h1 : ‖c‖ ^ paperFib (2 * (m + 1)) < ‖z.1‖)
    (h2 : ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * (m + 1) + 1)) :
    z ∈ largeParamC c ∪ largeParamJUnion c ∪ largeParamH c ∪ largeParamMUnion c := by
  set n := m + 1; have hn1 : 1 ≤ n := Nat.le_add_left 1 m
  have hc0 := zero_lt_one.trans hc; have hx0 := norm_nonneg z.1
  set b1 := (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹)
  set b2 := (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n - 2)) ^ ((paperFib (2 * n - 1) : ℝ)⁻¹)
  set b3 := (‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1)) ^ ((paperFib (2 * n) : ℝ)⁻¹)
  have hcass_even := paperFib_cassini_even m
  have hf_sub1 : paperFib (2 * n - 1) + paperFib (2 * n) = paperFib (2 * n + 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, paperFib_add_two,
      show 2 * n - 1 + 1 = 2 * n by omega, add_comm]
  have hfib_23 : paperFib (2 * n - 1) * paperFib (2 * n - 1) + 1 =
      paperFib (2 * n - 2) * paperFib (2 * n) := by
    rw [show 2 * n - 1 = 2 * m + 1 by omega, show 2 * n - 2 = 2 * m by omega,
      show 2 * n = 2 * m + 2 by omega]; zify; linarith
  have hb1_le_c : b1 ≤ ‖c‖ ^ paperFib (2 * n + 1) := inv_mul_rpow_le_cpow_of_le hc.le hx0
    (paperFib_pos _) (by have := paperFib_le_succ (2 * n); nlinarith [paperFib_pos (2 * n + 1)]) h2
  have hpow_eq (heq : ‖z.1‖ = ‖c‖ ^ paperFib (2 * n + 1)) : b2 = b3 :=
    inv_mul_rpow_eq_mul_rpow hc0 (paperFib_pos _) (paperFib_pos _) hf_sub1 hfib_23 heq
  have hx_lo_prev : ‖c‖ ^ paperFib (2 * n - 1) < ‖z.1‖ :=
    (pow_le_pow_right₀ hc.le (paperFib_le_succ _)).trans_lt
      (by simpa [show 2 * n - 1 + 1 = 2 * n by omega] using h1)
  have hx_hi_next := h2.trans (pow_le_pow_right₀ hc.le (paperFib_le_succ (2 * n + 1)))
  refine largeParam_band_split b1 b2 b3
    (fun hy ↦ mem_largeParamH_or_M_of_lt_b1 hc n hzQ h1 (hy.le.trans hb1_le_c) hy)
    (fun hy ↦ (mem_largeParamC_iff c z).mpr ⟨2 * n + 1,
      Or.inl ((mem_largeParamCSeq_two_mul_add_one_iff c n z).mpr ⟨hzQ, h1, hx_hi_next, hy⟩)⟩)
    (fun hy hy2 ↦ (mem_largeParamJUnion_iff c z).mpr ⟨2 * n + 1, by
      rw [largeParamJ_odd_eq_union_largeParamBSlice hc hn1]; left
      exact (mem_largeParamBSlice_two_mul_iff c m z).mpr ⟨hzQ, h1, h2, hy, hy2⟩⟩)
    (fun hy2 ↦ (mem_largeParamC_iff c z).mpr (by
      rcases eq_or_lt_of_le h2 with heq | hlt
      · exact ⟨2 * n, Or.inl (by
          rw [show 2 * n = 2 * m + 2 by omega, mem_largeParamCSeq_two_mul_add_two_iff]
          exact ⟨hzQ, by simpa [show 2 * m + 1 = 2 * n - 1 by omega] using hx_lo_prev,
            by simpa [show 2 * m + 3 = 2 * n + 1 by omega] using h2, hy2.trans (hpow_eq heq)⟩)⟩
      · exact ⟨2 * n - 1, Or.inr (by
          rw [show 2 * n - 1 + 2 = 2 * m + 3 by omega, mem_largeParamDSeq_two_mul_add_three_iff]
          exact ⟨hzQ, h1, hlt, hy2⟩)⟩))
    (fun hy2 hy3 ↦ (mem_largeParamJUnion_iff c z).mpr ⟨2 * n, by
      have hlt : ‖z.1‖ < ‖c‖ ^ paperFib (2 * n + 1) :=
        lt_of_le_of_ne h2 fun heq ↦ by rw [hpow_eq heq] at hy2; linarith
      cases m with
      | zero =>
        rw [show 2 * (0 + 1) = 2 by rfl, largeParamJ_two_eq_union_largeParamASlice hc]; right
        rw [mem_largeParamASlice_two_iff, show b2 = ‖c‖⁻¹ * ‖z.1‖ by simp [b2, n]] at *
        rw [show b3 = (‖c‖ * ‖z.1‖) ^ ((2 : ℝ)⁻¹) by simp [b3, n]] at hy3
        simpa [n, paperFib_zero, paperFib_one, paperFib_two, show paperFib 3 = 3 by decide]
          using ⟨hzQ, h1, hlt, hy2, hy3⟩
      | succ k =>
        rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega,
          largeParamJ_even_eq_union_largeParamASlice hc (by omega : 1 ≤ k + 1)]; right
        rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega, mem_largeParamASlice_two_mul_add_four_iff]
        simpa [n] using ⟨hzQ, h1, hlt, hy2, hy3⟩⟩)
    (fun hy3 ↦ (mem_largeParamC_iff c z).mpr ⟨2 * n, Or.inl (by
      rw [show 2 * n = 2 * m + 2 by omega, mem_largeParamCSeq_two_mul_add_two_iff]
      exact ⟨hzQ, by simpa [show 2 * m + 1 = 2 * n - 1 by omega] using hx_lo_prev,
        by simpa [show 2 * m + 3 = 2 * n + 1 by omega] using h2, hy3⟩)⟩)
    (fun hy3 ↦ (mem_largeParamMUnion_iff c z).mpr ⟨2 * n, by omega, by
      rw [show 2 * n = 2 * m + 2 by omega, mem_largeParamM_two_mul_add_two_iff]
      exact ⟨hzQ, by simpa [show 2 * m + 1 = 2 * n - 1 by omega] using hx_lo_prev,
        by simpa [show 2 * m + 3 = 2 * n + 1 by omega] using h2, hy3⟩⟩)

private lemma largeParamCSeq_mem_backwardDomain {c : ℚ_[p]} (i : ℕ) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ largeParamCSeq c i) : z ∈ backwardDomain c := by
  rcases i with _ | k
  · exact ((mem_largeParamC0_iff c z).mp (by simpa [largeParamCSeq_zero] using hz)).1
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> [
      exact ((mem_largeParamCSeq_two_mul_add_one_iff c m z).mp
        (by rwa [show m + m + 1 = 2 * m + 1 by omega] at hz)).1;
      exact ((mem_largeParamCSeq_two_mul_add_two_iff c m z).mp
        (by rwa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hz)).1]

private lemma largeParamDSeq_mem_backwardDomain {c : ℚ_[p]} (i : ℕ) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ largeParamDSeq c i) : z ∈ backwardDomain c := by
  rcases i with _ | _ | _ | m
  · simp at hz
  · simp at hz
  · exact ((mem_largeParamDSeq_two_iff c z).mp hz).1
  · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> [
      exact ((mem_largeParamDSeq_two_mul_add_three_iff c r z).mp
        (by rwa [show r + r + 1 + 2 = 2 * r + 3 by omega] at hz)).1;
      exact ((mem_largeParamDSeq_two_mul_add_four_iff c r z).mp
        (by rwa [show 2 * r + 1 + 1 + 2 = 2 * r + 4 by omega] at hz)).1]

/-- Full partition of `backwardDomain c` when `1 < ‖c‖`. -/
theorem largeParam_partition {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    backwardDomain c =
      largeParamC c ∪ largeParamJUnion c ∪ largeParamF c ∪ largeParamG c ∪
        largeParamH c ∪ largeParamMUnion c := by
  ext z; constructor
  · intro hzQ
    have inC0 : z ∈ largeParamC0 c → z ∈ largeParamC c := fun h ↦
      (mem_largeParamC_iff c z).mpr ⟨0, Or.inl (by simpa [largeParamCSeq_zero] using h)⟩
    rcases lt_trichotomy ‖z.1‖ ‖c‖ with hxc | hxc | hxc
    · rcases lt_trichotomy ‖z.2‖ 1 with hy1 | hy1 | hy1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hzQ, hxc, hy1⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (inC0 ((mem_largeParamC0_iff c z).mpr ⟨hzQ, Or.inl ⟨hxc, Or.inl hy1⟩⟩))))))
      · rcases lt_trichotomy ‖z.2‖ ‖c‖ with hyc | hyc | hyc
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ((mem_largeParamJUnion_iff c z).mpr
            ⟨0, by rw [largeParamJ_zero, mem_largeParamJ0_iff]; exact ⟨hzQ, hxc, hy1, hyc⟩⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (inC0 ((mem_largeParamC0_iff c z).mpr ⟨hzQ, Or.inl ⟨hxc, Or.inr hyc⟩⟩))))))
        · exact Or.inl (Or.inl (Or.inr ⟨hzQ, hxc.le, hyc⟩))
    · rcases le_or_gt ‖z.2‖ ‖c‖ with hyc | hyc
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (inC0 ((mem_largeParamC0_iff c z).mpr ⟨hzQ, Or.inr ⟨hxc, hyc⟩⟩))))))
      · exact Or.inl (Or.inl (Or.inr ⟨hzQ, hxc.le, hyc⟩))
    · obtain ⟨k, _, hk_lo, hk_hi⟩ := exists_paperFib_bracket hc hxc
      have hsub : z ∈ largeParamC c ∪ largeParamJUnion c ∪ largeParamH c ∪ largeParamMUnion c := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
          rw [show r + 1 + (r + 1) = 2 * (r + 1) by omega] at hk_lo hk_hi
          exact largeParam_partition_even_band hc r hzQ hk_lo hk_hi
        · cases m with
          | zero =>
            simp only [mul_zero, zero_add, paperFib_one, pow_one] at hk_lo hk_hi
            exact largeParam_partition_band_zero hc hzQ hk_lo hk_hi
          | succ r => exact largeParam_partition_odd_band hc r hzQ hk_lo hk_hi
      rcases hsub with ((hC | hJ) | hH) | hM
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hC))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hJ))))
      · exact Or.inl (Or.inr hH)
      · exact Or.inr hM
  · rintro (((((hC | hJ) | hF) | hG) | hH) | hM)
    · obtain ⟨i, h | h⟩ := (mem_largeParamC_iff c z).mp hC <;> [
        exact largeParamCSeq_mem_backwardDomain i h;
        exact largeParamDSeq_mem_backwardDomain (i + 2) h]
    · exact (largeParamJUnion_subset_backwardJuliaSet hc hJ).1
    · exact hF.1
    · exact hG.1
    · exact hH.1
    · exact (largeParamMUnion_subset_sdiff_backwardJuliaSet hc hM).1

/-- Slice-union characterization: `largeParamJUnion c ⊆ backwardJuliaSet c` and
`backwardJuliaSet c ⊆ largeParamC c ∪ largeParamJUnion c` when `1 < ‖c‖`. -/
theorem backwardJuliaSet_of_one_lt_norm_union {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJUnion c ⊆ backwardJuliaSet c ∧
      backwardJuliaSet c ⊆ largeParamC c ∪ largeParamJUnion c := by
  refine ⟨largeParamJUnion_subset_backwardJuliaSet hc, fun z hz ↦ ?_⟩
  have hzQ := backwardJuliaSet_subset_backwardDomain c hz; rw [largeParam_partition hc] at hzQ
  rcases hzQ with (((((hC | hJ) | hF) | hG) | hH) | hM)
  · exact Or.inl hC
  · exact Or.inr hJ
  · exact absurd hz (largeParamFGH_subset_sdiff_backwardJuliaSet hc (Or.inl (Or.inl hF))).2
  · exact absurd hz (largeParamFGH_subset_sdiff_backwardJuliaSet hc (Or.inl (Or.inr hG))).2
  · exact absurd hz (largeParamFGH_subset_sdiff_backwardJuliaSet hc (Or.inr hH)).2
  · exact absurd hz (largeParamMUnion_subset_sdiff_backwardJuliaSet hc hM).2

/-- When `1 < ‖c‖`, `backwardJuliaSet c` contains the backward-valid forward-iterate union
`(⋃ n, (henonLikeMap c)^[n] '' largeParamJ0 c ∩ backwardDomain c)` and is contained in its union
with `largeParamC c`. -/
theorem backwardJuliaSet_of_one_lt_norm {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    (⋃ n : ℕ, ((henonLikeMap c)^[n] '' largeParamJ0 c) ∩ backwardDomain c) ⊆
        backwardJuliaSet c ∧
      backwardJuliaSet c ⊆
        largeParamC c ∪ ⋃ n : ℕ, ((henonLikeMap c)^[n] '' largeParamJ0 c) ∩ backwardDomain c :=
  ⟨iUnion_iterate_inter_subset_backwardJuliaSet hc, fun _ hz ↦
    ((backwardJuliaSet_of_one_lt_norm_union hc).2 hz).imp_right
      (fun hJ ↦ largeParamJUnion_subset_iUnion_iterate_inter hc hJ)⟩

/-- When `‖c‖ = p`, `largeParamJ0 c = ∅` and `backwardJuliaSet c ⊆ largeParamC c`. -/
theorem backwardJuliaSet_of_norm_eq_prime {c : ℚ_[p]} (hc : ‖c‖ = (p : ℝ)) :
    largeParamJ0 c = ∅ ∧ backwardJuliaSet c ⊆ largeParamC c := by
  have hc1 : 1 < ‖c‖ := by rw [hc]; exact_mod_cast hp.out.one_lt
  have hJ0 : largeParamJ0 c = ∅ := by
    ext z; simp only [mem_largeParamJ0_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ h1y hyc; rw [hc] at hyc; exact not_exists_norm_mem_Ioo_one_prime ⟨z.2, h1y, hyc⟩
  refine ⟨hJ0, fun z hz ↦ ?_⟩
  rcases (backwardJuliaSet_of_one_lt_norm hc1).2 hz with hC | hU
  · exact hC
  · exfalso; rcases Set.mem_iUnion.mp hU with ⟨_, ⟨_, hw, _⟩, _⟩; rw [hJ0] at hw; exact hw

/-! ### Boundary Curves, Absorption into `largeParamC0 c ∪ largeParamJ0 c` & Remark 3 Witness -/

private lemma step_inv_curve {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (hc : 1 < ‖c‖)
    (hQ : z ∈ backwardDomain c) (p₀ p₁ q₁ s₁ r₁ : ℕ) (hp1 : 0 < p₁) (hq1 : 0 < q₁)
    (hs1 : 1 ≤ s₁) (hp01 : p₀ + p₁ = q₁) (hpow1 : r₁ * q₁ + 1 = p₁ * s₁)
    (h1 : ‖c‖ ^ s₁ < ‖z.1‖) (heq : ‖z.2‖ = (‖c‖⁻¹ * ‖z.1‖ ^ p₁) ^ ((q₁ : ℝ)⁻¹)) :
    backwardStep c z ∈ backwardDomain c ∧ ‖c‖ ^ r₁ < ‖(backwardStep c z).1‖ ∧
    ‖(backwardStep c z).2‖ = (‖c‖ * ‖(backwardStep c z).1‖ ^ p₀) ^ ((p₁ : ℝ)⁻¹) ∧
    (∀ {s₂ r₂}, p₁ * s₂ = r₂ * q₁ + 1 → ‖z.1‖ ≤ ‖c‖ ^ s₂ → ‖(backwardStep c z).1‖ ≤ ‖c‖ ^ r₂) ∧
    (∀ {s₂ r₂}, p₁ * s₂ = r₂ * q₁ + 1 → ‖z.1‖ < ‖c‖ ^ s₂ → ‖(backwardStep c z).1‖ < ‖c‖ ^ r₂) := by
  have hc0 := zero_lt_one.trans hc; have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
  have hcx := (le_self_pow₀ hc.le (Nat.ne_of_gt hs1)).trans_lt h1
  have heq' := (eq_inv_mul_rpow_inv_iff hc0 (norm_nonneg _) hy0.le hq1).mp heq
  refine ⟨backwardStep_mem_backwardDomain hQ, lt_of_pow_lt_pow_left₀ q₁ (by positivity)
    (lt_of_mul_lt_mul_left (by
      rw [backwardStep_fst, ← pow_mul, ← pow_succ', hpow1, mul_comm p₁ s₁, pow_mul, heq']
      exact pow_lt_pow_left₀ h1 (by positivity) hp1.ne') hc0.le),
    by rw [eq_mul_rpow_inv_iff hc0.le (norm_nonneg _) (norm_nonneg _) hp1, backwardStep_fst,
         norm_backwardStep_snd_of_norm_lt hcx, div_pow, div_eq_iff (pow_pos hy0 p₁).ne', mul_assoc,
         ← pow_add, hp01]; exact heq'.symm,
    fun hp hle ↦ le_of_pow_le_pow_left₀ hq1.ne' (by positivity) (le_of_mul_le_mul_left (by
      rw [backwardStep_fst, heq', ← pow_mul, ← pow_succ', ← hp, mul_comm p₁ _, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hle p₁) hc0),
    fun hp hlt ↦ lt_of_pow_lt_pow_left₀ q₁ (by positivity) (lt_of_mul_lt_mul_left (by
      rw [backwardStep_fst, heq', ← pow_mul, ← pow_succ', ← hp, mul_comm p₁ _, pow_mul]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) hp1.ne') hc0.le)⟩

private lemma step_mul_curve {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (hc : 1 < ‖c‖)
    (hQ : z ∈ backwardDomain c) (p₀ p₁ q₁ s₁ r₁ : ℕ) (hp1 : 0 < p₁) (hq1 : 0 < q₁)
    (hs1 : 1 ≤ s₁) (hp01 : p₀ + p₁ = q₁) (hpow1 : p₁ * s₁ + 1 = r₁ * q₁)
    (h1 : ‖c‖ ^ s₁ < ‖z.1‖) (heq : ‖z.2‖ = (‖c‖ * ‖z.1‖ ^ p₁) ^ ((q₁ : ℝ)⁻¹)) :
    backwardStep c z ∈ backwardDomain c ∧ ‖c‖ ^ r₁ < ‖(backwardStep c z).1‖ ∧
    ‖(backwardStep c z).2‖ = (‖c‖⁻¹ * ‖(backwardStep c z).1‖ ^ p₀) ^ ((p₁ : ℝ)⁻¹) ∧
    (∀ {s₂ r₂}, p₁ * s₂ + 1 = r₂ * q₁ → ‖z.1‖ ≤ ‖c‖ ^ s₂ → ‖(backwardStep c z).1‖ ≤ ‖c‖ ^ r₂) ∧
    (∀ {s₂ r₂}, p₁ * s₂ + 1 = r₂ * q₁ → ‖z.1‖ < ‖c‖ ^ s₂ → ‖(backwardStep c z).1‖ < ‖c‖ ^ r₂) := by
  have hc0 := zero_lt_one.trans hc; have hy0 := norm_pos_of_mem_backwardDomain_snd hQ
  have hcx := (le_self_pow₀ hc.le (Nat.ne_of_gt hs1)).trans_lt h1
  have heq' := (eq_mul_rpow_inv_iff hc0.le (norm_nonneg _) hy0.le hq1).mp heq
  refine ⟨backwardStep_mem_backwardDomain hQ, lt_of_pow_lt_pow_left₀ q₁ (by positivity) (by
    rw [backwardStep_fst, heq', ← pow_mul, ← hpow1, add_comm, pow_add, pow_one, mul_comm p₁ s₁,
      pow_mul]; exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h1 (by positivity) hp1.ne') hc0),
    by rw [eq_inv_mul_rpow_inv_iff hc0 (norm_nonneg _) (norm_nonneg _) hp1, backwardStep_fst,
         norm_backwardStep_snd_of_norm_lt hcx, div_pow, mul_div_assoc',
         div_eq_iff (pow_pos hy0 p₁).ne', ← pow_add, hp01]; exact heq'.symm,
    fun hp hle ↦ le_of_pow_le_pow_left₀ hq1.ne' (by positivity) (by
      rw [backwardStep_fst, heq', ← pow_mul, ← hp, add_comm, pow_add, pow_one, mul_comm p₁ _,
        pow_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle p₁) hc0.le),
    fun hp hlt ↦ lt_of_pow_lt_pow_left₀ q₁ (by positivity) (by
      rw [backwardStep_fst, heq', ← pow_mul, ← hp, add_comm, pow_add, pow_one, mul_comm p₁ _,
        pow_mul]; exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg _) hp1.ne') hc0)⟩

private lemma pf_co (m : ℕ) : paperFib (2 * m + 1) * paperFib (2 * m + 3) + 1 =
    paperFib (2 * m + 2) * paperFib (2 * m + 2) := by
  have h := paperFib_cassini_odd (by omega : 1 ≤ m + 1); rw [show 2 * (m + 1) = 2 * m + 2 by omega,
    show 2 * m + 2 - 1 = 2 * m + 1 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega] at h
  zify; linear_combination -h

private lemma pf_ce (m : ℕ) : paperFib (2 * m + 3) * paperFib (2 * m + 3) + 1 =
    paperFib (2 * m + 2) * paperFib (2 * m + 4) := by
  have h := paperFib_cassini_even (m + 1); rw [show 2 * (m + 1) = 2 * m + 2 by omega,
    show 2 * m + 2 + 1 = 2 * m + 3 by omega, show 2 * m + 2 + 2 = 2 * m + 4 by omega] at h
  zify; linear_combination -h

private lemma pf_xo (m : ℕ) : paperFib (2 * m + 1) * paperFib (2 * m + 4) + 1 =
    paperFib (2 * m + 3) * paperFib (2 * m + 2) := by
  have h := paperFib_cross_odd (by omega : 1 ≤ m + 1); rw [show 2 * (m + 1) = 2 * m + 2 by omega,
    show 2 * m + 2 - 1 = 2 * m + 1 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
    show 2 * m + 2 + 2 = 2 * m + 4 by omega] at h; zify; linear_combination -h

private lemma pf_xe (m : ℕ) : paperFib (2 * m + 2) * paperFib (2 * m + 5) =
    paperFib (2 * m + 4) * paperFib (2 * m + 3) + 1 := by
  have h := paperFib_cross_even (by omega : 1 ≤ m + 2); rw [show 2 * (m + 2) = 2 * m + 4 by omega,
    show 2 * m + 4 - 1 = 2 * m + 3 by omega, show 2 * m + 4 - 2 = 2 * m + 2 by omega,
    show 2 * m + 4 + 1 = 2 * m + 5 by omega] at h; zify; linear_combination h

/-- Each step of `backwardStep c` maps `largeParamCSeq c (i + 1)` into `largeParamCSeq c i`. -/
theorem backwardStep_largeParamCSeq_subset {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    ∀ i : ℕ, Set.MapsTo (backwardStep c) (largeParamCSeq c (i + 1)) (largeParamCSeq c i) := by
  have hc0 := zero_lt_one.trans hc; intro i z hz; rcases i with _ | _ | k
  · rw [show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, mem_largeParamCSeq_two_mul_add_one_iff] at hz
    simp only [mul_zero, zero_add, paperFib_zero, paperFib_one, paperFib_two, pow_one,
      Nat.cast_one, inv_one, Real.rpow_one] at hz
    rcases hz with ⟨hQ, hcx, hxc2, hy⟩
    have hy' : ‖(backwardStep c z).2‖ = ‖c‖ := by
      rw [norm_backwardStep_snd_of_norm_lt hcx, hy]; field_simp [(hc0.trans hcx).ne', hc0.ne']
    rw [largeParamCSeq_zero, mem_largeParamC0_iff]; refine ⟨backwardStep_mem_backwardDomain hQ, ?_⟩
    rcases eq_or_lt_of_le hxc2 with heq | hlt
    · exact Or.inr ⟨by rw [backwardStep_fst, hy, heq, sq, inv_mul_cancel_left₀ hc0.ne'], hy'.le⟩
    · exact Or.inl ⟨by rw [backwardStep_fst, hy, inv_mul_lt_iff₀ hc0, ← sq]; exact hlt, Or.inr hy'⟩
  · rw [show (1 : ℕ) + 1 = 2 * 0 + 2 by rfl, mem_largeParamCSeq_two_mul_add_two_iff] at hz
    change backwardStep c z ∈ largeParamCSeq c (2 * 0 + 1)
    rw [mem_largeParamCSeq_two_mul_add_one_iff]
    simp only [mul_zero, zero_add, paperFib_zero, paperFib_one, paperFib_two,
      show paperFib 3 = 3 by decide, pow_one, Nat.cast_one, inv_one, Real.rpow_one] at hz ⊢
    rcases hz with ⟨hQ, hcx, hxc3, hy⟩
    obtain ⟨hQ', hlo, hcur, hle, _⟩ := step_mul_curve hc hQ 1 1 2 1 1 one_pos two_pos le_rfl rfl rfl
      (by simpa using hcx) (by simpa using hy)
    exact ⟨hQ', by simpa using hlo, hle rfl hxc3, by simpa [pow_one] using hcur⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega,
        mem_largeParamCSeq_two_mul_add_one_iff] at hz
      rw [show m + m + 1 + 1 = 2 * m + 2 by omega, mem_largeParamCSeq_two_mul_add_two_iff]
      simp only [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        show 2 * m + 2 + 2 = 2 * m + 4 by omega] at hz
      rcases hz with ⟨hQ, h1, h2, hy⟩
      obtain ⟨hQ', hlo, hcur, hle, _⟩ := step_inv_curve hc hQ (paperFib (2 * m + 1))
        (paperFib (2 * m + 2)) (paperFib (2 * m + 3)) (paperFib (2 * m + 2)) (paperFib (2 * m + 1))
        (paperFib_pos _) (paperFib_pos _) (paperFib_pos _)
        (by rw [paperFib_add_two (2 * m + 1), add_comm]) (pf_co m) h1 hy
      exact ⟨hQ', hlo, hle (pf_ce m).symm h2, hcur⟩
    · rw [show 2 * m + 1 + 1 + 1 + 1 = 2 * (m + 1) + 2 by omega,
        mem_largeParamCSeq_two_mul_add_two_iff] at hz
      rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega, mem_largeParamCSeq_two_mul_add_one_iff]
      simp only [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        show 2 * m + 2 + 2 = 2 * m + 4 by omega, show 2 * m + 2 + 3 = 2 * m + 5 by omega] at hz ⊢
      rcases hz with ⟨hQ, h1, h2, hy⟩
      obtain ⟨hQ', hlo, hcur, hle, _⟩ := step_mul_curve hc hQ (paperFib (2 * m + 2))
        (paperFib (2 * m + 3)) (paperFib (2 * m + 4)) (paperFib (2 * m + 3)) (paperFib (2 * m + 2))
        (paperFib_pos _) (paperFib_pos _) (paperFib_pos _)
        (by rw [paperFib_add_two (2 * m + 2), add_comm]) (pf_ce m) h1 hy
      exact ⟨hQ', hlo, hle (pf_co (m + 1)) h2, hcur⟩

/-- `backwardStep c` maps `largeParamDSeq c 2` into `largeParamC0 c`. -/
theorem backwardStep_largeParamDSeq_two {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c) (largeParamDSeq c 2) (largeParamC0 c) := by
  intro z hz; rcases (mem_largeParamDSeq_two_iff c z).mp hz with ⟨hQ, hcx, hxc2, hy⟩
  refine (mem_largeParamC0_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    Or.inr ⟨by simpa using hy, ?_⟩⟩
  rw [norm_backwardStep_snd_of_norm_lt hcx, hy, div_le_iff₀ (zero_lt_one.trans hc)]
  simpa [sq] using hxc2.le

/-- For `i ≥ 2`, `backwardStep c` maps `largeParamDSeq c (i + 1)` into `largeParamDSeq c i`. -/
theorem backwardStep_largeParamDSeq_subset {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    ∀ i ≥ 2, Set.MapsTo (backwardStep c) (largeParamDSeq c (i + 1)) (largeParamDSeq c i) := by
  have hc0 := zero_lt_one.trans hc; intro i hi; rcases i with _ | _ | _ | k
  · omega
  · omega
  · intro z hz
    rw [show (2 : ℕ) + 1 = 2 * 0 + 3 by rfl, mem_largeParamDSeq_two_mul_add_three_iff] at hz
    simp only [zero_add, mul_one, show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl, paperFib_zero,
      paperFib_one, paperFib_two, show paperFib 3 = 3 by decide, pow_one, Nat.cast_one, inv_one,
      Real.rpow_one] at hz
    rcases hz with ⟨hQ, hc2x, hxc3, hy⟩
    have hcx := (le_self_pow₀ hc.le (by decide)).trans_lt hc2x
    refine (mem_largeParamDSeq_two_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
      by rw [backwardStep_fst, hy, lt_inv_mul_iff₀ hc0, ← sq]; exact hc2x,
      by rw [backwardStep_fst, hy, inv_mul_lt_iff₀ hc0, show ‖c‖ * ‖c‖ ^ 2 = ‖c‖ ^ 3 by ring]
         exact hxc3,
      by rw [norm_backwardStep_snd_of_norm_lt hcx, hy]; field_simp [(hc0.trans hcx).ne', hc0.ne']⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> intro z hz
    · rw [show m + m + 3 + 1 = 2 * m + 4 by omega, mem_largeParamDSeq_two_mul_add_four_iff] at hz
      rw [show m + m + 3 = 2 * m + 3 by omega, mem_largeParamDSeq_two_mul_add_three_iff]
      simp only [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
        show 2 * m + 2 - 2 = 2 * m by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        show 2 * m + 2 + 2 = 2 * m + 4 by omega] at hz ⊢
      rcases hz with ⟨hQ, h1, h2, hy⟩
      obtain ⟨hQ', hlo, hcur, _, hlt⟩ := step_mul_curve hc hQ (paperFib (2 * m))
        (paperFib (2 * m + 1)) (paperFib (2 * m + 2)) (paperFib (2 * m + 3)) (paperFib (2 * m + 2))
        (paperFib_pos _) (paperFib_pos _) (paperFib_pos _)
        (by rw [paperFib_add_two (2 * m), add_comm]) (pf_co m) h1 hy
      exact ⟨hQ', hlo, hlt (pf_xo m) h2, hcur⟩
    · rw [show 2 * m + 1 + 3 + 1 = 2 * (m + 1) + 3 by omega,
        mem_largeParamDSeq_two_mul_add_three_iff] at hz
      rw [show 2 * m + 1 + 3 = 2 * m + 4 by omega, mem_largeParamDSeq_two_mul_add_four_iff]
      simp only [show 2 * (m + 1 + 1) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
        show 2 * m + 4 - 1 = 2 * m + 3 by omega, show 2 * m + 4 - 2 = 2 * m + 2 by omega,
        show 2 * m + 4 + 1 = 2 * m + 5 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
        show 2 * m + 2 + 1 = 2 * m + 3 by omega, show 2 * m + 2 + 2 = 2 * m + 4 by omega] at hz ⊢
      rcases hz with ⟨hQ, h1, h2, hy⟩
      obtain ⟨hQ', hlo, hcur, _, hlt⟩ := step_inv_curve hc hQ (paperFib (2 * m + 1))
        (paperFib (2 * m + 2)) (paperFib (2 * m + 3)) (paperFib (2 * m + 4)) (paperFib (2 * m + 3))
        (paperFib_pos _) (paperFib_pos _) (paperFib_pos _)
        (by rw [paperFib_add_two (2 * m + 1), add_comm]) (pf_ce m) h1 hy
      exact ⟨hQ', hlo, hlt (pf_xe m) h2, hcur⟩

/-- Every point of `largeParamC c` enters `largeParamC0 c` in finitely many `backwardStep c`
steps when `1 < ‖c‖`. -/
theorem backwardStep_iterate_mem_largeParamC0_of_mem_largeParamC {c : ℚ_[p]} (hc : 1 < ‖c‖)
    {z : ℚ_[p] × ℚ_[p]} (hz : z ∈ largeParamC c) :
    ∃ n : ℕ, (backwardStep c)^[n] z ∈ largeParamC0 c := by
  rcases (mem_largeParamC_iff c z).mp hz with ⟨i, hC | hD⟩
  · suffices h : ∀ k w, w ∈ largeParamCSeq c k → (backwardStep c)^[k] w ∈ largeParamC0 c from
      ⟨i, h i z hC⟩
    intro k; induction k with
    | zero => intro w hw; simpa [largeParamCSeq_zero] using hw
    | succ k ih =>
      intro w hw; rw [Function.iterate_succ_apply]
      exact ih _ (backwardStep_largeParamCSeq_subset hc k hw)
  · refine ⟨i + 1, ?_⟩
    suffices h : ∀ k ≥ 2, ∀ w ∈ largeParamDSeq c k, (backwardStep c)^[k - 1] w ∈ largeParamC0 c from
      h (i + 2) (by omega) z hD
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      intro w hw; rcases eq_or_lt_of_le hk with h2 | _
      · obtain rfl : k = 1 := by omega
        simpa using backwardStep_largeParamDSeq_two hc hw
      · rw [show k + 1 - 1 = (k - 1) + 1 by omega, Function.iterate_succ_apply]
        exact ih (by omega) _ (backwardStep_largeParamDSeq_subset hc k (by omega) hw)

private lemma fst_norm_gt_of_mem_largeParamC_or_J_succ {c : ℚ_[p]} (hc : 1 < ‖c‖)
    {z : ℚ_[p] × ℚ_[p]} (hnot0 : z ∉ largeParamC0 c ∪ largeParamJ0 c)
    (hCJ : z ∈ largeParamC c ∪ largeParamJUnion c) : ‖c‖ < ‖z.1‖ := by
  have cp : ∀ k : ℕ, ‖c‖ ^ paperFib k < ‖z.1‖ → ‖c‖ < ‖z.1‖ := fun k h ↦
    (le_self_pow₀ hc.le (paperFib_pos k).ne').trans_lt h
  rcases hCJ with hC | hJ
  · rcases (mem_largeParamC_iff c z).mp hC with ⟨_ | k, hCi | hDi⟩
    · exact absurd (by simpa [largeParamCSeq_zero] using hCi) (fun h ↦ hnot0 (Or.inl h))
    · exact ((mem_largeParamDSeq_two_iff c z).mp hDi).2.1
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact cp _ ((mem_largeParamCSeq_two_mul_add_one_iff c m z).mp
          (by rwa [show m + m + 1 = 2 * m + 1 by omega] at hCi)).2.1
      · exact cp _ ((mem_largeParamCSeq_two_mul_add_two_iff c m z).mp
          (by rwa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hCi)).2.1
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact cp _ ((mem_largeParamDSeq_two_mul_add_three_iff c m z).mp
          (by rwa [show m + m + 1 + 2 = 2 * m + 3 by omega] at hDi)).2.1
      · exact cp _ ((mem_largeParamDSeq_two_mul_add_four_iff c m z).mp
          (by rwa [show 2 * m + 1 + 1 + 2 = 2 * m + 4 by omega] at hDi)).2.1
  · rcases (mem_largeParamJUnion_iff c z).mp hJ with ⟨_ | _ | _ | k, hJi⟩
    · exact absurd (by simpa [largeParamJ_zero] using hJi) (fun h ↦ hnot0 (Or.inr h))
    · exact ((mem_largeParamJ_one_iff c z).mp hJi).2.1
    · rw [largeParamJ_two_eq_union_largeParamASlice hc] at hJi
      exact hJi.elim (fun h ↦ ((mem_largeParamASlice_one_iff c z).mp h).2.1)
        (fun h ↦ cp 2 ((mem_largeParamASlice_two_iff c z).mp h).2.1)
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m + 3 = 2 * (m + 1) + 1 by omega,
          largeParamJ_odd_eq_union_largeParamBSlice hc (by omega)] at hJi
        exact hJi.elim (fun h ↦ cp _ ((mem_largeParamBSlice_two_mul_iff c m z).mp h).2.1)
          (fun h ↦ cp _ ((mem_largeParamBSlice_two_mul_add_three_iff c m z).mp
            (by rwa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h)).2.1)
      · rw [show 2 * m + 1 + 3 = 2 * (m + 1) + 2 by omega,
          largeParamJ_even_eq_union_largeParamASlice hc (by omega)] at hJi
        exact hJi.elim (fun h ↦ cp _ ((mem_largeParamASlice_two_mul_add_three_iff c m z).mp
            (by rwa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h)).2.1)
          (fun h ↦ cp _ ((mem_largeParamASlice_two_mul_add_four_iff c m z).mp
            (by rwa [show 2 * (m + 1) + 2 = 2 * m + 4 by omega] at h)).2.1)

/-- The absorbing core `(largeParamC0 c ∪ largeParamJ0 c) ∩ backwardJuliaSet c` is forward-invariant
under `backwardStep c` whenever `1 < ‖c‖`. -/
theorem largeParamC0_union_largeParamJ0_inter_backwardJuliaSet_invariant {c : ℚ_[p]}
    (hc : 1 < ‖c‖) :
    Set.MapsTo (backwardStep c)
      ((largeParamC0 c ∪ largeParamJ0 c) ∩ backwardJuliaSet c)
      ((largeParamC0 c ∪ largeParamJ0 c) ∩ backwardJuliaSet c) := by
  rintro z ⟨hzCJ, hzK⟩
  have hwK := (backwardStep_mem_backwardJuliaSet_iff
    (backwardJuliaSet_subset_backwardDomain c hzK)).mpr hzK
  have hle_c : ‖(backwardStep c z).1‖ ≤ ‖c‖ := by
    rw [backwardStep_fst]; rcases hzCJ with hC0 | hJ0
    · rcases (mem_largeParamC0_iff c z).mp hC0 with ⟨_, ⟨_, hy1 | hyc⟩ | ⟨_, hyc⟩⟩ <;>
        exact (by first | exact hy1.le.trans hc.le | exact hyc.le | exact hyc)
    · exact ((mem_largeParamJ0_iff c z).mp hJ0).2.2.2.le
  exact ⟨by_contra fun hnot ↦ not_le_of_gt (fst_norm_gt_of_mem_largeParamC_or_J_succ hc hnot
    ((backwardJuliaSet_of_one_lt_norm_union hc).2 hwK)) hle_c, hwK⟩

/-- When `‖c‖ = p`, `largeParamJ0 c = ∅`, so `largeParamC0 c ∩ backwardJuliaSet c` is
`backwardStep c`-invariant. -/
theorem largeParamC0_inter_backwardJuliaSet_invariant_of_norm_eq_prime {c : ℚ_[p]}
    (hc : ‖c‖ = (p : ℝ)) :
    Set.MapsTo (backwardStep c)
      (largeParamC0 c ∩ backwardJuliaSet c) (largeParamC0 c ∩ backwardJuliaSet c) := by
  have hc1 : 1 < ‖c‖ := by rw [hc]; exact_mod_cast hp.out.one_lt
  simpa [(backwardJuliaSet_of_norm_eq_prime hc).1] using
    largeParamC0_union_largeParamJ0_inter_backwardJuliaSet_invariant hc1

/-- `largeParamC0 c ∪ largeParamJ0 c` is a bounded subset of `ℚ_[p] × ℚ_[p]`. -/
theorem isBounded_largeParamC0_union_largeParamJ0 {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    Bornology.IsBounded (largeParamC0 c ∪ largeParamJ0 c) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℚ_[p] × ℚ_[p])) (r := ‖c‖)).subset ?_
  rintro z (hC0 | hJ0) <;> rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  · rcases (mem_largeParamC0_iff c z).mp hC0 with ⟨_, ⟨hxc, hy1 | hyc⟩ | ⟨hxc, hyc⟩⟩ <;>
      exact max_le hxc.le (by first | exact hy1.le.trans hc.le | exact hyc.le | exact hyc)
  · exact max_le ((mem_largeParamJ0_iff c z).mp hJ0).2.1.le
      ((mem_largeParamJ0_iff c z).mp hJ0).2.2.2.le

/-- Every backward orbit starting in `backwardJuliaSet c` (`1 < ‖c‖`) eventually remains inside
the bounded set `largeParamC0 c ∪ largeParamJ0 c`. -/
theorem eventually_mem_largeParamC0_union_largeParamJ0_of_mem_backwardJuliaSet {c : ℚ_[p]}
    (hc : 1 < ‖c‖) {z : ℚ_[p] × ℚ_[p]} (hz : z ∈ backwardJuliaSet c) :
    ∃ k : ℕ, ∀ n ≥ k, (backwardStep c)^[n] z ∈ largeParamC0 c ∪ largeParamJ0 c := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (backwardStep c)^[k] z ∈ largeParamC0 c ∪ largeParamJ0 c := by
    rcases (backwardJuliaSet_of_one_lt_norm_union hc).2 hz with hC | hJ
    · obtain ⟨k, hk⟩ := backwardStep_iterate_mem_largeParamC0_of_mem_largeParamC hc hC
      exact ⟨k, Or.inl hk⟩
    · rcases (mem_largeParamJUnion_iff c z).mp hJ with ⟨k, hJk⟩
      exact ⟨k, Or.inr (backwardStep_iterate_largeParamJ_subset hc k hJk)⟩
  refine ⟨k, fun n hn ↦ ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply]
  exact (((largeParamC0_union_largeParamJ0_inter_backwardJuliaSet_invariant hc).iterate m)
    ⟨hk, (backwardStep_iterate_mem_backwardJuliaSet_iff
      (backwardJuliaSet_subset_backwardDomain c hz) k).mpr hz⟩).1

private lemma mem_largeParamF_of_norm_lt_of_lt_one {c : ℚ_[p]} (hc : 1 < ‖c‖)
    {w : ℚ_[p] × ℚ_[p]} (hxc : ‖w.1‖ < ‖c‖) (hy0 : 0 < ‖w.2‖) (hy1 : ‖w.2‖ < 1) :
    w ∈ largeParamF c := by
  have hc0 := zero_lt_one.trans hc
  let S : Set (ℚ_[p] × ℚ_[p]) := {u | ‖u.1‖ ≤ 1 ∧ ‖c‖ < ‖u.2‖}
  let T : Set (ℚ_[p] × ℚ_[p]) := {u | ‖c‖ < ‖u.1‖ ∧ 0 < ‖u.2‖ ∧ ‖u.2‖ ≤ 1}
  have hST : ∀ u ∈ S ∪ T, backwardStep c u ∈ S ∪ T := by
    rintro u (⟨hu1, hcu⟩ | ⟨hcu, hu0, hu1⟩)
    · have hnd := norm_backwardStep_snd_of_lt_norm (hu1.trans_lt hc)
      exact Or.inr ⟨by simpa using hcu, hnd ▸ div_pos hc0 (hc0.trans hcu),
        hnd ▸ (div_le_one (hc0.trans hcu)).mpr hcu.le⟩
    · exact Or.inl ⟨by simpa using hu1, by
        rw [norm_backwardStep_snd_of_norm_lt hcu, lt_div_iff₀ hu0]
        exact (mul_le_of_le_one_right hc0.le hu1).trans_lt hcu⟩
  have hw1 : backwardStep c w ∈ S := ⟨by simpa using hy1.le, by
    rw [norm_backwardStep_snd_of_lt_norm hxc, lt_div_iff₀ hy0]
    exact mul_lt_of_lt_one_right hc0 hy1⟩
  have hwQ : backwardStep c w ∈ backwardDomain c := (mem_backwardDomain_iff c _).mpr fun n ↦ by
    have hn : (backwardStep c)^[n] (backwardStep c w) ∈ S ∪ T := by
      induction n with
      | zero => simpa using Or.inl hw1
      | succ k ih => rw [Function.iterate_succ_apply']; exact hST _ ih
    rcases hn with ⟨_, hcu⟩ | ⟨_, hu0, _⟩ <;> [exact norm_pos_iff.mp (hc0.trans hcu);
      exact norm_pos_iff.mp hu0]
  exact ⟨(backwardStep_mem_backwardDomain_iff (norm_pos_iff.mp hy0)).mp hwQ, hxc, hy1⟩

/-- Escape witness in `largeParamC0 c`: for any prime `p`, `c = p⁻¹` and `z = (p⁻¹ + p^2, 1)`
satisfy `1 < ‖c‖`, `z ∈ largeParamC0 c`, `z ∈ largeParamC c`,
`z ∈ backwardDomain c \ backwardJuliaSet c`, and `‖(backwardStep c)^[n] z‖ → ∞`. -/
theorem remark2_escape_witness :
    let c : ℚ_[p] := (p : ℚ_[p])⁻¹
    let z : ℚ_[p] × ℚ_[p] := ((p : ℚ_[p])⁻¹ + (p : ℚ_[p]) ^ 2, (1 : ℚ_[p]))
    1 < ‖c‖ ∧ z ∈ largeParamC0 c ∧ z ∈ largeParamC c ∧
      z ∈ backwardDomain c \ backwardJuliaSet c ∧
      Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  intro c z; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hnc : ‖c‖ = (p : ℝ) := by simp [c]
  have hc1 : 1 < ‖c‖ := hnc ▸ hp1
  have hnp2 : ‖(p : ℚ_[p]) ^ 2‖ = (p : ℝ)⁻¹ ^ 2 := by rw [norm_pow, Padic.norm_p]
  have hlt2 : (p : ℝ)⁻¹ ^ 2 < 1 := by
    nlinarith [inv_pos.mpr (zero_lt_one.trans hp1), inv_lt_one_of_one_lt₀ hp1]
  have hz1_norm : ‖z.1‖ = (p : ℝ) := by
    have hlt : ‖(p : ℚ_[p]) ^ 2‖ < ‖(p : ℚ_[p])⁻¹‖ := by
      rw [hnp2, show ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) by simp]; exact hlt2.trans hp1
    rw [show z.1 = (p : ℚ_[p])⁻¹ + (p : ℚ_[p]) ^ 2 by rfl, Padic.add_eq_max_of_ne hlt.ne',
      max_eq_left hlt.le]; simp
  have hz1_F : backwardStep c z ∈ largeParamF c := by
    rw [show backwardStep c z = ((1 : ℚ_[p]), (p : ℚ_[p]) ^ 2) by simp [backwardStep_apply, c, z]]
    exact mem_largeParamF_of_norm_lt_of_lt_one hc1 (by simpa [hnc] using hp1)
      (by rw [hnp2]; positivity) (hnp2 ▸ hlt2)
  have hzQ := (backwardStep_mem_backwardDomain_iff (c := c) (z := z) (by simp [z])).mp hz1_F.1
  have hzC0 : z ∈ largeParamC0 c :=
    (mem_largeParamC0_iff c z).mpr ⟨hzQ, Or.inr ⟨hz1_norm.trans hnc.symm, by simp [z, hc1.le]⟩⟩
  have hzC : z ∈ largeParamC c :=
    (mem_largeParamC_iff c z).mpr ⟨0, Or.inl (by simpa [largeParamCSeq_zero] using hzC0)⟩
  have htend : Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 2]
    change Tendsto (fun n ↦ ‖(backwardStep c)^[n] (backwardStep c (backwardStep c z))‖) atTop atTop
    exact tendsto_norm_largeParamG hc1 (largeParamF_mapsTo_largeParamG hc1 hz1_F)
  exact ⟨hc1, hzC0, hzC, ⟨hzQ, notMem_backwardJuliaSet_of_tendsto_norm_atTop htend⟩, htend⟩

end LargeParam

end Papers.arxiv_2511_20535
