module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.SpecialGameDefs

/-!
# Chooser's Strategy for the Special Balancing Game (`arXiv:2512.03273`, Section 4.2)

This module formalizes Chooser's winning strategies in Section 4.2 of Imre Bárány and Jeck Lim,
*"Balancing games on unbounded sets"* (`arXiv:2512.03273`), covering all three parity cases (`n`
odd, `n` even not a power of `2`, and `n` a power of `2`):

- **Coordinate upper bound and offset translate inclusion**:
  `coordUpperSet_mono`, `half_sum_sign_specialGameVectors_le`, `claim_subsetKM_odd`, and
  `vadd_subsetSums_subset_coordUpperSet_of_offset`.
- **Odd `n` (`n ≥ 3`)**: `chooser_odd_sign_sum` and `chooser_odd_translate`.
- **Binomial bounds for `lem:PV0ball`**: `four_mul_half_mul_sub_lt_choose_sub_two` (`n ≥ 14`) and
  `four_mul_half_add_two_mul_sub_lt_choose_sub_two` (`n ≥ 16`).
- **Middle-layer center targets**: `lem_nevencenter_not_pow2` and
  `lem_nevencenter_pow2`.
- **Even `n` translates and Chooser win theorem**:
  `lem_neven`, `lem_npow2`, `chooserWins_specialGame_odd`,
  `chooserWins_specialGame_even_not_pow2`, `chooserWins_specialGame_pow2`, and
  `chooserWins_specialGame_ge`.

## Main declarations

- `Papers.arxiv_2512_03273.coordUpperSet_mono`,
  `Papers.arxiv_2512_03273.half_sum_sign_specialGameVectors_le`,
  `Papers.arxiv_2512_03273.claim_subsetKM_odd`,
  `Papers.arxiv_2512_03273.vadd_subsetSums_subset_coordUpperSet_of_offset`.
- `Papers.arxiv_2512_03273.chooser_odd_sign_sum`,
  `Papers.arxiv_2512_03273.chooser_odd_translate`.
- `Papers.arxiv_2512_03273.four_mul_half_mul_sub_lt_choose_sub_two`,
  `Papers.arxiv_2512_03273.four_mul_half_add_two_mul_sub_lt_choose_sub_two`.
- `Papers.arxiv_2512_03273.lem_nevencenter_not_pow2`,
  `Papers.arxiv_2512_03273.lem_nevencenter_pow2`.
- `Papers.arxiv_2512_03273.lem_neven`, `Papers.arxiv_2512_03273.lem_npow2`,
  `Papers.arxiv_2512_03273.chooserWins_specialGame_odd`,
  `Papers.arxiv_2512_03273.chooserWins_specialGame_even_not_pow2`,
  `Papers.arxiv_2512_03273.chooserWins_specialGame_pow2`,
  `Papers.arxiv_2512_03273.chooserWins_specialGame_ge`.

## Source correspondence

Formalizes Section 4.2 (`main.tex:353-528`), including
`\label{claim:subsetKM}`,
and the Chooser sufficiency side of `\label{th:bgame}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

/-! ### Coordinate upper bound and offset translate helpers -/

section CoordinateBoxAndSubsetKM

/-- Monotonicity of `coordUpperSet n M` in the upper bound `M`. -/
theorem coordUpperSet_mono {n : ℕ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    coordUpperSet n M₁ ⊆ coordUpperSet n M₂ :=
  fun _ hx ↦ mem_coordUpperSet_iff.mpr fun i ↦ (mem_coordUpperSet_iff.mp hx i).trans hM

/-- For `2 ≤ n` and any `{±1}`-valued signing `ε` on `specialGameVectors n`, every coordinate of
`(1 / 2) • ∑ v ∈ specialGameVectors n, ε v • v` is at most `2 ^ (n - 2)`. -/
theorem half_sum_sign_specialGameVectors_le {n : ℕ} (hn : 2 ≤ n)
    {ε : (Fin n → ℝ) → ℝ} (hε : ∀ v ∈ specialGameVectors n, ε v = 1 ∨ ε v = -1)
    (i : Fin n) :
    ((1 / 2 : ℝ) • ∑ v ∈ specialGameVectors n, ε v • v) i ≤ (2 : ℝ) ^ (n - 2) := by
  have hterm : ∀ v ∈ specialGameVectors n, ε v * v i ≤ 1 := fun v hv ↦ by
    rcases hε v hv with h1 | h1 <;>
    rcases (mem_specialGameVectors_iff.mp hv).1 i with h2 | h2 <;>
    rw [h1, h2] <;> norm_num
  have hsum : ∑ v ∈ specialGameVectors n, ε v * v i ≤ (2 : ℝ) ^ (n - 1) := by
    calc ∑ v ∈ specialGameVectors n, ε v * v i
        ≤ ∑ _v ∈ specialGameVectors n, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((specialGameVectors n).card : ℝ) := by simp
      _ = (2 : ℝ) ^ (n - 1) := by rw [card_specialGameVectors (by omega)]; push_cast; rfl
  have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  linarith

/-- **Claim `claim:subsetKM` (`main.tex:389-394`)**: for `2 ≤ n` and any `{±1}`-valued signing
`ε` on `specialGameVectors n`, subtracting `(choose (n - 1) ((n - 1) / 2) / 2) • 1` from
`(1 / 2) • ∑ v ∈ specialGameVectors n, ε v • v` lands in
`coordUpperSet n (2 ^ (n - 2) - choose (n - 1) ((n - 1) / 2) / 2)`. -/
theorem claim_subsetKM_odd {n : ℕ} (hn : 2 ≤ n)
    {ε : (Fin n → ℝ) → ℝ} (hε : ∀ v ∈ specialGameVectors n, ε v = 1 ∨ ε v = -1) :
    (1 / 2 : ℝ) • ∑ v ∈ specialGameVectors n, ε v • v -
        ((Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1) ∈
      coordUpperSet n ((2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) := by
  rw [mem_coordUpperSet_iff]
  intro i
  have hle := half_sum_sign_specialGameVectors_le hn hε i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hle ⊢
  linarith

private lemma zero_mem_neg_gravityCenter_add_vadd_subsetSums {n : ℕ} {V : Finset (Fin n → ℝ)}
    {u : Fin n → ℝ}
    (h : ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ V, ε v = 1 ∨ ε v = -1) ∧ ∑ v ∈ V, ε v • v = -(2 : ℝ) • u) :
    (0 : Fin n → ℝ) ∈ (-gravityCenter V + u) +ᵥ Convex.subsetSums V id := by
  obtain ⟨ε, hε, hsum⟩ := h
  have hmem : -u ∈ (-gravityCenter V) +ᵥ Convex.subsetSums V id := by
    rw [mem_neg_gravityCenter_vadd_subsetSums_iff]
    exact ⟨ε, hε, by rw [hsum]; ext i; simp⟩
  obtain ⟨x, hx, hxq⟩ := Set.mem_vadd_set.mp hmem
  refine Set.mem_vadd_set.mpr ⟨x, hx, ?_⟩
  have hxq' : -gravityCenter V + x = -u := by simpa [vadd_eq_add] using hxq
  rw [vadd_eq_add]
  calc (-gravityCenter V + u) + x = (-gravityCenter V + x) + u := by abel
    _ = -u + u := by rw [hxq']
    _ = 0 := neg_add_cancel u

private lemma neg_gravityCenter_add_vadd_subsetSums_subset_coordUpperSet {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → ℝ} {M : ℝ} (hu : ∀ i, u i + (2 : ℝ) ^ (n - 2) ≤ M) :
    (-gravityCenter (specialGameVectors n) + u) +ᵥ
        Convex.subsetSums (specialGameVectors n) id ⊆
      coordUpperSet n M := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_coordUpperSet_iff]
  intro i
  obtain ⟨ε, hε, hεsum⟩ := mem_neg_gravityCenter_vadd_subsetSums_iff.mp
    (Set.mem_vadd_set.mpr ⟨x, hx, rfl⟩)
  have hle := half_sum_sign_specialGameVectors_le hn hε i
  have hsum_i : (-gravityCenter (specialGameVectors n) + x) i =
      ((1 / 2 : ℝ) • ∑ v ∈ specialGameVectors n, ε v • v) i := by
    rw [← vadd_eq_add, hεsum]
  simp only [vadd_eq_add, Pi.add_apply] at hsum_i ⊢
  linarith [hu i]

/-- Generic coordinate-box inclusion for `t +ᵥ Convex.subsetSums (specialGameVectors n) id`
where `t = -gravityCenter (specialGameVectors n) - (choose (n - 1) (n / 2) / 2) • 1 + (1 / 2) • w`
and `∀ i, w i ≤ 1`. -/
theorem vadd_subsetSums_subset_coordUpperSet_of_offset {n : ℕ} (hn : 2 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≤ 1) :
    (-gravityCenter (specialGameVectors n) -
        ((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1) +
        (1 / 2 : ℝ) • w) +ᵥ Convex.subsetSums (specialGameVectors n) id ⊆
      coordUpperSet n ((2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2) := by
  have heq :
      (-gravityCenter (specialGameVectors n) -
        ((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1) +
        (1 / 2 : ℝ) • w) =
      -gravityCenter (specialGameVectors n) +
        (-(((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1)) +
          (1 / 2 : ℝ) • w) := by ext i; simp; ring
  rw [heq]
  refine neg_gravityCenter_add_vadd_subsetSums_subset_coordUpperSet hn fun i ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  linarith [hw i]

end CoordinateBoxAndSubsetKM

/-! ### Case 1: `n` odd (`main.tex:369-388`) -/

section Case1Odd

private lemma sum_ne_zero_of_odd_pm_one {n : ℕ} (hodd : Odd n) {v : Fin n → ℝ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) : ∑ i : Fin n, v i ≠ 0 := by
  intro hsum
  let b : Fin n → ℤ := fun i ↦ if v i = 1 then 0 else 1
  have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hcast : ∀ i, v i = ((1 - 2 * b i : ℤ) : ℝ) := fun i ↦ by
    rcases hv i with h | h <;> simp [b, h, hm1]
  have hz : ∑ i : Fin n, (1 - 2 * b i : ℤ) = 0 := by
    have hr : ∑ i : Fin n, ((1 - 2 * b i : ℤ) : ℝ) = 0 := by simp_rw [← hcast]; exact hsum
    exact_mod_cast hr
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hz
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- Unlabelled Claim in Case 1 (`main.tex:372-387`): for odd `n`, choosing sign `+1` when
`∑ k, v k > 0` and `-1` when `∑ k, v k < 0` on `specialGameVectors n` sums to
`Nat.choose (n - 1) ((n - 1) / 2) • 1`. -/
theorem chooser_odd_sign_sum {n : ℕ} (hodd : Odd n) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ specialGameVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ specialGameVectors n, ε v • v =
          (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) • (fun _ : Fin n ↦ 1) := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  have hhalf : (n - 1) / 2 = n / 2 := by obtain ⟨k, rfl⟩ := hodd; omega
  let ε : (Fin n → ℝ) → ℝ := fun v ↦
    if 0 < ∑ k, v k then 1 else if ∑ k, v k < 0 then -1 else 0
  refine ⟨ε, fun v hv ↦ ?_, ?_⟩
  · have hne := sum_ne_zero_of_odd_pm_one hodd (mem_specialGameVectors_iff.mp hv).1
    dsimp only [ε]
    rcases lt_trichotomy (∑ k, v k) 0 with hlt | heq | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact Or.inr rfl
    · exact absurd heq hne
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; exact Or.inl rfl
  · rw [hhalf]
    exact sum_sign_specialGameVectors_sdiff_middleLayer hn1

/-- Case 1 translation (`main.tex:369-371`): for odd `n ≥ 3`, with
`M = 2 ^ (n - 2) - choose (n - 1) ((n - 1) / 2) / 2`, the translated subset-sum set
`t +ᵥ subsetSums (specialGameVectors n) id` contains `0` and lies inside `coordUpperSet n M`. -/
theorem chooser_odd_translate {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    let M : ℝ := (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2
    let t : Fin n → ℝ := -gravityCenter (specialGameVectors n) -
      ((Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1)
    (0 : Fin n → ℝ) ∈ t +ᵥ Convex.subsetSums (specialGameVectors n) id ∧
      t +ᵥ Convex.subsetSums (specialGameVectors n) id ⊆ coordUpperSet n M := by
  intro M t
  have heq : t = -gravityCenter (specialGameVectors n) +
      (-(((Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1))) := by
    dsimp only [t]; abel
  constructor
  · rw [heq]
    refine zero_mem_neg_gravityCenter_add_vadd_subsetSums ?_
    obtain ⟨ε, hε, hsum⟩ := chooser_odd_sign_sum hodd
    exact ⟨ε, hε, by rw [hsum, neg_smul, smul_neg, neg_neg, smul_smul]; congr 1; ring⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hεsum⟩ := mem_neg_gravityCenter_vadd_subsetSums_iff.mp
      (Set.mem_vadd_set.mpr ⟨x, hx, rfl⟩)
    rw [vadd_eq_add] at hεsum
    have hy : t +ᵥ x = (1 / 2 : ℝ) • ∑ v ∈ specialGameVectors n, ε v • v -
        ((Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1) := by
      rw [vadd_eq_add, hεsum]; dsimp only [t]; abel
    dsimp only
    rw [hy]
    exact claim_subsetKM_odd (by omega) hε

end Case1Odd

/-! ### Binomial bounds for `lem:PV0ball` (`main.tex:489, 494`) -/

section BinomialBounds

private lemma mul_centralBinom_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
  have h1 : Nat.choose (2 * k) k * (2 * k + 1) = Nat.choose (2 * k + 1) k * (k + 1) := by
    simpa [show 2 * k + 1 - k = k + 1 by omega] using Nat.choose_mul_succ_eq (2 * k) k
  have h2 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    rw [Nat.choose_succ_succ (2 * k + 1) k,
      Nat.choose_symm_of_eq_add (by omega : 2 * k + 1 = k + (k + 1))]
    ring
  nlinarith

private lemma centralBinom_ineq_step {a b : ℕ} (ha : 1 ≤ a)
    (ih : 4 * (a + 1 + b) * (2 * a + 1) < Nat.choose (2 * a) a) :
    4 * (a + 2 + b) * (2 * a + 3) < Nat.choose (2 * (a + 1)) (a + 1) := by
  have hstep : (a + 1) * Nat.choose (2 * (a + 1)) (a + 1) =
      (4 * a + 2) * Nat.choose (2 * a) a := by
    simpa [show 2 * (a + 1) = 2 * a + 2 by omega] using mul_centralBinom_succ a
  have hmul : (a + 1) * (4 * (a + 2 + b) * (2 * a + 3)) <
      (a + 1) * Nat.choose (2 * (a + 1)) (a + 1) := by
    rw [hstep]
    have hb : (4 * a + 2) * (2 * a + 1) ≥ (a + 1) * (2 * a + 3) := by nlinarith
    have hba : (4 * a + 2) * (a + 1) * (2 * a + 1) ≥ (a + 1) * (a + 2) * (2 * a + 3) := by
      nlinarith
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Binomial inequality for `\label{lem:nevencenter}(1)` (`main.tex:489`): for even `n ≥ 14`,
`4 * (n / 2) * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2)`. -/
theorem four_mul_half_mul_sub_lt_choose_sub_two {n : ℕ} (he : Even n) (hn : 14 ≤ n) :
    4 * (n / 2) * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ m - 1)
  have hm : m = 6 + k + 1 := by omega
  rw [hm, show 2 * (6 + k + 1) / 2 = 6 + k + 1 by omega,
    show 2 * (6 + k + 1) - 1 = 2 * (6 + k) + 1 by omega,
    show 2 * (6 + k + 1) - 2 = 2 * (6 + k) by omega,
    show 2 * (6 + k) / 2 = 6 + k by omega]
  clear hm hk m he hn
  induction k with
  | zero => decide
  | succ k ih =>
    have h := centralBinom_ineq_step (a := 6 + k) (b := 0) (by omega) ih
    rw [show 6 + (k + 1) = (6 + k) + 1 by omega]
    convert h using 2

/-- Binomial inequality for `\label{lem:nevencenter}(2)` (`main.tex:494`): for even `n ≥ 16`,
`4 * (n / 2 + 2) * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2)`. -/
theorem four_mul_half_add_two_mul_sub_lt_choose_sub_two {n : ℕ} (he : Even n) (hn : 16 ≤ n) :
    4 * (n / 2 + 2) * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ m - 1)
  have hm : m = 7 + k + 1 := by omega
  rw [hm, show 2 * (7 + k + 1) / 2 = 7 + k + 1 by omega,
    show 2 * (7 + k + 1) - 1 = 2 * (7 + k) + 1 by omega,
    show 2 * (7 + k + 1) - 2 = 2 * (7 + k) by omega,
    show 2 * (7 + k) / 2 = 7 + k by omega]
  clear hm hk m he hn
  induction k with
  | zero => decide
  | succ k ih =>
    have h := centralBinom_ineq_step (a := 7 + k) (b := 2) (by omega) ih
    rw [show 7 + (k + 1) = (7 + k) + 1 by omega]
    convert h using 2

end BinomialBounds

/-! ### Middle-layer center membership (`\label{lem:nevencenter}`, `main.tex:471-496`) -/

section MiddleLayerCenter

/-- **Lemma `lem:nevencenter`(1) (`main.tex:474, 485-489`)**: if `n ≥ 2` is even and not a power
of `2`, then `gravityCenter (middleLayerVectors n)` lies in
`Convex.subsetSums (middleLayerVectors n) id`. -/
theorem lem_nevencenter_not_pow2 {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    (hnpow : ¬ ∃ k : ℕ, n = 2 ^ k) :
    gravityCenter (middleLayerVectors n) ∈ Convex.subsetSums (middleLayerVectors n) id := by
  by_cases hlt : n < 14
  · have hsmall : n ∈ ({6, 10, 12} : Set ℕ) := by
      obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
      rcases m with _ | _ | _ | _ | _ | _ | _ | m
      · omega
      · exact absurd ⟨1, by simp⟩ hnpow
      · exact absurd ⟨2, by simp⟩ hnpow
      · simp
      · exact absurd ⟨3, by simp⟩ hnpow
      · simp
      · simp
      · omega
    exact gravityCenter_mem_subsetSums_iff.mpr (lem_nevensmall hsmall)
  · have hc_even : 2 ∣ (middleLayerVectors n).card := by
      rw [card_middleLayerVectors_eq_choose_div_two he hn, ← even_iff_two_dvd,
        even_choose_half_div_two_iff he (by omega)]
      exact hnpow
    have hcat_even : 2 ∣ catalanHalf n := by
      rw [← even_iff_two_dvd, catalanHalf_even_iff he hn]; exact hnpow
    obtain ⟨q₀, hq₀⟩ := hc_even
    obtain ⟨q₁, hq₁⟩ := hcat_even
    have hmul : (n - 1) * q₁ = q₀ := by
      have h := mul_catalanHalf_eq_card_middleLayerVectors he hn
      rw [hq₀, hq₁] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)
    let z : Fin n → ℤ := fun i ↦ if i = ⟨0, by omega⟩ then (q₀ : ℤ) else -(q₁ : ℤ)
    have hz_real : ∀ i, gravityCenter (middleLayerVectors n) i = (z i : ℝ) := fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; rw [gravityCenter_middleLayerVectors_zero hn, hq₀]; simp [z]
      · rw [gravityCenter_middleLayerVectors_ne_zero he hn hi, hq₁]; simp [z, hi]; ring
    have hz_sum : ∑ i : Fin n, z i = 0 := by
      have hr : ((∑ i : Fin n, z i : ℤ) : ℝ) = 0 := by
        push_cast; simp_rw [← hz_real]; exact sum_coord_gravityCenter_middleLayerVectors n
      exact_mod_cast hr
    have hz_mod : ∀ i j : Fin n, z i ≡ z j [ZMOD 2] := by
      obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp he
      have hq_mod : (q₀ : ℤ) ≡ -(q₁ : ℤ) [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-(m : ℤ) * (q₁ : ℤ), ?_⟩
        have hz_eq : ((n : ℤ) - 1) * (q₁ : ℤ) = (q₀ : ℤ) := by
          have : ((n - 1 : ℕ) : ℤ) * (q₁ : ℤ) = (q₀ : ℤ) := by exact_mod_cast hmul
          rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
        rw [← hz_eq, hn_eq]; ring
      intro i j
      by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩ <;>
        simp [z, hi, hj, hq_mod, hq_mod.symm]
    have huL : gravityCenter (middleLayerVectors n) ∈ middleLayerLattice n :=
      (mem_middleLayerLattice_iff he hn).mpr ⟨z, hz_real, hz_sum, hz_mod⟩
    have huball : ∀ i : Fin n,
        |gravityCenter (middleLayerVectors n) i - gravityCenter (middleLayerVectors n) i| ≤
          ((n / 2 : ℕ) : ℝ) - (n : ℝ) / 2 := fun i ↦ by
      obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
      rw [sub_self, abs_zero, Nat.mul_div_cancel_left m (by decide : 0 < 2)]; push_cast; linarith
    exact lem_PV0ball he hn (by omega)
      (four_mul_half_mul_sub_lt_choose_sub_two he (by omega)) huL huball

private lemma sum_npow2Offset_eq_zero {n : ℕ} (h4 : 4 ∣ n) :
    ∑ i : Fin n, npow2Offset n i = 0 := by
  obtain ⟨m, rfl⟩ := h4
  let f : ℕ → ℤ := fun k ↦ if (k + 1) % 4 ≠ 0 then 1 else -3
  have hrange : ∀ r : ℕ, ∑ k ∈ Finset.range (4 * r), f k = 0 := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 4 * (r + 1) = 4 * r + 4 by ring, Finset.sum_range_add, ih, zero_add]
      have hc : ∑ j ∈ Finset.range 4, f (4 * r + j) = ∑ j ∈ Finset.range 4, f j :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp [f, show (4 * r + j + 1) % 4 = (j + 1) % 4 by omega]
      rw [hc]; decide
  simp_rw [npow2Offset_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if (k + 1) % 4 ≠ 0 then (1 : ℤ) else -3)]
  exact hrange m

/-- **Lemma `lem:nevencenter`(2) (`main.tex:475-481, 491-495`)**: if `n = 2 ^ k` with `2 ≤ k`,
then `gravityCenter (middleLayerVectors n) - (1 / 2) • npow2Offset n` lies in
`Convex.subsetSums (middleLayerVectors n) id`. -/
theorem lem_nevencenter_pow2 {n k : ℕ} (hn : n = 2 ^ k) (hk : 2 ≤ k) :
    gravityCenter (middleLayerVectors n) - (1 / 2 : ℝ) • (fun i ↦ (npow2Offset n i : ℝ)) ∈
      Convex.subsetSums (middleLayerVectors n) id := by
  by_cases hlt : k < 4
  · have hsmall : n ∈ ({4, 8} : Set ℕ) := by
      rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl <;> [left; right] <;> simp [hn]
    exact gravityCenter_sub_half_npow2Offset_mem_subsetSums hsmall
  · have hk4 : 4 ≤ k := by omega
    have h4 : 4 ∣ n := ⟨2 ^ (k - 2), by
      rw [hn, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (k - 2) = k by omega]⟩
    have he : Even n := ⟨2 ^ (k - 1), by
      rw [hn, ← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]⟩
    have hn16 : 16 ≤ n := by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk4; omega
    have hn2 : 2 ≤ n := by omega
    let c₀ : ℕ := (middleLayerVectors n).card
    let cat : ℕ := catalanHalf n
    have hc₀_odd : Odd c₀ := by
      dsimp only [c₀]; rw [card_middleLayerVectors_eq_choose_div_two he hn2]
      exact (odd_choose_half_div_two_iff he (by omega)).mpr ⟨k, hn⟩
    have hcat_odd : Odd cat := (catalanHalf_odd_iff he hn2).mpr ⟨k, hn⟩
    have hmul : (n - 1) * cat = c₀ := mul_catalanHalf_eq_card_middleLayerVectors he hn2
    let u : Fin n → ℝ :=
      gravityCenter (middleLayerVectors n) - (1 / 2 : ℝ) • (fun i ↦ (npow2Offset n i : ℝ))
    let z : Fin n → ℤ := fun i ↦
      if i = ⟨0, by omega⟩ then ((c₀ : ℤ) - 1) / 2 else (-(cat : ℤ) - npow2Offset n i) / 2
    have h2z0 : 2 * z ⟨0, by omega⟩ = (c₀ : ℤ) - 1 := by
      simp only [z, ↓reduceIte]; obtain ⟨r, hr⟩ := hc₀_odd; omega
    have h2zi : ∀ {i : Fin n}, i ≠ ⟨0, by omega⟩ →
        2 * z i = -(cat : ℤ) - npow2Offset n i := fun {i} hi ↦ by
      dsimp only [z]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      obtain ⟨r, hr⟩ := hcat_odd
      have hw : npow2Offset n i = 1 ∨ npow2Offset n i = -3 := by
        rw [npow2Offset_apply]; split_ifs <;> simp
      rcases hw with hw | hw <;> rw [hw] <;> omega
    have hz_real : ∀ i, u i = (z i : ℝ) := fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        have h0 : npow2Offset n ⟨0, by omega⟩ = 1 := by simp [npow2Offset_apply]
        have hz0 : ((2 * z ⟨0, by omega⟩ : ℤ) : ℝ) = ((c₀ : ℤ) - 1 : ℤ) := by exact_mod_cast h2z0
        push_cast at hz0
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          gravityCenter_middleLayerVectors_zero hn2, h0]
        linarith
      · have hzi : ((2 * z i : ℤ) : ℝ) = (-(cat : ℤ) - npow2Offset n i : ℤ) := by
          exact_mod_cast h2zi hi
        push_cast at hzi
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          gravityCenter_middleLayerVectors_ne_zero he hn2 hi]
        linarith
    have hz_sum : ∑ i : Fin n, z i = 0 := by
      have hwsum : (∑ i : Fin n, (npow2Offset n i : ℝ)) = 0 := by
        exact_mod_cast sum_npow2Offset_eq_zero h4
      have hr : ((∑ i : Fin n, z i : ℤ) : ℝ) = 0 := by
        push_cast; simp_rw [← hz_real]
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, sum_coord_gravityCenter_middleLayerVectors, hwsum, mul_zero, sub_zero]
      exact_mod_cast hr
    have hz_mod : ∀ i j : Fin n, z i ≡ z j [ZMOD 2] := by
      have h0i : ∀ i : Fin n, z ⟨0, by omega⟩ ≡ z i [ZMOD 2] := fun i ↦ by
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; rfl
        · rw [Int.modEq_iff_dvd]
          have hmulz : ((n - 1 : ℕ) : ℤ) * (cat : ℤ) = (c₀ : ℤ) := by exact_mod_cast hmul
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hmulz
          have hprod : (n : ℤ) * (cat : ℤ) = (c₀ : ℤ) + (cat : ℤ) := by
            linear_combination hmulz
          obtain ⟨q, hq⟩ := h4
          have h4n : (4 : ℤ) ∣ (n : ℤ) * (cat : ℤ) := ⟨(q : ℤ) * (cat : ℤ), by
            have : (n : ℤ) = 4 * (q : ℤ) := by exact_mod_cast hq
            rw [this]; ring⟩
          have h4w : (4 : ℤ) ∣ npow2Offset n i - 1 := by
            rw [npow2Offset_apply]; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
          obtain ⟨a, ha⟩ := h4n
          obtain ⟨b, hb⟩ := h4w
          exact ⟨-(a + b), by linarith [h2z0, h2zi hi, hprod]⟩
      exact fun i j ↦ (h0i i).symm.trans (h0i j)
    have huL : u ∈ middleLayerLattice n :=
      (mem_middleLayerLattice_iff he hn2).mpr ⟨z, hz_real, hz_sum, hz_mod⟩
    have huball : ∀ i : Fin n,
        |u i - gravityCenter (middleLayerVectors n) i| ≤
          ((n / 2 + 2 : ℕ) : ℝ) - (n : ℝ) / 2 := fun i ↦ by
      have hle2 : |u i - gravityCenter (middleLayerVectors n) i| ≤ 2 := by
        have hw : npow2Offset n i = 1 ∨ npow2Offset n i = -3 := by
          rw [npow2Offset_apply]; split_ifs <;> simp
        rw [show u i - gravityCenter (middleLayerVectors n) i =
          -(1 / 2 : ℝ) * (npow2Offset n i : ℝ) by
            dsimp only [u]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
        rcases hw with hw | hw <;> rw [hw] <;> norm_num
      have hrad : ((n / 2 + 2 : ℕ) : ℝ) - (n : ℝ) / 2 = 2 := by
        obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
        rw [Nat.mul_div_cancel_left m (by decide : 0 < 2)]; push_cast; ring
      linarith
    exact lem_PV0ball he hn2 (by omega)
      (four_mul_half_add_two_mul_sub_lt_choose_sub_two he hn16) huL huball

end MiddleLayerCenter

/-! ### Even `n` translates and unified Chooser win theorem -/

section Case2Even

private lemma exists_sign_sum_specialGameVectors_of_middleLayer {n : ℕ} (hn : 1 ≤ n)
    {target : Fin n → ℝ}
    (hmid : ∃ ε₁ : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε₁ v = 1 ∨ ε₁ v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε₁ v • v = target) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ specialGameVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ specialGameVectors n, ε v • v =
          (Nat.choose (n - 1) (n / 2) : ℝ) • (fun _ : Fin n ↦ 1) + target := by
  classical
  obtain ⟨ε₁, hε₁, hε₁sum⟩ := hmid
  let ε₀ : (Fin n → ℝ) → ℝ := fun v ↦
    if 0 < ∑ k, v k then 1 else if ∑ k, v k < 0 then -1 else 0
  let ε : (Fin n → ℝ) → ℝ := fun v ↦ if v ∈ middleLayerVectors n then ε₁ v else ε₀ v
  refine ⟨ε, fun v hv ↦ ?_, ?_⟩
  · by_cases hvm : v ∈ middleLayerVectors n
    · simp only [ε, hvm, ↓reduceIte]; exact hε₁ v hvm
    · have hv_mem := mem_specialGameVectors_iff.mp hv
      have hne : ∑ k, v k ≠ 0 :=
        fun h0 ↦ hvm (mem_middleLayerVectors_iff.mpr ⟨hv_mem.1, hv_mem.2, h0⟩)
      dsimp only [ε, ε₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvm]
      rcases lt_trichotomy (∑ k, v k) 0 with hlt | heq | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact Or.inr rfl
      · exact absurd heq hne
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; exact Or.inl rfl
  · have hsub := middleLayerVectors_subset_specialGameVectors n
    rw [← Finset.sum_sdiff hsub]
    have hsdiff : ∑ v ∈ specialGameVectors n \ middleLayerVectors n, ε v • v =
        ∑ v ∈ specialGameVectors n, ε₀ v • v := by
      have hzero : ∑ v ∈ middleLayerVectors n, ε₀ v • v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [ε₀, (mem_middleLayerVectors_iff.mp hv).2.2]
      rw [← Finset.sum_sdiff hsub, hzero, add_zero]
      exact Finset.sum_congr rfl fun v hv ↦ by
        simp only [ε, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hv).2]
    have hmid_sum : ∑ v ∈ middleLayerVectors n, ε v • v = target := by
      rw [← hε₁sum]
      exact Finset.sum_congr rfl fun v hv ↦ by simp only [ε, hv, ↓reduceIte]
    rw [hsdiff, hmid_sum, sum_sign_specialGameVectors_sdiff_middleLayer hn]

/-- **Lemma `lem:neven` (`main.tex:500-515`)**: if `n ≥ 2` is even and not a power of `2`, then for
`M = 2 ^ (n - 2) - choose (n - 1) (n / 2) / 2`, the translated subset-sum set
`t +ᵥ subsetSums (specialGameVectors n) id` contains `0` and lies inside `coordUpperSet n M`. -/
theorem lem_neven {n : ℕ} (he : Even n) (hn : 2 ≤ n) (hnpow : ¬ ∃ k : ℕ, n = 2 ^ k) :
    let M : ℝ := (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2
    let t : Fin n → ℝ := -gravityCenter (specialGameVectors n) -
      ((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1)
    (0 : Fin n → ℝ) ∈ t +ᵥ Convex.subsetSums (specialGameVectors n) id ∧
      t +ᵥ Convex.subsetSums (specialGameVectors n) id ⊆ coordUpperSet n M := by
  intro M t
  have heq : t = -gravityCenter (specialGameVectors n) +
      (-(((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1))) := by
    dsimp only [t]; abel
  rw [heq]
  constructor
  · refine zero_mem_neg_gravityCenter_add_vadd_subsetSums ?_
    have hmid := gravityCenter_mem_subsetSums_iff.mp (lem_nevencenter_not_pow2 he hn hnpow)
    obtain ⟨ε, hε, hsum⟩ := exists_sign_sum_specialGameVectors_of_middleLayer (by omega) hmid
    exact ⟨ε, hε, by rw [hsum, add_zero, neg_smul, smul_neg, neg_neg, smul_smul]; congr 1; ring⟩
  · refine neg_gravityCenter_add_vadd_subsetSums_subset_coordUpperSet hn fun i ↦ ?_
    simp only [M, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one]; linarith

/-- **Lemma `lem:npow2` (`main.tex:517-528`)**: if `n = 2 ^ k` with `1 ≤ k`, then for
`M = 2 ^ (n - 2) - choose (n - 1) (n / 2) / 2 + 1 / 2`, there exists `w : Fin n → ℤ` with
`∀ i, w i ≤ 1` such that `t +ᵥ subsetSums (specialGameVectors n) id` contains `0` and lies inside
`coordUpperSet n M`. -/
theorem lem_npow2 {n k : ℕ} (hn : n = 2 ^ k) (hk : 1 ≤ k) :
    let M : ℝ := (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2
    ∃ w : Fin n → ℤ, (∀ i, w i ≤ 1) ∧
      let t : Fin n → ℝ := -gravityCenter (specialGameVectors n) -
        ((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1) +
        (1 / 2 : ℝ) • (fun i ↦ (w i : ℝ))
      (0 : Fin n → ℝ) ∈ t +ᵥ Convex.subsetSums (specialGameVectors n) id ∧
        t +ᵥ Convex.subsetSums (specialGameVectors n) id ⊆ coordUpperSet n M := by
  intro M
  have hn2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
  have hcase : ∃ w : Fin n → ℤ, (∀ i, w i ≤ 1) ∧
      ∃ ε₁ : (Fin n → ℝ) → ℝ,
        (∀ v ∈ middleLayerVectors n, ε₁ v = 1 ∨ ε₁ v = -1) ∧
          ∑ v ∈ middleLayerVectors n, ε₁ v • v = -fun i ↦ (w i : ℝ) := by
    by_cases hk1 : k = 1
    · subst hk1
      obtain rfl : n = 2 := by simpa using hn
      exact ⟨![1, -1], fun i ↦ by fin_cases i <;> decide,
        exists_sign_sum_middleLayerVectors_two_neg⟩
    · refine ⟨npow2Offset n, npow2Offset_le_one n, ?_⟩
      have hmem : -((1 / 2 : ℝ) • (fun i ↦ (npow2Offset n i : ℝ))) ∈
          (-gravityCenter (middleLayerVectors n)) +ᵥ
            Convex.subsetSums (middleLayerVectors n) id :=
        Set.mem_vadd_set.mpr ⟨_, lem_nevencenter_pow2 hn (by omega), by rw [vadd_eq_add]; abel⟩
      obtain ⟨ε₁, hε₁, hε₁sum⟩ := mem_neg_gravityCenter_vadd_subsetSums_iff.mp hmem
      have h2 := congrArg ((2 : ℝ) • ·) hε₁sum
      rw [smul_smul, smul_neg, smul_smul] at h2
      exact ⟨ε₁, hε₁, by simpa using h2⟩
  obtain ⟨w, hw, hmid⟩ := hcase
  refine ⟨w, hw, ?_⟩
  intro t
  have heq : t = -gravityCenter (specialGameVectors n) +
      (-(((Nat.choose (n - 1) (n / 2) : ℝ) / 2) • (fun _ : Fin n ↦ 1)) +
        (1 / 2 : ℝ) • (fun i ↦ (w i : ℝ))) := by dsimp only [t]; abel
  constructor
  · rw [heq]
    refine zero_mem_neg_gravityCenter_add_vadd_subsetSums ?_
    obtain ⟨ε, hε, hsum⟩ := exists_sign_sum_specialGameVectors_of_middleLayer (by omega) hmid
    refine ⟨ε, hε, ?_⟩
    rw [hsum]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring
  · exact vadd_subsetSums_subset_coordUpperSet_of_offset hn2 (fun i ↦ (w i : ℝ))
      (fun i ↦ by exact_mod_cast hw i)

/-- Chooser has a winning strategy in `G(specialGameVectors n, coordUpperSet n M)` for odd
`n ≥ 3` whenever `M ≥ 2 ^ (n - 2) - choose (n - 1) ((n - 1) / 2) / 2`. -/
theorem chooserWins_specialGame_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) {M : ℝ}
    (hM : (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M) :
    ∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C := by
  obtain ⟨h0, hsub⟩ := chooser_odd_translate hodd hn
  exact chooserWins_of_vadd_subsetSums h0 (hsub.trans (coordUpperSet_mono hM))

/-- Chooser has a winning strategy in `G(specialGameVectors n, coordUpperSet n M)` for even
`n ≥ 2` not a power of `2` whenever `M ≥ 2 ^ (n - 2) - choose (n - 1) (n / 2) / 2`. -/
theorem chooserWins_specialGame_even_not_pow2 {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    (hnpow : ¬ ∃ k : ℕ, n = 2 ^ k) {M : ℝ}
    (hM : (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M) :
    ∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C := by
  obtain ⟨h0, hsub⟩ := lem_neven he hn hnpow
  exact chooserWins_of_vadd_subsetSums h0 (hsub.trans (coordUpperSet_mono hM))

/-- Chooser has a winning strategy in `G(specialGameVectors n, coordUpperSet n M)` for `n = 2 ^ k`
(`1 ≤ k`) whenever `M ≥ 2 ^ (n - 2) - choose (n - 1) (n / 2) / 2 + 1 / 2`. -/
theorem chooserWins_specialGame_pow2 {n k : ℕ} (hn : n = 2 ^ k) (hk : 1 ≤ k) {M : ℝ}
    (hM : (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M) :
    ∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C := by
  obtain ⟨w, _, h0, hsub⟩ := lem_npow2 hn hk
  exact chooserWins_of_vadd_subsetSums h0 (hsub.trans (coordUpperSet_mono hM))

/-- Combined Chooser winning criterion (`\label{th:bgame}`, sufficiency): for any `n ≥ 2`, if `M`
satisfies the corresponding threshold bound (odd, even non-power-of-`2`, or power of `2`), then
Chooser has a winning strategy in `G(specialGameVectors n, coordUpperSet n M)`. -/
theorem chooserWins_specialGame_ge {n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hodd : Odd n → (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M)
    (heven : Even n → (¬ ∃ k : ℕ, n = 2 ^ k) →
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M)
    (hpow2 : (∃ k : ℕ, n = 2 ^ k) →
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M) :
    ∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C := by
  by_cases ho : Odd n
  · exact chooserWins_specialGame_odd ho (by obtain ⟨k, rfl⟩ := ho; omega) (hodd ho)
  · have he : Even n := Nat.not_odd_iff_even.mp ho
    by_cases hpow : ∃ k : ℕ, n = 2 ^ k
    · obtain ⟨k, hk⟩ := hpow
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp at hk; omega
        · omega
      exact chooserWins_specialGame_pow2 hk hk1 (hpow2 ⟨k, hk⟩)
    · exact chooserWins_specialGame_even_not_pow2 he hn hpow (heven he hpow)

end Case2Even

end Papers.arxiv_2512_03273
