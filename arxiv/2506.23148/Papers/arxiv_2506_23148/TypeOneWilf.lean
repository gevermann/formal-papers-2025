module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.TypeOneStirling
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Section 2 (Part 3): Stirling Joint Distributions for `X^(1)_9..18` and Pair Wilf-Equivalence

Completes Section 2 of Lv and Zhang (`arXiv:2506.23148`):

- **Theorem 2.4 (`coro-pairs-17-36`)**: shared joint distribution across all twenty pairs
  `{X^(1)_9..18, Y^(1)_9..18}`, closed-form formulas for `T_{n, k, ℓ}` (Eq. (1), over `ℕ` and `ℚ`)
  and repaired `T_n(x, y)` (Eq. (2), over `MvPolynomial (Fin 2) ℕ` and `MvPolynomial (Fin 2) ℚ`)
  for `n ≥ 2`, together with compiling counterexample witnesses for the `n = 1` boundary and the
  `k = 0 ∨ ℓ = 0` boundary terms omitted in printed Eq. (2).
- **Corollary 2.6**: simultaneous-avoidance counts `H_{n, 0, 0} = 0` (`n ≥ 2`) for `innerX1 1` and
  `innerX1 5`, yielding `T_{n, 0, 0} = 2 (n - 1)!` (`n ≥ 2`) and pair Wilf-equivalence across all
  thirty-six pairs `{X^(1)_1..18, Y^(1)_1..18}`.
- Unified Section 2 joint-equidistribution theorems covering all forty-four pairs
  `{X^(1)_1..22, Y^(1)_1..22}`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Theorem 2.4 (`coro-pairs-17-36`): `{X^(1)_9..18, Y^(1)_9..18}` joint distribution -/

/-- The twenty-shading family `{X^(1)_9..18, Y^(1)_9..18}` of Theorem 2.4. -/
def shadingsX1Y1NineToEighteen : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 9 18).image shadingX1 ∪ (Finset.Icc 9 18).image shadingY1

theorem shadingsX1Y1NineToEighteen_def :
    shadingsX1Y1NineToEighteen =
      (Finset.Icc 9 18).image shadingX1 ∪ (Finset.Icc 9 18).image shadingY1 := by rfl

@[simp] theorem mem_shadingsX1Y1NineToEighteen {R : Finset (ℕ × ℕ)} :
    R ∈ shadingsX1Y1NineToEighteen ↔
      (∃ j, 9 ≤ j ∧ j ≤ 18 ∧ shadingX1 j = R) ∨
        (∃ j, 9 ≤ j ∧ j ≤ 18 ∧ shadingY1 j = R) := by
  simp [shadingsX1Y1NineToEighteen, Finset.mem_Icc, and_assoc]

private lemma sameJointDistribution12And21_thirteen_nine :
    SameJointDistribution12And21 (innerX1 13) (innerX1 9) := by
  rw [sameJointDistribution12And21_iff, sameJointDist_def]
  intro n k ℓ
  cases n with
  | zero => simp [jointMeshCount_zero]
  | succ m =>
    rw [← cardH_def, ← cardH_def, cardH_succ_innerX1_thirteen, cardH_succ_innerX1_nine]

private lemma sameJointDistribution12And21_seventeen_nine :
    SameJointDistribution12And21 (innerX1 17) (innerX1 9) := by
  rw [sameJointDistribution12And21_iff, sameJointDist_def]
  intro n k ℓ
  cases n with
  | zero => simp [jointMeshCount_zero]
  | succ m =>
    rw [← cardH_def, ← cardH_def, cardH_succ_innerX1_seventeen, cardH_succ_innerX1_nine]

/-- **Theorem 2.4 (`coro-pairs-17-36`)**, `X^(1)_9..18` shared joint distribution. -/
theorem sameJointDistribution_shadingX1_nine_to_eighteen {j : ℕ} (hj9 : 9 ≤ j) (hj18 : j ≤ 18) :
    SameJointDistribution123And132 (shadingX1 j) (shadingX1 9) := by
  have h13_9 : SameJointDistribution123And132 (shadingX1 13) (shadingX1 9) :=
    sameJointDistribution_liftShading_baseX1 sameJointDistribution12And21_thirteen_nine
  have h17_9 : SameJointDistribution123And132 (shadingX1 17) (shadingX1 9) :=
    sameJointDistribution_liftShading_baseX1 sameJointDistribution12And21_seventeen_nine
  match j with
  | 9 | 10 | 11 | 12 =>
    exact sameJointDistribution_table2_row3 (by simp)
  | 13 | 14 | 15 | 16 =>
    exact sameJointDistribution123And132_trans (sameJointDistribution_table2_row4 (by simp)) h13_9
  | 17 | 18 =>
    exact sameJointDistribution123And132_trans
      (sameJointDistribution_shadingX1_seventeen_eighteen_Y1 (by simp)) h17_9
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 19 => omega

/-- **Theorem 2.4 (`coro-pairs-17-36`)**, `Y^(1)_9..18` shared joint distribution. -/
theorem sameJointDistribution_shadingY1_nine_to_eighteen {j : ℕ} (hj9 : 9 ≤ j) (hj18 : j ≤ 18) :
    SameJointDistribution123And132 (shadingY1 j) (shadingX1 9) :=
  sameJointDistribution123And132_trans
    (sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 j))
    (sameJointDistribution_shadingX1_nine_to_eighteen hj9 hj18)

/-- **Theorem 2.4 (`coro-pairs-17-36`)**, shared joint distribution across all twenty pairs
`{X^(1)_9..18, Y^(1)_9..18}` relative to `X^(1)_9`. -/
theorem sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) :
    SameJointDistribution123And132 R (shadingX1 9) := by
  rw [mem_shadingsX1Y1NineToEighteen] at hR
  rcases hR with ⟨j, hj9, hj18, rfl⟩ | ⟨j, hj9, hj18, rfl⟩
  · exact sameJointDistribution_shadingX1_nine_to_eighteen hj9 hj18
  · exact sameJointDistribution_shadingY1_nine_to_eighteen hj9 hj18

/-- Pairwise shared joint distribution for any `R₁, R₂ ∈ {X^(1)_9..18, Y^(1)_9..18}`. -/
theorem sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1_pair {R₁ R₂ : Finset (ℕ × ℕ)}
    (hR₁ : R₁ ∈ shadingsX1Y1NineToEighteen) (hR₂ : R₂ ∈ shadingsX1Y1NineToEighteen) :
    SameJointDistribution123And132 R₁ R₂ :=
  sameJointDistribution123And132_trans
    (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR₁)
    (sameJointDistribution123And132_symm
      (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR₂))

/-! ### Closed-form count Eq. (1) and polynomial Eq. (2) for `{X^(1)_9..18, Y^(1)_9..18}` -/

private lemma cardH_zero_eq (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    cardH 0 S k ℓ = if k = 0 ∧ ℓ = 0 then 1 else 0 := by
  rw [cardH_def, jointMeshCount_zero]

private lemma cardH_one_eq (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    cardH 1 S k ℓ = if k = 0 ∧ ℓ = 0 then 1 else 0 := by
  rw [cardH_def, jointMeshCount_def]
  have hsz12 : 1 < (pat12 S).pattern.size := by rw [pattern_pat12]; decide
  have hsz21 : 1 < (pat21 S).pattern.size := by rw [pattern_pat21]; decide
  have hcongr : (Finset.univ.filter fun ω : Equiv.Perm (Fin 1) ↦
      ω.meshCount (pat12 S) = k ∧ ω.meshCount (pat21 S) = ℓ) =
      if k = 0 ∧ ℓ = 0 then Finset.univ else ∅ := by
    ext ω
    rw [Finset.mem_filter, ω.meshCount_eq_zero_of_lt (pat12 S) hsz12,
      ω.meshCount_eq_zero_of_lt (pat21 S) hsz21]
    by_cases h : k = 0 ∧ ℓ = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h, eq_comm]
  rw [hcongr]
  split_ifs <;> simp

private lemma range_split_zero_one_Icc {m : ℕ} (hm : 1 ≤ m) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ i ∈ Finset.range (m + 1), f i = f 0 + f 1 + ∑ i ∈ Finset.Icc 2 m, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 (d + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hIcc
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hIcc
    omega
  have hunion : Finset.range (d + 1 + 1) = Finset.range 2 ∪ Finset.Icc 2 (d + 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one]

private lemma cardT_eq_of_sameJointDistribution {R₁ R₂ : Finset (ℕ × ℕ)}
    (h : SameJointDistribution123And132 R₁ R₂) (n k ℓ : ℕ) :
    cardT n R₁ k ℓ = cardT n R₂ k ℓ := by
  rw [cardT_def, cardT_def]
  exact (sameJointDist_def _ _ _ _).mp ((sameJointDistribution123And132_iff R₁ R₂).mp h) n k ℓ

private lemma polyT_eq_of_sameJointDistribution {R₁ R₂ : Finset (ℕ × ℕ)}
    (h : SameJointDistribution123And132 R₁ R₂) (n : ℕ) :
    polyT n R₁ = polyT n R₂ := by
  rw [polyT_def, polyT_def]
  exact (sameJointDist_iff_jointDistPoly_eq _ _ _ _).mp
    ((sameJointDistribution123And132_iff R₁ R₂).mp h) n

/-- **Theorem 2.4, Eq. (1) (`recur-pair 8-17`), `k = ℓ = 0` branch**: for `n ≥ 2` and any
`R ∈ {X^(1)_9..18, Y^(1)_9..18}`, `T_{n, 0, 0} = 2 (n - 1)!`. -/
theorem cardT_shadingX1_nine_to_eighteen_zero_zero {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) :
    cardT n R 0 0 = 2 * (n - 1).factorial := by
  rw [cardT_eq_of_sameJointDistribution
    (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change cardT ((d + 1) + 1) (liftShading baseX1 (innerX1 9)) 0 0 = 2 * (d + 1).factorial
  rw [cardT_liftShading_baseX1, range_split_zero_one_Icc (by omega)]
  have h0 : (d + 1).choose 0 * (d + 1 - 0).factorial * cardH 0 (innerX1 9) 0 0 =
      (d + 1).factorial := by
    rw [cardH_zero_eq]; simp
  have h1 : (d + 1).choose 1 * (d + 1 - 1).factorial * cardH 1 (innerX1 9) 0 0 =
      (d + 1).factorial := by
    rw [cardH_one_eq]; simp [← Nat.factorial_succ]
  have hrest : ∑ i ∈ Finset.Icc 2 (d + 1),
      (d + 1).choose i * (d + 1 - i).factorial * cardH i (innerX1 9) 0 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi2
    rw [cardH_innerX1_lemma_2_5 (by simp) (by omega) 0 0]
    simp [Nat.stirlingFirst_succ_zero]
  rw [h0, h1, hrest, add_zero, two_mul]

/-- **Theorem 2.4, Eq. (1) (`recur-pair 8-17`), `ℕ` form for `k ≠ 0 ∨ ℓ ≠ 0`**: exact natural
number expansion of `T_{n, k, ℓ}` for `n ≥ 2` and `R ∈ {X^(1)_9..18, Y^(1)_9..18}`. -/
theorem cardT_shadingX1_nine_to_eighteen_nat {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) {k ℓ : ℕ}
    (hkl : k ≠ 0 ∨ ℓ ≠ 0) :
    cardT n R k ℓ =
      ∑ i ∈ Finset.Icc 2 (n - 1),
        (n - 1).choose i * (n - 1 - i).factorial *
          ((k + ℓ).choose k * (i - 1).stirlingFirst (k + ℓ)) := by
  rw [cardT_eq_of_sameJointDistribution
    (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnot00 : ¬ (k = 0 ∧ ℓ = 0) := by tauto
  have hsub : d + 2 - 1 = d + 1 := rfl
  rw [hsub]
  change cardT ((d + 1) + 1) (liftShading baseX1 (innerX1 9)) k ℓ = _
  rw [cardT_liftShading_baseX1, range_split_zero_one_Icc (by omega), cardH_zero_eq, cardH_one_eq]
  simp only [hnot00, ↓reduceIte, mul_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hi).1
  rw [cardH_innerX1_lemma_2_5 (by simp) hi1 k ℓ]

private lemma choose_mul_sub_factorial_cast_rat {m i : ℕ} (hi : i ≤ m) :
    ((m.choose i * (m - i).factorial : ℕ) : ℚ) = (m.factorial : ℚ) / (i.factorial : ℚ) := by
  have hifac : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [eq_div_iff hifac]
  norm_cast
  calc
    m.choose i * (m - i).factorial * i.factorial =
        m.choose i * i.factorial * (m - i).factorial := by ring
    _ = m.factorial := Nat.choose_mul_factorial_mul_factorial hi

/-- **Theorem 2.4, Eq. (1) (`recur-pair 8-17`), `ℚ` division form for `k ≠ 0 ∨ ℓ ≠ 0`**. -/
theorem cardT_shadingX1_nine_to_eighteen_rat {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) {k ℓ : ℕ}
    (hkl : k ≠ 0 ∨ ℓ ≠ 0) :
    (cardT n R k ℓ : ℚ) =
      ((n - 1).factorial : ℚ) * ((k + ℓ).choose k : ℚ) *
        ∑ i ∈ Finset.Icc 2 (n - 1),
          ((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ) := by
  rw [cardT_shadingX1_nine_to_eighteen_nat hR hn hkl, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
  push_cast
  have hchoose := choose_mul_sub_factorial_cast_rat him
  push_cast at hchoose
  calc
    ((n - 1).choose i : ℚ) * ((n - 1 - i).factorial : ℚ) *
        (((k + ℓ).choose k : ℚ) * ((i - 1).stirlingFirst (k + ℓ) : ℚ)) =
      (((n - 1).choose i : ℚ) * ((n - 1 - i).factorial : ℚ)) *
        ((k + ℓ).choose k : ℚ) * ((i - 1).stirlingFirst (k + ℓ) : ℚ) := by ring
    _ = ((n - 1).factorial : ℚ) / (i.factorial : ℚ) *
        ((k + ℓ).choose k : ℚ) * ((i - 1).stirlingFirst (k + ℓ) : ℚ) := by rw [hchoose]
    _ = ((n - 1).factorial : ℚ) * ((k + ℓ).choose k : ℚ) *
        (((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ)) := by ring

/-- **Theorem 2.4, Eq. (1) (`recur-pair 8-17`), full piecewise `ℚ` formula** (`n ≥ 2`). -/
theorem cardT_shadingX1_nine_to_eighteen {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) (k ℓ : ℕ) :
    (cardT n R k ℓ : ℚ) =
      if k = 0 ∧ ℓ = 0 then 2 * ((n - 1).factorial : ℚ)
      else ((n - 1).factorial : ℚ) * ((k + ℓ).choose k : ℚ) *
        ∑ i ∈ Finset.Icc 2 (n - 1),
          ((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ) := by
  by_cases h00 : k = 0 ∧ ℓ = 0
  · rcases h00 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, cardT_shadingX1_nine_to_eighteen_zero_zero hR hn,
      Nat.cast_mul, Nat.cast_ofNat]
  · simp only [h00, ↓reduceIte]
    exact cardT_shadingX1_nine_to_eighteen_rat hR hn (by tauto)

/-- Decomposition `T_n(x, y) = 2 (n - 1)! + ∑_{i=2}^{n-1} C(n-1, i) (n-1-i)! H_i(x, y)`
(`mesh_pattern_123_132-antipodal-r2.tex` line 578) for `n ≥ 2`. -/
theorem polyT_shadingX1_nine_to_eighteen_eq_sum_polyH {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) :
    polyT n R =
      MvPolynomial.C (2 * (n - 1).factorial) +
        ∑ i ∈ Finset.Icc 2 (n - 1),
          MvPolynomial.C ((n - 1).choose i * (n - 1 - i).factorial) * polyH i (innerX1 9) := by
  rw [polyT_eq_of_sameJointDistribution
    (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : d + 2 - 1 = d + 1 := rfl
  rw [hsub]
  change polyT ((d + 1) + 1) (liftShading baseX1 (innerX1 9)) = _
  rw [polyT_liftShading_baseX1, range_split_zero_one_Icc (by omega)]
  have hH0 : polyH 0 (innerX1 9) = 1 := by simp [polyH_def, jointDistPoly_def]
  have hH1 : polyH 1 (innerX1 9) = 1 := by
    have := polyH_innerX1_lemma_2_5 (S := innerX1 9) (by simp) (n := 1) le_rfl
    simpa using this
  have h01 : MvPolynomial.C ((d + 1).choose 0 * (d + 1 - 0).factorial) * polyH 0 (innerX1 9) +
      MvPolynomial.C ((d + 1).choose 1 * (d + 1 - 1).factorial) * polyH 1 (innerX1 9) =
      MvPolynomial.C (2 * (d + 1).factorial) := by
    rw [hH0, hH1, mul_one, mul_one, ← map_add]
    congr 1
    simp [← Nat.factorial_succ, two_mul]
  rw [h01]

private lemma meshOccCount_pat123_pat132_lt_of_nine {m : ℕ}
    (ω : Equiv.Perm (Fin (m + 1))) :
    ω.meshCount (pat123 (shadingX1 9)) ≤ m ∧
      ω.meshCount (pat132 (shadingX1 9)) ≤ m := by
  obtain ⟨⟨⟨r, hrlt⟩, D, σD, σC⟩, rfl⟩ := (firstSplitSigmaEquiv m).surjective ω
  have hr : r ≤ m := Nat.lt_succ_iff.mp hrlt
  rw [firstSplitSigmaEquiv_apply]
  change (buildFirstSplit hr D σD σC).meshCount (pat123 (liftShading baseX1 (innerX1 9))) ≤ m ∧
    (buildFirstSplit hr D σD σC).meshCount (pat132 (liftShading baseX1 (innerX1 9))) ≤ m
  rw [meshOccCount_pat123_buildFirstSplit, meshOccCount_pat132_buildFirstSplit]
  cases r with
  | zero =>
    change Equiv.Perm (Fin 0) at σD
    have h0_12 : σD.meshCount (pat12 (innerX1 9)) = 0 :=
      σD.meshCount_eq_zero_of_lt (pat12 (innerX1 9)) (by rw [pattern_pat12]; decide)
    have h0_21 : σD.meshCount (pat21 (innerX1 9)) = 0 :=
      σD.meshCount_eq_zero_of_lt (pat21 (innerX1 9)) (by rw [pattern_pat21]; decide)
    rw [h0_12, h0_21]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ r' =>
    change Equiv.Perm (Fin (r' + 1)) at σD
    let k := σD.meshCount (pat12 (innerX1 9))
    let ℓ := σD.meshCount (pat21 (innerX1 9))
    have hpos : 0 < cardH (r' + 1) (innerX1 9) k ℓ := by
      rw [← card_setH]; exact Finset.card_pos.mpr ⟨σD, mem_setH.mpr ⟨rfl, rfl⟩⟩
    rw [cardH_succ_innerX1_nine] at hpos
    have hkl : k + ℓ ≤ r' := by
      by_contra hgt
      rw [Nat.stirlingFirst_eq_zero_of_lt (not_le.mp hgt), mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨by omega, by omega⟩

/-- **Theorem 2.4, repaired Eq. (2) (`genera-pair 8 17`) over `MvPolynomial (Fin 2) ℕ`** (`n ≥ 2`),
retaining the `k = 0, ℓ ≥ 1` and `k ≥ 1, ℓ = 0` boundary terms (`¬ (k = 0 ∧ ℓ = 0)`). -/
theorem polyT_shadingX1_nine_to_eighteen_nat {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) :
    polyT n R =
      ∑ k ∈ Finset.range n, ∑ ℓ ∈ Finset.range n,
        (if ¬ (k = 0 ∧ ℓ = 0) then
          MvPolynomial.C (∑ i ∈ Finset.Icc 2 (n - 1),
            (n - 1).choose i * (n - 1 - i).factorial *
              ((k + ℓ).choose k * (i - 1).stirlingFirst (k + ℓ))) *
            MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ
         else 0) +
        MvPolynomial.C (2 * (n - 1).factorial) := by
  rw [polyT_eq_of_sameJointDistribution
    (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h9mem : shadingX1 9 ∈ shadingsX1Y1NineToEighteen :=
    mem_shadingsX1Y1NineToEighteen.mpr (Or.inl ⟨9, le_rfl, by decide, rfl⟩)
  rw [polyT_def, jointDistPoly_eq_sum_bounds (d + 2) (pat123 (shadingX1 9))
    (pat132 (shadingX1 9)) (d + 1) (d + 1)
    (fun ω ↦ (meshOccCount_pat123_pat132_lt_of_nine ω).1)
    (fun ω ↦ (meshOccCount_pat123_pat132_lt_of_nine ω).2)]
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
  simp only [and_self, not_true_eq_false, ↓reduceIte, add_zero]
  have h00 : ((jointMeshCount (d + 2) (pat123 (shadingX1 9)) (pat132 (shadingX1 9))
      0 0 : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 =
      MvPolynomial.C (2 * (d + 2 - 1).factorial) := by
    rw [← cardT_def, cardT_shadingX1_nine_to_eighteen_zero_zero h9mem (by omega), pow_zero,
      pow_zero, mul_one, mul_one, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  rw [h00]
  have hrow0 : ∑ ℓ ∈ Finset.range (d + 1),
      ((jointMeshCount (d + 2) (pat123 (shadingX1 9)) (pat132 (shadingX1 9))
        0 (ℓ + 1) : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 ^ 0 *
        MvPolynomial.X 1 ^ (ℓ + 1) =
      ∑ ℓ ∈ Finset.range (d + 1),
        (if ¬ ((0 : ℕ) = 0 ∧ ℓ + 1 = 0) then
          MvPolynomial.C (∑ i ∈ Finset.Icc 2 (d + 2 - 1),
            (d + 2 - 1).choose i * (d + 2 - 1 - i).factorial *
              ((0 + (ℓ + 1)).choose 0 * (i - 1).stirlingFirst (0 + (ℓ + 1)))) *
            MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ (ℓ + 1)
         else 0) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hkl : (0 : ℕ) ≠ 0 ∨ ℓ + 1 ≠ 0 := Or.inr (Nat.succ_ne_zero ℓ)
    have hn00 : ¬ ((0 : ℕ) = 0 ∧ ℓ + 1 = 0) := by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn00 h, ← cardT_def,
      cardT_shadingX1_nine_to_eighteen_nat h9mem (by omega) hkl,
      ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  have hrest : ∑ k ∈ Finset.range (d + 1), ∑ ℓ ∈ Finset.range (d + 2),
      ((jointMeshCount (d + 2) (pat123 (shadingX1 9)) (pat132 (shadingX1 9))
        (k + 1) ℓ : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 ^ (k + 1) *
        MvPolynomial.X 1 ^ ℓ =
      ∑ k ∈ Finset.range (d + 1), ∑ ℓ ∈ Finset.range (d + 2),
        (if ¬ (k + 1 = 0 ∧ ℓ = 0) then
          MvPolynomial.C (∑ i ∈ Finset.Icc 2 (d + 2 - 1),
            (d + 2 - 1).choose i * (d + 2 - 1 - i).factorial *
              ((k + 1 + ℓ).choose (k + 1) * (i - 1).stirlingFirst (k + 1 + ℓ))) *
            MvPolynomial.X 0 ^ (k + 1) * MvPolynomial.X 1 ^ ℓ
         else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hkl : k + 1 ≠ 0 ∨ ℓ ≠ 0 := Or.inl (Nat.succ_ne_zero k)
    have hn00 : ¬ (k + 1 = 0 ∧ ℓ = 0) := by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn00 h, ← cardT_def,
      cardT_shadingX1_nine_to_eighteen_nat h9mem (by omega) hkl,
      ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  rw [hrow0, hrest]
  ac_rfl

/-- **Theorem 2.4, repaired Eq. (2) (`genera-pair 8 17`) over `MvPolynomial (Fin 2) ℚ`** (`n ≥ 2`),
summing over `k, ℓ ∈ Finset.range n` with `¬ (k = 0 ∧ ℓ = 0)`. -/
theorem polyT_shadingX1_nine_to_eighteen {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.map (algebraMap ℕ ℚ) (polyT n R) =
      MvPolynomial.C ((n - 1).factorial : ℚ) *
        (∑ k ∈ Finset.range n, ∑ ℓ ∈ Finset.range n,
          if ¬ (k = 0 ∧ ℓ = 0) then
            MvPolynomial.C (((k + ℓ).choose k : ℚ) *
              ∑ i ∈ Finset.Icc 2 (n - 1),
                ((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ)) *
              MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ
          else 0) +
        MvPolynomial.C (2 * ((n - 1).factorial : ℚ)) := by
  rw [polyT_shadingX1_nine_to_eighteen_nat hR hn, map_add, map_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h00 : k = 0 ∧ ℓ = 0
    · simp [h00]
    · simp only [h00, not_false_eq_true, ↓reduceIte, map_mul, map_pow, MvPolynomial.map_C,
        MvPolynomial.map_X]
      change MvPolynomial.C ((∑ i ∈ Finset.Icc 2 (n - 1),
          (n - 1).choose i * (n - 1 - i).factorial *
            ((k + ℓ).choose k * (i - 1).stirlingFirst (k + ℓ)) : ℕ) : ℚ) *
          MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ = _
      have hcoef : ((∑ i ∈ Finset.Icc 2 (n - 1),
          (n - 1).choose i * (n - 1 - i).factorial *
            ((k + ℓ).choose k * (i - 1).stirlingFirst (k + ℓ)) : ℕ) : ℚ) =
          ((n - 1).factorial : ℚ) * (((k + ℓ).choose k : ℚ) *
            ∑ i ∈ Finset.Icc 2 (n - 1),
              ((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ)) := by
        rw [← cardT_shadingX1_nine_to_eighteen_nat hR hn (by tauto),
          cardT_shadingX1_nine_to_eighteen_rat hR hn (by tauto), mul_assoc]
      rw [hcoef, map_mul, map_mul]
      ring
  · rw [MvPolynomial.map_C]
    congr 1
    simp

/-! ### Source-errata counterexamples for Eq. (1) (`n = 1`) and printed Eq. (2) (`n = 3`) -/

/-- Counterexample witness at `n = 1` for Eq. (1): `T_{1, 0, 0} = 1`, whereas `2 (1 - 1)! = 2`,
confirming that the hypothesis `n ≥ 2` is necessary in Theorem 2.4. -/
theorem cardT_one_shadingX1_nine_ne_two_mul_factorial :
    cardT 1 (shadingX1 9) 0 0 = 1 ∧ 2 * (1 - 1).factorial = 2 := by
  refine ⟨?_, by decide⟩
  rw [cardT_def]
  decide

/-- At `n = 3`, `(polyT 3 (shadingX1 9)).coeff (Finsupp.single 0 1) = 1` (`x^1 y^0` term from the
identity permutation `123`), whereas the literal `k ∈ [1, 2], ℓ ∈ [1, 2]` polynomial sum printed in
Eq. (2) (`mesh_pattern_123_132-antipodal-r2.tex` line 515) has coefficient `0` at `x^1 y^0`. -/
theorem polyT_three_shadingX1_nine_ne_printed_eq2 :
    (polyT 3 (shadingX1 9)).coeff (Finsupp.single (0 : Fin 2) 1) = 1 ∧
      (MvPolynomial.C ((2 : ℕ).factorial : ℚ) *
          (∑ k ∈ Finset.Icc 1 2, ∑ ℓ ∈ Finset.Icc 1 2,
            MvPolynomial.C (((k + ℓ).choose k : ℚ) *
              ∑ i ∈ Finset.Icc 2 2,
                ((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ)) *
              MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ ℓ) +
          MvPolynomial.C (2 * ((2 : ℕ).factorial : ℚ))).coeff (Finsupp.single 0 1) = 0 := by
  constructor
  · have hsingle : Finsupp.single (0 : Fin 2) 1 =
        Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 0 := by simp
    rw [hsingle, polyT_def, coeff_jointDistPoly]
    decide
  · have hsum_zero : (∑ k ∈ Finset.Icc 1 2, ∑ ℓ ∈ Finset.Icc 1 2,
        MvPolynomial.C (((k + ℓ).choose k : ℚ) *
          ∑ i ∈ Finset.Icc 2 2,
            ((i - 1).stirlingFirst (k + ℓ) : ℚ) / (i.factorial : ℚ)) *
          MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ ℓ :
          MvPolynomial (Fin 2) ℚ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hst : (2 - 1).stirlingFirst (k + ℓ) = 0 :=
        Nat.stirlingFirst_eq_zero_of_lt (by omega)
      simp [hst]
    rw [hsum_zero, mul_zero, zero_add, MvPolynomial.coeff_C]
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0
      simp at this
    simp [hne]

/-! ### Corollary 2.6: Pair Wilf-equivalence of `{X^(1)_1..18, Y^(1)_1..18}` -/

/-- For `n ≥ 2`, every `n`-permutation contains at least one occurrence of `(12, innerX1 1)` or
`(21, innerX1 1)`, so `H_{n, 0, 0} = 0` (`mesh_pattern_123_132-antipodal-r2.tex` lines 593–597). -/
theorem cardH_innerX1_one_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    cardH n (innerX1 1) 0 0 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← card_setH, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_setH, meshOccCount_pat12_eq_card, meshOccCount_pat21_eq_card,
    Finset.card_eq_zero, Finset.card_eq_zero] at hσ
  by_cases hlt : (σ 0).val + 1 < d + 2
  · let y : Fin (d + 2) := ⟨(σ 0).val + 1, hlt⟩
    have hyval : y.val = (σ 0).val + 1 := rfl
    let v : Fin (d + 2) := σ.symm y
    have hσv : σ v = y := σ.apply_symm_apply y
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrArg Fin.val (h ▸ hσv)
      omega
    have h0v : (0 : Fin (d + 2)) < v := Fin.pos_of_ne_zero hv_ne
    have hπ0v : σ 0 < σ v := Fin.lt_def.mpr (by rw [hσv]; omega)
    have hocc : IsOcc12 (innerX1 1) σ 0 v := by
      rw [isOcc12_def]
      refine ⟨h0v, hπ0v, fun t ht0 htv ↦ ?_⟩
      rw [boxCoord_pair σ h0v, min_eq_left hπ0v.le, max_eq_right hπ0v.le]
      simp only [not_le_of_gt (Fin.pos_of_ne_zero ht0), ↓reduceIte]
      by_cases hle0 : σ t ≤ σ 0
      · simp only [hle0, ↓reduceIte]; split_ifs <;> decide
      · have hnle : ¬ (σ t ≤ σ v) := by
          have _htgt : (σ 0).val < (σ t).val := not_le.mp hle0
          have htne : (σ t).val ≠ (σ v).val := fun h ↦ htv (σ.injective (Fin.ext h))
          rw [Fin.le_def, hσv]; omega
        simp only [hle0, hnle, ↓reduceIte]; split_ifs <;> decide
    exact Finset.notMem_empty (0, v) (hσ.1 ▸ mem_occ12Finset.mpr hocc)
  · have htop : (σ 0).val = d + 1 := by have := (σ 0).isLt; omega
    let y : Fin (d + 2) := ⟨d, by omega⟩
    have hyval : y.val = d := rfl
    let v : Fin (d + 2) := σ.symm y
    have hσv : σ v = y := σ.apply_symm_apply y
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrArg Fin.val (h ▸ hσv)
      omega
    have h0v : (0 : Fin (d + 2)) < v := Fin.pos_of_ne_zero hv_ne
    have hπv0 : σ v < σ 0 := Fin.lt_def.mpr (by rw [hσv, htop]; omega)
    have hocc : IsOcc21 (innerX1 1) σ 0 v := by
      rw [isOcc21_def]
      refine ⟨h0v, hπv0, fun t ht0 _ ↦ ?_⟩
      rw [boxCoord_pair σ h0v, min_eq_right hπv0.le, max_eq_left hπv0.le]
      simp only [not_le_of_gt (Fin.pos_of_ne_zero ht0), ↓reduceIte]
      by_cases hlev : σ t ≤ σ v
      · simp only [hlev, ↓reduceIte]; split_ifs <;> decide
      · exfalso
        have htgt : (σ v).val < (σ t).val := not_le.mp hlev
        have htne : (σ t).val ≠ (σ 0).val := fun h ↦ ht0 (σ.injective (Fin.ext h))
        have htislt := (σ t).isLt
        rw [hσv] at htgt; omega
    exact Finset.notMem_empty (0, v) (hσ.2 ▸ mem_occ21Finset.mpr hocc)

/-- For `n ≥ 2`, the positions of values `0` and `1` always form an occurrence of `(12, innerX1 5)`
or `(21, innerX1 5)`, so `H_{n, 0, 0} = 0` (`mesh_pattern_123_132-antipodal-r2.tex` line 598). -/
theorem cardH_innerX1_five_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    cardH n (innerX1 5) 0 0 = 0 := by
  rw [← card_setH, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_setH, meshOccCount_pat12_eq_card, meshOccCount_pat21_eq_card,
    Finset.card_eq_zero, Finset.card_eq_zero] at hσ
  let y₀ : Fin n := ⟨0, by omega⟩
  let y₁ : Fin n := ⟨1, by omega⟩
  let p₀ : Fin n := σ.symm y₀
  let p₁ : Fin n := σ.symm y₁
  have hp0 : σ p₀ = y₀ := σ.apply_symm_apply y₀
  have hp1 : σ p₁ = y₁ := σ.apply_symm_apply y₁
  have hpne : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg Fin.val ((hp0.symm.trans (congrArg σ h)).trans hp1)
    dsimp [y₀, y₁] at this; omega
  have hno_intruder : ∀ u v : Fin n, ({u, v} : Finset (Fin n)) = {p₀, p₁} → u < v →
      ∀ t : Fin n, t ≠ u → t ≠ v → boxCoord {u, v} σ t ∉ innerX1 5 := by
    intro u v hset huv t htu htv
    have htp0 : t ≠ p₀ := fun h ↦ by
      have : p₀ ∈ ({u, v} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with hp | hp
      · exact htu (h.trans hp)
      · exact htv (h.trans (Finset.mem_singleton.mp hp))
    have htp1 : t ≠ p₁ := fun h ↦ by
      have : p₁ ∈ ({u, v} : Finset (Fin n)) :=
        hset ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      rcases Finset.mem_insert.mp this with hp | hp
      · exact htu (h.trans hp)
      · exact htv (h.trans (Finset.mem_singleton.mp hp))
    have ht0 : (σ t).val ≠ 0 := fun h ↦ htp0 (σ.injective (Fin.ext (h.trans (by simp [hp0, y₀]))))
    have ht1 : (σ t).val ≠ 1 := fun h ↦ htp1 (σ.injective (Fin.ext (h.trans (by simp [hp1, y₁]))))
    have hmax_le : (max (σ u) (σ v)).val ≤ 1 := by
      have hu : u ∈ ({p₀, p₁} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
      have hv : v ∈ ({p₀, p₁} : Finset (Fin n)) :=
        hset ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      have hu1 : (σ u).val ≤ 1 := by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp [hp0, y₀]
        · rw [Finset.mem_singleton.mp hu']; simp [hp1, y₁]
      have hv1 : (σ v).val ≤ 1 := by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [hp0, y₀]
        · rw [Finset.mem_singleton.mp hv']; simp [hp1, y₁]
      exact max_le hu1 hv1
    have hnmax : ¬ (σ t ≤ max (σ u) (σ v)) := by rw [Fin.le_def]; omega
    have hnmin : ¬ (σ t ≤ min (σ u) (σ v)) := fun h ↦ hnmax (h.trans min_le_max)
    rw [boxCoord_pair σ huv]
    simp only [hnmin, hnmax, ↓reduceIte]
    split_ifs <;> decide
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have hocc : IsOcc12 (innerX1 5) σ p₀ p₁ :=
      (isOcc12_def _ _ _ _).mpr ⟨hlt, Fin.lt_def.mpr (by simp [hp0, hp1, y₀, y₁]),
        hno_intruder p₀ p₁ rfl hlt⟩
    exact Finset.notMem_empty (p₀, p₁) (hσ.1 ▸ mem_occ12Finset.mpr hocc)
  · have hocc : IsOcc21 (innerX1 5) σ p₁ p₀ :=
      (isOcc21_def _ _ _ _).mpr ⟨hgt, Fin.lt_def.mpr (by simp [hp0, hp1, y₀, y₁]),
        hno_intruder p₁ p₀ (Finset.pair_comm p₁ p₀) hgt⟩
    exact Finset.notMem_empty (p₁, p₀) (hσ.2 ▸ mem_occ21Finset.mpr hocc)

private lemma cardT_liftShading_baseX1_zero_zero_of_cardH_eq_zero {S : Finset (ℕ × ℕ)}
    (hS : ∀ i : ℕ, 2 ≤ i → cardH i S 0 0 = 0) (n : ℕ) :
    cardT n (liftShading baseX1 S) 0 0 = cardT n (shadingX1 9) 0 0 := by
  cases n with
  | zero =>
    rw [cardT_def, cardT_def, jointMeshCount_zero, jointMeshCount_zero]
  | succ m =>
    change cardT (m + 1) (liftShading baseX1 S) 0 0 =
      cardT (m + 1) (liftShading baseX1 (innerX1 9)) 0 0
    rw [cardT_liftShading_baseX1, cardT_liftShading_baseX1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    match i with
    | 0 => rw [cardH_zero_eq, cardH_zero_eq]
    | 1 => rw [cardH_one_eq, cardH_one_eq]
    | d + 2 =>
      rw [hS (d + 2) (by omega), cardH_succ_innerX1_nine (d + 1) 0 0,
        Nat.stirlingFirst_succ_zero, mul_zero, mul_zero, mul_zero]

theorem cardT_shadingX1_one_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    cardT n (shadingX1 1) 0 0 = 2 * (n - 1).factorial := by
  have h9mem : shadingX1 9 ∈ shadingsX1Y1NineToEighteen :=
    mem_shadingsX1Y1NineToEighteen.mpr (Or.inl ⟨9, le_rfl, by decide, rfl⟩)
  rw [← cardT_shadingX1_nine_to_eighteen_zero_zero h9mem hn]
  exact cardT_liftShading_baseX1_zero_zero_of_cardH_eq_zero
    (fun _ hi ↦ cardH_innerX1_one_zero_zero hi) n

theorem cardT_shadingX1_five_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    cardT n (shadingX1 5) 0 0 = 2 * (n - 1).factorial := by
  have h9mem : shadingX1 9 ∈ shadingsX1Y1NineToEighteen :=
    mem_shadingsX1Y1NineToEighteen.mpr (Or.inl ⟨9, le_rfl, by decide, rfl⟩)
  rw [← cardT_shadingX1_nine_to_eighteen_zero_zero h9mem hn]
  exact cardT_liftShading_baseX1_zero_zero_of_cardH_eq_zero
    (fun _ hi ↦ cardH_innerX1_five_zero_zero hi) n

/-- The thirty-six-shading family `{X^(1)_1..18, Y^(1)_1..18}` of Corollary 2.6. -/
def shadingsX1Y1OneToEighteen : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 1 18).image shadingX1 ∪ (Finset.Icc 1 18).image shadingY1

theorem shadingsX1Y1OneToEighteen_def :
    shadingsX1Y1OneToEighteen =
      (Finset.Icc 1 18).image shadingX1 ∪ (Finset.Icc 1 18).image shadingY1 := by rfl

@[simp] theorem mem_shadingsX1Y1OneToEighteen {R : Finset (ℕ × ℕ)} :
    R ∈ shadingsX1Y1OneToEighteen ↔
      (∃ j, 1 ≤ j ∧ j ≤ 18 ∧ shadingX1 j = R) ∨
        (∃ j, 1 ≤ j ∧ j ≤ 18 ∧ shadingY1 j = R) := by
  simp [shadingsX1Y1OneToEighteen, Finset.mem_Icc, and_assoc]

private lemma isPairWilfEquivalent_of_mem_one_to_eighteen {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1OneToEighteen) :
    IsPairWilfEquivalent123And132 R (shadingX1 9) := by
  have h1_9 : IsPairWilfEquivalent123And132 (shadingX1 1) (shadingX1 9) :=
    (isPairWilfEquivalent123And132_iff _ _).mpr
      (cardT_liftShading_baseX1_zero_zero_of_cardH_eq_zero
        (fun _ hi ↦ cardH_innerX1_one_zero_zero hi))
  have h5_9 : IsPairWilfEquivalent123And132 (shadingX1 5) (shadingX1 9) :=
    (isPairWilfEquivalent123And132_iff _ _).mpr
      (cardT_liftShading_baseX1_zero_zero_of_cardH_eq_zero
        (fun _ hi ↦ cardH_innerX1_five_zero_zero hi))
  have trans_wilf : ∀ {A B C : Finset (ℕ × ℕ)},
      IsPairWilfEquivalent123And132 A B → IsPairWilfEquivalent123And132 B C →
        IsPairWilfEquivalent123And132 A C := fun hAB hBC ↦ by
    rw [isPairWilfEquivalent123And132_iff] at hAB hBC ⊢
    exact fun n ↦ (hAB n).trans (hBC n)
  rw [mem_shadingsX1Y1OneToEighteen] at hR
  rcases hR with ⟨j, hj1, hj18, rfl⟩ | ⟨j, hj1, hj18, rfl⟩
  · by_cases hj4 : j ≤ 4
    · have hrow1 : SameJointDistribution123And132 (shadingX1 j) (shadingX1 1) := by
        match j with
        | 1 | 2 | 3 | 4 => exact sameJointDistribution_table2_row1 (by simp)
        | 0 | _ + 5 => omega
      exact trans_wilf (IsPairWilfEquivalent123And132.of_sameJointDistribution hrow1) h1_9
    · by_cases hj8 : j ≤ 8
      · have hrow2 : SameJointDistribution123And132 (shadingX1 j) (shadingX1 5) := by
          match j with
          | 5 | 6 | 7 | 8 => exact sameJointDistribution_table2_row2 (by simp)
          | 0 | 1 | 2 | 3 | 4 | _ + 9 => omega
        exact trans_wilf (IsPairWilfEquivalent123And132.of_sameJointDistribution hrow2) h5_9
      · exact IsPairWilfEquivalent123And132.of_sameJointDistribution
          (sameJointDistribution_shadingX1_nine_to_eighteen (by omega) hj18)
  · have hYX : IsPairWilfEquivalent123And132 (shadingY1 j) (shadingX1 j) :=
      IsPairWilfEquivalent123And132.of_sameJointDistribution
        (sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 j))
    by_cases hj4 : j ≤ 4
    · have hrow1 : SameJointDistribution123And132 (shadingX1 j) (shadingX1 1) := by
        match j with
        | 1 | 2 | 3 | 4 => exact sameJointDistribution_table2_row1 (by simp)
        | 0 | _ + 5 => omega
      exact trans_wilf hYX
        (trans_wilf (IsPairWilfEquivalent123And132.of_sameJointDistribution hrow1) h1_9)
    · by_cases hj8 : j ≤ 8
      · have hrow2 : SameJointDistribution123And132 (shadingX1 j) (shadingX1 5) := by
          match j with
          | 5 | 6 | 7 | 8 => exact sameJointDistribution_table2_row2 (by simp)
          | 0 | 1 | 2 | 3 | 4 | _ + 9 => omega
        exact trans_wilf hYX
          (trans_wilf (IsPairWilfEquivalent123And132.of_sameJointDistribution hrow2) h5_9)
      · exact IsPairWilfEquivalent123And132.of_sameJointDistribution
          (sameJointDistribution_shadingY1_nine_to_eighteen (by omega) hj18)

/-- **Corollary 2.6**: every pair in `{X^(1)_1..18, Y^(1)_1..18}` satisfies
`T_{n, 0, 0} = 2 (n - 1)!` for `n ≥ 2`. -/
theorem cardT_shadingX1_one_to_eighteen_and_Y1_zero_zero {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1OneToEighteen) {n : ℕ} (hn : 2 ≤ n) :
    cardT n R 0 0 = 2 * (n - 1).factorial := by
  have hw := (isPairWilfEquivalent123And132_iff R (shadingX1 9)).mp
    (isPairWilfEquivalent_of_mem_one_to_eighteen hR) n
  have h9mem : shadingX1 9 ∈ shadingsX1Y1NineToEighteen :=
    mem_shadingsX1Y1NineToEighteen.mpr (Or.inl ⟨9, le_rfl, by decide, rfl⟩)
  exact hw.trans (cardT_shadingX1_nine_to_eighteen_zero_zero h9mem hn)

/-- **Corollary 2.6**: all thirty-six mesh-pattern pairs `{X^(1)_1..18, Y^(1)_1..18}` are
pair Wilf-equivalent. -/
theorem isPairWilfEquivalent_shadingX1_one_to_eighteen_and_Y1 {R₁ R₂ : Finset (ℕ × ℕ)}
    (hR₁ : R₁ ∈ shadingsX1Y1OneToEighteen) (hR₂ : R₂ ∈ shadingsX1Y1OneToEighteen) :
    IsPairWilfEquivalent123And132 R₁ R₂ := by
  have h₁ := (isPairWilfEquivalent123And132_iff R₁ (shadingX1 9)).mp
    (isPairWilfEquivalent_of_mem_one_to_eighteen hR₁)
  have h₂ := (isPairWilfEquivalent123And132_iff R₂ (shadingX1 9)).mp
    (isPairWilfEquivalent_of_mem_one_to_eighteen hR₂)
  exact (isPairWilfEquivalent123And132_iff R₁ R₂).mpr fun n ↦ (h₁ n).trans (h₂ n).symm

/-! ### Complete Section 2 joint-equidistribution summary (`X^(1)_1..22` and `Y^(1)_1..22`) -/

/-- All twenty-two type-`X^(1)` pairs `X^(1)_1..22` of Section 2 are jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingX1_one_to_twentytwo {j : ℕ}
    (hj1 : 1 ≤ j) (hj22 : j ≤ 22) :
    IsJointlyEquidistributed123And132 (shadingX1 j) := by
  by_cases hj16 : j ≤ 16
  · exact isJointlyEquidistributed_shadingX1_one_to_sixteen hj1 hj16
  · by_cases hj17 : j = 17
    · exact hj17 ▸ isJointlyEquidistributed_shadingX1_seventeen
    · by_cases hj18 : j = 18
      · exact hj18 ▸ isJointlyEquidistributed_shadingX1_eighteen
      · exact isJointlyEquidistributed_shadingX1_nineteen_to_twentytwo (by omega) hj22

/-- All twenty-two type-`Y^(1)` pairs `Y^(1)_1..22` of Section 2 are jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingY1_one_to_twentytwo {j : ℕ}
    (hj1 : 1 ≤ j) (hj22 : j ≤ 22) :
    IsJointlyEquidistributed123And132 (shadingY1 j) := by
  rw [← transposeShading_shadingX1, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX1_one_to_twentytwo hj1 hj22

end Papers.arxiv_2506_23148
