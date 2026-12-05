module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brooks, Mary Jenkins, Samuel
   Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson,
   "Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions",
   arXiv:2506.14966 (v1), https://arxiv.org/abs/2506.14966. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2506_14966.RadialZeroCounts
public import Papers.arxiv_2506_14966.RootOfUnityCounts

/-!
# Main Zero-Counting Theorems for Complex-Valued Harmonic Families

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
main zero-counting theorems from Brooks et al., *Using Real-Variable Techniques to Study Zeros of
Complex-Valued Harmonic Functions* (`arXiv:2506.14966v1`, Section 1 and Sections 4.3–4.4).

Combining the polar ray decomposition (`RadialZeroCounts`) with the root-of-unity parity and
half-plane ray counts (`RootOfUnityCounts`), we prove Theorems 1 and 2 for `harmonicPoly` (`k > 0`)
and `harmonicFamily` (`k < 0` and integer-exponent positive companion), together with `IsLeast` /
`IsGreatest` extremal characterizations and explicit six-branch closed forms modulo `4`. Worked
examples and six-regime concrete witnesses live in `ExamplesAndWitnesses`.

## Source correspondence

* Section 1 (`\label{theorem1}`) and Section 4.3:
  `two_mul_oddPosRayCount_eq_polyExtraZeros`, `harmonicPoly_zero_count_monotone`,
  `harmonicFamily_zero_count_monotone`, `isLeast_ncard_polyZeroSet`,
  `isGreatest_ncard_polyZeroSet`, `harmonicPoly_max_zeros_cases`.
* Section 1 (`\label{theorem2}`) and Section 4.4:
  `negExponentRayCounts_eq_laurentMin_and_Extra`, `harmonicFamily_zero_count_antitone`,
  `harmonicFamily_zero_count_antitone_of_gcd`, `isLeast_ncard_laurentZeroSet`,
  `isGreatest_ncard_laurentZeroSet`, `harmonicFamily_extremal_zeros_cases`.
-/

public section

namespace Papers.arxiv_2506_14966

/-! ### Six-branch zero-count parameter evaluations -/

/-- Evaluation of `polyExtraZeros m k` when `m % 4 = 0`. -/
@[simp] lemma polyExtraZeros_of_mod_four_eq_zero {m k : ℕ} (hm : m % 4 = 0) :
    polyExtraZeros m k = m := by simp [polyExtraZeros_def, hm]

/-- Evaluation of `polyExtraZeros m k` when `m % 4 = 1` and `k` is odd. -/
@[simp] lemma polyExtraZeros_of_mod_four_eq_one_of_odd {m k : ℕ} (hm : m % 4 = 1) (hk : Odd k) :
    polyExtraZeros m k = m - 1 := by simp [polyExtraZeros_def, hm, hk]

/-- Evaluation of `polyExtraZeros m k` when `m % 4 = 1` and `k` is even. -/
@[simp] lemma polyExtraZeros_of_mod_four_eq_one_of_even {m k : ℕ} (hm : m % 4 = 1)
    (hk : Even k) : polyExtraZeros m k = m + 1 := by
  simp [polyExtraZeros_def, hm, Nat.not_odd_iff_even.mpr hk]

/-- Evaluation of `polyExtraZeros m k` when `m % 4 = 2`. -/
@[simp] lemma polyExtraZeros_of_mod_four_eq_two {m k : ℕ} (hm : m % 4 = 2) :
    polyExtraZeros m k = m - 2 := by simp [polyExtraZeros_def, hm]

/-- Evaluation of `polyExtraZeros m k` when `m % 4 = 3` and `k` is odd. -/
@[simp] lemma polyExtraZeros_of_mod_four_eq_three_of_odd {m k : ℕ} (hm : m % 4 = 3) (hk : Odd k) :
    polyExtraZeros m k = m + 1 := by simp [polyExtraZeros_def, hm, hk]

/-- Evaluation of `polyExtraZeros m k` when `m % 4 = 3` and `k` is even. -/
@[simp] lemma polyExtraZeros_of_mod_four_eq_three_of_even {m k : ℕ} (hm : m % 4 = 3)
    (hk : Even k) : polyExtraZeros m k = m - 1 := by
  simp [polyExtraZeros_def, hm, Nat.not_odd_iff_even.mpr hk]

/-- For `2 ≤ m` and `m.Coprime k`, twice the count of odd positive-cosine rays equals
`polyExtraZeros m k`. -/
lemma two_mul_oddPosRayCount_eq_polyExtraZeros {m k : ℕ} (hm : 2 ≤ m) (hcop : m.Coprime k) :
    2 * oddPosRayCount m (k : ℤ) = polyExtraZeros m k := by
  have hcopZ : IsCoprime (m : ℤ) (k : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
  have hcases := two_mul_oddPosRayCount_cases hm hcopZ
  rcases mod_four_and_parity_cases m (k : ℤ) with
      h0 | ⟨h1, hk⟩ | ⟨h1, hk⟩ | h2 | ⟨h3, hk⟩ | ⟨h3, hk⟩
  · simp [hcases.1 h0, h0]
  · simp [hcases.2.1 h1 hk, h1, (Int.odd_natCast k).mp hk]
  · simp [hcases.2.2.1 h1 hk, h1, (Int.even_natCast k).mp hk]
  · simp [hcases.2.2.2.1 h2, h2]
  · simp [hcases.2.2.2.2.1 h3 hk, h3, (Int.odd_natCast k).mp hk]
  · simp [hcases.2.2.2.2.2 h3 hk, h3, (Int.even_natCast k).mp hk]

/-- Evaluation of `laurentMinZeros m k` when `m % 4 = 0`. -/
@[simp] lemma laurentMinZeros_of_mod_four_eq_zero {m : ℕ} {k : ℤ} (hm : m % 4 = 0) :
    laurentMinZeros m k = m + 1 := by simp [laurentMinZeros_def, hm]

/-- Evaluation of `laurentMinZeros m k` when `m % 4 = 1` and `k` is odd. -/
@[simp] lemma laurentMinZeros_of_mod_four_eq_one_of_odd {m : ℕ} {k : ℤ} (hm : m % 4 = 1)
    (hk : Odd k) : laurentMinZeros m k = m - 1 := by simp [laurentMinZeros_def, hm, hk]

/-- Evaluation of `laurentMinZeros m k` when `m % 4 = 1` and `k` is even. -/
@[simp] lemma laurentMinZeros_of_mod_four_eq_one_of_even {m : ℕ} {k : ℤ} (hm : m % 4 = 1)
    (hk : Even k) : laurentMinZeros m k = m := by
  simp [laurentMinZeros_def, hm, Int.not_odd_iff_even.mpr hk]

/-- Evaluation of `laurentMinZeros m k` when `m % 4 = 2`. -/
@[simp] lemma laurentMinZeros_of_mod_four_eq_two {m : ℕ} {k : ℤ} (hm : m % 4 = 2) :
    laurentMinZeros m k = m - 1 := by simp [laurentMinZeros_def, hm]

/-- Evaluation of `laurentMinZeros m k` when `m % 4 = 3` and `k` is odd. -/
@[simp] lemma laurentMinZeros_of_mod_four_eq_three_of_odd {m : ℕ} {k : ℤ} (hm : m % 4 = 3)
    (hk : Odd k) : laurentMinZeros m k = m + 1 := by simp [laurentMinZeros_def, hm, hk]

/-- Evaluation of `laurentMinZeros m k` when `m % 4 = 3` and `k` is even. -/
@[simp] lemma laurentMinZeros_of_mod_four_eq_three_of_even {m : ℕ} {k : ℤ} (hm : m % 4 = 3)
    (hk : Even k) : laurentMinZeros m k = m := by
  simp [laurentMinZeros_def, hm, Int.not_odd_iff_even.mpr hk]

/-- Evaluation of `laurentExtraZeros m` when `m % 4 = 0`. -/
@[simp] lemma laurentExtraZeros_of_mod_four_eq_zero {m : ℕ} (hm : m % 4 = 0) :
    laurentExtraZeros m = m - 2 := by simp [laurentExtraZeros_def, hm]

/-- Evaluation of `laurentExtraZeros m` when `m % 4 = 1`. -/
@[simp] lemma laurentExtraZeros_of_mod_four_eq_one {m : ℕ} (hm : m % 4 = 1) :
    laurentExtraZeros m = m + 1 := by simp [laurentExtraZeros_def, hm]

/-- Evaluation of `laurentExtraZeros m` when `m % 4 = 2`. -/
@[simp] lemma laurentExtraZeros_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    laurentExtraZeros m = m := by simp [laurentExtraZeros_def, hm]

/-- Evaluation of `laurentExtraZeros m` when `m % 4 = 3`. -/
@[simp] lemma laurentExtraZeros_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    laurentExtraZeros m = m - 1 := by simp [laurentExtraZeros_def, hm]

/-- For `2 ≤ m` and `IsCoprime (m : ℤ) k`, the base and extra negative-exponent ray counts equal
`laurentMinZeros m k` and `laurentExtraZeros m`. -/
lemma negExponentRayCounts_eq_laurentMin_and_Extra {m : ℕ} {k : ℤ} (hm : 2 ≤ m)
    (hcop : IsCoprime (m : ℤ) k) :
    evenNonposRayCount m k + oddPosRayCount m k = laurentMinZeros m k ∧
      2 * evenPosRayCount m k = laurentExtraZeros m := by
  have hcases := negExponentRayCounts_cases hm hcop
  rcases mod_four_and_parity_cases m k with
      h0 | ⟨h1, hk⟩ | ⟨h1, hk⟩ | h2 | ⟨h3, hk⟩ | ⟨h3, hk⟩
  · have hp := Prod.mk.inj (hcases.1 h0); simp [hp.1, hp.2, h0]
  · have hp := Prod.mk.inj (hcases.2.1 h1 hk); simp [hp.1, hp.2, h1, hk]
  · have hp := Prod.mk.inj (hcases.2.2.1 h1 hk); simp [hp.1, hp.2, h1, hk]
  · have hp := Prod.mk.inj (hcases.2.2.2.1 h2); simp [hp.1, hp.2, h2]
  · have hp := Prod.mk.inj (hcases.2.2.2.2.1 h3 hk); simp [hp.1, hp.2, h3, hk]
  · have hp := Prod.mk.inj (hcases.2.2.2.2.2 h3 hk); simp [hp.1, hp.2, h3, hk]

/-! ### Four-part ray-sum decomposition and finset threshold helpers -/

private noncomputable def rayCos (m : ℕ) (k : ℤ) (j : ℕ) : ℝ :=
  Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))

private noncomputable def evenPosRays (m : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.range (2 * m)).filter (fun j : ℕ ↦ Even j ∧ 0 < rayCos m k j)

private noncomputable def evenNonposRays (m : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.range (2 * m)).filter (fun j : ℕ ↦ Even j ∧ rayCos m k j ≤ 0)

private noncomputable def oddPosRays (m : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.range (2 * m)).filter (fun j : ℕ ↦ Odd j ∧ 0 < rayCos m k j)

private noncomputable def oddNonposRays (m : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.range (2 * m)).filter (fun j : ℕ ↦ Odd j ∧ rayCos m k j ≤ 0)

private lemma card_evenPosRays (m : ℕ) (k : ℤ) :
    (evenPosRays m k).card = evenPosRayCount m k := by rw [evenPosRayCount_def]; rfl

private lemma card_evenNonposRays (m : ℕ) (k : ℤ) :
    (evenNonposRays m k).card = evenNonposRayCount m k := by rw [evenNonposRayCount_def]; rfl

private lemma card_oddPosRays (m : ℕ) (k : ℤ) :
    (oddPosRays m k).card = oddPosRayCount m k := by rw [oddPosRayCount_def]; rfl

private lemma sum_eq_card_of_eq_one {S : Finset ℕ} {f : ℕ → ℕ} (h : ∀ j ∈ S, f j = 1) :
    ∑ j ∈ S, f j = S.card := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

private lemma sum_range_two_mul_eq_four_parts (m : ℕ) (k : ℤ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j =
      (∑ j ∈ evenPosRays m k, f j) + (∑ j ∈ evenNonposRays m k, f j) +
        (∑ j ∈ oddPosRays m k, f j) + (∑ j ∈ oddNonposRays m k, f j) := by
  classical
  have heven_split :
      ∑ j ∈ (Finset.range (2 * m)).filter Even, f j =
        (∑ j ∈ evenPosRays m k, f j) + (∑ j ∈ evenNonposRays m k, f j) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (2 * m)).filter Even)
      (fun j ↦ 0 < rayCos m k j)]
    congr 1
    · rw [Finset.filter_filter]; rfl
    · congr 1; ext j; simp only [Finset.mem_filter, evenNonposRays, not_lt]; tauto
  have hodd_split :
      ∑ j ∈ (Finset.range (2 * m)).filter (fun j ↦ ¬ Even j), f j =
        (∑ j ∈ oddPosRays m k, f j) + (∑ j ∈ oddNonposRays m k, f j) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range (2 * m)).filter (fun j ↦ ¬ Even j)) (fun j ↦ 0 < rayCos m k j)]
    congr 1
    · congr 1; ext j; simp only [Finset.mem_filter, oddPosRays, Nat.not_even_iff_odd]; tauto
    · congr 1; ext j
      simp only [Finset.mem_filter, oddNonposRays, Nat.not_even_iff_odd, not_lt]; tauto
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m)) Even,
    heven_split, hodd_split]
  omega

private lemma exists_pos_le_on_finset {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ j ∈ S, 0 < f j) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ j ∈ S, c₁ ≤ f j := by
  classical
  by_cases hS : S.Nonempty
  · let T := S.image f
    have hT : T.Nonempty := hS.image f
    refine ⟨T.min' hT, (Finset.lt_min'_iff T hT).mpr fun _ h ↦ ?_,
      fun j hj ↦ Finset.min'_le T _ (Finset.mem_image_of_mem f hj)⟩
    rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
    exact hf j hj
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact ⟨1, zero_lt_one, fun j hj ↦ absurd (hS ▸ hj) (Finset.notMem_empty j)⟩

private lemma exists_pos_ge_on_finset {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ j ∈ S, 0 < f j) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ j ∈ S, f j ≤ c₂ := by
  classical
  by_cases hS : S.Nonempty
  · let T := S.image f
    have hT : T.Nonempty := hS.image f
    obtain ⟨j₀, hj₀⟩ := hS
    exact ⟨T.max' hT,
      (hf j₀ hj₀).trans_le (Finset.le_max' T _ (Finset.mem_image_of_mem f hj₀)),
      fun j hj ↦ Finset.le_max' T _ (Finset.mem_image_of_mem f hj)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact ⟨1, zero_lt_one, fun j hj ↦ absurd (hS ▸ hj) (Finset.notMem_empty j)⟩

/-! ### Main zero-counting theorem for harmonic polynomials (`k > 0`) -/

private lemma ncard_polyZeroSet_eq_add_sum_oddPosRays {m k : ℕ} {c : ℝ}
    (hk : 0 < k) (hkm : k < m) (hc : 0 < c) :
    (polyZeroSet m k c).ncard =
      m + ∑ j ∈ oddPosRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard := by
  rw [(finite_and_ncard_polyZeroSet hk hkm hc).2, sum_range_two_mul_eq_four_parts m (k : ℤ)]
  have hev_pos :
      ∑ j ∈ evenPosRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard =
        evenPosRayCount m (k : ℤ) := by
    rw [sum_eq_card_of_eq_one, card_evenPosRays]
    intro j hj; simp only [evenPosRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_natCast_of_even hk hkm hj.2.1 hc _
  have hev_nonpos :
      ∑ j ∈ evenNonposRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard =
        evenNonposRayCount m (k : ℤ) := by
    rw [sum_eq_card_of_eq_one, card_evenNonposRays]
    intro j hj; simp only [evenNonposRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_natCast_of_even hk hkm hj.2.1 hc _
  have hodd_nonpos :
      ∑ j ∈ oddNonposRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [oddNonposRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_natCast_of_odd_of_nonpos hk hj.2.1 hc hj.2.2
  rw [hev_pos, hev_nonpos, hodd_nonpos, add_zero, evenPosRayCount_add_evenNonposRayCount]

private lemma ncard_rayPosZeroSet_natCast_le_two_of_oddPosRays {m k j : ℕ} {c : ℝ}
    (hk : 0 < k) (hkm : k < m) (hc : 0 < c) (hj : j ∈ oddPosRays m (k : ℤ)) :
    (rayPosZeroSet m (k : ℤ) j c).ncard ≤ 2 := by
  simp only [oddPosRays, Finset.mem_filter] at hj
  rw [rayPosZeroSet_def]
  change (radialPosZeroSet m (k : ℤ) j c (rayCos m (k : ℤ) j)).ncard ≤ 2
  rcases lt_trichotomy c (posCritParam m k (rayCos m (k : ℤ) j)) with hlt | rfl | hgt
  · rw [ncard_radialPosZeroSet_natCast_eq_zero_of_lt hk hkm hj.2.1 hj.2.2 hc hlt]; omega
  · rw [ncard_radialPosZeroSet_natCast_crit hk hkm hj.2.1 hj.2.2]; omega
  · rw [ncard_radialPosZeroSet_natCast_eq_two_of_gt hk hkm hj.2.1 hj.2.2 hgt]

/-- Monotone zero-counting theorem for the harmonic polynomial family
`p(z) = z ^ m + c * (z ^ k + conj z ^ k) - 1` (`0 < k < m`, `gcd(m, k) = 1`): for `c > 0`, the
zero set is finite and its cardinality increases monotonically on `(0, ∞)` from `m` (attained for
all sufficiently small `c > 0`) to `m + polyExtraZeros m k` (attained for all sufficiently large
`c > 0`). -/
theorem harmonicPoly_zero_count_monotone {m k : ℕ}
    (hk : 0 < k) (hkm : k < m) (hcop : m.Coprime k) :
    (∀ c : ℝ, 0 < c → (polyZeroSet m k c).Finite) ∧
    MonotoneOn (fun c : ℝ ↦ (polyZeroSet m k c).ncard) (Set.Ioi 0) ∧
    (∀ c : ℝ, 0 < c → m ≤ (polyZeroSet m k c).ncard) ∧
    (∀ c : ℝ, 0 < c → (polyZeroSet m k c).ncard ≤ m + polyExtraZeros m k) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c < c₁ → (polyZeroSet m k c).ncard = m) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ c : ℝ, c₂ < c →
      (polyZeroSet m k c).ncard = m + polyExtraZeros m k) := by
  have hm2 : 2 ≤ m := by omega
  have hextra : 2 * oddPosRayCount m (k : ℤ) = polyExtraZeros m k :=
    two_mul_oddPosRayCount_eq_polyExtraZeros hm2 hcop
  have hcrit_pos :
      ∀ j ∈ oddPosRays m (k : ℤ), 0 < posCritParam m k (rayCos m (k : ℤ) j) := by
    intro j hj; simp only [oddPosRays,
      Finset.mem_filter] at hj; exact posCritParam_pos hk hkm hj.2.2
  refine ⟨fun c hc ↦ (finite_and_ncard_polyZeroSet hk hkm hc).1,
    monotoneOn_ncard_polyZeroSet hk hkm, ?_, ?_, ?_, ?_⟩
  · intro c hc; rw [ncard_polyZeroSet_eq_add_sum_oddPosRays hk hkm hc]; exact Nat.le_add_right _ _
  · intro c hc; rw [ncard_polyZeroSet_eq_add_sum_oddPosRays hk hkm hc]
    have hsum_le :
        ∑ j ∈ oddPosRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard ≤ polyExtraZeros m k :=
      calc ∑ j ∈ oddPosRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard
          ≤ ∑ _j ∈ oddPosRays m (k : ℤ), 2 :=
        Finset.sum_le_sum fun j hj ↦ ncard_rayPosZeroSet_natCast_le_two_of_oddPosRays hk hkm hc hj
      _ = polyExtraZeros m k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, card_oddPosRays, hextra]
    omega
  · obtain ⟨c₁, hc₁_pos, hc₁_le⟩ :=
      exists_pos_le_on_finset (fun j ↦ posCritParam m k (rayCos m (k : ℤ) j)) hcrit_pos
    refine ⟨c₁, hc₁_pos, fun c hc0 hclt ↦ ?_⟩
    rw [ncard_polyZeroSet_eq_add_sum_oddPosRays hk hkm hc0]
    have hzero : ∑ j ∈ oddPosRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt := hclt.trans_le (hc₁_le j hj)
      simp only [oddPosRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
      exact ncard_radialPosZeroSet_natCast_eq_zero_of_lt hk hkm hj.2.1 hj.2.2 hc0 hlt
    rw [hzero, add_zero]
  · obtain ⟨c₂, hc₂_pos, hc₂_ge⟩ :=
      exists_pos_ge_on_finset (fun j ↦ posCritParam m k (rayCos m (k : ℤ) j)) hcrit_pos
    refine ⟨c₂, hc₂_pos, fun c hcgt ↦ ?_⟩
    have hc0 : 0 < c := hc₂_pos.trans hcgt
    rw [ncard_polyZeroSet_eq_add_sum_oddPosRays hk hkm hc0]
    have htwo : ∀ j ∈ oddPosRays m (k : ℤ), (rayPosZeroSet m (k : ℤ) j c).ncard = 2 := by
      intro j hj
      have hgt := (hc₂_ge j hj).trans_lt hcgt
      simp only [oddPosRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
      exact ncard_radialPosZeroSet_natCast_eq_two_of_gt hk hkm hj.2.1 hj.2.2 hgt
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm,
      card_oddPosRays, hextra]

/-- Integer-exponent companion to `harmonicPoly_zero_count_monotone`: for `0 < k`, `k < m`, and
`IsCoprime (m : ℤ) k`, the complex zero set `laurentZeroSet m k c` of `harmonicFamily m k c`
increases monotonically in cardinality on `(0, ∞)` from `m` to `m + polyExtraZeros m k.toNat`. -/
theorem harmonicFamily_zero_count_monotone {m : ℕ} {k : ℤ}
    (hk : 0 < k) (hkm : k < (m : ℤ)) (hcop : IsCoprime (m : ℤ) k) :
    (∀ c : ℝ, 0 < c → (laurentZeroSet m k c).Finite) ∧
    MonotoneOn (fun c : ℝ ↦ (laurentZeroSet m k c).ncard) (Set.Ioi 0) ∧
    (∀ c : ℝ, 0 < c → m ≤ (laurentZeroSet m k c).ncard) ∧
    (∀ c : ℝ, 0 < c → (laurentZeroSet m k c).ncard ≤ m + polyExtraZeros m k.toNat) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c < c₁ → (laurentZeroSet m k c).ncard = m) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ c : ℝ, c₂ < c →
      (laurentZeroSet m k c).ncard = m + polyExtraZeros m k.toNat) := by
  have hk_nat : 0 < k.toNat := by omega
  have hkm_nat : k.toNat < m := by omega
  have hk_eq : (k.toNat : ℤ) = k := by omega
  have hcop_nat : m.Coprime k.toNat := by
    have hcop' : IsCoprime (m : ℤ) (k.toNat : ℤ) := hk_eq ▸ hcop
    exact Int.isCoprime_iff_nat_coprime.mp hcop'
  have hset : ∀ c : ℝ, laurentZeroSet m k c = polyZeroSet m k.toNat c := fun c ↦ by
    rw [← hk_eq]; exact laurentZeroSet_natCast (hk_nat.trans hkm_nat) hk_nat c
  simpa only [hset] using harmonicPoly_zero_count_monotone hk_nat hkm_nat hcop_nat

/-- `Int.gcd` companion to `harmonicFamily_zero_count_monotone` under `Int.gcd (m : ℤ) k = 1`. -/
theorem harmonicFamily_zero_count_monotone_of_gcd {m : ℕ} {k : ℤ}
    (hk : 0 < k) (hkm : k < (m : ℤ)) (hgcd : Int.gcd (m : ℤ) k = 1) :
    (∀ c : ℝ, 0 < c → (laurentZeroSet m k c).Finite) ∧
    MonotoneOn (fun c : ℝ ↦ (laurentZeroSet m k c).ncard) (Set.Ioi 0) ∧
    (∀ c : ℝ, 0 < c → m ≤ (laurentZeroSet m k c).ncard) ∧
    (∀ c : ℝ, 0 < c → (laurentZeroSet m k c).ncard ≤ m + polyExtraZeros m k.toNat) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c < c₁ → (laurentZeroSet m k c).ncard = m) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ c : ℝ, c₂ < c →
      (laurentZeroSet m k c).ncard = m + polyExtraZeros m k.toNat) :=
  harmonicFamily_zero_count_monotone hk hkm (Int.isCoprime_iff_gcd_eq_one.mpr hgcd)

/-- For `0 < k < m` and `m.Coprime k`, the minimum number of complex zeros of `harmonicPoly m k c`
over `c ∈ (0, ∞)` is `m`. -/
theorem isLeast_ncard_polyZeroSet {m k : ℕ}
    (hk : 0 < k) (hkm : k < m) (hcop : m.Coprime k) :
    IsLeast ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) m := by
  have hmain := harmonicPoly_zero_count_monotone hk hkm hcop
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hmain.2.2.2.2.1
  refine ⟨⟨c₁ / 2, half_pos hc₁_pos, hc₁ (c₁ / 2) (half_pos hc₁_pos) (half_lt_self hc₁_pos)⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hmain.2.2.1 c hc

/-- For `0 < k < m` and `m.Coprime k`, the maximum number of complex zeros of `harmonicPoly m k c`
over `c ∈ (0, ∞)` is `m + polyExtraZeros m k`. -/
theorem isGreatest_ncard_polyZeroSet {m k : ℕ}
    (hk : 0 < k) (hkm : k < m) (hcop : m.Coprime k) :
    IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0)
      (m + polyExtraZeros m k) := by
  have hmain := harmonicPoly_zero_count_monotone hk hkm hcop
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hmain.2.2.2.2.2
  refine ⟨⟨c₂ + 1, Set.mem_Ioi.mpr (by linarith), hc₂ (c₂ + 1) (by linarith)⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hmain.2.2.2.1 c hc

/-- Six-branch closed-form evaluation of the maximum complex zero count of `harmonicPoly m k c`
over `c ∈ (0, ∞)` directly in terms of `m`. -/
theorem harmonicPoly_max_zeros_cases {m k : ℕ}
    (hk : 0 < k) (hkm : k < m) (hcop : m.Coprime k) :
    (m % 4 = 0 → m + polyExtraZeros m k = 2 * m ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m)) ∧
    (m % 4 = 1 → Odd k → m + polyExtraZeros m k = 2 * m - 1 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m - 1)) ∧
    (m % 4 = 1 → Even k → m + polyExtraZeros m k = 2 * m + 1 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m + 1)) ∧
    (m % 4 = 2 → m + polyExtraZeros m k = 2 * m - 2 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m - 2)) ∧
    (m % 4 = 3 → Odd k → m + polyExtraZeros m k = 2 * m + 1 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m + 1)) ∧
    (m % 4 = 3 → Even k → m + polyExtraZeros m k = 2 * m - 1 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m - 1)) := by
  have hm2 : 2 ≤ m := by omega
  have hmax := isGreatest_ncard_polyZeroSet hk hkm hcop
  refine ⟨fun h0 ↦ ?_, fun h1 hodd ↦ ?_, fun h1 hev ↦ ?_, fun h2 ↦ ?_,
    fun h3 hodd ↦ ?_, fun h3 hev ↦ ?_⟩
  · have heq : m + polyExtraZeros m k = 2 * m := by simp [h0]; omega
    exact ⟨heq, heq ▸ hmax⟩
  · have heq : m + polyExtraZeros m k = 2 * m - 1 := by simp [h1, hodd]; omega
    exact ⟨heq, heq ▸ hmax⟩
  · have heq : m + polyExtraZeros m k = 2 * m + 1 := by simp [h1, hev]; omega
    exact ⟨heq, heq ▸ hmax⟩
  · have heq : m + polyExtraZeros m k = 2 * m - 2 := by simp [h2]; omega
    exact ⟨heq, heq ▸ hmax⟩
  · have heq : m + polyExtraZeros m k = 2 * m + 1 := by simp [h3, hodd]; omega
    exact ⟨heq, heq ▸ hmax⟩
  · have heq : m + polyExtraZeros m k = 2 * m - 1 := by simp [h3, hev]; omega
    exact ⟨heq, heq ▸ hmax⟩

/-! ### Main zero-counting theorem for Laurent-type harmonic families (`k < 0`) -/

private lemma ncard_laurentZeroSet_eq_add_sum_evenPosRays {m : ℕ} {k : ℤ} {c : ℝ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hc : 0 < c) :
    (laurentZeroSet m k c).ncard =
      (evenNonposRayCount m k + oddPosRayCount m k) +
        ∑ j ∈ evenPosRays m k, (rayPosZeroSet m k j c).ncard := by
  have hm : 0 < m := by have : (0 : ℤ) < m := (abs_pos.mpr hk.ne).trans hkm; exact_mod_cast this
  rw [(finite_and_ncard_laurentZeroSet hm hk.ne hkm hc).2, sum_range_two_mul_eq_four_parts m k]
  have hev_nonpos :
      ∑ j ∈ evenNonposRays m k, (rayPosZeroSet m k j c).ncard = evenNonposRayCount m k := by
    rw [sum_eq_card_of_eq_one, card_evenNonposRays]
    intro j hj; simp only [evenNonposRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_neg_of_even_of_nonpos hm hk hj.2.1 hc hj.2.2
  have hodd_pos :
      ∑ j ∈ oddPosRays m k, (rayPosZeroSet m k j c).ncard = oddPosRayCount m k := by
    rw [sum_eq_card_of_eq_one, card_oddPosRays]
    intro j hj; simp only [oddPosRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_neg_of_odd_of_pos hm hk hj.2.1 hc hj.2.2
  have hodd_nonpos :
      ∑ j ∈ oddNonposRays m k, (rayPosZeroSet m k j c).ncard = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [oddNonposRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_neg_of_odd_of_nonpos hk hj.2.1 hc hj.2.2
  rw [hev_nonpos, hodd_pos, hodd_nonpos, add_zero]
  omega

private lemma ncard_rayPosZeroSet_neg_le_two_of_evenPosRays {m j : ℕ} {k : ℤ} {c : ℝ}
    (hm : 0 < m) (hk : k < 0) (hc : 0 < c) (hj : j ∈ evenPosRays m k) :
    (rayPosZeroSet m k j c).ncard ≤ 2 := by
  simp only [evenPosRays, Finset.mem_filter] at hj
  rw [rayPosZeroSet_def]
  change (radialPosZeroSet m k j c (rayCos m k j)).ncard ≤ 2
  rcases lt_trichotomy c (negCritParam m (-k).toNat (rayCos m k j)) with hlt | hcrit | hgt
  · rw [ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk hj.2.1 hj.2.2 hc hlt]
  · rw [hcrit, ncard_radialPosZeroSet_neg_crit hm hk hj.2.1 hj.2.2]; omega
  · rw [ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk hj.2.1 hj.2.2 hgt]; omega

/-- Antitone zero-counting theorem for the Laurent-type harmonic family
`p(z) = z ^ m + c * (z ^ k + conj z ^ k) - 1` (`k < 0`, `|k| < m`, `gcd(m, k) = 1`): for `c > 0`,
the complex zero set on `ℂ \ {0}` is finite and its cardinality decreases monotonically on `(0, ∞)`
from `laurentMinZeros m k + laurentExtraZeros m` (attained for all sufficiently small `c > 0`) to
`laurentMinZeros m k` (attained for all sufficiently large `c > 0`). -/
theorem harmonicFamily_zero_count_antitone {m : ℕ} {k : ℤ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hcop : IsCoprime (m : ℤ) k) :
    (∀ c : ℝ, 0 < c → (laurentZeroSet m k c).Finite) ∧
    AntitoneOn (fun c : ℝ ↦ (laurentZeroSet m k c).ncard) (Set.Ioi 0) ∧
    (∀ c : ℝ, 0 < c → laurentMinZeros m k ≤ (laurentZeroSet m k c).ncard) ∧
    (∀ c : ℝ, 0 < c →
      (laurentZeroSet m k c).ncard ≤ laurentMinZeros m k + laurentExtraZeros m) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c < c₁ →
      (laurentZeroSet m k c).ncard = laurentMinZeros m k + laurentExtraZeros m) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ c : ℝ, c₂ < c →
      (laurentZeroSet m k c).ncard = laurentMinZeros m k) := by
  have hm2 : 2 ≤ m := by rw [abs_of_neg hk] at hkm; omega
  have hm : 0 < m := by omega
  have hn : 0 < (-k).toNat := by omega
  obtain ⟨hmin, hextra⟩ := negExponentRayCounts_eq_laurentMin_and_Extra hm2 hcop
  have hcrit_pos :
      ∀ j ∈ evenPosRays m k, 0 < negCritParam m (-k).toNat (rayCos m k j) := by
    intro j hj; simp only [evenPosRays,
      Finset.mem_filter] at hj; exact negCritParam_pos hm hn hj.2.2
  refine ⟨fun c hc ↦ (finite_and_ncard_laurentZeroSet hm hk.ne hkm hc).1,
    antitoneOn_ncard_laurentZeroSet_of_neg hk hkm, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [ncard_laurentZeroSet_eq_add_sum_evenPosRays hk hkm hc, hmin]
    exact Nat.le_add_right _ _
  · intro c hc
    rw [ncard_laurentZeroSet_eq_add_sum_evenPosRays hk hkm hc, hmin]
    have hsum_le :
        ∑ j ∈ evenPosRays m k, (rayPosZeroSet m k j c).ncard ≤ laurentExtraZeros m :=
      calc ∑ j ∈ evenPosRays m k, (rayPosZeroSet m k j c).ncard
          ≤ ∑ _j ∈ evenPosRays m k, 2 :=
        Finset.sum_le_sum fun j hj ↦ ncard_rayPosZeroSet_neg_le_two_of_evenPosRays hm hk hc hj
      _ = laurentExtraZeros m := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, card_evenPosRays, hextra]
    omega
  · obtain ⟨c₁, hc₁_pos, hc₁_le⟩ :=
      exists_pos_le_on_finset (fun j ↦ negCritParam m (-k).toNat (rayCos m k j)) hcrit_pos
    refine ⟨c₁, hc₁_pos, fun c hc0 hclt ↦ ?_⟩
    rw [ncard_laurentZeroSet_eq_add_sum_evenPosRays hk hkm hc0, hmin]
    have htwo : ∀ j ∈ evenPosRays m k, (rayPosZeroSet m k j c).ncard = 2 := by
      intro j hj
      have hlt := hclt.trans_le (hc₁_le j hj)
      simp only [evenPosRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
      exact ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk hj.2.1 hj.2.2 hc0 hlt
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm,
      card_evenPosRays, hextra]
  · obtain ⟨c₂, hc₂_pos, hc₂_ge⟩ :=
      exists_pos_ge_on_finset (fun j ↦ negCritParam m (-k).toNat (rayCos m k j)) hcrit_pos
    refine ⟨c₂, hc₂_pos, fun c hcgt ↦ ?_⟩
    have hc0 : 0 < c := hc₂_pos.trans hcgt
    rw [ncard_laurentZeroSet_eq_add_sum_evenPosRays hk hkm hc0, hmin]
    have hzero : ∑ j ∈ evenPosRays m k, (rayPosZeroSet m k j c).ncard = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hgt := (hc₂_ge j hj).trans_lt hcgt
      simp only [evenPosRays, Finset.mem_filter] at hj; rw [rayPosZeroSet_def]
      exact ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk hj.2.1 hj.2.2 hgt
    rw [hzero, add_zero]

/-- `Int.gcd` companion to `harmonicFamily_zero_count_antitone` under `Int.gcd (m : ℤ) k = 1`. -/
theorem harmonicFamily_zero_count_antitone_of_gcd {m : ℕ} {k : ℤ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hgcd : Int.gcd (m : ℤ) k = 1) :
    (∀ c : ℝ, 0 < c → (laurentZeroSet m k c).Finite) ∧
    AntitoneOn (fun c : ℝ ↦ (laurentZeroSet m k c).ncard) (Set.Ioi 0) ∧
    (∀ c : ℝ, 0 < c → laurentMinZeros m k ≤ (laurentZeroSet m k c).ncard) ∧
    (∀ c : ℝ, 0 < c →
      (laurentZeroSet m k c).ncard ≤ laurentMinZeros m k + laurentExtraZeros m) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c < c₁ →
      (laurentZeroSet m k c).ncard = laurentMinZeros m k + laurentExtraZeros m) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ c : ℝ, c₂ < c →
      (laurentZeroSet m k c).ncard = laurentMinZeros m k) :=
  harmonicFamily_zero_count_antitone hk hkm (Int.isCoprime_iff_gcd_eq_one.mpr hgcd)

/-- For `k < 0`, `|k| < m`, and `IsCoprime (m : ℤ) k`, the minimum number of complex zeros of
`harmonicFamily m k c` on `ℂ \ {0}` over `c ∈ (0, ∞)` is `laurentMinZeros m k`. -/
theorem isLeast_ncard_laurentZeroSet {m : ℕ} {k : ℤ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hcop : IsCoprime (m : ℤ) k) :
    IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (laurentMinZeros m k) := by
  have hmain := harmonicFamily_zero_count_antitone hk hkm hcop
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hmain.2.2.2.2.2
  refine ⟨⟨c₂ + 1, Set.mem_Ioi.mpr (by linarith), hc₂ (c₂ + 1) (by linarith)⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hmain.2.2.1 c hc

/-- For `k < 0`, `|k| < m`, and `IsCoprime (m : ℤ) k`, the maximum number of complex zeros of
`harmonicFamily m k c` on `ℂ \ {0}` over `c ∈ (0, ∞)` is
`laurentMinZeros m k + laurentExtraZeros m`. -/
theorem isGreatest_ncard_laurentZeroSet {m : ℕ} {k : ℤ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hcop : IsCoprime (m : ℤ) k) :
    IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0)
      (laurentMinZeros m k + laurentExtraZeros m) := by
  have hmain := harmonicFamily_zero_count_antitone hk hkm hcop
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hmain.2.2.2.2.1
  refine ⟨⟨c₁ / 2, half_pos hc₁_pos, hc₁ (c₁ / 2) (half_pos hc₁_pos) (half_lt_self hc₁_pos)⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hmain.2.2.2.1 c hc

/-- Six-branch closed-form evaluation of the minimum and maximum complex zero counts of
`harmonicFamily m k c` (`k < 0`) over `c ∈ (0, ∞)` directly in terms of `m`. -/
theorem harmonicFamily_extremal_zeros_cases {m : ℕ} {k : ℤ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hcop : IsCoprime (m : ℤ) k) :
    (m % 4 = 0 →
      laurentMinZeros m k = m + 1 ∧
      laurentMinZeros m k + laurentExtraZeros m = 2 * m - 1 ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (m + 1) ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m - 1)) ∧
    (m % 4 = 1 → Odd k →
      laurentMinZeros m k = m - 1 ∧
      laurentMinZeros m k + laurentExtraZeros m = 2 * m ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (m - 1) ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m)) ∧
    (m % 4 = 1 → Even k →
      laurentMinZeros m k = m ∧
      laurentMinZeros m k + laurentExtraZeros m = 2 * m + 1 ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) m ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m + 1)) ∧
    (m % 4 = 2 →
      laurentMinZeros m k = m - 1 ∧
      laurentMinZeros m k + laurentExtraZeros m = 2 * m - 1 ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (m - 1) ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m - 1)) ∧
    (m % 4 = 3 → Odd k →
      laurentMinZeros m k = m + 1 ∧
      laurentMinZeros m k + laurentExtraZeros m = 2 * m ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (m + 1) ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m)) ∧
    (m % 4 = 3 → Even k →
      laurentMinZeros m k = m ∧
      laurentMinZeros m k + laurentExtraZeros m = 2 * m - 1 ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) m ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) (2 * m - 1)) := by
  have hm2 : 2 ≤ m := by rw [abs_of_neg hk] at hkm; omega
  have hmin := isLeast_ncard_laurentZeroSet hk hkm hcop
  have hmax := isGreatest_ncard_laurentZeroSet hk hkm hcop
  refine ⟨fun h0 ↦ ?_, fun hm1 hodd ↦ ?_, fun hm1 hev ↦ ?_, fun hm2' ↦ ?_,
    fun hm3 hodd ↦ ?_, fun hm3 hev ↦ ?_⟩
  · have h1 := laurentMinZeros_of_mod_four_eq_zero (k := k) h0
    have h2 : laurentMinZeros m k + laurentExtraZeros m = 2 * m - 1 := by simp [h0]; omega
    exact ⟨h1, h2, by rwa [h1] at hmin, by rwa [h2] at hmax⟩
  · have h1 := laurentMinZeros_of_mod_four_eq_one_of_odd hm1 hodd
    have h2 : laurentMinZeros m k + laurentExtraZeros m = 2 * m := by simp [hm1, hodd]; omega
    exact ⟨h1, h2, by rwa [h1] at hmin, by rwa [h2] at hmax⟩
  · have h1 := laurentMinZeros_of_mod_four_eq_one_of_even hm1 hev
    have h2 : laurentMinZeros m k + laurentExtraZeros m = 2 * m + 1 := by simp [hm1, hev]; omega
    exact ⟨h1, h2, by rwa [h1] at hmin, by rwa [h2] at hmax⟩
  · have h1 := laurentMinZeros_of_mod_four_eq_two (k := k) hm2'
    have h2 : laurentMinZeros m k + laurentExtraZeros m = 2 * m - 1 := by simp [hm2']; omega
    exact ⟨h1, h2, by rwa [h1] at hmin, by rwa [h2] at hmax⟩
  · have h1 := laurentMinZeros_of_mod_four_eq_three_of_odd hm3 hodd
    have h2 : laurentMinZeros m k + laurentExtraZeros m = 2 * m := by simp [hm3, hodd]; omega
    exact ⟨h1, h2, by rwa [h1] at hmin, by rwa [h2] at hmax⟩
  · have h1 := laurentMinZeros_of_mod_four_eq_three_of_even hm3 hev
    have h2 : laurentMinZeros m k + laurentExtraZeros m = 2 * m - 1 := by simp [hm3, hev]; omega
    exact ⟨h1, h2, by rwa [h1] at hmin, by rwa [h2] at hmax⟩

end Papers.arxiv_2506_14966
