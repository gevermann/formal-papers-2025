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

public import Papers.arxiv_2506_14966.RaysAndRealZeros
public import Papers.arxiv_2506_14966.RadialZeros

/-!
# Complex Zero-Set Finiteness and Monotonicity for Harmonic Families

Bridges the polar ray localization (`RaysAndRealZeros`) with the per-ray radial zero analysis
(`RadialZeros`) to establish finiteness, exact `Set.ncard` ray-sum formulas, and monotonicity /
antitonicity over `c ∈ (0, ∞)` for `polyZeroSet` (`k > 0`) and `laurentZeroSet` (`k < 0`) in
Brooks et al., *Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic
Functions* (`arXiv:2506.14966v1`).
-/

public section

namespace Papers.arxiv_2506_14966

/-- For `0 < m`, `k ≠ 0`, `|k| < m`, and `0 < c`, `laurentZeroSet m k c` is finite and its
cardinality equals the sum of `(rayPosZeroSet m k j c).ncard` over `0 ≤ j < 2 * m`. -/
theorem finite_and_ncard_laurentZeroSet {m : ℕ} {k : ℤ} {c : ℝ}
    (hm : 0 < m) (hk : k ≠ 0) (hkm : |k| < m) (hc : 0 < c) :
    (laurentZeroSet m k c).Finite ∧
      (laurentZeroSet m k c).ncard =
        ∑ j ∈ Finset.range (2 * m), (rayPosZeroSet m k j c).ncard :=
  finite_laurentZeroSet_and_ncard_eq_sum hm hk fun j _ ↦ by
    rw [rayPosZeroSet_def]
    exact finite_radialPosZeroSet hm hk hkm j hc _

/-- For `0 < k < m` and `0 < c`, `polyZeroSet m k c` is finite and its cardinality equals the sum of
`(rayPosZeroSet m (k : ℤ) j c).ncard` over `0 ≤ j < 2 * m`. -/
theorem finite_and_ncard_polyZeroSet {m k : ℕ} {c : ℝ} (hk : 0 < k) (hkm : k < m) (hc : 0 < c) :
    (polyZeroSet m k c).Finite ∧
      (polyZeroSet m k c).ncard =
        ∑ j ∈ Finset.range (2 * m), (rayPosZeroSet m (k : ℤ) j c).ncard :=
  finite_polyZeroSet_and_ncard_eq_sum (hk.trans hkm) hk fun j _ ↦ by
    rw [rayPosZeroSet_def]
    exact finite_radialPosZeroSet (hk.trans hkm) (Int.natCast_ne_zero.mpr hk.ne')
      (by rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact_mod_cast hkm) j hc _

/-- For `0 < k < m`, `c ↦ (polyZeroSet m k c).ncard` is monotone on `(0, ∞)`. -/
theorem monotoneOn_ncard_polyZeroSet {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    MonotoneOn (fun c ↦ (polyZeroSet m k c).ncard) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hle; dsimp only
  rw [(finite_and_ncard_polyZeroSet hk hkm hc₁).2, (finite_and_ncard_polyZeroSet hk hkm hc₂).2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [rayPosZeroSet_def, rayPosZeroSet_def]
  exact monotoneOn_ncard_radialPosZeroSet_natCast hk hkm j _ hc₁ hc₂ hle

/-- For `k < 0` and `|k| < m`, `c ↦ (laurentZeroSet m k c).ncard` is antitone on `(0, ∞)`. -/
theorem antitoneOn_ncard_laurentZeroSet_of_neg {m : ℕ} {k : ℤ} (hk : k < 0) (hkm : |k| < m) :
    AntitoneOn (fun c ↦ (laurentZeroSet m k c).ncard) (Set.Ioi 0) := by
  have hm : 0 < m := by
    have : (0 : ℤ) < m := (abs_pos.mpr hk.ne).trans hkm
    exact_mod_cast this
  intro c₁ hc₁ c₂ hc₂ hle; dsimp only
  rw [(finite_and_ncard_laurentZeroSet hm hk.ne hkm hc₁).2,
    (finite_and_ncard_laurentZeroSet hm hk.ne hkm hc₂).2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [rayPosZeroSet_def, rayPosZeroSet_def]
  exact antitoneOn_ncard_radialPosZeroSet_neg hm hk j _ hc₁ hc₂ hle

end Papers.arxiv_2506_14966
