module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanja Stojanović, Žiga Lesar, CIril Bohak,
   "Using Modular Arithmetic Optimized Neural Networks To Crack Affine Cryptographic Schemes
   Efficiently", arXiv:2507.14229, https://arxiv.org/abs/2507.14229. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_14229.AffineCipher
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ciphertext Statistical Feature Vectors and Frequency Equivariance

Formalizes the statistical feature vector `S ∈ ℝ²⁶` (and general `S ∈ ℝ^m`) of Section 3.1
(`main.tex:246`) of arXiv:2507.14229, representing the normalized frequency of each letter in a
ciphertext sequence `C = (c₁, ..., c_L) ∈ (ℤ_m)^L`:

- `letterCount`: exact occurrence count of each symbol `z ∈ ℤ_m` in `C`.
- `letterFreq`: normalized letter frequency vector `S(C)_z = letterCount C z / L`.
- Simplex properties (`letterFreq_nonneg`, `letterFreq_le_one`, `sum_letterFreq` for `0 < L`).
- Affine frequency-permutation equivariance (`letterFreq_encryptSeq` and
  `letterFreq_encryptSeq_apply`): encrypting a plaintext by `k = (a, b)` permutes its normalized
  frequency vector by `z ↦ a * z + b`.
- Order invariance (`letterFreq_comp_equiv`): `letterFreq` depends only on the multiset of
  ciphertext letters (invariant under position permutations), whereas the modular branch receives
  the raw ordered sequence.
- Frequency-based unique key recovery (`affineKey_eq_of_letterFreq_eq`): if two plaintext letters
  `x₁, x₂` with `IsUnit (x₁ - x₂)` have unique frequencies in `P`, then the ciphertext frequency
  vector `S(E_k(P))` uniquely determines `k`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14229

/-- Exact occurrence count of symbol `z ∈ ℤ_m` in a sequence `c : Fin L → ZMod m`. -/
def letterCount {m L : ℕ} (c : Fin L → ZMod m) (z : ZMod m) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ c i = z).card

/-- Normalized letter frequency vector `S ∈ ℝ^m` (`S ∈ ℝ²⁶` for `m = 26`, Section 3.1,
`main.tex:246`): `S(c)_z = |{i : c_i = z}| / L`. -/
noncomputable def letterFreq {m L : ℕ} (c : Fin L → ZMod m) (z : ZMod m) : ℝ :=
  (letterCount c z : ℝ) / (L : ℝ)

/-- Boundary specialization at length `L = 0`: every frequency entry is `0` under real division. -/
@[simp]
theorem letterFreq_zero_length {m : ℕ} (c : Fin 0 → ZMod m) (z : ZMod m) :
    letterFreq c z = 0 := by
  unfold letterFreq
  simp

/-- Every letter count is bounded above by the sequence length `L`. -/
theorem letterCount_le_length {m L : ℕ} (c : Fin L → ZMod m) (z : ZMod m) :
    letterCount c z ≤ L := by
  unfold letterCount
  simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin L))
    (fun i ↦ c i = z)

/-- The letter counts over `ℤ_m` sum to the sequence length `L`. -/
theorem sum_letterCount {m L : ℕ} [NeZero m] (c : Fin L → ZMod m) :
    ∑ z : ZMod m, letterCount c z = L := by
  unfold letterCount
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin L)))
    (t := (Finset.univ : Finset (ZMod m)))
    (f := c) (fun _ _ ↦ Finset.mem_univ _)
  simpa [Fintype.card_fin] using h.symm

/-- Every normalized letter frequency is non-negative (`0 ≤ S(c)_z`). -/
theorem letterFreq_nonneg {m L : ℕ} (c : Fin L → ZMod m) (z : ZMod m) :
    0 ≤ letterFreq c z := by
  unfold letterFreq
  positivity

/-- Every normalized letter frequency is at most `1` (`S(c)_z ≤ 1`). -/
theorem letterFreq_le_one {m L : ℕ} (c : Fin L → ZMod m) (z : ZMod m) :
    letterFreq c z ≤ 1 := by
  unfold letterFreq
  by_cases hL : L = 0
  · subst hL
    simp
  · have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
    rw [div_le_one hLpos]
    exact_mod_cast letterCount_le_length c z

/-- For every non-empty sequence (`0 < L`), the normalized letter frequency vector `S(c)` lies on
the probability simplex: `∑ z, S(c)_z = 1` (`main.tex:246`). -/
theorem sum_letterFreq {m L : ℕ} [NeZero m] (hL : 0 < L) (c : Fin L → ZMod m) :
    ∑ z : ZMod m, letterFreq c z = 1 := by
  unfold letterFreq
  rw [← Finset.sum_div]
  have hsum : (∑ z : ZMod m, (letterCount c z : ℝ)) = (L : ℝ) := by
    exact_mod_cast sum_letterCount c
  rw [hsum]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  exact div_self hLne

/-- Affine encryption permutes letter counts according to `z ↦ a * z + b`. -/
theorem letterCount_encryptSeq {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m) (z : ZMod m) :
    letterCount (encryptSeq k p) (affineEncrypt k z) = letterCount p z := by
  unfold letterCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, encryptSeq_apply]
  exact (affineEncrypt_bijective k).injective.eq_iff

/-- Affine frequency-permutation equivariance (`main.tex:180, 241, 246`):
for any affine key `k = (a, b)` and plaintext `p`, the ciphertext frequency of `a * z + b` equals
the plaintext frequency of `z`. -/
theorem letterFreq_encryptSeq {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m) (z : ZMod m) :
    letterFreq (encryptSeq k p) (affineEncrypt k z) = letterFreq p z := by
  unfold letterFreq
  rw [letterCount_encryptSeq]

/-- Inverse form of affine frequency equivariance: the ciphertext frequency at `y` equals the
plaintext frequency at `D_k(y) = a⁻¹ * (y - b)`. -/
theorem letterFreq_encryptSeq_apply {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m)
    (y : ZMod m) :
    letterFreq (encryptSeq k p) y = letterFreq p (affineDecrypt k y) := by
  have h := letterFreq_encryptSeq k p (affineDecrypt k y)
  simpa [affineEncrypt_affineDecrypt] using h

/-- Permuting sequence positions leaves letter counts unchanged. -/
theorem letterCount_comp_equiv {m L : ℕ} (c : Fin L → ZMod m) (σ : Equiv.Perm (Fin L))
    (z : ZMod m) :
    letterCount (c ∘ σ) z = letterCount c z := by
  unfold letterCount
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      σ.apply_symm_apply]
    exact hj

/-- The statistical feature vector `S(c)` is invariant under arbitrary permutations of sequence
positions (it captures letter frequencies while discarding positional order). -/
theorem letterFreq_comp_equiv {m L : ℕ} (c : Fin L → ZMod m) (σ : Equiv.Perm (Fin L)) :
    letterFreq (c ∘ σ) = letterFreq c := by
  funext z
  unfold letterFreq
  rw [letterCount_comp_equiv]

/-- Uniqueness of affine key recovery from the statistical frequency vector (`main.tex:241, 246`):
if a plaintext `p` contains two letters `x₁, x₂ ∈ ℤ_m` with invertible difference
`IsUnit (x₁ - x₂)` whose frequencies in `p` are each uniquely attained, then identical ciphertext
frequency vectors `S(E_{k₁}(p)) = S(E_{k₂}(p))` force `k₁ = k₂`. -/
theorem affineKey_eq_of_letterFreq_eq {m L : ℕ} {k₁ k₂ : AffineKey m} {p : Fin L → ZMod m}
    {x₁ x₂ : ZMod m} (hunit : IsUnit (x₁ - x₂))
    (huniq₁ : ∀ z : ZMod m, letterFreq p z = letterFreq p x₁ → z = x₁)
    (huniq₂ : ∀ z : ZMod m, letterFreq p z = letterFreq p x₂ → z = x₂)
    (hfreq : letterFreq (encryptSeq k₁ p) = letterFreq (encryptSeq k₂ p)) :
    k₁ = k₂ := by
  have heq₁ : affineEncrypt k₁ x₁ = affineEncrypt k₂ x₁ := by
    have h := congrFun hfreq (affineEncrypt k₁ x₁)
    rw [letterFreq_encryptSeq, letterFreq_encryptSeq_apply] at h
    have hd : affineDecrypt k₂ (affineEncrypt k₁ x₁) = x₁ := huniq₁ _ h.symm
    calc
      affineEncrypt k₁ x₁ = affineEncrypt k₂ (affineDecrypt k₂ (affineEncrypt k₁ x₁)) :=
        (affineEncrypt_affineDecrypt k₂ _).symm
      _ = affineEncrypt k₂ x₁ := by rw [hd]
  have heq₂ : affineEncrypt k₁ x₂ = affineEncrypt k₂ x₂ := by
    have h := congrFun hfreq (affineEncrypt k₁ x₂)
    rw [letterFreq_encryptSeq, letterFreq_encryptSeq_apply] at h
    have hd : affineDecrypt k₂ (affineEncrypt k₁ x₂) = x₂ := huniq₂ _ h.symm
    calc
      affineEncrypt k₁ x₂ = affineEncrypt k₂ (affineDecrypt k₂ (affineEncrypt k₁ x₂)) :=
        (affineEncrypt_affineDecrypt k₂ _).symm
      _ = affineEncrypt k₂ x₂ := by rw [hd]
  exact affineKey_eq_of_two_points hunit heq₁ heq₂

/-- Non-degenerate English-alphabet witness (`m = 26`, `L = 5`) for
`affineKey_eq_of_letterFreq_eq`: the plaintext `E, E, E, T, T` (`4, 4, 4, 19, 19 ∈ ℤ₂₆`) satisfies
all hypotheses jointly, with unique frequencies `3/5` at `4` (`'E'`), `2/5` at `19` (`'T'`), and
`IsUnit (19 - 4)` in `ℤ₂₆`. -/
theorem statisticalFeatures_26_witness :
    ∃ (p : Fin 5 → ZMod 26) (x₁ x₂ : ZMod 26),
      x₁ ≠ x₂ ∧
      IsUnit (x₁ - x₂) ∧
      letterFreq p x₁ = (3 : ℝ) / 5 ∧
      letterFreq p x₂ = (2 : ℝ) / 5 ∧
      (∀ z : ZMod 26, letterFreq p z = letterFreq p x₁ → z = x₁) ∧
      (∀ z : ZMod 26, letterFreq p z = letterFreq p x₂ → z = x₂) := by
  let p : Fin 5 → ZMod 26 := ![4, 4, 4, 19, 19]
  have hc4 : letterCount p 4 = 3 := by decide
  have hc19 : letterCount p 19 = 2 := by decide
  have hother : ∀ z : ZMod 26, z ≠ 4 → z ≠ 19 → letterCount p z = 0 := by decide
  refine ⟨p, 4, 19, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · change IsUnit (-15 : ZMod 26)
    have h15 : IsUnit (15 : ZMod 26) := (ZMod.isUnit_iff_coprime 15 26).mpr (by decide)
    exact h15.neg
  · unfold letterFreq
    rw [hc4]
    norm_num
  · unfold letterFreq
    rw [hc19]
    norm_num
  · intro z hz
    by_contra hne
    unfold letterFreq at hz
    rw [hc4] at hz
    by_cases h19 : z = 19
    · subst h19
      rw [hc19] at hz
      norm_num at hz
    · rw [hother z hne h19] at hz
      norm_num at hz
  · intro z hz
    by_contra hne
    unfold letterFreq at hz
    rw [hc19] at hz
    by_cases h4 : z = 4
    · subst h4
      rw [hc4] at hz
      norm_num at hz
    · rw [hother z h4 hne] at hz
      norm_num at hz

end Papers.arxiv_2507_14229
