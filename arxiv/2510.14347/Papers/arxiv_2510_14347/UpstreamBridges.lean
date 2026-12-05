module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Probability.SmallBias.Code
public import Papers.arxiv_2510_14347.Defs

import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Bridges to Upstream `CslibFrontier` Coding and Small-Bias Declarations

Connects the `ZMod 2` linear-code and nearest-message formulations of Bogdanov, Chatterjee, Li,
and Vasudevan (`arXiv:2510.14347`) to the `Bool`-based coding and small-bias sample-space
declarations in `CslibFrontier` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14347.zModTwoEquivBool`: canonical bijection `ZMod 2 ≃ Bool` (`0 ↦ false`,
  `1 ↦ true`) intertwining `ZMod 2` field operations with `Bool`'s Boolean-ring operations.
* `Papers.arxiv_2510_14347.matrixBoolEncoder` and
  `Papers.arxiv_2510_14347.matrixRowSample`: `Bool`-valued encoder and row sample space
  associated with `C : Matrix (Fin m) (Fin n) (ZMod 2)`.
* `Papers.arxiv_2510_14347.isNearestMessage_iff_mem_cslib_nearestMessages`: 1-to-1 equivalence
  between `IsNearestMessage C w s` and membership in `Cslib.BitString.nearestMessages`.
* `Papers.arxiv_2510_14347.isSmallBias_rowSample_iff_isFullRank_and_isBalancedCode`: for `0 < m`
  and `β < 1`, the uniform row distribution of `C` is `β`-biased (`Cslib.BitString.IsSmallBias`)
  if and only if `C` has full column rank and `codeOfMatrix C` is `β`-balanced.
-/

public section

namespace Papers.arxiv_2510_14347

open Matrix

/-- Canonical equivalence `ZMod 2 ≃ Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def zModTwoEquivBool : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

private lemma zModTwoEquivBool_add :
    ∀ a b : ZMod 2, zModTwoEquivBool (a + b) = zModTwoEquivBool a + zModTwoEquivBool b := by
  decide

private lemma zModTwoEquivBool_mul :
    ∀ a b : ZMod 2, zModTwoEquivBool (a * b) = zModTwoEquivBool a * zModTwoEquivBool b := by
  decide

private lemma zModTwoEquivBool_zero : zModTwoEquivBool 0 = (0 : Bool) := by
  decide

/-- `Bool`-valued message encoder `(Fin n → Bool) → (Fin m → Bool)` induced by a binary generator
matrix `C : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
def matrixBoolEncoder {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → Bool) : Fin m → Bool :=
  fun i ↦ zModTwoEquivBool ((C *ᵥ fun j ↦ zModTwoEquivBool.symm (x j)) i)

/-- Row sample space `Fin m → Fin n → Bool` of a binary generator matrix `C`, viewing row indices
`i : Fin m` as seeds (`pre.tex:35-38`). -/
def matrixRowSample {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (i : Fin m) (j : Fin n) : Bool :=
  zModTwoEquivBool (C i j)

private lemma hammingDist_comp_zModTwoEquivBool {m : ℕ} (u v : Fin m → ZMod 2) :
    hammingDist (fun i ↦ zModTwoEquivBool (u i)) (fun i ↦ zModTwoEquivBool (v i)) =
      hammingDist u v := by
  simp only [hammingDist]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  exact zModTwoEquivBool.injective.ne_iff

private lemma sampleCode_matrixRowSample_eq {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (i : Fin m) :
    Cslib.BitString.sampleCode (matrixRowSample C) (fun j ↦ zModTwoEquivBool (x j)) i =
      zModTwoEquivBool ((C *ᵥ x) i) := by
  rw [Cslib.BitString.sampleCode_apply, dotProduct, mulVec, dotProduct]
  have hsum : ∀ (s : Finset (Fin n)),
      zModTwoEquivBool (∑ j ∈ s, C i j * x j) =
        ∑ j ∈ s, zModTwoEquivBool (x j) * matrixRowSample C i j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zModTwoEquivBool_zero]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, zModTwoEquivBool_add, ih,
        zModTwoEquivBool_mul, mul_comm (zModTwoEquivBool (C i j)), matrixRowSample]
  exact (hsum Finset.univ).symm

/-- Exact equivalence between `IsNearestMessage C w s` (`pre.tex:57, 63`) and membership in
upstream `Cslib.BitString.nearestMessages`. -/
theorem isNearestMessage_iff_mem_cslib_nearestMessages {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (w : Fin m → ZMod 2) (s : Fin n → ZMod 2) :
    IsNearestMessage C w s ↔
      (fun j ↦ zModTwoEquivBool (s j)) ∈
        Cslib.BitString.nearestMessages (matrixBoolEncoder C)
          (fun i ↦ zModTwoEquivBool (w i)) := by
  rw [Cslib.BitString.mem_nearestMessages]
  have henc : ∀ x : Fin n → ZMod 2,
      matrixBoolEncoder C (fun j ↦ zModTwoEquivBool (x j)) =
        fun i ↦ zModTwoEquivBool ((C *ᵥ x) i) := fun x ↦ by
    ext i; simp [matrixBoolEncoder]
  constructor
  · intro hmin m'
    let x' : Fin n → ZMod 2 := fun j ↦ zModTwoEquivBool.symm (m' j)
    have hm' : m' = fun j ↦ zModTwoEquivBool (x' j) := by ext j; simp [x']
    rw [henc s, hm', henc x', hammingDist_comp_zModTwoEquivBool,
      hammingDist_comp_zModTwoEquivBool]
    exact hmin x'
  · intro hmin x
    have h := hmin (fun j ↦ zModTwoEquivBool (x j))
    rwa [henc s, henc x, hammingDist_comp_zModTwoEquivBool,
      hammingDist_comp_zModTwoEquivBool] at h

/-- **Small-bias sample spaces vs. balanced linear codes**:
for nonempty row index `Fin m` (`0 < m`) and `β < 1`, sampling a uniformly random row of
`C : Matrix (Fin m) (Fin n) (ZMod 2)` yields a `β`-biased distribution
(`Cslib.BitString.IsSmallBias`) if and only if `C` has full column rank and `codeOfMatrix C` is
`β`-balanced. -/
theorem isSmallBias_rowSample_iff_isFullRank_and_isBalancedCode {m n : ℕ} [Nonempty (Fin m)]
    {β : ℝ} (hβ1 : β < 1) (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Cslib.BitString.IsSmallBias β
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map (matrixRowSample C)) ↔
      IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) := by
  rw [Cslib.BitString.isSmallBias_map_iff_hammingDist_sampleCode, Fintype.card_fin]
  have hm : 0 < m := by simpa using Fintype.card_pos (α := Fin m)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdist : ∀ x y : Fin n → ZMod 2,
      hammingDist
        (Cslib.BitString.sampleCode (matrixRowSample C) (fun j ↦ zModTwoEquivBool (x j)))
        (Cslib.BitString.sampleCode (matrixRowSample C) (fun j ↦ zModTwoEquivBool (y j))) =
      hammingNorm (C *ᵥ (x + y)) := fun x y ↦ by
    have hx := funext (sampleCode_matrixRowSample_eq C x)
    have hy := funext (sampleCode_matrixRowSample_eq C y)
    rw [hx, hy, hammingDist_comp_zModTwoEquivBool, hammingDist_eq_hammingNorm_add, ← mulVec_add]
  constructor
  · intro hsb
    have hFR : IsFullRank C := by
      rw [isFullRank_iff_ker_eq_bot]; intro x hx
      by_contra hx0
      have hne : (fun j ↦ zModTwoEquivBool (x j)) ≠ (fun j ↦ zModTwoEquivBool ((0 : Fin n →
        ZMod 2) j)) :=
        fun heq ↦ hx0 (funext fun j ↦ zModTwoEquivBool.injective (congrFun heq j))
      have hb := (hsb _ _ hne).1
      rw [hdist x 0, add_zero, hx, hammingNorm_zero, Nat.cast_zero] at hb
      have hpos : 0 < (1 - β) * (m : ℝ) / 2 := by nlinarith
      linarith
    refine ⟨hFR, (isBalancedCode_def β _).mpr fun v hv hv0 ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hv
    have hx0 : x ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
    have hne : (fun j ↦ zModTwoEquivBool (x j)) ≠ (fun j ↦ zModTwoEquivBool ((0 : Fin n →
      ZMod 2) j)) :=
      fun heq ↦ hx0 (funext fun j ↦ zModTwoEquivBool.injective (congrFun heq j))
    have hb := hsb _ _ hne
    rw [hdist x 0, add_zero] at hb
    exact (isBalancedVec_def β (C *ᵥ x)).mpr hb
  · rintro ⟨hFR, hbal⟩ u v huv
    let x : Fin n → ZMod 2 := fun j ↦ zModTwoEquivBool.symm (u j)
    let y : Fin n → ZMod 2 := fun j ↦ zModTwoEquivBool.symm (v j)
    have hu : u = fun j ↦ zModTwoEquivBool (x j) := by ext j; simp [x]
    have hv : v = fun j ↦ zModTwoEquivBool (y j) := by ext j; simp [y]
    have hxy_ne : x + y ≠ 0 := by
      intro h0
      apply huv
      rw [hu, hv]
      ext j
      have hj := congrFun h0 j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      have hx_eq_y : x j = y j := by
        have hadd := congrArg (· + y j) hj
        simpa [add_assoc, CharTwo.add_self_eq_zero (y j)] using hadd
      rw [hx_eq_y]
    have hCxy_ne : C *ᵥ (x + y) ≠ 0 :=
      fun h0 ↦ hxy_ne ((isFullRank_iff_ker_eq_bot C).mp hFR _ h0)
    have hmem : C *ᵥ (x + y) ∈ codeOfMatrix C := (mem_codeOfMatrix_iff C _).mpr ⟨x + y, rfl⟩
    have hvec := (isBalancedVec_def β _).mp ((isBalancedCode_def β _).mp hbal _ hmem hCxy_ne)
    rw [hu, hv, hdist x y]
    exact hvec

end Papers.arxiv_2510_14347
