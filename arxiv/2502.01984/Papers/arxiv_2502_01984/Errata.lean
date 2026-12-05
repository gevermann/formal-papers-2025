module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Efficient
   Covering Using Reed--Solomon Codes", arXiv:2502.01984 (v1), https://arxiv.org/abs/2502.01984v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01984.CoveringAlgo
public import Papers.arxiv_2502_01984.SphereIntersection

import Mathlib.FieldTheory.Finite.Basic

/-!
# Formal Counterexamples and Repairs for Source Discrepancies in `arXiv:2502.01984v1`

This module formalizes compiling counterexamples on genuine Reed–Solomon codes
(`TauCeti.reedSolomonCode`) together with sharp repaired theorems for the two source
discrepancies recorded in `README.md#formalization-notes`:

1. **Off-by-one loop bound in Algorithm 1 (`\label{alg:GRS-cover}`, `isit.tex` lines 151–163)**:
   `grsCoverLiteral` models the literal `for i = 1, ..., d - 1` loop (`d - 1 = n - k` decoding
   attempts, at $0, 1, \dots, d - 2$ punctures). On the genuine $[2, 1, 2]_3$ Reed–Solomon code
   over `ZMod 3` with bounded-distance unique decoding and input $y = (0, 1)$, `grsCoverLiteral`
   returns `none`, whereas the repaired $d$-iteration algorithm `grsCover` ($i = 0, \dots, d - 1$)
   succeeds at $1$ puncture and returns $(0, 0)$ at Hamming distance $1 \le d - 1$.
2. **Off-by-one exponent in the MDS weight upper bound in the proof of Corollary 1
   (`\label{cor:union-lower-bound}`, `isit.tex` lines 581–587 and 608)**:
   On the genuine $[3, 1, 3]_5$ Reed–Solomon code over `ZMod 5` at radius $\tau = 2$,
   $A_3 = 4 > \binom{3}{3} 5^{3 - 3} = 1$, and the un-repaired lower bound formula evaluates to
   $31/25 > 1$, strictly exceeding the actual covered fraction $5^{-3} |\bigcup_{c \in \mathcal{C}}
   B(c, 2)| \le 1$, whereas the repaired bound `coveringFraction_bounds` with prefactor
   $\frac{q^{k - d + 1}}{2}$ holds.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2502_01984

/-! ### Erratum 1: Off-by-one loop iteration bound in Algorithm 1 -/

section Erratum1

/-- Literal `d - 1`-iteration loop corresponding to `for i = 1, ..., d - 1` in
`\label{alg:GRS-cover}` (`isit.tex`, lines 151–163), executing `n - k = d - 1` decoding attempts
(`0, 1, ..., d - 2` punctures) before terminating. -/
def grsCoverLiteral {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) : Option (Fin n → F) :=
  (grsCoverLoop dec α v k y 0 (n - k)).map Prod.snd

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Evaluation locus `α₂ = (0, 1) : Fin 2 → ZMod 3` for the `[2, 1, 2]_3` Reed–Solomon code. -/
def erratum1Points : Fin 2 → ZMod 3 := ![0, 1]

/-- Injectivity of `erratum1Points`. -/
theorem erratum1Points_injective : Function.Injective erratum1Points := by
  intro i j h
  fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- The `[2, 1, 2]_3` Reed–Solomon code over `ZMod 3` is a genuine MDS code with minimum
distance `2` and dimension `1`. -/
theorem erratum1Code_isMDS :
    let C := TauCeti.reedSolomonCode erratum1Points 1
    TauCeti.IsMDS C ∧ (C : Set (Fin 2 → ZMod 3)).hammingMinDist = 2 ∧
      Module.finrank (ZMod 3) C = 1 := by
  intro C
  have hC : C = TauCeti.grsCode erratum1Points (1 : Fin 2 → (ZMod 3)ˣ) 1 :=
    TauCeti.reedSolomonCode_def erratum1Points 1
  rw [hC]
  refine ⟨TauCeti.isMDS_grsCode erratum1Points_injective (1 : Fin 2 → (ZMod 3)ˣ) (by decide)
      (by simp), ?_, ?_⟩
  · simpa using
      TauCeti.hammingMinDist_grsCode erratum1Points_injective (1 : Fin 2 → (ZMod 3)ˣ) (by decide)
        (by simp)
  · exact TauCeti.finrank_grsCode erratum1Points_injective (1 : Fin 2 → (ZMod 3)ˣ) (by simp)

/-- Input vector `y₂ = (0, 1) : Fin 2 → ZMod 3` at distance `1 = d - 1` from `(0, 0)`. -/
def erratum1Input : Fin 2 → ZMod 3 := ![0, 1]

/-- **Counterexample to Algorithm 1 as literally indexed**: on the
genuine `[2, 1, 2]_3` Reed–Solomon code with bounded-distance unique decoding (`radius = 0`) and
`y₂ = (0, 1)`, `grsCoverLiteral` returns `none`. -/
theorem erratum1_grsCoverLiteral_eq_none :
    grsCoverLiteral (boundedDistanceDecoder (ZMod 3)) erratum1Points 1 1 erratum1Input = none := by
  unfold grsCoverLiteral
  have hsub : (2 - 1 : ℕ) = 0 + 1 := rfl
  rw [hsub, grsCoverLoop_succ, dite_eq_left]
  swap
  · exact Nat.zero_le 2
  have hno : ¬ ∃ f : Polynomial.degreeLT (ZMod 3) 1,
      hammingDist (prefixWord erratum1Input 0 (Nat.zero_le 2))
        (grsEncode (prefixPoint erratum1Points 0 (Nat.zero_le 2))
          (prefixMultiplier (1 : Fin 2 → (ZMod 3)ˣ) 0 (Nat.zero_le 2)) 1 f) ≤
      boundedDistanceRadius (2 - 0) 1 := by
    rintro ⟨f, hf⟩
    have hrad0 : boundedDistanceRadius (2 - 0) 1 = 0 := by
      rw [boundedDistanceRadius_def]
    rw [hrad0, Nat.le_zero, hammingDist_eq_zero] at hf
    have h0 := congrFun hf ⟨0, by omega⟩
    have h1 := congrFun hf ⟨1, by omega⟩
    simp only [grsEncode_apply, prefixWord_apply, prefixPoint_apply, prefixMultiplier_apply,
      Pi.one_apply, Units.val_one, one_mul, erratum1Points, erratum1Input] at h0 h1
    have hC_eq : f.1 = Polynomial.C (f.1.coeff 0) := by
      ext m
      cases m with
      | zero => simp
      | succ m =>
        have hlt : f.1.degree < (1 : ℕ) := Polynomial.mem_degreeLT.mp f.2
        rw [Polynomial.coeff_C_succ]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (Nat.succ_le_succ (Nat.zero_le m))))
    rw [hC_eq, Polynomial.eval_C] at h0 h1
    change (0 : ZMod 3) = f.1.coeff 0 at h0
    change (1 : ZMod 3) = f.1.coeff 0 at h1
    exact zero_ne_one (h0.trans h1.symm)
  have hdec_none :
      (boundedDistanceDecoder (ZMod 3)).decode
        (prefixPoint erratum1Points 0 (Nat.zero_le 2))
        (prefixMultiplier (1 : Fin 2 → (ZMod 3)ˣ) 0 (Nat.zero_le 2)) 1
        (prefixWord erratum1Input 0 (Nat.zero_le 2)) = none := by
    rw [boundedDistanceDecoder_decode]
    classical
    exact dite_eq_right fun h ↦ absurd h hno
  rw [hdec_none, grsCoverLoop_zero, Option.map_none]

/-- **Sharp repair for Algorithm 1**: running `d = n - k + 1` iterations (`i = 0, ..., d - 1`) in
`grsCover` succeeds on `erratum1Input` at `1 = d - 1` puncture and returns a codeword in
`TauCeti.reedSolomonCode erratum1Points 1` at Hamming distance `1 ≤ d - 1`. -/
theorem erratum1_grsCover_succeeds :
    ∃ c ∈ TauCeti.reedSolomonCode erratum1Points 1,
      grsCover (boundedDistanceDecoder (ZMod 3)) erratum1Points 1 1 erratum1Input = some c ∧
        hammingDist erratum1Input c ≤ grsMinDist 2 1 - 1 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (grsCover_isSome (boundedDistanceDecoder (ZMod 3)) erratum1Points_injective 1
      (k := 1) (by decide) (by decide) erratum1Input)
  refine ⟨c, ?_, hc, ?_⟩
  · rw [TauCeti.reedSolomonCode_def]
    exact grsCover_mem_grsCode (boundedDistanceDecoder (ZMod 3)) erratum1Points_injective 1
      (k := 1) (by decide) (by decide) erratum1Input hc
  · exact hammingDist_grsCover_le (boundedDistanceDecoder (ZMod 3)) erratum1Points_injective 1
      (k := 1) (by decide) (by decide) erratum1Input hc

end Erratum1

/-! ### Erratum 2: Off-by-one exponent in Corollary 1 -/

section Erratum2

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Evaluation locus `α₃ = (0, 1, 2) : Fin 3 → ZMod 5` for the `[3, 1, 3]_5` Reed–Solomon code. -/
def erratum2Points : Fin 3 → ZMod 5 := ![0, 1, 2]

/-- Injectivity of `erratum2Points`. -/
theorem erratum2Points_injective : Function.Injective erratum2Points := by
  intro i j h
  fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- The `[3, 1, 3]_5` Reed–Solomon code over `ZMod 5` is a genuine MDS code with minimum
distance `3` and dimension `1`. -/
theorem erratum2Code_isMDS :
    let C := TauCeti.reedSolomonCode erratum2Points 1
    TauCeti.IsMDS C ∧ (C : Set (Fin 3 → ZMod 5)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 5) C = 1 := by
  intro C
  have hC : C = TauCeti.grsCode erratum2Points (1 : Fin 3 → (ZMod 5)ˣ) 1 :=
    TauCeti.reedSolomonCode_def erratum2Points 1
  rw [hC]
  refine ⟨TauCeti.isMDS_grsCode erratum2Points_injective (1 : Fin 3 → (ZMod 5)ˣ) (by decide)
      (by simp), ?_, ?_⟩
  · simpa using
      TauCeti.hammingMinDist_grsCode erratum2Points_injective (1 : Fin 3 → (ZMod 5)ˣ) (by decide)
        (by simp)
  · exact TauCeti.finrank_grsCode erratum2Points_injective (1 : Fin 3 → (ZMod 5)ˣ) (by simp)

/-- **Counterexample to $A_w \le \binom{n}{w} q^{w - d}$ (`isit.tex`, line 608)**: on the genuine
`[3, 1, 3]_5` Reed–Solomon code at weight $w = d = 3$,
$A_3 = 4 > \binom{3}{3} \cdot 5^{3 - 3} = 1$. -/
theorem erratum2_weightDistribution_gt :
    let C := TauCeti.reedSolomonCode erratum2Points 1
    (C : Set (Fin 3 → ZMod 5)).weightDistribution 3 = 4 ∧
      Nat.choose 3 3 * 5 ^ (3 - 3) < (C : Set (Fin 3 → ZMod 5)).weightDistribution 3 := by
  intro C
  obtain ⟨hmds, hd, _⟩ := erratum2Code_isMDS
  have h3 := TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS C hmds (w := 3) (by omega)
  rw [hd, InformationTheory.mdsWeightCount_def, Fintype.card_fin, ZMod.card] at h3
  have hc33 : Nat.choose 3 3 = 1 := by decide
  change ((C : Set (Fin 3 → ZMod 5)).weightDistribution 3 : ℤ) =
    (Nat.choose 3 3 : ℤ) *
      ∑ j ∈ Finset.range 1, (-1 : ℤ) ^ j * (Nat.choose 3 j : ℤ) * ((5 : ℤ) ^ (1 - j) - 1) at h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc33, Nat.choose_zero_right] at h3
  norm_num at h3
  have h3nat : (C : Set (Fin 3 → ZMod 5)).weightDistribution 3 = 4 := by exact_mod_cast h3
  exact ⟨h3nat, by omega⟩

/-- **Counterexample to the un-repaired lower bound in Corollary 1**: on the genuine `[3, 1,
3]_5` Reed–Solomon code at radius
$\tau = 2 < d = 3$, the paper's stated lower bound with prefactor
$\frac{q^{k - d}}{2} = \frac{5^{-2}}{2}$ evaluates to $31/25 > 1$, strictly exceeding the true
covered fraction $5^{-3} |\bigcup_{c \in \mathcal{C}} B(c, 2)| \le 1$. -/
theorem erratum2_cor1_unrepaired_false :
    let C := TauCeti.reedSolomonCode erratum2Points 1
    let hfin : (C : Set (Fin 3 → ZMod 5)).Finite := Set.toFinite _
    ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c 2).card : ℝ) / (5 : ℝ) ^ 3 <
      (5 : ℝ) ^ ((1 : ℤ) - 3) * (TauCeti.hammingBallVolume 5 3 2 : ℝ) -
        ((5 : ℝ) ^ ((1 : ℤ) - 3) / 2) *
          ∑ w ∈ Finset.Icc 3 4,
            ((3 : ℕ).choose w : ℝ) *
              ((TauCeti.hammingBallVolume 5 w 2 : ℝ) -
                (TauCeti.hammingBallVolume 5 w (w - 2 - 1) : ℝ)) := by
  intro C hfin
  have hub_one :
      ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c 2).card : ℝ) / (5 : ℝ) ^ 3 ≤ 1 := by
    have hcard_le :
        (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c 2).card ≤ 5 ^ 3 := by
      calc
        (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c 2).card
          ≤ (Finset.univ : Finset (Fin 3 → ZMod 5)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 5 ^ 3 := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hreal :
        ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c 2).card : ℝ) ≤ (5 : ℝ) ^ 3 := by
      exact_mod_cast hcard_le
    exact (div_le_one (by positivity)).mpr hreal
  have hvol32 : TauCeti.hammingBallVolume 5 3 2 = 61 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hvol30 : TauCeti.hammingBallVolume 5 3 0 = 1 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hvol42 : TauCeti.hammingBallVolume 5 4 2 = 113 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hvol41 : TauCeti.hammingBallVolume 5 4 1 = 17 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hsum :
      (∑ w ∈ Finset.Icc 3 4,
        ((3 : ℕ).choose w : ℝ) *
          ((TauCeti.hammingBallVolume 5 w 2 : ℝ) -
            (TauCeti.hammingBallVolume 5 w (w - 2 - 1) : ℝ))) = 60 := by
    have h34 : Finset.Icc 3 4 = {3, 4} := by decide
    have hc33 : Nat.choose 3 3 = 1 := by decide
    have hc34 : Nat.choose 3 4 = 0 := by decide
    rw [h34, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, hc33, hc34, hvol32, hvol30, hvol42, hvol41,
      Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    norm_num
  have h5 : (5 : ℝ) ^ ((1 : ℤ) - 3) = 1 / 25 := by norm_num
  rw [hsum, hvol32, h5]
  norm_num at hub_one ⊢
  linarith

/-- **Sharp repair for Corollary 1**: with the corrected prefactor $\frac{q^{k - d + 1}}{2} =
\frac{5^{-1}}{2}$, `coveringFraction_bounds` holds on the `[3, 1, 3]_5` Reed–Solomon code at
$\tau = 2$. -/
theorem erratum2_cor1_repaired_holds :
    let C := TauCeti.reedSolomonCode erratum2Points 1
    let hfin : (C : Set (Fin 3 → ZMod 5)).Finite := Set.toFinite _
    (5 : ℝ) ^ ((1 : ℤ) - 3) * (TauCeti.hammingBallVolume 5 3 2 : ℝ) -
      ((5 : ℝ) ^ ((1 : ℤ) - 3 + 1) / 2) *
        ∑ w ∈ Finset.Icc 3 4,
          ((3 : ℕ).choose w : ℝ) *
            ((TauCeti.hammingBallVolume 5 w 2 : ℝ) -
              (TauCeti.hammingBallVolume 5 w (w - 2 - 1) : ℝ)) ≤
      ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c 2).card : ℝ) / (5 : ℝ) ^ 3 := by
  intro C hfin
  obtain ⟨hmds, _, hk⟩ := erratum2Code_isMDS
  have hk' : Module.finrank (ZMod 5) C = 1 := hk
  have htau : 2 < Fintype.card (Fin 3) - Module.finrank (ZMod 5) C + 1 := by
    rw [Fintype.card_fin, hk']
    decide
  have h := (coveringFraction_bounds C hmds (τ := 2) htau).1
  simp only [Fintype.card_fin, ZMod.card, hk'] at h ⊢
  norm_num at h ⊢
  exact h

end Erratum2

end Papers.arxiv_2502_01984
